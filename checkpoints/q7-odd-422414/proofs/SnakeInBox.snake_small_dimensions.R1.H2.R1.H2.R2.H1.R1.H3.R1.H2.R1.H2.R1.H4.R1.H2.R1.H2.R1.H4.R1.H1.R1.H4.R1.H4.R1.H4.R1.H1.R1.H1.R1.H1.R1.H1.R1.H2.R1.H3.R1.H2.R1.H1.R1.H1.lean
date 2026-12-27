import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 118761685926038) (lf 3424567)) (node (lf 936845489248256140) (lf 1396146674501828630) (lf 6510338135) (lf 3342701)) (node (lf 12550627467) (lf 1441222253529661472) (lf 59930564976683) (lf 123156980039726)) (node (lf 11879653543) (lf 6510223433) (lf 13872528070710125199448) (lf 11879653543))) (node (node (lf 11208351879) (lf 132503030849681) (lf 66526963769369) (lf 3547567)) (node (lf 12013756563) (lf 66524279136297) (lf 15101296848) (lf 3187075)) (node (lf 10335993998) (lf 117661167575174) (lf 132507057873101) (lf 126456320278586)) (node (lf 58827026554891) (lf 1080978823225868432) (lf 1794235) (lf 58827026554891))) (node (node (lf 10403045515) (lf 102816619602099) (lf 136903761928345) (lf 3424599)) (node (lf 12282175639) (lf 1116994424628740248) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 1417385) (lf 15638012041) (lf 132506990739632) (lf 131956025983066)) (node (lf 4094009387) (lf 133605092909203) (lf 3482023) (lf 4094009387))) (node (node (lf 9731956875) (lf 12685058227) (lf 53332555817045) (lf 3162467)) (node (lf 119309428007049) (lf 846779546229620890) (lf 66527500754985) (lf 128653061865496)) (node (lf 100616656707719) (lf 7315529805) (lf 1099011914909499570) (lf 133056611369066)) (node (lf 1433647) (lf 14564368533) (lf 3326245) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 7583703087) (lf 1777753) (lf 3211577)) (node (lf 3422740499) (lf 101717107859607) (lf 778327) (lf 3482023)) (node (lf 1286173) (lf 1679561) (lf 1630362445917274154) (lf 102266795671606)) (node (lf 12416589993) (lf 7583965201) (lf 136905641238745) (lf 12416589993))) (node (node (lf 13356032135) (lf 1080961228892078224) (lf 123709622509769) (lf 3293509)) (node (lf 99516339658901) (lf 3825541145) (lf 63229100089443) (lf 3383707)) (node (lf 10335993998) (lf 7047028807) (lf 130307833036972) (lf 1523770)) (node (lf 102816082665643) (lf 63228026200147) (lf 8658034801) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 1794139) (lf 3359067)) (node (lf 14429642899) (lf 33539064487979) (lf 128108608643271) (lf 131951059927056)) (node (lf 1368103) (lf 7181393995) (lf 1990771) (lf 126458870415456)) (node (lf 3288702989) (lf 1089990970819895442) (lf 3293449) (lf 3288702989))) (node (node (lf 11745239183) (lf 12416622741) (lf 53332555702301) (lf 3424615)) (node (lf 972878684850667656) (lf 4094124061) (lf 13282196226605859799080) (lf 1245208)) (node (lf 127005338427527) (lf 15906480331) (lf 1675403390463148084) (lf 136355548954736)) (node (lf 1360113478899417126) (lf 1761367) (lf 3162411) (lf 1360113478899417126)))) (node (node (node (lf 2617368583) (lf 3288670225) (lf 66526963769431) (lf 3473723)) (node (lf 5570453523) (lf 101167352135830) (lf 53332287299617) (lf 3539315)) (node (lf 846763051944411276) (lf 1630279) (lf 15906726059) (lf 126456051843126)) (node (lf 15637881001) (lf 132506252353741) (lf 136905573990584) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 63225878454323) (lf 119311441666201) (lf 3408207)) (node (lf 1237015) (lf 101717107974297) (lf 133606435250403) (lf 3506559)) (node (lf 53328528777233) (lf 5973286921) (lf 13577380161132188991568) (lf 128657222615126)) (node (lf 102816082649227) (lf 63227757748243) (lf 1056881) (lf 102816082649227))) (node (node (lf 112710479093899) (lf 1089971177462849682) (lf 12765570287955625000986) (lf 3490139)) (node (lf 14429905047) (lf 1414163272303001626) (lf 127558852821158) (lf 85772107743256)) (node (lf 56628540203047) (lf 120410282221707) (lf 1666395641519685682) (lf 136354475212896)) (node (lf 12684992683) (lf 7852466261) (lf 3375389) (lf 12684992683))) (node (node (lf 1187857) (lf 16443154581) (lf 123709890977949) (lf 3211625)) (node (lf 50031738707987) (lf 103916332482716) (lf 136904835915977) (lf 123155772080156)) (node (lf 1035927981128999046) (lf 15906611405) (lf 136905641074869) (lf 1035927981128999046)) (node (lf 97318524510375) (lf 12617996333166656897094) (lf 3408175) (lf 97318524510375)))) (node (node (node (lf 4765048839) (lf 97318524526737) (lf 66526963769429) (lf 3375425)) (node (lf 14161191059) (lf 3825655861) (lf 106390194929471083827036192) (lf 3252619)) (node (lf 8117414155484147122316) (lf 6912794631) (lf 62129722712141) (lf 1490998)) (node (lf 58827026571307) (lf 123709085524113) (lf 1990875) (lf 58827026571307))) (node (node (lf 5033287691) (lf 63225610002451) (lf 136903762026649) (lf 3539279)) (node (lf 10256632912558071889926) (lf 136901614297241) (lf 1892455) (lf 95667175669776)) (node (lf 6509830169) (lf 14564335817) (lf 132507057856721) (lf 1753174)) (node (lf 1053937981860438154) (lf 133605092925651) (lf 3293443) (lf 1053937981860438154))) (node (node (lf 1140973575) (lf 4094107701) (lf 121510733439131) (lf 3375457)) (node (lf 48929945346069) (lf 103916399583387) (lf 66528037642343) (lf 117657945423896)) (node (lf 10847144907794660253702) (lf 5436448843) (lf 134706483716307) (lf 133056342933606)) (node (lf 15906250925) (lf 14832804051) (lf 3195173) (lf 15906250925))) (node (node (lf 114908697059469) (lf 31339772796951) (lf 1008927827197329564) (lf 3391851)) (node (lf 12550643867) (lf 3825606689) (lf 1080992019110232232) (lf 136349911810076)) (node (lf 7046766631) (lf 1504253957957533710) (lf 2039929) (lf 7046766631)) (node (lf 96768768688294) (lf 119311441748119) (lf 3211569) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 3288719405) (lf 972895731106496662) (lf 3473719)) (node (lf 936845489248239752) (lf 1396146674501730326) (lf 794719) (lf 3285391)) (node (lf 14698111115) (lf 1441222253261226016) (lf 58830516477995) (lf 131953073193006)) (node (lf 12416524455) (lf 5436416017) (lf 13872528070710125199416) (lf 12416524455))) (node (node (lf 13355835527) (lf 132503030833297) (lf 123709622509781) (lf 3178821)) (node (lf 14161240211) (lf 66524279136281) (lf 15101264080) (lf 3219847)) (node (lf 1261718) (lf 126457260597382) (lf 132507057873069) (lf 128655343566906)) (node (lf 58827831861259) (lf 1728595) (lf 133056612221114) (lf 58827831861259))) (node (node (lf 11476787339) (lf 100617462112403) (lf 8265118743802991411352) (lf 3473751)) (node (lf 14429659287) (lf 1116994424628641944) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 1482921) (lf 1663051) (lf 132506990543024) (lf 133055537627226)) (node (lf 3020251149) (lf 1089990970954121427) (lf 3514795) (lf 3020251149))) (node (node (lf 96216999387275) (lf 12148170901) (lf 53332555817037) (lf 3309923)) (node (lf 828746454143238280) (lf 1548349) (lf 66528037642313) (lf 131951596797976)) (node (lf 127005875314855) (lf 5436448781) (lf 2007157) (lf 136355146301546)) (node (lf 26941189349391) (lf 16443482325) (lf 3162407) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 53332287348821) (lf 3326265)) (node (lf 5570224147) (lf 100617327796375) (lf 1843297) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 1630361895557480490) (lf 117659958689846)) (node (lf 11879653513) (lf 62128917192781) (lf 136904835801273) (lf 11879653513))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 136904298930391) (lf 3342661)) (node (lf 954862087250813074) (lf 8120639529) (lf 194620672491619) (lf 3408255)) (node (lf 2214830105) (lf 5973352521) (lf 1974385) (lf 119861129461846)) (node (lf 96218878664843) (lf 63227623530515) (lf 8658034785) (lf 96218878664843))) (node (node (lf 95117487743115) (lf 133603213631667) (lf 51133398278219) (lf 3391835)) (node (lf 118209782145171) (lf 33539064422427) (lf 128108608413863) (lf 133050571571216)) (node (lf 30239724216359) (lf 6107521035) (lf 64329148424243) (lf 128657893703776)) (node (lf 7315267629) (lf 5973385299) (lf 3490065) (lf 7315267629))) (node (node (lf 11745222795) (lf 16443187381) (lf 12839352759550854397980) (lf 3457383)) (node (lf 972878684850651272) (lf 103916399665309) (lf 136905372803303) (lf 100066027552796)) (node (lf 127005875298439) (lf 14832771277) (lf 1675405039931916340) (lf 1966192)) (node (lf 1360113478899417102) (lf 48934106587207) (lf 3244331) (lf 1360113478899417102)))) (node (node (node (lf 4764852231) (lf 7583703081) (lf 53332287348761) (lf 3506491)) (node (lf 10134659219) (lf 101167352037526) (lf 106390194929471084095537232) (lf 3277173)) (node (lf 990878240020267148) (lf 5839069255) (lf 15772442795) (lf 128655075131446)) (node (lf 15637749897) (lf 123709085556881) (lf 136904768684216) (lf 15637749897))) (node (node (lf 1138699) (lf 63225475784723) (lf 136903762043033) (lf 3440975)) (node (lf 47832447000599) (lf 136901614297269) (lf 15705358563) (lf 3539327)) (node (lf 6509830173) (lf 14027399367) (lf 13577380161132188991536) (lf 131955757547606)) (node (lf 129205167055019) (lf 63228026183699) (lf 1056865) (lf 129205167055019))) (node (node (lf 112711552868493) (lf 1089973376486105234) (lf 12765570287955624935450) (lf 3539291)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 127558852591782) (lf 95667712540696)) (node (lf 56628003266567) (lf 128657491853515) (lf 1666395090623021106) (lf 1835104)) (node (lf 15906218155) (lf 5973385237) (lf 3490077) (lf 15906218155))) (node (node (lf 44531361898505) (lf 9002857885867424759956) (lf 123709890928797) (lf 3309929)) (node (lf 50031738707979) (lf 4094107697) (lf 136904835915945) (lf 126454307012636)) (node (lf 1035927981531652230) (lf 5436432399) (lf 136355885498580) (lf 1035927981531652230)) (node (lf 97318524510351) (lf 12617996333166656897046) (lf 3457327) (lf 97318524510351)))) (node (node (node (lf 9597689991) (lf 132503030849709) (lf 53332287332377) (lf 3440961)) (node (lf 10403111059) (lf 3825655849) (lf 123709890961617) (lf 3375481)) (node (lf 990895282651824268) (lf 56630687883271) (lf 62129722712109) (lf 117660227125306)) (node (lf 58827831877675) (lf 132505178546321) (lf 1990843) (lf 58827831877675))) (node (node (lf 2885902347) (lf 63225878437907) (lf 136904298930377) (lf 3162451)) (node (lf 10268893331) (lf 136901614280857) (lf 57731273482279) (lf 100065222246416)) (node (lf 6509830161) (lf 15638077641) (lf 132507057856689) (lf 123159932829786)) (node (lf 1053944578930204810) (lf 118211795902611) (lf 3326211) (lf 1053944578930204810))) (node (node (lf 3154255887) (lf 3825639445) (lf 14698569883) (lf 3490145)) (node (lf 48930482233367) (lf 12685107371) (lf 62129454243913) (lf 119856968712216)) (node (lf 10847144912192706764806) (lf 6241755211) (lf 134706483585203) (lf 136354877866086)) (node (lf 12684992653) (lf 16443416787) (lf 3227941) (lf 12684992653))) (node (node (lf 114908697059465) (lf 30239992635415) (lf 1008927827197264028) (lf 3457387)) (node (lf 14698127515) (lf 1441184869865881632) (lf 1117020816129196200) (lf 1277980)) (node (lf 3825606697) (lf 1504253957554880526) (lf 66528306077785) (lf 3825606697)) (node (lf 96768768688270) (lf 119311441649815) (lf 3162419) (lf 96768768688270))))) (node (node (node (node (lf 1204359) (lf 3288719401) (lf 118761685827734) (lf 3506487)) (node (lf 1204243) (lf 1396146124410372118) (lf 6376087639) (lf 3375473)) (node (lf 14698373275) (lf 696393) (lf 1630362445917470794) (lf 136351119769646)) (node (lf 11342766217) (lf 7584096337) (lf 13872528070710125068344) (lf 11342766217))) (node (node (lf 11208417415) (lf 132503030800529) (lf 136903762043093) (lf 3227973)) (node (lf 14161436819) (lf 3825639449) (lf 123709823844560) (lf 3416479)) (node (lf 1261710) (lf 1646665) (lf 132507057627309) (lf 131953878499386)) (node (lf 10994736874783114616842) (lf 50033618231379) (lf 1056863) (lf 10994736874783114616842))) (node (node (lf 13624270987) (lf 133602945179827) (lf 9150562459341049888920) (lf 3490135)) (node (lf 118209782161559) (lf 1116994424494424216) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 1482925) (lf 6107537483) (lf 132506722107568) (lf 136354072559706)) (node (lf 7315234859) (lf 981902380739747986) (lf 3547567) (lf 7315234859))) (node (node (lf 9731956871) (lf 16443154611) (lf 53332555816989) (lf 3342691)) (node (lf 972861642219094152) (lf 4094124085) (lf 13282160193960348811304) (lf 133051108442136)) (node (lf 100617059360903) (lf 7315628109) (lf 66528306159701) (lf 1917034)) (node (lf 26941189316623) (lf 14832803989) (lf 3309863) (lf 26941189316623)))) (node (node (node (lf 2617319431) (lf 3288702993) (lf 66526426882133) (lf 3359035)) (node (lf 3422773267) (lf 828762948696850582) (lf 53332555800609) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 15906726115) (lf 119858981978166)) (node (lf 15637815465) (lf 62128917192777) (lf 136905574121688) (lf 15637815465))) (node (node (lf 9740205152083657170950) (lf 32439284441139) (lf 123709622509721) (lf 3162443)) (node (lf 954862087519248530) (lf 8120639513) (lf 194621209362531) (lf 3441023)) (node (lf 53328528777241) (lf 7047094345) (lf 62129722695729) (lf 123159664394326)) (node (lf 129204361732267) (lf 63228026216531) (lf 1056889) (lf 129204361732267))) (node (node (lf 112709673787531) (lf 133602945163411) (lf 51133398212635) (lf 3440987)) (node (lf 12282159239) (lf 32439015923739) (lf 127008828350631) (lf 136349106503696)) (node (lf 56628540153895) (lf 7181262859) (lf 1666395641519816786) (lf 131956428636256)) (node (lf 7315365933) (lf 7852433491) (lf 3162391) (lf 7315365933))) (node (node (lf 11745222791) (lf 12685058197) (lf 123709890978005) (lf 3506535)) (node (lf 1269787) (lf 103916399599773) (lf 132506789404873) (lf 102265050841116)) (node (lf 819750800968704134) (lf 15906513101) (lf 136905641320661) (lf 1982578)) (node (lf 1360113478899384334) (lf 48934106587159) (lf 3309867) (lf 1360113478899384334)))) (node (node (node (lf 2617434119) (lf 7583703057) (lf 66526426882121) (lf 3522875)) (node (lf 10403094675) (lf 100617260679318) (lf 106390194929471084095537184) (lf 3309941)) (node (lf 990895282651873428) (lf 6912925767) (lf 1062978719843958954) (lf 131953610063926)) (node (lf 1400875) (lf 132505178579089) (lf 1121530463204868280) (lf 1400875))) (node (node (lf 1812062219) (lf 32439284424723) (lf 136904298930389) (lf 3457359)) (node (lf 47832446984211) (lf 101717107875993) (lf 16242229475) (lf 83572547584016)) (node (lf 2214797329) (lf 14564270279) (lf 13577380161132188794928) (lf 133055269191766)) (node (lf 129204361715851) (lf 12470404365078758055954) (lf 3162371) (lf 129204361715851))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 12765570287405265141786) (lf 3244381)) (node (lf 7896026202252887867526) (lf 1414162721943142426) (lf 127008761233574) (lf 100065759117336)) (node (lf 56628540137479) (lf 119860459298954) (lf 16443662563) (lf 128658296356966)) (node (lf 12685025453) (lf 7852499029) (lf 3522845) (lf 12685025453))) (node (node (lf 82209907429036952849072140) (lf 1499191) (lf 123709890863261) (lf 3342697)) (node (lf 10537361555) (lf 4094107681) (lf 136905372803273) (lf 128653330300956)) (node (lf 3288670247) (lf 1504253957957566534) (lf 134706416484532) (lf 3288670247)) (node (lf 96218744414351) (lf 12617996333166656798742) (lf 3506479) (lf 96218744414351)))) (node (node (node (lf 11208302727) (lf 97318524493969) (lf 66526963769417) (lf 3506497)) (node (lf 12013723795) (lf 3825655833) (lf 123709823844560) (lf 3424633)) (node (lf 10403111055) (lf 127008023060679) (lf 1639370194860736556) (lf 119859250413626)) (node (lf 32438747488267) (lf 132506252353681) (lf 1925339) (lf 32438747488267))) (node (node (lf 9597722763) (lf 11289668611578937106450) (lf 123709622395033) (lf 3359063)) (node (lf 100615582834835) (lf 136901614182553) (lf 57731273252903) (lf 102264245534736)) (node (lf 368681) (lf 14027399305) (lf 132506789224625) (lf 126458467762266)) (node (lf 1417261) (lf 133605361377491) (lf 3350935) (lf 1417261))) (node (node (lf 3154239499) (lf 7852236853) (lf 990912328639266970) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 12550824107) (lf 62129454243881) (lf 123155503644696)) (node (lf 100617059377319) (lf 7315497035) (lf 16309313715) (lf 1884262)) (node (lf 15906349229) (lf 14832836821) (lf 3260709) (lf 15906349229))) (node (node (lf 792713258540826760) (lf 11437233557518980268054) (lf 995415378645057692) (lf 3178861)) (node (lf 12550627475) (lf 1441222253529727024) (lf 1117024664621220008) (lf 100067235512366)) (node (lf 7046832169) (lf 1712209) (lf 66528306077753) (lf 7046832169)) (node (lf 96768768655502) (lf 118211661586583) (lf 3326259) (lf 96768768655502))))) (node (node (node (node (lf 1204363) (lf 3288719377) (lf 118211594469526) (lf 3522871)) (node (lf 1812127763) (lf 101717107957911) (lf 778331) (lf 3457393)) (node (lf 8043618171440365453450) (lf 178126521466952) (lf 1630362445917470762) (lf 1425454)) (node (lf 15637749927) (lf 6510223377) (lf 13872528070709319761976) (lf 15637749927))) (node (node (lf 13355901063) (lf 797232803100295312) (lf 119311441764505) (lf 3260741)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 1859683) (lf 3359103)) (node (lf 1228942) (lf 5436416071) (lf 131957302050988) (lf 136351925076026)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 25636634718) (lf 10994736881380184383498))) (node (node (lf 11476885643) (lf 102816485367955) (lf 9150593986187708924056) (lf 3539287)) (node (lf 12282159251) (lf 1531963) (lf 1612345298024710182) (lf 128652524994576)) (node (lf 12081004712) (lf 7181279307) (lf 1085497268139327664) (lf 1785946)) (node (lf 4094042157) (lf 1089988771796639890) (lf 3383707) (lf 4094042157))) (node (node (lf 96216999387271) (lf 12685090997) (lf 53332555767837) (lf 3408231)) (node (lf 972878684850667668) (lf 4094124077) (lf 13282196222757367775272) (lf 136349643374616)) (node (lf 127005875364007) (lf 14027432139) (lf 66528306159669) (lf 133057014022256)) (node (lf 25841409253391) (lf 16443416725) (lf 3326247) (lf 25841409253391)))) (node (node (node (lf 1543626759) (lf 7583703085) (lf 53332287348809) (lf 3391803)) (node (lf 5570256915) (lf 101167352135846) (lf 53332555735073) (lf 3424627)) (node (lf 121506572230805) (lf 14228750536) (lf 130307900334251) (lf 123157516910646)) (node (lf 12416524425) (lf 62128917192721) (lf 136905574121656) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 63225610018867) (lf 136903762043081) (lf 3359055)) (node (lf 954862087519273109) (lf 94300641405253634983526424) (lf 194621209395299) (lf 3473791)) (node (lf 2214830097) (lf 7047159881) (lf 62129454063665) (lf 126458199326806)) (node (lf 102815948431499) (lf 50033618214931) (lf 8657969249) (lf 102815948431499))) (node (node (lf 95118293049483) (lf 837769598330101906) (lf 12765570287955625001034) (lf 3473755)) (node (lf 14429642887) (lf 1414163272303001642) (lf 127558852821190) (lf 1179664)) (node (lf 30239724199943) (lf 12175328519691929477130) (lf 1666395641519816754) (lf 133055940280416)) (node (lf 11879686315) (lf 6241853525) (lf 3522841) (lf 11879686315))) (node (node (lf 783705509597364358) (lf 16443220149) (lf 123709890977997) (lf 3539303)) (node (lf 50031738724379) (lf 103916332548252) (lf 132506789404841) (lf 119857237147676)) (node (lf 1035923583082487942) (lf 14027432077) (lf 136905641320629) (lf 2031736)) (node (lf 1360112928808026126) (lf 48934106488855) (lf 3359023) (lf 1360112928808026126)))) (node (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3350935)) (node (lf 12013707411) (lf 1515577) (lf 106390194929471084095471648) (lf 3342709)) (node (lf 990895282651873420) (lf 5839052807) (lf 1941613) (lf 136351656640566)) (node (lf 32438747504683) (lf 132506252353737) (lf 1990891) (lf 32438747504683))) (node (node (lf 2885804043) (lf 63225878470707) (lf 123709622493337) (lf 3490127)) (node (lf 47832446984199) (lf 136901614297257) (lf 16242262243) (lf 85771570872336)) (node (lf 53328528744465) (lf 15638012103) (lf 13577380161131920359472) (lf 136353804124246)) (node (lf 1053944579064430763) (lf 120410953392339) (lf 3187075) (lf 1053944579064430763))) (node (node (lf 1171471) (lf 7852171315) (lf 14832853203) (lf 3318163)) (node (lf 1253401) (lf 12685107379) (lf 1908841) (lf 102264782405656)) (node (lf 10846928735012546469894) (lf 1679437) (lf 16443662547) (lf 131956831289446)) (node (lf 11879686285) (lf 14564368595) (lf 3178789) (lf 11879686285))) (node (node (lf 82209907429036952849072136) (lf 31339772796967) (lf 1008927827197329612) (lf 3359083)) (node (lf 10537361547) (lf 4094042145) (lf 136905372803241) (lf 131951865233436)) (node (lf 3825541159) (lf 1504253957957566478) (lf 136355885252788) (lf 3825541159)) (node (lf 792729753094504590) (lf 12617996332616565440534) (lf 3522863) (lf 792729753094504590)))) (node (node (node (lf 10134610055) (lf 132503030849705) (lf 53332287234073) (lf 3522881)) (node (lf 14161207443) (lf 8120639543) (lf 15101296856) (lf 3449251)) (node (lf 10335993998) (lf 127008023044231) (lf 1639371844329504812) (lf 123157785346106)) (node (lf 58827831894059) (lf 1008921229187940496) (lf 1925307) (lf 58827831894059))) (node (node (lf 10403029131) (lf 11289920813158069854226) (lf 136904298930329) (lf 3408215)) (node (lf 10268893319) (lf 833265998702641304) (lf 56631493189671) (lf 117657408552976)) (node (lf 160532187676712) (lf 15638143177) (lf 132506990739664) (lf 128657491050586)) (node (lf 3288703019) (lf 120410953375891) (lf 3449251) (lf 3288703019))) (node (node (lf 3154239495) (lf 12416622771) (lf 1810525) (lf 3539297)) (node (lf 119309428007061) (lf 12550758555) (lf 66527500755017) (lf 126454038577176)) (node (lf 127005338443943) (lf 6241787981) (lf 16309182643) (lf 131957099724906)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 3309861) (lf 8707709976289488486540))) (node (node (lf 936828446616682632) (lf 1396146674501828646) (lf 6510338139) (lf 3244397)) (node (lf 14698111123) (lf 1441222253529727008) (lf 1925227) (lf 117659421818926)) (node (lf 7046897705) (lf 6510223437) (lf 66527500640313) (lf 7046897705)) (node (lf 96218677297294) (lf 118761685926086) (lf 3359031) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ae23b8c3bd07fd 0xdd235cc2150412 0xc3a3b9c3850906 0x1aa430c47758672) (w 0x187e2e2861e8eef 0x186c34ec69f0d39 0x1de625884ce8c37 0x17ba3bdc431061d)) (q (w 0x13642c045ef8d52 0x171c35385a68efb 0x1dfe35486588b8f 0x19643c0c6a90d4d) (w 0x1e1624c87838b4e 0x19aa306c6a90c19 0x1e2626387878b82 0x169c3c0c7810d35))) (q (q (w 0x1e3614b82908f17 0x1a123c7c3670ee9 0x1e4e35387918d52 0x176c3cac6990cfd) (w 0x1e5431247978a3a 0x172a3cac3070a3a 0x6cc0ff45cb8cba 0x1e660a881e88367)) (q (w 0x1bda3cdc2090605 0x169a3cec74108ca 0x1714359479f8d62 0xba437b47a18b4e) (w 0x1e960cf81ea8f47 0x12642bfc57f0a6d 0x186432c86850606 0x175c35085fa8f4f)))) (q (q (q (w 0x4a211fc13f047e 0xa7c13f45fb81a2 0xcdc26584fa8f53 0x15de13585768997) (w 0x1eae2a2836d0a81 0x10123d6c01d0061 0xc8a3d7c3330672 0x97c12747b18666)) (q (w 0x1ece3068618849f 0x13423dac4eb0a81 0x10cc2c947b782ce 0x1eee06181268f73) (w 0x223dec0c30245 0x196a3dfc70700d6 0x1f0630e865b8cba 0x16523e1c6890c69))) (q (q (w 0xe5c25147c5887e 0x18de32e86368f8f 0x16fc30045f58bea 0x180635486488b7f) (w 0x184e32885c30c25 0x1f2607a80f70011 0x178418385bd0c55 0x1ab635685a68f97)) (q (w 0x1dea3d0c7a10c0d 0x17042f9477b884e 0x120c244872c8f9b 0x17fe35485fe8f9f) (w 0x170c30247d18c32 0x181634f86408b87 0x1aba31ec6a90c79 0x17ce2d385f30d12))))) (q (q (q (q (w 0x17142fb464183da 0x1f4e30286328bef 0x19623eac1670529 0x10cc2c847d78c7a) (w 0x1c3c14f87508fb3 0x182435185d88fb7 0x4040044609827e 0x1f7e31183068fbb)) (q (w 0x16f609f85bd0bc1 0x96e183825b0c56 0x48a2f0c06b0249 0x1f8e07e87e18176) (w 0x4a23f2c7c10601 0xefc20047e7820a 0x1fae07e80088fd3 0x1ac09447ed8202))) (q (q (w 0x1e5e3cb813e8fdf 0x18ba3f8c0ff0245 0x1fd632c87f38d52 0x18fc325c6a50c95) (w 0x13ac397463f88a2 0x13bc26947f78e66 0x1e1c32147f982be 0x1ff60b381fe8ff7)) (q (w 0x1ffe3ac83ad0e79 0x1a9a400c2e90df5 0x200e2d383010eee 0x201639082e90de5) (w 0xaba403c4d90989 0x43c05646098c12 0x1d2a087c09507ca 0x98c05648098952)))) (q (q (q (w 0x1ec63d88544815b 0x13ea405c3bb0801 0x20362a185410676 0xa42358c65d0d61) (w 0x1512407c0bd0492 0x1a1a408c339067e 0x1aa433b46878b82 0xb0c0a182c08cef)) (q (w 0xb0e10383028583 0x1cea347c69f0d1d 0x1aa43454813890e 0x1aa60c482268d17) (w 0x161a40ac0f50245 0x1ecc16848178d36 0x206e35085b49033 0x207609f80010bae))) (q (q (w 0x161240fc1990342 0x1a9434648218842 0x209610085429047 0x1a3634686a50ccd) (w 0x16d62db85b50001 0x6ea2dbc0ff0011 0xa7c3734827839e 0x67c3824829853a)) (q (w 0x120c3a747058e4e 0x20b6241870e9057 0x1852409c4831025 0xa8c41045c58b8a) (w 0x208605881288c2b 0x180a417c151098d 0xa7c18145c18b82 0x18be3c8862e8c07)))))) (q (q (q (q (q (w 0x1e4602380430249 0x7ea33dc6890cf5 0x7ea0e8c1d103aa 0x170433548318302) (w 0x19ae11b82d08b83 0x19e2419c19f0a11 0x12a428546798d4a 0x20de2e282ce906b)) (q (w 0x18ea41cc2010a89 0x135c260463b8d42 0x18b6350862c9077 0x1c0e38182070d91) (w 0x1c0a41ec1e10412 0x18f434247038d72 0x19a634f86688c7b 0x101a34fc46f061d))) (q (q (w 0xc3a41fc0250052 0xdac3d7840107ba 0x210e07f81289083 0x14fc2a1818d09f5) (w 0x108c214830e908b 0x212621d830e908f 0x15d2425c22b0529 0x21362c6859304d6)) (q (w 0xa0a427c46d0d3d 0x164a2e0c4c50b82 0x13e2428c29709ae 0x214e2c685910322) (w 0x7aa42ac1b503fd 0x184630888578f9a 0xa4442cc18302dd 0x28442ec29510b7)))) (q (q (q (w 0x2186063812310bf 0xc1c000881b0c45 0x8b411a881c8c47 0x218e1ec849e9037) (w 0x492432c397061d 0x92c14a486780c2 0x128c1b5849e90d3 0xc24186844510d7)) (q (w 0x1f2e3e5813e90db 0x21be2508339093d 0x1252438c3350641 0xc3423d47e58fca) (w 0xef4200447988f2 0x16340c8859088f7 0xa043e883028323 0x21ce12182908fa3))) (q (q (w 0x161243ac3930941 0x12523c0c5a70f02 0x192c35548778f06 0x21ee2d3844f10f3) (w 0x21f61a2834b0c45 0x21fe19d833309a5 0x14a2440c42b0801 0x13ac2a2488386e2)) (q (w 0xfd43eb8498910b 0xebc1d286228faf 0x10f421b830e910f 0x222626b8544887b) (w 0xab418185870402 0x212621a88489117 0x220a432c39110c9 0x220e2a2853f03b2))))) (q (q (q (q (w 0xba418c83103fd 0xe1429a418f831e 0x223e07d8124911b 0xa02448c385092d) (w 0x18408f47a18f42 0x170e2e186449127 0x1a24357c6af0b4d 0x134231ac37b0c6a)) (q (w 0x1262344c16309de 0x6040b748958702 0x169c3588644912f 0x1aae35585a68d63) (w 0x1632315c62b060d 0x1dfc24945398a72 0x197432246a78d4e 0xb542e286b28c8b))) (q (q (w 0xc8c1ff477f8b4e 0x181e31086069133 0x226e05982a30f41 0x22761ff80270801) (w 0x226244fc2b90b21 0xadc2c94899913a 0x22862158852913b 0x1df2451c42b0939)) (q (w 0x940b7477d8f16 0xfc23c5c28f0522 0x1e4c2d348a5862a 0x229e26c84c08f27) (w 0x164a454c09f0521 0x22ae27984d10306 0xc82312c625060d 0x133c456c4d10052)))) (q (q (q (w 0x183c35286aa915f 0x1632352c2d30c1f 0x10ac44c48b189d6 0x22d60c384f89167) (w 0x31422348b78b26 0xc1a45cc3ff080e 0x72c3ca46298c52 0x131c0bc84e89177)) (q (w 0x1a9c2d341798982 0x22f621c85908d4f 0x1922328c65d0ca1 0x183c16846498eee) (w 0x1dde3c184968c1f 0x1e0e2d3887908a1 0x21e625083dd0945 0x1dca45fc31506e9))) (q (q (w 0x13ac29f4773862a 0x48c02081269183 0x231618883789187 0x1eb2463c29d0605) (w 0x25c05647ad830a 0x2b62d58614812f 0x1f5a30ac06b10a9 0x16cc3f247d78902)) (q (w 0x1e9e2d687a68fcb 0x22dcc5b90001 0x175c09f40018b76 0x175e2ec813e8b77) (w 0x4fa2ecc5db027d 0x177c09f45db8bba 0xc1e3138306827f 0x174a2d3c6b30b4d))))))) (q (q (q (q (q (q (w 0x18842e745d38cba 0x175631085d48b9f 0x17322eec6a10cc1 0x1a842f145cd8d42) (w 0x178e35085e88bbf 0x17622ebc6a30bad 0x1a6431245d98d32 0x176e34185da8bd3)) (q (w 0x1722183c683060d 0x195c2dc45c98cae 0x188632b86288b73 0x17f22f3c6170bcd) (w 0x185c30545fd8c2e 0x630b80008c17 0x1302265c1870995 0xd2445f46178ff6))) (q (q (w 0x189e143824e8c4b 0x128200ec01d02dd 0xd2422a462988be 0x197617482fe8caf) (w 0x1f2a330c34910f5 0x35226fc4df09c2 0x33444b4683803e 0x217234cc291051e)) (q (w 0x1862350c005013e 0x3b409246a38b8e 0x76429446b380ae 0x22c23e5c53f0a8a) (w 0x27c1e247fb8ada 0x24c13680aa878b 0x21560918113022e 0xc0a43ac47510e9)))) (q (q (q (w 0x186c2c3487b8d46 0x3b4410461b8606 0x225e1c485349043 0x49a45fc005020d) (w 0x31c14848c980ae 0x13ac44148cb849a 0x233e115878c919b 0x1fea468c31f080d)) (q (w 0xc641bc48d3886a 0xecc43e405980b2 0xece30f82fe8633 0x2246ac0b307e5) (w 0x158c2a648d78042 0x175c33884e491b3 0x236e1d0849c8ce3 0x48a46ec065024d))) (q (q (w 0x238607688df8162 0x1002471c4eb115d 0x10d424f48e58746 0x1a8605286a091cf) (w 0x46c08b80950155 0x23ae011840691d3 0xe8c1ff48ed824e 0x1a9e1c286a691df)) (q (w 0x1a02478c0c30801 0x4e417f48f38b7a 0x23be18888ee91eb 0x27c1e448f7889e) (w 0x133a04fc40507fe 0x133a47cc31d09da 0x3c1bd48fb863a 0x101247ec31707ea))))) (q (q (q (q (w 0xd6c1ba48ff818a 0x3c000490186be 0x61bc83750072 0x11ae2f4865508d5) (w 0x153c2a680910769 0xdd401c834e876b 0x34c468434f86f2 0x14dc1b288ba8cab)) (q (w 0x1412298c4d90a62 0x19d245dc36506b6 0x41409148d18b7a 0x135419b84d09207) (w 0x241e18f8404920b 0xa42484c6190605 0x2194250490b8142 0x243e211849e921b))) (q (q (w 0xccc04f4911921a 0x13b43e549138616 0xe8c2a849158612 0x17642f581a4922f) (w 0x17ae06789068bb3 0xd3e1a7862d0fbd 0x1344267802902d9 0xa4c12f82528c5b)) (q (w 0x3340b58907852a 0xc7421784049233 0x101402b88c4863b 0x13d418748c58252) (w 0x10bc212830e9237 0x13c627888fa884b 0x23ee2678335115d 0x11062208439061d)))) (q (q (q (w 0x22c448ec3e31099 0xdac3ba491f89d6 0x13d4426477587ba 0x148429f49218616) (w 0xc2c19d884c9247 0x1ab4347854c924b 0x24a61248294924f 0x100a495c2b30b21)) (q (w 0x9bc2ba492d8746 0xc661d48318925f 0x22921d4c0b510f9 0x219449148a5875a) (w 0x1ac635888a49247 0x2452495c56f1255 0x12c427849318672 0x85c2eb85f889e3))) (q (q (w 0x175e1ed830e842f 0x17e627b84eb02dd 0x15342a982570ad5 0x235620988d49267) (w 0x16f22cac5630b29 0x8fa49ac20f0426 0x32c200493784aa 0xda429f49398782)) (q (w 0x24ee1e0840086d3 0x12621b4c3690f95 0xf5c1e4493d8822 0x25062b18550927f) (w 0x250e27982bd0b25 0x251627982b70b1d 0x12642c3852f0605 0x171c32d869d0c32)))))) (q (q (q (q (q (w 0xfca297c79f0d5a 0x3d40904947875a 0x252e1d683f09293 0xb4a4a6c0c70245) (w 0x17f431546138c26 0xf8c187423d847a 0xc3c1b8853e8bfb 0x254627584ce929f)) (q (w 0x163a4a9c3df0ae9 0x31c129495584de 0x49a4abc28f0526 0xe1429b49598182) (w 0x2576077845092b7 0x178e2dd85e3034d 0x7241b183d304b5 0x436086810b02f6))) (q (q (w 0x1c5a0e4c0f50011 0x784037425b855a 0xf4e023800886c7 0x16ea4afc34908a5) (w 0xc3a4b0c203040a 0x147a4b1c47508e6 0xa9417f496586c2 0x81409f496785ca)) (q (w 0x19c0fe49698406 0x25ae11081fa80cf 0x4a24b6c21b03f5 0x18fa4b7c0ff0176) (w 0x8fa31fc94b075a 0xf7434f40918122 0x7f441381fe847f 0x209e0dd81f88d3f)))) (q (q (q (w 0x248e21a89231091 0x13424b8c22103f9 0xf5c1e2497382be 0x25d61a4850a878b) (w 0x186e10484d90c35 0x25de09380230809 0x1524bcc15f03f1 0x456089811503b6)) (q (w 0xa743ed84330db9 0x25ee0a481fe83b7 0x153248ec91d0b19 0x994128454d8d1a) (w 0x50410d880c8d1b 0x25fe2fb81ea92fb 0x1fc24c0c5a10e3d 0x2440987f18192))) (q (q (w 0x260e035806d0f9e 0x1a7a421c0c91085 0x24082883f0b3a 0x1f3c40988430206) (w 0x494409845b1306 0xa743e849839306 0x261649f84048fa3 0x1a7a4c3c09d0011)) (q (w 0x224c4c1ff008e 0x494067898b8206 0x1f3c4098843024e 0x263619a83229087) (w 0xefc4c7c4070802 0x26460e0881c877f 0x16da3e8c5a50fa1 0x264e40985b78206))))) (q (q (q (q (w 0x224cac1670525 0x266606789978192 0x133c26a818702d9 0x267606781269337) (w 0x267e174812f0601 0x20b20edc1db0e1d 0xb441158237052a 0x267c41586190c1a)) (q (w 0x1b0c2038207077a 0x194010802305d2 0x264c08e871f0de2 0x1694076810501f6) (w 0x4763e789830e02 0x20ac3e882371301 0x1b0c2cc8207026a 0x20b436e800900c2))) (q (q (w 0x34406780c30192 0x210c08e81230162 0x260c38088130f9e 0x16960648122823b) (w 0x1b6208ec4830239 0x94c1484701932e 0x241c0b781430306 0x1f3e41185508307)) (q (w 0x9fa3e8c5f703d1 0x8244634813846e 0xcfc19b84049057 0x210e02d81ec905b) (w 0x2632463c2970b21 0x260620384010046 0x260e0c18021120d 0x2636010802309a9)))) (q (q (q (w 0x264e1dd83dd0801 0x265e06680c70011 0x2686001800701a9 0xa4c14780cd130d) (w 0x26960a887489347 0x22224d3c4eb09a1 0x2fc004488986fa 0x77c0a349a98176)) (q (w 0x26ae254854e83bf 0xde24d6c4f50a7d 0xe2429b49af862a 0x17ce2f981ee9363) (w 0x1c3a320c1510c81 0xe2436149a5934a 0x26d62d8876a9367 0x169a4dbc38506ed))) (q (q (w 0x1b40934837906e 0x1f824ddc0bf1373 0x1ac0fd49bd81fe 0x10446b49bf8362) (w 0x94246bc1fb03f2 0xf22128c2e10b36 0x235a22cc45907b2 0xdb429449c18436)) (q (w 0x15062a085451387 0x271605d80fd0251 0x224e3c2df03fd 0x272e03589c980da) (w 0x7e40fe81ab1391 0x30409149c98436 0x273e4828320939b 0xa544e8c0a11299)))))))) (q (q (q (q (q (q (q (w 0x275625884d493a7 0x1a7a4ebc31109a9 0x4a24ecc1ff035a 0x119437d49db80da) (w 0x277e0b281fe93bb 0x41a32ac6551301 0x34409349e1877a 0x2796186839e93c7)) (q (w 0x279e37c84210da1 0x27a63a284210db5 0x15124f5c82d09f5 0x97c14a49ed90ca) (w 0x1c7c23286ec93df 0x27ce1a4837493e3 0x46a4fac0f50b49 0x27de23a84a106de))) (q (q (w 0x16924fcc3c1131d 0x33c4ed45a581fa 0x27f60b2829493f7 0x224ffc1010245) (w 0x280e0308a0180ca 0xf22502c2dd0529 0x8c0944a078b36 0xf5c5034a09819e)) (q (w 0x1d1a503c407080a 0x137c3ae4a0b93ba 0x21ac23e4a0d8ace 0x2741284a0f893e) (w 0xd144434a1185c2 0x4040924a138696 0x35606a8122942b 0x11f250bc06d03fd)))) (q (q (q (w 0x1d4a50cc3090616 0x28644374a1b9416 0x117c204849e943b 0x26340b481fc943f) (w 0x166c25b84d09443 0x10fc24f4a238b3e 0xe4c1cc830e944b 0x7c01281fc944f)) (q (w 0x14542cb84b49453 0x164419f88b4896b 0xc2c45b45158b1e 0x22d628a857507be) (w 0x36198800d0059 0x70c00685c9027d 0x2792006c07500ee 0x1364299402d8616))) (q (q (w 0xc2c432891480eb 0x70e432849c80ef 0x283a198c39b061d 0x13022e4c49f07c6) (w 0x14191454d8a9a 0x141a04fc3c9013e 0x13cc26848b7833e 0x279634b8568922b)) (q (w 0xbbe177814505e1 0x21ea178c5b30ea5 0x28ae09c85b3053a 0x1e2625487890d5d) (w 0x28b639384170dad 0x28be38b84170da9 0xaa518c0690741 0xae03680cd02ca))))) (q (q (q (q (w 0x28ce20884170db9 0x28cc37384130ea1 0x1cb421086d89467 0x274e06389d2946b) (w 0x21ac24f833b0bf9 0x29412945fd8946 0x13122adc2650ab6 0xc341d04a37862a)) (q (w 0x28ee24e8a398616 0x28d65198a350e6d 0xa3a51ec3490ec9 0xd4422e4a3f84ca) (w 0xcdc44c435188de 0x104c3704a4187fe 0x104c3a74a438e96 0x10c0fc4a458dca))) (q (q (w 0x29261918404948f 0x7f2525c33d005d 0x10f43e34a47948e 0x61c0fe4a4d8612) (w 0x13dc2a04a4f831a 0xffc19b859294a3 0x294e1c28714866f 0x8fa52ac8470945)) (q (w 0xfe41e24a578852 0x29661f1892e878b 0x251a22cc0a308b1 0x2fc46e4947890a) (w 0x29760d6896c94b7 0x18924fec0d313f9 0xce44894625890e 0x229624388a49227)))) (q (q (q (w 0x23d2448c5af1121 0x10bc19b48f58b66 0x24660028918866f 0x1952358c4870d61) (w 0x5045284655803e 0x1df62d4877c94a3 0x1a9a47ec48911f9 0x159450646a78b5e)) (q (w 0x222e2d6888a8acb 0x252a46ac48111a9 0x120c4db494b890a 0x281e2d08a06936f) (w 0x20aa448c4831121 0x120c353482b8b62 0x198624386608d4f 0x186a31fc4850c7d))) (q (q (w 0x16a4298461b8b62 0x283617488028a63 0xc541c3805b06f1 0x7c4754a5f8902) (w 0x29860b2890691d7 0x1de63bc84b11159 0x22fa456c4a90985 0xe1c36748bf8006)) (q (w 0x29961c386b694c7 0xd52533c3090a51 0x16dc094435586ce 0x29a6050825286cf) (w 0x29ae129800502dd 0x2032536c3150eb9 0xa4a537c16702ba 0x299c27d4a71803e)))))) (q (q (q (q (q (w 0x299e07a894c89f7 0x29ce063824d0529 0x4a4148826514d1 0x29d602388d694d3) (w 0x13f253bc513096d 0x1dba27ec4d1120a 0x253253cc75d09b2 0x49253dc0c71216)) (q (w 0x29fe0358a7d81ee 0x1b02540c069024d 0xf6446d4a8388ca 0x139a46dc30b061a) (w 0x13ac2c744e791a2 0x268c0b28008950b 0x2a260668008950f 0xa42054c0a90235))) (q (q (w 0x1352545c58f04ca 0x31c48549cf939e 0x2a3608181249217 0x251c3964a8f80d6) (w 0x1d3e3a78a918e76 0x1d62549c06b024d 0x6b40fc4a95862a 0xd061a08030952f)) (q (w 0x211a54cc0c50521 0x9040a34a9b88ea 0x2a7e1ed8574953b 0x1c2a550c3890d95) (w 0x196c448470b945e 0x58454e8290945f 0x24d43154a9d804a 0x2a962cf84b69547)))) (q (q (q (w 0x29c2553c417128d 0xce42c94a718042 0x9042ba4aa98676 0x13ec2a04aab8496) (w 0x2ab6065829089f7 0x164a557c167051d 0x2652558c58f12a6 0x8dc1404ab381a2)) (q (w 0xacc15b8146956b 0x2ae6251811c956f 0x1c061f480cf0e01 0x18b255dc243051d) (w 0xd2439d4abd89d6 0x17060a885c0957f 0x1dda560c36b073d 0x4b435a4ac38b56))) (q (q (w 0x16ac3c241318262 0x27ce24389f2958b 0xb4a32bc4870cad 0x17d41bb46118c22) (w 0x1f442d345f583d6 0xccc19c87708fa3 0x7a401b89908ee3 0xf7c2bb499183da)) (q (w 0x15de00f812287bf 0xa12563c2090601 0xec0d24235846a 0x164a0d2c2cf05a2) (w 0x10fc2c88ac98bfa 0xcf403d802e9597 0x48c04a80e500f7 0x77a566c0bb024e))))) (q (q (q (q (w 0x1d520efc043007a 0xde41bb83150692 0x1c4c0a88754959f 0x1da2568c1ed0f4a) (w 0x21ea569c5b10b5a 0x291c4d1487b853e 0x2b5e034896a95ab 0x23d2309c61308a5)) (q (w 0x107444a48f5855a 0x2b662a48956912b 0x133e2678333115d 0x7a40f5801102b5) (w 0x2b6e00a815882b7 0x56a3f0c0f50fc1 0x4920adc5bb0bbe 0xd943ca4add80d2))) (q (q (w 0x2b7e0da81fa8f2b 0x241426a898d0641 0x2b8633d8506920b 0x1642571c0f710cd) (w 0xe143c24ae5887e 0x24560af891495cf 0x2ba63da81d30a81 0x128c24f8473144d)) (q (w 0x2bb643a843d15d7 0x2522577c2151361 0xe1c35f49498176 0x2bce469886495e3) (w 0x257257aca270945 0xf342b54af788ca 0x2be62ef85ba879b 0x27b248bc563122d)))) (q (q (q (w 0x239c48649ed89ea 0x2bee1f0811a91cf 0x187257ec2370c1d 0x11943bb4a2f945e) (w 0x131c19484e895ff 0xe5446044c38986 0xdc41874b018a42 0x2c162a188111607)) (q (w 0x124a564cac915c9 0x67c41b441d883a 0x2b9642487c6906f 0x128425184751091) (w 0x153c1e68552960f 0x177434b84ab079b 0x7a2584c5bb0b7a 0x16bc4ad4b0b832e))) (q (q (w 0x2c361ce84a092b7 0x2802582c3dd1609 0x246a500c11f1126 0x246e2a185450a4a) (w 0xcc648d83950661 0x24da587c19f059d 0x23616982cf011a 0xa3c5238a29130d)) (q (w 0x22d249bc167132a 0x154a28ac51504ca 0x291c4134b118952 0x161c1e88568904f) (w 0x23cc28f43d18b06 0x2c4e1ae851e91e7 0xe6e276839b0a89 0x147a276c2091005))))))) (q (q (q (q (q (q (w 0x212c16a4b158d02 0x15c0a4811f01da 0xb560cf87a503d2 0xb52425c0410011) (w 0x20ca16ac5f70b8a 0x5744ab48338692 0x2c66424849e962f 0x2c1a58dc4a10726)) (q (w 0x184258ec47310ca 0xae45654611833e 0x2c8607d8122963f 0x1c1a301c2070c05) (w 0x5240f28b2383fa 0xc0a592c20100ae 0x2ca614d8b278422 0x19a4417c315105d))) (q (q (w 0x7740ea87b49657 0x103c1c087d683ab 0x298c49e41dd8626 0xe14364493d8ede) (w 0xf8c5554b2d870e 0x296652c8590965f 0x2cc635d829d0d69 0x6a4599c21903f5)) (q (w 0x20a412d86d4966b 0x2cde531878484b7 0x2ce60a883150f11 0x1aea59dc05b0d95) (w 0x81c59ec6cd053e 0x223259fc30105fe 0x119c315488d8412 0x23c2da446788d2)))) (q (q (q (w 0x1741b98453089e 0xa5c149408f80be 0xdce0f683030292 0x114a234c4eb0b25) (w 0x1aac3bb864b06b2 0x1e6c3b5435988c6 0x1c1638287629683 0x2d0e15882451531)) (q (w 0x2d162d6820910f5 0x1642276c5b109d9 0x4ec35b4b479556 0xc544534b498266) (w 0x10761c0841c9697 0xc66229831908a1 0x2d3615d856f0b21 0x16cc14f84110b0d))) (q (q (w 0xf741f280e4969f 0x47e032811e96a3 0xbf241dc83b0b25 0x1dd40894b538d46) (w 0x2d5607b88928227 0x51a506c1331419 0x154a15ec2bb057a 0x28325abc237075a)) (q (w 0x61400e4a0d8b66 0x6162b78a84803b 0x2d6607880f30b71 0x24b21d3c3a70c45) (w 0x73c0a3492d8812 0x2d760a888ac96b7 0x1d8a5afc4110f01 0xa4a5b0c727033e))))) (q (q (q (q (w 0x297c3ab4b638182 0x2d9e210872696cb 0x29961c38a8314c9 0x4c436881370d6d) (w 0x1ba4210876e8263 0x2a0e5b386d6826f 0x1ce25b3ca630931 0x2d9a5b4c6e90826)) (q (w 0x104c36f4b67826e 0x1b8c09686f696d7 0x45c1f280aa825b 0x67c3b241118222) (w 0xa40c141178e52 0x205a5b6c6a1120e 0xcd422348178b8e 0x205a19ac401080e))) (q (q (w 0x27c438e444789b2 0x2dbe277854093e3 0x21c601383fb10e1 0x26c205ec0bd10e5) (w 0x5ba105c20b0f26 0x29ac4ab47938052 0x104c38d48738f16 0x29c400449b18dae)) (q (w 0x48c09380f714d7 0x2a32544c8cb1512 0x5ac4d14a8d80c2 0x33446e49a38012) (w 0x278e50189e296e3 0x1b325b9c0ff1299 0x64c1a04b7580b6 0x1ee00d807a8327)))) (q (q (q (w 0x26ba1a0c0c30e01 0x16c457747018912 0x11fe23f8af6935f 0x1e6a545c2b31515) (w 0x120c44a479b8b62 0x1d62d48074912b 0x236a20ec5ab0839 0x1456648db87ae)) (q (w 0x27b618589ec959b 0x2ce2242c485159d 0x121c31a4acf8912 0x1206240893c8c6b) (w 0x2252047c487011d 0x120c20e48958b56 0x120e243895e883b 0x223219cc3391249))) (q (q (w 0x16b4301488d8b62 0x21ee2d6887a8c07 0xc62198c2230661 0xe1c1bb4319890e) (w 0x24f61c38700924b 0x257e47580231309 0x1bd24c2c1d3028d 0x29ec5354aef81de)) (q (w 0x34409181270082 0x2bde53d89a294d7 0xb8259ccae30011 0x21e42224b778456) (w 0x28b438d4b798946 0x2dee07786fa945b 0x29c60668a71024d 0x205a5bec3d708b9)))))) (q (q (q (q (q (w 0x2bec24f4b7f94f2 0x10dc4864afb88e6 0xc5439e4b81893e 0x1c025c1c3f5128e) (w 0x16c3674b8586fa 0x2e261c48700970f 0x2e2e366875b16ea 0x2e3637980ef0e79)) (q (w 0x1c7a5c7c2490011 0x1b7a38dc71b0822 0x1e225c8c72f082e 0x2e4e3b2875d14da) (w 0x1ce227dc4fb1019 0x3aa5c9c76d1726 0x1daa075c4a31496 0x104439c4a4b96fe))) (q (q (w 0x61c4134b7f8ea6 0xa420c3c54109f6 0x279c378482781a2 0x7ec0ca82d293cf) (w 0x2c5e0a18b16972b 0x10400289e111d5 0xf7e1ef856091d7 0x24e41268407099a)) (q (w 0x23ac00483c113a6 0x34409181270082 0x102447248eb94d6 0x27860cf877e91cb) (w 0x1d325a5c4a91695 0x2e5e3b487330822 0x1d125ccc71b0e4d 0xd242fa4b9b88ca)))) (q (q (q (w 0x2e7e1248aac973b 0x2ab2523c15d148d 0x18c56f4ba1849a 0x1fa606587e895bf) (w 0x1ba25d1c3850e01 0x28d45258ba5855a 0x1ac50a4ba78916 0x2ea63ee8124942b)) (q (w 0x21a25d5c1390dad 0x217242dc24b10b6 0x22434c2490196 0x218406888c39186) (w 0x28c4c04bad974e 0x34409381231396 0x49a5d3cba7175a 0x24a25d6c0c11396))) (q (q (w 0x22407c80f10b2 0x2e9c060880f13fe 0x2e9c3f18bac901f 0x299c461480f901e) (w 0x82450686fb0182 0x1c1c5d387290ed6 0xb9c4014859901e 0x1884315813f126a)) (q (w 0xe343ae877d07aa 0x21dc15582a70716 0x2eb23beca4b158a 0x1df409986fb14ce) (w 0x2e9c40788590e52 0x294483477d8ed6 0x201c3ae4859852a 0x101418886ad0cd2))))) (q (q (q (q (w 0x102420088590292 0x2e9c2088739018a 0x203e3b5880f0efa 0x1e7c31b838513e5) (w 0xc442cb87650e8e 0x31420083bd080a 0x1df420484110e72 0x1df63b58ba7101e)) (q (w 0x1ce2407c94d0011 0x230e20484110802 0x1b424ffc09b0011 0x4cc09380f70182) (w 0x299c59c4ba78272 0x2e562e28b94975b 0x259c40b82e709bd 0x171c30c82ad11ea))) (q (q (w 0x1df63be876e91eb 0xe341e582551545 0xbfc43b83590c1e 0x28340778aff08fe) (w 0x171c30c82e908ca 0x17ea12ac79f0ca2 0x2394228435980d6 0xe363cf865110ee)) (q (w 0x57413480df0589 0x2e8449c8295014e 0xb16065824d0782 0x28d40608a0115e1) (w 0x122c56188770822 0x4621e0ca0b000e 0x2b8c59b43cb87ce 0x122c1e089cd146a)))) (q (q (q (w 0xc2c1eb8a488783 0x216c4c083e78792 0x1c2fd835901a2 0x18c4b543c18782) (w 0x216e434800880c7 0x154c19385670479 0xeb41f88085124e 0x1db43ae80090952)) (q (w 0x118423187650e72 0x1e7c3228877158a 0x8f65bf86ad0d1e 0x2c42434c48b04ea) (w 0xb1c43448e5875a 0x216e2cf83c110b6 0xf042cf848b0479 0xbfa11ec275058e))) (q (q (w 0x1db42b28303038e 0x205c3c0861908c6 0x1ec2434c5c710ee 0x1a8e35183030402) (w 0x32c4348409080a 0x5744f58b9f052e 0x8f400480cb1252 0x166c1e0877d10b6)) (q (w 0x29b44a5423d8e8e 0xfd21e0c6450eda 0x2c43d8c947152a 0x1914003885b8306) (w 0x8f439c84110f3e 0x73422686a49253 0x12a445b850b11e6 0x1d943ae82a70556))))))))) (q (q (q (q (q (q (q (q (w 0x1ca408b876d10d2 0x21dc23186ab0cf2 0x1c0688182889b 0x221a494c23d1252) (w 0xfd41f9831b064e 0x263a18dc9470eb2 0x25ae06883e787ce 0x118c18d80b10fdd)) (q (w 0x1e7c43b8ac50c8a 0xce39c84110066 0xca18dc2ab164d 0x1ba2019c92906b2) (w 0x1ca447ac8f5139a 0x21dc23184610822 0x24a63ae87390822 0x23d6231846111e9))) (q (q (w 0x260611e88770e52 0x344461855f10b9 0xce11e80331252 0xce01989810eb9) (w 0x10443ae88f510ed 0x157c1ac87388abf 0xce11e80330e52 0x263a2afc21f148d)) (q (w 0x260606588f58d42 0x191439c894d10b5 0x222c05c485b8f3e 0x5c19387df0b9a) (w 0x216a05cc9471296 0x26040044327847a 0x230a193c033064e 0x1ce4068840516da)))) (q (q (q (w 0x8f419384090822 0x173611e8928864f 0x93435083df1271 0x1734126c0091742) (w 0x216e19384b30066 0xf0620883c10f3d 0xc9e42d8597064d 0x2141be82750171)) (q (w 0x222c4e686e48173 0x118c1be80090172 0x186434d864508c2 0x171c3cf88770f0a) (w 0xcc39c84110efa 0x16f415585868173 0xc0a2b2c5670aca 0x57414b89eb1072))) (q (q (w 0x263c0528859155a 0x1e1430c837d0196 0x2e43be80090b8e 0x1b9611e8033064e) (w 0x2ab426582970d45 0x230c20280a510b2 0x2406586e50812 0x1df4019823d0172)) (q (w 0x173416280088173 0xce01983270172 0x2e610f815d03f1 0x1d1a11ec52312f9) (w 0xfcc39c40338066 0x1fa41ac8008858b 0xd662d08032864f 0x1db408b88350ec9))))) (q (q (q (q (w 0x34416244cb8eba 0xe8c35081830162 0x117c3cf864508ba 0xd0c26542c590ee) (w 0x16743558679058a 0xb161ac87070066 0x1fa40c180c5026d 0xb1420484110e72)) (q (w 0x22a2162c3590066 0x6f42b240a5814a 0xe04110862b030e 0xe8c49383d514c6) (w 0x1d743b284a908ba 0xd7c22f85c70d36 0x16042b28b14830f 0x141428584d7038a))) (q (q (w 0xd7c0c3834306d2 0x12a434d867906fa 0x171c35588770f0a 0x16743ae876d0eca) (w 0xcc1ac82c50a56 0xc9c39c41878efa 0xb140c384090822 0xce01985990066)) (q (w 0x61e01981010fd6 0x104446180d10e71 0xb162268746837b 0x6f439c80a312d5) (w 0x61c38382c50822 0x6f6019877d0a56 0x7fc162c1491725 0xcc02381bd0082)))) (q (q (q (w 0xa320dec00712d6 0x2844348297058a 0xcc0de80090136 0xb1414b8aac858b) (w 0x24050874710d2 0x230a162c1bd0066 0xc9e00489ff0146 0x16dc01981bd058a)) (q (w 0xf043a341bd8066 0xb16003896b0e72 0x122c43b80f51435 0xc9c01982c50012) (w 0x6f42ce8033058a 0x2407b8a0a837b 0x27c44f086f4858b 0x21da193c22b01ee))) (q (q (w 0xb1639c8411058a 0x15842b1878d16bd 0xb14050809b0146 0x6f401987390966) (w 0x934193885c858b 0x1c1c25980ed01a2 0x3b4068838d08ca 0x1d1c24582c50066)) (q (w 0x4da0c3c187037a 0x270459b81471686 0x24023855f00c6 0x6f40c382c50066) (w 0xf7c55640638efa 0x18c05080a31272 0x12cc0de8033058a 0x6f42cb81bd0b32)))))) (q (q (q (q (q (w 0x18e051898e8067 0x1ad20c3c3dd1131 0x219c0dec13b0272 0x253409180090182) (w 0x1045d3424d8066 0x265c42f8008858b 0xc9e1268033058a 0x2d221acc4a912e9)) (q (w 0x26c07a812700d2 0xcc12682c50012 0x9363b78033864e 0x1002162c3b1074d) (w 0x116c2fd43278812 0x144af4369907e 0xe9e2438746871b 0x22821e0c801161d))) (q (q (w 0x2ac08c43df8ada 0xefe06583be8233 0x472226c4a10239 0xba43084487893e) (w 0x1aec37e870900b6 0x1ad2265c6eb0e26 0x33c46e4505825e 0xe9c11f811c8acb)) (q (w 0x2a02226cab9089a 0x122439c45818186 0x4ac09a86b68913 0x1846064893a8b9b) (w 0x1b8a282c5050da1 0x128a350c6c9026a 0x122408e844d0852 0x1a8e10a8896889b)))) (q (q (q (w 0xee42c8824f0ac1 0x26bc363424f8ada 0x1aec4d787148dcb 0x1e3627588fa8dfb) (w 0x13443f4c18114a1 0xffa3f5cabd09d6 0xcec199858d0aae 0x1fec1dc88b28677)) (q (w 0xf8c2b043b98856 0x33c4bb455787b2 0x115c19983fe906b 0x113408e849b109e) (w 0x20e606788ec88af 0xfe622d83f90245 0x117408188390011 0x108c3c783f90fe2))) (q (q (w 0x113408e8457090e 0x219a08ec489074e 0x21ec3b743a78202 0x41c064899287f3) (w 0x33c004444d941e 0x115c3d7830e88af 0xdac226847301ea 0x116e400872888af)) (q (w 0x9f438c448785f6 0x8ac24386190bfe 0x7fc0a3814904e6 0x11c00389c11062) (w 0x9f607b82ef0082 0x3b413e83f90995 0x9f608e839d01ee 0x1c1c243c2070d9d))))) (q (q (q (q (w 0x1412244c20103f6 0x122413e84cb8b9a 0x10402380f7073a 0x1c4a13ec25b0582) (w 0x1c140cf848990f6 0x155c26681ff0e0e 0x200416882d30456 0xc0c30c860d0e52)) (q (w 0x474569859b0b2e 0x1416104876a899b 0x1e3e10081fb0e0e 0x2066400881905f9) (w 0x20e636b812b0dd9 0x133441c880116a5 0x96c13e8ad30f1e 0x2c4068889907fe))) (q (q (w 0x49c3dd83d907ca 0x10450c8a0f0b92 0x165c22b80f7008e 0x47425180ed0b36) (w 0x115e08e85c684fb 0x1d1c08b805b1739 0x133608e87650d9e 0x1d1a2e3c5a90ed5)) (q (w 0x93a3c7c7650906 0x21041ff84c901a2 0xee41ef858d000e 0xc3c2e4844d07b2) (w 0xdac13e833b12c6 0x48a127c59b0946 0x1d1a13ec24f1332 0x12243b7433b96f6)))) (q (q (q (w 0xbec30c85ef0f4a 0x1c9a17dc11d1002 0x47417d870910f6 0x173409786d085f7) (w 0x1b3c12d820705f6 0x30c02b87070772 0x283c2f083a101a2 0x128c4358123024a)) (q (w 0x219c2cd85971432 0x133217dc24f04fa 0xdf44328707107a 0xbec23984a30bc2) (w 0x165c127827d10ce 0x7c202424f8b36 0x17ec20283230046 0x23dc4f9427d81a2))) (q (q (w 0x4741a487f30c02 0xbc409d849685f7 0xbec32c811d0ea6 0x1d4c22f86cf14c6) (w 0x2217dc7470eca 0xbec57188350c22 0x93e12784790b2e 0x120a17dc13b0d8d)) (q (w 0x1fcc30083770d66 0x1c621dcc11d0692 0x14ec42288eb07f2 0x220c58289630402) (w 0x165c24d842b0852 0x1d4c08e824f0b36 0xbfc324848287bf 0x16c440082ad0676))))))) (q (q (q (q (q (q (w 0x1dac3b786e912c6 0x10a4216842b08be 0x165c12787650e8e 0x1bba1efc3df0ea6) (w 0x1bea1fcc6db0256 0x1ba44b1844d8256 0xf7c3a98429085a 0x4e437043df849e)) (q (w 0x1dbc21986e888e7 0x142447982ab0552 0x19dc181878f0596 0xb9c172861f0c02) (w 0x12543f2865f0cb2 0x122608e87650812 0x296c06188150011 0x4e436786e915c6))) (q (q (w 0x1d1c1a484890276 0x14ac58282010eca 0xd5c23c859708be 0xf74245847706d6) (w 0xdae1ef85b3049e 0xe1424983b90cb1 0xdac3b287470ed6 0x93c204859708be)) (q (w 0x1ca408e83df0b66 0x1f1c4b1424f8b36 0xbee17d874a86d7 0x6f436e81350d85) (w 0x1b3c10384cc837b 0x17ca163c2c714c6 0x22721dcc11d02a2 0xe6425143df89ee)))) (q (q (q (w 0x27604e862688ef 0x1dda23cc2b91531 0x299c4f14489823a 0x11ce239874a8993) (w 0x1b021cdc2210735 0x4cc37744cd825e 0x17ce10482fc8b93 0x1dba300c11d1005)) (q (w 0xe9c35a46118b5a 0xe9e095812f0012 0x2408088670b99 0x132a1d3c3a70da2) (w 0xe9c067812700ca 0x54435d43a78b4a 0x5045b746278d8a 0x19e0b480668c93))) (q (q (w 0x8961118225028d 0x128a33bc0f90f79 0x6c400446b3885a 0x61e1ec81868eef) (w 0x1ab23e3c3e310a5 0x47443d46ad823a 0x205609986f49007 0xa423c1c11d0f05)) (q (w 0x61c04f43c5878a 0x2204fc24f1132 0x20d614a89fd0196 0x12621f8c11d07e1) (w 0x47424a4499823a 0x114e08e8452892b 0x113a228c11d08a1 0x47424b444f823a))))) (q (q (q (q (w 0x124e08e8492892f 0xfda1fac11d07e9 0x4741f943f7823a 0x115608e845487e7) (w 0xdda3d3c11d0f4d 0x4741bc4377823a 0xdd608e837486f3 0x21da1bdc11d06f5)) (q (w 0x4743f2483f823a 0x1e8608e87a08fcb 0x1e02420c11d1135 0x4742d34781823a) (w 0x1aae08e86aa8b4f 0x1aba3cfc11d0f3d 0x47400046af823a 0x1dfe08e877e8003))) (q (q (w 0x240202cc11d00b1 0x4744624845823a 0xd3e08e834e90b7 0x25723c2c11d0f09) (w 0x4743c4485f823a 0x21a608e89268f13 0x17d243bc11d1455 0x47430745f5823a)) (q (w 0x184e08e86128c1f 0x2b0a43dc11d1589 0x47441b4897823a 0x226e08e8afe906f) (w 0x19023e8c11d0fa1 0x4743524641823a 0x227608e8a0c8d4b 0x13b2450c11d1689)))) (q (q (q (w 0x47457e44ed823a 0x22ce08e8a4a9153 0x82a223c11d088d 0x4745c1420b823a) (w 0x237608e8924918b 0x205a475c11d16cd 0x4740194817823a 0x1ec608e87b08067)) (q (w 0x2b9a3bec11d0ef9 0x47429748ed823a 0x95608e82548a5f 0x277a08ec11d0499) (w 0x213c04f424d803e 0x1c1a47bc91f013f 0x15c02d890183f6 0x249e32283f4924b))) (q (q (w 0x29b43ae861707e1 0xf161e285608c2f 0x374312807306f5 0x8842e787c30d9e) (w 0xfd438386470c86 0xd24059829d0b82 0x37612283c480e7 0x163429f856d1605)) (q (w 0x131402b897a8ac3 0x1f0c3c3870706f6 0x184c3278195022e 0xcec1a482e90f1e) (w 0xc543b286fb0e52 0x158446684d70eba 0x1db44b185970b36 0x1ce43a388e708be)))))) (q (q (q (q (q (w 0x15841b58a188ac3 0x1cc38c456191ce 0x165c259876501ba 0x10243a3821b028e) (w 0x1ce43ae83150dd2 0x2004077861280e7 0x1d9439481170692 0x1c1c37d85970b36)) (q (w 0x162c37d812b00e6 0x14fc26b84f70b12 0x1ba41b888c1160a 0x10ec21f884912c6) (w 0x239c22f876d0ac2 0x239c3b6824f0e8e 0x77c050810680e7 0xbbc04e81270246))) (q (q (w 0x12cc2ab859b04be 0x164429c853d0b2e 0x15b4469858d0322 0xe5c24d886512c6) (w 0x1ce473876d00e6 0x26b40c481d9028d 0x164c2b7839713da 0x213c21d84f50b1a)) (q (w 0x1ce473876d00e6 0x1cc204ec02102e1 0x1caa06ec349090a 0x12720efc73d0e02) (w 0x7c1c642ef94b2 0x11a41358a9e871b 0x107c31544859162 0x67c2fa441b8836)))) (q (q (q (w 0x1fa4511441f8692 0x1c1a24dc4eb0b3e 0x14e614b8201126e 0x155e1808ac705fe) (w 0x73c1268aa5139d 0x59c4ca893712ae 0x93658284a2839f 0x202a121c2431559)) (q (w 0xd9429a45618196 0xe2c32c8685092e 0x164427a85d686cb 0x118c24b438b8b26) (w 0xfec2c9449786fe 0x170641684f887f7 0x173e1598a3f1509 0x7a22ebc3850931))) (q (q (w 0x764442417782ee 0x1447a41d99182 0x148e29187b48beb 0x139a28ec19f0a39) (w 0x5dc0ad44e782fe 0x187c2fb837282ef 0xa6417282fc86e7 0x65c0ce85b9027e)) (q (w 0x7b40f5814b029e 0x25b2309c61f0bee 0x43c072464f80d6 0x1c53a410f893e) (w 0x20b60cf877e8fd3 0xe1424c87f506f1 0x234e0fa89ce8feb 0x1f4e38087d31149))))) (q (q (q (q (w 0x4a2452c16709a9 0x2bc05348f5938e 0xeb43c140af8786 0x24e61d684549253) (w 0x18444248391160d 0x1d9249dc2f1136a 0xcec25487290b3e 0x29b426b863f0c2e)) (q (w 0x230429f83ad0eba 0x117c11f83710e8e 0x1ce421d840900e6 0x184442483910856) (w 0x128449d82f1136a 0x26d430888490722 0x227c374423f85e2 0x19ac1fb80d90e32))) (q (q (w 0x17542e286050216 0x217c31f86530c9a 0x8fc40086fb0676 0x26d40398747075a) (w 0xbc206cc2f10c22 0x2472085c23f0946 0x1844039853f8a92 0x127c4da82f1047e)) (q (w 0x185e178823f0bab 0x1ba231fc1ed0e0d 0xf9406c80e501b6 0x127c22f896307c6) (w 0x167c1fb87290162 0x16743a383ad0fa6 0xc5438086330c0a 0x13ac27b875d00f6)))) (q (q (q (w 0x184403980570c2e 0xe5c1be8739047e 0xbc44da810b10ca 0x114441083f680f7) (w 0x18c4319864b0c0a 0x22fc514812881b3 0x7f40a382b302e2 0x1c045c3870714ba)) (q (w 0x6442c8853d01b2 0xe741be859f123a 0xf8c4b1845f00f6 0x247c3ae831510ca) (w 0x1d1c1d6823f0a92 0x1ce40858397109e 0xbc430889b500e6 0x1ee178823f093e))) (q (q (w 0xc4418a89510eb9 0x36639c8611136a 0x12a426084d70ba9 0x18cc3348765047e) (w 0x1ec25b80d906f2 0x2e1c30880730a92 0xdf417889b5073a 0xa241b340db8216)) (q (w 0x524409871902ca 0x15c2d081fd0e52 0x18dc4f983790e8e 0x1304337866d0c0e) (w 0x1c1c30b84d70a7a 0x3641be829701b6 0x12dc471875d0952 0x1d9408583970a92)))))))) (q (q (q (q (q (q (q (w 0x18444da807300f6 0x2a1c38c40db85e2 0x117411b81ab01fe 0xd0c3948707028e) (w 0x153c2d08b87124a 0x208c3a3837906ea 0x19b433383ad0c6e 0xf8c2b884c10a9a)) (q (w 0x135c27b853d0ac6 0x36c2c9838b0b22 0x364471875d0952 0xe441be8739047e) (w 0xe743678865072e 0x1cc2a484b70216 0x1d941788611136a 0x247c0c3407b80f6))) (q (q (w 0x1ec49088651222 0x8fc17880730a92 0x127206cc9b50c22 0x1ec49080d911ee) (w 0x18440398549047e 0x1c92039c2f1136a 0x2c3c577407b846e 0x81c36640d98e7e)) (q (w 0x42e51384a081b7 0x1bc42e80a10251 0x1be0638007000a 0x1c220c3c4571211) (w 0x64656887210c82 0x1bc211fc3ad07ed 0xa26039871f0cba 0xbc600280cd120d)))) (q (q (q (w 0x15fa1a1c6870d5d 0xd9e35781870d0e 0xfda1cbc1ad1665 0x8240c343e38c8a) (w 0x37606e837688bb 0x180229ec7cf0d55 0x1f0c357454d80e6 0xece1d985a68ae3)) (q (w 0x15fe1ce824d1619 0x2e022eaca3910a9 0x44a308ca4d12c6 0x99c4aa407980f2) (w 0x185e33d86ae8227 0x2760fd809d03f1 0x18c64e28a5b1751 0x19c2319c07308ad))) (q (q (w 0x9dc261464d82fa 0x194e15187808987 0x199e542895308d1 0xbae17682eb028d) (w 0x1c3438983ad0cad 0x102c207862a8caf 0x19be2b886248cdb 0x19c630c869b1115)) (q (w 0x5c2389c5af0fe9 0x18020b8c1ff1062 0xba42a647cf842a 0x249c3cf47d3825e) (w 0x1f2409147f5862a 0x2086036899c9003 0x131a42fc88707e1 0x27a0a9c4af02a6))))) (q (q (q (q (w 0x222e451809f8856 0x1fd433484091075 0x20ee18a84a90d5a 0x1c9a30bc6170a15) (w 0x8dc3bf489f853e 0x7a610481e89147 0x2ad247bc21f12f1 0xcfc27c45c38b86)) (q (w 0xd5602283549213 0x1d4a48ec29d0505 0x1dd45824925936e 0xc2c19f8b46924f) (w 0x9041258ab109f2 0x13e610d8146867f 0x24ee12080b903f2 0x16445978a3b1555))) (q (q (w 0x51c19f81cf0856 0xa1c49d82410496 0x1d220e7c28b0362 0xf5c2c8433f9012) (w 0x1ad21e3ca9f078e 0x21d458c48098826 0xc5411f487592c6 0xd0e1a18536847f)) (q (w 0x24ea4a5c0cd171d 0x26ac39f493b8362 0xf2c55549538e86 0x13c08843cb965e) (w 0x404060824905da 0x2ac427b81471296 0x44612082870496 0x18143a78131107d)))) (q (q (q (w 0x168450d88670d5a 0x34408080c10162 0x10d4098c24b00e6 0x44608884091296) (w 0x1d3e36287f50d7d 0x1ce43fa87ff07e5 0xd444aac6ad0c0a 0x1024039830f0886)) (q (w 0x40406080b10222 0x34427a8249078e 0x9043338ab11296 0x1542088c24b050e) (w 0x291441d82498ffe 0x1ab434787391486 0x2c4115813100e6 0x16442d085630182))) (q (q (w 0x92c333859f0222 0x252c0688241050e 0xbb402783ca8263 0x1242d08352809f) (w 0x6bc08080610096 0x2cea024c241028e 0x254c38083f7075a 0x9243ac404b862a)) (q (w 0x26ac398404b8096 0x18dc02587f70e6a 0x1ab43cf86050d1e 0x1274383837d0b42) (w 0xc3402780490262 0x16442b18b2f1556 0x51c039859f0222 0x8ac558866709ee)))))) (q (q (q (q (q (w 0x14ac05882410496 0x34414582871276 0x1e7a024c94b0202 0x2da43a9404b80e6) (w 0x13c0398954809f 0xc05884b7139e 0xa2c4a580c101a2 0x18f44d7404f8496)) (q (w 0x1cf436289470223 0x12a436341318eb2 0x1a1c3c389af0982 0x92646283150c86) (w 0x1d0c36581110f61 0x254a088c1310492 0x2312124c551075a 0x1a2c4a043518c8a))) (q (q (w 0x26bc20486850b22 0x1d6436287ff0262 0x6340e741318eae 0x219c14581b103ee) (w 0x17f20c6c94b0202 0xa1c0278ab10b12 0x4420e7c24b0482 0x135c0e785910812)) (q (w 0x40443382411562 0x92c05882871296 0x44441d875e8223 0x2ac426b813100e6) (w 0x252c08088670482 0x92c05882870092 0x18bc31241118456 0x1d9c3658aa1135e)))) (q (q (q (w 0x4c408887610e86 0x2ac426b810110ce 0x2c4143894b0092 0x273c115824b0482) (w 0x252c06884b70006 0x1bfa088c24b0516 0xddc02b805b031a 0x26bc1c486850fe6)) (q (w 0x1ccc39586bf0692 0x2ac426b81110e62 0x904125804f10ce 0x4040688049050e) (w 0x1262d0859f1296 0x24fc2c883db0791 0x2cb44d9874c809f 0x1cc10485368223))) (q (q (w 0x2a1421c82be8263 0x514198856d0ff6 0x2bcc0ec418d8282 0x9061c48378839f) (w 0x24aa0c2c2b30309 0xacc122856f078a 0xa1e05983f48497 0x70a145c0490525)) (q (w 0xa3a198c30f1022 0x13dc2a2428b8516 0x58415b828a86a7 0x2f615880bc82c3) (w 0x2b1a1dfc005077d 0x6ac32743c58b62 0xf1e2d785d68357 0xd92019c5ab0065))))) (q (q (q (q (w 0x16b418d43658b5e 0xf2e00288608637 0x14ba1edc5b10aad 0x71428e44398b66) (w 0x13de2e388b2893b 0xc0212ac13304a9 0x15e4019430180e6 0x111e2d484468067)) (q (w 0x17d228ec5af11d9 0x15e427b40cb8196 0x9562d9825489ef 0x1ed4442818d1385) (w 0x14be05f89da831b 0x1e6c30e865b078d 0x155e05883f28a8b 0xffa2c4c2030c99))) (q (q (w 0x3bc37843ff8ab2 0x16a61ce86ce8ab3 0x120a06ec0dd03bd 0xdf42f8864b0c52) (w 0x1cf20efc41f0f4a 0x1cac36087411712 0x120e53b84d4883f 0x163a2d6c05b0d91)) (q (w 0x2da43c245af9212 0x171e2b88b888b63 0x1e122ebc2070d85 0x16741aa45f194c6) (w 0x9243ff4355896a 0x1c7a124c53d1046 0x2b438c44b59756 0x2b63a9876f0dd2)))) (q (q (q (w 0x17d636b82ad0e4d 0x6060b681810c91 0x1d1a0d6c1ad0139 0x1dac49285fd947a) (w 0x189644f87088c3b 0x18a638a829f0ed1 0x18be3a8851d0ed1 0x13e231ec8030edd)) (q (w 0xc541f844f9843e 0xf743ba894e87e3 0x1bc409786c28c87 0x21242c946499692) (w 0xf761ee87c68c97 0xd4a327c3850e49 0x1c0c3004353843e 0xec0df85d88ccf))) (q (q (w 0x209a0dfc2d1059e 0xcac086468b852e 0x2c1c1cc8874821b 0x13ac321891e8657) (w 0x18e631c83788733 0x61a1a1c0730685 0xd241bb46c980e6 0x3a413480e48d97)) (q (w 0x9a610387d281cb 0x1b6a37fc19f0d49 0xf14314472b853a 0x1d5a39ac07305fe) (w 0x1d9c3a0875f11ca 0xba435247438e66 0x144fc475981de 0x20fc53287848ec3))))))) (q (q (q (q (q (q (w 0x1ec615686d08ecf 0x16ea3e3c5491241 0xa6414d89611616 0x67402e83b88fe7) (w 0x8d605a82348fef 0xdb63da836d1109 0x1ffe36881330db9 0x1ffc09c812b0de1)) (q (w 0x1c8c25487209023 0x20ee2088784904f 0x1282430c19f0f31 0x2ec1e9487592c6) (w 0x2a0456e8ad71376 0x227e068812287a7 0xee435685031655 0x140e18a857106f6))) (q (q (w 0x7f2105c0730415 0x15dc44748b394de 0x924355457781f6 0x1b1447286c68493) (w 0x1c0e381818691db 0x2982484c64507e5 0x8543e94921800a 0x8241b3887a924b)) (q (w 0xccc1ff88f886cf 0xc3c27887cb061e 0xdb421287fb1162 0x85436743ff89d6) (w 0x9c502890689e3 0x29dc24189cf000a 0x1f2e5b587488907 0x8c01388f51231)))) (q (q (q (w 0x1fee0b388a5139e 0xa12452c06d0d3d 0x3b40fc814911be 0x169c30387170402) (w 0x3b456e86cc91f3 0x2ec373492b8e0a 0x243008123026a 0x1806092806d00d6)) (q (w 0x1ac407493b8402 0x7e40fd88f90042 0x1cc495893b0c02 0xb340768705032a) (w 0x5620fdc7270596 0x5a450b41598032 0x29344278b808597 0x11bc572884e8c03))) (q (q (w 0xe04315446f91ce 0x106c41f878508c2 0x11863cf865b092e 0x61e10282a9030d) (w 0x1282154c2070d91 0xd843cb424d849a 0x15060f88540892f 0xa1a382c2a30505)) (q (w 0x112c1ba4287882e 0x76427584ce8897 0x203e12f87d48f2f 0x226a47cc0c11329) (w 0x13ac574492b8266 0x2506196864c9277 0xdaa02ac05515f5 0x91427c4927924e))))) (q (q (q (q (w 0x154a49bcaaf126e 0x16d42f482330756 0x147c479867d0cfe 0x4c0e5817d0a5a) (w 0x7bc3e883290072 0x1e1c2d385f7115a 0xd7435588230d5e 0x1db20e5c4a90c2e)) (q (w 0x166c3b641ef8b32 0xd7610386b48467 0x213a1d5c57113e5 0x1b8228fc24f0ee2) (w 0x85435a45998b2e 0x19fe43583a08bd3 0xdd23b8c9d50ed9 0xfdc20784911426))) (q (q (w 0x191431b83150fea 0xfb4228494b8f3e 0xbdc3e84451891a 0xc5c1bc494f8d4a) (w 0x1234227887d00be 0x254e20784910816 0x254c1fb808708a1 0x252a1f8c31507e2)) (q (w 0x12441f6870100be 0x18dc322865107e2 0x112c24943f18f3e 0xd240a98a128897) (w 0x1f7c2ee808f06f6 0x112c1c0837f091e 0x1abc328865b0f0e 0xc541d283ad0096)))) (q (q (q (w 0x2c4005894a811f 0x1a407a81270012 0x1ffc2d98a7f15ba 0x23a0a9c1bd0dba) (w 0x54c369804b0c6e 0x22047c6dd0b66 0x159457183a593ea 0x23c228c6d90897)) (q (w 0x1b62047c1bd0ffe 0x1a40a981270682 0x54e3ff81bd14fe 0x54c36983f108a1) (w 0x1b743ff85b3011e 0x112c3ff408f837a 0x26845aa4153837a 0x184c17b86a48683))) (q (q (w 0xfc602e819d01e6 0x1146231837f0925 0x16cc1f8859b1755 0x944ea869e87e3) (w 0x3e407a81270012 0xfc43698add00d2 0xc5c1f58451110e 0xebc2d983110626)) (q (w 0x114a189c3ad0eda 0xdd41bd848f006a 0x23f442f43178696 0xdd41c0837f0922) (w 0xd2c1a485988697 0x19441a08313062e 0x1e7c32c86370c8a 0x16cc36a85a708ae)))))) (q (q (q (q (q (w 0x1b7c0de86dd0ffe 0x1b641d6876d011e 0x2dc45d6408f82a6 0x19444a983f282a7) (w 0x1e7c04286370c8a 0x1b6405880650012 0x1b4c2258123024a 0xc4e57185b315ba)) (q (w 0x112c09385570db1 0x1e7c3c18645091a 0x3d400480650b66 0x23c18980ed01ee) (w 0x6f436e87ff02a6 0x3d62cb876c811f 0xc4e18a83870fad 0x1d1218bc5ab0931))) (q (q (w 0xfdc1d686db082e 0x156c200434187ea 0xe062a485a28697 0x2c221d7c81b059d) (w 0x251c39c43eb8d1e 0x142a1f8c4090856 0x1fd20d1c1a3069a 0x1d843b6445180e6)) (q (w 0x115e03985f288a7 0x5ec11b8299037d 0x123610d8a96837f 0x1db2247c05b0c4d) (w 0x152412943bd877a 0x916122876c84a7 0x1db2248c56f0ed9 0x15242b944938962)))) (q (q (q (w 0x142e2a485748963 0x1db225bc549096d 0x15543b645578aba 0xc0e03983028aab) (w 0xf2217ec07305f9 0x1cc24c43c98a92 0x125603984948933 0x161a2adc0730b09)) (q (w 0x1cc2c1455d80e6 0xf0e2a483c28adf 0x14ca29ac0730a69 0x15b43b6453380e6) (w 0xbfe03982fe8adb 0x213229bc0730a6d 0x1cc41f45738a92 0x160e03987a08aeb))) (q (q (w 0x1e022c2c0731081 0x1cc2d3458780e6 0x166603986ac8b2f 0x1aba2cdc0730d55) (w 0x1cc33045a380e6 0x16ae465876c8b4f 0x247a2d9c0730efd 0x152448c45f38a92)) (q (w 0xce62a483388c4f 0x1ac2330c5491225 0x1cc4b3469f80e6 0x60e2a481828d57) (w 0x1e12356c549120d 0x152449746af80e6 0x1b4e039899e8d63 0x116236cc5491305))))) (q (q (q (q (w 0x1cc3c444598a92 0x1dfe2a488b48ec3 0x1db23c0c07310d1 0x1cc24447798ef2) (w 0x1e0e2a48a688913 0x18d2307c0730c1d 0x1cc41b463580e6 0xf4603983d08f0b)) (q (w 0x226a28ac5490a29 0x1cc3e8478980e6 0xb0e03982c28f3f 0x1a92320c0730c81) (w 0x1cc59446a580e6 0x77603981dc8f43 0x2b3a240c0730901 0x1cc45447d180e6))) (q (q (w 0x1fd62a488728faf 0x23aa3ffca890ed9 0x1cc40b483780e6 0x20fe2a48b16902f) (w 0xe323bec0730ef9 0x152442c438d8a92 0xf9e2a483e69083 0x1db208ec0730239)) (q (w 0x1cc1dc424f849e 0x206603988188773 0xbc2242c5490909 0x1cc49442f18a92) (w 0xdce0398372909b 0x642309c0730c25 0x1524177419180e6 0x2be2a480ae85df)))) (q (q (q (w 0x2a7a346c5490d19 0x1cc45148598a92 0x1976039865c90bf 0x185a434c073167d) (w 0x1cc337461780e6 0x1d3e039874e8cdf 0x1db20c2c1850ed9 0x1524558418d831a)) (q (w 0x13e2a4804e90e7 0x16c20e7c1cf0ed9 0x152449f45b180e6 0x17c603985f0910f) (w 0x171a29ec0730a79 0x1cc5a045c780e6 0x92e125876c9137 0x1d9a3a1c5490e85))) (q (q (w 0x1cc333476780e6 0x1d6603987588ccf 0xeca3e7c0730f9d 0x1cc35143b380e6) (w 0x20b6039882c8d47 0x1fda329c0730ca5 0x1cc0c347f780e6 0xe662a48398830f)) (q (w 0x117237fc0730dfd 0x1cc381445d80e6 0x140e03985028e07 0x9221b3c07306cd) (w 0x1182124c54900e6 0x1524490446180e6 0x1fee2a487fa9147 0x1db2454caf30ed9)))))))))) (q (q (q (q (q (q (q (w 0xffc3b6447b88f6 0x120e2a4848287ff 0x24aa2a4ca730ed9 0x24dc3b648b580e6) (w 0x20ee039883a9197 0xeaa0e5c0730395 0x147c3b643ab80e6 0x23ae039894e8a3f)) (q (w 0xc4a2b8c0730ae1 0x2d343b6407380e6 0x18fe35c863e8627 0xd2a35cc7a30e49) (w 0x1f6423c80c50866 0xa450340c58572 0xd2e067800511ea 0xd2a1e4c8db0791))) (q (q (w 0x2e6c3a8434b80da 0x1db609b875288f3 0x1e8e07e834b0fb9 0xd2e2d2834b0011) (w 0x1d4a3ecc29d0765 0x1f762fe86cf11ba 0xd2e1a587a30bc1 0x86610e8219028d)) (q (w 0xc03581b502e1 0x1e8e07b87ee843b 0x8dc513851f121d 0x804018881900fe) (w 0x1fa450e80ed1062 0x2a3456e803f008e 0x4e400486f100d2 0x1ba409585cd053a)))) (q (q (q (w 0x30c064834b1072 0x29fc004451f819e 0x147e06480cf0a3e 0x272a40cc9f51395) (w 0x1ba421684010146 0x1a440c86490b9a 0x147e28f8123024e 0x12541008b950cbd)) (q (w 0x1fbc00447e58fca 0x11c2f047ef93f6 0x20c611b85829033 0x2b82241c1670905) (w 0x6da46dc5a30952 0x1d720dbc1bb1032 0x168c33d85070952 0x14443b281950a2e))) (q (q (w 0x23762fb85969033 0x120e0b388350905 0x7c64d381f11275 0x1572268c54109a1) (w 0x7d43b789cf064e 0x9cc04c80930252 0x288416e82c104b6 0x271204cc2df05b6)) (q (w 0x1a7404c834b11a6 0x7c418684b10b32 0x2426b82dd0906 0x13bc4c2853b1442) (w 0x206425b81b909a2 0x1e440dd85290a4e 0x6da04cc1d30a22 0x144404c823303a6))))) (q (q (q (q (w 0x614259824a8133 0x6de3198618830b 0x6e637a87610de5 0x6ee39187610e41) (w 0x74e3a8847f0df1 0x12a16dc4d91159 0x1a7c38842dd8c8a 0x23e09c808e85bf)) (q (w 0xc9e392851d0e3d 0x11fe38f89f10ae9 0x20b2241c6930799 0x26a440044d1846e) (w 0x149e5718a5b0a23 0x194432d841d0631 0x1b438343198096 0xc3c1b78854883b))) (q (q (w 0x268403c81148a53 0x14a4186842307c2 0x21bc25081250246 0x251a03cc0fb08e2) (w 0x6dc17e411585ba 0xc4e21f831285fb 0xf8626b84eb0df9 0xb3a29dc471049d)) (q (w 0x4cc38f41fb83f6 0x1e1406c45418dda 0x1bf64dd870681b3 0x1c6e393871b08fd) (w 0x1be20e9c1d30e89 0x11e6244883b08f2 0x1a4c33a84c30799 0xa6414d85db0b7a)))) (q (q (q (w 0x5040d4809c8987 0x206610087b48f23 0x2d422acc5590e75 0x39e1f280e7031e) (w 0x63e1408adb04fd 0x23c21f2c411088d 0x4bc37c4835885a 0xa5c36448d38d9a)) (q (w 0x183c12e856a91eb 0x3c611d80f10aa2 0x217a11dc22106d9 0xf5c1e140f381e6) (w 0x2cc08a874684bb 0x1c7c0598ab48787 0x2c41fa43d78e1e 0x51c0b489c887eb))) (q (q (w 0x6cc25b4551800a 0x23f61738b088ad7 0xdca404c8090d85 0xa74154490780b6) (w 0x6f436e870f0d86 0x22c41358146921f 0x9ae10f821b08d2 0xbfa46ac3ad11a9)) (q (w 0x167c25b4913853e 0x1c4e18887129233 0x247e0368919139d 0x1fb417082470f7d) (w 0x1caa490c1f500da 0x2c405d8283022a 0x102412e8009014e 0x1a1c089859107c2)))))) (q (q (q (q (q (w 0x1fb42cc85a30b7e 0x168413687390292 0x29e133826f04c2 0x1bec367812f1225) (w 0x1dbc2cb861f0e32 0x248417182eb014e 0x247c0af8167028e 0x29e036806b00d2)) (q (w 0x57e12d89c50011 0x49416c82cb0fd9 0x9863f6812484bb 0x16fc2b782830e2d) (w 0x22bc26b85990d3a 0x9cc2b184b10616 0x271412380930582 0x49c0af80b10012))) (q (q (w 0x5a40a4859f096e 0x275c1a04093942a 0x1ce42cc86050b42 0x57c05f826082bf) (w 0x49c058859f096e 0x293c4b940938126 0x167c25b8093028e 0x2a02049c0a704ba)) (q (w 0x273c26a8229004e 0x12dc48a81fd134e 0x1c6448e86e882bf 0x238c3c687c68453) (w 0x57c0b4826084bb 0x57e05380930b3e 0x57c0b3856b0ff5 0x183a053c707014e)))) (q (q (q (w 0x104421c415f8456 0x34c4514169853e 0x14d2133c77d04c3 0x1c92136c38f042a) (w 0xf8c025426f88ba 0xb065bf876e84e7 0x15720e9c1d30e4d 0x148427d42d98582)) (q (w 0xf8e4068525101a 0x1e7c2cb848f12fd 0x1ba41e18718891f 0xc244b1890c8787) (w 0x2cc3824309861a 0x14960ca86a48963 0x5141598a9d0515 0x15be2b8837a8ad7))) (q (q (w 0x51a2f1c1c10bc5 0x8ca0b0c56b02c2 0x159c32647059232 0x6b22aec55d0ab6) (w 0x23ec45541ad8282 0x2036095865c8acf 0x2ce2455c1350585 0x186439a48fb96e2)) (q (w 0x200c38c47358c66 0x2466450876e922b 0x1742da491d8e32 0x24743b5405f80be) (w 0x11840c385bc923b 0x248615c8b62923f 0x55a494c34b0e0d 0x5e426e80150752))))) (q (q (q (q (w 0x19cc25784c1098e 0x18ac31085e70cc6 0x55e1a28349062a 0x115401a88450c45) (w 0x103443e8635089e 0x1cba01ac3ad082a 0xe1c40443a98f96 0xc5a206c5b10be2)) (q (w 0xb42b943178822 0x104c24c4415910a 0x12be55d8ad8889f 0x2172263c6b90765) (w 0x9ec1fb45e783c2 0x23743d243f78ec2 0xdf410080828c47 0x18d6365875e8107))) (q (q (w 0x12522a4c1670a91 0x22aa096c79d025a 0x233c3074673853a 0x2176355891e8f97) (w 0x239a047c48b011d 0x6040b9487d963a 0x24e1a5809282e7 0x1be20c0c16b0d59)) (q (w 0xacc1fd47b18f62 0x85459e43fb9516 0x165c30f854d05fe 0x1dd63ba8b7c9157) (w 0x229230ec5710c39 0x22960b280030466 0x2376103805b03d5 0x1d1c3ac81530df5)))) (q (q (q (w 0x17dc46e86cf0e52 0x8cc08b81ef0b2e 0x173a452c8a50e0e 0x1e1c2d145cf82ce) (w 0xb8c1d948ad915a 0x24ae14b83b2923f 0x24be39c8b6900e5 0x24de39c86e90166)) (q (w 0x2410e81030bf9 0x26ec09381250176 0xdd402b8a5f0e0e 0x12e41c385710e02) (w 0x24dc13a8739062a 0x1f9c2cf85fc926f 0x15c4380837500ae 0x1f9e39c8315070e))) (q (q (w 0xae44b78103150d 0x1abc3b78b690252 0x24ee39c85fd1076 0x116c0b2852503fd) (w 0x3fc08180fb0012 0x3fe394812901da 0xc1c0ab869301e1 0x103c20583ed0002)) (q (w 0x1abc33687870d1e 0xd142d185991076 0x1c1c02b80ff0e8e 0x15c452f870106ea) (w 0xe1c05887e70e52 0x24dc38c8739062a 0xd3c27f893a81e3 0x2114509870700ae))))))) (q (w 0x297c380805906ea 0x102c2b8848904e6 0x24bc0ee80730182 0xc5449b871901e2) (w 0x2cc3870e72 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15090940898555117887506),(6,3033022500816123363345640462213086264139325454),(14,126455515504777),(21,891813343278465159),(22,123159598211216),(25,1035928528602734689),(26,57495885442121480643095490468843241478),(36,1121499123834839191),(37,428),(39,9187460449436949430387),(42,557137400505433956080138977418),(44,963826951615938577),(47,213858165866511),(49,8486470633048497086598),(51,1040428282691068039),(55,1035928531287302288),(58,13577348635934797389872),(59,1085496168560730313),(60,8302021240796919079064),(61,8855274888140710928435),(65,653098920910135345),(70,6368958884011645846577117779017768),(71,83569394016289),(72,34457448261756137867935784),(73,614088081851533396103169728558),(75,116560246309013),(76,1941675),(78,8486322025807343861928),(79,9187514500331542864072),(82,116010826260627),(83,8523359635189950996526),(84,8117414168678488023180),(86,13873068559294688067700),(87,296761785104262134830914751935056557793395),(92,1085468127255675049),(94,100617461899411),(98,1121514517198987417),(101,1035946124077547667),(106,7896026203352466604166),(108,6369256037377222894484793686614043),(109,1116971880478548015),(110,100953940049995807582715918),(114,972877035583225992),(115,547234787217611050929297162374),(117,557138306461838821665126088838),(121,4243160996958571937803),(122,1925234),(133,123709823811729),(134,47189460052425859396275059923991371802),(135,68010047157495888950247560),(136,131956428898385),(137,136904768463029),(138,517963990832963606),(139,128655343083563),(140,4462655056206179551408873255616652),(142,1117019163707097185),(143,84672462856327),(150,871582331249567652529100824664),(152,1657386792259289135),(155,136349643186265),(159,222104838832168),(169,12282208401),(172,10847144921538958262311),(173,6125540256393235927987932551790632),(175,98410317701146),(176,1121499123834781831),(180,4464621025927757226016),(184,8486322025257252274310),(185,8892384585908045013126),(187,6125540257300004097690147737665578),(188,891425031574052344718489616454),(192,69822329095781459772366963),(193,569508639874179046496250413171),(194,75264524655616365983866994),(195,25841274978329),(198,616566985978867816384903127154),(199,767611684168065468537604784168),(200,747786514375157185341655736334),(201,128103306305670),(209,1630361895557357579),(210,777516413555760094553181634604),(213,132502896615563),(214,8671005642625155195053),(217,1058448728514674830),(219,321),(220,70730646652354481600380956),(221,70730646787462470421659686),(222,123155504037921),(223,6368961373794408245402899765927982),(225,1085491220020134100),(228,86322065784966),(229,284759156212289103443089768486),(231,9187564043226246914162),(232,103915594293390),(233,856729468851422489244722987090),(234,1121528813870096557),(236,1121528813870252205),(237,8265118744350733107257),(239,557105359801668975219615940622),(244,1360149213027319846),(247,1794162),(248,75264524655623515695079595),(253,6369290704535133238451958136061979),(261,62129386676241),(267,33851841631294956146851856),(268,98967926202513),(270,1058472368484507787),(274,132503232192657),(276,1396215950243840022),(281,1532018),(282,11437373171306787553299),(285,9187564043224904753297),(286,9150670557278186627245),(287,12618090917005437362198),(288,1504264402646474766),(289,968375087236817043),(290,100617462112370),(292,70730646931578211273465906),(293,9187496482082192269426),(294,132506252345520),(295,121510666362994),(296,56826413423925238221193362),(297,837768498751094899),(298,508960090314203165),(301,136351656902713),(302,9187564043226314358899),(304,7932937721842857205875),(307,5030631862445638813233890301206625),(308,32438747373585),(309,9187564043225642967215),(310,1657386792527863825),(311,8855274856800871374880),(313,47834259308566),(318,8486475169636829028506),(323,12618117929805699014681),(324,96722330548270654896406560),(325,1121499123901980838),(340,30789479956497),(350,136901614207129),(352,136354475982937),(353,1441182670238515217),(354,34759827421229969580310534),(355,8634058090386184167471),(357,127005338452103),(362,130872972157213357795311663),(364,113648177637759674756169784),(365,108203325485551235583762470),(366,343),(367,69519949760647998655356982),(373,103916399558813),(375,75263934278735716830085235),(376,837770147146031219),(381,1053965467771551777),(382,4026990640),(383,175925887434784),(384,175925887369248),(385,175925618933792),(387,220457719136328),(388,132506252320925),(393,1121520014421336178),(395,12987052816778589241376),(396,36574249231379233228668934),(397,1441218403963764753),(398,1121523315238314134),(403,8855446063957603205152),(405,136904298438801),(408,8892344074404670046384),(410,74961665925842512922214550),(411,1121514518809747640),(412,136903225057395),(413,119857236893723),(415,8634112177563386011744),(416,846825948315481241548315213846),(417,62129386946608),(421,14429937839),(424,129665780637790831972638742),(425,1121528812326477993),(426,8707921675161204768911),(428,13355960682153648021546),(430,684626311486234648),(433,648596970684858415),(434,15200626076826045120544),(435,4464621025927287398432),(436,8080642278821190549639),(437,1085491220087242909),(438,1121528813870227632),(441,130872972157180921396854798),(443,183623811153934),(444,183623811121166),(445,183623408467982),(448,128657491705971),(453,9187564034978970435768),(454,981902925864427635),(459,1058442131310518414),(460,9187564043225978699891),(461,1085494517279613073),(466,118208037208198),(467,968376734692081697),(468,8486511197880870289497),(469,58829979648070),(471,6368825186185023938097789209231366),(473,4026990624),(474,916177787583101432530488442964),(476,463901001343385614),(478,120410953375858),(479,1035948325248360595),(480,11585257898659300130863),(481,8043600154840147886167),(482,1441214007192444960),(483,1585329197751664672),(484,72543851193611646823170163),(485,126456119541907),(486,112443752355270242096021554),(488,113652751966364216383176756),(489,132502896451729),(491,6288101630491383426676629151612953),(493,11806956639300933353504),(494,9187559539076595622088),(495,1121528812863414441),(496,111230362932560310414999606),(497,9150670554527729844392),(498,4464621029226963460152),(499,69521278376613707965841523),(501,8539191583507310222807736428888104),(504,103372345069028722682322966),(505,1540279456911474710),(506,1540314091594899526),(507,6936868843000473018281953585455155),(508,981870490875019297),(509,9187523502031762809013),(511,9187564043225575850098),(518,67707741789509096179425312),(522,5050916748534422431190988493029491),(525,1837521980254421017),(526,9597673518),(527,827016490278295077665666449422),(530,136903762043084),(540,4464621025927824343072),(542,123709622419609),(544,136903761952921),(547,544997684231733304),(549,14429692049),(550,10469253145),(551,12986944724889504055321),(552,56630755123222),(553,1035946121862733938),(554,1558295504352788506),(555,1441214007192518703),(556,121510196109427),(557,12483526717),(558,62126165450784),(560,1837521980388278297),(563,1837521980522823709),(564,1121528813870317752),(565,3431499767861029175324),(567,136905372737755),(569,1053965468308422689),(571,123709555286161),(572,614085967374930066595136536608),(573,986407080079573106),(575,67707889516590669651984416),(576,12987624799770459693088),(577,120906233092572646318964786),(578,9187564043225643245683),(579,9664077871),(580,53332488618016),(582,1085496714558021798),(583,8486322008206633984042),(584,136905640812658),(585,129208120270962),(586,1585320401323098144),(587,4021867634162894471208),(588,1585320401054597152),(589,1121528813870080169),(590,13429720619805338624043),(599,6863017558367844589683),(600,11437526309087280939033),(602,1008908581313396769),(603,15705333875),(609,61484056204830836598152633370943086636),(611,8855274910680699306016),(612,118209782194321),(613,85772108693537),(614,981863889644036125),(615,1044962122311319761),(616,4243233054552609906714),(623,36573880323514957748928556),(627,36271648864101102483046444),(630,62126433886240),(632,9664602161),(635,1080990362527006776),(636,132503232192687),(637,74962293200719305290121384),(638,9150666051479267508390),(641,3948067150367910387726),(642,16106528815),(645,134704402956403),(648,86321931567238),(650,75264487744095128089059443),(654,62128917250080),(655,118209244487713),(657,9187564045425672847533),(659,10537345169),(660,66498742439654141279289496),(663,96217603448967),(664,7464226349789387355817909219360840),(665,1657386792527921200),(666,1657386792527724592),(667,1657386792259289136),(668,1040432123062132782),(669,1013431426622922866),(670,63779392602162),(671,1121523865396904051),(672,1008908581581832225),(674,4169401058204483706912),(676,1040432130981781618),(678,4026925088),(680,8892371074009718390919),(682,16443531378),(683,15235178610),(684,8265123215508995792923),(685,1693419988130136120),(686,62476170258213150600719049684406378540),(687,1085468127255666827),(688,972895731307700371),(690,14429593735),(691,9187523510829668024489),(693,1121499123834855559),(694,136905641074802),(695,4966629390),(697,1121523865061326963),(698,53332488683552),(699,14698127495),(703,132506252083345),(704,118209245290641),(705,30790016974870),(706,544983387359035417),(707,66528238829624),(708,33853797224871843798065199),(714,1121523865061097589),(715,432),(716,420),(717,416),(721,424),(722,14429937811),(723,58830046847058),(724,132506252353552),(725,101167351881842),(726,1080943082922696719),(727,75264635363109005356892328),(728,963853889651212320),(729,32438948806682),(730,213856219643910),(731,14698111110),(732,222652312666118),(733,213308745809960),(734,224853617901608),(735,3449143),(736,8855486620552029077654),(737,12654984380961251581974),(738,3547451),(739,508963388580306958),(740,981870487184031777),(741,3514641),(742,85771570913305),(743,9187564043223428407471),(745,3514653),(746,594277717488507509180875276428),(747,1008885487811043375),(748,32038452888361113923944458),(749,220455571390504),(750,3187043),(751,3186983),(752,11745312907),(753,32038784983802034270830602),(755,8486326530504804843567),(756,684626315781218328),(757,127008090284167),(759,3383599),(760,79171347480608),(761,9187564043225978830963),(762,1116994972370288697),(763,3547439),(764,9187564044322335940742),(765,118209782169742),(766,15705260107),(767,3383607),(768,132506252435609),(769,11806461172968749006865),(770,3449175),(771,3547447),(772,36269877760486248263516184),(773,3350841),(774,3383611),(775,32989308665882),(776,132506251927705),(777,130868396936808676827742222),(778,129204361674891),(779,58830449360938),(781,36574175471422334782791712),(782,1080992568463540238),(783,3547457),(784,222656742391880),(785,481917598943272974),(786,1116994974383554617),(787,1040433780785995891),(788,1117024661197946937),(789,224306009833544),(790,8560329705972183711912),(791,9150666047623862616096),(792,102814606041230),(793,413),(794,100954161428880808236154894),(795,3514703),(796,237499880882190),(797,3187027),(798,136343133224992),(799,11142617126028152455182),(800,463901001410535438),(801,1085495068377948360),(802,3514711),(804,123155772473377),(805,1121523865665241272),(806,33853797224871843798065196),(807,1080966171660525626),(808,3514715),(809,544999332492271641),(810,968389380887666823),(811,856725237389530740534217719834),(813,3514721),(814,1441184320109936669),(816,981902930294153331),(819,1080959577744703520),(820,3449191),(821,11585073225236054728730),(822,1837521980254511180),(823,481941791085092944),(824,124528251687765581851000857),(825,1441182120482643985),(827,118210050629785),(828,3416427),(829,3481963),(831,8855450584058026328208),(833,7896026202252887867535),(835,3481969),(836,1085494518957400233),(837,118209782366265),(838,1103481976277581939),(839,3449203),(844,8486331036855090684078),(846,3449209),(847,517970588104065111),(848,1080947483117223969),(849,202317723697169),(850,32989308600346),(851,62128917282904),(852,833263249520951440),(853,1441184319908610073),(854,6863013045421294633075),(855,53332220182560),(856,134704403030131),(857,123709488234649),(860,1080966175620202557),(868,3758489632),(869,1504261105521393678),(873,1441184319573041169),(876,569508639874179046496250486899),(882,13577857559735456055400),(894,10268762158),(895,481918149437284378),(896,1504258906229702670),(897,1080959577744670752),(898,1859771),(901,9150548930945954291766),(905,7342313101426514198542),(909,614085967375191324306421792800),(917,981868287690743863),(922,9150666024530091565088),(929,7505085835300621971024521898885170),(935,8486466123397393989648),(940,50031738830877),(944,517972787932479526),(947,8043483056850581782560),(950,136354475475033),(952,1058472919313989746),(953,12322934004627232448586),(954,8080651302515938771098),(955,842269349062525062),(956,8671014676764995158130),(957,119311441690777),(958,9150666050926625734753),(959,75264487744095128156168307),(960,63779392733266),(961,74053569468954403721560179),(962,481918149437308975),(963,3481959),(964,436899197002973213),(965,8486331036855090659496),(966,9187564043226314383574),(967,1558374128561127450),(968,8486344547104082747565),(969,1035937327380496551),(970,4021867640762111950892),(971,9187564043226314358957),(972,11142297321521979711530),(973,1441214006924009504),(974,8855419025868775497821),(975,26391433527334),(976,1441182120080048145),(977,96217804750987),(978,11142315338119512449038),(979,124523824041332732282142752),(980,1396182408629731366),(981,132506722082992),(982,109962371203209),(983,118211527385238),(984,1116978479695863836),(985,2629947),(986,1121528814205984944),(987,1044962122311065775),(988,1121523864993988761),(989,14429659278),(990,14429667481),(991,80273946492974),(992,2892097),(993,3481935),(994,9187577554574884929689),(995,1121528812863561843),(996,10537361542),(997,6752183903911110189082),(998,3481903),(999,62126433763345),(1000,4243233078744013266991),(1001,32438814482449),(1002,1040432131183337622),(1003,517946946456313882),(1004,32989040082969),(1005,1117015865104793657),(1006,12323479006710718398478),(1007,213310893555784),(1008,10537345171),(1009,12550611091),(1010,3549773284930045095102916887576602),(1012,96768768565387),(1013,75264524655623515695136942),(1014,12550627462),(1015,968370137488081042),(1016,14698602643),(1017,117276946601783268303298598),(1018,569508639911113083534869594227),(1019,463903200903553035),(1020,1085494517078286505),(1021,8523413693229625106547),(1022,1040432130981970062),(1023,828762947287335026),(1024,10537320582),(1025,66524144861216),(1026,1035930179346415677),(1027,13208413754460270542886),(1028,8264825971336050040848),(1029,972895731307430035),(1030,1441184320109912089),(1031,8523229028602338467990),(1032,123155772538913),(1033,11437499272096421175334),(1034,1053928081825996833),(1035,66527433523256),(1036,1121528814205984817),(1037,17833685210871661313736710),(1038,1918659564040838266886),(1039,32340684347767820887670790),(1040,14429839495),(1041,3416435),(1042,132506990542897),(1043,8634112156672665083962),(1044,136349642858551),(1045,11806425144171730042905),(1046,481917599077490714),(1047,13208332681419566800943),(1048,517946396499173398),(1049,13355929156955450859567),(1050,123709488251033),(1051,12987624804171660402720),(1052,837755302798901281),(1053,544988887064903712),(1054,131951059410991),(1055,6863017558368448749683),(1056,7785363769252576936051),(1057,1360113478899384337),(1058,183624683593798),(1059,123709622509772),(1060,136904298930380),(1061,85221950218374),(1062,517964540790104090),(1063,123709890977992),(1064,136903694032953),(1065,9187577558973267247304),(1066,8117522241875204046988),(1067,1914056233065988110),(1068,134704335847539),(1069,12323397936965328486480),(1070,792310944951342190327555686425),(1071,517946396431958042),(1072,91277847448039477437923375),(1073,123709555384531),(1074,132506252378321),(1075,10335953035),(1076,96723215973965194959642656),(1077,15101264077),(1078,1117016417008984216),(1079,15101296841),(1080,14564253847),(1081,1121523862913581171),(1082,123709018407069),(1083,53330005327897),(1084,15101239504),(1085,544988887132012576),(1086,136905372737693),(1087,127007620407462),(1088,1121520016703504534),(1089,1085496168627806416),(1090,1121528813870252208),(1091,981904029939548275),(1092,132502963167313),(1093,9187514500331140153544),(1094,1657386792527863855),(1095,14698127502),(1096,1585329197751697440),(1097,84672462856331),(1098,1585333595798052896),(1099,544988887400448032),(1100,1035946675981140168),(1101,1441283825912373280),(1102,53330273763357),(1103,14429905050),(1104,544997681010171936),(1105,6863013050369096867955),(1106,128655142477938),(1107,13208413754460270772294),(1108,9187564043226247209074),(1109,9150404794864540024864),(1110,517972787999858726),(1111,1044962122311319752),(1112,1121530463808970968),(1113,74962293209700666021634190),(1114,53332421509149),(1115,13355929156955920621615),(1116,614085967264501865862003212471),(1117,1630361895557636173),(1118,1121530461929537689),(1119,981886983818403975),(1120,1121528814205984976),(1121,945838393240854617),(1122,103371644061172647422779414),(1123,136905573990457),(1124,1228815),(1125,8892371076209278574706),(1126,9187564044875917402320),(1127,100615380738099),(1128,198465338834984),(1129,1116978479159509025),(1130,103367400765086945107173401),(1131,792729753094414482),(1132,1666466560019808338),(1133,517973337956999210),(1134,166029410254865),(1135,1261591),(1136,221207),(1137,9187564043226314358984),(1138,111829881547431942942285874),(1139,136905372737756),(1140,66498742345067553988214924),(1141,2176927492972508094490),(1142,7505070978808051422927532427984912),(1143,118761684885575),(1144,118761685926041),(1145,4132561606655254822952),(1146,12415533088),(1147,1085494515534741673),(1148,1040432681274695833),(1149,100615851229329),(1150,61479228978963046655519744161149763624),(1151,972895730301067417),(1152,96768432914478),(1153,14698373270),(1154,1040455773099180175),(1155,130872972157180921396854801),(1156,1932092624492707862),(1157,101167351947411),(1158,132506252443860),(1159,8264961083726608728111),(1160,132506252443863),(1161,1441218405239021600),(1162,100063678693408),(1163,1666466566462398514),(1164,1116954833686224928),(1165,9187564032779745624237),(1166,1117024661197414432),(1167,12684034080),(1168,136901479940249),(1169,9187564045425740357849),(1170,62126366629905),(1171,1085491220086915229),(1172,14429937710),(1173,12415631392),(1174,968382781602865235),(1176,1085496168560664777),(1177,112443752355270242096283730),(1178,224857711607857),(1180,12765664862997775466522),(1182,12322888965331752198158),(1184,33853797224876791600390188),(1185,1121523315305160857),(1186,1121530463137489065),(1187,12618090910408166268950),(1188,86321931640974),(1190,12282183827),(1192,1121528813870399686),(1196,12282175630),(1197,1657386792259428400),(1201,123709890822301),(1202,1639371844329545772),(1204,222104838873135),(1206,1085463729074946190),(1208,1085463728604979342),(1219,98416425255046),(1220,8633913992245169840270),(1221,120406926311558),(1222,127008760782983),(1223,1035946125889290374),(1224,6125438744705404038538038238920710),(1226,1040432681274695830),(1227,12282159242),(1228,14429642890),(1229,8523413684433464967302),(1232,963870386017198219),(1233,1040432681274458250),(1234,8486511180284925698087),(1235,1121528813870399654),(1236,10268893322),(1239,202317723664401),(1240,7896044216647773003834),(1244,11745280135),(1246,14698094739),(1247,102816149790859),(1252,1085463729074913426),(1254,12282183833),(1255,1040455773099180166),(1256,12282388627),(1257,12282282131),(1260,6862977020473640075402),(1262,85768417288283),(1265,118209782104209),(1266,1837532977048485940),(1267,9150593952648576835612),(1268,9150566928848098377817),(1271,833266548525547670),(1273,1504261105521393734),(1274,14429692051),(1275,1013422628717961364),(1277,118209245298823),(1278,968374537145409671),(1281,9799082127),(1283,968382784086392978),(1284,118210855911559),(1285,119857237205085),(1287,1013429777423040668),(1288,56826413423925238221193367),(1292,121510666248348),(1293,123159933321309),(1294,123709689503900),(1295,15100256345),(1298,136904298954905),(1299,123709286916241),(1300,96768768532615),(1302,9150548933144977547322),(1303,1445717609303212064),(1304,8855378519866314449039),(1305,1117015863091470423),(1306,1117015867252736089),(1307,1612345848116207654),(1308,131955691233424),(1310,15704219723),(1312,1049465171511795922),(1318,132506252288153),(1321,1080963972637270070),(1322,123709488234700),(1323,1013431426891849943),(1325,10268844167),(1329,9664471121),(1331,12282208403),(1333,14429913271),(1334,15435751495),(1336,12349530247),(1340,136354877808745),(1341,12349530259),(1342,10537255051),(1343,11745337483),(1344,11745280145),(1345,9150422813660022513722),(1346,1121530463808970936),(1347,828762948495360138),(1349,1121523862846480534),(1350,14698029195),(1351,14698274955),(1352,846818694760842776950768074774),(1353,11745280139),(1357,1013431426757615773),(1363,103367622207080622914215958),(1364,136903225057464),(1369,1040449723772100783),(1370,11437499272096421175318),(1371,136901614297260),(1375,1008926170479853643),(1376,1008927826593251472),(1380,1121520016770400409),(1381,136904298659993),(1382,972892429752672403),(1386,828762948562706598),(1387,132502896590993),(1390,11745312913),(1391,1058442681200550027),(1393,10537279627),(1397,123709554925713),(1398,123705595469969),(1402,123709555376273),(1403,127005942538378),(1404,162181455118376),(1405,1013427026764472460),(1408,9187564045425673085073),(1411,136904298856605),(1412,7504788693721075031186426613301288),(1414,132506252443793),(1417,1639371844329496620),(1421,136904298954897),(1423,136904298651801),(1424,14698127510),(1425,96768164479022),(1426,3288653839),(1432,819738704729284624),(1434,842269349196734606),(1444,85771571437601),(1445,108203325485551235583762519),(1447,13872496536165609562167),(1451,111829881506892948957519927),(1452,1824007880823758854),(1453,98967926169768),(1454,108203104088588605979025455),(1456,9150639005135377129515),(1458,827016490277817631779909394449),(1460,117657945514073),(1464,12282110087),(1465,14698340499),(1466,1116971880478531599),(1467,846779545692618803),(1468,9150598488137800417432),(1474,1504317181419773966),(1477,827018908129600988872463540271),(1478,8486484144393913065499),(1479,842273747645841542),(1480,8486466127797655748697),(1483,9150666047630171045977),(1484,9150593984536695742522),(1489,12322934004627232448526),(1490,10201538617),(1494,100615851221126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc00088450cd9 0x152c4844001816a 0x2cc32985830096 0x152c14040738546) (w 0x1efa078c29f0ab6 0x116a07fc70700da 0x17840abc10101ee 0x15320eec00905fa)) (q (w 0x2a4c06086e90256 0x8040ab80f70df6 0xc4c3b742a38fd2 0xa7c13c82770452) (w 0x77430785bf0ea6 0x1b3c10c8599113a 0xc0ab87d70fa6 0x40439480ed000e))) (q (q (w 0xa8c38c80f70df6 0xc0a0eec7e90402 0x298c09d84990f82 0x9ac20a421980e2) (w 0x31c229422989d6 0x9e610081ec84ef 0x3d400f859f1145 0xa4c0c481468547)) (q (w 0xc4ec89ef03fa 0xa8c0d9829302ca 0xab43b741b382ca 0x3340d942a38dd2) (w 0xb3c01d82d08367 0x2ad417a82ce8077 0x16642cb85bf0b8a 0x72c46d4313846e)))) (q (q (q (w 0xd1618a856e8397 0x139a03dc07b0e29 0xc0c1e38259065e 0xcbe30c86590602) (w 0xd3e1b684251161 0x244a1bac80f1329 0x12221f6c66b0f66 0x18dc1bf837706b6)) (q (w 0x734197435b8096 0x1c1a1bfc5370a6a 0x5d410b4397872e 0x200c3d482e505ce) (w 0x219c00443ef9226 0x108c54d8854882b 0x65c0ce881a88a7 0x165c2e282d10d4a))) (q (q (w 0x258c330853a85a3 0x139e05882828933 0x14963a586230e3d 0x1d4a087c42d021d) (w 0x19429dc6cf0276 0x48c00d810f0a97 0x10b42a5410f819e 0x6c067810f01ca)) (q (w 0x1014443840681cb 0x1b1409d8748821f 0x33c07281268a97 0x205c09a86cc81cb) (w 0x1ba421584d704b6 0x19401081bd09a6 0x17ac20480e5024e 0x189a269c0cf063e))))) (q (q (q (q (w 0x1408784d30b42 0xe9a269c31f019e 0x394067812301f2 0x1b040ef86c6874f) (w 0x1c1c41e81350d7a 0x15c03686e91222 0x159409381bd049e 0x3b41d380e5019e)) (q (w 0x101c1de80f503bf 0x48c26980cf063e 0x116409143a7819e 0xef60678403093e) (w 0x1952201c59d0719 0x15c06781911082 0x240c03687070042 0x33c4278911107a))) (q (q (w 0x100c2cb85f70852 0x8c1de806d0e0e 0xe9c0728065037a 0x1b60678127071a) (w 0x33c07a81df0245 0x1b603681ef00da 0x7f40ff818916b5 0x11c403c849e81cb)) (q (w 0x11b451385cc80f3 0x626374849f0946 0x108c52b810b0995 0x30c06880790312) (w 0x1e603685b70246 0x42e3f8806d0011 0x6f20c4c0c31641 0x1e40858189151a)))) (q (q (q (w 0x48403080088217 0x42c40886490186 0x16dc03c87f100da 0x116c3eb407980da) (w 0x7b20c4c0ed0217 0x18dc2fb83790106 0x51c029804b0b2e 0x5240b180e10622)) (q (w 0x274c53d83cb1172 0x15040c48719017a 0x15c0618a810e0e 0x10c43bd84270866) (w 0x1e408380a311e2 0x2052029c8110c92 0x12c31b837b0692 0x14c07a84070622))) (q (q (w 0x28c40880c300ae 0x49c03c85c9020e 0x48c3a988110186 0x49a029c8110186) (w 0x30c324805300c2 0x20e22580539022 0x2205ec06d1001 0xc2070c8f10776)) (q (w 0xc603f80810316 0x2f20c4c06d0749 0x14c04181bd0186 0x211c24c849e80a7) (w 0x1ebc1ec830e8107 0x20c26580c3106a 0x1af205ec847093e 0x144229418b826a)))))) (q (q (q (q (q (w 0x1294004842d01ee 0x146036847513ea 0x646251842d0995 0x1460c8805114a9) (w 0x6463de89110ba9 0xf40c884750179 0x1440c480f714fa 0x41c051883480a3)) (q (w 0x30c3dd81230082 0x14c03c80510996 0x1b40708a2680a3 0x1e621684a3085a) (w 0x113205ecad70e0d 0x1ba425184a11536 0x324405407980f2 0x211c0368a270012))) (q (q (w 0x14402980790726 0x278c28f871880f3 0x82417e40e1800e 0x1c64095829d0dee) (w 0x2b8c22d86e9073a 0x384383800713c6 0x386029805100f2 0x211c070886311e1)) (q (w 0x1440298393144e 0x211c026803081c3 0x1b435984a30852 0x14403c80e100c2) (w 0xbd4418404d80a6 0x7dc38340518fae 0x1c1a03cc20100a7 0xb8c5bb40e18442)))) (q (q (q (w 0x1c6405882fd0b06 0xa74026812301a2 0x1ba409180d10e32 0x48c41e80430186) (w 0x1c1c0808867024a 0x220c4c04d0696 0x646036804d0b4a 0x20c52a41898312)) (q (w 0x30c26583090b42 0x64408088670246 0x48a041c04d0312 0x1b440880c30fda) (w 0x6f2036c083009a 0x20c03686770896 0x186442e404d809a 0x149c37a406d8c66))) (q (q (w 0x122c23982fb0266 0x11ec204851c8107 0x1abc44488168313 0x77e30382808323) (w 0x1a542b482570b05 0x4c3b041f78c42 0x86c38340138022 0x6a60d4870683fb)) (q (w 0x1d120ffc69f0e91 0xb7c3864257928e 0xb7e17381768503 0xfca17dc2e70601) (w 0x1a742df860501e2 0xd2e0a4828281e3 0x22121bcc8f7028d 0x23121c6c37d0402))))) (q (q (q (q (w 0xa042cc80b30c0a 0xe4e4b687068503 0x6fa1a9c3530e0d 0x3c412b41bf85e6) (w 0x23f418042578c0a 0x7fe0ff873a874f 0x1d5a10dc21b0f21 0x1ec3a143bb8a3a)) (q (w 0x9ca03dc59b1046 0x3944ca42c5858a 0xf6619d878e877b 0x15321f9c2b911f1) (w 0x2be40c744038402 0x59c1ba83bc8847 0x109e22d83b2877b 0xfba214c8cb052e))) (q (q (w 0x187c18043ef846e 0x10c6196855c885b 0xe3e10a838f0f4d 0xcbe1c2832f0a6d) (w 0x17b2226c8ef13e5 0x1a1419744538b72 0xb94109842288b3 0xbec22c447385ce)) (q (w 0xff442042fb8c32 0xfbe1f7871887fb 0xb3a239c4731225 0x12bc00444758336) (w 0x193440b447b82ce 0x129645987068933 0x24e2257c29f0edd 0x14c2269c73b157e)))) (q (q (q (w 0x147444888950832 0x22842394419870a 0x1c4411b8803053e 0x16fc31986190eae) (w 0x16436744738b32 0xb0447f876c8a3f 0x24b2293c51d0812 0x154c21c82d90162)) (q (w 0x1c6411b829f0b06 0x29e445383110a4e 0x1dbc3b2876b0952 0x19a4319869b0eba) (w 0x185a21cc5990d1e 0xf3416485071626 0xb9c2de86810d2e 0xf362cc868f05ca))) (q (q (w 0xf340be81751159 0x141e25483b30d92 0x149e37986110dbd 0x205c367840915d5) (w 0x125a298c4e10422 0xbcc03a8537039a 0x1d626c82a70556 0xf4224bc4ed08ba)) (q (w 0x39229bc5bd0d2e 0x5944fe8293048a 0xab426340d381a6 0x8fc3a2455d8dc6) (w 0xd241a2456f8eb6 0x1844374434580ae 0x11a413586a88ae3 0x133c3cb878d110a))))))) (q (q (q (q (q (q (w 0xaec2c744cf89d6 0x84c18145cd8922 0x6de0db83da8bab 0x90a1edc29b0ba9) (w 0x2642a142438566 0x109442c84008bab 0x13521a7c36d069e 0x10bc3e343fd87fa)) (q (w 0x17ae15b883e885f 0x1532310ca410b19 0xdfe319868506fe 0x226442983a311b1) (w 0xe6c3bc818c8c47 0x213a110c4eb0442 0x18aa23bc49f08ee 0x15b445e462b908a))) (q (q (w 0x1e9404185248c9b 0x195603986d68ca7 0x11dc58d843b109d 0x128443783a08877) (w 0x20e041874a88ef 0x1986390823f0e39 0x18c09142dd85ba 0x19ae5ab874680c7)) (q (w 0x15e431083a31265 0x1e0422683b48cef 0x18ec34986770ac6 0x188c19287df060e) (w 0x224420483cf1176 0x1c9441383270c9e 0x1a3c025865b0c6e 0xfa42cd86790b32)))) (q (q (q (w 0xd3400982c4860f 0x22442078001108a 0x193c18a87731746 0x18dc3908725064e) (w 0x1daa162c04b0cb6 0x12c32d8a0b1122 0xc2e1858572864f 0xd3637488d50e8d)) (q (w 0x1ca1dac1370be1 0x2dc01a4073882e 0x198434f8315016a 0x194432286370e3a) (w 0xe241d544178096 0x1dac3678a6d0e8e 0x244454d836a8757 0x28b432a872686d7))) (q (q (w 0x574383444d8e72 0x5b60f0816c82bb 0x1c1a0dac1b50e0d 0x7e4383416582ca) (w 0x87e10f870683f3 0x1c1a113c1e1044d 0x59c38341b18362 0x1ae035870682cf)) (q (w 0x1c1a034c0690e0d 0x7cc38341f583ea 0x5be0f0816e83e7 0x1c1a0e8c1d10e0d) (w 0x78431646158c2a 0x18b63fc87068c47 0x266a0c1c1e10305 0x78436c463b83c2))))) (q (q (q (q (w 0x195646b87068c9f 0x1c1a330c9c90e0d 0x2a1c383402b8056 0x17e60f085f88cef) (w 0x1c1a349ca290e0d 0x1ff43834695937e 0x1a9654087068d3b 0x1c1a354c7b70e0d)) (q (w 0x2b5438346b39566 0x1c460f0878a8db3 0x1c1a3a1ca310e0d 0x7843fa4779966a) (w 0x1a660f086988ef7 0x1c1a1e5c1e10795 0x178438340b98172 0x157e2af87068bc3))) (q (q (w 0x1c1a11ec23d0e0d 0x78400e478b95be 0x1e360f087ea803b 0x1c1a033c0670e0d) (w 0x2b74383439b8736 0x1e4e0f087928f23 0x1ba065c1e10195 0x6ac383406f83c2)) (q (w 0x1e5e3ea87068357 0x1c1a04ec09d0e0d 0x14bc38345818b02 0x199e0f086668a5f) (w 0x1c1a0b9c1e102e5 0x78438144f989f2 0x1e9e3fd87068e07 0x1c1a1e9c3d30e0d)))) (q (q (q (w 0x5c438347af92e2 0x1ece53f870682e3 0x1c1a3dbc9fb0e0d 0x123438347bb9196) (w 0x7860f0863e891b 0x1c1a31fc7770e0d 0x1f9438347778fde 0x9ae13587068f7f)) (q (w 0x1c1a10dc21b0e0d 0x7c4383423b8476 0x87610e870683e3 0x1c1a2a8c5510e0d) (w 0x24c38342cb8596 0x1e8e3d187068127 0x1c1a3e0c9890e0d 0x152438341ad835a))) (q (q (w 0x7760ee87068a93 0x1c1a114c2290e0d 0xfcc38345cf8b9e 0x396072870687e7) (w 0x1c1a3eac9b90e0d 0x6cc383437586ea 0xde61bc87068367 0x1c1a133c2670e0d)) (q (w 0x10a438347e59042 0x17ae2f587068853 0x1c1a1dec3bd0e0d 0x884383447b88f6) (w 0x98613087068443 0x1c1a3f3ca8f0e0d 0x13439c40d381a6 0x48c34181248e0f)))))) (q (q (q (q (q (w 0x2d5c2494683809a 0x2d440e4493894e 0x1fae12789108fd3 0x16c0a487c10249) (w 0x1ba436584b100ae 0x1b2e3b787470d9e 0x1c923f7c43f10d5 0xf9638f872107ca)) (q (w 0x1b240a482011645 0x1fc62cb86071026 0x14d417384db0f29 0x136e0df854d0686) (w 0x2a0c45085810d79 0x111c3838739071e 0x1c8438f83e50c66 0x9d431287270e4a))) (q (q (w 0x83c1728536871f 0x200c1d9869b0426 0x1e52109c29f0c66 0x14445a441cd839a) (w 0x4e437483d30dfa 0x111e171854c87cb 0x1dac3a984190eb9 0x13fc31986590d0a)) (q (w 0x1c1c20884f68833 0x1dbc3a98419053e 0x3fc4fa80588833 0xa7c13a87f107de) (w 0x165c30386330c32 0xecc22d80f507df 0xa7c20c852b0eba 0x2dc40d44f78e52)))) (q (q (q (w 0x112c14187a90e72 0x1d7436787f702a2 0x80c102860708b6 0xaa440185970766) (w 0x1d4c14f872909ee 0x48402b83b889ef 0xf92090c0ed059a 0xb2416842cd843a)) (q (w 0x2c405b812111d6 0x181c27087a90506 0x1d740a88597102e 0x138614f87070e52) (w 0x1382090c12105a1 0x13dc16687070822 0x1922166c2750832 0xf4c00482d18fc2))) (q (q (w 0xb343a944198dfa 0x2dc1028120859b 0xa0c17e827f0162 0x1dba090c5970c0e) (w 0x1a4c3e442cd859a 0x138635e86a50f22 0x1b3c10980690fe1 0x85422d84e114f2)) (q (w 0xa7c40183b30402 0x7142ec44f78ed6 0xcc40388054838b 0xc242708055924e) (w 0x14c402a821680e3 0xc2403882e50eba 0x804171845b038e 0x8f414f88030766))))) (q (q (q (q (w 0x9d410e84f70a56 0x1c64508055859a 0x116c36789271619 0x200c1d981c78402) (w 0x1c43b5829f0552 0x1d1a02ac2cd00aa 0x12fc05a80b7006a 0x105c3358ab51026)) (q (w 0x194431b85970c0e 0x1c62cc868f0096 0x204c33584bb102d 0x181c347841700e2) (w 0x1c63ae85970b32 0xf4c293812f0d89 0x1c407a421781ae 0x15414f87070b3a))) (q (q (w 0x8042bf40558ede 0x164448b8a4080e3 0x2c4352423d8b26 0x2c8c35e81490506) (w 0x181c3648201042a 0x2dc4c842cd8b2e 0xc260a88285046a 0x19043cc80370bc5)) (q (w 0xc2458443318e42 0x964198823705ce 0x82427683db08ba 0x181c2fb86330c32) (w 0xc262cc868f0b2e 0x114a11ec4330479 0x3c0e081a70112 0x204c13f8283006e)))) (q (q (q (w 0xde0a886410f32 0x204c172814b1611 0xdc390823705ce 0x1af201bc20908ae) (w 0x1b24166821500d2 0x14d428b83548113 0x1f5c42f82f7032a 0x2c4091812701da)) (q (w 0x69e303837d156a 0xec16781c50a69 0xbd414d8299037e 0x17141be84ff034e) (w 0xa6419841a7846e 0x9bc10484ed07b6 0x17dc31986190e4a 0x3c2da41c58b2e))) (q (q (w 0x5443208235050a 0xb3c0cb8b090b76 0xbd414d82990076 0x8dc3838209006e) (w 0x14f426b8594801f 0x100418883a3098a 0x181c14280b1080a 0xde2cc86690b2e)) (q (w 0x1fc410a80690d9d 0xf3c26d826f8d92 0x1dac1c2851d1122 0x1a142e287530eba) (w 0x13fc31985970cb2 0x10cc01b42cd8e52 0x1ba40a88739006f 0x20ac14b875d0612)))))))) (q (q (q (q (q (q (q (w 0x18cc30c857908ba 0x7160e2876b046e 0xb3602a84ff059a 0x1af4184c7c90f21) (w 0x12d42a0813b0dfa 0x1a44a443318e3e 0x1bf429d86fb0012 0x2ee05d80fe86ab)) (q (w 0x4cc09c83550dd1 0x49405d81bc882f 0x1d4a05dc7910246 0xb3413a821d082e) (w 0x1864007876a882f 0x171430385f70c66 0x1ca42cc868f0b2e 0x13fc1668417001f))) (q (q (w 0x1b5a166c0550af2 0x22414b829d1596 0x105e16680550e4a 0x114e14e8acb0dd1) (w 0x1dac13784bb852e 0x9be1668055082e 0x69e58381a70ed5 0x1e4409189a90995)) (q (w 0x69c22d87d701da 0x1ca431985970d0a 0x15413a826f043a 0x13fc0e241a7859a) (w 0x69c0078055034e 0x3d402a857909fe 0x9541aa808e801f 0x23e3a9876b0e8e)))) (q (q (q (w 0x2dc2da819d01e5 0x1ba401b8739046a 0xa143f98297053a 0x1d743a381511026) (w 0x8dc2cb86070bee 0x2de0fe81ac806f 0x191c14e80b303bd 0x8f2079c34d0dd2)) (q (w 0x5342de419d857a 0x1f64355881305ce 0x18cc30c8461053a 0x147a0a6c5970c0e) (w 0x53437483d3033a 0x1a3c3a9875d0e8e 0x14420a6c2370b32 0x534394419d8dfa))) (q (q (w 0x3c05b80550b3a 0xa741eb40b784ea 0x181c1f284190dd2 0x2dc38382750b2e) (w 0x3d40078275043a 0x53643b86e8816f 0x1542ce80370e51 0x20bc3904037816e)) (q (w 0xde01b80f4816f 0x1ba40d3c45b0fb1 0x116c19d87d6835b 0x154394846f10fa) (w 0x1b3a007c00f006e 0x3c07a40378552 0x1563d983a4801f 0x1520e2c2150d91))))) (q (q (q (q (w 0x189404440558fca 0x108a044c72504ea 0x204c17382e502ea 0x165c30383b30d92) (w 0x6fc1d34175846e 0x5d414f829b0532 0x166430c85c50d1e 0x77e11b86330b2e)) (q (w 0x22210ec5c3154d 0x3c25c84ff03be 0x237c3ea81c88113 0x8dc14f85830162) (w 0x1f543e441c98f66 0x2d6211ec0b111be 0x14414282730032 0x2d5c2558663047a))) (q (q (w 0x16740e48745075a 0x181c38384b909fe 0x8dc2cc868f0b2e 0x3b422d860e8033) (w 0x8dc14f858311be 0x3c00c876f0393 0x41a00cc7290112 0x1a943c889a10136)) (q (w 0x692044c04d0996 0x17942f6818f027a 0x1ecc0ce413d8b72 0x13fc25c81de831f) (w 0x54043813c833b 0x18344098ab50076 0x244c1f686190bfe 0x1ca40ce800e827b)))) (q (q (q (w 0x1e4403387c8833b 0x1ecc20c81bd01c2 0x19241e98810834b 0x3c0ce81a503bf) (w 0x2cc10e419d8032 0x1ce43b785710e8e 0x18441b5825b0b3a 0xa7c09e40b384ea)) (q (w 0x3c25c84ff08b6 0x67439480b3046e 0x160a059c76f0032 0x9d4308825b047a) (w 0x4bc367413d846e 0x133437741a58df6 0xe6c236830e843b 0x132c044886d161a))) (q (q (w 0x7244694255809a 0x1ca409e825507a6 0x3c13a819d0166 0x228439240198032) (w 0xfaa059c0190e4e 0x166414d829905ce 0x4f63b4845d09da 0x4f400c88a10ed5)) (q (w 0x12e427f80b3046e 0x184a059c019001e 0x183c42f82f703ce 0x2d4409812301da) (w 0x165c2c186070162 0x1ca409ec2370e0e 0x6760598019053e 0x12ac2dc83b10aa5)))))) (q (q (q (q (q (w 0x16ec14285dd029e 0x3b40cb88df027e 0x1a3c30782cf0076 0xa6c14c86070b8a) (w 0x4f42cb859905ea 0x67439382370077 0x12e427f80b30e0e 0x20ea059c019001e)) (q (w 0x1ce416082d90862 0x116c3a986cf0896 0x200c48986030406 0x14ac00c84b9053e) (w 0x3c319869b0c32 0x71a0cbc0b30ede 0x1dbc40189130c06 0x640cb86330c32))) (q (q (w 0xa7c09e40b38166 0x2cc00c87290ede 0xb9424c401981ea 0x200c1d98b970406) (w 0x205a059c29f08ba 0x1d345cb883b065a 0xa7c39c845d0166 0x65e27985668167)) (q (w 0xe7a0cec2090a65 0x23043da833901c2 0x3ce0798752838f 0x6fc3a982fb0ed5) (w 0x18cc2cb81750b8a 0x3c25c84ff0e52 0x1e420dfc0190af2 0xcc429d808f03ba)))) (q (q (q (w 0x23f2047c59d037e 0x117427683db0532 0x1c1a0e4c2370ed6 0x1ca201dc2370076) (w 0x3c25c84ff0392 0x1a3c31986190af2 0x1ca20f3c0190b32 0x13fc04781e70076)) (q (w 0x2662047c00f0972 0x121411484010f16 0x864367422984d6 0xdb411d829d0402) (w 0x102421984250dd2 0x10b210cc7530452 0x1ed4348845b0402 0x3cc2868493031e))) (q (q (w 0x1d1c10c873904ba 0x16740478729046e 0x2a2079c00f0032 0xdbc0de86490226) (w 0x2f41bc83391582 0x143428988c1038e 0x13ac079804d04ba 0x2a600c800f011e)) (q (w 0x11a44a182bb028d 0x121420040f38882 0x1b2089c4330186 0x1b6374814d0406) (w 0x44c39c849304b9 0x1d1c2cc868f00da 0x6400787290ea6 0x1b6054808f0b3a))))) (q (q (q (q (w 0x4ec0798b010d79 0xea089c71f096a 0x1b408984b909fe 0x64007808f0152) (w 0x2a60f381be80db 0xb428588f51509 0x76429182010446 0x51400780190152)) (q (w 0x37c54240a980da 0xb408d850b0ae6 0x75c1cc81bd0c92 0x148c0ea83390446) (w 0x2a404784eb03b2 0x3c00c806d028a 0x23e25d817480db 0x166430c868f0391))) (q (q (w 0x13fc394808f0c66 0x1b400785790972 0x14fc473408f8032 0x23c054c4eb1246) (w 0x23e00c806d001e 0x62c1d087ef0dad 0x37e583832b0672 0x51c56680ff072d)) (q (w 0x10fc2518acb0576 0x135c09841138d7a 0x128c29f811306fa 0x10fc4a1849f025e) (w 0x1a1406f88390dda 0x14206fc7250c66 0x8f4294805181da 0x28e44b1886b087e)))) (q (q (q (w 0x2c1c19583390742 0x128c3a181248227 0x183c21f80ed10d6 0x44c22d8089143a) (w 0x23c06f823704ea 0x3c00c806d0b3a 0x12e427f80df0076 0x23c00c806d001e)) (q (w 0x3c00c806d0152 0xc1c39c400f81ea 0x1c7c0078723058a 0x11cc3ad4019871e) (w 0x83c172881c8077 0x1b241d981550116 0x165c3038813156a 0x1b6319861907b6))) (q (q (w 0x3ec08540898346 0x3c21c408b81da 0x1024463806c811f 0x18cc32c83c70346) (w 0x158c2a9859b0cf2 0x166434784a90a9e 0x1dac3b2875d046e 0x1d4c00c800f011e)) (q (w 0x49405880508033 0x44406e4051824e 0x18dc028805700d2 0x2ea047c04d0096) (w 0x64198808f0116 0x12bc0444019801e 0x12a42a9859b0cf2 0x22611b85990d1e))))))) (q (q (q (q (q (q (w 0x14bc3f389bd0011 0x68c14e806c811f 0x154c2cd86790dd2 0x8dc2cc868f0952) (w 0x22c3b2875d011e 0x23e3b58729001e 0x1f5a054c42b0c41 0x18cc30c891303f6)) (q (w 0x8dc00785970b8a 0x1cac26b87c48177 0xc5403684c1052e 0x2a439c88e50346) (w 0x154c2a783a30ac6 0x166434786690952 0x1b611b859b0cf2 0xee13a80890075))) (q (q (w 0x6401d806d0eb9 0x1ca4007808f0eca 0x9ec0dd40198ed6 0x1c7416e831511ca) (w 0xee00787210e46 0x37420f838911d9 0x1b6028805700d2 0x1b1a044c08b11bd)) (q (w 0x1b3a047c7550b8e 0x15c3b5875d0b8e 0x1ca404580510f22 0x1ea045c0190e0e) (w 0x1ca411b808b00da 0x9d400c804d0e0e 0x1664347804b0c6e 0x8e42414019801e)))) (q (q (q (w 0x204a036c81f0bb6 0x1e140a8886105e6 0x2384189407b846e 0x1d72045c19f09a2) (w 0x1ca43b2807b80f6 0x17dc30380190153 0x1be200cc00f0b2e 0x2ec41482e9031e)) (q (w 0x37e25c8175053e 0x1a407f82d10379 0xbec2c084f08217 0x18cc089c7530dd2) (w 0x1dac0ba829d053e 0x119c37d411b8972 0xbec0c7840f126a 0x1d4c37483c71122))) (q (q (w 0xa7c31981558cb2 0x1dac0ba829d0532 0x6425c811b0e72 0x12ec06f411b8e52) (w 0x12e4394811b02ea 0x42c028411b8032 0x224142418b8662 0x14448281490702)) (q (w 0x165c3038729046e 0x13400c800f096e 0xcbc3ed40898236 0x12e4104879b1142) (w 0xb9c31986850c32 0x20f208dc2750e6a 0x1da440180b30896 0x1cd4174811b0dee))))) (q (q (q (q (w 0xcba059c4b904ea 0x12e43a980b30af2 0x18cc3b586850032 0x8dc282878505ce) (w 0x22400787290eca 0x1ba42388a248033 0x2d643a38019095e 0x20ac0f4813f029e)) (q (w 0xb9c3b583db0f36 0x13443c283c105ca 0x1ca411b8765033e 0x17142fb86330c32) (w 0x6600780890b2e 0x2c1c41c843f0945 0x22c00787648167 0x6604487290032))) (q (q (w 0x226058834b0f81 0x22e352879100d2 0x16c1c4850106ed 0x137a08dc8dd0d46) (w 0x11aa09fc35f07aa 0x67c4198509068e 0x1e9405a805e8347 0x146429681f70fbe)) (q (w 0x161c27183d50346 0x19e42cb85f7102e 0x2d620886a70b36 0x643b78a790425) (w 0x1ce20d1c7290ed6 0x116c3a9805502d2 0x1dac257876f0766 0x6fe48c876a82d3)))) (q (q (q (w 0x224092416982d2 0x226007810b024e 0x165c30381c7895e 0x2d43b741c982d2) (w 0x72409984af0e0e 0x64394800f0106 0x2d63a9876b02d2 0x63c22584f10299)) (q (w 0x1dac00c81ef064e 0x1dcc0f785fc829b 0x1d743b5814d0e72 0x3c02586370032) (w 0x44c22581a6829b 0xa6414141138c66 0x1ce420981550002 0x1a459181490226))) (q (q (w 0x224410082150d9e 0x18dc28e838505f6 0x165c02586590c0e 0x15e4394876b0c66) (w 0x1d4c0a684b9016a 0x1d94430875c8003 0x165c2fb876b0412 0x44e00780010e52)) (q (w 0x15e4394863305f5 0x82408984b9016a 0x63a9876b0002 0x4cc374818f0df5) (w 0x160a05ac7530272 0x206c17a82e50fd2 0x223402e851b075e 0x7a4329814b029e)))))) (q (q (q (q (q (w 0x20c0cf876b0a0a 0x17dc2e286330d0a 0x1ca405a87070b2e 0x63a98001001e) (w 0x12c414385df02b1 0xf6c37487390b76 0x1dac0c7876f00aa 0x191417282e708b6)) (q (w 0x12c1d986190c0e 0x68c25c86330b2e 0x2b2202ac729095e 0x63c22d83b3052e) (w 0x714367405d887e 0x1dac374832b053a 0x402e86e9034e 0x2d60df805580aa))) (q (q (w 0x2c1c21f8aa90cfd 0x116c374829715da 0x4276882b08ba 0x15405a86330c32) (w 0x2d63268af480ab 0x1b3a02ac0550ed5 0x1bd2089c7650236 0x1b12099c6c7025e)) (q (w 0x19bc379414d8cde 0x4be383814d025e 0x3c2cb86070115 0x5360c781a48117) (w 0x53e02a84af0116 0x55636781350dd1 0x154257814f0116 0x1ba421f80b4829f)))) (q (q (q (w 0x22c14b829d016b 0x22e0a780010032 0x22c0a6c14d02a9 0x21c2d9408b80aa) (w 0xe440d85b50b06 0x16ec33284ad0c2e 0x7a4008814b0b7a 0xb9c08b88610f4a)) (q (w 0x82422b876505ca 0x18cc30c87290032 0x22c00785970bee 0xe6257876b0023) (w 0xa7405a8acb02a9 0x400c8011052e 0x63b5803900aa 0x13a2008c827016d))) (q (q (w 0x80c3cc401991a2 0xe3436440398332 0x11d426140558d5e 0x165c2e284a9079a) (w 0x8dc2cd86790cd2 0x21e14d85990d1e 0x1dba045c37d01b9 0x116c3a9875d07de)) (q (w 0x429587290176 0x2d403d8728816b 0x165c30385f70eca 0x21c3ae40b5801e) (w 0x19e42838174810f 0x1d94043c0870b36 0x3c000852b0e52 0x181c05480b50af2))))) (q (q (q (q (w 0x2d600785970bee 0x2d438380110661 0x4600785990cd2 0x4403d818b0169) (w 0x20c2cb85f70c0e 0x21a008c00f016a 0x161439c407b8af2 0x116c3b7857106d6)) (q (w 0x1ec11b80010176 0x3c29587290eca 0x113203dc0010022 0x401d846f0c02) (w 0x1a3c03d8707009a 0x532008c0110b32 0x1ec008805100d2 0x181c2fb80a88023))) (q (q (w 0x46008800f0b2e 0x27201dc1fd1235 0x19ba028c3530baa 0x4fc2ba407b86fa) (w 0x4dc056881710f6 0xb9c22d82e5031e 0x1d743b7829f1226 0x1a6c30c82750ea6)) (q (w 0x1b3a043c7290c66 0x106c22585bd0f42 0x1224357846316d2 0x63c02886e906fa) (w 0xb9c22d82e50402 0x186413a82ff0d92 0x1d1c3a987290c66 0x4008808703de)))) (q (q (q (w 0x1e240868574810f 0x1bec4ee833b0a9a 0xa74374818f08b6 0x17443a98747010e) (w 0x440f787290c66 0x27600881ee810f 0xdf41ce86cb0e71 0x9340c781ef06d6)) (q (w 0x2454489820108b6 0x186400882750ede 0x18dc2cb86070c66 0x21c00787650096) (w 0x1740d640118002 0x21c000801110fa 0x17c33e89648023 0x1ce411a88330cde))) (q (q (w 0x1d1c3ac86fb0896 0xee410386cf013a 0x1d7443081510072 0x17dc2958765022e) (w 0x166c33c85970c0e 0x40088729001e 0xb4c0ca81708023 0xbd407687c1004a)) (q (w 0x42c0448125024e 0x165c2e2860704ea 0xe63948011001e 0x54417b82f90241) (w 0x176383875d10c2 0x17dc04187290072 0xe6008800f0b2e 0x17e1ce80e10499))))))))) (q (q (q (q (q (q (q (q (w 0x4bc10e4087829a 0x4404380388113 0x1ec38e40398002 0x1c1c39187210166) (w 0x17dc02e876480f7 0x4400787290b2e 0x250440b40118072 0xb940c7813710f6)) (q (w 0x244c48a82e708b6 0x9d43a9876f053e 0x186400884b90a56 0xe639480010c66) (w 0x184443a837d0d95 0x244c3f5845b0e72 0x165c303876f00be 0x18643b2804b0c6e))) (q (q (w 0x7bc00780770c66 0x1ca406f80010072 0x237c55a40398022 0x1344076876f053e) (w 0x3c3b285970c0e 0xc5a02ec7290072 0x1a5c39c83d11282 0x81436785bd0896)) (q (w 0x1d4c173845b05ca 0xa7c48989150c06 0x12e4000852b04ea 0x1a6c32c86190022) (w 0x1ca402e876f0c66 0xe7443a405d8072 0x244c301845b0d9e 0xe402e80770ede)))) (q (q (q (w 0x431986190022 0x21c0e34039801e 0x401c85970c0e 0x205c0be879e80bb) (w 0x2792043c2a10296 0x80c2c485bd060a 0x2763c282fd045a 0x1a5c27283050ad1)) (q (w 0xb9c17285bd0cea 0x2d3c2ad8087013a 0x18cc34d87530582 0x1ca409e819f053e) (w 0x4425c852b053e 0x174383804d0002 0x1dbc01c800f0106 0x81c2d4824c810f))) (q (q (w 0xe740aa409d8402 0xbf422d861110ea 0x3c0438077013a 0x4402e829f0072) (w 0x97201cc76f0002 0xa5c14e86e90f72 0x13ac25c872902ea 0x44000800f096e)) (q (w 0x13412e405d8072 0x4400784b700ba 0x2da202ec0010072 0x80402a83ff031e) (w 0xecc364845b0ea6 0x17401c80110002 0xc3c27c836c80ab 0x2a14498856d0922))))) (q (q (q (q (w 0x3c02a829708d2 0x17400880010072 0x19243d9841880ab 0x1540268221037a) (w 0x4008827500ba 0x63436740558072 0x12dc36482c30402 0x17631986190f1a)) (q (w 0x1d9417388f3116d 0xd5c1b682010a9a 0x2a14498856d061e 0xa5c14c829b08d2) (w 0x166c33c872900ba 0x1e3425b84a70a56 0x9d4008800100aa 0x63202ec00f0072))) (q (q (w 0x4ec2e686bd044a 0x12dc275871f096a 0x4400080550f1a 0x174007803904ea) (w 0xe5407986e8810f 0x1d4c29d81390446 0x22dc28b88c10f6a 0x20c2cd8679010e)) (q (w 0x1543c684a700ba 0x44007800104ea 0xa7437440558072 0x23341cc88a880bb) (w 0xe402a807711ce 0x60008011001e 0x6d45ad82b308f5 0x59c2f5869d1646)))) (q (q (q (w 0x1af42fa81c4801f 0x3041b940118e4a 0x1563e488388073 0x6f40048ae30de1) (w 0x22d40868494810f 0x227432e846501de 0x12c32d85d305d2 0x1be404ec6330c32)) (q (w 0x2b62eb85248153 0x2d84366820703d5 0xd0c1b0849c8167 0x12ac2a7857d033a) (w 0x16f416486650d02 0x1a142fb868f02b6 0x166417282e70556 0x13b422e86330b2e))) (q (q (w 0xb9416f40b58412 0x165c276845d0bee 0x61c37340b78412 0x37600087188177) (w 0x11aa06fc20706e5 0x102438940f3879e 0x1004203876b0217 0x59c1de884100ae)) (q (w 0x1532086c26701a2 0x1b3410a826d039a 0x102c20780c10d4a 0xe1428e883b146a) (w 0x18cc32c86851122 0x13fc06e810d0e72 0x59406686ac822f 0x1e9c3be8121800a)))))) (q (q (q (q (q (w 0x45c3b5412f896e 0x43606e810d025e 0x1024202830b0645 0x17ac2e080d10d5e) (w 0x3740688261021a 0x10040858406822f 0x59c007884100ae 0x344130810d022e)) (q (w 0x1b3a007c38501ba 0x1ba402c80c10d4a 0x196422780598eba 0xfcc5b4410b8c66) (w 0x1ce41c286af0216 0x374086800f022f 0x8c449a862a801f 0x14f436481bb064a))) (q (q (w 0x158c14b83110646 0xf3c2c68593080a 0x1abc24486370812 0x3444c783a30096) (w 0xefc2db8776825f 0x444097413781a2 0xf9c05185fb00d2 0x17044208149026e)) (q (w 0x3c08685eb131e 0x4be06e80d104c2 0x1aa41fe858b0801 0x34409781670d66) (w 0x3c25b810d01ba 0x4be06086a4821b 0x1ce43d383850215 0x37400784b7021a)))) (q (q (q (w 0x59c09b83e6801f 0x42e13080d10d5a 0x19dc03581b51201 0x1daa086c201052e) (w 0xd0a007c753001e 0x4de104845d10a2 0x18bc1dd82db00e9 0x13b43c984050812)) (q (w 0x18cc34285990cd2 0x117414b82930292 0x55c4d1413d81a2 0x242c1298143027a) (w 0x1a2c1b980570bf6 0x11742768597052e 0x3c10480dd01a2 0x43c07d845a827b))) (q (q (w 0x4fe0a180d10f26 0x70409f84b908b1 0x52405081e904a6 0x15c14982910bf6) (w 0x11742768373052e 0x18cc2cb85f70412 0x15e406e80d1001e 0xdcc31c40a1827a)) (q (w 0x116c51783c4827b 0xb9c304413f9436 0x5fc12c8b990826 0x13b428e83670686) (w 0x1ce4000838508ba 0x52e00782090142 0xe14104836706fd 0xaba0acc4b9029f))))) (q (q (q (q (w 0xdfc33684dd0c16 0xe1428e8343089e 0x1174276825906ca 0x12c32d82090c66) (w 0x1ce40a5857902b7 0x3e00780010142 0x1daa050c64f024d 0x20f41b9400f801e)) (q (w 0x52e06880571406 0x34a007c00f0ea5 0x3440c440d3883a 0x220b4c00f01ba) (w 0x122450d87a301a6 0x9dc0688169070a 0xef2069c00f01ba 0x34c2a4816981fe))) (q (q (w 0x34e00780dd01a2 0x19dc14a824501c9 0x140b280cd083a 0x3c06e877d0006) (w 0x1e5c2ab890481cb 0x14720bac167077a 0x3940ba80c11466 0x3c06e80d30e72)) (q (w 0x34e06980dd022e 0x132436789070b2d 0x3740f780d1027e 0x3960698209001e) (w 0x104451a8a5b16e9 0x33418a813d0d5e 0x1df40a783850412 0x374072873901a6)))) (q (q (q (w 0x15e4000815a822f 0x39439c8117027f 0xd9c38b411781a6 0x53e069800114a6) (w 0xc5c32f88c906e5 0xe1410487390e4e 0x56e06980e5029e 0xbec2f788c90f49)) (q (w 0xe14104883b0ec6 0x1ce400784b901ea 0x56c069811701ca 0x3d441d876282b7) (w 0x9641738177033e 0x197c30f85f7078a 0x28cc2a283c70bea 0x53c1c2815b0182))) (q (q (w 0x45c25c800f0002 0x34c10480e50e72 0x34c0728739027e 0x40c449400f8ed6) (w 0x3961b9859681a7 0x1b22007c00f0ea5 0x42a081c54d00ea 0x1f4c37c4117877e)) (q (w 0x168c3c38b4a827f 0x16743ae87650ede 0x53e06e81170e72 0x1b2440682150d6d) (w 0xa5c4e686e90022 0xf9c05280a314ce 0x984068898f0d4a 0x53c2cb861f01ba))))))) (q (q (q (q (q (q (w 0x168c34381028023 0x18540428008814b 0x201c00a8149006a 0x1b0418a823f0d3e) (w 0x13fc0d980a5042a 0x12c32886450f86 0x1b9200ac5a30f0e 0x1a1c26c80151696)) (q (w 0x171a00ac5a30f0e 0x1a9400a86cd1192 0x20140c786de802b 0x854364854d055a) (w 0x1a9400a875b0d8a 0x15bc5c888c4802b 0x30401ac341062a 0x4439c80150162))) (q (q (w 0x3740a7804b0c8a 0x5620e80088023 0x49a008c0110ed5 0x31c4c5408580d6) (w 0x2963528791019a 0x12844e6830d0a51 0x11c407d847710de 0x116c278854c8207)) (q (w 0x3740528103029f 0x77400440a5801e 0x1a943c880cd018e 0x15842e0857282b7) (w 0x17ac215810b01a2 0x102442886c882eb 0x1af434f8215135e 0x5de31986850e3a)))) (q (q (q (w 0x61e53387b30011 0xba407787cb0cb9 0x163a0c4c6c10d6e 0x15c26b82970f06) (w 0x8542e389af0d92 0x18cc34286190312 0x2494360418b82ee 0x62c058823f0dde)) (q (w 0x1ce40bb8121030e 0x191406e815b02ea 0x29400780110096 0x7bc008c76b0eba) (w 0x5d606687d4814b 0x299c3d981778012 0xc0410089008317 0x31c083804708b6))) (q (q (w 0x187c352879100d2 0x62c0a7818b0b2e 0x2420c6c0dd014a 0xa9c22a860f0336) (w 0x5ec1a480ef0eb2 0x1d043b4875f0602 0x1ae437b84c70e4a 0x187c000818b031a)) (q (w 0x3d402586510b2e 0x24600880a501ba 0xccc19e802b0011 0x2ac17189f7061e) (w 0x28e414b82b90766 0xcac3d98b070cee 0x14a015c00f14ce 0x11c50e807d0f5a))))) (q (q (q (q (w 0x1ac3c8812f007e 0x11c0a7876a808f 0x80414b85ab0cee 0xac22d854d0766) (w 0x3c07a84b30496 0x24406e80a50022 0xae3db80088023 0x2a34023cb710011)) (q (w 0x40c22d405396e6 0x4400780530cce 0x28b430d409181ba 0x29639387210bea) (w 0x13b422e82e90f61 0x1da2052c0a50157 0x2b8c4ac80a50aba 0xf2c00489e300c2))) (q (q (w 0x29600880dd16e2 0x43c1f380290d59 0x1d2014c0d10196 0x168c343875d0756) (w 0x165c0a5812680eb 0x374008806f01a2 0x1f0c03a8b8a80df 0x442d184ed08ba)) (q (w 0x2943b5806f0e72 0x116c276406f8122 0x2e1404040758656 0x18410081e3007e) (w 0x242a6875910ce 0x1d5c3a086b90dee 0x278c39c80750e4a 0x3c1958b710796)))) (q (q (q (w 0x1f0c06e80910022 0x82a040c06f0b46 0x12f40f64091897a 0x1af44d7805b0482) (w 0x9c42c740a58e42 0x135c4fb836f11d2 0x2aa41a1830f12c6 0x2c1c565837d1472)) (q (w 0x7b404888048207 0x40c35b805b0482 0x1a1c00780a505d2 0xb8c3818297107a) (w 0x168c3e687c30cce 0x1dac008806f0102 0x62c22d81b68023 0x1be3b580dd0022))) (q (q (w 0x27344ac804115ed 0x2d405d8b088103 0x1664347845d04b2 0x2dc164819f05ce) (w 0x3d4089409189da 0x299c04889a315c6 0x1f3404085f50156 0x168c31b82970d0e)) (q (w 0x12e4000804b08ba 0x1dac03780dd0022 0x1af408d87228023 0x1d4081845a8123) (w 0x13b422e82e3052e 0x1bc008800f0412 0x56c38c400f8ed6 0x7403e40118002)))))) (q (q (q (q (q (w 0xa5c1158699051e 0x18640ab84570c1e 0x256407680550c66 0x240308867007e) (w 0x3c38c8b710796 0x534008c0110002 0x524178401d801e 0x15c02081e106c6)) (q (w 0x438c89cd12b2 0x3c2d187cd02aa 0x15607a801d0022 0x256416a8057011d) (w 0x1f0c04881550182 0x168c2cb86870f9a 0x3c00087190e0e 0x4400e8055107a))) (q (q (w 0x265c30a87c08023 0x1a943c8816700d2 0x1ba414b8080803b 0x1bec22d812b08ae) (w 0x2dc45d686330c32 0x3c38c8011003a 0x116c17e401d8002 0x5a202ac081052e)) (q (w 0x62c4e984cb0182 0x20b43b2406f82ce 0xa543b8822b0e52 0xd8c313816b0046) (w 0x27344ac80ed0082 0x1c64008806f0182 0x4600e800f0002 0x4400e8155001d)))) (q (q (q (w 0x29ec425400f8ed6 0x4615c89cd12b2 0x4245338139010d 0x2dc400886e91022) (w 0x1ffc57b864e803b 0xae406089590cee 0x6f453389cd01ee 0x438c801d0c92)) (q (w 0x45450f884c80eb 0x49c07680b107f2 0x1f6004806110ce 0x64c21a8a2700fd) (w 0xc203fc58f0b22 0x1fc2b68a27143a 0x240308867007e 0x44195843b14f6))) (q (q (w 0x29c4004403196e2 0x258c1b7885501ee 0x299c58f8aa90742 0x153201fcb071472) (w 0x1c8203fc3b30a72 0x13d429f4081946e 0xedc43281c31116 0x192a043c42b001e)) (q (w 0x12340a340918f56 0x173c0b385eb096e 0x3c27580dd0d52 0x1b542108190814b) (w 0x4387871704b6 0x26425240ab801e 0x6ac27d4099801e 0x1a40708098816b))))) (q (q (q (q (w 0x384055800f017a 0x1d4a04cc00f07a6 0x2ae31986590902 0x2de4e686fd0f91) (w 0x1d4c39c82610239 0x1d4a055c0dd0156 0x18cc05dc659106e 0x26604c80aa8207)) (q (w 0xca055c64f0251 0x32084c76f16e2 0x23740f6887b054e 0x81c1c382a90636) (w 0x12c2e586bd00b6 0x165c2fb86330c32 0x1b1c13486f4801b 0x197446782ce822b))) (q (q (w 0x67c46e86b705d2 0x17dc3198619022a 0x2ca095c5970b8a 0x3ec05540b396ea) (w 0x1406687290256 0x1d4c08480b30066 0x3742ce85970bee 0x42406e40ab8132)) (q (w 0x299c3278958825f 0x120439c41398182 0x12c32d80dd0052 0x2640558753025e) (w 0x1e9c4e9810a8133 0x59c2ce80ab896e 0x1efa097c09901ba 0x1084174846501de)))) (q (q (q (w 0x1c5c38686d50dd6 0x1ebc0b387090e1e 0xf4c07080670612 0x19e007800100d2) (w 0xb443f83350641 0xad4344850f0a8e 0x13e405c862d09de 0x31c1ba8841028e)) (q (w 0x123430a847b0012 0x2ac0b38627001e 0x4bc03380dd02ce 0x34c57b40678132) (w 0xa5c15686e90182 0x2dcc00440ab8766 0x34e06080d30173 0x2eb422d80ab0edd))) (q (q (w 0x2ae04c80dd0c4e 0x21ec44b889501e5 0x186432c835b0da6 0x18cc02d8207070e) (w 0x1c2438787170d76 0x298c42d40ef8002 0x17c439c84090b6e 0x18cc32c80c10902)) (q (w 0x3bc1da85a30f86 0x112407786270892 0x1d4c04c80670156 0x48c05189e28157) (w 0x11fc06884090802 0x230c0c840ef8e36 0x2bdc10080a3052e 0x15c0308373020e)))))))) (q (q (q (q (q (q (w 0x3c06081270246 0x2744f340a38b2e 0x27436840f393d2 0x1abc1be86710db6) (w 0x18cc00780a301e6 0x189c5d6806701de 0x27605580dd0132 0x274051c0a90e89)) (q (w 0x3743138bad01de 0x2763a980990156 0x2407b89cd0175 0x26406e862714ce) (w 0x3204cc633013a 0x4f2006c7270842 0xc4402d8207070e 0x1ce406088ff0312))) (q (q (w 0x18cc30c841101e6 0x2a63b3800d0812 0x2643b3800d0146 0x27406e80ab00ce) (w 0x20942a6400d8ea6 0x21e423e845b06e2 0x1c64586805302a6 0x34000800f073a)) (q (w 0x24022877480a7 0x1284486849f0aee 0x11607d8a67111e 0x60c32783690d59) (w 0x2e941d9406781a2 0x180406e818b08b6 0x11204cc00d001e 0xd72022c00f08e2)))) (q (q (q (w 0x116c1d9854d055a 0x37404c804500a6 0x266006800f0c02 0x5e459283830e01) (w 0x16743b184a90ec2 0x16f439c83150cea 0x83415281170eb6 0x1fc3e187870422)) (q (w 0x14ac2d187d30766 0xba437380530d9a 0x180406e818b0df2 0x264393800d001e) (w 0x114103813e80ff 0x26439386cd00fe 0x1fe006805301ba 0x219421b80e7093d))) (q (q (w 0x2660608a4d049a 0xecc10082ad0dd2 0x14c0d9845b0a9a 0x3c00680dd0316) (w 0x1fe3b7807f0702 0x27635e85f50585 0x28e01b82ad0ae1 0x1fc0068053001e)) (q (w 0x116c243854c801b 0x3603f8053001a 0x27402d82070071 0x1d6435b40398d7a) (w 0x165c2fb88dd0d82 0x36006876e80a7 0x1fe000818b0e31 0x2760ba87e70171))))) (q (q (q (q (w 0x2ae03f81df001d 0xbc04a82b101c5 0x7f410f8107028e 0x29344ac809900d6) (w 0x17c26580c1139a 0x5d403f809d0156 0x40068719001e 0x409c8718805f)) (q (w 0x25647d81bc80ff 0x438c81810011 0x3044e680f700fe 0x1c640178a67012a) (w 0x2e4203fc001001a 0x2661a088c5062a 0x191404c80b10141 0x299c02687070096))) (q (q (w 0x1fc022800f0c22 0xbc000800d0e32 0x189c5d68154808b 0x1fc0078611008a) (w 0x116000800d0e32 0x1b9c09a88fb0d99 0x299c03f8611008a 0x40068719001e)) (q (w 0x1d4c42685c8808b 0x2dc438380d31436 0x20444e680ed0c92 0x11400680010e32) (w 0x117c426874680ff 0x3b40208363161a 0x3c30089cd12b2 0x400687190e0e)))) (q (q (q (w 0x22017c07f005e 0x2de450e8b73151a 0x438c804d073a 0x3401784cb001e) (w 0x132a017c07f008a 0x2dc409188bf0c02 0x438c800f019a 0x11403f802f013b)) (q (w 0x4840c3400d801a 0x24f436f402f81ba 0x8fc36f40458d6a 0xd44025407f8db6) (w 0xb456081188173 0xf40a381d903aa 0xc740b181291516 0x60c35680f709d6))) (q (q (w 0x3c22580d10012 0x20243a740d394ce 0xe1c227804481cf 0x2457180e700b6) (w 0x168c3e186330cb2 0x167405640458e72 0x2b8c404873b00b6 0x1d240048451047e)) (q (w 0x12c0588645008a 0x34c39c8a670306 0xb42218572808b 0x12dc28688c10672) (w 0x13ac0048ae3099e 0x1d400880d3008a 0x299c006800f10fa 0x1b02016c02f01ba)))))) (q (q (q (q (w 0x11636288090d3e 0x16e022805b01bd 0xb431380cd0141 0xb601780dd14ce) (w 0x2b2c03a80d700b1 0x3741f980c50572 0xae45658753001a 0x42a017c00d01ba)) (q (w 0x16609080d100c6 0xdf405e80e10ba9 0x122c00785b1081a 0x122c03a80590e72) (w 0x1d4c017800d01ba 0x51c432803a80b3 0x42c21582430ac2 0x3406e85eb001e))) (q (q (w 0x34237800e8077 0x28dc5c6406380b2 0x135c11580810c1e 0x1b6404882910292) (w 0x15341d98201052e 0x3c01680dd08b6 0x342d187870e72 0xee03180590076)) (q (w 0xeca048c5070de9 0x31c22d854d021a 0xe0401680dd0076 0x17c265403b80c6) (w 0x3c02c803b00c7 0x34052802f005a 0x1c44132877a805f 0xee00783df0b22)))) (w 0xec204857503fd 0xa439c83b3052e 0x1662ce8a1b08b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523767),(6,16644522099),(7,1966266),(8,136901479833734),(9,517972787932028935),(10,80273946525742),(12,36271907132028932963270696),(14,1121519464799674401),(20,69521278376633501658013743),(21,968358592079020078),(22,12483534963),(23,12483190830),(24,9187491959790866931826),(25,1035928528602734689),(26,6937198172229635205717515674771478),(27,79168595681312),(28,8783075714966579766085424570032160),(29,616563660768578428617878298671),(31,75264487721577130220560528),(34,569520125960638388140660940816),(35,100615113023626),(36,1121499123834839191),(37,428),(38,1761313),(39,9187460449436949430387),(40,75264524637596469849096238),(41,8043483056848031309866),(42,8523233532200287936560),(44,41376988304582489466867007964045500448),(45,4828424432482253073932108910392565890111889440),(46,10201014327),(47,132506251829294),(49,8892344039216270131233),(51,569518614692836549241823191087),(52,9731956782),(53,9597706286),(54,4125801216374110231535199050606415046567591942),(55,1040432128900579361),(56,132506251829297),(57,544998782669348889),(58,136904231567393),(59,1085496168560730313),(60,765703205647949870),(61,616564870211082536388286431265),(62,37388959333027591814858360892485722145),(63,846820508149292975717028659222),(64,108207347195509928664449062),(65,128657893703713),(66,10067468334),(67,616563661100768457776663314547),(68,69521278110898028798410785),(69,100953940049995807583772686),(70,6368958884011645846577117779017768),(71,70730646598310188976627726),(72,492767750384748642424087793815761243602972),(73,74961924054142260064706606),(74,8264965590075552448545),(75,116560246309013),(76,56829527426905171605237891708142411798),(78,1013412181209833505),(79,9187514500331542864072),(81,72846082373758891529199648),(83,8523359635189950996526),(84,337597330791478796004899511157920597663776),(85,123157784936481),(86,70730425426549530570383374),(87,296761785104262134830914751935056557793395),(89,91283050019909639678656559),(90,614091105900292548936405704750),(91,100615851286574),(92,8486484121852985401366),(93,15201234132599762452512),(101,1035946124077326383),(106,7896026203352466604166),(108,6369256037377222894484793686614043),(109,1116971880478548015),(110,1523894),(114,6752183897313234911246),(117,557138306461838821665126088838),(119,5030592244736534297539286548299808),(120,127243907144467899847467030),(121,5030592244735427353250836175609888),(122,1925234),(127,9799065646),(129,1117015863091920928),(132,1117019163707187297),(135,8043748798918967836787),(136,131956428898385),(137,111233499189802862044389423),(138,8633778867209891176495),(141,111233499189736339107340305),(142,1117019163707097185),(143,84672462856327),(149,579411252497865108047815630880),(150,871582331249567652529100824664),(152,1657386792259289135),(153,1053928084376207393),(155,9187451388354644795424),(169,12282208401),(170,10201727009),(172,1040393642839498784),(174,100616656707630),(175,98410317701146),(176,1121499123834781831),(178,100616522227758),(179,127005875298350),(180,1040432129304051758),(182,819747502366441519),(183,1035920284480225327),(184,8486322022506594091054),(185,8892384585907574980655),(186,12282028078),(187,100615112966190),(194,75264524655616365983866994),(197,12282208302),(199,10537345070),(203,1121523315976618153),(212,102815948431406),(213,132502762119214),(216,102815813951534),(220,70730646652354481600380956),(222,123155504037921),(229,34760565381062160053256230),(231,9187564043226246914162),(232,103915459821614),(233,856729468851422489244722987090),(234,1121528813870096557),(236,1121528813870252205),(237,8265118744350733107257),(247,1794162),(248,75264524655623515695046702),(249,97318255845422),(250,94019452526638),(252,96768433111086),(254,132503030833198),(267,72846267147449349813157921),(269,8892366574258851520558),(270,981870490338148385),(275,797231703320035375),(281,1532018),(287,12618090917005437362198),(292,70730646931578211273465906),(295,121510666362994),(296,56826413423925238221193362),(299,1042420474522404676952757035030),(301,136351656902713),(302,9187564043226314358899),(315,1035946124077326450),(316,1360184397399375886),(318,8486475169636829028506),(320,69521278227975674916429849),(324,96722330548270654896406560),(325,1121499123901980838),(337,16644243513),(340,30789479956497),(352,136354475982937),(355,8634058090386184167471),(357,127005002620974),(373,103916399558813),(375,75263934278735716830085235),(385,175925618933792),(388,86321394663470),(396,36574249231379233228668934),(405,136904298438801),(411,1121514518809747640),(412,136903225057395),(415,8634112177563386011744),(418,644073577499025495),(422,103371201042077303591067703),(423,616566985868115293249096302707),(425,1121528812326428718),(428,13355960682153648021546),(433,648596970684858415),(435,4464621025927287398432),(441,130872972157180921396854798),(445,183623408467982),(447,36271944012020027274690592),(448,128657491705971),(453,9187564034978970435768),(457,1085462629361762350),(468,8486511197880870289497),(469,8855473103151311970391),(473,4026990624),(476,463901001343385614),(481,8043600154840147886167),(484,72543851193611646823170163),(485,126456119320623),(492,12766200861177051578427),(494,9187559539076595622088),(496,111230362932560310414999606),(497,9150670554527729844392),(499,69521278376613707965841523),(504,103372345069028722682322966),(506,1540314091594899526),(507,6936868843000473018281953585455155),(508,981870490875019297),(509,9187523502031762809013),(513,11878760480),(522,84672194420870),(526,9597673518),(531,102265050824736),(532,596756921264649077257536913440),(535,1121528812796452979),(541,136904298946705),(542,123709622419609),(547,12683968544),(549,14429692049),(552,56630755123222),(553,1121520014621876279),(555,1441214007192518703),(557,12483526717),(558,62126165450784),(567,136905372737755),(572,614085967374930066595136536608),(575,67707889516590669651984416),(576,12987624799770459693088),(578,9187564043225643245683),(580,53332488618016),(583,8486322008206633984042),(587,111225640025576760706195488),(589,1121528813870080169),(603,15705333875),(613,85772108693537),(617,856722215074679958388804870170),(627,1396198901371297830),(638,9150666051479267508390),(641,3948067150367910387726),(642,16106528815),(650,75264487744095128089059443),(654,62128917250080),(655,963849492007493664),(672,1008908581581832225),(676,1040432129102463022),(677,1035951069262037025),(678,4026925088),(680,8892371074009248358446),(682,16443531378),(684,8265123215508995792923),(687,1085468126852767790),(690,14429593735),(693,1121499123834855559),(698,53332488683552),(715,432),(716,420),(721,424),(722,14429937811),(723,58830046847058),(725,101167351881842),(726,1080943082922696719),(727,75264635363109005356892328),(731,14698111110),(732,222652312666118),(735,3449143),(738,3547451),(752,10335903790),(755,8486326530504804843567),(756,684626315781218328),(761,9187564043225978830963),(763,3547439),(764,9187564044321865908271),(765,118209782169742),(769,11806461172968749006865),(770,3449175),(771,3547447),(775,32989308665882),(776,132506251927705),(782,1080992568463540238),(783,3547457),(785,8560329705972183662639),(787,1040433780785995891),(788,1117024661197946937),(792,102814606041230),(793,413),(794,100954161428880808236154894),(795,3514703),(797,8523413684433464639535),(798,136343133224992),(799,842267148361449518),(800,463901001410535438),(801,1085495068377948360),(802,3514711),(804,123155772473377),(808,3514715),(810,792727003308638254),(811,856725237389530740534217719834),(813,3514721),(814,1441184320109936669),(816,1085462629093359662),(819,1080943079433035808),(820,3449191),(825,1441182120482643985),(827,828762946549137454),(829,3481963),(833,819739804778512417),(836,1085494518957400233),(837,118209782366265),(838,1103481976277581939),(839,3449203),(841,96767157788718),(842,102816149495854),(846,1040432130646196270),(847,517970588104065111),(848,1080947483117223969),(850,10067517486),(856,134704403030131),(868,3758489632),(876,828762948562632750),(894,10268762158),(895,481918149437284378),(897,1080943079164600352),(898,1859771),(899,704545),(901,9150548930945954291766),(904,8486331036855090610223),(917,981868287690743863),(944,517972787932479526),(947,8043483056850581782560),(950,136354475475033),(956,842268247806033966),(958,9150666050926625734753),(959,75264487744095128156168307),(960,63779392733266),(963,3481959),(966,75264524655623515695136815),(967,1558374128561127450),(968,10335952942),(974,8855419025868775497821),(975,26391433527334),(977,86321730248750),(980,1396182408629731366),(989,8892371076209278074926),(990,14429667481),(992,8633913987296629211182),(995,1121528812863561843),(999,62126433763345),(1000,4243233078744013266991),(1002,10067435566),(1004,32989040082969),(1005,1117015865104793657),(1006,12323479006710718398478),(1009,12550611091),(1014,12550627462),(1025,66524144861216),(1032,123155772538913),(1035,66527433523256),(1036,1121528814205984817),(1046,481917599077490714),(1051,12987624804171660402720),(1054,131951059410991),(1057,1360113478899384337),(1060,136904298930380),(1062,517964540790104090),(1067,1914056233065988110),(1074,132506252378321),(1075,10335953035),(1076,96723215973965194959642656),(1077,15101264077),(1078,1117016417008984216),(1080,14564253847),(1081,1121523862913581171),(1084,15101239504),(1086,136905372737693),(1088,1121520016703504534),(1089,1085496168627806416),(1093,9187514500331140153544),(1096,1585329197751697440),(1097,84672462856331),(1100,1035946675981140168),(1101,1441283825912373280),(1103,14429905050),(1106,128655142477938),(1109,9150404794864540024864),(1110,517972787999858726),(1111,1044962122311319752),(1119,981886983818403975),(1137,9187564043226314358984),(1138,111829881547431942942285874),(1139,136905372737756),(1146,12415533088),(1149,100615851229329),(1152,96768432914478),(1154,1040455773099180175),(1159,8264961083726608728111),(1161,1441218405239021600),(1166,1117024661197414432),(1167,12684034080),(1168,136901479940249),(1172,14429937710),(1173,12415631392),(1180,12765664862997775466522),(1186,1121530463137489065),(1190,12282183827),(1192,1121528813870399686),(1196,12282175630),(1197,1657386792259428400),(1204,222104838873135),(1219,98416425255046),(1222,127008760782983),(1227,12282159242),(1228,14429642890),(1232,963870386017198219),(1233,1040432681274458250),(1234,8486511180284925698087),(1235,1121528813870399654),(1240,7896044216647773003834),(1254,12282183833),(1255,1040455773099180166),(1256,12282388627),(1281,9799082127),(1283,968382784086392978),(1284,118210855911559),(1287,1013429777423040668),(1288,56826413423925238221193367),(1292,121510666248348),(1293,123159933321309),(1294,123709689503900),(1306,1117015867252736089),(1308,131955691233424),(1310,15704219723),(1325,10268844167),(1331,12282208403),(1333,14429913271),(1334,15435751495),(1340,136354877808745),(1341,12349530259),(1349,1121523862846480534),(1352,846818694760842776950768074774),(1371,136901614297260),(1375,1008926170479853643),(1381,136904298659993),(1397,123709554925713),(1403,127005942538378),(1405,1013427026764472460),(1414,132506252443793),(1423,136904298651801),(1432,819738704729284624),(1454,108203104088588605979025455),(1458,827016490277817631779909394449),(1464,12282110087),(1468,9150598488137800417432),(1479,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbc06e80cb00cd 0x197404886f280cf 0x168c33d86330c32 0x2c4228875c8123) (w 0x1d82050c2970526 0x2963ae876514da 0x2f637983150371 0x102405081490149)) (q (w 0x116c1d982970076 0x37402c80670e72 0x19e006802d005e 0xa4c20480b10171) (w 0x26c414440a18076 0xa5c15c809108fe 0x18642bc800f0a56 0x36430740918c66))) (q (q (w 0x2c417482910456 0x52423f80b9017a 0x171401d80a10812 0xa439c80910b2e) (w 0xbc016805900ce 0x220202cc0dd001a 0x37400680d1010e 0x4ac20483f480cf)) (q (w 0x1b1435e803b062a 0x15341d98207052e 0x1674033873908b6 0x16406e802d0876) (w 0xbc006804b0c8a 0x21e290854280cf 0x17e40408b710255 0x9242b1858f09ae)))) (q (q (q (w 0x2c4148822b010e 0x21240a480b910ca 0xec0508409086a 0x15341d98201052e) (w 0x19c014873908b6 0xb400785a30f0e 0x16406e800d005e 0x27403e84ca8053)) (q (w 0x1d458f846f0796 0x3406e80290e0e 0xa6017802d001e 0x17ec1a7805704f1) (w 0x16dc1fd80d10bee 0x254412e85970292 0xbc2ce84b7134e 0xa4006862709d6))) (q (q (w 0x100c1a7402f801e 0x13ac0688a8b08b6 0xb401480dd001e 0x143440c403b801a) (w 0x116c1c0825d0a9a 0x374017803b001e 0xbe006802d0052 0x11bc2f98a190c85)) (q (w 0x13ac017807511ce 0x3c006802d0052 0xda014c1ef001b 0x2dc535802d852e) (w 0x37422586330176 0x17dc05480b2805f 0x22fc504403b8b2e 0x10141d181d30066))))) (q (q (q (q (w 0x4243b384090802 0xce068804b0ca2 0x1564174815f0d15 0xcc38f86f10512) (w 0x18cc30c8029005e 0x424240402f81ba 0x1ce406e86330cb2 0x2ca017c753005e)) (q (w 0x17dc0c581530146 0xbc019c0f50b2e 0x16606e800d001e 0x16ac33b815d0169) (w 0xecc10082970db2 0x3c07a845b0a9a 0x19e00680dd00b2 0xe408a819f00a5))) (q (q (w 0xe631986190b2e 0x286403089590889 0xf2c25188790012 0x2dc4586839d049e) (w 0xa402c80670072 0x3406e802f01ea 0x304081402f801e 0x34017854902d2)) (q (w 0x2bda029c0dd02a6 0x40c4e680f7005a 0x374017815300a6 0xbc006842880a7) (w 0x16602980dd001e 0x3ca033c00d01e9 0x15d4077806112b2 0x268c03387530076)))) (q (q (q (w 0x116c1d982970b56 0xbc00680531436 0xee02c802901ba 0x3c01d803301b9) (w 0x342148033801a 0xbe06e800f005e 0xbc01c80710a99 0x7bc07a803308b6)) (q (w 0x34007803b01ba 0x20b409d86bc805f 0x8ac07a8083015a 0x15c0048021052a) (w 0x27344ac80ed01ee 0x54c53381bd0182 0x2ac0008719001a 0x1bfc0414033805e))) (q (q (w 0x273407680f508b6 0x2ac01988110a82 0x40178719001a 0x18440a981548067) (w 0x401787190066 0xd140934039801e 0x87409980c1042e 0x1c1c02f806f0996)) (q (w 0x1c6401980f50052 0x3c0068001005e 0x1541e5403b8072 0x1042a180090402) (w 0x3044e6812706e2 0xe7443c8b7908fa 0xec04e804d161a 0xe450e80010e32)))))) (q (q (q (q (q (w 0x3c0198029005e 0x49c020836280a7 0x10626580c1139a 0xe404e803b00a6) (w 0x401787190066 0xce28f875c805f 0xac20e81650f81 0x3406e80f50012)) (q (w 0xac2a482768057 0x37400680d10f46 0x229418480328057 0xbc03a875301ea) (w 0xae01580dd001a 0x15240b38661156d 0x34007802b0f76 0xb1a015c0dd005e))) (q (q (w 0xa400680f511f6 0x1ca43a980dd14ce 0x19441ec402b8056 0xac50d80f50096) (w 0xae00687290052 0xce0d5855f028d 0x109a01cc5ab0ced 0xcc01c829710fa)) (q (w 0x7bc01580f5030a 0x3c017800d01ba 0xae4015887d00c6 0x7bc0c280330072) (w 0x374006800f01ea 0x67c0464033805e 0x4540bd82030b8a 0xe61d9854d0b2e)))) (q (q (q (w 0xa5c10380310d79 0x3d403d83b30a9a 0x116c006803301ba 0xbc015887d0052) (w 0xa5c018403b801e 0x220a01cc3b30072 0xe7401884a30b16 0xe404e88e70082)) (q (w 0x37407a80010076 0x21f422d800d0066 0x6007802f0056 0x51c4a285550d11) (w 0xa40c28001039e 0xbc06e80f50056 0x1684000c00f001a 0x3e1238000801b))) (q (q (w 0x2014c59f0001 0x404000402b820a 0xc607c8000805f 0x2019c0fd0001) (w 0x8cc000403985c2 0x14e0d480008077 0x202ac1b10001 0x6bc000405985ae)) (q (w 0x18e176800080bf 0x2033c7e30001 0x281c000406f8fda 0x1d6508800080e3) (w 0x203dc2510001 0x1a54000407d8b4a 0x21e3bc80008103 0x2046c49b0001))))) (q (q (q (q (w 0x18c4000409185d6 0x2861458000813b 0x2024c0490001 0x86c00040a38c7e) (w 0x2a64948000814b 0x2049c0930001 0x15ac00040a7814e 0x2b65c780008157)) (q (w 0x2059c1610001 0x1f3c35d40018e0a 0x57405040b58e2a 0x145405040b7856e) (w 0x51c15980a08177 0x2de05b805303ea 0x28e02980b30145 0x169c50d818f0699))) (q (q (w 0x1d1c1d687190eca 0xa42cc86050e72 0xeb41fb40b38152 0x1cec3a5831511ca) (w 0x1a3c059870f0e92 0xa439c85990c0a 0x2ce01d80a9001a 0x2f6066841d0251)) (q (w 0xcc0bb40c5823a 0x1e02062c0c5005e 0xeb434f84c10af6 0x168c01d84a90f0e) (w 0x1d2418a873b0e96 0x1d4401480cb8e5a 0x2cc054800d018a 0x25604a8810818b)))) (q (q (q (w 0x1fc069c4130501 0x4a206bc0b1017e 0x15602a80b7132e 0x24ac05bca7b0ced) (w 0x154056803905c6 0x376223803881b3 0x21404080490402 0x20405e80d88103)) (q (w 0x15606280b300aa 0x1b2410080151201 0x28c14b8033005e 0x1540178033016e) (w 0x6f200ac0c50166 0x5400e81750022 0xc0a008c0c50166 0x3fc0924015853a))) (q (q (w 0x1bf4037401d80ce 0x3404c803a80ab 0x1dbc0258645003a 0x2a439c81230162) (w 0xea04cc0550103 0x243ea80b1006a 0xbc019804b0c8a 0x1ce404c80810056)) (q (w 0x1f642f440818152 0x2a44d080848133 0x80400a8718810b 0x24058869300fe) (w 0x12c32287390252 0x2a400685970c3e 0x8fc3ae4015810a 0x191409480b10e8e))))))) (q (q (q (q (q (q (w 0x1fe05487390096 0x1fc02b83ab011d 0xa400687910ed6 0x1fe01d80a90e72) (w 0x3fc00e80150075 0x1d741ac8746802b 0x19ec0b881950eca 0x3c06e401d8b46)) (q (w 0x1440a3820103e6 0x15c04580a506a6 0xec00a8005003a 0x34025863700fe) (w 0x3e01480810152 0x1d1c00aca3d1271 0x7639c804b0ca2 0xa4007802b01da))) (q (q (w 0x128a007c03b0152 0x2e420480518116 0x2c402586370e72 0x48c09280570076) (w 0xa400680110152 0x2c41f8849e80ff 0x132c42686a508be 0x2a439c805507f2)) (q (w 0x1fc01d803101da 0x12c322800f0022 0x22007c081001a 0x107403c401182ca) (w 0xa5426580ad0d92 0xa5c15c89970d4a 0xcc05b80a30022 0x20403f8031005e)))) (q (q (q (w 0x244c3b4400f801e 0x26c32a40118e2a 0xce4471834f00ea 0x51c0ec81d503fa) (w 0xec25b81f1011a 0xea02ac00f0052 0x3c02980798126 0x2060a2807880ff)) (q (w 0x21604880750245 0x22ac008408b8282 0x1c62008c6330c32 0x8ac033825b04fe) (w 0x44171803900f6 0x16642df84fd0292 0x5043c88029096e 0x3c03f80a9014e))) (q (q (w 0x23603384ca8023 0x443c885e10012 0xb2c05480a70116 0x20401d800f00fe) (w 0xb2c0044011801e 0xcc017800f00a6 0x3c008807900ff 0x1a603480868023)) (q (w 0x44450d84890ea5 0xbba03cc00d010a 0x1caa040ca39086a 0x1644058828307e2) (w 0xafc04086b1015e 0x2d4035800900ce 0x34171805903a2 0x191425b89cf0292))))) (q (q (q (q (w 0x2142cc85bf0096 0x44165802900f2 0x504029807f00d2 0x3c05480a7028a) (w 0x2d404c854c80b3 0x85413f86ba80d7 0x114c364408185e6 0xafc03580810e32)) (q (w 0x1ec115876b00ce 0x16fc03c80590072 0x12dc4e785990292 0xb2c0a080110052) (w 0x1a40a2805300fe 0x4600780a9014e 0x1d400480630119 0x1a400881230bc2))) (q (q (w 0x514029807f0596 0xec054800f014e 0x12c31b87dc8023 0x135c385881680b3) (w 0xe411588af04fe 0x1dc033825b123e 0x12dc2cb860700b2 0x15c0348029001a)) (q (w 0x7e40a483930ede 0x2a4053805303fa 0x1d403184ca80b3 0x2402c812300ce) (w 0x1fc03480550aa2 0x5140a080530356 0x44054800f014e 0x12dc48240118076)))) (q (q (q (w 0x29c029869d0052 0x3c00881670152 0xa6413f400f8076 0x66400c4011845e) (w 0x6632083b902fa 0x1d82029c8570b45 0x5fc03640558396 0x4c0f188030d92)) (q (w 0x16643348b5d0d1e 0x54400880550332 0x16e2009c5970c0e 0x1ea41418239002e) (w 0x8244b48019053e 0x17dc008801303da 0x1540d085970c0e 0x16643348b5d0652))) (q (q (w 0x1dba008c1510ec2 0x1dfa009c2c101e2 0xa5c050816f0286 0x21ca00bc00f08ba) (w 0x2842fc816f0286 0x1d3424b87508033 0x15631986850e92 0xd8a02cca790261)) (q (w 0x18e0928123003e 0xf9a034c0cf023d 0x102409b406b8186 0x1b6399872d0a3a) (w 0x3c1b189870251 0xdec4488abe80eb 0x1dac09480570eca 0x18ec18880090192)))))) (q (q (q (q (q (w 0x12dc007800d1436 0x1e6025865b0c6e 0x122414e83850dc5 0x286c44d87530e32) (w 0x1e4030809d001a 0x112c00785970c3e 0x1a639c802900d2 0x1e64e7819702d9)) (q (w 0xfa401484b7001e 0x9c26a406980d2 0x12dc034811f004a 0x266409440258052) (w 0x16b2013c00f06c6 0x20f4029890f06fe 0x1a3401c40538222 0x21c40298591032a))) (q (q (w 0x1872029c5790186 0xa5c029812900ae 0x20f433386c905c6 0x9c003800d0c76) (w 0x12dc012800f0972 0x33c03840278052 0x9e0138005063e 0xa401384b700f1)) (q (w 0x256c3714053801e 0xf8414e80bf0ea6 0x188c364812909ae 0x1a140298197131a) (w 0xa425b80270c66 0x960078025107a 0x15c44889a503d9 0x1dac06482090252)))) (q (q (q (w 0x165c2fb804b0cb6 0x76c28e812c804f 0x30c19b88990812 0xa5c01383e7009e) (w 0x196c2258a1b1136 0x9e2cb861f0096 0x1ce4322834d0e31 0x14e3e8874a809f)) (q (w 0x19c3ae804f0e1e 0x9c39c88670012 0x94014804b001a 0x1940924027801e) (w 0x1642013c027009f 0x1ec34681430b5e 0xe403a800700cb 0x1c0c0ca82e3052e))) (q (q (w 0x20f4012848f0cce 0xe2034c00f004e 0x654171829700ca 0x1424786670e06) (w 0x94013883d00d2 0x22443a94025801e 0x286c025876b0cb6 0x94013c02b0062)) (q (w 0x3442828372804b 0x1962cb85fb00ae 0x219c41e88430d9d 0x2400089cf0292) (w 0x9403285970bee 0xa5c44d4001801e 0x1a64e880c70522 0x4a441e805706e5))))) (q (q (q (q (w 0x4038c0cd023e 0x3c2cb861f00d2 0x50c3884001804a 0xa5c02480a10efe) (w 0x1d6030889b0252 0x1b400b8b650e99 0x2403a81110d9e 0x1a4025863700ca)) (q (w 0x9400085970c3e 0x3c2cb8071001e 0x226a000c027004a 0xa430e401780ba) (w 0x96006812500ae 0x2044013ca5b00dd 0x9402ec0310c92 0x3c48e80018002))) (q (q (w 0x3c0348008804b 0x1a60ac877c80cb 0x1b7436180c11125 0x1d443a582ad0236) (w 0x1a14032802900d2 0x117431b861f0bee 0x3c02585970c66 0x1963b580250002)) (q (w 0x47c41e805701c9 0x3c03280cd0252 0x23d45354065804a 0xd9c23c873680d3) (w 0x147451a8a5b0222 0x1cb4269805480db 0x194414b89a300da 0x824034804b0d92)))) (q (q (q (w 0xcc00480ed001e 0xac0188025005e 0xc62012c00100ca 0x1d343b487410f3a) (w 0xc401580ed004a 0xbc01980090016 0x1662005c00100ca 0x402687070026)) (q (w 0x17438c81230162 0x273404a40018016 0x1740008013929a 0x1e3400740018016) (w 0x15c03087dc8017 0x12c31b8029024a 0x1ba2012c00d0012 0x1f44370405581a6))) (q (q (w 0x1d22032c6d50dbe 0x2c02a870f00a6 0x1ce40068029096e 0x3c012806700fa) (w 0x1db42ba40258002 0x196c41b844b1436 0x343de80538096 0x139c0944055804a)) (q (w 0x1b0c1bd806103ca 0x1d2c4018603157e 0x1d443ed870f0012 0x3c31d831100aa) (w 0x181c30f804b0c6e 0x12dc012800d0b2e 0x1ac02940558052 0x1a602a8025001a)))))))) (q (q (q (q (q (q (w 0x1d2419f80110e95 0x3c02a80690e1e 0x5cc4e740118052 0x1c643e8875c80ab) (w 0x4439c80550eca 0x40078029096e 0x19c00680528023 0x12dc02a40538ea6)) (q (w 0x9400080530052 0x192034c00f0022 0x1a4014800d01a6 0x19c01280530e72) (w 0x1b72032c00f0022 0x1943a8870f00e6 0x4403380530e72 0x28240874011804a))) (q (q (w 0xf0a012c005019e 0x18a029c739146a 0x196001805314b6 0x48a012c00d0049) (w 0x2c025864501ae 0x1ce400684b70002 0x1940088029004a 0x44007800d004a)) (q (w 0x14c05f81288017 0x1f443a4825d131a 0x1d2c00680250e72 0x2c3878029096e) (w 0x2e000800f0022 0x1d42008c9cd106d 0x227c00540258196 0x17c48f803880a7)))) (q (q (q (w 0x17e0248997028e 0x18402d82a90d7d 0x179c15c8129015a 0xacc15b859700be) (w 0x3c12e8019052e 0x2c014800d096e 0x20da02dc0530002 0x28d40048a9110ce)) (q (w 0x191405880c1018e 0x16c091804b0cb6 0x14e005800d00a6 0x1b2410380450d7d) (w 0x9740508921052e 0x196c0084045896e 0x1144c680250096 0x4a40118021021e))) (q (q (w 0x14c00280cd023e 0x2c01484b7001a 0x1e3a002c001001e 0xa402586511436) (w 0x14015803101da 0x2403081bc800b 0x7c02a80008017 0x49401484b70246)) (q (w 0x60078005009a 0x44a689cd0015 0x140918125003e 0x1c1c281854a8003) (w 0x19c3e883a88017 0x1c6400588670012 0x7c02b8707009a 0x2e40098123024a))))) (q (q (q (q (w 0xa4041800d0002 0x1c1c00781230162 0x6002805d000a 0x5a002c40904ad) (w 0x3c2cb87190c3e 0xe44016838a8017 0x269c3e3888b1132 0x4215800b02e6)) (q (w 0x10540078029096e 0x2c12d80368017 0x2e06a800f082a 0x283c24f839d07b9) (w 0xd405c84090946 0x191450e83210c76 0x2baa008c7390096 0x4438c832b000a))) (q (q (w 0x3425b81230162 0x403e87390b32 0x1c0318005801e 0x1e00780290016) (w 0x9f2005c00d0791 0x22040058485085e 0x17ec50180d10856 0xdcc15680da8017)) (q (w 0x280c0058597006e 0x3442fd807d00ae 0x12401c400b8dd2 0x1e7c02b81950252) (w 0xa5c050814903da 0x199c36485f705c6 0x62008c83d0b2e 0x12dc008825d005a)))) (q (q (q (w 0x44c3b54011801e 0x6615180368027 0x2c00488670022 0x3c0008029000e) (w 0x3a003c007129a 0x1c027800300c6 0x48c05f84148007 0xb4565400780ce)) (q (w 0xc003800f0002 0xf8c08d86288013 0xdc3b289cf087a 0x1b3c0b680eb044e) (w 0x98c0a1814504be 0x21a4171803900f6 0x18dc30f85f70d0a 0x10c02585970c66))) (q (q (w 0xa425b80c306c6 0x4940338123017e 0x1c0078001139a 0x1a0a001c0090006) (w 0x494091801f000a 0x265c01480070006 0xfa002c12310ce 0x1a842658457052e)) (q (w 0xb8c2cb861f0002 0x1344d080490072 0x48c00f83630086 0xc0928005001e) (w 0x1c43e8040800f 0x7c1b189a10002 0x48c0028125001e 0x2bea003c003009a)))))) (q (q (q (q (q (w 0x21b418784cb0122 0xd4009868900ee 0x2c400089a1000e 0xf4026800d096e) (w 0x14091801f06c6 0x12c3228637024a 0x18cc34285970bee 0xc3838029001e)) (q (w 0x10fc03c8050800f 0x13400684b700ae 0x1c4e6804b0c6e 0x48c00f80290002) (w 0x260078003024a 0x18d4199863b00b1 0x18dc25b87470742 0xdf431986850096))) (q (q (w 0x15404481328017 0x21ac1be800b0c22 0x2412b84090946 0x166400389cd0e32) (w 0x134000800f001a 0x7c02b80b10e0e 0x140018123024a 0xa42001c029096e)) (q (w 0x195c39c40058176 0x187c03780170aca 0xac02585970ca2 0x541fc400781da) (w 0x27c00e40098e0e 0x240038b0d0f1a 0x12dc076804b0ca2 0x11c018802b143a)))) (q (q (q (w 0xcc0178001001e 0x1ba2005c0290006 0xdc59887190ce6 0x132c00785970c3e) (w 0x3600180310016 0xcc01789a30009 0x1bc066802d0006 0xa002c00f0006)) (q (w 0x5ac4d3401180de 0x1cc4456872e8027 0x1cfc456873c802f 0x52426b8017002a) (w 0xa5c0508a6b10e6 0x2ac02580370ca2 0x44009802b01da 0x2c265800d000a))) (q (q (w 0xa425b80030062 0x117c3c74005801e 0x19440048007161a 0xac01880ed0096) (w 0xbc000800f008e 0x1e01480030066 0x1c01884cb0031 0x16001800f000a)) (q (w 0x21a4179863d0e31 0x10dc04b4007806e 0x2607480e3051a 0x12c22f86510f1d) (w 0xac076843f093e 0xa400080050006 0x165c30f80068017 0x1c1c00a821c800f))))) (q (q (w 0x1bc52d8007001b 0xc4076804b0ca2 0x194400640078056 0x2414b804b006e) (w 0x9c1b1801b0042 0x2c00380c112b2 0x400780050052 0xac018802f01da)) (q (w 0x3b0006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h62 h79 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨(R Z403 u80 80),(R (R Z1364 u31 31) u59 59),(R u63 Z2388 63),Z3817⟩,⟨(R u79 Z658 79),(R u32 (R Z1630 u31 31) 32),Z2710,Z4025⟩,⟨(R u82 Z997 82),(R u39 Z2016 39),(R Z3092 u59 59),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1218,Z2242,Z3620⟩,⟨(R u65 Z449 65),Z1403,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3866⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z1794 u97 97) u103 103),Z2782,Z4059⟩,⟨Z1039,(R Z2060 u103 103),(R u127 (R u125 Z3166 125) 127),Z1039⟩⟩,⟨⟨(R u65 Z231 65),Z1262,Z2269,Z3719⟩,⟨(R u79 Z544 79),(R Z1443 u96 96),(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z4129⟩,⟨(R u18 Z1081 18),Z2106,Z3335,(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1319 82),Z2330,Z3765⟩,⟨Z611,(R Z1494 u95 95),Z2656,Z3935⟩,⟨Z951,(R u34 Z1917 34),(R Z2962 u123 123),Z4159⟩,⟨Z1129,(R u98 Z2158 98),Z3496,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1191 32),Z2223,Z3582⟩,⟨(R u1 Z420 1),Z1375,(R u63 (R u39 Z2399 39) 63),Z3830⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z4034⟩,⟨(R u82 Z1007 82),(R u39 Z2021 39),Z3111,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1234 u96 96),Z2254,Z3639⟩,⟨Z497,(R u32 Z1411 32),Z2499,Z3881⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1802 34),(R (R Z2804 u114 114) u126 126),(R (R Z4064 u62 62) u126 126)⟩,⟨Z1051,Z2070,(R u63 Z3269 63),Z1051⟩⟩,⟨⟨Z244,Z1273,Z2276,Z3733⟩,⟨(R u79 Z551 79),Z1452,Z2623,Z3914⟩,⟨Z917,(R u39 Z1866 39),Z2912,Z4135⟩,⟨(R u18 Z1088 18),(R Z2115 u97 97),Z3357,(R u18 Z1088 18)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1328 82),Z2344,Z3787⟩,⟨(R Z616 u80 80),(R u32 Z1503 32),(R Z2673 u50 50),(R (R Z3939 u62 62) u126 126)⟩,⟨Z962,(R u98 Z1937 98),(R (R Z2990 u50 50) u62 62),Z4163⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3517,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1199 32),Z2229,Z3594⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2453,Z3841⟩,⟨(R Z718 u80 80),Z1746,(R u125 Z2735 125),Z4044⟩,⟨(R u82 Z1011 82),Z2051,(R (R Z3120 u123 123) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1242,Z2258,Z3682⟩,⟨Z512,Z1423,Z2525,Z3885⟩,⟨Z792,(R u34 Z1814 34),(R Z2880 u55 55),Z4119⟩,⟨Z1063,Z2080,(R u63 (R u32 Z3273 32) 63),Z1063⟩⟩,⟨⟨Z282,(R Z1285 u81 81),(R Z2299 u61 61),Z3739⟩,⟨(R u79 Z557 79),(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨Z935,Z1887,(R (R Z2935 u59 59) u61 61),Z4139⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3451,(R u82 Z1107 82)⟩⟩,⟨⟨Z353,(R u82 Z1334 82),Z2359,Z3794⟩,⟨Z637,(R (R Z1550 u96 96) u126 126),Z2681,Z3952⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),Z3007,(R Z967 u81 81)⟩,⟨Z1156,(R Z2191 u59 59),Z3538,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1211,Z2235,Z3614⟩,⟨(R u65 Z441 65),(R u32 Z1395 32),Z2460,Z3854⟩,⟨Z722,(R u39 Z1765 39),Z2756,(R (R Z4049 u62 62) u126 126)⟩,⟨Z1027,Z2055,(R u127 (R u125 Z3162 125) 127),Z1027⟩⟩,⟨⟨(R u1 Z207 1),Z1251,Z2265,Z3688⟩,⟨(R Z533 u15 15),Z1430,Z2594,Z3900⟩,⟨(R u32 Z796 32),(R u98 Z1836 98),Z2897,(R (R Z4123 u62 62) u126 126)⟩,⟨(R Z1072 u81 81),Z2093,Z3325,(R Z1072 u81 81)⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1299 18),Z2309,Z3758⟩,⟨Z569,Z1481,Z2652,Z3929⟩,⟨(R Z940 u17 17),(R u34 Z1906 34),Z2946,Z4155⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3489,(R u82 Z1115 82)⟩⟩,⟨⟨Z383,Z1344,(R Z2378 u126 126),Z3803⟩,⟨(R u79 Z647 79),(R u32 Z1623 32),(R Z2696 u114 114),Z3959⟩,⟨(R u18 Z974 18),(R (R u39 Z1983 39) u55 55),Z3071,(R u18 Z974 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2200,Z3546,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1184 32),(R Z2220 u123 123),Z3577⟩,⟨(R Z405 u80 80),(R (R Z1366 u31 31) u59 59),(R u63 (R u39 Z2390 39) 63),Z3823⟩,⟨(R u79 Z659 79),(R u32 (R Z1631 u31 31) 32),Z2719,Z4030⟩,⟨(R u82 Z998 82),(R u39 Z2018 39),(R Z3093 u59 59),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1224,Z2250,Z3632⟩,⟨(R u65 Z450 65),Z1404,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3868⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z1795 u97 97) u103 103),Z2783,Z4060⟩,⟨Z1043,Z2064,(R (R u125 Z3175 125) u126 126),Z1043⟩⟩,⟨⟨(R u65 Z232 65),Z1264,Z2271,Z3721⟩,⟨(R u79 Z545 79),(R Z1445 u96 96),(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨(R u82 Z907 82),Z1852,(R (R Z2909 u119 119) u128 128),Z4130⟩,⟨(R u18 Z1082 18),(R Z2111 u97 97),Z3337,(R u18 Z1082 18)⟩⟩,⟨⟨Z329,(R u82 Z1322 82),Z2331,Z3773⟩,⟨(R Z612 u80 80),Z1500,Z2664,Z3936⟩,⟨Z952,(R u34 Z1918 34),Z2965,Z4160⟩,⟨Z1132,(R u98 Z2160 98),Z3498,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1192,Z2224,Z3587⟩,⟨(R u1 Z421 1),Z1381,Z2435,Z3833⟩,⟨Z694,(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z4039⟩,⟨(R u82 Z1008 82),Z2025,Z3117,(R u82 Z1008 82)⟩⟩,⟨⟨Z139,Z1235,Z2255,Z3641⟩,⟨(R Z509 u66 66),(R u32 Z1412 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3882⟩,⟨(R u32 Z789 32),(R u34 Z1810 34),Z2859,Z4114⟩,⟨Z1052,Z2074,(R u63 Z3270 63),Z1052⟩⟩,⟨⟨Z276,Z1274,Z2281,Z3735⟩,⟨Z554,Z1455,Z2630,Z3915⟩,⟨Z922,(R u39 Z1867 39),Z2922,Z4136⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3397,(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1329 82),(R Z2354 u62 62),Z3789⟩,⟨(R Z617 u80 80),Z1532,Z2678,Z3944⟩,⟨Z963,(R u98 Z1942 98),(R (R Z2991 u50 50) u62 62),(R (R Z4164 u62 62) u126 126)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2172,Z3521,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1200 32),Z2230,Z3595⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),Z2456,Z3847⟩,⟨(R Z719 u80 80),(R u39 Z1751 39),(R u125 Z2744 125),Z4045⟩,⟨(R u82 Z1012 82),Z2052,(R (R Z3122 u123 123) u128 128),(R u82 Z1012 82)⟩⟩,⟨⟨Z194,Z1245,Z2259,Z3683⟩,⟨Z522,Z1424,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3886⟩,⟨(R u32 Z793 32),(R u98 Z1826 98),(R Z2881 u55 55),Z4120⟩,⟨Z1064,Z2083,(R u63 (R u32 Z3274 32) 63),Z1064⟩⟩,⟨⟨Z289,(R Z1286 u81 81),(R Z2300 u61 61),Z3741⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3922⟩,⟨Z936,(R (R Z1899 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),(R (R Z4140 u62 62) u126 126)⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3456,(R u82 Z1109 82)⟩⟩,⟨⟨Z360,Z1337,Z2368,Z3799⟩,⟨Z638,(R u32 Z1617 32),Z2682,Z3955⟩,⟨(R Z969 u81 81),(R u39 Z1962 39),(R (R Z3012 u114 114) u126 126),(R Z969 u81 81)⟩,⟨Z1158,(R Z2193 u59 59),Z3540,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1212,Z2236,Z3616⟩,⟨(R u65 Z443 65),(R u32 Z1399 32),Z2472,Z3858⟩,⟨(R Z723 u80 80),Z1766,Z2757,Z4054⟩,⟨Z1032,Z2056,(R u127 (R u125 Z3163 125) 127),Z1032⟩⟩,⟨⟨(R u1 Z211 1),Z1254,Z2266,Z3697⟩,⟨(R u79 Z539 79),Z1436,Z2598,Z3901⟩,⟨(R u32 Z797 32),(R u98 Z1837 98),Z2898,Z4124⟩,⟨(R Z1074 u81 81),Z2094,Z3327,(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1302 18),(R u125 Z2321 125),Z3762⟩,⟨Z572,(R u125 Z1482 125),Z2653,Z3930⟩,⟨(R Z941 u17 17),(R u34 Z1910 34),Z2948,Z4156⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3491,(R u82 Z1119 82)⟩⟩,⟨⟨Z386,Z1355,(R Z2379 u126 126),Z3806⟩,⟨(R u79 Z648 79),(R u32 (R Z1627 u31 31) 32),(R Z2697 u114 114),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u18 Z981 18),(R (R u39 Z1984 39) u55 55),Z3085,(R u18 Z981 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3553,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),(R u63 Z2394 63),Z3826⟩,⟨(R u79 Z660 79),(R u34 Z1720 34),(R (R Z2721 u55 55) u61 61),Z4032⟩,⟨(R u82 Z999 82),(R u39 Z2019 39),(R Z3094 u59 59),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2252,Z3635⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),(R (R Z2487 u80 80) u128 128),Z3875⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1799,Z2795,Z4061⟩,⟨(R Z1046 u17 17),Z2065,(R u63 Z3235 63),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),Z1265,Z2273,Z3722⟩,⟨Z548,(R Z1446 u96 96),(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),(R (R Z2910 u119 119) u128 128),Z4131⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3339,(R u18 Z1083 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1323 82),Z2333,Z3774⟩,⟨(R Z613 u80 80),(R u32 Z1501 32),(R Z2670 u50 50),Z3937⟩,⟨Z960,(R u34 Z1922 34),Z2968,(R (R Z4161 u62 62) u126 126)⟩,⟨Z1135,(R u98 Z2161 98),Z3505,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z1196 32),Z2226,Z3589⟩,⟨(R u1 Z423 1),(R Z1388 u95 95),Z2448,Z3835⟩,⟨Z695,(R u98 Z1739 98),(R u125 Z2731 125),Z4040⟩,⟨(R u82 Z1009 82),Z2028,(R (R Z3118 u123 123) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1236,Z2256,Z3661⟩,⟨(R Z510 u66 66),(R u32 Z1413 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3883⟩,⟨Z790,(R u34 Z1811 34),Z2872,Z4115⟩,⟨Z1053,Z2076,(R u63 (R u32 Z3271 32) 63),Z1053⟩⟩,⟨⟨Z277,Z1277,Z2285,Z3737⟩,⟨(R u79 Z555 79),Z1464,Z2636,Z3916⟩,⟨Z926,(R u39 Z1868 39),(R (R Z2933 u59 59) u61 61),Z4137⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3422,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1331 82),Z2356,Z3791⟩,⟨Z618,Z1534,Z2679,Z3945⟩,⟨(R Z964 u81 81),(R u98 Z1943 98),Z2994,(R (R Z4166 u62 62) u126 126)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2174,Z3524,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1202 32),Z2231,Z3596⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),Z2458,Z3848⟩,⟨(R Z720 u80 80),(R u39 Z1763 39),(R Z2749 u119 119),Z4046⟩,⟨Z1023,Z2053,(R Z3123 u128 128),Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1247,Z2261,Z3684⟩,⟨Z528,Z1428,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3895⟩,⟨(R u32 Z794 32),(R u98 Z1827 98),(R Z2883 u55 55),Z4121⟩,⟨Z1065,(R Z2086 u33 33),Z3317,Z1065⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),(R Z2302 u61 61),Z3745⟩,⟨Z562,(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨Z937,(R (R Z1900 u97 97) u103 103),(R u125 Z2943 125),Z4153⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3458,(R u82 Z1113 82)⟩⟩,⟨⟨Z377,Z1341,Z2370,Z3800⟩,⟨(R u79 Z645 79),(R u32 Z1618 32),Z2690,Z3956⟩,⟨(R u18 Z971 18),(R (R u39 Z1979 39) u55 55),(R (R Z3016 u114 114) u126 126),(R u18 Z971 18)⟩,⟨Z1167,(R Z2195 u59 59),Z3542,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1214,Z2240,Z3618⟩,⟨(R u65 Z446 65),(R u32 Z1400 32),(R (R Z2482 u111 111) u128 128),Z3860⟩,⟨(R u79 Z761 79),Z1780,(R (R Z2778 u50 50) u62 62),Z4055⟩,⟨Z1037,Z2057,(R u127 (R u125 Z3164 125) 127),Z1037⟩⟩,⟨⟨(R u65 Z221 65),(R Z1256 u17 17),Z2267,Z3716⟩,⟨Z541,Z1440,Z2604,Z3902⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),Z2904,Z4127⟩,⟨Z1076,Z2102,Z3328,Z1076⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1306 18),(R Z2324 u111 111),Z3763⟩,⟨Z590,(R u125 Z1491 125),Z2654,Z3931⟩,⟨Z948,(R u34 Z1911 34),(R u125 Z2956 125),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3493,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1362 u31 31),(R Z2380 u126 126),Z3810⟩,⟨(R u79 Z656 79),(R u32 (R Z1628 u31 31) 32),(R Z2699 u114 114),Z4017⟩,⟨(R u18 Z983 18),Z2011,Z3086,(R u18 Z983 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3561,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1190 32),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨(R u1 Z417 1),Z1370,(R u63 (R u39 Z2396 39) 63),Z3829⟩,⟨Z669,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2722 u55 55) u61 61),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u82 Z1000 82),(R u39 Z2020 39),(R Z3096 u59 59),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1229 u96 96),Z2253,Z3637⟩,⟨Z455,(R u32 Z1407 32),Z2488,Z3880⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1800 34),(R (R Z2801 u114 114) u126 126),Z4063⟩,⟨(R Z1048 u17 17),Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),Z1267,Z2275,Z3724⟩,⟨(R u79 Z550 79),Z1447,(R (R Z2620 u55 55) u59 59),Z3913⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1855 39),(R Z2911 u128 128),(R (R Z4132 u62 62) u126 126)⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),Z3341,(R u18 Z1087 18)⟩⟩,⟨⟨Z332,(R u82 Z1325 82),Z2342,Z3786⟩,⟨(R Z614 u80 80),(R u32 Z1502 32),(R Z2671 u50 50),Z3938⟩,⟨Z961,(R u98 Z1932 98),Z2969,Z4162⟩,⟨Z1141,(R u98 Z2163 98),Z3506,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1197 32),Z2228,Z3591⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),Z2450,Z3837⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2733,Z4041⟩,⟨(R u82 Z1010 82),Z2031,(R (R Z3119 u123 123) u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1239,Z2257,Z3680⟩,⟨(R Z511 u66 66),Z1418,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3884⟩,⟨(R u32 Z791 32),(R u34 Z1813 34),Z2878,Z4118⟩,⟨Z1057,Z2077,(R u63 Z3272 63),Z1057⟩⟩,⟨⟨Z281,(R Z1282 u81 81),(R Z2297 u61 61),Z3738⟩,⟨(R u79 Z556 79),(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R (R Z3917 u62 62) u126 126)⟩,⟨Z934,(R Z1877 u33 33),(R (R Z2934 u59 59) u61 61),Z4138⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3439,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1332 82),Z2357,Z3792⟩,⟨Z628,(R (R Z1549 u96 96) u126 126),Z2680,Z3951⟩,⟨(R Z966 u81 81),(R u98 Z1944 98),Z2995,(R (R Z4167 u62 62) u126 126)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2179,Z3536,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1205,Z2233,Z3613⟩,⟨(R u65 Z440 65),Z1394,Z2459,Z3849⟩,⟨(R Z721 u80 80),(R u39 Z1764 39),Z2753,Z4048⟩,⟨Z1025,Z2054,(R u127 (R u125 Z3161 125) 127),Z1025⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2262,Z3686⟩,⟨Z532,Z1429,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3896⟩,⟨Z795,(R u98 Z1828 98),(R Z2884 u55 55),Z4122⟩,⟨(R Z1071 u81 81),Z2091,Z3318,(R Z1071 u81 81)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R u125 Z2308 125),Z3756⟩,⟨Z565,(R u125 Z1480 125),Z2647,Z3924⟩,⟨(R Z938 u17 17),Z1905,(R u125 Z2944 125),Z4154⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3488,(R u82 Z1114 82)⟩⟩,⟨⟨Z378,Z1343,(R Z2376 u126 126),Z3801⟩,⟨(R u79 Z646 79),(R u32 Z1620 32),Z2691,Z3957⟩,⟨(R u18 Z972 18),(R (R u39 Z1982 39) u55 55),(R (R Z3017 u114 114) u126 126),(R u18 Z972 18)⟩,⟨(R Z1176 u95 95),(R Z2196 u59 59),Z3543,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1215,Z2241,Z3619⟩,⟨(R u65 Z447 65),(R u32 Z1401 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3861⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1792,(R (R Z2779 u50 50) u62 62),Z4056⟩,⟨Z1038,(R Z2059 u103 103),(R u127 (R u125 Z3165 125) 127),Z1038⟩⟩,⟨⟨(R u65 Z225 65),(R Z1259 u17 17),Z2268,Z3718⟩,⟨(R u79 Z543 79),(R Z1441 u96 96),Z2610,Z3907⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z4128⟩,⟨(R u18 Z1077 18),Z2103,Z3333,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 Z319 39),(R u82 Z1316 82),Z2329,Z3764⟩,⟨Z607,(R u125 Z1493 125),Z2655,Z3934⟩,⟨Z950,(R u34 Z1916 34),(R u125 Z2957 125),Z4158⟩,⟨Z1126,(R u98 Z2157 98),Z3495,Z1126⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1363 u31 31) u59 59),(R u63 Z2385 63),Z3813⟩,⟨(R u79 Z657 79),(R u32 (R Z1629 u31 31) 32),Z2700,Z4023⟩,⟨(R u18 Z985 18),(R u39 Z2013 39),Z3091,(R u18 Z985 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3572,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
