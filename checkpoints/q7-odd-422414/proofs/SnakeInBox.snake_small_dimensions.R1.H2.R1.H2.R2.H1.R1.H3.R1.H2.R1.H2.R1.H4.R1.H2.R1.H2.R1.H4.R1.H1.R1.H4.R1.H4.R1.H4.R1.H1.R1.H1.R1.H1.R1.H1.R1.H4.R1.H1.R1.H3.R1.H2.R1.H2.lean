import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13087752250) (lf 548871) (lf 548871)) (lf 129204361732267) (lf 16174948497) (lf 3482023)) (node (lf 2080497671) (lf 63225878454323) (lf 1794139) (lf 3293509)) (node (lf 7896026202252887867526) (lf 102816351084699) (lf 196819561496646) (lf 3187075)) (node (lf 1302673) (lf 1646665) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 2617368583) (lf 1876163) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 120410953375891) (lf 3473695)) (node (lf 10035389090457605734408) (lf 8929043885775664726162) (lf 51133398294557) (lf 3424599)) (node (lf 32437673615371) (lf 8389107757) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 1417379) (lf 1663051) (lf 8389566579) (lf 11677319203))) (node (node (node (lf 22541666230281) (lf 14630559834) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899384334) (lf 14564368533) (lf 3457327)) (node (lf 14161240211) (lf 16443220149) (lf 14832738461) (lf 3457383)) (node (lf 120409073868939) (lf 2621488) (lf 68727060930637) (lf 138548129792016)) (node (lf 100617059377319) (lf 6241787981) (lf 1990839) (lf 15704342563))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 3288702993) (lf 972895731106496662) (lf 3391803)) (node (lf 30238247673863) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 17044242358287) (lf 1679561) (lf 9298240007367613317292) (lf 133051108442136)) (node (lf 15637815465) (lf 1504253957957566478) (lf 139104664395965) (lf 128654538260526)))) (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 63228026200147) (lf 3457297)) (node (lf 87420906365063) (lf 63225610002451) (lf 12765570287955625000986) (lf 3359055)) (node (lf 1261056275853262856) (lf 103366643761306) (lf 1908841) (lf 3416479)) (node (lf 1253521) (lf 5973352521) (lf 1666395641519685682) (lf 100066161770526))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 8929206032956583854226) (lf 3195173)) (node (lf 1812127763) (lf 7852171315) (lf 68725718491165) (lf 3342681)) (node (lf 102815008792731) (lf 139100906021045) (lf 130307900137643) (lf 95667175669776)) (node (lf 1876137) (lf 7181262859) (lf 8389566549) (lf 12482723875))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 1761367) (lf 3162419)) (node (lf 15944596496403) (lf 170427993702438) (lf 6376087639) (lf 3391851)) (node (lf 8043618172539877081226) (lf 614467) (lf 110016824881924623227781164) (lf 10939990040)) (node (lf 819750800901554310) (lf 14832738507) (lf 206715971502168) (lf 16241279011))) (node (node (lf 918828891648401546) (lf 7583703057) (lf 5973401625) (lf 3350935)) (node (lf 47832446984211) (lf 1531963) (lf 827491) (lf 3391859)) (node (lf 1288081172555055126) (lf 1876173) (lf 1657386792527921200) (lf 10940022812)) (node (lf 32438747504683) (lf 7583965261) (lf 139104597278908) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 138550948364346) (lf 1335435) (lf 1335435)) (lf 8633913991695816810658) (lf 63228026183699) (lf 3490073)) (node (lf 96217938911367) (lf 102816619602099) (lf 121510733439131) (lf 3490127)) (node (lf 32437673631771) (lf 4094124085) (lf 860201) (lf 3359103)) (node (lf 352291) (lf 14564270279) (lf 16443662515) (lf 117658348077086))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 6241853525) (lf 3326245)) (node (lf 5570256915) (lf 12416622771) (lf 14832853149) (lf 3539291)) (node (lf 102814874558603) (lf 851282596235411612) (lf 129758144315562) (lf 13087408144)) (node (lf 1026919682631073954) (lf 1053962173263995074) (lf 139104664576181) (lf 1335363))) (node (node (node (lf 2885902347) (lf 16107044965) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 12617996333166656897094) (lf 3391797)) (node (lf 954848893111279762) (lf 12416639155) (lf 6376054815) (lf 3178861)) (node (lf 10478164998020038606868) (lf 1663171) (lf 139104127639757) (lf 10201096216)) (node (lf 3288670217) (lf 15906513101) (lf 2072701) (lf 100067235512366))) (node (node (lf 1140973575) (lf 97318524493969) (lf 14564384981) (lf 3473729)) (node (lf 118207768879251) (lf 32439015923739) (lf 1876195) (lf 3342709)) (node (lf 10671579287) (lf 5839069255) (lf 132507057856689) (lf 13087506460)) (node (lf 58827831894059) (lf 7583965201) (lf 3187075) (lf 119858981978166)))) (node (node (node (node (lf 873787397950750854) (lf 14631329882) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288703019) (lf 118211795902611) (lf 3522845)) (node (lf 44533509398543) (lf 102816619585683) (lf 120960977617050) (lf 3277139)) (node (lf 50029725442059) (lf 68723570860061) (lf 131957033566376) (lf 3473791)) (node (lf 1400995) (lf 15638077641) (lf 16309182643) (lf 128653464518686))) (node (node (node (lf 13355901063) (lf 128657222615126) (lf 13355901063) (lf 13355901063)) (lf 26941189349391) (lf 16443416787) (lf 3244331)) (node (lf 10403111059) (lf 12685090997) (lf 139103053766813) (lf 3309923)) (node (lf 102815008776331) (lf 21475328048) (lf 62129722712141) (lf 15369109520)) (node (lf 3691372583) (lf 1679437) (lf 1135041812513980596) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 3288719401) (lf 14564384979) (lf 3473719)) (node (lf 47830433718291) (lf 12282388631) (lf 1777873) (lf 3285391)) (node (lf 14832345243) (lf 11953940565911115726914) (lf 139104127393965) (lf 10201374744)) (node (lf 12416524455) (lf 5436432399) (lf 1711436585663037500) (lf 117659421818926))) (node (node (lf 25840603750411) (lf 1080961228892078224) (lf 119311441666201) (lf 3178821)) (node (lf 118208171532435) (lf 1414162721943142426) (lf 7047241799) (lf 3424633)) (node (lf 10671595673) (lf 581639) (lf 132506990543024) (lf 15369207836)) (node (lf 90068884478223274941366282) (lf 132505178579089) (lf 3293443) (lf 131953610063926))))) (node (node (node (node (node (lf 548883) (lf 117660227125306) (lf 548883) (lf 548883)) (lf 102815948431499) (lf 1080978823225868432) (lf 3514795)) (node (lf 3154239495) (lf 63225475784723) (lf 52233044189267) (lf 3342661)) (node (lf 13745439023113) (lf 846779546229620890) (lf 196819561496614) (lf 3219847)) (node (lf 10537345169) (lf 5436416071) (lf 63228563054643) (lf 10603487262))) (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 7315234829) (lf 133605361344659) (lf 3490079)) (node (lf 14026940559) (lf 8929061900174174208146) (lf 51133398229021) (lf 3473751)) (node (lf 50029859659787) (lf 8389107741) (lf 1630362445917274154) (lf 86871082516496)) (node (lf 1482915) (lf 6107537483) (lf 7852679253) (lf 11678277678))) (node (node (node (lf 40133852274697) (lf 15369715802) (lf 40133852274697) (lf 40133852274697)) (lf 1360112928808026126) (lf 16443482325) (lf 3506479)) (node (lf 14161436819) (lf 16443154581) (lf 16980353181) (lf 3506535)) (node (lf 6862900449933387776138) (lf 21475328048) (lf 68727060930605) (lf 85772107743256)) (node (lf 96218610196615) (lf 7315529805) (lf 1761463) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 1777753) (lf 3506491)) (node (lf 47832447000599) (lf 101717040857240) (lf 1053967672365564066) (lf 3482023)) (node (lf 52228882915351) (lf 1745097) (lf 1974385) (lf 138548666662936)) (node (lf 15637881001) (lf 1504253957957533710) (lf 139104127525053) (lf 131953073193006)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 63227623530515) (lf 3522833)) (node (lf 96216999387271) (lf 63225878437907) (lf 12765570287955624935450) (lf 3408207)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 925801) (lf 3441021)) (node (lf 86871888822416) (lf 7047094345) (lf 1666395090623021106) (lf 102265185058846))) (node (node (node (lf 10134560903) (lf 16241279043) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 1744981) (lf 3227941)) (node (lf 3422740499) (lf 4094074901) (lf 14832853205) (lf 3359067)) (node (lf 120407194837147) (lf 103916399599773) (lf 129207851638955) (lf 100065222246416)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 8389566517) (lf 12483584058))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 48934106587159) (lf 3195187)) (node (lf 29139004497941) (lf 170427993702422) (lf 778331) (lf 3457387)) (node (lf 1286173) (lf 680003) (lf 139104396091627) (lf 95667712540696)) (node (lf 1384489) (lf 15906480331) (lf 25233883240) (lf 16241680498))) (node (node (lf 1171471) (lf 91882494582086001678942224) (lf 5973385241) (lf 3375425)) (node (lf 30238650327047) (lf 33539064487979) (lf 860261) (lf 3424627)) (node (lf 1288081172555055118) (lf 1876181) (lf 1657386792527724592) (lf 95667980976156)) (node (lf 58827026571307) (lf 5436448785) (lf 139104060407996) (lf 12214362166)))) (node (node (node (node (lf 1597579) (lf 14362001475) (lf 1597579) (lf 1597579)) (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 3522841)) (node (lf 711647915559436422) (lf 102816485367955) (lf 121510733373595) (lf 3539279)) (node (lf 50029859676187) (lf 4094124077) (lf 7584161865) (lf 3383707)) (node (lf 417827) (lf 15638012103) (lf 134706483585203) (lf 119857371365406))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 7852466261) (lf 3211559)) (node (lf 5570453523) (lf 12685058227) (lf 139103053766869) (lf 3318163)) (node (lf 120409073885339) (lf 1135011022429913244) (lf 129207784521898) (lf 117657408552976)) (node (lf 1368103) (lf 981896882577490058) (lf 134706483601589) (lf 1597603))) (node (node (node (lf 5033385995) (lf 16108003440) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 12617996333166656897046) (lf 3359031)) (node (lf 1237015) (lf 12416639143) (lf 778271) (lf 3244397)) (node (lf 10478164998020038606860) (lf 1728707) (lf 139104127639725) (lf 13087473688)) (node (lf 7046832169) (lf 15906611405) (lf 68727329366109) (lf 102266258800686))) (node (node (lf 25840603766799) (lf 132503030849705) (lf 119311441764505) (lf 3506497)) (node (lf 118208171548823) (lf 1414163272303001642) (lf 1908965) (lf 3252619)) (node (lf 10671579279) (lf 598087) (lf 132507057660081) (lf 117658213859356)) (node (lf 58827026554891) (lf 12396716465226405969936) (lf 3227907) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 827459) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 133605361361107) (lf 3359007)) (node (lf 10035244958226898321416) (lf 133603213631667) (lf 120960977551514) (lf 3293523)) (node (lf 50031738724379) (lf 4094074909) (lf 128108407095464) (lf 3506559)) (node (lf 1466531) (lf 15638143177) (lf 133605898215603) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 14295916693) (lf 3309867)) (node (lf 12013723795) (lf 12416622741) (lf 16980353237) (lf 3342691)) (node (lf 120407194820747) (lf 21475328048) (lf 62129722712109) (lf 128652524994576)) (node (lf 3154436103) (lf 5436448843) (lf 1103514964915290292) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 3288719377) (lf 14430134471) (lf 3506487)) (node (lf 17044108140551) (lf 12282290327) (lf 14765719760) (lf 3375473)) (node (lf 14832607389) (lf 1646787) (lf 9298240007368016167116) (lf 15369175064)) (node (lf 15637749927) (lf 6376005703) (lf 1711436585662906428) (lf 119858445107246))) (node (node (lf 2080497675) (lf 1466419) (lf 14564368537) (lf 3195205)) (node (lf 100615985488007) (lf 103916399648939) (lf 7047241767) (lf 3449251)) (node (lf 10671595665) (lf 118210990497927) (lf 132506722107568) (lf 128653330300956)) (node (lf 90068884532266470469812234) (lf 16174948553) (lf 3326211) (lf 133053121708086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 1728595) (lf 3547567)) (node (lf 3154370575) (lf 32439284424723) (lf 51133398278171) (lf 3424585)) (node (lf 48929945346057) (lf 103366643826858) (lf 196819561267238) (lf 3375485)) (node (lf 1286297) (lf 5973286983) (lf 1666395641519816786) (lf 10940039198))) (node (node (node (lf 2617434119) (lf 15705071722) (lf 2617434119) (lf 2617434119)) (lf 90673421238059478307651596) (lf 8043744303020015894674) (lf 3522847)) (node (lf 1204243) (lf 1482805) (lf 68725718605853) (lf 3490135)) (node (lf 50031738740763) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 9663963152)) (node (lf 1417385) (lf 7181393995) (lf 7852679221) (lf 12214255651))) (node (node (node (lf 756688309946753158) (lf 128657491050586) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524510375) (lf 16443416725) (lf 3522863)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 139103053717661) (lf 3539303)) (node (lf 8043492070650799079562) (lf 1597507) (lf 68726792233005) (lf 86871619387416)) (node (lf 100617059360903) (lf 7315628109) (lf 16242098358) (lf 16107044899))) (node (node (node (lf 15944059559947) (lf 138554572243056) (lf 15944059559947) (lf 15944059559947)) (lf 3288670225) (lf 5973401685) (lf 3522875)) (node (lf 30238650327059) (lf 101717040758936) (lf 1089996469384528034) (lf 3539313)) (node (lf 52228882915343) (lf 1876169) (lf 62129722695729) (lf 86871887822876)) (node (lf 8560118009301034123400) (lf 1504253957554880526) (lf 139104597410012) (lf 133052584837166)))) (node (node (node (node (lf 1597575) (lf 131953878499386) (lf 1597575) (lf 1597575)) (lf 129205167022219) (lf 63228026216531) (lf 3375385)) (node (lf 96217938927759) (lf 92484965266054652776169490) (lf 12765570287405265141786) (lf 3440975)) (node (lf 1269787) (lf 102816283967642) (lf 7584161865) (lf 3506557)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 16443662563) (lf 10603749406))) (node (node (node (lf 11208302727) (lf 16241942642) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 5973385299) (lf 3260709)) (node (lf 5570224147) (lf 7852236853) (lf 14832853197) (lf 3391835)) (node (lf 102814874558611) (lf 139100906021037) (lf 129758144512202) (lf 102264245534736)) (node (lf 1876141) (lf 129207314784459) (lf 112434676543674628493180980) (lf 548899))) (node (node (node (lf 2885804043) (lf 15704342629) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 48934106488855) (lf 3277107)) (node (lf 46731190542357) (lf 170427993604118) (lf 6376087583) (lf 3506539)) (node (lf 51129237069837) (lf 811075) (lf 132507057873101) (lf 100065759117336)) (node (lf 3288670247) (lf 13758980237) (lf 25233883224) (lf 16912449571))) (node (node (lf 17043571204107) (lf 97318524526737) (lf 5973286937) (lf 3408193)) (node (lf 47830836371463) (lf 33539064487963) (lf 893029) (lf 3539315)) (node (lf 1288081172555022350) (lf 1026937276964864194) (lf 1657386792259289136) (lf 100066027552796)) (node (lf 58827831877675) (lf 7583965257) (lf 3129438) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 3244315)) (node (lf 783705509597364358) (lf 133603213615283) (lf 120960977617098) (lf 3211601)) (node (lf 32437539397651) (lf 4094124061) (lf 7584161833) (lf 3408255)) (node (lf 811043) (lf 13490512009) (lf 16309313747) (lf 10604027934))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 14564368595) (lf 3522857)) (node (lf 10403094675) (lf 12148170901) (lf 121510733455517) (lf 3514795)) (node (lf 102815008776339) (lf 1135011022429847708) (lf 1941613) (lf 119856431841296)) (node (lf 3154452519) (lf 1053954476615417994) (lf 139104664330421) (lf 14362001443))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 12617996333166656798742) (lf 3408183)) (node (lf 17044108140563) (lf 100617327796375) (lf 1810649) (lf 3309933)) (node (lf 10478164998020038557708) (lf 1859779) (lf 139104396091597) (lf 117657945423896)) (node (lf 10920940892388331929608) (lf 15906480269) (lf 68727329366077) (lf 11677491246))) (node (node (lf 2080514063) (lf 132503030849681) (lf 14564384969) (lf 3522881)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 1941733) (lf 3375481)) (node (lf 10671546511) (lf 712775) (lf 132506990739664) (lf 119857237147676)) (node (lf 58827831861259) (lf 16174948557) (lf 3260675) (lf 15369420854)))) (node (node (node (node (lf 1006706695) (lf 1876035) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 120410819158163) (lf 3408159)) (node (lf 10035389073414974177288) (lf 133603213598867) (lf 120410617757850) (lf 3342675)) (node (lf 32437673615379) (lf 8389107765) (lf 1925227) (lf 3539327)) (node (lf 1859747) (lf 15638012041) (lf 1099011914909499570) (lf 133051511095326))) (node (node (node (lf 7305658333200028598407) (lf 133055269191766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417126) (lf 14832836821) (lf 3391789)) (node (lf 14161207443) (lf 16443187381) (lf 14832803997) (lf 3359079)) (node (lf 120409073901723) (lf 2621500) (lf 68726792478797) (lf 131951059927056)) (node (lf 3691307015) (lf 6241755211) (lf 1135041811574325428) (lf 1876003))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 7583703087) (lf 14430134423) (lf 3522871)) (node (lf 30238650343447) (lf 828762948696850582) (lf 1859683) (lf 3408241)) (node (lf 8117414155484147122316) (lf 1679555) (lf 8855504637150434525356) (lf 128653061865496)) (node (lf 12416589993) (lf 5033746447) (lf 1711436585126035516) (lf 11677769774))) (node (node (lf 3154239499) (lf 32439284441139) (lf 14564270233) (lf 3227973)) (node (lf 118208171532423) (lf 103916399648923) (lf 7047012391) (lf 3473785)) (node (lf 1302685) (lf 109964519030918) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 102816082665643) (lf 14027399313) (lf 3350935) (lf 138550679928886))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 50033618231379) (lf 3383707)) (node (lf 96216999387275) (lf 63225878470707) (lf 12765570287955625001034) (lf 3244363)) (node (lf 1261056275853262868) (lf 103366643826842) (lf 196819158614054) (lf 3391869)) (node (lf 1286289) (lf 7047028807) (lf 1666395641519816754) (lf 95668115193886))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 8929188018558074372242) (lf 3178789)) (node (lf 1812111379) (lf 4094074931) (lf 68725718556701) (lf 3539287)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 130307900334283) (lf 10939924496)) (node (lf 1482921) (lf 6107521035) (lf 68727329415221) (lf 12215148598))) (node (node (node (lf 900812294115631238) (lf 131956025983066) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510351) (lf 9003002018649834406036) (lf 3211569)) (node (lf 1220629) (lf 1499191) (lf 9298154428528259072156) (lf 3359083)) (node (lf 8043618171440365453450) (lf 581699) (lf 110016382146554406048989228) (lf 10200834072)) (node (lf 819747502366670982) (lf 14027432139) (lf 7852597337) (lf 16107462768))) (node (node (node (lf 24740957921293) (lf 138554706460786) (lf 24740957921293) (lf 24740957921293)) (lf 7583703081) (lf 5973401673) (lf 3277117)) (node (lf 47830836371475) (lf 101716906541208) (lf 1876069) (lf 3359091)) (node (lf 10551960965571011592206) (lf 1745101) (lf 1657386792527921232) (lf 10469269532)) (node (lf 1400875) (lf 1712209) (lf 139104597409980) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 50033618214931) (lf 3424537)) (node (lf 96217938911371) (lf 92487031319405306755432466) (lf 121510733439179) (lf 3457359)) (node (lf 17044376608779) (lf 1548349) (lf 860233) (lf 3539325)) (node (lf 319523) (lf 14027399367) (lf 16443662547) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 6241820755) (lf 3309861)) (node (lf 3422773267) (lf 11363716799950764785684) (lf 16980353243) (lf 3490139)) (node (lf 120407060603027) (lf 139100906021021) (lf 129758144512170) (lf 9664225296)) (node (lf 1876149) (lf 129207314768011) (lf 139104664576213) (lf 1597475))) (node (node (node (lf 5033287691) (lf 15705350250) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 47834326425623) (lf 3309875)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 778327) (lf 3539307)) (node (lf 10478020865789331144716) (lf 1630403) (lf 132507057873069) (lf 102264782405656)) (node (lf 7046766631) (lf 14832771277) (lf 25233784920) (lf 16912769148))) (node (node (lf 17043571204103) (lf 132503030849709) (lf 12691760790363645214744) (lf 3440961)) (node (lf 47832447049751) (lf 33539064422427) (lf 958565) (lf 3277173)) (node (lf 10551960965571011592206) (lf 1630279) (lf 132507057856721) (lf 102265050841116)) (node (lf 32438747488267) (lf 5436416017) (lf 3162371) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 14630469699) (lf 1597587) (lf 1597587)) (lf 8633913991695749628042) (lf 120410953392339) (lf 3391773)) (node (lf 44531361898505) (lf 133602810945683) (lf 990912328639266970) (lf 3162451)) (node (lf 32437539397643) (lf 8389107771) (lf 132506789159081) (lf 3441023)) (node (lf 1368227) (lf 14564335817) (lf 16309313715) (lf 15369224222))) (node (node (node (lf 11208417415) (lf 15369683030) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 14832804051) (lf 3162411)) (node (lf 12013707411) (lf 16443154611) (lf 139103053766861) (lf 3162467)) (node (lf 120407194820755) (lf 1135011022027194524) (lf 68727060930667) (lf 9664503824)) (node (lf 3691323431) (lf 1053962173196812426) (lf 1135041812513980628) (lf 14362632278))) (node (node (node (lf 13624254603) (lf 16242221170) (lf 13624254603) (lf 13624254603)) (lf 3288719405) (lf 12617996332616565440534) (lf 3424567)) (node (lf 30238247673875) (lf 12282388647) (lf 1810641) (lf 3342701)) (node (lf 12684861595) (lf 696397) (lf 139104396091565) (lf 119856968712216)) (node (lf 11879653543) (lf 6376005707) (lf 1711436585663037532) (lf 13087653934))) (node (node (lf 3154255887) (lf 797232803100295312) (lf 14564384921) (lf 3547567)) (node (lf 100615985488019) (lf 1414163272302936090) (lf 2007269) (lf 3408249)) (node (lf 87421510402190) (lf 5839052807) (lf 132506990739632) (lf 10469810204)) (node (lf 90067113590792198824411146) (lf 14027432081) (lf 3285391) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 1597541) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 133605361377491) (lf 3440927)) (node (lf 10035389090457605750796) (lf 6863008549520194945170) (lf 1810525) (lf 3359063)) (node (lf 50029859659795) (lf 4094009373) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 2007157) (lf 138549069316126))) (node (node (node (lf 13745036271623) (lf 138552827412566) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417102) (lf 16443449557) (lf 3359023)) (node (lf 12013756563) (lf 12685058197) (lf 16980353229) (lf 3424615)) (node (lf 120409073868947) (lf 21475328048) (lf 68726792478765) (lf 133050571571216)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 1990871) (lf 1335397))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 14430036119) (lf 3359035)) (node (lf 47830836387863) (lf 101717107974297) (lf 7718396003) (lf 3441009)) (node (lf 1302559) (lf 1745091) (lf 9298226494919463764140) (lf 131951596797976)) (node (lf 11879653513) (lf 1504253957957566534) (lf 139104664527069) (lf 15369355310))) (node (node (lf 25840603750407) (lf 63225610018867) (lf 977398781112287384) (lf 3260741)) (node (lf 118209782210711) (lf 103916399583387) (lf 6644359207) (lf 3539321)) (node (lf 1302681) (lf 117661100425350) (lf 1990771) (lf 133051376877596)) (node (lf 96218878664843) (lf 132505178546321) (lf 3449251) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21a6134825d0e51 0x21ae1a3834d0a01 0x21b60c781950a05 0x15b2437c39706d9) (w 0x1c4c35e487190d2 0x186a439c66b0d7b 0x21d6335861b8e26 0x1c4c335487782d2)) (q (w 0x21ee43a833e90f3 0x19d243ec12502d1 0x21fe1a086758c0a 0x188c1a086030ce5) (w 0x220608683068ce7 0x19bc441c6fb0df1 0xd04443c5cb110b 0x222e37d86de9113))) (q (q (w 0x9a41a0488d8df2 0x11e623c836c911f 0x1722448c7130c7d 0x1c442f648938a16) (w 0x1c4c37a48958c0e 0x22663898710912f 0x1b0232fc7130cbd 0x2276283889b8c02)) (q (w 0x17b444cc8990de9 0x228637a85ca913f 0xd04451c8790c7d 0x229e1048304914b) (w 0x22a638887130db5 0x94a455c6050c49 0x6e411e48ad8412 0x22c612e8340915f)))) (q (q (q (w 0x180c459c71b0bd9 0x181438e48b58c46 0xc543be48b78bda 0xd441aa852c9173) (w 0x22f6092816a9177 0x6245fc50b10e1 0x1922460c19b053a 0x3fc0bb46498e02)) (q (w 0x231618b833a9187 0x22362e7888d0ad1 0xdf2463c5370a16 0x17429848c9871e) (w 0xc3c44048cb849e 0x233632f866a9103 0x233e18b833d05e6 0x14b2468c54b0ae9))) (q (q (w 0x21d40b648d38a96 0x1edc00c48d5867e 0x1b8c34748d7902a 0x236e35a869091b3) (w 0x17fc32b46438c86 0x1c1c384866c91bb 0x1aaa470c33f11bf 0x180c33148e38e26)) (q (w 0x239638486608cc7 0x62331c6630d5d 0x1c123ddc8190f76 0x20c400c48e791c6) (w 0x1eac00c48e98f9e 0x17f434147ab9002 0x17b2475c63106b2 0x22dc32e48ed8e2e))))) (q (q (q (q (w 0x12fc25d836c916f 0x11ce239847891df 0x11e626584cf1065 0x904478c6010c81) (w 0x5c0a148f38ce2 0x133c3c848f58026 0x4ec00c48f789a6 0x1edc41988f9826e)) (q (w 0x23ee26584cf102a 0x23f61a883530929 0x1732329c7130ca5 0x194c33548ff910a) (w 0x196a481c2cd1203 0x241631182cd0c06 0x241e27a84f70bc9 0x187c484c6fb0d41))) (q (q (w 0x1a7a486c4551217 0x244637a890f8e26 0x187a489c5cd08aa 0x1e9c00c491591ba) (w 0x1b8c38c47a78fda 0x19062f68641122f 0x181432249198482 0x1154484868c8c8b)) (q (w 0x247625b836c9237 0x188a48fc7090e0d 0x21e434f46038c06 0xa3c2fb864c9243) (w 0x1edc0d845f78c5a 0x19e41ac47b7906e 0x13d427b85e69247 0x216c3e781b0924b)))) (q (q (q (w 0x67c2fe86308f9f 0x18c605e84988bfb 0x1eea493c13d02ed 0x24a609e8139026a) (w 0x5da495c2090499 0x24be09c892d811e 0x1952498c2090a61 0x23cc19f493391ca)) (q (w 0x24de3898688926b 0x188249cc7090d59 0x5b41f1893b91b2 0x13443ec493d8f0e) (w 0x24340b6493f8f0e 0x25063c387d9121b 0x1e024a1c4d30f0d 0x1c424a2c317062a))) (q (q (w 0x21e62f6833f10f2 0x251e3bf8315101d 0x25263b583230fcd 0x252e3bd832310c1) (w 0x5b24a6c50b0a09 0x137c3cc494f8ce6 0x93a4a9c79d12a3 0x23242bd4955840e)) (q (w 0x15dc1cc851a9193 0x1ad438d49578af2 0x5b24acc6230e37 0xe6c2bd495b916a) (w 0x1804370495d872e 0x2586285856692bf 0x1bd4363c7130d8d 0xb940d382e292c7)))))) (q (q (q (q (q (w 0xb9612d834085c7 0x23ce12d88f30681 0x1b9a375c6fb0dd5 0x259633586e78e26) (w 0x15ec2bb83d10abd 0x11824b3c1a903c6 0xcf24b4c34f06a6 0x6e4479496b91be)) (q (w 0x237e46f85da91e7 0x157a4b6c6f50b9d 0xae4183496f89ea 0x233417a49718562) (w 0x1c042f74973867a 0x67c002862712eb 0x25e60f581f312ef 0x17324bdc5090b95))) (q (q (w 0x1c24374497d8b46 0x25fe2d0883e8dd3 0x20f24c0c5a10f3d 0x26163f789838b82) (w 0x26142e185bf0ff5 0x8fc451833e930b 0x17c42f78004930f 0x17c648f86dc8bdf)) (q (w 0x18c609b863102ed 0x85236ec5a10b11 0x26261298251044e 0x262e0cb819904a5) (w 0x233417b49899312 0xc5c4c6c33d119b 0x264609e8498931f 0xbe24c9c0630939)))) (q (q (q (w 0x6e41214995850e 0x18163028664932f 0x141a4ccc0d302ed 0x13c4272499b8372) (w 0x184299499d833a 0x9541a0499f80be 0x268e335833c9343 0x14ca303c63f0c0e)) (q (w 0x173a31fc05b00ba 0x152c29749a58a16 0x18063008670934f 0x25ca4d4c59f0bc9) (w 0x26ae1438973862a 0x1b824d6c209049d 0x26be1a086018c02 0x152c2f249b18ad6))) (q (q (w 0x26d6143858a9367 0x24724dbc5c109c9 0x11740bb491d8966 0x10fc2dd49b98922) (w 0xcf448082ca9377 0x11cc07884609203 0x14241cf4473802e 0x26a629a89a8937b)) (q (w 0x167c2f449bf8b0a 0x270e09f84989383 0x1b2a499c93305e5 0xb042f246cb8dc6) (w 0x8bc12749c58bd6 0x8b412749c78456 0x271c2f589c98452 0x272e0eb824e938f))))) (q (q (q (q (w 0x94c0eb8037038d 0x17c12949cd849e 0xa1c17a49cf9312 0x1b2638486c893a3) (w 0x274e0bb845d0939 0x15724eac439084d 0x195c16449d78ae6 0x14d42ba45ff8bfe)) (q (w 0x276622185ea8caf 0x276e1a883530939 0x19e434bc7010d2d 0x277e1ac841313bb) (w 0x27863f1825b0e79 0x27824f1c4690b9d 0x27824f2c23504ba 0x14dc2ee49e190d2))) (q (q (w 0x27a619b830693cf 0x1afa4f5c5370ad5 0x12b41b649ed8df6 0x173444b868893df) (w 0x225e09b81768d13 0x146a4f8c1ab04f1 0x27ce2ba857903c2 0x27d6238847506d9)) (q (w 0x17324f7c4ab13dd 0x26fc28f49f788d2 0x27e632986da937f 0x94a4fdc59f0b95) (w 0xebc24e49fd8416 0x2806365852293ff 0x1d263a987490031 0x210a501c4cb0f75)))) (q (q (q (w 0x25d433c4a058996 0xfc4bac359000a 0x334064803f8086 0x25da066c1070212) (w 0x16f2503c27d050a 0xdb22dec5e10582 0x132c3f845e187f6 0x282e26587569413)) (q (w 0x235a506c4cf106d 0xa6c1864a0f899e 0x23ae475819e9423 0x2052509c43f0bc9) (w 0x133c41c4a15899e 0x28662678732942f 0x20ea50dc4cf0fb1 0x46c3b94a1d899e))) (q (q (w 0x13243ed4a1f9066 0x13c42714a218fb2 0x288e25785e889c7 0x12622fbc5f7033d) (w 0x50a512c49d0792 0x5a2513c0bf05fa 0x1872514c4d101be 0x22642e6461d8e12)) (q (w 0x28ae2d088998bda 0x121c516c9390e29 0x16fc2724a2f8bda 0xe8c1d3897489cb) (w 0x268e19189a29463 0x126424a80610769 0x28d6191833c9467 0x28de15b85930b75))))))) (q (q (q (q (q (q (w 0x100a47fc8ff0679 0xd9c1b184db030e 0x157e1e9855e9473 0xc3251dc13d060d) (w 0x14dc28f452b8a56 0x187630e86ac947b 0x21f6092848b10fa 0x1ab40b783d90915)) (q (w 0x1c5433b87090c4a 0x25d2312c4cd0e3a 0xdb251fc40f080e 0x15ea520c47d08f6) (w 0xd042e782550a12 0x17861fa85e09487 0x29161d281130915 0x15ec2ba822f0abd))) (q (q (w 0xadc1608304948f 0x272e4e582529493 0x25662f6895902d5 0xb2a525c5510a59) (w 0x1c642f648b7916e 0x293e34786e3149b 0x22d40b44a5187ca 0x2956187830894a7)) (q (w 0x256a48ac9150595 0x242c0b64a5780ea 0x5743b5490b88a6 0x175c2ec84a5061e) (w 0x17b438d86a494b3 0xdd452dc4550e37 0x1c542f64a5d81c6 0x1c1c384871494bf)))) (q (q (q (w 0x175c530c5ed0e0f 0x1a0e341835894c7 0x1e1c52dc0ef14b5 0x17b448b86c094cb) (w 0x1b063f1850b0a02 0x1a92386c6b50e19 0x1c1c2ee49178d6a 0x5fc3a547078bda)) (q (w 0x1ad4352845501c6 0xdd452d87871166 0x1f6c2df87d90996 0x24f2533c5c10fa2) (w 0x1ca43c3807501de 0x136c0c4817f07ce 0xbe4302871c927b 0x103c5184a698bda))) (q (q (w 0x5bc1ef84570102 0x1ad431186910d4a 0x44c2f688b30c4a 0x1f743d087d501de) (w 0x1e1a0b7c3750996 0x1dac0b7862382fe 0x1d2c49e849f097a 0x299c231846708d2)) (q (w 0x1f641ba85c10fa2 0x10ac3ed84cb0b7e 0x5bc255849482df 0x1a443868a588c4b) (w 0xdd41ef899f00ae 0x1f5c26d83e70766 0x149c1d083670a6a 0x16fc51087db0fb2))))) (q (q (q (q (w 0x110c222843f0b3e 0x1972222c5af0fce 0x26643c3465d8cee 0x1741ba8a5b08aa) (w 0x38c45b4691933e 0x177418c876a8e1b 0x11ec223849f097a 0x2dc3e9870d0e96)) (q (w 0x1a8434880191182 0x1c5c38986fb0e0a 0x1f5c3d185ed0e22 0x9ec2df87d90fa2) (w 0x159a05bc5c10b3a 0x1b6c26d869187ce 0x1c443a5871308f6 0x142c3e885ed0e1a))) (q (q (w 0x1f9c477854b0fc6 0x170429a87df016e 0x16fc51087d70fb2 0x149c222859d04f6) (w 0x44c3c340b78c4a 0x12f4245876b02fe 0x1ab41ba893d093e 0xe842f687150e12)) (q (w 0x2dc23184690e96 0x1f4431287db1442 0x2de2df87d90b82 0x1f5c3d188f914c9) (w 0x1f4c18c8706888b 0x110c3b5859d1182 0x12d63eb849f096a 0x118c234893d0e95)))) (q (q (q (w 0x12d424c84450d5b 0x1672222ca1b0fb2 0x12cc2d78499017e 0x641ba84450fce) (w 0x1f443ec80b7075e 0x189429385c10b7e 0x2de29a87d70f46 0x1d2c23480e31225)) (q (w 0x1f445108375127a 0x167c2df87d90b82 0x246a222c443087e 0x1d2c1ef846901c6) (w 0xdd426d893d07ce 0x111424a83a11436 0x17043e8843f0886 0x297a222c5bf0fb2))) (q (q (w 0x196c16544b58e12 0x3bc22a86a50d6a 0x9ec3e8813d0f0e 0x111c23d874a8cb7) (w 0x196c14f82b50e1a 0xdd425584990d5a 0x149c2ce8a1b04f6 0x1f64222816f0c4a)) (q (w 0x242e085bf0fa2 0x224a05bc7a3016e 0x296c311416f913e 0xdd426d86ad08fe) (w 0x12543e887d91442 0xf4c1e585c10b7e 0x1f5c05b836d07a2 0xdd422840b78fbe)))))) (q (q (q (q (q (w 0xad60778168853f 0x11161e983d109b5 0x19e2312c8a90bd9 0x13841ac86b70e02) (w 0x224c28083ed0b52 0x1b6c37a86c30ace 0x1a7c35287130d6a 0x196e1ba850b08a2)) (q (w 0x159a33cc50b0a01 0x11441f486a11116 0x196e28583750cb6 0x198233ec67d06b1) (w 0x1ab432d44b5896a 0xf4c3f38a1b06ea 0x1f743d087d50aa2 0x1f8c3ec85350a3a))) (q (q (w 0xd040c488688cb7 0x1bf42e784690e96 0x159c37086e30ce2 0x10d421b84db07ce) (w 0x1f8c285865b06da 0x14d42bf87d70fbe 0x17043e880b7080a 0xcf232dc5bf0fb2)) (q (w 0x1c4c33586619292 0x11443c3869f02fa 0x28841ba86ad14b6 0x15341b6841b086e) (w 0x1f443ec865b0a96 0x2dc20285c10b7e 0x115a05bc7d70fbe 0x3a651f8a3101d2)))) (q (q (q (w 0x196e1d684ad0929 0x28c4286818110e1 0x11542078407003e 0x1c4438986db08a2) (w 0xf7c38b86fb0d42 0x1c64371868f07c6 0x494245450d86ea 0x1a0634083588d3f)) (q (w 0x1aba352c9dd06b1 0x50424e46af8d6a 0x1b860b787e28d87 0x1c4438986db117d) (w 0xeca383c7e30bda 0x1c46297852d00c6 0x16bc38ac4bb0bc9 0x21c626e86c08f47))) (q (q (w 0xd9c3eb84810e22 0xdd452d488b86ea 0x79c13d82f29153 0x19dc297859d0cca) (w 0x17b4360871d09ba 0x4f43b587d30632 0x1ab445487870256 0x222c3ed84ab0932)) (q (w 0x1c543f385c10fa2 0x16fc3ec8375016e 0xe9c1d180e88ccb 0x141c1ef850f037a) (w 0x1a8435f868f0a02 0x1c5c38c86fb0dc6 0x120438884dd0bda 0x1f5c3ee87a10faa))))) (q (q (q (q (w 0x10ac1b385c10fa2 0x3a62df87d906ea 0x12541d08a4f07bd 0xf9c07487db0956) (w 0x1f7c1ba866513e6 0x3a605b85bf0fb2 0xe8e2f68a2d0911 0x1ab41e488710a59)) (q (w 0xfb449143a786ea 0x1e1c35b850d0e02 0x1b0452d85a909c2 0x1e843ea85ed0dc2) (w 0x14363f183750fba 0x1432332c8ef0bc9 0xee43e8851d074e 0x1a3c2f089f28d1f))) (q (q (w 0x19943f3865b0fb6 0x1f642e080b70afe 0x1f5c074836d0b7e 0xdd41ef40e98fbe) (w 0x1be437d868d0d1f 0x110c26d83e70b96 0x1f8c285859f087e 0xdb41d3816e8d43)) (q (w 0x1f5c3ef87e30d42 0x167c3ec85c10fa2 0x3a42c6852d0742 0xe9e05b85bf1436) (w 0xdd4356868907bd 0x27cc1f385e10886 0x1f443eb87df074e 0xe842cf87d90b82)))) (q (q (q (w 0x286c074858d0a5a 0x176a074c0b70b7e 0x1c4c38283a79292 0x132c08984890d56) (w 0x5aa344c7e70ed6 0x1d439446a180ea 0xf9c20083e30d57 0x1afe1aa899c8d6f)) (q (w 0xa8a271c19d09c5 0x65c0e442a38336 0x16de27b85b68393 0x16ea212c3530849) (w 0xd3c1bf45bb89ee 0xa860cd82a086ff 0x83a214c3530851 0x664108420f8332))) (q (q (w 0x8560cc82148423 0xeca109c1990425 0xd4c21343b386a2 0x71e0cb81c6884f) (w 0x16e21bec34f06f9 0x66410b45b989ee 0x157627a855c842f 0xec21dac3510769)) (q (w 0xd441db43b186a2 0x14662798518876f 0x156a2b0c4f50ac1 0x13cc28d455b89ea) (w 0x1b061a989d48a37 0x26da370c4f71375 0x13dc51b46f9833a 0x16f622185bc8e27)))))))) (q (q (q (q (q (q (q (w 0x7e2272c19d09c9 0x13bc2d641f98322 0xeae1a483aa8b5b 0xa3a0fdc19103f5) (w 0x64c146428f8326 0x6fe0c781be851b 0x151a2a4c4ed0a91 0xd2c20a454789da)) (q (w 0x104e1a58412882b 0x13820fbc19103ed 0x13d44eb44e1832a 0x1c5e04789fc8e2b) (w 0x28e238cc98b1399 0x6444bc4871897a 0x22a61a48a309117 0x232247cc34b147d))) (q (q (w 0x24fc4a0434f869e 0x17e62fc80049193 0x122fdc5fb0009 0x17d400245f38be6) (w 0x17d6313819e800b 0x67a313c629033d 0x18b40cf46298c56 0x67e317819e8c57)) (q (w 0x8920eac63503a9 0x194415742258c7a 0x18b633d8358855f 0xe321acc67f06b1) (w 0x1c742f6438d8d0a 0x185e38486168bdb 0xaba112c7090449 0x1bec30742af8e12)))) (q (q (q (w 0xe3637d838c8c1f 0x1842304c6e30c11 0x19dc30546118d6a 0x184e33b86128c17) (w 0x75230cc6770c31 0x1c0431b41d58cee 0x18d6381864a8c5f 0x18b2313c7030c4d)) (q (w 0x1bcc2f9462d8e06 0x18a637986288be7 0x1231bc6f30cf9 0x1b6431540058db2) (w 0xd6636c83588c57 0x17e231ec6b30d35 0x1acc34045f98d66 0x17ee33485fa8c97))) (q (q (w 0x620cbc1970031 0x67400c41a38346 0x6360c68018833b 0x620ccc1990031) (w 0x68400c419b8336 0x19463d880188343 0x62334c7bf0031 0x1f2c00c46778f0a)) (q (w 0x19f63e380188cf7 0x6233fc7690031 0x1c9c00c46818f86 0x2e00581b08033) (w 0x6c2008c0110361 0x1ecc0d84015802a 0x13a41a684e08363 0x1a161aa84e289c3))))) (q (q (q (q (w 0x1c4a34dc3550df1 0x13dc2de46b38872 0x13961aa84e48b7b 0x6320cec3550339) (w 0xd14328418d8f5e 0x194640f8668868b 0x1c520d8c8210361 0x1e3c33b466987a2)) (q (w 0x19ee416867a8cef 0x19fa33ec8290cf9 0x2094340467f8ee2 0x6639880188d03) (w 0x21f215ac4d10569 0x165438846b5899a 0x1f7c3eb836d0836 0x143236cc0e9016e))) (q (q (w 0xdd43ed89f30d5a 0x286c1d683c70792 0x19943ec852d0fce 0x163c2df85950fa2) (w 0x1f5c36c83b90b82 0x2dc28e857f0fbe 0xe9434740b781d2 0x14dc33287e681d3)) (q (w 0x1f5c28585670a6a 0x143605b87e10fbe 0x3a2347c9390d15 0x146c2bd46ad87ce) (w 0x1b664b7822f034a 0x236435646e393e6 0x1f6c3ec8a21149a 0x225445046f389b6)))) (q (q (q (w 0x44005819a8df3 0xfd428687e28df7 0x132c3ed450d87ce 0x1c0e1d2848c8e03) (w 0x297a384c3150679 0xe9451747139272 0x143c28888ea8e2b 0x1c9e02f82128e3b)) (q (w 0xc3418382290425 0x1e1600780c10ed3 0x12223d8c8950cd5 0x1c1449c85db1102) (w 0xcfa3d9c89514be 0x1d446447bf8cea 0x193e2fc864e8f87 0x1f1e26d817f08fd))) (q (q (w 0x1f6405b86ad0fc1 0x1f2e2df8a210fb6 0x21f63b588951345 0xdb425d84bd0fce) (w 0x16fc51087d70fbe 0x1f8421f86f29103 0x1c32379c5bf016e 0x11ec2ce874b04f6)) (q (w 0x1bcc3e584db086a 0x138c4408a4d11b2 0xdb43ec85c10fa2 0x16fc51087d70fbe) (w 0x2dc519447b816e 0x1f7c1b684ab0836 0x23e223dc47b0fae 0x121c0de83ed0096)))))) (q (q (q (q (q (w 0x14142b383e50916 0x27b436d88d90d5e 0x23b444a8a4d1166 0x14dc28583a506ea) (w 0xf3c4f987e70fc6 0x1f5c24f83d311de 0x1f443d087dd0fbe 0x11ec1dc87d90b82)) (q (w 0x1f843ed85bf1442 0x44c15a46f3816e 0x6140bf876b0f0e 0x236435684db08fe) (w 0x1bcc2f68a4d1156 0xd9c3ec85c10fa2 0x1f6c2df8a2108f6 0x27ca05bc0b70fc2))) (q (q (w 0x189428646ad8aaa 0xf1c24a8a1b0b1e 0x1f0a286c4ad0b7e 0x6243c3872901de) (w 0x118c23f837502fe 0x2dc256850d09b6 0x1f443ec847b06ce 0x5aa05bc5c10b7e)) (q (w 0x14361f2847b9276 0x15d42bd822f12dd 0x17a4118855c8de7 0x1f0e434856a8e1b) (w 0x1f2e1bb837112e9 0xf82312c6250acd 0x1aae1f384010d56 0x26c2440c95f0ad5)))) (q (q (q (w 0x1ca443488a187e2 0x17ec35d48c9830e 0x246e52783e09227 0x173a49dc7b10681) (w 0x142449ec341110a 0x24fe2bc857504aa 0xf824a0c5fb0d39 0x11ee03a83f108f6)) (q (w 0x1dac18b81330fa5 0x12624bcca35067a 0x2676086898b880a 0xf8a4d1c3c70929) (w 0x22a2038c07106f2 0x29842ed49b18822 0x19d419e49b79292 0x239e47384889377))) (q (q (w 0x252446fc8df1469 0x168425e876b093e 0x2dc3f284bb0fce 0x27363eb87df06da) (w 0x15e24eac7b10679 0x239c2ed49d78a6a 0x1622473c3190236 0x297c3d986e904f6)) (q (w 0x114c49083408f67 0x1d2c3c3846901be 0x61c0c2817d10d2 0x22a423384509243) (w 0x5ac07380ed07ba 0x22cc48b860314a6 0x277652f8939091a 0x176a4fec4390bd1))))) (q (q (q (q (w 0x1684252832311c2 0x237e19188de91c3 0x2522510c5a1094a 0xc3c43885350bd6) (w 0x19ac36d833d0ace 0x136c1f3850b112a 0x27343eb87df06da 0xcc0cb4a2d8fc6)) (q (w 0x28c618789d4945f 0x288451bc7e70bd2 0x19d418783429473 0x248451c876a947f) (w 0x11c421f87d9081a 0x1f7c1b687e3145a 0x2dc3f289cd0fae 0x11a406f890a9243))) (q (q (w 0x1d408989589217 0x5fc0c287870ed6 0x151c32586d492b3 0x5f435587868dab) (w 0x28d4038876b1152 0x2254459866b11b6 0x1ca420887a10fba 0x10ac26d83e70802)) (q (w 0xdb405b87e5139a 0x147a51cc7d70fbe 0x152c2e587e109f2 0x17ac1ef859f0a6a) (w 0x1c418788a90bd2 0x1bd436488db067a 0x225452f88b30cd6 0x1e843ee8a390fce)))) (q (q (q (w 0xf9c20087290822 0x1f944e6842b09b6 0x1f5c3ef836d016e 0xdcc1c688ec9473) (w 0x28e4021846d0a1e 0x1ca41f389590e96 0x10e4e684db0802 0x5f427c86b70f0d)) (q (w 0x16844a485cb0b0a 0x137c3f0438d8ba2 0x17ac2cf854b0b0a 0xc3c1c687e70bd2) (w 0x1bd437488db067a 0x225452f88b30cd6 0x1f944e684db0086 0x28ac51b4043816e))) (q (q (w 0x10c231843f071b 0x1f5c3ef836d1242 0x10e05b87e5139a 0x28f227cc40309b5) (w 0x168426f889312c6 0x224e09e849a8d6f 0x23fa490c7b112f1 0x25244acc74b08d2)) (q (w 0x1a843c3817d02fe 0x4342e885a1116a 0x188446c86aa92c7 0x25e620087290d42) (w 0x25e43c3817f12b1 0x17ac2f2830f0b3e 0x4344b187e70a96 0x125424c8a330742))))))) (q (q (q (q (q (q (w 0x1ca405b87e50fae 0x25664e684db0802 0x1a82485c0751215 0x258e0bf8787116a) (w 0x28de3a584690719 0x1aaa4b1c10d12c6 0x5fc3c388b311b6 0x258c24d83a1146e)) (q (w 0x1f7c1b689590872 0x1ca405b87e50fae 0x1aae4e684db0802 0x1dac3e9831513a9) (w 0x25e43c3817d027a 0x125424c83a1021a 0x136c35587d9082e 0x1f5c3ef836d145a))) (q (q (w 0x1aae02187db139a 0x24843f38a311445 0x1aac21a843f0932 0x1f7c1b680430fb6) (w 0x1daa021c9cd0fae 0x26ac3e8443f9442 0x4f43b587d30b86 0x4344a18a1b02fa)) (q (w 0x1aae3f287010932 0x1c0435584171435 0x1f7c1b680b70086 0xcf2021c9cd0fae) (w 0x225433586ab862e 0x239e25288e69243 0x23aa4acc5a10fcd 0x23aa2a0c5430a82)))) (q (q (q (w 0x23fa2a1c53d0a7e 0x1c342f24963862e 0x25e61d084948e1b 0x27361a086010ad9) (w 0x17aa516c8690681 0x19d45164a318582 0xfdc1fa87e30bda 0x242c3a54a378086)) (q (w 0x242e0c381850e52 0x17442d084a50d11 0x128424446898ed6 0x44c52f89dd1272) (w 0x28e616085ba93bb 0x19d4527c1871459 0x288651085ed0ed6 0x15e43b5825511c1))) (q (q (w 0xfd426d83d30982 0x1f940218a210fc6 0x28dc26d48e1816e 0x10c47087e7097e) (w 0x9ec18348e18fb6 0x227c2e44a21821a 0x16842a685750a12 0x179451c85ea913f)) (q (w 0x28e603583e0946f 0x147a52cc3c90a59 0x1b5a52dc3a509be 0x10f45094a618bfa) (w 0x175a532ca371427 0x1b4c2a34a678a6e 0x195e28486568a8f 0x29ae1c9838f0ae9))))) (q (q (q (q (w 0xe662bc83990aed 0xddc22a801f07c9 0xf041de83de94db 0x13c00f85fa8783) (w 0x105434e83e307be 0x29be2288455015a 0x104a538c3cb0769 0x29ce2c385850166)) (q (w 0x17a453ac30f0679 0xef428f4a778b3e 0x1a945394a79878a 0x299e2d08a668d4b) (w 0x29ee0a083af0935 0x29f6186832d0425 0x84a53fc58d0a5d 0xacc1504a8180c6))) (q (q (w 0xc34542c3091507 0xe5c1cd88d0950f 0x126c0608426872f 0x12b41d6865b1513) (w 0x118c5154a8b86ce 0x1784547c4db151b 0x2a461b187df0fae 0xfd44708463113d)) (q (w 0x242c3c3489f8086 0x24843f3490b82fa 0x95419f4a938fa6 0x2a5e18b8878952b) (w 0x10c3f28a8b113d 0x15f629a857c913f 0x2a6602183f5151d 0x12b43ed840d0e29)))) (q (q (q (w 0x227c3f08a99093e 0x227e3f287d90086 0x26da548ca910fc9 0x2a444dbc49f0962) (w 0x1f9c44f87e50b42 0x136c231838c9523 0x127c3d94a9987f6 0x2a443ed840d1532)) (q (w 0x16dc3f285a10fb2 0x1f9c549889f06c6 0x127c25883a68b6f 0x10344858688874f) (w 0x3b445446898fb2 0x170452e87d08f67 0x136c231847d0e96 0x21f244fc0b707f6))) (q (q (w 0x1f643f3889f0962 0x29743a5487d8b6e 0x11f605b846308fa 0x1e1c03a80e312b5) (w 0x6140be87290e96 0x11f426d84c7030e 0xd843ec85c10fa2 0x16dc05b83fb06c6)) (q (w 0x6144a4447d90fa 0x109a2dbc4db08fe 0xf1c24a849b027e 0x1f8429b85d90b6e) (w 0x1f942d084ad1516 0x16de02183670fce 0x2384344862308fd 0x10c1b385b70fb6)))))) (q (q (q (q (q (w 0x297c48f8a930fce 0x16de3f2847d0fc6 0x297c48f83a7151d 0x1e121d3c7e70b42) (w 0x28b43f146238186 0x17b433a83a707fa 0x242c21f43a78fca 0xe9c3ed87d9081a)) (q (w 0x1f9c3f2847d0b6e 0x1dac2ea88c8874f 0x19d444c8a35067a 0x28b221fc4630bda) (w 0x1f9c21f84db07fa 0x11f43f185ed0cea 0x198221fc3a7016e 0x10fc2f686750962))) (q (q (w 0x16dc52784c68b6f 0x1f8c2f68675087e 0x2dc1b1836108fa 0x98c0cf43a7874e) (w 0x11f61028560887f 0x14b22dbca4f0cc1 0x10a23ec53308fa 0x1a2626d83fb07ea)) (q (w 0x2a3434485b70fc5 0x1f9c3f285ed0cea 0x1f942d089b70b6f 0x14242be47858fce) (w 0xd042e585d704aa 0x297c33a8883123e 0x168426b85ed11da 0x15f624f87e70fca)))) (q (q (q (w 0x1304388c6bf0e21 0x175c3f089490a6a 0x297c48f8a670bb6 0x16dc24f857d0fc6) (w 0x1f5c3f285a10f0a 0xe9e1d385bf0fce 0x126a2bec4050b11 0x169421f45b78742)) (q (w 0x25f444c83410c96 0x1f744b685150a26 0x220c44a87a10faa 0x118c2f6867511da) (w 0x15541e887e309b6 0xd9c3f283a7146e 0x155451b43b98772 0xee61dc8042887f))) (q (q (w 0x1e16526895f0f85 0x136c3f183e707fa 0xe9c51b85350d12 0x126a3e1c3b906c6) (w 0x3c060887d876a 0x288a44fca33084e 0xcf4464c59f061e 0xe9c2f686751132)) (q (w 0x22623e1c7c308c6 0x1a24231838d0b3e 0x19d40c08a2c871b 0x1f8c4ee85ed0f0e) (w 0x1034485876b071a 0x1f743ec87c30fb6 0x1e121c6c7e50f42 0xf9c1b18a370a6a))))) (q (q (q (q (w 0x136c1fe86890fc6 0xee41d3838d08ea 0xee62a58710871b 0x14940f38a550679) (w 0x43408d87d309be 0x1abc36486750916 0xe944598a5f0bda 0x1f6c261876b093e)) (q (w 0x1f941d3838d095e 0x104406d88a88e23 0x122424581690812 0x6243c3874b0226) (w 0x1e163d087dd0302 0x1f0e1f882690ad9 0x257c28587850e52 0x22cc52686030d5e))) (q (q (w 0x1c443f083b90fc6 0x12bc1c0876b0fb6 0x127c47784bf0986 0xe9c3ef87d7071a) (w 0x16fc3ec438d8fca 0x19d453b88988e23 0x118c1d387858bda 0xff438346898d12)) (q (w 0xe3405b84db07ce 0x118c3c246898d12 0x16b2344c3a70d12 0x1f843778715080e) (w 0x98415688d10c56 0xcf428481d313c2 0x11a444c85cf0682 0x5fc0c0874b0e52)))) (q (q (q (w 0x15fc2e887a10fba 0x19d44768883093e 0x1f6c1c684d70bda 0xab61d38689095e) (w 0x103c52987b30915 0x1e1c4ee8113080e 0x1f7452f8939055a 0x1dac24f83810f42)) (q (w 0x1a2425787db0986 0x1c441d3838d016e 0xe844df40b7871a 0xab624c849b080a) (w 0xe3621e83cf10dd 0x292a1d3ca890929 0xcb42f543cf875a 0x2fc15044078aa6))) (q (q (w 0x7da344c3050612 0x1612377c5f50c5e 0x9da383c8ed0dd6 0x17844684711844e) (w 0x1e1e20489b08ed7 0xa7a3d0c3e70af5 0x25d214fc71b081a 0x176a38dc1190942)) (q (w 0x8c42f447b392d6 0x1f5e06e81688fa7 0x1f6e1e983cb0929 0x83a3eec5570bcd) (w 0x189c32347df8456 0x9fc2c3426b84d6 0x154451b45a78b4e 0x16842ed464786da))))))))) (q (q (q (q (q (q (q (q (w 0x98c13385fc8fc3 0x14440db850290df 0x242e077816c91c3 0xdb24d8c3cb0ae9) (w 0x26de2a583971426 0x1bca36cc3cb0db1 0x1b644f949b19362 0x26fe14e830c8db3)) (q (w 0x16744eec2fd0931 0x28b62d7841b0bd2 0x1402525c64d0519 0x107424c438b8716) (w 0x29561438900949f 0x25da21fc367087d 0xd9c2ae4a5d83ea 0x2a3620684509513))) (q (q (w 0xbda547c5a111fd 0x23bc32346638cc6 0x2a462d885e68c8f 0xb32549c8db0d99) (w 0x8bc2f34a998cba 0x16ac2d485409537 0x1a61e68068953b 0xf3601b80bd032d)) (q (w 0x25254fc2070611 0x8241864aa1846a 0x2a960f3824e9547 0xc32553c3a50915) (w 0x18044f54aa9841a 0x2aae18e833c8c03 0x2ab612b82590be9 0x233618b88cd1189)))) (q (q (q (w 0x12f626084bd06d9 0xf0c2a44aaf89b6 0x2ace188833c9563 0x2ad612b8259033d) (w 0xc3255bc13d0939 0x2aee1848ab98566 0x1fd400a80110f4d 0x2afe25d85ea957b)) (q (w 0x1c3a560c5a10b09 0x2c55e4ac390fe 0xcbe19785ea957b 0x93a562c08b04a1) (w 0x8241844ac784ea 0x2b2e137824e9593 0x1252566c2b30bd1 0x932567c49b0182))) (q (q (w 0x37c4864ad1842a 0x10f421a8498921b 0x2b561d2852495a7 0x2b5e271859d0b89) (w 0x14d428485770ff1 0x4e409a87a695b3 0x14bc1e583b295b7 0x1fd455e4add8a66)) (q (w 0x2b7e14e8306957b 0x24f612e850b1279 0xe601c845f0201 0xc1222fc1db038d) (w 0x5aa570c309017e 0x16ea571c113099a 0x1262572c58f0872 0xadc1504ae7923a))))) (q (q (q (q (w 0x694137895695d3 0x2bb6322823e95d7 0xcda44bc0f9112d 0xc544804aef8566) (w 0x2bc648183409203 0xcf2579c0bb0335 0x220c2e549039206 0xb1422080d095eb)) (q (w 0x11061038a8681a3 0x2bde0cc819704a5 0x2ac143891309c1 0x141c0f881ef003e) (w 0x8f412082cd0592 0x19ac44886530d7a 0x244e12d81b90682 0x14b257cc3d30ac1))) (q (q (w 0x1d223efc5330fbe 0x1dca57dc75501f2 0x25da57ec3150972 0x16120dac1bb036a) (w 0x1ba42c44aff89be 0x2c0e14382c89603 0x8f2582c2b70bcd 0x194c16448a39146)) (q (w 0x8c42b04b078cd6 0x2c2e374858a9613 0x2c3609b80bd02ed 0x2c3e07d80f711ad) (w 0x126a53eca7d060d 0x1b0c588c427086e 0x1c00781009627 0x12cc4fe8ae6962b)))) (q (q (q (w 0x5da4fec9db06c6 0x15642f54b1780d6 0x21242d0884a9633 0x240614389009637) (w 0x196032806712ed 0x14ca033c4df0b0d 0x1c8a58ec52f0796 0x2da58fc077010a)) (q (w 0xdd41f14b219286 0x2c961f8856c9647 0x256a320c6410485 0x6e448c4b27810a) (w 0x2ca607784529233 0x2cae1d684ad0935 0xc22596c54f0a5d 0x2c2658e852f1612))) (q (q (w 0x2cbe0fb85f90c75 0x215c008800b0cf5 0x2c0cc824c9663 0x2c0cb81b10022) (w 0x1fe2599c1b10022 0xf9c1f88b358af2 0x1a3e34783e0966f 0x28ba59cc0590125)) (q (w 0x28be127824d00b2 0x127c25285eb0ff9 0x2cf609c83089677 0x2cca59fcae1145d) (w 0x2cfc1844b33802a 0x10a25a0c1fd167f 0x19da5a1c491086e 0x543cb800b0022)))))) (q (q (q (q (q (w 0x110c2dd4b458f2e 0xc125a3c5eb0bce 0xfc43914b4985a2 0x1c2c2858af49697) (w 0x15ec1e8896e969b 0x2440d14b4f8aee 0xa6418341a3811e 0x7fc048819896a3)) (q (w 0x7fe137824d04a2 0x2b725a9c0c30939 0xae41824b558d36 0x7740ec824c96af) (w 0x1a26196868896b3 0xed2212c4370849 0x16ea512c49d144a 0x1f4c2f249d993b2))) (q (q (w 0x2d6e2ab8aea8fa7 0x2d7610085530a5d 0xc225afc09102ed 0x2d5a5b0c1fd1392) (w 0x76412542b18562 0x27642dc424b83ba 0x6b42a789568b73 0x2d5e2f0857a93b3)) (q (w 0x15da5b1c5351675 0xe941ef4b658a96 0x2da61d283e096cf 0x2d7a5b5c05f0429) (w 0x10845124b5f81fa 0x276c5af819916db 0x2dbe1048207027a 0x5da5b8c13d0611)))) (q (q (q (w 0x217a5b9c0fd006a 0x168439f4b758b42 0xf4c2ae4b778e82 0x2b761048adc96f3) (w 0x131a5bdc2090a65 0x138a5bec36106c6 0x304570859d0412 0x1e62271c01715be)) (q (w 0x2de42f44b7f8a6e 0x2e0615e8b798bce 0x16fc212c4910849 0x70c5624b838b3a) (w 0x2c1e583833a958b 0xfde1fb83fd06d9 0x2e16018803704a1 0x8525c3c2011659))) (q (q (w 0x6945ac825100b6 0x15a20ecc1dd03b2 0x2e2612e81dd8a16 0x28c62a58a311365) (w 0x246a5c5c8ef0bd5 0x136a48dc4cb074a 0xe943c94b8d8bc2 0xffe1ff836c971f)) (q (w 0x18925c8c1330931 0x7c429046258a6e 0xccc0d583349727 0x137c44e8a4c8667) (w 0x2276234874e866b 0x2e563a685c30ea9 0x1d225cbc4690e99 0x8c44ab4b9988d2))))) (q (q (q (q (w 0xd9c2014b9b835a 0x2e7e26d8b9d86c6 0x2e8609b813b032d 0x21825d1c36306f9) (w 0x170c46b4ba5874a 0x2ea602d824c974f 0x942465c20b1195 0x100458f4ba99752)) (q (w 0x7840ed82509757 0x2ebe07c8176975b 0xa640bb82490619 0x23c4aa4bb181ee) (w 0xc241038af29767 0x2140b64bb5860e 0x9ec2cf82c4976f 0x54417a85db018e))) (q (q (w 0xc6430b88e5123e 0x2eee2da836c9773 0x1a6a5dec3310bd5 0x13c4272469b89e2) (w 0x2efe224847889cb 0xf32334c22f0cd1 0x3045a143cd86a6 0x15e02b80689687)) (q (w 0x2c3a034c4f50abd 0xec0e340ff81fe 0x1a7e266869e8abf 0x2ca237dc0150df5) (w 0x6b45ad4b0f89a2 0x2d6e1008aca9653 0x3a2522c4cb1489 0x134c35040e98996)))) (q (q (q (w 0x133626688bc8d43 0x28ca45ec4d11215 0x132c14f490b91fa 0x2cbe0c88b2e853f) (w 0x27624fec36b13f9 0x133c53649d9834a 0x11ee269847a94db 0xee22a0c4ed0a81)) (q (w 0x12cc51643b986b6 0x28b62768a9c8967 0x1c720dac18f0369 0x1344486471d89d6) (w 0x227e47e889e89a3 0x14b429780630765 0x1bee0d886fa921b 0x138a546c4c91519))) (q (q (w 0x6b4575429d853a 0x1106007844089c7 0xee238ac4cb0e29 0xc5443c43b986c2) (w 0x2bae115855c953b 0x50a5e0c5970d7d 0x20420a1c0070012 0x1ac4cc4bc391be)) (q (w 0x2f1626f85029333 0x23ae29d853911d5 0x9345d4822b0429 0x2f261b0896e978f) (w 0x15da35dc6bb09c1 0x255a5e5c4f309ea 0x2f2428d4bcd8382 0x2f3e02f8a2e9793))))))) (q (q (q (q (q (q (w 0x13e25e8c5c31075 0x13e61b18367086e 0x14bc2968063041d 0x14bc58e8560841f) (w 0x2f5600a8af697a7 0x2f5e0e280fb05b9 0xc1a4bfc97f1079 0x10342c24bd98172)) (q (w 0x155c2dc87dc97b7 0x2f7e25785ea97bb 0x2f8642b85a110b5 0x5447485a11661) (w 0x2cc65f0800b0022 0x6725f1c2090a5d 0x13c40058011002a 0x2f9e14886fa97cb))) (q (q (w 0x1cfa5f4c015032d 0x16844314beb87e2 0x86c3774bed90ca 0x18ae31586668437) (w 0x10ee21d84390589 0x1e72333c5a10ff5 0x30c1834bef9302 0x2fce342859c97e3)) (q (w 0x172a5facb970fdd 0x2d4c1834bf78a16 0x24c43fb4b53827e 0x2cfa5fcc5350a6e) (w 0xd7423e4bfb8412 0x19223ec35506a2 0x54c0a880c90196 0x5462e08bee8193)))) (q (q (q (w 0x27aa0a9c3af0d85 0x2f9a2f8c9e70be2 0x1b0e18683090656 0x2e024f5c29b0609) (w 0x11fc26d4b818356 0x2d1c54485ba97df 0x14d42b44a8996f2 0x2ffe374858697fb)) (q (w 0x3006544822f168d 0x300e5e9822f0a5d 0x2d3a5a5cb4b0ad9 0xe8424e4bc99792) (w 0x301e09f8a2e980b 0xb2a537c37514dd 0x2d645f24c09850e 0xca418342b18562))) (q (q (w 0x168446f87429817 0x1d542df876102fa 0x134c25787450ec6 0x303624f8a0b099e) (w 0x2bee22480fd15f5 0x54008800b0d01 0x22d42664c0f909e 0x7f45704c1180ea)) (q (w 0x5400581989827 0x305e0888774982b 0x305a60cc16b099a 0x3743aa4c17824a) (w 0x8541274c1b81de 0x1d9260ec0070066 0x2d9a60fc11b024a 0x132c3814b678996))))) (q (q (q (q (w 0x1e2c06f88028e07 0x37c3f74c218e9e 0x1fda611cc1b0e9a 0x4400c4b6996d2) (w 0x8fc32183e0984b 0x1436269850c8c87 0x309e1ba808507c9 0x1f5a614c0ef0599)) (q (w 0x26bc5c44c2b8222 0x228c19d4c2d84ba 0x2ff612a8bfc985f 0x1582286c3750a19) (w 0x1cc4a743d587aa 0x5fc47b407384b6 0x30c60468ac6929f 0x942331c6630915))) (q (q (w 0x8c459f4c338386 0x30de43786f0986b 0x15a261cc3af0a65 0x277a61dc5cb0baa) (w 0x23da241c483085e 0x21c4aa49df811a 0x25563658520810f 0x151a090c1210bdd)) (q (w 0x23dc49045478c52 0x14dc4aa8a4c8c53 0x30fe2008578987b 0x3106139826f0f6d) (w 0x162a621c8f713a9 0xeb42984c458826 0x18a440143ad8a9a 0xde4032809e8c53)))) (q (q (q (w 0x954470850107b6 0x24fc2bc84dd0b8e 0x167c2d585350b3a 0x1ecc2ee87730bc2) (w 0x126424f84b10956 0x235c47d80a50846 0x277c048808f0e66 0x20dc41a881300d6)) (q (w 0x247c35e88150f6a 0x225433886090cda 0x1a0a1edc33d0cd6 0x1514066846b08da) (w 0x17bc12a85f5044a 0x6dc12880650bf6 0x34c48181b3037a 0x434178811702ee))) (q (q (w 0xcf4337860f0cda 0x336142827d062e 0x118c47f859f01a1 0x53c470806481a3) (w 0x111c2ce80c709ba 0x3445c6841b0b66 0x4dc0708bb9093e 0x9bc0bb82cd0f6e)) (q (w 0x93c38c81b303ae 0x33417b81e704a6 0x1d5417187730666 0x6044a7817d0e66) (w 0x1ed441b88351026 0x197c32985d1102a 0xf6c33686170d7a 0xcf4335889508f2)))))) (q (q (q (q (q (w 0xa1413e83170c52 0x5da063c7ef1006 0xb2c17a80d3021a 0x197c32983db018e) (w 0xcf4335889508f2 0x1fbc4018629062e 0x3360c08732818f 0x31c41d850b0f86)) (q (w 0xc5c19e867112be 0x2e12063c6291006 0x95412740d184aa 0x31c2e2414f83ce) (w 0x89623c8894818f 0x5ac17b806b1549 0xcce035825085e3 0xbc645a84b505e1))) (q (q (w 0x17ba1edc38f0af5 0x8740fc444781d6 0x289424f851d0bba 0x23c46b80c30932) (w 0x17cc0bb86390122 0xb24165802501a6 0x204c3b98a1f022a 0x43413d82350f6a)) (q (w 0xbd4179817d00a2 0x19b4329865f123e 0x9ec3f7833d0cd6 0x18a44018317018e) (w 0x15dc2cf897a818f 0x69c0e341158bca 0x12d62f1839883f3 0x151612a88f71275)))) (q (q (q (w 0x1dcc088831505e1 0x15143c888f71006 0xe6448e4545830a 0x117e019845e8b67) (w 0x142c2e589a90ad1 0x294c17688b68ad3 0x1fbc62188f70c1f 0x200c2a287911846)) (q (w 0x308c30789d48a8b 0x624399460f8fde 0x12642cf857c8c53 0x5f42a2457d9446) (w 0x22d454e8772916b 0x1512481c2551006 0x9cc41d494f82fe 0x5dc58a83b49353))) (q (q (w 0x7b452e4aa58936 0xbd417b801b050a 0x1444552810d11f6 0x118c21185cf0346) (w 0x20e45f984db044a 0x152c2b985551206 0x179429a81dd1076 0x20543da88351026)) (q (w 0x197c2a280c7107e 0x257c33788830cd6 0x253c3f783390ce2 0x9544018773062a) (w 0xcc415982c1054a 0xed2159c22d116a 0x9e404783cb0a96 0x6040bb85e50936))))) (q (q (q (q (w 0x30240868a1f01a6 0xb04159883d13a2 0x20fc1168331034e 0x197c3298545018e) (w 0xc543f783390cd6 0x95440188b50ee6 0x1edc0ee89a88567 0x17ac2d88535045e)) (q (w 0x287a47dc2550bd2 0xa1c4e8810d0afa 0x20fc15988fb107a 0x19ac373865f018e) (w 0x1fbc19c867112be 0x200c45a8773062a 0x7e419842b384aa 0x152c1188bc7183a))) (q (q (w 0x22d4063883f022a 0x9a42b441158566 0x45441d81810e66 0x220c2a280c7107e) (w 0xcf4338895f0cde 0x200c45a8773062a 0x142c5c6883a822b 0x118c33788830b96)) (q (w 0x167c2d788ff067a 0x20fc40a88370bd2 0x22d43b98315018e 0x15f20fcc1151006) (w 0x22544e88479021a 0xcf4335865f0dce 0x4540fc883d050e 0xc54063883f0fde)))) (q (q (q (w 0x45640188b50ee6 0x12bc19e82250cd5 0xc5408a80c7107e 0x31e40188b50ee6) (w 0x456335865f13a1 0x7660f18b6503b1 0x18a20fcc25d152d 0x1e4454b860f04b6)) (q (w 0x31c40187d9107e 0x248441f42b391ee 0x1ae427088e08673 0x7c2f785f90bea) (w 0x8f416681ef03d2 0xa1444886530d7a 0x24d4335828704fa 0x6e418b88c5160e))) (q (q (w 0x151612d80cc89c3 0x20d43da82b309c2 0x1f6441f851d1026 0x138640187ef018e) (w 0xdb22b4c8a31189 0x15f62bc895d07a6 0x20fc0dc85450ad1 0x1fbc270883903e2)) (q (w 0x200c06382b30fb2 0x138649982c88567 0x4822b4c1f11071 0x4862fa811d823a) (w 0x2382223c0e5088d 0xa1450385fb0d76 0x18a65b2883a8c1f 0x6e45c489f90591)))))))) (q (q (q (q (q (q (q (w 0x142428586288d73 0x9c120850504aa 0x1e42fc4505803e 0x16bc2f4407980fe) (w 0x18a62a5857880ff 0x96c41d87330802 0xb3235dc25504ba 0x194c35e860f0a0a)) (q (w 0x19ac0f781e91122 0x20e435d833b185e 0x6e43da88351026 0x1e40c0879083d3) (w 0x265a0f7c7b51026 0x2ad439981ef0c0e 0x7a40f88c2f04b6 0x1ed441a827d050a))) (q (q (w 0x1aec2b441e98372 0x7a20f7cb0709c2 0x7a60dc81ef050e 0x7be12d81870e65) (w 0x7bc13ec8a50479 0xc543b981b905d6 0x1ae441d41ef83d2 0xa162f585350a96)) (q (w 0x59412d80cd0f21 0x7c417c8997047a 0x23942f682851072 0x196432a865d11e2) (w 0x1dcc26181ef0592 0x6e40f4830f062a 0x1fbc06387d90566 0x21fc37640c79006)))) (q (q (q (w 0x7a6611879082cb 0x2e0a0f7c43d0af9 0x1dca142c59d0182 0x31a159c31502fa) (w 0xfe41ff42f98b82 0xc3c58282dc87f3 0x127c35a866301a6 0x9cc12287b71462)) (q (w 0x4940f3854b018e 0x9cc0ec43ff9006 0x10f626f858a83b3 0x21e45188afd1065) (w 0x200c12a8c4107fe 0xf9c51c8bac87ff 0xffc3148b6512ae 0x152c4d3852d0742))) (q (q (w 0x22cc46d8b29106e 0x13865d48ad087ff 0xe645c545058382 0x15f612a87a08ad3) (w 0x172c2e784330b59 0x16b653085488867 0x17f41df86d70a91 0x1492303cb930a4a)) (q (w 0x183e26f8a5f0d92 0x15da19cc3391005 0x91c16e895703c6 0x43413d81770492) (w 0x23dc46682f301fe 0x20dc29781e70416 0x170435f8803062e 0x25ec2bb40ff818e))))) (q (q (q (q (w 0x176429a80ff04aa 0x19bc32f891f1106 0x200c18b866b0cda 0x3fe4018317067a) (w 0x3320f1c50b110d 0x78c46280cd84d2 0x25fc07f883b11ee 0x31c401883f0b82)) (q (w 0xe142e440ff8672 0x1c7424182f38a02 0x2cc1408a790a7e 0x19c3f085d9085e) (w 0x1b9c48f888315fe 0x19b433786bd0d8e 0x195619e84df0cd6 0x204c2e0883d12fe))) (q (q (w 0x20fc18b87b5106a 0x20e419c80c71006 0x276207fc7d901fe 0x1966107852f044e) (w 0x19d4462854511ed 0x196429a85d90e1e 0x1afc11a8803062e 0x9740f188c48cc7)) (q (w 0x200c41f86631076 0xbe44bf833901fe 0x20d4409865481ff 0x3fc41c83170f6a) (w 0xce417c883d12fe 0x20ea07fc803107e 0x17a42a5859f17ee 0xc543b984c30bd6)))) (q (q (q (w 0xd0412a82f1061e 0x3fc112866b0dea 0x78e4018833024a 0x93c0f383a50c1d) (w 0x1334035834104aa 0x20f440188b30c06 0x225433580c70b82 0x78e41981e31072)) (q (w 0x14b446583f50765 0x20ea112c54b0af2 0x95411282f1819a 0x1e4444a866b0682) (w 0x31c07f869b03c6 0xffc0ec8956844b 0x288a0ecc8370a96 0x275417cc30f13f6))) (q (q (w 0x1bd40ec883b0a16 0x76612a80ff112a 0x28c42f5817d0661 0xbc419cc54b1652) (w 0x19ac1a081d90f22 0x1a6c11284af112a 0xcf20ecc0c701fe 0x225433582258566)) (q (w 0x78e40181e30f22 0x1ac12789c716d5 0x1e441a0816b04aa 0x1ba4156810d044a) (w 0x22cc52f86030d92 0x12bc44a84df0cd6 0x20f40ec883903c6 0x3fc06388030b82)))))) (q (q (q (q (q (w 0x3fc35d893a83b3 0x2ad20f1c1d90fb2 0xa2c266834100f2 0x22cc53486030502) (w 0x7c43da88351026 0x145c1b64225824a 0x31c11289828503 0x20e444a866b1006)) (q (w 0x78e0ec87d903c6 0x78c3c885450681 0x7643ec88950cd6 0x89635d834083c7) (w 0x2b3c24a86c10bc9 0x183c5c983a10a6a 0x20f452f86c909be 0x200c0f880c70b82))) (q (q (w 0x12bc3d882251072 0x7643ec81e31066 0x12bc19c41d981fe 0x28ca0f1c8f708f2) (w 0x179421f8a370872 0x20540f18479095e 0x7620f1c0c70b82 0x277c5ce422588f2)) (q (w 0x12640ab8331138e 0x28dc26d82c10872 0x12bc53285eb0bca 0x31c2e081e3044a) (w 0x28ca0f1c1d901fe 0x10fc34d8ae50cb2 0xb0406388150b82 0xa2e25785eb0bca)))) (q (q (q (w 0x136c1f38181117d 0x257c47b85c114ca 0x20ec12e833f0ce2 0x12bc2f5830f0516) (w 0x31c0f187d9044a 0x5da0f1c1d901fe 0x71416d8ba10346 0x15cc0be8bc70662)) (q (w 0x10e421a8a2309b6 0x23dc519889f083a 0x20542a585550aae 0x7642e084af03c6) (w 0xa2e06380ff044a 0x23dc06689af03b9 0x14d40ec828b1076 0x19d453a40cd83c6))) (q (q (w 0x2e4c21c86cf1446 0x20f426f8a33113e 0x152c2aa88390b82 0x14d40638803102a) (w 0x3fc11284af03c6 0x20ea07fc0cd0fb2 0x3343ec80ff185a 0x2702066c1e30a6a)) (q (w 0x16843c040ff8986 0x1dc11f41d98efe 0x89620686dc83c7 0x2d3a145c64f051d) (w 0x4c4361428f83fa 0xace51082ca855b 0x49e2f98615024d 0xb061a3834b08ad))))) (q (q (q (q (w 0x6cc11d8251016d 0xa2a178c25500d6 0xd02145c193015e 0x245415a433984ca) (w 0x18ac19243ff81de 0x225433582e4864b 0x183e04287888a8b 0x112461180e30e89)) (q (w 0x18ae06f8bb68c2b 0x3052327c25d10f1 0x162232ac1b10022 0x1cfa32cc49f1382) (w 0x1dc4c3466380ee 0x14a453846b584b6 0xc8c43246b980c6 0x44c42346bb8efa))) (q (q (w 0x17bc36846c38efa 0x205c38a88228d9f 0x2c42f7470f8696 0x1f41ec848b090e) (w 0x49452943d98106 0x13bc27585c88f43 0x20cc07787f08f63 0x221e3018ae28fc3)) (q (w 0x228e00380090289 0x22960088be71815 0x22d600580151849 0x52600380090291) (w 0x1e245fc1250fd1 0xc5439048cb815e 0x239612e893a919b 0x19f247dc3750cf1)))) (q (q (q (w 0x240e008800b002a 0x78448ac2270ca9 0x24ce0dc8bc49243 0x11ee1d2811308f5) (w 0x1e7a49acbf71019 0x1e2a4a7c811099a 0x214c481497b810a 0x1ce639c88b49207)) (q (w 0x18760b5861d154d 0x212a107c54b041d 0x49442548b5929e 0x28ac431494f9022) (w 0x2c5f4498390ca 0x25b24cbc0110362 0x2a6c5bc496d912a 0x26be285896c9353))) (q (q (w 0x16ec2ac84391215 0x20122acc5e90bd6 0x19a4e0c76f0226 0x19e431885d17da) (w 0xf524ecc53716e9 0x3cc57d42338466 0xf56163861481e7 0x2e0230ac4cf1645)) (q (w 0x2ec5ec49df8572 0x27e62678c268177 0x2f724abcbcb12ad 0x10d427c49fb8356) (w 0x1bbe0c886ee89f3 0x2ec210dc1910435 0x13b436a4a1f826a 0x151e27685468dab))))))) (q (q (q (q (q (q (w 0x18aa241c34b0905 0x13b42d6462b899e 0x13262648b228b5b 0x2c9a503c193140d) (w 0x132c5284a3989a6 0xf6626583d894a3 0x7ba52ec4cb154d 0x132c60841ef9796)) (q (w 0x29be2678a6e94c3 0x662538c05d1625 0x21f253cc0fb01ee 0x2894213843706ce) (w 0x2a6e115865490fb 0x272552c00f14e1 0x136a04dc09b0afa 0x2e7c2dd457d895e))) (q (q (w 0x2a9e2578a230dc2 0x1852401c89d1005 0x23d44ed489d87ce 0x2b4629b81dc91eb) (w 0x204a572c3f10c29 0x8c45e942c18582 0x2bf614c819a95f7 0x11f6104847d167d)) (q (w 0x255a525c0051495 0x1d42684b059792 0x1e7c3a0876306ea 0x26bc4c144d1907e) (w 0x2c8e5cd8b04960f 0x2bd65928af50dbd 0x1d0202ac0550ddd 0x2972377c79f00ea)))) (q (q (q (w 0x137c47d4b278d5e 0x307c60b879296cb 0x32e06582ae96d7 0x22c211ec25d0479) (w 0x287c16e42af8cea 0x19f250fc29901ee 0x33250fca1f125e 0xcb44524b758b86)) (q (w 0x80c4524b818612 0xc3c4c342039702 0x2296186830703ce 0xc2418382990331) (w 0x4d4094867e9703 0x2e2661b84329707 0xc325c9c20b1871 0xd025cdc2090532))) (q (q (w 0x23c46140998132 0xc3416c81769187 0x10f6206843c973f 0xc3429983510335) (w 0xdb25d0cb9b0412 0x8a44fd46ad8d5a 0xeca5d8c20f134e 0x70412643c98792)) (q (w 0x153c2714bb984e6 0x269c114820e89c7 0x2a7e54f8b80978f 0x1b622d9c5e30b65) (w 0x2b325c0c36b06c6 0xe5408542b7856e 0x29743cc43918722 0x2f2626f8ad4959b))))) (q (q (q (q (w 0x21f25ecc4cf0199 0x1e4a5eec009000e 0x109a5f4c4cb09a6 0x152c50e4bf389f2) (w 0x14d411881dd066e 0x8fc0f38b710a5e 0x19ac338889112be 0x96c452829105ca)) (q (w 0x1ac048817d1436 0x2f6409e892717ba 0x3ec50c869b0b82 0xae416e4bdd8302) (w 0x30561988aa69823 0x1e5a5eecbdd11ed 0x134c3cd479789a6 0x11e42e18bdc984b))) (q (q (w 0x309e28587c297bb 0x15461b085510cc9 0x1cd2332c4cb108d 0x132c58d4c2d8996) (w 0x2f762e18bdc9637 0xc325e1cbc30edd 0x134c33b4c2f840e 0x30e6269879e986f)) (q (w 0x310e5e189450f65 0x1b6c37a8c3b0675 0x1b1636286bd0cea 0x136a61dc50b1399) (w 0x23343964c4791de 0x29f2466c33d111e 0x5045894c498532 0x2c4424e4c4b801e)))) (q (q (q (w 0x31362e188f69623 0x1562627c4af0ac1 0x28dc2ae81ab0462 0x15662578a33082e) (w 0x1b1c51e84d312a5 0x28f629b85670db6 0x1e72628c4d30f31 0x101457f4c5389a6)) (q (w 0xe8436d84950dce 0x142c2d08a3d0ace 0x28f66298c510a6e 0x30ec2e5826916ed) (w 0x1b845114c558a16 0x12bc53281ab0462 0x293e09b8a4e98af 0x31661b383cb074d))) (q (q (w 0x2b3c588813b141d 0x2545d08bd898b7 0x4dc31881811743 0x31642ae83af141e) (w 0x316c35f8a6518ae 0x2f742e08c4d095e 0x4dc5d0863098af 0x2e7444f83af141e)) (q (w 0x315c26d83c70302 0x31342578c5b0d7e 0x2e862e18bdd0b82 0x2fbe1b083c717dd) (w 0x133c285897f15e9 0x17040c08a1904d2 0x170c50e8ba1189a 0x25fc2e1847892ff)))))) (q (q (q (q (q (w 0x1b6427989b092ff 0x1bcc27986e28db3 0xc342d08c428dc7 0x66c474867b0332) (w 0x13cc27a85749363 0x28cc21a889e95eb 0x23f42e0843f136e 0x283423c897f095e)) (q (w 0x2e065c0889e9743 0x18c404a8b9b17b1 0x2e041d78a0f026e 0x170462d81811742) (w 0x23dc4bf8bdd08f2 0x2e041b38bee9703 0x17045ee8c5b02fe 0x2e0626a88f708f2))) (q (q (w 0x283a5d0c32311fd 0x15e25f7c013002e 0x7f41238b9b00d2 0xa640bb830d012a) (w 0x2f6409e8a0f01ee 0x12bc47b8bdd0302 0x11e44bf8b8109b6 0x2e6e16c830c9703)) (q (w 0x29c65388063173d 0x4f45c0800f1626 0x23dc23c85c117b2 0x293c5388a0e9627) (w 0x1784255813d0936 0x2f745f78a0d1626 0x23dc4bf84790b82 0xe4c1be497f97b2)))) (q (q (q (w 0x2c4e265880494e3 0x25fa5c0c4cb1095 0x10844e1497f8b86 0x4c00b8c369387) (w 0x2f76269878a973f 0x2fbe26583f10e69 0x1c8a626c4cb0ee9 0xebc24a4c5789a6)) (q (w 0xf445324c5b9216 0x134c3c443d193ea 0x345cf44d392fe 0x101436c8494973f) (w 0x173437a86e715fe 0x118c21f8c390b42 0x1e5c5cf89f508ea 0x314c62888f709b6))) (q (q (w 0x25ae4b585d88db3 0x28ca62ec2091641 0x11142ac49a39346 0x25e435b4559946e) (w 0x1b642318459184a 0x314447b8c5309b6 0x105c2f08c248d6f 0x1adc1f389a3147a)) (q (w 0x1ade47b8b9f0f2e 0x27d453284590fb5 0x15662f085588db3 0x1b6426d89a3082e) (w 0x2e7c3cb86b71872 0x116432d46b791ee 0x2e4230497993ea 0x28f647b837d186e))))) (q (q (q (q (w 0xc5c08ac1150679 0x2eac4794c37821a 0x14a46038bab9286 0x100462b84d30ae6) (w 0x8245d54c5f973e 0x30dc5ee8c5f0a5e 0x136c269840118ae 0x8f25d5c4950932)) (q (w 0x8244a1823d8372 0x14bc0f3899517ba 0x18144af85670a6a 0x172c37f86fd0c8a) (w 0x4345d58c250a16 0x136c1f384d30932 0x317429749438b42 0xa1c29a825f17ba))) (q (q (w 0x257c36e85670ada 0x172c37a86fd0dce 0xfdc6128c570a16 0x250c20284170bc2) (w 0x134c3cb88f70b42 0x97e26d83e7173e 0x17ac17f81570285 0xfec2a589a7147a)) (q (w 0x220c17c89d082af 0xbe637286df0c0a 0x21c42da82290661 0x28dc29785e50bd6) (w 0xba417c85670a6a 0x172a17cc4db07ce 0x1b7c33a888314ee 0xbfc2f546df8dca)))) (q (q (q (w 0x159c29a852f0dfb 0x142c17c8bdd0dbe 0x316c0868157184a 0x136c1f384d30932) (w 0x25e412f8c39079e 0x13946298797173e 0x223a0abc6b711ee 0x142c2b386e50cea)) (q (w 0x28dc6128c570a6a 0x55c20b85e107ee 0x136c1f3825f1872 0x2e7c27286b712f2) (w 0x55e47b879718a6 0x27d212fc1b915e1 0x55c5f442f98a9a 0x7a20abc8f70b7e))) (q (q (w 0x26842bc41e987aa 0x19d448f85d70a6a 0x14242e586ff0dee 0x1e5c0ab849f148e) (w 0x2d3453343d59872 0x127c2d083d5184a 0x55c62884af1872 0x2b0c2eb43d598a6)) (q (w 0x15ec2ba82550a6a 0x1b7e0ab849f0d6f 0x118437f80d31531 0x1b7c28483930b96) (w 0x229a36fc4d30372 0x176c13d8bdd061e 0x197448f82cb1812 0x118437f86f701a6)))))))))) (q (q (q (w 0x1adc28483930b96 0x55c24f86df1642 0x1ada36fc5a109a6 0x1c2c44185cb0a12) (w 0x123c29685350bae 0x12ac1b6849f0dbe 0x12b45cf879713ea 0x55c2578c390b42)) (q (w 0x8f611e84d2891f 0x265418c81630ec9 0x2c841048bdd1812 0x14d429781e7047a) (w 0x181448f85db0bae 0x1bfc37b86450cba 0x123c612850b0b96 0x12c424f85a109ca))) (w 0x12bc61c84d318a6 0x135c2df815707aa 0x55e5f488f702ae 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(28,896316391606640786),(31,16617053857904989653505839888341221385),(33,112163609231406),(42,247610677356250354299502420008),(43,111611974123661),(50,16616688715103144019930474951534026758),(51,111834936563369415197720626),(52,1135037413930541228),(56,1504253957957099527),(57,423364205576634385),(60,122406174417886809864421391),(63,1139544311153205436),(67,842269899086766219),(76,175927296401423),(77,82215848109282772222312456),(91,11677712430),(93,103366643605651),(99,117660227911766),(100,3166841946425577600608726120151796729356886022),(101,126034796609695310135140377),(102,14362820694),(104,96217401974833),(116,1504261105521451088),(121,968361341193633816),(127,139100838666357),(138,517946946456313882),(142,117570471193471488694116358),(144,16616688732437931716369072554770653190),(147,1825580289944514897476308764278790),(161,837756402579759239),(164,981886983952621703),(167,96216797290539),(168,1135007722015465502),(169,1058466323049701515),(171,1294431),(178,3039280),(183,63779258482776),(198,80273610948643),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,14905419600110310195234),(208,873793445264703622),(209,7158151948349799022735),(216,107214464712872),(218,247607957051772773401360482314),(223,10846928735012546469894),(227,100066833784966),(228,100067236438150),(234,15975348768584749072392),(236,1135040157474267164),(238,202317723697200),(241,1360113478899417105),(244,7896026205551489114135),(247,8892326058356624605360),(251,10994520702001000833034),(252,563012082136997935),(253,10994736881380184383498),(255,72844938756707060769087634),(257,76472970648196653763477643),(263,76473450479738993033724076),(264,1053944579064430763),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(269,247606446115881703097323814922),(274,13651153627726515724338),(281,138554573168781),(293,833262149740863630),(303,30239791374358),(309,2271877479334687806636249575604240),(318,26391433527334),(320,72846377841457033391915177),(322,9003105606939358675099),(325,282270278373146871828672757766),(326,11289668611578937106450),(327,623994626214584604382704558251),(334,9003105586046356021395),(335,63228026224727),(336,1089971177462849682),(337,1089973376486105234),(342,68915671624569631903293579),(343,29059063855),(344,8375664084311025746090),(345,11437828105237896060950),(346,1288077325875011610),(347,139102986346675),(352,1540348726613663766),(369,12416630936),(370,21475221521),(376,51680335159311),(377,13873563895874835988553),(380,72846525446943617425531074),(402,2515266397298923014271456770277404),(407,1139540462862295197),(409,96768768655375),(410,517972787328499750),(412,21475172369),(418,80273610948675),(423,1085495066901217414),(428,14794739153262386675778),(446,13423403142),(447,14362927238),(453,1612342548104814662),(454,1026942225639678146),(456,7416487435122425118868),(459,1139543212648243401),(460,132506990485680),(465,423388948615282714),(467,8929215044004330766538),(469,12175328519691929477130),(470,1085496717511073962),(472,128657491853515),(473,119860459298954),(474,128656552321162),(475,128657491845258),(476,9335142504913780293833),(480,1504253958830006342),(484,121510666264714),(486,116009685147786),(487,1139539913509396685),(488,626470808303195313005045358786),(492,7890714018136336801451453955981327),(493,1085495067035623600),(507,1026937277300359313),(508,8892357580805304238225),(511,391843407506694170),(515,1139539913106481325),(521,12470404365078758055954),(522,12470512453668838203410),(530,995413179554291858),(531,1089988771796639890),(532,1089990970819895442),(537,13873626950668336824372),(541,7859263338288086687922),(542,13651108587332195508274),(543,1139543762806735053),(544,8929066404873044705419),(546,15906570445),(547,117570471175457090184601610),(559,128105319817359),(569,68916704763853643288092819),(572,14631485535),(573,4169446095848346984465),(574,76171182131326297667141807),(577,247616723276773655335487995922),(601,9335147000265996673211),(602,9335137990316754706608),(606,1026942224498704541),(612,1504252309159936014),(614,1288079525166702606),(616,76170222553837499367522392),(624,8633913992795529773222),(625,132506923163821),(626,1859799),(636,131955691249808),(642,70729023460506727251017897),(646,391853851592048654),(652,16108036264),(653,15638003880),(661,8670992143371883397274),(672,2535581007851665260734022372622370),(673,20771398481735503198137239968799850530),(674,6308618257),(675,277331515939561726010775109666),(676,13429788193594314162220),(680,9335151508814030282946),(684,344405969217510633141496181098154345242818),(685,1135039063399416012),(686,1080994218401956012),(687,109413622153383),(688,1135039063399170220),(692,76473450484243692709707952),(702,139102919524560),(723,13651153627726985224245),(726,307042983687456028022492430370),(729,626470506071744914045481230512),(731,120960977158219),(732,1103514965451964596),(733,134706416484532),(734,16443482301),(752,1085492868750647490),(758,3539038),(759,14351864145614343323654),(760,37783101309053563100954672),(761,14647012050793696149510),(762,14315123789751604543522),(763,2312442300355490579888528234397714),(764,14942159955973048975366),(765,15089733908562725388294),(766,15089887040847405711394),(767,231450889044006),(768,11843372707404541722672),(769,3514655),(770,3547451),(771,33067857343278268256500813882572209388418291269666),(772,3481873),(773,3547409),(775,819741997224288271),(776,3514649),(777,3547417),(778,183624280965134),(779,3416349),(780,3547421),(781,3383583),(782,32342234076958383396831246),(785,1053958323832209555),(786,4612194984016132948048),(787,14499591230488700059682),(788,1139543212648169648),(789,1288077325338140697),(790,14499591248083033849922),(791,3186987),(792,990912325216264334),(794,3219763),(795,14647165200672710262850),(798,3318099),(799,129207784038539),(800,423364206314962958),(801,28412708573288342992797710),(802,3547439),(803,76473487373228241709498562),(804,3186995),(805,14942313105852063088706),(807,62128715694127),(808,80273610948709),(809,3383607),(810,1026919682631098536),(811,132505110683753),(812,111834973213594453799485490),(813,129207314825421),(814,3547447),(815,3383611),(816,1441290430901878830),(817,1089950282311655439),(818,131956025983071),(819,1089971173771354166),(820,130307833077937),(825,2351152),(826,3547457),(827,711649014735487006),(828,196820165476422),(829,1089951383434608754),(830,1080944184179867760),(831,702641815480746012),(832,1053922586415644778),(833,15052993570294320398402),(834,1917155),(836,76473487157030168680571050),(839,1562800753113382926),(840,1657439569421631592),(843,3187027),(845,1859767),(847,12765561280205473407007),(848,157232243359761),(850,503637179181652529255754080857739783372866),(853,21475860539),(854,76473450448206100537344194),(855,3514715),(857,16443400371),(858,32988503293969),(860,15906463915),(861,1135039057962598461),(862,3383655),(863,1982691),(864,1103514963975757970),(865,8855419025868774957083),(866,1616860993286897712),(867,3383659),(868,3416427),(869,3481963),(871,13466420430076284846086),(874,277331515939597768003812868140),(876,626470808303195314104691253442),(878,1666400589322010674),(880,134706416525492),(881,9298244509316631068872),(883,3383667),(884,3416435),(885,3449203),(887,1134993977180651535),(889,9298244509318241714380),(892,7785480286),(893,1026919683100868776),(894,9335115471767922368667),(896,119858445148206),(897,1558304301049856026),(899,522480785271013458),(900,21475319837),(902,9335151511563212128460),(903,128657490935875),(904,797232803033186448),(905,2842718),(906,58830046847058),(907,1058442130840871051),(908,819751350858604686),(909,136128400889713847613745612530154444308486),(910,31737402160198258094604322),(915,1053937981860438171),(924,810742502202146832),(932,684627416971264024),(948,8633918497494601515146),(949,76473450479742294387491010),(962,139102985633880),(963,284756435538809090376894529542),(976,423388396711567382),(977,139104530301141),(979,819735405792378934),(981,837749804301860922),(984,25233760344),(985,68727262117948),(987,963869287847886934),(989,981864992377716826),(991,29058629680),(993,202317723664401),(995,8117531279314652823711),(997,2028456387322249135360833805762570),(999,1135006073687965820),(1001,139104597278893),(1003,10551960978765486702617),(1005,130306826453197),(1006,1139544862318100653),(1007,8670987639222433071242),(1008,8043744286519219970071),(1025,963872585039945786),(1076,95667176218673),(1077,24025825347),(1078,24025825315),(1079,15089945614031377539106),(1080,131955892592797),(1081,2941249),(1082,2629919),(1083,1445707159513022486),(1084,6308724784),(1085,19260735536),(1086,73148646149317537614151818),(1087,3547184),(1088,1914091971287842864),(1089,3449209),(1090,3088705),(1091,1932094270001618958),(1092,7785480240),(1093,2170465435547780508135207559380998),(1094,508966138500808752),(1095,21475762193),(1096,3383599),(1097,990912328102273183),(1098,3383390),(1099,986406526565638286),(1100,7785398360),(1101,3481959),(1102,183632468303886),(1103,73148646153823890047664332),(1104,62129655119889),(1105,981871590655615111),(1106,6899884008966661201934),(1108,247615514018863101733507317766),(1109,3547423),(1110,1058448728514674830),(1111,1360117327257264170),(1112,21475762223),(1113,3506270),(1114,86447494243346119557873678),(1115,51680737902614),(1116,1080949679992578107),(1117,15839617219),(1118,1288077325875011598),(1119,6863008500583537827867),(1120,8965991420966902775942),(1121,7932924206644854997131),(1122,175930249535536),(1123,563012083009650736),(1124,139102918713405),(1125,1002751380978961247444312219663),(1126,1441254145810104433),(1127,68723436568618),(1128,1139543212648366288),(1129,1139543212648317130),(1130,3468258128225397555214),(1131,963850593868234838),(1132,3481935),(1133,3514703),(1134,3449143),(1135,68727262117917),(1136,196819158491177),(1137,3383643),(1138,7584071727),(1139,37783211930970660580843549),(1140,1134987379708313724),(1141,18777556488058129388781529378379333666),(1142,3440734),(1143,1139536064882999490),(1144,3481903),(1145,30239724019726),(1146,986395533261389980),(1148,2028466291749516060052333485178886),(1149,196820165476439),(1150,14765744323),(1151,7785349180),(1152,517946396431851542),(1153,1080962878159519856),(1154,157783609884694),(1155,16980418780),(1156,3449175),(1157,1053963273782313164),(1158,1062978719844090060),(1159,3383639),(1160,3088727),(1161,21158637079216357957189649),(1162,1026919682966642856),(1163,3514711),(1164,423368604764200974),(1165,58829979648014),(1166,9335079443522806939842),(1167,3416445),(1168,1049464069583937707),(1169,14315123807345938333762),(1170,16980418748),(1171,986391133402873998),(1172,842260551895662682),(1173,1058448728581857446),(1174,788217356300238987),(1175,842269348257251467),(1176,1062978718233223343),(1177,13208386729564038422575),(1178,1693485413769838650),(1179,3383631),(1180,3416411),(1181,770096),(1182,7584022575),(1183,132506990542936),(1184,12507189738243388162054),(1186,138548934582331),(1187,1089973374874959933),(1188,1135002774078464046),(1189,1135035759427665981),(1190,196820165247014),(1191,9298140900131283918875),(1192,1053929181941620766),(1193,1089999763288121374),(1194,1914089222441812010),(1195,132506990280872),(1196,1135002771461660718),(1197,51679127060494),(1198,132505715417264),(1199,3481969),(1200,202317723697232),(1201,68727262085179),(1202,3039553),(1203,76171219020309195453202601),(1204,118761685803158),(1205,68727262249020),(1206,6980091992),(1207,1135037413930401964),(1208,102816753819802),(1209,32438948700186),(1210,2028448957264014187361744988487686),(1211,2028404384168011861222355525255174),(1213,837756396002205711),(1214,206715904262229),(1215,1499231),(1216,1134993975368638494),(1217,9298249016208349970520),(1218,7651115062),(1219,270242369075757070),(1220,8633913992245169733770),(1221,120960977158227),(1222,32989308600346),(1223,68723436503066),(1224,990912328639144095),(1225,986403778591932555),(1227,1026919682631073959),(1228,87421509361679),(1229,1612342547366469679),(1230,120960976576539),(1231,129207784136843),(1232,2621617),(1233,8634067138824709480642),(1234,25233858648),(1235,1139543212648317098),(1236,9335151511563211866289),(1237,517946396431851546),(1238,1058448728581857422),(1239,7584071768),(1240,5111766441737893399982887079559260),(1241,1139544862318485724),(1242,13651108582383788974135),(1243,76473450479740094625972418),(1244,8154447287109677211790),(1245,3547196),(1246,7969930299079226622057),(1247,1094477525197996179),(1248,8043618171433854951451),(1249,990912328974688403),(1250,139104060407989),(1251,1139531663749259406),(1252,103915594293390),(1253,96218677321870),(1254,62129386946608),(1255,8633913992245169840270),(1256,11585073225236054728730),(1257,8080642289266014240910),(1258,770108),(1259,132505111232621),(1260,8929278042715557077101),(1261,14698438810),(1262,8117553796212002873523),(1263,1139542662825058485),(1264,131953073455153),(1265,206715166056473),(1266,131951059410991),(1267,14020088508102268911676),(1268,76169226528751006384357530),(1269,1094478076094898346),(1270,3449191),(1271,1026942225773822146),(1272,1080963428250878096),(1273,1085497267870892232),(1274,1026940026482163906),(1275,206715971362841),(1276,1504250109263994911),(1277,1139543762806472877),(1278,1139531116543705242),(1279,1058466323049431179),(1280,1914089222441615402),(1281,981864992377716831),(1282,15369715807),(1283,2028404386284037923462673126735878),(1284,119858982019126),(1285,119856968753176),(1286,15369683039),(1287,963850593868234847),(1288,1094477526070542490),(1289,139104060383445),(1290,14362894431),(1291,128657222615135),(1292,117657408626704),(1293,117659421892654),(1294,131955757547615),(1295,4868241350068433632791428345151600),(1296,103366642786331),(1297,139104597270716),(1298,1053962723422060682),(1299,6973675491067398676618),(1300,1288077324264357913),(1301,68727195025496),(1302,309520375071023889232731373602),(1303,7158129430352400441490),(1304,1139543212648267957),(1305,8634067138824709439682),(1306,21475860509),(1307,1139543762471190740),(1308,3154370582),(1309,986391685037965471),(1311,29059686448),(1312,1026940025743884441),(1313,1693529397926690904),(1314,12765628834750780399645),(1315,76171219020335037466517712),(1316,134702725243050),(1317,1338782651207984607975840436797446),(1318,3473502),(1319,990912328840241299),(1320,50032745693198),(1321,51679127093270),(1322,517946946456313878),(1323,51679127060497),(1324,1062978719844114637),(1325,1630366294275350619),(1326,1558304301117038618),(1327,3407966),(1328,50031738740753),(1329,563013732344250460),(1330,1139543762471190745),(1332,423370803921633306),(1333,132506990485703),(1334,12619077197077225750535),(1335,56831271426890306259586198367665405986),(1336,15637995654),(1337,916177787583101432530488442964),(1338,2621629),(1340,7158160953350030549130),(1341,1058466873409495179),(1342,76473192009122789901680778),(1343,1103515515208163498),(1344,1053953924913266859),(1345,1089975025887764626),(1346,73146911988722182323912850),(1347,8929066404872709161106),(1348,76473487395749536770457772),(1349,1090000317138518221),(1350,12618090910408166268998),(1351,68727194976316),(1352,1139544312226742453),(1353,2974031),(1354,21476286524),(1355,68725785452592),(1357,1067478468093370536),(1358,51681006321693),(1359,58639839069354977142194310),(1360,648596970684858415),(1361,1058448728716075162),(1362,73148092724462484783751307),(1363,76473487395741290433249424),(1364,1058448728715903115),(1365,21475860533),(1366,14315123789751940145186),(1367,8412688189493700214941),(1368,13429788193594314203180),(1369,21475319861),(1370,14905419600110645796898),(1371,986403780672577695),(1372,851283146058317978),(1373,102816485294234),(1374,819754099772031030),(1375,139104060350652),(1376,1666400589322141778),(1378,792729753027223687),(1379,1085463728873414798),(1380,1058449279075868826),(1381,1085463729074946190),(1382,104580717184511244448808986),(1383,120960977551507),(1384,1657393389933256752),(1385,120411087610010),(1386,1630361895557619754),(1387,73753109036604657726046386),(1388,6715407537944660877366),(1389,6899902026121131114550),(1390,8670987648018593210506),(1391,1094478076094660755),(1392,103366643761299),(1393,1288079523287638030),(1394,1504264403787325454),(1395,76472970792326687394119834),(1396,1103514961828012178),(1397,1080994218401956011),(1398,1950085030084952078),(1399,1135011021960085660),(1400,30239791300630),(1401,873796744135131270),(1402,16175112400),(1403,7158124910807975280774),(1404,1135039063399309484),(1405,76171182140359338062487722),(1406,7158178974346951868550),(1407,1666395641519890514),(1408,1878064824006098994),(1409,1396179110363324454),(1410,9298244509314483323048),(1411,1135040163111223384),(1412,76171182131347188388020378),(1413,1878064273109434418),(1414,986404327542382734),(1415,12617969311018801094687),(1416,8929210537655118545042),(1417,119859250454586),(1418,963870386017198219),(1419,87421510402063),(1420,1139531665762648237),(1421,1135040161635016799),(1422,129207784546474),(1423,86871082655759),(1425,9298244509315355771048),(1426,1657386792259026961),(1427,1932103070188789786),(1428,139104395583661),(1429,129207314784410),(1430,1085496717980573866),(1431,163425616307353245215308726278),(1432,9298248983227028275317),(1433,8412526042313250930856),(1434,8707800051580771631158),(1435,8707682954685549297681),(1436,711653962940539014),(1437,71333560152741101678542877),(1438,846779545692659851),(1439,7158183480145401471146),(1440,7158183480145401471149),(1441,133055739748507),(1442,810742502202261534),(1443,1139543762470928564),(1444,846779546699489450),(1445,111227005224253652019314718),(1447,9298244509318241452204),(1448,846779546565034131),(1449,986399381686542483),(1450,8670996655217579475082),(1451,8892375604000108069040),(1452,101716571013289),(1453,1085496714558021774),(1454,1139539913509036205),(1455,968370137823658119),(1456,842269349196808334),(1457,56826228627673894269403165),(1458,1612351896101412951),(1459,1504261105521393734),(1460,827014675118119710667733123086),(1461,981871590654828571),(1462,8634062633022300250250),(1463,8080642281020750913695),(1464,986391685037899935),(1465,968383331963191431),(1466,12483747926),(1467,1135040156668960784),(1468,9335151511563211866284),(1469,1058470170803527855),(1470,1135028616763613340),(1471,8633787863964255625246),(1472,138553095848031),(1473,6899798441129537486876),(1474,96768768532615),(1475,1085496717980590253),(1476,7626493054561326145319271622123554),(1477,9335115476166841483452),(1478,8892357585203820658882),(1479,981871587366625310),(1480,990912328639144093),(1481,1058470171944280203),(1482,83568655515672),(1483,819738701038542902),(1484,5608467799828595417175),(1485,842273747041992855),(1486,131955691233424),(1488,68727262085149),(1489,14295818374),(1490,1135035757280059467),(1491,824239005419749462),(1492,96768768655499),(1494,128104850071694),(1495,968361341395034254),(1496,76473487400253688703828142),(1497,842269899086880907),(1498,58639839069350577686372486),(1499,1288081173628837910),(1500,1085468127255675049),(1501,76473598022154291630325941),(1502,76473265944722270892425372),(1503,14630510679),(1504,1859763),(1505,9297996768449997275194),(1506,1612351895698735142),(1507,76473450479738993235148974),(1508,1630366294208110634),(1509,16175112368),(1510,72846488521905530851418279),(1511,7158129430351393734795),(1512,131953677172822),(1513,9298240006267967209642),(1514,4624869764775942602002249773301894),(1515,6789226075725204021383),(1516,14362820703),(1517,13651113095330339184727),(1519,139104060399804),(1520,138554707320949),(1521,1062978719843836079),(1522,124806650757288),(1523,8412557571359201657000),(1525,1089950282312196177),(1526,1135040163111411824),(1527,981863891188047953),(1528,950362888018804883),(1529,8929305113247897239696),(1530,963870386016690230),(1531,25233883249),(1532,500184299868763656465291255862),(1533,8670843516337842946223),(1534,1657454966879428712),(1535,1878064824006230066),(1536,76473487395749536770457777),(1537,9298240006267967250602),(1538,120410617364555),(1539,66195846802871445708161179),(1540,1396179110363324438),(1541,1139513522210095258),(1542,121506236194840),(1543,1053941280395296874),(1544,6973693518111768363158),(1545,846779546028318867),(1546,5132048865246516429862239298879632),(1547,981870484633411611),(1548,86446239585475346231975950),(1549,963853886832238615),(1550,70729023428980979902242951),(1551,711654509138894875),(1552,7896044219949998620695),(1553,963870386016215063),(1555,24696987665),(1556,1396163716931960863),(1557,86441664356074460052430873),(1558,119856431882256),(1559,842270998598467723),(1560,1085463728873529489),(1561,792729753027199111),(1562,71636012991137276994363562),(1565,7583957040),(1566,4612194984015730294826),(1567,132506990280849),(1568,8892294512816187367510),(1569,9297996768450601451612),(1570,7505328435577908255056601729613842),(1571,9335079440773289672898),(1572,626468388938756412872705859722),(1573,8929210537655118815371),(1574,119857237188636),(1575,8855504630003004965036),(1578,13873086583586251743312),(1580,8929291605748087439565),(1581,990912328639283339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f45f686bb11fd 0x2214466416382ae 0x6040be8163134a 0x55c09e823d82ae) (w 0x9a41f88c3a87ab 0x25fc3fc872b091f 0x2032269c1570302 0x5f4431877d1356)) (q (w 0x2c6c5d046b782ae 0x5c50146df9702 0x24fa37bc00d0026 0x9a4440470b8aaa) (w 0xcf45bb867107e2 0xbe449f479791fe 0x196a17cc46315ea 0x241c32389f5083e))) (q (q (w 0x27cc1ea464788e2 0x242c1b487db0db2 0x126447e85bf08c6 0xbe411e43d588b2) (w 0x4f41ea864708c6 0x11642df88fd0932 0x9a4446423d82ae 0x299433285350a16)) (q (w 0x30b44fa86df0e16 0x8f450286f7189a 0x55c2df817d0302 0x132c422423d88c6) (w 0x8f626a823c85f3 0xc8c47f89d90f2d 0x23aa1eac1570302 0x17344be856b0b4a)))) (q (q (q (w 0x220c4af85150a26 0xfc43378671139a 0x21643a08269111e 0x219c43087cd105e) (w 0x55c0c0816307aa 0x16845f5856687ab 0xb22289c5cb13b2 0xfc430045cd84fe)) (q (w 0x1c843bd8269111e 0x136a300c77d0f02 0x2f8446f4647847a 0x240232dc85b0ef2) (w 0x1eac33f87a701a6 0x25a441689db1252 0xdb40068013002e 0x12040ab897f0cb6))) (q (q (w 0x12b425584b10b7e 0x15f411e8647093e 0x9fc065465b847a 0x205c3dc88490a82) (w 0x11ac23684a50a2a 0x2c6c36f85db0b96 0x220c336891f0646 0x25fc5048a350cde)) (q (w 0x16fc58d45419702 0x2abc62683230f66 0x8f437b8c471702 0x191c24f865b140a) (w 0x9a45f78c3a847b 0x27bc3e381568c8f 0x8f45068479142a 0x1b6626780c68cb7))))) (q (q (q (q (w 0x1264385c13d17b1 0x27bc0ab865b0836 0x8f423c8a0d142a 0xd9c21a890a8f2f) (w 0x28544f784db0cb6 0x196e11e8a0d08f2 0x10d424c813d0db1 0x11e40ab897f09b6)) (q (w 0x1e5c32d8a8b06da 0x283423c8a1513de 0x237c390423d847a 0x118232dcb770e82) (w 0x199c3fe479781fa 0x280c1bd87968f8f 0x11d41b181570852 0x137c331479788f2))) (q (q (w 0x198e0dc88f30a0e 0x27a440c4cb1091 0x1ac152806507ae 0x79c1398253002a) (w 0x13ac0d9818f037a 0x238428f85210e02 0x182433185010a0e 0x19ac33886bd0d8e)) (q (w 0x95411785350682 0xdbc1c9834f14d6 0x30b44bf8a0906ca 0x294004888109be) (w 0x28241438b12813f 0x19d438443d792fe 0x162c26586ed100a 0x12d21ebcc4d07ae)))) (q (q (q (w 0xf5c1868307048e 0x3040618177012a 0x3e404f8461080a 0x11d40ab87970012) (w 0x1c3c6268b7d08f2 0xbe444084df093e 0x79c0478252813f 0x141c29087010366)) (q (w 0x19ac35e86c70cc6 0x29ac12a85350682 0x55c1b78393069e 0x137c616897f1412) (w 0x97a1ebc0071102 0x2c4c220870104b6 0x118406981711202 0x27c007842907ae))) (q (q (w 0x28241b183b905f2 0x22046168c4d12fe 0x6040be8b7d0b7e 0x8f423a815709b6) (w 0x191c332409f88f2 0x55c0c08c2d013e 0x1fe447987e2813f 0x9a42f843d792fe)) (q (w 0x1aec5f685da896b 0x257c61384cb90ca 0xd043368671123e 0x218c480880c8c8f) (w 0xfc419185f08d77 0x1bb62d087b28be3 0x1f1a387c9590fc9 0x220c2e5870f04be)))))) (q (q (q (q (q (w 0x1e5e4bf83410cde 0x1f9c4a4870f0f65 0x18c38c879704b6 0x5c40ba89b1093a) (w 0x34c07c80fd08ba 0x5f40c0897f0cb6 0x2444d8479782ae 0x55c24f817d011e)) (q (w 0x1c3c47987c68fcf 0xb94330470f92fe 0x1c3c2e586ff0cea 0x12444dc806b0fce) (w 0x196c3cb84610842 0x55c0be849f0302 0x14242df83930cc3 0x196a37fc47506b6))) (q (q (w 0x264c4d846478c8e 0x11740b881750e32 0x5f44bf80f901fa 0x65a387c5bf02ae) (w 0x118409d89cf06f6 0x249c44b89b902ee 0x1e5e23a835b02ae 0x5cc0478b6d0fcd)) (q (w 0x127c1ad870f0f2e 0x191a387c5bf02ae 0x291c2df870f13c2 0x5f42be83650dfe) (w 0x136c24f81570302 0x191e11e809f08ea 0x11740b889ff1361 0x55c0be80f901fa)))) (q (q (q (w 0xdec23046ff8b7e 0x4dc0b9849115ee 0x124623a835b02ae 0x17742eb832303b1) (w 0x26c081815483b3 0x2c0c07081b700ca 0xc32032c901062a 0x219c03288110526)) (q (w 0x20bc42c87fd0f02 0x247c30481d90f9a 0x19c415286530c2e 0xd0400a866b0cda) (w 0x14d4294825504e6 0x12741c98a6b069e 0x244052842108c2 0x12440bb87e700d6))) (q (q (w 0xd941ad8b93170e 0x5fc32d8c0d08ea 0x5f40c0849f12fe 0x124c3ef406582ae) (w 0x198204dc13d0276 0x2541bd8029137a 0x60404d81770c7e 0x191c37f85bf09ca)) (q (w 0x15f426d849f02ae 0x8f41ad809f08ea 0x40e2478bec8137 0x310c1878b6f0611) (w 0x21920aac1570f66 0x12440818155091e 0x196c04d8b9300ca 0x5f42df84e50302))))) (q (q (q (q (w 0x127c0ab86470dfe 0x27c23a857d09b6 0x1772032c23d06b6 0x20fc0db891f0a86) (w 0x2bc43da8813106a 0x2fd4234846b0cda 0xa94187893f0682 0x1954183806904aa)) (q (w 0x1c644c481ff04a2 0x303424f838106b6 0x8f41b28a470a2e 0x25fc0bf8b1501a6) (w 0x26e0ab817502e2 0x220c4f1825f0fdd 0x286c12d82e50cde 0x108c2cc83cd0136))) (q (q (w 0x34c58a8171144a 0x285c4bf81811432 0x1940ab817f181a 0xd945238509013e) (w 0x1c2c0ab409b847a 0x76645286d882ab 0x283c0488a1b04b6 0x25fc51284230b32)) (q (w 0x7620ffc06b02ae 0x286c24e825b0b32 0x1ac0ff892d00ba 0x286404d815502ee) (w 0x1940ab897f0302 0x17c441f409b813e 0x2874267860104d2 0x55c0c08a1902fa)))) (q (q (q (w 0x26c2e241d9942e 0x127c032897f03b2 0x22b412f8a1a8137 0x220c4f187ef018e) (w 0x7664bf83410cde 0x95412d82511435 0xac1cf850903b2 0x25fc0808039006e)) (q (w 0x11a4063402b81a6 0x1c642948209127e 0x77c022403992fe 0x762022c57b073e) (w 0x724022825b0a12 0xdfc24e80391436 0x5d401580090846 0x27c11e80d302e2))) (q (q (w 0x5fc03281811432 0x1272015c97f02ae 0xe61d7863f0b2a 0x133c4bf88f30fdd) (w 0xe450780911436 0x28640aa817700d6 0x24fa01cc1570302 0x1674063852708d2)) (q (w 0x31415f82c315be 0x145c2718015052e 0x5dc24e8045012a 0x3c09b842306fe) (w 0xd9401580390012 0x1944bf8181047a 0x5fc60684d5013e 0x2862015c09b02ae))))))) (q (q (q (q (q (q (w 0x55c0c08039891e 0xac04dca1d008b 0x133c41f402b80ca 0x55635a8a1a8203) (w 0x1944bf802b0b89 0x287413488c68057 0x136c231839b0de6 0x60450c8361142e)) (q (w 0x1dca0e4c10102ae 0x166418641d9899e 0x4f424d84990a52 0x28742ba86d902ae) (w 0x72426d80450736 0xac04f897f047a 0x2a8c04a41c980ca 0x2458680958186))) (q (q (w 0xebc09e8499084e 0x7241d38bd9113e 0x60411e836306c2 0xac04f806502ae) (w 0x126c6208a808057 0x31c09e8c0b061a 0x133c257815712fe 0x1c342f2823112ba)) (q (w 0x242c2c785991446 0x28720e4c4af06c2 0xd6c0e48045136e 0x2282022c36506c2) (w 0x14d42a58a1d04d2 0xd840228a65113e 0x55c0c08a1906c6 0x8f4015857d095e)))) (q (q (q (w 0x20f2015c065013e 0xc8c4f34045899e 0x27e191896a80cb 0xaa0e4c7c30e75) (w 0x205c35241ff89ae 0x13b429e84a50dce 0x237c335846d08d6 0x313451a86df013e)) (q (w 0x22045df815702fa 0x220426f8b1b1702 0xa5e0bf8156847b 0x19ac34e86e71889) (w 0xcf440b87b90bf6 0x35c070811b022e 0xa1c48089ab062a 0x3f4501437f977e))) (q (q (w 0xe6e23c815701f2 0xdf4501841908c1 0x1bf21d3c39b08f2 0x1c0412882530cd2) (w 0x2dcc01a803b0cc6 0x11e4015815706de 0x7fc4bf8a0905f2 0x28bc3804035985a)) (q (w 0x79c1a4830d1116 0x14d42b985210a3e 0x13bc2d2827b0512 0x10e42c2858b0bca) (w 0x238401a8461080a 0x2c4c35e86c70dce 0x19942f0842b06fe 0x31340c08c2d091e))))) (q (q (q (q (w 0x1bdc1e8815702fa 0xa5c505802b140a 0xbe426f847903fe 0x244bf8a091102) (w 0x16d459940358036 0x24459485e91866 0xd04380830f04aa 0xd433582e5067a)) (q (w 0x19942f0839b074e 0x55c0c08c2d091e 0x281437b823d07a2 0x7fc14b8a0b0056) (w 0xd623c85bf05f2 0x96c479899904bd 0xd409c84410e02 0x1784215837f1626))) (q (q (w 0x3134616848f0cca 0xa5c505817d0302 0x55c2df888109be 0x281417c84790056) (w 0xd64bf8a090dee 0x30b41fd848f0cc9 0xd6015803507fa 0x8f609a81390cf9)) (q (w 0x127c25888df0ef1 0x2bfc4b28a3484bf 0x2174431877d17da 0x268c20284170bc2) (w 0x55c26b817d11fa 0xa5e2df80350056 0x178425584171345 0xac14b883110ca)))) (q (q (q (w 0x59457f4297806a 0x95412f89a3080a 0x214c5e5885717c2 0xa5c410884f10b6) (w 0x59601a802b0b7e 0x55c0c0850b0a25 0x19c44af866f1106 0x6040be8601146a)) (q (w 0xc3212fc56302ae 0x59214bcb711506 0xc6c065425f84be 0x14e434185fd04fe) (w 0x14542e3856b0a76 0x19b433889cd12be 0x223c236826908d6 0x1e043b1874107aa))) (q (q (w 0x55c0be817f0302 0x21842b1802b07ce 0x219c42c882f0f9a 0x97a065c97f0ffa) (w 0x32c0b2425f8b7e 0x1562065c25f0b7e 0x268c20f841707a2 0x32c25788fd120e)) (q (w 0x12d2065c0350056 0x1740bb41658646 0x25fc06586d884bf 0xed458a825e85f3) (w 0x25fc26b849b078e 0x55c09e80cb0056 0x55c0bf82f9006a 0x32e2df8478806b)))))) (q (q (q (q (q (w 0x97e4bf85bf0db1 0x12a437384830db9 0x19ac06b846d09da 0x240436f809f1886) (w 0x2e045df8c4d146a 0x282444082871636 0x55c0be8b1312fe 0x25d217cca0b0196)) (q (w 0x129c254846d01c2 0x1df435d80a9022e 0x214435b84cb02c6 0x55c0be87c5104e) (w 0xc5c19e866d123e 0x60401583e718aa 0xcf4337888302ae 0x58e12f84d3062e))) (q (q (w 0x274439f882b1225 0x94c4b580430cce 0xdf4297803b0a6a 0x11840c881e706de) (w 0x4340b98171131e 0xfd42f084170932 0x197c272816307f6 0x23f418b833d0cd6)) (q (w 0x2f640ff82f9006a 0x55c0c0897f04be 0x2820b1c02b09b2 0xb341308223020a) (w 0x29cc62a84fb0daa 0xf1449185cb0d2e 0x194c37388830c12 0x2f0c4b5846b08da)))) (q (q (q (w 0x2a3c335866f0ce2 0x203c1918a350b42 0x201c3ff872d0ede 0xac1f381630fd2) (w 0xbe424080350a3a 0x25fc12f8bd90892 0x2860ab818102fa 0x105c2c485e10205)) (q (w 0x19ac24c86e7080a 0xa1c4d5833d021a 0x1e044088867062a 0x60405087fd0e82) (w 0x23f4015815702fa 0x97c5ec81ff05f2 0x45c2fd40a192fe 0x35c07089730d06))) (q (q (w 0x1de4235846d078a 0x258c3d9896b14aa 0x1ef4273815702fa 0x1fd41438317103a) (w 0x2f84404885712fe 0x28612f80a110b6 0x1b9c086898b0db9 0xcf43a1866b12e6)) (q (w 0xa1c0ab831702fa 0x1d3c3b0897f0e9a 0xbe412f80a10ec6 0xe450e40a183fe) (w 0x283420d85e107ee 0x276c0ff85bf0932 0xac0ab80cb027a 0x137453940398142))))) (q (q (q (q (w 0x1b9c1fa8699121a 0x19ac332881706b2 0x13b42a084a5078a 0x28d4235846d0a6a) (w 0x313436f809f11be 0xd4015815702fa 0x2c6c4408b81177e 0x1f8a04fc0391416)) (q (w 0x224411f8729091e 0x1ac4f083410cd6 0x2c2449381e70412 0xac2f084e508ba) (w 0xd40ab813d13b6 0xa844f440cb882e 0x60406581af035a 0x55c09e897f02fa))) (q (q (w 0x55c09e84990842 0x79c10481548197 0x1b9c36e827b061a 0x28641918a350cd6) (w 0x55c0be818103b2 0x32c0808045006a 0x4f40ff8499080a 0x2840ab8039013e)) (q (w 0x243201cc15702fe 0x19941fa80458a96 0xe401584e5091e 0x6046168479006a) (w 0x16bc2f0409f82ae 0x241c47e802b1366 0x26c01c8035095e 0x126204dc5bf013e)))) (q (q (q (w 0x12bc0ab817108ba 0x2ca419840a18072 0x28c42a58bb10b72 0x32e01a80391366) (w 0x2334338895f12c1 0xac1f3810d0d6e 0x55c0be80cb0302 0xe2080c039095e)) (q (w 0xf5c39e4103982a 0xd04338895f0ad6 0x1ac08181a313c2 0x1184080842102ee) (w 0x28dc1c785350aa6 0x32c5ce84d30806 0x5f401583d107ce 0x55c27283cf0302))) (q (q (w 0x12bc48388fd0142 0x27c04d8039006a 0x28dc29482968057 0x126c24c84170842) (w 0x55c4bf802b027a 0xe404f84af006a 0x26cc5f9402b8136 0x27c25780350d82)) (q (w 0x25431840a18072 0x29ec24c80a10012 0x55c0c08bd9027a 0xe404f84af006a) (w 0x2254015c09b0056 0xe601589d4806b 0x2563c987150f31 0x1c4a04dc02b152d)))))))) (q (q (q (q (q (q (q (w 0x37443b409f8056 0x1902050c02b067a 0xb32065c02b0372 0x2dfc3cd4101836e) (w 0x41649c8a5c8207 0x2f2a08bc0770031 0x152c1cc415584aa 0x58e60f82f482af)) (q (w 0x5920d1c02b10f1 0x214065416587e2 0x7fe0dc872a83b3 0xc1c14a81fd0df5) (w 0xac30e42238612 0xa5e1398c3284bf 0x66217cc12916bd 0xc3c59f4331840e))) (q (q (w 0x1fe21bfc33d04aa 0xac476438f8372 0xac4828bb68737 0xf36015893a874f) (w 0xe8a1bfc37f0681 0x2e3c3cc43a38056 0xe943478486879f 0xac0b443d18056)) (q (w 0x5b6015816c82d3 0x5aa1eac02b08a1 0xac0b3416b8056 0xf5e015848a82cf) (w 0x121a1fec02b0911 0xac22a44038056 0x114601584568833 0x1232229c02b08a5)))) (q (q (q (w 0xac1f044558056 0xf8e01583e287c3 0xf921efc02b07bd 0xac46a43e58056) (w 0x11b6015895a88af 0x22da23cc02b1455 0xac47344838056 0x12260158898890f)) (q (w 0x17b2245c02b0df1 0xac52f448d8056 0x129e01588b28923 0x29a2254c02b1499) (w 0xac52944b58056 0x1c601580708997 0x2da1e0c02b0781 0xac31240b78056))) (q (q (w 0xcd60158334899f 0x2a72269c02b0e0d 0xac0b744e38056 0x13b601587d682df) (w 0x190a289c02b16d1 0xac53145158056 0x14e60158c188a4f 0x30f229dc02b1855)) (q (w 0xac0fc453d8056 0x1506015891883f3 0x1ca178c02b05e1 0xac52b40738056) (w 0x154e01588e48a87 0x26ba2acc02b0c9d 0xac583457d8056 0x162601589828b0b))))) (q (q (q (q (w 0xb022dcc02b12d9 0xac2a242c18056 0x171e01587a08a8b 0x94a015c02b0f09) (w 0xa6416a819b0062 0x17c644384a68bdb 0x1dc2fdc24f016d 0x22f43ce460180d6)) (q (w 0x185e48b84188c13 0x7a661181e90f11 0x18761aa84f10bc1 0x2da04bc09707c9) (w 0x19060d9862584a2 0x190e1278033038d 0x117e126845f049d 0x13261d284c91071))) (q (q (w 0x5b2323c6151065 0xc8c3bf464f80ea 0x9a439f465b90ce 0x10bc05889748cbf) (w 0xef61de83e08cc3 0x35408380a702d1 0x198e455848c814f 0x4e4554466582ce)) (q (w 0x177401a87048ccf 0x1a3e01a866a8cdb 0x263234bc00f179d 0x8244e5469d83ce) (w 0x1ad612a81a28d4b 0x4235bc91113ed 0x1aee1038b611396 0x2c2235ec5a113ed)))) (q (q (q (w 0xe8a2a7c52f0a9e 0xfd435646d5881a 0x1daa356c36106ce 0x103422a46d98502) (w 0x1b3e36785488dbf 0x71c016855f073d 0x1b9e12080b68abf 0x1bde34988ab02d5)) (q (w 0x46008800b17a9 0x190c12646f996b6 0x1bf612980b68c87 0x1b3a37fc6d10a91) (w 0x312a367c1f503da 0x2b5a380c21300c6 0x227a383c59d0d36 0x12fc21f470b895e))) (q (q (w 0x1c4e45680b68e1f 0x1ca625783b911dd 0xe8408686f707c1 0x6224ac49515ce) (w 0x84237bc013002e 0xe841f242118e02 0x136c1f383e08e03 0x188424f88d90ed7)) (q (w 0x97e1d2816b04be 0xff2101c1390405 0x103422843fd881a 0xdb448e8a4e8c43) (w 0x152c45d8b8a8f0b 0x14b41e3890c8f2f 0x1ece1378b408f43 0xf223e3c20906fd)))))) (q (q (q (q (q (w 0x78428c43c980c2 0x11a406f84528a33 0x1f8e18781a28faf 0x2523f3c91708a1) (w 0x124420686e90cb2 0xf8204ac7910f3a 0x2c0424844c98992 0x59c1ee84508cb3)) (q (w 0x2364254416788aa 0xb943e380b687bb 0x208650084a8902f 0xf32417c07b088d) (w 0x2140b5485b84aa 0x21e636584a890ef 0x1cca440c30f0071 0x154c3ec48858a8a))) (q (q (w 0x223606182a0910f 0xa9c448c0ab0bed 0x197419e82c9059a 0x123413382630cea) (w 0xa9c2fb4895879a 0x1ed441a88948bef 0x225606387ef05d2 0xc941cd82a70bfd)) (q (w 0xcf41a0821f04ce 0x20d40a580350cd6 0x17fe2e882e90f6a 0x4f43c8882f02d5) (w 0x20be08688130f6a 0xe9456a858308a9 0x79c41788330b07 0x9ec1838305021a)))) (q (q (q (w 0x24e430182c9059a 0x124425388dd0d96 0x20e42fa839b0952 0xc3c10f831b04ce) (w 0x19ac19e83410f8e 0x1dcc40a87b5106a 0x1fbc44388950bfe 0x7a22ffc035018e)) (q (w 0xb340c1882f82f6 0x9a432e87730e66 0x19ac1e6848d146a 0x1fbc2ff883f006a) (w 0x22563358a748bff 0x6cc443808d04a1 0xacc27645ff8bfe 0x1fbc2ff879103d2))) (q (q (w 0x6243aa8255018e 0x22542478733079a 0x129c24686030cba 0x17fe2cf8bf68567) (w 0x179a159c0350565 0x2d3a3aac3291492 0x122a443c577186a 0x8240fe8b4f0a12)) (q (w 0x122e159883b018e 0x2e2c1fc827702ad 0x954284888884ef 0x9dc444c5790aea) (w 0x110c2cf8837102a 0x20ec2a585e70bd6 0x31c3db83290566 0x110e42d857a84ef))))) (q (q (q (q (w 0xa5411184250e0d 0x2082212c29d034e 0x288c4194821874a 0x310459f81e71042) (w 0x14d42a58839084a 0x20dc40a85e90bce 0xdb44ae8b8c884b 0x20dc2aa85df112b)) (q (w 0x20542d88c410b5e 0x10942d88c410ad2 0x31c2e28837102a 0x109644082b31076) (w 0x20dc40a85e11111 0x9541fc857a8ad3 0x1a3c17283410e66 0x15541fcc36d0a2e))) (q (q (w 0x20542cf85af0ad2 0x1714159883b106e 0xfe2444c4250fb2 0x17a41e98837102a) (w 0xb221fcc7d90bce 0x123432e88998372 0x10dc383827b1143 0x152c2f4881507f2)) (q (w 0x171444087d90bce 0x22243f782b31076 0xc121fcc4250f6e 0x9dc60584378e4e) (w 0xfe40d382950652 0x9de21280c70b8a 0x15a21fcc437060d 0x155c3ee859f0b5e)))) (q (q (q (w 0xacc41d8277065a 0x28d213bc0c70b8a 0x10de41f84258d1e 0x10da2b4c2091609) (w 0x60c442443784ee 0x120a21bc4370ee6 0x2ad4265846d1196 0xa2a2d7caab0682)) (q (w 0x172c02580210b56 0x5a40b682cb059a 0x19bc30d86531106 0x20d461185af0cd6) (w 0xba43f788130f6a 0x9dc41f85c50afe 0x1dca2d7c509018e 0x1ccc3358a3502f6))) (q (q (w 0x16bc3c88545006a 0x5ee21b8277107e 0x2dc3d98569167d 0x20ec13b881502f6) (w 0x5ee44080c70566 0x1e442a183a9088d 0x148c04580910e66 0x175436588d70bea)) (q (w 0xe4254829d0642 0x122c41c859f0b56 0x81c1048bad03ce 0x20543da8835167e) (w 0x20fc2e287ef1026 0x72c44080c704ee 0x20bc3b9417b82f6 0x10dc51a82cd0e66))))))) (q (q (q (q (q (q (w 0x19ac3f781b90a8a 0x20fc246865d006a 0x5ec3ec829d84ee 0xa3c443417b90b6) (w 0x93c051857a851f 0x9dc0bd828f0412 0xacc41d885b102a 0x28e063829d0fb2)) (q (w 0x1a5c51781350125 0x165c31f4437849e 0x28c21b8aa31182 0x824126824f0066) (w 0x171413b817b051e 0x216c159883b102a 0x28e063829d0fb2 0x1fc43fb840d0e05))) (q (q (w 0x1f420bdc7fb018f 0x9540f381f1145e 0x181418a84e305ee 0x1fdc3f687e9091a) (w 0xf740744277821a 0x19ac37a8a4281d3 0xfb41f48682851f 0x2a8c01b8af2853b)) (q (w 0x81c38c42b3915a 0x94c4e581c685ef 0x122e08d869d086f 0x15a63f887e9062a) (w 0x2b5c20c859f0d6d 0x28c3a687ed17ea 0x2f415980a306ea 0x5dc0698af301f2)))) (q (q (q (w 0x1fb42b48adb02fe 0x2cdc1ef4569801e 0x14a404d83dd04aa 0x1cac3f4871906ea) (w 0xe840c087fd0566 0x5dc25780a3144a 0x18c444b8b0d093a 0x1fb40078569026e)) (q (w 0x2c5403189d2826f 0x4ec0bb817f0e32 0x15a424587f08ad3 0x1fa418a81370f4e) (w 0x122c17b892e8917 0x1a9a09bc1370f4e 0x166420c8307147e 0x1c43e8a2517ea))) (q (q (w 0x2d9a245c0a30012 0x184c46c8109012e 0x2fd420c86a70d46 0x1fc41d280a30e9a) (w 0xacc3fb83750916 0x28c06980070fda 0x1fa204bcb8504aa 0x1cac12a809709c6)) (q (w 0x5fc0c080fd170a 0x5c404bc13702ee 0x9a40d141718eda 0x2ef2159c7e9062a) (w 0xacc3fc854b1462 0xace3b684af138e 0x1ff404d814f1319 0x51c18a82770566))))) (q (q (q (q (w 0x4dc00480070fd2 0x1cac3b68097021a 0x9940ea41478302 0x2d3c06485090082) (w 0x59435887f90c32 0x1ff4252832314ba 0x1fdc3d287eb0fe6 0x29745b185228083)) (q (w 0x3261d288e30d8e 0x17a42cf871d0b95 0x1fac24f84a10946 0x1fea0a7c2a50f4a) (w 0x148c26f85351522 0x10443c81d58a4a 0x7f417f83a5157a 0x26b412787f703ce))) (q (q (w 0x13542af4041821a 0x17a4334857111de 0x9e452483290eaa 0x93e3f687f5157a) (w 0x135c47784d5073d 0x93c13789c70a32 0x93e12287ed0fea 0xc8c52e87bf0d61)) (q (w 0x1fdc12787fd094a 0x21cc1a1424f84aa 0xc141ba830f0a0e 0x13742728bc10146) (w 0x954122824f15ba 0x70c016803b0082 0x43400d80070366 0x1063f8874d0e56)))) (q (q (q (w 0xc7c366814f164d 0x19ac1d2834303aa 0xd0a0a7c0c90dea 0x2cec08241d58646) (w 0xdbc5b385350d16 0x1fe401e83f10ad6 0x53c48a827303be 0x19ac36d81d50ffa)) (q (w 0xbfc12a87f70192 0x94c12888ad03ce 0x51c09e87f10082 0x5c40c0817f0e56) (w 0x1fd409b8097021a 0x25e0b980418eda 0x3261ba8617094d 0x1c22082c57f0b89))) (q (q (w 0x2b543f841378d1e 0x79c5b784df028f 0x19ac40b837f0fee 0x1fb425480350d96) (w 0x4dc3f48449130a 0x1db4020808d0e56 0x25bc0b28b34829f 0x135c25784ad0ffa)) (q (w 0x227a0b2c7f7093e 0x59444984db078e 0x30c18681fd048e 0x23c3d38a25083a) (w 0x25c09b87e90122 0x1db4020808d0e56 0xfc04e4165829e 0x24e422a8119029a)))))) (q (q (q (q (q (w 0x1a2c25084a30c16 0xe941f083d10d26 0x136c24f8714807f 0x1fc4206803f07ce) (w 0x1fac3f987f702ca 0x1d34052806b0f4a 0x1cac0a780a302fe 0x2443d3876d011a)) (q (w 0xfe2bf8041011e 0x2762408bc115b9 0x12bc19b8bc10a9d 0x30c04e87f10932) (w 0x8245648aa30526 0x1db409b87e9007e 0x23c04887a7012e 0x108c512403f8082))) (q (q (w 0x173c4d28ad8829b 0x1a3436488830a46 0x1fc41d283e50d16 0x91c1ba87f7029a) (w 0x26fc5fa81e70412 0x1c6a0b2c0a300d6 0x1c54536837107d6 0xe94546851302f6)) (q (w 0x1fac3f98481081a 0x245c46d87fb0f4a 0x5c63fb84a70d5e 0xf2c1f08247166d) (w 0x30c44f83a1061a 0x1fc45128ad31126 0x234395806b02e2 0x24404787a7014a)))) (q (q (q (w 0x129c46d84630146 0x2744c887f082e3 0x13540b88aa30186 0x53c0b287fb007e) (w 0x25c0bf81370fd2 0x10404780910f4e 0x1db201fc17d0eda 0x27c52e4041826e)) (q (w 0x87c1558976812f 0x29c08381d1003a 0x2760b681090682 0x149a053c3170cd9) (w 0xfec4f7414f8b42 0x5c62a5893082cb 0x161c2cf89a9167d 0x21741cd84df0dd6))) (q (q (w 0x218c35f80610a66 0xc144f5867d04f6 0x7144148a9f15c2 0x103426f84d280c3) (w 0x4fc41d8863108e 0x19f42e185c10b3e 0x7f4103885d16f2 0x20a454f80610412)) (q (w 0xcb44814061838a 0x1860e080610652 0x137c062840509a5 0x2a8c103885d0cfa) (w 0x113c269417b861a 0x217426f83350996 0x5ec08682ff17a6 0x218c5f68a1f0f36))))) (q (q (q (q (w 0x170c2e0869b1076 0x2f9c48182b9057e 0x7140e081b310a6 0x17c4423417b80c2) (w 0x20a44e48c0700d6 0xcac3be8229045a 0x5ec0e2823d0f36 0x74416b830c83a3)) (q (w 0x2a7a0bdc17b0452 0x7460bd81c51052 0x4c609681310cf9 0x5ec0fe82d70609) (w 0x17e02f830483bf 0x170441d86d510c5 0x4fc42384a50b86 0x77c5f3805f0cfa))) (q (q (w 0x18443281c110a6 0x4c43be810d02f6 0x2a7a02fc1c503a2 0x93402c82550fc6) (w 0x1c02f882904a6 0x8b44814061840e 0x4c615c824d16b2 0x19a0bdcb4905b9)) (q (w 0xe6c54480678dd6 0x9ec495824d05f6 0x3004033839a83a3 0xe84286879a80cf) (w 0x14cc0358091021a 0x19c45682091592 0x74412a87e30d7e 0x19a0e8c27b034a)))) (q (q (q (w 0x934116822f0a5e 0x20ec0e8890303fa 0x17c2e086bf0b86 0xa6433e829104f6) (w 0xefc2d6406180c2 0xb74098817a80cf 0x240a098c05f00c2 0x2a220e8c2df05c2)) (q (w 0x11a42c481df93be 0x7f444081d10ebe 0x170c41d81310412 0x17c2e0806105ba) (w 0x18604e833c80bf 0x12c30886030cd6 0x11b425380350996 0x21443e288270f36))) (q (q (w 0x19f411e8c2e813b 0x4c602f80f701f6 0xc3408684cb0f35 0x4c602f80d30262) (w 0x95404784570f35 0x94c12685ed00d6 0x20a4187813105aa 0xc12098c05f01a6)) (q (w 0x4c602f813105b2 0xc3c16d86b504a1 0x1ac23641d180be 0x29e43cd80d303a2) (w 0x4c402f8829040e 0x1d7c234809c83a3 0x20ec05c867d01ea 0x34c2e182d9060e))))))))) (q (q (q (q (q (q (q (q (w 0x17c414820714f2 0x1f5a02fc13103a2 0x276206861f1212 0x1fea07ac8790a49) (w 0x49440641318c12 0x83454241d1908e 0x16f424c42298cce 0x8f62c8858f060e)) (q (w 0x255a127c44d1299 0x12d213bc1a50aae 0xc440cf4279850e 0xbd418885f48567) (w 0x281c2418161088e 0x289216cc48d0c0a 0xb6e007813f0c46 0x78631481e111a1))) (q (q (w 0x2cf216fc50b0ad9 0x2141f242f5841a 0xcae04280b6863f 0xd0e134887b0d41) (w 0x1bea0f7c38d03dd 0x2ee4126836f84de 0x2bb424643718522 0xe7e5a5879a871b)) (q (w 0x2c621e3c3750c41 0x10a21e5c4bf065a 0x2ffc24843d18872 0x1c8220ec79d12a6) (w 0x198c266444d8646 0x115e1f883e2889f 0x1062245c0750e55 0x141459944ad81c6)))) (q (q (q (w 0x12fe17f8c06896b 0x2d5a282c1ab0d11 0x27d45c642818502 0x14142ae450d895e) (w 0x9d42bd451995d6 0xd8c20b8ae68a47 0x15a605d81768abf 0x2da2b5c4f51535)) (q (w 0x4e45c1456d9162 0x8161028b2c8b13 0x154221fc4b7087d 0xf4c62c44b786d2) (w 0x15460078c4887a7 0x7ba0a6c00f0299 0xdac2af41ef9796 0x163e57a8a468abf))) (q (q (w 0x2e2a2d5caf513e5 0x6a436c45af924a 0x17b61b486ac8b7b 0x156a008c1b10021) (w 0xd2c33041b18a32 0x156e09c86ba8a33 0x1b3a114c00f0451 0x247424a46098322)) (q (w 0x12de1ae84b6892b 0x2a921aec35d0bd9 0x23c2ad45ed8282 0x153e104854e8ab7) (w 0x2f9211ec23d0b39 0xcca2cec32d0652 0x105c286433384aa 0x182e11589568a1b))))) (q (q (q (q (w 0x15742e085c307a5 0x1846178894c87a7 0x128625184a10c95 0x2d12251c4c90c8d) (w 0x2532264c73900ea 0x185e3c8879b06ea 0x128a30cc2250f25 0xdd4380461f87ba)) (q (w 0x188e15b86fa8c43 0x15d22b0c5611219 0x15343d085791242 0x804321454d963a) (w 0x14e44e0816a8c53 0x2400780928a73 0x191e089876c8c63 0x112325cba51095))) (q (q (w 0x180c43b454d8a9a 0x2a4c1f04653894e 0x9a439146618a3e 0x3c406246638f36) (w 0x1dbc1918810818b 0x9cc1b740f1928a 0xf561ba83d486df 0x15ae296856b0a65)) (q (w 0x182334c57f0d7d 0xc540b140618096 0x11a406441638eca 0x1d143c881e90cdb) (w 0x1a265fa89a48d07 0x1db4395847b0fed 0xe941f0447b8ff2 0x44c60f876e8d17)))) (q (q (q (w 0x1d0a346cc17100a 0x21457187730c56 0x1d7c3e3856c8d27 0x1a84395456d8ea6) (w 0x132c25380ef0c06 0x1a7612d84e28d2f 0x16f2356c469051d 0x1fc22dec54b0f46)) (q (w 0x2142f846b1917e 0xd8c2dd870c8d6f 0x27dc3ab46bb86c2 0x23ec3cd46c79066) (w 0x101c1e58a328d9b 0x17ac11583050d66 0x1f4c2dd835f065a 0x60445146b38356))) (q (q (w 0x252367c871173a 0x2e740c486c70d26 0x220c25386030086 0x258402f40438736) (w 0xab4254895f0086 0x69436781a10406 0x14d42cf83cb035a 0xc24182827b15c2)) (q (w 0x155c20386bb0456 0x16ec1af832d0bd6 0x1f4c37084db07ce 0x10e2e186b30356) (w 0x25619681ab168d 0x68624682af016d 0x20ec43186d5108d 0x170c16b824d0342)))))) (q (q (q (q (q (w 0xc240868305093e 0x12bc04a822f0456 0x20ca021c32d0086 0x196204ac84516ca) (w 0x68620686d51442 0x170419689fb0085 0x6ae23487448087 0x46c101c3151319)) (q (w 0xd541a885328457 0xab63e3822f8412 0xabe2658a210905 0xcb61dd83c30a3d) (w 0x202a03fc4c500fd 0x137c3fb435f89be 0x101e27285328797 0x2a8a262c63b03f5))) (q (q (w 0x296402245579182 0xde44ba45bb8a96 0x10442048ad500a2 0x29741f2832d0706) (w 0xe94345871509be 0x1abc25486cb11b2 0x96c43f4383894e 0x188e48386228823)) (q (w 0x210442a8bdb1069 0x1d0231dc4ef09d2 0x217a112c735044a 0x1cea349c86715a2) (w 0x14b221ec735087a 0x1d7a02bc0570466 0x8ce3cd81d11452 0x28a2359c91708a5)))) (q (q (q (w 0x1aee3b1879f129e 0xa8e16e85c10545 0x7140fe826f0499 0x2a8c5778ac88d9f) (w 0x1c060d389f08db3 0x1c0e01a86f517ed 0x118c58747078b42 0x1c6e57d852e8e33)) (q (w 0x4040db824f0b71 0x93e246865d0a16 0x2ed42ad82071571 0x1c9e134873a8ab7) (w 0x117a32bc3e70cad 0x1bc08e460b8c16 0x1dfa037c16d02d2 0x61c32f4739830e))) (q (q (w 0x48655981208cbf 0x219c0be84250efd 0x1c6c601847c8ee7 0x23c33d447d8412) (w 0x9641e6471b8122 0xb940c0873e8f67 0x1ede3f2848d0cea 0x17bc556831b0071)) (q (w 0x36c0c3877f021e 0x28e443f816b01aa 0x104439f88ab010a 0x20ac42a87b70f3a) (w 0x1f943b0848d0f92 0x96c0c4873e821f 0x123443f810f0fca 0x132c0568454821f))))) (q (q (q (q (w 0x104625386af023e 0xaac00e82ed0515 0x41c08482cb0096 0x184c32e8131056a) (w 0x1fec077882b1156 0x1f245c4401d8f3a 0x41e188834110aa 0x203c5fd8bfd17c5)) (q (w 0x43c416850b020e 0x1b6c37a8107861e 0x218c2e880350cd6 0xbb416541098d7e) (w 0x123432e80dd0996 0x20b442b855a8263 0xc4456428b821e 0x34c26542ab806e))) (q (q (w 0x156e09c879d021a 0x2ecc39f864f0f39 0x1fea309c10f010e 0x34c13d82d5059e) (w 0x1f8c18142cf8366 0x11b40358253059e 0x184c12a828b0f3a 0x129c24686030cba)) (q (w 0x156c087820701a6 0x43c4408bb484a7 0x20b4129867b0172 0x43c06883cc8173) (w 0xc5c01c40b98172 0x94e23484ac81a3 0x1e5a145c5b31365 0xe642d742cf82ae)))) (q (q (q (w 0x12b641088488607 0x14160fe80430a09 0x158c5bc859f0e05 0xf3432f89470a0a) (w 0xc3c2b1810f0212 0x103c07381668213 0x103e355880e82cf 0x156e087882d0f8e)) (q (w 0x132c01c82ed0905 0x184e0bf87608b67 0x215c47784bd0cb5 0x123c39f465b905a) (w 0x20b442b83f70cbf 0x28821fbc863173a 0xcf4241880f061e 0x1d8406e84ed0a76))) (q (q (w 0x61c0c4879d0efe 0x22ac01a866b0302 0x2d4c424453b891a 0x1a2c4a3871b076a) (w 0xbc40be82511752 0x150c166879d0366 0x123432e885f021e 0xc3c1e684a711b6)) (q (w 0x2dbc256467b8072 0x2afc1bf853503ce 0x20f40be8773128e 0x19ec06e80e30f3a) (w 0x20b43b08039061e 0xd4335885f021e 0x4342db8848895b 0x1d43508ae307c2))))))) (q (q (q (q (q (q (w 0x6140bf877f0f3a 0xfdc2f083f5095a 0x236c26b853b0e7e 0x216c24684a71156) (w 0xfd6416885707ce 0x219c2ee8a9513ad 0x127c477865b07ef 0xa3a256c82d10ae)) (q (w 0x12b426d828f88c6 0xfd401a866b0e0a 0xd43828064895b 0x127c477877f10ce) (w 0x20b442b84db155e 0x12b443183f510be 0x13b4030816c87eb 0x6243ce876101ba))) (q (q (w 0x22ac134873f0302 0x12341e6866b0c1a 0x1f241fa8463006a 0x12b443188551056) (w 0x219c51a873880c3 0xd433580390212 0x2fc421443f58cbe 0x171423084af1686)) (q (w 0x257405c8393171a 0x95418789470af6 0x178416383cd0072 0x1841b183f510c6) (w 0x20f2256c857105a 0xcf42318475003a 0x5f4261876109b6 0x123416384ad030a)))) (q (q (q (w 0x218c2f080350cd6 0x20b4030836307ea 0x182c582401d90ae 0x1bcc28b83cd04aa) (w 0xfd443185e1003a 0xb1c087882d10ae 0x76030836306c2 0x1bd42ad81070071)) (q (w 0x1afc01a866b0db6 0xb3c4334061803a 0x19ac12a830f0ab6 0x215c01a83cd0072) (w 0x760308863003a 0x26ea030c57108bd 0xe2083c48d128e 0x11a401541098212))) (q (q (w 0x1d43ce861307eb 0xf9c25388db0c2a 0xfec477801d130a 0x100439f8857105a) (w 0xb7c308861487f7 0xe6c36d88db13da 0xfec4318035094e 0x741f3898506ea)) (q (w 0xd842aa85aa85bf 0x43458b879c87f7 0x2974522837507ca 0x16ec42f8985074a) (w 0x1abc46d801d0d7e 0x2124261877f093e 0x218a05cc0b9095e 0x130c08380b90212))))) (q (q (q (q (w 0x2e625382df09b6 0x2e401a82df051d 0x161405cc10910c6 0x136401a828f08c6) (w 0x1d43b9879c820f 0x2e42e1883d0c2a 0x743fd84a711b6 0x426200873f07ce)) (q (w 0x7600e85c30ff5 0x1c1433580b907ed 0x42426d849f006a 0x1ab43b0428f820e) (w 0xa3c191877f030a 0xd4084801d107a 0x1a4a00ec0b910ce 0x43c04d880f08fa))) (q (q (w 0x1b6c05c88670d7e 0x26e00e8863006a 0x127c0c380650efd 0x142c26783e709b6) (w 0x1afc087847d10be 0x1c1408380b910ce 0x26c134873f006a 0x219c207801d10c6)) (q (w 0x7601a866b0172 0x162a04dc4af0935 0x17bc31b82830816 0x15242d686d10da6) (w 0x8c11081d30aca 0x90c13e8387009e 0x226c2468645178a 0xefc24886e90952)))) (q (q (q (w 0x1bb205cc4df01ea 0x118c2dc41078632 0x43e3af850b0213 0x43c2f083fb13e9) (w 0x43e3ad875308e2 0x720e9c4630911 0xa3e2d082838b7e 0x43e087876303a6)) (q (w 0x1d0c25e885b0731 0x175c2ed85350646 0x1d8c3a9875b093e 0x2a41d4812685bf) (w 0x1a842a183e10d16 0x52c0be874500ea 0x123445587510e8e 0x1d0a18cc4a911b2))) (q (q (w 0x1c7c0388319146a 0xb7c26d83e70802 0x12a433a870511b2 0xba4087848d006a) (w 0x1c63b1875d051e 0xc3c26d8573167d 0x1c1429385d9093e 0x2f8c2d080350a6a)) (q (w 0x8242df84e5003a 0xb7e3b1810f0ea6 0xf840f383a1080d 0x100438f80770196) (w 0x236408784db07ce 0x5943d043198952 0x79c45782550af2 0x127c2eb85350a5e)))))) (q (q (q (q (q (w 0xd432287050632 0x1d4c3ad84e5091a 0x1d2c2e1874d0ec6 0x1c43b1828f05be) (w 0x1d3c068876280e3 0xf745b3407180e2 0xe4c42d834e82cb 0x43c5c688ef06f6)) (q (w 0xa3e03887530eb6 0x1d2a16fc4050e29 0x1d3c38f82f70a8a 0x46c0c080f302ea) (w 0x27c52283d70e8a 0xe9414782df08c2 0x23bc24f83b90eba 0x1d0c2df84af0eae))) (q (q (w 0x1d6c0878b8d0986 0x27e2e180710ea6 0x14d43a1832f0e9d 0x97c3308113024a) (w 0x1143ae84df074a 0x16fc35f801d0eae 0x1d1403a83e706ce 0x12ec26d84010e3e)) (q (w 0x3ce0878071013e 0x1d407984170929 0xd8c3a9875b0e8a 0x136c200871f07ce) (w 0x43c038809f0976 0x28c414b86f881e7 0x28cc0b987491762 0x157c62d87851322)))) (q (q (q (w 0x1afc3a9875b082e 0x12ec1b383630b7e 0x5ce0798071013e 0x13418a831b0435) (w 0x151401c80f504ca 0xf9c3ac83cd1236 0x1d0c26d84010e3e 0x7426f80f302fa)) (q (w 0x1afc022875d074a 0x27c25d83670b7e 0x5cc3ab810f00e2 0x136247871e808b) (w 0x1c6022875f0302 0x1d0c3b180ff17ed 0xc3c18a83170dea 0xcfa04fc115006a))) (q (q (w 0x2de4354830f10de 0x2dc1c2850508de 0x1d7426f89330a02 0x15f428587590e8e) (w 0x123433a84a91136 0x1d8c2d185a50b3e 0xe6c4418bf70b42 0x1143af8449172a)) (q (w 0x19d42b685bf003a 0x1d8a079c045091a 0x2fdc3ab80391192 0x19ac37a81250d56) (w 0x3cc3a78035013e 0x11242df8b95003a 0x1c43a280450ebe 0xe5c509847e808b))))) (q (q (q (q (w 0x267432c40718a96 0x1fe204fc28704f2 0x1d5a079c75f01c6 0x1064228840d08d2) (w 0x2fc2c88ae881ff 0x11606e8044817f 0xbc023410f83d2 0xbe230810b0722)) (q (w 0x11e1b085550b5d 0x51a08ac4af0931 0x23f20a3c7f70796 0x19c2904173895e) (w 0x11460d40678a4a 0x5d62c6801c808b 0x2b9210dca7f0bc9 0xea4292425f80ea))) (q (q (w 0x174c26941f583ea 0x12a4365851f0e2a 0xe2c0b24279874a 0x2cbc31c83790c6e) (w 0x27b41d280f503ee 0x26fc00e41f78736 0xb7e33183cc851f 0xc663cf88c50f15)) (q (w 0x59a197c50b10b9 0x2143c7411f823e 0xd3e20f801c82cf 0x721b3c5c10039) (w 0x16c400e4295852a 0xe1e460801c870b 0x721c5c59b0039 0x165c00e43918b2a)))) (q (q (q (w 0xa862bf82a08727 0x721cbc57f0851 0x15fc21343b98836 0x101e211801c87ef) (w 0x72205c5990039 0xa6c00e440f8b26 0x106e2bf86c08537 0x7220fc57f0dc1)) (q (w 0x15fc51b44238f46 0x10a62bf8a8a884f 0x1102228c4b30039 0xa1400e44418afe) (w 0x117e56f801c850b 0x2cc2237c57f16ed 0x15fc5a344718afe 0x12562bf8a8888eb))) (q (q (w 0x17b2256c57f154d 0x15fc21f44b38afe 0x88e111801c887f 0x1c3a25ec57f1505) (w 0x284400e44cf8afe 0x8462bf821089b3 0x1c2a276c57f10f9 0x15fc39445058afe)) (q (w 0x149e2bf8ae88a4b 0x8a20a6c14d0039 0x15fc0d842298afe 0x14ee2bf8a868363) (w 0x7220ec57f0839 0x15fc1e8423d847a 0x15262bf8b1087a3 0x722adc5bd0039)))))))) (q (q (q (q (q (q (w 0x15fc31d407f80fe 0x155e2ab801c8acb 0x77a2b6c57f1119 0x86c00e41df8afe) (w 0x86e43486e6803b 0xe6a2b8c8b91019 0x216c128457f91ba 0x19a2c2c09104a3)) (q (w 0xc8c26f826904ca 0x19e10f87750e6a 0x1b2c25386af0b06 0xe5a0c9c1930952) (w 0x11c4fa84610876 0x1c9c4a58c0f10ba 0x7f417f8193109e 0xdfc1e6803903ce))) (q (q (w 0xa0c01a866b021a 0xb8c164827f04f6 0x34004817f0302 0xec0d980fd05f2) (w 0xe6c46e85850386 0x4f414185c3007e 0x1c2728add16be 0x259a01dcb5f027a)) (q (w 0xcc41844193834a 0x129404b41c388be 0xbe64408304812f 0x10ee01d85c3086d) (w 0x2fc2f4849f0705 0x23a421d806b0506 0xbe417e80390646 0xd140c689290b12)))) (q (q (q (w 0x4f456e86810ca2 0x4d409c85c3033a 0x137c07a42f98076 0xbe41a2c1e70506) (w 0x2b743408929074a 0x4d409c819d027a 0xd1429d42f98076 0x10ee16382f9074a)) (q (w 0x10ec3dd8b6f0a75 0xa0c16382f90076 0x8bc29d85568877 0xec21d86810412) (w 0x2b8221dc2c705f2 0x218222fc43b1102 0x118c0f784790056 0xdf453883da83df))) (q (q (w 0x1c9c42e81ef08c2 0xec01a866b0682 0x5dc123808d002e 0x82421d82f901f2) (w 0x220418341ef88be 0x7bc22fc0c307b7 0x7be14182f90876 0x19a252c5a10b95)) (q (w 0x1694192814b1792 0x1bd43d8848908f2 0x87c25486cb006a 0xb8a033c1cd031e) (w 0xe5437d81e502fe 0x118c230837d06ca 0x9ec14982c900ce 0xc1c60981e70492))))) (q (q (q (q (w 0xf34187837f04aa 0xb1c1748a250072 0xa0c01d808d002e 0x237401a866b02ee) (w 0xbe421d80f90736 0x10ec22f81ef0a3a 0xbe422f406785f2 0x29c40848460811b)) (q (w 0x19c04685090076 0x1e9a01dc43b01f2 0x170c01f40678b86 0x23c17b403b8076) (w 0xbe401d88c3125e 0x23c10584368077 0x15fc166408d800e 0x7be143848281f3))) (q (q (w 0x17ac2f485551775 0x137c4aa420b835e 0x20843fb42498952 0x7be0f787f885c7) (w 0x11e204ec09d1451 0xac3fe42f788c6 0xbde26a846305ee 0x171a17cc9090735)) (q (w 0x7a21b2c78903d2 0x223c39543958506 0x1fe401a866b030e 0x157c45487f0886f) (w 0xf841f1810d06e6 0x35430188db0d42 0x11b425381e901b6 0x2e341f3848b0856)))) (q (q (q (w 0x1e943f984c309b6 0x5f43c487ed0fea 0x10ee3a681870e56 0xdcc35588a9024d) (w 0x10ac1f083e300a6 0x1a8426d8b8d07ce 0x354335860311b6 0x11b401a84a701b6)) (q (w 0x1fac3d287f30916 0x1cac3c487ed0fea 0x2dec3f441278e9a 0x1d4289844f06e7) (w 0x10ae25388db0f12 0x1a7c3f48ac90761 0x7da1d8c7f10742 0xf2c196851f0a7e))) (q (q (w 0x48c2048ac90fee 0x10441eb84030fd2 0x1abc3f587f30d3e 0x1f4425486cb094e) (w 0x113c1b987f683ef 0x10ac0fb848b074a 0x151435787d10762 0x1cac3348789094e)) (q (w 0x12c40ac815b0fe2 0x1ff4093849f0982 0x5f40a581850876 0x49e21b818705ee) (w 0x6140acc1e90a85 0x1e240c3872b0892 0xa0c0ac415b82fa 0x61c0c2872b024e)))))) (q (q (q (q (q (w 0x12a20acc17d0f12 0x216c13b41f79136 0xdce07784ca85ef 0x1dec405811b1355) (w 0x7f4321411b908a 0xde444543b1834a 0x10ae55a83cc8813 0x2b5447084090669)) (q (w 0xe6a204c4df0372 0xe9434044378dd6 0x3a4427443b8dbe 0x13d41b484f1121a) (w 0x28d43bc44499086 0x38c064445f830a 0x12c4191877889ab 0x144e24f86ed09cb))) (q (q (w 0x68436e82ed1011 0x144c421840d0daa 0x1bb41cd830f0dd6 0x6b40d487cf08e2) (w 0x1d6a0d0c49f035e 0x131c2448469030a 0x1f3c272836b06d2 0xdae0d781a9035a)) (q (w 0x5f45a280ef055d 0x29c19188090ef2 0x1fd40d781a9035a 0x1f3c1b585d5061e) (w 0x6bc0d481ad093e 0x214a053c1a106ce 0x19d42be833b02aa 0x93c5164155891a)))) (q (q (q (w 0x2f2a127c81d0f7a 0x119c12788530d6a 0x29c2ee85db02aa 0xe6c24889ed123e) (w 0x6a40d6849f0f9e 0x6841b387f5035e 0x214c42d8bca814f 0x11c41cd888317ee)) (q (w 0x6a405388370506 0x1c0a053c1af035a 0x6a40d7815588e2 0x117c3ad41a1835a) (w 0x123433a857d08d2 0xb1c0d082830146 0x6bc0d681a90f9e 0x1fd40aa83668343))) (q (q (w 0x6bc0d681a90342 0x224c462880882ab 0x18541ef84c90742 0x6a40d7844906ea) (w 0x13cc2ba83e7035a 0x19d45e5825509ea 0x1f3c25488d9091a 0x29c0d781ad0352)) (q (w 0x13d427985750802 0x2da0d0c15510a6 0x1324404824f8076 0x79c1f0809f115e) (w 0x15ac297890d0742 0xa0c27a836909e2 0x6a40d685c30fea 0x23642468645035e))))) (w 0x9f8952 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(14,9335115480016474161266),(21,16980344920),(23,4381532852081048213366829793575056),(26,413),(28,60),(29,118210050777247),(31,100067303481398),(32,100066027593782),(33,139100771770541),(34,83566574952471),(35,1139543210634789052),(38,83572548313112),(42,247610677356250354299502420008),(43,76171182131347187381174413),(47,1080966727188471920),(48,8892398124745010569386),(50,14020088508102268911645),(51,968354193495605302),(52,1135037413930541228),(55,963203791195364248658964037649),(56,9335137998014410047640),(57,25840603807761),(60,122406174417886809864421391),(63,1139527816330846322),(67,842269899086766219),(70,1058445979735548043),(74,108207494913638181435744346),(75,563008783400542234),(76,175927296401423),(77,139102919409818),(78,4243161012350123982873),(79,581901037584837412247550165040),(80,270246216292581401),(81,14362787926),(83,16913309917),(91,1425454),(92,168799163856272482235711170389340238168098),(93,103366643605651),(95,134702389682331),(98,64987511238522682488291475),(99,856725237389530740534217719834),(100,5906292758),(101,30239724224526),(102,14362820694),(104,1024059),(116,58829979705424),(120,138550948626493),(121,8855256894083166822423),(122,58830449360938),(124,3691298838),(127,103371201042077302919839766),(128,170427993628694),(129,8855491084563197567006),(130,14362787955),(131,563013181514407965),(132,1777768),(135,6715326495137976279063),(138,139102919475354),(139,5387097863744825712655),(141,70730204065627244401082423),(142,117570471193471488694116358),(143,104584702257691367991140371),(144,53171148235782918548197830368667328518),(147,100066095161398),(152,274752016553861145),(155,483357),(161,837756402579759239),(163,109416420733235218423922730),(164,981886983952621703),(166,1053962719663906930),(167,68727195140188),(168,1135007722015465502),(169,1058466323049701515),(170,16913309809),(171,1139543212648112304),(172,12215099446),(173,100066094932022),(177,94906506713487256041439262),(178,58829979648070),(179,107212987293711),(180,157232243359766),(181,157232243359758),(182,157232243326990),(183,7785554008),(184,9335137998013403193519),(185,16980336835),(186,16443531378),(189,56826413428427738337034390),(198,80273610948643),(201,9298244509315087335593),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,14905419600110310195234),(208,16913309783),(209,491568),(213,711652309981650974),(216,72544293987523164351414387),(218,247607957051772773401360482314),(223,10846928735012546469894),(225,58639839069350577686233202),(227,100066833784966),(228,13577857559735456055400),(232,8855419042361449373723),(233,1777780),(234,175930249445405),(236,30239724224543),(238,202317723697200),(239,76473413581726355199197299),(240,1139543212648169641),(241,1360113478899417105),(244,963870386419859479),(247,8855256873742201479190),(250,1630361895557357579),(251,359),(252,68727060521007),(253,10994736881380184383498),(255,819734300173066256),(257,32438411829274),(258,1085496717980688557),(261,76473450412170705508991157),(263,76473450479738993033724076),(264,70730241085226080816947315),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(269,11142617126028152455182),(273,68915708536074926610923634),(274,916151799441246122774821748752),(276,71031291804385585078034547),(277,50031738830877),(279,129205704024239),(281,708174246064032567532456902743),(286,68312389427989571186147442),(292,63229167231018),(293,833262149740863630),(295,118210050646062),(296,11745411214),(297,1540278906014588953),(303,1504264403787440145),(309,2271877479334687806636249575604240),(315,139104395591853),(316,4612203991214985011282),(318,26391433527334),(320,72846193301954303540723881),(321,1761394),(322,9003029042994028437618),(325,5132053817309495511269981197672624),(326,11289668611578937106450),(327,842266599142613106),(330,102816485367922),(331,1085463728806281351),(333,102816619585650),(334,15053052125886106181698),(335,63228026224727),(336,819754100241612915),(337,56221839838157080735432850),(341,1058448728514551943),(342,175937632559279),(344,8375664084311025746090),(345,122105197404644304371384354),(346,1288077325875011610),(347,139102986346675),(352,188030850195478),(359,9335137998015148032176),(364,136123914096138964260731154650329780404230),(365,1053962721878720659),(367,131951999713310),(369,8633895941007986835498),(370,21475221521),(376,3288653839),(377,13873563895874835988553),(378,1058449279075737739),(379,16980517037),(380,343),(385,9335137998562622144688),(396,11807051216545395376158),(399,1504242962169978911),(402,2515266397298923014271456770277404),(405,11677196303),(406,1630361895557537869),(407,131957099675753),(408,7158178969948368552070),(409,96218407903247),(410,63229099819046),(412,21475172369),(417,508939745322287121),(418,118208976478282),(423,120410953375858),(428,14794739153262386675778),(430,16980517069),(431,1053944575104409658),(434,64684246675877801239207990),(435,1499250),(439,8892357563211104788655),(440,596756014607177867081553363110),(441,47832447049754),(446,13423403142),(447,1441258545937244330),(449,284758551491075350497058897934),(450,139104664068210),(451,7158178972145177116786),(453,124808731189362),(454,26391433527310),(455,1080963973643624487),(456,15235440754),(457,15235178610),(458,819742003801505815),(459,981901281160478835),(460,132506990485680),(461,420),(463,111230030553349177599197214),(465,50583642456090),(467,247723820579020822),(469,12175328519691929477130),(470,1085496717511073962),(472,842273197689004205),(473,119860459298954),(474,128656552321162),(475,128657491845258),(476,120410819158130),(478,1504253408201777166),(480,183624683593798),(483,1540294300586926102),(484,121510666264731),(485,1053942376081154102),(486,48),(487,1053962170175938590),(488,1103501769634365555),(489,8855504637149830373548),(490,188022394642514),(491,1558296054712582170),(492,7890714018136336801451453955981327),(493,12550815898),(494,335),(495,183623811153990),(496,183623811153934),(497,183623811121166),(498,183623408467982),(506,139102985576473),(507,963886882650996851),(508,8633923006042299809964),(509,139104395854029),(510,12765664863547799822362),(511,391843407506694170),(513,1558296054712647754),(515,120410684416114),(516,492788352587072323895131142114870198394898),(517,14161436786),(519,134704335839346),(520,50032745373715),(521,12470404365078758055954),(522,12470512453668838203410),(524,1540279456911376406),(525,1103499570611110003),(526,8633787859016587034654),(527,134704738500723),(529,139104060350578),(530,1024029),(531,1139540462862499955),(532,1058466323318284403),(533,1819509228529115170),(537,13873626950668336824372),(539,371),(541,7018293122932747845498288541982746),(542,916146359275057856943535570960),(543,1139543211574403187),(544,6899902034917157068915),(545,16175136976),(546,15906570445),(547,117570471175457090184601610),(550,702640715096104976),(551,50031738740750),(552,9335070435223637811314),(553,1540279456911474710),(554,1558295504352788506),(555,1504264402646474766),(566,2080555022),(567,1134986278787244048),(568,9297969755651815940211),(569,68916704763853643288092819),(570,1139540460714754163),(572,8389550168),(573,594281947732747471301391073311),(574,9298240006267967332527),(577,3691397142),(579,4612208486017445355549),(580,950360),(581,819734300642762767),(582,432),(583,925713),(584,416),(586,76473413581726354863652979),(592,122407429003680743806222365),(593,12323479003411914555406),(594,206716575572072),(595,428),(596,424),(598,76473413514172360452866163),(601,8080637777418975797363),(602,579424854020289055635369484460),(603,139104597401805),(606,851280397144834163),(607,66195846811884692344004763),(610,14905446625006609326090),(612,6641602578040927420431),(613,2080587798),(614,1288079525166702606),(615,139104395829363),(616,76170222553837499367522392),(617,63779392733266),(618,48384350543897),(620,842273747041992818),(624,8633913992795529773222),(625,3959816221),(630,70730241085215083955568755),(636,131955691249808),(642,76473192153257771737383027),(646,626470506071735904648344207554),(650,2951812344557387202574),(652,2028471242300489109506482273075206),(653,15638003880),(657,1085495067505189009),(658,76473450479740094894325875),(659,1103481976277581939),(661,8670992143371883397274),(668,10552519497145680912398),(669,6899902032168378056819),(670,563012083009732650),(672,30239791374350),(673,2080555025),(674,385041),(675,277331515939561726010775109666),(676,8080637785666051260531),(678,76473450479740095230066868),(679,76170997623352613364146330),(680,76473192009125538680750227),(681,925743),(683,581890458266250536891381235826),(684,7583793199),(685,76473450479726898942648434),(686,1080994218401956012),(688,76171182131347190468673708),(690,1666451723256750181),(692,6936818032266620067982),(694,950359589014364275),(696,1080966175620202557),(702,925784),(711,9298244509318241820880),(718,1139535512979595432),(723,13651153627726985224245),(726,307042983687456028022492430370),(729,32439284260886),(733,9335137998015014084826),(742,1396179110094872614),(752,1085492868750647490),(759,14351864145614343323654),(760,50029859676174),(761,14647012050793696149510),(762,14315123789751604543522),(763,2312442301262406305528384630046738),(764,14942159955973048975366),(765,96768432914478),(766,15089887040847405711394),(767,25234940017),(768,96768431890447),(769,3514655),(770,3547451),(771,33067857343278268256500813882572209388418291269666),(772,20605305834445075151186452002658992134),(775,819741997224288271),(778,183624280965134),(779,13208949738344955559966),(780,916141521358084541188770512926),(781,3383583),(782,132506386596049),(783,1053962173934075918),(784,183632065650702),(785,1139531664017686696),(786,96768164479022),(787,14499591230488700059682),(788,8670789466544439402664),(789,1288077325338140697),(790,14499591248083033849922),(791,3186987),(792,86871284777103),(794,3219763),(798,3318099),(799,129207784038539),(800,96766553079847),(801,819751900950118568),(802,3547439),(803,6715317454403549782043),(804,3186995),(805,1135035763588563019),(807,157232243326993),(808,80273610948709),(809,3154370586),(810,1026919682631098536),(811,132498466873425),(812,63779392602162),(814,3547447),(817,1080950781651591198),(818,17044175241230),(819,1058448728715944075),(820,1859699),(822,5838675990),(825,2351152),(826,3547457),(827,711649014735487006),(828,196820165476422),(830,1080944184179867760),(831,702641815480746012),(832,1053922586415644778),(833,963870386419859486),(834,1917155),(836,13872915413815599702070),(837,1504261105521393678),(838,8043618172539943247899),(839,321),(840,1657439569421631592),(843,819734302857355290),(845,1859767),(846,32438747373585),(847,12765561280205473407007),(848,157232243359761),(850,1058448728514699406),(853,21475860539),(854,1855615551587147801),(855,3514715),(856,8043618185727237677083),(857,1932092624492707862),(858,1450044),(859,50030933434397),(860,15906463915),(861,708177872841491411419981119575),(862,1693422187086274585),(865,8855419025868774957083),(866,1616860993286897712),(867,13872933445806295253082),(868,3416427),(869,3481963),(870,13208949707554603851806),(871,8892172917275381571719),(876,76170997447705630625464474),(878,1666400589322010674),(879,12765664862997775466522),(881,9298244509316631068872),(885,3449203),(886,68727195009084),(887,1134993977180651535),(891,107212048482320),(893,1026919683100868776),(894,93469629595694),(895,14315231909132372639788),(896,131953543487632),(897,950385),(899,8389550193),(900,21475319837),(902,9335151511563212128460),(904,797232803033186448),(905,1058448727910498350),(906,58830046847058),(907,1058442130840871051),(908,12618550275370731888671),(910,31737402160198258094604322),(915,1053921485226065969),(932,684627416971264024),(938,1139540460647653546),(948,8633918497494601515146),(949,1504323236316921870),(963,284756435538809090376894529542),(979,819735405792378934),(981,837749804301860922),(985,385065),(989,981864992377716826),(991,29058629680),(993,202317723664401),(997,2028456387322249135360833805762570),(1003,1540278906819698713),(1005,130306826453197),(1007,8670987639222433071242),(1008,8043744286519219970071),(1009,1548336),(1011,1932092074401251350),(1025,963872585039945786),(1040,59380809293866),(1069,177),(1077,24025825347),(1078,24025825315),(1082,2629919),(1087,3547184),(1088,189),(1089,3449209),(1090,117657408553007),(1093,2170465435547780508135207559380998),(1096,2312442300355490579888528234397719),(1098,72846193337987499277435056),(1100,170427993702447),(1101,3481959),(1102,183632468303886),(1104,3691397167),(1105,981871590655615111),(1108,247615514018863101733507317766),(1109,3547423),(1110,1058448728514674830),(1112,21475762223),(1114,86447494243346119557873678),(1118,1288077325875011598),(1127,68723436568618),(1129,1139543212648317130),(1131,963850593868234838),(1132,3481935),(1133,3514703),(1134,3449143),(1136,196819158491177),(1140,1134987379708313724),(1143,1139536064882999490),(1144,3481903),(1146,986395533261389980),(1148,2028466291749516060052333485178886),(1150,14765744323),(1151,7785349180),(1157,1053963273782313164),(1159,3383639),(1163,3514711),(1167,3416445),(1171,986391133402873998),(1172,842260551895662682),(1175,842269348257251467),(1176,1062978718233223343),(1178,1693485413769838650),(1179,3383631),(1182,7584022575),(1183,132506990542936),(1184,12507189738243388162054),(1190,196820165247014),(1191,9298140900131283918875),(1192,1053929181941620766),(1195,132506990280872),(1199,3481969),(1204,118761685803158),(1208,102816753819802),(1210,2028448957264014187361744988487686),(1213,837756396002205711),(1216,1134993975368638494),(1218,7651115062),(1219,270242369075757070),(1222,32989308600346),(1224,990912328639144095),(1227,1026919682631073959),(1229,1612342547366469679),(1231,129207784136843),(1232,2621617),(1235,1139543212648317098),(1241,1139544862318485724),(1242,13651108582383788974135),(1249,990912328974688403),(1250,139104060407989),(1253,96218677321870),(1257,8080642289266014240910),(1261,14698438810),(1262,8117553796212002873523),(1266,131951059410991),(1270,3449191),(1271,1026942225773822146),(1274,1026940026482163906),(1276,1504250109263994911),(1278,1139531116543705242),(1283,2028404386284037923462673126735878),(1297,139104597270716),(1298,1053962723422060682),(1299,6973675491067398676618),(1303,7158129430352400441490),(1304,1139543212648267957),(1306,21475860509),(1308,3154370582),(1309,986391685037965471),(1312,1026940025743884441),(1317,1338782651207984607975840436797446),(1320,50032745693198),(1325,1630366294275350619),(1326,1558304301117038618),(1328,50031738740753),(1335,56831271426890306259586198367665405986),(1336,15637995654),(1338,2621629),(1340,7158160953350030549130),(1342,76473192009122789901680778),(1359,58639839069354977142194310),(1360,648596970684858415),(1361,1058448728716075162),(1365,21475860533),(1366,14315123789751940145186),(1368,13429788193594314203180),(1370,14905419600110645796898),(1371,986403780672577695),(1373,102816485294234),(1376,1666400589322141778),(1378,792729753027223687),(1379,1085463728873414798),(1380,1058449279075868826),(1381,1085463729074946190),(1382,104580717184511244448808986),(1383,120960977551507),(1386,1630361895557619754),(1390,8670987648018593210506),(1393,1288079523287638030),(1395,76472970792326687394119834),(1399,1135011021960085660),(1401,873796744135131270),(1403,7158124910807975280774),(1404,1135039063399309484),(1406,7158178974346951868550),(1409,1396179110363324454),(1410,9298244509314483323048),(1413,1878064273109434418),(1414,986404327542382734),(1418,963870386017198219),(1422,129207784546474),(1423,86871082655759),(1425,9298244509315355771048),(1426,1657386792259026961),(1428,139104395583661),(1429,129207314784410),(1431,163425616307353245215308726278),(1436,711653962940539014),(1442,810742502202261534),(1447,9298244509318241452204),(1448,846779546565034131),(1450,8670996655217579475082),(1451,8892375604000108069040),(1452,101716571013289),(1454,1139539913509036205),(1456,842269349196808334),(1458,1612351896101412951),(1461,981871590654828571),(1462,8634062633022300250250),(1466,12483747926),(1468,9335151511563211866284),(1478,8892357585203820658882),(1480,990912328639144093),(1481,1058470171944280203),(1483,819738701038542902),(1484,5608467799828595417175),(1485,842273747041992855),(1489,14295818374),(1491,824239005419749462),(1492,96768768655499),(1495,968361341395034254),(1500,1085468127255675049),(1504,1859763),(1506,1612351895698735142),(1507,76473450479738993235148974),(1508,1630366294208110634),(1509,16175112368),(1510,72846488521905530851418279),(1512,131953677172822),(1515,6789226075725204021383),(1519,139104060399804),(1521,1062978719843836079),(1522,124806650757288),(1523,8412557571359201657000),(1530,963870386016690230),(1531,25233883249),(1532,500184299868763656465291255862),(1533,8670843516337842946223),(1538,120410617364555),(1539,66195846802871445708161179),(1540,1396179110363324438),(1541,1139513522210095258),(1544,6973693518111768363158),(1550,70729023428980979902242951),(1552,7896044219949998620695),(1553,963870386016215063),(1556,1396163716931960863),(1560,1085463728873529489),(1561,792729753027199111),(1567,132506990280849),(1575,8855504630003004965036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c204824f0991 0xa1c48588091086 0x161c20280b304fe 0x27c42784df09a6) (w 0x27b437586c911b2 0x11c41cd84910952 0x20dc2e182830fea 0x10041f382550342)) (q (w 0x55442985751796 0x6b40d481af014e 0x13d427984e706d2 0x29d42f3409f903a) (w 0x123433a84f509ee 0x14dc124409f813e 0x5562588b90814f 0x20320d0c46307a9))) (q (q (w 0x1f9c25341a98aa6 0x6be2a9879a835b 0x23ba157c09f06d9 0x27c239433b813e) (w 0xdae04f89f486d3 0x29021b6c09f0bc1 0x27c00a4409813e 0x2e04f800a802b)) (q (w 0x2b9a224c09f0df5 0x27c5c6445f813e 0x11ce04f8b5488e3 0x2f9a263c09f16ad) (w 0x27c5e644c9813e 0x139e04f865489cb 0x27ba111c09f0445 0x27c00844f1813e)))) (q (q (q (w 0x13ce04f85248023 0x12d2140c09f0501 0x27c4cb44b5813e 0xdc604f837089eb) (w 0xdba27bc09f0a19 0x27c2a6436f813e 0xa2e04f828a8a1b 0xb3a289c09f1129)) (q (w 0x64c582409f813e 0x2c44a084148327 0xdd406481ad085a 0x11b4265804b0102) (w 0x10b611c83cc859f 0xcf412a830f013d 0xd344da45258682 0x1cba21bc4370696))) (q (q (w 0x1d41f385090a46 0x226c1f283df0a02 0x3bc16086a311b2 0x204c1a68349068e) (w 0xd2c1a381ac8583 0xf741ef45239026 0x38c0bf87508a5f 0x204c160878d0a46)) (q (w 0x10de21b82c18506 0x8245f180610885 0x19a416384370ffe 0xd1c29740618582) (w 0x18603083e70692 0x1f540dc81f70a0d 0x1861a6834700c2 0x14041ef86570a3d))))) (q (q (q (q (w 0x12a44f688d90d96 0xd341a483470736 0x1262030c0611046 0x19e2160c4af0816) (w 0x209c0fb834d068e 0xd9c3f5406180c2 0x2c2c24843df80c2 0x10de1ef834b069a)) (q (w 0x22ac1a0833302d9 0xf741f2416d8cea 0xd261a483470667 0x1dc3c681810e5d) (w 0xd263ea8349010a 0x189c14683130071 0x73c0df86330c6a 0xaa44f6850710d6))) (q (q (w 0xd1c21b84d30736 0x43d6881b069a 0x8d4030834b0006 0x136a000c3df0692) (w 0x48c0b540038bbe 0x21d419e406180f6 0x19cc0b541bf82d2 0xaa602f880c839f)) (q (w 0x5da1a3cc110609 0xcaa044c0fd0112 0xcae035867715ee 0x71e45686a5038d) (w 0x4215bc2b70541 0x8243528b611576 0xd2e24985ea8693 0x30a20d2c1a50c51)))) (q (q (q (w 0x1aac406434d8cba 0x1f42f743dd90ca 0x20321efc0010106 0x90c0f382eb060a) (w 0x2ac1538aad07be 0xb3416483cd04f6 0x21443e287f9071e 0x23c41cd88dd0aa6)) (q (w 0xbae01c830f0952 0x28c2179c50f05e5 0x60439644378b76 0x109e35c84268887) (w 0xe940b2809907c9 0x123433a84a911b2 0x12c1e089748133 0x22a4528840308aa))) (q (q (w 0x4206846708ca 0x59621b850c8097 0xd221e0c0010f95 0x22f415a806b021a) (w 0x10de2b880388807 0x454097c12f027e 0x3444324455880e 0x115640684550a1b)) (q (w 0x241c3852b0479 0x101c24e8455002e 0x3c512800f025e 0x219222ac407025e) (w 0x12c408a877d020e 0x4bc4068499093e 0x2da083c4550186 0xd4175866b055a)))))) (q (q (q (q (q (w 0xa64097800f144a 0xc1c083c1070186 0x2172287c881025e 0x37c336452389be) (w 0x14ae3cd875f1076 0x14ac2878185086d 0x7ba297c5c30a57 0x1fe43cd875f01ba)) (q (w 0x314067843681bb 0x2034097852f01ba 0x108408384550a1e 0x27941e640c58a56) (w 0x1c240be877c819f 0x203406ec0350cd6 0xf6a062c0c50a1e 0x41e06e880d026a))) (q (q (w 0x2dc079803b1075 0x1fe40c080cf0906 0x24083827b15fa 0x20340bf800f002e) (w 0x298439e403b81ba 0x19ac30d864e81bb 0x4b40e1830f067a 0x1cc05b80170012)) (q (w 0x1fe402281870e7a 0xec3cd818506ce 0x74409880a080e7 0xd9c3fc8073101a) (w 0x1e6c06281850ebe 0x60c06e40738076 0x20ec039809d0ebe 0xec3cd81d10b86)))) (q (q (q (w 0x1ce40680c5108e 0x2dc2a281870e79 0x2da039c07300be 0x1142a1409d8a8a) (w 0x61439e80730ff2 0x1ce0c3803b0f36 0x1e6c03986c30995 0x112050c0c50076)) (q (w 0xec3cd80a10312 0x1cf403a85f08143 0x1cc3be88470142 0x28601d879b018a) (w 0x27206ec073086d 0x62439e80dd00be 0x1fe43cd80df0ebe 0x1b0c265803b0142))) (q (q (w 0xec03980c50f36 0x1ce05087f917a2 0x17ca04ec0011115 0x400240a18002) (w 0x31600085f8800b 0x18b206ec00106b1 0x42f741078002 0x4c60008b2e825f)) (q (w 0x1c720dac0010369 0x453741d18002 0x1e6000807883df 0x281a1acc001088d) (w 0x408e43db8002 0xf6600083d8823b 0xb62223c0010c11 0x414e42d98002))))) (q (q (q (q (w 0x115600084a0853b 0x4821c1c0010705 0x452541218002 0x1be000806e8943) (w 0xb3a05cc0010171 0xe3c07c40018002 0x1a3207cc7f9016e 0x5cc27b42cf82be)) (q (w 0x43e0af810e871f 0x153a27bcc1d09c1 0xbbc11f450f96ba 0x19d4322816b067e) (w 0xbbe253848d0c06 0x4c219fc34f0931 0xe9456a851f043a 0x78e12d81e28263))) (q (q (w 0x194a0fbc1f71789 0x1604359421d821a 0x38c2448483094e 0xbe617c84528913) (w 0x1d3a18cc6630631 0x2b72229c78b0c56 0x1e4a295c0070d36 0x130c29c878b02c6)) (q (w 0x1814455827b0c46 0x14e416f4163891a 0xae415e85e90986 0x1234455816305ba) (w 0x14e4260815c82c7 0x57615c82bb0632 0x233c30c825f0551 0x236c24688ab116a)))) (q (q (q (w 0xe6c3758225094e 0x15c0ae82dd04f6 0x1ac00581630ac2 0x19a404881490116) (w 0x8040f385c3019a 0xd4335800708e6 0xc40e2848d1156 0x37c38f40578a56)) (q (w 0xf3416f826908da 0x69c15182e10466 0x1ac24688ab00ae 0x170c06680910116) (w 0x14ac0048031038a 0x201461083c680af 0x22ac48b86bb0d56 0xd424684a70cd6))) (q (q (w 0xa8c17080df819a 0x17620a4c5c3034e 0x614078853902a2 0x1c142e188b501be) (w 0x14d424688ab006a 0x15c0b2814912ae 0x1c3348473048e 0x24403581c50012)) (q (w 0x15e1b380310a56 0x152206fc4f907ed 0x5ac08681498c42 0x129c46d848d1156) (w 0xfd435e84d082a3 0x6140a887450356 0xd437a80090962 0x5440a1814882a3))))))) (q (q (q (q (q (q (w 0x33400484a711b6 0x2441b385c300ae 0x2a0a1c06b0116 0x1b3c5dc8371068e) (w 0x19a423e4149838a 0xd9c5ac800b0086 0x22c01881490e02 0x7140a18209049a)) (q (w 0x12bc4ee84ac82a3 0x19a42e1847d01be 0x524380815105ba 0x50c1048367049a) (w 0x24018808b00ae 0xc60e28251038a 0x1e6c06b81790ebd 0xc442fa8359025e))) (q (q (w 0x1f14428880d0ae2 0x22e09785f480af 0x19fa0a1c7df042d 0x5fc3a94149830a) (w 0x2e605c824882a3 0x59c08bc181022d 0x1e9c05b80cb02bb 0x5220b1c19903ce)) (q (w 0x276a0a4c7bb0d6e 0x18ac5d34179843a 0x129c0a486030e92 0xfca0a4c67702f2) (w 0xeec12e81070d2a 0x29441f181e3047e 0x236c478846508ce 0x129c2548375053e)))) (q (q (q (w 0x2adc03387bb11ae 0xd441a986510292 0xd440a18163058e 0x79c0cc80b7033a) (w 0x41e05b819902ba 0xd9c3d381e70195 0x235a083c0b7020e 0x57408341438506)) (q (w 0x19fa083c199016e 0x4944c68315030e 0x2f2441282090f56 0x6640f384a90d96) (w 0x50a0a4c7bb020e 0x23e40d6414381de 0xdd406483c30712 0x1a0446b882101d2))) (q (q (w 0x494400822f0506 0x19440c681e702c2 0x1ec04081070332 0x50c1b387ec8193) (w 0x1eec0cc80c90996 0x66403a87310292 0xdd412981508193 0x245c3d3828311ae)) (q (w 0x1e3c1b38199094e 0x19fa0a1c1990192 0x8243d5822b02fa 0x12a43658bc9104a) (w 0x79c064878f0286 0x3260cc81070f76 0x55447484250cfd 0x664064835302e6))))) (q (q (q (q (w 0x263418b88e88287 0x23f447a810d0972 0x79c0cc80c913b6 0x19fa0a1c1430f56) (w 0x276c086812b0406 0x52655b87ab03ce 0x3241a883530286 0xd4c0a440c98332)) (q (w 0x5aa0a1c19906a2 0x180c4ed8149821a 0x50c33b80c9094e 0xdd419941438332) (w 0x5441a288d682a3 0x8bc34080c9074a 0x50c3dd81070332 0x180c2668676820f))) (q (q (w 0x19fc0be87ab094e 0x1eec08387ab0456 0x3260f380c90286 0xa9c19e4107802e) (w 0xde41f24143851a 0x1c1c3be415d8102 0x15e44f241638f02 0x11dc4b4417984aa)) (q (w 0x80e61880b6831b 0xeaa10bc275016d 0xcd2050c0a10d0e 0x3d2010c0210046) (w 0x2da011c05100a6 0x2d8405b41fd83fa 0x94635280b68467 0x2da13ac37f016d)))) (q (q (q (w 0x191c26542a38692 0x1d7a154c1590fe2 0x1e4a12fc71f04be 0x2da15dc791053e) (w 0x21d415642bd9596 0x32429942ad8806 0xec2170c01706a2 0x103413c426f84de)) (q (w 0x25443c9879f0f32 0x63c12142798f22 0x5643b643178322 0xcce20684868633) (w 0x692063c2b5018d 0x3443cf434584da 0xd2609188f8868f 0x3321acc0f10071))) (q (q (w 0xaca1bfc0ef0506 0x31419e83390626 0xce60c487348567 0xabc145843908bd) (w 0x55e21f809f02ae 0xb62145cb1f05dd 0x98c133807b0102 0x10216cc3cd08da)) (q (w 0x3bc2d94127824e 0x147c040844685df 0xe262278ad50822 0x14921d5c30f0d69) (w 0xf141c443b18d1e 0x17d21c4c51f0d3e 0x476092811d1082 0xa7629a829d0acd)))))) (q (q (q (q (q (w 0x7b60f682210a41 0x5aa0e6c1cd03ed 0x35409080c500da 0x17d4135806f01b6) (w 0x61c3a0406f833e 0x35206dc26501ab 0xf3406d806f0a8a 0xc4418981850ec6)) (q (w 0x2164408856301e2 0x180c01a866b0f9a 0x302206dc039094e 0x10240854121808a) (w 0x8861d880da8217 0x12bc4fe840908e1 0x1a8429c810d087e 0x1cb41e1c18500ea))) (q (q (w 0x200425386030312 0x92402a851e87c7 0x13945e285350a22 0x202c40384e10366) (w 0x150c1354055846a 0x1543f488e1008a 0x27b42b1876f0636 0x9543d488070736)) (q (w 0x9ae11a83cd043e 0x15625a82a500a9 0x11419282a70905 0x52c02a87e911c2) (w 0xe6c4f68b2904d6 0x9541af87a9100e 0xc3c1f183cd043e 0x12bc1c7890a8297)))) (q (q (q (w 0x14e4066826b887e 0x61c0af897b08a6 0x52c05b85450e5a 0x129c301830f07c6) (w 0x124436482210072 0x6241e187208297 0x1c821c7c1850ee2 0x14440e643c38312)) (q (w 0x1d9c3bb874300de 0xd8c10541cd8ef6 0x82e2aa84c30a26 0x1eec26f83a50711) (w 0x4c00b8173104a 0x13dc27084e50416 0x4840e68159096a 0x180c01a866b0ac6))) (q (q (w 0xe6c46e84a70d5e 0x2ca411a83cd04aa 0x7362538603071e 0xe2626f81f10c0d) (w 0xe3e3bd87670eee 0x1cec39287370711 0x96c12c838f030e 0xc4c1e681cd016e)) (q (w 0x158c18783150622 0x52c24886c90442 0x179a06dc0db0072 0x16942d185fd053a) (w 0x24d413182670b3e 0x1bd436d830f079a 0x142c3d48807006a 0x52e01c80db101a))))) (q (q (q (q (w 0x1db42be846916e9 0x1ba0e6c5710e86 0x21443af851113ca 0x2fdc2e581870f8a) (w 0x73426185e90b3e 0xd437a866b0242 0xe6c46e84a70c06 0xc4c1888315061e)) (q (w 0x123c1e1406f879a 0xc5403781850ae2 0x48629a869080df 0x7363be82690785) (w 0x52c06d806f0071 0x3c424780d480df 0x36c037803910ca 0x179409084da80df))) (q (q (w 0x2fdc2e7859f08c6 0x19bc338888312be 0x53a06ac50b067a 0xf9c29a8075077a) (w 0x61c2bd85770e5a 0x954235850903a2 0x11e42e580f10642 0x17443a78039079a)) (q (w 0x168425388db0dea 0x1bc01a866b1556 0x6141ac40db8f52 0x1aac03785d101b6) (w 0x36e03780350cd6 0x3442d087031019 0x156a037c06f01b6 0xa0c40140db86ba)))) (q (q (q (w 0xae26181850056 0x48618785ff0bd1 0x1bc4a7802b059d 0x4740db82c88057) (w 0x87c18882ed01d6 0x1ee41e6833d0b66 0x237401a866b024a 0xd9c358411d8736)) (q (w 0xae037802b023a 0xee406681a108e1 0x4542578405069e 0x129c48b806f13b6) (w 0xc3c2ff8a22823b 0x1bd408e880d0072 0x1db208ec811006a 0x1c640ad412585de))) (q (q (w 0x12bc1b3812508e2 0x10141a783b9019a 0x43403789db022a 0x49625389170222) (w 0xcfc20287d70199 0x61425887630932 0x245c08881250f02 0xac086811d094e)) (q (w 0x2c94390412580de 0x1d0c2858189039a 0xd436d81110efa 0x61c0c2825e8297) (w 0x3343eb88db0296 0x454202806f069e 0x4742538917021a 0x496092802b021a)))))))) (q (q (q (q (q (q (q (w 0x3340a881610001 0x12c424d833f0742 0x44409287cd0f02 0x1bc0158481023a) (w 0x1bc4219402b821a 0x1b4159411d8bfa 0x496037836680db 0x52e037837f0fd1)) (q (w 0x1e9403681890e55 0x7a415a80e70fe6 0x5ac00f8283019a 0x52c0af84a70c06) (w 0xac26580350cd6 0xa0a015c06f024a 0x1e4215406d80de 0x1e601a866b1556))) (q (q (w 0xf941dd80530141 0x52e07680a18c2a 0xc8405781010bed 0xe6c01c848311ba) (w 0x1b406680ef0203 0x1ea4403806f0056 0x332037c1250fd2 0x1fa4037806d06e6)) (q (w 0xae01580d1024a 0x12a036c42308e1 0xdd408f83c701da 0x245c46d8603053e) (w 0x542037c4a70d5e 0x99c1a04125874a 0x28646d80a082b7 0x57e1f683e911f1)))) (q (q (q (w 0x269c1078227013d 0x34443041a1978e 0x1c343ed85e481a3 0x161c2c5859f080a) (w 0x1f0429e87cc836f 0x1d3a0e6c191032a 0x31426241d18912 0x32c2a080510432)) (q (w 0x58607280eb02c2 0xd54006801305c1 0x152c038806c841f 0x12c424b406d895e) (w 0x4ec1d7854880e3 0x301407a413b801e 0xe6c375858b080a 0x88614186828433))) (q (q (w 0x746066880303a1 0x2da0e0c1c1016d 0x82405b42018402 0x7160e280b68413) (w 0x2da048c091016d 0x9cc05b4227849a 0x84e11a8212849b 0x2da103c207016d)) (q (w 0x91c05b408f811e 0x97e13880b6848f 0x2da136c26d016d 0x1c5c05b4245848a) (w 0x9ce49880b684e3 0x29f214ec441016d 0x2ca405b42b3846a 0xb8651780b6859f))))) (q (q (q (q (w 0x2da176cadd016d 0x2ea405b424b8496 0xc4e27280b685df 0x2da190cac7016d) (w 0x2f5c05b433f97f2 0xd7661980b686ab 0x2da158c2b1016d 0x272c05b4373980e)) (q (w 0xe265dc80b686ff 0x6821c7ca9f016d 0x2e4c05b41a1846a 0xeee49780b6875f) (w 0x1da2111c223016d 0x8d438843bd846a 0x84611a82108787 0x2da008c011016d))) (q (q (w 0x2a8c05b43e39592 0xfde28780b687e7 0xfe2201c2350aa1 0xfc05b43f9846a) (w 0x17e02f80b6807f 0x2da202cbe3016d 0x190c05b440d97f6 0x5c60b880b68857)) (q (w 0x2da16dc23505b5 0x12fc05b4297852e 0x10e625a80b68867 0x2da1b8c371016d) (w 0xdbc05b4087810e 0x10fe56280b686df 0x2da220c557016d 0x1b6405b444788fa)))) (q (q (q (w 0xaae15580b6889f 0x86a117c22f016d 0xcc405b421b846a 0x9be13780b68663) (w 0x2da0e1c1c3016d 0x138405b408d811a 0x5b60b680b688a7 0x2da0e3c1c7016d)) (q (w 0x8d407c41a5834a 0xc601880b681f3 0x2da11ac2ad016d 0xd1405b405580aa) (w 0x340098106816f 0xab60238512820f 0x99c13183110239 0xd41e680390dea))) (q (q (w 0x61c3b2411d8a16 0xe416f831504cf 0x1e2c1a383b1068b 0x9a422143b18056) (w 0x19ac292880d08bf 0x11961d88035079a 0x1df413481810e41 0xec41e6870902fa)) (q (w 0x149401a866b08ca 0x3c2232c0350cd6 0x11ae01c846782fa 0x1cb21d8c4650762) (w 0x1e2a232c80d091e 0x13a42c344798056 0x5fc3a7447d89de 0x121e0bf875e8907)))))) (q (q (q (q (q (w 0x7e63cd81f90f3d 0x22a22fc45f0799 0x6f405682630622 0x30241e68039031e) (w 0x11f4246865d1606 0x56c1cd86eb050e 0x162c0fa80350cd6 0x1b24143839b0dd6)) (q (w 0x11e20adc4df0922 0x1120c7c80d08be 0xb643bd87270306 0x137c3cc8137079a) (w 0xe6c375828708fa 0x1dea0c1c3b1032a 0x60c0be84df0e12 0x19ac25781b70a46))) (q (q (w 0xec41cd86eb006a 0x3420c1c18f050e 0x63c1d8818302b6 0x3460c781830a1a) (w 0xd0408d81870e4d 0x56c1d880350cd6 0x15a068c0d1031e 0xb240fa8c09037a)) (q (w 0x148c0f688e1067a 0x19ac068885d079a 0x27b4246865d006a 0xec424886c90736) (w 0x1c7a02bc18f050e 0x216408e40d18f86 0xf740e680570d56 0x63c1d880350cd6)))) (q (q (q (w 0x1ddc3b3811c8237 0x19ac384817d086e 0x63c0158345006a 0x15e08d80570ba2) (w 0x4641f7845514b9 0x9ac1d4880507c2 0x12410a85fb00d6 0x1d3c0e880e1025e)) (q (w 0xc942fa819f02fe 0x9fc0c0872d04ca 0x6cc16482cd0512 0x1abc12a821f08a6) (w 0xf3401c865d11b6 0xbdc2e8848d094e 0x202c40387a900ae 0x126015878b0762))) (q (q (w 0xf340d9825508a5 0x197417b83b10592 0x15c0248287091a 0x130c03f85128093) (w 0xc5412a80470eca 0x1e3c01c83cd061e 0x15c024802b0f16 0xdd41298482808f)) (q (w 0x129c48b82830146 0x15e1638049008e 0x5fc1ba82530e85 0xa0c051817d0e12) (w 0x129c48b80350cd6 0x15c1638049008e 0x1c241338722808f 0x1e2c01a866b05ca))))) (q (q (q (q (w 0x110c024c0470056 0x20c03e83da80af 0x7c40dc80cb0592 0x1c240be877b0eee) (w 0x19ac2a2804900ae 0x95c246865d006a 0x11c1d883cd04b2 0x11c233833c808f)) (q (w 0x15e023846a8093 0x19ac01580490f15 0x9644484049806a 0xf3416482cd063a) (w 0x197401a866b067a 0xac1a3407f891a 0x11e02b8049008e 0xfa001c41f0005))) (q (q (w 0x49c3f44049808e 0x313c5674057808e 0x54410083a10a5a 0x6cc12a82f1044e) (w 0x33430b8429079a 0xc41d786770b86 0x12a444d802b0cd2 0x2d945ba40e180ae)) (q (w 0xac3cd80e10f32 0x38602b84a91136 0x33415d81890355 0x1c8c02b80e10b86) (w 0xd436d850b0f86 0x342070c02b0f36 0x12bc0bf850b07ea 0x19ac384816281a3)))) (q (q (q (w 0x3340be80d1006a 0x170c23280350db6 0x3840c080e100ae 0x4662e1805681a3) (w 0x12c13880a50031 0xa7c4a680250366 0x9a439a8375078e 0x245c46c8031079a)) (q (w 0x142c43684a70d5e 0x722012c4a91136 0x257c285802516ca 0x960c084a91136) (w 0x92025c37501fd 0x1bac08c80cd0aca 0x38402b80d10736 0x4ec018867c804b))) (q (q (w 0x24433e40a58076 0x216c01d82ef0c4a 0x29442e83350366 0x15c2e180cd06ea) (w 0x121a01dc02501c2 0x170c066829f08d2 0x384012803b108e 0x624611402580ae)) (q (w 0x33408880010d2e 0x1e240ac82830eda 0x120402387e90f4a 0xd92000c02506ce) (w 0xd0c39582830312 0x1fc4358876d062a 0x1fa43c487f902b2 0x60008025008e))))))) (q (q (q (q (q (q (w 0x6000802506cd 0x9400083670091 0x156444181208003 0x1e6c0fc839b095e) (w 0x96000802b0f16 0xa2a01dc1890e45 0x12600081a913ca 0x1240c38b6b0ca5)) (q (w 0x9600080250352 0xe7c10d84fd08ad 0x1d940c38b1f0e46 0x1e6c12e8559062a) (w 0x23c446c81a9004a 0x60400084a912be 0x940678000804b 0x960be87708003))) (q (q (w 0x11c3f481590081 0x12609580708083 0x114c21c820b0625 0xc3c3cf8277013e) (w 0xf3401c86ab04aa 0x1e2400080350cd6 0x15e015878b008e 0xac038c5450e45)) (q (w 0x1e2a02bc18700ae 0x15c3b2802b026e 0x1a743bd40578056 0x1c2439040a58e76) (w 0x19ac05281f103c6 0x2962468645006a 0x15a068c18100ad 0x1c243a140e182fa)))) (q (q (q (w 0x170c06683f50e9e 0x5fc020817d095e 0xd6401a866b00ae 0xd6207fc05702fa) (w 0x3fc070866902ca 0x5fc02b41118002 0x954130805480af 0x4396835f079a)) (q (w 0x15625486cb1136 0x1d0c3ba8469053d 0x33401a866b0e12 0x44416780550b86) (w 0x38400080d100ae 0x3841ac80ff0082 0x1c84199874080ab 0x96c396873508de))) (q (q (w 0x49202bc0f10346 0x1cb4402880b00ee 0x38402b81a1014a 0x433485c3019a) (w 0x3fc020805501a2 0x2272020c04106ce 0x236412a857b0c02 0x1243b884a909c6)) (q (w 0x2004083835106a6 0x1e3c2e180cd0002 0x11c02087ed0056 0xa7c0bf8b9880ab) (w 0x5c2e180cd06ce 0x1bdc02a88190026 0x34015878f0406 0x11c3f683890a36))))) (q (q (q (q (w 0x104000835b020e 0x12409b87708003 0x1e3c400835106a6 0x92023c0410056) (w 0xec441281f10456 0x200400080471032 0x6020802b0f1e 0x52433b402585d2)) (q (w 0x20ea015c0010a76 0x1fe4141879b046a 0x149c5bc40418002 0x218419784a4808f) (w 0x2892024c0350dea 0x2aec186829d0ada 0x29c3cf40558002 0x1de148800080af))) (q (q (w 0x2052c2930001 0xca400040cd852a 0x386193800081a3 0x2078c20d0001) (w 0xe1c00040ff8412 0x4460a08000820f 0x208cc13f0001 0x4f4000411b8266)) (q (w 0x48609c8000823b 0x2093c3010001 0x4a4000412b85fa 0x4ce09a80008253) (w 0x2096c12d0001 0xc240004135860a 0x4e61858000826f 0x209ec3070001)))) (q (q (q (w 0x940fd413f861a 0x56e012828c8283 0x20b1c29b0001 0x81c000418383fa) (w 0x63e14c8000830f 0x20cac2fb0001 0x24a4000419f85fe 0x6a64b880008343)) (q (w 0x20d5c2730001 0x114400041b7924e 0x7261478000837b 0x20e6c29d0001) (w 0x2d4400041d18566 0x7b6176800083c7 0x20f8c7130001 0x132400041f58466))) (q (q (w 0x54e0a9800083f3 0x20fdc33f0001 0xac400041fd9816 0x81e1b980008403) (w 0x2104c4b30001 0xeec000420b871e 0x85613a8000841b 0x210dc2230001)) (q (w 0x1364000421f877a 0x8ae1f180008447 0x2119c6670001 0x2644000423587e6) (w 0x9861fb800084bb 0x2131cb9b0001 0x1d5400042658806 0x9a61fc800084cf)))))) (q (q (q (q (q (w 0x20bdc17b0001 0x1014000405f80be 0x9ce206800084e3 0x20b8c1710001) (w 0xb6c000425184a2 0x2ee05d800084eb 0x2114c2290001 0xbd400041b18362)) (q (w 0xa1e4e1800084ef 0x2145cab70001 0x10cc000428d8b3a 0xa461b88000851f) (w 0x2149c5690001 0x81400042958a76 0xa6651d8000840b 0x211ec23d0001))) (q (q (w 0x10c0004087810e 0xa6e22080008087 0x214ec0250941 0x113c000429f888e) (w 0xaae15580008563 0x2159cabb0001 0xcc4000422f845e 0x9be13780008577)) (q (w 0x20e1c1c30001 0x93c000415582aa 0xb3e57e8000849f 0x20e3c1c70001) (w 0x9409840018546 0x50e01281428263 0x582080c0250201 0x942fb4161804a)))) (q (q (q (w 0x96012807e8547 0x2ac05683cb0b15 0x101c11e407f81ca 0x402072c2bb020e) (w 0x214443282b501de 0x123445587f90f8a 0x41e12f843e8203 0xd43358a75026d)) (q (w 0xf2c56087fc847b 0xb6e0d3833685b3 0xa3a172c8810279 0x4d409f830f0d6a) (w 0xba61d58206851f 0x2c140c981c105b9 0xbb618781348327 0x7b2177c0a70ff9))) (q (q (w 0x25442342f1933e 0xbc40e681ec812b 0xbee208813085eb 0xe4c00e83c90469) (w 0x269c2a581710cd2 0x19a417a417181fe 0x192c26f82fa85eb 0x18425486cb10c2)) (q (w 0x4c217dc48d1156 0x4c61d284df02ba 0x20aec24f0209 0xbf6046829b0122) (w 0xbfe07d809102ed 0xc0607f8b6d0575 0x12ac57c825f0501 0xa1c00a8093022a))))) (q (q (q (q (w 0x2c7413882610842 0x15414a82b30002 0x19a408281cd0602 0x12bc213849a802b) (w 0x9ec26f821880ab 0x12419e830f027a 0x15401a866b03ce 0x3fc2768a25082e)) (q (w 0x5400481cd052a 0x91c122803c8127 0x1a42c78399073a 0x24c1b6847109e2) (w 0x60c22e845908b6 0x13b4512841700aa 0x2414a81cd01fe 0xee424c4015802a))) (q (q (w 0xe441d7403d8956 0xe2c0aa405582a6 0x8b41b782b1053e 0x15414d8033044e) (w 0x8d411582b30582 0x392019c0ff0002 0x75c0084055830e 0xacc0fa85fb0dfa)) (q (w 0x154205813e80d3 0x24e00a80330d0a 0x1274072c05d00d1 0x72409f819b0126) (w 0x54019868500aa 0x289420582e480ab 0x540198055000e 0x1560ca8494802b)))) (q (q (q (w 0x29d409e4093814a 0x24e04982e482a7 0xdbc2308ba30501 0x2940618af309ce) (w 0x133c082836b05ca 0x60c17a82bb0126 0x12f40234093830e 0xdc0b6404785ca)) (q (w 0x924230879901a6 0x12ec29a837b072e 0x149c15b85e70676 0x4141b582e5097a) (w 0x24c0048047099e 0x79c00a82f5091a 0x15c3cc40378306 0x212c0538844808f))) (q (q (w 0x24e0ac847a80af 0x15c024cbc90091 0x1b2c01b81e700e6 0xaec00a82f50952) (w 0x2c140ed862480e7 0x42422240a5969e 0x18c42008c3f0dc6 0x2c1405285090a2e)) (q (w 0xaec03989a1169e 0xd433580370306 0x211a039c01505ea 0x79c024805780ae) (w 0x12617a84a90d96 0x30e3cc8bc90f25 0x2c140d382a102a5 0x2402483cd04aa))))))))) (q (q (q (q (q (q (q (q (w 0xdc01a866b00e6 0x8f400a82f50306 0x1260fd82e2806f 0x7f2039c8810385) (w 0x24c3f04109819a 0x28c035846d117a 0x180c141835d020e 0x5407f8073094e)) (q (w 0x60c01b810909ce 0xb7c0c4822080e7 0x24c42d80728127 0x7543fe4073806e) (w 0x19020b6c1590eda 0x66e45e834d00d6 0x1263f880490ff9 0x66a0e4c0370505))) (q (q (w 0x28c24684a70c06 0x72405181010092 0xedc03981e7006e 0x1260c380ff002a) (w 0x1e7c3c981031041 0x216c02441018f32 0x79c00a80730202 0x624245404981fe)) (q (w 0x1db41548ae303d2 0x180c0cd87f102b2 0xa0c05184a7091a 0x26401d4073849a) (w 0x1e643c983750d06 0x5408484e700e6 0xa0c051818301fe 0xc6201dc0370092)))) (q (q (q (w 0x5ac45e87e10226 0x129c30180a308da 0x1cc1e7815080e7 0x1ce05180a500d6) (w 0x95412687e30435 0x124141803b00e6 0xdc00a80ff0306 0xbbc3fc4015847a)) (q (w 0x11c3cd40378fee 0x6c40e984448077 0x12bc5bc85eb0b3e 0x1cf4053873a808f) (w 0x114024c1890dde 0x180c0b584cb0d42 0x11c01b803b094e 0x1ac42d80a4806f))) (q (q (w 0x11e253860302d6 0x2cc13f83a90115 0x161c07a88e10a7e 0x26044a8824909a6) (w 0x1e543c487990f3e 0x41413580470f06 0x46415d801b006e 0x67c0c181e7021a)) (q (w 0x1bac254889b002a 0xf4201bc0ff0736 0x69c01740738182 0x12540c482c300e6) (w 0xbe23b8b7903be 0x5ac01786a10091 0x1abc30180c70146 0x51c02280d3094e))))) (q (q (q (q (w 0x1b2c061810d0996 0x216c263402f8952 0xda4538837d06c6 0x228c0a284cf0182) (w 0x1140178185008e 0x31c26580a3028e 0x1abc36580370186 0x67c25384a90c06)) (q (w 0x79c07f8183030e 0x4d2017c015021a 0xbc10a40379102 0x7a2017c0350cd6) (w 0x1a5c26580458312 0x6fa024c0a3008f 0x2fc511407383d2 0x1b940ee4099826a))) (q (q (w 0x14d404c830f0f7e 0xbc2578041003a 0x5407f820704aa 0x1c040c48072803b) (w 0x1ce187822d066e 0x26605b825f0891 0x29e0b582b50915 0x186c33583ff02d9)) (q (w 0x9ec0668099014e 0x95407f8073026a 0x1b12039c2830146 0x1cc366879f0a16) (w 0x137414180410146 0x81c12a801d053e 0xbc00a810d0236 0x178c06a401d81fe)))) (q (q (q (w 0x94402c83b30356 0x4d425b830f051a 0xbc020839302ea 0x5400e82f101fe) (w 0x1060178282803b 0xb84215812d05b5 0x16607f81a504e6 0x7600a801d10b6)) (q (w 0x15cc26d84090315 0x46c29982710926 0x3fc1038217075a 0xa401681f080e7) (w 0xdd41298744805b 0x1a9c0f481bf0f12 0xc3c01687bf0216 0x2f9409a82ab057e))) (q (q (w 0x1cc1008393033a 0x81c1d68255049a 0x5408681110232 0xa0c051826f01fe) (w 0x71a016c02f003a 0x2f9407088a31672 0x16409a8217049a 0xb417881710726)) (q (w 0x5407f801d04de 0x2fdc3cd401d805e 0x1bd451180490b3e 0x1140b4402d806a) (w 0x1d92022c0a3014e 0x11402cc79f146a 0x12343018675005a 0x4340cf8283094e)))))) (q (q (q (q (q (w 0xb600a811b005e 0x17ac20787db1215 0x44408d8a271446 0x3543cd4045895e) (w 0x11409a8049061e 0x11a022c10d095e 0xbc14180a3021a 0x10943b24047802a)) (q (w 0xb402280470f3e 0xbc00e82830236 0x6f4156402d802a 0x19d402c885b095e) (w 0x4340cf848d0092 0x7434282830236 0x1160168015005e 0xa3c10380cd06dd))) (q (q (w 0xbc00a802d008a 0x24c1fd8408805b 0x127c341802f09b6 0xf9c25386af159a) (w 0x1243cc879301d2 0x7400a810d005a 0x1d92017c0410146 0xbc3cf8097030a)) (q (w 0x1243cc87930d06 0x43400e802d0082 0x2d943404015802a 0xb60ae8014803b) (w 0xbe07980e30099 0x1bd405180f30d12 0x2443a44041806a 0x34c07181b7041a)))) (q (q (q (w 0x9ec53a8298808b 0x19d432e80450596 0x5fc01f814d091a 0xb4019824f0146) (w 0x4d2019c015023a 0xb8412a8bc10fc6 0x23417e81ed0266 0xcc016801501fe)) (q (w 0x11634487f88067 0x114165827b02a5 0x197437a817f0082 0x93c24680350cea) (w 0xa5a020c0150302 0x22040e1821b0122 0x10600a802d0082 0x1352023c17f0029))) (q (q (w 0x1892024c7491732 0xb340d9804d9342 0x197433a80a3005e 0xd437a8045091a) (w 0x11402480910302 0x28c01a86f5008e 0x1040998121049e 0xa142f4402f802a)) (q (w 0xf3412a80a5070a 0x24414b800b019a 0x28c01c830f0092 0x4cc0908685049e) (w 0xbc023803f04de 0x5401680330082 0x5608e82f08017 0x88c16786690c7d))))) (q (q (q (q (w 0x2c0188001046a 0x9540e7400181fe 0x44410386770656 0x3fc00580310232) (w 0xbc2016c001021a 0x4005802d0d36 0xb62e1800a8003 0xbe00588810415)) (q (w 0xbc00484ed06cd 0x4016800b030e 0x152407284ec805f 0xbc111813f031e) (w 0xbe0058001005a 0xb9403b805502c5 0xc60c180010016 0x187a019c2250e65))) (q (q (w 0x65a01fc07507e2 0x41c0194041838a 0xb9413d81f9059e 0x9e41cd86eb007e) (w 0x61c018802d06ce 0x2c02f80010306 0x9541134031805e 0xc3c0fc81c10346)) (q (w 0xc40218137027e 0x9b40fc40458016 0x714167404784be 0xcc0238087044e) (w 0x9e409f827b007e 0xe6c37580450b86 0x401780310446 0x4fa017c00b00be)))) (q (q (q (w 0xa018c04303f2 0x12ec0f285e90ade 0xc0c14082970052 0x7e416782d105ae) (w 0xb9403b836f032a 0x2c0178367099e 0xb72001c1870306 0x91412680110352)) (q (w 0x2f40c78193048e 0xd9c0168a2509da 0x460c381830016 0x60c0e082451609) (w 0x211403788388053 0x15e429a82490f82 0x170c035861f07ce 0x1dc1b7847d014a))) (q (q (w 0x4406182e504f6 0x1b2c0f381830006 0xd9c1cd86eb0952 0xe000800b005e) (w 0xc3c0d182551645 0xc1c48031026e 0xe005802f0002 0x400583d317bd)) (q (w 0x46001819f0306 0xe8c1c087b50f0d 0x127c19d83fd07ae 0x5ba016c4a70d5e) (w 0xbe2ae844508c6 0x180c0b5801f0995 0x17ac016801f894e 0x170c04a8565005e))))))) (q (q (q (q (q (q (w 0x226c36586eb0186 0x79c08684a90736 0x2de42cf800b00be 0xc0cf81830002) (w 0x4600583670022 0xbe0b5806b0099 0x43408c82bb038a 0x79c008803b0006)) (q (w 0x123433a84a70c06 0xbea018c0010016 0xc402b801f0e0e 0xc0f3810d0076) (w 0x44000800b00be 0x242a008c00b06ce 0x4642578a230836 0x7e001819f0002))) (q (q (w 0xb142da85df0a25 0x13d415d8303016a 0x7040e2824505a6 0x30c0b5806b009a) (w 0x12a430186750d96 0x133c00f84a7091a 0x60c0f3810d0002 0x170c1b3819f024e)) (q (w 0x7e00580030022 0x19d42538603005d 0x19d402c802f891a 0xc086811b091a) (w 0x4008801f0052 0xbc13c40318016 0x170c00f80290062 0x2c000801106ce)))) (q (q (q (w 0x4d2008c003021a 0x7e001801105d2 0xdc03b812b0929 0x10c00080110006) (w 0xa600583670016 0x17ea017c5c304f1 0x954017816b00d6 0xbb425386030346)) (q (w 0x7c0088003021a 0x7e00580010052 0x180c0b5806b0df9 0x260420e402f894e) (w 0x43416b802e8063 0x9ec01880030022 0x2c0008029003e 0xda000c00b06ce))) (q (q (w 0xdbc170401f8022 0x400f8077031e 0x6001800b0022 0xbfc15d888103c5) (w 0x4fc001c0010016 0x23c16a86fc8023 0xc00882cf041a 0xe000800b05fe)) (q (w 0xaec048885b0c49 0xc09081330082 0xb9a008c00b0002 0x5ec0bf824b0572) (w 0x7e07d809106aa 0x4cc090801d11ad 0x7404886fc803b 0x19a400a84a91136))))) (q (q (q (q (w 0x441b3805f049e 0xc09081330082 0x235a00ec0010016 0xa4400f81a10876) (w 0x10425386af0022 0x4340908133002a 0x741b386690006 0x6000824f0016)) (q (w 0x2f92001c3a90189 0x2e4d3854b04ce 0x5aa008c2eb0001 0x4e200ac46d02c2) (w 0x220423a401d84f6 0x200fc0110a96 0x13ac04e40298372 0x1fc075825903ee))) (q (q (w 0x180c2368541002a 0x23742e686eb094e 0x76421681910736 0xa60008029005f) (w 0x92429a8a7508e9 0x21fa018c0350cd6 0x50c2c34033846e 0x27400285a50c9a)) (q (w 0x11b403f8027000b 0x1bac01a866b0472 0x1fdc0f987a50736 0xcc28185110a0e) (w 0x226c1e5848d0fe6 0x1fdc01883cd0952 0x72019c0010052 0xc4164830f03ce)))) (q (q (q (w 0x1e243cc80390372 0x7c1cd88dd0066 0x4bc37f401d8002 0x92407a81bb077e) (w 0x7e25488f10486 0x52018c1d90001 0x40188191010a 0x5625386030a3a)) (q (w 0x4e40f383df0195 0xb24018c27b0512 0xc3c18e88dd0bea 0xe40e5839b04ae) (w 0x1e7c5a281b9079a 0x400a87830f2a 0x19a40088205003a 0x13fc029831e8067))) (q (q (w 0x50201bc7f3036a 0x161c01b824300a2 0x2ab4317864902b6 0x5ac43f80a904ae) (w 0x1fcc3d2851d08da 0x129c46d8603091a 0xe6c37584a911e2 0x19ac55580378c1e)) (q (w 0x1e243fe85a1006a 0xce00e80010066 0x8429f804f0115 0x86065824901ea) (w 0xa2401083790139 0x23844cd85870b9a 0x1e643cf89510372 0xa43c187951302)))))) (q (q (q (q (q (w 0x1bac46e84a91136 0xa600080218736 0x1bb42ec83c50a31 0xee059829d054e) (w 0xec0dd80270669 0x180c236816b0046 0x1bac2c38705094e 0x12a444d82f30736)) (q (w 0x183c01dc0350dea 0x1ff41e585a10fee 0x1e943f9878905b2 0xcc1cd86eb0052) (w 0x9f200ec01d0002 0xc455640338372 0x1641e682c901c2 0xa9400a87830f2a))) (q (q (w 0xd433581b9003a 0x56000839b11ba 0x27c0f382550065 0x400a80d1134e) (w 0x56008801d0cd2 0x43c482a5006d 0x5400e87fd0b42 0x954307823e8063)) (q (w 0x3444d3809f03ce 0x5425488f10062 0x4400e86690002 0xb22014c029002b) (w 0xcc0f3813904f6 0x3440dc839b11ba 0xa24013809c8063 0xcd416482cd0172)))) (q (q (q (w 0xbc3c187950f32 0xa42e8803104b2 0x237400e82a50372 0xa600080150736) (w 0x7cc0f5807f0369 0x23c41c6824108da 0xbe1cd86eb0952 0x183c16c85a10075)) (q (w 0x1e941cd86eb0ffa 0x1fdc1e587890fe6 0xa94307802e8063 0xbe3fb87890fe6) (w 0x3140da80270a0d 0x11b40b5807f0046 0x12a444d84a70c06 0x141a019c39b0dd6))) (q (q (w 0xcc11d82390172 0x17440178257156a 0x1e241e587f70062 0x226c01487a50fe6) (w 0xa9400080150952 0x194c3c44015803a 0x410e8014803b 0x43432980008053)) (q (w 0xecc08d8058805f 0x32c0f38b1d0a66 0x19ac3348015133e 0xc60148001006a) (w 0x2ad416482890189 0xc403e8083079a 0x6e41cd88dd0b9a 0x401487830f2a))))) (q (q (q (q (w 0x540868001003a 0x234c0cf834a8063 0xce0b289a70a96 0x19ac45885250f35) (w 0xc40008029006a 0x161c144809c8053 0x169c06585a111c2 0x12a444d839b0dd6)) (q (w 0x401480208063 0xde05c83348043 0x31201fc1b9085a 0xb241668289004e) (w 0x173401f8241156a 0x7cc246865d0c8a 0x1e640dc8335006e 0x174401787830f2a))) (q (q (w 0xa400080150042 0x400a810d003a 0x762a98000802b 0x1caa010ca390001) (w 0xc6c19e40278a8a 0x170c315883a8053 0xbe00081890ebe 0xba01bc03b09a5)) (q (w 0x7425380cf0c06 0x40d78001002a 0xee0a08242805f 0x1e405880af0db9) (w 0xe6c37584cb08da 0x2ac0568658807f 0x7840fc813c8083 0x14544c383e7061e)))) (q (q (q (w 0x55c1d081e704aa 0x446989a70066 0x282019c165040a 0x129c03780ed01ce) (w 0x20fc1ba8a390ca6 0xcc42c87cd0b86 0x14740008669010a 0x1daa019c02f002a)) (q (w 0x14142a484350742 0x133c1358115095e 0xe0c24284d2808b 0x11e41c883309be) (w 0x11c03783390d8d 0x21418b80350dea 0x11e24686450002 0x12641c8a5b1065))) (q (q (w 0x27e407680031089 0x1b5c558804900de 0x11c2d28ab50bfa 0x151443f825704b2) (w 0x124436484a711b6 0x12343228085062e 0x451c86530152 0x1142e184a30aca)) (q (w 0x1bac25388db04ca 0x194c08680850736 0x12001c0010ac6 0x7c11b833506f2) (w 0x137c12b82590046 0xc42c886110fe 0x28e432983170152 0x19d42b182c7010a)))))))) (q (q (q (q (q (q (w 0xe6c375848d0c8a 0xbc00a80330002 0x2a41ba814a8007 0x10bc2a3814e800b) (w 0x56c36e841306ae 0x2ad4556863d0c92 0xc5c43f825704b2 0x7e33a8aab0c8a)) (q (w 0x1400f85c31069 0x1bac25388db058e 0x191404283170736 0x28e432980a9091a) (w 0x6d4317803a800b 0xc5c43f8257155a 0xde414e40338c8a 0x13ac274847d0a02))) (q (q (w 0x2aac00280610066 0x28e432983170152 0x180c2b182c7010a 0x12343228675094e) (w 0x41cd86eb13da 0x13ec2e440058a3a 0x56c36e85870896 0x144324801f0486)) (q (w 0x21fc0198aad0246 0x1914253860302d6 0xe6c37580350dea 0x10424686751556) (w 0x137c01b401f807e 0x12343228317003e 0x6ec14e401f8b42 0x213423e8bc50046)))) (q (q (q (w 0x2aac00f84eb09d2 0x28e432983170152 0x12343228675010a 0x141cd86eb13da) (w 0x5416380010006 0x1d12001c02f0ac6 0x62420087910d5a 0xf3412d87230b86)) (q (w 0x400a802f006a 0x66414a40038006 0x2a845798176800b 0x1ac1c640158002) (w 0x7e09b829303ce 0x45508baf0009 0x87a011c0030452 0x19f2017c001002a))) (q (q (w 0x274c2a4401d803a 0xa54002806300b6 0x6e416640338006 0x123432e8147006f) (w 0x1201dc4910d92 0xea01fc0030452 0x79c02d817701a6 0xc0008295000a)) (q (w 0x7fa002c033007e 0xe34322824304b6 0x2240bb806b091a 0xa540f3800101fa) (w 0x592019c0030012 0x220405d403b8d36 0x7e3f1801e8083 0x13b2022c25b0879))))) (q (q (q (q (w 0x8a023c2750412 0x8e2e180030302 0x2c34024c1811541 0x13e0c08002809b) (w 0x135c2948179003d 0x9740278015027e 0x401f804d0516 0x5600180230276)) (q (w 0x29e400fc04902ed 0x4ec00a82cf027e 0x5600180010046 0x13c550804102ed) (w 0xc000803f0452 0x743f182768047 0xc000803b13ca 0xb3c0cc813e803b))) (q (q (w 0x1061318176807f 0x2bbc118853100ba 0xfc078823304ee 0x760278003003a) (w 0x3c07b8aa102ed 0x54011804f003a 0xc0be80030002 0xe42268740802b)) (q (w 0x13c017401d8a8a 0x540018005001e 0x102011c03f000b 0xbe02180470422) (w 0x9ec01fc0450345 0x16c09b813f061e 0x221402580d302ee 0xe6c48b86eb005e)))) (q (q (q (w 0xc0c08001094e 0x1060be801c805f 0x170c0118181005e 0x40018015000a) (w 0x3c07b801e802b 0xc0008005002a 0x3e0828033000b 0x37a00ac1810081)) (q (w 0x454257841b1366 0xe340f38472803f 0x1ac00f803b13ca 0x1c2e1801d02ee) (w 0x3ec0be81810012 0x40018005001e 0x4dc187803e8013 0x10c0e8821304f6))) (q (q (w 0x221400a839b0dd6 0x5dc00485c3008e 0x1c0c0800f01f6 0x160018001000a) (w 0x16002817f0005 0x271423a819f0a61 0x133c2a584f30766 0x4740908001019e)) (q (w 0x1e0278003000a 0x1c004c1290039 0xc0028001009e 0x9a424f82b6800f) (w 0x1cd41878a5d05ee 0x33c2a280390e76 0x4cc08684a70d5e 0x13c0008007023a)))))) (q (q (q (q (q (w 0x62003c003000a 0x4cc09080010a8a 0xfd2007c003000a 0x43438f8735005a) (w 0x4741cd86eb0aca 0x22142a28003000a 0x1c007801b0b86 0x13c004804f0002)) (q (w 0x5fc00180050002 0x161b380038006 0x1db2003c0030505 0x263fe8159146a) (w 0x6e41e682570049 0xc1ca8020801f 0xa8c06b82cc8033 0x197412b88a10372))) (q (q (w 0x12343d983cd0072 0x1e543c180010006 0xd9c00c87890e8a 0xd3c08a40198006) (w 0x3cc07c401b823a 0xf0a00fc0010aa6 0xbdc00589570302 0xc000854b01b6)) (q (w 0x123432e80368017 0x1d8a010c00101c6 0x843ac8747001e 0x1c051801f0016) (w 0x2e00c80030002 0x7bc34c83eb01b9 0x16a406c84150e56 0x23fc20c83d50302)))) (q (q (q (w 0x1ab41918937121e 0x1fe4036836d0ffa 0xabc1ba893d0702 0xa0c01e80a317ea) (w 0x4240811d1656 0x1db43a687f30f4a 0x2fd2007c00302b2 0xc000893d0506)) (q (w 0x108c30e893e803f 0x22010c54b02ca 0x26145cb80210d1e 0x2c007801f0ff2) (w 0x6da004c0190006 0xd841da8b1500ba 0x12bc04d847108fe 0xc08e803d0036))) (q (q (w 0x2c0c0801c8017 0x2400c801102fa 0x9ec44c400b8002 0x197400082f704d2) (w 0xf64556400f891a 0xa40a880e9093e 0x1db43f883a507ea 0x1e943f987f70e9a)) (q (w 0x1abc187817d001e 0x129c1e680390cd6 0x2400380a3006a 0x64008800b0002) (w 0x1400c8001002a 0x40dc83a6800b 0x9c00380a301de 0x1c400281890002))))) (q (q (w 0xd9c00280010312 0x6002817f0006 0xd4c0004003801a 0x1e0098000800b) (w 0x2004c0170001 0x1ebc000400b86a2 0x3e40f8000801b 0x1c00180090191)) (q (w 0x434329878e8023 0x2c0028001093a 0x1c5421882f88027 0xfa41bb83c10692) (w 0x1a2c1f2812307da 0x236c07783a50cca 0x1abc48b8603023e 0x56007800d094e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,194),(1,135),(2,211),(3,139),(4,147),(5,203),(6,35),(7,101),(8,171),(9,14698135599),(10,34156102417220446567260174),(21,5801219808203854782019430184280078),(24,2535585959007949905345708749340678),(50,14020088508102268911645),(51,968354193495605302),(52,93468824289326),(101,30239724224526),(102,12148170866),(116,58829979705424),(135,819738698756382743),(139,5866722216860528795663),(146,58829979705358),(152,7343059255228712654497757136044042),(154,12617924778),(164,157240564899854),(168,5839077390),(170,14698561693),(175,2292159900726768337505959981170694),(179,107212987293711),(185,16980336835),(198,118210587467926),(209,491568),(214,47834259308566),(257,1085460979356147758),(263,1925315),(279,15772180526),(295,14429708334),(321,1761394),(325,120410617757855),(350,1085462629361762350),(400,1085460978416599086),(406,1630361895557537869),(435,1499250),(447,93469830922286),(461,420),(498,183623408467982),(520,50032745373715),(566,2080555022),(582,432),(584,416),(595,428),(634,98967590600871),(681,925743),(726,307042983687456028022492430370),(742,1396179110094872614),(768,96768431890447),(769,3514655),(814,3547447),(830,1080944184179867760),(837,1504261105521393678),(855,3514715),(868,3416427),(879,12765664862997775466522),(891,107212048482320),(894,93469629595694),(1133,3514703),(1150,14765744323),(1167,3416445),(1270,3449191),(1458,1612351896101412951),(1506,1612351895698735142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1bda00bc20f0001 0x154c33e40198302 0x6e0048003000e 0x1dc4418849f00c9) (w 0x20940aa817311fa 0x760028001045e 0x11b4069818d021d 0x41638015102a)) (q (w 0x10440988282802b 0x129c46d878f102a 0x20941d284910d92 0x6b200fc001045e) (w 0x3bc1ba80e902be 0x5403d8081003e 0x7440c822f104a 0x3c3c78491123e))) (q (q (w 0x205200ac001001a 0x1fb41b38b650b86 0x20941cd89ed002a 0x433e801b045e) (w 0x5600180070012 0x205407483f10031 0x6c117824f104a 0x19f400a828b1032)) (q (w 0x1c00480010006 0x1bda00ac0050016 0xac14140198642 0x205425386030b86) (w 0xc00380110012 0x1d400c401b8002 0xc000801500d6 0x52424e40198022)))) (q (q (q (w 0x6a00ec0050016 0x206200fc00102ce 0x7c0098021824a 0x400b882502ce) (w 0x4c00c801a8027 0x8200dc0010f1e 0x6c2538603003a 0x20943c780130032)) (q (w 0x16b2009c001002e 0x1444018851f065a 0x158c5e284df0b9a 0xe6c4f6848d0cba) (w 0xde434584910d92 0xa2c40c83a507ca 0x7ac0dc84a711b6 0x209400980670196))) (q (q (w 0x3c0068015002e 0xc00480070002 0x36141800b000a 0xe9400681511029) (w 0x2094009828b1032 0x2c0028001002e 0xc0038013022e 0xa2c01040078012)) (q (w 0x4c003824f102a 0x140008017104a 0x1b7c06640098016 0xc3c0348135021a) (w 0x1bf412a84f50346 0x1ac30082bd06fe 0x205425386af0012 0x1c101824f0dee))))) (q (w 0x4c1458819074a 0x4400a8017104a 0x1400580030002 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h51 h55 h59 h60 h61 h80 h95 h96 h112 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4052,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1053,(R u112 Z2057 112),Z3335⟩,⟨(R u39 Z318 39),Z1242,Z2276,Z3639⟩,⟨Z562,Z1490,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3866⟩,⟨(R u112 (R u80 Z812 80) 112),Z1799,Z2922,Z3960⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4090,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2103,Z3464⟩,⟨(R Z379 u16 16),Z1285,Z2336,Z3719⟩,⟨Z632,(R u32 Z1515 32),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R u82 Z902 82),Z1852,(R u60 Z2966 60),Z3981⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3540⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),(R u112 Z2370 112),Z3789⟩,⟨Z664,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2767,Z3917⟩,⟨Z948,(R u34 Z1916 34),(R u127 (R u123 Z3057 123) 127),Z4007⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1196 32),(R Z2218 u111 111),Z3591⟩,⟨Z520,Z1428,Z2513,Z3829⟩,⟨Z735,(R u98 Z1735 98),Z2805,Z3937⟩,⟨(R u82 Z1009 82),(R (R u39 Z1982 39) u55 55),Z3222,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2070,Z3395⟩,⟨Z331,Z1251,(R Z2299 u61 61),Z3680⟩,⟨(R (R Z590 u16 16) u28 28),(R (R Z1497 u95 95) u125 125),Z2647,Z3875⟩,⟨(R u112 (R u80 Z821 80) 112),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2115,Z3489⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),Z2349,Z3732⟩,⟨Z647,Z1533,Z2736,Z3900⟩,⟨(R u82 Z909 82),(R u39 Z1868 39),(R u60 Z2977 60),Z3985⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,Z1167,Z2170,Z3553⟩,⟨Z460,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3803⟩,⟨Z670,(R u34 (R u1 Z1666 1) 34),Z2779,Z3921⟩,⟨(R Z969 u115 115),(R u98 Z1936 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4011⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1202 32),(R u60 Z2233 60),Z3613⟩,⟨Z528,Z1447,(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3942⟩,⟨Z1025,(R u39 Z2014 39),(R (R Z3226 u125 125) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1071,Z2083,Z3437⟩,⟨Z343,Z1262,Z2309,Z3686⟩,⟨Z621,(R u32 Z1501 32),(R u60 (R u51 Z2656 51) 60),Z3880⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R u123 Z2942 123),Z3970⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3496⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),(R u112 Z2359 112),Z3741⟩,⟨Z652,(R Z1547 u96 96),(R (R Z2750 u119 119) u125 125),Z3905⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1899 u103 103),Z2998,Z3991⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4145,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2191 u59 59),Z3564⟩,⟨(R Z507 u66 66),(R u123 Z1371 123),(R u63 Z2401 63),Z3810⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1692 65) 98),Z2787,Z3926⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),Z3177,Z4017⟩⟩,⟨⟨(R u39 Z307 39),Z1214,(R u112 Z2250 112),Z3617⟩,⟨Z542,Z1464,(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R u80 Z751 80),(R u39 Z1751 39),Z2898,Z3948⟩,⟨Z1038,(R u39 Z2021 39),Z3318,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4084,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1077 18),Z2094,Z3458⟩,⟨Z363,Z1273,(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z627,Z1510,(R (R Z2695 u115 115) u124 124),Z3884⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R u123 Z2954 123),Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1132,(R u98 Z2151 98),Z3521⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),Z2365,Z3773⟩,⟨Z658,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2756,Z3911⟩,⟨(R u51 Z935 51),Z1905,(R Z3013 u124 124),Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1187 32),(R u123 Z2199 123),Z3577⟩,⟨Z516,(R u123 Z1383 123),(R u112 (R u80 Z2479 80) 112),Z3823⟩,⟨(R u80 Z701 80),(R u34 (R Z1729 u2 2) 34),Z2799,Z3932⟩,⟨(R u82 Z998 82),(R u39 Z1962 39),(R (R Z3199 u61 61) u64 64),Z4023⟩⟩,⟨⟨Z314,(R Z1234 u96 96),Z2258,Z3632⟩,⟨Z551,(R (R Z1473 u31 31) u61 61),(R u51 Z2597 51),Z3860⟩,⟨(R u80 Z804 80),(R u51 (R u39 Z1765 39) 51),(R (R Z2909 u119 119) u128 128),Z3954⟩,⟨Z1046,Z2053,Z3325,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4054,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,(R Z2060 u103 103),Z3337⟩,⟨(R u39 Z319 39),Z1245,Z2277,Z3641⟩,⟨Z567,(R Z1494 u95 95),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3868⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),Z2932,Z3961⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1095 18),Z2109,Z3465⟩,⟨(R u80 Z388 80),Z1286,Z2338,Z3721⟩,⟨Z633,(R u32 Z1516 32),(R (R Z2724 u55 55) u61 61),Z3897⟩,⟨(R u82 Z903 82),(R u39 Z1854 39),(R u60 Z2968 60),Z3982⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3542⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),(R u112 Z2371 112),Z3791⟩,⟨Z665,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2768,Z3918⟩,⟨Z949,(R u34 Z1917 34),(R u127 (R u123 Z3063 123) 127),Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1197 32),Z2223,Z3595⟩,⟨Z522,(R (R Z1443 u96 96) u124 124),(R Z2537 u115 115),Z3830⟩,⟨Z737,(R u98 Z1736 98),Z2859,Z3939⟩,⟨(R u82 Z1011 82),(R (R u39 Z1983 39) u55 55),Z3223,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,Z2074,Z3399⟩,⟨Z332,Z1254,(R Z2300 u61 61),Z3682⟩,⟨Z615,(R Z1498 u125 125),(R u60 (R u51 Z2652 51) 60),Z3876⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),Z2117,Z3491⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),(R u112 Z2356 112),Z3733⟩,⟨Z648,Z1534,Z2745,Z3901⟩,⟨(R u82 Z910 82),Z1877,(R u60 Z2978 60),Z3986⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),Z2174,Z3555⟩,⟨Z471,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 (R u39 Z2396 39) 63),Z3806⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2781,Z3922⟩,⟨Z970,(R u98 Z1937 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4012⟩⟩,⟨⟨Z300,Z1205,(R u60 Z2239 60),Z3614⟩,⟨Z529,Z1452,(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),Z3943⟩,⟨Z1027,(R u39 Z2015 39),(R (R Z3227 u125 125) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4081,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1072,Z2086,Z3439⟩,⟨(R Z348 u103 103),Z1267,Z2311,Z3688⟩,⟨Z622,(R u32 Z1502 32),(R u60 Z2664 60),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2948,Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u34 Z2131 34),Z3500⟩,⟨(R u1 Z426 1),(R u82 Z1319 82),Z2361,Z3756⟩,⟨Z654,(R Z1549 u96 96),(R (R Z2752 u119 119) u125 125),Z3907⟩,⟨Z917,(R Z1900 u103 103),Z3001,Z3992⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4146,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3572⟩,⟨Z512,(R u123 Z1376 123),(R u63 (R u39 Z2402 39) 63),Z3813⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1694 65) 98),Z2788,Z3927⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3194,Z4018⟩⟩,⟨⟨Z308,Z1215,Z2253,Z3618⟩,⟨Z545,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u80 Z752 80),(R u51 (R u39 Z1752 39) 51),Z2901,Z3950⟩,⟨Z1039,(R Z2037 u48 48),Z3321,Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u18 Z1081 18),Z2096,Z3460⟩,⟨(R Z374 u16 16),Z1274,(R (R Z2326 u111 111) u125 125),Z3704⟩,⟨Z628,(R u32 Z1512 32),(R (R Z2697 u115 115) u124 124),Z3885⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2958,Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,(R u98 Z2152 98),Z3524⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R u112 Z2367 112),Z3774⟩,⟨Z659,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2757,Z3913⟩,⟨(R u51 Z936 51),(R u34 Z1906 34),(R Z3015 u124 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1190 32),(R u123 Z2210 123),Z3578⟩,⟨Z517,(R u123 Z1387 123),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3826⟩,⟨(R u80 Z713 80),(R u98 Z1730 98),Z2800,Z3933⟩,⟨(R u82 Z1000 82),(R u39 Z1963 39),(R (R Z3200 u61 61) u64 64),Z4024⟩⟩,⟨⟨(R u39 Z315 39),Z1235,(R u112 Z2262 112),Z3633⟩,⟨Z555,Z1478,(R u51 Z2598 51),Z3861⟩,⟨(R u80 Z805 80),Z1781,(R (R Z2910 u119 119) u128 128),Z3956⟩,⟨Z1048,(R u112 Z2054 112),Z3327,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z2064,Z3339⟩,⟨(R u39 Z320 39),Z1247,Z2283,Z3654⟩,⟨Z574,(R (R Z1495 u95 95) u125 125),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3873⟩,⟨(R u112 (R u80 Z816 80) 112),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1100,Z2112,Z3467⟩,⟨Z406,Z1288,Z2339,Z3722⟩,⟨Z634,Z1525,(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u82 Z906 82),(R u39 Z1866 39),(R u60 Z2969 60),Z3983⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4128,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1156,(R u98 Z2163 98),Z3543⟩,⟨Z455,Z1337,Z2374,Z3792⟩,⟨Z666,Z1659,Z2773,Z3919⟩,⟨Z960,(R u34 Z1922 34),(R (R u123 (R Z3068 u115 115) 123) u124 124),Z4009⟩⟩,⟨⟨⟨Z249,Z4164,Z249,Z249⟩,(R u32 Z1199 32),(R u60 Z2226 60),Z3596⟩,⟨Z524,(R (R Z1445 u96 96) u124 124),(R Z2538 u115 115),Z3832⟩,⟨Z739,(R u98 Z1737 98),Z2872,Z3940⟩,⟨Z1021,(R (R u39 Z1984 39) u55 55),(R (R Z3224 u125 125) u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1069,Z2076,Z3432⟩,⟨Z334,Z1256,(R Z2302 u61 61),Z3683⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u51 Z2653 51),Z3878⟩,⟨Z830,Z1824,(R u123 Z2940 123),Z3967⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3493⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u112 Z2357 112),Z3735⟩,⟨Z650,Z1535,(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨(R u82 Z912 82),Z1886,Z2990,Z3989⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4143,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),Z2179,Z3559⟩,⟨Z472,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2398 63),Z3808⟩,⟨Z680,(R u34 (R u1 Z1669 1) 34),Z2782,Z3923⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4015⟩⟩,⟨⟨Z302,Z1211,(R u60 Z2243 60),Z3615⟩,⟨Z530,Z1453,(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),(R (R Z2884 u55 55) u64 64),Z3944⟩,⟨Z1032,(R u39 Z2017 39),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,Z2089,Z3445⟩,⟨(R Z349 u103 103),Z1268,(R (R Z2323 u111 111) u125 125),Z3690⟩,⟨Z624,(R u32 Z1503 32),(R u60 Z2665 60),Z3882⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R u123 Z2952 123),Z3973⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u98 Z2145 98),Z3515⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2362,Z3763⟩,⟨Z656,(R Z1550 u96 96),Z2753,Z3908⟩,⟨(R u51 Z924 51),(R Z1901 u103 103),Z3010,Z3995⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R Z2195 u59 59),Z3574⟩,⟨Z513,Z1381,(R u112 (R u80 Z2474 80) 112),Z3816⟩,⟨(R Z697 u16 16),(R u98 (R u65 Z1695 65) 98),Z2793,Z3929⟩,⟨(R Z995 u28 28),(R u98 Z1950 98),Z3195,Z4020⟩⟩,⟨⟨(R u39 Z309 39),Z1218,(R u112 Z2254 112),Z3619⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u80 Z755 80),(R u51 (R u39 Z1763 39) 51),(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨Z1043,(R u112 Z2051 112),Z3323,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),Z2097,Z3462⟩,⟨(R Z375 u16 16),Z1280,(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z630,(R u32 Z1513 32),Z2700,Z3886⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R Z2963 u125 125),Z3978⟩⟩,⟨⟨⟨Z139,Z4121,Z139,Z139⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3528⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R u112 Z2368 112),Z3784⟩,⟨Z660,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2761,Z3914⟩,⟨(R u51 Z937 51),(R u34 Z1910 34),(R Z3017 u124 124),Z4002⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1191 32),(R u123 Z2212 123),Z3579⟩,⟨Z518,(R Z1388 u95 95),Z2488,Z3827⟩,⟨Z722,(R u98 Z1731 98),Z2802,Z3935⟩,⟨(R u82 Z1007 82),(R u39 Z1971 39),(R (R Z3201 u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u39 Z316 39),Z1236,(R u112 Z2267 112),Z3635⟩,⟨Z556,Z1479,(R u51 Z2604 51),Z3862⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z1795 u103 103) u115 115),(R Z2911 u128 128),Z3957⟩,⟨Z1051,(R u112 Z2055 112),Z3328,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2065,Z3341⟩,⟨Z329,Z1248,(R Z2297 u61 61),Z3665⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1496 u95 95) u125 125),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3874⟩,⟨(R u112 (R u80 Z818 80) 112),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2114,Z3488⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),Z2348,Z3724⟩,⟨Z643,Z1532,Z2732,Z3899⟩,⟨(R u82 Z907 82),(R u39 Z1867 39),Z2972,Z3984⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4129,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1158,Z2166,Z3546⟩,⟨Z459,Z1341,Z2380,Z3801⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),Z2776,Z3920⟩,⟨(R Z967 u115 115),(R u98 Z1932 98),(R u60 Z3085 60),Z4010⟩⟩,⟨⟨⟨Z261,Z4166,Z261,Z261⟩,(R u32 Z1200 32),(R u60 Z2231 60),Z3602⟩,⟨Z525,(R (R Z1446 u96 96) u124 124),Z2541,Z3833⟩,⟨(R Z746 u16 16),(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3941⟩,⟨Z1023,Z2011,(R (R Z3225 u125 125) u128 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,Z2077,Z3434⟩,⟨Z340,Z1260,Z2307,Z3684⟩,⟨Z620,Z1500,(R u60 (R u51 Z2655 51) 60),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R u123 Z2941 123),Z3968⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3495⟩,⟨(R u1 Z423 1),(R Z1311 u28 28),(R u112 Z2358 112),Z3739⟩,⟨Z651,Z1536,(R (R Z2748 u119 119) u125 125),Z3904⟩,⟨(R u82 Z914 82),Z1898,Z2997,Z3990⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4144,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),Z2185,Z3560⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3809⟩,⟨(R Z692 u16 16),(R u98 (R u65 Z1689 65) 98),Z2783,Z3924⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4016⟩⟩,⟨⟨Z305,Z1212,(R Z2245 u48 48),Z3616⟩,⟨Z531,Z1455,(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨(R Z750 u31 31),Z1746,Z2897,Z3945⟩,⟨Z1037,(R u39 Z2018 39),Z3317,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1075,Z2091,Z3452⟩,⟨Z360,Z1271,(R Z2324 u111 111),Z3697⟩,⟨Z626,(R u32 Z1504 32),Z2692,Z3883⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R u123 Z2953 123),Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,(R u98 Z2148 98),Z3517⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2363,Z3765⟩,⟨Z657,(R Z1552 u96 96),Z2755,Z3910⟩,⟨(R u51 Z926 51),(R Z1904 u103 103),(R Z3012 u124 124),Z3996⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1184 32),(R Z2196 u59 59),Z3575⟩,⟨Z515,(R u123 Z1382 123),(R u112 (R u80 Z2476 80) 112),Z3817⟩,⟨(R u80 Z700 80),(R u34 Z1723 34),Z2794,Z3930⟩,⟨(R u82 Z997 82),(R u39 Z1960 39),(R (R Z3198 u61 61) u64 64),Z4021⟩⟩,⟨⟨(R u39 Z310 39),(R Z1229 u96 96),(R u112 Z2256 112),Z3620⟩,⟨Z550,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1764 39),(R (R Z2907 u119 119) u128 128),Z3953⟩,⟨Z1044,(R u112 Z2052 112),Z3324,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4089,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z2102,Z3463⟩,⟨(R Z377 u16 16),Z1282,Z2329,Z3716⟩,⟨Z631,(R u32 Z1514 32),(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,Z2965,Z3980⟩⟩,⟨⟨⟨Z146,Z4123,Z146,Z146⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3536⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),(R u112 Z2369 112),Z3787⟩,⟨Z663,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2762,Z3915⟩,⟨Z938,(R u34 Z1911 34),(R u127 (R u123 Z3056 123) 127),Z4003⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R u123 Z2216 123),Z3589⟩,⟨Z519,Z1423,(R u51 Z2499 51),Z3828⟩,⟨Z724,(R u98 Z1732 98),Z2804,Z3936⟩,⟨(R u82 Z1008 82),(R (R u39 Z1979 39) u55 55),Z3220,Z4027⟩⟩,⟨⟨Z317,Z1239,(R Z2273 u124 124),Z3637⟩,⟨Z557,Z1481,(R u51 Z2610 51),Z3864⟩,⟨(R u112 (R u80 Z810 80) 112),(R (R Z1798 u103 103) u115 115),Z2912,Z3958⟩,⟨Z1052,Z2056,Z3333,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
