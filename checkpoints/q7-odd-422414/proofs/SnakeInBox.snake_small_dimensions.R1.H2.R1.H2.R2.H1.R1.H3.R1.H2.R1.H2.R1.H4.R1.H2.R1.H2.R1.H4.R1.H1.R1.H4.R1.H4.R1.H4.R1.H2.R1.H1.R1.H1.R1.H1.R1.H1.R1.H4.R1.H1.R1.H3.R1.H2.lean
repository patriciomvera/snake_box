import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876022) (lf 90119) (lf 90119)) (lf 11879653513) (lf 15906611405) (lf 3129472)) (node (node (lf 1140973575) (lf 1876082) (lf 1140973575) (lf 1140973575)) (lf 3288719377) (lf 188022394601494) (lf 3473723)) (node (lf 188435) (lf 3825655833) (lf 139103322218653) (lf 3457387)) (node (lf 1318945) (lf 696397) (lf 132507057873101) (lf 138548666662936))) (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 6510207053) (lf 3514795)) (node (lf 113811198713999) (lf 1080961229026328744) (lf 15101272217) (lf 3342661)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 1859683) (lf 3195253)) (node (lf 123705863905425) (lf 5302181895) (lf 13577380161132188991536) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 16913031292) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 7718215763) (lf 3178789)) (node (lf 1204243) (lf 102266662445218) (lf 990912328639266970) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 1612345848116068390) (lf 3506559)) (node (lf 1482915) (lf 15638143177) (lf 13724904574675183108148) (lf 1335397))) (node (node (node (lf 11476885643) (lf 14630666330) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 5973385237) (lf 3178801)) (node (lf 14161240211) (lf 12416622741) (lf 53332555702301) (lf 3408225)) (node (lf 121506572181645) (lf 4094107697) (lf 1630361895557480490) (lf 9664610320)) (node (lf 88859811084653856798556166) (lf 120410416439435) (lf 68727329366077) (lf 119858445107246)))) (node (node (node (node (lf 1335431) (lf 933942) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 5302214727) (lf 1056881)) (node (node (lf 3154239499) (lf 16107044966) (lf 3154239499) (lf 3154239499)) (lf 3288670225) (lf 6510288981) (lf 3309885)) (node (lf 450583) (lf 12416622745) (lf 9298154428528259072156) (lf 3244397)) (node (lf 6509830173) (lf 1745091) (lf 139104396091597) (lf 10469425180))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 7584096335) (lf 3244303)) (node (lf 927820697673220230) (lf 32439284441139) (lf 51133398278219) (lf 3244363)) (node (lf 1946378259) (lf 103366643826858) (lf 827491) (lf 3252619)) (node (lf 1335331) (lf 113812943986823) (lf 16175169712) (lf 1335350))) (node (node (node (lf 900812294652502150) (lf 15369617486) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 6107586579) (lf 3309861)) (node (lf 3422740499) (lf 4094074931) (lf 120410617757850) (lf 3473751)) (node (lf 120407060603019) (lf 8389107757) (lf 13282128667113555558440) (lf 95667175669776)) (node (lf 1482925) (lf 50033081294923) (lf 16443416757) (lf 15704809578))) (node (node (node (lf 9887797121270329483274) (lf 15033221216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899384334) (lf 16443416787) (lf 3277107)) (node (lf 10182981059645284720658) (lf 9002857885867424759956) (lf 123709890977997) (lf 3408231)) (node (lf 8117288054694580748428) (lf 1441222253529727008) (lf 129758144315562) (lf 95667712540696)) (node (lf 3288670247) (lf 8634004080183119200394) (lf 14020102025498824900668) (lf 11677777966)))) (node (node (node (node (lf 1597579) (lf 119859250413626) (lf 1597579) (lf 1597579)) (lf 58827831877675) (lf 1504245711217672206) (lf 3227907)) (node (node (lf 5301723143) (lf 15704408170) (lf 5301723143) (lf 5301723143)) (lf 97318524526737) (lf 5973286937) (lf 3506497)) (node (lf 10134634630) (lf 33539064487979) (lf 6510321697) (lf 3375473)) (node (lf 270353) (lf 1745101) (lf 8855504637150434525356) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 1876163) (lf 13355835527) (lf 13355835527)) (lf 8633913991695816810658) (lf 6510190609) (lf 3244315)) (node (lf 88520417992841) (lf 32439284424723) (lf 1558296054712647754) (lf 3440975)) (node (lf 50031738724379) (lf 102816283967642) (lf 1876195) (lf 3375485)) (node (lf 811043) (lf 598087) (lf 63228563054643) (lf 1597603))) (node (node (node (lf 2885902347) (lf 13825359950) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 120410819158163) (lf 3162411)) (node (lf 5570453523) (lf 7852204085) (lf 68725987057755) (lf 3391835)) (node (lf 837755303000948874) (lf 139100906021045) (lf 132506789159081) (lf 113259361976336)) (node (lf 1368103) (lf 58829174300683) (lf 2007225) (lf 1335410))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 16443482325) (lf 3424567)) (node (lf 117110136316053) (lf 30239992635415) (lf 121510733455517) (lf 3178857)) (node (lf 2214813719) (lf 581699) (lf 62129722712141) (lf 113259898847256)) (node (lf 3288670217) (lf 6241755211) (lf 139104664527037) (lf 138550143057966)))) (node (node (node (node (lf 1105927) (lf 12483084346) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 113813011087502) (lf 3326211)) (node (node (lf 96216999387275) (lf 16912449650) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 123709622493337) (lf 3195205)) (node (lf 119307280490633) (lf 11584825526706189451290) (lf 15101296856) (lf 3424627)) (node (lf 6509830169) (lf 1630279) (lf 7584194665) (lf 10469818396))) (node (node (node (lf 84122371432583) (lf 16107724912) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 12396716473472877428808) (lf 3440927)) (node (lf 792713258540826760) (lf 92484965266054652776169490) (lf 121510733439179) (lf 3211601)) (node (lf 6107127819) (lf 4094124061) (lf 57731273482279) (lf 3383707)) (node (lf 1859747) (lf 860233) (lf 1666395090623021106) (lf 14631067738))) (node (node (node (lf 13624254603) (lf 15369715802) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 6241820755) (lf 3408175)) (node (lf 10403111059) (lf 12685058227) (lf 68725718605853) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 59930564976683) (lf 15369109520)) (node (lf 30239724199943) (lf 120410416455883) (lf 16443580601) (lf 102266258800686))) (node (node (node (lf 918828892453707914) (lf 15705350250) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218677297294) (lf 5973368855) (lf 3211577)) (node (lf 3691192343) (lf 1396146124410372118) (lf 139103322218709) (lf 3342697)) (node (lf 157232310468630) (lf 1630403) (lf 62129722466349) (lf 10201382936)) (node (lf 12416524455) (lf 630797) (lf 139104597409980) (lf 13825065014))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 835638) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 15906480269) (lf 8658067569)) (node (node (lf 3154255887) (lf 16912449637) (lf 3154255887) (lf 3154255887)) (lf 7583703087) (lf 188022394503190) (lf 3506491)) (node (lf 3691175955) (lf 3825639449) (lf 139103053717661) (lf 3506539)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 132507057873069) (lf 10469269532))) (node (node (node (lf 2617434119) (lf 13826023502) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 7583948877) (lf 3547567)) (node (lf 113811198697611) (lf 1080961229026328720) (lf 14564270233) (lf 3162439)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 63229100089443) (lf 3277173)) (node (lf 88521156264080) (lf 56630151012359) (lf 132507057856689) (lf 11677319203))) (node (node (node (lf 110512261243017) (lf 119860592590926) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 63228026200147) (lf 3195173)) (node (lf 1543675923) (lf 98968060313746) (lf 120960977617050) (lf 3359063)) (node (lf 102814874558611) (lf 4094074909) (lf 1612345298024710182) (lf 3539327)) (node (lf 1417385) (lf 14564270217) (lf 13724936101521842143284) (lf 835619))) (node (node (node (lf 13624369291) (lf 138553095848026) (lf 13624369291) (lf 13624369291)) (lf 25841409253391) (lf 7852499029) (lf 3211569)) (node (lf 14161436819) (lf 16443187381) (lf 68725987057693) (lf 3490145)) (node (lf 121508719730837) (lf 4094107681) (lf 130307900137643) (lf 138548129792016)) (node (lf 96218610196615) (lf 129206509461643) (lf 68727329235005) (lf 123156980039726)))) (node (node (node (node (lf 1597575) (lf 16912449590) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 5302214671) (lf 1056865)) (node (node (lf 5301723147) (lf 933990) (lf 5301723147) (lf 5301723147)) (lf 7583703081) (lf 5973385241) (lf 3350935)) (node (lf 3691175943) (lf 12416524441) (lf 9298167940976408625308) (lf 3309933)) (node (lf 2214797329) (lf 1679561) (lf 139104396091565) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 6510206993) (lf 3277077)) (node (lf 1187857) (lf 63225610018867) (lf 51133398278171) (lf 3342667)) (node (lf 1946378251) (lf 103366643826842) (lf 860261) (lf 3449251)) (node (lf 319523) (lf 109964519030918) (lf 16175136944) (lf 12482723875))) (node (node (node (lf 1812062219) (lf 13825261646) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 7718199315) (lf 3326245)) (node (lf 5570224147) (lf 7852171315) (lf 1810525) (lf 3490135)) (node (lf 120409073885339) (lf 8389107741) (lf 13282160193960214593576) (lf 9664118800)) (node (lf 1876141) (lf 58829979623499) (lf 1135041811574325428) (lf 16107044899))) (node (node (node (lf 86321394720907) (lf 128657893703776) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 14295916693) (lf 3309875)) (node (lf 86321931657363) (lf 31339772796967) (lf 139103322218715) (lf 3424615)) (node (lf 8117414157133615939732) (lf 1441222253529661472) (lf 129207784521898) (lf 10200989720)) (node (lf 3825541159) (lf 8634058123378647646346) (lf 14020102025498824769596) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 113813078204559) (lf 3260675)) (node (node (lf 43433863536647) (lf 138554169589866) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849709) (lf 53332287332377) (lf 3522881)) (node (lf 1253401) (lf 33539064487963) (lf 6510288929) (lf 3457393)) (node (lf 794657) (lf 1876173) (lf 9298226494919463764140) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 1597542) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 7584096329) (lf 3490077)) (node (lf 97317584773263) (lf 63225878470707) (lf 1558296054712647706) (lf 3457359)) (node (lf 3959644179) (lf 1548349) (lf 1908965) (lf 3391869)) (node (lf 1368227) (lf 5973286983) (lf 1666395641519816786) (lf 13825064995))) (node (node (node (lf 5033385995) (lf 138552290541646) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 116562394103954) (lf 3244331)) (node (lf 10134659219) (lf 4094074901) (lf 53332555816989) (lf 3440987)) (node (lf 981870491076804746) (lf 103916399599773) (lf 15638012073) (lf 119856431841296)) (node (lf 30239724216359) (lf 58829979607051) (lf 1908953) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 835685) (lf 112711552966797) (lf 112711552966797)) (lf 792729753094504590) (lf 14832803989) (lf 3473719)) (node (lf 954862087519248530) (lf 1396146674501828646) (lf 139103053766861) (lf 3211625)) (node (lf 2214813711) (lf 614467) (lf 62129722712109) (lf 119856968712216)) (node (lf 7046832169) (lf 7315497035) (lf 139104664395965) (lf 12482723894)))) (node (node (node (node (lf 1006706695) (lf 128655343566906) (lf 1006706695) (lf 1006706695)) (lf 90067113590792198824411146) (lf 13893189774) (lf 3350935)) (node (lf 113809185431691) (lf 132503030833297) (lf 14564368537) (lf 3227973)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 123709823844512) (lf 3473779)) (node (lf 88521223381137) (lf 5302198343) (lf 62129722695729) (lf 128653330300956))) (node (node (node (lf 110511187370119) (lf 933955) (lf 110511187370119) (lf 110511187370119)) (lf 3288703019) (lf 12396716463577138528272) (lf 3473695)) (node (lf 792721505079378060) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3244369)) (node (lf 6107389979) (lf 8389107771) (lf 57731273252903) (lf 3408255)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 2007157) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 14630568026) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 7852433491) (lf 3457327)) (node (lf 12013723795) (lf 12148170901) (lf 68725987057749) (lf 3244381)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 1630362445917470794) (lf 9664512016)) (node (lf 56628540203047) (lf 129206509478091) (lf 134155989614776) (lf 11677491246))) (node (node (node (lf 918828892453732493) (lf 16107044965) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 5973270551) (lf 3359035)) (node (lf 204823) (lf 1515577) (lf 123709890928797) (lf 3359083)) (node (lf 157232310468622) (lf 1663171) (lf 110016382146554406048989228) (lf 128653061865496)) (node (lf 11342766217) (lf 14832738507) (lf 139104597278908) (lf 14630469686))))) (node (node (node (node (node (lf 1138823) (lf 15704342582) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 1062970472097464460) (lf 8658067553)) (node (node (lf 5301739535) (lf 16913309820) (lf 5301739535) (lf 5301739535)) (lf 3288702993) (lf 188021991850006) (lf 3522875)) (node (lf 3691175943) (lf 3825541145) (lf 139103053652125) (lf 3539307)) (node (lf 2214830097) (lf 1646787) (lf 139104127639757) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 14630469699) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 6510207049) (lf 3383707)) (node (lf 113811198697607) (lf 1080961229026295952) (lf 1008925627771322520) (lf 3342663)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 123156108116112) (lf 6912794631) (lf 16175169768) (lf 11678277678))) (node (node (node (lf 756688309946753158) (lf 123159127523406) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315267629) (lf 63227623530515) (lf 3227941)) (node (lf 1812111379) (lf 1482805) (lf 120960977551514) (lf 3408215)) (node (lf 120407060603027) (lf 8389107765) (lf 1908841) (lf 85771570872336)) (node (lf 1482921) (lf 1044953874296258696) (lf 16980549845) (lf 1335398))) (node (node (node (lf 13624500363) (lf 15033213024) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 14564368595) (lf 3309873)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 121508719730829) (lf 3825606689) (lf 129758144512202) (lf 85772107743256)) (node (lf 92370185240710) (lf 129207314768011) (lf 68726792364093) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 13087752250) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 5302181903) (lf 3162371)) (node (node (lf 43433863536651) (lf 16912449638) (lf 43433863536651) (lf 43433863536651)) (lf 7583703057) (lf 6510288969) (lf 3375425)) (node (lf 10201784466) (lf 101716906541208) (lf 1843297) (lf 3342701)) (node (lf 270361) (lf 1745097) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 1876035) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 7583948817) (lf 3375385)) (node (lf 3288473615) (lf 63225878454323) (lf 51133398212635) (lf 3359055)) (node (lf 3959660571) (lf 103366643761306) (lf 893029) (lf 3187075)) (node (lf 352291) (lf 113263053914246) (lf 132506990739632) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 128656685744206) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 63228026183699) (lf 3162407)) (node (lf 3422773267) (lf 4094107701) (lf 53332555817045) (lf 3539287)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 16175145161) (lf 102264245534736)) (node (lf 1876149) (lf 58829979639883) (lf 2007273) (lf 16107462768))) (node (node (node (lf 112711552835723) (lf 131956428636256) (lf 112711552835723) (lf 112711552835723)) (lf 97318524510351) (lf 14832836821) (lf 3359031)) (node (lf 99516339658901) (lf 31339772796951) (lf 123709890977949) (lf 3457383)) (node (lf 8117414157133615939724) (lf 1441222253261226016) (lf 1941613) (lf 102264782405656)) (node (lf 7046766631) (lf 1679437) (lf 14020102025498287898684) (lf 131953073193006)))) (node (node (node (node (lf 1597587) (lf 12483076154) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 13893189830) (lf 3285391)) (node (node (lf 5301985295) (lf 16107061360) (lf 5301985295) (lf 5301985295)) (lf 97318524493969) (lf 53332287234073) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 33539064422427) (lf 12987084341976316444704) (lf 3482023)) (node (lf 2214830105) (lf 1876181) (lf 9298240007367613317292) (lf 10469810204))) (node (node (node (lf 13355901063) (lf 15705071722) (lf 13355901063) (lf 13355901063)) (lf 8633913990596238000266) (lf 6510157841) (lf 3359007)) (node (lf 97317584773261) (lf 63225610002451) (lf 1558296054712582170) (lf 3490127)) (node (lf 6107127827) (lf 4094124085) (lf 1941733) (lf 3416479)) (node (lf 1400995) (lf 7047028807) (lf 1666395641519816754) (lf 13825761358))) (node (node (node (lf 5033517067) (lf 123159932829786) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 1744981) (lf 3309867)) (node (lf 12013707411) (lf 7852236853) (lf 68725718605909) (lf 3473755)) (node (lf 1286173) (lf 139100906021037) (lf 1080992018976014504) (lf 123154966773776)) (node (lf 56628003282983) (lf 99739700883462732043010058) (lf 1908921) (lf 16912769148))) (node (node (node (lf 918820095555379338) (lf 1876070) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768688270) (lf 9003002018649834406036) (lf 3506487)) (node (lf 1237015) (lf 1396146674501828630) (lf 121510733389981) (lf 3260777)) (node (lf 2214780943) (lf 680003) (lf 68726792478797) (lf 123155503644696)) (node (lf 7046897705) (lf 761933) (lf 139104127525053) (lf 548918)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 13893157006) (lf 3449251)) (node (lf 96216999387271) (lf 132503030800529) (lf 15101272265) (lf 3260741)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 15101296800) (lf 3506547)) (node (lf 123705863938201) (lf 6912811079) (lf 7584194609) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 1597554) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 1728595) (lf 3490079)) (node (lf 792721505079378056) (lf 92487031319405306755432466) (lf 120410684874907) (lf 3162451)) (node (lf 50031738707987) (lf 68723570860085) (lf 1612345848116297798) (lf 3441023)) (node (lf 1384611) (lf 15638012103) (lf 68727329415253) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 128657491050586) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 6241853525) (lf 3506479)) (node (lf 14161207443) (lf 16443154611) (lf 53332555767837) (lf 3318163)) (node (lf 121506840682651) (lf 851282596235411612) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 56628003266567) (lf 129207314784459) (lf 2072701) (lf 13087653934))) (node (node (node (lf 1171471) (lf 16108003440) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 5570617367) (lf 3391803)) (node (lf 3691192343) (lf 3825655861) (lf 139103322218701) (lf 3391851)) (node (lf 157232310435854) (lf 1728707) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 15637749927) (lf 15906480331) (lf 139104060407996) (lf 15033172022))))) (node (node (node (node (node (lf 1204359) (lf 16107044918) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 1695823) (lf 1056893)) (node (node (lf 43433863553039) (lf 15704342630) (lf 43433863553039) (lf 43433863553039)) (lf 7583703085) (lf 1777753) (lf 3277117)) (node (lf 188423) (lf 11511025036863824265240) (lf 9298167940976811344076) (lf 3178861)) (node (lf 270365) (lf 1679555) (lf 139104127639725) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 14631329882) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 7583948873) (lf 3178765)) (node (lf 783705509597364358) (lf 1466419) (lf 1794139) (lf 3162443)) (node (lf 1269787) (lf 846779546229620890) (lf 125359560868002) (lf 3342709)) (node (lf 123156108083344) (lf 98531217785703672605851654) (lf 132506990739632) (lf 442403))) (node (node (node (lf 900812294115631238) (lf 13825253454) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 7718264915) (lf 3260709)) (node (lf 1812127763) (lf 3825639475) (lf 990912328639266970) (lf 3424599)) (node (lf 102814874558603) (lf 4094009373) (lf 62129454243881) (lf 10939924496)) (node (lf 1876137) (lf 1663051) (lf 16980549813) (lf 15704342563))) (node (node (node (lf 7453250302387237781643) (lf 15369764960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 14832804051) (lf 3162419)) (node (lf 46732801187861) (lf 16443220149) (lf 123709890978005) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1441222253529727024) (lf 129758144512170) (lf 10939990040)) (node (lf 1384489) (lf 8043708269824413548682) (lf 14020102025498824900700) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 58827026571307) (lf 43435743043599) (lf 3187075)) (node (node (lf 3154239495) (lf 131957099724906) (lf 3154239495) (lf 3154239495)) (lf 91882494582086001678942224) (lf 6510288921) (lf 3408193)) (node (lf 10201784454) (lf 1531963) (lf 6510321753) (lf 3285391)) (node (lf 6509830169) (lf 1876169) (lf 9298240007368016167116) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 1597541) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 7584096333) (lf 3522841)) (node (lf 79724190736521) (lf 63225475784723) (lf 50033349713947) (lf 3408207)) (node (lf 6107144219) (lf 846779546229620890) (lf 958565) (lf 3219847)) (node (lf 417827) (lf 1646665) (lf 64329148424243) (lf 1597475))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 102158438020455122562727954) (lf 3309863)) (node (lf 5570256915) (lf 3825639445) (lf 53332555817037) (lf 3359067)) (node (lf 120409073868939) (lf 103916399665309) (lf 16175145129) (lf 13087408144)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 2007257) (lf 933923))) (node (node (node (lf 95118293082253) (lf 15033319520) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 16443449557) (lf 3408183)) (node (lf 117108525703317) (lf 31339772698647) (lf 139103053766869) (lf 3506535)) (node (lf 8117414155484147122316) (lf 1597507) (lf 68727060930667) (lf 13087473688)) (node (lf 3825606697) (lf 630859) (lf 139104664527069) (lf 11677876270)))) (node (node (node (node (lf 873787397950750854) (lf 15369453626) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026554891) (lf 113813011087502) (lf 3293443)) (node (node (lf 81605370723237347941498886) (lf 138554572243056) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849705) (lf 15101272277) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 32439015923739) (lf 123709890961569) (lf 3391859)) (node (lf 6509830173) (lf 1026937276964864194) (lf 1974385) (lf 15369207836))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (lf 8633913991695749628042) (lf 7584096273) (lf 3408159)) (node (lf 720655664502898824) (lf 63225878437907) (lf 1558295504352788506) (lf 3178833)) (node (lf 3959644171) (lf 4094124077) (lf 2007269) (lf 3359103)) (node (lf 1466531) (lf 729161) (lf 1666395641519685682) (lf 14630469667))) (node (node (node (lf 9597722763) (lf 14630559834) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 5973385299) (lf 3359023)) (node (lf 14161191059) (lf 12416622771) (lf 68725718605901) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 1925227) (lf 9664503824)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 16443580633) (lf 11677384750))) (node (node (node (lf 918828891648401546) (lf 15704342629) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 5973368903) (lf 3522871)) (node (lf 1677910035) (lf 1396146674501730326) (lf 139103053766813) (lf 3309929)) (node (lf 1812127759) (lf 811075) (lf 68726792478765) (lf 15369175064)) (node (lf 11879653543) (lf 893005) (lf 139104597410012) (lf 1597494)))) (node (node (node (node (lf 2617368583) (lf 12483182650) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 113813011087502) (lf 3482023)) (node (lf 113809185431687) (lf 797232803100295312) (lf 123709622395033) (lf 3293509)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 15101264032) (lf 3178869)) (node (lf 123705863938193) (lf 6912860231) (lf 7584161841) (lf 10469916700))) (node (node (node (lf 110511187435657) (lf 16912449603) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 6107603027) (lf 3522847)) (node (lf 792721505079361672) (lf 102816485367955) (lf 120960977617098) (lf 3277139)) (node (lf 50031738707979) (lf 68723570860077) (lf 1612345848116297766) (lf 3473791)) (node (lf 1417379) (lf 13490512009) (lf 68727329415221) (lf 1876003))) (node (node (node (lf 13624270987) (lf 131956025983066) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 7852466261) (lf 3522863)) (node (lf 12013756563) (lf 12685090997) (lf 68725987057741) (lf 3375457)) (node (lf 121508719763613) (lf 1135011022027194524) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 56628540137479) (lf 129207314800843) (lf 68727329366109) (lf 113261375242286))) (node (node (node (lf 1140973579) (lf 933989) (lf 1140973579) (lf 1140973579)) (lf 3288719401) (lf 188022394601542) (lf 3440955)) (node (lf 3691175955) (lf 3825655849) (lf 123709890863261) (lf 3441003)) (node (lf 157231907782670) (lf 1859779) (lf 139104396091627) (lf 10201481240)) (node (lf 12416589993) (lf 13758980237) (lf 1139544861982818492) (lf 827446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3431ac7390c69 0x227602e841a9137 0xdaa44fc7390d19 0x4ec0bc48a19136) (w 0x2296050841a9147 0x1a42349c6230d25 0x1a4631e836d0c42 0x195a453c13b1025)) (q (w 0x1cdc30046578e72 0x1f420d48a98c4a 0x1b7c39c87369157 0x1ce433d48ad8c02) (w 0x1a7c36e86488cf7 0x187c37648af8376 0x12fa458c5430ddb 0xdfc2b248b387be))) (q (q (w 0xe6420a48b586f6 0x22e621b875c916f 0x131445dc05b0835 0xf6c20d48bd87c2) (w 0x18fe311863e917f 0x992460c22904f1 0xa0c1b648c383b6 0x231e3a08600918b)) (q (w 0x18ea464c63d0c42 0x107a465c65b0e2a 0x42445148cd8732 0x234619c879c919f) (w 0x5ea469c3990839 0x235e0c988d58276 0x1d5246cc21504cd 0x199a46dc1930322)))) (q (q (q (w 0xaec32086678e5a 0xcec1b342bb8376 0x63c07c817c91bb 0x92c12785f891bf) (w 0x238e33d868c91c3 0x1592472c57f0b49 0x128428f48e78afe 0x23ae1ab832a91d3)) (q (w 0x1aca371c6e50dc5 0x182c3ba46b38e2a 0x1ad637286b491db 0x1a3a30ec61d0ce1) (w 0x1b3a338c7330e6a 0x23c636f88ef8e72 0x19f2479c6210d05 0x23d631b867d8e6a))) (q (q (w 0x204a479c8f30dad 0x181c43848f78c16 0x23ee0ce88f98c16 0x5a47ec60b10a9) (w 0x1cc23dcc8270f72 0x210400b48ff91de 0x20ac00b49018faa 0x1eb400b47bd8f7a)) (q (w 0x1cf430047ad901a 0x13f427c83968e7b 0x13cc1ec84c49207 0x241e30f865a920b) (w 0x546008801502a1 0x24261bd837d097d 0x19b634687390cd9 0x18f417b86210ce9))))) (q (q (q (q (w 0x14d429b85f68ceb 0x1b1e39586c69217 0x243e241890d8c72 0x18e2361c7390d85) (w 0x1ea400b49118c3a 0x1c5439f47a98fee 0x9a432dc6010cb6 0x197e311865e9227)) (q (w 0x1cca48ac4f3072d 0x188431e49178e6a 0xaf430a86688c43 0x1a5c1c146158c8e) (w 0x22143ea81ce9233 0x6ec30d864a8fab 0xe0c16788ae8c37 0x192e39c86ac859f))) (q (q (w 0x1b14356c7350da1 0x246e4818518915f 0xeaa48ec6ed0d91 0xfec1cb491f86f2) (w 0x248628e841506f6 0x1ac2491c90f02f9 0x111c42d46b18e56 0xce43d049259116)) (q (w 0x227c39b49278676 0xd2c39bc60106d6 0x206419c8798913f 0x1e7c19c881e9253) (w 0x1e1c1a587f09257 0x1e6c1a58892925b 0x1a46348817c925f 0x1e963d287dd002d)))) (q (q (q (w 0x1ed641187b5002d 0x2152498c52310d5 0x9d2499c793025e 0x232c0be4935844e) (w 0x4b43cc48cb84d2 0x1b943a049379032 0x5f231ec63d0e83 0xf042d549399192)) (q (w 0x187e30f87129277 0x16aa37dc7390df5 0xa041b647138a8a 0x1c6639587188e73) (w 0x15b42d4467f8cfe 0x24fe0ff829e927b 0x10524a0c4370ea5 0x216a4a1c37906f6))) (q (q (w 0x164a4a2c7fb03b6 0xd420e49478a6a 0xb5c16f832a9293 0x2536396860c9297) (w 0x253e0dd80030c82 0x1c5a4a8c20f042e 0x9ec2d447178e6a 0x11e1e1804692a7)) (q (w 0xa4aac54f0b55 0x106a306c60f0c1a 0x92411a460f87c2 0x196639a865892af) (w 0x256613c895704ed 0x25640d981b504f1 0x238e471831e92b3 0x150a311c6230d09)))))) (q (q (q (q (q (w 0x14c4293468583b6 0x18c2b5495b8372 0x17c2b5495d80c2 0x10dc427495f80ba) (w 0x258e2bf856692c3 0x17ea4b2c5bb0bed 0x15fc2fb49678666 0x2456277891492d3)) (q (w 0x15b44b2496b897e 0x534261496d8b66 0x25c61f084c892df 0x1a044b9c7150e01) (w 0x17f417385f68d03 0x93c129827492eb 0x92c128827492ef 0x25de4bb85fd12f3))) (q (q (w 0xc724bdc1f704e9 0x1a0418f497d8566 0x1cd437e46818abe 0x114a4c0c66f12ff) (w 0x148c2b0498388d2 0x261e311831a930b 0x156a32cc6590df9 0x9ec2d546fd8ada)) (q (w 0xdec1be84c89313 0x1af639686bc9317 0x1a9a4c6c5450a79 0xf5434b86a78e5a) (w 0x13ac28c498f8706 0x264e1ef84c89323 0xa0c3f682810ebd 0x15bc2f6499584b6)))) (q (q (q (w 0x1cae39586ea932f 0x12fa4ccc4e9072d 0x11b41cb499b89d2 0x267e24e8396933b) (w 0xa8a4d0c4e71331 0x156a151c2a50386 0x25cc2af42a592da 0x1dbc3b3801692db)) (q (w 0x189439885ec8ecf 0xc4a686968c4b 0xac44a746978706 0x6f400b494d8552) (w 0x268e23785f6837b 0x26962f982e706bd 0x1060e38041072d 0x1d2a4d3c3df0829))) (q (q (w 0x6ea4d4c7d70106 0xfec26146158c2a 0x3ec0bc49ab8992 0x26be39a8636935b) (w 0x1cea456c8ad0a29 0x180425889b18d5a 0x26d630284d11367 0xf261e483cf0d2d)) (q (w 0xfa21e7c8f5063d 0x26de26184bf00c6 0x26e617a891102f9 0x26ee303834b06d1) (w 0x16e22c9c4010b25 0x1b3a4dec561062e 0x156a312c4b10c4a 0x26bc36846cf8ade))))) (q (q (q (q (w 0x112421f8696935f 0x127c24c8396887f 0x267e24b899e8933 0x26fe1e6812f0969) (w 0x16ac2d282530b25 0x1c0438a86d49383 0xca236ac5610962 0x5e2380c2dd05ce)) (q (w 0x134425a4715825a 0x25ee4bd82789387 0x5ea45dc0631175 0x1aaa31ec6010c7a) (w 0xc1eb86190d16 0xf6c2c285648d57 0x271e4648178938b 0x24e2488c91105e9))) (q (q (w 0x1f420c49c9810a 0x1204486817c9397 0x243e4878178939b 0x1d0630087410d95) (w 0x232445149cf8906 0x274e39d860093a3 0x1e1a4eac4e31159 0x134c3f889d786ae)) (q (w 0x1cd44e949d989a2 0x22b24edc5e70e66 0x1cd439d49dd89a2 0x1a841c147338e66) (w 0x277e08489ce8d43 0x106a338c6710bd9 0x1b9436549e18136 0x180439985ec93c7)))) (q (q (q (w 0x27960d0851e8e67 0xc844f3c6230e85 0x1a5433b49e98c02 0x180417a87430cef) (w 0x27b60cc88ac93d7 0x27be20d80310829 0x27c620e839913bd 0x14624f9c1810a39)) (q (w 0x27bc1d549f5890e 0x4240bc43ab882a 0x27e6200851893ef 0xeaa34dc69b0705) (w 0x42424049fb878e 0xe5c1ed83aa93fb 0x266e1ee899a93ff 0x128424180fb0ed1))) (q (q (w 0x4ec25a4a01890e 0x1a7e34f83829407 0x1802502c1890a29 0x7b42a5473f8e7e) (w 0x1f62503c53d0a86 0x275e09d812f13ae 0x132236bc6e50dad 0x279c3004a09829e)) (q (w 0x1694377898c93cf 0xbd2365c6cb0dca 0x1941f3498d8212 0xc72505c5670aca) (w 0x1ac437549e793ce 0x18044d884b28d63 0x1b4409784b28dd7 0x1b46300873b0e6a))))))) (q (q (q (q (q (q (w 0xdb239ac08502f5 0xdfc4ad473b8602 0x172e29b85ca92b7 0xb0a1d6c3790759) (w 0x6d411742c3836e 0x8c60da8230845f 0x8ca11ac1b50469 0xdec1f34233836a)) (q (w 0x114e1be845287cf 0xb020f2c1b303c9 0x6d411b42c1836e 0xfae1bd83ea846f) (w 0xfa22c8c5350b21 0x14cc2aa43e986f6 0x165629a85948aab 0x260a2c7c5350b1d))) (q (q (w 0x6e4293498386fa 0x255e0da89568a4f 0xf5a10ec1ad0439 0xdcc1ea43d786e6) (w 0x87e0d6821e87ab 0x152a2a4c52b0a91 0x14bc2e1454b8a56 0x170629785c08b87)) (q (w 0xae215ec1af0579 0x14b42be42b9835e 0x15ee296857a8afb 0x86a227c375089d) (w 0x6ac0f0421b835a 0xe9e1b883a683c3 0xaea292c1b10a49 0xdcc35542bb835e)))) (q (q (q (w 0x25460d689508d57 0x10fa1e4c3730791 0xe2c490443f86ea 0x227e303889e9243) (w 0xa30bc6170005 0x184400146198c32 0xe30980028c23 0x6ea309c6410375)) (q (w 0x19140dd46418c86 0x191632381ba8c87 0xe0a0ddc6490375 0x1a741c146478d32) (w 0x18063a186008707 0x18ba319c6e50c65 0x1cb4373462f8d2a 0x1a5639686a28c93))) (q (q (w 0x1942326c72d0c99 0x1cbc39046518e5a 0x190639786408d33 0x1842323c72f0c8d) (w 0x1ca432146118e52 0x1a6e394869a8c87 0xa34ec70f0de9 0x1c3c32240038e1e)) (q (w 0xe0e38783828c8b 0x1a7a30bc6dd0c2d 0x1a2c30c469f8dba 0x6ce0d980168c33) (w 0x5a0e0c1c1002d 0x6a400b41b98372 0x6d60da80168353 0x5a0dbc1b7002d))))) (q (q (q (q (w 0x1f0400b41bf837e 0x1a8e3e280168d17 0x5a36ec7d1002d 0x1e1400b46e58f9a) (w 0x1bd63e480168dcf 0x73a00bc747002d 0x3c0e740098012 0x4e00981ce801f)) (q (w 0x14920e7c7b1039d 0x149a292c52906ee 0xdfc0dc452786fe 0x6a63d781a88373) (w 0x73a345c82f0d15 0x20cc35141cf9062 0x1b7641e86dc8d47 0x1b9a372c8390dc9))) (q (q (w 0x20d437a46e78f1a 0x5e3a780168deb 0x2772387c60711b9 0xe4c49047218c0a) (w 0x1cb648e853c8e53 0x12dc24281770821 0x1cfc35686c70d66 0x6da397c9d30e7a)) (q (w 0xda23a1c00f0012 0xf344d947478672 0x1ec620085a88f0b 0x8ca030c0610465) (w 0x1f06198832b0496 0x1a323e2c00d01c2 0x185c33547c99152 0x1d0407d84808f9b)))) (q (q (q (w 0x20c61ec83aa8fa3 0x12da46ec12f13ed 0x17c1f5491d915e 0x251a490c41d082a) (w 0x26c62d285ab04a6 0x1fb436789730e7d 0x9542c849b38fd6 0x40430c49dd8bf6)) (q (w 0x283e0be8a0d820e 0x106a508c3490c35 0x23fc25a4a13878e 0xd0426c81310bda) (w 0xe841cd869691ff 0x285e26c89be942b 0x1472338c67106d5 0x8ca50cc4ff033e))) (q (q (w 0x1f241b64a1b80ba 0x4c00487a4943b 0x1f40bd4a1f801e 0x288e09789ac9443) (w 0x1fac3f6856f0e65 0x289e02a83d4944b 0x49c514c43d0985 0x278c07d89ad0902)) (q (w 0x14740c088c70c42 0x1da42748519090e 0x11341e44a2b8942 0x1b4622386d0945b) (w 0x1f8427d87870996 0x1f743f3839709ce 0x1b5c3774a2f8fde 0xe7c29e84b11463)))))) (q (q (q (q (q (w 0x1f241b44a33879a 0x28d64d784b28f93 0x245c13d893d0bd9 0x28de49689d3113e) (w 0x17c002891f0839 0xeac51dc3eb1473 0x28fe2d785ea947b 0x17ea517ca2f0a31)) (q (w 0xd5c2fd446988d2 0x290e12785949483 0x1202522c5650ad6 0xbc0d94a4781fa) (w 0x292e19987c89493 0x1bda526c5bb0b65 0x186437c4a4f8d3e 0x156c4b986c894a3))) (q (q (w 0xf341cf852308fe 0x27bc3d24a53888e 0x26b252ac4bd1176 0x3ec49c4a578316) (w 0xe5c24b8a2e94b3 0xe9a517c7dd0fce 0x17da352c6190d4a 0x296e2e289dd93ba)) (q (w 0x12fa52ec5c50bed 0x291252fc43d078e 0x49c4fb4a6187be 0x4bc26c84b294c7) (w 0x299e17385fc94cb 0x287a534c3fb0ac9 0x27642fe4a1f8fce 0x24434b49d98996)))) (q (q (q (w 0x140c282839694d7 0x16a412885fc8a07 0x29be30d870c94db 0x12da4d1c46d1345) (w 0x4ec25b4a71937a 0x17ac123857a94e7 0xef42d24a758bce 0x120c00e841094ef)) (q (w 0x32c2274a798742 0xfa253dc47f0906 0xbb415c4a7d87fa 0x1a6c36d84e494ff) (w 0x16041ee856489cb 0x2a0630d86f88db7 0x29d634f870b14e9 0x52c3c384e31409))) (q (q (w 0x2a0e0458696940b 0xcc419682d90585 0x2a1e1e088e4950b 0x114a0a3c1470659) (w 0x266c544c4c501c2 0x266e1c884e907ba 0x273a545c33b0e6d 0x11fa546c39f01fa)) (q (w 0x38c3e24a8f873e 0x1652548c4530f8b 0x2a4e2b58565044a 0x12fa368c6d10fc1) (w 0x2a561fe8a899512 0x38454bc3e90989 0x2a664db8453001a 0x282e2bf895b1415))))) (q (q (q (q (w 0x48c09280d301e5 0x2a6e17d836881e7 0x13c627a84f1072d 0x15942b584011485) (w 0x190c329821c9487 0x1e1c51b87f0953b 0x2a7e2c485f6946f 0x131421e83c70549)) (q (w 0x16042d242a58986 0x112c08084849543 0x2a962a683969547 0x110421284211505) (w 0x29e4551847f0822 0x126c1cb4a83873e 0x22c5354aa78946 0x2a8c54184110912))) (q (q (w 0x29ae2108425073e 0x24e2541c2fb06d9 0x29ac241840b0a26 0x1f943eb8109073e) (w 0x1b1c3f787a30fb6 0x1fa439f86b30e7a 0xcec1b445138fc6 0x2aa619d836a94d7)) (q (w 0x17ea555c39f140d 0xb0a556c5c706a2 0x2abe194832d01be 0x17b2558c5190a25) (w 0x1cc41a5889f0b3a 0x147c3f681811152 0x147c0c08a369567 0x1e1c26587f11566)))) (q (q (q (w 0x144c3f08ab109da 0x184c328821a946f 0x1cf438c85b29563 0x144c4c88a369567) (w 0x2143484a378fc2 0x1f9c515899e956b 0x144c51b87e10fba 0x28ae0ff85aa8a27)) (q (w 0x28de2d28583143e 0x172a55bc5450a81 0xd6c2fe42e785ce 0x92414f4ab98b0e) (w 0xe341c88a2e9577 0x278c0848484957b 0x1fa43eb839f118e 0x144e3f78513088e))) (q (q (w 0x186255fc4cb0a31 0x1f645388219089a 0x133c26689d90d42 0x15843d187db0fca) (w 0x28b2538c55b0ada 0x2ae43c34a2d8886 0x2a3a55cc4cb09a6 0x2b0e3a08ac1888e)) (q (w 0x12843b484470fa1 0x2b1612a85fa8fa3 0x12fa563c0f902f1 0x17e2564c40107fa) (w 0xf1c45b4acb8b16 0x111c4da847f116f 0x11fc45b84b0959b 0x2a22361c6c311de)))))))) (q (q (q (q (q (q (q (w 0x22de5308a430722 0x1b5c24081710965 0x278c5664a4393c6 0x1544c74acd918e) (w 0x144c56687de959f 0x20c41cb4acd890e 0x63c3b484a30936 0x1f7c3f387dd115a)) (q (w 0xeaa568c4870a26 0x22ca569c4150776 0x2b443f04ad588ca 0x1fbc3f187f1159a) (w 0x231c52188ac959b 0x1fbc3f18a43888e 0xf645444ad1890e 0x126c48a839715af))) (q (q (w 0x121c4f64ad98946 0x2b443f08ad90ed2 0x144c3ef87e70fba 0x5ea4f6cacd0fc6) (w 0x10f42648acd824e 0x106c1cc807d08fe 0x93c1174ad1882a 0xa3c320866295b3)) (q (w 0x27c04d87a48cc7 0x246435383d695b7 0x170a56ec3ef07af 0x2b7e2d985b90596) (w 0x1234244805315b9 0x23bc36184b10966 0x291e2478a468d87 0x2b5a52dca5b072d)))) (q (q (q (w 0x29741cb4ad78722 0x167c1b64a5d922a 0x2b7617d88a90d1a 0x12cc029842f07ad) (w 0x5ec0958a0e95c3 0x2b9623c817c95c7 0x19c245bc3df116d 0x2b842584671925a)) (q (w 0x290c356848d0912 0x1f6c3f287ed13a6 0x176a570c4470a26 0xdb42f382fb0b76) (w 0x9ec361868d0e62 0x15942a6856d0b56 0x1f6c3f287dd0756 0x1b0e2ab85130fbe))) (q (q (w 0x29d413d85e106d5 0x165c2b683f70b52 0xd401581208bc3 0x49c5104a75923e) (w 0x158c573c32d1443 0x2ba619d87d90666 0xa7c17482bf15b5 0x159c2d48225143e)) (q (w 0x3bc53a841d15d2 0x17342a6854f072e 0x1f9c29387dd0baa 0xcec3ec833307b6) (w 0x176c1848a3685d3 0x179c49682e90b76 0x123424485e10c4a 0x1cc452385150ed2))))) (q (q (q (q (w 0x1a4c31f86c70dc2 0x1b6436986ad11de 0x1f9436183c70962 0x149c28987df0fb6) (w 0x2b8422387d70fce 0x287a174c7f10aae 0x23842fc822f06a2 0x159c2e6854f07c6)) (q (w 0xba42bf88e50aca 0x144c3ef8ae10326 0xba62ab87e70a4e 0x18341d2810b0909) (w 0xad41e583d31232 0x123424485b90962 0x290c36387190d5a 0x1fac291873d13a6))) (q (q (w 0x1f6c3f2844705d2 0xba63eb87e90f46 0xd3c51b85cb0bb5 0xcac2fa8a610a16) (w 0x8bc0a684c901c6 0xef402e87a51512 0x106c4f7838b071a 0x93c3ee83ab082a)) (q (w 0x142e1ef856b0aca 0x1f7a2f0c4f10989 0x1f9c29385130a16 0x1fbc4f682e90fc2) (w 0x29342ed450b8fc6 0x1b1c5688add15ca 0x180431f873d0e32 0x144c3ef841b00fa)))) (q (q (q (w 0x11dc3918ade8a4f 0x1664244853d0706 0x149c29e46c38a2a 0x10541cc83bd0326) (w 0x144c3ef87dd0756 0x149e39e872b0fd2 0x29741d781930d85 0x156c3f8856d0ae2)) (q (w 0x149c1e383d91366 0x1f943f387dd0fda 0x148c28987df0fb6 0x25fc39e87190e56) (w 0x1fa445486df13a6 0x2a0a293c7ef0fd6 0x9ec3c385db032e 0x16ac4d884f70bde))) (q (q (w 0xe342a68a771512 0x1f741d584150716 0x16fc15585b48d87 0x1fc42ba869f0376) (w 0x29740eb839d08aa 0x153429f853d072e 0x15b411f85a50a8a 0xf1c1ec855b0ac2)) (q (w 0x1f9c3ee85270d86 0x1f7c3d187db0fca 0x1c6439585230a26 0x1a4c4e9897f0e7a) (w 0x1fbc3f587e90c02 0x1f5c17487e10a16 0xba63f787e313da 0xf8c285c89d0ad5)))))) (q (q (q (q (q (w 0x1b0e2368ad48a4f 0x1314369c0e114a9 0x186a370c3df1166 0x5f23d2c2870516) (w 0xb1c15d489d8212 0x24b61cc853c8577 0x27b634f87250b81 0xe9a50fc07d0839)) (q (w 0xfec4ce4a378042 0xb5422f89ec9487 0x29361de8414948f 0x179e2f68a470bcd) (w 0x26c2523c3fd0b49 0x2a0e1cb8a558a9a 0xe5a56ac0cd0c19 0x2b762bf8a871346))) (q (q (w 0x16a2523ca471361 0x19a415c4ae18afe 0x2ba615385b895cb 0x25fc2ae8433159d) (w 0x1f9429189d31366 0x1fb42b785130fb6 0x28dc49c4acf8fd6 0x28de39e86c70906)) (q (w 0x4dc2af804f02f5 0x283451b4aeb8432 0x10cc35089190d2a 0x283626f84db0a1e) (w 0x1f8451bc4cb0dc1 0x1f7c3f182e909a2 0x28145144aed8a26 0x1a541d387d908fe)))) (q (q (q (w 0x283448c800115d6 0x1e8c3ed87e50866 0x1f8426f84db0996 0x144c3f182e909a2) (w 0x188445486df0ade 0x274c4bf88c713c6 0x1b843f58acf0a1e 0x132c28987df0fda)) (q (w 0x13443f084df09b6 0x1fc43f787e305d2 0x1f7c51b82e88003 0xee448c43a78a26) (w 0x11f4026853d0c1a 0x49c4e3817b020e 0x16cc068843d0986 0x15842ad85df0b6a))) (q (q (w 0x1c5c3958ad1078e 0x1cf431089e312fe 0x1fa429188c713a6 0x132c3d187db0fca) (w 0x13443f084df09b6 0x144c3ef87e305d2 0x1fbc3f88aed0fd6 0x271c0258ad481a3)) (q (w 0x11ec1d285b91272 0x1c5c3958a0708ee 0x1fa429189d30e7a 0x123448c869f0dee) (w 0x165c57687eb01a2 0x1e8c3ed87e50002 0x1f8c17484df09b6 0x1582000c7f10fde))))) (q (q (q (q (w 0x237c3eb40d18432 0x3ac0cd816a88f7 0x11ec0bd876913ae 0xf8c117447b80fa) (w 0x2ae44ec85650ace 0x2b3423d46958afe 0xdaa23dc07d15b6 0x278c38e46e18666)) (q (w 0x275e2dd85b691bf 0x12dc06381390c31 0x1a8423d8419078e 0x10cc3a480250732) (w 0x1b5c21b848108fe 0x1fb4463862113c6 0x1f6c3f2895b0d2a 0x132c28987df0f46))) (q (q (w 0x1e1c26684cf0002 0x111c3f182e909a6 0x186220cc7e10fde 0x3243508a7107a6) (w 0x11fc2dc8025073a 0x1b5c4bf87170902 0x148c46389d313c6 0x1f9420c87eb0fd2)) (q (w 0x133c00087a30fb6 0x111c3f182e9099a 0x1f8c28787e10fde 0xe9e1d3841985d2) (w 0x15142cc85a50fd9 0x10742b683990a7a 0x25fc3958a210ab6 0x231c4e9873d0c42)))) (q (q (q (w 0x22cc1e387eb0a46 0xba426584bf0986 0x1fa420c85130fbe 0x1b4c152447b8fde) (w 0x148c4e9897f0e2e 0x132c23d83a70fd6 0x1f7c20c800105d2 0x63f787e90a26)) (q (w 0xf6448286d3097d 0x10661d4841c874f 0x1f8c17485110001 0xba622384808003) (w 0x11fa23dc447096d 0x63452c4599888e 0xeec3b4841d00fa 0x147c50c8a2f0932))) (q (q (w 0x1f743f385130fbe 0x280234ac001033e 0x420e83990e82 0x2732369c5130fbe) (w 0x29623d1c0fb088e 0x1da436987db80fa 0x3ec1cc89228da7 0x1f744cf83d9082a)) (q (w 0x1b4a3f2c4870fce 0x146428e8181033a 0x29643b448b38002 0xeec20e807d0932) (w 0x22cc27f8a2f0a3e 0x1f9c28987df0002 0x12643b4818b0fba 0x1d243ee87e70a3e))))))) (q (q (q (q (q (q (w 0x445984ff0d2a 0x12c445784848d2b 0x1d2422387ee8e93 0x10741e3839901f6) (w 0x1da428987df0836 0x6040ce87690fb6 0x132c27687e10d2a 0x166234ac0011166)) (q (w 0x142439483990e82 0x2af428f851d090e 0x1f8428987df0002 0x128436947418d2a) (w 0x1b4e3a081810002 0xeaa3a0c8f3063d 0x14243edc3fb0716 0x1f7455e86d30a32))) (q (q (w 0x1a5400085130fbe 0x4274899e8da7 0x22ce36987dd0fce 0x1da420d807d0fc9) (w 0x44cf84a107b2 0x1f743f385130fbe 0x4459851d0302 0x2b9c20d47e58da6)) (q (w 0x15743ec83c70416 0x148c19983411366 0x22dc3f58a250ade 0x18044e9863f12fe) (w 0x1a543c387e912b6 0x14643f684cb0302 0x428987df0a3e 0x1f663f886d30fca)))) (q (q (q (w 0x16ac2b6827b0ce1 0x1f643f8854d0b4a 0x60426584e9145e 0x1b4c3f2851f0a32) (w 0xbda338c6950002 0x19c43f7469581fa 0x267c2748a888ce3 0x121c3e880008da7)) (q (w 0x24823e8c7ef0fc2 0x1f661c583bb150e 0x1e1c3f784cb0da1 0x43e885190a02) (w 0x60452c46d18ce2 0x107403e84990ed2 0x14641d38a2f0776 0x19c436884eb0a3a))) (q (q (w 0x144c3ef87dd0fce 0x171c2fd40018002 0x144e30587e2874f 0x19c600086070fe1) (w 0x240a368c6090001 0x1e1e28f851d093a 0x175c28b85850bed 0x3e44dc47d1933e)) (q (w 0x1b4636887ec8fcb 0xe7c56085230e59 0x15143e887e90fd6 0x267c2c487ef0b4a) (w 0x1f463f387dd090e 0x111c3b480fb0e91 0x24fc1cf87ef0342 0x17bc1e685db0fd2))))) (q (q (q (q (w 0x16942d587eb0b16 0x132c481854d11ca 0x1f743c387d10a32 0x144c3ef87e10fce) (w 0x144e36886710002 0x1d22368c623063d 0x19dc17b47d1878e 0xe5c20085a48fbf)) (q (w 0x1fae30580008fd3 0x16242d285d70bed 0x240c30487ed0fe3 0x1f9c3ee849d133e) (w 0x19c43f587e30002 0x106c07d87d09167 0x68405984470ed2 0xe642ed893f0fde))) (q (q (w 0x16ac490858b0bde 0x1fb42a688e50b4a 0x144c28f87e10c12 0x1f743f389030996) (w 0x4459851909fa 0x144e3f587e30ce2 0x1da61cb8465136d 0x19c23e8c0e308a5)) (q (w 0x182c3f1851909d6 0x645985130002 0x1a82289c20b0ab9 0x4c42594671885e) (w 0x1f8621587f88fbb 0x1f8e3098651043d 0x1fe23f3c4370e95 0x118416747eb8852)))) (q (q (q (w 0x55c0f7824307f2 0x10ac3a5415982b2 0xfe61148330859f 0x201a230c7eb100d) (w 0x18623f3c7fd0fce 0x17aa3f6c133026e 0x22ce1a2836905a2 0x23ce13e827f0c25)) (q (w 0x26ce09a81390c2d 0x276627f84fb072d 0xfdc2be4a018a32 0x9f413f81ba940b) (w 0x28861ed88a4941b 0x289619682d90661 0x2004009800f0f51 0x28be0a5832c9453))) (q (q (w 0x28a251bc3c71395 0x8a41964a298012 0x25ec0f2827894b3 0x2a1e16c85fa94e3) (w 0x9e255cc04f0d55 0x11b44cc4abd806e 0x131407084be9333 0x248e07d892281c3)) (q (w 0x130a550caa1133d 0x12c2567c46d08ca 0x2b02478c51511e2 0xf9a48ec447123a) (w 0x2b462b5856707fa 0x1262514c8011451 0x182c4634ad59432 0x2b9e1de83aa95b7)))))) (q (q (q (q (q (w 0xca2575c1fd03c9 0x5ea576c32d01be 0x24542614aef825e 0x2bce16e82c295e3) (w 0x21c2321c6430d51 0x238c1b546a98d9e 0x6de06d81b695eb 0x253a216c42d0ea9)) (q (w 0x89c5424af7847a 0x6d40d9827895f3 0x15ac56c856495f7 0x196632c855e95b3) (w 0x253a57ec3df0ad5 0x16da0eac1dd03aa 0x1c5c2db4aff8566 0x2c0e32f82649603))) (q (q (w 0x1cea582c2b305e5 0x14a44a7473b8506 0x169443e437786ee 0xb9a583c5330a6a) (w 0x80409042e78be6 0x2c2649d83968be7 0x1312585c4530991 0x2826504845308ce)) (q (w 0x21a2586c46708a5 0x11a45784b0f83b6 0x11a64c5838d09de 0xaa6154833d0635) (w 0xcf632386b90871 0x247a21cc52310b9 0xeec48f4b11877a 0x2c5629185b49627)))) (q (q (q (w 0x15aa58bc54d0b49 0x1d4258cc56707fa 0x9aa58dc0950106 0x25449c465b8cb6) (w 0x244e0ed8912963b 0x2fa587cb0f0ff9 0x10a44444b1f80e2 0x203c096878e9643)) (q (w 0x2074096879c9647 0x2c9e2718514964b 0x26e2594c5830acd 0x182444b49b98212) (w 0x147c0ae85089657 0xe7c208415d8a32 0x1802596c84f1112 0x2cbe19d8987930e))) (q (q (w 0x86e10d86170ca9 0x220400780090db9 0x3c00487ac9663 0x6cc1384b33902e) (w 0x73c0078009036a 0x9c402d8a48966b 0x4c599405b84ea 0x2cce214880e9493)) (q (w 0x2cd259bcaed00b5 0x2cdc1964b358026 0x132259cc221166f 0xb7c1944b3b81c6) (w 0x7fc0fc8270967b 0x2d061aa8aae967f 0x159a562cac50bed 0x2d161118b438b0e))))) (q (q (q (q (w 0x25e611089790659 0x258259ec2d71679 0x10dc3a649618856 0x10a442f4b47903a) (w 0x134c3c54b499086 0x10a43af4b4b9026 0x13244d583e8969b 0x2d3e1cf87f887d3)) (q (w 0x1d2a5a8c5231005 0x10042c84b53810e 0x2d5e15f832696ab 0x15aa568c22915a1) (w 0x10b44364b598452 0x10ac436442d908a 0x25845a6875096b7 0xe34284442d885a))) (q (q (w 0x2d542fd45098716 0x2d3617187518bf2 0xa540f1809d04dd 0xb4019827683c7) (w 0x2d760c0851e96ab 0x4725afc1ff0b4d 0xd5c5174b61807e 0xb1c0648a7e945f)) (q (w 0x15fc533896894ff 0x16b62a685ac94cf 0x2d8e2e383510bf1 0x18659e80611295) (w 0x16aa23bc477140d 0x15fc2fc4b65852e 0x2da60d1851e96cf 0x130a5b5c3cd0969)))) (q (q (q (w 0x1ac429e4b6d8296 0x2dbe1ac85fa8d63 0x19ec133804b063d 0x157232bc2150cae) (w 0x22c439f4b71842a 0x111c3a448b18a46 0x2dce1e688928e93 0x2dd6435848f0ef5)) (q (w 0x2dde3bf848f10dd 0x2de613b805d04e1 0x16e25bdc4990a3d 0x237e22382e911be) (w 0x7f610181fd04ed 0x2df61c583eb0835 0x6da563c183158d 0x2dfe195832d044e))) (q (q (w 0x14725c0c05900f1 0x13fc5bd4b8389da 0x2e1e0768124970b 0x2e1a5c4c0950ff1) (w 0xb9a5c3caa70612 0x14d42c942e788e2 0x2e2e01b81e48b27 0x2aa2521c37b1485)) (q (w 0x4c3a14aa98c0e 0x265e30189968e87 0xdda511c1831445 0xde457343778362) (w 0x1ca61c8872895cf 0x27b24dbc909136d 0xdcc1eb49ed8a5e 0x86e0d6821a86e7))))))))) (q (q (q (q (q (q (q (q (w 0x2e1a1ebc39508d1 0xe2c4184469839a 0x282e1c28a0a9063 0x752459c6071165) (w 0x242454c41d58356 0x1b4e24b86d29533 0x4360868007021d 0x15942b3806507cd)) (q (w 0x1d0e0e78742821f 0x1cea57cc00d15f1 0xe2c505473b8c12 0x2a2e3038a8a9417) (w 0x1cda597c607165d 0x93c2c84b878672 0x18443148096971b 0x18c25d83ea812f))) (q (q (w 0x292640b8a488c53 0x130a5c7c2990b55 0x148c29f4b918996 0x2e561ef841a9727) (w 0x8d201bc03715d5 0x2e5e1388b79049e 0x9da5ccc39f0a81 0x169a5cdc07d03a2)) (q (w 0x22325cec5330a6a 0x247a5cfc853073e 0x19420d4ba196fa 0x2e96050841c9747) (w 0x159c2b28065045d 0x15265408548974f 0x16525d4c0a51291 0x2bea5d5c5671632)))) (q (q (q (w 0xba442a4afb8026 0x15825d7c86f175b 0xf7c4f74bb1879a 0x2ed62c585a89767) (w 0x1e2573cae70829 0x28405c40798806 0x2ee62c585fc976f 0x9625ddc4470b65)) (q (w 0x8a42b3407580ea 0x3c00981b8977b 0x2ac25dfc5310012 0x19143434bc1847a) (w 0xcb403181528d0f 0x29342aa406395da 0x2b4c1bc8414949b 0x2f0e136841a95a7))) (q (q (w 0x2cee0a68b3b0655 0xdfc1bd83871525 0x4ac09486189527 0x2f1e0a584c4978b) (w 0x56a5e4c29904e9 0x7245a6406980d2 0x18e25d8062969b 0x2f2e5d582530acd)) (q (w 0x13225e6c4471465 0x10f45c84bcf878e 0x2f4602e8ba29723 0xeaa5e9c14d00b5) (w 0x2f561ef89a706f2 0xb9e17385170bb5 0xcaa28bc2b305e9 0x1ad42084bd786a2))))) (q (q (q (q (w 0x4c3b34bd9918e 0x1ddc0048777001e 0x3c00486f48ecf 0x2bb25edc8790026) (w 0x240da4bdd8442 0x243da4bdf8026 0x2f864248013001e 0x2f8e42581db0ff1)) (q (w 0x2f325f2c12d0f21 0x196446c4bcd8a46 0x14d42d24659842a 0x8543404be78a66) (w 0x21141e688548d03 0x2f9609d8be497d3 0xbca2ecc5d90bf1 0x148c0ed8b711302))) (q (q (w 0x116c52749818566 0xed40f9854b07e6 0x150c2b085b90b6a 0x8544c082650a7e) (w 0x25cc37689070a46 0xbcc33787170ce6 0x1d2337c1db0566 0x8544024075846e)) (q (w 0x243de42378fe6 0x9d2339c00f0026 0x293e002802f046a 0x1daa5f5c12f0f15) (w 0x5a5f6c10901f6 0x219c3394bef801e 0x4c00486a28ce7 0x2cc25f8c875001e)))) (q (q (q (w 0x76c4654b318026 0x1d3440c80f90106 0x2c0c3004bf38eda 0x2fd628085189607) (w 0x10425fbc6030e7d 0x42417b4bf9812a 0x9940268af697f7 0x61c4fb4bfd84d2)) (q (w 0x2d0e1128b4297ff 0xda2600c28306d5 0xbe2601c301031a 0x100c2ca42b18562) (w 0x7ac16881ba8807 0x171c47c42d18a5e 0x301604a88448b2b 0x141a465c0951195))) (q (q (w 0x141e0b5816700e2 0x1a4614080830d21 0x221a57fc44715fd 0x9a446c880503b6) (w 0x2dc10082a0980f 0x6343bc4c098176 0xc241858be09817 0x1d063a084b4981b)) (q (w 0x1a7a607c6070bd9 0xd145084c1189b6 0x304e1148a2e9423 0x87a60ac20b0abd) (w 0x136c3504c17809a 0xf942b54c1989be 0x99460b826887cb 0x304626f8c10982f)))))) (q (q (q (q (q (w 0x263a60dc02303c1 0x134426f84db0852 0x1a3c48b89970866 0x1f45ca44df86d6) (w 0x307621e85b2931f 0x284a4f0c3e113c1 0x1e943384c1f80fa 0x26604c89348ce3)) (q (w 0x9d23d2c9730ab9 0xf7c07049358146 0x308e09b860c9843 0x2fde2b787a517ed) (w 0x1472368c6d10c01 0x64c3e44c25833a 0x16041ed8568984f 0x16041ee85689853))) (q (q (w 0x2b5656a851e9857 0x9ba616c18111d1 0x414306426f83a2 0x30c61058272985f) (w 0x146a619c27b06d5 0x17d42d44c358932 0x30e60758110986f 0x2baa61dc9af137d)) (q (w 0x14046124c3d805e 0x116e22d85c2984b 0x16aa326c64d0c25 0xacc4f34c3f8a9a) (w 0x310e1418a8a9883 0x142e1ef850b15b1 0x152a622c399156d 0x311e29f8543076a)))) (q (q (q (w 0x16a449d8401072d 0x9ac0bb82f89893 0x308e0998c229897 0x7640e98c4d8c26) (w 0xc6c1548c4b067e 0x188c33b865f13d2 0x3fc61742a98c02 0x30be4cf851e867f)) (q (w 0x261a627c4d10bd5 0x13a46174987842a 0x13fc6174c518a3a 0x16e262ac51d18a7) (w 0x149422dc5b508b6 0x184c30d86490e4e 0x192648a85fa8a4b 0x315e04780890c2d))) (q (q (w 0x12da62cc20d04c9 0x11b46244c5b809e 0x3176280851c9893 0x182c6134c5f833e) (w 0x318614c85a8984f 0x318e12482530ad1 0x15bc32b84df0abd 0xdac34686fb042a)) (q (w 0x137e305833b0506 0x16a42d5858d1549 0xc6c06682ba8caf 0x1bc05d42bb863e) (w 0xb8c16f85f88df7 0x2a9629185b885c7 0x28161888a050ab9 0x31965bc823504e1))))) (q (q (q (q (w 0x2392633c03f0241 0xaec1b44c698406 0x29be537857c8577 0x2b8220bc3c7082d) (w 0x171c3a84c6b84f6 0x274c4bf856098db 0x311a638c52318df 0x31d630d8c738df2)) (q (w 0x240a63bc19f18a9 0x1f6451d4a0b9416 0x307e60f855e98f3 0x17f263dc99f0a35) (w 0x68428e4c7d8a02 0xaf63e682bc98ff 0x51a3e6c0851139 0x18c40a04147844e))) (q (q (w 0x9dc00041418c22 0x9ec03e81d104c2 0x6bc06682bc8c63 0xbfc144836c857b) (w 0x244648889f69903 0x1a1c1a64c838212 0x2134214888e8d0f 0x321e1cf8684990b)) (q (w 0x184a644c29d12a9 0x2440a04c8b85fa 0x122434b4c8d8116 0x2272647c4250842) (w 0x10ac3b04c9180fa 0x23c4d94c9390a2 0x325e2148852992b 0x8945944c99912e)))) (q (q (q (w 0x2ca61418736844b 0x2f7e0e7800f17bd 0x326e36b84790965 0x3276009800f02a5) (w 0x1d7264fc90d05d1 0x271a650c75f0afe 0x326e45688c71936 0x271c4f184ab0901)) (q (w 0x2cc2651c8c7115a 0x153c2d24b319102 0x1942b18a7c994b 0x1e741a5889694fb) (w 0x1e74097885e994f 0x32ae30687069953 0xcc261dcc3b15dd 0x1a8264ecbdf193a))) (q (q (w 0x326a656c4e109ba 0x19e41834c9b8276 0x19e61ad8bb8860f 0x1b44310825f11a9) (w 0x4ec19d88c71516 0x32be08487fa9773 0x1bea658c1350d2d 0x10cc48c46fb8536)) (q (w 0x1ab41f784b49967 0x5b265ac4cf13a6 0x1c0a94cb780de 0x1d0c64e4cb9800a) (w 0x240098bee993b 0x32ee390880a97df 0x5a265ec13b0fe5 0xd6c65b4cbf80e2))))))) (q (q (q (q (q (q (w 0x3b41ac816a996f 0x330e08089c69983 0x2ca25dcc6071771 0x28b42594b298c12) (w 0x76c5cc4a2d896a 0x331622389b49733 0x1a8a663c39f0a85 0x213a664c011002a)) (q (w 0x2922665c84d0ade 0x47a666c35b06b2 0x17f2667c49b01de 0x4c3724cd189ee) (w 0x1e3a669c00f0012 0x111c2dc4cd5832e 0x9445da4cd78566 0x336e21487b499b3))) (q (q (w 0x337609e813f0c2d 0x131a66fc487023d 0x110434b4ce18996 0x4e41e984b699c7) (w 0x339e1248bde99cb 0x76c5c94ce98406 0x33b6096817a99d7 0x33be40e8215111d)) (q (w 0x203a678c8d51041 0x4b43a24cf3812a 0x6643be4cf58e9a 0x123c07d8ca299ef) (w 0x3c00487b89947 0x21f46694cf98026 0x33ee1cf888899a7 0x2fba67cc85919f1)))) (q (q (q (w 0x138c3ce47598eb2 0x123c3c04bef912e 0x214c04a8aee99fb 0x332c4294cff8f42) (w 0x5ec4d78b6a9997 0x340e1ef8ad89a03 0x2e9a590cb211095 0xf5c3e84ba78afe)) (q (w 0x52c27b8b6d0656 0x1f46678886287af 0x33c6410813b10c5 0x1d32682c09b0839) (w 0x5e404187530276 0x11c42e54d0782fa 0x8b6116856a8b97 0x20425a5cb4b1021))) (q (q (w 0x212a684c78b025e 0x228c3c84d0b8852 0x148c1524d0d8e2a 0x24dc096879f0f36) (w 0x6d42b54d0f824e 0x344e247877c9a23 0x18a268ac48f0ec9 0x95c03c462987f6)) (q (w 0x95e12b840280f3 0x3332168c1ab05a1 0xb7c5a6440386ae 0x20c61c38830969b) (w 0x1522462c6091189 0x6b455845498a56 0x2f060d68bc09563 0x1a4256ac19b15a9))))) (q (q (q (q (w 0x14b453746918322 0x17864c585e094df 0x195a4a6c1af1299 0xd5c1eb46578396) (w 0x18e031832c87af 0x3122627c605189d 0xa6c32b4b9d973a 0x119c1c88a969893)) (q (w 0x2f7a54bc3e908a6 0x9241194ccd849e 0x34662b7886a9a2f 0x1e7268dc1310f41) (w 0x13a45bd4d1d8306 0xe7c42d4b7b98fe 0x262a68fc48305d2 0x9545d54d2182a2))) (q (q (w 0x1e64098885a9757 0x8a45498b369a47 0x2b960018ae49527 0x26b2692c12d1359) (w 0x248a693c77d164a 0x1e044298b9f010a 0x34743be4d298ec6 0x34ae02a8ab09a3b)) (q (w 0x15a2696c4ad0abd 0x4b418e45699786 0x1ef21a0c3411a5f 0x101266dc6e519b6) (w 0x2ccc409406d80da 0x34c60e889589667 0x1072699c28304c9 0xccc1934ba19742)))) (q (q (q (w 0x5242f04d358e6e 0x34e60db83309a6f 0x34ee075819b0235 0x130a115c22b07c9) (w 0x11c08d43e589ee 0x3243064047823e 0x34fe03f843a9a7b 0x183a6a0c4470961)) (q (w 0x6c42dc4d438146 0x15b42af4d45835e 0x2a962238aa49a8f 0x35264b1824b174d) (w 0xf1216ec2dd150d 0x309a020c5510082 0x111c62d455185f6 0x316e4848d10950f))) (q (q (w 0x2ec2688c3d90981 0x2845e44d4b8a46 0x338e2258ce29a9b 0x107405b83bf1471) (w 0x267a6a7c09b0836 0x6343b84d5187b2 0x340a78a089aa7 0x355602283c49413)) (q (w 0xa7a54ac3911529 0xdec6a84d578452 0x19fe33f897c9aa3 0xfaa6acc34b132d) (w 0x8040224d5b800a 0x355a022c5ab078a 0x159c2d282030492 0x2f9c54142038b52)))))) (q (q (q (q (q (w 0x355e6ac88069507 0xe5a6aec22714e1 0x176a6afc87d1072 0x71c29b8533061a) (w 0x15fc087430d839a 0x346e68d8862821f 0x35860c881870e89 0x1d8a6b1c13b0965)) (q (w 0xc0455a4d65810a 0x1db43a6828d01f2 0x2ad60c0819d033e 0x359e45189af1ac5) (w 0x21aa6b4c1931089 0x6343ba4d6b8326 0x35be0c387909adb 0x33da3b2c18d0ec9))) (q (q (w 0x10a44094cf78852 0x196e0ed865a9ae3 0x21526b9c2991279 0x318c3d84d758326) (w 0x67c28f47b187f6 0x1d960c3876498c7 0x169268ccd1910d9 0x61c3c94d778bde)) (q (w 0xa6413b4d798326 0x19d633a81789af7 0x169a6bec28306cd 0x61c3d045a7972e) (w 0x35fe3038862972f 0x1d2a532ca650f1d 0x8ca6c0c75b03b6 0x204a6c1c06b00de)))) (q (q (q (w 0x82c1974d858326 0x203c6b8881c9b0f 0x346668c88709ae3 0x6d2595c6071655) (w 0xccc59b4d89844e 0x201a59bc36904f6 0xdb26c5c88903b6 0x33544224b37966e)) (q (w 0x36360c987fc99ab 0x2cc42ed830916d1 0x162c2f78b8f052e 0x127458b854d187e) (w 0x20f444089030a02 0x363e3f8899e96d3 0x27945f6812f0ce9 0x176c0ed82fb127e))) (q (q (w 0x17bc430879f0fde 0x2024275850116d2 0x94c2a6849d1116 0x2c5c28c849d16ba) (w 0x246a129c49d187e 0x243a33ac881107a 0x363c33a490f81f6 0x20f444082531206)) (q (w 0x94c303889884a7 0x19d64f1848284a7 0x2e7c446872d08fd 0x2b4c5f38d508e5b) (w 0x2da6303880a9237 0x22326c7c6070f01 0x2fcc3f94d918c0e 0x2216303888497e7))))) (q (q (q (q (w 0x248a6c9c6071081 0x105420d839900fa 0xe7c35884109b2b 0x365e30388528d63) (w 0x224a6ccc10916d1 0x4c43a04d9b8c0e 0x243648684849b3b 0xf121d6c3ad1aa9)) (q (w 0x1462013c031004e 0xbc0f24d559342 0x355648d8d54805f 0x7945bc80a904ed) (w 0x2a8655085da9b3f 0x30f61388c3d04e9 0x214c421844714c9 0x5e44518bea94cb))) (q (q (w 0x3686042817c97d7 0x1a826d1cad50f3d 0x1b2249c493092a 0x132c4cb406d8b1a) (w 0x22641a5879e892b 0x369e14687609b4b 0x1a5a0b7c0d702dd 0x992067c459019e)) (q (w 0x7ac57b469783d6 0x99c06380510046 0x197c0be817b04d2 0x152257bc2cd0c7e) (w 0x2bdc1b5454983ea 0x5e257bc69306da 0x31607b8115018a 0x6ec17e833506cd)))) (q (q (q (w 0x76410682130c2e 0x197c134826703a6 0x105442843678d26 0x36ae464817e9b53) (w 0x1d825c2cb850a39 0x6443b04dad93ca 0x22040c38da29b5f 0x36bc0c9886f107a)) (q (w 0x5a408c80be9b5f 0x6343bf411980e2 0xf0c0244daf9b5e 0x36c610a89e88093) (w 0x11bc23689671651 0x125c43749678326 0x9742af496792ce 0x11fc53d85410952))) (q (q (w 0x1af434f83b10772 0xc0c44588f3141a 0x25cc4f183f506d2 0x22b439b868d0dda) (w 0x664454873f118e 0x21bc305849b0efe 0x17ec2b68333092e 0x22544b488910bee)) (q (w 0x1f3c41d887f12ce 0x11b42378455090e 0x11be0d08c348333 0xfa2254c3bb134d) (w 0x125235ec14d01ba 0x2afc25844958666 0x29ee22386ea92cf 0x320a61ac90d02fd)))))))) (q (q (q (q (q (q (q (w 0x19fc57f4c838566 0x26be4d784b68cff 0x201a519c5231465 0x327c4d64aff91ba) (w 0x12843c0818d01f6 0x121c6944c9f890e 0x1bb44964d298942 0x148c03e86c9083a)) (q (w 0x151444687a305d2 0x35444498a471afe 0x3ec6948d9507b6 0x94c62a8a190302) (w 0x267c2508d8f090e 0x23e459588851b26 0x35fc0978c9e9a53 0x121c1298d951aa2))) (q (q (w 0x1e840ca8b2b110a 0x23e42508d8f1a52 0x148c2b28892993f 0x22344ad85450e5a) (w 0x10046bf85a5088e 0x127424382531332 0x2cac4428d93133e 0x68a4cccc9f11f2)) (q (w 0x12842d48405016a 0x22146c9899f0a3a 0x35fa05ac8f91656 0x16044498a530da6) (w 0x94c44680b50ada 0x327c6cb8d29090e 0x22146c9899f1332 0x15f205ac8f91656)))) (q (q (q (w 0x158411f804d1956 0x278c4bf8a790ab6 0x112c37786e90d6a 0x1514396853d0d62) (w 0x94c44985230b4a 0x1f4c1f684870b2e 0x22341e38d97107e 0x267c05a83fd173e)) (q (w 0x23e459588851b26 0x4bc48e46b1993e 0x2234358899b1afe 0x327c6cb80b5078e) (w 0x121c1298d290f42 0x2cac4428d93133e 0x2a8205ac60711f2 0x172e0e281ff0b96))) (q (q (w 0x15ac059826d1575 0x1b4e1ef8b950d63 0x3242358c6b10835 0x1b6431f8b690302) (w 0x132c35883c70962 0x172c3698d7f088e 0x256c2d589c11b26 0x147c12988850a32)) (q (w 0x1ba647c8b2b016a 0x10741cc81090e91 0x35fc35883c70dd2 0x27045b485cb0da6) (w 0x132c28f8d930b56 0x2d4442851912b6 0x1ac647c8b2b04a6 0x35fc1cc8d990e91))))) (q (q (q (q (w 0xeac1e384cb1342 0x14646c986b10a9a 0x2d447c8253110a 0x22745b446e99656) (w 0x604374841d00fa 0x12c436c863f0a3e 0x111c26583ab078e 0x15344d08d7f04a6)) (q (w 0x14644428d930d62 0x1ac605a8b2b11f2 0x20821f3c3fb07cd 0x25f45b446e98c0e) (w 0x346c3ee86d90c46 0x111c30389270f42 0x23e459582531afe 0x6043038cfe8ddf))) (q (q (w 0x23e435880b50a3e 0x42424286cd0c7e 0x1ba4568800116d2 0xe7c4ad84cb0dde) (w 0x14643588d971b22 0x94c6bf8447016a 0x1ba2396c8f91656 0x1d241e3822d0dde)) (q (w 0x2cac1298d7f0212 0x132c3968b6911f2 0x14646c8839f12b6 0x1ac46cb80b511f2) (w 0x344ae8b0a845b 0x1c5c4eb8aa08ddf 0x12140d186c50612 0x365c6c8839f087a)))) (q (q (q (w 0x2da4084854d0d62 0x14644428d931342 0x2d428f8b2b04a6 0x18844fb472d91f2) (w 0x132409383210d06 0x1bbc56c8b8f0e5a 0x6042b5820b199a 0x172c58b84e712b6)) (q (w 0xacc28f854d187e 0x8b44d08b690dd2 0x94c28c88851b26 0xc8659580b511f2) (w 0x7940148b8b0789 0x40ed88ca8d07 0x23e46c8851f0302 0xc82377c27b016a))) (q (q (w 0x1bbc13c88c10ac6 0x172c5b481090d06 0x26842a68b17187e 0x1ac46cb8d93045a) (w 0x2d447c88850a32 0x230437443219656 0x111c14f86831ace 0x35fc2c185cb17da)) (q (w 0x23ec2a68b17187e 0xc844ec84ed033e 0x132c28f81811b26 0x23e412988850a32) (w 0x366a190cb2b016a 0x26846bf84471466 0x364c4e085450a9a 0x364426586b11b2e)))))) (q (q (q (q (q (w 0x23e412988850a32 0xeb22c1cb2b016a 0x153461f80270b96 0x172e4ec819f11f6) (w 0x30fc01380b30151 0x8b44d0895f0a9a 0x256c2c183210b96 0x22146c9851f0a32)) (q (w 0x1ac405a88f91656 0x3c0048afa816b 0x2e402c8078845b 0xa645db43218836) (w 0x172e18481a28b07 0xa4c05346b18166 0x1ba605986b10026 0x21b2377c60b0ce5))) (q (q (w 0x1bba396c60b0c12 0x1f7616f87a199b2 0x21ac437866f0ff9 0x182c432882910d2) (w 0x20fe66c829e9053 0x7340e381cb0ddd 0x232e305882a910b 0x2d8c2fc83550ddd)) (q (w 0x18fc46e48f9816a 0x247631088dc91f7 0x2f441f58bc30465 0x2d427e895f8492) (w 0x232c3ed895e9333 0x173454f47db9332 0x257c39685890b4a 0x275e3ed80b50a32)))) (q (q (q (w 0x8c411a80a31745 0x8cc50d8ba29467 0x2a86305886894f3 0x16242a683eb0755) (w 0x16a42d5894317a2 0x2bee30488949577 0x4c585c30b0345 0x147c2ed8b4d11c2)) (q (w 0x2d439685190a02 0xe3c5e889ef036a 0x30d2470c9430756 0x2c944038109088e) (w 0x111c42f4b2b90be 0x8c5284b4d8c12 0x278c2a18a07090a 0x1c6c38e83d30dda))) (q (q (w 0x222429185b30daa 0x20dc43d885f111e 0x16ec5a686090f96 0xebc0608afb11c2) (w 0x27bc1d58b11036a 0x2f4449083eb0732 0x13f4265820b1286 0x275c55d872d0a32)) (q (w 0xc245ef46d5816a 0x4246b3471b8616 0x182442f881d100e 0x1c760c084cb0452) (w 0x76c132891d0cb9 0x217c3ce8889100e 0x1c7400089950c12 0x14040c08afb169a))))) (q (q (q (q (w 0x82c05a85190a3e 0x27fa32ec72d0daa 0x80c47b471d962e 0x256c2b283c71b3a) (w 0x240c199879311fa 0x25a42fc84cb0a06 0x2c5c105871d0b8a 0x19742bf88b50c16)) (q (w 0x19745f386d5016a 0x1976305886a8407 0x182c4378c830ff9 0x238659e8aae8dab) (w 0x20a617d882911ee 0x28f248ec54f1455 0x16a42d585890a9a 0x2d24ebc94315c2))) (q (q (w 0x168c2ec47dd8fba 0x4ec36a45d993ae 0xb5c19488f711b6 0x17642d2858b0dde) (w 0x2d410188fd0fba 0x26e22ecc91d05f6 0x327451487ad0566 0x1f405186b10dd2)) (q (w 0xa7c49083a914e2 0x60458b858b0afe 0x147c28084fd1206 0x24742ec851904a6) (w 0x250c5f3820305f6 0x21ba2ecc0b513ae 0x1ba629186b18c16 0x197410a8aa10aba)))) (q (q (q (w 0x182c3fe49b991ee 0x197c13281db1457 0x410a89b90e0a 0x1bbc32e8aa1052e) (w 0x17c4557851911ee 0x168c2ed85c70bde 0x9ec2b6858b0afe 0x25d43d04a3d816a)) (q (w 0x14643d0c0b50bfa 0x28e44b183eb07f6 0x16941d5895b0a9e 0x275c2ec8a3d162e) (w 0x176610180b51286 0x1d402b80590835 0x176c17385ef04b2 0x250c4908903077a))) (q (q (w 0x146428084fd0a3e 0x80c1518b410396 0x15e05a85d90e5a 0x29c403e86091655) (w 0x240c1cc83a91682 0x80c02b89431242 0x146457d850109fa 0x2d40e585d90e5a)) (q (w 0x1d64ad856680af 0x2d410180570b0e 0xa8e3048cd280af 0x207409883390cfd) (w 0xb9c2dd8aaf100e 0x357c3ce85530bb6 0x15c151860910be 0x13f427c851f0406))))))) (q (q (q (q (q (q (w 0x146405a8afb0a02 0x1b6202bc5d90e5a 0x1e7440384b111f6 0x29341e3860910be) (w 0x15c0e285c70bb6 0x14042658afb169a 0x147c0c080b50a32 0x147a02bc5d90e5a)) (q (w 0x2d402b85011616 0x19fe2ec872d0a32 0x147c33f85cb0545 0x146405a80570a02) (w 0x320a151c5d90e5a 0x201c57d881d0262 0xbec0c080b51682 0x182442f879d0392))) (q (q (w 0x147c28080570546 0x1cb410180b50a32 0xacc40e40578bb2 0x2d44c8872c8407) (w 0x24742ed42a380ae 0x2fb424245cb8a9e 0x19fe20e83990bb3 0x23ee46d8bed02f9)) (q (w 0x264433f897580fa 0x47a526c0b500ae 0x29d420e802d034a 0x1bfc31f86c7149a) (w 0x40e089b90e0a 0x11d461e843d08a2 0xb941ac85a31466 0x1f7437785db155a)))) (q (q (q (w 0x25a42b688bd0b96 0x171452e85fb158a 0x232c5f3838d0722 0x2d402b82a31322) (w 0x294618485da949b 0x24742f94abb8b2a 0x17ce2d58abb0dde 0x25cc374c6e90ab5)) (q (w 0x114209867f0d92 0x35c00380dd0be6 0x2a84261843d08a6 0x15341ef865d078e) (w 0xe5c58b858b0ada 0x29345f38a8907b2 0x2d402b89911196 0xbec36a45f38546))) (q (q (w 0x23dc4ab88db147a 0x106233fc12712de 0x6f43774957804e 0x12f433f89570382) (w 0x15342c585ab0be6 0xf841ef8397162e 0x2f9c5268a8907b2 0x15c15189911196)) (q (w 0x28c03344bd816a 0x19e1f088bb17a2 0x4b430e85170f11 0x23dc0be86d50c72) (w 0x2cec46d8bed00fa 0xbec2fa86b10836 0x19c0e085db0612 0x13cc03d85ab053e))))) (q (q (q (q (w 0x17bc2e586ef09ee 0x15344ab8b170b16 0x264446584bd122a 0xa8c5f380b500ae) (w 0x104c4a589588be7 0x11403385f30976 0x1bbc341829f0612 0x255c03d85cb0bb6)) (q (w 0x162c2f7857f0b56 0x13cc27b8b170a9a 0x264446584bd122a 0x2d402b82a317ce) (w 0x15e24e872c808b 0x19e0a2816f0985 0x23ea03dc49d0089 0x148c2ad87050c7e))) (q (q (w 0x1f42b686b11542 0x10744d3865d078e 0x169403d84a30776 0x1ee02283c100ae) (w 0x1f620b7c91d0fb9 0xeec02b841500f6 0x107203dc045016a 0x1ec1cb849712ea)) (q (w 0x2f9c1ec837b154e 0x25fc37442a3808a 0x197455082a30c6e 0x15b41ef83c7092e) (w 0xf645f383971346 0x2d4022837b00f6 0xf0613c80008547 0x2a9c46d890f11d9)))) (q (q (q (w 0x49c1518399092e 0x2f9c1cb846515e2 0x2d403d8045090e 0x267a151c3d906f6) (w 0xa8c39684eb1216 0x2d4022837b07b2 0x13ac24b8a888547 0x2d4022872d097b)) (q (w 0x119422945f38546 0x232c48a896b01c2 0x2d403d8045097a 0xa8e2f98be70546) (w 0x1ec25ec9430755 0x19fe3048d5e8be7 0x175c2a7883f0bfd 0x2d42c489d70b4a))) (q (q (w 0x1cb236ac2a3008a 0xf6c56e867f092e 0xdec03d8045016a 0x1fc41f546e98be6) (w 0x1f43d147dd9472 0x68c1ac822d0ece 0xa5c0c0837b090e 0x17cc15189d70526)) (q (w 0x68a3b3c0b5008a 0x17fc3b38cf906b2 0x169414982970bae 0xa8c12989d70daa) (w 0x1e1c03d8a430942 0x1144cf83fd016a 0x17e22ffc5f306f6 0x16cc40e85bb06ae)))))) (q (q (q (q (q (w 0x1b1431f87171146 0x68c07d82e90d9a 0x223c57d84470a46 0x17fc42f88890efa) (w 0x267c3c383fd0302 0xa8c24380b50dd2 0x128430485f306f6 0x17fe3048b07008a)) (q (w 0x221452186e90fb9 0x11405a85ff0e5a 0x1162f982a300f6 0x217a03dc6090f39) (w 0x18243be42a38c12 0x4bc48282a28be7 0x10722ffc0b5024e 0x160c00046d58166))) (q (q (w 0x12fc03c83c70d02 0x267a25fc56d13c2 0x2bea2c1c7f11286 0x20c4374c2a3088e) (w 0x26b431c86c70902 0x67c03d85ff0302 0x3ec24e84970cfe 0x121c02281a10be6)) (q (w 0x242c28c851d0b06 0xa641394583816a 0x402480290142 0x130c0938681097e) (w 0x2fb424040298ada 0x31e2024c487087a 0x1bfc36380490052 0x2b4c51983c70ab6)))) (q (q (q (w 0x15b4465890b154e 0xccc55688f70b12 0x1974358852306b2 0x16542fd8aa10afe) (w 0x2d43d0858b0dde 0x160c022872d1912 0xc84015841c8053 0x28e422881c1013e)) (q (w 0xe5c1d589d708ea 0xa42ed854d0b46 0x17ec0b7835905ca 0x162c2c486ef0b2a) (w 0x1cb44658c890f42 0x2d448580450b06 0x453c88288053 0x17d42f782990bb6))) (q (q (w 0x2c5c62485ab11ca 0x2d448a84ef0a9a 0x165c4658885008a 0x20a42ed40498e5a) (w 0x15fc2fa85a30fb6 0x165414c80010b2e 0x1244eb829b0dde 0x1cb40228c89016a)) (q (w 0xfac117896282df 0xeac51c83fb12b6 0x1bbc0b78b1716c6 0x1244eb829b0532) (w 0x32244658029016a 0x23da024c0450e5a 0x286c0e0865916ae 0xf1c25d807d013e))))) (q (q (q (q (w 0x1f6420a841d1a0a 0x17d41cb865d0776 0x2d42b685890afe 0x3124377827b110a) (w 0xa640008c8908da 0xa44658049173a 0x16920b7c72d008a 0x1cb4024816f0ba6)) (q (w 0x16a453b86d48093 0x2044180866e82df 0x1dcc42d87fb10ba 0x2fb43a4882510ae) (w 0x27942cb84cb04a6 0xf1c5c780010732 0xef42d580b30836 0x5bc27e857f1242))) (q (q (w 0x240c27587d90a3e 0xa44a1804917ce 0x106c03180b5008a 0xef42d589990166) (w 0x5bc2bf85f51242 0x250c48187d90a3e 0x13f4275804517ce 0x2d401480490a02)) (q (w 0x1ab437484b28167 0x132c4d6816f8c6e 0x60409785f30546 0xe3c02b878713ca) (w 0x19fc03d82a3070a 0x13e427e85010166 0x2d4014804909d6 0xef44904029808a)))) (q (q (q (w 0x2c4c6ad8ad2808b 0x182c42240499242 0x15b436540b38052 0x148c1cf8a531582) (w 0x9ce383857c845f 0x8ba190c60b10c9 0x1ac4059872d090e 0x1fc43b444bf91fa)) (q (w 0x321c5a94583922a 0x1bfc32f872b11b2 0xa5c00089b90e0a 0xc3c059872d053a) (w 0x197455086b10a46 0x84432045ff84f6 0x15740d581ed0de6 0x25cc29e8543140e))) (q (q (w 0x2fb424186c90dda 0x165c2ff86ef058a 0x1ac429183210e5a 0x2a841cf84a30cba) (w 0x162c24383af0166 0x160c49d8b170ada 0xa405a865d097e 0x2a8446588850e5a)) (q (w 0x12fc2e988e4897f 0x23e225fc72d016a 0x23942ffcca50bae 0x196639680b50afe) (w 0x17fe39685ff0b49 0x121c47e8a530d61 0x83c320466f8166 0x15740d581ed0de6)))))))))) (q (q (q (q (w 0x25cc29e8543140e 0xa9c22d41ed8dda 0x1bcc10586990652 0x25cc38b8a070aba) (w 0x120c36486c50dda 0x121c2ee82c517da 0xe7c190872d0b2e 0x148c05a83af0166)) (q (w 0x2822190c65d0d62 0xa5c340c23300ca 0x17d419086ef155e 0x162c2b680291532) (w 0x2d43968589154e 0xc861c688851196 0x24ea34cc5ef1531 0x15b433785830642))) (q (q (w 0x23dc32c865d0bfe 0xa405a8aa1097e 0xc8646588850e5a 0x267a25fc29b0ddd) (w 0x267a2c1c321106a 0x17fe19080291046 0x2a6232cc4970641 0x8bc664466f89d6)) (q (w 0x267c2c1800b104e 0xc8412984870bfe 0x12c44578ac0845f 0x132c1e6844710ea) (w 0x2124485887910b2 0xa405a866f045e 0xc841298659090e 0x8bc27e87f0845f)))) (q (q (w 0x25a2117c321016a 0x22d429985d71206 0x2d4117857f11ca 0x2222117c321093a) (w 0x33410d45838c12 0x15844de823f003e 0x294c2a1804b11be 0x22245968523073e)) (q (w 0x25cc37686b3106e 0x1ab425b87170d92 0xf3422384810d8a 0x96c24380290c12) (w 0x17cc07d822f15f6 0x3ee11783210942 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,1044953874295808135),(20,1695873),(23,11275657359),(27,15637995687),(32,4888595568657619472939853511205009),(34,8634125685069908115657),(35,455612715245090992391564951686),(36,1053962174136443084),(43,131955959603329),(45,7158129430352400441490),(48,8633918501343362138284),(49,8154375214670621786268),(51,8117553784115227156620),(52,386605299826214757733571640212996262854666),(54,8892321548159524642955),(58,15839617194),(60,130302598029450),(61,131951865372700),(75,1582191371073917348503010435743750),(76,842269899086766219),(89,15033442382),(90,2064513),(98,86448526675474819022266387),(103,16617236416925606785221221818539524102),(104,13355924648406880313355),(112,120960977551507),(121,534854176828936409132123234440),(125,8006675128850416623695),(134,1245335),(135,76473450479738995181469900),(140,4462667440744359578133654846775441),(160,1825580289944514897476308764278790),(163,846779546028187787),(168,107214867234971),(172,25942769225122153478127861994331950864809295323162),(174,76170628652458287556034715),(183,86749282976360667311464474),(204,1139530017031471151),(212,80273610948643),(217,873790146729820294),(218,873792345753075846),(219,873796744135131270),(220,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(234,2089335797133173826439968242941962),(240,10847144907794660253702),(241,788223404620783751),(242,11275657350),(246,578498635148301564206274608381775193735215),(254,128104850071694),(257,8855274888140710928435),(269,163425616307353245215308726278),(270,10994736874783114616842),(271,10994736881380184383498),(274,1085496717980688557),(277,1058470171944280203),(278,68915929865478614002499726),(279,16175014017),(280,1053944579064430763),(281,1053937981860438154),(282,1053944578930204810),(283,1053944571010342955),(297,132506251698290),(299,138554573168781),(311,792729753094307879),(313,14315231909132372639788),(337,131956026122330),(338,7505387898412236316570225952514146),(340,21270183481367067735327128900281384994),(344,11437247068317056942099),(348,11289668611578937106450),(349,3568546647687712776215439100349208780087820320),(350,282270278373146871828672757766),(352,12483723443),(353,12081062034),(359,79171347406902),(360,1819518574713471015),(366,139102986346675),(369,139104060121269),(371,8560302681626110263457),(372,1540294300586934294),(387,14462504088657352523800),(390,15369699480),(400,15034163329),(414,277328795487568754713758859330),(415,14351864157160289263626),(416,1414199006430904349),(435,589390329183402363656569190938310137233422),(441,262473514573395310948597170186),(443,29922832695026112912244742),(449,14794739153262386675778),(467,139102986404021),(469,113813011103938),(470,574469467823639511791242969222),(480,93469629595694),(484,2028466290842674116885172300431366),(487,1292566082363932698),(490,12175256455500821782538),(491,139102919286941),(498,1139531116342124698),(499,995415378242396298),(500,8634062630277010899082),(501,1053962173263995018),(508,1058448728716075162),(513,1139514620849135674),(523,113812742193227),(524,113812943519879),(534,131956429406352),(540,8634058074443668545626),(543,247615513981974117185715519494),(551,12470512453668838203410),(553,14228807826),(557,112443752373284640605503538),(560,131955220553782),(564,61662374952286191237669000),(567,68917073743771113484394641),(571,7302553856236453113800484075495496),(573,1558308699096301594),(585,123314123386405014953541657),(586,14020520895449146466411),(588,8412728726838417309849),(596,1058466323519627465),(606,13893189832),(607,72846045583871680636395649),(623,2535581007247792759327057645002784),(626,2515266406971510306941989988876316),(632,8412710713539151020189),(641,9335079443521531822237),(643,41875225666782005104206695762565955729),(644,1135028616763613340),(645,8670987648569691291822),(649,1630397080600928354),(651,11437499272096421175318),(658,503638508409663170661393010583121042931746),(659,129207784562827),(676,31738066224965565326655522),(677,1621357445551554600),(680,12415934524),(682,131957033337000),(692,8707921662516351344815),(701,13429734148749316948012),(702,13429788193594314162220),(705,16107184230),(711,1135039063399416012),(712,1080994218401956012),(713,1135037413930541228),(714,134705208270977),(716,1540294300586934342),(723,72846414752945283790135462),(726,132506990485680),(736,1675403390463148084),(737,1675407238955171892),(741,134156593594537),(748,188026689568838),(752,8412701696994047139994),(755,517250467903342506548398626695164291776578),(761,131951596937240),(768,3539072),(774,14351864145614343323654),(775,120410415939723),(776,14647012050793696149510),(777,14315123789751604543522),(778,2312442300355490579888528234397714),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3449143),(783,3481969),(784,3514655),(785,3547451),(786,316950432973831408656149200956),(788,128657693171867),(791,3547417),(792,3288653839),(793,3514653),(794,3383583),(798,70370891874318),(799,3547423),(800,14499591230488700059682),(801,12212194965348715659298),(802,14794739135668052885538),(803,14499591248083033849922),(804,76473561128674390548431036),(805,3383631),(806,10884029392041627942946),(808,3186987),(811,1085484071449395373),(813,4722830383870988599310),(814,128657893892202),(815,3547439),(817,2271877479334687806636249575604240),(819,3186995),(822,2629943),(824,2292159902540046336915620455915554),(825,1008905284121591904),(826,235851150311446),(827,3547447),(828,1139543211641249949),(829,3383611),(830,3416379),(831,1080980472493310081),(832,8634062617630479843499),(833,1044953874296012967),(834,13208332681418425950255),(835,2515266397298923014271456770277404),(837,80273610948709),(840,576491541783298065),(841,3547457),(842,1396146674501730329),(843,11142090152090762821673),(844,626471715329664468797791781068),(845,14647165200672710262850),(846,3285353),(847,14942313105852063088706),(848,15052993570294320398402),(849,80273610948710),(850,2068998919981883390543564107759622),(851,3187019),(852,896344759033901351275193958474),(853,262466865186225991416331452422),(854,3416411),(856,15033442418),(857,3481935),(858,3514703),(862,70730241049204429214081162),(865,1058466323519676623),(867,3449175),(871,13356005721448725102666),(872,576493741612023834),(873,71032730817082910458577057),(875,3514715),(877,1085496717980950733),(878,80273610948722),(880,1441255793197711392),(881,3514721),(882,1080944184179867760),(883,702641815480746012),(885,576511335945879578),(886,3481959),(887,1008905284121591937),(890,1053922586415644778),(893,8892109854235006476430),(894,1630433364417462346),(896,134702725243050),(903,1441220604195176496),(905,16174678121),(906,1288061931168702486),(907,3416435),(908,3449203),(909,1026922431410167961),(910,72846488553455469670817986),(912,563003285842886688),(916,1013423729370775712),(917,3449191),(918,16107962497),(919,4722776355521014874182),(921,576529479028670524),(922,1288072926284955665),(923,70372771102752),(924,11806492698715896414225),(925,11806425144171730042905),(926,3440768),(927,3473536),(928,27808651491857247890653210),(929,1026919683100868776),(931,11806492700365767835677),(932,4243165518151660650518),(936,9335151511563211866284),(940,810742502202146832),(946,10470228001),(962,4722848418613416312911),(963,1139536065151385760),(977,4243161012899946897422),(978,1914089222441812010),(980,80273610948662),(982,837749804301860922),(984,1085496717645291693),(986,927821796849270862),(988,981864992377716826),(990,1008886590141939808),(992,8633918497494601515146),(994,1053958323832209555),(996,70372771168288),(998,1288072927828508689),(1000,86447494243346117275418638),(1002,1135006073687965820),(1007,1950089428668301334),(1008,113256207663121),(1009,2150183023526277184971203076702218),(1010,2066283061724913541134),(1011,131956428898358),(1012,72846340947973834312057026),(1013,113257281757238),(1014,15089733922307694616582),(1016,1139543211641610445),(1044,579423645168265418999574954031),(1048,14698537165),(1090,15369764993),(1101,2629919),(1102,157233854021646),(1103,68722698223645),(1104,1292603465826435104),(1105,1288079525166710806),(1106,113813010899089),(1107,1008908577555570715),(1108,3383424),(1109,13893189647),(1110,576514084792107040),(1111,2842967),(1112,4722884455657577693222),(1113,14020966716625668972576),(1114,15839617219),(1115,9298240006267967594703),(1116,1053921485226066017),(1117,13892804747),(1118,120960977592459),(1119,129206509478030),(1120,1058448728514674830),(1121,11142297321521979711530),(1122,1441214006924009504),(1123,3506304),(1124,2351232),(1125,15033983105),(1126,113813010628679),(1127,1288079525166899232),(1128,1080949679992578107),(1129,13892698183),(1130,1288079525166710798),(1131,1288082825849298958),(1132,11142315338119512449038),(1133,15033565217),(1134,1288079524898275357),(1136,103366643884202),(1137,1445688469694529562),(1138,139104396075240),(1139,1139543212648317130),(1140,15100805273),(1141,1139513522008596634),(1142,123155503915032),(1143,3383643),(1144,316941969902793790644325793824),(1145,14315123789751940145186),(1146,2580767),(1147,123157785616442),(1149,1288152648931999758),(1150,123159933100122),(1151,38690238400125353480118301),(1152,1134987379708313724),(1153,9335079445721964413122),(1154,1139531116141191322),(1155,3481903),(1156,14765744323),(1157,16980418780),(1158,157785422086166),(1160,2066283061724913549334),(1161,4722830383871055749134),(1162,9335079443522806939842),(1163,3416445),(1164,14315123807345938333762),(1165,1085491219953033423),(1166,16174751913),(1167,13423403142),(1168,1053962173465329862),(1169,396355252263264270),(1170,14630568019),(1171,138548934582331),(1172,102265051201597),(1173,102265051299901),(1174,1612398074985767010),(1175,1135035759427665981),(1176,8634085096041432768608),(1177,1008926173768187931),(1178,932341891634380939),(1179,102265051201563),(1180,70370891841550),(1182,16174678125),(1183,833263249520951440),(1184,981863891188064346),(1185,1695939),(1186,119852807610407),(1187,1135037413930401964),(1188,113809588076679),(1189,102816753819802),(1190,2028404386284037923462673126735878),(1191,2028404384168011861222355525255174),(1192,2170465435547780508135207559380998),(1193,16175169585),(1194,16174678185),(1195,1044953874698936455),(1196,8633913992245169733770),(1197,227),(1198,129207784136843),(1199,8634058125027982057643),(1200,131955220553745),(1201,1139543212648317098),(1202,139104060407925),(1203,12766160327676531458122),(1204,1139544862318485724),(1205,76472970792326687528386754),(1206,1914089222441615402),(1207,990912328639144083),(1208,986403781007851659),(1209,3481963),(1211,1139531663749259406),(1212,842269349196808334),(1213,96218677321870),(1214,11585073225236054728730),(1215,3416427),(1216,284758853980834193189330411567),(1217,16443400338),(1218,13355960682153647882282),(1219,4722848401019082522671),(1220,16175136817),(1221,14698438810),(1222,170428060852274),(1223,129207314800655),(1224,139103322202328),(1225,1058466323049865370),(1226,131951059410991),(1227,14020088508102268911676),(1229,129207717552333),(1230,8412710712439907877058),(1231,1026944424662892738),(1232,8412728729038447247554),(1233,139104060383445),(1234,1103503417425625244),(1235,129207314800838),(1236,95667175735311),(1237,120410617782426),(1238,157232310468633),(1239,1292583126337929242),(1240,1135039612953886924),(1241,14942272563556993163270),(1242,563003285842837578),(1243,8634067138824709456076),(1245,1441220603993653277),(1247,12765628834750780792861),(1248,9298244509318241878237),(1249,12765709902292852490266),(1250,1139539913509298381),(1251,70370891874326),(1252,576504185160384529),(1253,113813011087375),(1254,396361849333006350),(1255,70374650331158),(1256,576510784042172438),(1257,3408000),(1258,4722929486155286315037),(1259,1139543211507310768),(1260,8412728729037172129949),(1261,576529479565672540),(1262,9335151511563212128460),(1263,70374650331191),(1264,120410415964299),(1265,3514711),(1266,123709554892945),(1267,576493741612089370),(1268,576493191252230170),(1269,576491542320398358),(1270,35365286459720864111280180),(1271,13893189767),(1272,932323196781920311),(1273,15101296673),(1274,15101296729),(1275,157233854021658),(1276,130307229155533),(1277,113812876836939),(1278,188022394601527),(1279,8670996651920655450306),(1280,8412728726288393060509),(1281,1558296054712582203),(1282,60487216347533177735584826015986638892),(1283,891425031278863905493223014470),(1285,5132046387855612801639658347413698),(1286,14905419600110645796898),(1287,123623216890462264228954122),(1288,15089999657227509891106),(1289,13892698187),(1290,2028448958170856148560897942634506),(1291,12765709907790410670109),(1292,123708816728209),(1294,70372502667296),(1295,13893156879),(1296,1058459725644292241),(1297,157236269916185),(1298,102816485294234),(1299,12175256455500821782571),(1300,98967590600758),(1301,15033442358),(1302,57491443542417847953778846112267059206),(1303,1139531114798727325),(1304,2941275),(1306,1292583676697788442),(1307,113812741644303),(1308,113813078212747),(1309,8634058125027982270664),(1311,940873120095320660024565923891),(1312,1139544860908806301),(1313,1026942225639629000),(1314,9298240006267967471818),(1315,1135039612953886923),(1316,837768498281513018),(1317,103912439218208),(1319,70729023428980979902242951),(1320,1099005866924220569),(1322,1135039612953657545),(1323,157231907807249),(1324,1058449279075868826),(1325,626470204061682465020520759490),(1326,76473265980769211464089794),(1327,120960976576587),(1328,76171182131347190535807180),(1329,157240565096480),(1330,104581381537576552160452686),(1331,1139543212648267957),(1332,1062978719844114637),(1333,11806492736649853075488),(1334,1139543212715376813),(1335,307042983687456028022492430370),(1336,96218677100678),(1337,1558295504352788539),(1338,7969894269181756645524),(1339,132506990485703),(1340,1053956123936522411),(1341,576523980396781594),(1342,130305953980587),(1343,1378133375638200343),(1344,13318999609771288756258),(1345,9298244509316899504322),(1346,102815746965650),(1347,12765664862993681342475),(1348,120960977633482),(1349,68723436552224),(1350,4722830402015078047769),(1351,1540287703315791951),(1352,1053958875198742702),(1353,76171182131326297667141807),(1354,130306893635789),(1355,8634062628074497917066),(1357,1441253594174554144),(1358,2150183021712667094620374800023562),(1359,1139544862318362829),(1360,15033442406),(1361,188024206442515),(1362,13651108587333000847410),(1363,1026940025743884441),(1364,1441220604195110944),(1365,891425031278863905493223071816),(1366,139102986395829),(1367,103366643843242),(1368,247605539200129040543652315146),(1369,576524531696156754),(1370,4564002723181297100501243107164215),(1371,1612416766616059942),(1372,262466865186225991416331493382),(1373,8560298175277166698625),(1374,896312544523829383),(1375,15101263965),(1376,12618090917005437370447),(1377,4722884453457749278799),(1379,1288059731944095769),(1380,130306826453197),(1381,1139544862318100653),(1382,157240564908046),(1383,120411087610010),(1384,71032730812578761746538634),(1385,14564319434),(1386,8412728714190879137937),(1387,120960977592525),(1388,8670987639222433071242),(1389,3506273),(1390,76473450479740094625972418),(1391,112443752373284640605765714),(1392,139104396075184),(1393,123623216890462264229077006),(1394,1338782651207984607975840436797446),(1395,15638061258),(1396,1666430276136091730),(1397,15637733510),(1398,103366643761299),(1399,1288079523354746894),(1400,76472970792326687394119834),(1401,16443138194),(1402,38687840102695747849551898),(1403,8782600301256811027701615930114062),(1404,102816082509963),(1406,1058470171944542378),(1407,10552618535651190767645),(1408,1878064824006098994),(1409,576487143736950822),(1410,11437499272096421175334),(1412,72846193324476700395323568),(1414,14832787602),(1415,123151745146919),(1416,15637995654),(1417,14564253830),(1418,13651113095330943262770),(1419,16175169737),(1420,129207784546474),(1421,113259361722383),(1422,576504186167099414),(1423,7563957791726800871560),(1424,131955220594785),(1425,927843788289327131),(1426,1080966175620202523),(1427,106390195055573522660458525),(1428,62126433886240),(1431,68723436568618),(1432,98967590600818),(1433,1008919578711826490),(1434,8412526042313250930856),(1435,792340264944765192419653648416),(1436,7158183480145401471149),(1438,102816753819818),(1439,101716571013289),(1440,1139513522142945450),(1441,1139539913509134509),(1442,1139539913509036205),(1443,1080966174814773306),(1444,1080983771161567322),(1445,8265123232005697019962),(1447,113256610455606),(1448,63229100056630),(1450,96768768532615),(1452,1058470170803527855),(1453,1080987063388069905),(1454,15101263905),(1455,1085497268139139241),(1456,65289410570967669760229521),(1457,139104060137653),(1458,132506721837225),(1459,1139544862318485692),(1461,12765628834750780792858),(1462,990912328639144093),(1463,1139544860908757149),(1464,13355929156955920621615),(1465,9298212923638247186507),(1466,1053965468308422745),(1467,123155503792217),(1468,96768768655499),(1469,68917073739262014017183889),(1470,8634058125027780444298),(1471,58639839069350577686372486),(1472,918845935957803149),(1473,123709756276893),(1474,8412728714191080497305),(1475,576493191117930525),(1476,113253321924623),(1477,13356040359),(1478,1080994218401956011),(1479,132506721837201),(1480,120406858768467),(1481,13208386729564038815782),(1482,129207314800782),(1483,138548935098401),(1484,13208337187767436369967),(1485,96768767614991),(1487,138552290541639),(1488,8634058125023820988550),(1490,113812742463633),(1491,76473450479738993033724076),(1492,113811198763143),(1493,76171182140359338062487722),(1494,103371422700243763445039126),(1495,12618581872587074895894),(1496,13355924648408021327914),(1497,129207314800775),(1498,139104395591853),(1499,7637744776267170939016),(1500,562999985160183840),(1501,1666395641519816795),(1502,1062978719843836079),(1503,124806650757288),(1504,247606446115881703097323814922),(1506,15089733908563463725062),(1507,990912328102273181),(1508,1085463728873414798),(1509,9298240006267967250602),(1510,34760565385583354886971471),(1511,120410617364555),(1513,66195846802871445708161179),(1514,129207314800840),(1515,1139513522210095258),(1516,576504187979350030),(1517,1053941280395296874),(1518,846779546028318867),(1519,1026919682631098536),(1520,927840490828922958),(1521,113254932537383),(1522,119857236893723),(1523,1974501),(1524,8265123242997524987979),(1525,10552375365460568571926),(1526,1245207),(1527,9298239962829606887517),(1528,98967590600806),(1529,56220659070828899727695904),(1530,139103322177693),(1531,563012083009732650),(1532,1504245711217672239),(1533,170428060852262),(1534,3367548648892260790728930442054176270729756678),(1535,157233853997082),(1536,11806492730052850343968),(1537,1441222253529718809),(1538,1008919572671488015),(1539,11142887295272188502030),(1540,72541969418522507976229004),(1541,10201382945),(1542,927843239607869518),(1543,1711436585126035516),(1544,122408351372412926619615298),(1545,9335110967618539217053),(1546,1630397080600928330),(1547,747805852612901954708832616486),(1548,123315045737123898500644930),(1549,10847144907794660253719),(1550,1666447868389384290),(1551,13356375013869389955087),(1552,1058466873409659027),(1553,14351864159359312551942),(1554,139103321694361),(1555,6510051384),(1556,1085496716705767594),(1557,1085496717511073962),(1558,15100747809),(1559,1026944423790395552),(1560,792729752825872427),(1561,1441249196128043040),(1563,1139543211708489904),(1564,707149264271351942),(1565,32342160285471891928621070),(1566,128104917229738),(1567,16174882992),(1568,4722884429816101527578),(1569,563012079788089376),(1570,1612416773058781222),(1571,108816532138533191453835302),(1572,1085484071449370769),(1573,767614100285683728870908674075),(1574,2028404386283927211470834052063238),(1575,14020088509750865256508),(1576,1026944424797028512),(1577,8412728729036769198237),(1578,1026944423119028381),(1579,14942159963120948363279),(1580,11142099159290017587238),(1581,581900130890490747562029564038),(1582,139103321718941),(1583,139103321694353),(1584,132506990272657),(1585,123709554925713),(1586,8633913992795529773222),(1587,65289410679054060817121425),(1588,1139543212647915689),(1589,139104396075057),(1590,9335133493863080435884),(1591,576519582752784426),(1592,4722884455657577725994),(1593,123323641973908741550309414),(1594,59485224696296469153607600217912557602),(1595,1026944423119003793),(1597,8412728728487684751520),(1598,1139540463197847709),(1599,123709823328401),(1600,11806492698165737947153),(1602,1080992567254663265),(1603,13208332681419029930031),(1604,16174620817),(1605,117269494108169190139822114),(1606,1825612478804273427330400673480719),(1607,2028481147634302775413469117235206),(1609,113259362271329),(1610,122407096840666035289022479),(1611,1135020364117450849),(1612,1135039061318140001),(1613,4722803382617142419488),(1614,68916815340722098231640220),(1616,9335119933581074186256),(1617,576514084724539417),(1618,16175169705),(1619,1135039057962598461),(1620,1080983767806246939),(1622,123314123386407213708361757),(1623,14630469655),(1624,16617195854582279560451134473835200518),(1625,117269973917192982993928258),(1626,576514084724908058),(1627,76472675437228434505547921),(1628,119857237680263),(1629,9297595912347154038816),(1630,102260688732187),(1631,66498483964537087903039633),(1632,76472675473257231524511897),(1633,70370891874323),(1634,563013181850214474),(1635,1612345298024783910),(1637,9298240005716868702286),(1638,1067478468093370536),(1639,7859141725703172726934),(1640,1139540462795194525),(1641,1080962878159519856),(1642,1008919576698273825),(1643,13651108582384392953911),(1644,139104395698349),(1645,8855446074956612452486),(1646,122407096840672632358789126),(1647,6789122479188201341017),(1648,986403780672307293),(1649,2332724717515814161207132285911046),(1650,1558304301049856011),(1651,1026919682966642856),(1652,1049464069583937707),(1653,108203104088588605979025455),(1654,1288061931168702478),(1655,8855491099955487432747),(1656,1135026965348057115),(1657,927843781712404495),(1658,837755302261776400),(1659,1080947479962837025),(1660,981883686357368922),(1661,131948912173127),(1662,1134990677303369817),(1664,32342160285471891928596494),(1665,71032730817082911062605962),(1667,86446239720610822038487062),(1668,981886983817609243),(1669,113257281798241),(1670,10552519480646496944150),(1671,61484137663797271182898203364256342043),(1672,8117553796213210980506),(1673,1080947480969617497),(1674,702645111263797276),(1675,1053939631262097546),(1676,9298240005718076661856),(1678,1080949682677350433),(1679,12618554794363924897814),(1680,120409610993820),(1681,981870487519322139),(1682,1288061931168702489),(1683,86447051377356669375610912),(1685,247610677356250354299502420008),(1686,109411771653780155100643355),(1687,1414163272303001629),(1688,8633913992243559088167),(1689,1360149213027319846),(1690,56523849873570762156539936),(1691,8412701696994047139979),(1692,58639802099289691528446086),(1693,55616380669045303061651592),(1694,117570471157442691138142214),(1695,101553901269623918823596043),(1696,1558308699163549770),(1697,120410416210059),(1698,203417369329699),(1699,1630433364417265706),(1700,76473450479738993235148974),(1701,109412029908202684592807978),(1702,1085481321395208337),(1703,932333093527847051),(1705,113259898847265),(1706,72846193360509345906360514),(1707,114856807863553935649718301),(1708,14020088508102268911645),(1710,842269347116310662),(1712,10470162465),(1713,1558296054712647739),(1714,1134986279256711183),(1715,3394610782212584636438),(1716,123159127375905),(1717,128657893703713),(1718,123155503644705),(1719,119857237147681),(1720,1080987069697179706),(1721,132502896386157),(1722,123159932780577),(1723,1139545412074275037),(1724,15033663521),(1725,1085463728604979342),(1726,11806492730052850417711),(1728,79167991635984),(1729,8633859946850014077069),(1730,123157785034785),(1731,846779546229489707),(1732,7158178969948368552070),(1733,131948911910951),(1734,15032827937),(1743,7600851288121295372422),(1744,1288072926284922897),(1745,68917073626649482337599516),(1746,138548935016509),(1747,79172488536113),(1748,111063962894414),(1749,70370489188366),(1750,1013428673682751504),(1751,933921),(1752,4722848400468722704410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c04a818d1245 0x121c07d80010b06 0xc8411784a10be6 0x160e2e785f681f7) (w 0x3ec15185f3952a 0x15c24b867f09fa 0x3ee1178321016a 0x17fe0148609109d)) (q (w 0x182444785850b05 0x15c24b867f09fa 0x17fc07d80b50642 0x1cb428c8057845e) (w 0x61c0b78afe81f7 0xa8c30484cb1952 0x3ec280807b09d6 0x146203dc0b50e5a))) (q (q (w 0x2f7a07dc5cd1aee 0xcac2ed81ff05ae 0x17d42a68c3f065a 0x26da0b7c58b1206) (w 0x176a117c5890afe 0x15c05a859505c6 0x1c0c36b89668547 0xc861e685230ab6)) (q (w 0x12da2c1c8b51069 0x282a32cc53d1462 0x2374401466f89d6 0x2e3c2b687450642) (w 0x15c481854d162e 0x18fc5f380b50a02 0x94c22384b10db2 0x19fe26583cd00f6)))) (q (q (q (w 0x1b9c0d08a230edd 0x2c0088015002e 0x12c436c863f0cfe 0x1ec1298447079a) (w 0x2d428084cb0302 0x1b162a68b8e8cff 0x19fc41387531206 0x254042800117ce)) (q (w 0x2c5a33fc0b500f6 0x19fc28c46c98b16 0x22d4337467f80ae 0x1b2e2cb875d1942) (w 0x30fc57088351205 0x45f386cb0532 0x19fc28c8095010a 0x1ec02b8029016a))) (q (q (w 0x4400a80168cff 0x15c33f851e8d97 0x182e30587548cff 0x151432e8bcd0d61) (w 0x132c2d58ae11542 0x1ec14c88fd016a 0x111c29186588dab 0x2ab447b813b0d62)) (q (w 0x19741cf86ef079a 0x2a842a2854f0b16 0x2d42d585a915c2 0x182c14c86d500f6) (w 0x23f404a80850002 0x293a32cc07b0cfe 0x153c5758b35155a 0x25dc13b85ab15c2))))) (q (q (q (q (w 0x182c14c888500fa 0x264404a8001010a 0x1ec05a80570cb2 0x19fc61f89148cff) (w 0x214000860b0532 0x264444288cb012a 0x1ec02b80b50cb2 0x20a434082308c17)) (q (w 0x165415185db0bea 0xa6c14e80010dde 0x16ac47285970532 0x13cc27783970a9a) (w 0x1ec27588cb110a 0x29da118c0b500ae 0x8042ed83c50d32 0x2394014829f127e))) (q (q (w 0x13bc1cb854d0b56 0x13ac465888509e6 0x8c405a805700f6 0x13cc27783970d92) (w 0x13ac03d88cb110a 0x25fc28942a3816a 0x23ec013863704f2 0x1a0c5508523075a)) (q (w 0x2c5c377856d1576 0x8c415182970526 0xa4472865d0b56 0xe5c2a686b10c16) (w 0x232c44284f309de 0x2d4275805700f6 0x121452f8410804f 0x18e431d86c70d66)))) (q (q (q (w 0xe7c515889d0212 0x8c6013860b1542 0x30e2151c18d11d9 0x82409281230066) (w 0x153c14e830b007a 0x1bbc2ca8b6e8413 0x19e41518209053b 0x8c40c088db1af2)) (q (w 0x9c05a807b00ae 0x9e02b80270a32 0x8c602b85191541 0x4bc28d819d0f11) (w 0x5ec6578bed1456 0x9c305817d113a 0xf3432e43ad80ae 0x104428c88e511fa))) (q (q (w 0xe7c1d6863b0d66 0x9c3058057016a 0x8c6118807b0a9e 0x176a1d6c91d00f5) (w 0x8c42a783ad1aee 0x8c605a805700f6 0xeb602b8b5d1195 0x236c6bc82090545)) (q (w 0x8c40c0807b00ae 0x15c11881810a3e 0x60402b851e8413 0x2aec25f85aa8463) (w 0x15c05a85030a9a 0x22141d6820900f6 0x8c41518d7911b6 0xa8c33c829c8547)))))) (q (q (q (q (q (w 0x1ec05a82311af2 0xe7c48642318412 0x28ac44e8109088e 0x23f4118860b0d62) (w 0x2d214ecaa1004e 0x1b9a151c07b0d92 0x2c00880151876 0x15c28c85011206)) (q (w 0x72c14e82310c16 0x15c55f82a3016a 0x2c5c48142a3853a 0x162c1518583075b) (w 0x2d403d829d0396 0xa8e14e80570a32 0x12fe29988e510f1 0x12fc289cb17072d))) (q (q (w 0x146427e84f90b06 0x1ab422384b2897f 0x1e6c0978aef0c6e 0x132c28084bf0afe) (w 0x5bc3c544bf8a32 0x3404093812f0276 0x146426585010bde 0x111c190416f8a6a)) (q (w 0x12fc2b6816f1066 0x182c118829d04a6 0x5be05a805700f6 0x12c42d984cb12c9) (w 0x104435786ad0e2e 0x111c1e68523073e 0x4ec4d788d48643 0x2fc45b1881889fb)))) (q (q (q (w 0x165422384fc8b2b 0xa8c12984bf079a 0x5bc30582090462 0x2d402b807b053a) (w 0x8c425f816f0642 0x182c03d829d04a6 0x20b7c0b500ae 0xe7c5c7863b03da)) (q (w 0xb8c0d1817d0ada 0x176c291830917da 0x19bc1d7854d10ba 0x216c28c85011206) (w 0x165c01482c50b8e 0x215c12982310c16 0x5bc41388590a3e 0x15c03d829d004e))) (q (q (w 0x21641d641ed816a 0x8240f68cf90b16 0x2d403d829d104e 0xa7428c802702de) (w 0x1464059402780ae 0x68a03dc057004e 0x2c5c2f785db181a 0x16ac28082990526)) (q (w 0x147c03d89030a9a 0x2d442480571046 0x9c2ff80290166 0x2f84030880e82df) (w 0x162c17d81ff1302 0x3ec58b85db0ada 0x5bc000884d0a9a 0x240c2a685ab0ff2))))) (q (q (q (q (w 0x208c129807b0cde 0x17fc42480570166 0xa4013884b016a 0x206448987f2804f) (w 0x148c4044029980e 0x15e2a0853d03b6 0x2042030c07d1271 0x343203dc81f0e92)) (q (w 0x1d9403d8be5079e 0x10741cc8a7517da 0x2f7c5b18d4904da 0xe5c4b184730416) (w 0x140c1998cd907d6 0xf1c51c83fb0996 0x168c1d585f70bf2 0x15342a785cd0baa))) (q (q (w 0x1ee4eb895b17ce 0xa7c6a781811439 0xfac209805904f2 0x24e202cc27b004e) (w 0x147c6b640b3804e 0x106a05ac1810326 0x2d4059807d00b2 0x7145c5858b17da)) (q (w 0x257c18482fb1242 0x275c47285a50b12 0x1662e3807b0bb6 0xcc400088c91a0d) (w 0x22ec53882c31912 0xfac002800d001e 0x111c242416f8836 0x2d4030816e83db)))) (q (q (q (w 0x162c5f3802717da 0x16942c489d712be 0x18602c807b11ca 0x28a467c810903d9) (w 0x2abc01441ff9662 0x172c14b85f10002 0x1cfc363890703fe 0x162c13d807d0e7a)) (q (w 0x24841cc89d712be 0x26a401441ff8b12 0x1cfc0b789070212 0xcc400081230302) (w 0xb0c644891d0402 0x3c45d8a710222 0x106c1f58005001a 0x9ec5f3802703fe))) (q (q (w 0x275c2c4895f0b16 0x23942d2805900c2 0x2c5c52e400f80f6 0xe6453a85d88053) (w 0x27c44e874a80b3 0xa0402c841d00fa 0x231c36386210e6e 0x10f461e80010e7a)) (q (w 0x176c6bc84750b46 0xb7c1ac82e5046a 0x2f9c0138009155a 0x17ec199857f1322) (w 0x262c585c50b96 0xb940e0845108e9 0x4240c9893880b3 0x1f402c8a290ce6))))))) (q (q (q (q (q (q (w 0x172c004891f083a 0x24541f085c50bf6 0x264401383ab072e 0x2f9c41880290b16) (w 0x176c2a886728013 0x162c19985f10b96 0x130c09389c680b3 0x1ef422981090326)) (q (w 0x271a030c0270f52 0x2fcc38c897f1a1e 0x3cc39e89d317da 0x40338aaf034a) (w 0x80403b88db14f2 0x1840098c89052e 0x22f402c85fb0ba2 0x20c44c88be7004e))) (q (q (w 0x16ac13d858b0afe 0x176c17d8a1c80b3 0x16427b85ef1af2 0x16ac13d8991004e) (w 0x12e431480e480b3 0x106c03e80b280c3 0x22ec4b8406180c2 0x2d403081c108a6)) (q (w 0xc242fd8bed021a 0x176c16b82e105be 0x15344ab80590b8e 0xa42bf8009071a) (w 0x250c5f3800f1062 0x34345f588108013 0x153c5af85da801f 0x1661498b388053)))) (q (q (q (w 0x258c3d8824b0bf9 0x8bc2fb40618b16 0x176c19c8a9a80cf 0x13dc2a6878f19aa) (w 0x210c033891509d6 0x16e42dd843d088e 0x212441182b30b6a 0x22a4346873d0e32)) (q (w 0x1ee01380090ff2 0x22b417d847913d5 0x15344228cd50bb6 0x19c265891509d6) (w 0x16bc223884307ae 0x1fe44248823087a 0x16ec0048851004e 0xbec4c48a1c80cf))) (q (q (w 0x13ac2a68cd50bb6 0x21244118027122a 0x49c5ff40b58012 0xf5c3c780b5054a) (w 0x274c4bf873d0e32 0x1fe401388c70c42 0x24428807b101e 0xda40ca8770821b)) (q (w 0x153c2ed82fb181a 0xd541ab8be10f1e 0x5be2fd8aad0666 0x17d41aa802917c1) (w 0x29ec093832b17ae 0x434421816f0996 0x16ec03385b9054e 0x22a4346873d0e32))))) (q (q (q (q (w 0x214403d880f004e 0x8bc2d240298012 0x210c08685cd1aee 0xa4559843d088e) (w 0x148c0048851004e 0xa6004884b10a2 0x25a41f384f70169 0x258c2bf856500ca)) (q (w 0x19e0048029109a 0x212441183fb0a25 0x92c6528be080f7 0x171c2e2807b0bfa) (w 0x15fc4b1856500ce 0x256c0048029109a 0x22419f81788053 0xe7429e4067830e))) (q (q (w 0x2d64f1848480f7 0x278c086c027118d 0x7060c3878e82df 0x274a0ffc2831439) (w 0x339465842019602 0x1ab426b84d5096e 0x274c3c283a10736 0x2aca104c3cd0e5e)) (q (w 0x1582117c52f0a52 0x822118c1ad0362 0x111c397822f06e2 0xf344e9897f0462) (w 0x5fc20784848413 0xe405e422f896e 0x25b439f4253813a 0xa7e27f8cbe853b)))) (q (q (q (w 0x432151c4d10a29 0xb860bc82a58c42 0xcb2171c2450bd9 0x3ac0b442e59b06) (w 0xd6601388ac8643 0xe6e3678d2b0ab9 0xbe13a802f04e1 0x244a1d6c12b067d)) (q (w 0xb0a1f3c0270506 0x127c4f2440f81c6 0x11ce63f89030827 0x185223ac60903fd) (w 0xbcc17b82c90192 0xa1c349867706d2 0x11e650e86010516 0x22a224fc229166d))) (q (q (w 0x140428d44b9804e 0x13f60e48c6c897f 0x144e1a887010bf1 0x176a2a8c22912c5) (w 0x6745c24595954e 0x17361758c468b97 0x2d8c20085a30b29 0xa722e8caad0b8e)) (q (w 0xf3425b429d879a 0x1fec3fc8805088e 0x1161c580448bab 0xeae1d583fb1475) (w 0x13400e8211129d 0x18844e3817b063e 0xc7e4e9867d118e 0x1766244848d0d41)))))) (q (q (q (q (q (w 0x1b422f7c3cf02f5 0x273a2f8c1310672 0xb4c4a745fb873e 0x4540f8801b0482) (w 0x5f408b836d018a 0x7c619d8732818b 0x106c20e83bb1485 0x17fe29188888777)) (q (w 0x1e72305c1870e8d 0x9ec50e4615830e 0x31606283688c53 0x227a31dc02713a5) (w 0x61c3cd4659830e 0x166465784828cbb 0x6fc0de82a08cdf 0x20246d7889c837b))) (q (q (w 0x217c09d881c837f 0x19fe08482f88543 0x25cc340c0270e7d 0x148c10586838ac2) (w 0x15140e885a68d33 0x1abe01389868b4f 0x1832358c34b0f25 0xacc4f446d5809e)) (q (w 0x1bbe47a83408dd3 0xa2301c603118d 0x19b453546ff95ba 0x160438e466d8a2e) (w 0x2e9c1248ae08e07 0x854581424992c6 0x2022382c81f1122 0xcd415d471d867e)))) (q (q (q (w 0x9fc0118c2311e6 0x24e4135817b04fa 0x22a4346821511b2 0x1804311863f0cbe) (w 0x31340bd42bb804e 0x41417e82ff066e 0x24e450e87370c7e 0x184a396c0270c02)) (q (w 0x5dc19f831d066a 0x27ac6118c8a8e67 0x188c4a68733138e 0x244399c0270c02) (w 0x1cb419b82ff0116 0x22a4346836b06da 0x2e544284767804e 0x1e860cd8b608ed3))) (q (q (w 0x4823d8cc6915c1 0xc2c22980dd01ae 0xe341c58043154e 0x9d40fb88c08617) (w 0x121c2ed41f78452 0xc040c687e48fb3 0x47c1e1899c8fb7 0x2c408f43c38236)) (q (w 0x50c0b340b18242 0x171c2c285948fbb 0x22722c2c30916c6 0x1d0a2cac109121a) (w 0x1c642da47e58526 0x2134552884a904b 0x35b2414c84310a2 0x24c443448378326))))) (q (q (q (q (w 0x22b45c88480907f 0x31ea43ac73d0d8e 0x22164ec8a19033e 0x2e020f6c39f03d9) (w 0x93411948b587fe 0x2c5442e40b98172 0x1e6a126c8610467 0x344c43648bb962a)) (q (w 0x19d633a810c917b 0x9362db84470499 0xdaa465cd1f1085 0x64c43348d9994e) (w 0x232646488d491bf 0x239622384d11acd 0x1522476c9431045 0xdc2d545498772))) (q (q (w 0x1bbe3778714806f 0x16be6b185af189d 0x19f43568917063a 0x134446a813b0c6e) (w 0x23e62798ad691ef 0x2f4a2a7c54f16c9 0x7245a048fb864a 0x24365c6859111fb)) (q (w 0x1922487c0a50831 0x1062324c38d0b8a 0x14d4666491d813e 0x24861418cee923f) (w 0x3492491c3e51af1 0x181459341838306 0x24ee3038a6a9263 0xa8a49fc6091801)))) (q (q (q (w 0x67c14f42a38c0a 0xe561ca8648853f 0x1af2324c4011529 0x68447446bd801a) (w 0x25365f389c09287 0x8b24a7cd1d1a4d 0x6b454e422d839e 0x19b6303866c92af)) (q (w 0x1612185c1c70615 0x24342c74585839a 0x24360c78ca28b1f 0x1024afc60513a9) (w 0xdd40674041871a 0x4660cd8118819f 0x23624b2c37519c5 0x9c1b548d9804e))) (q (q (w 0xe261c4839492cf 0xc2a0f8c60703e1 0xc242e8430b870a 0xa04450817a870b) (w 0x19c0bd43958106 0x17460ce8b8280cf 0x22860a0804b1139 0xaf24b4c0950001)) (q (w 0x14fa4b6c04b003e 0x93449249718a56 0x1692126c2010e2e 0x2c642c085a919d2) (w 0x24962c58a6c8b4b 0x195a111c223005d 0x3405446578526 0x4bc3c440a9800e)))))))) (q (q (q (q (q (q (q (w 0x25de5b9886292eb 0x26060c0816d1af1 0x43a4c3c13b0da1 0x134442949898b4a) (w 0x267604a884e9333 0x249c3c5834b1041 0x26664cc8842924f 0x13223f2c2970fc9)) (q (w 0xdca4d4c4c5161a 0x247c2b5437387de 0xf8469b45658aca 0x1ba601386e887c3) (w 0x200a4d7ccfb109d 0x76c1e049b78212 0x11b43f449b983a2 0x1fa667b851488db))) (q (q (w 0x120440180fd0ef1 0x12c06249bd951e 0x27f45a789b69383 0xa3a4e7c48108fe) (w 0x10942148c1905c6 0x22cc122861285c7 0xdac1b481ef0bda 0x14411d895686d7)) (q (w 0x5624eac31d0636 0x90c0ad4159876e 0x1a84315861b01d2 0x104c52140e98706) (w 0x56e452851f18fe 0x90e0c088e90ec9 0x14041c1c1870f2d 0x14043c684728c57)))) (q (q (q (w 0x18ac28081870eca 0x1e34481462b9ac2 0x34224ebc5010f2e 0x28d40bc49e597ca) (w 0x282e19c878e9413 0x1d2a50cc1870f19 0x42431087f90e6a 0x1b4250dc9c7118e)) (q (w 0x24421f4a23842a 0xc043b94a2b8116 0x292420183a69463 0x100e0c8874a874f) (w 0x15aa519ccbd0ff5 0x28d6114837f06f6 0x31643094a39893e 0x28ee17e82ff11e6))) (q (q (w 0x28f6109808d0cb5 0x27fa158c1030561 0x156a24bc497093a 0x14fa4ffc3ef07ee) (w 0x1c0a521c1f503d6 0x30fc1cb47038722 0xce4471860a9493 0x181630289da91c7)) (q (w 0x293640d85231031 0x230a529cb511009 0x12a41cb4a5f842a 0x9c30044a98d86) (w 0x29ae37c854a8d87 0x2682536c655043d 0x29a40874a778826 0x9ec32c4a698afe))))) (q (q (q (q (w 0x2a560c8875e94f3 0x24b254cc59d0abd 0x111c539492d8a8a 0x2a6e2768d6094e7) (w 0x1d8454ec08315ed 0xa0454e4aa19076 0x2aee232811c953b 0x21b4435883f0d51)) (q (w 0x2e668b80b88d53 0x14a442b8bbb10fd 0x9344e94abf8a5e 0x25260168948849b) (w 0x21c2562ca9d0c01 0x2bae409886d1886 0x216a4d6cc231359 0x10040b64afb9772))) (q (q (w 0x2aea039c07304b2 0xec1e2425988d6 0x28c6ae403b8752 0x61c37343c5800a) (w 0x2a2c2ce81f08803 0xe6403e85949577 0x2bfe5d585668b2b 0xc7a259c8af0965)) (q (w 0x32417687ff0fea 0x271c14482c7035a 0x2a2c3e486d113ce 0x1d72144c6070676) (w 0x2ec43e34607851a 0x3152457c1ad0362 0x369a580c83d1102 0x2f2c5494b07833e)))) (q (q (q (w 0x22b2549c22915fe 0x2c2e437802716ee 0x1cfc49c8973183d 0x2c5627b8bc6961b) (w 0x222c18081db0d29 0x1fbc30086771012 0x1a3234ac77f004e 0x9c50e4b278972)) (q (w 0x22641a58da29657 0x1a5441e888108e6 0x21fc3e787371542 0x36bc01386010fde) (w 0x2a841408dac9543 0xa0634a84a10fde 0x66c0a582e502d9 0x2dc0b0812482db))) (q (q (w 0x13c4456803f090e 0x66c5ca816d0996 0x19c094860c816f 0x2024033c2ff0c26) (w 0x220405b879f068e 0x18844378695107a 0xb3419982fb118e 0x22403e81ff1652)) (q (w 0x2bdc04a8851011e 0x36bc141883b0c02 0x9c43f87cf0502 0x34f46d840b78fde) (w 0x7ac3098c23138e 0xcdc5ca88910e0a 0x2ca416680b7103e 0x23c044807d03fe)))))) (q (q (q (q (q (w 0x180457b809510a2 0x1f3c6d782831076 0x2de3f7802710fe 0x1334065860d1965) (w 0x106c1e38a03096e 0x1b5c40f89d10276 0x1f4437842f118e 0x254428808f0112)) (q (w 0xa0c41d860115ee 0x21fc3e782811b5e 0x305a0b0c7ef004e 0x5b632a81bb03d6) (w 0xb964e380cb096d 0xf1c0b689b30c2e 0x231c36b85570836 0x330a0b6c73f120e))) (q (q (w 0x21846d78027026a 0x16842ac84b48e0b 0x7d4269812f04ca 0x22440dd834d03d6) (w 0x231c36b886f02da 0xb3439f89070c3e 0x22403e81ff1652 0x2bdc04a8851011e)) (q (w 0x36bc141883b0c02 0x9c43f87cf0502 0x58418786890fde 0xec07581bc82c3) (w 0xfc2438125017a 0x11542668397115a 0x3024350807100d6 0x16840cd84330a8a)))) (q (q (q (w 0x8e41a382470f3e 0x20f4440887f1076 0x187c59485970d2a 0x21bc141842f0e7e) (w 0x36bc3f781ff05f6 0xa8a0b6c0270502 0x1b8c0b681610bb2 0x2184437842f118e)) (q (w 0x315c04780890c32 0x25442880b70e0a 0x20ec3008af700fa 0x21fc1408daf0506) (w 0x2de3e787ef004e 0x231c36b813505c9 0x3c4557892a82c3 0x2e41cb8a7501de))) (q (q (w 0xf6436e8039123a 0x58443089e1172a 0x107441e88810182 0xbec34a841b078e) (w 0x36bc39b8333143a 0x2262078c487004e 0xfdc2e080090c0a 0xedc287843b0702)) (q (w 0x2254140886f090e 0x277c404416d880e 0x1c9435b816d004e 0xe640558c570c1a) (w 0x1cdc16680b7083a 0x2bdc0478089143a 0x1f3c6d786011076 0x5b63f7802710fe))))) (q (q (q (q (w 0x5b407881010905 0xe6401388c713c6 0x2db440f40f1883a 0x22457182bb0f3e) (w 0x1afc36088910006 0x1f3c430844f172a 0x36bc3f7887f1076 0x351c448416d887a)) (q (w 0x5ec57085a904be 0x5b426884ab1132 0x11fc080810708b2 0x18843f789df0906) (w 0xf1c39f897313c6 0x9ec20e83990836 0x1b8c43785150996 0xa046d78027118e))) (q (q (w 0x2ec03583ea82db 0x2b842d4819b0b12 0x134426988990f3e 0xa0420d886f094e) (w 0x5b444a41ff8d2a 0x15a0b6c0f1016e 0x24523888b0a8a 0x106c3f78b951122)) (q (w 0x15e243841d0732 0xafc2d48563065d 0x1b7459883eb069e 0xe401e807100d6) (w 0x66c37d80bd0176 0x207c093812f0f3e 0x21840ff8a03096a 0x3c413d816d00ae)))) (q (q (q (w 0x1b5c34a841b078e 0x9c39e872b118e 0x1f7202bc0b7112a 0x2c405782fb1496) (w 0x1e7c0cd80eb023a 0x1a5446b8aef103e 0x1b74463862110de 0x24e407a809b013e)) (q (w 0xa046d7805700fa 0x13c40b44071804e 0x3ac08e87a1015e 0x1c7447940f18336) (w 0x21fc41d87cf0686 0x264c3e0416d8fde 0xbec05880d501ae 0x33b440f816d184e))) (q (q (w 0x2184078879f0256 0x21bc41e888100e2 0x26c04f86dd0d2a 0x18043f7883b15ee) (w 0x24e407a887f0f9e 0x15c03e817b024e 0x231c31082811b5e 0x6645844071804e)) (q (w 0x24c44308899120a 0x1fbc41e888109a6 0x9c43784870a2a 0x34ea058c2811b5e) (w 0xccc0578c2705f6 0x66c075816b02d2 0x145426580b10f3e 0x3d40938071090e))))))) (q (q (q (q (q (q (w 0x24e40bd86dd04f6 0x1f404f809b15ee 0x21fc41d87cf00ae 0x36bc43786950fde) (w 0x180405b88950502 0x9c46386e30c42 0x220408c8aa680af 0x20ec57b827b107a)) (q (w 0x49c43f87cf0c02 0x18843f7809502f6 0x132c02b88510d2a 0x231c371886f0a2a) (w 0x1c61408daf004e 0x47c0b582fb1495 0x1bc0208b30813f 0x2f405f83970062))) (q (q (w 0x20f44408039163e 0x163420240318336 0xfc01e83971662 0x1ac05d80bf00be) (w 0x3bc07680310dba 0x132c038809f01d6 0x21bc41e88810a2a 0x3d437180b7112a)) (q (w 0x20ec57b827b163a 0x49c43f87cf0c02 0x15c428809502f6 0x18841408daf0fde) (w 0x1a540cd8027118e 0x1cc0b1806c8083 0xfc01e83971662 0x2ec05f805d00be)))) (q (q (q (w 0x3b401886dd00d6 0x20f444080eb01de 0x115435040318336 0xccc2108a110a0e) (w 0x140c3e484251132 0x47c04f82fb09e2 0x10424380310f42 0x1a5441e88810336)) (q (w 0x3d405b889510de 0x2bdc13f827b163a 0x21fc3e786011076 0x214404a817b024e) (w 0xa046d787ef00ae 0xc601388c70c42 0x189c073834300d1 0x18343508cad141a))) (q (q (w 0x942108bc50c2e 0x31c13e8bf90762 0x117c07440418256 0x176459834b0bd6) (w 0x17444c8ae11521 0x119c45684250842 0xf1c26284c90996 0x33b4430881f0082)) (q (w 0x31c018879f025e 0x5ec13d827f024e 0x214404a8b1d15ee 0x1ad448b868d00ae) (w 0x22a430086330c42 0x20ec3e788c713a6 0x44c01387ef10fe 0x1a541408daf10de))))) (q (q (q (q (w 0xc605b88950156 0x21fc41d87cf1589 0x1d846d780270fde 0xf1c4e140318062) (w 0x1f2431981588083 0x15e27188c712be 0xb4c00d83130579 0x45408b82f50096)) (q (w 0x18bc33b81bf13ee 0x4246d7883b0c7e 0xe24544401b9012 0x36bc467886109ee) (w 0x202401386010c7e 0xc45ac881f1256 0x17f202ec95b0666 0x13dc1ef89b914fa))) (q (q (w 0x233c189886105f2 0x1f452c881f1256 0x4244fb81bf024e 0x18fc33b805d1012) (w 0x36bc01880270c02 0xbd202ec88b0666 0x19dc07c89c70626 0x2be4018405f8c02)) (q (w 0x14006811080d3 0x6dc370832680d7 0x9d413c827b0066 0x24e4346812700fa) (w 0xc441e88a9138e 0x1d82036c02701ea 0x2ddc21f819b0102 0x26d41fd83ff02d2)))) (q (q (q (w 0x2c341e383eb0aea 0x143443f87cf0836 0x24e4025807d1122 0x4bc3cf8721076e) (w 0x36bc01389c710c2 0x108421f878480df 0xedc03788510122 0x1f3c430872109a2)) (q (w 0x24e4025889110fe 0x1be6d78027138e 0x186435c80810875 0x15d422f86a10c8e) (w 0x157c2f58997076e 0x132c1e38333115a 0x25bc203841b16fe 0x20ec3e7806f0d7a))) (q (q (w 0x2244018883d10fe 0x364060806d0416 0x1ac36e80d301ba 0x1cfc4b988a90e62) (w 0x271c49c804b00fa 0x1be6d7802701ea 0x30dc1e38a991129 0x4bc430896f0992)) (q (w 0xd5c39b879f04f6 0x1bc44c8b7f0666 0x37439f89c712e6 0xc441e86dd01b2) (w 0x82c448802701ea 0x1b66d7806b00da 0x324c21482991129 0x2d540188ba910a2)))))) (q (q (q (q (q (w 0x2302036c03100da 0xfe2019c033005a 0x1be36e81b701b2 0x20f4035806d0066) (w 0x20f4037406b8062 0x1a4019c0310066 0x1a44ad895c80d3 0x36bc17040338066)) (q (w 0x2142034c12701ea 0x26449a87611b42 0x2022036c031044e 0x74407a82a705f2) (w 0x24e403e82791a6a 0x188433b806d04f6 0x89c07a88c70c02 0x36bc03480270062))) (q (q (w 0x36441e8d3880d3 0xa3a036c0690dba 0x15bc2bb873703ce 0xd5c1a788991662) (w 0x26cc09786650f3e 0x24e44e481790122 0xc412d883b0f9e 0xa7446386210666)) (q (w 0x36bc42886bd10c2 0x82c019889101ea 0xc45bf806d0442 0x1a436e80d9004e) (w 0x34b44cb406f907a 0x9ec2d588950ade 0x2264598873703fa 0x4bc3cf8357069e)))) (q (q (q (w 0x22a439880310666 0x1c6013873f12e6 0x265c1de89b11129 0x13ac4d08899083a) (w 0x218426189ab0996 0x24e40bc807d00e2 0x231c45486210e62 0x224407a8daf1102)) (q (w 0x88410580dd0066 0x9c5bf833300da 0x20f403486dd01b2 0xc4037806b10de) (w 0x5f44b6817880d3 0xe143bf406d9076 0xb0c57983010ea2 0x2874199832b1012))) (q (q (w 0x2d544bc827b0e6e 0x1c018883d1102 0x9c4e38127005a 0x36bc019806901ea) (w 0xce0ce8b00805b 0x1e7c40483010efe 0x9ec39b8a1d0696 0x21bc6d7803116aa)) (q (w 0x2264013806900d6 0x23d4676402d805a 0xdc20e40698682 0x8a4380403784ee) (w 0x1be5838c5c80d7 0xbd2038c22111f9 0x202423c80f900da 0x1dfc3cf83390686))))) (q (q (q (q (w 0x18843b0847300de 0x1cf4463828d0c3a 0x220443f87cf143a 0x8ba036c609107a) (w 0x2142037c4490202 0x24ec40f4073853a 0x36bc018883d093e 0x27e4ad8a928133)) (q (w 0x10bc2f3856f1122 0xc443f883b112a 0x2264554881f0e62 0x36bc01388a90d1a) (w 0x1d82055c50f076e 0x47c2ec819b0862 0x2cc417f80ed1422 0x153c58580591012))) (q (q (w 0x21fc41d87cf0156 0xccc2868031107a 0xd2c3cf8a1d05f6 0x2aa440f802d0e6e) (w 0x9c454868d1132 0xb628784871b5e 0x29641968c151121 0x17945e3814b078e)) (q (w 0x1c8445688610996 0x2aa43cf881f005a 0x1a3401888990696 0xccc39f89731152) (w 0xb66d780270e6e 0x1d8202cc2ff1011 0x10dc1fe8851114a 0x225402e85910852)))) (q (q (q (w 0x2ab42fe8b310a9e 0x8e4055c3330062 0x1f3c0aa80590d0e 0x287439b82cd10fe) (w 0xc3c2ee8daf004e 0x93c5574059805a 0xccc55680ab0bfa 0x22b4265802d0e6e)) (q (w 0x2142055c0271b5e 0x1cb43b3807d13e2 0x21fc41d87cf1012 0x36bc01380ab103e) (w 0x225421785d88157 0xbfc30d87670052 0x1f3c40f83371012 0x1cdc166887f1076))) (q (q (w 0xb46d78027143a 0x1ca057c0ab090e 0x49c52c889116fa 0x21840df89f700fa) (w 0x13dc281823d048e 0x55402c81470d0e 0x20f4440887f0f9e 0xccc46386210062)) (q (w 0xc3c2ee8737059a 0x287417f802d015e 0x1664048daf004e 0x108421780291129) (w 0x1e7c1a3861b0bb2 0x1f3c40482ff00b2 0x1cdc166887f1076 0x121c6d78027143a))))))))) (q (q (q (q (q (q (q (q (w 0x2252016c02d0156 0x10246d440598b56 0x1d82039c3c70732 0x10a421b8851174a) (w 0x18c40df40ab8062 0x82c2af80730a82 0x15b4448888b005e 0xc42a785a915c2)) (q (w 0x1cfc4b9873d0e56 0x9ec01388c70c42 0x7442a0888a80e7 0x1d841cc80a104ee) (w 0x10dc055c0ab10a2 0xc403988950852 0x9ec013873d0e56 0x15142cf805880e7))) (q (q (w 0x166016827b00e6 0x6ec60885e71159 0x1d8414284350862 0x9dc48f80a1058a) (w 0x1f3c0e881e904e2 0x1cc46d7887f1076 0x16444c80271152 0xc42d4856d0a9e)) (q (w 0x6fa039c02d04f6 0x15041cc841d00fa 0x188439e872b00e6 0x15144458027118e) (w 0x1ce016827b0b56 0x1cc428839f1115 0x90433082e2815f 0x8c1bb860d0c32)))) (q (q (q (w 0x3040bd893900a6 0x247c04e82c50dba 0x9c45bc82770822 0x14f40e881e90c62) (w 0x324c21580af0a82 0x222c2a2807310a2 0x1f3c2a785a90b56 0x36bc12d887f1076)) (q (w 0x22a4398873d0e56 0x231c310873f0d66 0x2264016827b004e 0x2aa011c03100b2) (w 0x225421484370b3e 0xc4016827b0046 0x8e013873d0e56 0xb6011851f10dd))) (q (q (w 0x271c3e4831313d5 0x27646d24059804e 0x21bc41e88811206 0x2a3442840738046) (w 0x36bc08489c88157 0x24f2057c761004e 0x1cc44c85ed1866 0x20f444084cb1206)) (q (w 0x9c011886f1b5e 0xc04250877e80e7 0x8c4378daf143a 0x12f442840b1804e) (w 0x157c1e38c7f015e 0x22442d58c3d0416 0x16a42b6873f12e6 0x1cc28c80b104f6))))) (q (q (q (q (w 0x9c454868d0e62 0x2be011886f0062 0x2bc3bf84bd0155 0x15b4105855f078e) (w 0x9ec2d585a9187a 0x1cc28c84870162 0x1cfc346873112e6 0x224444580271152)) (q (w 0xc6011886f0062 0x9c45487311ab1 0x240c039c79f1132 0x220428c8a010996) (w 0x2244011886f107a 0x1ca055c031112a 0x2204265890313b2 0x2244011886f107a))) (q (q (w 0x2702039c031112a 0x3e4563817d0602 0x1d843cf81a10efe 0x18b431f828d160e) (w 0x22a430080b10d1a 0x121c039851d004e 0x21fc41d87cf0156 0x2254011886f1b5e)) (q (w 0x67c58040318062 0x1b444c89bb0f3e 0x104c3bf83010f92 0xc4011886f1b5e) (w 0x1e7a036c8a90d1a 0x8c437834b0066 0x13ac46e88608067 0x24ac2c785fd00e7)))) (q (q (q (w 0xcc44c8c250f3e 0x287419983010efe 0x1b43b0828d0e6e 0x8c4378daf0b2e) (w 0x180431f80310716 0x126403985188067 0x8c437838b1b5e 0x30fa036c881107a)) (q (w 0x1dfc1808a1d04f6 0x18fc6d7879f00da 0xc401988950c02 0x300c243801a80db) (w 0x14043bf85190602 0x1a34300806d0b96 0x20f4011886f1152 0xcc44a8a551102))) (q (q (w 0x6e01380310716 0x1f4042876910c1 0x1e7c3b081bf11ba 0x21bc6d7819d0342) (w 0x1dfc250802d0046 0x6c011886f0602 0x8e01386010c7e 0x1f2404c805d1131)) (q (w 0x9c454868d0046 0x30f200dc01b1b5e 0x6c40440238b46 0xb60c58da08037) (w 0x82c26284950659 0x15bc367855d078e 0xabc22285b88063 0x1c1c384860d0d36)))))) (q (q (q (q (q (w 0x7cc2cd857d14de 0xed40278021048a 0x197c5c9826b1606 0x1c5c39f86ed0c02) (w 0x148c63783f313a6 0x17645081788067 0x1b642d486931865 0x23fc09884b50ada)) (q (w 0x1e12036c33b09b2 0x1c9456f4073804e 0xa340c88a8a8133 0x133426789188157) (w 0x2c60c98774815f 0xacc582825d0635 0x2ee10a82a8816f 0x34e3a580850ff1))) (q (q (w 0x3663ba80fd175d 0x105a06fc0df15e5 0x13ac26140e78732 0x3be275890881d3) (w 0x2b62078c0e70a85 0x1f4538411384b6 0x234430a8736822b 0x2dea08bc027103a)) (q (w 0x1d946b083830302 0x1bac3988a3e823f 0x51e01388a913ce 0x56601380950c79) (w 0x35f20b1c1910eb5 0xcec18e4169804e 0x4d4037416d8276 0xacc17e89d480df)))) (q (q (q (w 0x254411418b83de 0x6fe013836c8333 0x17a20fec0270b41 0x9c1b441ff804e) (w 0x93e0138624845f 0x1cba132c02713d5 0x9c39e4275804e 0xa0601389e884f3)) (q (w 0x22c2147c0271585 0x9c55942a3804e 0xabe0138b868553 0x279a15dc02713b5) (w 0x9c60142bd804e 0xb8e0138bd885a7 0x31c2172c0270e6d 0x9c5814327804e))) (q (q (w 0xd360138c9a8683 0x244a1a7c0270e71 0x9c58e4369804e 0xe060138cb486db) (w 0x32021c1c0270da1 0x9c3484385804e 0xfae013890c877b 0x27421fdc0271881)) (q (w 0x9c4784405804e 0x104e013865a8813 0x2ad220bc0270dd5 0x9c57b443b804e) (w 0x11260138a7a888b 0x182a1b3c02706cd 0x9c18f444f804e 0x11560138746863f))))) (q (q (q (q (w 0x17ea062c0270189 0x9c1044459804e 0xa76013829c8413 0x36aa233c02710e9) (w 0x9c1004479804e 0xe5601383948403 0x286a23fc0271471 0x9c3f44495804e)) (q (w 0x12ae01385f0893f 0x36c2267c0270f91 0x9c4644507804e 0xdae013836a8a1f) (w 0x28f228ac027130d 0x9c3144541804e 0x158e0138ac48ab3 0x9322c4c0271445))) (q (q (w 0x9c54e424d804e 0x15e01380568b1b 0x2c322c8c02711c5 0x9c02f459f804e) (w 0x586013816080bf 0xca2d0c02715e9 0x9c0364033804e 0x9e01380ba80db)) (q (w 0x259a05dca7718fd 0x184c19b83190476 0x1a4c17f82fd05da 0x234440e43198c46) (w 0x17062518c668b47 0x9922f2c301099d 0x148c3d245e78566 0x212c42685e98d02)))) (q (q (q (w 0x206c15188188bd7 0x15262a481fc8bdb 0x206c40c8ceb0fe5 0x17ee21986708be3) (w 0x18064098b4b06b1 0x141a304c72308b5 0x6241ac460b8566 0x189e0cb895e8c4b)) (q (w 0xf1c58b8a530df9 0x1fdc4008a89072e 0x156a314c80515ae 0x25ac2b683c714a6) (w 0x18a41c684651346 0x12a4402868112e6 0x18a63fb880115ae 0x1cac4018a531555))) (q (q (w 0x18b63fc87ff04f2 0x18b2318c7f115b9 0x1fe4212869f0dee 0x13843fa87ff0c52) (w 0x1fec403863109ba 0x1fdc265878909a6 0x2fb422c44e19002 0xccc17246299006)) (q (w 0x15b42ce85fd0c5b 0x2a2452983c70ab6 0x1fdc4008a5b071a 0x25cc4028ad70b2e) (w 0x1fe456b84a90d02 0x1fdc40084e10852 0x1e2426987fb0996 0x1892269c7890312))))))) (q (q (q (q (q (q (w 0x134e2698789090e 0xe441ee84f31511 0x134c25087fc87bb 0x13ce2dd82a889c3) (w 0x278c17484e117d9 0x13863fd8487021a 0x267a312c4a117d9 0x1ff427084eb0be6)) (q (w 0x134e3fb880109a6 0x10f4261812705c1 0x12843b581950902 0x20043fb899f09d2) (w 0x4344f182e90ff6 0x1ff2270c789090e 0x121c27084e98c4e 0x1386269880b0f12))) (q (q (w 0x202c3c4848709d1 0x134e26984e10c4a 0xb40938d110ff1 0x10f4442874b14ae) (w 0x278c17484810ff6 0x13fc3b5810d0c42 0x267c24e84a117da 0x134c24387f71002)) (q (w 0x13860b782e8893b 0x1dac0c78bed08cd 0x52c24e87fd090e 0xffc190418f89a6) (w 0x26ac27a85e108a6 0x63c55384a30936 0x134c3fb88010296 0x4e4543817a831f)))) (q (q (q (w 0xd641d880af0c1a 0x18842708101020e 0x19bc0c9810d0dae 0x1e9c3ff810d13c6) (w 0x12743fe84870fea 0x63e0c783218ff6 0x36321ffc1870f11 0xffc3fb880115aa)) (q (w 0x6343b543ff8806 0x2fb405943ff87fe 0x1fdc4008c768807 0x202c19d84ce88a7) (w 0x147a24dc7f307fe 0x15bc1cd44a3893a 0xd24549880514a6 0xc0c3eb89670fe6))) (q (q (w 0xa3405581bf060a 0x67c3b5874b0ac6 0x1a344b984a3033a 0x1ffc40584b90d02) (w 0x256c1ff87f50f4e 0xc1624e8bf5100e 0x35021cdcb590fe5 0x3502251c7fb078e)) (q (w 0x2012274c10d0dae 0x34c1e6850f0736 0x1e8a069c3ff0ff2 0x106c19e807d0916) (w 0x13a41f780d3080e 0x158c36b87d70946 0x1fd43d387ff021a 0x165c4ad850d07fe))))) (q (q (q (q (w 0x1fec1d7876b0e96 0x146426589d909da 0x12743fb8801033a 0x127428f830508a6) (w 0x1bb434040d38036 0x72c2d68914860b 0xcf656582510b16 0x1e34406812d07f5)) (q (w 0x2b2c1998355067a 0x11da19ec4f70036 0x27fc22b86470de6 0xedc39589730552) (w 0x9e4340852306b2 0x1e344158833032e 0x165c1b7882f0b06 0x4043836886df))) (q (q (w 0x2452043c27b0526 0xcf42dd836f0d92 0x72c26584f709d6 0xcf6492801b0b16) (w 0xdbe46d829b1769 0x1dba1cdc1931055 0x30b43c3878d032a 0x6041b78c5d0302)) (q (w 0xacc41241958396 0x20cc406852304f2 0x31f21b7c58b0b06 0x1a0a1f7c35b0b16) (w 0x2dac29181271b0e 0x20cc1b782c3079a 0x140c00a88270b06 0x1ab42fc85bb0d92)))) (q (q (q (w 0x6c0e581c90c76 0x132c19e835b0b16 0x20aa0e4c0290cf2 0x1b1c06c435b86b2) (w 0xd6c553827906b2 0x132c28281c9090e 0xcf40e583ef0cf2 0x42417040d9832a)) (q (w 0xd6e19c83fa8393 0x1c8c37c85cd08b5 0xbf417f86450c36 0xdbc2ac85a886df) (w 0x17742cb88150f56 0x1cac0ca858b0472 0x31d21f7c2790e32 0x115e0ed845384fe))) (q (q (w 0x11de0e18221005d 0x40ed897108ad 0x165c595855908ee 0x115e13c872b0472) (w 0x115c1b782eb12e1 0x16ec2da81af0556 0x165c1f783550bf2 0x6542c582390bba)) (q (w 0xfbe13c87190e56 0x43c2c184070dfd 0x162c0e5855700c2 0x175c58b846c80c3) (w 0x162c0e5810f8052 0x21c3ae4457906a 0x20d42c585a91892 0x17f42fc85c508ae)))))) (q (q (q (q (q (w 0xfbc2918a4d06aa 0xcf44ad80610b16 0x43c4df885a810f 0xd542fe85f90996) (w 0x206444387991066 0x18ec3568061010e 0xcf406c858b0396 0xd6c3cc408792b6)) (q (w 0x10e41b7410f9a46 0x6b4105885712c6 0x11544be831b0262 0x8e42ee85970672) (w 0x1a4c159895b032a 0x1c6439586c30c46 0x364043810f04f2 0x148c3cd4131867a))) (q (q (w 0x16ec03088ba86ab 0xdba030c58b0bf2 0x92c267896306aa 0x1e0c3ca80610666) (w 0x1cac38c810f0262 0x256c04382b304f2 0x65411c85dd0b2e 0x18600d833d01b2)) (q (w 0x21e17a8c1b05e5 0x3663f9850f0ff5 0x43e3de81890dcd 0x4c60058011002a) (w 0x65622384b305d1 0x248a125c62b1af1 0x3843d442f581d2 0xe2c4f7880107c2)))) (q (q (q (w 0xcf61ec84d309ea 0x8dc2ef8c1d16d9 0x2b4c1e383270ab6 0x18ec265871912fe) (w 0x200c529835904f2 0x1ff4269848707fe 0xcf42548805093a 0xf521aac8010fee)) (q (w 0x294c2f4855b0432 0x11945b687f31006 0x15bc25384d3072e 0x20043fb84a9100a) (w 0x1a9c31d897f0996 0xfd426d84331232 0x101c24383ff06b2 0x1fd43ff849d0ffa))) (q (q (w 0x17a4513855a8433 0x15bc402880314a6 0x2a0c48c88070d4e 0x1fd43ff838d075e) (w 0xd6e40285dd0fee 0xe741d289ad1231 0x15144018a530a7a 0x201c5b687f31362)) (q (w 0xd6c1cb821908ca 0x1e9c3ff87f90952 0xfd426584d30fea 0x18ec4bf82790e56) (w 0x2a9c3b5810d0c42 0x136c2ee87f71002 0x1ff439087fb06b2 0x8661ff8487093a))))) (q (q (q (q (w 0x200455384870c51 0x139210cc2190fee 0x200c4de8ac10882 0x121c21287f50ffe) (w 0x12743fe84d302aa 0x20043fb8aa707ea 0x12a41f587fa86b7 0x1fdc4008aa70ed6)) (q (w 0x1b1c10c835b0ff2 0x12743fe835904f2 0x1ff21adc3ff090e 0x2a9c3b5849d07d6) (w 0xaa21cec7f71002 0x2621d7c44108c6 0xebc272869f088e 0x1ffc219835b14a6))) (q (q (w 0xfd426981550fea 0x1ff424383ff06b2 0x86413c8719093a 0x13941dc807a8133) (w 0x2b741ce8a53075e 0x202c4018099100e 0x1fdc3fa87ff0432 0xfd426981551002)) (q (w 0x1ff424383ff06b2 0x1ee13c872b093a 0xd5c2fe86490641 0x26603d84d30a0a) (w 0x16dc15e82d50b85 0x235209ec2b7027a 0x1c9409e860d0112 0x941d8869f1232)))) (q (q (q (w 0x13842238599099a 0x9e438c86c706b2 0x200a09ec10d0c42 0x201411b83c7064e) (w 0x4f43fd83dd1512 0x1ffc24380990fe6 0x1ff41ff87f50f4e 0x1f5c1f68391093a)) (q (w 0x1ec269880b0a0a 0x1ec19e87ea8133 0xffc04c87210ff6 0x4f624e87fd090e) (w 0x1ec29086db14a5 0x12743fe87210ff6 0x201c1ff84870132 0x2aac4014219827a))) (q (q (w 0x1bdc10c82790e56 0xd543fc84251822 0x1c843fd87d7027a 0xffc24383590ffe) (w 0x1fd404c849d0ffa 0xe2c24e84a48133 0x1f8209ec07b0722 0x1d2c19084f515ae)) (q (w 0x1ff4269813d0336 0x4f60c7807b093a 0x94c0a281490f51 0x1d2c14c819b0232) (w 0x132c214842b100e 0x46624383ff06b2 0x5ec35081070fd9 0x1f426d84350906)))))))) (q (q (q (q (q (q (w 0x106c405874b0732 0xf6447c88a5082a 0x1e9c3ff81190ff2 0x2641f684d30fea) (w 0xe2c252813d0fe6 0x1b1c1ac807b0722 0xffc086862104f2 0x26624e87fd090e)) (q (w 0x40448c86d508f5 0x133409d83b1004a 0x1fec33784e10a1e 0x18ec36386ad0132) (w 0x1ffc243835904f2 0x1ff41ff87f50f4e 0x1fcc03d83ed093a 0x4fc374407b827a))) (q (q (w 0x46616c82c08133 0x1ff209ec67d0c75 0x2d4086413f9976 0x11242f18200816b) (w 0x526159844707f6 0x6040ce89bb0f2d 0x176c17d830d0a3e 0x1a4c3ea85370a66)) (q (w 0x72c0e381cd0d86 0x21640978448831f 0x242c4eb84cb09d6 0x63e00d838f031e) (w 0x242a100c4e110b1 0xf1c25e421989d6 0x21e42b785230ab6 0x21245f38a6110fa)))) (q (q (q (w 0x1f5431d845912fe 0x1ddc07e82010432 0x20040c784870942 0x14c40e6801b17e2) (w 0xe4c0e581c7071e 0x82c09d8740831f 0x7342b28567078e 0x17e419981c70a62)) (q (w 0x242c26585350a6e 0x25a100c859102e 0x7406583d3015a 0x228c6b18a0311ae) (w 0x1efc20388df05ca 0xccc0c78867105a 0x18ec35686c30c7e 0x205c42c820110f2))) (q (q (w 0x7341ae84f70996 0x14d429b85f90396 0x280a056c25b1216 0x1ab40568849079a) (w 0x216410088790c76 0xd7427b84cb102e 0x14dc2fc81cb039a 0x1622056c90b0a6a)) (q (w 0x21e405680010276 0xd7427b88590402 0xccc0e581cd102e 0x242c29a85370bf2) (w 0xd6417d87d8815b 0x132c1998533099e 0xd5c3cb81971216 0x219c29a85370bf2))))) (q (q (q (q (w 0x17a2056c0ad031e 0x331442c42018ade 0xf1c214884914c2 0x219c1c985310aca) (w 0x73405687d5031e 0x86643e81cb038e 0xf1c21484bd1091 0x86443c85230d9e)) (q (w 0x63c433838f10fa 0x18ec4bf8bf10faa 0x72c0e381cd015a 0x2db2056c01b17ce) (w 0x13b4484418f89da 0x64c3de415182a2 0x72e46d809b038f 0x1b1c0e6c8d30909))) (q (q (w 0x11d440e421984f2 0xb5650f80b284a7 0x37606e89490221 0x280216ccb2505c1) (w 0x2b42d2430d815a 0xcf605683968643 0x24521aac0ad1205 0x2b44cf435b815a)) (q (w 0xe3e056849886bb 0x2972009c0ad0025 0x2b452d4393815a 0xe7605684f0872f) (w 0x2a9a1d7c0ad0f0d 0x2b43a143b9815a 0xf860568af087bb 0x314a1f5c0ad15a9)))) (q (q (q (w 0x2b462a43ef815a 0x11560568c9c8873 0x268222bc0ad17bd 0x2b44ec4463815a) (w 0x1266056871a88cb 0x11ba116c0ad0459 0x2b42e5446f815a 0xeee05683ba893b)) (q (w 0x339a239c0ad08e5 0x2b41e144a3815a 0x129605686fe8787 0x3552259c0ad18ed) (w 0x2b452444bd815a 0x11b6056846c89a7 0x1f9224bc0ad092d 0x2b40ad44e5815a))) (q (q (w 0x13a6056870282b7 0x3142278c0ad1311 0x2b425444f5815a 0x2ee05680ba8953) (w 0x2caa056c0ad185d 0x42405a42ef85de 0xe740a2816a89ff 0x24ec0c58aa882d7)) (q (w 0xdc427f45038676 0x644595437186ea 0x13fe27b824a86eb 0xe5a282c23d0fc5) (w 0xce469744ef89de 0xdc61b887f48a43 0x14c6045813902f5 0x7921bac28d06e9)))))) (q (q (q (q (w 0x2f8a299c8c103ee 0x23044b44535812a 0x6ce03e81b30f6a 0x8b2161c2dd0585) (w 0x8a40fb8979144a 0x88e0e1822283ef 0x120216ec3cf02f1 0x6343b743cf819e)) (q (w 0x15961b885fa8a6f 0x11122c1c90f08c5 0x9a40d582ef0ffe 0x241c361836d012a) (w 0x18322c4c3710d02 0x2361b88093011a 0x5e2049c18d0ef9 0x16661b8817d192a))) (q (q (w 0x12c09a80210d49 0x2cc17080b5091a 0x16961b8844709c2 0x299a2d6c10909c1) (w 0x331c3e145b794d2 0x13c22e5c1ab0362 0xdc450a44f18b6e 0x6c34c8aec8b6f)) (q (w 0x1f409381f68b9b 0x33b22ebc89d13ee 0x45c1c1862104be 0x168c3ce881d021a) (w 0x49c0e441178c2a 0x1d7a2efc8070b47 0x6240c2886d0176 0x177c0c4c79d1a3a)))) (w 0xb620a2c145002a 0xf9444b42d98312 0x103620686748bbf 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,139104395919567),(7,10552519497145680920598),(9,98967590600851),(11,657604719695413264),(13,114),(17,1085497817961980074),(19,2535566149850446600698311792255010),(20,139104395919438),(22,1288072925815160849),(23,96768768688296),(24,7708211984171665776226566818062434),(25,1382802750310584181911351040286974821047517218),(27,1085481321462358158),(29,8560262141533687586951),(32,12766061198457352970266),(34,1053970420540760265),(35,455612715245090992391564951686),(36,1053962174136443084),(43,20771215915279992792381778674554478618),(44,265743168031686678),(45,7158129430352400441490),(46,389297982911288834015222613252523987976198),(47,2250768520160596983833),(48,139104395567159),(49,8154375214670621786268),(51,26125456894393832926306953222071927337765434376198),(52,4611951758295341178894),(53,1103511113872875695),(54,72842392727668087144579101),(55,12766687287315840753683),(56,139100771705005),(57,481935743771099215),(58,15839617194),(60,130302598029450),(61,14563565622),(67,767611684168065468537604784168),(70,14351922699557398528015),(73,131951596797985),(75,1582191371073917348503010435743750),(76,4243160996958571937803),(79,1135039063264813231),(84,113259563843727),(85,68727060520977),(86,123708749922464),(87,117269494288334069109948482),(88,123155503128600),(89,2147663886),(90,5503500310),(91,6369444173129812637842476311650351),(92,70728580684588718048231560),(93,1013430325701976209),(98,3568508561317665567577733999289327619024273418),(103,2028471242300489109506482273075206),(104,13355924648406880313355),(105,15100780598),(108,981886976972292110),(110,14161666199),(111,16443138203),(112,120960977551507),(115,113808983547975),(116,1139534415481421978),(119,139103322202307),(120,108206498447123605403295782),(121,534854176828936409132123234440),(125,1139545412074217688),(134,428),(135,8264843986837359869985),(137,8670987639222432776239),(138,96218677035023),(139,8855274910680699232282),(140,12685099187),(143,1013430325702000673),(152,123158389817377),(158,315),(159,9298167869499830091808),(160,1825580289944514897476308764278790),(162,1080984317495238768),(163,37783175028475312430604314),(164,4612203982416274448410),(168,1013430325769355419),(172,43433863675930),(173,8301967174510170022033),(174,76170628652458287556034715),(176,50032745381907),(177,9664512033),(180,1441214007192518703),(181,542278190656160757165270925459),(182,1414199008578461746),(183,343),(193,157234122432537),(196,8855423550362076708897),(197,52174531574135881641439197620817240110),(199,1013430326775996573),(202,4243165518152599814166),(204,113262784274447),(212,80273610948643),(217,581894085302017836608321011727),(218,873792345753075846),(219,873796744135131270),(220,124804368777350),(221,14905419600110310195234),(222,72542707310811151143616646),(223,175925618933792),(224,113260167282721),(227,1008886590141939745),(228,3691249690),(229,8265073670418691309601),(230,1540344881544314902),(231,107214464712872),(234,2089335797133173826439968242941962),(240,10847144907794660253702),(241,788223404620783751),(242,11275657350),(246,12618090917005437296662),(248,68726725247035),(251,1058448728514576526),(254,1657386792527921200),(255,1711436585663037500),(256,4612203994514123972650),(257,8855274888140710928435),(260,563013182521303119),(268,113808983605270),(269,163425616307353245215308726278),(270,10994736874783114616842),(271,10994736881380184383498),(273,129204428857517),(274,1085496717980688557),(277,1058470171944280203),(278,810744151738220686),(279,175925887434784),(280,199018785882147),(281,916146359274931756155043266610),(282,1053944578930204810),(283,1053944571010342955),(289,15100772385),(292,9335137998015013798062),(293,139103053250593),(294,1053962167357694002),(295,37782916774058281973399612),(297,8855274856800871374880),(299,138554573168781),(300,7859263322892843270280),(306,30790016974870),(311,792729753094307879),(313,14315231909132372639788),(314,409872651369660486),(316,420),(320,32438948806682),(324,4612167936025257263121),(327,517970588104065103),(334,486447589735653418),(335,8301958157414907936913),(336,1080983769819512859),(337,517972787932479526),(338,287),(340,63779392733266),(343,32438814507037),(344,1396148323769171987),(348,11289668611578937106450),(349,68727262249052),(350,32989308665882),(352,12483723443),(353,139102986330258),(359,79171347406902),(360,1819518574713471015),(361,175925887426585),(362,113812741292054),(364,72543629724582628027138070),(366,2213875024315052933142),(368,2147696662),(369,43435675926542),(370,4026925088),(371,8560302681626110263457),(372,1540294300586934294),(375,247724370401951767),(378,1139531116342100001),(386,359),(387,14462504088657352523800),(389,116011966996633),(390,1013428676837523613),(396,71952335094390630085134960507564015639),(399,145657469730896578290034604044681839067154),(400,1085496717980836020),(403,517972787932512298),(414,116561924391106),(415,14351864157160289263626),(416,26391433527334),(422,436899747497205792),(423,1441182670238515217),(426,1139534415615557826),(428,53332488683552),(429,1139532216458084546),(430,123709622419650),(435,71946493676244855658828510660783128590),(436,463901001410535438),(437,7870515857365382719099762496520224),(438,43433863675926),(439,4126125166682962754164105734556009662746296354),(440,67),(441,32040223946947669726396426),(442,7583760401),(443,29922832695026112912244742),(448,53332421484570),(449,32989308600346),(450,1441182120080048145),(452,139102919499964),(455,1013429226861772953),(457,9335115471219307643074),(458,270241818313179153),(459,76473413581743948660539586),(461,15033983009),(462,995415927595483293),(467,76472675495781827469353018),(469,8634071641874379636930),(470,117570471175457090050416663),(471,139103321997472),(476,119310703411353),(477,121510599188622),(478,30789479874577),(480,93469629595694),(481,547231159739103878495264227476),(482,113812004266123),(484,2028466290842674116885172300431366),(487,465522895184273123025074393872189741940742),(490,12175256455500821782538),(491,139102919286941),(494,98968060395688),(496,9335038905077571535002),(498,1139531116342124698),(499,508963386433069070),(500,8634062630277010899082),(501,1013416579323601041),(503,1013431425213661341),(508,1058448728716075162),(509,517946946456313882),(511,442401),(512,702641815480746017),(513,10200809486),(514,50031738748950),(516,29319845736440270149992480),(518,48383813402639),(519,14161445043),(521,463901001343385614),(523,50583642456090),(524,113812943519879),(534,131956429406352),(540,123708078555293),(541,557129238669591922964911570999),(543,247615513981974117185715519494),(546,1072086299601816100144589045774),(548,63228093358106),(551,175925820325917),(553,487302960712060675306353483506986502111266),(554,8043622688235273388188),(555,98967590625448),(556,56630755057686),(557,112443752373284640605503538),(560,131955220553782),(561,1013431426891710658),(562,1013431425616593053),(563,8080367511959618453526),(564,61662374952286191237669000),(566,8892375600152152965314),(567,8302025737250526142609),(569,1139534413803233425),(570,62126165450784),(571,102816149790893),(572,1745010702),(573,1558308699096301594),(575,11806974655902626807840),(585,123314123386405014953541657),(586,113259361599514),(587,1058469622054510786),(588,101716369694873),(589,138550947807286),(590,123708078530713),(591,106394327247843223807918159),(593,98967926169768),(594,9335137998013537468494),(596,8670956122272788218050),(597,50031738830877),(601,123708078530705),(604,413),(606,8892344073854578655426),(607,1139534415279685789),(615,4026990624),(617,1085484072120631472),(623,2535581007247792759327057645002784),(624,63228026224662),(626,1085466478256726191),(628,1085496716705767618),(631,626470204061641928775583727810),(632,9335137998015014060238),(633,134697892724818),(634,123709756555424),(638,1139542662825083061),(639,139103053766689),(641,53175488817531951890484527190117826592),(642,2150183024433192946639856491315210),(643,481917599077490714),(644,1135028616763613340),(645,8670987648569691291822),(647,50031738748942),(649,1139540460647653546),(650,50031806079018),(651,11437499272096421175318),(656,172627285393437),(658,503638508409663170661393010583121042931746),(659,129207784562827),(664,1288079526508888075),(665,1058448728514478214),(666,113252852097039),(667,13087473697),(672,3800385095994014294027),(676,7464206541237453734074509424951330),(677,1621357445551554600),(679,16174669993),(680,9335137998015013806255),(682,131957033337000),(684,11878727712),(689,3689646078158121992209),(690,34155844189823362929139746),(692,8707921662516351344815),(701,13429734148749316948012),(702,13429788193594314162220),(705,68010231800605601567203463),(706,76473229105281717518114969),(708,43433930907680),(710,130869909619361766283935761),(711,1080994218401956027),(712,265743167159246874),(713,1135037413930541228),(714,896294946431492128),(716,122414291183444772698456086),(719,7637438494102201303062),(720,2213875027614258954266),(721,10402324512),(722,284757040223115857019732754454),(723,72846414545774203305271335),(726,63228026224695),(727,63145347823026137458639241922992365619),(731,247613398214215838445227622410),(736,7416419864085382987921),(737,1675407238955171892),(741,24025620515),(742,6936818025666395824202),(744,123709756252313),(746,104580717454789895864631322),(747,10552596058890377289760),(748,15052993577442018426946),(751,72543629796624279012343920),(754,32989040082969),(755,517946396499173398),(756,517973337956999210),(757,8634004031248475471914),(758,8633913959253377761318),(759,2213875024315052933134),(760,108207494769468566795665455),(767,1080927140004585571),(768,67707889516590669651984416),(769,28723617905),(770,563013732344275036),(771,1053921485226065969),(772,120906233110587044828446770),(773,4243233054552609906714),(774,14351864145614343323654),(775,120410415939723),(776,14647012050793696149510),(777,14315123789751604543522),(778,131951865233441),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3449143),(783,3481969),(784,3514655),(785,3547451),(790,12683968544),(791,3547417),(793,3514653),(794,3383583),(797,416),(799,3547423),(800,14499591230488700059682),(801,12212194965348715659298),(802,14794739135668052885538),(804,15906595021),(805,3383631),(806,10884029392041627942946),(808,3186987),(811,1085484071449387181),(812,8389001245),(814,128653330300961),(815,3547439),(817,2271877479334687806636249575604240),(819,3186995),(822,37783174879837282938126358),(823,1540350927046377542),(825,1008905284121591904),(826,5906153494),(827,3547447),(829,3383611),(830,3416379),(831,170427993702438),(832,424),(833,58830449360938),(834,13208332681418425950255),(835,2515266397298923014271456770277404),(837,80273610948709),(841,3547457),(843,11142090152090762821673),(845,14647165200672710262850),(846,3285353),(847,14942313105852063088706),(848,15052993570294320398402),(849,80273610948710),(852,896344759624742161511382515786),(853,262466865186225991416331452422),(854,3416411),(855,481918149437308975),(856,1008892086827352125),(858,3514703),(865,432),(866,132504641462417),(867,3449175),(869,107212048482320),(871,13356005721448725102666),(873,71032730817082910458577057),(875,3514715),(877,1085496717980950733),(882,1080944184179867760),(883,702641815480746012),(884,517946396431958042),(886,3481959),(887,4611951758295341178902),(890,1053922586415644778),(896,134702725243050),(903,1441220604195176496),(905,16174678121),(906,1288061931168702486),(907,3416435),(908,3449203),(912,563003285842886688),(916,1013423729370775712),(917,3449191),(921,136123914096138964260731154650879536218118),(922,1288072926284955665),(925,11806425144171730042905),(932,4243165518151660650518),(936,9335151511563211866284),(940,810742502202146832),(946,10470228001),(947,247611886577249404253492232224),(977,4243161012899946897422),(980,80273610948662),(982,837749804301860922),(984,139104396075177),(988,981864992377716826),(990,1008886590141939808),(994,1053958323832209555),(998,1288072927828508689),(1000,86447494243346117275418638),(1002,1135006073687965820),(1005,30239925411854),(1007,1950089428668301334),(1011,131956428898358),(1013,113257281757238),(1014,15089733922307694616582),(1044,13651644576718465384498),(1048,14698537165),(1051,15033630753),(1055,1053965465825337440),(1101,2629919),(1102,157233854021646),(1103,68722698223645),(1106,113813010899089),(1107,1008908577555570715),(1109,13893189647),(1111,1630431714076123171),(1113,14020966716625668972576),(1114,111611974221965),(1115,9298240006267967594703),(1116,1053921485226066017),(1118,1080987066072694873),(1119,129206509478030),(1121,11142297321521979711530),(1122,1441214006924009504),(1125,103371201285271682999320598),(1126,113813010628679),(1127,1288079525166899232),(1130,1288079525166710798),(1131,1288082825849298958),(1132,96723363809133163582980128),(1133,15033565217),(1134,1288079524898275357),(1136,103366643884202),(1138,37783175050993310500126742),(1139,1139543212648317130),(1140,15100805273),(1141,1139513522008596634),(1142,1597518),(1143,3383643),(1145,14315123789751940145186),(1147,309519770017737200168606105614),(1148,139102919450829),(1149,66195846811884692344004763),(1150,139100771688618),(1152,1134987379708313724),(1154,1139531116141191322),(1155,3481903),(1156,14765744323),(1160,2066283061724913549334),(1163,3416445),(1164,14315123807345938333762),(1165,1085491219953033423),(1167,130304208887976),(1168,8855491099951259574315),(1171,138550948626493),(1172,102265051201597),(1174,1612416773058781282),(1175,1135035759427665981),(1177,1008926173768187931),(1179,102265051201563),(1181,1441220604195176480),(1182,16174678125),(1183,1441214007192444960),(1184,981863891188064346),(1185,15100747921),(1186,119852807610407),(1187,1135037413930401964),(1189,102816753819802),(1190,1135039612953886941),(1191,10552618576337484054640),(1192,2170465435547780508135207559380998),(1193,16175169585),(1194,16174678185),(1195,262473513392659557448776220682),(1196,8633913992245169733770),(1197,227),(1198,129207784136843),(1200,131955220553745),(1201,1139543212648317098),(1202,284756435243629658348332335110),(1203,175925887369248),(1207,990912328639144083),(1209,3481963),(1210,85768014315547),(1211,9298212975317508284491),(1212,842269349196808334),(1213,96218677321870),(1214,11585073225236054728730),(1215,3416427),(1216,8265132240304329556001),(1217,16443400338),(1218,13355960682153647882282),(1221,14698438810),(1222,170428060852274),(1223,129207314800655),(1224,139103322202328),(1225,1058466323049865370),(1226,131951059410991),(1227,14020088508102268911676),(1228,9298140911124588765262),(1229,129207717552333),(1230,1080977167783157775),(1234,1103503417425625244),(1235,129207314800838),(1236,120410080493714),(1237,120410617782426),(1239,131955220676679),(1241,14942272563556993163270),(1242,563003285842837578),(1243,835607),(1245,1441220603993653277),(1249,12765709902292852490266),(1250,1139539913509298381),(1253,113813011087375),(1254,396361849333006350),(1255,188030313496658),(1262,9335151511563212128460),(1265,3514711),(1266,119859250954267),(1270,35365286459720864111280180),(1273,15101296673),(1274,15101296729),(1275,157233854021658),(1276,130307229155533),(1277,113812876836939),(1278,188022394601527),(1279,199018786078797),(1282,60487216347533177735584826015986638892),(1283,891425031278863905493223014470),(1284,3394610782210772647958),(1285,927827290380279867),(1286,14905419600110645796898),(1287,123623216890462264228954122),(1288,15089999657227509891106),(1289,13892698187),(1291,12765709907790410670109),(1292,13087506465),(1295,13893156879),(1296,1058459725644292241),(1298,102816485294234),(1300,98967590600758),(1301,247615513981987630186171219983),(1302,57491443542417847953778846112267059206),(1303,1139531114798727325),(1304,981868287690743863),(1305,119859250118683),(1306,129205704024239),(1307,113812741644303),(1309,7870322672225898957079418149060642),(1312,1139544860908806301),(1313,1612345298024603689),(1314,9298240006267967471818),(1315,1135039612953886923),(1318,1053944575104409658),(1319,70729023428980979902242951),(1320,1099005866924220569),(1321,128650578780214),(1323,157231907807249),(1324,1058449279075868826),(1327,91277847448039477437923375),(1329,157240565096480),(1330,104581381537576552160452686),(1333,1837530227665338408),(1334,14905446625006609326090),(1335,307042983687456028022492430370),(1336,96218677100678),(1337,1558308699096301627),(1340,11879292957),(1343,1378133375638200343),(1344,13318999609771288756258),(1345,9298244509316899504322),(1346,102815746965650),(1349,68723436552224),(1351,1540287703315791951),(1353,9298240006267967332527),(1354,131951059927073),(1355,8634062628074497917066),(1357,1013431426891251745),(1359,1139544862318362829),(1361,188024206442515),(1362,13651108587333000847410),(1364,1441220604195110944),(1366,139102986395829),(1367,103366643843242),(1368,247605539200129040543652315146),(1371,1612416766616059942),(1372,262466865186225991416331493382),(1373,563012082002780192),(1374,896312544523829383),(1375,24832065637),(1380,130306826453197),(1382,157240564908046),(1383,120411087610010),(1384,71032730812578761746538634),(1385,14564319434),(1389,3506273),(1391,112443752373284640605765714),(1392,139104396075184),(1393,123623216890462264229077006),(1394,1338782651207984607975840436797446),(1395,15638061258),(1396,1666430276136091730),(1397,76171182081785596146475040),(1398,103366643761299),(1401,16443138194),(1404,102816082509963),(1405,8043343422169838641184),(1406,1058470171944542378),(1407,9298240006267967348906),(1410,11437499272096421175334),(1415,123151745146919),(1416,15637995654),(1417,14564253830),(1418,1139531115805499549),(1419,16175169737),(1420,129207784546474),(1421,113259361722383),(1424,131955220594785),(1425,927843788289327131),(1426,1080966175620202523),(1427,321),(1428,62126433886240),(1429,3758489632),(1431,68723436568618),(1433,1008919578711826490),(1438,102816753819818),(1439,101716571013289),(1441,1139539913509134509),(1442,1139539913509036205),(1443,1080966174814773306),(1444,1080983771161567322),(1452,1058470170803527855),(1453,1080987063388069905),(1454,15101263905),(1457,139104060137653),(1458,132506721837225),(1459,1139544862318485692),(1462,990912328639144093),(1464,13355929156955920621615),(1466,1053965468308422745),(1470,8634058125027780444298),(1473,123709756276893),(1476,113253321924623),(1481,13208386729564038815782),(1482,129207314800782),(1483,138548935098401),(1484,13208337187767436369967),(1485,96768767614991),(1487,138552290541639),(1488,8634058125023820988550),(1494,103371422700243763445039126),(1496,13355924648408021327914),(1497,129207314800775),(1499,7637744776267170939016),(1502,1062978719843836079),(1503,124806650757288),(1504,247606446115881703097323814922),(1506,15089733908563463725062),(1508,1085463728873414798),(1511,120410617364555),(1513,66195846802871445708161179),(1514,129207314800840),(1515,1139513522210095258),(1517,1053941280395296874),(1518,846779546028318867),(1521,113254932537383),(1522,119857236893723),(1524,8265123242997524987979),(1525,10552375365460568571926),(1526,1245207),(1527,9298239962829606887517),(1528,98967590600806),(1531,563012083009732650),(1533,170428060852262),(1534,3367548648892260790728930442054176270729756678),(1538,1008919572671488015),(1540,72541969418522507976229004),(1541,10201382945),(1543,1711436585126035516),(1545,9335110967618539217053),(1547,747805852612901954708832616486),(1552,1058466873409659027),(1553,14351864159359312551942),(1555,6510051384),(1556,1085496716705767594),(1557,1085496717511073962),(1560,792729752825872427),(1564,707149264271351942),(1566,128104917229738),(1567,16174882992),(1569,563012079788089376),(1570,1612416773058781222),(1571,108816532138533191453835302),(1573,767614100285683728870908674075),(1574,2028404386283927211470834052063238),(1575,14020088509750865256508),(1579,14942159963120948363279),(1581,581900130890490747562029564038),(1583,139103321694353),(1584,132506990272657),(1585,123709554925713),(1586,8633913992795529773222),(1589,139104396075057),(1593,123323641973908741550309414),(1594,59485224696296469153607600217912557602),(1602,1080992567254663265),(1603,13208332681419029930031),(1604,16174620817),(1606,1825612478804273427330400673480719),(1607,2028481147634302775413469117235206),(1611,1135020364117450849),(1612,1135039061318140001),(1619,1135039057962598461),(1620,1080983767806246939),(1623,14630469655),(1627,76472675437228434505547921),(1628,119857237680263),(1632,76472675473257231524511897),(1634,563013181850214474),(1637,9298240005716868702286),(1639,7859141725703172726934),(1640,1139540462795194525),(1641,1080962878159519856),(1643,13651108582384392953911),(1645,8855446074956612452486),(1646,122407096840672632358789126),(1647,6789122479188201341017),(1648,986403780672307293),(1650,1558304301049856011),(1653,108203104088588605979025455),(1654,1288061931168702478),(1655,8855491099955487432747),(1656,1135026965348057115),(1657,927843781712404495),(1658,837755302261776400),(1662,1134990677303369817),(1665,71032730817082911062605962),(1669,113257281798241),(1674,702645111263797276),(1676,9298240005718076661856),(1678,1080949682677350433),(1680,120409610993820),(1688,8633913992243559088167),(1689,1360149213027319846),(1695,101553901269623918823596043),(1697,120410416210059),(1698,203417369329699),(1701,109412029908202684592807978),(1702,1085481321395208337),(1705,113259898847265),(1707,114856807863553935649718301),(1708,14020088508102268911645),(1712,10470162465),(1713,1558296054712647739),(1714,1134986279256711183),(1716,123159127375905),(1717,128657893703713),(1719,119857237147681),(1720,1080987069697179706),(1721,132502896386157),(1722,123159932780577),(1724,15033663521),(1725,1085463728604979342),(1728,79167991635984),(1730,123157785034785),(1732,7158178969948368552070),(1733,131948911910951),(1743,7600851288121295372422),(1744,1288072926284922897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a444b80e916b5 0x213c40e879d010a 0x2d6a034c1810ebe 0x1d7c0238069033a) (w 0x11e4278145000e 0x6040cd86ef0f39 0x1e740c486ee80d3 0x1a408d803f02d6)) (q (w 0x540db80d5054e 0xf82034c007001a 0x42403488970b82 0x3541538145008e) (w 0x1c0068015036e 0x464403881d01c6 0x11e16082d7038a 0x1a643688bd093d))) (q (q (w 0x132c03484ed129d 0x43436f86210986 0x213c07181450972 0x77c6264047808e) (w 0x1f417c817f1486 0x29c4084898d058a 0x21ec3e588070582 0x8441058523054e)) (q (w 0x1bb40868621103a 0x413c861d0d02 0xf1c444832719de 0xdc44c9888f0992) (w 0xb440ef861680d3 0xdc4084898d05f2 0x6c00380688233 0x11e023814501c6)))) (q (q (q (w 0x692034c5cd1111 0xf0c0af835f01d2 0x1f405087db0efa 0x201c557897b167e) (w 0x63c436411b99a6 0x1a20b5c1890326 0x354153811b0646 0xafc26483c712de)) (q (w 0x5144d58993111e 0x11c003800d036e 0xba034c01501c6 0x70c5ee822104a2) (w 0x1e72034c04700d2 0x57c0bd80b3075a 0x1df450683c318ae 0xb4c172836b05f6))) (q (q (w 0x30400a8333099e 0x1cc4459887b0f96 0xdc426584b90d1a 0x19c12382e48237) (w 0x98402e855f05fa 0xbe4047808904c6 0x25cc084898d113a 0xdc413c861d0d02)) (q (w 0xc3c253887b0f96 0x40b5810d0c42 0x3044c9888f00d2 0xf1c4038015054e) (w 0x51407180470992 0x1a608480b280cf 0x4403811b155d 0x5fe4ce80688237))))) (q (q (q (q (w 0x27c08686210235 0x26ac15f896f01aa 0x19c0b5889707d2 0x340db80e3008e) (w 0x27e00a8145000e 0x8a408dc17f0001 0x201c00a816b013e 0x38c006806707d2)) (q (w 0x201a04fc047028a 0x1e7443681970236 0x8a42fa80748237 0xf94074811b14b2) (w 0x19c1f4896f013e 0x11c0a280e3001a 0x1f45ca899c80cf 0x444488070826))) (q (q (w 0x19c198820b07f2 0xbc4242409f828a 0x10544d7411b8546 0x10f42dc811b0732) (w 0x278c38b83c70992 0x148c086863b0d06 0x223c08dc8071112 0xcc4105801b013e)) (q (w 0x862033c14500ce 0x27e403843d0212 0x2a54059416b80fa 0x42404f80a102d6) (w 0x2e543e2409f900e 0x27c0068007014e 0x2e542ca89a6814f 0x11ba0b5c43d0f8a)))) (q (q (q (w 0x24c43684ed053e 0x540b581930312 0x201c04f80d7028a 0x17fc2dc4093814e) (w 0x18ec38b88070566 0x24c40e843d111e 0x256c68140a78036 0x3404f8093014e)) (q (w 0x2c9401385de8127 0xdc440e887b0f96 0x440382b30c16 0x24c4c9888f0036) (w 0x21b2013c81d028a 0x27e54a81930966 0x187417c801f0166 0xbf43098c2304f2))) (q (q (w 0x207443d87cb05fe 0x84415985e706e2 0xc6c40e8993111e 0x5407a813d063a) (w 0x225c19d801b0566 0x20740a2809307ca 0x3e40c6866c814f 0x394075877d0602)) (q (w 0x11c40e801b014e 0x51404983e5112e 0x82c08a8cec808f 0xacc08682810c42) (w 0x624592879d103a 0x6c00a8007008e 0x9e0338807004e 0x1482023c523111d)))))) (q (q (q (q (q (w 0x62438a86370cfa 0x207400a85d10f3a 0x2143ed409380ce 0x213c5c1819f0ebe) (w 0x1df416c88070566 0x201c15981090126 0x19c40e8027002a 0x323c20640938036)) (q (w 0xb8405981370122 0x10844b240a786e2 0x3040c980a681af 0x21b4427887b0f96) (w 0x19c40e80270126 0x2013c8070212 0x16b2049c3710ac6 0x201c013885f090e))) (q (q (w 0x674072c51f0036 0x29644fc858e81eb 0x14040a183570bfa 0xa841598910822b) (w 0x18bc062413d903a 0x1b3403f86930c7e 0x3161b882e90f46 0x246426b83cb0e91)) (q (w 0x20420e860d0732 0x4e4427888f00fa 0x295c01685d7113a 0x217c43d87cb0182) (w 0x41528371004e 0x1244245813d077a 0x67c3af8301018a 0x201c08480e50302)))) (q (q (q (w 0x21ec013885f0036 0xb607a877d0f96 0xb42438115112d 0xef4000813d018a) (w 0x6040cf875f0602 0x3d43be810901ca 0x21ec3e5801b100e 0xb82016c02710be)) (q (w 0x206013802d1952 0x136428f84870329 0x6143af8473112e 0x5404081811a3a) (w 0xb4654879d10be 0x201c013c109004e 0xe64394402d8036 0x1aec2988d3e8103))) (q (q (w 0x1334057869b067e 0xdc44a840c586e2 0x3d61b8861081cb 0x185a001c3710005) (w 0xdc430c411586e2 0x50e1b88a0e827b 0x24620a2c3710d3d 0xdc4350416b86e2)) (q (w 0x6161b8860c82ff 0x26ca0c4c37113d9 0xdc43f6419586e2 0x6de1b8821a832f) (w 0x2f120e1c37103a9 0xdc45fe41c586e2 0x8661b884de83ab 0xcfa10dc37118ad))))) (q (q (q (q (w 0xdc4611425186e2 0x5061b881408503 0x323214fc37115c5 0xdc466e42bf86e2) (w 0xb461b884448583 0xd9a16bc3710925 0xdc418f42d986e2 0xc7e1b8873285e3)) (q (w 0x1762191c3710ecd 0xdc404b433f86e2 0xd9e1b88562812f 0x2b921d6c3710b19) (w 0xdc402b43bd86e2 0xce1b8803280af 0x2ba02ec37100b9 0x1f7c36140af86e2))) (q (q (w 0xdc640380011b16 0x1b921f0c40b02f5 0x293c63240a38146 0x259c18a8266888b) (w 0x1a4c32f817b08df 0x122e08686c30c42 0x1d92248c12d0705 0x6046bc8d6102b6)) (q (w 0x1ffc049874a82b7 0x340e540938f4e 0x1472002c60f000a 0x26c0c080051536) (w 0x42404940058c1e 0x1f4002809b0166 0x1f9a002cd430c1e 0xad417c4093913a)))) (q (q (q (w 0x146108c5a8137 0x38607080050372 0x72e1708133014d 0x21c2249c18502d5) (w 0x8fc0db449f8326 0x6de1e68bb10ab6 0x2e4a11fc9590001 0xfd40674305860a)) (q (w 0x71415f40cf8762 0x5f40bc80910502 0x10940bf816b054a 0xee443883ed0326) (w 0x1f4c42088830942 0xfb6223844b0882 0x121c220c40d0165 0x120226cc18d10a6))) (q (q (w 0x13643c044df82de 0x64c20689cc89b3 0x136425083ed10e2 0x7f21f6c48710a6) (w 0x12e41a087110a72 0x27604e8d7a881b 0x7b41cf8aa3057d 0x45e592811689b3)) (q (w 0x184a068c3d101a1 0x14418e456384a2 0x27c30a431d8636 0xbb4170409f9072) (w 0x1c641b7458d857a 0x2cac29183370dda 0x2a2c172868104f2 0x16563e5887b111e))))))) (q (q (q (q (q (q (w 0x7222d6c04d12ad 0x61430945c18542 0x2ecc1ef80e08b9b 0x145c1b1831a81c3) (w 0x9e4361861d0c46 0x49c0ac45d18566 0xce01985e88bb3 0x420981990001)) (q (w 0x177c4e584128bbf 0x1a8c1bc820b0f52 0x177e0da837b0002 0x6d22ecca190bb1) (w 0x12bc57445e191da 0x123424483c8895f 0xa3c223806f04ea 0x1b5c4f18621073e))) (q (q (w 0x10fc05a428f821a 0xe7c22c83f7076e 0x203451a86f5053a 0x6a410581770276) (w 0x1a8c2ef81b50d16 0xa762f0808b0122 0xa7417081090fed 0x48a14ec7b9036a)) (q (w 0xf40fc84a10222 0x337c22c41f983ca 0x73c07681810222 0x73c1848291052a) (w 0x7e413b8291052a 0xe6c0c085370802 0x6d42ef85e10d46 0xa7404281750e9e)))) (q (q (q (w 0x3b603e85e1036a 0x446480833b0705 0x5d63d6839b01de 0x5d41cd818f1431) (w 0x6120bac37d02e6 0x55c1b582e10186 0x1a3439881270996 0xfa4484834b0c66)) (q (w 0x2404373810d0972 0x1a2c0d480ef031e 0x15c17240c386fa 0x35cc2af40578696) (w 0x25cc214840b1072 0x1ef437a820b0d02 0x1d3c0ba8a350186 0x22c10585df010a))) (q (q (w 0x178420380ed0122 0x13dc08840c3836a 0x262c4848d21024e 0x1eb410581b501da) (w 0x74415140c38186 0x4460a8898a81db 0xa642d4858b0469 0x10ac41c874f11ce)) (q (w 0x177c1bd81b90852 0x6d408887bd0bc2 0x144456684c682a3 0x16a42b681f10996) (w 0x10ac41c874f0532 0x18841bd837d0852 0x17840a88901021a 0x1ef42ef87ad0186))))) (q (q (q (q (w 0x1d3a0a8c1b50222 0x20e421585a90532 0x28d41c389470852 0x108414f833e82af) (w 0x13dc373813106b2 0x14340ab89090996 0x884061868b0352 0x177c0a8810d0c42)) (q (w 0x5ea098c5e1036a 0x262c0abc1271432 0x1884098882b031e 0x544061837d021a) (w 0xe7c1714131836a 0x1a8c0bac3cd02a3 0x28d437a80c30bc2 0x4c43dc85df036a))) (q (q (w 0x43431088d68353 0x1ee406181a90f5a 0xcec28a41b98262 0x18844f988d4839f) (w 0x210428087ad021a 0x1eb425586e7039e 0x1ee40dc882b0352 0x82c0da80c30262)) (q (w 0x350c2c186e48187 0x201a0d4c02d1072 0x113435541b58406 0x26644e18417009e) (w 0x43436b87b310a6 0x5ec0488a2c8373 0x7e6164822e839f 0x73a101c42910f5)))) (q (q (q (w 0x10a4170817b018a 0x1b5c3108421084a 0xb4436140c5821a 0x8d60c98868839f) (w 0x1e2a13bcbe507f5 0x9c372429d830e 0x5e0c88016804f 0xa7e1fd83630bcd)) (q (w 0x2164cd4d0001 0xa6400042e38142 0xe0e18082f68613 0x22cc212845f0311) (w 0x13443908c4f028e 0x18ec48b83810676 0x94a0a3c4b90d1a 0x62618085e500be))) (q (q (w 0xc6a0e7c283039d 0x184c51d820d05d6 0xbf41b182d9011a 0x23632f836505fe) (w 0x65a16cc12708cd 0x34c417c43878122 0x1b0c059867700fa 0xfde09a82e08793)) (q (w 0x100600f80210545 0x105e02880530d05 0x1a5a226c2b305f1 0x884000446783de) (w 0x12ae4bc80008443 0x2263c4f70f25 0x7dc00045118bae 0x1fec4ba82e083ef)))))) (q (q (q (q (q (w 0x105c0bd451581a6 0x12c1fa83ce8b07 0xd644f183b10042 0x43433a82e10166) (w 0x13843db885710aa 0x211c3d980ce8763 0x12c010844106b2 0x278c24082e10166)) (q (w 0x278c4228483021a 0x212a067c10d08b2 0x25a067c0cf0882 0x138446543cf8042) (w 0x120e2a780008883 0x22c0bd805302a1 0xfd42128a8f12ca 0xd64083863f0d8e))) (q (q (w 0xfd622c86c304f2 0x193a270cb590001 0x20420f0c1e1022a 0x16d42d982b3088e) (w 0x177e45388548b17 0x145c0c5c3610315 0x175c44d847e8bc3 0x1136084844c88ff)) (q (w 0x175e40187cd0eb5 0x4242158757014d 0x4cc39585cb059e 0xc8a167c49504f2) (w 0x1ff42f1c1090bc2 0x1eec43288451026 0x1b0c33b863b0cfa 0xdec061856a8bcf)))) (q (q (q (w 0x10dc04b45f3802a 0x1e9c1fa87f88bf3 0x17ee08487ff0212 0x1692149c29308ed) (w 0x11de3e1885b136e 0x9362dd82a70499 0x25922d2c5fb019d 0x61437845fd885e)) (q (w 0x33c2fd8b208bff 0x1d4c05588108bf7 0x1a3428140ab90c6 0x140e31d867d0972) (w 0x218c40588cf1041 0x183e08481ec8c1b 0x18460d681ab04d5 0x175230ac0d30f11))) (q (q (w 0xa4411145d593ee 0xa4613d82e48447 0x9a2043c64d010d 0x10fa30bc26b1242) (w 0x12740e046198272 0x18966a988231ad2 0x7f2313c109053d 0x28a314c52b0a5a)) (q (w 0x45432a40a3814a 0x214a10ec21d0c57 0x24418f462f8a06 0x2cc143828b0116) (w 0xe7407046318646 0x18ce084805881c3 0x263231ec2110635 0x163422746478566))))) (q (q (q (q (w 0x12e4346812d0672 0x1936082817c8b1b 0x1f2a16cc2d905c1 0xb82327c1ab1a66) (w 0x73a1c3c0b3070e 0x33cc0e7465b812a 0x198640a87ab103a 0x11bc308828111e5)) (q (w 0x424318446f82f6 0x12c06680968c63 0x124619c84908ccb 0x2336cc310001) (w 0xfc455c426f84de 0x742248a730202 0x1126045817a87e3 0xf1c05a817702a1))) (q (q (w 0x13dc1f284c5087a 0xe7c093812d0f26 0x614221816a89ef 0xa04309467182c2) (w 0x245c2d7816c8cf3 0x1a34347867b11de 0x9f42be45af8676 0x254140848b0e0e)) (q (w 0x15dc2ae457d82b2 0x281422d467b8422 0xcdc30d870d0e4e 0x19f613c8719066a) (w 0x91610882450ab9 0x19f40f981e90609 0x157629184cf1656 0x1a0c00e804f0229)))) (q (q (q (w 0xc4c18882e102f6 0x6ec393845b056e 0x188419a83370c36 0xc4e13c8719021a) (w 0x1a263cc849d0ef1 0x1a22345c07f02f5 0x11cc3a2468f9066 0x1a5621e80e88d23)) (q (w 0x188424885ad19d9 0xa3434845ad821a 0x872348c79d0f1a 0x8ec026801d056e) (w 0x33b429081ad04be 0x43431084910e2a 0x264215bc6c30c46 0xab417844a98952))) (q (q (w 0xbc617082bd0192 0x21a2290c27b0cd9 0x13ac263466d8d12 0x1fc1288318898f) (w 0xc6617086c306ea 0x21a43bc84730eb5 0x1a6608488068d2f 0x200c07c83190d2d)) (q (w 0x5ec17088730f86 0x207cc10d0c42 0x20c4254431998c2 0x14bc29681fe8953) (w 0x1a7e3d88bbe8d37 0x302a350c98f1139 0x58e0b1883307d6 0x1d343b684731041)))))))) (q (q (q (q (q (q (q (w 0xec0e343eb901a 0x9640758205067a 0x374243811d0246 0xf64240803d000a) (w 0x131421e86731ad2 0xbd46608cb709ee 0x4344f18181098e 0x236c6bc839b106e)) (q (w 0x47a01ec171024e 0x58e0b1811d9432 0x5c632f861105a1 0xfea0e3c28b037d) (w 0x225c40e88070676 0xbfc0e342058542 0x966048864c838f 0x153c3ac874f0cad))) (q (q (w 0x109c211843e85eb 0x1fcc12c828e8737 0x1eac40c8811101e 0xa3e0868621102a) (w 0x24ec04a82fd08dd 0x1fec431850304b2 0x12e434688571086 0x1b0c32f810d0c42)) (q (w 0x6e40a3860c887f 0x143c09d801d0702 0x13c4147843f080a 0x434310895b0aae) (w 0x10a42e08806828f 0x1342e641b9828e 0x1ba407f8335066e 0x1ecc3fc81c712fa)))) (q (q (q (w 0x740dc8847109e 0x1a34202850f0276 0x51c36186230972 0x6c0a38d711692) (w 0x188409d85d4828f 0x6e6147810d0dae 0x8cc2dc844b0231 0xacc29180d1048a)) (q (w 0x210c3fd885d0646 0x6e442d87b710ae 0x9e438c861d051e 0x6c0a3863b12fe) (w 0x1ff4084840481a3 0x346068881310aa 0x21ec0a3c33f07e9 0x5ec2148107032e))) (q (q (w 0x43431084210166 0x21ec21081468373 0x244045813d0852 0x278c1cf8aa30372) (w 0x122456f41b9821a 0xf94067871f087a 0x49c59181770502 0x9e438c87b3101e)) (q (w 0x9141b742338bba 0x35a122c5230aba 0x96424680b50116 0x16941cf8109113a) (w 0x1eac40c880f0fe6 0x35e0868621102a 0x1c9c053852908b5 0x26341c3813305fa))))) (q (q (q (q (w 0x1884159810913ee 0x9e438c861d021a 0xa8c2d3853c814f 0x200c4028a53073e) (w 0xb3c14c8ae1014e 0x177413c872b0b96 0xa424385a4851f 0x41c2be42999096)) (q (w 0x294c1b6842116e2 0x29c0008249100a 0x35c14c85cb051e 0x9e439585970bba) (w 0xa3e4ad863b12fe 0xa6643b85031125 0x72a167cb2f1119 0x424053833b0d36))) (q (q (w 0x4f2053c4b90e62 0x2a8c08381970892 0xe7c21081cb067e 0x29c40187ff0b4a) (w 0x4344f186210b96 0x14820cbc2790e56 0x2cbc03e81d117c6 0xacc44e844d1516)) (q (w 0x35c0cb87f910a6 0x9e4310861d051e 0xb5c1834197821a 0x80c19141cb8c82) (w 0xa3e51d8b048407 0xa0c140887b1b16 0x9e430e858902b2 0x188412c86c30cbe)))) (q (q (q (w 0x9142ca42d7821a 0x277456485f6848b 0x16d42dc85bb087a 0x1fe43d381b8860f) (w 0x15e40fe41b99006 0x14e41bb833f0bc2 0x211c4278be30a46 0x4f405382331096)) (q (w 0x6ac0f5801f05fa 0x113402c804b0266 0x6e4084889d13ee 0x187431185fb01ae) (w 0x9e436187110c42 0x65c06884b9021a 0x8ce0cb84608373 0xbf411d81330b99))) (q (q (w 0x2cbc1fd831d05fe 0x225c101833b1276 0x12e434687cb10f6 0x188412c86c30c46) (w 0x1f4a101c2b3021a 0x6b40d887c717ee 0x35c21482028363 0x35e0cb81b90466)) (q (w 0x24ec26d82fd0ac9 0x214c4278abb1516 0x35c423880f0f66 0x65c11984b90d1a) (w 0x8ec33c40d78372 0x2cbc1fd82ff05fa 0x225c191833b1276 0x12e434687cb10f6)))))) (q (q (q (q (q (w 0xacc086862104b2 0x7ac0d581e08407 0x1e24096815883c3 0x4cc0f082f883d7) (w 0xb520f0c2b30a2e 0x239440542338732 0x338216ac7fd0ff6 0xf1c2dc8997087a)) (q (w 0x8043678317062a 0xc56093880314a6 0xc5e20f8abd14e1 0x6b4026823d0439) (w 0x741fd86e901fe 0xdb45f182f8843b 0xde05080368647 0x18740598b9b05f1))) (q (q (w 0x8740bd40a184f2 0xbe428589448703 0x51a1c3c0010646 0x1fe45c484210286) (w 0x1ffc09b8a330a16 0x434310895b0f4e 0x106a0a3c0011006 0x1f428587fb0082)) (q (w 0x51c0ac817b0ff2 0x43440586210dae 0x106000895b0492 0x141e482b50bf1) (w 0x293420b825b0f56 0x206440d80b30802 0x8040194147880e 0xad415580e487cb)))) (q (q (q (w 0x187405982f9011e 0xe9407243f584f2 0x151c15a82ab07ca 0x76c2f882f90bda) (w 0x1fcc40c87ab102a 0x9e4395861d1036 0x8ec08a8a6c87cb 0x5dc209836900a2)) (q (w 0x1a2a20fc0ff020a 0x442f9443f8256 0x203a1bfc37f0016 0x112640c881103da) (w 0x7ac3fc416f82de 0x2c8c6d08cf483d7 0x1206086862105c2 0x209c3c684ed0981))) (q (q (w 0xdf4093813b025a 0x20340e484c186f6 0x131e2ce8c0e898b 0x15141cc8a470829) (w 0x29342f888190d0a 0x10f45e7868289b7 0x13b613c87190b72 0x3f63b680fd0891)) (q (w 0x2b227bc99b0159 0x15344a644e989d2 0x143e48d84bd0a32 0x2114c2290001) (w 0x9c400040a5814a 0xa5e14b800084e3 0x2113c2270001 0xa54000426d84da))))) (q (q (q (q (w 0x145e4bd8000852b 0x2290ca210001 0x78c000453995f2 0x16e02d800083c7) (w 0x22a7cb3f0001 0x2294000456595a2 0x15f65e480008af3 0x22d2cbb70001)) (q (w 0x304c0004445888a 0x17ce12d8c088b4f 0x22fbcbd30001 0x96c28545698ad2) (w 0x92612d82488a17 0x2115c22b0001 0x367c000460d987a 0x8b611680008c83))) (q (q (w 0x2326ca590001 0x2ef400043f987f2 0x19ce5a280008caf 0x22a8c5510001) (w 0x96c0de402f805e 0x1a2e47d8000837b 0x2272c4e50001 0xf14000406b80d6)) (q (w 0x2e612d80b8878b 0x2351ca930001 0x8c000407180e2 0x1a9651a80008047) (w 0x2353cd890001 0x1b1400042938526 0x1ace63280008d57 0x2299c5330001)))) (q (q (q (w 0x96c1b846b796ca 0x56e0ad800086e3 0x20d4c1a90001 0x27400043c98792) (w 0x11fe23f8000813b 0x1020a3c1470001 0xdc000404184b6 0x28e0518000806f)) (q (w 0xe1a050c0a10001 0xc5c000425b84b6 0x88e1118000862f 0x232000c2f50001) (w 0x92c28d408d8562 0x1992125c181097e 0x27dc44e898d03be 0x18fc40c881d06ea))) (q (q (w 0x191c0d586c30cee 0x101c361867717f6 0x2d401085f885eb 0x2e544088135088e) (w 0x2274084804b00fa 0x1eac409881d13ee 0xe1e20386c30c7e 0x25c2ef84370541)) (q (w 0x1f40d5801f172a 0x2274226804b0266 0xe1c04bc40713ee 0x6c36186770c7e) (w 0x146e0dc8812897f 0x12fc2ab81b90bcd 0xf42ef41b98036 0x36140c98109053e))))))) (q (q (q (q (q (q (w 0xf611a8d7902aa 0x7520dcc01b0372 0x22740b081db011e 0x197c3d588191022) (w 0x75225fc6c30c7e 0xbe415881ad0216 0x21a22efc1db1186 0xc442ef45e788ee)) (q (w 0x2ca469984bf0623 0x1b0c33b865f0506 0xbfc17e85c103b6 0xf1c2f381db17f6) (w 0x142c2938abf0226 0x1b0c33b895b0036 0x101c0dc82790e32 0x230c02685048227))) (q (q (w 0x12fe3d5881906d2 0xcdc2ef87c30a49 0x11d416684bf0566 0x1a341418b29038e) (w 0x1b0c33b865f0972 0x16d2282c2790e32 0x211a2e0c52f0a52 0x141429588731732)) (q (w 0x177e13c872b0bba 0xac4323c10b0309 0x2c1417c8a3b0a82 0x20746c5884f036a) (w 0x177c3e5887b1112 0x6c36186770cbe 0x44e0dc85570226 0x8f410f80c90c55)))) (q (q (q (w 0xbdc026801d035a 0xda44618b0505e6 0x74c29241b583b6 0xacc19b8b05066a) (w 0x5a40da88190f86 0x3ac0de45418506 0xec03c80bd024a 0x236c19e85f3007e)) (q (w 0x7f42a285db0b8a 0x82c2b3856d0b0e 0x6041b488c300fa 0x27141bf83b90506) (w 0xc6c10685248077 0x20643e182b300f3 0xbfc17e80b10076 0x150417d830106c6))) (q (q (w 0x1c4434685dd0aae 0x188c33b865f0972 0x9e438c8abf0d86 0x256c28581130a4e) (w 0x6c089809f0372 0xa0c0da81688077 0xbe432386128163 0xacc158820d0b82)) (q (w 0x2c417f82fd1666 0xda4461804d035a 0x2c6141855703b6 0xd8c17f82fd00f1) (w 0x1f0c43982b30a82 0x17742ab80b11032 0x2360468b0480f3 0x21ec40e8d8b109e))))) (q (q (q (q (w 0x12e434680790f96 0x1b0c31186770cbe 0x44c0dc82790e32 0x3a01dc01b0076) (w 0x1db40ce84a90212 0x1b0c31f82f50602 0x3e01d837f075e 0x140427588cf0f21)) (q (w 0x62c17283390a32 0x18fc15985c105ea 0x9e438c86c30c46 0x155c4e2800f06ba) (w 0x3e4ad837f0076 0x5bc05a81270d29 0x1b0c31f810913ee 0x1e640c880f073e))) (q (q (w 0x19e2007c00f0076 0x11344fb801f0356 0xb9419b80b1913a 0x18fc31982fd0316) (w 0x170436186230cee 0xbfc13c87190566 0x3c075c633017b 0x6041d7400f8aae)) (q (w 0xdfc01d800f0227 0xd9c1f5400f8036 0x5a63d588150312 0x17042ee85570a09) (w 0xbe20b7c2790e32 0xacc0b78d8b0d32 0x19dc01d85dd02d2 0x12fa007c00f0d86)))) (q (q (q (w 0xa0c59481c705fa 0x1a3440a881d04a6 0x5a6361865f0972 0x44c12584a10a6d) (w 0xbe400e81848227 0x184c0ed83690562 0xc6c0d6820d0a4a 0xd8c17f82fd063a)) (q (w 0xacc2e082830a82 0xec089800e803b 0xe1c06b400f8036 0xa041c0403b9026) (w 0x90419a81050c26 0x18fc6138b2b00b2 0x9e438c85c10d86 0x25c06b40598566))) (q (q (w 0x1c642e0850310e2 0x1b0c13c863f0cee 0xec159800f0aae 0x224047831e8077) (w 0x71c19b87d30fa2 0x12e4346893f1886 0x142c10286c30c7e 0x1c642e0895b001e)) (q (w 0x155c0b482b304f2 0x3c57580d7012f 0x310c282403b8076 0xacc13c87190b82) (w 0x35d409d814882df 0x132c4c04149893e 0x2bfc2b6825703e2 0xfec10581270ace)))))) (q (q (q (q (q (w 0xacc24f833b165e 0xec4ad800f1b0a 0x1db418083748077 0x626259849d0e9a) (w 0x22dc408810917d6 0x1884406803b12b6 0x3c410881d0c06 0xa340d0874c8317)) (q (w 0x249c2f282e50eda 0x132c1b5419d8876 0x4a40c2834b0a3a 0x22744fb804b09b2) (w 0x203c12c819d0212 0x278c34687310316 0x207430184b90c42 0x1eac40a88191042))) (q (q (w 0xb820c5c03b001e 0x140c3e88cf1043a 0x9e431f87190b82 0x22dc0cec2b30d86) (w 0x62c4ad800f0aae 0x6d663187628343 0x1f4c44b863110a5 0x9e438c85c10a06)) (q (w 0x155c0c582b30342 0x10e414e418b801e 0x189a0d0c181101a 0xfbc4f941b999e2) (w 0x44427b41bd8302 0x130421c41118302 0x6e419d83fb04ee 0xec00781a10222)))) (q (q (q (w 0xee0c5800f8302 0x5bc3e582d7109d 0x155c01d8169012e 0x42c18e81848077) (w 0x25e51d82f90562 0x1a82007c00f0075 0x6a01dc6c30c7e 0x20c4056400f801e)) (q (w 0x101c4e284a48223 0x26d409c837282d3 0xedc22389f70912 0x20440b488210e42) (w 0x205440688130076 0x18fc203800f0aae 0x5a20b7c95b0d86 0xec0ce416986fe))) (q (q (w 0x3c4ad81690aae 0x224128828e8077 0x1f44431840503b6 0xbe20c5c7d3111a) (w 0xbf418e81ad0ac6 0x2cbc0ed827d04fe 0x2bec545893b0676 0x170401d850b0316)) (q (w 0x12e4346816f0566 0x188c33b863f0cbe 0x5a413c87190d86 0x2620b7c00f12b6) (w 0xac408581850426 0x76c58282f91476 0x197c3e9888d10c6 0xacc2e086c30cee))))) (q (q (q (q (w 0x6a04cc2790e32 0xbfc188416f82de 0xb9459588c3059a 0x62e36186770cbe) (w 0x16041ed85690b51 0x7c61c68bd4833b 0x159c1e3856d049d 0xc2401b420d8ad6)) (q (w 0x361210ec8db006f 0xe423441498292 0x5a428581488073 0x3c0b7821d12b6) (w 0x1b4c61f41498036 0x6740568483097a 0x15620b7c40711da 0x11943b68c3f0602))) (q (q (w 0x111c50489e5093a 0x87626588110212 0x146405681810076 0x101c476819d06ba) (w 0x3c0a4895b02de 0xe0c3b6403b8036 0x1d3433b89430212 0x20640ed83670d86)) (q (w 0xbe2056c7ab102a 0x1a6c125ca3b04a2 0x2dc0d6821304ba 0x197c33b86230676) (w 0x1b0c5458b2f0e62 0x2b415980990972 0x142c00781690292 0x13a201dc03b12b6)))) (q (q (q (w 0xec20388ed0302 0xee00d800f0292 0x2d9a056c1971025 0xa5c25183330b8e) (w 0x258c1058ae10636 0x1f4c05388708293 0x17040a4850310a6 0x1b0c13c86230e32)) (q (w 0x2b4159895b0aae 0x542053c00f0076 0x82c2b583c702e6 0x127c19d8b2f07f6) (w 0x35a4159830915c2 0x29c11a8d8511b6 0x29e4ad803b001e 0x1b6c2bf8b170725))) (q (q (w 0x1704317416986fe 0x5ce15982790e32 0xb4a053c0a70035 0x1a343c0830100be) (w 0x42412d405f8972 0x65e3618677094e 0xec05682b301a2 0x84e053800f12b6)) (q (w 0x2c3c046424f8326 0x204c3dd8865108a 0x188c33b8213049e 0x23601d80a70d86) (w 0x29e40c8c87101d 0x13c2046c08d0035 0x17943b6416982d2 0x1743a6834b0176))))))))) (q (q (q (q (q (q (q (q (w 0x42412c8aa31b42 0x4344f186c30c7e 0x2084253880d0f56 0x84c08484488427) (w 0x2064407839f02d2 0x256c046803b001e 0x178a0b4c10d13c6 0x170436186230cee)) (q (w 0x1f4c13c87190566 0x17040a4850302e6 0x188c38c81690566 0xec2ab86c304f2) (w 0x65a0a4c00f12b6 0x5240b4895b0566 0x6b412e824a82e7 0x2a2c597893b063a))) (q (q (w 0x17040b980990676 0x188c38c81690566 0x9e4346865f0cee 0x52412484b90d86) (w 0x26600d800f12b6 0x203427a88e901f9 0x2640c0808d0076 0x5261bf84f481fb)) (q (w 0x278c07e892704ed 0x256c0a484f1021a 0x23404c81810076 0x5b44134169801e) (w 0xacc0b484391082 0x43431189e301fa 0x6040a484f10d86 0x3c4ad808d0132)))) (q (q (q (w 0x21a007c01b0076 0xcdc19a81e90356 0x19dc2678b2b160a 0x9e438c85c10d86) (w 0x2dc387403b8566 0xcec34986770c46 0x23614181fc810f 0x26613c87190b15)) (q (w 0x361405bc0d71025 0x5260de815a81fb 0x541bd8579002d 0x5e0a4800b0022) (w 0x27da0a4c1090791 0x20744098109028e 0x51e00786c30c7e 0x5220adc38d09dd))) (q (q (w 0x51c1598149801e 0x1941e04147800a 0x49c0e8800d1352 0x27dc226814900fa) (w 0x3f415981090166 0x1b0c33b863f028e 0xf1c1088984801b 0x7c20d831f03c2)) (q (w 0x27dc226807d026e 0x19dc31f8109113a 0x170431d897f0d86 0x19613c87190566) (w 0xc7c291867b08b5 0x4dc0f082fd0e3e 0x22744fb898d0502 0x1b0c33b863f0212))))) (q (q (q (q (w 0xacc2e0863b12fe 0x170a07ec2790e32 0x117c20081950e4a 0x22744fb82ab13fa) (w 0x177455284470132 0x4344f186c30c7e 0x20643d582790e32 0x2044007881b149a)) (q (w 0x1b3c1718a128133 0x204c04c8821168e 0x25fc526881b103a 0x266006800f0c76) (w 0xa842ae836107f5 0x1f2c444888f0b2a 0xacc2e0863b12fe 0x51e00782790e32))) (q (q (w 0x7c0d580fd10b9 0x71c44e844d119e 0x18fc25c868d028e 0x177400786c30cee) (w 0x1920a3c099001a 0xa6410281b1038e 0x3400784b90d1a 0x3406881470132)) (q (w 0x46409b829e801b 0x19dc084844d0356 0x19ec032c2b30d86 0x112c2da863b12fe) (w 0x9e438c85230b72 0x13fc18340998566 0x335c6ba8099093e 0x8d46c285230566)))) (q (q (q (w 0x9e438c800d1ad6 0x3214435400d801e 0x1f2c122888881a3 0x170431d897f0e56) (w 0x51e13c87190566 0x241421e84f313b9 0x29342d184eb01d2 0x3403c800d001e)) (q (w 0x3a61a28bc080f3 0xb9417e82871561 0x1b3c02a80e9099e 0x71c03c88210402) (w 0x2064526881b103a 0x25fc25c868d102a 0x24da02ac00f0c76 0x1de444480f9093a))) (q (q (w 0x3ac291803b0602 0x222203cc00d0a1a 0x1e41834047808e 0x9e438c80ef09d6) (w 0x154159800d001e 0xc042c6868880f3 0x2c207cc8330076 0x18fc02f867b0b7e)) (q (w 0x18ec4bf86c30cee 0x9e438c85b50b82 0xa1c058405f8566 0x249c26782e505fa) (w 0x1b0c33b863f093a 0x9e438c82b30b82 0x12e434681c7098a 0x12e434681c700be)))))) (q (q (q (q (q (w 0x19e41fd405f8a46 0x19ec2df81ef0032 0x1654013833b1276 0x16d402f87cb112e) (w 0x12e434680f90a46 0x1704006863b12fe 0x1413c87190566 0x15400780790532)) (q (w 0x227420080fc804f 0x3f202fc6c30c7e 0x71c44e844d003e 0x18fc25c868d0362) (w 0x3f614c86c30cee 0x3c07e8203109d 0x9e013807900aa 0x20340e4818913c9))) (q (q (w 0x1560068027103a 0x15203cc28d05c9 0x71c02f40eb81d6 0x1edc0a384b90d1a) (w 0x177407c80eb154a 0x3400782790e32 0x17e02a82b3004e 0x2ac2c684b30f21)) (q (w 0x131407c8aa510be 0xacc14c82790e32 0x3c02f800d004e 0x44c006402780aa) (w 0x6840064055804e 0x10e432e405f804e 0x6d2055c181106a 0x42408e809907da)))) (q (q (q (w 0x5c05581630322 0x9c02a805f001a 0x26442d40eb801e 0x20a40dc80ab0412) (w 0x3402a80170566 0x3ac02f82790e32 0x1822006c00f004e 0x10040728645056a)) (q (w 0xbf430b8d33047a 0x94c0ed8547127e 0x29342f8881b103a 0x1a343d588151032) (w 0x1cac361865f0972 0x3400782790e32 0x1704282888e804f 0x3401387190566))) (q (q (w 0x2c1202ac00f04f2 0x1abc0ed8a5f06c2 0x33444a2405f8566 0x6ec0ec856d0582) (w 0x11d40e38d330a92 0x17c44489290506 0x193c1998335066e 0x15410a860b0d5e)) (q (w 0x1a3401382b30b82 0x19dc32f84b90e22 0x3413c87190d86 0xb2c15440278bba) (w 0x11f407285b900ab 0x151c08581031a66 0x20741f281db0d0a 0x206452685f11036))))) (q (q (q (q (w 0x1cac361865f102a 0x3400782790e32 0x1a3400e888e8133 0x188c33b865f0972) (w 0x3c13c87190d86 0x9c04c85dd001a 0x17c4db85d0803b 0x9c04c801d042a)) (q (w 0x3436186770cbe 0x85402f82ce803b 0x76c04b40278566 0x224c44380870676) (w 0xacc2e080270f8e 0x3400e8099012f 0x197c33b86230e32 0x3600786c304f2))) (q (q (w 0x27dc09b801f03c1 0x762268109113a 0x26647c835b072d 0x6044208439172d) (w 0x3ae0d6864e8157 0x3e62b783490a91 0x3f61ad8905072d 0x1aca006c00d0035)) (q (w 0xe9a081c1d104f6 0x121c1ac84cb0906 0x47600680610012 0x204c08e80b70035) (w 0x4761558686816f 0x7440f282f303ce 0x9ec12086b3088a 0x177400784cf1656)))) (q (q (q (w 0x3440a87ab00c2 0xb620a3c6c30cee 0x10d426e816b04a2 0x18041ac843f13fe) (w 0x2401b84870e9a 0x20543d58a4d0a36 0x34409800f1036 0x1b0c31f80b70f16)) (q (w 0x152a05bc63b12fe 0x2e4c0f383b51502 0x11140e881e50bda 0xd1c1a1827b0d66) (w 0x1842cb84cf1656 0x206440d88150f56 0x3c00d82790e56 0x2dc00d4149801a))) (q (q (w 0x90413f811c816f 0x19dc2678b2b05e6 0x9f4461411d8d86 0xd0c2294163841e) (w 0xdbc2678b2b023a 0x17740068597149a 0x1cac0ed88150f56 0x197c0b182790e32)) (q (w 0x3c40d88190d86 0x2de05b801b02d3 0x75c2ae805910d5 0x19dc582803b0356) (w 0x170431d897f0d86 0x16613c87190566 0x165c2ee80b7017a 0xdba05ec00f001a))))))) (q (q (q (q (q (q (w 0x148c18981738c7a 0x170439586c30c46 0xbfc13c87190566 0x19dc31f801c8313) (w 0x311a0cbc0b70d86 0x116c0d587230d3a 0x2f40cb85230312 0x3c02c82fd05fe)) (q (w 0x1c6439585dd0b2e 0x2dc159800d04f2 0x2c140818b2a817b 0x1b0c33b8061001e) (w 0x19f40b94103801a 0x1cac36186230a46 0xacc2e0863b12fe 0x5ce17f82790e32))) (q (q (w 0x11ba05ec0bd0035 0x2cac0ec833504c2 0x12e43468b05099e 0x1b0c33b863f0cbe) (w 0x9e438c82b30b82 0x11320c4c0b7017a 0x65e361867703b6 0x7643e183770cf9)) (q (w 0x4cc09b8c4b066e 0x221c10a85070d5e 0x1b0c33b865f032e 0xacc2e0863b12fe) (w 0xc72099c2790e32 0xac40c5818506c2 0xbe43e38a3b0216 0x19dc32f81db00be)))) (q (q (q (w 0xacc2e086c30c46 0x4ca02fc2790e32 0x3c0c482fd05fe 0x3405b85dd0b2e) (w 0x51a05bc01b017a 0x1e2a05ec1690292 0xa1424e82e5068e 0xc041b783eb0eda)) (q (w 0x20345268819017a 0x165c00787ab102a 0x1cac05b85dd001a 0x40c05ec2790e32) (w 0x1d6c62f89288207 0x40c1a781db099e 0x12e434680b7160a 0x40e05e86c30cee))) (q (q (w 0x5cc19b85e105c9 0x42400e80b10356 0x188c33b863f089a 0x1c6415985c10d86) (w 0x165c17f82fd04f2 0x177405e8103001a 0x1a3c19c86ae803b 0xc0400e805f110e)) (q (w 0x3c05e82b30206 0xf400ec01b016e 0x7600d801d0226 0xf61c5846d153d) (w 0x1b0c31f807f0b05 0x94415a82648163 0x1be462381df022a 0xd2450881bb0c26))))) (q (q (q (q (w 0x12e4346822f068a 0x227a05bc2790e56 0x100402e8119050a 0x2a94084889d0896) (w 0x19dc31f85b50b72 0x2c413c87190d86 0x311c20085fe80bb 0xad417682eb02fa)) (q (w 0xe1405880b700ba 0x165c05680370e9a 0x1b0c31f84b90d1a 0x1eac00682790e56) (w 0x3c526881b102a 0x2b600e88211032 0x82c05ec93d0bd1 0x2cac13d8955005e))) (q (q (w 0x1a3449d80588207 0x5cc44640598972 0x2554017410b8fa6 0x2cbc13d820b0227) (w 0x164085c10b1516 0x2b415985970532 0x166007800d003a 0x24ec01d87d30ab9)) (q (w 0x18ec4bf84b90d1a 0x9e438c82b30b82 0xd14229403b8216 0x12e4346822f1656) (w 0x31d2056c2790e56 0x2b417e810b85fe 0x206441081db02c6 0x1eac40a881b149a)))) (q (q (q (w 0x1b0c32f800d0b2e 0x3c00e82790e56 0x221c02f80868233 0x16408c80271126) (w 0x74361865f0cee 0x1666c28027801e 0x16d42dc844b00c9 0x127c11a85230cf6)) (q (w 0x9e438c80271ad6 0x3c00e863b12fe 0x2da013c0590566 0x67c3a683850162) (w 0x165c11789270872 0x1eac25c868d001a 0x3c40d880d102a 0x146202cc01d1042))) (q (q (w 0x1db4250850f043a 0x293440c80590602 0x9c007801d101a 0xbb402e405f801a) (w 0x204405d874d0902 0x1e2c02f880f142e 0x164180876d093a 0x1eac08686d7004e)) (q (w 0x3c526881b101a 0x16600e88211032 0xa6400685970075 0x3c00e80590566) (w 0x16601381a10077 0x130421c84f51add 0x2ac19d83fb02da 0x743618623004e)))))) (q (q (q (q (q (w 0x164159803b0302 0x293426d80a6804f 0x7413c872b001a 0x9c04b8027001e) (w 0x197c33b86230e32 0x3c00e86c304f2 0x2adc523400d8036 0x3e20e841b0732)) (q (w 0x2aea00ec8311505 0x1ff440587fb09a2 0x9e00687f3100e 0xf7c21b85790e95) (w 0xfc40bd403b900e 0xec51987fb05c2 0x1ff456d86210dae 0x101c00687f30f4e))) (q (q (w 0xc4c172403b8aae 0xc142ad85470b36 0x8fc20d81d1078e 0x1f9a02cc63b12fe) (w 0x1e9c3f9805905c6 0x3440288070ffe 0x200c52980050bba 0x1c9a02cc03b001a)) (q (w 0x13346728adf027a 0x1c641a684470202 0x1fec200840504f2 0x1fcc2ee805901b2) (w 0x294c40287fd0f4e 0xec401810d0dae 0x290c1784059801a 0x126c19d831500bf)))) (q (q (q (w 0x1e9c02c880b004e 0x294c40288070ffe 0x1fcc40184b90e62 0x9e438c872b001a) (w 0x6c01d863b12fe 0xee1c8815a804f 0x9e00683ff004d 0x1fcc19c82b705c9)) (q (w 0xb1c2d64059801a 0xaf4267823b0516 0x4b419c849105ca 0x155c02c801a80cb) (w 0x9c069878900b3 0x21e0138017001a 0xe642ad859b0a79 0x15e4171841d078e))) (q (q (w 0x1cac4bf828d0e96 0x148c13c863b055e 0x6c06987891006 0x21c3f98807100a) (w 0x9c00b800d004e 0x23bc398836a802f 0x1fc6b185af030a 0x111c2688101020e)) (q (w 0x2e543fd82d511ee 0xdc3a587ff0f4e 0x674252880b0676 0x1fcc3fb8017080e) (w 0x134a013c00d0ffa 0x1fec57e826d03e2 0xcec013807d11ee 0x101c0ce84a51016))))) (q (q (q (q (w 0x1ff43f987f7002e 0x9e00d800d12b6 0x1fec28489fb00d9 0x129440587f302de) (w 0xd743c48519080e 0x34c00b819d0fee 0x9e4ad800d004e 0x15d41ea82ad0c85)) (q (w 0x19ec2f485610636 0x1b4105802e80db 0x7bc13d813b12aa 0x25fc554833b0512) (w 0x1a34405849b0c46 0xa4361863b0162 0x1fcc03d8a530972 0x200c40287ff0f4e))) (q (q (w 0xdc3a5801b001a 0x9c0068017080e 0x5e200bc00d07fe 0x18843fd8a3307e2) (w 0x434245850b0d5a 0x1fcc203895b0c76 0x201c14183ff0f4e 0x6c2ab8017001a)) (q (w 0xc4c32f8466804f 0x294c3618b2908ea 0x20141ff87ff0f4e 0x8dc40387f30036) (w 0x201410c800d002e 0xffc3ff87f3004e 0x9e00b800d100e 0x34c3c483391651)))) (q (q (q (w 0x1fcc40380270ffa 0x9e00b800d07fe 0x1fcc00b80410035 0x2a2a017c00d07fe) (w 0xa42b6880b12a6 0xffc203807b0bd2 0x8dc3f9801b1006 0x340178805002e)) (q (w 0x1e241ff8058805f 0x3401787fd01a6 0x3dc18185cc8083 0x9f413f808f0112) (w 0x16842f782dd0b22 0x250c3b58041046e 0xce409683950e96 0xbc3fe80d30f12))) (q (q (w 0x1e9c3ff83ff004e 0x5e00b800d0fe6 0x86c1de872508b5 0x3e2013c08f0112) (w 0x6f4121402f859a 0x166523841a8083 0x5c00680d70ff9 0x148c02f406d8036)) (q (w 0x4b422783390dda 0x1e24340868d00ca 0x1ffc06988030972 0x1b400687f30f4e) (w 0x2fb202fc00d100e 0x17c00d40658176 0x1fe00b866080bf 0x12cc4ca8b1b0916)))))))) (q (q (q (q (q (q (w 0x21e00b805f00da 0x2ca4314865b1415 0x45c075807f0506 0x1a0430f8907010e) (w 0x208a03fc05f002e 0x1ebc41788390cb6 0xffc02f801700fe 0x1cd4331405f801a)) (q (w 0x18fc11d81ef058e 0x124426782e5057a 0x1e2409683390d86 0x1fcc3d387ff0ff2) (w 0x17c2cb8017001a 0x1fca02fc06d093a 0x127400b800d03d6 0x1daa00bc05f00da))) (q (q (w 0x1fcc06987890306 0x5c361863f001a 0x5e00683ff00da 0x1dc43b981ed0ef1) (w 0x4344f1844080bf 0x5c00687f680db 0xb0a00bc30f001b 0x256c270407f8976)) (q (w 0x1fe2043c00d07be 0x2a1204bc00d0a22 0x25ba03fc00d00fe 0x1fc57680e30bea) (w 0x78c116407f801a 0x1044216807d0366 0x5e2053c00d0452 0x25c053839f136e)))) (q (q (q (w 0x259c34686350c96 0x1a2c093814d04f6 0xca4198833306a2 0x28bc1e38d7900fe) (w 0x1a8c115856b0ce6 0x21c114895b0cae 0x34642f44097801a 0x22ac44e40a790d2)) (q (w 0x8041e3880b0157 0x15bc2cf40d7864e 0x18fc06b888d136e 0x80468540d78d86) (w 0x103c1f440d9992e 0x3451283310a72 0xa5415380a081ef 0x3cc4d281a50656))) (q (q (w 0xc2c02185db0986 0xb642438b750932 0x20144fb8109024e 0x154c6bc86c30c7e) (w 0x10e006822108ae 0x106c03e82e30125 0x7c17e8bfa8127 0xb6419f81c50c36)) (q (w 0x15c42b989f7113a 0x200c4398799136e 0x18fc193855f0462 0x1a044b986c30cee) (w 0x24e1e38092803f 0x35e4361863f003e 0x28c5098326803f 0x10c00f80671112))))) (q (q (q (q (w 0xf5c04c803b0416 0x163c5b1845703ce 0x34110809711f2 0x21ac0498326803f) (w 0xf5c6bc801f10d2 0x82c04b86c30c7e 0xea461c401f801a 0x66c20e81250246)) (q (w 0x374667403b807e 0xec1ce833d16da 0x106c24c83d90336 0xb6403e848716ea) (w 0x1b0c31f8109113a 0xee00688050442 0x1e6c17284e3098d 0x224c45c803b125e))) (q (q (w 0xee25c8731111e 0x82c0a580d70235 0x82c06b4043801a 0xdac09481848127) (w 0x329c02b84170032 0x11c372879d17de 0x19c3e5887b112e 0x12e4398868d0126)) (q (w 0xec0068043044e 0x21aa01dc01f012e 0x80424f4067814e 0xec04f8d6b046a) (w 0x82c04b801f00ce 0xee1a8800c803f 0x32049c2290019 0x5340064099829e)))) (q (q (q (w 0x28e0a5800c8143 0x32053c3290019 0xcbc00640f3865a 0x45e195800c81f3) (w 0x3208cc3570019 0x5c10f41238662 0x4a600b82b8824b 0x32096c2210019)) (q (w 0xd4c0064133844e 0x4ee192800c826f 0x320a3c94b0019 0x2ab400641498e02) (w 0x5364b7800c8297 0x320a7caed0019 0x1594006415b8a72 0x5b600b8a7e82d3))) (q (q (w 0x320b7c4ab0019 0x2db4006417396c6 0x626517800c8307 0x2ac20c5cb3d0019) (w 0x5c5e04197802e 0x67600b8c168337 0x320cfc5a70019 0x17dc00641a197ae)) (q (w 0x50600b8140834b 0x320d5c017057d 0x1154006406380c6 0x6ce470800c8363) (w 0x320dacaaf0019 0xfe400641b98c9a 0x746289800c837b 0x320ebc6570019)))))) (q (q (q (w 0x163c00641df8aa2 0x78e5a1800c83c3 0x320f2ca850019 0x161400641e9844a) (w 0x7be47e800c83d7 0x320f8ca410019 0xf14006406b80d6 0x81600b83bc8407)) (q (w 0x32108c6a30019 0xc4006407180e2 0x84e512800c8063 0x3210ac6a50019) (w 0xa4c00642198d4e 0x63e0c7800c843b 0x3210fc5330019 0x7dc0064221962a))) (q (q (w 0x896288800c83ef 0x320dbc017036d 0x11fc006422791d6 0x8a600b84d8801b) (w 0x3a2115c017083d 0x5c08e40e9802e 0x17600b805c823b 0x34200bc017004d)) (q (w 0x2caa013c01f012e 0x1ecc2ce81bb05fa 0x122421481450ff2 0x115c0f385fb091a) (w 0x14b42b8857302e6 0x2c8410585e90ada 0x34600f8027025a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8892285505614716977168),(1,1805962143481282566),(2,14698537099),(4,139104395919567),(6,1058376702449008672),(7,886441239347352598115571785766),(9,98967590600851),(11,61479310108599041639634240620764217359),(13,114),(14,76171219020327889567080642),(15,594278926783487207257116925998),(17,1085497817961938990),(19,594278926783428647813819220014),(20,139104395919438),(22,131956496031856),(23,7464236253309738527827062205841442),(24,940943845723931660218104897634),(25,20605366676720917908702815054700265506),(27,132505043869742),(28,505138175609128478618984521863),(29,16980091061),(30,76473561187228333670768834),(32,15101083681),(33,5111761497535404275515977634766880),(34,1053970420540760265),(35,1080992561147805795),(36,1053962174136443084),(42,517967838720729139),(43,37782621648639761320222746),(44,9298244509318241706126),(45,7158129427602614665262),(46,20771520176194032318956758697089695761),(47,103371201285292025641631766),(48,139104395567159),(49,995407130696958108),(50,1013430325701910551),(51,76171182126842484416577578),(52,3691249678),(53,134705946468398),(54,981897976182669334),(55,12766687287315840753683),(56,16979959854),(57,481935743771099215),(58,15839617194),(60,62126433763345),(61,14563565622),(63,9335119974818867732650),(64,1013423729370464327),(67,129207314800686),(70,1657386792527921199),(73,15771983918),(75,8855495624453017583662),(76,14698111115),(77,11437499269896189689875),(78,1085458779393286190),(79,16107044897),(80,14698111123),(81,14698127515),(82,113809051148334),(83,12617924778),(84,113259563843727),(85,1288143306437877792),(86,170159794741746027358635914324319280578592),(87,14315123814493904920648),(88,481939038346027019),(89,2147663886),(90,5503500310),(91,1393953123408228854834802493006576240403152906),(92,70728469887029035943395375),(93,1013430325701976209),(94,8892123340291521175594),(97,94018043199622),(98,2332724721747607963699695761752090),(103,1008919572134494230),(104,344405636707665300095514944216157649223712),(105,15100780598),(107,76169964105744240496427040),(108,76169927212256093077774378),(110,14161666199),(111,16443138203),(112,8670956116774760235165),(114,264949393471234821048244518918),(115,113808983547975),(116,37782621486516772542939146),(117,166042362306595),(118,752164366870962246),(119,139103322202307),(120,108206498447123605403295782),(121,12617859226),(122,1787947744971800582),(123,8634062628075571724334),(124,103366039781530),(125,1139545412074217688),(126,626470204061641925476780359834),(129,72842023864860149708865568),(133,487302960712060675306537977972070140919842),(134,428),(135,8264843986837359869985),(136,1013430326574727328),(137,132502963699758),(138,1823976541990764550),(139,12617924762),(140,16980091037),(141,72543629544399607316701226),(142,20605366659375550820011961340053946396),(143,1013430325702000673),(145,11946770586),(146,1342130966025822218),(148,1378131176279400466),(150,11611234350),(152,986382336437338246),(153,11476754478),(155,12684992669),(157,12684976283),(158,1841990940500246534),(159,9298167869499830091808),(160,27202085446041802861789190),(161,15090724700481686454282),(163,12416622746),(164,16443154602),(165,16980345013),(166,120960977617043),(167,12617859219),(168,56630151036942),(171,1288136706281922574),(172,43433863675930),(173,10335903790),(174,76170628652458287556034715),(176,50032745381907),(177,11142315362309238022189),(180,8670987648019867975726),(181,1747451636638908488),(182,168229104672791),(183,95118091730990),(184,15975330754186642194446),(185,16980476085),(186,481941791085027342),(191,1837523629186318408),(193,120960977617053),(194,1751918947952836614),(196,139102919147677),(197,12416622762),(199,123709756686493),(202,1824007879146037254),(203,30225064158939170161885194),(204,113262784274447),(205,30225396227355194209665034),(206,91284894117780385517895718),(207,1139539913039126574),(208,139100369076378),(210,8080547699380926505006),(212,72543851207126847845171246),(213,27203745680030584845516815),(216,981883686357368988),(217,12617982122),(218,12617941162),(219,7342497225312352008637223834566662),(220,129205233991726),(221,14905419600110310195234),(222,129204562903086),(223,175925618933792),(224,113260167282721),(225,255045873156951779398740230154),(226,1841990941238583302),(227,1441214006856851488),(228,3691249690),(229,555357440132532991673537230454041986007074),(230,1540344881544314902),(231,4169414546461900931086),(232,139104060088490),(234,411077715827796721407849408258558233034758),(235,129758144512046),(239,1139543212648316974),(240,131957302051020),(241,139103993348269),(242,11409768594),(244,132506923581613),(245,9335110974765834608793),(246,12618090917005437296662),(247,16979959978),(248,139104597278877),(251,129202952192046),(252,1441182670641324064),(254,1657386792527921200),(255,1711436585663037500),(256,4612203994514123972650),(257,13892673582),(258,16322417255883433553510406),(260,563013182521303119),(262,581900129045392941349270601788),(264,1135039063265132590),(265,12148097178),(266,15772180526),(268,873792345753042990),(269,1823983689890152463),(270,16174653486),(271,129202146820142),(272,139102919409821),(273,129204227285038),(274,1288158689735589920),(275,139100167577754),(276,6936868841790661516231316401733647),(277,32040334496790677607899159),(278,810742502202130478),(281,113804218466326),(282,15033221153),(289,15100772385),(294,1103510566197420147),(296,1751930493898776586),(300,1288072927828508679),(310,97318255845422),(311,792727002435403815),(312,96768433111086),(313,14315231909132372639788),(314,409872651369660486),(316,420),(328,11878760480),(331,132503030800430),(337,517972787932479526),(338,287),(349,68727262249052),(356,1085481321059459118),(360,130869909538296972991266830),(368,2147696662),(369,113809185431598),(370,4026925088),(371,8560302681626110263457),(372,1540294300586934294),(375,247724370401951767),(386,517972787999858726),(388,132503030603822),(390,1013428676837523613),(395,932356184949768238),(396,132506990026798),(400,1085496717980836020),(401,93699351326417599825444886),(403,517972787932512298),(414,116561924391106),(415,1837523630058840140),(416,26391433527334),(426,1139534415615557826),(430,123709622419650),(435,450385803542265873),(436,463901001410535438),(437,7870515857365382719099762496520224),(438,43433863675926),(439,4126125166682962754164105734556009662746296354),(440,1080925486978555926),(443,29922832695026112912244742),(447,1925315),(450,1441182120080048145),(452,139102919499964),(455,1013429226861772953),(461,279804675381667571473770954758),(469,8634071641874379636930),(470,15975330753636013965329),(472,8265123192968470331414),(476,119310703411353),(477,121510599188622),(481,547231159739103878495264227476),(487,193140106259071069617402273802),(494,98968060395688),(496,1288072929170685978),(499,508963386433069070),(500,8634062630277010899082),(506,19109822904840388723010964683852349462),(507,50029926727699),(511,442401),(512,517972787932028935),(513,10200809486),(516,29319845736440270149992480),(518,34156139364758386114945066),(519,14161445043),(521,463901001343385614),(523,58830448975883),(524,113812943519879),(555,98967590625448),(556,56630755057686),(557,112443752373284640605503538),(560,131955220553782),(561,1013431426891710658),(569,1139534413803233425),(570,62126165450784),(571,8043298386176115327008),(572,1745010702),(573,1558308699096301594),(577,16174620718),(585,247613398103517339262421909510),(586,113259361599514),(587,1058469622054510786),(588,101716369694873),(590,123708078530713),(591,138553498501153),(593,98967926169768),(594,9335137998013537468494),(599,111832242766699426004688923),(601,123708078530705),(604,413),(615,4026990624),(617,1085484072120631472),(623,5906251798),(626,1085466478256726062),(630,66194370739048437453832234),(634,123709756555424),(638,1139542662825083061),(647,76171219020331188571726018),(650,1013429766549930006),(651,93469830922286),(656,1058459725644046382),(664,1288079526508888075),(666,113252852097039),(679,101716235460654),(682,131957033337000),(689,247604632505755320172889169930),(701,13429734148749316948012),(702,1085460978416599086),(708,43433930907680),(713,1135037413930541228),(716,122414291183444772698456086),(721,10402324512),(722,7637744759774160945198),(731,247613398214215838445227622410),(741,24025620515),(742,247603725516224686323537100806),(746,856740954015643720688437821466),(747,1288108665110913056),(748,878287699646734383),(754,32989040082969),(755,8265123192969410232352),(756,517973337956999210),(757,8634004031248475471914),(764,2292152469156010857751703952900102),(766,2332756909095545127250443892768774),(767,1625818158386462726),(770,563013732344275036),(771,1053921485226065969),(774,128104917188654),(775,12618090917005437296695),(776,166029410197518),(777,14315123789751604543522),(778,15099936796),(780,247615513981974117185715658758),(782,3449143),(784,3514655),(786,13825064993),(788,202317723639856),(790,12683968544),(797,416),(799,3547423),(800,7600851284271393980462),(804,15906595021),(808,3186987),(812,8389001245),(817,2271877479334687806636249575604240),(819,3186995),(822,873754409245573144),(823,1540350927046377542),(824,156546505979483799592708013790430352195590),(826,5906153494),(827,3547447),(831,170427993702438),(832,424),(833,58830449360938),(834,13208332681418425950255),(840,76473413541176364218327068),(841,3547457),(843,9334926255706278658064),(847,9335137998015080857772),(852,896344759624742161511382515786),(853,132504641216558),(854,3416411),(856,1008892086827352125),(858,3514703),(859,132506721787950),(865,432),(867,3449175),(869,107212048482320),(871,13356005721448725102666),(875,3514715),(877,1085496717980950733),(882,1080944184179867760),(886,3481959),(905,16174678121),(907,3416435),(908,3449203),(912,563003285842886688),(917,3449191),(925,11806425144171730042905),(936,9335151511563211866284),(980,80273610948662),(1002,1135006073687965820),(1013,113257281757238),(1048,14698537165),(1051,15033630753),(1055,1053965465825337440),(1101,2629919),(1102,157233854021646),(1103,68722698223645),(1111,1630431714076123171),(1113,14020966716625668972576),(1114,111611974221965),(1115,9298240006267967594703),(1119,129206509478030),(1121,11142297321521979711530),(1122,1441214006924009504),(1126,113813010628679),(1132,96723363809133163582980128),(1133,15033565217),(1134,1288079524898275357),(1145,14315123789751940145186),(1148,139102919450829),(1154,1139531116141191322),(1155,3481903),(1156,14765744323),(1163,3416445),(1165,1085491219953033423),(1167,130304208887976),(1174,1612416773058781282),(1177,1008926173768187931),(1184,981863891188064346),(1187,1135037413930401964),(1190,1135039612953886941),(1194,16174678185),(1197,227),(1198,129207784136843),(1200,131955220553745),(1201,1139543212648317098),(1203,175925887369248),(1209,3481963),(1211,9298212975317508284491),(1215,3416427),(1217,16443400338),(1224,139103322202328),(1227,14020088508102268911676),(1230,1080977167783157775),(1237,120410617782426),(1243,835607),(1245,1441220603993653277),(1255,188030313496658),(1265,3514711),(1274,15101296729),(1275,157233854021658),(1279,199018786078797),(1283,891425031278863905493223014470),(1286,14905419600110645796898),(1288,15089999657227509891106),(1291,12765709907790410670109),(1295,13893156879),(1300,98967590600758),(1301,247615513981987630186171219983),(1304,981868287690743863),(1307,113812741644303),(1313,1612345298024603689),(1314,9298240006267967471818),(1315,1135039612953886923),(1320,1099005866924220569),(1321,128650578780214),(1329,157240565096480),(1330,104581381537576552160452686),(1333,1837530227665338408),(1335,307042983687456028022492430370),(1340,11879292957),(1355,8634062628074497917066),(1361,188024206442515),(1362,13651108587333000847410),(1375,24832065637),(1383,120411087610010),(1385,14564319434),(1395,15638061258),(1401,16443138194),(1415,123151745146919),(1416,15637995654),(1417,14564253830),(1419,16175169737),(1420,129207784546474),(1421,113259361722383),(1427,321),(1428,62126433886240),(1429,3758489632),(1444,1080983771161567322),(1454,15101263905),(1470,8634058125027780444298),(1473,123709756276893),(1476,113253321924623),(1482,129207314800782),(1487,138552290541639),(1488,8634058125023820988550),(1494,103371422700243763445039126),(1517,1053941280395296874),(1524,8265123242997524987979),(1526,1245207),(1527,9298239962829606887517),(1528,98967590600806),(1533,170428060852262),(1538,1008919572671488015),(1555,6510051384),(1556,1085496716705767594),(1557,1085496717511073962),(1570,1612416773058781222),(1571,108816532138533191453835302),(1589,139104396075057),(1593,123323641973908741550309414),(1604,16174620817),(1612,1135039061318140001),(1620,1080983767806246939),(1623,14630469655),(1628,119857237680263),(1634,563013181850214474),(1637,9298240005716868702286),(1641,1080962878159519856),(1645,8855446074956612452486),(1653,108203104088588605979025455),(1662,1134990677303369817),(1674,702645111263797276),(1689,1360149213027319846),(1698,203417369329699),(1701,109412029908202684592807978),(1707,114856807863553935649718301),(1708,14020088508102268911645),(1714,1134986279256711183),(1716,123159127375905),(1717,128657893703713),(1722,123159932780577),(1724,15033663521),(1728,79167991635984),(1733,131948911910951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18fc4038a630235 0xfa208dc20b0d86 0xe7c0938485087a 0x21a442289f70212) (w 0x18fc08d80d10ffa 0x25c08689e30d86 0x346013801f0266 0x13b415a814107c1)) (q (w 0x96425381550146 0x1a0c1e886c30c7e 0x10ac17f86628237 0x2fbc46c89bb1166) (w 0x17a42bb811b0f3a 0x213c4448897008e 0x36440387cb10f6 0x19c25c87310d1a))) (q (q (w 0x82c04b802701a2 0x88424f401f803e 0x8d41938201078e 0x7c04f8d6b1af2) (w 0x8b200fc0970416 0x1e43a540278a2e 0xb8c44e8079900e 0x6d4199802700fa)) (q (w 0x18fc47c81e102e6 0x1faa068c1ef0d86 0x366361863f13ee 0x3240658a530b71) (w 0x49c06c40c981fe 0x6246bc80d101ee 0x18fc4fb87fc8197 0x27dc40340d98d86)))) (q (q (q (w 0x1b0c31f80d90196 0x35e406880f7024e 0xf0c20140cb8312 0x26ac2a7807d02be) (w 0x3541ee80270306 0x79409b840f01b6 0x28c10980f30246 0x84c0b7802681a3)) (q (w 0x2274093807d01ab 0x138c6ab40d993ee 0x1ff440588050f12 0x12e439880d101b2) (w 0x7c06586c30c7e 0x148c01840d1812e 0x35e411a849f0146 0x32c068809f1ad6))) (q (q (w 0x1a043988973003e 0x9ba00fc0970972 0x42444e82f900fa 0x1e22018c6770c7e) (w 0x1e9c3ff880b00ae 0x7e00f801a80af 0x29420c88310679 0x21ac41f84ec812f)) (q (w 0x5940af80be814b 0x53413881fb06be 0x2a407184e50026 0x7dc0dc81e50426) (w 0x2fe34989668153 0x1394009860d0d6d 0x8740f282130246 0x32e05481bc8027))))) (q (q (q (q (w 0x21c6bc80a3033e 0x34600f821d0126 0x892065c0930195 0x176c03d89671136) (w 0xccc1af81490316 0x2fb406740db8126 0x2bcc2ed84870772 0x9ec06d81b3014e)) (q (w 0x32c05180a1034a 0x1d406881df0046 0x87404980871856 0x32e00f801b12b6) (w 0x25c1368b130839 0x24140048acf09a6 0x33f444f8d14819f 0x2fb40d381670cea))) (q (q (w 0xa9c16d80a50242 0xd4015862d022e 0x176c20e83991622 0x9b425181470b92) (w 0x1dc2d4827b052e 0x741c88acf128e 0x874009820b019e 0xdc002801b0196)) (q (w 0x27dc02b401d803e 0x21c2015c6c30c7e 0x1b0c05f802b0d62 0x251c2d4827b0057) (w 0x4c404b83910712 0x7c065821d0276 0x2840518127000a 0x72403d4035803a)))) (q (q (q (w 0x69413d802b0012 0x7409380a3006a 0xdc46d801f0036 0x192419e401d803e) (w 0x16ac320854d0632 0xfa4228800712aa 0xa44003c15b152e 0x2a5c07181170666)) (q (w 0x7400f815b07d2 0x3b404e402b8196 0x20143fc87a9073e 0x125417089f7136e) (w 0x28401ac6c30c7e 0x6c01581270132 0xae065801d003e 0x236c0518309000d))) (q (q (w 0x32c00e802b1af2 0x804405401d803e 0x352c3fc401f9006 0x213a015c8030ff6) (w 0x15e444885f1a96 0x259a03bc95d02d1 0x42403c4097847a 0xccc03e82e30166)) (q (w 0x27604980f303ee 0xb8436b847b195d 0x27409380a5821a 0x256c049856b078e) (w 0x1edc2fe885e813b 0x641cc80b5088e 0x12c2468ba1083a 0x42444e83b100fa)))))) (q (q (q (q (q (w 0x1c6455f86c30c7e 0x89c3c4401984f2 0x1fec552812f054e 0x1c641018019100a) (w 0x154102404b84f2 0x20145298447154a 0x32bc08081070f4e 0x5e44fb817b009e)) (q (w 0x1b0c31f804b014a 0x101c23b82790e32 0x17e4403404b813a 0x13c08081070f4e) (w 0x2940bc89f702f6 0x49c02ac6c30c7e 0x12e203801b0096 0x256c03b815b02d1))) (q (q (w 0x89c257868280ef 0x1c64426878f0a46 0x3cc425820b04f2 0x201a04ec78f0232) (w 0x27421488890c1e 0x1b5c2ea8b49025e 0x1b0c086863f13c6 0x7400d804b00ee)) (q (w 0x18fc09385d4817f 0x1dc08686d70d86 0x7405f801b0096 0xc5c17189408097) (w 0x804367820b078e 0x216c42e88630a46 0x844340897310be 0x199c0b540bf92b6)))) (q (q (q (w 0x122416581290796 0x2a9436785b3091a 0x2014529880b027e 0x111c00c8135100e) (w 0x2fc55f805508ee 0x1a044b98203080e 0x256c10882790e32 0x6600d804b003a)) (q (w 0x17aa02ac161036d 0x15c44740bf9996 0xf3a02bc0bf0852 0x4e425884850816) (w 0x111c084889d026a 0x258402b81ad0baa 0x25cc64c8b4909a2 0x118431f89e30dae))) (q (q (w 0x844361810d0d02 0x12c00c801b12b6 0xa941124019803a 0x87c01c80268097) (w 0x88c04982e30a42 0x660c98018804f 0xe600c804b0ff9 0x49c49982a7044d)) (q (w 0x1ff400d89f7154a 0x12b40bd404b90aa 0xc5c074807d132e 0x1aa410583c707a6) (w 0x21ac432886d00ce 0x21a4025801b10e2 0x1cc431f886b10aa 0x1c6434089730972))))) (q (q (q (q (w 0x1a4c43681c704f2 0x1ff400e80390d86 0x20fc00d40578032 0x14c412c8161036e) (w 0x25cc02b884517d2 0x21ac36186810c7e 0x6442a87fd0072 0x9c46d4039803a)) (q (w 0xe40c088371af2 0x6a013c01d00ee 0x10741cc80b5088e 0x108c515405785c6) (w 0x11640a88275076e 0x15c4228be9073e 0x424013886b11b6 0x21943dd88550072))) (q (q (w 0x643fe886d10d2 0x74434f4019803a 0x9e04989630afe 0x5240ff83330369) (w 0x28c41dc85db0b76 0x15b4431800d05f6 0x18dc48b809300ea 0xe940c2400d844a)) (q (w 0x123426880af111a 0x121425881350272 0x111c23d82e91a8a 0x1c5c3638abf001a) (w 0x89431b86390d5a 0x256c2b583c70212 0x1ac528400d8126 0xccc24781b50ed6)))) (q (q (q (w 0x111c268820d0812 0x6c3fd807b1016 0x24c4ad856b078e 0x6c03a8023001a) (w 0x87401380931852 0x124a006c01d0032 0x135c26a83b3074a 0x2eb424281350272)) (q (w 0x1ab4363847b0962 0x89422386370c72 0x256c2b583c70212 0x1eec42a88710036) (w 0x343fe886910ca 0x6410e80270126 0xb2446d400d803a 0x1dc0498019001a))) (q (q (w 0xa14172400d803a 0x174c01e8048804f 0x7420380290b9e 0x65a01cc019001a) (w 0x24b402c40498aee 0x8cc1514057883a 0x40c02e82eb05da 0x217443187530a46)) (q (w 0x16601b87b710b6 0x29bc4aa82c50fa9 0x309c595824704f6 0x9a033c7d30b2e) (w 0xf2c033836f048e 0x1bb42cb85e90d06 0x1f4c13c87190d02 0xe1444985231106))))))) (q (q (q (q (q (q (w 0x66a013c6c30d26 0x9ec1728b2b05fa 0x2c4013820b0226 0x224c3b18523070a) (w 0x1a4c10e8883111a 0xff457340278d86 0x8742d585a9128e 0x14bc296860480cf)) (q (w 0x2ac1e38cc480d7 0x1b0c31f8037004e 0x3401c801d00b2 0x28440e540278032) (w 0x19c13d82e50692 0x13442188a431166 0x202c3a581030e42 0x200c40287fb14a6))) (q (q (w 0x1bb401387a70ffe 0x12e434086930e62 0xe400e80370d86 0x9e00d8019001a) (w 0x2cc37b80210329 0xbb4623854305c2 0x2c405b805d05d6 0x1bb41c2801b107e)) (q (w 0x1d5436186810d26 0x1eec42a887110d6 0x9c3fe886910ca 0xdc2cb801d0072) (w 0xdc46d8019001a 0x71437c40218032 0x148c2128229140e 0x32bc44e8259073e)))) (q (q (q (w 0x210c3db885b10ba 0x1a0437689e30ff6 0x175413c8719157e 0x43436b86c30c7e) (w 0x4f40488142804f 0x10844e78d45067e 0x4d409c812f013a 0x2afc4f18027088e)) (q (w 0x175409382790e32 0x43436b86c30c7e 0x21a4025886a806f 0x1b0c31f8597006e) (w 0xde00d82790e32 0x9e00d8597004d 0x105c09a84010279 0x27fc2ea889d067e))) (q (q (w 0x214c42685230e42 0x18fc42587b3108e 0x25cc08686d70d86 0xe600d80270d02) (w 0x224c4bb852300a9 0x14c43408973111a 0x15ea025c6c30c7e 0x110c1a482bb00e6)) (q (w 0x1c2c0bf836b0b7a 0x4d40ca813d030a 0x13440358425018a 0x14c421082590096) (w 0x1a4c2cb8039115e 0x12e439886c30c7e 0x9c00d868112e6 0x156c45980488073))))) (q (q (q (q (w 0xf3429884d11486 0x1fe4405802b0206 0x1ffc401880514a6 0x18fc34980270072) (w 0x1bb425c87310d86 0xdc00d868112e6 0x9645f48054804f 0x2114435883f0a62)) (q (w 0x25cc01387fd10aa 0x6c36186810c7e 0x340108019003a 0x278c0f6801a801b) (w 0x35d46b4810d0212 0x8400683ff046a 0x148c02b400d803a 0x7620c833c8033))) (q (q (w 0x216c431820110b9 0xd2c4b3402190be 0x9e06987891016 0x2274657812f0c29) (w 0x43431080b302f6 0x1fe201cc07d006f 0x20143c4880b142e 0x201a024c7fb01a6)) (q (w 0x72400fc805003e 0xae01588048097 0x54c06f850103e1 0x2e8202ac14f014e) (w 0x27dc03e80d31972 0x34101812702f6 0x9a02cc10d0c42 0x17613d81c9164e)))) (q (q (q (w 0x146428e838f0345 0x30ac051856b0976 0x19e04981a50612 0x49c24a806505c1) (w 0x2fb4239804880cb 0x188424a82e113ee 0x2232035c10d0dae 0x1fc10840758412)) (q (w 0x24c0de856b03ae 0x484103855480ff 0x3744c1846b0bb6 0x741c684e70986) (w 0x34418835d0432 0x196200ec12d0932 0x35c3cd88930c0e 0x227403e801d005a))) (q (q (w 0x434310820b003e 0x1fc418835d1322 0x3405d849d12b6 0x3641998078803b) (w 0x434310801d01e6 0x224a00ec00d0176 0x35c2d2879b14f2 0x22d423181a9077e)) (q (w 0x2644259841d0a32 0x256c03f883106ba 0x82c0b7841b001a 0xc040df407981aa) (w 0x10c44786070ef6 0x82c00f80790346 0x18840be807d01aa 0x4443618693021a)))))) (q (q (q (q (q (w 0x1fc418835d1322 0x3400e8bed12b6 0x10e24389ce803b 0xe7c0d58d59110d) (w 0x1214060802d173e 0x424170817d152e 0x35143108917094e 0x7c265863b0e2e)) (q (w 0x3dc10584eb017e 0xfa421e80430a32 0x1fc0ad810d13c6 0x76006801d12b6) (w 0x21c28780cf0025 0x258c054402d801a 0x8744ad8093037a 0x15342314079805a))) (q (q (w 0x45c0a3851905ce 0x38c22b89e30086 0x2a5c14b810d087a 0x1e4009800707d2) (w 0x7410e84f5005a 0x12a003c00d02b6 0x264400381270416 0x34043883106ba)) (q (w 0x4c02e805a8027 0x34418835d1322 0x19400380a1024e 0x2642009c007001a) (w 0x19c01a850f1236 0x49c05080990026 0x1e4ad800d000e 0x6e4009c5f50a31)))) (q (q (q (w 0x740098054803b 0x1dc10883e306ba 0x24c2b58b1903ae 0x19ba009c95b001a) (w 0x2df41cc835513ea 0x278c0068039083a 0x80c0038013021a 0x42403e81cc803b)) (q (w 0x8400f8447006e 0x352016c10d13c6 0x74016820b0072 0x760038013001a) (w 0xb608b824d0ea1 0xa3423988dd0ea5 0xb94654805f0d22 0xb419981190bca))) (q (q (w 0x82c015806b0212 0x278c310863b12fe 0x740038013021a 0x1452015c00d00e2) (w 0xdc13d81770062 0xa9c19982e500d6 0x34015812301e6 0x7400380130d86)) (q (w 0x7b403a88868057 0xc2010c021017e 0x3cc15383330522 0x8410586c30246) (w 0x278c35680490212 0x3400e802b021a 0x7600380130c76 0x74003801300b1))))) (q (q (q (q (w 0x1c009800d00d6 0xf2009c01d024e 0x761ae85d30b9e 0x15340008a510345) (w 0x14041aa84f90d56 0x3ec01b80850a32 0x3400e80290a3e 0x1392000c013000e)) (q (w 0x24c0de81130426 0xeac022894c803b 0x2b4c2e98a468043 0x400380210a32) (w 0x6c2010c013001a 0x11c42ed806305be 0x574011851909f6 0x2c640eb8497003a))) (q (q (w 0x120c01080930ad6 0x874003895b001a 0x8a200ec0010026 0x35942eb85cb113e) (w 0xc3413d830914ca 0x14642c98b170b52 0x188431d86ad043a 0x1a04376810d13c6)) (q (w 0x1ac0bb806d090e 0x4c0008077006e 0x600e800d000e 0x6a003c20b01e5) (w 0x2e0c12140018002 0x2d7400040138302 0x20433a401d801a 0x12841ae8bed00da)))) (q (q (q (w 0x3400e8013090e 0x600d80010302 0x99a006c33312cd 0x4e1418d330a6a) (w 0x76059822b02f5 0x4c34b8b9508ed 0x1c00082831186 0x2ca4199868d0e76)) (q (w 0xb4403e83670b12 0x1a0448380eb0d86 0x12e438882830c52 0x2a8c00b40218002) (w 0x1c44046840d0a76 0x241c69982830972 0x4042cc40238d02 0x8c12381bb0386))) (q (q (w 0xb3434089071a66 0xb440448b2908ea 0x1c4414186290d86 0x28a40f380070972) (w 0x1fe45ca81e30ff6 0xb4403e80211006 0x1b0c2ee895b0b12 0x1c5c08689e30c42)) (q (w 0x1a0448380eb0c76 0xa0c3148b290666 0x8600084b90e22 0x1407e803f0171) (w 0x1a5c3ad850d0bce 0x82c46180130ef2 0xb4403e83670b12 0x1a0448380eb0d86)))))))) (q (q (q (q (q (q (q (w 0x1cec38882830c52 0x3cc00084b90d1a 0x40108b290666 0x82c06684ec800b) (w 0xfdc07982e10ff6 0x294c40280170192 0x1b0c2ee82d1000a 0x241c075863b0e2e)) (q (w 0x11d416683330d02 0x1c4414186291652 0x1601080010972 0xb9200bc0071185) (w 0xbf4506802183aa 0x4245fd859907ee 0x78c42f8cd303ce 0x1f44ce808f172a))) (q (q (w 0x1884483861d003a 0x256c086868104f2 0x2224403887b0f96 0x155c00280011b16) (w 0x4141a180e48047 0xdc4267827f0192 0x58c1b7811d1656 0x1c5c48386ed0066)) (q (w 0x223c31d86810546 0x22246c58023008e 0x143e5887b100e 0x6ea002c0010bba) (w 0xd24011c85b032a 0xbbc44688b705c2 0x2ca41a088c30026 0x11d417e868d038e)))) (q (q (q (w 0xa0c31481cf011e 0x241c07584b90e22 0xccc00380138d02 0x12c2003c95b1652) (w 0x10cc21783c70ce2 0x1ff43fd8a4509a2 0x2e2401388b7117e 0xa0c03e808f0112)) (q (w 0x1e9c3ff880b039e 0x43436b895b000e 0x492003c4b90d1a 0xbc446402b8ca2) (w 0xccc00b802d910e 0xa0c594847501d6 0x1a0448384b90e22 0x1f40738b88802f))) (q (q (w 0x73c36782630546 0x202c529801f100a 0x5c3d387ff1006 0x1e003863b12fe) (w 0x5e15582fd05e5 0x283417283490339 0x58407a821b0ca6 0x22fc42f8a45078e)) (q (w 0x26740478089116e 0x225c2ab801d00fa 0x1a04483887b0f96 0x58c08580ac805f) (w 0xbc018c047111e 0x241c376861d002e 0x43434082790c42 0x201c44488971b16))))) (q (q (q (q (w 0x1400387cb10f6 0x48a002c00112b6 0x12cc3cc40078416 0x40ed8d81161e) (w 0x34cc1538006806b 0x61c0c8803505f2 0x241c1ff81090326 0x413c861d0d02)) (q (w 0x392002c005013e 0x41413f83050a56 0x2cc1b4801d0192 0x5c38c810d0c42) (w 0x5e0d682790c3a 0xd6131825d02e1 0xc842528c6b0b11 0x32245ed40378002))) (q (q (w 0x9ec05e80398eba 0xf620988c30106 0x33ac0b1852b06dd 0x97c01c8b2b0a46) (w 0xf40d680170106 0x1bb4483859703b6 0xe613c87190d02 0xeb401ecc890eb5)) (q (w 0xe43e1887317e2 0xe636185dd00c2 0x7741f9818504e5 0x241c13585e90d06) (w 0xe8c2ff403f8d02 0xfc12e82a3188e 0x31c20b827f04fa 0x5641b680950b12)))) (q (q (q (w 0x1ec52988050052 0x165c01c87a71006 0xdc34086ed0bba 0xde002895b0002) (w 0x43431086110039 0x49200ec681120e 0x3a01cc26b00a2 0x31ca007c6810dda)) (q (w 0x4140f98217027a 0x2cc1b484130192 0x76c29f82790e32 0x173201fc6810dda) (w 0x1a0c2008577009e 0x19fa021c4130bd2 0x413c861d03b6 0x311c0fa8bfa808b))) (q (q (w 0x82023c1db0a7e 0x11c29482ff11e6 0x165c10d81850dee 0x744838089011e) (w 0x11415582b50aae 0x1a04376810905ee 0x40ed82790c3a 0xf2010c045035e)) (q (w 0x2fc4034803d8106 0x140f480010042 0x148c01f402192b6 0x1a044838611003a) (w 0x1f40ed800e807f 0x394021400f8002 0xbe406682c71486 0x148c08482e105ee)))))) (q (q (q (q (q (w 0x213442988470f66 0xfc0478095001e 0x1a04376859703b6 0x3e00082790c3a) (w 0x16a412a891f01e5 0xf43ad8bf10536 0x400780690106 0x3e00280370042)) (q (w 0x28a41b38c890e95 0x863ff87a703d2 0x16fc2da816d03f1 0x1a343ff82390386) (w 0x19a413c87190972 0xe3d381dd0006 0x28a44aa827b05a1 0x29aa01ec7ff0f4e))) (q (q (w 0x941da81f3027a 0x10e151830504d2 0x105c02180030079 0x165c059817b0192) (w 0x1884361880b0f4e 0x1c643408907021a 0x2014529880304f2 0x1f400c8b888007)) (q (w 0x8440280030033 0x3c40186810dda 0x144ad8001006e 0x1e00384128007) (w 0x2d41cc841d0c49 0x86c37b80470b62 0xad4003807d012a 0x187417c81af054e)))) (q (q (q (w 0x76c34082790dda 0xffc08485970002 0x19b2002c0050006 0x1e0c98187031a) (w 0x84a001c003000a 0xa9c0d040058416 0x15140f5400f808a 0x222439d808d0ef2)) (q (w 0xc0b9856d001e 0x425c87110d1a 0x4e4ad8012801f 0x43431081db005d) (w 0x84c10580131112 0xc162895b001e 0xac309400f8002 0x176c2a281fc8027))) (q (q (w 0xbec0b985c70ada 0x34cc0b081c28043 0x29141a4820b078e 0x1fec010880b0426) (w 0x2245c48b95117e 0x2ca40e788c500fa 0x200c03d88070506 0x256c00787a70ffe)) (q (w 0x1c443468003058a 0x434089070972 0x8608483f4801f 0x82015c03b09f9) (w 0x1bb4675852b0a8e 0x4a010c1db0d02 0x18a411e80210112 0x3ac17f8d33002e))))) (q (q (q (q (w 0x1a341418b29118a 0x1a0448384b90e22 0xc444b401383b6 0xac00987cb10f6) (w 0x1bb448382c503b6 0x13f401640138d02 0xa0c59488c50666 0x1a3400987c31112)) (q (w 0xa8a009c4b90e22 0x1b3c01a83c7119a 0x2e2427e880b003e 0x2ca40e7833300fa) (w 0x200c4038a53100a 0x3c00987a70ffe 0x434086c312e6 0x76c1a0400f8006))) (q (q (w 0x1a0448382668027 0x5e45ca8022802f 0xbbc03e83491096 0x162431081d903a6) (w 0x4341a0801705ca 0x1f0c00182c50002 0x2272010c88d10e6 0x8e086862104c2)) (q (w 0x22410d82510135 0x241c30e802304d6 0x2834479868104f2 0xc16280010042) (w 0xc00288730f86 0x8e2bf81728043 0x8600780030042 0x114153800d01f1)))) (q (q (q (w 0x12e434680130416 0x311450f400d8002 0xddc342402b8b56 0x287c0228399056a) (w 0x2240478003058a 0x155c00e827d04fe 0x8400686810dda 0xad4191402d8002)) (q (w 0x2834479821b04a2 0x3401687b3108e 0x9e430e8003058a 0x8400e8089012a) (w 0x26a006c0010aae 0x14009401d81fe 0x70c32a819c800b 0xf1c25a8161032a))) (q (q (w 0x2e543fd841b09a2 0x23c0448b890692 0x5c417287fd00fa 0x1e9c2ab82c5004e) (w 0x43436b86c30ffe 0x1a0448384b90d1a 0x382010c80b0002 0x1fe2013c4d3071a)) (q (w 0x1e2436d802702a2 0x65409580530ff6 0x256c00081dd0386 0xe440187ff0f4e) (w 0x155c059817b018e 0x1a04483810d0c42 0x98401540278002 0x9f432880271712))))))) (q (q (q (q (q (q (w 0x8413d8a0d11e6 0x1e9c0078003058a 0x200c34086ed0ffe 0xc0118001001a) (w 0x74c2b1400d801e 0x9a4059820f042e 0x863408907002e 0xd240dd8aa30435)) (q (w 0xe6459582e505fe 0x1f404a884b083a 0x278c16280010042 0x223443987c3021a) (w 0x98400e821a8047 0x8c013ca0d00d2 0x9e430e8003058a 0x221c43987c30002))) (q (q (w 0xeec0144023801a 0x1f404a884b0296 0x21cc3e182c50042 0x21cc4438023004e) (w 0x3c00182c50f86 0x400682790c3a 0x148c04b81248043 0x4f432986f9008e)) (q (w 0x165c00e808f01ea 0xda402681ad03b6 0x1bb425c868d0026 0x8413c861d0d02) (w 0x14fa009c00f0002 0x9fc13e83770e26 0x7401f808f0112 0x1a043768597058a)))) (q (q (q (w 0x9ec0ed82790c3a 0x3400780030026 0x70a009c0010042 0x2cc10b820f0192) (w 0x1a04483801704d2 0x6200bc2790e32 0x6640286810dda 0xb14021827d0385)) (q (w 0x105c3ff87a70b2e 0x2cc0bd80170192 0x43431082c50032 0x9e438c8681120e) (w 0x201452988030ffe 0x158401a82a28033 0x106c20e83c70732 0xb1400b807d1712))) (q (q (w 0x1ffc34089730d86 0x5e4028a531006 0x4540e180250a85 0x2cc0bd80c9082e) (w 0x1a04376810d0c42 0x150a00ec2790e32 0x74130825f0066 0x177400b827d141a)) (q (w 0x200c52988050032 0x1bb400987a70ffe 0x4007800d0d02 0x1a006c003058a) (w 0x341ff8001000a 0xd945fd40038006 0x1c0ed82790c3a 0xc00683ff0002))))) (q (q (q (q (w 0x292002c5a30007 0x1f45ca841b078e 0x4343fc862102f6 0x49c000800502b2) (w 0xb3422d40078006 0x1a344628b2902da 0x3613c87190972 0x294c0068009100d)) (q (w 0x19ac0ac87f900f6 0xb84064821b0e4a 0x49c0bd82790e32 0x4361863f0006) (w 0x177400287a7000e 0x1b3c13180f08013 0x9e43958807003e 0x200c529863b12fe))) (q (q (w 0x15c405807d100a 0x5ec3fc807d0012 0x14529880302b2 0x1b0c13c863f0e56) (w 0x40018007024e 0x301425981c0800b 0x64c23c8b1b012a 0x400283ff0212)) (q (w 0xa000c003024e 0x1e0028d790146 0x6045c18005023e 0x12da003c007000a) (w 0x43436b8479146e 0x3602080048013 0x49c05a83990011 0x41ff80030212)))) (q (q (q (w 0x140038d75088e 0x2c000c01b001a 0x161be80008007 0x2003c3790001) (w 0x5400040098022 0x361bd80008017 0x2007c7af0001 0x2c0614011905e)) (q (w 0x336a009c0090006 0x5600180090016 0x1864039845d09bd 0x109c21183a10b6e) (w 0xf3423c84110272 0x188403786b50212 0x3c08686d713c6 0xdfc00040178022))) (q (q (w 0x6641f387f68033 0x2400088330dca 0x356200dc00b0006 0x24243c688410996) (w 0x85441a818f01de 0x2d200ec0050002 0x244084839f0736 0x85441a80170116)) (q (w 0x18ec48b801d104e 0x1fdc000800f0022 0x1b94411801b002a 0x2400580011066) (w 0x15f4365400f8006 0x28c08781588023 0xc41184c9024e 0x1400680090016)))))) (q (q (q (w 0x5d441940158002 0x66400a8017904e 0x400c88351046 0x1f40428010802b) (w 0xc000800f1046 0x43c0bd400f8026 0xc26481270146 0x1400680090016)) (q (w 0x3c0868621002e 0x208c00c8835002a 0x63c2ec40038002 0x400188230992) (w 0x66400b800d000a 0x44118019106a 0x13240c781568013 0x5c00680050002))) (w 0x24007810d0c42 0x208c00c88350006 0x1c00684150002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h32 h40 h43 h55 h59 h60 h61 h79 h95 h96 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4043 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1008 82),(R u98 Z1948 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z305 15),(R Z4148 u121 121),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u32 Z1190 32),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3594⟩,⟨(R u43 (R u15 Z525 15) 43),(R u32 Z1400 32),Z2371,Z3806⟩,⟨Z777,(R u34 Z1723 34),Z2782,Z3939⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,(R u40 Z2013 40),Z3337⟩,⟨Z336,(R Z1230 u96 96),(R u124 Z2268 124),Z3641⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),Z2488,Z3843⟩,⟨Z821,(R u43 Z1764 43),(R Z2881 u55 55),Z3960⟩⟩,⟨⟨⟨Z186,Z4102,Z186,Z186⟩,(R u18 Z1087 18),(R u43 Z2067 43),Z3488⟩,⟨Z406,(R (R Z1283 u91 91) u121 121),(R Z2324 u111 111),Z3706⟩,⟨Z643,Z1510,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R Z2989 u60 60),Z4003⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4130 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,(R u34 Z2132 34),Z3545⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2344,Z3759⟩,⟨Z715,(R u32 Z1617 32),(R (R Z2726 u55 55) u61 61),(R Z3915 u121 121)⟩,⟨Z940,Z1893,Z3195,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4047 u91 91) u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u40 Z1959 40),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u15 Z314 15),(R Z4154 u115 115),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1199 32),(R u43 Z2224 43),Z3603⟩,⟨(R u43 (R u15 Z531 15) 43),(R u124 Z1436 124),Z2380,Z3813⟩,⟨(R u15 Z781 15),(R u98 Z1732 98),Z2793,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R u40 Z2019 40),Z3385⟩,⟨(R Z348 u79 79),Z1236,Z2281,Z3665⟩,⟨(R u15 Z619 15),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z830,Z1779,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4107,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),(R u43 Z2077 43),Z3495⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3721⟩,⟨Z653,(R u32 Z1515 32),(R Z2671 u60 60),Z3900⟩,⟨(R u82 Z910 82),Z1854,(R u124 Z3007 124),Z4008⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4135 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3559⟩,⟨(R Z483 u2 2),Z1337,Z2357,Z3786⟩,⟨Z719,(R u32 (R Z1629 u31 31) 32),(R (R Z2750 u119 119) u125 125),Z3922⟩,⟨(R u18 Z971 18),Z1901,(R Z3199 u61 61),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4055,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1032,(R (R Z1984 u47 47) u55 55),Z3321⟩,⟨⟨(R u15 Z318 15),(R Z4159 u121 121),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1211,(R u43 Z2232 43),Z3618⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1452,(R u40 Z2450 40),Z3826⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1739 98),Z2802,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1071,(R u40 Z2026 40),Z3445⟩,⟨Z384,Z1247,(R (R Z2297 u47 47) u61 61),Z3683⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1800 34) 40),Z2932,Z3992⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4111 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2097,Z3517⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),Z2332,Z3735⟩,⟨(R Z665 u79 79),Z1533,Z2692,Z3906⟩,⟨Z917,Z1868,(R u124 (R u123 Z3101 123) 124),(R Z4012 u121 121)⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3575⟩,⟨Z501,Z1355,Z2362,Z3793⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1663 1) 34),Z2756,Z3928⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z3221,Z4033⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4059 u115 115),Z88,Z88⟩,Z1043,(R (R Z2007 u104 104) u119 119),Z3327⟩,⟨⟨Z329,(R Z4166 u121 121),Z329,Z329⟩,Z1218,Z2262,Z3633⟩,⟨Z606,(R Z1468 u31 31),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3837⟩,⟨(R u32 Z796 32),Z1746,(R u40 Z2871 40),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z172,Z4096,Z172,Z172⟩,Z1076,(R u40 Z2032 40),Z3463⟩,⟨(R Z402 u104 104),Z1256,Z2307,Z3690⟩,⟨(R u15 Z633 15),(R u32 Z1503 32),Z2598,Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2938 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,(R u34 Z2122 34),Z3538⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2339,Z3741⟩,⟨Z695,Z1545,Z2710,Z3911⟩,⟨Z934,Z1880,(R u124 Z3112 124),Z4018⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4144,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u43 Z2174 43),Z3582⟩,⟨(R u15 Z518 15),(R (R Z1367 u31 31) u59 59),Z2367,Z3800⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2769,(R Z3934 u115 115)⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3225 u125 125) u128 128),(R Z4038 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4044 u91 91) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z308 15),Z4151,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 Z1191 32),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3595⟩,⟨(R u43 Z528 43),(R u32 Z1406 32),Z2374,Z3808⟩,⟨(R u15 Z778 15),(R u34 (R Z1729 u2 2) 34),Z2783,Z3941⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R u40 Z2014 40),Z3339⟩,⟨Z342,(R Z1232 u96 96),(R u124 Z2269 124),Z3642⟩,⟨Z616,Z1478,Z2499,Z3847⟩,⟨(R (R Z824 u79 79) u96 96),Z1765,Z2898,Z3981⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R u18 Z1088 18),Z2070,Z3489⟩,⟨(R u1 Z408 1),(R (R Z1285 u91 91) u121 121),(R (R Z2325 u111 111) u125 125),Z3716⟩,⟨Z650,(R u32 Z1512 32),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R Z2991 u60 60),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4132,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1141,(R u34 Z2134 34),Z3546⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2345,Z3762⟩,⟨Z716,(R u32 Z1618 32),Z2736,Z3917⟩,⟨Z949,Z1894,Z3196,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4049 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,(R u40 Z1962 40),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z4155 u115 115) u121 121),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1200 32),(R u43 Z2227 43),Z3613⟩,⟨(R u43 Z532 43),(R u124 Z1440 124),Z2381,Z3816⟩,⟨(R u15 Z782 15),(R u98 Z1735 98),Z2794,Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u40 Z2020 40),Z3417⟩,⟨Z353,Z1239,Z2283,Z3670⟩,⟨(R u15 Z620 15),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1796 u107 107) u115 115),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4108 u115 115),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R u43 Z2080 43),Z3496⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2329,Z3722⟩,⟨Z654,(R u32 Z1516 32),(R Z2673 u60 60),(R Z3901 u91 91)⟩,⟨(R u82 Z912 82),Z1860,(R Z3016 u121 121),Z4009⟩⟩,⟨⟨⟨Z275,Z4136,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3560⟩,⟨Z486,Z1343,Z2358,Z3787⟩,⟨Z720,(R u32 (R Z1630 u31 31) 32),(R (R Z2752 u119 119) u125 125),(R Z3923 u91 91)⟩,⟨(R u18 Z972 18),Z1903,(R Z3200 u61 61),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1997,Z3323⟩,⟨⟨Z319,Z4161,Z319,Z319⟩,Z1212,Z2236,Z3619⟩,⟨Z565,Z1453,(R u40 Z2453 40),Z3829⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1740 98),Z2804,Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,(R u40 Z2028 40),Z3456⟩,⟨Z387,Z1248,(R (R Z2299 u47 47) u61 61),Z3684⟩,⟨(R u15 Z630 15),Z1500,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4113,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R (R Z2114 u107 107) u121 121),Z3521⟩,⟨(R u65 Z434 65),(R u18 Z1305 18),Z2333,Z3737⟩,⟨(R Z666 u79 79),Z1534,(R u124 Z2693 124),Z3908⟩,⟨Z922,Z1872,(R u124 (R u123 Z3105 123) 124),Z4015⟩⟩,⟨⟨⟨Z293,(R Z4141 u115 115),Z293,Z293⟩,(R Z1178 u119 119),(R u98 Z2161 98),Z3577⟩,⟨(R Z510 u66 66),(R (R Z1363 u31 31) u59 59),Z2363,Z3794⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1666 1) 34),Z2757,Z3930⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z3222,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4060,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1044,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3328⟩,⟨Z330,Z1224,(R u124 Z2265 124),Z3635⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3839⟩,⟨Z814,(R u43 Z1751 43),Z2872,Z3956⟩⟩,⟨⟨⟨Z176,(R Z4097 u121 121),Z176,Z176⟩,(R u18 Z1077 18),(R u40 Z2034 40),Z3464⟩,⟨(R Z403 u104 104),Z1259,Z2311,Z3691⟩,⟨(R u15 Z634 15),(R u32 Z1504 32),Z2604,Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2965,Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4127 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u34 Z2125 34),Z3540⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2341,Z3745⟩,⟨Z697,Z1546,(R (R Z2721 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨Z935,Z1881,(R (R u124 Z3123 124) u128 128),Z4020⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4145,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1182,(R u43 Z2179 43),Z3589⟩,⟨(R u43 (R u15 Z519 15) 43),Z1394,Z2368,Z3801⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2776,Z3935⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R (R Z3226 u125 125) u128 128),(R Z4040 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4045 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R Z1955 u104 104),(R u63 Z3267 63)⟩,⟨⟨(R u15 Z309 15),Z4152,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1196 32),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3596⟩,⟨(R u15 Z529 15),(R u32 Z1411 32),Z2375,Z3809⟩,⟨(R u15 Z779 15),(R u98 Z1730 98),Z2787,Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R u40 Z2016 40),Z3341⟩,⟨Z345,(R Z1233 u96 96),(R Z2271 u107 107),Z3651⟩,⟨Z617,Z1481,Z2511,Z3848⟩,⟨(R (R Z827 u79 79) u96 96),(R u43 Z1766 43),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4105,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1089 18),Z2074,Z3491⟩,⟨(R u1 Z411 1),Z1288,(R (R Z2326 u111 111) u125 125),Z3718⟩,⟨Z651,(R u32 Z1513 32),Z2647,Z3896⟩,⟨(R u82 Z907 82),(R Z1850 u104 104),(R u124 Z3003 124),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4133,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3550⟩,⟨Z455,(R u82 Z1331 82),Z2354,Z3763⟩,⟨Z717,(R u32 Z1623 32),(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨(R (R Z967 u91 91) u115 115),Z1898,Z3197,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4052,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u40 Z1965 40),Z3317⟩,⟨⟨Z316,(R Z4157 u115 115),Z316,Z316⟩,(R u32 Z1202 32),(R u43 Z2228 43),Z3614⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R (R Z1441 u91 91) u96 96),Z2435,Z3817⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1736 98),Z2795,Z3948⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,(R u40 Z2021 40),Z3432⟩,⟨(R u40 Z363 40),Z1242,Z2285,Z3680⟩,⟨(R u15 Z621 15),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1798 u107 107) u115 115),(R (R Z2911 u104 104) u128 128),Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4109,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2083,Z3498⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),Z2330,Z3724⟩,⟨Z663,Z1525,(R u124 Z2690 124),Z3902⟩,⟨(R u82 Z914 82),Z1866,(R u124 (R u123 Z3099 123) 124),Z4010⟩⟩,⟨⟨⟨Z283,Z4137,Z283,Z283⟩,Z1158,(R u98 Z2154 98),Z3572⟩,⟨Z497,Z1344,Z2359,Z3789⟩,⟨Z721,(R u32 (R Z1631 u31 31) 32),Z2753,Z3924⟩,⟨(R u18 Z974 18),Z1905,(R Z3201 u61 61),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3324⟩,⟨⟨(R u15 Z320 15),(R Z4162 u121 121),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1214,Z2241,Z3620⟩,⟨Z588,Z1455,(R Z2458 u47 47),Z3830⟩,⟨(R u32 Z789 32),(R u98 Z1742 98),Z2805,Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4094,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1074,(R u40 Z2029 40),Z3460⟩,⟨Z393,Z1251,(R (R Z2300 u47 47) u61 61),Z3686⟩,⟨(R u15 Z631 15),(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4124,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2117,Z3524⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),Z2335,Z3738⟩,⟨Z671,Z1535,(R Z2696 u115 115),Z3909⟩,⟨Z924,Z1874,(R u124 (R u123 Z3106 123) 124),Z4016⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4142 u115 115),(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2166,Z3578⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),Z2364,Z3797⟩,⟨(R u15 Z729 15),(R u34 (R u1 Z1668 1) 34),Z2761,Z3931⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1916 34) 40),Z3223,(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3333⟩,⟨Z332,Z1227,(R u124 Z2266 124),Z3637⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3840⟩,⟨Z816,(R u43 Z1754 43),(R u40 Z2875 40),Z3957⟩⟩,⟨⟨⟨Z184,(R Z4098 u121 121),Z184,Z184⟩,(R u18 Z1081 18),Z2064,Z3465⟩,⟨(R Z404 u104 104),Z1260,Z2320,Z3697⟩,⟨Z637,Z1507,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2971,Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4128,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,(R u34 Z2128 34),Z3542⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2342,Z3756⟩,⟨Z701,(R Z1547 u96 96),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z936,Z1886,Z3177,Z4021⟩⟩,⟨⟨⟨Z300,Z4146,Z300,Z300⟩,(R u32 Z1184 32),(R u43 Z2185 43),Z3591⟩,⟨(R u43 Z522 43),(R u32 Z1395 32),Z2369,Z3803⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2779,Z3936⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z3227 u125 125) u128 128),(R Z4041 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),Z1958,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z310,(R Z4153 u115 115),Z310,Z310⟩,(R u32 Z1197 32),Z2223,Z3602⟩,⟨(R u43 (R u15 Z530 15) 43),(R Z1418 u60 60),Z2376,Z3810⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1731 98),Z2788,Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u40 Z2017 40),Z3372⟩,⟨(R Z347 u79 79),Z1235,Z2276,Z3661⟩,⟨Z618,(R Z1494 u95 95),(R (R Z2538 u115 115) u121 121),Z3849⟩,⟨(R (R Z828 u79 79) u96 96),Z1769,(R (R Z2907 u119 119) u128 128),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4106,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),(R u43 Z2076 43),Z3493⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),(R Z2327 u125 125),Z3719⟩,⟨Z652,(R u32 Z1514 32),Z2654,Z3899⟩,⟨(R u82 Z909 82),Z1852,(R u124 Z3004 124),Z4007⟩⟩,⟨⟨⟨Z244,Z4134,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3553⟩,⟨Z478,(R u82 Z1332 82),Z2356,Z3765⟩,⟨Z718,(R u32 (R Z1628 u31 31) 32),(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨Z970,Z1900,(R Z3198 u61 61),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1027,Z1971,Z3318⟩,⟨⟨(R u15 Z317 15),Z4158,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1205,(R u43 Z2230 43),Z3615⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),Z1447,(R u40 Z2446 40),Z3823⟩,⟨(R u15 Z784 15),(R u98 Z1737 98),Z2800,Z3949⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,(R u40 Z2025 40),Z3439⟩,⟨Z380,Z1245,Z2294,Z3682⟩,⟨(R u15 Z622 15),(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z2922,Z3990⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2089,Z3505⟩,⟨(R u1 Z424 1),(R u18 Z1302 18),Z2331,Z3733⟩,⟨Z664,Z1532,(R u124 Z2691 124),Z3905⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,(R u124 (R u123 Z3100 123) 124),(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z287,(R Z4138 u121 121),Z287,Z287⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3574⟩,⟨Z498,Z1349,Z2361,Z3791⟩,⟨Z722,Z1659,Z2755,Z3927⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1906 34) 40),Z3220,(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4058,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1039,(R (R Z2006 u104 104) u111 111),Z3325⟩,⟨⟨Z323,Z4164,Z323,Z323⟩,Z1215,(R u124 Z2261 124),Z3632⟩,⟨Z590,Z1464,Z2474,Z3835⟩,⟨(R u32 Z793 32),(R u98 (R Z1745 u66 66) 98),Z2859,Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1075,(R u40 Z2031 40),Z3462⟩,⟨(R Z401 u104 104),Z1254,(R (R Z2302 u47 47) u61 61),Z3689⟩,⟨(R u15 Z632 15),(R u32 Z1502 32),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2935 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4125,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3536⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),Z2337,Z3739⟩,⟨Z694,Z1536,Z2700,Z3910⟩,⟨Z926,Z1875,(R u124 Z3111 124),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4143,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u43 Z2172 43),Z3579⟩,⟨(R u15 Z513 15),(R (R Z1366 u31 31) u59 59),Z2365,Z3799⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1669 1) 34),Z2762,Z3933⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3224 u125 125) u128 128),(R Z4037 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4062 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,(R (R Z2010 u111 111) u119 119),Z3335⟩,⟨Z333,(R Z1229 u96 96),Z2267,Z3639⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3842⟩,⟨Z818,(R u43 Z1763 43),(R u40 Z2878 40),(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z185,Z4101,Z185,Z185⟩,(R u18 Z1083 18),(R u43 Z2065 43),Z3467⟩,⟨(R Z405 u104 104),Z1267,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨Z638,Z1509,(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2972,Z4002⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4129,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R u34 Z2131 34),Z3543⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2343,Z3758⟩,⟨Z713,(R Z1552 u96 96),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨Z937,Z1892,Z3194,Z4022⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4147 u121 121),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1187 32),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3593⟩,⟨(R u15 Z524 15),(R u32 Z1399 32),Z2370,Z3805⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2781,(R Z3937 u121 121)⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R Z3229 u128 128),(R Z4042 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
