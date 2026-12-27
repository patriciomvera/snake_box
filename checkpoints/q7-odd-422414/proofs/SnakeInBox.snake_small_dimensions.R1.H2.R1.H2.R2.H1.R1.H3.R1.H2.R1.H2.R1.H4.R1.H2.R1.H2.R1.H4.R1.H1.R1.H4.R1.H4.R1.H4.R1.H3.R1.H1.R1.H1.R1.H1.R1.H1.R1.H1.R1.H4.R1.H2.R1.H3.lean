import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879686285) (lf 8929188018558074372242) (lf 3473695)) (node (lf 783705509597364358) (lf 1482805) (lf 6241869901) (lf 3441003)) (node (lf 6107144219) (lf 1548349) (lf 9150666052578913616040) (lf 1335397)) (node (lf 56628540137479) (lf 15638012103) (lf 134706483585203) (lf 15704342595))) (node (node (lf 4765048839) (lf 792729753094504590) (lf 1540279456911376406) (lf 3424567)) (node (lf 5570453523) (lf 1396146674501730326) (lf 1859683) (lf 3219847)) (node (lf 1286173) (lf 139101174472861) (lf 129207851638955) (lf 15369355310)) (node (lf 2751782921) (lf 129207314768011) (lf 139104933028021) (lf 15369715802))) (node (node (lf 900812294115631238) (lf 132504104607919) (lf 999917328870719638) (lf 3408207)) (node (lf 954862087519248530) (lf 106115288719529) (lf 1892455) (lf 102264782405656)) (node (lf 12953264273) (lf 1630403) (lf 132507057627309) (lf 16644489270)) (node (lf 1400875) (lf 15906480269) (lf 139104664527069) (lf 16108011622))) (node (node (lf 112711552868493) (lf 63225878470707) (lf 1558295504352788506) (lf 3318163)) (node (lf 819738705199775878) (lf 9150449853405433495704) (lf 1071984270166769830) (lf 117658213859356)) (node (lf 1384611) (lf 6912811079) (lf 132507191877809) (lf 14362869846)) (node (lf 129204361715851) (lf 1728595) (lf 3350935) (lf 129204361715851)))) (node (node (node (lf 1597575) (lf 15906218125) (lf 14564368595) (lf 3195173)) (node (lf 95667109314694) (lf 12416622771) (lf 139103053766813) (lf 3178861)) (node (lf 6107389979) (lf 106115557187765) (lf 1630362445917470794) (lf 1966243)) (node (lf 100616656707719) (lf 15638143177) (lf 134156727763122) (lf 16241942642))) (node (node (lf 10134610055) (lf 1071952929991475342) (lf 122610110881991) (lf 3359035)) (node (lf 12013723795) (lf 101717107859607) (lf 8634112179769926238370) (lf 10939924496)) (node (lf 12684861581) (lf 9298023808194401697964) (lf 1062978719843958954) (lf 133052584837166)) (node (lf 7046897705) (lf 1679437) (lf 9150688575524852891828) (lf 16644784218))) (node (node (lf 9597722763) (lf 132503030833297) (lf 119311441764505) (lf 3539279)) (node (lf 1677910023) (lf 136901614297257) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 12886147216) (lf 11953940565911115726914) (lf 9298240007367613317292) (lf 117660227125306)) (node (lf 32438747488267) (lf 183623811153934) (lf 139104597410012) (lf 16108044394))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 121510733439179) (lf 3539297)) (node (lf 963870385950048390) (lf 1414163272303001626) (lf 136905372803303) (lf 16107405340)) (node (lf 1482921) (lf 127008023060679) (lf 1085498367919587536) (lf 15436611686)) (node (lf 8633859947400709554314) (lf 50033618214931) (lf 3547567) (lf 8633859947400709554314)))) (node (node (node (lf 1335443) (lf 11142049619144025096206) (lf 16443449557) (lf 3326251)) (node (lf 9731956877) (lf 12685090997) (lf 995415378645057692) (lf 3424627)) (node (lf 120409073885339) (lf 139100906021045) (lf 131407546245347) (lf 2064419)) (node (lf 127005875364007) (lf 7181279307) (lf 2007157) (lf 2064579))) (node (node (lf 13355901063) (lf 1369121227708629008) (lf 122609976631447) (lf 3506491)) (node (lf 14161436819) (lf 101167352037526) (lf 827491) (lf 128652524994576)) (node (lf 157231907782670) (lf 12953559217) (lf 139104396091627) (lf 12886392886)) (node (lf 15637749927) (lf 7315529805) (lf 136905641238713) (lf 1966181))) (node (node (lf 10403045515) (lf 132504104607889) (lf 136903762026649) (lf 3490135)) (node (lf 5838921751) (lf 136901614280857) (lf 128108608413863) (lf 16644243480)) (node (lf 417827) (lf 1679561) (lf 16040943847) (lf 126456320278586)) (node (lf 90068884478223274941366282) (lf 663625) (lf 1139544861982818492) (lf 16242311282))) (node (node (lf 3154255887) (lf 102816619585683) (lf 122610245001371) (lf 3457383)) (node (lf 12416393367) (lf 103916399648923) (lf 136904835915945) (lf 12215148598)) (node (lf 1876149) (lf 963880284776317062) (lf 1085497268139327664) (lf 2031808)) (node (lf 3288703019) (lf 120410953392339) (lf 3326221) (lf 3288703019)))) (node (node (node (lf 2617319431) (lf 1360112928808026126) (lf 16443416725) (lf 3506479)) (node (lf 14027202705) (lf 9002857885867424759956) (lf 14967062742) (lf 3309941)) (node (lf 981870491076804746) (lf 106115557138589) (lf 130307900334251) (lf 12886327342)) (node (lf 8486322024707362447522) (lf 58829979607051) (lf 136905641320629) (lf 16107880534))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 8191327264458147414166) (lf 3547567)) (node (lf 86321931657363) (lf 31339772715033) (lf 1876195) (lf 16912613392)) (node (lf 157231907782670) (lf 581699) (lf 139104127639725) (lf 15369420854)) (node (lf 12416524425) (lf 15906480331) (lf 136905574121656) (lf 2031845))) (node (node (lf 13624369291) (lf 1466419) (lf 1794139) (lf 3440987)) (node (lf 118207768879239) (lf 136901614182553) (lf 1071984270166999238) (lf 100066027552796)) (node (lf 1466531) (lf 1876173) (lf 132507192107241) (lf 16644522042)) (node (lf 102815948431499) (lf 131955422757064) (lf 3187075) (lf 16913416306))) (node (node (lf 3154239495) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3309929)) (node (lf 14564139161) (lf 103366643826842) (lf 132506789159081) (lf 1335363)) (node (lf 56628003282983) (lf 4899528713) (lf 1666395641519685682) (lf 1876035)) (node (lf 12684992683) (lf 120410953375891) (lf 3375389) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 8929206032956583854226) (lf 3490079)) (node (lf 79174434898054) (lf 3825639475) (lf 6241869853) (lf 3457387)) (node (lf 50029725442067) (lf 33539064504349) (lf 1925227) (lf 15436374118)) (node (lf 100617059377319) (lf 13490512009) (lf 133605898215603) (lf 15705071722))) (node (node (lf 10134560903) (lf 1071953480082866342) (lf 1540278906820018198) (lf 3473719)) (node (lf 10403094675) (lf 1396146124410372118) (lf 63229100089443) (lf 3416479)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 1071986469458690250) (lf 126455514972206)) (node (lf 7046766631) (lf 981896882577490058) (lf 136905641074869) (lf 126458467762266))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 1777753) (lf 3440975)) (node (lf 1237015) (lf 106115288719513) (lf 1612345848116297798) (lf 12886147096)) (node (lf 10470228112) (lf 1663171) (lf 139104127393965) (lf 16912924726)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 139104664527037) (lf 133056342933606))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 122610379350227) (lf 3375457)) (node (lf 963853893275631750) (lf 9150449853405299277976) (lf 1071983720075411622) (lf 119857237147676)) (node (lf 1417379) (lf 6912925767) (lf 132507057856721) (lf 14631305306)) (node (lf 129205167022219) (lf 50033618231379) (lf 3449251) (lf 129205167022219)))) (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 14832804051) (lf 3227941)) (node (lf 1187857) (lf 12685058227) (lf 139103053717661) (lf 3342701)) (node (lf 50031738707987) (lf 106115557187757) (lf 1630362445917470762) (lf 16241680498)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 1099011914909499570) (lf 2031683))) (node (node (lf 11208351879) (lf 1450033) (lf 122610110881943) (lf 3391803)) (node (lf 14161207443) (lf 100617327796375) (lf 8929260084949279064226) (lf 100065222246416)) (node (lf 14832345229) (lf 9298010295745849426076) (lf 1071985919098699946) (lf 16644423726)) (node (lf 11879653543) (lf 6241755211) (lf 9298262528114529304756) (lf 16913219674))) (node (node (lf 10403029131) (lf 106114751733905) (lf 136903762043081) (lf 3162451)) (node (lf 3691192343) (lf 136901614297241) (lf 131407277777123) (lf 126454038577176)) (node (lf 105563586494608) (lf 1646787) (lf 16175194347) (lf 119859250413626)) (node (lf 58827831894059) (lf 183623811121166) (lf 139104597409980) (lf 133056611369066))) (node (node (lf 1171471) (lf 133602945179827) (lf 121510733439131) (lf 3162467)) (node (lf 1253401) (lf 1414163272302936090) (lf 132506789404873) (lf 16644276252)) (node (lf 1876137) (lf 118210990497927) (lf 1085498367919587504) (lf 15705047146)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 3211529) (lf 8633913990596238000266)))) (node (node (node (lf 1597587) (lf 1360113478899417126) (lf 14564368533) (lf 3408175)) (node (lf 14026940559) (lf 16443187381) (lf 1135028616763703452) (lf 3473779)) (node (lf 120409073868947) (lf 103916399599773) (lf 131407546245323) (lf 2064547)) (node (lf 127005338427527) (lf 58829979623499) (lf 1675403389523623988) (lf 15369683030))) (node (node (lf 13356032135) (lf 106114751783085) (lf 118211661586583) (lf 3522875)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 860261) (lf 16107307024)) (node (lf 19193348118) (lf 12953526449) (lf 132507057873101) (lf 13087719478)) (node (lf 12416589993) (lf 7315628109) (lf 136905641107641) (lf 1966309))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 136903761928345) (lf 3539287)) (node (lf 100615582834835) (lf 106115288604825) (lf 131407143526599) (lf 16912678936)) (node (lf 811043) (lf 1745097) (lf 16040943791) (lf 128655343566906)) (node (lf 102816082665643) (lf 663569) (lf 1958111) (lf 2031856))) (node (node (lf 139279) (lf 133603213631667) (lf 999920078253867210) (lf 3506535)) (node (lf 14563877015) (lf 103916399583387) (lf 128108608430249) (lf 12483584058)) (node (lf 1026919682631073954) (lf 1035937878814244998) (lf 1990771) (lf 2064576)) (node (lf 4094009387) (lf 133605092925651) (lf 3457297) (lf 4094009387)))) (node (node (node (lf 1543626759) (lf 97318524510375) (lf 1761367) (lf 3522863)) (node (lf 7674638247921714299016) (lf 1499191) (lf 761937) (lf 3252619)) (node (lf 981886983818403986) (lf 139101174472885) (lf 130307900137643) (lf 13087653934)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 139104664576213) (lf 133055269191766))) (node (node (lf 110512261111943) (lf 97318524493969) (lf 999917878962176150) (lf 3178821)) (node (lf 117108525703317) (lf 106115288719541) (lf 1908965) (lf 85772107743256)) (node (lf 10537345169) (lf 614467) (lf 130307900154029) (lf 128655075131446)) (node (lf 15637881001) (lf 14832771277) (lf 136905573990584) (lf 2064485))) (node (node (lf 13624500363) (lf 32439284441139) (lf 1558296054712647754) (lf 3473755)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 1071984270166999206) (lf 102265050841116)) (node (lf 1859747) (lf 1876181) (lf 132507192107217) (lf 16912957498)) (node (lf 129205167038635) (lf 114912656949392) (lf 3227907) (lf 2064632))) (node (node (lf 385039) (lf 8929061901273753084066) (lf 999919527894007962) (lf 3342697)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 136904835670185) (lf 1597603)) (node (lf 30239724199943) (lf 5436416009) (lf 1666395090623021106) (lf 1597541)) (node (lf 11611234445) (lf 133605092909203) (lf 3359007) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 5973385299) (lf 3522847)) (node (lf 95667176464522) (lf 4094074931) (lf 139103053766869) (lf 3506539)) (node (lf 32437539397643) (lf 33539064438813) (lf 59930565173323) (lf 15704809578)) (node (lf 96218610196615) (lf 14564335817) (lf 134156727894226) (lf 1966147))) (node (node (lf 11208302727) (lf 1071953480082866318) (lf 122610110882003) (lf 3506487)) (node (lf 12013707411) (lf 101717107957927) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 14832345243) (lf 139100905906333) (lf 1071986469458690218) (lf 128654538260526)) (node (lf 3825606697) (lf 1053954476615417994) (lf 139104664330421) (lf 16107913306))) (node (node (lf 1138699) (lf 106114751766673) (lf 5973401625) (lf 3457359)) (node (lf 1677910035) (lf 136902151184567) (lf 1612345848116297766) (lf 13087473688)) (node (lf 12886179992) (lf 1728707) (lf 8855504637150434525356) (lf 12886425658)) (node (lf 58827026571307) (lf 5033746447) (lf 139104664395965) (lf 16644882534))) (node (node (lf 918820095555379338) (lf 63225878437907) (lf 122610379350219) (lf 3490145)) (node (lf 963870386017198226) (lf 1531963) (lf 1908841) (lf 15369207836)) (node (lf 1482915) (lf 5839052807) (lf 132507057856689) (lf 1572965)) (node (lf 6862972516324592599178) (lf 63228026200147) (lf 3482023) (lf 6862972516324592599178)))) (node (node (node (lf 1335435) (lf 1433647) (lf 16443416787) (lf 3309861)) (node (lf 10035389090457605750796) (lf 12148170901) (lf 139103053652125) (lf 3482023)) (node (lf 102814874558611) (lf 106115557187741) (lf 1630362445917274154) (lf 2031651)) (node (lf 127004935774343) (lf 1663051) (lf 1099011914909499570) (lf 2031811))) (node (node (lf 13355835527) (lf 26941189365777) (lf 119311441649815) (lf 3440955)) (node (lf 12013756563) (lf 101167352135846) (lf 8929278099347788546210) (lf 12886081552)) (node (lf 14832607389) (lf 106115557171377) (lf 1941613) (lf 16912859182)) (node (lf 12416524455) (lf 7315497035) (lf 9298276040562678857908) (lf 15436914790))) (node (node (lf 11476770955) (lf 132504104607913) (lf 119311441666201) (lf 3424599)) (node (lf 5838675991) (lf 106115288703129) (lf 128108608643271) (lf 128653061865496)) (node (lf 319523) (lf 1679555) (lf 16175194343) (lf 12483076154)) (node (lf 58827026554891) (lf 183623408467982) (lf 139104597278908) (lf 16644915306))) (node (node (lf 25839664226315) (lf 102816485367955) (lf 121510733373595) (lf 3408231)) (node (lf 10330573028832560988168) (lf 1414162721943142426) (lf 132506789404841) (lf 16912711708)) (node (lf 1482925) (lf 127008023044231) (lf 1085498367919390896) (lf 1966272)) (node (lf 8633913991695749628042) (lf 63228026183699) (lf 3293449) (lf 8633913991695749628042)))) (node (node (node (lf 873787397950750854) (lf 1360113478899417102) (lf 16443482325) (lf 3440943)) (node (lf 11879456909) (lf 16443220149) (lf 1135028616763637916) (lf 3506547)) (node (lf 120409073868939) (lf 139100906021037) (lf 131407546245291) (lf 100067235512366)) (node (lf 127005875298439) (lf 7181393995) (lf 139104933028083) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 97318524526737) (lf 122609976533143) (lf 3326269)) (node (lf 15944596496403) (lf 1515577) (lf 893029) (lf 133050571571216)) (node (lf 19193348110) (lf 106115490054320) (lf 132507057873069) (lf 117659958689846)) (node (lf 11879653513) (lf 14027432139) (lf 136904835801273) (lf 16242221170))) (node (node (lf 13624270987) (lf 8855301943827497320616) (lf 977398781112287384) (lf 3359067)) (node (lf 118207768879251) (lf 136902151184553) (lf 131407143526567) (lf 10940022812)) (node (lf 1368227) (lf 1876169) (lf 16040911023) (lf 16107651130)) (node (lf 96218878664843) (lf 132505178579089) (lf 1949918) (lf 2064624))) (node (node (lf 3154255887) (lf 133602945163411) (lf 999920078253867162) (lf 3539303)) (node (lf 14563877013) (lf 102816351084699) (lf 136905372803273) (lf 1572899)) (node (lf 1368103) (lf 1646665) (lf 1666395641519816786) (lf 14362894422)) (node (lf 3020251149) (lf 133605361361107) (lf 3490065) (lf 3020251149)))) (node (node (node (lf 2617368583) (lf 97318524510351) (lf 1540279456911474758) (lf 3244337)) (node (lf 1204243) (lf 1396146674501828646) (lf 729169) (lf 3449251)) (node (lf 981886983818403978) (lf 106115557073053) (lf 131407411962027) (lf 117659421818926)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 139104664576181) (lf 16644751446))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 972895731106496662) (lf 3293509)) (node (lf 954848893111279762) (lf 101717107974297) (lf 1941733) (lf 10939990040)) (node (lf 12953297049) (lf 680003) (lf 139104396091597) (lf 16107618358)) (node (lf 15637749897) (lf 15906513101) (lf 136904768684216) (lf 2064613))) (node (node (lf 9887797121271134789642) (lf 63225610018867) (lf 1558296054712647706) (lf 3490139)) (node (lf 118209782145171) (lf 9150449853405433594008) (lf 8781695141208057757862) (lf 12886179868)) (node (lf 434217) (lf 1026937276964864194) (lf 132507192107185) (lf 1572931)) (node (lf 102816082649227) (lf 131955422757008) (lf 3293443) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 8929043885775664726162) (lf 1810525) (lf 3359083)) (node (lf 1269787) (lf 846779546229620890) (lf 8855486620552901755048) (lf 14362632278)) (node (lf 56628540203047) (lf 14027399367) (lf 134706483716307) (lf 1876163)) (node (lf 15906218155) (lf 8929206034056162730178) (lf 3408159) (lf 15906218155))))) (node (node (node (node (lf 1335431) (lf 15906349229) (lf 7852433491) (lf 3178789)) (node (lf 95667176464518) (lf 7852204085) (lf 139103053766861) (lf 3539307)) (node (lf 50031738724379) (lf 1423171020843745308) (lf 58830516477995) (lf 1966115)) (node (lf 127005338443943) (lf 15638077641) (lf 134156727894194) (lf 1966275))) (node (node (lf 13355786375) (lf 1071953480082833550) (lf 119311441748119) (lf 3522871)) (node (lf 10403111059) (lf 101717107957911) (lf 133606435250403) (lf 83572547584016)) (node (lf 14832345237) (lf 7084401006900703232156) (lf 1071986469458493610) (lf 16107552814)) (node (lf 7046832169) (lf 1053962173196812426) (lf 9298276040563618513076) (lf 133055537627226))) (node (node (lf 5033271307) (lf 132504104607917) (lf 136903762043093) (lf 3490127)) (node (lf 30238247673875) (lf 101717107875993) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 12886179984) (lf 1859779) (lf 9298226494919463764140) (lf 13087752250)) (node (lf 58827831877675) (lf 183623811153990) (lf 139104127525053) (lf 16913317990))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 122610379350171) (lf 3514795)) (node (lf 963870386017198214) (lf 1414163272303001642) (lf 1621353596925313064) (lf 128653330300956)) (node (lf 1417385) (lf 6912794631) (lf 132507057660081) (lf 1876160)) (node (lf 8633913991695816810658) (lf 63228026216531) (lf 3514795) (lf 8633913991695816810658)))) (node (node (node (lf 1597579) (lf 26941189349415) (lf 14832836821) (lf 3326245)) (node (lf 10035389090457605750792) (lf 16443154611) (lf 1135028616763703500) (lf 3391859)) (node (lf 102814874558603) (lf 139101174472891) (lf 1630361895557480490) (lf 2031779)) (node (lf 100617059360903) (lf 6107537483) (lf 133605831098546) (lf 2064451))) (node (node (lf 11208417415) (lf 26941189333009) (lf 122609976631495) (lf 3473723)) (node (lf 14161240211) (lf 101167352135830) (lf 1876069) (lf 13087408144)) (node (lf 8117414155484147122316) (lf 12953559225) (lf 1639370194458083372) (lf 102266795671606)) (node (lf 11342766217) (lf 5167996941) (lf 136905641238745) (lf 15705350250))) (node (node (lf 13624254603) (lf 132503030800529) (lf 136903762043033) (lf 3473751)) (node (lf 47832447000599) (lf 136902151184565) (lf 128108608643239) (lf 16107372568)) (node (lf 352291) (lf 1745091) (lf 16175194287) (lf 15369453626)) (node (lf 58827831861259) (lf 1712209) (lf 139104060407996) (lf 16913350762))) (node (node (lf 1140973575) (lf 133603213615283) (lf 122610245066955) (lf 3424615)) (node (lf 10268893321) (lf 103916399648939) (lf 136904835915977) (lf 11678277678)) (node (lf 1876141) (lf 1035945575462789314) (lf 1085498367650955440) (lf 16241918066)) (node (lf 1417261) (lf 102158438002440724053245970) (lf 3244301) (lf 1417261)))) (node (node (node (lf 1105927) (lf 1360113478899384334) (lf 14832803989) (lf 3457327)) (node (lf 14026940557) (lf 16443154581) (lf 14967070935) (lf 3539315)) (node (lf 837755303000948874) (lf 139100906021021) (lf 130307900334283) (lf 102266258800686)) (node (lf 6715398561535624495238) (lf 6107521035) (lf 136905641320661) (lf 128657222615126))) (node (node (lf 9740205152083657170950) (lf 132503030849709) (lf 999917878962176198) (lf 3350935)) (node (lf 46731190542357) (lf 31339772813337) (lf 958565) (lf 16644177936)) (node (lf 19193315342) (lf 1597507) (lf 139104127639757) (lf 119858981978166)) (node (lf 15637815465) (lf 14832738507) (lf 136905574121688) (lf 2031717))) (node (node (lf 11476885643) (lf 8855234388183685070992) (lf 1117012018828214424) (lf 3391835)) (node (lf 100615582834823) (lf 136902151184537) (lf 127008828350631) (lf 95667980976156)) (node (lf 1400995) (lf 1745101) (lf 1080995317913796782) (lf 133053390143546)) (node (lf 129204361732267) (lf 132505178546321) (lf 3162371) (lf 16644980850))) (node (node (lf 3154239499) (lf 133603213598867) (lf 999920078253801626) (lf 3211625)) (node (lf 14563877001) (lf 103366643826858) (lf 136905372803241) (lf 1573027)) (node (lf 30239724216359) (lf 7047028807) (lf 1666395641519816754) (lf 14631329882)) (node (lf 11879686315) (lf 133605361377491) (lf 3424537) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 131403384971407) (lf 1540279456911474710) (lf 3408183)) (node (lf 5570224147) (lf 1396146674501828630) (lf 193520221225040) (lf 3187075)) (node (lf 981886983751221386) (lf 139101174472877) (lf 131407411765419) (lf 119858445107246)) (node (lf 1384489) (lf 129206375243915) (lf 139104933028053) (lf 16913186902))) (node (node (lf 110512261243017) (lf 106114751783057) (lf 999917878962077846) (lf 3342661)) (node (lf 954862087250813074) (lf 136901614297269) (lf 2007269) (lf 100065759117336)) (node (lf 12953297041) (lf 811075) (lf 139104396091565) (lf 133053121708086)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 1121530463204868280) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 1558296054712582170) (lf 3539291)) (node (lf 118209782145159) (lf 9150418326558640242840) (lf 1044962122311188646) (lf 13087506460)) (node (lf 10773348927599370633250) (lf 1630279) (lf 132507192074417) (lf 1597632)) (node (lf 129205167055019) (lf 131955422724240) (lf 3326211) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 8929061900174174208146) (lf 6241869909) (lf 3391851)) (node (lf 3959660571) (lf 102816283967642) (lf 9150634525732254580904) (lf 14631067738)) (node (lf 56628003266567) (lf 14564270279) (lf 134706483716275) (lf 15436636262)) (node (lf 12685025453) (lf 8043744303020015894674) (lf 3440927) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13123eec3f7086d 0xd723efc14d02a6 0x1a942fd47e1870a 0x1f8e34e86148bf7) (w 0x42409947e58cde 0x1fa602980808fcf 0x115a3f5c0a705f1 0x11341ae47ed870a)) (q (w 0x1fbe2fd8662889b 0x19c2314c6a50c51 0x6b415746718bca 0xd0c1a385228fe3) (w 0x1fd60d885008fe7 0x1f823fbc3f708e5 0x17a430247f9876a 0x17d23fdc1350c0b))) (q (q (w 0x77c11445f58cce 0x1ffe0be82128ffb 0x200606b818f0561 0x1802401c27305ed) (w 0xaba402c6170d1a 0x36421f48078186 0x2026084813481b3 0x52405c1cb0429)) (q (w 0x10fa406c15904ee 0x66a407c37d070a 0xdca408c03306d2 0x8dc2b5481386fa) (w 0x89402a8526902b 0x20664028134902f 0x9e240dc0cb026d 0x7f42e5481d8512)))) (q (q (q (w 0x14c42b4481f83f2 0x179430b82169043 0x16f2411c1370c02 0x16542c44825889e) (w 0x20a62a585d4904f 0x5ca415c5310a45 0x13d42db482d859a 0x1dd437e8014905f)) (q (w 0x199633386649063 0x191a419c68d0c89 0x20d630c86478cce 0x19522f1c5e30c41) (w 0x20de33186558d4a 0x18aa41cc5e70c61 0x20f62fe883b8d46 0x5241cc8390cb9))) (q (q (w 0x5237fc7770dfe 0x523bbc7130f22 0x5237bc75f0dee 0x20b2379c7470de6) (w 0x1124226474785a6 0x11362f286168893 0x46e08e800b0235 0x4761a1834508e5)) (q (w 0xa84416c5e70c49 0x12fc2e4483f8c06 0x1a743264841897a 0x1084421c5ff0c9b) (w 0x211e2f185fe908b 0x2126301882d0545 0x52425c5e90ca5 0x186a378c7330de2))))) (q (q (q (q (w 0x1934321461b8bd2 0x21360ea82248e67 0x180a427c48706b9 0x113c2dd45e78bce) (w 0x21460db85b88c07 0xc3c3de87130e8d 0x8cc0b948538616 0x1e4c37e817290ab)) (q (w 0x1e4e31d83488dfb 0x215e0ab815905ed 0x216625e84bf0b95 0x5ca3a3c8570e8e) (w 0x1d1c389c7bd0e26 0x183a3dec2cd05a6 0x8a22f0c15f0bc2 0x16542dd460f80a2))) (q (q (w 0x215611c885490af 0xc2c19a81f705ed 0x217618782f890b7 0x217e17c805705ed) (w 0x21860aa81590565 0x218e1a083450881 0xcd2432c1df0a4d 0x20ec30f48678482)) (q (w 0x21ae15182e910d3 0x195a436c5950b0d 0x13a43ea486f8d46 0x1752439c7c710e3) (w 0x9043ea48758aaa 0x16da43cc72d10ef 0x20cc300487b8b2a 0x138243fc3cb10fb)))) (q (q (q (w 0x1082440c18709da 0x1882425c6271096 0x56415646218fc6 0x21fc09b47e382aa) (w 0x179430081369107 0xa2c15645e58c2e 0x221642281368c2f 0x2152321c69d0c85)) (q (w 0x185e3f181910c2e 0x1f8e0c8855509c1 0x21561a0834709c5 0x174c0ee860f05f5) (w 0x1bbc38d80148c1f 0x218c43080148ddf 0x221e14680c090c3 0x222625c84bf0b09))) (q (q (w 0x4ba409c8130add 0x66a445c48d064a 0xe1c27f419b82aa 0x89a446c56d0ad6) (w 0xbda447c1830472 0x16e2448c30904ce 0xaba449c4bb097e 0x15ba44ac0d304e2)) (q (w 0x12b244bc3850712 0x226600780590a4e 0x226e0fc82070a4d 0xb7233ec6a50cf9) (w 0xb7a16ec2e102d2 0x1a42170c16702da 0x15dc31686a58d3a 0x227e0888142913b)))))) (q (q (q (q (q (w 0x187a129c1b304a5 0xbda450c68f0d46 0x12f42a348a384b2 0xa2414882f8914b) (w 0x22a63108218914f 0xbe417f81f903d1 0x22b634f85d69157 0x181e0af80010c0e)) (q (w 0x1a3a457c1c5039a 0x1a8c33648b18d46 0x175c00048b38d1e 0x21a415145d78bb2) (w 0x7aa2ecc26105ce 0x1a8c30948b583ee 0x66245cc62b116f 0xcac19a419982aa))) (q (q (w 0x22ee0b38169049a 0x22f63ac81cb0e55 0x13222f4c5e90c65 0x12e4255463382fa) (w 0x16429544ab82b6 0x15429548bf80ae 0x14c429248c180a6 0x231620a84909187)) (q (w 0x1644463c3010b99 0x21a6434829c9193 0x213a465c5310b91 0x2336239884f890a) (w 0x1a3a467c28f0b99 0x11ac17d468f916e 0x234e089847491a3 0x18bc46ac68d0d05)))) (q (q (q (w 0x173c14a85c891af 0x7e40ff822491b3 0x237613082e891b7 0x187c46fc6a30cfd) (w 0x238e206840091c3 0x1a02472c2c10669 0x1424348c6910d3a 0x13ac2b448e78aea)) (q (w 0x13760ba84dc91d3 0xa7233fc8b70cfd 0x10542e748b782fa 0xd0c1a2847a91d7) (w 0x18ec34f864a91db 0xbfc0ab88aa8c97 0x23be18785cc9157 0x19ba478c3f708f5))) (q (q (w 0x1fc40cd48f38d3a 0xbc01984408fe3 0x23de207835c91eb 0x23e63b484a30991) (w 0x13fa47dc3b708e9 0x23f62b4856d036e 0xd72310c6210425 0x96415948ff86fe)) (q (w 0x240e0b382e29203 0x16aa482c40b06b9 0x241e2db85bd0526 0x1daa484c2f90e89) (w 0x1a8c320490b8946 0xa2416d462b8c56 0x16ec0dd84fc921b 0x784114490f8b6e))))) (q (q (q (q (w 0x244e3f882b29223 0x1af636286bd0029 0xd2400088ad0c75 0x15542a984a88c77) (w 0x96c12f8606915b 0x171414a85ac84b7 0x5860b0801484bf 0x16e248ac2730565)) (q (w 0x9cc17f491789ca 0x246e18582fa9233 0xba248ec4110b91 0x1884151491f8bd2) (w 0x12a625c84a88c43 0xf60b5803d06b9 0x1252490c37f06e1 0x11da249c49306ae))) (q (q (w 0x36224ac4870736 0x10542c240d98892 0x13ec22585b69247 0x16dc0dd85ba924b) (w 0x23ee47d847a924f 0x24a605682f1022d 0x163a495c0cd0265 0x1a8c2fe492d84e6)) (q (w 0x24be41e81348d47 0x24c61c783970c75 0x24ce1c3837d09c1 0x24ac49ac83d05d5) (w 0x1641d2493781fe 0x4da49cc47508e6 0x24f614f893b908e 0x24fe14785810b51)))) (q (q (q (w 0x15aa2a3c3bf0a8d 0xe0c0214941849a 0x15ba4a1c1b9004e 0x1a8c32b494589d2) (w 0x42422f87e70caf 0xfa41f1863a8d47 0xfa6272856e87c7 0x251e1ca810108bd)) (q (w 0x15bc2b482030a8d 0x1a0c346865a9293 0x15ac2a0835c8d07 0xa5417b494b912e) (w 0x3fc099494d851e 0x3342228844929f 0x199c34a49519256 0x148a4a9c65d0aea))) (q (q (w 0x9cc2c349558a6e 0xa7c416865092af 0x2566423829e905b 0x107c4adc843026d) (w 0x2116422813292bb 0x78c48c495f81a2 0x62c27684da9233 0x18fe31f834892c3)) (q (w 0x19424b1c4f70b71 0x34444146518cce 0x18e4313496580e6 0x10dc018843a8c4f) (w 0x259e12683348c73 0x25a631c8373086d 0xab4157802f0335 0x25b6068813292d7))))))) (q (q (q (q (q (q (w 0x16f24b7c2c10559 0x25c627884db035a 0x25ce2cc826b0b0d 0xa7a4bac5510ba9) (w 0xcc1b8497781a2 0x138a4bcc4d909b6 0x16da3fac4d90fea 0xb14158497b89d2)) (q (w 0x25fe2ca85c892fb 0x26060e0838d0a4d 0x13f24c1c10905d9 0x261e2de89858362) (w 0x115a4c4c10908bd 0x262e21b844101b6 0x16b231ec63d0691 0x26362c2858f051e))) (q (q (w 0x130c26481a309cd 0x1a3430081348347 0x1cc1e586458c8a 0xd263258348931f) (w 0x11ea325c6670cb9 0x152c47e465d822a 0x148c02d83a28ccf 0x190c33749918a4a)) (q (w 0x19be18083348c87 0xf1a4c9c1bb0669 0x13a42b4499586c6 0x26660398134932f) (w 0x266e157802f0559 0x12aa4cec2c50b75 0x29444344ab868e 0x12a60ad84a8910f)))) (q (q (q (w 0x65a13fc15904fd 0xd141ff419782aa 0x16a625f85a887ff 0x12b22d5c4bf0b55) (w 0xd041b744ad82b6 0xdc61a0837086df 0x100a13ec15904f9 0x55c0f24403868a)) (q (w 0x79e0ab81e683cb 0x7a20f5c15703d5 0xd0c1d141e982ae 0xff61a283fc8747) (w 0x672200c3450801 0xd041b9419d82aa 0x169e25f85a686e7 0x9e213dc15904f5))) (q (q (w 0x12fc2d6427982b2 0x7b60ab81ec8b5b 0xe922a2c4bd0a89 0xd0c1d343a58686) (w 0x1fe61a187f8874f 0x140227ec4bb09f9 0x12f42a445018976 0x13fe25d84fe8a93)) (q (w 0x23c240ec1591039 0xd1447148f1892e 0x22d60ab88b491c7 0x2482456c15b1159) (w 0x12fc49f49218682 0x97e20a825e927f 0x20420e8c14f03a1 0x12cc273481182aa))))) (q (q (q (q (w 0x12de25b859289cf 0xfba297c4b50a5d 0x54c25243ef867a 0x164e031888a894b) (w 0x185a3dec8530f79 0x56c44c4617865a 0x222e0a788ae90a7 0xf8a44cc33b1261)) (q (w 0xd0440943e3867a 0x17762ee80009027 0x22efc5df0001 0x18240af40018bb6) (w 0x1826305815e8bb7 0x17da0afc60d02bd 0x1a342f945f78d3a 0x182e34f866a8be7))) (q (q (w 0x22edc6a10bb5 0x1a6c30440018d36 0x17b633085ec8c13 0x18f22eec6610bb9) (w 0x18dc2f8460d8cc2 0x184631b86108be3 0x177a31ac6370c69 0x55400a45df8c6e)) (q (w 0x5960b2801482ab 0x520adc15b0029 0x56400a415782ae 0x58e0b1801482b3) (w 0x5231bc6f90029 0x1c0c00a463d8e02 0x19ae38580148cc3 0x52346c7090029)))) (q (q (q (w 0x1c3c00a469b8daa 0x1a7e38280148d3b 0x5ca00ac6a90029 0x340b94007800e) (w 0x460088172801b 0x12920b9c6fb02e5 0x12a2252c4b1067e 0x12e425644a9868e)) (q (w 0x1a8625c88ac895b 0x97a354c40d127d 0xd1c0ad425f897e 0xcde19b863682b7) (w 0x5ca31bc77b0c79 0x1dfc33041738efa 0x19863c4866a8c7b 0x1a6a335c7870d19))) (q (q (w 0x1e3434e468d8dbe 0x1a763c1869e8d37 0x1d1a00ac6af0029 0x15c429469f861e) (w 0x1b56153881c8d5f 0x1b7e006800702b1 0x1be6084839508c1 0x1bee1ff80b10b0d)) (q (w 0xcd2380c3bf0ad9 0x15c0f447038b62 0x1405589128e0b 0x1c2e02b81188e13) (w 0x2bc455470f85f2 0x195c09a47478016 0x1df6416841e8ef7 0x4da3bfc3630839)))))) (q (q (q (q (q (w 0x1ccc1e6478980e6 0x214e29e88fc905b 0x163a456c40b1245 0xf32457c587081a) (w 0x15342ea49238c8a 0x15bc10188a49263 0x81c2a2493f8ad2 0x165c4bd499f8b9a)) (q (w 0x268e05583fe9343 0x1bba497c92f05d5 0x26960068011000e 0x269e12c83e10b11) (w 0xb8a4d4c17509c1 0x26ae48a82af0316 0x1cc322c6450791 0x26be080892a935b))) (q (q (w 0x173a4a4c4e91291 0xad433749b1861e 0x26ce0d582ac8cdf 0xf2a4dac3fb0881) (w 0x2692037c06f06ce 0x26de39082cf05aa 0x17324dcc8330799 0xac0aa49bb881a)) (q (w 0x26fe12c8806937b 0x19ea4e0c60d0cf1 0x22c42ba45df8bbe 0x142446a864e8cf7) (w 0xe541b184a3083a 0x267c2e449c387ce 0x167c2e4499f8b3e 0xf841c68472938b)))) (q (q (q (w 0x27261f0843a938f 0x1c224e5c5350ad5 0xa542e747098162 0x273e14a85a8939b) (w 0x116a32cc6a50cb1 0x273c2e7495392a6 0x1c844d249cf8b92 0xd261a483ee934b)) (q (w 0xfbe245848d06b9 0x1a2a4e8c1ff0b9d 0x103c48e45e18bc2 0x10dc05584028d17) (w 0x13ac26c40ab887e 0x136248ec3690a9a 0xdf42b449d386d2 0xe1c2b549d58702))) (q (q (w 0x9442b749d78ada 0x276e253852293b3 0x27762cd83f30b09 0xac24efc59d0b0d) (w 0xee41d249e18316 0x14cc1cd852293c7 0x20862a5882093cb 0xeae1d983ab0a11)) (q (w 0x17521d9c369086d 0xda442749e7892e 0x27ae44380fa93d3 0x27b6271838109b5) (w 0x26424f7c30f05f5 0x264625389db076e 0x9f24edc57f0b95 0x27c617f82fb0516))))) (q (q (q (q (w 0x27ce1c283891041 0x161a4fac259053d 0xbea4fbc59d04de 0x27ee0f189f9821e) (w 0x27f623b80af0801 0x1c123a3c0b10e8d 0x15224ffc2f903ee 0x2806295852303b6)) (q (w 0xc2c501c1db05f5 0xd4c1be80aa940b 0x1534275893e940f 0x30c4e44a0986a2) (w 0x273e29e89ce9393 0x2bc505c3a508ed 0x283649c84010016 0x16e2507c2730559))) (q (q (w 0xb1419a4a118b22 0x285601981969427 0x136250bc53d0b91 0x9fa50ac4db142a) (w 0x286615982b10512 0xd724a4c54d1291 0x111c1ae4a1b89ea 0x15c0f24a1d8896)) (q (w 0x274e27789d2943f 0x288626c837f12f1 0x288e229845106b9 0x1f8620783bb0fc1) (w 0x241e1a984f5120d 0x173a4fec9fd08e5 0xd72512c5391136 0xb5c2de4a278a6e)))) (q (q (q (w 0x168415f85b89453 0x25561cd89549457 0x28b629c83150b9d 0x28be2d083110b99) (w 0x14dc2e782f30a51 0x9f2179c39b092a 0xbdc518c2fb015a 0x25542e982f29467)) (q (w 0x28d62a884aa85e7 0x10f251bc2710565 0x16ec158840d09a2 0x28e616580db0b7a) (w 0x173a51dc2950b55 0x16f251ec539064a 0x29062788a3f8592 0x13dc2b581b30b79))) (q (q (w 0x2692521c5310a96 0x10a426c4a458b42 0x29261f3877e948f 0x292e13981db05ed) (w 0x25fa526c9711429 0x9242b84a4f909e 0xe145044a518a82 0x294e10385cc9413)) (q (w 0x11ca52ac0cb0265 0x25fa52bc3bf0772 0x295c50e4a59890e 0xd7252bc3f7092e) (w 0x9cc17c4a5b8776 0x1664137858894bb 0x287452b8a5894bf 0x172c18b849094af)))))))) (q (q (q (q (q (q (q (w 0x172a52cc59512fe 0x14f44bf4a618a7e 0x298e1fa884f06ba 0xcd237dc6fb0b09) (w 0x9cc4b54a658616 0x129c2a889d294cf 0x29ae0db84fc94d3 0x4d2536c53306b9)) (q (w 0x7f40f24a6f81fa 0x168e2d185ba94e3 0x29ce1a9859f121d 0x29d627b84e90335) (w 0x172a53bc59f06b9 0x9242b64a798a72 0xb2c5264a7b8a6a 0x267c1ae4a4d8b7a))) (q (q (w 0x213c4e2835c933f 0xc7c18d89a4938b 0x29fe1a9849094fb 0x4da540c30f05ed) (w 0x29f42e64a8381a2 0x2a1e1db88f6950b 0x2a261fd80dd0875 0x2a2e1f985970b09)) (q (w 0x14c44f9868b06b9 0x2a3e06887e6951b 0x2502548c28b04f1 0x195c09c4a9389da) (w 0x24161db8904952b 0x29362e984e91499 0x15124e7c357139d 0xf9c20f4a9786ae)))) (q (q (q (w 0x2a661f3841c883f 0x257254dc80d05f1 0xbaa4aec0cd07ce 0x33c15048399072) (w 0x2a7e12c82ac953b 0x16ea550c5c10b6d 0x16bc5424aa38b42 0x16842e64a8589ee)) (q (w 0x14fc12689a514fa 0x2a1654285690ade 0xd7453e83bf0b95 0x1c6c1c484f70b5e) (w 0x16e2552c40f0e42 0x15a42e0853f136e 0x1cac38c8a85154a 0x29da542c72d0e4e))) (q (q (w 0x29f42e785cd0a7a 0x1c8438d84f509ee 0x26942d085be94ef 0x15bc29f824d136e) (w 0x91c5224aa78ad2 0x291653e856d0b96 0x14fc2b289b70669 0x2a9c27b8a7d148a)) (q (w 0x1cac38c8a85148b 0x29f2542c72d0e4e 0x16e2553c5cf1282 0x14fc1ae89b70822) (w 0x1f8453b8aa70a7a 0x1c64390871b070a 0x2a1439687270e56 0x172c20a835c954f))))) (q (q (q (q (w 0x13dc53b8a7d0776 0x1c8438d83870ac6 0x26942d085ca9553 0x15ac4a0824714fa) (w 0x2ab62e183349557 0x159c29f89b70b7e 0x2a145538aa91556 0x1cb4393872b0e32)) (q (w 0x29f438185ca8acf 0x1c0e27b85590abe 0x26dc4d285a10b71 0x16e2542c247049a) (w 0x2a1429f89b7155a 0x17243f085b6954f 0x117c41b849e955b 0x1b5c38b81070906))) (q (q (w 0x1f842e78321061e 0x1c64390871b0886 0x1c7236bc3cf0e5a 0x254c1ae83e7140e) (w 0x29f42e7847d0776 0x128c36b85bd05aa 0x16442ca859f0e52 0x2a145538571155a)) (q (w 0x1c8c39283950e06 0x1cb42b3854d0a96 0x1c6c38c872b0e4e 0x24f236bc71f0e42) (w 0x16742e5471d8196 0x20de32386848e3f 0x1dee080877b128d 0x17342df82d514f9)))) (q (q (q (w 0x16bc2e44aaf9552 0x2a1455385709563 0x2a9a53bca77154f 0x1cac38c8a77154a) (w 0x24e253bc72d0e4e 0x14f4298835d0812 0x1a5c130891e954b 0x9fc15785750e2a)) (q (w 0xf841fc84270946 0x1c8c392871701fa 0x16cc4fe847708e6 0xc0418d830f0b22) (w 0xed42a6854b0e52 0x1a2c4bf85cf0b92 0x2aa455289c51556 0x1cb453b83850fc2))) (q (q (w 0x1c6c38c872b0e4e 0x10021fcc6d70e42 0x1c0c55347158162 0x1c9c3968703948a) (w 0x1c5e1fc87190e56 0x29f4391c2d50b79 0x26dc2de47258b9e 0x1c9655487250a7e)) (q (w 0x12245548a290285 0x1c64392884f07ae 0x1c6c390872d07f2 0x1b5e39387170dae) (w 0x1caa2eec5dd0d31 0x174c2b346998dae 0x80c2e545678d32 0x1b5e11583348d33)))))) (q (q (q (q (q (w 0x16e438bc4110b55 0x1c86083845c8e37 0x1bc2392c1c10429 0x1c9e39c8011001a) (w 0x88a394c11105f5 0x1c393472d8482 0x104420485848e4f 0x291603f8226923f)) (q (w 0x89253bc1df05f5 0x22d41144a7d846e 0x2bc23948b5844e 0xc8c2e64aa588ee) (w 0x22160668884954f 0x268a554c18709b5 0x20b452449a38812 0x9bc17b482d86c6))) (q (q (w 0x14941dc83a29557 0x1ce43934ab38a56 0x1ce613b82f88e4f 0x2ad60ff82030b9d) (w 0xd7255bc1b10339 0x16642c34ab98712 0x2b417b4abb84de 0x7fc2b64abd85f6)) (q (w 0xb341698726957f 0x2b0e08081349583 0x138a562c84f08e9 0x23cc2624ac782ea) (w 0x2b2e296850a9593 0x9f2459c8b30ae9 0x22841504acd851e 0x16f42c882b50aea)))) (q (q (q (w 0x8dc44648a18b6e 0x186c10a4acf82ce 0x2b4e1da83da95a3 0x296a56ac0a902b1) (w 0x296e23d84770816 0x163c2c2828f04f1 0x10ec1bf837295af 0xfdc2c74ad98882)) (q (w 0x2b760ee89f095b7 0xac256fc54f0ba9 0x5541144ae18322 0x7f42b54ae382ae) (w 0x2b9e120814a95cb 0x136427181b1032d 0x21a643482e895d3 0x148a45cc8b905cd))) (q (q (w 0xaba538c52b14e2 0x66c0b481ad04fe 0x5e43034a199432 0xefc248417f82fe) (w 0x2bb62e685cb15d7 0x15e2577c4a30ae9 0x224c3dc4af184c2 0x984458857895e7)) (q (w 0x98414e4af58c3e 0x2be614785ca95ef 0x12c619f84b10c0d 0x10fa57dc24714c9) (w 0x19b257ec3890702 0x152c538466d91be 0x22e645c821895ff 0xb6015802d09c5))))) (q (q (q (q (w 0x11da580c5950b09 0x197632e84010816 0x2b1254fc175153d 0x23b41a984851376) (w 0xfa61e783e89377 0x142a581c5430b9d 0x29b2582c1cb0946 0x5d44804a6d912e)) (q (w 0x40c05a81229203 0x40e2ca8956816b 0x16e2583c4f50ad1 0x9e440e81711572) (w 0x14a417782789573 0x17242e583b70516 0xbbc2944b098a6e 0x2c2e2e485cb08d2))) (q (q (w 0x11da468c5c711a1 0x1752586c52b0ba6 0x2c32587c51308de 0x234646885cd05e2) (w 0xbbc2ea84630b99 0x2c2c58788d10a2a 0xe2437d85b9103a 0x2c241a2835d143a)) (q (w 0x16542c385850162 0x2c2c52c4515923e 0x14540b884bd04f2 0x16140588b09123e) (w 0x172a28ac5950b0e 0x12ec36f8539062a 0x249c2db881d0512 0xd1405885150b76)))) (q (q (q (w 0x14562ca85870b0a 0xee629283b90a55 0x512468c5e50431 0xd8c1e54b09889e) (w 0x2c3619a876c9617 0x2212588c5150fa9 0xfe2589c79906c6 0x3fc37443f9916e)) (q (w 0x6cc2dc48b78eaa 0xd7427d8897162b 0x2aec0ed84bd0dbe 0x11bc55c85230a56) (w 0x152c21286fb13ca 0xd1448f8b111052 0x11be2c385850162 0x2ae62a585350a49))) (q (q (w 0x2c4617d80590745 0xfd429282070a56 0x1b7c0ed83b906ba 0x16ec40e89270512) (w 0x12ec1a285870162 0x2c5e2c2846f0b6e 0x1bea58cc0d11279 0x2c42587c585161e)) (q (w 0x2c5c1a98b0f07ee 0xee42958525040e 0xa2436f881d03b6 0x16dc25d89270b76) (w 0x16141a280b108de 0x24f43a14b0f8b0e 0x30c15a856700f6 0x2bf42a9851504b2))))))) (q (q (q (q (q (q (w 0x76c55c8551121e 0x16ec14486df103a 0x16141a280b1124e 0x11bc2db84bb0b0e) (w 0x1cf2588cb0f0ba6 0x1ec15a87991632 0x2c3c2a98b110ace 0x12ec36f81db1572)) (q (w 0x249c2db881d0512 0xd1412c846f0b76 0x11be2c385850162 0x1982488c5531221) (w 0x2c3e3da800d000e 0x2c4611c8233000d 0x2c5e11c82330dbd 0x1d3c00680070de5))) (q (q (w 0x55c0aa82229637 0x2c760b9800d000e 0x26f258fc5d31271 0x26f6112822300a2) (w 0x26f258dc0111635 0x4458e4b21957a 0x2c8659082fa963b 0x102c2014b2383a6)) (q (w 0x10542d44b2588d6 0x2ca62e78b278b96 0x1c00680110ded 0x153c5674b2b8ece) (w 0x2cb62a78222959f 0x15ac2b783bd1149 0xbfc0fc82f8965f 0x2cce4f683709663)))) (q (q (q (w 0x2cd63b483630ec1 0x88a59bc29105ed 0x28b259cc1b3035a 0x2c9e18a8539164e) (w 0x28ca59dc35f09c5 0x23ac2d44b3d862a 0x2cfe40f81fd11d7 0x7a41df854f0a89)) (q (w 0x2d0640f85cd0b96 0x22d2529ca530b91 0x2b3a5a1c22903ae 0x14e42924acf8a7e) (w 0x2d1e2a985d4968b 0x88259bc289166d 0x169a5a4c1b3035a 0x120c37645a791d6))) (q (q (w 0x2d2e0aa82b291d7 0x13fa5a6c6a10b0d 0x120c36d4b4f95fa 0x2d4e298856a96a3) (w 0xf221e3c395078d 0x23ec1d24b55872a 0x26e432d4b5788f6 0xaca22dc45b06be)) (q (w 0xb5400349b9831e 0x154c5594b59859e 0x2d762a884e096b7 0xbea5afc27d05f1) (w 0x229c5af4b6183b2 0x23ae47587aa96bf 0x172a5b1c3d30d6d 0x15342544b658aba))))) (q (q (q (q (w 0x16542e54b678a96 0x2dae0fb82fa96d3 0x77c5b6c3bf0a89 0x2d6a5b7c5cd0b96) (w 0x154c3fe4b5b83be 0x2dc60ef852a8ffb 0x2db62e58b6d0b99 0x18e621d863901c1)) (q (w 0x2dce014802f044d 0xac41568ad50ba6 0xeec427849096eb 0x207c5bbc41507de) (w 0x2de60fc81fd0b9e 0x16e42dd83891309 0x10441a98986930b 0x57a4c3c9850b56))) (q (q (w 0xd441ef415f8bda 0xd5c1ed43dd87ba 0x253402b82f887bf 0x88a2f6c28f052a) (w 0x2dee2e981fd0406 0x2df6113805303d5 0x6cc0d681671672 0x1ca618b872896ff)) (q (w 0x232a5c0c30f0669 0x23a24e6c531139a 0xeec24848e98a9a 0x172c5bb85ce9707) (w 0x13a42a6856a96ef 0x28962a58a24970b 0x15b42b8854d09fd 0x168418885ca89ff)))) (q (q (q (w 0x2e2616a8b80970f 0x16e25c5c5310b95 0x16842e44b8d85aa 0x2e461ca845e971f) (w 0x11d25c9c3d706b9 0x190c2614b958222 0x22ce45984c28c87 0x100c055800506e5)) (q (w 0x2e660e5850a972f 0x85a5cdc4f109b5 0x1340344b9d906a 0xd441c1809b027e) (w 0x2e861628a64973f 0x120c4d787ef093d 0xb142de47ef888a 0x2e8e22286d0935f))) (q (q (w 0x16045d2c0b104fd 0x2e8c3ce4ba7851e 0x2ea61ca87ce9747 0x20c25d5c28f0559) (w 0xe044b4486190c2 0xc7c19a4bad886e 0x14c1114baf8466 0xab4054827e80a7)) (q (w 0x78440b4bb18562 0x14e029822683c3 0x2cbc2dc841114d9 0x6c411348178b7a) (w 0x13dc5974a6d836e 0x34008869c9767 0xb5416787af16b2 0x10dc1c085bc96b3)))))) (q (q (q (q (q (w 0x110c2de8ba2976b 0x12a40c38b1c976f 0x91c3934bb98972 0x16941ae4bbb849a) (w 0x12b61a384ac977b 0x268a350c3470d41 0x2bc59249a3884e 0x151e25e8546964b)) (q (w 0x27923eec4970fb9 0x154c43249e58a96 0x265e2a6899690cb 0x2a1a560c2c31581) (w 0xd144824a878686 0x2a4e2a68a92920b 0x2202528c3d514a1 0x4436f48818a9a))) (q (q (w 0x2b3e0b78ace8dbf 0x26e25a9c54b16a5 0x12e435749b981be 0x281e1c28a068d5f) (w 0x12c2483c355120d 0x5b459344b182a6 0x7862a981e0964f 0x3625dac44b1769)) (q (w 0x47449c40d98012 0x2636444898c9273 0x29ca1a4c33d0691 0xd145314a7386b6) (w 0x296e4768a5a94c7 0x26124ddc35b1375 0x154c58f49859126 0x2ece0b38bb2963f)))) (q (q (q (w 0x28e24a5c16f1295 0x5340bf4a39888e 0x283608e8a0c82ff 0x2160428003010d) (w 0x21e072800501cd 0x148c292805b0745 0x39e0b986de81cb 0x2b72179c48705e5)) (q (w 0x15444c846df8016 0x2a161208a849323 0x1512381caaf0e05 0x1d41e54aaf83fa) (w 0xcd256ec36307a6 0xb845324bbf8526 0x2c6e3a78b1a9783 0x2f0e45785ad0b0d))) (q (q (w 0x45e0018005022d 0x13125e2c5b50ad5 0xb8419a4bc78946 0x81c58e89a49793) (w 0x2f2e2b7856d0976 0x2f3615d831b0669 0x7aa5e7c3d30d71 0x2f46111805303fa)) (q (w 0x131a5e9c2bb0669 0x5d411344c786c6 0xe8a5ebc06b17ab 0xe544164bd9876a) (w 0x2f7625e80e497b7 0x2f8625c8bdf86b2 0x9fe13f80050335 0x2f8e25d84bd0ad5))))) (q (q (q (q (w 0xac25f2c3630f8d 0x6444c24be78052 0x14025f5c2b117d3 0x7925f6c4db13da) (w 0x2fbe292852300b6 0x13625f8c32d0b95 0x13542c34bf3895a 0x9a613482ac89ab)) (q (w 0x2fd62dc828f055d 0x2fde29283b90a91 0x2c44006801115c5 0x2b8e119823902e6) (w 0x1c00680110d35 0x2ccc2714b118f72 0x2fe61ca850e9667 0x26725fdc0a70231))) (q (q (w 0x4940a14bfd888e 0xf061e0806897ff 0x2c72600c05105f5 0x2e82601c30b0612) (w 0x10ac22a4c05848e 0x302638282f8980f 0x302e184816d1122 0x2392606c5311361)) (q (w 0x36c15748e5849a 0x15b42cd8b82981f 0x1a0e341850e9707 0x2982608c53f0b9d) (w 0xbda2d3c53f0b4e 0x440ad4c1383fa 0x305625c8007001a 0x55260bc26701cd)))) (q (q (q (w 0x5cc0068c198022 0x30761198a649837 0x224460fc21b0669 0x8e419a4c218612) (w 0x462612c2d51847 0x309e55e82fb00b2 0x30a60ef85531641 0xd1c1a1834d1401)) (q (w 0x30ae057858e9403 0x12aa616c3f70b09 0x28d42944c2f8316 0x92c60b4a358a4e) (w 0x29c17f4c31848a 0xbc15740a7855e 0xaba619c273141e 0x30d60178189182e))) (q (q (w 0x30de3548b250b99 0x1104431837f11ed 0x200c5934c398876 0x1262593c30b03b6) (w 0x11ac1ff4c3b887a 0x2ca454b85a8987b 0xdb42704a9796da 0x2a5a61fc4a90d42)) (q (w 0x11b46134c418526 0x167c20785ba9887 0x2f9e0158be6988b 0x311e1c383850b79) (w 0x16ae13982670b55 0x29a624c18f0451 0x9c417b40a784e2 0x2a5c1018b289897))))))))) (q (q (q (q (q (q (q (q (w 0x313606e82ae952f 0x305a627c1910559 0x314615782b10316 0x38a629c2ef0669) (w 0x26bc15880f30856 0x284c60b81b70356 0x1c6c4d74c5585f2 0x20a62cc4f718af)) (q (w 0x1c5c2de4c5b9182 0x98414f4c5d8b72 0x2e341678c1498bf 0xb2460a4c618b72) (w 0xc4417c4c63857e 0x34003869c98cb 0xac234ec7af0022 0x55a3d7c2c70306))) (q (q (w 0x88a633c011000e 0x31a6126854f030a 0x15ac2b7853d07b5 0x4ac04b806498d7) (w 0x7b42b685cf0416 0xd340b98a710a7e 0x15b2538c00f0686 0xd7429e8c6d96ee)) (q (w 0x16842cf84ab14e2 0x19b45cc4a718b2a 0x16e2336c17d098a 0x50a637c5cb0aca) (w 0x1b8a638c2b101ae 0x4d44048c7381fe 0x31be637833498eb 0x128c5cc86910aed)))) (q (q (q (w 0x2eee1568bba8d23 0x285263bc2610d21 0x1a3c1094c7989d2 0x128c0be868f8aee) (w 0xa6c1308c790c7a 0x55460a822b1776 0x91c4d281cb02e6 0x230c34e82f70de6)) (q (w 0x340038b0f02ae 0x305407381730022 0x164425f85950b42 0x91c4b3886718de) (w 0x186c4054bbb866a 0xbdc24f86f30cd2 0x55c00a807507a6 0x4400680070d3a))) (q (q (w 0x168422180e702e6 0x16e454285bd08fa 0x157c2ae85cf15e6 0x9441238bbb0a96) (w 0x564b383350456 0x86426483c50a1d 0x18bc226867111aa 0x128c0be81cb05ce)) (q (w 0x152c4d2863d0d3a 0x259e130854f0a9a 0x13142bb84e51421 0x128c0be86710d4a) (w 0xb9c31e862f0c5a 0xa6c10681cb18f2 0x1cb44d24a1184c2 0x259c461869d1422))))) (q (q (q (q (w 0x55c1878b1b0602 0x3054073886d161e 0x44006800702aa 0xc6c18f817315e6) (w 0xab4393472d802a 0x4400381550e5a 0x5cc579800d01ce 0x1cb600a831b063e)) (q (w 0x259e2bb86a50bfd 0x1e6c3ca84a318ea 0x1b9a3cac7970e92 0xb9c17481cb01fe) (w 0x1b9e63a85fd1076 0xe543ab882d0ea1 0x1e5437387530e96 0x1ec1fe80b304b2))) (q (q (w 0x113c07980f50236 0x159c1ae83d50286 0x174c2a78c47154a 0x250454985710ff2) (w 0x170c2ca859f0886 0x16e42de85910b8a 0xc8418783010026 0x5427b8b5302d6)) (q (w 0x16e2059c72d049a 0x2f6c3a4411b8b2a 0x1d4c3ab87510e96 0x1efc56e87968e93) (w 0x20cc10c81cb0d62 0x1d2463a8601089a 0x110c5a98a930236 0x153c2b3807b089e)))) (q (q (q (w 0x3dc0df8175061e 0x16e42e189410b7a 0x93400a83210286 0x233207bc72d09ee) (w 0xd3407b88e30ba6 0x2b4c2de83db089e 0x170c4a08571188e 0x46c059816b0b72)) (q (w 0x1cb412684f70286 0x1e8a07bc0150642 0x143c08387a70946 0x198c2f4867d05d6) (w 0x120c24f467d8cd2 0xf541ae467d8cfa 0x170c2cf8571188e 0x13dc126816b002a))) (q (q (w 0xd8c4a847498e5a 0x1e0c3a485b88f2b 0x93427b80f716a6 0x42463947838e5a) (w 0x1e6e4b1872c8f2f 0xe5422181cb0cf9 0x1bcc34685bd0ace 0x153c1e789390dfe)) (q (w 0xd14007834d0ba6 0x250454985710012 0x1e6c2e285c30e92 0xc3c18080f70f06) (w 0x93400a8b530642 0x1cb427b811b0166 0x1c0c3368b1a802b 0x14b41978b1d05ee)))))) (q (q (q (q (q (w 0xb14393817302ae 0x15642d8856509ca 0x13a431e84a30b6a 0x3400880070cc2) (w 0x305425e80e710da 0xb3c298853f0d3a 0xa72059c01505aa 0x3de0be8b9911c2)) (q (w 0xc3c58d8bcb04c2 0xb14393852d056a 0x128c2b185590aca 0x1c33084e90c7a) (w 0x39c436800d0022 0x14fc34e8c15097a 0x5416a82cf0a62 0x19b61ca86a28b6b))) (q (q (w 0x72c5cc88d705d9 0x1a340838b1d136e 0x2cc42783ef0dfe 0x16d417b8b1b04c2) (w 0x13a42ac863d0946 0x1c9c296856509ea 0x1a740b98157058a 0x4400386610a62)) (q (w 0x12f4073886d001a 0xb3c16a853f182a 0x2a1459640b3802a 0x1c0ab8155134a) (w 0x14fc0088173001a 0x5416a82cf097a 0x128c07b45b58166 0x153450a40f784c2)))) (q (q (q (w 0x3dc5408b1a8cfb 0x16d4106867d0c7a 0x21b433081570166 0x39c00880070d3a) (w 0x1c9c60a8173001a 0x12f429685310a7e 0xb5416282cf056a 0x101c4e040b3802a)) (q (w 0xddc0d384e7075a 0x1324287857b0aee 0x72c07b8213098a 0x2354338844d0946) (w 0xa7430f88b10c46 0x230a07bc17d04c2 0x3dc5ac81a78a96 0x2c3c5408b1b0b6b))) (q (q (w 0x18dc19b863d10da 0x1c9c15a815902ae 0xb540b98c15058a 0x2c3a19bc015059e) (w 0x20740f2886d0b6a 0xb1439382b505ca 0x5416782d5182a 0xc3c2e545b5841a)) (q (w 0x1eb42da874f0c6f 0x1c25f84af0ef2 0x5416a82cf066e 0x2fc45a943378166) (w 0x21b458780f716b2 0x1eb431b8b1b103a 0x12fc25784bb0ef2 0x2cc15a8337001a))))) (q (q (q (q (w 0xb5460a82c50e4e 0x1ed219bc015059e 0x172407b8491185a 0xc841968b530d3a) (w 0x30541628727056a 0x1eb43bc84af06b2 0x12ec2db835b08aa 0x18dc58d82d706aa)) (q (w 0x2cc19b8011097e 0x172c00a82cf05aa 0x2cc19b8011097e 0xcde00a82d5059e) (w 0xcdc257c4e90cf9 0xb5460a82c5041a 0x2c7219bc015059e 0x2694120854f17c6))) (q (q (w 0x5416a82cf066e 0x15ac2d88a60866f 0xcdc18f8247002a 0x153c2b345b58166) (w 0x1c7439a45b58b6a 0x11144ae46618d8e 0x2c6439b86f38d7e 0x1c0c58c873e8e07)) (q (w 0x1ec50382590cc2 0x4fc09283db05f2 0xb5c16282b50922 0x174c2cf85b516d2) (w 0x16c42b883bb0ad6 0x91c00a831f0b96 0x20c2330c0b3066e 0x18f431c80fd0f2a)))) (q (q (q (w 0xd1400986c511da 0x82c42781d90012 0xb140a1809707ae 0x15c42d9816f05ae) (w 0x16c42b5854d0ba6 0x2cc00a831f0b96 0x19842448337048e 0x128c13087528cc3)) (q (w 0x862362c8a10af2 0x1d5c35a81cb00ea 0x113445886c50f96 0x5f415086230c3e) (w 0x1f0c57a8c5e8d6b 0x1cd235ac6b50ea2 0x1b1639f87370de6 0x1d343a8817f0541))) (q (q (w 0x98c12e833d0bc6 0x24f435a85ff04c2 0x32c363417f826e 0x19b43d346b581a2) (w 0x1ad40bf87cb0eae 0x82c0f680450d8a 0xdf4244812b0156 0x7bc1ed814300f6)) (q (w 0xeec23e820d16d2 0x213c00781ec808b 0x25c1eb84910416 0x15341dd8045027e) (w 0x15ac5a985710ba6 0x16442d885b30b3e 0xb5c16282b50b96 0xc7c123816f002a))))))) (q (q (q (q (q (q (w 0x16d410680b3066e 0xcdc18f85cf0cc2 0x7ac11240158166 0x1b6a022c0030056) (w 0x1140ce40978202 0x1afc0668734808b 0x32c36540b38d6a 0x2d5439d417f82fa)) (q (w 0x854402880883db 0x16d60be8822866f 0x20d41e4466180e2 0x1c419b46c5842a) (w 0x1d040be87c48d8f 0x1c0e03888088de7 0x11d2393c54d09b5 0x125c1fb88fb1872))) (q (q (w 0xe041c487dc8e5b 0xdf41c287dc8703 0x1f742668bac8e6b 0xe041ae8a87115a) (w 0x11d447d88ed11e2 0xf321c0c3f7092e 0x344150473f80f6 0x1d3607f8a548e93)) (q (w 0x2d123a7c1ab0451 0x7fc111475183b6 0x1de616282ac8eaf 0x1dc23c1c4f10e45) (w 0x5523cac7730b42 0xbc14a85ed0fd6 0xa3c14982ad055e 0x1e9e03d88228f37)))) (q (q (q (w 0x1ec09b47ad8456 0x2bc23e5c5e70f87 0x12ec2db47dd87ce 0xa9411147f9897e) (w 0xd3c4c6482d85ee 0x287a450c347068a 0x148c29482f30aa6 0x230e139858885e7)) (q (w 0x240a46bc0a90875 0x20e422f48e182da 0x23ee0c88b7a91db 0x4d20c2c185044d) (w 0x5f4262490380e2 0x269627485b892c7 0x26824dbc1871735 0x20f409c49c18886))) (q (q (w 0x16ea508c2eb0273 0x219a50fc599059e 0x2d4a542c28b0512 0x275c1f74af189da) (w 0x251a57ac53f0b9e 0x275c4274b0f8cae 0x2ade0158ab69637 0x12da5a2c4830e41)) (q (w 0x288c2de4407880e 0x12de16c853d09ee 0x1732467c28b119d 0x2d4c5bf4b598b2a) (w 0x31b25bfc1bb0a9e 0x543cc4b9b93ae 0x2eee3b0879f0f3a 0x18c45e5c5e70e99))))) (q (q (q (q (w 0x2fc62508b9897b7 0x1314264837709cd 0x225c1df835c86ef 0x4e417644e78ada) (w 0x30e622682188273 0x7240bd817704b5 0x101c2bd41c38386 0x129c28a44078aee)) (q (w 0x31862788c6098db 0x9e2637c84f0b99 0x152c2b64c738162 0x139a63dc53118f3) (w 0x12b426f44e7881e 0x201410a4c7d96ba 0x32061ca898898ff 0x320e0fb82030a4d))) (q (q (w 0x15b42b785411435 0x2e4e1ea8b929437 0x72c1734c859436 0x14c5b98ad4990f) (w 0x2b860c88ae1055a 0x261e4c2828f130d 0x2dfa644c2910b95 0xa4c6444b7f847a)) (q (w 0x2dd60298b749913 0x2712645c9d716ed 0x7841d14c8d93ca 0x46c1c48a6a991f) (w 0xe241f74a6b90ae 0x324642b811b16b2 0x168427e83890b75 0x9ac4ef4c939456)))) (q (q (q (w 0xbac4c0845e992b 0x17862f0852e9303 0x325e27583d70add 0xab264cc5a116d9) (w 0x202264dc28b0522 0x60c5d84c9d80f6 0x85c0ba8bb0993f 0x5d406182b09943)) (q (w 0x181464e4ca3826e 0x167c28989fc994b 0x205e40b856a93fb 0x25aa000c0010bdd) (w 0x17be16284e90482 0x1262653c02501f5 0x63c5ba4ca98836 0x7744fc4cab8012))) (q (q (w 0x1c0068b4a93f3 0x2d2e60b81730022 0x2a0a656c1fb025d 0x201410c4caf80f6) (w 0x32c60e088d0900b 0x208a659c1fd05f5 0x89c2b34cb580e2 0x32e62008478996f)) (q (w 0x159c0ef80730d61 0x77c5d946b180f6 0x3444ac896c9977 0x32b665682fa92b3) (w 0x18ca29dc53b0a4d 0x13dc40b463386c6 0x32fe51185ba997b 0x33061ae84fb0b79)))))) (q (q (q (q (q (w 0x330e10381ff1709 0x331617d83310449 0xd7c5f2887309c1 0xa8c1e58b0b02ea) (w 0x17fc30085e31066 0x3445e780731506 0x9640a087430d72 0x93465e4cc78fb6)) (q (w 0x208c1158816997b 0x138426c8175068e 0xf2c3e3887306be 0x18044198bcf15ba) (w 0x216c57980711506 0x332606887d50d72 0x31a4112834718b5 0x2ecc27b81df102e))) (q (q (w 0x159c43c88671806 0x5043a187d51992 0x331c16b885b15e6 0xf4c3594c038fb6) (w 0x3f4662856698b7 0x25b4035807b0d62 0x13dc60b46b19506 0x7dc48d4cc5980a)) (q (w 0x17b40064cc794ca 0x1f546628c569993 0xb0c449827304ce 0x6c46648776998b) (w 0x3cc06b8a29133a 0x331415782ad10b6 0x300c1618893112a 0x159a601c7db0ee6)))) (q (q (q (w 0x49417c4cc580f6 0xe2422a412d825a 0x332e2dd85b9081e 0x8d60e982350449) (w 0x1134666c07b0431 0x33461518ccf8c46 0x1afa669c07b1631 0x76c55c46bf9632)) (q (w 0x335606687c29633 0x8ee11d8183044d 0x319e0b9800d18cd 0x335e2d082d10b75) (w 0x7a4097853700cd 0x9f40fe800b0172 0x2da2033cb590b9e 0x305205ccb5915d6))) (q (q (w 0x3408c4aeb924e 0x30407d4cd98022 0x336e421841e8183 0x3266ec0710d65) (w 0x173a66fc85f062a 0x13d41f7835d0a7a 0x33862dd85bd0b3e 0x1ada671c1ab1429)) (q (w 0x93c0734ce580e2 0x14c43e64ce78492 0xaf45a54ce98fa6 0xc546094b4b858e) (w 0xc443cd85ca9827 0x2d2e5a582ae8f37 0xbe2392c72505ed 0x444517806780ce))))) (q (q (q (q (w 0x51c3948489062e 0x294c23382fa99d7 0x28c2676c31503fa 0x2af2518c16d03fa) (w 0x33be13e800b03d2 0xbe2604cc0905ed 0x15aa678c5cf08ce 0x33ce2e984f7049e)) (q (w 0x174c60a8c670a49 0x280e18a8a0299eb 0x32ca67bc3151461 0x14dc5114cb3862a) (w 0xedc511892699f3 0x149c1a384b9182a 0x25fc2ca85d30a2a 0x167c6458a1a99f7))) (q (q (w 0x32cc17d8a6103ee 0x304267ec5d3062a 0x12dc6794cff862a 0x33f42338cfe896f) (w 0x335c229884e99e7 0x12dc6798b2b145e 0x33ce3b3875f0eda 0x174c6018ca919d6)) (q (w 0x16c28d81e89953 0x173c3548cb308f2 0xc5c08885cd05f2 0x1d02354c7290912) (w 0x32a43b84cb3995e 0x16c28d89e29953 0x2d642e788e308f2 0x122418b81110b9a)))) (q (q (q (w 0xe84293451b8e52 0x55415643a18ba6 0x33ae003800d13c7 0x126428d8cf3028d) (w 0x22542e98c030836 0x1ab228dcca90596 0x225c0604ca980ea 0x2102060cc6b06a6)) (q (w 0x34061ac835b0922 0x30228dc51b0ee1 0x15fc29540c18ba6 0x106620c88869a07) (w 0x275c2b683bb07b5 0x1ba408087a4910f 0x175e2eb86889a0b 0x2bc344c3730879))) (q (q (w 0x35608c800501aa 0xbea683c60514dd 0x852033c31700ce 0x76c5954d099032) (w 0x14c45218b69146a 0x342e1c683950ed6 0xfbc16c803f01f5 0x33f40338b2b024e)) (q (w 0x4d409b80fd0186 0x342c1e486490c0a 0x335c0a38763062e 0x113c24b83d300ea) (w 0x1d84356875f0eda 0x159c28d87710ece 0x94c2de403f8ee6 0x49e1248b8480cf)))))))) (q (q (q (q (q (q (q (w 0x1ec09a8483161d 0x1ba468287a50f92 0x15b41ea849084a7 0x298429f82490b3e) (w 0x1dea587c5d319fe 0x336417f4d058906 0xc545874d0b98ce 0x113c25b8cd71656)) (q (w 0x1d9c3b0875f0eda 0x173a587c13b19e6 0x1dc2679c5d31636 0x146c3b9803f161e) (w 0x2ec653819a807f 0xac40d8844f1472 0x2ee165882501b6 0x20442688ce109f9))) (q (q (w 0xc5c201843d0682 0x9cc15881b10176 0x113c06d8825028e 0x1dcc3b08497181e) (w 0xb2c44988950a36 0x146c3b040bb807e 0x1344201843c8a37 0x3ec01c819b1472)) (q (w 0x16ec15881b10832 0x113c06d882504e6 0x4ec28d8497181e 0xfc16588950176) (w 0x2e7458540398ee2 0x72412d403f82fa 0x864116822f0177 0x13840ba87a70546)))) (q (q (q (w 0x1da41af836509d2 0x11344198add0796 0x2a0c2ff86010bc6 0x1bd43b285d301a2) (w 0x1db403a83d30eba 0x1d842b386ad0ee2 0x72601c87450e62 0x2cac59a853f024d)) (q (w 0x110c24e8cd70796 0x1d9c3af876d096e 0x7c40d280ba824f 0x1e9c3a482a30432) (w 0x2cd427484e102ea 0x49c4af835f06ca 0x1dcc3b8876d00f6 0x18042f1844d1066))) (q (q (w 0x3fc068896d0bfe 0x1d140e4813b0dba 0x1d9437a875d0e62 0xe43b085670ba6) (w 0x29c419280e68177 0x13d427b84e912d6 0x174c2de85bb19ae 0x3042093c2cb1126)) (q (w 0x62c5d841a5864a 0x7c60d5856a8393 0x266c0798a750b79 0x96e16582af055a) (w 0x2cac5f7826b0955 0x14c463d89970492 0x30bc5d843658ba6 0x25fc5f78cf50833))))) (q (q (q (q (w 0x174c2988a3d139a 0x17345d38478893b 0xb9c176830101fa 0x1b14309838d1076) (w 0x146e0e582591016 0x31ac408c53d1561 0x8ac09384531446 0x122424e876b0a36)) (q (w 0x174c356814707a6 0x1dcc3a2875f0ece 0x1dc43b6825b0596 0xe42b3807b0176) (w 0x26467941278932 0xc043b5853106ca 0x20ec17682e90396 0x1b7407f81350bfa))) (q (q (w 0x1264093813b096e 0x1d7c3b3856700f6 0x9643b980390e8a 0x2ec3b8876d04b6) (w 0x31ec4eb8ad28133 0x2ee2e985310a4e 0x2bd2093c259181d 0x290c59583251906)) (q (w 0x1dc42278cd70eda 0xe341ca876b0ee6 0x1ab40a383d30792 0x1d8c3af87670ba6) (w 0x322c63d4365892e 0x335c59582491136 0x1dc425b8531089e 0x1dac1c6876d0ee6)))) (q (q (q (w 0x1b7424189471312 0x21bc41983650276 0x1d8c40485fd0c02 0x1d9c3af874500f6) (w 0xe42b38099092e 0x13a42de40398ba6 0x4ee0e082188133 0x319a1b2c5e71585)) (q (w 0x39a24ec2f71826 0x127642c849d1462 0x12de1a3834109b1 0x302228dc4ad0e4d) (w 0x114405c4a3184de 0xc545b040b990ae 0x28f660b896a9473 0x29c600180050231))) (q (q (w 0x2ac60068c1718c9 0x2d82587c0e71a15 0xa3c0734b618626 0x275c569856c973b) (w 0x304627b85bc974f 0x2c0e192848d1605 0x16f442b81b11761 0x31ae0738cea985f)) (q (w 0x1f324f1c15913c5 0xc1b94c8b917a 0x2d2a653c3a3087a 0x9ac6074b4b84e6) (w 0xcec49142bd857a 0x11343924ce18672 0x2a0c49e860104b2 0xb1c4f0472581a2)))))) (q (q (q (q (q (w 0x217c4cd815693c3 0x174c53d4ceb85ee 0x22a645482a294f7 0x2a7e1738a9f0431) (w 0x76c29c83a30a4d 0x342e24b85d31606 0x174c0dd81ad09b5 0x343e5108a4c9a1b)) (q (w 0x2ca2559c5d31565 0x292c5a54d1195f2 0x304616c8c109697 0x131a689c5990b75) (w 0x4434644c782fa 0x2fe2346c00d000e 0x443354d158396 0x32fa68bc00d000e))) (q (q (w 0x32fe44985c30a6e 0x174c29281f917dd 0x161c058881c9a33 0x31cc2c34d1b8b0a) (w 0xd0c57f4c738b0a 0x173a57fc347001e 0x343a68ec523076e 0x3472687c4e90ba6)) (q (w 0xbda68ec5d31a32 0x347407249db93b6 0x174c3a84d1d8ba6 0x348627d835c9a3f) (w 0x39a660ca731981 0x9641514d23862a 0x349e2cc85b89a4b 0x2caa692cd2505ed)))) (q (q (q (w 0x5d459d4d299a3e 0x343c2278a4c9a57 0x1d8424b8762949b 0x11942e74d0f872a) (w 0x174c2918d191a5b 0x260e0e589829a5f 0x26224a3c483128d 0x3472341c1cb0d06)) (q (w 0x7dc6334d1d9a5e 0x2f1a699c1b71a63 0x17a44c14d3582fa 0x128c1ca850f0d0e) (w 0x34e613081cb1a6f 0x3446684d3b8e7a 0x34f624b8bbb19a3 0x72c1308d3b0f4a))) (q (q (w 0x34ee39e817d0eaa 0x94c01f84970f31 0x8ac0a0807b18b6 0x1f2469d8b81027a) (w 0x5439e87d10f82 0x1d041308d369a77 0x34dc69e87a89a6f 0x1d043ac88bd04c2)) (q (w 0x34f624b87a89a6f 0x344437879d128e 0x1ec10b88230c26 0x2e0409e822b0dd6) (w 0x1bcc3e687d71a6e 0xe469d87410f8a 0x12745944d378ace 0x3dc3ac449d861e))))) (q (q (q (q (w 0x1e2c3db87cd0fae 0x34fe18f85a69a77 0x12743a08d3b0f89 0xad416b82d3059a) (w 0x12762b380391a6e 0x28ec0b6828f1811 0x28a42dc84510e2e 0x1d0c69c875a88a3)) (q (w 0x125c668879e9a6f 0x72c1308d370f56 0x33463a1817d0eb6 0x1eac24b8caf0f3d) (w 0x19cc302864b128e 0x1bb427284c50cea 0x128c668813d08a2 0x1f1c3ec87cf02fa))) (q (q (w 0x12743ed82d70e86 0x4d2228c5670072 0x1a7c36b449d81fe 0x7046888cf7042a) (w 0x32be18789ef05f2 0x1f32563cac70431 0x33463e787c9002a 0xbb267bc01504a5)) (q (w 0x251c130865f0bd2 0x1d6437588bd0212 0x159c09e8cf70e82 0x33de22c803919a2) (w 0x1f6c43982d71049 0x130422c849919ee 0x4e267bc03908a2 0x2eec068813d116e)))) (q (q (q (w 0x125c03d81cb04c2 0x5439e87a50eaa 0x238c4638a108273 0x45c375847901fe) (w 0x144e783a5027a 0x27b4599884f0006 0x2eec06888a902ea 0x22f403d8261092e)) (q (w 0x1ea43c687d30f72 0x174c09c87410eb2 0x114467b8cd10ace 0x1f5208bc039095a) (w 0x4e63c887db149a 0x45c3e880150fad 0x114425680390272 0x220c6958822822f))) (q (q (w 0x8ac24b879901a2 0x2e0439e825318b6 0x1ec2e982d7002a 0x159434f8b80918f) (w 0xd7c4d88cff09b2 0x20cc65783cb08ce 0x1e746598601089a 0xf4c68287a9092e)) (q (w 0x231c3e986eb0d6e 0x4e4668814100f6 0x45c09e85670ba6 0x45e01c84ad08a2) (w 0x114c639816909f9 0x5442b85950236 0x1ec63a413985ae 0x91c58844518e96))))))) (q (q (q (q (q (q (w 0x4f424e86ea918f 0x1ec10c86190bce 0x5f43ac87cd117a 0x12a409c87c50e82) (w 0x4e608b85670072 0x3052508c2471829 0x2c42526c31f0636 0x2b1a599c31f0636)) (q (w 0x263c300835f089a 0x1adc1e980ff026a 0x174c3ac86eb117a 0x2db2563c56700f6) (w 0x31cc657c16d0636 0x334456380150b2a 0xe4411785e0958f 0x143c10a8303060a))) (q (q (w 0x237c22682eb1732 0x4d42fe86011076 0x1bac45e86b701fe 0x1ec3ac87b70e1a) (w 0x121c5ac422f8ace 0x13c45118253149a 0xb5c00a811b10ae 0xd1c25084b9045e)) (q (w 0x334409e8141158e 0x45c2b380390272 0x91c0738c088273 0x91c5188253849a) (w 0x14fc4438cfe8723 0x174c1c88b810f7a 0x2db2443c30f10b2 0x16545b480b919da)))) (q (q (q (w 0x221e0a088868173 0x1f4c16b813d0171 0xe409c830f110e 0xa542c340b9822e) (w 0x13a44d441398516 0x2eec2268be50432 0x4d41af84970c02 0x341407f898f0f56)) (q (w 0x1bb435c8bcf00f6 0x1f3c0e5813d0282 0xe42e987db0eb6 0x22f605c88878ace) (w 0x26a63aa81cb0f91 0x1f52518c8090eb5 0x24fa45ec0b9117a 0xd541ac84bb07b6))) (q (q (w 0x5c41848390958f 0xe4618482cd066a 0x32ce58784970df9 0x2f8c16b8bb314ca) (w 0x4f4676c7db0ba6 0x94a67bc5d31806 0xe4467b8331158e 0x45c01c85d30282)) (q (w 0x2e43ea88bd0172 0x5cc0088c6a8173 0x36c4f58c0e822f 0x1f5c251822e8723) (w 0x1f3425689610f8a 0x45c09e8141002a 0x2f8c19a831f0636 0x2e401c82c30ba6))))) (q (q (q (q (w 0x13b407781be845f 0x302077c18b13c2 0xac413a81b1035e 0x263a060c0db181e) (w 0x1e741b180ff07a6 0x1f143ac86eb0d6e 0x50400a822f0182 0xc6c08b80ef027a)) (q (w 0x174c5f18335063e 0x30605c80390586 0x202c077c0ff1031 0x30411587590dd6) (w 0x1ec09e80150f9a 0x24ba060c0390ace 0xc043aa89a9116e 0xe409e80c100f6))) (q (q (w 0x5b412b422f8ace 0x206440548bd82d2 0xcd41158755116e 0x1ec06087c9045e) (w 0x2e41618567027a 0x174c56340c18072 0x20660608886845f 0x17f441d81cb153d)) (q (w 0x22e2443c601089a 0x20643ea48b98396 0x99c60440c18182 0x2e0442c824704a6) (w 0xc246764253861e 0x4f42e983351806 0x302c08b48198586 0x2064123824d182e)))) (q (q (q (w 0xb0c0a08253045e 0x8be06080390172 0x2b5408a8a3918a9 0xc3c675885901ae) (w 0x2a5a129c2c3112a 0x2254675825304e6 0x94e1618b81061e 0x1264129800f0cd5)) (q (w 0xb0c44a80db01ae 0x331c2f38a6e84a7 0x6ac10b8c170c32 0x94c15782b102ea) (w 0x8ac0a088bd00f6 0x159c1878b8110b2 0x30401c80b90586 0x2e611787d5045e))) (q (q (w 0x113418086d71015 0x3462060c601110e 0x15f423c422f897a 0x79446589cf00ae) (w 0x14840fc884f07b6 0x2ec63d833513ae 0x12e400a8aff0ba6 0x24ca129c5311a3a)) (q (w 0x7944748003032e 0x213c2ce85270956 0x173c2e58c1508ca 0x94c198824d048e) (w 0x347425c8aff0ba6 0x5f461c45218a62 0x1cdc22887a30c02 0x1bcc40287028daf)))))) (q (q (q (q (q (w 0x13b436b87590d6e 0x2d4c19a81c1149a 0x1b5e00a807b0176 0x11443ac87030d6d) (w 0x70410a86190bce 0x169424883b70a4e 0x91c2e785cb182a 0x1b5c1158331049a)) (q (w 0x542988d1d0a42 0x14862b3807b0ba6 0x174c29a8ba71135 0x2f943018bba8daf) (w 0x205c19584e9052a 0x1e8e2e983350dae 0xde401b828102bd 0x1c4c0fa80190342))) (q (q (w 0x2340478215042e 0x1e8c115824d048e 0x263c30085f3089a 0x2f3c37680ff026a) (w 0x1d6c38887bb0d72 0x2bfc29087db15e6 0x1ec09e80b901d6 0x57e01c85670282)) (q (w 0x215c67d834519f1 0x1f440e08259104e 0x20ec46e82eb05d2 0x1cf445b81350bfa) (w 0xc6c3e987550f66 0x2e419a8301063e 0xe42b3807b027a 0xc0c2ed452182be)))) (q (q (q (w 0xdc0e185eb05d2 0x7d400c81a106f2 0x2340478217042a 0x180441d85f3089a) (w 0x22dc4c781350bfa 0x1ec43c286e90d66 0x8ac3aa873d0e0e 0x1ec09e80eb0a42)) (q (w 0x5040af8c5b0ace 0x660af87d50072 0x2ec63d89d716f1 0x50419984b9182a) (w 0xb4c2e985311a3a 0xb5c3ed8aff059a 0xde01c80b90032 0x30545f784bd1a2d))) (q (q (w 0xdc3e9408f8ba6 0x6601c801905ae 0xde2e583b71189 0x2e0434f81db0175) (w 0x113c3ba415f8282 0x1f6c2e98cbd1822 0x4f419a83091966 0x174c5f18a651806)) (q (w 0xb5c3ed41a182be 0xbe20afc15f0342 0x17b427484f501aa 0x20942278309051e) (w 0x4f424c8b0f0c06 0x300c3cf40d59126 0x5406a84970343 0x57c12682470ba6))))) (q (q (q (q (w 0x19a45b1849e81ab 0x10407d844315a2 0x124408c83510fd6 0x70417c8cf114e2) (w 0x17b42d28297051e 0x216467a847d129a 0xc3c29885cf0b96 0x934123807b0456)) (q (w 0x35409e814102be 0xe405c85670032 0x174c5ef8b0e8387 0x70c3ed41f5982a) (w 0xe405c801901aa 0x2acc5ef8c6681ab 0x1bf20e1cc150ba6 0x70c14bc4970e4a))) (q (q (w 0xa5c0fa430393f6 0xb341968ac10606 0x91c03d80d5056a 0x2e40af822b049a) (w 0x35600c80390ace 0x57e184830b0e25 0x11c46134297861e 0x95c50281db1906)) (q (w 0x4f414b83350282 0x6401c80b90ba6 0xb5c3e9429781aa 0xa5e06a8039052e) (w 0xe406a830f0fa9 0x20943e943038032 0x340c2e643798932 0x28cc17b846708e2)))) (q (q (q (w 0x1e62290c5d313de 0x18642f3873d0d62 0x174c29081c1042a 0x8ac2b3807b0a06) (w 0x5a43ea8497066a 0xc0c19a81b706f2 0x35414b82d30282 0x6601c80b90032)) (q (w 0x3562988a4d1a39 0x174c5f186d7022d 0x305411780e6852f 0x8be145829703fe) (w 0x8bc06a825b0fb5 0x2e400c82c30282 0x12f408b40d58072 0xc7c18d8a4d1a5e))) (q (q (w 0x266c0698154845f 0x2b5212dc2af055a 0x1f5214bc2b118e2 0xb0c24c822f01aa) (w 0x8be01c80b90032 0xa2c047831f0fa9 0xb0c06a822f181e 0x23e01c80b90032)) (q (w 0x14c46808b9d0b95 0x179c518845081ab 0x1ec10b807b0c32 0x35612380d4845f) (w 0x80c64180370b9d 0x5d411780d504ae 0x126406d8c0f0562 0x4f405c85670ba6)))))))))) (q (q (q (w 0x23c19a822b0282 0xde01c80190586 0x30c0ba85e50421 0x149c15782ad0382) (w 0x172c60a8465051e 0x174c2988d1d0b9e 0xcd4123822b0ace 0x30c0ba882281ab)) (q (w 0xcd411582af055a 0xb0c047856700f6 0x2792108c0390032 0x26944ce8a230956) (w 0x39c147826b0586 0x8443ed82c31126 0xcd457f824701aa 0x64161808f00f6))) (q (q (w 0xdc2b380390172 0x1ec62d83c881ab 0x85c30c86470282 0xd0c12d829702ea) (w 0x80c64183a1071a 0xdc06a825703ee 0xcd40a0822b00f6 0x174c2b3808f027a)) (q (w 0xe400c82c30172 0x1494177896a806f 0x12ec25e89e712f2 0x30540b981f506aa) (w 0x174c184830b022e 0x76c6138c82811f 0x1264607826703ea 0xd58ba6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9924645567924050935814),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,139104932995265),(12,122607761735833),(22,1071983720074961031),(27,1004404983163322521),(28,122608432824473),(30,7822338328240803946633),(31,31133049948863736691679246),(34,39549279527957141547062042993867686055),(41,1071953480082833547),(51,616564265231515253681335664784),(55,1504258905759424519),(66,11678122127),(67,117659959230615),(71,39050595831425501898098496488139456668),(75,837755298705260571),(76,1121528813870317752),(83,842274297670353043),(85,73148203422957272563351750),(89,117659959230487),(90,85837127803408787347546131),(92,128657827152025),(93,76473450479737343095160976),(96,710635920009830720334532567054),(106,319902481558095475760436073070619180368025),(108,68916963040788673358667911),(114,8781713157805590659276),(115,1026919683100868776),(119,166579971268622),(123,2332742054721878671294220227502127),(129,9335174031210079281335),(139,8412544060560386654376),(141,1139547611231748280),(142,122060556427459),(147,968375087236587571),(150,121508585685149),(156,133605830926517),(157,1360181098864492558),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(175,1135013221654552744),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(191,8486186851289478258711),(194,8781442908838773768327),(203,819750800968704134),(204,1035927981531660455),(205,1035923583082487942),(206,1035927981128999046),(208,1135037962343899289),(209,108816532097999145540321350),(210,1139543211641249949),(211,1139543212648317098),(225,71032620132100024831377546),(228,73148535320217816925634729),(232,10994736874783114616842),(240,1062978716488294539),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,100953939833753197487767566),(248,8892402629997260775591),(282,8781492448434943303822),(285,8781474434036165386382),(297,344405803084281189927080064022946212331664),(303,136355885326525),(308,828762948898177171),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,599232499111751435999570624679),(350,1094492919233421465),(366,1116998273120780440),(368,1116994424628682904),(377,5132034008455146133830219586699419),(411,3357573160184586780686),(420,282280555275775397087943393298),(434,235851351302158),(439,126458200129735),(440,117661167575174),(441,126457260597382),(443,13283268078368901627942),(448,8966167083895043580058),(456,534855084556336815274632355976),(465,119860459298954),(466,128656552321162),(467,128657491845258),(469,1630361895557636173),(473,8523395679932775022793),(476,1071985919098724522),(480,1067447680156934282),(483,1504261105521393734),(494,16107839632),(495,117112015749264),(497,2028466291749516060052333485178886),(500,1085498363892015185),(503,9335079443521531822237),(508,767589927746594993310368456754),(510,1089990970954121427),(511,981902380739747986),(512,1089988771796639890),(513,1089990970819895442),(515,13726043985930529177650),(524,73148387746265227249221801),(527,12618090910408166268950),(548,8412692696941886718105),(550,3481903),(557,7342218522535402225678),(567,9187577560622870315190),(585,138553297944732),(586,9335110969269954388122),(590,157234122432526),(594,194621209395299),(596,15705358563),(597,16242229475),(598,16242262243),(599,75264524642109965081100456),(600,29922832695026112912244742),(603,130857454854339),(611,13208337187767973240879),(618,9003105614086855344295),(622,8781695141208057757735),(627,596759038434531075377449156784),(638,1080992019110232232),(639,74962293209714411527602344),(640,1117024664621220008),(650,9335174031210683580598),(653,8929309627844050870438),(663,200118431744044),(669,8781708637711677890730),(674,1080994218401956012),(675,1135037413930541228),(676,1135039063399170220),(691,1425454),(713,9334975834338937225364),(721,1121515068766748853),(723,76473708765689468830515373),(724,1117027414004367540),(725,9298262511619103187123),(726,1135043461982617780),(730,3800277003555106373646),(747,13466420430076284846086),(748,34758831188952051322503190),(749,14499591230488700059682),(750,13761568335255637671942),(751,13318846477486608433158),(752,32946918275615548856664098),(753,3449143),(755,3514655),(756,3547451),(759,616566985941803192001534238888),(760,3350797),(761,3481873),(762,3514641),(763,3449113),(765,3383583),(769,1121530462063755417),(770,3547423),(771,2028404384168011861222355525255174),(772,14647165183078376472610),(773,3187043),(774,14942313105852063088706),(775,8228094636420488282251),(776,3350827),(779,69823878667341090608521391),(781,3547439),(784,16624574910307145563291670),(787,3547447),(788,3383611),(789,2744635),(793,13208332681419566800943),(794,3350845),(795,1139544861982597307),(796,67103352950441142543122578),(797,2028448957264014187361744988487686),(798,1035908187906162790),(799,15052993570294320398402),(801,1508763056686776390),(802,43985431379982),(803,3514703),(805,3514715),(806,3449175),(808,3514711),(810,3383643),(811,2842911),(812,3039579),(814,4908892835657731691631724427624587),(816,3800277003555106373649),(818,3514721),(819,614091105974102072920221810888),(821,131951194357894),(822,481935743770910742),(823,106114683740217),(824,3481959),(829,1878064824006230098),(830,72846340961487379959759016),(831,2973999),(833,32342381650910975959195695),(836,69521204589670402100478086),(837,139104060383445),(838,8412526040113757782044),(839,287236849347309189185243791398),(840,287236849716500806075570077743),(844,1139544858761240749),(845,136349240868998),(846,1053941280395296874),(847,9334921798841869369497),(848,16040878255),(849,414381198463688726),(850,3449203),(852,9335169514413695025309),(855,8929296118144344219787),(858,117657945169943),(862,684627416971264024),(863,55011732994507992415272974),(866,2951812344557387202574),(867,3357573160184586780689),(874,837771247530205330),(879,8929066404873044705419),(883,579421830598381365356782805006),(887,783706608773414958),(888,819735405792378934),(889,1117019163639275559),(891,105562915291270),(892,1558304301049856059),(893,9003105606939157643476),(894,963869287847886934),(895,981864992377716826),(896,8892402621749313249456),(897,1288079525166833681),(898,1053937981860438171),(900,1035943925054292115),(901,981878737481195666),(903,65893393987040003142942866),(905,138550546104488),(906,1089988771796639923),(907,1135041812513890484),(909,76171514204269013099806900),(910,252231819058159630),(911,1139544312226742453),(912,12765561280206010277917),(913,1121523865061171369),(915,1085495069049110694),(916,1139531114798727325),(918,8966144560948835467414),(921,2810191),(922,1094495120404390089),(924,1094478076094660755),(927,183623408468015),(931,1053958323832209555),(932,1396163716999208998),(934,1288061932712206361),(935,8781447412438468468878),(936,9335124487216131694765),(939,8781501455634198249638),(955,138548264124550),(956,1121502422369714342),(957,481935743770664974),(958,26599578134316626766872598),(959,1540287703315832914),(961,1121523315305357481),(964,19193315345),(969,14315123807345938333762),(970,16443244725),(971,119857236893723),(973,9335115457474271305909),(979,26391433494550),(982,97309933486102),(983,824254950418882710),(990,869297544836251801),(993,19193520150),(997,28790087702),(1006,111829918476942290041921591),(1007,196819561537571),(1008,1026942225639678146),(1009,1044962120432017583),(1010,2941231),(1011,157236270161942),(1012,783720353071489158),(1013,846779546229465235),(1014,1117012018828288152),(1015,409875400215470105),(1016,69519986937908557633470598),(1017,130857723322563),(1018,614090803816416130059610947782),(1019,8966117539901095993546),(1020,16711983320),(1021,29058351118),(1022,1058448728514674830),(1023,11142297321521979711530),(1024,828762948495417479),(1025,1094478076094898346),(1027,101167352135703),(1028,157236270161934),(1029,11142315338119512449038),(1030,8965991420966902775942),(1031,999917328803635350),(1032,76473745654669620723523789),(1033,72846562326922064265871494),(1034,8892402629997260824749),(1035,41875732783975197844542025782923755692),(1037,157233853964302),(1038,837771247731761298),(1039,139104596893867),(1040,1139543212648366288),(1041,216198623187353614),(1042,1121523864993988761),(1043,1139547611231568050),(1044,16175161566),(1045,9335137999664885547210),(1046,589316285113278448538756702378),(1047,1121530463808848073),(1048,963850593868234838),(1049,3481935),(1050,2744623),(1051,2974031),(1052,1562782060006162458),(1053,3416379),(1054,2580767),(1055,1292563883072208918),(1056,16980418780),(1057,2810143),(1058,396364600662245398),(1059,2547999),(1060,1292563332980850710),(1061,1400667868462891030),(1062,8781442908839042203787),(1063,9335079443522806939842),(1064,1121530459983323305),(1065,5132063720829920483788770644697288),(1066,130857387450534),(1067,1139547611231617208),(1068,16980418748),(1069,869297544769192109),(1070,1139516821147631770),(1071,103366643826827),(1072,67102135172563114608607318),(1073,122060220686486),(1074,1062978718233223343),(1075,1085473625686343855),(1076,18136064262251954405949466),(1077,18136064257745605194104854),(1078,1139547611231699122),(1079,3416411),(1080,138555177115879),(1081,138555177115750),(1082,15503966383),(1083,138551418560687),(1084,138551418560558),(1085,1139547611231748312),(1086,2744607),(1087,157785287868430),(1088,1085494517078286505),(1089,43985162911758),(1090,396364600662237198),(1092,16309330130),(1093,2170465435547780508135207559380998),(1094,614091106047893552814687125672),(1095,8781519474430888452238),(1096,869297544702107818),(1097,16711983288),(1098,842274297670213779),(1099,1085498366644265136),(1100,247615514018863101733507317766),(1101,1071985917487980717),(1102,1418697662014439474),(1103,986391133134454928),(1104,138555110088899),(1105,103366643761203),(1106,1135037413930401964),(1107,102816753819802),(1108,16624574905800796888285198),(1109,8633918497494601515146),(1110,133605831188693),(1111,133605831123122),(1112,3416435),(1113,35063091988392191936053318),(1114,71939720181062681064751242),(1115,131953878859803),(1116,32340979549720044529565710),(1117,76171218835662161023672476),(1118,1080963428250927248),(1119,1071985919098314891),(1120,1071985919098216587),(1121,1099011913835569335),(1123,9150670534185087017128),(1124,139102985822269),(1125,1139544862318485724),(1126,626466576841461225469628711106),(1127,139102986346675),(1128,211692274780913678),(1129,8191345281055680061587),(1130,3481963),(1131,8191327264458147258515),(1132,139104060407989),(1133,1071960626908471438),(1134,11585073225236054728730),(1135,3416427),(1136,1116998273120706712),(1137,1103514963975757970),(1138,1085473625686335657),(1139,35063092006408789468790858),(1140,1085497268072218825),(1141,138553096110173),(1142,27808651491857247890653210),(1143,1139544860908855483),(1144,1094495120404332698),(1145,3449191),(1146,999917328870465671),(1147,8412710712439907877058),(1148,108207347222537575084900390),(1149,8744797145060078903469),(1150,614091106047893552814687387848),(1151,8412692695292619317442),(1152,100615380688935),(1153,157233317101585),(1154,1026942225236975816),(1155,9298280542513911234761),(1156,864794494494785594),(1157,1053947873639325795),(1158,7084382990303103352984),(1159,75264635363109006095352008),(1160,1058442130840731787),(1161,8486326530506415587462),(1162,1094477526070509718),(1163,136905573728361),(1164,8966176068551893532811),(1165,869297544030929050),(1166,1085494518957662409),(1167,133605831155925),(1168,119311374540934),(1169,40686628061198),(1170,1121530462063894697),(1171,136905573990569),(1172,851278746333962378),(1173,157236001456153),(1174,1094498968359362743),(1176,16175128798),(1177,1071983718934585510),(1178,1292566082363932698),(1179,3210003717241516040217),(1180,8634076146574324023500),(1181,20871036942),(1182,252231819058135054),(1183,76171219038350535755956428),(1184,8892402629997260972201),(1185,109413823348873),(1186,9187564047074940551344),(1187,190222692999197),(1188,623997044324487282064988283088),(1189,596759038582087010818897346733),(1190,134702725243050),(1191,157234122432534),(1192,47833453641753),(1193,35063091961364546388115530),(1194,9335124487216131956941),(1195,1099011914909311159),(1196,391843957598208026),(1197,23018520590),(1198,4243161012903637884942),(1199,396364600662482970),(1200,8892402627248079167657),(1201,13208337187768711438383),(1202,391857152744415249),(1203,1292596872448065586),(1204,69521425955105635693035714),(1205,8486331036855090659496),(1206,157236001693722),(1207,869295345343209638),(1208,9187550532427432263849),(1209,1121529913046130869),(1210,15772475614),(1211,1396163716999209010),(1212,71939646596776410226426050),(1213,1121530463808970968),(1214,1121502422369616022),(1215,1139547611231781084),(1216,57495480083643952121185144608332931098),(1217,11585037213481465954351),(1218,9187577558973266985127),(1219,5111783787408652626005323712716967),(1220,1558296054712582203),(1221,614085362801592058547415859383),(1222,9298276039463033012434),(1223,43985162944529),(1224,73450951463264434129682626),(1225,1049444828667314345),(1226,1504258906229702730),(1227,1121528814205984976),(1228,19193348113),(1229,101167352135815),(1230,1121530462130938039),(1231,5132066196407620016681475903127746),(1232,9187573055923462799573),(1233,119861331779735),(1234,1121530463808970936),(1235,134156726722611),(1236,1080992565912002603),(1237,41210997066852412905024768521708699798),(1238,43985431379985),(1239,1121523865061171383),(1240,1139540462862344379),(1241,828762948696940713),(1242,8966117537150907105427),(1243,9187550532427431927977),(1244,968374537145409671),(1245,9335052420825128337562),(1246,71938244396500788295458962),(1247,101167351095319),(1248,9187573055923462774873),(1249,34760602292582301121052759),(1250,626472924218563573681246240962),(1251,999920078252826699),(1252,999917878961135639),(1253,8892402629447505019053),(1254,1139543212648267957),(1255,9335169527061703000269),(1256,1139540462862213293),(1257,9187550532427432255689),(1258,1085498367919333575),(1259,1085498367919333552),(1260,8892402627796627103889),(1261,76473524271219437389439146),(1262,1139544311555875029),(1263,1139544311555596466),(1264,1040432130579177622),(1265,7158165463545855164550),(1266,1085496717980950733),(1267,15973703895),(1268,626467483757195877473953833154),(1270,1071983720075436198),(1271,1139516821147566234),(1272,8929066404872709161106),(1273,1139543212648243401),(1274,1396214294534086678),(1275,1139544311555645621),(1276,846779546028187787),(1277,1058449279075721355),(1278,344407132515148118647215148768832901570774),(1279,70729097265498520244568235),(1280,9298240007917838819515),(1281,1139539910891774106),(1282,1058452027854921882),(1283,8929224050653896777929),(1284,9298244509318174679241),(1285,70730351792736861997449354),(1286,599233709365916789913845137612),(1287,1094477526137757862),(1288,8892353066758370107560),(1289,1121502422705299632),(1290,71939646596776408078729384),(1291,1139544862318362829),(1292,599232499111764944048062873734),(1293,5050916750347700426100897631043757),(1294,9187505488733838868674),(1295,1121529912375124149),(1296,71939646596776410427867330),(1297,9187505488733100589209),(1298,9335137998014611275949),(1299,76473302905787504613982402),(1300,1121523865061171353),(1301,1139547610493149365),(1302,1139539913106481325),(1303,1139547609687875765),(1304,1288168044376055822),(1305,8929070911221921120426),(1306,1090000867967975594),(1307,842273746773524627),(1309,1135041812513849533),(1310,569521333742904006832356163752),(1311,1121523865061089449),(1312,1121523315305275561),(1313,9335174030111171870889),(1314,8781442908838572466311),(1315,71939646596776410830545111),(1316,12618090917005437370455),(1317,8966176069101918019757),(1318,1139535513248047272),(1319,626472924476854024459007885506),(1320,1085495067303846033),(1321,139104597278893),(1322,157233853972505),(1323,626472924476817990714052501698),(1324,626472924476854018960980017339),(1325,68916963058805820916039834),(1326,1094478076094898330),(1327,1121529911972421813),(1328,1139544862318100653),(1329,626472924476876542457144828104),(1330,869297544769175725),(1331,73450729886136926427529384),(1332,9187573052624927908041),(1333,76473745663680668939780273),(1334,1071984816164249742),(1335,19194404878),(1336,119857237680263),(1337,9335174029561080512725),(1338,9187564044322335940742),(1339,1058449279075868826),(1340,1139544861915447469),(1341,8892389112049942503569),(1342,8892402596458196713614),(1343,995415378108162204),(1344,1139516821147631786),(1345,157236001693710),(1346,1085473625216540847),(1347,1026942225639629000),(1348,8966117537701804040339),(1349,1121529913046393045),(1350,76473450479740094625972418),(1351,1288079527045980215),(1352,851282596369686674),(1353,1085497268072095913),(1354,190767012429838),(1356,12618090910408166268998),(1357,73449401725068866288173190),(1358,11437373169657520111641),(1360,9335174027911947329752),(1361,1139547609419415733),(1362,999920078253801619),(1363,1139544860908757149),(1364,8781695141208057569449),(1365,1094478076094881962),(1366,626472924513747514806054297794),(1367,1080994218401956011),(1368,626466575550026989830371754123),(1369,8670987650769452613770),(1370,139102986313901),(1371,1049465169229701263),(1372,1085496717980573866),(1373,1121529913046163637),(1374,103366643761299),(1375,8892402629995650326701),(1377,157236269916174),(1378,626466576841461225469494444186),(1380,1896072624640639014),(1381,1630433364417462314),(1382,1103514961828012178),(1383,9335169526511208620205),(1385,114912589840528),(1386,873796744135131270),(1387,8966135548799832473746),(1388,8486502191235264069766),(1389,1094498968963571890),(1390,1504258906229432337),(1391,16175055023),(1392,71939609536631984769859759),(1393,71939498851661743459262606),(1394,8892402627794479456427),(1395,8892127876879786115216),(1396,71939609680754869359984774),(1397,9187577551825501847724),(1398,9335151499467107565724),(1399,13651113095330943262802),(1400,9335137998015349260457),(1401,1876152),(1402,5132046388762307026720897019256989),(1403,11437499272096421175334),(1404,1139540460714762419),(1405,1085473625619234989),(1406,1049460773398061206),(1407,1085496715900305582),(1408,1139547611231699154),(1409,139101979648157),(1410,109412029912708484048576559),(1411,9187564047075276095689),(1412,1121515618656845980),(1413,1504258906229702670),(1414,131954013307056),(1415,68916815340722098231640220),(1416,136351522848936),(1417,8855400982331596677134),(1418,1121530463204548777),(1419,564559297937638673671957897362),(1420,1085496717980688557),(1421,5132046388762602327766608530391216),(1422,71939498793112749145948328),(1423,72241435275770306198257839),(1424,71938244450550581296488618),(1425,71938244450550581296488621),(1426,133055739748507),(1427,76473708734137883092770989),(1428,9335169527061367193780),(1429,105565197271208),(1430,1085464278964977830),(1431,76171219038350535755694252),(1432,102816283992218),(1433,1139547058120138920),(1434,126458200064071),(1435,102816753819818),(1436,1071958427885191337),(1437,1071983720075149383),(1438,76473487157030168680571050),(1439,76473708765660331235451051),(1440,76473561178222231981219978),(1441,71937949244090909535092874),(1442,1558295504352665629),(1443,15772401839),(1444,833262149740863630),(1445,601709891897159250223108923542),(1446,9003105614084372316335),(1447,74961998034795331998515350),(1448,837755298839748666),(1449,1139543212648366256),(1450,1504261105521393678),(1451,8634076146023963771018),(1452,1139547611231649980),(1453,8670987648018593210506),(1454,1058473471284658342),(1455,73146948904731627220058258),(1456,842268248611438731),(1458,9335151512113303224497),(1459,16175194339),(1460,1139547611231781052),(1461,846779546162536602),(1462,9335151511563211866284),(1463,626471413208682846405227020459),(1464,8781708649256550097071),(1465,1071953480082710663),(1466,589326863472449989976341733542),(1467,76473265980763713637466300),(1469,1067475718978773158),(1470,589330187723269991831885406374),(1471,9335137971074227364009),(1472,1139516821147680944),(1473,42041805158762564794876510475153440924),(1474,1121528814205984944),(1475,1139547610761617589),(1476,9335174003719671251113),(1477,1139544862318485692),(1478,1121530463204679849),(1479,1139547610761887925),(1480,1558304301117038618),(1481,8892357580805304238225),(1482,8191345281055680061597),(1483,4908912643605202259445476209877192),(1484,13355929156955920621615),(1485,626470506440747354461885137072),(1486,1103507265045233832),(1487,4219238909606520932819894937985166),(1488,9187347846252058771629),(1489,136353804386393),(1490,1089987120784113843),(1492,138554169319499),(1493,1103483076057931942),(1494,70428415494743934782554306),(1495,1139516820946280621),(1496,8929061902373466046630),(1497,76171514199768713148104873),(1498,9187478466036227449016),(1499,1044952773643403353),(1500,589330189235921020824535269543),(1501,1753174),(1502,76473598022154291630325941),(1503,1103488024195801264),(1504,74960522101592658407694488),(1505,9298276039463032750258),(1506,75264524673640662379733168),(1507,13208386729564038815782),(1508,74960522106096258035064984),(1509,1932076679426187289),(1510,1139516820879220912),(1511,16912613457),(1512,71939831077705953421156518),(1513,869298094457921712),(1514,1071953480082636839),(1515,1071953480081793039),(1516,119860794843274),(1517,1418666321905950745),(1518,8781708650907428405452),(1520,130857656164570),(1521,132507124932784),(1522,138553900851271),(1523,101167351849095),(1524,75264635363083714307678375),(1525,75264635363083714307678358),(1526,74962256325246109491724454),(1527,71939794188743396533059756),(1528,13356465085861937504303),(1529,8929296117045168758982),(1530,9187523484988258820246),(1531,76171182144862937689718954),(1532,1630361895557619754),(1533,981870491076845706),(1534,9187577545228230860983),(1535,121506437988496),(1536,846779545692528779),(1537,1135037960531681367),(1538,9187564022332975931565),(1539,8228225254555254980759),(1540,8633923006042299809964),(1541,70729281732942006387622062),(1542,9335137998014611202235),(1543,968375087236792473),(1544,1121528812863299737),(1545,1139541010403442861),(1546,124806650757288),(1547,8412557571359201657000),(1548,564559297457987292910505246854),(1549,8412526040113757872262),(1550,869297544769167533),(1551,7121289990348647784615),(1552,58337570707452373950128295),(1553,869298094524981417),(1554,1121502422705234089),(1555,8043694750228364476572),(1556,8670843516337842946223),(1557,1094498966211616915),(1558,1099011914909573335),(1559,626472923480504640305651679401),(1560,68915893003520062491336849),(1561,1094477526137757831),(1562,68915671629080378624761991),(1563,76473708765672976156090523),(1565,8228229760354577072278),(1566,8154424767462272884882),(1567,70730720759141332610760839),(1568,5132063722038993922395282962063532),(1569,66800641758581733673107611),(1570,1139547609755197624),(1571,136903225057464),(1572,8781474434036232470663),(1573,846779546565165203),(1574,968375087236792467),(1575,1040432681274720431),(1576,69823878640316744065187990),(1577,7121285486749288890539),(1579,623997044361371742119478616244),(1580,5111783787408689352836095596200105),(1581,16107307089),(1582,9298280542513306992820),(1583,11437499272096421175318),(1584,75264635322574957832405161),(1585,1121521114201645228),(1586,1139513522210095258),(1587,1026919682631098536),(1588,8892199934474763706503),(1590,9335174031210683621558),(1591,76473561128674390548431036),(1593,9003105606937009897652),(1594,1288149350664855566),(1595,287236849716500806075570118703),(1596,1085497268340654256),(1597,1139543212648169648),(1598,1089998668676251814),(1599,1292559484488859662),(1600,1558304301117038651),(1601,1071985917487882413),(1602,5050916750347700426093199841665169),(1603,11585037196439035723823),(1604,139104060121269),(1605,1117021362932006955),(1606,42041886283447707976425676387663806658),(1607,71335294308874647374266543),(1608,626472924476817976968210743453),(1609,626472924366146514227314466984),(1610,1139544311555612853),(1611,8892402627246401388689),(1612,76473745650166568704188588),(1613,103916131229862),(1614,157236270161967),(1615,73146875104243433854066857),(1616,6125886919503658430242193880244238),(1617,1288130660778958862),(1618,238050374803503),(1619,4665494015986939928317479913848982),(1620,105562780327951),(1621,71939314343690258917744775),(1622,66497856896844568011686036),(1623,9335151511563211907253),(1624,770141377353924622),(1625,564568062428469947000065065046),(1626,216198623187353617),(1627,1071953479478657070),(1628,599229478014840648822615654546),(1629,5111783787106347190441999697535145),(1630,41875732783975197696814950256160899241),(1631,626472924255488573281154826393),(1632,42041886280970014250817021570335572137),(1633,1121528813870096557),(1634,1425423),(1635,869297544769151130),(1636,9039931519648602062987),(1637,9187577548526832779416),(1638,166029410254886),(1639,170977212579878),(1640,15705055338),(1641,391843957598208047),(1642,157236001628185),(1643,1139547609419391129),(1644,68916815309192502525001883),(1645,10588949062300115591190),(1646,131951059394575),(1647,76472970648195005167239307),(1648,4496506894),(1649,589329584920792334981152489639),(1650,136349105905679),(1651,8892357563211104788625),(1652,139104865853546),(1655,4908922536848503224489126426689708),(1656,76473265958251212253388978),(1657,5132046388157844247535015263961264),(1658,71335294353921087464898728),(1662,5132066196709630088123955753099418),(1663,1139543211641364653),(1664,139103590629532),(1666,58829979230222),(1667,29059407886),(1668,216198623455821838),(1669,626468692498521012173263839370),(1670,1040455773703315625),(1671,1004408277201240139),(1673,1121529912375050421),(1674,13355924648408021164079),(1675,1080989266975490216),(1676,71335294344913888814252206),(1677,9003105606937009922230),(1679,9335110971469245931693),(1680,75264229480686291741327529),(1681,76472970657206052846985384),(1682,93698687838172068329078806),(1683,1121529913448792245),(1684,626468692609237508162258895016),(1686,9335115473419337556156),(1688,1026919682966642856),(1689,1049464069583937707),(1690,108203104088588605979025455),(1694,136354408882266),(1695,76473708765689469166059693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c0ba87a70ddd 0xabc156899b10be 0x1bf442c8c0283eb 0x84613385d3182e) (w 0x84450284711905 0x8ac06a89e703ea 0x225409e808f066a 0xb0c05c85d3006e)) (q (w 0x1f4a01bc0390032 0x209409e832b16a6 0x36c15881ab0362 0x5a416180b90932) (w 0xe400c803702ce 0x3cc61787d2811f 0x1f4a06ac1690562 0x14ac2938347197e))) (q (q (w 0x8640e083c9071a 0x1fec3008649089a 0x1ec2e988b7026a 0xcac06a817518b6) (w 0xb0c129816902ce 0x23c09e832b0282 0xe405c80190ace 0x23e01b816902ce)) (q (w 0x6ac5d8811b0fa5 0xcac047824d036e 0x59c0b482c3027a 0x23e01c8019006e) (w 0xac40798a290fa5 0xcd412681b70356 0xdc161808f01ab 0xe42047c0390032)))) (q (q (q (w 0xd0c2248ad306a6 0x2fdc29583b90ade 0x12ac5c0833505de 0x9cc0d581b1035e) (w 0x36c60782b113c2 0x5040b581670ba6 0x6820d7c2c3027a 0x35418781af0ba6)) (q (w 0x641618037011e 0x2db200cc0390172 0x46201bc16d0b3a 0xcd201cc2f910be) (w 0x332c2e6408f848e 0x174c52389708173 0x3400386fe81ab 0x46c5d841a18022))) (q (q (w 0x2a4a0d7c18b09e2 0x9440a141f58a62 0x1ecc68b4211866a 0x1d5464e87a4845f) (w 0x1ea4084875884a7 0x6863d081a084b7 0x85a14bc1250b9d 0xafc55143039946)) (q (w 0xde65c185ce86ab 0x2e8a1c8cc671501 0x335435d43a19a7a 0x9ac253896a88a3) (w 0x30c3d3447192e6 0xa3c15682af02ea 0x1b4c222879e8a43 0x914128822e8bcb))))) (q (q (q (q (w 0x17b664d8bb08bd7 0x19a609a86571721 0x21b2358caf301cd 0x247c37d46d781ce) (w 0x247c27d84548ddf 0x257237dc11b10ae 0x5b469f46fd80e2 0x152c2988bee8dff)) (q (w 0x1dd61858a4a8e4b 0x1c5220cc1690831 0x12245ca82f91376 0xcc56c47158222) (w 0x50a3d0c2b10882 0x80409747a38496 0x1eaa100c31d066a 0x2d9c2c748059462))) (q (q (w 0x1d6c08487aa9033 0x22561dd848e910f 0x231606e80df02b5 0x24be3ad81cb0f9d) (w 0x28f20e4c1690391 0x25761628893180a 0x31624b9c2671815 0x23a4ddc2c102d2)) (q (w 0x203c5bb408f863e 0x278629f82470ae2 0x27ae07380071225 0x32544f5831f13c1) (w 0x545a7886316ce 0x1ada431c5d50a9a 0x1c60c46c78d8e 0x115a0b9c00d02e6)))) (q (q (q (w 0x11041bf84d313ba 0x1a645b649e18876 0x215c4d185848d33 0xc7c53c49eb8b2a) (w 0x11041bf84569463 0x16544c244418876 0x25ac0d583349473 0x2d443a54a3d855a)) (q (w 0xb046198156948f 0x24b463383450e12 0x155c3ba851d192a 0x9cc17c805710b2) (w 0x281228ec30f1006 0x6ac60b4775824a 0x21645c082af0562 0x13b45974a79861e))) (q (q (w 0x2a7e0b3824d152f 0x2482560c10905d1 0x95a216c031085a 0x4043a542578406) (w 0x13a44d749218db6 0x25ac13f8bb0958f 0x253c3f386e284ff 0x1a36372868c8dc7)) (q (w 0x3422372c12513dd 0x11143cc4ad180f6 0x8241e04b4f8d9e 0xe0625d83808783) (w 0x2d824b0c54d12c1 0x92c2f54b51821e 0x2d862a68c968bd7 0x32aa5b1c4bf1991)))))) (q (q (q (q (q (w 0x13c406a4b798ba6 0x1bfe00a86fe81ab 0x1faa5c1c2bf17e9 0x155457047eb8152) (w 0x17be27b85ee95c3 0x342a5bac5d316e9 0x544dd4b9596a2 0x22365f1888c9377)) (q (w 0x169a5cfc37d173d 0x1a845dc45a782da 0x2ee60b78cfc974f 0x6ba5efc2c9185d) (w 0x12d42f041af8592 0x17860b78a1a896b 0x315a50dc16f1909 0xc5c38a4bf5858a))) (q (q (w 0x2fde62182fa8e2b 0x2bd24c3c893130d 0x5465e4af582de 0x205e5f188169807) (w 0x6ba5efc16917bd 0xaec61041af82d2 0x139e5f184e69817 0xbca50dc2491435)) (q (w 0xc9457a42f38a6e 0x300e0b58c0295eb 0xf7a607c3d30791 0xd5c50543df86a6) (w 0x282e5ab84010816 0xe4260cc1fd18cd 0x273c5de439181ce 0x2ef60b8884f0b9a)))) (q (q (q (w 0x2f4a610c59f08a9 0x7a2617c31b117a 0x2e943d04c3983ee 0x1ec44247a1855e) (w 0x310e1a28584974b 0x2fb262ac3a31469 0x2b8262bc1910aaa 0x31660c8855510aa)) (q (w 0x262a635cadf0acd 0x11da4c5c341069e 0x6ac13f4c7185e2 0x1cc35c4c859762) (w 0xba44d38720992f 0x327a314c6290caa 0x8cc19a465582d2 0x72264dc31d134f))) (q (q (w 0xecc1ae41c98582 0xb0411c8ae08767 0x1d6c24e86ec993b 0x328e1608654993f) (w 0x260a4d9c9b312d5 0x39c2c34cab84b2 0x28c42e58c15097a 0x2df65be8222997b)) (q (w 0xd7c2bd89010991 0x240621d843f07c2 0x1c0a65fc2711899 0x86c17b47038bce) (w 0x74c6334cc9855a 0xd2c1a2898a99ab 0x332660b8cc89317 0x3132675c18300a5))))) (q (q (q (q (w 0x10442204c4d84ea 0x2a2413a80dd0b12 0x4a404d444187f6 0x9cc3f889148253) (w 0x2a2620a85888fe3 0x2ac2430c0db10c1 0x283a676c2fb062a 0x14466c81831692)) (q (w 0xbfc1888315022a 0x2d2613981dd1006 0x2ac667681d91561 0x1af266cc3f30b11) (w 0x3ac171486190c2 0x21844f1816102ca 0x11d2430c41b1316 0x214c1ae498b8912))) (q (q (w 0x278e11e8cea90a7 0x153c11e81830445 0x69c0fc872499d7 0x2c6e2e38b1a99db) (w 0x3ea384c7091431 0x20aa1c1c37f0706 0xf41c54cf78a96 0x21844184cf989f2)) (q (w 0x1d14582876e9063 0x30aa430c76b0ed2 0x128c5fc4b05815a 0x30ae3b787630ed6) (w 0x335267dc8ad091d 0x33f611382290366 0x3362681c111025d 0x21340064cd98b36)))) (q (q (q (w 0x2fc097484d95c6 0x34461fd858e9a17 0x45432e427584ea 0xd0421b465d8016) (w 0x12f42b44d17868a 0x45423b4d1d8976 0x23144da439d873a 0x8624dac4ad02b6)) (q (w 0x70451a4d2b8c36 0x22ce25188b29a5f 0x148a69bc24718cd 0x24e269cc3b7077e) (w 0x24342c34d3b8812 0x2882486c5bb124e 0x6ac5d94a2189d2 0x12be25784e90e4e))) (q (q (w 0x162e20584150b15 0x34f63d9878706b9 0xd1c1a2801315ad 0x12e425e85229a7f) (w 0x350e29880e49a83 0x35163e78b910f55 0x1cc26a3cbd10ad9 0x16d603d87690b6a)) (q (w 0xf226a4c10908b9 0x195c6a44c97992e 0x72c19b4d4b8fce 0x934115869d0342) (w 0xe5408488ec9a9b 0x320664087a49a9f 0x26226a7c1cb1a9d 0x195e1ca88090cae))))))) (q (q (q (q (q (q (w 0x123a404c4b917b9 0x23b25eec35106a6 0x266435b4d51872a 0x129c1df8cfa9aa7) (w 0xd841a44cfb9322 0x1c061dd87009aab 0x22564a489a11129 0x199a1a4c3491a91)) (q (w 0x1c026abc3bb077e 0x30526acc3b71906 0x93412383331a26 0x152c1df87010a46) (w 0x1405486889a27 0x357627b8a3e9ab7 0x20cc09f8bcf192d 0x1f3c6a283950cb6))) (q (q (w 0x196e3d5849308fa 0x574046820f06ed 0x7cc183805d03a2 0x28425282ed05d2) (w 0x184431a860b0cf2 0x1e4c30688990be2 0xe5c1c784050c7e 0x198c4c48d49093e)) (q (w 0x20ec43788f30be6 0x17f42ff86010bf6 0x1cc4cc836706c2 0x1c445e786b9131e) (w 0x4fc08487bb0f1e 0x196c2818cfb0f8e 0x4843d581090ee6 0x5762b9847d0926)))) (q (q (q (w 0x9e20e8c8890765 0x26a46a841f387f6 0x1b52107c2e50f92 0x1fe448743078152) (w 0x16dc2668584871f 0x17a46558586872f 0x2e44341865f0942 0x7ca1d9c109072a)) (q (w 0x16ec2c28587059e 0xe5c21b4405933a 0x140e64087c8894b 0x2d1206cc36b01b1) (w 0xbac1f086310c96 0x5ac25d8a148be3 0x2a42c745f38972 0x89a305c43b15ae))) (q (q (w 0x1d5c2e5460d8486 0xacc2bf88fb103e 0x1ebc0c88c57182a 0x174c00c82bd01b6) (w 0xaf641f81328567 0x1362121c24316c1 0x12e425d8889085e 0x152c4eb46118ba6)) (q (w 0x277424846358a62 0x18fe4c884a7077e 0x305232dc35114fd 0x3c421f46798b3a) (w 0xb2c40e886d099a 0x215c25283fb028a 0x5743b885950b6e 0xb2c0a2468385ca))))) (q (q (q (q (w 0x161c1fd881d0e23 0x215c34184a912d2 0x5743b8865b0b2a 0xfec36a468385ca) (w 0x2bf42548bad0b0e 0xb9434183ef09de 0x16542db87f910ae 0xc9a341c15d0ee2)) (q (w 0x2414148854b1136 0xb9432d8aed071e 0x215c4ba87f90b2a 0x13d43b646d58816) (w 0x2eb436a875787de 0x16dc3fc868312ea 0x1a0e0ae87710b2a 0x1b562188307104d))) (q (q (w 0x7fc40f82230031 0x2bb4148832705b6 0x133c266843d0816 0x10f2193c5d31a36) (w 0x1c441934397872e 0x1b542ca89270b6e 0x1c02193c2e510ae 0x2bb414480e703fe)) (q (w 0xe3c4ee85870922 0x215c32d83270952 0x174c2ca89270ff2 0x16542db87f90eae) (w 0xc9e341815d0ee2 0x226c1db8905194d 0x14c45b48c8919ea 0x215c32d863f071e)))) (q (q (q (w 0x174c2ca89270ff2 0x1a0c36a83270eae 0x165442b87f90b6e 0xc9e0ae82e50ee2) (w 0xece3d483b319a1 0xc9c56f86838ace 0x1612388c7d308fa 0x17542548b4d03e6)) (q (w 0x74425441f390ea 0x13fc4c9857083a3 0x1e4e12688c68eaf 0x1a340d08d050d39) (w 0x2a4c380824700f6 0x91c6a641a18a9a 0x12fc5bb875700f6 0x1c442ce825f0b82))) (q (q (w 0xc9c0ae8adf0ace 0x1a7606588d08d1b 0x1a363e9865b0d19 0x322a0e8c1d10c15) (w 0x35243d4460b85ca 0x182c10c861310de 0x1f143a0807b02fa 0x1f4c56f891d0ace)) (q (w 0x11f40e883e10afa 0xfbc246859b05ca 0x1c4425f815d0d1a 0x1ebe123857083a3) (w 0x163c5d6837d01ce 0x2a5244cc91d086e 0x1ea4463cd490212 0x30c03d889907c2)))))) (q (q (q (q (q (w 0x2b7c472856710c6 0x7442ea87d316ce 0x97c2ce868d07de 0x11f438884bf0b82) (w 0x1f4a0e8c15d064e 0x7460e8868d9052 0x15aa388c64b1a91 0x10f426684d717a2)) (q (w 0x336454282790152 0x9043808491115a 0x68424848638ba6 0x6862cd85c10b3a) (w 0x218c44cc5670766 0x163a431c2e508fa 0x218c2548ad71ab6 0x2262431c65b05ca))) (q (q (w 0xeec38088530482 0x11f4431840b0922 0x57468085d3064e 0x9e2431c1d10cb6) (w 0x102c66c831b1ab6 0x355c333849116ee 0xb94431863f0a62 0x196c0ae8d01064e)) (q (w 0x17042c448638fa6 0x3840cb80a91526 0xda421e84e1005e 0x226600c85d309d6) (w 0x170405489d50879 0x12a42c28ad70b1e 0x174c44483ef1132 0x1b4406582bc9113)))) (q (q (q (w 0x4f44eb8bd102ea 0x219c5f182b507de 0x1d0419082e50482 0x5fc69548998212) (w 0x231c1f7891d0cbe 0xf8425f857d1a92 0x222430583b300f6 0x1d0444c85670032)) (q (w 0x174c193815d08fa 0x1ea4172886303a2 0x91c33c417f8fa6 0x18d407285cb049a) (w 0x4fc45e46798a62 0x19e43e94889866a 0xc840bf880907de 0xc9c0ae8863091a))) (q (q (w 0x351a0bfc1d10ba6 0x29340738b7b16ee 0x33642548c9d0322 0x2f343808491115a) (w 0x196c68085d30482 0x6845bb88fc90c7 0xecc32d85c104be 0xb9423e88630ace)) (q (w 0x6860ae8d010ba6 0x1ea2431c5e70dc5 0x30c43186311582 0x2d4c16081b10562) (w 0x9441808a4d04b2 0x3941ef8b7719b2 0x355c29886670922 0x34042e981a10c7e))))) (q (q (q (q (w 0x5fc3e9865b02ba 0x2c720d0c1d1064e 0x9045e68be315ea 0xcda431c32111ca) (w 0x17041f789d70456 0x182c1d9807b097e 0x5fc431856708fa 0x74419381a10ba6)) (q (w 0x19e41f7417f82ba 0xcde190848d1012 0x57419b817f0f51 0x6840e885d3064e) (w 0x1b5421e417f8fa6 0x13341ae840b086e 0x2da425483bf09de 0xb3c60a8a4d1462))) (q (q (w 0x1fe42db8927080a 0xc9c0bf859510ae 0x355a0bfc15d05ca 0x2a320d0c65b0c7e) (w 0x1eba0e8c54b1012 0x16743c944058a7e 0x23b41808aed0eae 0x1bac3e68107072a)) (q (w 0x1dc423e8adf0c16 0xefc1dd865b02ba 0x19e60bf840f0922 0x174c00c824109cd) (w 0x196c22b87710cf2 0x5fc20784910776 0x35342b846798fa6 0xecc03d85c10b3a)))) (q (q (q (w 0x115c3f68389080a 0x159c0bf840f08fa 0xece3b8815d15be 0x15a412085c10d05) (w 0x11f41d985d3112e 0xe2424684490fc2 0x1dc4190885907de 0x1f4c0bf867902ba)) (q (w 0xd640d087d28767 0x5fc207815d0922 0x7443e941a18766 0x5741d981a1091a) (w 0x2c240d0c7a902fe 0x41c31443b382fe 0x1ba4083820e8c53 0x12a44f58bea841f))) (q (q (w 0x32bc0f98875058a 0x12a20f9c595002a 0x1614073867998c2 0x159c0f98425104e) (w 0x54657831f041e 0xd64172847d0766 0x103c57683010922 0x5fc0d0815d0b2a)) (q (w 0x1e92107c76303e7 0x7cc1078683802a 0x1d9a0f9c15d0342 0x7cc1f788590642) (w 0x5fc0d0844b02ba 0x41c41c872083e7 0xa2c2c483e10dba 0x149c44d8c150382)))))))) (q (q (q (q (q (q (q (w 0x20842a584f70a46 0x83e3b683010b2a 0xd22314c6290dd1 0x2d42fe80b710de) (w 0x1b3c12983d10246 0x42424f87b10dd2 0x15cc31485f90cc6 0xd9437440b585ca)) (q (w 0x89c175806b0c62 0xb5411c81c11472 0x154c67a85270212 0xc6c05a8567168e) (w 0x106c10780151462 0xc0422785950886 0x2d434183b2816b 0xea41dd83bf076e))) (q (q (w 0x18fc2488aed06b2 0x5742ca840f08fa 0x2d60f9817f0342 0x2d424681d11a79) (w 0x103c0d0844b03e6 0x123a05ac15d02fe 0x1e3205bc34d069e 0x161405b81238b2a)) (q (w 0x2d405bc347068a 0x5760808a54816b 0x5fe4d784f712b9 0x115c24783591291) (w 0x18e20d0cbdd081e 0x59c54b41d191ae 0x27e454d41f38a9a 0x94e3fc8894841f)))) (q (q (q (w 0xd261ae840b1511 0x22aa1a6c1931489 0xf8422d4365901a 0x24521d9c43b087e) (w 0x55a0cac19501be 0x200c52e8057021a 0x123c1dd81a087a3 0x686129840f089e)) (q (w 0x1f6a129c0b50eb5 0x22b420784a91342 0x9042a78701091e 0xf2443e881a88b7) (w 0x1d0c5e786d3072a 0x4f42b3807b0f9e 0x1dcc249845b027e 0x17e4472895c8bf3))) (q (q (w 0x1f6c0d0875b061a 0x1dcc24980b508b6 0x10c448a41a18f56 0x138a22dc8c30316) (w 0x17e62aa836d0326 0x2034086815705ed 0x26da086c9f9041e 0x62c156420f8aaa)) (q (w 0x32314c27318c6 0x32c3e1468396a2 0x1c8639e86cf0dab 0x21920d0c1a10fa9) (w 0x25a23d7c3bf076e 0x123a3f6c40b081e 0x230a40dc35906b6 0x1cf241cc40b082a))))) (q (q (q (q (w 0x1f52431c7c102fa 0x344a44ac1a11052 0x297c5754899876e 0x123c2058415115a) (w 0x93467a448f9132 0x109427383bf14be 0x1dd42478a1d0fc2 0x94c3ea85d31036)) (q (w 0x1f6c24988950ee6 0x152c6ac41a18342 0x123e38e86c884a7 0x1d62249c0b50e89) (w 0x543aa4775816a 0x68424987751037 0x20fc3e14895816a 0x1b743bd876a907f))) (q (q (w 0x22b60e8858e9133 0x682463c0531019 0x32c41f48d78c7e 0x23f600c814491f7) (w 0x1c0e98b7b13b5 0x30fc27584f3006e 0x216408681930bf2 0x18143434193862e)) (q (w 0x1b340be88fa89e7 0x29c40ab47bf8f7e 0x160454082f903ba 0x2e02482c30f07f6) (w 0x115c13b8b1701f2 0x2bb448289690b1e 0x21d435087ed13ee 0x1dc418788590baa)))) (q (q (q (w 0x2f02482c1a1112a 0x243e1878b6d0d32 0x1d5c12682470721 0x27dc24883bb077e) (w 0x175425487ed0aae 0x1d5e0d0830f10b2 0x1d5c4a4c9310fa5 0x1d5e44a8771120a)) (q (w 0x1efc21983950765 0x2e040dc82b50716 0x161c2ac855d01ce 0xc3c42c863714c2) (w 0xece25489f70baa 0x10ce187870f1501 0x10ca387c65b0ead 0x1c3a3abc3fb0b02))) (q (q (w 0x23d426f470f8d1a 0x27840e880e10712 0x1ce417c857f0b02 0x1754187890f024a) (w 0xfbc09e893106d2 0x123a0e8c30f10b2 0x2e0415a87410766 0x160431b855b0aba)) (q (w 0x175412c84a9115a 0xece56f856700f6 0x1d04247c71d0da1 0x1ce65c082b509bf) (w 0xe2420280e7049a 0x159c03d83b30fc2 0x96442c83ef15be 0x12a44fb812505f2)))))) (q (q (q (q (q (w 0x225438781d1061e 0x1f4c23e81a10ee2 0x1dc4387813d0d1a 0x1d0403d848e83a3) (w 0x276404982270ace 0x9bc07384ed035a 0x1c042488cd904b2 0xad442c81430666)) (q (w 0x174c187821105c2 0x68444a87710fa6 0x214c3e9421183a2 0x12a44ee84910776) (w 0x1dc418788590422 0x196c2e981a1112a 0x2c8c34f421183a2 0xc3c43382410767))) (q (q (w 0x8cc11c8cb2891f 0x1a341d98b808d1b 0x84400c848f006e 0x1dc418788590836) (w 0x7442e981a1112a 0x96403584de806f 0x27dc58e812d030a 0x9042548acf056a)) (q (w 0x174c086819310ce 0x216401b83ef03a2 0x68444a8771061e 0x6161268d36821b) (w 0x1ec12c826f0e72 0x159c092812d13de 0xc3c42c8037021a 0x1f4c0d088950ee2)))) (q (q (q (w 0xde3b88037027a 0x21642988b770ccd 0x2c84137868c821b 0xc3c42c81df1502) (w 0x1fac34441938ba6 0x10cc22b8a7107f6 0x8461878cd905f2 0xece1258245161d)) (q (w 0x1441df83d90135 0x309c08c804b0a4e 0xf6632d830f13de 0x123e2bf85190c6d) (w 0x137e4ee8d390921 0xecc5c081b907b1 0x15fc2478143197a 0x2164108826f04ee))) (q (q (w 0x174c26f865b061e 0x235c08681930032 0x1dc4187841b0cb6 0xdc0e881a1112a) (w 0x9bc11c80e68327 0x21640ef8a811642 0x14646444211861e 0x6c401a43d993ee)) (q (w 0x161421284310716 0x21424780e50b82 0x49409f89ef07ba 0x2034073836b0076) (w 0xfbc246812d04de 0xc3c4fd833710b2 0xdc0c98b950422 0x22543b881d10ba6))))) (q (q (q (q (w 0x6cc53540378342 0x21b46918aec8077 0x165444a84a90fda 0x64e32d81a1006e) (w 0xc540e8cc150dad 0x64c252840b15da 0x1fe442b892705a2 0x165444a8145089e)) (q (w 0x2c820c9c1a1006e 0xc540e98b690406 0x335c00c8927161e 0x174c6808145089e) (w 0xdc2ca88950326 0x13dc2b441938342 0x2c2449342118a96 0x2bb41888315182a))) (q (q (w 0x165444a865b0fda 0xdc0c9851511ae 0x109441343378342 0x32cc17789270717) (w 0xc4418a83b70a4e 0x106c57684910b8e 0x29821eec5d30b2a 0x249c1c78b0f062a)) (q (w 0xf74205840f14be 0x145425c83370cb6 0x165444a819311ae 0x3820c9c1a1006e) (w 0xe3c205839714e2 0x27bc55e865b15da 0x249c16782d71832 0x21641df8a1d10ae)))) (q (q (q (w 0x64c00a830f0c6e 0x68401b8595112a 0xcde0788afc8327 0xcdc2e98b210031) (w 0x1a6455784a9121a 0x16dc27784f51922 0x165418b8859143a 0x9bc09282fc866f)) (q (w 0x145429c8519182a 0x16542468925066e 0xbf618b885907de 0xbf41678c190dc9) (w 0x21641f78c91124a 0x1234245831714b2 0x225401b85950326 0x1c2c40140378342))) (q (q (w 0x9d44ab825f14ba 0xbf62ea8b670327 0x15e52e80571005 0x3450782c70289) (w 0x1714188831509aa 0x106c0ca883100ae 0xd642ea82730342 0xdc24988390922)) (q (w 0x97c02b8830866f 0x12a42ab89571372 0x1754139841b066e 0x97e01b849305fa) (w 0x9d44da84d315b1 0x2c22083fb01a6 0xdc2ea825f000a 0x313c6448cb281a7))))))) (q (q (q (q (q (q (w 0x31340b1425f846e 0x1e6c6598cdf05c6 0x654276825f0032 0x106c38088530ad2) (w 0xeec2e9883904e6 0x23143fa425f877e 0x6445a48915086a 0x171422d42fd8ba6)) (q (w 0xcde139885f19be 0x4621c7c2731355 0xcdc1b2838f01ba 0x65415982fd0f36) (w 0x12441df865b1a02 0x12a40c942b39072 0x196c248825f0566 0x20e40d080d31a02))) (q (q (w 0x362069c0370926 0xd740f488e10032 0x216402b89b91866 0x123418b83d11006) (w 0x124c139883901a6 0x292a069c0370342 0x20a43b640d9862a 0x6243f8419381a6)) (q (w 0x78c65988c5122a 0xedc3d785270f36 0x137c31f8491077e 0x36441c841b1a02) (w 0x97e2e981a1006e 0x2d2c0c483d905c5 0x200c06f8c33122a 0x123418b880907a2)))) (q (q (q (w 0x1dd40c985d304be 0x34e01b81a101a6 0x12a426b84570879 0x37413a8a370586) (w 0x196c2198757197e 0xc3c41c827315da 0x9cc0d080d3025a 0x14720c9c0370eea)) (q (w 0x77c2ea882912ea 0x97a159c2731502 0x9cc0c982b3025a 0xdc0d080d30eea) (w 0xc543148c1481a7 0x6540ad80570622 0x165446183fb0206 0x215c4d182ae80af))) (q (q (w 0x15c25480d918c6 0x165408182731186 0x15c40d849280af 0x2d40d0803701a6) (w 0x15e0918584806f 0x2e5a01bc0b7006d 0x2de01b89690fda 0x1f62069c0291891)) (q (w 0x211206cc7d1002a 0x33f42b34103819a 0x1d411285668247 0x13dc391412d80d6) (w 0x65616785a28327 0x13dc16a871b0325 0x310a0d0c01502d2 0x14f41ae825f868e))))) (q (q (q (q (w 0xace420897f0b2a 0x1ac2171c605026d 0x5f445442fd84d6 0xd965f28ba4866f) (w 0xaca1c7c2470bc1 0xf321cbc595105e 0x249a1e8c3630c86 0x41c47643d98b2e)) (q (w 0x1106421842287bb 0x1d2c3a9877b0db5 0x122e015819c88b7 0x26744b5828f04fd) (w 0x89a247c2c5158e 0x124e0ce80530106 0x129616a82cf1639 0x134e5968ab70449))) (q (q (w 0x25e09987e7012d 0x135621d87eb0c71 0x38c00883090fd5 0x305c1578779186a) (w 0xb1460289bb1126 0xc3c1678a328023 0x216466a44df9702 0xc3c5c484df059e)) (q (w 0x19ec2fe451d9702 0x178614982da8b47 0x18a615f8bab0b75 0x51231fc4ad09c5) (w 0x29f2321c09b00be 0x31fc09b46678a9e 0x2872346c0710cf7 0x35742b588170a7a)))) (q (q (q (w 0x1ac60b384f70592 0x1b5e001800b01c5 0x2afa36dc54d1289 0x167c4bd46e58a7e) (w 0x4c607e81308e17 0xf2410a838d1a5d 0x1c6e1de8a348e1f 0x104c14680f5017d)) (q (w 0xbec17c804d025e 0x175207ac10f0016 0x3643eb44138032 0x320c0ff8d2c8e47) (w 0x211239cc5d30a72 0x2fdc51a47538186 0x1fe03f81488eaf 0x38a03ec07d0469))) (q (q (w 0xbd4505477581a6 0x1964230477b84e2 0xb2415746598af6 0x2c2c3998a488f37) (w 0x27ac52b88568e67 0x1db44d287708f5f 0x15ac2518aca8f7f 0x7a4107823d0ed2)) (q (w 0x174c3b7876b095a 0x9fa3e8c4f70382 0x13dc2d88b2b046e 0x174c2b689970ad2) (w 0x32a440547ed8b42 0x8ac59582370ace 0x2ddc3f089d71aba 0x1d9c2e987ed1726)))))) (q (q (q (q (q (w 0x16842e7876d0ebe 0x1dc43b985cb0b3e 0x8dc00c47f18e8a 0x311c0d98b2b05b6) (w 0x1d9c2e98b7713ae 0x1fe62e585a10ebe 0x1b0c15b82b90969 0x6407b88610573)) (q (w 0x7bc11b876b0ace 0xd7459583a904a6 0x15a4583876909ee 0x1cc43fc856d132e) (w 0x1d943af87670ba6 0x1db43b7875d0dea 0x172c2cf85a10b9e 0x200e3a287710ee6))) (q (q (w 0x191c24b8add0ec1 0x72c3b486191856 0x12b43b584d90fe2 0x2e4c356837d0e8a) (w 0x8dc2b3859f070e 0x173c3f08d5d1656 0x1fb45bb89d70b42 0x1dcc3b885cb1006)) (q (w 0x174c3b6875f0ece 0xf9c21e87609013 0x13844a982a907c2 0x12842558763071a) (w 0x20240d387391906 0x311c6ae8b2b03ee 0xdf43f089d7070e 0x174c40187ed16ee)))) (q (q (q (w 0x1db43b7875f0ece 0x1dc42e585a10b22 0x200e3b985cf08fa 0x159c1c68ca90791) (w 0x2cac3b582371906 0x191c4eb8d5d0fe2 0x2e4c5bb87e10c36 0x1fb43438685079e)) (q (w 0x1d7c3b385d31006 0x16842e78b690eda 0x1dc43b985cb0b3e 0x320c35783a28fdb) (w 0x2cac5018d1f0e72 0xeec3f089d71aba 0x1d7c3b385d316ee 0x172c2d085cf16d2))) (q (q (w 0x8442558d288d5f 0x16845b486af132e 0x192c5c846af8b96 0x9642bb86950fe3) (w 0x7dc5dc82f701fa 0x213c2518b2b0ec6 0x15a4583876909ee 0x1d9c2e9856d132e)) (q (w 0x16445b4876f0ebe 0x173c23e85cb0b42 0x1db43f686af0ed6 0x30ea357c7710ee6) (w 0xbdc5928467054e 0x357459581f71772 0xdf43f089d7188e 0x174c3f686af16ee))))) (q (q (q (q (w 0x2da43b6875f0ece 0x1dcc2e585a10b9e 0xae463b46af8ee2 0x643b5874501ee) (w 0x8dc1298a330ace 0x2cac1d481ef03ee 0x2c1c3b484f706ba 0x1fe42b689970ad2)) (q (w 0x16842cf86af0e62 0x172c2e7876f0b22 0x1dcc3b885d316d2 0x1bd43b2875f0ece) (w 0x177215cc76d0eba 0x101c0c083ed0732 0x1a942628b4508be 0x18c431686710c96))) (q (q (w 0x98446e84a30c5e 0x1dac25481390ede 0x1da4180875d0dea 0xc8c36e81070502) (w 0x17c42c441398ee6 0x148c29384ab0382 0x2a1c3b181070272 0x16ec36e847d109e)) (q (w 0xa44191828b11b2 0x139427b8b2b052a 0x265c2b48b070dca 0x1d9c3b987710ba6) (w 0xae4180876d0ebe 0x23643f085ba8273 0x16d20c0c2950522 0x115421484e10196)))) (q (q (q (w 0x642de8c470d86 0x8f40d9859f0ace 0x15ac556822b0356 0x1dcc3b885d309ee) (w 0x1cc43b6875f0ece 0x17a407f88dc8503 0x1dac25185770d2e 0x2e4c3b780bb04c2)) (q (w 0x1dc42c8859f0b2a 0x1db43af87670ee6 0x199c55b8222880f 0x1f842dd82db0032) (w 0xc0414d84070b92 0x59c3b3875f0302 0x174c0ff856b03f2 0x330c3b483150e8a))) (q (q (w 0xc9436e87710eda 0x30ea14dc7730572 0x88c0c782a906e6 0x33b444c42a98ba6) (w 0x1d84193807b0956 0x1b0c15485670fde 0xd742dd840b0596 0x213c1dd87e10ec6)) (q (w 0x1d7c3b385c908fa 0x7fc4eb81f9079e 0x330c18a87450ba6 0xc9436e87710eda) (w 0xa6c39887730572 0x2c2c68783c88553 0x128c26286730c8e 0x2ec0ba812d0ed6))))))))) (q (q (q (q (q (q (q (q (w 0x2e4c3b78bb10d5a 0xaa42cf85950b62 0x1da4272829b0e62 0x7fc18a8cc30ad6) (w 0xf3c3b685d303f2 0x1d9c3af82b90302 0x301a096c7710ee6 0x311c158829b8032)) (q (w 0x35740d5823d0b3e 0xa042b58aad0592 0x6040968b2b09ee 0x1d9c3b987710ba6) (w 0x4b615c876d0ebe 0x1cc4157842b0931 0x1d142dd884f0272 0xa54148828b11b2))) (q (q (w 0x1b9427b8b2b0622 0xae40968569160e 0x174c3b3875f0eda 0x2712096c7730ee2) (w 0x48a09cc3d707aa 0x48e2e9806b00f6 0x2214035807b196d 0x3fc4ac41818ba6)) (q (w 0xdec1f1428184c2 0x3b424f83930732 0x17dc331845f08ba 0x17fc2fd802110de) (w 0x24ac15e89510bfa 0x2422010c4450196 0x1d9401080fd0212 0x1db4298876b0dea)))) (q (q (q (w 0x1dba010c773025a 0xbe42c487450502 0x122423384630dba 0x173423e80210ec6) (w 0x2fec34440218ee6 0x319442f840b14e2 0x13d43a2835d07de 0x1d8c4bd85b70cda)) (q (w 0x843b08497143a 0x1d7c29e84bd0196 0x4b43b685310ed6 0xb443618289056a) (w 0x11f43b882bf0e62 0x1e543b982910b9a 0x2cd407f89508043 0x28bc19187450dba))) (q (q (w 0x1d843618ccb0b9a 0x16ec3df8a1d1446 0x12f43b887950042 0x4b43b6875f0a7a) (w 0x136459a40218ee6 0x23e2076c5d306be 0x159c5e8820f02ea 0x14c43b587710ba6)) (q (w 0x1db429f80211656 0x1f42154c12d0ee6 0x1c6411d82250dbe 0x19c446a824f0552) (w 0x1cc03d864f0d5a 0x221421080fd00d6 0x1dbc25680ed12a2 0x2cac27b85310ba6))))) (q (q (q (q (w 0x4b43b9853f0042 0x33422287710eda 0x138459a40ed8ec2 0x6cc0d6818106be) (w 0x13dc2e980ed0236 0x1dcc29f80211656 0x11143b8876d025a 0x212c14f40ed8ec2)) (q (w 0x606270825906be 0x1422154ca231821 0x1ab4251878909e6 0x15bc39383d70ed2) (w 0x32c1ae876f095a 0x167c2ca81b3035a 0x16dc2de83950e62 0x125c50e8763147e))) (q (q (w 0x13dc15486c301da 0x1d7c3b580211656 0x1db429f853d0a62 0x1dcc09684bd0a5a) (w 0x1732010c5d30ee2 0x16842dd80ed8522 0x33466d892a825b 0xc8e2eb852e8573)) (q (w 0xe8a192c0210ba9 0x85c2b34327876e 0x8dc572866686f7 0x1cc43f87888727) (w 0x16dc3ca8b2a8733 0x1dbc07b87308777 0x1d943ae87690ed6 0x5ac0b78b2a87c7)))) (q (q (q (w 0xc54595440782e2 0x11763b98b870b96 0xf9c3d244f389ee 0xa44633452f8f32) (w 0x1b722dac9270b76 0x2cdc51943dd87ba 0x23643728b2a8baf 0x16fa2eec7730b9e)) (q (w 0x24c2168c79505a2 0xafc59545f18042 0x1a122fbc3e30592 0x1b7461581070fe2) (w 0x1dcc50e80b5091a 0x1d8c3af84070ee2 0x2d63b581cb08fa 0xfb61f682650cb1))) (q (q (w 0xc8e0e781c70645 0x177a085c10b07d9 0x740a6833d07d6 0x84c20e81a300ee) (w 0x186c32688f31016 0x72c43086870d02 0x1dbc25182e50eca 0x763b483630ed6)) (q (w 0x270c3b785950ddd 0x1dc422187730ec6 0x16c32e40778ec2 0x28320a6c1e900b7) (w 0x20720d1c5950b82 0xa240588b2b0592 0x1dc43b9886d0b0a 0xfb61648b2a87d7)))))) (q (q (q (q (q (w 0x16e415a83eb0bed 0x2d9c2a5854d0ee2 0x1d143b6854f0ace 0x16e02d8b408bef) (w 0x16c59b83ed1465 0x68c29f8a0d0b8e 0x1dcc3b8876d0a96 0xfe4398405b8042)) (q (w 0xf8420e86530c4e 0x21b42c2895704b2 0x16e42fb82b500b6 0x1dcc010853f0346) (w 0x2d9c2a587710886 0x1da43b083630a9e 0x117202dc76d0a9a 0xac21f6c771162a))) (q (q (w 0xbec51980fd0ea6 0x152c0b381ab029a 0x1da43b083630a9e 0xfe6010876d0a9a) (w 0x96407e89670269 0xbdc17d807b083b 0x17141fc8b2b03ee 0x16cc3b78a0d0946)) (q (w 0x2e1c1f685910b2a 0x1dc422187730042 0x152c3b5854d0ed2 0x16c3b6854f0ace) (w 0x11760ff85f687f3 0x1d1400e859516d2 0x16c2b8822b07f2 0xe24225876100ee)))) (q (q (q (w 0x1dcc1a8835306ea 0x1da45b387710886 0x159c2a5876b0a9a 0x763b683250a9e) (w 0x172452985590bed 0x101c3b68773109e 0x2d450b405b8ebe 0x1dcc02d8077143a)) (q (w 0x2d9c3af84070ee2 0x152c3b5854d0ed2 0x1d143b6854f0ace 0x9644d9873080b7) (w 0x14f463b86910ae2 0x16bc2d9835d0ede 0x16c2c8859f0b2a 0x101c3b887730e8a))) (q (q (w 0x1dac2a687690ebe 0xc942a785670a96 0x18ea02dc01d0eda 0x13240e6807906c2) (w 0x186c4798213042e 0x239c343868107ca 0x2d625183950a12 0x67c68480171115)) (q (w 0x44c595807b0dee 0x173c45581ff01fa 0x2d43b1884f073a 0x1d7c20380210eba) (w 0x1dac2a687690eca 0xea42a785670a96 0x8ac3b9876d0a7a 0x5f40a8826304ba))))) (q (q (q (q (w 0x153c2b3854d0ed2 0xf1428440178eda 0x19c446a82170992 0x15dc34b86930c36) (w 0x26cc398817d002e 0x1da4251854f0ace 0x1db42a5876b0a9a 0x31c42e740178456)) (q (w 0xe341ca8763109e 0x15dc34988d50a12 0x128c2b8801704b2 0x16cc1ae876f0a7a) (w 0x16842cf85950b5e 0x1dc43b980210b22 0x15343b4875f080e 0x1db4192854b0ed6))) (q (q (w 0xfb200bc05b003a 0x2d63b6855f0aba 0x1db43b884f30ae1 0x1dc2078d3a82a3) (w 0x54429e8a1d06ba 0x7402d8017016a 0x101c3b887730042 0x15343b48b670ebe)) (q (w 0x1db4192854b0ed6 0x72c1ca83dc802f 0x123424387450ec6 0x5441ae830108fa) (w 0x16bc1c485cb0b92 0x1d7c20387710ae2 0x153c2b3854b0ed6 0x5c296868b0eda)))) (q (q (q (w 0x172a00ec773064a 0x157c3b980b508ba 0x984347405b8eda 0x321439840b582fa) (w 0x159c3a281cb016a 0x1da43b784a30456 0x186c654821482a3 0x96467385770d2e)) (q (w 0x73611584070eda 0xf843b0844b1199 0x15d4319838d0ec6 0x22c4479850f17f2) (w 0x84c309861511be 0x7344d9873102fa 0x159c3af84070042 0x16842c8822b0a9e))) (q (q (w 0x16543b784a30b66 0x5c296801d00b6 0x15343b487710ee6 0x1db4192854b0ed6) (w 0x287401f8760839b 0x222c1d483b100f2 0xcf4050825d096a 0x1d7c20385750aee)) (q (w 0x1dbc251822b0eca 0x159c0e2814f0ed2 0x2cf4595819f0e62 0x16cc0a881cd0382) (w 0x152c3b585910b2a 0x16843b6854d0a9e 0x5c296801d00b6 0x1e63b98771064a))))))) (q (q (q (q (q (q (w 0x1a5c30d8ca9042d 0x5f4595824f00f2 0x159c3b48731167a 0x16542d981510456) (w 0x16443b987710b42 0x7400b852d00b6 0x15342a7854b0ed6 0x7340e083250eda)) (q (w 0x1814654830280f3 0x339c2bb86970c36 0x128c03c89b304b2 0x16842ca85b30ede) (w 0x74115805b0b22 0x1dac2b380170a5a 0x15342a5854f0ed2 0x1db43b88773064a))) (q (q (w 0x15841924017880e 0x1d8a00ec0170eda 0x4e43b4876f0e66 0x1dc43b98b8512fe) (w 0xf3c3af84070eda 0x1e6510876880b7 0x237c28484a100ee 0x1d8c1ca83c90c82)) (q (w 0xf54546876b079e 0x16c2ad852d0ee6 0x1dc45c984470ec2 0x101c3af87e1003a) (w 0x24e400b876d0886 0x2e4c1ea8409151a 0x1f843b687730042 0x16e203875f002e)))) (q (q (q (w 0x128c2ba87fb0d2d 0x1dac1f080fd0b22 0x27942398a5b0b92 0xef456984070042) (w 0xf7c159876f07b6 0x1de3b887730eda 0x72c1e488370a1d 0x33b43b584a3072a)) (q (w 0x8343b687730e8a 0x28418b814a8143 0x1ccc3b0844f0b9e 0x1da425580770ec6) (w 0xacc1de876f170a 0x7402d83df07b6 0x1db43b884430ee6 0x101c3af87e1079e))) (q (q (w 0x1e200ec017070a 0x110c296855b1386 0x1d8c3b584470ec2 0x1f841ea8a8d1272) (w 0x10442c2876f0042 0x5c3af8b930812 0x1dcc3b884070eda 0x101c00b8b930d16)) (q (w 0x16e3b687730ebe 0x2a3402d85f10951 0x74654805b87aa 0x1d7c00b876d0ee6) (w 0x16c3b9401d880e 0x1db400b84070ebe 0x8f45c78b2a80b7 0x1db43b88773046e))))) (q (q (q (q (w 0x1e4408856a80f3 0x153c02d83db077a 0x1f841c2801d0ace 0x1db4203875f002e) (w 0x86200bc7730ee2 0x153425b401d906a 0x9843be405b89d2 0x28626584a880f3)) (q (w 0x24e2066c0cd0731 0x239a0a5c53d0a62 0x16dc3b485910946 0x14b41a98401123a) (w 0x21ec256876f0ed6 0x2c1c68771002e 0x1dcc298853d074a 0x73600b85b682a3))) (q (q (w 0x153c2b38ca900ed 0x12ac3b485710ad6 0x29442e78cc303fe 0x5c43d8351090e) (w 0x16da159c7730ee2 0x2e5c1fe43038b8a 0xcf62e4859f064b 0x5c3b983eb10ad)) (q (w 0x8442ee43618ee2 0x148c6a183b5076e 0x8463b887730a96 0x19121bac35f09b9) (w 0x11cc562838d01fa 0xe7625b89788733 0x1db4010807b18d5 0xea65508570874b)))) (q (q (q (w 0xeea0a6c14d03cd 0x13d41d48249049e 0x101c243848506ba 0x5c3b687710ebe) (w 0x19c1d441e78ee6 0x121c242835d09ea 0x1db43b8875f080e 0x19e0f38773002e)) (q (w 0x92651983e30e89 0x179c48084510dc1 0x30c07f88b111e6 0x342430986150c32) (w 0x840e5880b0d1a 0x72e25183a5002e 0x1d1417b841d05f5 0xad412482cb0396))) (q (q (w 0x7dc53085910b7a 0x128c033816d0606 0x842b389310ed2 0x1dac3b78489074a) (w 0xea4115887b1042 0x121c242835d09ea 0x1db43b8875f080e 0x1dcc0f386ad002e)) (q (w 0x153c5508b0680cf 0x12141ae84f500ce 0x1db43af8407090e 0x19e3b98771002e) (w 0x30c068880f0ec1 0xad4010817d107e 0x3320e5c771188e 0x168c3c440cd86c6)))))) (q (q (q (q (q (w 0x10fc21b80c307c2 0xb2c36180cd0ec2 0x159c25181cb0e62 0x2e143b5854f0ed2) (w 0x1dbc01086350ad6 0x311c1be877310f6 0xf5c35685b70b22 0x1dc43b684f5079e)) (q (w 0x15842ea40cd802e 0x19c2db85c1019a 0x101c3af835d09ea 0x5c0108487090a) (w 0x19e3b987710eda 0xd4c1cb88291419 0x19c3b9802106a2 0x72e3b680170ee2))) (q (q (w 0x167c29f82b306b9 0x47451585b71656 0x1dcc03388410042 0x1db400b87711aba) (w 0x12ac09c807683cf 0x79c27485630ed2 0x1db40e5839914c6 0x8408e83a50ee2)) (q (w 0xf3c3b980671082 0x25ec2ca88e280ef 0xe343b48aa508e6 0x180441983c91616) (w 0xf3c03b87311506 0x1dc43b680170042 0x106c0338773074a 0x208429e81a280ef)))) (q (q (q (w 0x25ec38584e9132e 0x108c4e383cc8273 0x17fc300864d1066 0x248a0d1ca8301a2) (w 0x11cc562838d01fa 0x14c46464249823a 0x19d46838476849f 0x128c1e884c3071a)) (q (w 0x1dbc255824f0ed6 0x79c272824914c6 0xd8c0d187310396 0x106c03b81390ed2) (w 0xe943b8876d002e 0x19c4208021023a 0xc5413f40778ee6 0x173c46c85b11656))) (q (q (w 0x298c1ae853d142e 0x79c2748bad07e2 0x35740338841023a 0x1dc43b68adf002e) (w 0x15c209cc7730042 0x14fc2e781ff019a 0x4e427a8a2b1656 0x1dc43b680171aba)) (q (w 0x1dc3b080670ee6 0xd7c1c683cc819b 0x30c07e843f08ee 0x18144198137026a) (w 0x2caa09cc6970d26 0x5c3b98a53124e 0x128c67b876a8347 0x15d425089310ed2))))) (q (q (q (q (w 0x72e3b687730042 0x17342dd82910345 0x242a0d1c0170ee6 0x24c459587691486) (w 0x5c3b98021062a 0x15e20f3c7710eda 0x18e2124c93d1392 0x15d416c83e111a6)) (q (w 0x1d1418a81e71656 0x1cc415a824904c2 0x5c1d28139019a 0x1dbc2d085910042) (w 0x1dc3b081a30b2a 0x3363b8877300ce 0x93c1f08aef0ed5 0x13d45d687690956))) (q (q (w 0x4743b685bd0132 0x5c1d281391082 0x16543b785910042 0x19c03b87610346) (w 0x72a0f3c7710ee6 0x52c1ae83e102a2 0x16c406685cf0a7a 0x167c2ca876f03ce)) (q (w 0x1d8409c81a30b22 0x1dc43b6801700ee 0x2104010811d074a 0x1cc2033c77300ce) (w 0x5c6ae83a51506 0x1daa03bc7710eda 0xf3c4108763072a 0x18044198b0b079a)))) (q (q (q (w 0xe943b9836300ee 0x1dc43b684f700ce 0x25c452184ac80ef 0x33627b887b0a9a) (w 0x3343b080770ed1 0x1dcc00b876d0ee2 0x4dc43e83cc80ef 0x1cc43b580cb072a)) (q (w 0x2ac361835f0ec6 0x249c2de859f05b2 0xe9401080771486 0x13dc43d8d5d00ce) (w 0x1dcc3b880170eda 0x3360d28b2a80ef 0x3343b98795154d 0x33603b876d0ee6))) (q (q (w 0x143c1d587df0645 0x23cc1b3810b0a12 0x19a449184a311be 0x1dbc2fe85ff19c2) (w 0xe541b08c750212 0x28bc3b584a90e8a 0x1dcc0b68795139a 0x3340338763074a)) (q (w 0x1db4274876909ca 0xcf44b4410b8ee2 0xe5425183d10ec2 0x1dbc25582110ed6) (w 0x42c595853f12fe 0x139427a84e90ed2 0x1db400b87730042 0x1d7c03b83a50ee2)))))))) (q (q (q (q (q (q (w 0x1b72085c0670ec6 0x1d82080c7630202 0x1184055c3e70156 0x1d8c010892306be) (w 0x5c085887b0ede 0x17f443787730ee2 0x19c0668101026a 0x28943b540cd874a)) (q (w 0x167c066838d072a 0x1db43b9853f0b92 0x33603387630ee2 0x1d1415a82610e39) (w 0x28bc2df86c30e62 0x2cac3ca82d11456 0x42c43d876f019a 0xe943b880170ee6))) (q (q (w 0x7343b840cd80ee 0x149c44d85b48217 0x152c22f85cb071a 0x17f43b5886f0a62) (w 0xfbc08081350cd2 0x5c3b9810b09ea 0x101c1d287710eda 0x11f403387630ebe)) (q (w 0x19a43b5410b819a 0xfbc1ae810104a6 0x1d7c20383a50eda 0x167c23e80670ec6) (w 0x42c2d08b2b019a 0x40603b87730ee2 0x12841c680ab12a5 0x2d4c10889d51906)))) (q (q (q (w 0x1d8c00b80210a96 0x167c2c8847d00ce 0x168459580cd0b82 0x42c2ca876f00ee) (w 0x1dc408084f50ee6 0x2dac1d440ab8eda 0x254c1f38761140e 0x8449887690946)) (q (w 0x2cac2e28591002e 0x13d43b780770b42 0x42c2ca876d0202 0x3f41ca87710ee6) (w 0x1dac33481090e8a 0xe94066847d0156 0x1d2a00bc0670ec6 0x2dda010c6e3012e))) (q (q (w 0x392033c5310fe6 0xbda03bc523076a 0x2b8c1134097862e 0xa2c2c440ab8ba6) (w 0xb0461140cd852a 0x40466483348203 0x14c041410b983a 0x42a08ec88f0306)) (q (w 0x15ba085c1710612 0x116a09cc4ed0a9a 0x8cc590414b948e 0x349a0a8c1d30616) (w 0x6422a41a3859e 0x16dc2f085bc834b 0x73651c82228397 0x79e112848b0445))))) (q (q (q (q (w 0x9f2108c07b0cf5 0x2cfc2eb42498162 0x94e26785bc849f 0x172a148c16d1931) (w 0x2692159c311129a 0x1c5c04c42cb929a 0x14c438242d1934a 0xb666448b37114e)) (q (w 0xbe42c78b051879 0x11ac05783fe8607 0x7e455c40af8816 0xb3616688668647) (w 0x1d0a19ec06b0269 0x129c5594361802a 0x32c0be82bc86cf 0x305c5d78016872f))) (q (q (w 0x60c3d982f7054a 0x319c5e68016854b 0x1ecc15281d30436 0xc54117421b8306) (w 0x86e0c1821b0622 0x1f6a152c30b002d 0x1f521ccc017058a 0x307c625421b8436)) (q (w 0x5c1878398874b 0x86c4be87d28733 0xea61d684b48437 0x8ba10dc21b002d) (w 0xeae3e982bf0592 0xeac0e9839905ed 0x1f6a1ccc21b054e 0x2c5c00b43ab861e)))) (q (q (q (w 0x1ecc3c380510442 0x19aa1d6c2fb05ee 0x8ba06ec0dd01be 0x60c5f483a5052a) (w 0x1e1c56a866b055a 0xe643e98c1d0436 0x30941778220874b 0xab41338c17162e)) (q (w 0xe94002802f0052 0x86c3d98787183a 0xbe00b87d30732 0x77400b89ef0fa9) (w 0xe6415682f1005e 0x77400583ac8437 0xab4133802f0436 0x2534117421b8732))) (q (q (w 0x60c3b68c1d17d2 0x1f4c01781dd0436 0x58412a402f8732 0x171c2a3416382c6) (w 0x1bfc3e9421b840e 0x223212ac0170fb6 0x50a1ccc1670a7e 0xaec08543a58912)) (q (w 0x74c185882c8217 0xeb62e98c1d0466 0xcec19f85090f01 0xf41c2809a867f) (w 0x1d1c5ab403d86ba 0x9f2089c00b0226 0xbe461c81e91742 0x6dc410438585f6)))))) (q (q (w 0x70436243b198f6 0x8940d587fc8777 0x2f621e2c1df0aa6 0x110454143d180aa) (w 0x1f8427343d581a2 0x39c67587d487bb 0x2e043ea43e39126 0x30c4600808087cb)) (w 0x299460e830b03ee 0x224c014826701ce 0x3eb854e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9924645567924050935814),(3,1026919682631073927),(6,1026919682631073931),(8,616567288468500581928517689496),(10,139104932995265),(11,192),(12,14966702233),(14,1508731716511252494),(16,1288149352678916118),(22,1071983720074961031),(23,131953946189999),(27,133605495619799),(28,8043627195683594010770),(29,76473745663680668939722921),(30,37887399687702333822171507468845301900),(31,31133049948863736691679246),(34,39549279527957141547062042993867686055),(41,1071953480082833547),(43,1139544311555834051),(45,136905372786883),(51,626470506440742850863264497852),(55,1504258905759424519),(59,8781713157805590659281),(60,284752808613771781502900035606),(62,8781492448434943303819),(63,864787345924284551),(66,11678122127),(67,117659959230615),(71,1139543209829400749),(75,1139513522008703133),(76,1121528813870317752),(80,131407344902371),(83,842274297670353043),(85,68916999835184433292689550),(87,121510397894811),(89,117659959230487),(90,2353044271366085089298874074783786),(91,569519521608706322432867762370),(92,76473745668169972097417368),(93,76473450479737343095160976),(96,710635920009830720334532567054),(102,133604757184693),(105,8781474434036232544391),(106,9187519004481060266153),(108,136905439584370),(110,1080982120351064202),(114,8781713157805590659276),(115,1026919683100868776),(118,1139544860908789941),(119,166579971268622),(122,8117544776917985763467),(123,2332742054721878671294220227502127),(128,869298094457872553),(129,396364600662245401),(133,869297544702107823),(134,626472622171607642005485142204),(137,8634076146022420430995),(139,8412544060560386654376),(141,1139547611231748280),(142,589317796122938477440385810566),(145,68916999808165584643080207),(147,968375087236587571),(148,62871116281940435107168392),(150,1139547609688113333),(152,157240564826126),(156,1085494517749383337),(157,1360181098864492558),(165,8634058113479887765518),(166,599233709365912283562754015403),(168,8781523983528879317165),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,1288079524898250777),(175,1135013221654552744),(176,873791246241448070),(177,594269858843580798572375916678),(178,873797843311214726),(185,1026919682631073959),(191,616566985831226315848868618414),(192,39549238965611698111415454535896195094),(194,8892357570357997478059),(201,1121528812863496361),(202,1121515068766822581),(203,819750800968704134),(204,1035927981531660455),(205,1035923583082487942),(206,1035927981128999046),(208,1121529364297031849),(209,1121529913448865973),(210,8228225255655572308142),(211,1139543212648317098),(215,9335174024610325127337),(225,71032620132100024831377546),(228,8929264569304701395113),(229,75264192533143952200892568),(230,42041886288400677170076260665316991146),(232,76473745663674068514472104),(240,1062978716488294539),(242,837765199746654346),(243,71939572589096243238879400),(244,1053937981860438154),(245,1053944578930204810),(246,100953939833753197487767566),(248,8892402629997260775591),(249,9298244509318174343337),(250,9335137998015349399721),(256,66498041350774506225090708),(263,1121523315976298665),(264,26391433527318),(269,130307833176253),(279,131953476337832),(282,8781492448434943303822),(285,8781474434036165386382),(289,1085494517279613073),(292,1089987120515678387),(295,5132063721130307070606631761248429),(297,9187519005030346064039),(298,16644980909),(299,8855504605810728960144),(301,136354073100315),(303,16376553667),(308,828762948898177171),(314,1094498968694874259),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,599232499111769452597506064552),(320,4243142982560129671197),(328,9335174029561348718773),(331,1139540460714565787),(333,8228225254555255160983),(338,12685107373),(340,75264524628587072376348825),(345,1139540460647653546),(348,4243161012903637893145),(350,252231818252861462),(357,75264524642088524738633898),(358,8892199941622327533721),(360,76171514204273961841655988),(364,76473450263543670596026540),(366,1116998273120780440),(368,1116994424628682904),(369,29058318350),(377,626468692609219500911581560987),(382,8965946382771606093992),(385,601707171555927807610074914994),(387,102266997989527),(401,1085496717980704941),(402,599232500440088166436014022856),(403,121510666264714),(411,31131869222130632009891854),(414,19194306586),(415,199027308986435),(420,73450656252294015177212082),(422,8781690607368437637255),(426,1139547609419407541),(432,1121528811319902262),(434,9298194889448259706905),(435,73450914551757489952866442),(439,126458200129735),(440,117661167575174),(441,126457260597382),(442,8781695141208056717351),(443,13283268078368901627942),(444,42041805158762564794876508823872733340),(445,1360182748199043086),(448,1094502817254269082),(449,7416487435122425118868),(450,338961451346688952250744900070121839673482),(453,76473745663671322218782898),(455,616566986126356214876519014573),(456,76472970675220451356410024),(457,8892402627794412347534),(459,3800281511003024474137),(460,76473708761184222754242733),(462,8781695141208057888968),(464,1117015313335664729),(465,119860459298954),(466,1139532216457691280),(467,128657491845258),(468,4021728006630990479394),(469,136352395403451),(470,8228117154419162079405),(472,1139543212648169641),(473,564566551492587887194153386129),(476,1071985919098724522),(477,6309146801864008130574),(480,130302598029450),(482,1058448728514699406),(483,1504261105521393734),(488,119860794843279),(490,391858252256043022),(492,1121529912375287977),(494,72846562308902719162171568),(495,14295900304),(497,5111783769877125087561877783150762),(498,1080970025991864496),(500,1085498363892015185),(501,616552477134822323474190753935),(503,9335079443521531822237),(512,1089988771796639890),(513,1089990970819895442),(514,9335137996364538454189),(521,15973335193),(524,8929246551057766998185),(527,12618090910408166268950),(534,14564253847),(537,76472601740338977031028882),(548,8412692696941886718105),(550,3481903),(557,70730204065627242857185294),(567,9187577560622870315190),(568,616567590478459443214514765992),(583,5050919227134030554134161994924200),(585,589328978649876424612765630598),(586,9335110969269954388122),(590,157234122432526),(594,616566079062971041391935086764),(596,15705358563),(597,16242229475),(598,16242262243),(599,5111783787106347402141422176354478),(600,29922832695026112912244742),(603,130857454854339),(611,13208337187767973240879),(617,596759038619039029267589882026),(618,549710667370013843014144147608),(623,626472924439766858985140256938),(638,1080992019110232232),(639,74962293209714411527602344),(640,1117024664621220008),(641,12766227891575069573179),(650,9335174031210683580598),(653,8929309627844050870438),(654,626472924439766858985140256943),(656,9039733359066577502255),(663,1080983771698585683),(669,8781708637711677890730),(674,1080994218401956012),(676,1135039063399170220),(691,1425454),(709,1094498969097773234),(713,9334975834338937225364),(723,9335169527061702738093),(724,1117027414004367540),(725,9298262511619103187123),(726,1135043461982617780),(747,8929070911222122463402),(748,34758831188952051322503190),(749,14499591230488700059682),(751,13318846477486608433158),(753,3449143),(754,138552827641945),(755,3514655),(756,3547451),(757,106114953126033),(758,8929075414271926919334),(759,75264524651099022461124785),(761,1071983720276607150),(762,3514641),(764,1040455773166362759),(769,1121530462063755417),(770,3547423),(771,2028404384168011861222355525255174),(772,14647165183078376472610),(773,1117021362125758507),(774,8892402596457726746766),(775,8228094636420488282251),(776,1094501718413795543),(779,69823878667341090608521391),(781,3547439),(784,16624574910307145563291670),(787,3547447),(788,1121515066753458342),(789,2744635),(794,1139543212648112304),(795,1139544861982597307),(798,1035908187906162790),(799,8929296117045101379750),(801,515041091276092816812334497928),(802,43985431379982),(803,3514703),(805,3514715),(806,3449175),(808,3514711),(810,8929061902373466005673),(811,481935743770910734),(813,121510666248348),(816,3800277003555106373649),(818,3514721),(820,481935743770640398),(821,131951194357894),(822,481935743770910742),(823,106114683740217),(824,3481959),(828,75264635336085756714516649),(829,216198623455789070),(830,72846340961487379959759016),(831,2973999),(833,8412557569709195894923),(836,69521204589670402100478086),(838,216198623455789073),(844,9335151511563211866289),(845,136349240868998),(846,2029353540382831616014),(847,9334921798841869369497),(848,16040878255),(849,414381198463688726),(850,3449203),(852,9335169514413695025309),(856,5050916750347700439603999193563305),(858,117657945169943),(862,684627416971264024),(863,55011732994507992415272974),(866,2951812344557387202574),(867,74958713888260242087993386),(874,157233854144537),(875,117657945956491),(877,1121528813870252208),(882,9335137999663073304749),(883,579421830598381365356782805006),(888,819735405792378934),(889,1117019163639275559),(892,1558304301049856059),(893,626472924476808980763803721880),(894,34759975017706603029930001),(895,1139543762806513837),(896,1085498366912733360),(897,1932094271880814609),(900,599232500034115663481835536518),(903,6775072596552106299562173097435150),(904,1932094823784398907),(905,138550546104488),(906,76473487314676498885468317),(909,8929282592500579123370),(910,252231819058159630),(911,1139544312226742453),(912,1288161447038353455),(913,16241926258),(914,76473450479738993033724076),(916,1139531114798727325),(918,8966144560948835467414),(922,1094495120404390089),(924,9335110969819709972653),(927,183623408468015),(932,1396163716999208998),(934,1288061932712206361),(935,8781447412438468468878),(936,9335124487216131694765),(939,599234314308446429700265689244),(954,589324142983486947894005784722),(955,138548264124550),(956,1121502422369714342),(957,40213893506052533673600847528141873290),(959,1540287703315832914),(961,1121523315305357481),(969,1117025211692515505),(971,119857236893723),(973,1121496924475957398),(976,4908912643605091443856000754811030),(977,869292046204240024),(979,26391433494550),(982,97309933486102),(983,5132066197314093011453614564507799),(990,869297544836251801),(993,19193520150),(997,28790087702),(1006,111829918476942290041921591),(1009,1044962120432017583),(1010,2941231),(1011,157236270161942),(1012,783720353071489158),(1013,103366643605651),(1015,409875400215470105),(1017,130857723322563),(1018,614090803816416130059610947782),(1019,8966117539901095993546),(1022,1058448728514674830),(1023,11142297321521979711530),(1024,828762948495417479),(1026,1288168046524317710),(1027,101167352135703),(1030,8965991420966902775942),(1033,72846562326922064265871494),(1034,8892402629997260824749),(1035,5111783787106347393113879137878188),(1036,1094507216642916530),(1037,1139547607875928122),(1038,837771247731761298),(1039,139104596893867),(1040,1139543212648366288),(1041,216198623187353614),(1042,1121523864993988761),(1043,1139547611231568050),(1044,16175161566),(1045,9335137999664885547210),(1049,3481935),(1051,2974031),(1053,3416379),(1054,2580767),(1056,16980418780),(1059,2547999),(1060,1292563332980850710),(1062,589328374592813001318297878667),(1063,9335079443522806939842),(1064,1121530459983323305),(1066,130857387450534),(1067,1139547611231617208),(1068,16980418748),(1069,869297544769192109),(1070,1139516821147631770),(1071,103366643826827),(1073,1080990366620311591),(1074,1062978718233223343),(1075,1085473625686343855),(1076,18136064262251954405949466),(1077,18136064257745605194104854),(1078,1139547611231699122),(1079,3416411),(1080,138555177115879),(1081,138555177115750),(1082,15503966383),(1083,138551418560687),(1084,138551418560558),(1085,1139547611231748312),(1088,1085494517078286505),(1089,43985162911758),(1091,138553096355867),(1092,72542670466868099532832925),(1093,2170465435547780508135207559380998),(1096,869297544702107818),(1097,16711983288),(1099,1085498366644265136),(1101,1071985917487980717),(1102,1418697662014439474),(1103,986391133134454928),(1104,138555110088899),(1105,103366643761203),(1106,1135037413930401964),(1107,102816753819802),(1108,16624574905800796888285198),(1111,133605831123122),(1112,3416435),(1113,35063092001903540909523014),(1114,71939720181062681064751242),(1115,131953878859803),(1116,32340979549720044529565710),(1117,76171218835662161023672476),(1118,1080963428250927248),(1119,1071985919098314891),(1120,1071985919098216587),(1123,4929214851785857893864218459160710),(1124,139102985822269),(1125,1139544862318485724),(1127,139102986346675),(1128,211692274780913678),(1130,3481963),(1132,139104060407989),(1133,1071960626908471438),(1134,11585073225236054728730),(1135,3416427),(1137,1103514963975757970),(1138,1085473625686335657),(1140,1085497268072218825),(1141,138553096110173),(1143,1139544860908855483),(1144,1094495120404332698),(1145,3449191),(1147,8412710712439907877058),(1149,252231818856939545),(1150,122608432824476),(1151,8412692695292619317442),(1153,157233317101585),(1155,9298280542513911234761),(1160,1058442130840731787),(1161,8486326530506415587462),(1163,136905573728361),(1164,8966176068551893532811),(1165,869297544030929050),(1166,1085494518957662409),(1167,133605831155925),(1168,981886983817609243),(1170,1121530462063894697),(1171,136905573990569),(1172,851278746333962378),(1174,1094498968359362743),(1175,1135035761440448555),(1176,16175128798),(1177,1071983718934585510),(1178,1292566082363932698),(1179,3210003717241516040217),(1180,8634076146574324023500),(1181,20871036942),(1182,252231819058135054),(1183,76171219038350535755956428),(1184,8892402629997260972201),(1185,109413823348873),(1187,190222692999197),(1188,16644890846),(1189,596759038582087010818897346733),(1190,134702725243050),(1191,157234122432534),(1192,47833453641753),(1194,9335124487216131956941),(1195,1099011914909311159),(1196,391843957598208026),(1197,23018520590),(1198,616566985831122729758635704488),(1199,396364600662482970),(1200,1085494518957400233),(1201,13208337187768711438383),(1202,391857152744415249),(1204,69521425955105635693035714),(1206,157236001693722),(1207,869295345343209638),(1208,9187550532427432263849),(1209,8633945524040772264110),(1210,15772475614),(1211,1396163716999209010),(1213,1121530463808970968),(1215,1139547611231781084),(1216,57495480083643952121185144608332931098),(1217,11585037213481465954351),(1218,9187577558973266985127),(1219,623997044361407791257462661287),(1220,1558296054712582203),(1221,9335052420824926757018),(1222,9298276039463033012434),(1223,43985162944529),(1226,1504258906229702730),(1229,101167352135815),(1230,1121530462130938039),(1231,5132066196407620016681475903127746),(1232,9187573055923462799573),(1234,1121530463808970936),(1235,869298094524981421),(1236,1080992565912002603),(1238,43985431379985),(1240,1139540462862344379),(1241,8486331036855090684078),(1245,9187568552321285021865),(1246,71938244396500788295458962),(1247,101167351095319),(1248,9187573055923462774873),(1253,8892402629447505019053),(1254,1139543212648267957),(1255,9335169527061703000269),(1256,1139540462862213293),(1257,9187550532427432255689),(1258,1085498367919333575),(1259,1085498367919333552),(1262,1139544311555875029),(1263,1139544311555596466),(1265,8892402600856377434251),(1266,1085496717980950733),(1267,15973703895),(1268,626467483757195877473953833154),(1270,1071983720075436198),(1271,1139516821147566234),(1272,8929066404872709161106),(1273,1139543212648243401),(1274,1396214294534086678),(1275,1139544311555645621),(1277,1058449279075721355),(1278,344407132515148118647215148768832901570774),(1279,70729097265498520244568235),(1280,9298240007917838819515),(1281,1139539910891774106),(1282,1058452027854921882),(1284,9298244509318174679241),(1288,8892353066758370107560),(1289,1121502422705299632),(1290,71939646596776408078729384),(1292,599232499111764944048062873734),(1293,75264524673627466696597649),(1294,9187505488733838868674),(1295,1121529912375124149),(1297,9187505488733100589209),(1299,76473302905787504613982402),(1300,1121523865061171353),(1301,1139547610493149365),(1302,1139539913106481325),(1303,1139547609687875765),(1304,1139544861915488429),(1305,8929070911221921120426),(1306,1090000867967975594),(1308,76473745663680668939780263),(1309,1135041812513849533),(1310,69520355917831526730317998),(1311,1121523865061089449),(1312,1121523315305275561),(1318,1139535513248047272),(1319,626472924476854024459007885506),(1322,157233853972505),(1326,1094478076094898330),(1327,1121529911972421813),(1328,1139544862318100653),(1330,869297544769175725),(1331,73450729886136926427529384),(1332,9187573052624927908041),(1333,76473745663680668939780273),(1334,1071984816164249742),(1335,19194404878),(1336,119857237680263),(1337,9335174029561080512725),(1338,9187564044322335940742),(1339,1058449279075868826),(1340,76471679376112044857458838),(1341,8892389112049942503569),(1344,1139516821147631786),(1345,157236001693710),(1346,1085473625216540847),(1347,1026942225639629000),(1349,1121529913046393045),(1351,1288079527045980215),(1352,851282596369686674),(1353,1085497268072095913),(1356,12618090910408166268998),(1358,11437373169657520111641),(1359,76171219038350535688724649),(1361,1139547609419415733),(1364,8781695141208057569449),(1365,1094478076094881962),(1368,76472970648196653763477643),(1369,8670987650769452613770),(1370,139102986313901),(1373,1121529913046163637),(1374,103366643761299),(1377,157236269916174),(1379,9187564043225643098295),(1380,1896072624640639014),(1382,1103514961828012178),(1384,26391433527322),(1385,114912589840528),(1387,8966135548799832473746),(1389,1094498968963571890),(1390,1504258906229432337),(1391,16175055023),(1392,8523269561548874842287),(1395,8892127876879786115216),(1396,71939609680754869359984774),(1398,9335151499467107565724),(1400,9335137998015349260457),(1401,1876152),(1402,76473450493232199058694301),(1403,11437499272096421175334),(1404,1139540460714762419),(1405,1085473625619234989),(1407,1085496715900305582),(1408,1139547611231699154),(1409,139101979648157),(1410,133605830647955),(1412,1121515618656845980),(1413,1504258906229702670),(1414,131954013307056),(1416,136351522848936),(1417,8855400982331596677134),(1419,564559297937638673671957897362),(1420,1085496717980688557),(1421,5132046388762307148335130596581552),(1422,71939498793112749145948328),(1423,72241435275770306198257839),(1424,71938244450550581296488618),(1426,133055739748507),(1427,76473708734137883092770989),(1428,9335169527061367193780),(1430,1085464278964977830),(1431,76171219038350535755694252),(1432,102816283992218),(1433,1139547058120138920),(1436,1071958427885191337),(1437,1071983720075149383),(1438,76473487157030168680571050),(1441,71937949244090909535092874),(1443,15772401839),(1446,9003105614084372316335),(1447,131955757875289),(1449,1139543212648366256),(1450,1504261105521393678),(1452,1139547611231649980),(1453,8670987648018593210506),(1454,1058473471284658342),(1455,73146948904731627220058258),(1457,1103484724587069579),(1458,9335151512113303224497),(1459,16175194339),(1460,1139547611231781052),(1462,9335151511563211866284),(1463,626471413208682846405227020459),(1464,8781708649256550097071),(1465,1071953480082710663),(1466,67404772608979124358602918),(1467,76473265980763713637466300),(1468,8228076619823022727303),(1469,1067475718978773158),(1470,71939720181063231424790694),(1471,9335137971074227364009),(1472,1139516821147680944),(1473,1121523862846480534),(1474,1121528814205984944),(1476,9335174003719671251113),(1477,1139544862318485692),(1478,1121530463204679849),(1481,8892357580805304238225),(1484,13355929156955920621615),(1485,626470506440747354461885137072),(1486,1103507265045233832),(1487,497712046973484638866670493838),(1488,9187347846252058771629),(1489,136353804386393),(1491,70730536080009972552138919),(1492,138554169319499),(1494,70428415494743934782554306),(1495,1139516820946280621),(1496,8929061902373466046630),(1497,76171514199768713148104873),(1498,9187478466036227449016),(1499,1044952773643403353),(1501,1753174),(1502,5132063721132262569601880192155829),(1503,1103488024195801264),(1505,9298276039463032750258),(1506,75264524673640662379733168),(1507,13208386729564038815782),(1508,74960522106096258035064984),(1509,1932076679426187289),(1510,1139516820879220912),(1511,16912613457),(1512,71939831077705953421156518),(1513,869298094457921712),(1514,1071953480082636839),(1515,1071953480081793039),(1516,119860794843274),(1517,1418666321905950745),(1518,138553297944777),(1519,9335174016363987919017),(1520,130857656164570),(1521,132507124932784),(1522,138553900851271),(1523,101167351849095),(1524,75264635363083714307678375),(1525,75264635363083714307678358),(1526,74962256325246109491724454),(1527,71939794188743396533059756),(1528,13356465085861937504303),(1529,8929296117045168758982),(1530,76171514204269011489185972),(1531,8154375214670621786268),(1533,981870491076845706),(1534,9187577545228230860983),(1535,121506437988496),(1537,616566986126275141836217876649),(1538,9187564022332975931565),(1540,8633923006042299809964),(1541,7121285486199667286183),(1542,9335137998014611202235),(1543,183623408033806),(1545,1139541010403442861),(1546,124806650757288),(1547,8412557571359201657000),(1548,1067478468093370536),(1549,8412526040113757872262),(1550,869297544769167533),(1552,76473745672675222737191064),(1553,869298094524981417),(1554,1121502422705234089),(1556,8670843516337842946223),(1558,1099011914909573335),(1559,76473413397076021429518480),(1560,68915893003520062491336849),(1562,68915671629080378624761991),(1563,76473708765672976156090523),(1564,1053939631262097546),(1568,5132063722038993922395282962063532),(1570,1139547609755197624),(1571,136903225057464),(1575,1040432681274720431),(1576,69823878640316744065187990),(1577,7121285486749288890539),(1578,73148720008353628869181578),(1579,74962256293718160435437736),(1580,1040432681274704047),(1581,16107307089),(1582,9298280542513306992820),(1583,11437499272096421175318),(1584,75264635322574957832405161),(1586,1139513522210095258),(1587,1026919682631098536),(1588,8892199934474763706503),(1589,16175054894),(1590,9335174031210683621558),(1591,76473561128674390548431036),(1593,9003105606937009897652),(1594,1288149350664855566),(1596,1085497268340654256),(1597,1139543212648169648),(1598,1089998668676251814),(1603,11585037196439035723823),(1605,1117021362932006955),(1607,71335294308874647374266543),(1609,626472924366146514227314466984),(1610,1139544311555612853),(1613,869295894897729693),(1615,1288168044376588302),(1616,6125886919503658430242193880244238),(1617,8929093428670369226921),(1618,238050374803503),(1622,66497856896844568011686036),(1623,9335151511563211907253),(1624,770141377353924622),(1625,564568062428469947000065065046),(1626,216198623187353617),(1628,599229478014840648822615654546),(1629,5111783787106347190441999697535145),(1632,42041886280970014250817021570335572137),(1633,1121528813870096557),(1634,1425423),(1635,869297544769151130),(1637,9187577548526832779416),(1638,166029410254886),(1639,170977212579878),(1640,15705055338),(1641,391843957598208047),(1643,1139547609419391129),(1644,1139544310817661106),(1646,131951059394575),(1647,76472970648195005167239307),(1649,589329584920792334981152489639),(1650,136349105905679),(1652,139104865853546),(1653,1085468127255675049),(1654,76473450479738993235148974),(1655,4908922536848503224489126426689708),(1656,76473265958251212253388978),(1657,5132046388157844247535015263961264),(1660,40047374898444427758836872034806734993),(1662,589328374371474593181169139854),(1663,1139543211641364653),(1665,66499000599488434212601996),(1666,58829979230222),(1668,216198623455821838),(1669,4462655056206179551408873255616652),(1670,1040455773703315625),(1672,1094498968694833299),(1674,13355924648408021164079),(1675,122060287959235),(1676,71335294344913888814252206),(1677,9003105606937009922230),(1678,132507124932816),(1680,75264229480686291741327529),(1682,93698687838172068329078806),(1688,1026919682966642856),(1689,1049464069583937707),(1690,108203104088588605979025455),(1695,133603750527158),(1696,130857656164554),(1697,76473450493254742402875596),(1698,12766281934770598019098),(1701,414381199000559638),(1703,3948017612971368210479),(1705,157246806949914),(1706,2312449740690701925361026809258002),(1710,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1640691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa4040805113dd 0x224c3ea8b891862 0xa41f589bb054e 0xbbc1f1402984e6) (w 0xa411c8c251702 0xa9c13383eb02ce 0x2cb411b80e68053 0x2dc2040c26719d6)) (q (w 0x543c342378aa6 0x9c40ac80170f22 0xfae4dd895c87c7 0x34c698823b0291) (w 0xaac1338b790156 0x174c1f180d717ce 0x340a069c2a71126 0x51404a83170912))) (q (q (w 0x14bc2bc40958496 0x704458872901b2 0x1ec09b867b0bfa 0x5c0a18567002a) (w 0x126211dc22b0b22 0x16e40df823b012a 0x4940a240958712 0x34c410182fb0b9e)) (q (w 0x2e020dfc3150c86 0x6fe13381bf1862 0x2e0412b82970285 0x8ee18a8015198e) (w 0x6fe00381bf0292 0x9641c48c5d012a 0x2f9c15580c304e6 0x34c449802301be)))) (q (q (q (w 0xd4c05f82a7188e 0x99c13883e301ae 0x16ac27d81be812b 0x2f9c04a85bb0b7a) (w 0x311c06988930046 0xf8c06b8353054e 0x30c444f402384ce 0x9cc1878b81070a)) (q (w 0x1f5404ac26704e2 0x224c06b80170022 0x126413980d3054e 0x39a0dfc3e301be) (w 0x1d445c08bb7036e 0x4432687d50842 0xd8c3e180170bfe 0x35c44980c304ce))) (q (q (w 0x9cc06f84ab054e 0x5c00887c0852f 0x5c0088798870b 0x37c06b8385052e) (w 0x159c2e981bf04e6 0x1b4a069c3e301a6 0x6fe2f2879f06ca 0x280c42783ef0231)) (q (w 0x305427487d5145a 0x138c63e84f1095a 0x174c449802301a6 0xa9c133827104e6) (w 0xf8c01880090556 0x1f5400880168047 0xf8c06b80df04e6 0xa5e38a814481a7))))) (q (q (q (q (w 0x11dc47185130b91 0x147c23d436588ea 0x332c2e2840105f6 0x28d21b2c365188a) (w 0xe1666585c108da 0xe142e789fd0b99 0xbc61b282f105ea 0x34c1788095052d)) (q (w 0x9c413988930baa 0x8c06f80d7054e 0x88204ac3e3041a 0x9cc3fe8b170ef6) (w 0x224c2b3826704e2 0xa9c5f380090556 0x25401183e301be 0x314c1104023802e))) (q (q (w 0x1bf43594095962e 0x1b3c3d28799169e 0x159c1f28c310e46 0x37c13980110046) (w 0x5c449809501ae 0xaac1f1800917ce 0x461388267054e 0x5a011c3b50e35)) (q (w 0x77404040d3802a 0x287451180e28103 0xb441f5801681af 0x4415588930102) (w 0x99c153827301a6 0x332c1ab899e8103 0x100a069c5af034a 0x2542b34297881a)))) (q (q (q (w 0xaac13382710052 0xa9c4498011001e 0x6405f4029802e 0x155c1f785d5025e) (w 0x224c2de8a4109f6 0x35c24680f4812b 0x1345b6859f012a 0x43c55882fb02ce)) (q (w 0x224c007800313f6 0x155c0f18a34809b 0xefc57685af18fa 0x2561ab8487076e) (w 0x16bc29b8c7d0aad 0x175404a85cd0b9e 0x10b41a883570536 0x256007800301ae))) (q (q (w 0x155c5c088fd0ba9 0x150c0738a41036e 0xa4106889304ce 0x35e15385bd0102) (w 0x15141018ba1002d 0x99c026809501ae 0x2044498029041a 0x9cc13882ab0022)) (q (w 0x348407340d7854e 0x173c06b8a2d0a6e 0x16ec2cf85bd001e 0x834133804d012a) (w 0x4404088930052 0xa9c13982710556 0x3d60f1875681af 0x43e0db8b81002d)))))) (q (q (q (q (q (w 0x1ec3e486690f49 0x11f417d80fd022a 0x2542dd85c101ea 0x13406b82ab1126) (w 0xa9c0408029041a 0x9cc008827104ce 0xbd40878ab081af 0x13404a85bd01ae)) (q (w 0xaac133827104e6 0x83415388930022 0x1f52008c0810052 0x28d2008c0110102) (w 0xc3c00b4029873e 0x4604080110faa 0x13616484f718b9 0x1341588c51130d))) (q (q (w 0x99c13980e70592 0x30143ea404d8022 0xb1412a40818fb6 0x8ec594409584e6) (w 0x25453282031862 0x5bc0b3826704e6 0x2041d680190616 0x29e400887d28103)) (q (w 0x216407382c111ca 0x2560408267061e 0x2bcc02640d78fb6 0x20404a80d7058a) (w 0x42c0c181168103 0x59402d8a00812b 0xc244b981e30fd6 0x174c08b819b1122)))) (q (q (q (w 0x35e1628af3012a 0x70401e806b11a1 0xd2c1a880a700d2 0x115407186d70286) (w 0x28f42158597061a 0x6ac62e8a3f0b72 0x35c0b481b10316 0x30c0ba899b0ace)) (q (w 0x216c04a8019055e 0xb14040877915e6 0x217c3f5866a812b 0x266c04a830f002a) (w 0x25604082c5055e 0x25442f87eb0d35 0x29e040899b055e 0x29a06bc07b11a1))) (q (q (w 0x1ee2053c0950756 0xaec58840f5812a 0x2e6c3ed410b8582 0x7f42e9878d0fa6) (w 0x42c18582f703ee 0x254053808101ea 0x174c4f380368103 0x2dd43f981ea812b)) (q (w 0x60c16080530446 0x45a053c5d30472 0x3d62e98b1d065a 0xb0432a825f16e9) (w 0xc6c07a82390306 0x3d625e831f0b86 0x1242087c53f0fa5 0x1f4c57a870119e6))))) (q (q (q (q (w 0x43c2e585cf082a 0x1e342e98233063e 0x3d4053410f8f72 0x219c3e9418b9666) (w 0x62c0808b110576 0x1f6c087c081021e 0x1f3a0cdc5670317 0xf2444d82eb0a0e)) (q (w 0x24c56980ff098a 0x1bb43e384e5079e 0x275c2b5856d0eb6 0x1ac0ba81910faa) (w 0x7e410388db0446 0x284c5d78c9b0602 0x23cc419818b058a 0x17f42ff86011076))) (q (q (w 0x8ee11980810ba6 0x174c46d806b193d 0xb145098baf1936 0x62c11d82330102) (w 0xc7c29f8cf28477 0x14fc1bc8a6084e3 0x1f6c12a831f15ea 0x12b462b42558ba6)) (q (w 0x313c314891104d6 0x62a14dc2bb0322 0xabc542828f17d6 0x3cc05c42a78576) (w 0x1f541aa85a10856 0xaec19882410316 0x3fc3ad40b9854e 0x1e7c5f286d312a2)))) (q (q (q (w 0x62c4ce80f30dda 0xc645e682a70102 0xaec05c8335052a 0x10ac4ce818a8583) (w 0x2e419a82950582 0x32e205cc2a70576 0x149c2a48357077e 0x87402a84ad0932)) (q (w 0xa6c028810f18ae 0x36c07981650c52 0xa9c0b4823b1002 0x2154570824104d2) (w 0x313c13581910ba6 0x1f5206dc2bb0172 0x22d427185190b96 0x1b5c3ba8be70062))) (q (q (w 0x5c430b808101c6 0x313c147824104d2 0x215457082a701b6 0xaec05c81910ba6) (w 0x2f74024812e8063 0x43c280829b00a2 0x37c3f1862902ca 0xc424b84350856)) (q (w 0x8fc14680db0286 0x313c30b82690482 0x2e40c8885515c2 0x5c40b485d3054e) (w 0x4fc08e40318576 0x29c07a832b16f2 0x2bcc08b81010472 0x2040cd85d3058a))))))) (q (q (q (q (q (q (w 0xc6018823b041a 0xd441ab81a5147d 0x300c15685490362 0x174c07180130152) (w 0x12616280310032 0x11541a888970a91 0x28fc2dc8bf50b2e 0x174c02482b10362)) (q (w 0x2bcc08b80310032 0x25043ea4049858a 0xb142e982b10362 0x2e660187d4814f) (w 0x12405380e30026 0x2bcc08b80190ba6 0x2e2024c2c50062 0x45c2e980490012))) (q (q (w 0x1f52024c2c515e6 0x2bcc08b8049049a 0x35743ea4049858a 0xb1457981170856) (w 0x2bfc35840a78092 0xac40d587d51766 0xc42e98049014e 0xb1457981170102)) (q (w 0x6ac01d8bb08093 0x1b3a05cc1af014f 0x1e643d286e90fde 0x145c04d8479079e) (w 0x2f9c2c1897f0782 0x13ec0de80d31252 0x50c37d8ccb04be 0x165408d86d701c6)))) (q (q (q (w 0xac45d880a90856 0x2f7c01880190ef2 0x5405c83350642 0xb140408af3022e) (w 0x22401e40d38092 0x2bcc36b814300d2 0xd2c16283350642 0x2045ef845506a2)) (q (w 0x227201ec0310032 0x26a43e482e70946 0x96406c87550f82 0xc42b3803d0f36) (w 0xcd418081af002a 0x1b9a01ec081058a 0x244c12c875500f6 0x346401e84970856))) (q (q (w 0x16442cf85c30832 0x34c0c489851472 0x2e419a83010642 0x12400a8bdf035e) (w 0x2040188567022e 0x6fa01ec2c515e6 0x9fc50d859717fa 0x1e4418e8cc30286)) (q (w 0x174c123808f066a 0xc42b381670032 0x12601e82c50102 0x85c3d287030c31) (w 0x2ec4038848902ea 0x2da42e786b30286 0x284c1158203048a 0x1243ea8755063e))))) (q (q (q (q (w 0x20401885670032 0x1f4c01ec03d058a 0x72425389608093 0x91c13882548173) (w 0x2e43e240d38fb6 0x40c49b83631916 0x116424b83a10f3a 0x3fc18080190da2)) (q (w 0x45c47283210dd6 0x1e343dc80d30216 0xc43ac87db0092 0x232a05cc03d0102) (w 0x10642cd8499012a 0x93463d87251726 0x1f6c47283210286 0x34c08581170032))) (q (q (w 0xc4040878d0f72 0x36605c8049007a 0x120c06c8d4f0f99 0xc8437580b90f52) (w 0x42c08b88e50602 0x1e343dc875901a6 0x159c01e80490fb6 0x1b1a01ec0310102)) (q (w 0x159c3ac87a91916 0x2f3400a822b04a2 0x1ec06088048093 0x2042b38cd10eb6) (w 0x12401e82bb0062 0x12601e80310102 0x2f345c5822b0a41 0xf415d85670636)))) (q (q (q (w 0x12ac5f740b98062 0x28745c1853309d2 0x5a42e9848f0856 0x30657f817102da) (w 0x1e7a069c16908e1 0x1f6406084430572 0x1eac44380d3091e 0x5a400c87db0da6)) (q (w 0x12405c803d0576 0x1eb2024c0810062 0xabc5e981750186 0x159c1478295055a) (w 0x30601e82bb0062 0x3043ed89a5037d 0x12424b82bb0ace 0x3060188019007a))) (q (q (w 0x322c46788070cf5 0x8ac12881430912 0x3045e680150172 0x20415d856700f6) (w 0xc400c803d0092 0x311424b84908093 0x173409f85371996 0x16841488c2f0b96)) (q (w 0x643e987d50636 0x12401e82bb0062 0x1aac2aa82348063 0x1ac03d80730ace) (w 0x6b44538c66807b 0xafc2cc89a48173 0x104444b84548183 0x34e2a689a50132)))))) (q (q (q (q (q (w 0x27bc467812517ed 0x305a06cc30f1502 0xac41578c1d0306 0x37e2ca869881b7) (w 0x38e497868d0d71 0x3d618f82451425 0x1eaa080c5a1195d 0x31d42fe886f08be)) (q (w 0xc6444441038f2e 0x25d44d9410f8576 0x99c15d808112e6 0x302c60d4081979a) (w 0x441568183031e 0xb144498c1d01b6 0x4600882b081b7 0xda08ec2c50ef2))) (q (q (w 0x173c52e830308d6 0x22bc49683150a7e 0xd14496416584e6 0x2cf20c5c15702b6) (w 0x153c2b7418f82da 0xd4c2cf8c6e8323 0x4600882ac8337 0x420c8c4f70321)) (q (w 0x30620d7c1890592 0xfd42c441bd897a 0x1c8c00b41bf8b36 0xc60188016843b) (w 0x1fda11ac54f13c5 0x153454f423b892e 0x99e2aa834c84ab 0x66a085c2c50215)))) (q (q (q (w 0x1554554419b86b6 0x9c60b582a884d3 0x25a213fcbe307b9 0x345c5d6429b9a2e) (w 0xaa642c8b76854f 0x300a156c39b05e5 0x2b1c0bf42b985aa 0xaee2a784d282ff)) (q (w 0x33e2160c16d05b1 0x345c05b42c986a6 0xb462c58302816f 0x66a127c315049d) (w 0x59c15c419b869e 0xb662a58d428573 0xb2215fc2bf1925 0x153425742c987ae))) (q (q (w 0x93e0b6824e85e3 0xf52179c4e9102d 0x1622181c36300e6 0xc3c17c88ef015e) (w 0xc541888c14865b 0x21604280348623 0x10da188c3110b99 0x19fc10c434d8afa)) (q (w 0x19221a9c50d069f 0x126c32b4355994a 0xd5403d83950792 0xd6e0248ade86ab) (w 0x128c0ba834f1731 0xd3e3ac87d71762 0x96456e862b05cd 0xd3c1fb85870f3a))))) (q (q (q (q (w 0xc0410d85c31272 0x14f429f810b066a 0x12a430587c50a5a 0x1f341aa87a91262) (w 0x1cac67287591052 0x1f6c5e686b706b6 0x9644b7421b8092 0x17a410c8c8702ea)) (q (w 0x1714616434f8c36 0x2b741c6879d0476 0xc041a786490792 0x1f140858b11066a) (w 0x1ea449884a90c16 0x1d6441487cd06aa 0xf4c1ad872b19ca 0x1243ed8bcd0d6e))) (q (q (w 0x173c16183a48477 0xd543d4831f011e 0xd6c39588290f9a 0x86c02487db0eb2) (w 0x1bc08285de8437 0x23cc32382eb06ee 0x184c30a86191076 0x1bac45c821904ca)) (q (w 0xc0419084a302ea 0xcd40cf87d71762 0x86c0858b110476 0x1f14386878b179a) (w 0x1f343ac860b1262 0x339402487db1052 0x1adc1e9835b0e56 0x26cc2968af880df)))) (q (q (q (w 0x237c3eb84a31732 0x8545888613192a 0xcc41998247049a 0x1f14672806f0456) (w 0x1f343ac860b0e56 0x1f6c1ad88290952 0x8c2037c0491262 0xc140bc86090c3a)) (q (w 0xbac1768219050a 0x17f4300883b089a 0x3fc03d849d1a12 0x1bc045813f0dd6) (w 0x1c343ac88290c16 0x12449887c50f6e 0x592037c35b0e56 0xc3c2d38b270952))) (q (q (w 0x494236865a820b 0x2734298810d0a46 0x25cc63284ab0a96 0x42c5888c1714ce) (w 0x1bc18788e5020a 0x1243ed893106b6 0x1be3e9878d0f72 0x12f43da80370b91)) (q (w 0x21641c84105897e 0x2f84006410b861e 0x29a006c5d30386 0x29e0b4806f058a) (w 0xb14278811b0391 0x2bcc08b410d80de 0x29a08bc06f058a 0x2da465040a7821a)))))))) (q (q (q (q (q (q (q (w 0x5b45d782030ace 0x596115806f058a 0x328a0bcc7af0561 0xb1408684a90df6) (w 0x17ac66e41c380de 0xbc5c085670102 0x70a0e4c06f058a 0x12a4651818302f2)) (q (w 0x8fc5e68c59022e 0x50403d8567168e 0x72403986b301ea 0x1bc1628af30062) (w 0x1ebc22a41798f0e 0x247c15880f30712 0x60c25488570236 0x2d1c08b810d1946))) (q (q (w 0x1bc1628af3175e 0x7263d786fa8387 0x25fc52780371995 0xe242ab81c90a22) (w 0x165442b811b0baa 0xb1457982b11762 0xa20e4c10d00de 0x2bcc50e80dd1962)) (q (w 0x30c3c3806f058a 0x3152014c4431626 0x2b423a835103ca 0x286438484550016) (w 0x155c01482af0f42 0x170c2e28a3f0baa 0x28e40c481b10b3e 0x1b3c0e48175130a)))) (q (q (q (w 0x70c2b38179058a 0x4343e087870062 0x1bc08b80a71426 0x1e6409382e88053) (w 0x263c2fe83631076 0x22dc3598c5b093a 0x284c18080290282 0x45c08680a70f82)) (q (w 0x5e4090806f058a 0x3bc0b240298eaa 0xb14014831f066a 0xa63aa817900de) (w 0x31bc6688d050f49 0xc6c15f838912ea 0x5a42d08a2b1546 0xb1457980310052))) (q (q (w 0xa60bc878700de 0x2040858a6f198d 0x6ac10b86190bce 0x2e040ba85670456) (w 0x5e40148011005e 0xdea014c06f058a 0x1f52017c22b0466 0x2fa461740298052)) (q (w 0x20603782c50b42 0xebc023800100b9 0x17d4323808d0792 0x18643d380c9018a) (w 0x7bc64d802f0ace 0xcd411581ab022e 0xf4c03980810642 0x4fc36786b30faa))))) (q (q (q (q (w 0x1ba43c28707027a 0xa403782c502ea 0xcd412b8b688003 0xc7c5d780f51762) (w 0x474162816d02ce 0x3cc0e4402f80de 0x45c2ca885704be 0xbc16282b11762)) (q (w 0x1ba2017c06f023a 0xc4014802f021e 0x18fa014c0010faa 0xafc135842d0aaa) (w 0xac43bc81691546 0x97a017c06f058a 0xbc5d881c30b2a 0xc43ea8029168e))) (q (q (w 0x1bc000811d058a 0x22944d985708003 0xb141a88c471412 0xa60378001002a) (w 0x284c59788191475 0x115421387a70456 0x3cc2dc84110052 0x30d4106817f14ea)) (q (w 0x440ba80491052 0x301402682af0186 0xb145798001002a 0x36c037401180de) (w 0xa400885668053 0xa666182f28023 0x2342017c8290001 0x1f3c49788b9137e)))) (q (q (q (w 0x543ad807b005e 0xc0400880010092 0xbe03782c51426 0xba023c07b1171) (w 0x124414402f82ea 0x10b45f9404d8002 0x17bc2a68ac70182 0x1bc16282af1366)) (q (w 0x4123824d022e 0x13945e3887280bb 0xaac17e8b83043a 0x83416287cf00ba) (w 0x1ec10b861511e6 0x54123824d022e 0x5d4115806f0002 0x4024802f1052))) (q (q (w 0x8ac12880e2805f 0xac406185ed066a 0x1bc0008015058a 0x91c12682fc80bb) (w 0x206000806f058a 0xc0464387cb0c61 0x1f3c02e80811426 0x400a875b009a)) (q (w 0x30c3bc82590022 0x1bc162802f0562 0x6000804918d6 0x4602d854d0051) (w 0x20a014c001002d 0xc1c2c4402f9726 0x17f44378d448093 0x116c3cb88eb18ea)))))) (q (q (q (q (q (w 0x17646083c4809b 0x2d6a037c8cf01cd 0x33641ae405d80ba 0x2f44029853d101a) (w 0x15ac0f9836906da 0x13b411e8881030e 0x34cc2b440538ba6 0xee429980770ada)) (q (w 0x13624b804c8103 0x23607d81410081 0x29e4ee8a8b0fb5 0x3060738cff0fa5) (w 0x9a40db8855118d 0x174c06080c5830e 0x13b40f884da8183 0x174c67f853d01ce))) (q (q (w 0xd041b4835d0fa6 0x2542e980c115d2 0x1f6c1398611014e 0x3262d7843c8183) (w 0xd141a084b704be 0x3242c240db8ba6 0x10942c085ba8193 0x2ba40a882db0192)) (q (w 0x35407385d309b2 0x9cc07080db0c22 0xecc0a140dd84ee 0x38e2d8814514ca) (w 0x38c50a81510395 0x374214842f0b0a 0x39c06d880d0d06 0x174c07080c101aa)))) (q (q (q (w 0x9dc1398611092e 0x1a0c03e81468183 0x12dc514880d00fb 0x39c22785d30032) (w 0x1f206dc61101aa 0x39c00c8c1d0ba6 0x2c0406d85b10eee 0x184406a82770b0a)) (q (w 0x54403e40db8182 0x36c1a2880d00fb 0x18442e980d501ce 0x1f206dc0c10032) (w 0x39c00c85d3001e 0x228467f87f480fb 0x1f4406834b0682 0x184404a85d301ce))) (q (q (w 0x6406280db0182 0x1f0a03ec5d30182 0x30606582591092 0x31602f8313025d) (w 0x174c27181750181 0x17e02f809a8183 0xf4c4a386ab0db2 0xd9c0f6873b079e)) (q (w 0x85c10c822b0382 0x1804437844d1066 0x32b206dc7370bfa 0x4d436c80fd0626) (w 0x1cdc01e80db1586 0x9cc04a84970182 0xf62e984e302ea 0xc4c0fd8a6f05f5))))) (q (q (q (q (w 0x304537812e8183 0x2b0c35d40c18626 0x17c35340c18182 0xf2460786bb079e) (w 0xd9c3668395128e 0x85c10c822b0382 0x1804437844d1066 0x1b2403d80c10bfa)) (q (w 0xb40018095007a 0x9413b80a7017e 0x5d4308818d01ce 0x159c2e9836d09c6) (w 0x125c03e85f90032 0xc5460985ce804b 0x10bc43884d8805b 0x25401685d30b1e))) (q (q (w 0x6c40b9802d0b5a 0x161c21784d909c6 0x2542e980250b1e 0x1f52012c611014e) (w 0x10bc26c84e910da 0x1f4a01ec5d30b1e 0x2e4c0a3405f89d6 0x150c2e786e5063e)) (q (w 0x17c1ae87f51606 0x138c26c81b102e6 0x2f0c1a2842f0ba6 0x29c04a858f007a) (w 0x1ec081403d8c22 0x17e09788eb0eb6 0xf41fd802904f1 0x32426c407d804a)))) (q (q (q (w 0x1e5c49a8c748183 0x39c27687d28193 0x52a06dc4db0b2a 0x88c2b3807b0dce) (w 0x20418081f903fe 0x164c2a18bed0b9e 0x165412c80db02ce 0x174c69f89ed06ba)) (q (w 0x18440538095092e 0xa456b80a5160a 0x1f42c2803d004a 0x1b9401788da81b7) (w 0x7c2017c0e7032e 0x14f42e7802f09da 0x36c3e9891d06ba 0x29c04a85d30b2a))) (q (q (w 0x1469f85850c22 0x1f40148ad70016 0x302017c03d004a 0x23ac02640c18ba6) (w 0x236c18e80db80d6 0x205206ec4970ba6 0x65c26887d50a82 0x24c1e140e38ba6)) (q (w 0x2dec45a808300c2 0x125c1d380950ba6 0x23ac03d804c80c3 0x181439040ef892e) (w 0xf3c03d83cb0c92 0x4bc0a481ff0252 0x10c07780630402 0x18400c85670112))))))) (q (q (q (q (q (q (w 0x7e45864061812a 0x16c4030836703ee 0xd7c07184db09d2 0x274c073835d0182) (w 0x2a4017898d01aa 0x140058b05014a 0x16140148d3f15ae 0x1844012803d00fa)) (q (w 0x9605384970ba6 0x174c00681d703cd 0x31d44908134805f 0x62c0d785ac807b) (w 0x522030c27512ae 0x28741b5807d8592 0x6400482b906ba 0x39429a800d014e))) (q (q (w 0x1f542e98be10102 0x1ec34e40c1892e 0x1bc431e86bd02fa 0xfec13b858e81ab) (w 0x35406087da81c7 0x7940e0806101c6 0x3401280a71566 0x2f8404080e50a6a)) (q (w 0x159c00c84970ba6 0xae403e40618faa 0x2b5c2d68425085e 0x39429a800d18e6) (w 0x1f54040800f06ba 0x29c00585d317c2 0x125c03081e30032 0xca402f40298052)))) (q (q (q (w 0x159c04a80011232 0x6400580bf117e 0x2040728535014e 0xe343ea849717c2) (w 0x174c014852b009e 0xae40a4402980c2 0x109421782c90fb6 0x29c007835d0032)) (q (w 0x2040728535001a 0x174c3ea849717c2 0x6cc409404f80c2 0x263450e85bd087a) (w 0x13e401480e1009e 0xc007800b06ba 0x94053801900c2 0x2040728535001a))) (q (q (w 0x125c3ea85d317c2 0x6445c98148801f 0x31cc2d682710572 0x17411e80a71a7e) (w 0x39429a800d001e 0x125c3ea8be10102 0xb1c03f40298ba6 0x33ac13a8b7502ae)) (q (w 0x60c1138001046a 0x34007823d0052 0x2f8404080e50a6a 0x1e442e987d5092e) (w 0xa6028811e801f 0x13e45a81d50451 0x17e2e98151002d 0x1f54030c5d30725))))) (q (q (q (q (w 0x16c44d3801680fb 0x17c63985ad00fa 0x674004802b11b6 0x9405385d30332) (w 0x13a015c1670062 0x2c14014404f8ba6 0x88c0fc83348053 0x174c00c82d70466)) (q (w 0x1ac0558cc480ff 0x125c4758017009a 0x306015816f001e 0x1d0c3698887072d) (w 0x91c19a82b50f8e 0xc7424b80250faa 0x31cc2d6807f0182 0x39601580a70062))) (q (q (w 0xa40fd80051a15 0x13c11982230926 0x4fc18e80e50ace 0x25424b85d300fe) (w 0xac0b3800f004a 0x29c0188c730b5a 0x2c04140298182 0x294688404f800a)) (q (w 0xa400b4083817e 0x52406281448053 0x2450d87d4817f 0x159c09780d50286) (w 0x74c0fd81d905be 0x246c1858cc70382 0x9404a85d3017e 0xa407181670062)))) (q (q (q (w 0x1eaa004c0a70106 0x48c32240839752 0x15bc2d8825e817f 0x20c05f83cf071e) (w 0x1f543ed824715f6 0x3f40b785d3002e 0x125c00780a70012 0x5a004c0290056)) (q (w 0x640e981e70466 0x174c0b380290012 0x1f6a004c031004a 0x3e00b87d50572) (w 0x2438985d30f22 0x3e2e9800e8013 0x1b42014c1411aa5 0x197c302802914aa))) (q (q (w 0x1d043ac81090df2 0x35541e34029802e 0x126c23f84811066 0x32c3f3866d0c02) (w 0x50402782248057 0x1edc01586d10032 0x1f143a0824d0eb2 0x7ac04e85d3002e)) (q (w 0xa41f08ad70016 0x106c3d487cd0ae6 0x31cc2ca8b11092e 0x2742014c0250012) (w 0x165401483990a7e 0x9404a85d318e6 0x2f7a014c0310012 0x81c073402b884a)))))) (q (q (q (q (q (w 0x2764368b5912fe 0xc463985950fa5 0xb62014c0090052 0xa43e980818102) (w 0x125c0048573020a 0xac04e40bf8ba6 0xa405f8b010a2a 0x15cc0048105012a)) (q (w 0x10944934029892e 0x2542ca8b01013a 0x125c2b98009020a 0x27603d871c8057) (w 0xa404a88ef002d 0x1d3c4de40bf8012 0x14617f811900a2 0x125c0048433002d))) (q (q (w 0x212060c02901c6 0x21611c81ab036a 0x19143d4839519d1 0x1f4c2b783cf018b) (w 0x6ec0dc803500d6 0x4fc0428335035a 0x217c07e8161002e 0x30418b85cf05f2)) (q (w 0x125c00480950ba6 0xd14015802901c6 0x2fc2c0842f0862 0x2e4c1be83da810b) (w 0xd042b5856f0a7a 0xb7459c8018817f 0x174c2e789b105de 0x35601587d28183)))) (q (q (q (w 0x41405385d3017e 0x39600484970ae6 0xbec03d80fd0189 0x2042b781e9079e) (w 0x174c5b9856701aa 0xa424b8573020a 0x161400485c30056 0x24f2040c0e5087a)) (q (w 0x41404086f10246 0x38c24b85730012 0xa4496858f04b2 0x39421e80c3056a) (w 0x183c00c80e08103 0x39421e80810006 0x6b40dd80c10b86 0x38c00480950366))) (q (q (w 0x16142c781670056 0x2060148085125a 0xac0048b810ee1 0x1f4a040c0290102) (w 0xac042c017049a 0xc3c3b840818102 0x306014802b0012 0x3560b387bd1845)) (q (w 0x38601480c1002e 0xd442a2823d112d 0x174c02e80e108ae 0xac01480a7092e) (w 0x3042e7808102ce 0x1f4a02ec0950012 0x6422b85d3112e 0x20401580a700ba))))) (q (q (q (q (w 0x2c4202ec02b010a 0x1c0b1408199fe 0x337c0168a81068a 0x39a003cd310b1e) (w 0x1e0408007156a 0x39c16f8a65002d 0xb4588408184e6 0x1e00c80070102)) (q (w 0x39c63380971965 0x173c10181e68103 0xb418a81d304e6 0xac02e80070102) (w 0x24082802901c6 0x174c2b9841b004a 0x1f6a003c095092e 0x1c04a857f0622))) (q (q (w 0x30541a3805e8013 0x29ec0a44025800e 0x112c29d83b509fa 0xb6c2dd85b9143a) (w 0x12c5ec40298ba6 0x14d4105856d0a4e 0x129c01487d5048e 0x12e41a384970ba6)) (q (w 0xbec1888273182a 0x15fc01280190012 0x252a014c095000e 0x13a422382db048e) (w 0x12a43ea897b134a 0x2401280190052 0x9cc60a83470ba6 0x254003857f0622)))) (q (q (q (w 0x1f545c287da8013 0x76c0fe8d310952 0xc4460a84b90012 0xa9404a80070afe) (w 0x10f2004c007182a 0x16241b985ad1612 0x2fec1fd835106ae 0x29c402c815b0746)) (q (w 0xbdc18583131136 0x125c2e981db094e 0x245988095005a 0x1622012c007182a) (w 0x1f52014c5b3084a 0xbdc0fe8d31170a 0xb425c80170616 0x12a404a8c150012))) (q (q (w 0xb43ed8007004a 0x1c04a8c150012 0x17f443785028013 0x10f43ad80c30042) (w 0x135c0aa806107f6 0x2ac4268267099e 0x1ac16f80290286 0x174c06e804d134e)) (q (w 0x2400084b9068e 0x1c2548c150466 0x94a010c49711d6 0x1f6c227807f05ae) (w 0x840038c150952 0x221c4d686b88043 0x8409f8083179e 0xba010c009092e))))))))) (q (q (q (q (q (q (q (q (w 0x8cc0108025894e 0x125c0008007182a 0x345465286868043 0x12843d5875b0f9e) (w 0x5f456485fe8053 0x13943e38743100a 0x1f5429a82470ad6 0x125c00085d300f6)) (q (w 0x842b38029094e 0x1c60a84a1092e 0x125c06d40218012 0x2ac267807c8057) (w 0x8cc01284a90056 0x240038c150972 0x1f52012c4970002 0xbb40e085270a6a))) (q (q (w 0x40c2fe838d1076 0x1e5c47585d3007a 0x1b02015c07b092e 0xae015872f013a) (w 0xe8c04d83510085 0xcd4102889b17b2 0x50c122800b000a 0x224014802b056a)) (q (w 0x174c01280190ace 0x9640038c15092e 0x8413c800b000a 0xa2012c0010012) (w 0x8941d185670a4e 0xccc0fd820900c6 0x4fc0978201009e 0x2b40528025063a)))) (q (q (q (w 0x174c01082790016 0x1c60a8095092e 0x10f2004c0010012 0xb7c07c836901e2) (w 0x166c254833506ba 0x14e42a182030afa 0xc7c2e785cd16b2 0xd1c04a80010012)) (q (w 0x260038c150972 0x865ac820712fd 0xf22004c009002d 0x146415d4025906e) (w 0xa62e98c790ade 0x289a015c44707b1 0x16544bf802b124a 0x1c25c8347012a))) (q (q (w 0x24ec151402b8012 0x9642c1843d0186 0xc3c2bf8c08805f 0x96c062403d91de) (w 0xf3c01e856700f6 0x7cc54980530272 0x12e404a84970952 0x2415c824d02ce)) (q (w 0x5c2e98007068e 0x18d41908066807b 0x22025c24d0762 0x3e0038347001e) (w 0x12c2cd8b930285 0x174c00783b11196 0x1c25c8347012a 0x12e01e80170012))))) (q (q (q (q (w 0x1ac026c0c90eb1 0x2d4c05d8a6d0382 0xae404a8497181a 0x4f40a085d3068e) (w 0xc04003803d0032 0x93402582d3066a 0x1d0a029c0170012 0x204c2998449005e)) (q (w 0x31a4432805102ea 0xf4402782bb165a 0x22ec1e281df00d6 0xb4c09e802900a6) (w 0x129c02580190282 0x125c2e9824d007a 0x2400384b9068e 0x1f4c014c0170002))) (q (q (w 0x16545c6402b8056 0xac25487d309e2 0xa400b8009000e 0xe2c0964007801e) (w 0x260038095119e 0xcd4250896310f1 0x139443980cd0b0a 0x287c0d18743084a)) (q (w 0x1732007c0070012 0x3a014c7db1666 0x1f9c30282cf0cea 0x1d0c369875b0196) (w 0x5a404a80290012 0x16743ed400f800e 0x3c3d5402b8b32 0x287c212844f14be)))) (q (q (q (w 0x125c01580290012 0x5c0038169012a 0x288c51440078062 0x3e068894e8013) (w 0xe2014c03f0f81 0x154193402b8fd6 0xc63cb8920805f 0x20ec62f866f11b9)) (q (w 0xe62ff85e30bfa 0x1f7201ec17518f9 0x22c441d88dd1192 0x1453889f0807f) (w 0x14614980ec8097 0x14e5c283bd0db5 0x284202ac0070ba9 0x346c2dd405984aa))) (q (q (w 0x102c235849080bb 0x20a202fc5cd0b0a 0xc245554061800e 0x39c01d8b8880c7) (w 0xee2ca832d00c6 0x1f62a580671041 0x1e203fccd1002d 0xd3448e407987ce)) (q (w 0x1c49f835d06fa 0x21ec1ae8a690a9a 0x14c50e89a112f6 0x13a402d854d17c6) (w 0x13844f480368103 0x16ea041c54d0aca 0xfcc2cb843b0092 0x32c3f34049800e)))))) (q (q (q (q (q (w 0x53c0a9850a810b 0x25e065868c812b 0x152c20940a58382 0xf61af803c814f) (w 0x77c11b80d91465 0x183457340ab8002 0x20f424e40bb844e 0x19e31a80668183)) (q (w 0x15b206cc5a50b99 0x3764eb80db8552 0x3860b381b116f9 0x2d72033c06718f5) (w 0x2aa071c1b70356 0x14b45f840ab861e 0x2874024835c81cb 0x1b4400a86ce8093))) (q (q (w 0x21d2076c6d301cf 0x3be25682df1a1a 0x312078cc4116d9 0xf3c04981430222) (w 0xb7c0dd856b0ade 0x402a832d0526 0xcd442c8151094a 0x2c8417a80fd00d6)) (q (w 0x54425287d3061e 0x316187833510b2 0x1294079c71d0e81 0x2eec12c86bf10b2) (w 0xc3c19a82b500aa 0x1ac062885d0002 0x167419640c582a2 0x2e40d682f50216)))) (q (q (q (w 0x89a05cc30f10b2 0x2c8402a80b9018a 0x2e6187833502a2 0x964062c0f30d7d) (w 0x2eec035821f05ee 0x15141a8836e81e7 0xb440b089b1006a 0x42c18782f5160a)) (q (w 0x3145dd40f593ee 0x1ce03986aa818b 0x18943288ba30841 0x2eec062807312ee) (w 0xdbc5cf80010166 0x964406803506be 0xad404380f510ba 0x2db42ca87bd0002))) (q (q (w 0x27dc08581b9035a 0x8840ee830f066a 0x42c2ca81ad01e6 0xcd415a87bd16da) (w 0x27dc2a7830f1852 0xd600085550d42 0x1f4c5ac80af1601 0x1a8401a81d31236)) (q (w 0x2e201ac30f0a9e 0xcd401a81510f7a 0xd1402b4035861e 0x2dba01ac035068e) (w 0x8cc08580630b3a 0xc3c01a82410472 0xd1c1a18236806b 0x45424c8b4680af))))) (q (q (q (q (w 0x25d2039c30f14ee 0x1cc0ac804b08ce 0x2af402b80ab0956 0x29dc0ef812505ee) (w 0xc3c00088ef16da 0x1f4a025c241006a 0x42c02582410b42 0x119c24c404b8472)) (q (w 0x2d7a028c8a700a2 0x12640a1804f0222 0x6b42b782270126 0x2b7c0288b1d0376) (w 0x1ef40ef80f10a9e 0x12c19a851d0bae 0xd418788590002 0x12c0e9818e8097))) (q (q (w 0x23ea01ac001006a 0x27b4073873d10c6 0x2164089884f0ba6 0x159c00982b5061e) (w 0x220a009c0350002 0xdf404d8c5b00f6 0x31f41af894306e2 0x4c24c85d50aae)) (q (w 0xc3c19a84ad0112 0x42b380b3000a 0x218c4544013806a 0x12e2b38cdd0e7a) (w 0x7ec0ec86ff0025 0x207c2d889b103b6 0x5b40fe8b2905ae 0xcd45af8005032e)))) (q (q (q (w 0x4187818f03ee 0x1262009c167006a 0x256439e404f99e2 0x257c01e88fa80a3) (w 0x439e80e7088a 0x13c2ea85570ace 0x76c01a86ff1776 0x2ca416b881f0b62)) (q (w 0xcd415a816d03fa 0xbd407e830f03ee 0x4e000818f0026 0x207c0fb85951791) (w 0x2f2201ec30f0002 0x44d88b5904ae 0x1bca027c167061e 0x17fc2f187491292))) (q (q (w 0x1adc0688071026e 0x2eec15a82d70e82 0xd400085670032 0x2da43e940578282) (w 0x15c5c0808f0406 0x13a02bc013061e 0x2e04047824517fe 0x15c01e891b006a)) (q (w 0x54028404f8026 0x3f40b3816d05be 0x96402782b51236 0x4c02b803d05ee) (w 0x4e0008bbb061e 0x31b428a85190075 0x42ca8b6916da 0x54009830f10b2))))))) (q (q (q (q (q (q (w 0x217412c804a8077 0x50c1bf812501c6 0x2cc00a85bd08aa 0x6dc0d98415006a) (w 0x42c5c4824b0382 0xec0008a330026 0x9f2027c5a1061e 0x13c60481e90016)) (q (w 0xc3c00085a11466 0x13e01d8013006a 0x42c5c481b310a1 0x332a028c013009e) (w 0x14602780510512 0x15e20b80a30179 0x2e22039c2cf0531 0x15c039810b0f46))) (q (q (w 0x13c02882f9024a 0x842027c013061e 0x70411585670166 0x28bc0858a331712) (w 0xc3c000803b009e 0x2e02027c013006a 0x451985d7117a 0x178c6924051861e)) (q (w 0x4dc46885ff0382 0x1ce03d805782fa 0x21e2ce826f0659 0x1b52044c0010165) (w 0xd8c21086530c0a 0x13c5d185670f8a 0x28e04480351776 0xc3c05180730d95)))) (q (q (q (w 0x22604480350ace 0x224051c04f0e81 0x405140898002 0x2bc40c08c088147) (w 0x6ec3e980ab8a9a 0x92c19a82b5035a 0x13c3e940af861e 0x94416083348173)) (q (w 0x2cc057810b0172 0xd41878bbb1746 0x224000804f0026 0x1bf43d440af8146) (w 0x1c44ad40b98d6e 0x2e436486a7083e 0x2eec0a185670d52 0x13c5d180af006a))) (q (q (w 0x2aa057c087043a 0x13b419a82b5035a 0x2eec057810b049a 0x28c0098035061e) (w 0x2cc0278ba30112 0x13e02787d30002 0x22602780350825 0x4519803b0fa5)) (q (w 0x5045c08035117a 0x13c18780130d3e 0xec0e08ad08077 0x2e0411580350ace) (w 0x3f402780130d3e 0x302417a82b28077 0x9342a5855d0216 0x22401d80a3861e))))) (q (q (q (q (w 0xd4009869f1702 0x344108403b809e 0x34439e40898d56 0x159c00080890d1a) (w 0x2264f781c10456 0x196c074840f0119 0x30e40a680030922 0xa3431b8b8b0a7a)) (q (w 0x1bc043828f04da 0x2174044824d030a 0x50400c803b13de 0x13c09e869f1702) (w 0xc3c42c80350026 0x26a2001c0011776 0x4e2b38c8b002a 0x1a3435b80150d65))) (q (q (w 0x24ba01dc5670026 0x4e10680170026 0x1cf435980750051 0x98c12e888a8053) (w 0xa8414f817702f6 0x17c050887a809f 0x97c1df8125143a 0x1542ca8b6916b2)) (q (w 0x27bc14888591466 0x1f543e9830f0006 0x70402fc0170002 0xc340a140878026) (w 0x70438e825905ee 0x1c404580170026 0x2ffc037408981d6 0x2a044f78b81049a)))) (q (q (q (w 0x22c0e087b90fb6 0x4c15a8afb01d6 0x2360448017010e 0x1c4c0be82cb0f8d) (w 0xcd4115824d1046 0x23400a8143061a 0x70404482b515f6 0x22c00b8013010e)) (q (w 0x1e3a044c0eb00e2 0x1cfa045c017002a 0x180441983390676 0x19dc14185da811b) (w 0x128c15181a906ee 0xbc43e3817d1a6a 0x410e84ad009e 0x1fc0e2814f041a))) (q (q (w 0x5c04380150f76 0x2b744128bba809f 0x18c3e3871309ee 0x6457d804f1262) (w 0x83400a80ed05ae 0x178c00b80870382 0x28543e2406391e6 0x15415984ad0aca)) (q (w 0x2e0412680a30216 0x96449e82b515f6 0xc54089ef00ae 0x22403187db061e) (w 0x17fc3008833011a 0x8340008071026e 0x5c00980870382 0x2e0412886b680af)))))) (q (q (q (q (q (w 0x17fc2f1829f056a 0x5412c80fd0266 0x18e00b8a8113de 0x9544d2894d0e25) (w 0x1f6c0e0817d0f8e 0x1c600b808715f6 0x1c4c256857d14bd 0x412a89a505e2)) (q (w 0x22600b8afb0fb6 0x21c0458abb009d 0x1e9a027c8f30bc6 0x67c304861d0462) (w 0x224254804f0e26 0x1c415082a30506 0x53c106801715f6 0x1eec3ed807f038a))) (q (q (w 0x21c009805700c6 0xa7a027c5e30382 0x13c15a832f1146 0x70400980170bc6) (w 0x13c2ff87c2809f 0x2bec0518b80809f 0x41b0874080af 0x22cc10e4063802e)) (q (w 0x1c4c1f0835f1576 0x10ec21f85910952 0x22427284f710e6 0x2094227860315f6) (w 0x5c36982d70032 0x9c02040718fb6 0x9e21c80fb0706 0x64013878d0891)))) (q (q (q (w 0xa34092853d0286 0x42c0378c370566 0x15c126825100aa 0x27bc5408afb1702) (w 0x5c1878859002a 0xa744238134804f 0x24c43e2817d00f6 0x9c15a85d7000e)) (q (w 0x27bc00a825901fa 0x30c038830f1502 0x13c0688bbb0196 0x70403f808700c6) (w 0x4c00b8001041a 0x9e0af80168027 0x34d2020c0ed002d 0x1d0a027c7ff0fca))) (q (q (w 0x13a02bc0170002 0x34402b4063922e 0x21c02a8bba810f 0x18c10e81a30abe) (w 0x5f430a85e30546 0x26943e380570ffe 0x1f6c38982cf051e 0x91c126822b04b2)) (q (w 0x2d942ea4089802e 0x83406580410032 0x5c00080150e82 0xa3c009807f0112) (w 0x406887408117 0x22c588408d802e 0x4c03f8089002a 0x22e00b824d048e))))) (q (q (q (q (w 0xc00b820d0075 0x1fc04482510456 0xee04580170026 0x172c2b280830a35) (w 0x153401d885500de 0x18840ba817d0f8a 0x2c440b8828f0116 0x1fc04480150e82)) (q (w 0x8ac12c80130002 0xee00b8247049a 0x1f52037c4bf1739 0x2c61c40838076) (w 0x1a641488a33159a 0x22606f80170002 0x37c044829104f5 0x83400b80010fa6))) (q (q (w 0x36a01dc0830076 0x33ba041c3510a7a 0x5c000827b049e 0x333c14e40898512) (w 0x1d042a687c502fa 0x2eea045c0170002 0x224045805519a6 0x83400080150e82)) (q (w 0xcd415a82590026 0x10ea044c03b002e 0x33c5dd8a1d000e 0x142c3438627053e) (w 0x20740588b010942 0x14b40de805f060e 0x2da442c825f077e 0xad412c859516b2)))) (q (q (q (w 0x439e807f0512 0x1f4c16b804105aa 0x32c025408b802e 0x28541b9865b027e) (w 0x10f421d85d3092e 0x207c4d885b30b62 0x42c00287eb037a 0x9f4124800309be)) (q (w 0x10404584ad04f6 0x1f4c39e82d505ae 0x4c10680010112 0x5c19a828904b2) (w 0x3fc176404b8076 0x10404e80568113 0xcd415a87db05ae 0x12c01d8259002e))) (q (q (w 0x1cb45418bba8077 0xb9c31885e70dce 0x96401d83010026 0x2a4056816b0eb2) (w 0x2a4413d8b110e82 0xc3c190831f002a 0xec14580170002 0x330c3e3404b80f6)) (q (w 0xb9445c832b02fa 0x22e02b87db0602 0x32c06880711775 0x9543e383370186) (w 0x4c1068017004e 0x15c03f803b04b2 0x1f1c12a8712813b 0x22e4045817d063a)))))))) (q (q (q (q (w 0x12c02b809d0eb6 0xc0412c801700f6 0x12e03f803b0516 0x2c042548c611829) (w 0x2a4413d80b10b2a 0x1f4c3ea830f063e 0x22e14580170002 0x12b201dc03b0096)) (q (w 0x427482f10346 0xd744e084208097 0x5d4270893306be 0x28e47d8040813b) (w 0x2a602080cb1045 0x189c326809d0e91 0x34c3438681056a 0x242858bbb0166))) (q (q (w 0x12b4029852d0102 0x17cc2b5856f0942 0xbc402d804b00b2 0x5c000854d09d2) (w 0x1f1c0be80d68097 0x4c03f87db0096 0x15c02080cb041a 0x3fc49a874c80b3)) (q (w 0xc2418c875b0dda 0x2061808057002e 0x1d6a04ec331002d 0x30c5dd80ff00e2) (w 0x234454189030dda 0x179c0a0813d0d72 0x3ac03d82190c32 0x12c3e3817d00b2)))) (q (q (w 0x5c03f87db00ae 0x362025c013041a 0x14f4588835d0636 0x210400b80150a7e) (w 0x2a4c46c8b1080b3 0x1c602c8017002a 0xa055cb33002d 0x28a056c01700aa)) (w 0x28e19a82b505a6 0x2a4c3e2817d049a 0x5c00080150e82 0x15f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,139102583791803),(3,16309280983),(4,75264192587193745604616345),(6,8670974137219241312424),(7,1288077326143643677),(8,76171514199764861837574320),(9,15703859243),(10,139104932995265),(11,192),(12,14966702233),(14,1508731716511252494),(16,1139547611231649965),(17,1090000316467355818),(18,199566729756686),(19,138551150207144),(20,594280738806873782139868282927),(21,8043627195683594010775),(22,1139531664554606765),(23,121510666264719),(24,119859250954267),(26,1139528366422450351),(27,133605495619799),(28,710635919714376543991970873366),(29,15704940591),(30,76473524077542662173188248),(31,8458391268877788209022059355234330),(32,1245208),(34,39549279527957141547062042993867686055),(35,3947873480190435123238),(36,616567590220344649317176852666),(37,138554640252975),(38,74961444434278442821042190),(39,284758551638698822890219233322),(40,626470808745795557088709394576),(41,1121528813870227632),(42,16309403863),(43,2064438),(44,76473450488742894693269672),(45,136905372786883),(46,75264635376617605148655798),(47,131957100339370),(48,133606837936343),(49,41377170732345492574115432407444611114),(51,76473450493254742536847536),(55,134702188298408),(56,626470506182420864442750566568),(57,6936818001473649893398),(59,8781713157805590659281),(60,284753715345052498620337020950),(62,76473450479742294387392700),(63,1917034),(64,1135011022093238297),(65,76473450493238247580729520),(66,1288079525166899225),(67,16912146455),(68,1414162721943142429),(69,131957100355763),(70,16643710999),(71,1139543209829400749),(74,199018853261347),(75,2029358046731506491409),(76,1121528813870317752),(78,1548465),(80,131407344902371),(81,58337607564904019312107558),(82,6309034197579605418001),(83,132506923155609),(84,5608057922778642563086),(85,139104865460392),(86,139104530317499),(87,9335137998562219335727),(90,2353044271366085089298874074783786),(91,69521425977625283500105928),(93,72846562070181698247786638),(95,626470506440729340064583704752),(96,173177041035278),(100,8043483010668542902286),(102,133604757184693),(106,7121289991997915209881),(110,76473450493255290010960048),(111,76473745663680669208248497),(112,71939720392737911536476329),(113,1058472919314079913),(114,13356510187279153061935),(119,5030636815415312065675828730912920),(123,2332742054721878671294220227502127),(128,9335174029561348759733),(141,1139547611231748280),(152,157240564826126),(156,1085494517749383337),(157,1360181098864492558),(174,1288079524898250777),(201,1121528812863496361),(202,1121515068766822581),(205,1139547609620979900),(206,1035927981128999046),(208,1121529364297031849),(210,8228225255655572308142),(211,1139543212648317098),(223,1139544311086096562),(230,42041886288400677170076260665316991146),(232,76473745663674068514472104),(240,1062978716488294539),(243,71939572589096243238879400),(250,9335137998015349399721),(263,1121523315976298665),(270,1982578),(279,131953476337832),(289,1085494517279613073),(292,1089987120515678387),(299,8855504605810728960144),(307,1040428282691068039),(319,8892402621749917139120),(320,4243142982560129671197),(328,9335174029561348718773),(331,1103514964244193426),(333,8486502191785355919560),(339,8597218688323234226386),(340,9335115465721481019580),(342,76473229078273864857125019),(349,72846377850447738093035690),(350,252231818252861462),(358,8892199941622327533721),(368,1116994424628682904),(369,29058318350),(385,463918595878346769),(401,1085496717980704941),(402,599232500440088166436014022856),(403,121510666264714),(414,19194306586),(415,199027308986435),(420,73450656252294015177212082),(425,32644945066118975328665614),(426,58829979476015),(442,8781695141208056717351),(448,1094502817254269082),(455,616566986126356214876519014573),(462,8781695141208057888968),(466,1139532216457691280),(468,4021728006630990479394),(472,1139543212648169641),(477,6309146801864008130574),(495,14295900304),(500,1085498363892015185),(503,9335079443521531822237),(514,9335137996364538454189),(550,3481903),(567,9187577560622870315190),(586,9335110969269954388122),(594,616566079062971041391935086764),(596,15705358563),(597,16242229475),(598,16242262243),(600,29922832695026112912244742),(611,13208337187767973240879),(618,549710667370013843014144147608),(623,626472924439766858985140256938),(639,74962293209714411527602344),(650,9335174031210683580598),(654,626472924439766858985140256943),(691,1425454),(724,1117027414004367540),(748,34758831188952051322503190),(753,3449143),(755,3514655),(756,3547451),(761,1071983720276607150),(769,1121530462063755417),(770,3547423),(771,2028404384168011861222355525255174),(781,3547439),(787,3547447),(794,1139543212648112304),(803,3514703),(805,3514715),(806,3449175),(808,3514711),(813,121510666248348),(816,3800277003555106373649),(818,3514721),(820,481935743770640398),(824,3481959),(828,75264635336085756714516649),(829,216198623455789070),(830,72846340961487379959759016),(831,2973999),(836,69521204589670402100478086),(838,216198623455789073),(844,9335151511563211866289),(849,414381198463688726),(850,3449203),(858,117657945169943),(866,2951812344557387202574),(895,1139543762806513837),(896,1085498366912733360),(903,6775072596552106299562173097435150),(904,1932094823784398907),(905,138550546104488),(910,252231819058159630),(911,1139544312226742453),(922,1094495120404390089),(924,9335110969819709972653),(934,1288061932712206361),(959,1540287703315832914),(961,1121523315305357481),(969,1117025211692515505),(993,19193520150),(1006,111829918476942290041921591),(1013,103366643605651),(1017,130857723322563),(1023,11142297321521979711530),(1033,72846562326922064265871494),(1035,5111783787106347393113879137878188),(1037,1139547607875928122),(1039,139104596893867),(1042,1121523864993988761),(1043,1139547611231568050),(1044,16175161566),(1045,9335137999664885547210),(1049,3481935),(1053,3416379),(1056,16980418780),(1063,9335079443522806939842),(1066,130857387450534),(1068,16980418748),(1070,1139516821147631770),(1071,103366643826827),(1073,1080990366620311591),(1075,1085473625686343855),(1076,18136064262251954405949466),(1077,18136064257745605194104854),(1078,1139547611231699122),(1079,3416411),(1083,138551418560687),(1084,138551418560558),(1097,16711983288),(1099,1085498366644265136),(1101,1071985917487980717),(1111,133605831123122),(1112,3416435),(1116,32340979549720044529565710),(1125,1139544862318485724),(1128,211692274780913678),(1130,3481963),(1134,11585073225236054728730),(1135,3416427),(1140,1085497268072218825),(1143,1139544860908855483),(1144,1094495120404332698),(1145,3449191),(1147,8412710712439907877058),(1151,8412692695292619317442),(1155,9298280542513911234761),(1177,1071983718934585510),(1178,1292566082363932698),(1182,252231819058135054),(1184,8892402629997260972201),(1191,157234122432534),(1194,9335124487216131956941),(1202,391857152744415249),(1206,157236001693722),(1208,9187550532427432263849),(1210,15772475614),(1215,1139547611231781084),(1216,57495480083643952121185144608332931098),(1217,11585037213481465954351),(1220,1558296054712582203),(1221,9335052420824926757018),(1226,1504258906229702730),(1234,1121530463808970936),(1253,8892402629447505019053),(1255,9335169527061703000269),(1258,1085498367919333575),(1259,1085498367919333552),(1263,1139544311555596466),(1266,1085496717980950733),(1270,1071983720075436198),(1273,1139543212648243401),(1274,1396214294534086678),(1279,70729097265498520244568235),(1282,1058452027854921882),(1290,71939646596776408078729384),(1294,9187505488733838868674),(1295,1121529912375124149),(1297,9187505488733100589209),(1300,1121523865061171353),(1304,1139544861915488429),(1306,1090000867967975594),(1318,1139535513248047272),(1319,626472924476854024459007885506),(1333,76473745663680668939780273),(1334,1071984816164249742),(1336,119857237680263),(1337,9335174029561080512725),(1344,1139516821147631786),(1345,157236001693710),(1346,1085473625216540847),(1347,1026942225639629000),(1351,1288079527045980215),(1353,1085497268072095913),(1356,12618090910408166268998),(1358,11437373169657520111641),(1361,1139547609419415733),(1385,114912589840528),(1389,1094498968963571890),(1391,16175055023),(1403,11437499272096421175334),(1405,1085473625619234989),(1413,1504258906229702670),(1416,136351522848936),(1420,1085496717980688557),(1421,5132046388762307148335130596581552),(1422,71939498793112749145948328),(1423,72241435275770306198257839),(1426,133055739748507),(1430,1085464278964977830),(1437,1071983720075149383),(1441,71937949244090909535092874),(1443,15772401839),(1446,9003105614084372316335),(1449,1139543212648366256),(1450,1504261105521393678),(1452,1139547611231649980),(1454,1058473471284658342),(1455,73146948904731627220058258),(1457,1103484724587069579),(1459,16175194339),(1460,1139547611231781052),(1465,1071953480082710663),(1471,9335137971074227364009),(1472,1139516821147680944),(1474,1121528814205984944),(1477,1139544862318485692),(1481,8892357580805304238225),(1489,136353804386393),(1491,70730536080009972552138919),(1495,1139516820946280621),(1498,9187478466036227449016),(1501,1753174),(1502,5132063721132262569601880192155829),(1503,1103488024195801264),(1506,75264524673640662379733168),(1507,13208386729564038815782),(1509,1932076679426187289),(1512,71939831077705953421156518),(1514,1071953480082636839),(1515,1071953480081793039),(1517,1418666321905950745),(1521,132507124932784),(1527,71939794188743396533059756),(1533,981870491076845706),(1535,121506437988496),(1540,8633923006042299809964),(1543,183623408033806),(1546,124806650757288),(1552,76473745672675222737191064),(1554,1121502422705234089),(1570,1139547609755197624),(1581,16107307089),(1583,11437499272096421175318),(1586,1139513522210095258),(1590,9335174031210683621558),(1591,76473561128674390548431036),(1593,9003105606937009897652),(1596,1085497268340654256),(1597,1139543212648169648),(1598,1089998668676251814),(1607,71335294308874647374266543),(1626,216198623187353617),(1629,5111783787106347190441999697535145),(1632,42041886280970014250817021570335572137),(1638,166029410254886),(1643,1139547609419391129),(1646,131951059394575),(1649,589329584920792334981152489639),(1654,76473450479738993235148974),(1656,76473265958251212253388978),(1662,589328374371474593181169139854),(1676,71335294344913888814252206),(1678,132507124932816),(1680,75264229480686291741327529),(1696,130857656164554),(1701,414381199000559638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1640691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2eec1c688f10f51 0x2c2c1e48b5501fa 0x186441d864705d6 0x1adc03a82190c26) (w 0x5f43c683cf1726 0x2c600b80010e82 0x2eec1c083550f51 0x23cc17584c701fa)) (q (w 0x1d0430986151076 0x333427280170002 0xec45780b10ae2 0x5f4254824d02d6) (w 0x43a08a930f8a 0x2bc18787590602 0x12c00a801300fe 0x98402340b1802e))) (q (q (w 0x5c000874102fa 0x11c058821c808f 0x1d641808a930f8a 0x5403f80af061e) (w 0x28a023c0170096 0x93401d85870b86 0x543a0817d008e 0x12a400b80010096)) (q (w 0x9428640a38982 0x2eec04688d0804b 0x2be499873502ea 0xe543d481bf06ba) (w 0xec009807b004a 0x14b40b5878d00fe 0xf3c2a680470a7a 0x5405187c50272)))) (q (q (q (w 0x28e00b824d0096 0x1ec45c83750795 0x15342768139079e 0x235428584a30f8a) (w 0x984173862f1066 0x1d04180830f0eb2 0x5c1268001002a 0x32c09884788163)) (q (w 0x17343028041081a 0xf7c24286490282 0x1d041af80bf0796 0x9340b58001002a) (w 0x19fc28540b3802e 0x2e60be84a30432 0xe341ca80b30f51 0xf3c00b8015004a))) (q (q (w 0x1534276813909b2 0x2c403d80b90f8a 0x14b4051821d095a 0x1fc009824d008e) (w 0x402580150e82 0x213c02c4047802e 0x2ac42c878d0552 0x1f12051c017002a)) (q (w 0x15cc05c84ad0cfa 0x4c0008741041a 0x11c00b801500fe 0x7458540b18096) (w 0x2eec05787c502fa 0x1d04058821d0e6a 0xe543d480a30002 0x1fc00983cf004a))))) (q (q (q (q (w 0x12c0238017002a 0x2eec1f08302803b 0x2c410e87350b1e 0x742a68b670f8a) (w 0x28c1eb86b7070e 0xf3c01283950f52 0x1d0403f803b0026 0x5c00a80470002)) (q (w 0x234211401d8096 0x2c442ce858d07c2 0xd8c26384e5080a 0x23cc3d48adb1776) (w 0x87430a83950c9a 0x5f405c821906a6 0xec00984a90f8a 0x11c000874100fe))) (q (q (w 0x740258017002a 0x142c250867c804b 0x8ac10a861311be 0x4c10684eb0ade) (w 0x5c023800100fe 0x236012854d003a 0x5d43238b3b0799 0xe5428683530d0a)) (q (w 0x1bfc03840a38a9a 0x12b405187a9109e 0x1e3403f80130ae6 0x11c00b804b002a) (w 0x942a68d1d011a 0x91c0414071803a 0x22bc4ef835d1622 0x5c00a80ab0f1a)))) (q (q (q (w 0x20c1a480588147 0x186c10a822b09fe 0x28c250850b0d0e 0x23468e8071043a) (w 0x4c00e80250a9a 0x2ac3c6807f0076 0x12c00b8015008e 0x1ea41ca8c0e803b)) (q (w 0x1e3403f88e9177a 0x2c4438f82510d6e 0x5c00a80ab048e 0x302405a8758804b) (w 0x1f1425185cb0b22 0x1fc01d820d004a 0x186432380010e82 0x874009822b042a))) (q (q (w 0x14b41238b110e3e 0x11c055807b003a 0x960258017002a 0x15dc1308c090eb1) (w 0x1b1428285cb0b22 0x1c7c10e8025079e 0x85458886131162 0x4c106822b048e)) (q (w 0x43a0807f0076 0x2ac03d801d0a5a 0x5c0258015008e 0x172c5df8b10804b) (w 0x5c00a80ab0dfe 0x2b6c01b40598ae6 0xf8435b83031776 0xb842c787c50282)))))) (q (q (q (q (q (w 0x2c442a68b67011e 0x87438f85cf01ba 0x74296802500b2 0x1e3402380ab00f6) (w 0x5401d80010e82 0x2da200ec0170096 0x98410e886d01ca 0x1c7417187550d0e)) (q (w 0x1fc15a803b0196 0xb5c02080010e7a 0x5c19a801d0fa6 0x16cc59284d4804b) (w 0x7f440f803d0b9e 0xc540885d1812 0xcd43e982d7004a 0xec10680170002))) (q (q (w 0x2a02012c5d3003a 0x262c374403d93fe 0xf844c180ff0f4a 0x984176857901fa) (w 0x1cf406f821d0eaa 0x174c000807f0fa6 0x20ec00e86990b22 0x8ac10a86131162)) (q (w 0xec012803d0026 0x743ea8017041a 0x11e00e87d4804b 0x46a025c01d0fa5) (w 0x87402cc86d0142 0x1ba406082e704c2 0x12c16b873d0eaa 0x7401d80130002)))) (q (q (q (w 0x11c190830f0602 0xb9a038c017004a 0x16410e826117b6 0x1ba4020822f05aa) (w 0x4c000873d0eaa 0xc3c180801d0076 0x11c18d831f0642 0x960388017004a)) (q (w 0x5c00088630431 0x12a023c01d0026 0x8ba012c07b004a 0x16600b82450496) (w 0x2d415a859100c5 0x237c287833b01ee 0x128c02786130966 0x338c26d404f8ffe))) (q (q (w 0x104065867a80c7 0x168402c813d19ba 0x8ac00e8013002e 0x3fc374869900e3) (w 0x83401d803d0eaa 0x95a041c01d002e 0x1c41f785d1027e 0x1c600e820d002e)) (q (w 0x102046c333002d 0x2a645dd860302ba 0x1e9404685bb0886 0x1c4374821d18de) (w 0x12b403184f109de 0x83401285f301be 0x18e00e80170002 0x18c2d0805919b9))))) (q (q (q (q (w 0x5d4271885506be 0x179c32882150426 0xbb43178631089a 0x98402787c10106) (w 0x8ac01280130eaa 0x7406f84ad043a 0x5c106803b007a 0x196c5388688807b)) (q (w 0x4945928a150056 0x33c401685b30b62 0x17540fe881f095a 0xc54080ad10ba) (w 0xae00b82d50002 0x32c08480390109 0x5c24b87a5005b 0xb6016801680c7))) (q (q (w 0x15410e80630ba9 0x5c16b8041004a 0x20ec0444071803a 0x33c1308c5f0c3e) (w 0x118c6a587a48107 0x2d642ea83e108fa 0x4fc66e4089904e 0x20c49e808d8dd2)) (q (w 0x33c044821d04c2 0xac3aa80711776 0xb3c16b822f0082 0xf419a82b505aa) (w 0xec009820d002e 0xae03f8025003a 0x5c000801d0e79 0x1eca015c02b007b)))) (q (q (q (w 0x19e40e84071803a 0x12c2041c86d0b2a 0xadc00d80c700da 0xa8c10c8577045a) (w 0x5d42c8821315ee 0x4c27884db0b72 0xb540cf8261004a 0xadc1d4401b802e)) (q (w 0x3dc287850b045a 0x6c3e084a3009e 0x1c1c3d887850d66 0x67c03f801d0026) (w 0x7466e80468037 0x114c227839c808f 0x104023897109e2 0x23542f186a50036))) (q (q (w 0xb9c317862d089a 0x12b43aa822f04c2 0x4c0388083043a 0xc04012801d0076) (w 0xac187831b063e 0x10200dc03d002e 0x18c42f3874d0282 0x20c10e826105ce)) (q (w 0x1d5411786e902d6 0xc0400e803b0026 0xc84187831b063e 0x6c01e80170056) (w 0x4e00e87d50096 0x6e01f847d1a95 0x2c2c263822b07d1 0x186c4198671042e))))))) (q (q (q (q (q (q (w 0x760be86530c9e 0x148c292838d0775 0xd8c00e8420804b 0xee27d822e8057) (w 0x287c0ca890706b9 0xb3c117403d802a 0xe2429b88f6807f 0x16842dc85cb0b9a)) (q (w 0x11e00b82cf0636 0xaa025c37f16b9 0x23fc63e402b80f6 0x5f43e3805b0132) (w 0x5c00a805702ea 0x12ac68c829a809f 0x165c206833515f6 0x2e142b5835d0b62))) (q (q (w 0x1c4c123853513ae 0x83450e8193007a 0x543c880130a96 0x20a202dc4bf002e) (w 0x2bec25583351a32 0x1c4c2cb82470a6a 0x16c427b803d06ba 0x4c10684f509d2)) (q (w 0x5c25f80150f22 0x5c12389ca807b 0xb3c389406d8a96 0x16f4038c01705aa) (w 0x54009803d00da 0x13c65a403d802e 0x33c35c87130b32 0x1041158251049a)))) (q (q (q (w 0x16bc511806d102e 0x2eec01e85b30822 0x15c009854b00b6 0x12fc00b80150f22) (w 0x8340d28828807b 0x4c01e835706a2 0x26433087c6809f 0x8ac12886b900ae)) (q (w 0x1c45dd8087066a 0xa540278017002a 0x4c0528022809f 0x15a4412804100ae) (w 0x16e03d80a88047 0x20a402b820d0032 0x4c27487c702fa 0x8c00b801500ae))) (q (q (w 0x8ac12886b9009e 0x1c4c2cc8295066a 0x5c00a854b00e2 0x8e009803d0a66) (w 0x16c41da889b0669 0x152c123806d071e 0x2502027c357002e 0x14cc027802309ee)) (q (w 0x1e44009854b007a 0x16e2011c017002a 0x5c00a802300e2 0x4c2a5802a807b) (w 0x1c44d287c700ae 0x110c00b80150046 0x2fbc01380728057 0x15c009854b041a))))) (q (q (q (q (w 0x26943e385730956 0x54038803d09ee 0x4c2998023002e 0x13c030821c809f) (w 0x4c0158bbb143a 0x12ec00b80150f22 0x1c0d2402b807a 0x1d400e404f9052)) (q (w 0xf9c0a0877f0d72 0x15c2a58bbb08aa 0x1eac10e84430f8e 0xd5c02784ab13ca) (w 0x2694106803d09ea 0x54009802300e2 0x32c020401d802e 0x1c402b801d0c06))) (q (q (w 0xac00b80150046 0x287451186b4803b 0x1e4402b802b003a 0xf425d8017002a) (w 0x5c00a80710b76 0xc8c19a401d8046 0x5c00e82470026 0x2eec32389948057)) (q (w 0x12ac26280490ce6 0xe341da802b0942 0x2bec19a81f90a4e 0x152c4eb816f0f22) (w 0x31e41e7806d09ca 0x91c5c287c702fa 0x15c009801d0a6a 0x2eea015c017002a)))) (q (q (q (w 0x19d40038627153a 0x128425584c51052 0x188c33884c6807b 0x4237821d15ee) (w 0xf458c875b0046 0x1f1c0be82d70082 0x91c5c2806d09ca 0x7400980570a6a)) (q (w 0xac15a8017002a 0x4c22c80768047 0x13e24b88288093 0x2eec02780490f55) (w 0xb5c020803d0046 0x1f1c0be802b056a 0x1b45c28c7909ca 0x15c00e82470a6a))) (q (q (w 0x4c00b854b002a 0x8e0168754803b 0x2dc32d8125140a 0x28c419a85cf0b66) (w 0x1f544ba87a5063e 0x400e873d0026 0xb5401f402b802e 0x2e04011403d802e)) (q (w 0x1f543d2802b007a 0x5c000801d0e7a 0xae01b897e8047 0x29cc18f803b0649) (w 0x113c66b8335054e 0x8c02082d7104a 0x25d400b802b043a 0x8e009801d0faa)))))) (q (q (q (q (q (w 0x287419a85c30b75 0x12f429c8537007a 0x1f5400980170046 0x8ba011c01d0f0e) (w 0xde55185bd036e 0x14e429b803d143a 0x1e1c3ea8013097a 0xdc3ea403b803a)) (q (w 0x199424f4037807a 0x14a40e082130c32 0x2742e7847d150e 0x11c225805918b6) (w 0xf444980370886 0x5f400987d50f0e 0x5c000801d0e7a 0x2ed201fc03b0456))) (q (q (w 0x2c1ae82970666 0x167c51a8327076e 0xc7c51881f70b9e 0xac255803f02de) (w 0x25d43e080230076 0x4c3ea8787002e 0x26243aa400b803a 0x28d4028886f071a)) (q (w 0x19ec09b81c10bfa 0x168423e805900f6 0x1f5410685cb0b9e 0x7439e80cb0026) (w 0x8ac02080170002 0x12ac21480e28047 0xc3c5f78037001a 0xec011831f0636)))) (q (q (q (w 0x1e9400987d5002e 0x83400c85d3003a 0x1d52006c00b000e 0xc3c01887c30072) (w 0x1cf406587d50642 0x10400b8001003a 0xae0ed84de8047 0xcd401e80630eaa)) (q (w 0x10410e800d0046 0x8340058019000e 0x5c000873d0026 0xaa005c01d0faa) (w 0x3651885950002 0x1d5457b8bcb0c49 0x87424486e9001a 0x28c429c85950b9e))) (q (q (w 0xad416b803d0082 0x1f040be87d5066a 0x2c24b801312ea 0x5c000801d0e7a) (w 0x8e1568494801b 0xae4498a1d1981 0x14dc0118a4f0955 0x8bc449802b06a2)) (q (w 0x5c18f831b007a 0x25d400e87870faa 0x8e00584970026 0x11a4153800900b5) (w 0x112c01b81f7146a 0x173c5b4884f090e 0x2164006822b0076 0x25d43e0817d0046))))) (q (q (q (q (w 0x439e800b092e 0x743ea8787002e 0x316c014400b8026 0x2eec00e822b048a) (w 0x3600b80010016 0x8e19a82b50501 0x45dd873d001a 0x87400580030eaa)) (q (w 0x12243748a310b2a 0xc7c00985390b9e 0x3600e87d5002e 0x344ba87390045) (w 0x2eec39e84890dd2 0x2c00187550002 0x87418f85390b9e 0x5c0098a310b2a))) (q (q (w 0x1a52006c01d0faa 0x1e941f387dd0e22 0x173c10e847d001a 0x28c429c85910b2a) (w 0x2eec009873d063e 0x2c00187550002 0x3600e80170faa 0x42406883e70035)) (q (w 0x29aa00dca8f0bfa 0x6c39e402398da 0xc3aa80011776 0x1e9400b87d50016) (w 0x1814547401b803a 0x13940be84c50cea 0x145408d87c10942 0x1e9400d821d18da)))) (q (q (q (w 0x45dd80130e7a 0x1f5400580030eaa 0x74006803d002e 0x1ba4302800e8037) (w 0x5f426283210cea 0x1f0425084e5066a 0x31b428a811b0046 0x45dd873d0026)) (q (w 0x1f5400580030eaa 0x74006803d002e 0x2a0c4a7808c801f 0x3443ea80030eaa) (w 0x2c5dd801d0e7a 0x18942f380170002 0x9845dd80d10546 0xc3aa800f043a))) (q (q (w 0x7439e87d50016 0x5f4007c0170002 0x74000873d0f82 0xc6c1174023802e) (w 0x25541ae84f10336 0x343c389ed09b6 0x410685510be6 0x8c0078175002e)) (q (w 0x6c00e87d50026 0xae277804a8053 0xcd40cd8037034a 0xf4005820d002e) (w 0x25d40078175001a 0x743ea80130046 0x30842dc401b8036 0x29343c184f10056)))))))) (q (q (q (q (q (q (q (w 0x3c0ba80290036 0xf401189750032 0x743ea800b001a 0x2e009820d002e) (w 0x8344f980a708ad 0x14c42e78b8b082a 0x4c3e981f50156 0x3600587db002e)) (q (w 0x34400c843f1775 0x25c34680410186 0x8ac0008741041a 0x3403382510d6e) (w 0x70403e882b099a 0x10541ae83b70a4e 0x173c3c688591716 0x152c00b81f50156))) (q (q (w 0x2c3ed87d30a62 0x20cc387400f8026 0x8ac34b86930c36 0x3c03d88e9079e) (w 0x19c1238b110e3e 0x2ac29888590a96 0x1f6c00b801303ea 0x2fea00cc00b0fa6)) (q (w 0x2d8c21e8497024a 0x1d64001897510ba 0x15dc2ba826107c2 0x16442e780010e82) (w 0x1c7c10e8b8b00de 0x216403382471622 0x3400b81f50156 0x1f6c298800f13aa)))) (q (q (q (w 0x2c3e980130a96 0x1284012400d8032 0x23a41e7807b001a 0x2164033822b001e) (w 0x152c00b81f50156 0x1f4c00987db0a62 0x117c3d4400d8016 0x217443780fd08da)) (q (w 0x1ffc0378bef0c26 0x11f41158247049a 0x21642e780671716 0x5c0008741041a) (w 0x70400687c50a62 0x152c415838d034e 0x4c00587db0fa6 0x3c1878cec801f))) (q (q (w 0x1f4c009820d002e 0x1baa007c00b0fb6 0x41c4c040198016 0x1e3423e8b1b0f52) (w 0x12ac05687590972 0x19d42f4824d0602 0x139426286730c96 0x14c42a58a4d1282)) (q (w 0x1d040be87d30026 0x1f1400784a10002 0x1f6c1908019001a 0x149a00cc0170016) (w 0x1adc56980750276 0x64465859b1726 0x139426286750c36 0x9341d889410c6a))))) (q (q (q (q (w 0x14c42a5878d149a 0x5f43e980130fb6 0x400587410f8a 0x12ac25c84a1002e) (w 0x1e4a00cc00d001e 0x12ac00c80670e3e 0x14c4006800f0972 0x2c3e987db0a96)) (q (w 0x372005c0170026 0x1f4c120854f0f1a 0x3600b800b0ace 0x33c3ac80790439) (w 0x2eec0018ba30b12 0x10400b80010e82 0x26c03586688007 0x5c00585670482))) (q (q (w 0x24c5ea400f80fe 0x3f403482bd001e 0x1d64021885d10be 0x87401680cb04ce) (w 0x1ea400180550286 0xd7442783ef0816 0x19c3c680010e82 0x90415a854f17c6)) (q (w 0x219c1498a850a7a 0x14fc58882cd0082 0x1f4c0058567002e 0x1d62001c00d08fa) (w 0x49463280cb0d46 0x1d043d4865b072a 0x2f8c033807f0002 0x104542854f0482)))) (q (q (q (w 0x2c2b38017059a 0x90c1d2847d0fa6 0x14fc58882cd0006 0x2c2b38017001a) (w 0x219c14985cd0fa6 0x5c006853f1622 0xe3e9800b0ace 0x159c000804517a1)) (q (w 0x10f2007c0170016 0x40ce8b730066 0x159c2a780170482 0xcf405d40138016) (w 0x142c34386050026 0x2c94092827f0946 0x2174477821d01fa 0x7040078035015a))) (q (q (w 0xa4c00187c503ce 0x45888a85059a 0x19c03f88670f1a 0x153c00b824117c6) (w 0x14fc296800b0ace 0x10f2001c7d3001a 0x143f582491026 0x9fc5ff8b5f10ba)) (q (w 0x2b401a88670002 0x9042a7856f0126 0x1600b800b0ace 0x142e683df0b51) (w 0x15bc67e80ef0126 0x3540dd81ad015a 0x19c001816916fe 0x9042a7886717c6)))))) (q (q (q (q (q (w 0x159c00087d30f1a 0x8ba001c0170016 0x159c1198c250522 0x5c00180150016) (w 0xb428e8754800b 0x1cf400585670ae6 0x3600b8001002a 0xf842f189f5104d)) (q (w 0x1d540428d4b0bfe 0x2d6440f847d00be 0x32c006821d0b2a 0x4117873d0082) (w 0xb3c15a8015184a 0x14001833505ae 0x1600b800b0ace 0x2da412c8b4d17a1))) (q (q (w 0x8740ba829f0b2a 0x17fc01c82bd0bc6 0x1e1c3aa874d01fe 0x10406582b50466) (w 0x4041178baf05ae 0x1cf40058567184a 0x5c0008003002a 0x159c0e9805e801b)) (q (w 0xf8458f400f8016 0x1ac45882250af2 0x98462f871d0c3e 0x8742c8854303fa) (w 0x122401085cd0b9e 0x3c3aa800d0dd2 0xad416b80410196 0x4041178233175e)))) (q (q (q (w 0x1439e87870f4a 0x2c2b38c250002 0x1600b8003002a 0x5c00183330949) (w 0x216400585670aa6 0x11c551400d800a 0x1e1c00288590006 0x5c0018015001a)) (q (w 0xc00a8c25045e 0xe0058567002e 0x4ac04883b700c9 0x82c0f085270b9e) (w 0x8cc0eb8539044a 0x159c00285530006 0x322001c0170016 0x7042dc8a6d00d6))) (q (q (w 0x2c743aa87d30a4e 0xd643808487076e 0xc6c190831f0602 0x2c2b38553061e) (w 0x5c19785c70b8a 0x311469040058006 0xc04026400d8b72 0x5c001830f0642)) (q (w 0xc7c58e800d00d6 0xcbc0028d410636 0x154c2e387f3002e 0xc2e2800b0ace) (w 0x4e58d87d2801f 0x350458e800d001e 0x1fcc2e2831b063e 0x2c2b385530b8e))))) (q (q (q (q (w 0x140018017065e 0x4e0098002801f 0x175200cc465168d 0x642b3401b88ca) (w 0x704007802f0016 0xc2e38c8e801f 0x66002800b0ace 0xc7c6a0800d1639)) (q (w 0x171c3f985c50636 0xcbc00585670aa6 0x760028003002e 0x154c00e801b0031) (w 0x2c4200cc00b0ace 0xc6c18f801302d6 0x2d4a009c0170006 0xc7c58887d314da))) (q (q (w 0x154c00b80030636 0x6400dc00b0ace 0x4c017400f801e 0x149425c8c15001a) (w 0xc6c18f82250a4e 0x154c2e387f30b8a 0x5c197800b0ace 0x1600780050006)) (q (w 0x43a0836312c9 0x24c35b83cf002e 0x31ec4e783da801b 0x345dd400f8c6a) (w 0x1f14049800f00aa 0x6c3e98c7b03ea 0x154c0028841163a 0xc6c0058567063e)))) (q (q (q (w 0x28a2006c0170006 0x2eec035844f14da 0x1d344b681350082 0x179c00b800b0ace) (w 0x1ba407f80010e7a 0xc18787550642 0x732007c017002a 0xbac10e81c118da)) (q (w 0x3fc007863111ba 0x129439e87550dd2 0x210458e800d002a 0xc7c1808001000a) (w 0xc187831b0642 0x2c2b38553002e 0x1600b80030662 0x3600b83310005))) (q (q (w 0x71c04f82870c0d 0x15dc259801f039e 0x142c04a833f0af6 0x23543528bc70992) (w 0x21ac317862d0ce2 0x67c18088dd10d2 0x128c13081750a5a 0x2f440c387c500fe)) (q (w 0x1f4c2a780e10ad6 0x340028017061e 0xc055800b0ace 0xc8407f86ea801f) (w 0x3e00780170006 0x170c0078c730439 0x3842b58bd1174e 0x343e9854f0156))))))) (q (q (q (q (q (w 0x140058567063e 0xc000831b061e 0x180c020400d802e 0x16444b6874d1776) (w 0x18b42f386a50aee 0xf418088dd0c62 0x128c13083210dd2 0x159c256820f0f82)) (q (w 0x20c10e807f0016 0x22c18f822f02d6 0xc18d800d002a 0x1ba407f8017000a) (w 0xc190800d002a 0x5439e4005802e 0x1400b80010e82 0xc187881b000b))) (q (q (w 0xc3c0028759002e 0x1f6c001c0170006 0x59c16a8816800b 0xc00082bb03ce) (w 0x159c120854f000a 0xcd2006c0170016 0x178c15082b50022 0x10406581370bfe)) (q (w 0x3427480530012 0x2cb40ba8be3000a 0x9042a7822500d6 0x15c00b800b0ace) (w 0xc3ea80030f22 0x3600187d48013 0x16c40e9800100b9 0x7e4433854f0ad6)))) (q (q (q (w 0x9040fe8b850952 0x75c002800d002e 0x6004800b0ace 0x1ac5e381751685) (w 0x984311871d0ce2 0x74c3ad81d518be 0x139415a81d700fe 0x2e143e3854f0ad6)) (q (w 0x104065824103fa 0x240fc886705ae 0x15c00b800b0ace 0x872007c003000a) (w 0x6006800f0002 0x16ec0c982950e25 0x140018071066a 0x2c2b3800d0482))) (q (q (w 0x2f5c2ec400f802e 0xb9c31885e71506 0x90400481c104c2 0x2c2b3854f002e) (w 0x46001805701a2 0x3a009ccbb004d 0xc00940018002 0x153c00b82410012)) (q (w 0x3e002800b0ace 0x7e40fe8bc510cd 0x140058567002e 0x1c4a009c0010012) (w 0x205c19a84f7019a 0x1154204801300e2 0xc00b88970f22 0x253a00ac0050002))))) (q (q (q (w 0x3c3ad80ff126a 0x34419a86ed0602 0x5402b8071027a 0x14001800d0026) (w 0x5c5dd80090382 0x5c0058878801b 0x153c3ea40158006 0x2c2b38015001a)) (q (w 0x2b7c3ea400d8006 0x2c2b3800d000e 0x20438940078006 0x422781a10082) (w 0xcd400481c1000e 0x159c2a7801300e2 0x1400180170016 0x40088bba8003))) (q (w 0xcd4180800f0eb6 0x159c2a7801300e2 0x1400180170016 0xc3ea8007043a) (w 0x2c2b3800310ee 0x2e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h15 h31 h39 h48 h55 h59 h61 h64 h79 h80 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u60 := (R u64 (R u63 (R u48 Z3270 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1114 82),Z2114,Z3464⟩,⟨(R Z347 u79 79),Z1288,(R u48 Z2331 48),Z3805⟩,⟨(R u15 Z622 15),Z1500,Z2699,Z4003⟩,⟨Z937,(R u98 Z1828 98),Z2948,Z4093⟩⟩,⟨⟨(R u1 Z104 1),(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3575⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2488,Z3868⟩,⟨Z671,Z1542,Z2745,Z4027⟩,⟨(R u18 Z973 18),Z1898,Z3004,Z4126⟩⟩,⟨⟨(R Z190 u66 66),Z1217,(R Z2222 u123 123),Z3682⟩,⟨(R Z510 u66 66),Z1425,Z2594,Z3924⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1689 65) 98),Z2795,(R Z4048 u60 60)⟩,⟨Z1023,(R u98 Z1950 98),Z3220,(R Z4154 u56 56)⟩⟩,⟨⟨Z289,Z1248,(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨(R Z559 u79 79),Z1445,(R Z2645 u123 123),Z3950⟩,⟨(R u82 Z901 82),(R u39 Z1752 39),Z2895,(R Z4068 u32 32)⟩,⟨Z1065,Z2064,Z3328,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1121 82),(R u98 Z2145 98),Z3489⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1316 82),Z2365,Z3810⟩,⟨(R u15 Z634 15),Z1527,(R (R Z2721 u55 55) u61 61),(R Z4010 u56 56)⟩,⟨Z951,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4098⟩⟩,⟨⟨(R u65 Z125 65),(R Z1181 u95 95),Z2201,Z3589⟩,⟨(R u65 Z446 65),Z1375,Z2537,Z3899⟩,⟨(R u80 Z711 80),Z1548,(R Z2751 u125 125),Z4031⟩,⟨(R u18 Z985 18),Z1905,Z3015,(R Z4131 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z1224,Z2253,Z3688⟩,⟨(R u15 Z517 15),Z1429,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u34 (R Z1729 u2 2) 34),Z2805,Z4054⟩,⟨Z1037,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),(R Z4158 u56 56)⟩⟩,⟨⟨(R Z298 u66 66),Z1264,Z2307,Z3764⟩,⟨(R Z564 u79 79),(R (R Z1470 u31 31) u61 61),Z2678,(R Z3957 u56 56)⟩,⟨(R u82 Z907 82),Z1780,(R Z2906 u128 128),(R Z4073 u32 32)⟩,⟨Z1072,Z2077,Z3339,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1150 u31 31),(R u98 Z2157 98),Z3525⟩,⟨(R u80 Z381 80),(R u82 Z1325 82),(R Z2377 u112 112),Z3837⟩,⟨Z654,Z1533,Z2727,(R Z4015 u62 62)⟩,⟨Z961,(R u39 Z1855 39),Z2965,(R Z4102 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1208 u32 32) u56 56),Z2209,Z3595⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u80 Z1646 80),Z2781,(R Z4035 u32 32)⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z3112,(R Z4145 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z1228,Z2265,Z3722⟩,⟨(R u15 Z531 15),Z1436,Z2630,(R Z3938 u60 60)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R u127 Z2843 127),Z4059⟩,⟨Z1046,(R u48 (R u39 Z2016 39) 48),(R Z3228 u125 125),(R Z4162 u56 56)⟩⟩,⟨⟨(R u15 Z308 15),Z1273,Z2317,Z3789⟩,⟨(R u80 Z597 80),Z1479,Z2682,Z3984⟩,⟨(R u82 Z914 82),(R Z1794 u103 103),(R Z2911 u128 128),(R (R Z4077 u32 32) u60 60)⟩,⟨(R u18 Z1077 18),Z2091,Z3380,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3542⟩,⟨(R u80 Z399 80),Z1337,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3848⟩,⟨(R Z666 u79 79),Z1538,Z2733,(R Z4019 u32 32)⟩,⟨Z965,Z1872,Z2995,(R Z4120 u56 56)⟩⟩,⟨⟨Z172,Z1213,Z2218,Z3620⟩,⟨Z486,Z1402,(R u98 (R u82 Z2577 82) 98),(R Z3917 u62 62)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2788,Z4043⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),(R Z4150 u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2276,Z3737⟩,⟨Z547,Z1440,(R Z2641 u123 123),Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2886,(R Z4063 u60 60)⟩,⟨Z1057,(R (R Z2058 u103 103) u112 112),Z3318,(R Z4166 u62 62)⟩⟩,⟨⟨(R u39 Z319 39),Z1282,(R Z2327 u125 125),Z3799⟩,⟨(R u80 Z610 80),(R (R Z1496 u95 95) u125 125),Z2692,Z3991⟩,⟨Z924,(R u34 Z1803 34),(R (R Z2935 u59 59) u61 61),Z4088⟩,⟨(R u82 Z1107 82),Z2103,Z3451,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),Z2115,Z3465⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1290 18),(R u48 Z2333 48),Z3806⟩,⟨Z625,Z1506,Z2700,Z4006⟩,⟨Z948,(R u98 Z1829 98),Z2958,Z4094⟩⟩,⟨⟨(R u65 Z116 65),(R Z1177 u95 95),(R (R Z2196 u47 47) u59 59),Z3577⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),Z2499,Z3875⟩,⟨(R Z694 u16 16),Z1545,(R Z2747 u125 125),Z4028⟩,⟨(R u18 Z974 18),(R Z1900 u103 103),Z3007,Z4127⟩⟩,⟨⟨(R Z191 u66 66),Z1218,Z2223,Z3683⟩,⟨Z512,Z1426,(R (R Z2615 u55 55) u59 59),(R Z3925 u32 32)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u98 (R u65 Z1692 65) 98),Z2799,(R Z4049 u62 62)⟩,⟨Z1025,Z1955,Z3221,Z4155⟩⟩,⟨⟨Z293,Z1251,Z2303,Z3758⟩,⟨(R Z560 u79 79),Z1446,(R Z2646 u123 123),Z3951⟩,⟨(R u82 Z902 82),(R u39 Z1763 39),Z2897,(R Z4069 u32 32)⟩,⟨Z1069,Z2065,Z3333,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1126,(R u98 Z2148 98),Z3491⟩,⟨Z353,(R u82 Z1319 82),Z2374,Z3817⟩,⟨Z637,Z1528,(R (R Z2722 u55 55) u61 61),Z4012⟩,⟨Z952,Z1850,(R Z2962 u123 123),(R Z4099 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2203,Z3591⟩,⟨(R u65 Z447 65),Z1381,Z2538,Z3901⟩,⟨(R u80 Z712 80),Z1551,(R Z2752 u125 125),(R Z4032 u60 60)⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z3016,(R Z4132 u62 62)⟩⟩,⟨⟨(R u65 Z225 65),Z1225,Z2257,Z3697⟩,⟨(R u15 Z518 15),Z1430,Z2621,Z3934⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1730 98),(R u127 Z2834 127),Z4055⟩,⟨Z1038,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4159⟩⟩,⟨⟨Z300,Z1265,Z2309,Z3765⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),Z2679,(R Z3959 u60 60)⟩,⟨(R u82 Z909 82),Z1781,(R Z2907 u128 128),(R Z4074 u32 32)⟩,⟨Z1074,Z2080,Z3352,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3538⟩,⟨(R u80 Z388 80),(R u82 Z1329 82),(R Z2378 u112 112),Z3839⟩,⟨Z663,Z1534,Z2729,(R Z4016 u62 62)⟩,⟨Z962,Z1860,(R (R Z2991 u60 60) u62 62),Z4117⟩⟩,⟨⟨(R u65 Z130 65),Z1210,Z2211,Z3596⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3914 u56 56)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u80 Z1649 80),Z2782,Z4037⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z3113,(R Z4146 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z1229,Z2269,Z3724⟩,⟨Z541,Z1437,Z2632,(R Z3939 u62 62)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R u127 Z2847 127),Z4060⟩,⟨Z1051,(R u48 (R u39 Z2020 39) 48),(R u127 Z3260 127),(R (R Z4163 u56 56) u60 60)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1274,(R Z2323 u125 125),Z3791⟩,⟨(R u80 Z598 80),Z1481,Z2683,Z3986⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1795 u103 103),Z2912,(R (R Z4078 u32 32) u62 62)⟩,⟨(R u18 Z1081 18),Z2093,Z3395,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1156,Z2170,Z3543⟩,⟨Z402,Z1341,(R u64 (R u48 Z2449 48) 64),Z3854⟩,⟨(R Z667 u79 79),Z1539,Z2736,Z4021⟩,⟨Z966,Z1886,Z2997,Z4121⟩⟩,⟨⟨Z177,Z1214,(R Z2219 u123 123),Z3632⟩,⟨Z498,Z1421,(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1666 1) 34),Z2789,Z4045⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),(R Z4151 u62 62)⟩⟩,⟨⟨(R u65 Z239 65),Z1236,(R (R Z2297 u47 47) u61 61),Z3738⟩,⟨Z548,Z1441,(R Z2642 u123 123),Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2888,(R Z4064 u62 62)⟩,⟨Z1058,(R (R Z2059 u103 103) u112 112),Z3321,(R (R Z4167 u60 60) u62 62)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1283,(R Z2328 u125 125),Z3800⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2693,Z3992⟩,⟨Z934,(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z4089⟩,⟨(R u82 Z1108 82),Z2106,Z3460,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R u34 Z2119 34),Z3467⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1293 18),Z2361,Z3808⟩,⟨Z626,Z1508,Z2706,Z4008⟩,⟨Z949,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),(R Z4095 u56 56)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1179 u95 95),Z2197,Z3578⟩,⟨(R u65 Z440 65),Z1369,Z2513,Z3881⟩,⟨(R u80 Z701 80),Z1546,(R Z2748 u125 125),Z4029⟩,⟨(R u18 Z981 18),(R Z1901 u103 103),Z3010,(R Z4129 u56 56)⟩⟩,⟨⟨Z194,Z1222,(R u48 Z2230 48),Z3684⟩,⟨(R u15 Z513 15),Z1427,(R (R Z2616 u55 55) u59 59),Z3927⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u98 (R u65 Z1694 65) 98),Z2802,(R Z4050 u32 32)⟩,⟨Z1027,(R u39 Z1971 39),Z3222,(R Z4156 u60 60)⟩⟩,⟨⟨(R Z295 u66 66),Z1254,Z2304,Z3762⟩,⟨(R Z561 u79 79),Z1447,Z2647,Z3954⟩,⟨(R u82 Z903 82),(R u39 Z1764 39),Z2898,(R Z4071 u32 32)⟩,⟨Z1070,Z2070,Z3335,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1129,(R u98 Z2151 98),Z3495⟩,⟨(R Z377 u16 16),(R u82 Z1322 82),Z2375,Z3830⟩,⟨Z650,Z1529,(R (R Z2724 u55 55) u61 61),(R Z4013 u60 60)⟩,⟨Z953,Z1852,(R Z2963 u125 125),(R Z4100 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z1185,Z2205,Z3593⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),Z2539,(R Z3903 u32 32)⟩,⟨(R u80 Z713 80),Z1643,Z2753,(R Z4033 u62 62)⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z3017,Z4142⟩⟩,⟨⟨(R u65 Z226 65),Z1226,Z2258,Z3719⟩,⟨(R u15 Z519 15),Z1432,Z2623,Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R u127 Z2837 127),Z4057⟩,⟨Z1039,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3226 u125 125) u128 128),(R Z4160 u60 60)⟩⟩,⟨⟨Z303,Z1267,Z2311,Z3786⟩,⟨(R Z590 u16 16),(R (R Z1473 u31 31) u61 61),Z2680,(R Z3960 u62 62)⟩,⟨(R u82 Z910 82),Z1792,(R Z2909 u128 128),(R (R Z4075 u32 32) u56 56)⟩,⟨Z1075,Z2083,Z3357,Z1075⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3539⟩,⟨(R u80 Z393 80),(R u82 Z1332 82),(R Z2379 u112 112),Z3840⟩,⟨Z664,Z1535,Z2730,Z4017⟩,⟨Z963,(R u39 Z1866 39),Z2992,Z4118⟩⟩,⟨⟨Z139,Z1211,Z2214,Z3604⟩,⟨Z460,Z1394,(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2783,Z4039⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z3117,Z4148⟩⟩,⟨⟨(R u65 Z233 65),Z1230,(R Z2271 u112 112),Z3733⟩,⟨Z542,Z1438,Z2633,Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R u127 Z2850 127),(R Z4061 u56 56)⟩,⟨Z1052,Z2053,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z4164 u56 56) u62 62)⟩⟩,⟨⟨(R u39 Z310 39),Z1277,(R Z2325 u125 125),Z3792⟩,⟨(R u80 Z604 80),Z1490,Z2690,(R Z3987 u32 32)⟩,⟨Z917,Z1799,(R (R Z2933 u59 59) u61 61),Z4082⟩,⟨(R u18 Z1082 18),Z2096,Z3397,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1158,(R (R Z2191 u47 47) u59 59),Z3547⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),(R u64 (R u48 Z2452 48) 64),Z3861⟩,⟨(R Z668 u79 79),Z1540,Z2739,Z4023⟩,⟨Z967,Z1887,Z2998,(R Z4122 u60 60)⟩⟩,⟨⟨Z186,Z1215,(R Z2220 u123 123),Z3639⟩,⟨(R Z507 u66 66),Z1423,(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨(R u80 Z815 80),(R u34 (R u1 Z1668 1) 34),Z2793,(R Z4046 u56 56)⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),(R Z4152 u62 62)⟩⟩,⟨⟨(R Z272 u2 2),Z1239,(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z554,Z1443,Z2643,(R Z3946 u32 32)⟩,⟨(R u18 Z891 18),(R u98 (R Z1745 u66 66) 98),Z2889,(R Z4065 u32 32)⟩,⟨Z1063,(R (R Z2061 u103 103) u112 112),Z3325,Z1063⟩⟩,⟨⟨Z329,Z1285,Z2329,Z3801⟩,⟨Z618,(R Z1498 u125 125),Z2696,Z3996⟩,⟨Z935,(R u98 Z1826 98),Z2946,Z4090⟩,⟨(R u82 Z1109 82),Z2111,Z3462,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1120 82),(R u34 Z2125 34),Z3488⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1303 18),Z2363,Z3809⟩,⟨Z628,(R (R Z1526 u32 32) u62 62),Z2719,(R Z4009 u56 56)⟩,⟨Z950,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),(R Z4096 u56 56)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1180 u95 95),Z2200,Z3579⟩,⟨(R u65 Z443 65),Z1370,Z2525,Z3895⟩,⟨(R u80 Z710 80),Z1547,(R Z2750 u125 125),(R Z4030 u56 56)⟩,⟨(R u18 Z983 18),(R Z1904 u103 103),Z3013,Z4130⟩⟩,⟨⟨(R u1 Z201 1),Z1223,Z2252,Z3686⟩,⟨Z515,Z1428,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u98 (R u65 Z1695 65) 98),Z2804,Z4052⟩,⟨Z1032,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3223,(R Z4157 u62 62)⟩⟩,⟨⟨(R Z296 u66 66),Z1262,Z2306,Z3763⟩,⟨(R Z563 u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z2673 u56 56) u60 60),Z3956⟩,⟨(R u82 Z906 82),(R u39 Z1765 39),Z2901,(R Z4072 u32 32)⟩,⟨Z1071,Z2076,Z3337,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1130,(R u98 Z2154 98),Z3496⟩,⟨(R Z378 u16 16),(R u82 Z1323 82),(R Z2376 u112 112),Z3835⟩,⟨Z652,Z1530,(R (R Z2726 u55 55) u61 61),(R Z4014 u60 60)⟩,⟨Z960,(R u39 Z1854 39),(R (R Z2964 u123 123) u125 125),(R Z4101 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),Z1188,Z2207,Z3594⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),Z2541,Z3905⟩,⟨Z722,(R u80 Z1644 80),(R (R Z2779 u56 56) u62 62),Z4034⟩,⟨(R u82 Z999 82),(R u34 Z1912 34),Z3111,Z4144⟩⟩,⟨⟨(R u65 Z227 65),Z1227,Z2259,Z3721⟩,⟨Z522,Z1433,Z2624,(R Z3936 u56 56)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),(R u127 Z2841 127),Z4058⟩,⟨Z1043,Z2011,(R (R Z3227 u125 125) u128 128),(R Z4161 u62 62)⟩⟩,⟨⟨(R u39 Z307 39),Z1268,Z2313,Z3787⟩,⟨(R u80 Z596 80),Z1478,Z2681,Z3982⟩,⟨(R u82 Z912 82),(R Z1793 u103 103),(R Z2910 u128 128),(R Z4076 u32 32)⟩,⟨Z1076,Z2088,Z3375,Z1076⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3540⟩,⟨(R u80 Z394 80),(R u82 Z1334 82),(R u127 Z2420 127),Z3841⟩,⟨(R Z665 u79 79),Z1536,Z2732,Z4018⟩,⟨Z964,(R u39 Z1867 39),Z2994,Z4119⟩⟩,⟨⟨(R Z165 u2 2),Z1212,(R Z2217 u123 123),Z3613⟩,⟨Z472,Z1397,(R u34 (R u18 Z2561 18) 34),(R Z3916 u60 60)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1659,Z2787,Z4040⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R Z4149 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z1231,(R Z2275 u112 112),Z3735⟩,⟨Z546,Z1439,Z2636,Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R Z2855 u103 103),Z4062⟩,⟨Z1053,Z2056,Z3317,(R Z4165 u60 60)⟩⟩,⟨⟨(R u39 Z316 39),Z1280,(R Z2326 u125 125),Z3794⟩,⟨(R u80 Z609 80),(R (R Z1495 u95 95) u125 125),Z2691,(R Z3988 u32 32)⟩,⟨Z922,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z4084⟩,⟨(R u82 Z1103 82),Z2102,Z3434,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1171,(R (R Z2193 u47 47) u59 59),Z3574⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3866⟩,⟨(R Z670 u79 79),Z1541,Z2742,Z4024⟩,⟨Z970,Z1888,Z3003,(R Z4123 u62 62)⟩⟩,⟨⟨Z187,Z1216,(R Z2221 u123 123),Z3641⟩,⟨(R Z509 u66 66),Z1424,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1669 1) 34),Z2794,Z4047⟩,⟨Z1021,(R u98 Z1948 98),(R Z3123 u128 128),Z4153⟩⟩,⟨⟨Z287,Z1247,(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z558,Z1444,(R Z2644 u123 123),Z3948⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2892,(R Z4066 u32 32)⟩,⟨Z1064,(R (R Z2062 u103 103) u112 112),Z3327,Z1064⟩⟩,⟨⟨Z332,Z1286,(R u48 Z2330 48),Z3803⟩,⟨(R u15 Z621 15),(R (R Z1499 u95 95) u125 125),Z2697,Z3998⟩,⟨Z936,(R u98 Z1827 98),Z2947,Z4092⟩,⟨(R u82 Z1113 82),Z2112,Z3463,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
