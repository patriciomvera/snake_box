import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2542233 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225878454323) (lf 14564368533) (lf 3309885)) (node (lf 44531361882121) (lf 8120705081) (lf 105181121517887267174711324) (lf 3539315)) (node (lf 1946378251) (lf 9298010295745849426076) (lf 15906472108) (lf 138551351017536)) (node (lf 3288670247) (lf 14027432139) (lf 8658067521) (lf 3288670247))) (node (node (lf 11208351879) (lf 133603213598867) (lf 118211594469526) (lf 3162443)) (node (lf 1812127763) (lf 33539064487963) (lf 139103053717661) (lf 3441023)) (node (lf 120409073868939) (lf 696393) (lf 68727597867061) (lf 2031736)) (node (lf 1400875) (lf 114362766901390) (lf 3482023) (lf 1400875))) (node (node (lf 2885804043) (lf 16443187381) (lf 136903762043081) (lf 3539287)) (node (lf 1946329107) (lf 35738222026805) (lf 123709890896033) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 1646665) (lf 66528305946681) (lf 8117288054694580748428)) (node (lf 11879686315) (lf 63228026200147) (lf 3490079) (lf 11879686315))) (node (node (lf 15944059559947) (lf 101167352037526) (lf 120410684874907) (lf 3211625)) (node (lf 5838921751) (lf 95509714830349899516968988) (lf 136904835670185) (lf 1490998)) (node (lf 123158188531868) (lf 1663051) (lf 14020102025498824900700) (lf 123158188531868)) (node (lf 166029477363726) (lf 1089988771796639890) (lf 3309875) (lf 166029477363726)))) (node (node (node (lf 9799024774) (lf 63225610002451) (lf 48934106587159) (lf 3473729)) (node (lf 97317584773263) (lf 106115288719529) (lf 139103322218715) (lf 3252619)) (node (lf 3959644179) (lf 1441222253865304120) (lf 1666395641519816754) (lf 136353804124246)) (node (lf 7046897705) (lf 14832771277) (lf 14167680481138641207360) (lf 7046897705))) (node (node (lf 1122313) (lf 1089973376486105234) (lf 66526963769431) (lf 3178833)) (node (lf 5570256915) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 3277185)) (node (lf 981886983818403978) (lf 1745101) (lf 139104933028083) (lf 138555109113976)) (node (lf 352267) (lf 1513254010118275088) (lf 3391755) (lf 352267))) (node (node (lf 5033517067) (lf 31339772796967) (lf 1117012018962530504) (lf 3539291)) (node (lf 116558702747794) (lf 33539064504349) (lf 123709823844512) (lf 117658213859356)) (node (lf 1812127759) (lf 5973352521) (lf 13872528070709319761976) (lf 1812127759)) (node (lf 12685025453) (lf 63227757748243) (lf 3227941) (lf 12685025453))) (node (node (lf 112709673787531) (lf 3825655861) (lf 120410617757850) (lf 3441003)) (node (lf 117657878806662) (lf 139101174472891) (lf 7315677227) (lf 117660227125306)) (node (lf 1482925) (lf 13758980235) (lf 14020088509751603462204) (lf 1482925)) (node (lf 4362477613) (lf 6241820755) (lf 3424567) (lf 4362477613)))) (node (node (node (lf 4764852231) (lf 11289920815357093109778) (lf 12617996332616565440534) (lf 3178821)) (node (lf 7674638247921714299016) (lf 136902151184553) (lf 139103053766861) (lf 3187075)) (node (lf 6107389979) (lf 106115557171361) (lf 16376553682) (lf 133055537627226)) (node (lf 15637749927) (lf 14832738445) (lf 3227907) (lf 15637749927))) (node (node (lf 92918464454791) (lf 7852171315) (lf 6510288981) (lf 3162451)) (node (lf 12013707411) (lf 103916399648939) (lf 6376087639) (lf 102264245534736)) (node (lf 10478164980977407000588) (lf 47833655336967) (lf 139104664576181) (lf 10478164980977407000588)) (node (lf 12483649674) (lf 14027399313) (lf 3490073) (lf 12483649674))) (node (node (lf 11476770955) (lf 1396146674501828630) (lf 51133398212635) (lf 3408225)) (node (lf 188423) (lf 68723570860061) (lf 196819561496646) (lf 133051376877596)) (node (lf 157236471185422) (lf 14564270279) (lf 136905574121688) (lf 157236471185422)) (node (lf 15906349229) (lf 133605092925651) (lf 3359023) (lf 15906349229))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 68725987057755) (lf 3244397)) (node (lf 3825393673) (lf 139100906021037) (lf 199018852991018) (lf 136351925076026)) (node (lf 335911) (lf 1679437) (lf 139104597409980) (lf 335911)) (node (lf 4362477585) (lf 7852499029) (lf 3359035) (lf 4362477585)))) (node (node (node (lf 10134560903) (lf 133603213615283) (lf 118211661586583) (lf 3293509)) (node (lf 1204243) (lf 1116998273120780456) (lf 123709890928797) (lf 3416479)) (node (lf 102814874558603) (lf 106115490054320) (lf 2007157) (lf 133055940280416)) (node (lf 12416524425) (lf 1712327) (lf 3326211) (lf 12416524425))) (node (node (lf 109962438189190) (lf 12685058227) (lf 123709622509781) (lf 3408215)) (node (lf 12013756563) (lf 103366643826842) (lf 12987084341976450695256) (lf 123154966773776)) (node (lf 121506840682651) (lf 13490512007) (lf 1117027414004367540) (lf 121506840682651)) (node (lf 7315234859) (lf 1728595) (lf 3359007) (lf 7315234859))) (node (node (lf 11476885643) (lf 101717107859607) (lf 12765570287405265141786) (lf 3539297)) (node (lf 3691175955) (lf 68723839311901) (lf 1908841) (lf 105565330604086)) (node (lf 123708011454621) (lf 15638077641) (lf 1121530463204868280) (lf 123708011454621)) (node (lf 3288686607) (lf 120410953375891) (lf 3506479) (lf 3288686607))) (node (node (lf 122887) (lf 66524816023605) (lf 68725987057741) (lf 3359091)) (node (lf 1261056277933637640) (lf 106115557073053) (lf 8389500973) (lf 123158187999296)) (node (lf 319495) (lf 6241787981) (lf 1056863) (lf 319495)) (node (lf 97318323159184) (lf 14832804051) (lf 3506491) (lf 97318323159184))))) (node (node (node (node (lf 1138823) (lf 63225475784723) (lf 16443482325) (lf 3350935)) (node (lf 44533509398537) (lf 8120639529) (lf 105181121531399715324264476) (lf 3277173)) (node (lf 3959660571) (lf 9298023808193998979228) (lf 1990771) (lf 119861129461846)) (node (lf 3825541159) (lf 14832738507) (lf 8658034785) (lf 3825541159))) (node (node (lf 11208417415) (lf 837769598330101906) (lf 1777753) (lf 3195211)) (node (lf 3422740499) (lf 33539064422427) (lf 139103053652125) (lf 3473791)) (node (lf 837755303000948874) (lf 178126521466952) (lf 13724918087124272185396) (lf 2064508)) (node (lf 368683) (lf 1712209) (lf 3514795) (lf 368683))) (node (node (lf 5033287691) (lf 16443220149) (lf 136904298930389) (lf 3359067)) (node (lf 3557007381) (lf 35738222026797) (lf 123709622460577) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 5436416071) (lf 13872528070710125199448) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 63227623530515) (lf 3522847) (lf 12684992683))) (node (node (lf 24740957921293) (lf 100617260679318) (lf 120960977617098) (lf 3309929)) (node (lf 118209782145171) (lf 106115557187765) (lf 16644907176) (lf 136351656640566)) (node (lf 160532187676712) (lf 6107521035) (lf 14020102025498824900668) (lf 160532187676712)) (node (lf 166029477330958) (lf 1089990970819895442) (lf 3326259) (lf 166029477330958)))) (node (node (node (lf 1105927) (lf 63225878437907) (lf 12617996333166656897094) (lf 3506497)) (node (lf 97317584773261) (lf 136902151184567) (lf 123709890977949) (lf 3375481)) (node (lf 6107127827) (lf 1441222253865304112) (lf 1666395641519685682) (lf 138552827412566)) (node (lf 11879653543) (lf 15906513101) (lf 3162371) (lf 11879653543))) (node (node (lf 1140924423) (lf 1482805) (lf 6510288983) (lf 3211601)) (node (lf 5570453523) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3309953)) (node (lf 981886983751221386) (lf 14228750536) (lf 136905641320661) (lf 981886983751221386)) (node (lf 102815948431499) (lf 15101206733) (lf 3457297) (lf 102815948431499))) (node (node (lf 80396297311661228071944203) (lf 31339772796951) (lf 1117015867454554312) (lf 3244381)) (node (lf 116560313360530) (lf 68723570860085) (lf 123709823778976) (lf 119857237147676)) (node (lf 157231907782670) (lf 7047094345) (lf 136905641238745) (lf 157231907782670)) (node (lf 11879686285) (lf 63228026183699) (lf 3260709) (lf 11879686285))) (node (node (lf 95118293082253) (lf 66524279136309) (lf 1810525) (lf 3457387)) (node (lf 117659959222418) (lf 103916399665309) (lf 6644391979) (lf 119859250413626)) (node (lf 12081004712) (lf 120410282221707) (lf 139104664527069) (lf 12081004712)) (node (lf 3288702993) (lf 7852433491) (lf 3473719) (lf 3288702993)))) (node (node (node (lf 2617434119) (lf 102816619602099) (lf 119311441748167) (lf 3195205)) (node (lf 7674638256168252850316) (lf 864792845495992488) (lf 121510733389981) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 106115557105825) (lf 16376553650) (lf 136354072559706)) (node (lf 12416589993) (lf 15906480269) (lf 3260675) (lf 12416589993))) (node (node (lf 110510650499207) (lf 4094107701) (lf 8120901717) (lf 3227987)) (node (lf 10403111059) (lf 103916399648923) (lf 778331) (lf 105562780467216)) (node (lf 10478164998020038606868) (lf 5839052807) (lf 139104933028053) (lf 10478164998020038606868)) (node (lf 1417261) (lf 15101206673) (lf 3244315) (lf 1417261))) (node (node (lf 13624254603) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3440993)) (node (lf 450583) (lf 35738221977629) (lf 196819561496614) (lf 136349911810076)) (node (lf 1288081172219478030) (lf 15638012103) (lf 136905574121656) (lf 1288081172219478030)) (node (lf 15906218125) (lf 118211795902611) (lf 3408175) (lf 15906218125))) (node (node (lf 1171471) (lf 66524279136297) (lf 53332555816989) (lf 3342701)) (node (lf 1261038683465875464) (lf 139100906021021) (lf 199018181902378) (lf 138550948364346)) (node (lf 3691323431) (lf 5436448843) (lf 139104597278908) (lf 3691323431)) (node (lf 106114751766673) (lf 7852433429) (lf 3391803) (lf 106114751766673)))) (node (node (node (lf 11208302727) (lf 102816619585683) (lf 118761685926086) (lf 3342661)) (node (lf 1543675923) (lf 1116998273120764072) (lf 139103322218701) (lf 3359103)) (node (lf 120407060603019) (lf 106115490054304) (lf 68727597867123) (lf 136354475212896)) (node (lf 15637881001) (lf 1712271) (lf 3350935) (lf 15637881001))) (node (node (lf 1138699) (lf 12148170901) (lf 136903762043093) (lf 3424599)) (node (lf 14161240211) (lf 103366643761306) (lf 12987084341976450695248) (lf 1179664)) (node (lf 121508719730843) (lf 118210990497927) (lf 1135041812513849524) (lf 121508719730843)) (node (lf 4094042157) (lf 50033618231379) (lf 3408159) (lf 4094042157))) (node (node (lf 13624369291) (lf 100617327796375) (lf 121510733439179) (lf 3424615)) (node (lf 5838659603) (lf 68723570810909) (lf 8121032777) (lf 117659958689846)) (node (lf 123708011454609) (lf 15638143177) (lf 2072701) (lf 123708011454609)) (node (lf 3288653839) (lf 133605092909203) (lf 3522863) (lf 3288653839))) (node (node (lf 9731956875) (lf 8120639541) (lf 68725987057693) (lf 3391859)) (node (lf 1261056277933621256) (lf 139101174472877) (lf 1639378441399271468) (lf 1572928)) (node (lf 100616656707719) (lf 7315529805) (lf 25636634718) (lf 100616656707719)) (node (lf 1466419) (lf 16443416787) (lf 3522875) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 14832803989) (lf 3375425)) (node (lf 10035244958226898321416) (lf 106115288719541) (lf 123709890978005) (lf 3309941)) (node (lf 6107144219) (lf 1581121) (lf 63228563054643) (lf 123159664394326)) (node (lf 3825606697) (lf 15906480331) (lf 8658034753) (lf 3825606697))) (node (node (lf 13355901063) (lf 1089973376620331187) (lf 5973401685) (lf 3244363)) (node (lf 5570224147) (lf 32439015923739) (lf 9298167940976811344076) (lf 3506559)) (node (lf 981870491076804746) (lf 1679561) (lf 13724936101522781667380) (lf 136355683172466)) (node (lf 3959775243) (lf 53331750363153) (lf 3547567) (lf 3959775243))) (node (node (lf 2885902347) (lf 9002857885867424759956) (lf 136904298930377) (lf 3391835)) (node (lf 5704491029) (lf 35738222026781) (lf 123709823844560) (lf 102265050841116)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 13872528070710125199416) (lf 8117414155484147122316)) (node (lf 11611234445) (lf 63228026216531) (lf 3178789) (lf 11611234445))) (node (node (lf 86321394720907) (lf 1515577) (lf 120960977617050) (lf 3342697)) (node (lf 118209782145159) (lf 106115557187757) (lf 15638003880) (lf 138550679928886)) (node (lf 1417385) (lf 1486237360156401674) (lf 14020102025498824769596) (lf 1417385)) (node (lf 166029074677774) (lf 1089990970954113170) (lf 3359031) (lf 166029074677774)))) (node (node (node (lf 1543626759) (lf 11289668611578937106450) (lf 12617996333166656897046) (lf 3522881)) (node (lf 114910844690577) (lf 136901614297257) (lf 139103053766869) (lf 3424633)) (node (lf 3959644171) (lf 1441222253865271344) (lf 1666395090623021106) (lf 123159932829786)) (node (lf 12416524455) (lf 14027432077) (lf 3187075) (lf 12416524455))) (node (node (lf 2751602697) (lf 3825639475) (lf 5973401673) (lf 3244369)) (node (lf 10134659219) (lf 1414163272302936090) (lf 6510338139) (lf 85771570872336)) (node (lf 1286173) (lf 1630279) (lf 136905641320629) (lf 1286173)) (node (lf 12483657899) (lf 14027432081) (lf 3375385) (lf 12483657899))) (node (node (lf 9597722763) (lf 30239992635415) (lf 1794139) (lf 3318163)) (node (lf 1237015) (lf 33539064438813) (lf 123709555343520) (lf 123155772080156)) (node (lf 157236471218198) (lf 5436416009) (lf 136905641238713) (lf 157236471218198)) (node (lf 15906250925) (lf 12470512451469814947858) (lf 3309861) (lf 15906250925))) (node (node (lf 112711552868493) (lf 35737953558569) (lf 53332555817045) (lf 3539307)) (node (lf 117659959222406) (lf 139100906021045) (lf 199018853187658) (lf 123157785346106)) (node (lf 1368103) (lf 14698504331) (lf 139104664395965) (lf 1368103)) (node (lf 4362477609) (lf 5704933397) (lf 3506487) (lf 4362477609)))) (node (node (node (lf 4764917767) (lf 133602945179827) (lf 119311441748119) (lf 3227973)) (node (lf 7674638256168252850312) (lf 1116998273120780468) (lf 139103053766813) (lf 3375485)) (node (lf 102814874558611) (lf 106115288670369) (lf 134156727763122) (lf 138553095848026)) (node (lf 11879653513) (lf 14027415751) (lf 3285391) (lf 11879653513))) (node (node (lf 110512261177481) (lf 7852236853) (lf 6510288969) (lf 3539285)) (node (lf 12013723795) (lf 846779546229620890) (lf 778327) (lf 117657408552976)) (node (lf 10478164998020038606860) (lf 1468220762355195910) (lf 139104933028021) (lf 10478164998020038606860)) (node (lf 3288703019) (lf 123709085556881) (lf 3391773) (lf 3288703019))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3490145)) (node (lf 712727) (lf 68723839311925) (lf 196819561267238) (lf 138548935098396)) (node (lf 106113677893777) (lf 13490512009) (lf 136905573990584) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 133605361361107) (lf 3440943) (lf 8707709976289488486540))) (node (node (lf 139279) (lf 8120639543) (lf 68725718605853) (lf 3285391)) (node (lf 1261056275651919880) (lf 106115557138589) (lf 1941613) (lf 117660629778496)) (node (lf 3691307015) (lf 6241755211) (lf 139104060407996) (lf 3691307015)) (node (lf 106114751733905) (lf 102762974726248130400632852) (lf 3440955) (lf 106114751733905)))) (node (node (node (lf 13355786375) (lf 133603213631667) (lf 118761685926038) (lf 3162439)) (node (lf 3422724115) (lf 1531963) (lf 123709890863261) (lf 3383707)) (node (lf 120409073885339) (lf 106115489988768) (lf 66528306159669) (lf 138553498501216)) (node (lf 15637749897) (lf 1663175) (lf 3416479) (lf 15637749897))) (node (node (lf 1006739467) (lf 16443154611) (lf 123709622509769) (lf 3473751)) (node (lf 14161436819) (lf 102816283967642) (lf 12987084341976450662480) (lf 133050571571216)) (node (lf 103914654638221) (lf 14430036103) (lf 1135043461982617780) (lf 103914654638221)) (node (lf 7315267629) (lf 63227757764691) (lf 3440927) (lf 7315267629))) (node (node (lf 13624500363) (lf 101167352135846) (lf 121510733439131) (lf 3457383)) (node (lf 3691175943) (lf 68723570745373) (lf 8121032745) (lf 119858981978166)) (node (lf 105563922071696) (lf 14564270217) (lf 70926889558077) (lf 105563922071696)) (node (lf 2886000655) (lf 133605361344659) (lf 3162419) (lf 2886000655))) (node (node (lf 9731956871) (lf 4362543145) (lf 68725718556701) (lf 3424627)) (node (lf 1269787) (lf 139101174472861) (lf 139104127393965) (lf 133053792796736)) (node (lf 11275657350) (lf 5436448781) (lf 8658067577) (lf 11275657350)) (node (lf 32439284441139) (lf 14832836821) (lf 3244349) (lf 32439284441139))))) (node (node (node (node (lf 1204363) (lf 63225878470707) (lf 1761367) (lf 3440961)) (node (lf 10035389090457605750792) (lf 136901614297269) (lf 123709890977997) (lf 3342709)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 1666395641519816786) (lf 1753174)) (node (lf 7046832169) (lf 13758980237) (lf 8657838145) (lf 7046832169))) (node (node (lf 13356032135) (lf 1089971177462849682) (lf 53332287348809) (lf 3293515)) (node (lf 3422773267) (lf 11584825526706189451290) (lf 8265136760400524181660) (lf 3539327)) (node (lf 981886983818403986) (lf 1745097) (lf 13724936103172250435636) (lf 138554706460786)) (node (lf 483371) (lf 1513262256791060552) (lf 3383707) (lf 483371))) (node (node (lf 5033385995) (lf 1499191) (lf 1008925627905638600) (lf 3490139)) (node (lf 117108525670547) (lf 68723839311931) (lf 1013430876934635680) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 13872528070710125068344) (lf 8117414157133615890572)) (node (lf 15906218155) (lf 50033618214931) (lf 3195173) (lf 15906218155))) (node (node (lf 95117487743115) (lf 35737953558581) (lf 120960977551514) (lf 3391851)) (node (lf 100065692762246) (lf 106115557187741) (lf 7315677259) (lf 105565599039546)) (node (lf 1482921) (lf 14698520779) (lf 14020102025498287898684) (lf 1482921)) (node (lf 1450033) (lf 5973385299) (lf 3408183) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 11289920813158069854226) (lf 12617996333166656798742) (lf 3547567)) (node (lf 7674566190327676371080) (lf 136902151184565) (lf 121510733455517) (lf 3449251)) (node (lf 6107127819) (lf 106115557171377) (lf 134706483585203) (lf 1785946)) (node (lf 11342766217) (lf 15906611405) (lf 3195139) (lf 11342766217))) (node (node (lf 4899086345) (lf 4094074931) (lf 8120901719) (lf 3293521)) (node (lf 10403094675) (lf 1414162721943142426) (lf 794719) (lf 100065222246416)) (node (lf 10478020865789331144716) (lf 5839069255) (lf 139104664576213) (lf 10478020865789331144716)) (node (lf 11544125578) (lf 15101206729) (lf 3424537) (lf 11544125578))) (node (node (lf 10403029131) (lf 1396146674501828646) (lf 51133398278171) (lf 3375457)) (node (lf 188435) (lf 68723570860077) (lf 942179) (lf 1277980)) (node (lf 157236471218190) (lf 14027399367) (lf 136905641107641) (lf 157236471218190)) (node (lf 12684992653) (lf 120410953392339) (lf 3326245) (lf 12684992653))) (node (node (lf 918828891648401546) (lf 4362543159) (lf 53332555817037) (lf 3178861)) (node (lf 3825393685) (lf 103916399599773) (lf 199018853187626) (lf 1523770)) (node (lf 3691323431) (lf 119860459298954) (lf 139104597410012) (lf 3691323431)) (node (lf 3288670225) (lf 7852466261) (lf 3522871) (lf 3288670225)))) (node (node (node (lf 9597689991) (lf 102816485367955) (lf 119311441649815) (lf 3260741)) (node (lf 7674638256168252833928) (lf 1116994424628740264) (lf 139103322218709) (lf 3391869)) (node (lf 120407060603027) (lf 869298094524989600) (lf 16309174450) (lf 1835104)) (node (lf 15637815465) (lf 1712331) (lf 3293443) (lf 15637815465))) (node (node (lf 92368641532038) (lf 12416622771) (lf 8120967257) (lf 3359063)) (node (lf 14161207443) (lf 103366643826858) (lf 1843297) (lf 119856431841296)) (node (lf 103914654638235) (lf 14430052551) (lf 136905641074869) (lf 103914654638235)) (node (lf 4094009387) (lf 123709085524113) (lf 3490077) (lf 4094009387))) (node (node (lf 11476787339) (lf 101717107957911) (lf 12765570287955624935450) (lf 3514795)) (node (lf 5838921751) (lf 68723839311917) (lf 196819158614054) (lf 102266795671606)) (node (lf 123705863938193) (lf 14564335817) (lf 136904768684216) (lf 123705863938193)) (node (lf 3288686631) (lf 133605361377491) (lf 3457327) (lf 3288686631))) (node (node (lf 122891) (lf 4362543157) (lf 68725987057749) (lf 3482023)) (node (lf 1261056277933637652) (lf 139101174472885) (lf 8389501005) (lf 119859653066816)) (node (lf 450599) (lf 7315497035) (lf 1139544861982818492) (lf 450599)) (node (lf 105564995944616) (lf 14564368595) (lf 3473723) (lf 105564995944616)))) (node (node (node (lf 10134610055) (lf 133602945163411) (lf 118761685827734) (lf 3211591)) (node (lf 5570207763) (lf 33539064487979) (lf 139103322218653) (lf 3408255)) (node (lf 120409073868947) (lf 106115221553312) (lf 68727329415221) (lf 1982578)) (node (lf 8560118009301034123400) (lf 1630351) (lf 3449251) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 12685090997) (lf 136904298930391) (lf 3490135)) (node (lf 1220629) (lf 1548349) (lf 123709890961569) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 117661167575174) (lf 2039929) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 47834460741651) (lf 3473695) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 101167352135830) (lf 121510733373595) (lf 3178857)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 1621361843598065704) (lf 123157516910646)) (node (lf 123156108116112) (lf 8560262142083443769480) (lf 68727329366077) (lf 123156108116112)) (node (lf 166029477363750) (lf 981902380739747986) (lf 3277107) (lf 166029477363750))) (node (node (lf 79174434898054) (lf 66524816023593) (lf 68725718491165) (lf 3473779)) (node (lf 1946378259) (lf 7084401006900703232156) (lf 16913375436) (lf 136352327729216)) (node (lf 1384489) (lf 7315628109) (lf 8658067553) (lf 1384489)) (node (lf 63225610018867) (lf 16443449557) (lf 3277117) (lf 63225610018867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa395c3d70835 0x1a742dc472d86ae 0x534397c6050b73 0x1cce34785d48e63) (w 0xc2a39ac69d0c09 0x10dc38b47378e5e 0x4440a647398e42 0x1c4c37884ad0e77)) (q (w 0x1cfe02b807e8e7b 0x182a306c5a50c19 0x1d062e0830d0b46 0x1a323a1c0fd0571) (w 0x181e30387458d1e 0x194a3a3c3570895 0x12f2329c68d0d1e 0x16e4327468d895e))) (q (q (w 0x169c34d857a8e93 0x1d3634e869a8e97 0x12f43a7c57b0c9e 0x17c634e85f08ea3) (w 0x135c32ec5a10cb9 0x1d363a6868a8ea7 0x1cd42e847558af6 0x1d5e1c0872c8ba3)) (q (w 0x1d661d683b10655 0x77a2e1c5a50b85 0x87415b475b82ee 0x1c3c23986ce8ebb) (w 0x1a96352857a8ebf 0x16fa3b0c5c10b46 0x1b3a3b1c5d70cee 0x33412f4765858a)))) (q (q (q (w 0x1da6088814e8ecf 0x223b5c1a703c1 0x1a442ee476d8442 0x17760b1820f0b8a) (w 0x14f23b7c271049d 0x6c01c47718482 0x1dd63b1814e8ee7 0x15c23bbc2370445)) (q (w 0x1d5a3bcc1c3038e 0x119426484cb07ee 0x1a2430a475788ce 0x14523bdc3230c96) (w 0x1cbc0a8477d8a52 0xb9c379477f8616 0xbcc37347818e02 0x1a523c0c78105fa))) (q (q (w 0x195c32a45a78b4e 0x17a23c1c60b0cab 0x1d2425d459f8b3e 0x193c34e86428f0b) (w 0x1e1e34c85f28c87 0x72418047898b76 0x186a3c5c31b063e 0x1e362e783230b36)) (q (w 0x125c3c7c3af0655 0x1e4626484cd0936 0x15ea3c7c4870f1d 0x125c19546a18d42) (w 0x73418e47938936 0x119a3cac2fb0aea 0xc2a3cbc49106ce 0x12243ab47838f06))))) (q (q (q (q (w 0x1e6e2d085d68f33 0x49a304c60903c6 0xcaa093c129000e 0x1a742f241298756) (w 0x181e30385468bcb 0x170412985a30bd9 0x18ee347863a8bdb 0x1e7e207879d8b7a)) (q (w 0x18de345869d0c6d 0x1a8a3d0c59f0b79 0x1e8e2bd85d70cee 0x78c2edc5a50bb5) (w 0x124419547a58c82 0x1ea634c86968f4f 0x5aa2d1c5a30b81 0x65c2a945c18322))) (q (q (w 0x8442ca85de8f57 0x184419145958b96 0x58c2cd85ce8f5b 0x173e1b684668b37) (w 0xada3d7c5290aa9 0x1ec617283190382 0x15542ab852d0b81 0x1ece17482b88b83)) (q (w 0x179a3dac3d90839 0x1ede12a82ab0f0e 0xc2a3dcc5290a25 0x1a6432246098c12) (w 0x52e3d0814a8f77 0x5422f4c7330bd1 0x16862eb85a10b7e 0x1c0a2ebc79f02a1)))) (q (q (q (w 0x118a399c4b50966 0xb1436a47bd86da 0x1cd434d47bf858e 0x54239ac57b0616) (w 0x41438647418e82 0x16840f147c18d9a 0x1f0e3b081508b43 0x1f1638b85830e41)) (q (w 0x1f1e1718213056d 0x1b3438e84750e19 0xb440d382ac8f93 0xa640b382948f97) (w 0x5940b48296852b 0x1f360f8830c8533 0x17d43e7c68f0cf9 0x4740af47d18a12))) (q (q (w 0x1f5634e86788fa7 0x1f5e1af83cf0655 0x1f6633d86990bcd 0x19e23edc1fb056d) (w 0xae22d3c5650b4e 0x79233cc237047e 0x70c0d745e98bd2 0x162a3eec2b9057a)) (q (w 0x42e287df8d22 0x68c0d487e182c6 0x19ee34c867a8fc7 0xc2a3eac7d50d15) (w 0x23f2c1e10ba2 0x12aa2c5c58d0b16 0x69c378458d87f2 0x16962d285fa8fcf)))))) (q (q (q (q (q (w 0x135a2fdc51b0ac9 0xafc2b947e982ee 0x12343d347eb8a32 0x1fb61ff85388f4f) (w 0x9d4069814b04a1 0x1fbe11e85728297 0x11923f8c0750d71 0x19dc33547f3823e)) (q (w 0x199e34c86668cd7 0xfec1f047f58bce 0x1fe626784f28fef 0x167415f85f30559) (w 0x19f434786688b3b 0x19f628384ed0cd3 0x18c23fdc5a50551 0x1ff630886318d22))) (q (q (w 0x1e3a310c6910c41 0x1324266878f890a 0x20061ae80968fff 0x1aea401c2e90ae5) (w 0x9d437f480583e2 0xcdc21c832a900f 0x107a404c421083a 0x11a2405c43d066e)) (q (w 0x1a3c32d480d87ae 0x4a61d781288cb7 0x203e1d083370655 0x1b1a408c4870655) (w 0xff4195481385a2 0x8401383a0902b 0x20661c18464902f 0xcaa40dc3670655)))) (q (q (q (w 0x10f4195481d87fe 0xcf4210481f8872 0x208e222832a9043 0xa6a3eac7d50a8d) (w 0x4a4262482582ca 0x20a61fc832a904f 0x15442ab82410a75 0x20b624288109057)) (q (w 0xaf2417c42f0a8d 0xd9c1d0483183f6 0xe561ca841a9067 0x20d620a83cf104d) (w 0x139241bc2370525 0x20e62a885550336 0x5f241dc1970aad 0x98c41ec25f031a))) (q (q (w 0x21061cc841a907f 0x8fc18e4843899a 0x1f7c3084845863e 0xac308c3230002) (w 0x3e406280c1005e 0x8e418d47df81ee 0x1f82423c7770446 0x14f2102c1fd040a)) (q (w 0xa5a424c56d0486 0x212e18e831b0326 0x213626683890991 0x213e19283290892) (w 0xcac1ff85010add 0x214e10e82bc90a3 0x58a42ac2e50575 0x72418d478d8f1a))))) (q (q (q (q (w 0xd5c2644857863e 0xffc2b748598996 0x2176294856e90b7 0x12e201ac0350655) (w 0x87413147838f06 0x2186201851090bf 0x15ca431c3d508ca 0x66c2aa48658912)) (q (w 0x1d4357419b8aa2 0x16562ca816290cf 0x21a61c483910121 0x534435c7490971) (w 0x206640c846890db 0x21be25a80d50299 0x16ea438c21d0a2d 0x1d342a348738d32))) (q (q (w 0x21d628d874d8af6 0x1a7a43bc74f0971 0xa0c07c48798f76 0x1e24156487b805a) (w 0x21fe081886f10fb 0x542440c43f0839 0x14e2441c2510f42 0xc22442c23d0a1e)) (q (w 0x1432303c5850c0e 0xe2443c4f3054a 0x191200ec01d06aa 0x115c39d864590e6) (w 0xeec30848738222 0x1a8c2bd43bb878e 0x208e22188228d47 0x222611e8243056d)))) (q (q (q (w 0x53225ec7490979 0x10ac3cf47498206 0xe2445c86f01aa 0x5e04b8093002e) (w 0x190e22a86430971 0x942446c21d0a25 0x1e740a8488f8f42 0x12f40a6479d881a)) (q (w 0x22463b0814c897b 0x3843cfc79f0299 0x225621b84b89127 0x15ea44bc18b02f9) (w 0x226634c869f8d3e 0x444448489b8d2e 0x227e03987c2913b 0x1a5c34c86510971))) (q (q (w 0x228623888768d2f 0xc8a2b0c89b0ac1 0x195c31f461b8c36 0xabc2d286a68c7f) (w 0x183c2f748a38af6 0x15ec12886a70bdf 0x229606b82750c1f 0x229e20d80250839)) (q (w 0x242454c265063d 0xa342ab40318062 0x22b621f88389157 0x5f2457c43f0989) (w 0x22c612e825f0046 0x532459c1111145 0xe2c26248b581c2 0x1d542a448b7871e))))))) (q (q (q (q (q (q (w 0x186432686848eab 0x97245cc3230a4a 0x185419148bb8512 0x17ce44c85f28c2b) (w 0x90c15c4899855a 0x22fe08882ae917b 0x1a6c34e864f0975 0x1a76238869b8af6)) (q (w 0x1072460c19109c9 0x186419148c38896 0x145c11e853c8c33 0x1ff419148c58a22) (w 0x191e32b86468ffb 0x942463c12108d1 0x17cc15548c981c2 0x232e24b856e8be7))) (q (q (w 0x1152466c46b0d35 0x133243cc57b10f2 0xae2467c4cb07fa 0xa2c2aa48d185ce) (w 0x1dce0c7877291a7 0x1cea424c4031091 0x12bc3b4473b8966 0x1e0e2c3878291ab)) (q (w 0x222a450c4ad1141 0x12bc25e488b895e 0x190e2568642897b 0x234ec4af0d39) (w 0x166400045978b2e 0x163e2c780008b33 0x22c8c5910001 0x16a402540018b26)))) (q (q (q (w 0x164e2e281628097 0x58a2d4c5c702c5 0x172c0b145c58b92 0x58e2e681628b8f) (w 0xc8a2e4c6130645 0x18d41fa43238c2e 0x15ee353857a87eb 0x16222e5c6a90b11)) (q (w 0x1a642da45898d56 0x12e34c804a8b6b 0x16aa2d7c68f0b5d 0x195c2d845ab8cee) (w 0x16de32b85b68b63 0x188a2e6c6910c39 0x1a4c2c746138d26 0x16a634985a88b1f))) (q (q (w 0x18ca2e4c6930b91 0x1a242c846178d12 0x171634485c48b23 0x230ac6890c29) (w 0x19d42e340018cea 0xc8e33a83228b8f 0x18ba30ec64d0c4d 0x19342cb46238c9a)) (q (w 0x186632686188b2f 0x16622f1c6030bc5 0xfec44245998c06 0x189e1c585008c07) (w 0x21ca317c4b51169 0x15fc45046338966 0x19362bf869c8c6b 0x144a11dc23b0195))))) (q (q (q (q (w 0x195e28883df017a 0x19d626d84dd0f19 0x20fa33bc059035d 0x1f72344c005016e) (w 0x1812347c0070176 0xcb41d046918e96 0x1a662cb85e08d27 0x1a9434ec5a310dd)) (q (w 0xdae1b584668d4f 0x18de2a386370819 0x2182354c1050c5d 0xfec28b46ab87f2) (w 0x74428048618a26 0x221646588738ae6 0xc32450c2f90639 0x2dc1ef48b58d22))) (q (q (w 0xed40ab84ca9197 0xee428a48d7893a 0x236e082886e91b3 0x97246ec2e90ae9) (w 0xee423248df8316 0x354437840d01fa 0x238635285a30c7e 0x1592471c21d0fb9)) (q (w 0x35c31b48e59136 0x239e34883088c6f 0x15ca454c1e71151 0xbcc2b948e987f6) (w 0x1d9e0fd876691d7 0x198a31bc2750c6d 0x3543ce46638c32 0x4dc0ae48ed885e)))) (q (q (q (w 0xc6c0e481f891df 0x7ec28448f1863e 0x23d606a87c291e7 0x14cc439c8730add) (w 0x23e607e846691ef 0x1cd247dc3b90839 0x11d422a48fd858e 0x2f434448ff820a)) (q (w 0x240612185388d13 0x15d2481c1fb0571 0xf32480c56f1202 0x133c27647fd8ffa) (w 0x1284251832a920b 0x241e2cd86728943 0x216e48083fd10b5 0x107c20d80b707c5))) (q (q (w 0x14bc1e885109213 0x14c629885129217 0x120630a864b0901 0x13b2325c3510895) (w 0x6ba1bfc37f06ea 0xaea486c2bd05e2 0x8e4113490f85d2 0xcaa488c2bd0576)) (q (w 0x1e140a649138676 0x17bc0fd82508f0b 0x245e302830c922b 0x246623380bb07c1) (w 0x1a3a2a0c5410ac9 0x70433b468f817a 0xd3c484491b8572 0x33447d434f864e)))))) (q (q (q (q (q (w 0x247610e825c91f7 0x1fae3a687eb0611 0x124e249848f0655 0x8a248fc28b0631) (w 0x24861318261046e 0x10ee220843b0655 0x1cb61fe83890e59 0x118a491c53b0aa9)) (q (w 0xb1c18449199232 0x14d41438552924b 0x14d41768572924f 0xaec05c82269253) (w 0x1f3c283492b856e 0x86c131492d8d42 0x24c6121853a925f 0x22ba499c0fd1121))) (q (q (w 0x14ea1c0c3810706 0x145a49ac4e502ce 0x7442b9493787ba 0x24ee069814c9273) (w 0x24f61c7838508c5 0x10ea49fc49110b9 0xcaa4a0c3d7127a 0x87415c49438712)) (q (w 0x14b410c8514928b 0x10ec4a0893e928f 0x25061728318927f 0x39a4a4c21d1161) (w 0x65c272494b8006 0x253e1c2856e929b 0x20e24a8c3671231 0x149a4a9c3270a66)))) (q (q (q (w 0x2556283850d0462 0x25424abc8f70655 0x124c23349518652 0xc9c19b890892b3) (w 0x194e32984b892b7 0x257626e817309a5 0x17724afc0e102a1 0x55418d4961845a)) (q (w 0x2596145831a92c7 0x11924b3c3831029 0x38c20e49698172 0x14ac288496b87b6) (w 0x88a4b7c3d112db 0xe0c41449718472 0x8362ef820c9053 0xf8a4b9c1fb0a19))) (q (q (w 0x1464285497587ee 0x25e6194850092ef 0x102a4bdc3c50819 0xf6c20d497d878a) (w 0xf143ce497f866e 0xcdc20d479d81aa 0x7ec12e498187ae 0x261629a85549307)) (q (w 0x220a4c3c3ff0aa5 0x17bc129498981a6 0x263605e83e09317 0x15c24c7c3ab1045) (w 0xffc29d4991839a 0x11524cac5531327 0x2dc0044997820e 0x107a4cdc0231333))))) (q (q (q (q (w 0xbcc361499d867a 0x267e23884730dca 0x1e0e16c847b0f05 0x1662371c2810dc5) (w 0xc224d0c109021a 0x164a4d1c27905aa 0xcaa4d2c1e903da 0xc224d3c49d0932)) (q (w 0x58a4d4c2c104ee 0xaf24d5c1e903da 0xaea4d6c2bb0472 0xfdc28849af823a) (w 0x26ce19589b187fe 0x15ca4dac3f707bd 0xff440849b78472 0x119c05d84629023))) (q (q (w 0x175e06a85d69373 0x132a465c3f71195 0x7cc45049bb8766 0x88611082b89143) (w 0x724dec5870d49 0x26fe0478093032a 0x270610c852d0a25 0x270e15d80b9056d)) (q (w 0x5040a181cf00dd 0x50608387ca80df 0x271608284b3029d 0x271e19e807d0741) (w 0x78a4e4c7a708c9 0x39400449cb82da 0x24d441c49cd81c6 0x176c4e549359056)))) (q (q (q (w 0x273e11e82269397 0x94a2e2c5c50c49 0x266c20f47d98fb2 0xff4232499b8836) (w 0x274e257871693a3 0xd4440c89d10655 0x17a4e8c421083a 0x224eac4670722)) (q (w 0xfe44a149d7816a 0x158a4a1c46908ce 0xf5c28b49d989f2 0x144411e851693b7) (w 0x6dc3f049dd87ae 0x27741118516836f 0xfdc20f422387ae 0x97a4efc33d1042))) (q (q (w 0x5f40b3818d0452 0x5c43f049e19242 0xe3c253417182f2 0x20c24f1c5730ae2) (w 0x20c60ef82550342 0x77a4f2c67b0a15 0x81c12749e78bb6 0x17462e881de93d3)) (q (w 0x27ae1ad8353083d 0x17a4f6c56d1261 0x24820e9c1c703a6 0xae24f7c9e10042) (w 0xfe4233490d921a 0x14024f8c8c707c2 0x5b44c149f3839a 0x176c2d281df0552)))))))) (q (q (q (q (q (q (q (w 0x27d606180fa9307 0x27224fbc3f907c1 0x27224fcc32b07aa 0x23a6193848d11d2) (w 0xb2e0fe82cb0551 0x27ee26684990251 0x17262e4862b074d 0x132a4fec4fd0ae9)) (q (w 0x274c26489ff931e 0x280e1a8833e9403 0x18e03080630fc1 0x2232502c4cf0a11) (w 0x1e8c0f24a078a52 0x28260bb86de8f47 0x1b3a505c0e10819 0x220a506c6ef0206))) (q (q (w 0x1fec2bd488381c2 0xf8a507c2c70ff7 0x14e2508c45d07f2 0x284e2ba85710806) (w 0x1dc628988610ee1 0xae2329c6530a8d 0xada50ac2bd0386 0xbc44954a17847e)) (q (w 0x286e3bc81ae9433 0x285a49cc9390add 0x11cc36a4a17846e 0x10dc3694a1d88e2) (w 0x288621b8712943f 0xa4a511c4fd0ae1 0xf4c1954a258336 0xca41f188c287a7)))) (q (q (q (w 0x6ac15d48c3864a 0x1b2c23d8714944f 0x14a42b84a1d943a 0x28ae171831a9453) (w 0xc6a516c38f0a01 0x2362517c2e3142e 0xc9c25448d98a32 0x28743e44a31864a)) (q (w 0x2876148831e8f93 0x28b62b88a2d0ae5 0x108c2644a338482 0x229c0734a3588d6) (w 0xedc1954a37883a 0x1e9c25343b5876a 0x100c25083890f26 0x15541ad88c08713))) (q (q (w 0x23042ab43b78aa6 0xedc29d83ff064e 0x26be17989ae87ff 0x15d251cc2e90631) (w 0x48a1c4c5710712 0x161c43b4a3b80b6 0x10ac25b89d3147b 0x29061488a38947f)) (q (w 0x1192521c15d0999 0x69c2774a45823a 0x18de2178636948f 0xb6017802d0f19) (w 0x972524c28b1281 0x1d4c3514a4b8516 0xa2c2ab4753899e 0x10bc215871a949b))))) (q (q (q (q (w 0x294621b8704949f 0x8a2529c289063d 0x295611e850f017a 0x293e5278a510e11) (w 0x97a528c23d04b9 0xa2c469841d14aa 0x97405a822894af 0x14042bb4a5984c2)) (q (w 0x155a52dc329092e 0x293a52ec41b06a6 0x1f2252fc4230aae 0x1c2530c46b08ca) (w 0x7d40b54a6380a6 0x10e40944a6583e6 0x207c26644398996 0x1b6e06a86da94cf))) (q (q (w 0x29a630d80770b31 0x189a408c43d1021 0x10544654627839a 0x27b620189ec9197) (w 0x17ea508c0bb1421 0x12d450545fb8afa 0x25ee258897a9417 0xd3a47fc4b311fd)) (q (w 0x12cc3b4434f86ae 0x268e2be89a28ed3 0x26f24afc4b512bd 0x161c18449bd895e) (w 0x29762208a5c94d7 0x23b243ac57d10e9 0x12cc3ce48ed896a 0x175e25a85d68f3b)))) (q (q (q (w 0x3b2353c4b50d4d 0x25f2075c0eb000a 0x11044ad40ed8962 0x23f62c088fc92fb) (w 0x1cd2507c581141d 0x71c2804a6d858a 0x29c614c894094df 0x29ce02d845f06dd)) (q (w 0x14f6430853d0a25 0x29d600180050245 0x11921dfc3bf0c31 0x133c2694a7788d6) (w 0x29ee14c831894f3 0x234a53ec2850631 0x140be4a7f9046 0x7c1304a818452))) (q (q (w 0x27e43d3836a9507 0x27e619783ba86d7 0x1c12542c2430aa5 0x2a1e38c870d12f6) (w 0x57a544c3fb0839 0x2cc15c4a8b8272 0x19de33b82b8951b 0x1f1e17181690f8e)) (q (w 0x14f2547c21d0ee1 0x127440f4a91843a 0x2a5601280e89527 0x2a5e4a4818b1239) (w 0x14ea54cc21302d5 0x146c38f4a9b87f6 0x171c2ff4a9d8e46 0x2a7e41184c48bff)))))) (q (q (q (q (q (w 0x270c15d805b0249 0x2a8e06a897a9543 0x1442552c4031269 0xf5c4534aa787ae) (w 0x2aae08e84669553 0xaf415d82ef1531 0xbac10982b4955b 0x7cc0fa8a98856b)) (q (w 0x2abe05982bc85d7 0x87448e802304bd 0x5ec54c825e9563 0x10fc0744ab38046) (w 0x180c5088572956b 0x10841a88814956f 0x10bc4bd4815883a 0x284c4bc85389573))) (q (q (w 0x24f42804979945a 0x117e22f8aa09577 0x155a541c0211505 0xe82550c35906ae) (w 0x84c29d43398672 0x46415a4abd843a 0x25e40e68a12856b 0x29de1dc8a76957f)) (q (w 0x17ee2be889b0bf5 0x226e22a88d90ac9 0x155a46cc9951499 0xae24c9c5531326) (w 0x22f4446499585da 0x22f608186ca911b 0x1422560c14f0ed2 0x81c2678a470cd2)))) (q (q (q (w 0x2b0e0d382a88cd3 0x14a42a94ac58f0e 0x2b2617e815e958f 0x93a45ec1111179) (w 0x133c0bb8a470fea 0xba415b47f5840e 0xddc1f586629597 0x14241a3818709be)) (q (w 0x134c26b84f30a1a 0x133c0d387f503be 0x17ac335865d0f36 0x81c12785e70cf6) (w 0xba42b8466382ee 0x2b360d386d68feb 0x1ba2567c5830ea1 0x34c36d4ad181aa))) (q (q (w 0x7843b187688db7 0x2b5617b831a95a7 0x15ea569c07515a5 0x69c56949e793ce) (w 0x27461eb89d095a7 0xc2256bc0e104a5 0x191447f4ad984de 0x2b7603b859695b7)) (q (w 0x1d02543c63f150d 0x1a1a56fc1f100ea 0x8c410785230bc6 0x2b8640286fa8a47) (w 0x1c820fbc19303ed 0x9c445a4ae38b0a 0x2b9610e8514916b 0xc72573c0b50839))))) (q (q (q (q (w 0x5a44124ae983e6 0x2bae2dc85ac904b 0x444576c075029d 0x2bc623b861895df) (w 0x2bc2535c28114d5 0x240c2854af188f2 0x240e05182108a17 0x3ca579ca4f0e99)) (q (w 0x19ac2774af5819a 0x7600e809095ef 0x1f0a086c10d0b15 0x40c3644af9819a) (w 0x239e25788e695f7 0xed257ec3b30999 0x2bfe26684c90932 0x2c0628b886107bd))) (q (q (w 0x226e3d487bb1135 0x1d5e24581590ead 0x54e156878902a5 0x14b6296828f0aa9) (w 0x1842581c0dd0b15 0xfcc04d800d0692 0x12ec2b2837d007a 0x4cc0a7814d0972)) (q (w 0x168c32a8695026a 0xaac2fc85f10b6e 0x12bc168810308f6 0x11c43c2403d8afe) (w 0x26e2bf84af0222 0x265a09fc1cb027d 0xfac29343f388e6 0x149e4e98af28977)))) (q (q (q (w 0x15ca0a3c401028d 0xbec0b545b78a52 0x2bce0d381de932f 0x134c26b834709bd) (w 0x7940a48254960b 0x436084810c960f 0xb3c0ba816f0b26 0x228c15482cb160e)) (q (w 0x15ec2d285ef0bb6 0x2c0e06c8b028597 0x2c2657e88d71045 0x2bf450084871045) (w 0xa3c18d4a0182b6 0x2c3623885649617 0x13323fdc1a70ff5 0x126424e81291046))) (q (q (w 0x133424e8822961f 0x161c4734b118996 0x142425d850c91cf 0x2c4e17b89968977) (w 0x26ea56ec07915b9 0x69c45149bb82b6 0x2c5e3b181e0962b 0xab415480a712c1)) (q (w 0xedc11e83fe92c3 0x1d9e3b382aa9633 0x2c6e120823f0ae1 0x253258ec4cf0a19) (w 0x25363d78ac706b6 0x14d4272835b0aa9 0x8542984927924e 0x2c7e23585728a63))))))) (q (q (q (q (q (q (w 0x15142a483ef0a49 0x149648384fa87df 0x28b2483c37709f5 0x199c2794b218a6a) (w 0x2c12591c4cf0d3e 0x972592c59b0cca 0x2c42593c239047e 0x26aa594c3b302ae)) (q (w 0x21ac5774b2b95ba 0x842435c57f08e2 0x70c18146998d32 0x44a596c2b9057a) (w 0x792089c5910b66 0x26aa2c8c1510ec6 0x29c34c45b38b2e 0x384447862e8d33))) (q (q (w 0xb7e2ff82de8ec7 0x15522ffc4e10aad 0x1d4356488f92ee 0x25040e0885492ef) (w 0x21b6082886c965f 0x27141e289e50b75 0x2cce2018abc9663 0x111a59ac9ed0aa9)) (q (w 0x15542a983fd06b6 0x239623888e4966f 0x201a371c26f0dc5 0x14a432b480784de) (w 0x191c20484549673 0x2cee03a86ba8813 0xf9c1b9807914d1 0x115422b89c50796)))) (q (q (q (w 0x21dc3dd83490b86 0x11cc34f869b0af6 0x1d435f43cb820a 0x1a94204889094d3) (w 0x11cc436440990ee 0x18fc227840c88e7 0x113e35288771122 0x1ada33bc677056d)) (q (w 0x1c8a436c6c108e2 0x49259ec6cf05b2 0x4143874b3f80aa 0x272c1304b418d9e) (w 0x2d0e2e189c49397 0x272a204c1110811 0x272e3e1857b019a 0x22642d181d90ed1))) (q (q (w 0x44416386a511fa 0x5b41328260968b 0xa8e15181e0968f 0x2d1e0f18b470619) (w 0x4925a4c5a31389 0xc225a5c003000a 0x2a644ca4b4d967a 0xbbc513499582d6)) (q (w 0xc002812a944f 0x2d3e15f81d48257 0x2b4a5a8c1110dad 0x17a412a4b5383e2) (w 0x2d162c08b448bd3 0x15525aac065011d 0x1042cb4abd957a 0x2d5e24a85748083))))) (q (q (q (q (w 0x1b1a536c58714d9 0x7ec12a47818f02 0xef43084b59856e 0x22ce0d388b296b7) (w 0x27e620689f9081d 0x116245fc1a7117d 0x5aa5aec10f06c6 0x5dc53c4b5f8382)) (q (w 0x2d8e174897896c3 0x28b25a1cb430c91 0x1c4a5b2c16905ee 0x1bc439486d30282) (w 0x1b4c08187ca96cf 0x1c8a5b4c6f10e52 0x69c3774b6b8afe 0x59c0b481f896db))) (q (q (w 0x18c631883cc96df 0x2ba257dcafb0dd1 0x3542274b7185ca 0x1d43e1444f8856) (w 0x272a5bac6b516e7 0xa140b549cb80ea 0xc6c0f981f516ef 0x11cc3694b79863a)) (q (w 0x10dc3784b7b8e26 0x2dfe03a86b096fb 0x1b4a5c0c7c910ed 0x1d40a84b8388f6) (w 0x2e1e1b78338970b 0x5aa5c4c42b0e15 0x2e0c3944b8b83e6 0x2e1606a8b849707)))) (q (q (q (w 0x2872576caed0d69 0xc7a5c6c1f502aa 0x247446c4b8f82aa 0xa240b3818b032e) (w 0x2e4e5938a589723 0xc5e0aa81f3062d 0x23825cac2f502d5 0x1c3a470c87708d6)) (q (w 0xbf44b14b9788e2 0x1ebc1ad84e492c7 0x13842234b99958e 0x2e6e56387af1362) (w 0x238a4a4c28b1291 0x2e7607480070166 0x2e7e10e8ab104be 0x1c3a470c42b11c1))) (q (q (w 0x2d5c0af4ba1889e 0xc6c18c81f3039a 0x2e9603a879c9747 0x2e825d3c7150d82) (w 0x7c42f48e191c2 0x2ea63e3853c9743 0x3a24a4c21d1292 0x97c28b817b07ba)) (q (w 0x15d25d5c2891176 0x29540af84951576 0xc6c18c8a2d03ea 0x23a44c64abb82ca) (w 0x47424a8a450572 0xe40f9809091d3 0x57c396804f00aa 0x118c09c812314ea)))))) (q (q (q (q (q (w 0x293440d83d7101a 0x87c52e896f09ca 0xf5c4ed816b10ae 0xe74231472d93ba) (w 0xf5c4d886ab0e56 0x2314145872c8d57 0x12dc395c3d70d56 0xc640fa815e8e5b)) (q (w 0x5940b383010636 0x4e409d896492df 0x206c1eb880d08c6 0x1aac4628a5d12de) (w 0x275a09dc28907ae 0x4ec39646ab8f7a 0x1cb647084b70e0e 0x234c2a9844109c9))) (q (q (w 0x72c0a2498d8516 0xc624eec2f90632 0x29160f98091039e 0x291425289dd02bd) (w 0x1d1c192816b10ae 0x9c00d841f0896 0x4ac0728a8304c2 0x193c44a8b66894b)) (q (w 0x1f242dd85b90f0e 0xc5409f49dd896e 0xbe418b413f85f2 0x295446588d2862f) (w 0x7d45c7896e91a7 0x10c421a87fc948b 0x22fc22a84b90156 0xdcc3c387bb0c9e)))) (q (q (q (w 0x18cc04d85bb0b72 0x26e08884710e76 0x18ce25c8b970e45 0x1d435b88bf0d61) (w 0x19642e185a502a2 0x44438a4b678c66 0x5342b28b8f8de6 0x196432885c30f52)) (q (w 0x247c3e482bf0972 0x108c5b381f3062e 0x146452e84e5149a 0x7ec10a816b11a6) (w 0x33425b88b1131a 0x12dc39c8b668ca3 0x2df43a48a1e972f 0x27763e489dd10ee))) (q (q (w 0x8545cb816b062e 0x1cb425b88b103f6 0x5545ca831a943f 0x194450f4317862e) (w 0x334470872d0e0e 0x21b603a886c8ca3 0x129250fc4b70e71 0x277c52a80cb131a)) (q (w 0x854130817d1042 0x1c1c328825f043e 0x129639688e1096e 0x1c0c385809b0dd1) (w 0x194625b89dc8137 0x1c3a450c1551141 0x27762d282af0222 0x2772319ca1f0c65))))) (q (q (q (q (w 0x1d3c31949dd834e 0x22845c04b978e5a 0xeb44d9841e9703 0x2e5a4d9c3990762) (w 0x145a252c4a50516 0x59445d85c1082a 0x4dc02f4bad8512 0x241ce839f027a)) (q (w 0x106c0cb891f143a 0x234c5b38423149a 0x5940d68bad03f6 0xe7607180e5019a) (w 0x1d435b81110d61 0x170c469c151029a 0x26c1ce86330cb2 0x1cb428188e1019a))) (q (q (w 0x12941448a4512de 0x297c435409b896e 0x1c0c38586e90d6a 0xe7c02f439d896e) (w 0x10ec52a83690842 0x2e5c0b285c1076e 0xc6409e8137073a 0x5ec0c58009063e)) (q (w 0x97c130821f0322 0x25bc52281ad0136 0x59439688e1096e 0x2a3a04dc4a50512) (w 0xf5c465413d8516 0x97c5268871173e 0xa2445d81911522 0x26c10e87c71292)))) (q (q (q (w 0x57c17a8a7c8137 0xe760b488f103f2 0x2dd2252c28b1161 0x1ba401e86c902aa) (w 0x8f44b2898d0e16 0x7ec05a82290472 0x33404d88e1094a 0x12963b088d2807b)) (q (w 0x18ce25b8b8102d5 0x1af435f88750d81 0x287c3b0815100ea 0x741d0472d819a) (w 0x1ec03387510746 0x18cc0f9800906da 0x38c072873902d6 0x994142872d0e0e))) (q (q (w 0x26c47084b71162 0x22545b4401d807a 0x16ec2dc87870c9e 0x3f4231814d08d6) (w 0xdb41d0805f0832 0x55407280090ca2 0x1c1c045808d0112 0x29f418d81ad073a)) (q (w 0x96c1148b2702d2 0xf400e80b504ae 0x26c47084b7019a 0xf658c8260803b) (w 0x1c7a033c28b04be 0x2a02044c72310ea 0x22e12f8261073a 0x994046c0890e41))))))))) (q (q (q (q (q (q (q (q (w 0x19c25b8a1f0116 0x1bca045c09b003a 0x2db44f3439d834e 0x8a411c831903ce) (w 0x9840b6817d000a 0x2245c1463384be 0x1d3c39c86518972 0x994142816b1142)) (q (w 0x74033808b0c66 0x79200ec09b096e 0x1aec03a806796da 0x12dc522857b0bb6) (w 0x26c0b38a5902da 0x1f1a00ec01d0512 0xbac4a0408b8426 0x1ec40b546339532))) (q (q (w 0xd6c491472d8c66 0x84c46c84e5064e 0x22c23a7c28b1162 0x228432846338c66) (w 0x18cc132828502d6 0x18ce3a786a50caa 0x6cc13d828302c5 0x1c840b5808915e2)) (q (w 0x1aec1d2808b0e46 0x1d3c3a888770c66 0x242044c01d0136 0xd9c00480710032) (w 0x1194233868906da 0x7d418c82e70f92 0x3f403980750d76 0x12dc06688910f86)))) (q (q (q (w 0x1d441d1828902ca 0x1f221d2c87708d6 0xc6417382b30b9e 0x5ec0c5821b0012) (w 0x11ac1d2826104be 0x22414484b710ee 0x1d3c3904089803a 0x22421b801d0136)) (q (w 0x15945028726874b 0x1d2c34f86950cf6 0xacc1fd81fb14c2 0x14ec52582bf05ce) (w 0x15541ff83190a32 0x59c21184b71722 0x10dc1d287210512 0x7604d801d0112))) (q (q (w 0x2d2a044c7fb0dd1 0x1fba04dc13908ba 0x5aa1d2c22905ee 0x22229dcb131746) (w 0x2eac0fd8abb057e 0x1c0a044c5310a76 0x12dc3748089113a 0x18ce17d8ba28a77)) (q (w 0x5ac55d88490d55 0x276c55385290c66 0x2644516463387ae 0x1ebc46585108ca3) (w 0x1d7c43b46ab8a52 0x1f1e25289630ec3 0x14c429d80e50c66 0x1c2229dc0cd096e))))) (q (q (q (q (w 0x1d345bd45278a4e 0x276c252816b1142 0x95c28985190a4e 0x994142828b0512) (w 0x238425b80cd0a76 0x192c2104527803a 0x242c294853b883a 0x2260448aa707ae)) (q (w 0x192e37488b30e05 0x205a381c529076d 0x112c3a3832506de 0x112e001833d1336) (w 0x2440348053101d 0xc623a3c9b300f6 0x62c18f87471592 0x112c004817d031e))) (q (q (w 0x224325890b0e06 0x97c13081fb043e 0x149c00e88e1096e 0x98c225883e831f) (w 0x19644ee86ee8897 0xbf42b9846b0972 0x192c4cb89e28c97 0xf5c22581fb14aa)) (q (w 0xa24383890b0a76 0x149c0c782850516 0x63e00e88e1096e 0x974458818b0631) (w 0x22fc15681fb057e 0x44439d85bb0f0e 0x1f9c07286331442 0x12dc3d78a4f16fa)))) (q (q (q (w 0x149e29880cd0846 0xb8423786150bf9 0xab41f98455045e 0x16ec3c387bb117e) (w 0x28841dc81110e76 0x5ac4ed85170366 0x95c5278b7d0fce 0x14c4293828b0512)) (q (w 0x156c18284b7019a 0x2bbc3a386be8a4f 0x240be85a30316 0xcdc19e85f90ee6) (w 0x288420f890b117e 0x293c5be81fb043e 0x1ebc12f82610112 0x288a044c423096e))) (q (q (w 0xf5c225832b14aa 0x107c20e890b066e 0xa245278b1302d6 0x149c29880890516) (w 0x108c2188435086e 0x7447084b7031e 0x14041fc85768113 0x230c1f1816905ee)) (q (w 0x63e05e8a550452 0x5f445880050451 0x155429a8a590322 0xda421d444b949a) (w 0xe8c00480730742 0x38c20b87510f86 0x149e22580cd01ca 0x62c48f82fd0ec1)))))) (q (q (q (q (q (w 0x208405c817d0f2e 0x10ec29a8a550452 0x149c12f8261076e 0x22114c44b0e0e) (w 0x15de233852786da 0x394071889101fa 0x1a244b445fd819a 0xe962fe825f074a)) (q (w 0xcdc194816510a1 0x1074210853b02fa 0x97c130818f1042 0x11ac1d287c7019a) (w 0x8a425b870710ee 0x1f0c03c89a0831f 0xee420e80cd1122 0x186430d868512aa))) (q (q (w 0x19ec52384f306ee 0x1f9c34f84cf0cce 0x8a65278b7d0e4a 0x10c421a84370896) (w 0x156c25b818f0846 0x106420a87d6831f 0x3f4014879708ca 0x16c4066889101f2)) (q (w 0x2a2429c43a58d4a 0x112e2b984218fda 0xe961d2816b05f6 0x1d8417e81550285) (w 0x3dc25280fd017e 0x11ac35285b11122 0x2c4c58f40bf90ee 0xe9405f80cd0842)))) (q (q (q (w 0x1d4443b83a308d6 0x138c14282650e0e 0x2fe0c7828b0512 0x10c421a84370451) (w 0x63c14580bf0846 0x156c47084b70112 0x26c0044089803a 0x70434488dd063a)) (q (w 0x1640d78871038e 0x26e10e875d0572 0x2fe00e808905d2 0x50e21088150ae5) (w 0x734556813911b9 0x63e54c815f0382 0x97c130818b1531 0x1cb40c742299472))) (q (q (w 0x259448f828b1162 0x227c1d0418f85d2 0x23742808627070a 0x293422084170942) (w 0x5940fa819702be 0x22c25b80cd031e 0x63e174891f12ca 0x57c4be84a111b9)) (q (w 0x8a41758ba3039a 0x2594383818f04be 0xba425b828b123e 0x2adc0a18706831f) (w 0x71c15b890f04ae 0x25e45098a3909fa 0xba4045818f157e 0xe961328a38831f))))) (q (q (q (q (w 0x22447080bf031d 0x7340fc401d803a 0x2fe57d8aec8113 0x63e36281050dd5) (w 0x79c2dd859d0631 0x16ec3c387ca894b 0x2dbc121891e8b3b 0x17f61ff8a588b63)) (q (w 0x5f2319c2391161 0x2a0452c464b804e 0x8540b5472d9162 0x28123b0c8b10e8f) (w 0x17823e3c71f153a 0x5c44f347d795ba 0x1d2439d86ca8fdf 0x1b3c1e5870e8d97))) (q (q (w 0x1dd40f043cb8e3e 0x203e55083888eeb 0x1b22435c42b0e0d 0x10ac35a48958856) (w 0x22ce1c18a72913f 0xfca461c119144d 0x12cc5ae43f3895a 0x238605a8a8c9197)) (q (w 0x2212446c2131119 0x12d44414885892e 0x224e25a88929107 0x274a257c4af0f09) (w 0x15fc47247859402 0x11ce256847291cb 0x23a246cc28b11b1 0x117c15d48e985e6)))) (q (q (q (w 0x12c625889f888bf 0x2212491c57f1619 0x161445a48858a5e 0x12b625688e4916b) (w 0x1c82472c2570571 0x2a7441747c78f8e 0x5aa4a4c7210e0e 0x2dbc53e4955838e)) (q (w 0x7040d7496985ee 0x26360fa8a5292df 0x1c5a4c8c28515a9 0x1d447a499b803a) (w 0x26865c286ba91eb 0x268247ac8f50d59 0x2686383857b0b86 0x26824d9c42f0e0d))) (q (q (w 0x1afa4eec99b02b6 0x71c5b149f9885e 0x28061748a13121e 0x131450fc39708c5) (w 0x289e5b986b09447 0x21bc47a810315a2 0x2fe35285a3017e 0x17f247ac0d50e91)) (q (w 0x11222d8ca7f0b62 0x21d2224c4cd119e 0x1d3243ac5fb146a 0x51c2644a35885e) (w 0x35455c41478932 0xc745c589a0948b 0x277418d82850512 0x26844c6816a94a7))))))) (q (q (q (q (q (q (w 0x277452982e505c6 0x1b4403a89c49343 0x25224e2c6bd0e22 0x296252fc31b04ca) (w 0xa240b54a738316 0xb94171816a94ff 0x1d2c3458a5e9503 0x23c45b78a7294bf)) (q (w 0x2a264ee89a1063e 0xa1453f82f9017d 0x27744d08a5f1512 0x17ec23589ba817f) (w 0x1d2436a4a5f857e 0x1bcc0b580d505ea 0x168c0e48a5f0e16 0x23d436a4a5f8d4a))) (q (q (w 0x21d4450870b0de6 0x211418f826514fe 0x168c5bc82bf14be 0x26344d0899b0d4a) (w 0x2e5236ac9dd017e 0x3543a486d31142 0x1b5438486f116f2 0x168c4ee80bf131a)) (q (w 0x2fe38f89a10d4a 0x7241718b9102d5 0x59c0cb88d88dab 0x18cc18b830090eb) (w 0x259436a81c911e2 0x2774145831f10ea 0x29cc0b540bf817e 0xc5e17482fb063e)))) (q (q (q (w 0x277405f89910636 0x13243f6857291eb 0x125c29c86509337 0x2afc18e499b9336) (w 0x2c4c4ee80bf1322 0x23d605f88f50512 0x23d4145831712c9 0x2fe4ee80bf1322)) (q (w 0x1bba18bc7fb0dd9 0x62c45d81fb0ff6 0x294c1878a97057e 0x7241878761017e) (w 0x1bba3b0c0bf14a6 0x27743b0831f027a 0x283415648f5817e 0xafc5bb82f916da))) (q (q (w 0x23d434f87870512 0x27743b0831f027a 0x5a09ec0bf14a6 0x195a00bc4cd1002) (w 0xcac42c84891092 0xc5c3c8884f1362 0xc7c0c588bb03f6 0xc6c15f82e9017e)) (q (w 0x744ee813d0512 0x1d745af831c862f 0x1bc23b0c99105d2 0x146413286e9146a) (w 0xc5c3b0831d0ca2 0x277409e831b017e 0x108c3a68a68817f 0x1a8c3cd876b0f22))))) (q (q (q (q (w 0x79c132816b03e6 0xc7438b86510a32 0xc6c00e8991062e 0x265c05f89dd027a) (w 0x4f44ee8991062e 0x4f610d8008817f 0xc5e37484290dd9 0x21ba000c0010419)) (q (w 0x2834437420d8206 0x272c35d46e98e0e 0x7438b815b1003 0x2002424c1e7062a) (w 0xb8c400c1e714ca 0x2392427c8490636 0xe64421841f1422 0x23421184cd0992))) (q (q (w 0x7438b80bf1092 0x210e427830f04ca 0x1264245834f0655 0xd3e42684cd0992) (w 0x7ec03a8af904bd 0x1c5c0ad87c70d76 0x126634f867b003a 0x1d449688fb0f85)) (q (w 0x1c7c54e86bb099e 0x1c5c0ad808d0846 0x12643908265003a 0xb9453f484d817e) (w 0x2134422831d063e 0x8745d448439086 0x126418f48439086 0x29640c5872c8933)))) (q (q (q (w 0x21140b38632908b 0x210c24c88490636 0xd3e0ac834e8933 0x1b3c27b847f0ac1) (w 0x10cc100834f0cea 0x1f1c37787390a8a 0x6cc38f8723153a 0x1a2c33d842302d6)) (q (w 0x2fc3a5869f011a 0xa2414282651086 0x260a1a7c7210932 0x1d9c3a4447f834e) (w 0xc6c0ac86ce8933 0x11fc38b82bf05a2 0x15ec39181e7003a 0x283424c447f8dde))) (q (q (w 0x15ec2d285c30d9e 0x4ec38744998dde 0x1ce438b816b0c6a 0x12640ac82f905ea) (w 0x11fc18f8319057e 0xd3c42180bf0e46 0x7ec4ed870e8277 0x1c8c16887fb0282)) (q (w 0x1c3a0a0c57b0b4a 0x1c5c39c86350e56 0xbd639180bf02b2 0xc740f380750ed5) (w 0xbe445086bb05ea 0x15ec2ed81410d9e 0xa1414486ef02d6 0xd3c42180bf0276)))))) (q (q (q (q (q (w 0x5065b788448277 0xbd616881030555 0x2b2c12b8ab70285 0x5944a084fd12aa) (w 0x28044bc8a13157e 0x2fc0a1c2e90116 0x4ec174809b0276 0x7ec0818b148137)) (q (w 0x56c45886cd0dda 0x21140a0816712c6 0x1fc20a0c01d062a 0x1bb40b5876b03e6) (w 0x15ec2ed899b03ce 0x26444228289061e 0x26c00e813b0282 0x106c1cc84c48283))) (q (q (w 0x1fb429c83fb092e 0xc3e4ad879285f3 0xbe44328573097e 0x7409d8a7d0e2e) (w 0x226217cc141017e 0xbf437781a7141a 0x4ec17c8315857e 0xbec53f42f98136)) (q (w 0xbe418e8991063e 0x20020a0c13b0282 0x4ec18c81410a62 0xd3e46f88b085f3) (w 0x15cc12b880b0f25 0x272445e43998a26 0x143c157880b01fa 0x83a23fc1fb04ae)))) (q (q (q (w 0x28c11784998fae 0x1b2c44c82af0a63 0x11fc4ed88bd1582 0x168c2d286ef034e) (w 0x140c12386a50af6 0xbe438b81590732 0x50404d80bf003a 0x4ec04d83150276)) (q (w 0x10f43c984ca8137 0x1c5c48587910252 0x26c0a080bf003a 0xc5c378409b8276) (w 0x4ee28e8674817f 0xc6c55f82890ec1 0x5064c882e9063a 0x15d217cc2fb15d1))) (q (q (w 0xbf4265831d0c4e 0x10dc0464315893e 0xc5e07187b4811b 0x254048806502c1) (w 0x11fe14086fa8733 0x14e610e888d0a79 0x14f610e883d10bd 0x148433a4545973a)) (q (w 0x7a4567837908ee 0x23f451e874d0eaa 0x1bec39186ef0502 0xe8c34945218136) (w 0x23623f808c8c4f 0x11fe10d80e3107d 0x14e2046c09b0119 0x87441f80cd1266))))) (q (q (q (q (w 0x23621b8521011a 0x10de23886971245 0x24ba290c11b12b1 0x265229cc21b107a) (w 0x2652319c2bb05e2 0xcaa319c6330356 0xae233ac3370f2e 0x11443fc4693827a)) (q (w 0x28f4448871f0cce 0xae40d0821d0d3e 0x11cc36782f30576 0x136c30d44518e1e) (w 0x1d542cc846f08da 0x114406780d1147a 0x1146140803b0e1e 0x174233846b1479))) (q (q (w 0xaec15f88e68d2f 0x1ce414084510d2e 0x26c37d808d096e 0x17462e8830a88a3) (w 0x2434bc21b1219 0x11ca228c08d08a2 0xf2c29e80cd0e72 0x46409086cf0e1e)) (q (w 0x14f41e546cb896e 0x24059811f022a 0x1c1a1e5c4510d96 0x11462118429083a) (w 0x28c16185b30fdd 0x2db445f82ad045e 0x1bbc088857b0b4a 0x2354365c0790b67)))) (q (q (q (w 0x1bbc37d870f113a 0x1cae35285a30076 0xb1453681d91131 0x2834162c6cf029e) (w 0x1cac1b68467092a 0x26c37d86a50b46 0x2361e5808d0dde 0x1c3c44886cb029d)) (q (w 0x168c07e803b0df6 0x46c16246cb8d4a 0x1bec35285a30d96 0x26c04680fd0dde) (w 0x1dc2d9408d8796 0x1c3c44e88d500f2 0x1a942d186ef0df6 0x1c7c5b68b22858b))) (q (q (w 0x119c232836107ba 0xb1439c887708d6 0xb16004809b096e 0xea426d82810ea9) (w 0x1e403b858b0c52 0x168c1bc814f00ea 0x2643528acf10ee 0x2cc05d845101fa)) (q (w 0x1bec0468009058a 0x1452046c3cb0136 0x125423242c587a2 0xf2e17986928753) (w 0x1060b1800d0081 0x24da046c08d0e41 0x1a443e64451843e 0x1a461e28b1c8b67)))))))) (q (q (q (q (q (q (q (w 0x1a4e10f86890a2d 0x1b2e3a586050fd5 0x26da344c68913c1 0x2ec28b472b847a) (w 0xf245ad47558172 0x1d9e07189d08ec3 0x274a25ac4b50e0d 0x22dc1c4476b8ffe)) (q (w 0x1e464e9832b126a 0x98a3dac0051241 0x22bc3c887b50566 0x11741e780270676) (w 0x10fc20e8aa9083e 0x1e464e984b501ca 0x98c2a7894f102d 0x1e4439947b584be))) (q (q (w 0xf8c1fd88ac8f9b 0x9c19d812b10be 0x39421f841d083e 0x274c00287910f9a) (w 0x1f361b388228f23 0x274c14587850b61 0xe0424384668b63 0x107c1e7833b0656)) (q (w 0x12d4072843f083a 0xcee399879113a6 0xe06072843f1339 0xf8219dc9d30676) (w 0xc52399c46507ee 0x2a3c558431582b2 0x3941eb88208f0b 0x27bc1d04791896a)))) (q (q (q (w 0x277c094832b06ce 0x394002880b067a 0x1f5e3c889d3096a 0x244a3f5c81f13a5) (w 0x207c453841f079e 0x50c0ae47ef93a6 0x132c233811d138e 0xca4480838b070a)) (q (w 0xcec4e984890fde 0x1f5c3c884b501ca 0x2a743ea87c68287 0x9940fd87210af2) (w 0xe8440b8a8304c6 0xcec3f583ab06ce 0x108c4e981430f22 0x12d4072833d083e))) (q (q (w 0xcee259870e8287 0xf8c41041438286 0xcaa259c00513be 0x121c24288c514ba) (w 0x95c29384630912 0x145c228814313a6 0x121c3de479187ae 0x274c3c888090012)) (q (w 0x12d41eb84510286 0x14bc16247918676 0x14be3c984c4858b 0x1a5a17fc2ff1459) (w 0x4844f84697823e 0x50c00447bd800e 0x202c1e988088fab 0x274c41a846287a7))))) (q (q (q (q (w 0xe561ca84628faf 0x1faa1e9c36707a5 0xc5c1e989b9090e 0x12d44e987d501c6) (w 0x4844f043178676 0xdb41e9c7d708ce 0x274c24480070286 0x1f5618b84b50f22)) (q (w 0x12d43c8814307a5 0xf4e18b836d000e 0xde271803706bd 0x1f5e18088450631) (w 0x2a7439185a70f8d 0xaf415f81fb0e42 0x59414487d70576 0x1ec0ae803702ce))) (q (q (w 0x106c1d08a1100ae 0xcac40f84cd066e 0x50c4e985790252 0x12d423583170f22) (w 0x5743a785b0806f 0xcdc27083a100f6 0x4a4195882b0ed6 0x1f543c88037087e)) (q (w 0x1214243831706da 0x12d44e983d30916 0x50e21e895a806f 0x219201bc0370675) (w 0x216c0b481d10fda 0x2adc56543178912 0xd9c40f43d385d2 0x169e0598a368af3)))) (q (q (q (w 0x1f622d8c3670fd5 0x5dc283827501a6 0x1c7c3708a9d099e 0x118c1dc8721006e) (w 0x16c64e988af0b62 0x146438f86690dc1 0xa74091813710ca 0x57209bc9d3006e)) (q (w 0x221e9c11d07a6 0x4dc37783d3138e 0x104c1d08055035e 0x13d44dc846308ce) (w 0xc5c42d84cb0af2 0x4de4e988af0b62 0xdc23285a70839 0x274c09b84c487a7))) (q (q (w 0x1fac1ca4137896a 0xe564e981370756 0x4dc1ca83cf0251 0xdb43de413793a6) (w 0xcec09b84b4872b 0x169e00f80e6826f 0x118c4e9857907a5 0xcec25a813707ae)) (q (w 0x116c2d383a0826f 0xcdc405841b07b2 0x204409b43d38656 0xdc1e943d993a6) (w 0x4dc1ec8485090e 0x1e3c4e9403793a6 0xde25a8037026e 0xcea09bc45b0741)))))) (q (q (q (q (q (w 0xcdc3c94037806e 0xf4e55288388677 0xf6637081770edd 0x23c04a81cb00e1) (w 0x3e4061802c8397 0x20dc289402d81ee 0x1b5a22dc5550336 0x22b225ac6c30f96)) (q (w 0xdc3a545798806 0x19a640386d88b63 0x1c82361c57d0e45 0x44422a457d8afa) (w 0x1d2e39d8645006e 0x23f2352c0370d49 0xdc43b476b806e 0x2b6406987308f23))) (q (q (w 0x1ea42a04731806e 0xdc34f887711ce 0xdc0bb87a28a83 0x9cc0b982528f47) (w 0x1ef62c086fa84e7 0x28723e5c1591621 0x23323eac2911076 0x1b0c39447d7806e)) (q (w 0x1a6e01b869a8d87 0x1bea394c1cf0ae1 0x17b40a647d995c6 0x95c22d45ed806e) (w 0x1ebc3c989eb0a26 0x1bea22dc5290aa2 0x1e2415747eb8b0e 0x10f621e87928fdf)))) (q (q (q (w 0x12e23b2c7650df5 0x7d450e44b9806e 0x20065a188fe8fff 0x1b822bec57d0d85) (w 0x2b9c51b46c384de 0x16408a8008900f 0x5aa41ac75d128a 0x1ef439148379186)) (q (w 0x20ee0bb86e08f7b 0x1a8241ecb6b0e2d 0xdc45a46a1806e 0x28b43288a709087) (w 0xdc43c484585d2 0x21364128ab09093 0x1664a280590eb9 0x532329c0370ca5))) (q (q (w 0xdc0a8414d806e 0x102e01b840a82a3 0x115a0a7c037029d 0xdc22a4457806e) (w 0x114e01b845288ab 0x1042207c037081d 0xdc2064411806e 0x116601b8458881b)) (q (w 0x1f0a3bfc0370efd 0xdc2d047c3806e 0x1d0601b87408b43 0x183a3a4c0370e91) (w 0xdc452460f806e 0x1d3601b874c909f 0x1a7a2bdc0370af5 0xdc351469f806e))))) (q (q (q (q (w 0x18de01b86368d47 0x224243bc0371145 0xdc3a84879806e 0x223601b8a0e8ea3) (w 0x1d4a3c1c0370f05 0xdc4964753806e 0x228601b893a9123 0x17ea2b0c0370ac1)) (q (w 0xdc2f945fb806e 0x228e01b8ace8be7 0x1cd23fdc0370ff5 0xdc44d4735806e) (w 0xb2e01b82ca9137 0x2c8a0a9c03702a5 0xdc4f348a5806e 0x102601b8408914f))) (q (q (w 0x2b7a44cc0371131 0xdc5a248b5806e 0x113e01b844e916f 0x1dd245dc0371311) (w 0xdc00e4775806e 0x164601b8590803b 0x26a45fc03711a5 0xdc046409b806e)) (q (w 0x16ce01b85b2811b 0x1e7a21bc037086d 0xdc44e479f806e 0x230e01b8a26913b) (w 0x20da01bc0370d95 0x2d2435242b5856a 0x20de0bb85a08d97 0x1e7a466c5c30299)))) (q (q (q (w 0x18fc207479f81aa 0x5dc3d2840e91a7 0x14ac0cd47a581ae 0x237e59a84c491ab) (w 0x5aa472c0750d69 0x2002473c291051e 0x1c3c3678707078a 0xba4147892a9003)) (q (w 0x5b458248f59472 0x10c421a861a91fb 0xebc2bc81288c37 0xa1c52885548af3) (w 0x244e17486d49203 0x2672490c72f029d 0x40c0a7492381ca 0x24be58b8150925b))) (q (q (w 0x1c074493380ea 0x2a430849378006 0x60c0ef40a987d2 0x4c0c181b683bf) (w 0x78c0f080a1008a 0x170c2ed8151029e 0x1834186830b0466 0x18342ed8b468027)) (q (w 0x18462e1857a836f 0x5a49dca4d0135 0x1ec5aa494f839e 0x260e3d4869e92b3) (w 0x8ea4c4c60d0af5 0xae402881450802 0x8ee08c80070576 0xda4cac1a710ed))))))) (q (q (q (q (q (q (w 0x161614080378b0a 0x2aba4cbc97b0ded 0x22cc1d0499b8436 0x1eba4cec4c11167) (w 0x212249fc6ab127e 0x18fc07649a1878a 0x4440828780936f 0x272e1e284588f03)) (q (w 0x1c5a22cc64508b1 0x116c48446458fd6 0x1f6409484c50912 0x131419d87bd0c8a) (w 0x116e3de86450252 0x1fae3ec89530f79 0x10fc322445b88b6 0x191222dc7d908b6))) (q (q (w 0x127c52149d38252 0x27763de8645098a 0x279e38383c50e1d 0x120a4f7ca171255) (w 0x274a216c42d0ef6 0x1912241c9dd0fd6 0x120c3bdc7d9088a 0x1f6441186448fd7)) (q (w 0x16da4eec48306ce 0x4a448c84cb11de 0x1914244844308ce 0x1ef4241845b0fb2) (w 0x1ed437048ef93ba 0x135c286817703f6 0x18f431c865d0cf6 0xcb450180ed004a)))) (q (q (q (w 0x135e38383c50846 0x135c1d080730f39 0x1c3c59c871f099e 0x274c195849b0e0e) (w 0x1ef43ec86450886 0x1fac241842308b6 0x68c29244d791de 0xc1c279827d04ee)) (q (w 0x1a0433f860d0cd6 0xf14267867d0a0e 0xafc37d87070e1e 0xe0c2b785750a32) (w 0xcac38f8371070a 0x191457084431672 0x116c3de855b0fb2 0xd8447787eb0906))) (q (q (w 0x1e5c387427789ae 0x9f63de80fd020a 0x1c3c59c83c50e3d 0x118a183c7070f7a) (w 0x10341dc83070f9a 0x35443785bd0c76 0xcac367870704fa 0x1f6421f84450886)) (q (w 0x1314265842302ae 0x191213ec64504ee 0x289213bc2770766 0x14a43d7894715ca) (w 0x11541dc89e70e3e 0x1c1c43785bb0f76 0x1c3c3ec846b0f7a 0x120e2948510860f))))) (q (q (q (q (w 0xee44f384d78e3e 0xc1c06a86ef0e96 0x1dec082845b0e0e 0x1f6419586cf0e1e) (w 0x122424b849b093e 0x1ef413e846b0c8a 0x19bc27d427784ee 0x6fc0dc82ac84fb)) (q (w 0xc1e37186688373 0x116e24f81570991 0x245a283c26514b9 0x1d40a746398b62) (w 0x191603987c28c7b 0x11a2334c0fd10f1 0x2624184467d86da 0x15362a688b08cff))) (q (q (w 0x1a0628487cf0d41 0x1b8e03b8b030299 0x1dee21780d50819 0x10423dac4751135) (w 0xbc44fe44118c7e 0x1f6613b86a48f7b 0x1a7a0a0c9650281 0x41445047eb93ca)) (q (w 0x2286472814e9137 0x12e2477c2e70575 0x8fc542491788e2 0x251e172816a9233) (w 0x1a8a4c4c28f0631 0x26c446a49d38cd6 0x26c6540831a91ab 0x20c62ed85ef1061)))) (q (q (q (w 0x56c18f81f51361 0x1b6c49749b191ca 0x279611e8b6493bb 0x1236246832911ed) (w 0x27ba47bc0bd044d 0x279e0e081cd1452 0x4a22cac22f0b29 0x27c626285730a66)) (q (w 0x284a4fec1691641 0x9245824a019636 0x117405d83de8493 0xc543e240bb87f2) (w 0x1a8a507c2770afa 0xdcc1b24a178f36 0x53457580f6943b 0x27e1e680a5013e))) (q (q (w 0xc7418d819316bd 0x28963c3869e879b 0x11ee2bf847b0d35 0x13043c984bf06bd) (w 0x234e46986a48983 0x10bc2448b410f3d 0x2cea3cfc7210afa 0xe444df4a2782b6)) (q (w 0x298a51ac3510656 0x15f4507808f05f2 0xe0c4b3882306ba 0x1d435d8a350742) (w 0x233c26684cb00e6 0xe8c507c277144e 0x127c588857c946b 0x11142be4a3d8996)))))) (q (q (q (q (q (w 0x15f2521c489105a 0xeea528c43f087a 0x1154199837306c6 0x175c2dd87bb08ae) (w 0x108c2358a3511b6 0x29443838a430e1e 0x1e4c51e86cf0682 0x4141d184cd0996)) (q (w 0x290c3878a3d0d9e 0xeee1d184cb099a 0xd8c1e383330b15 0xe9c22b84550c52) (w 0x175c2dd83430f76 0x12a41b88b4111b6 0x1c3c52887070776 0x108c51e86cf1486))) (q (q (w 0x132c26688cf08d6 0xeee38b8a350746 0x12243878b4108ad 0x215c13b44a988d6) (w 0xc3e18784c490af 0x10ce1a484330b91 0x3e251ec3730e42 0x24bc0f38083074a)) (q (w 0x180c13186e0874b 0x205c40180cd01a6 0x118c0048123074a 0x1c3c24484671372) (w 0x16bc1b08a3d06c6 0x53c2dd85bd0096 0xe8c01d810100c2 0x56c35d857d0d9e)))) (q (q (q (w 0xeec51a827702b2 0x9944fa41238e2e 0x7bc0f58a3902c6 0x119a497c1e70106) (w 0x26e607e8b410912 0x24be2d7892f0ee9 0x15cc43284bf061d 0x97c28182850842)) (q (w 0xafc16481fb041e 0x24bc37782ad055e 0x35406987070dc2 0x1aec36783a3019a) (w 0x16f42dd878702b6 0x5641b089b9029e 0xb340a9420f8bc2 0xb241d286ee8593))) (q (q (w 0x1f7c43d827b02c6 0x1c843678597041e 0x16b41b9815b0d76 0xd844dc814f0b72) (w 0x20c3ba420f82b2 0x16b406080cf01ea 0x54a067c14f0b72 0x28e418c86ef057e)) (q (w 0x54e132877503ce 0x83c06882c98fbe 0x56c35d86cf019e 0x53c2dc85ad06e6) (w 0x10cc0ac83611372 0x9dc390857d06e6 0x48c38b83bb146a 0xac0a980f8841f))))) (q (q (q (q (w 0x53c2de85af01a2 0x3e61bd84f081a3 0x53c2de85af0591 0x4bc0dd808482a7) (w 0x3bc078816300c6 0x58a031c28304f6 0x20c07d80c303d6 0x54c031877503de)) (q (w 0x33c068859701f2 0x16ac25484c50846 0x16d43dd86670b5e 0x53c2dd85bd0b7e) (w 0x1c842be86cf0746 0x9dc0ac815b0d76 0x180c15c4063946a 0x1224174880308ca))) (q (q (w 0x20e07e8b41141a 0x20c091820f00c5 0x9dc1dd81590afa 0x1d7437040638e2e) (w 0x22240fd87ed0296 0x1192042c7211596 0x2db2067c4631476 0x2160d08573010a)) (q (w 0x214068c2e916d9 0x1eec1d184a9098a 0x564041814f0b76 0x346068827681df) (w 0x2db4078ca97157d 0x9dc18c857d12d2 0x34c51e87de81f3 0x16f42d786cf04ea)))) (q (q (q (w 0x3bc1b98083029e 0x56c35d872100c6 0x28d41dd857d02b2 0x2db2091c71704ee) (w 0x15f403181a11596 0x1e4c225412f84ee 0x6845b6880b0eba 0x35421787de8297)) (q (w 0x99412b814b0e0e 0x1b8409780f9050a 0x3bc06883730246 0x53c2de85af00c6) (w 0x1c842be8a350106 0x56c35d81590d9e 0x3461dd871704ee 0x21417481a50ddd))) (q (q (w 0x34402484a9098a 0x53c2dd87bb00c6 0x28d41d1857d0106 0x9dc38b83bb02b2) (w 0x3141f481308093 0x16ec0d4804a80c7 0x56c35d8061029e 0x5643678101146a)) (q (w 0x12e38b82770776 0x175a041cb6f0631 0x2a7a042c3490686 0x18a068c3a306e2) (w 0x109407a840d0102 0x2140688619018a 0x12a4457870701aa 0xc141d187230b12)))))))))) (q (q (q (q (q (w 0x564367815b0d76 0x1eec2da80490a7e 0x16f431d85af0b76 0x9dc1dd8a35029e) (w 0x35407a40ef8e2e 0x22bc26287070846 0x35421280f481f3 0x3ec1dc85068247)) (q (w 0x16f42d785c307ea 0x10741328af481f7 0x142c38f412f94ba 0xf9c09783d708ba) (w 0x20b4091870701f6 0x157437780f9097e 0x1c3c04082bf05a2 0x31422b81310266))) (q (q (w 0x56c35d83a308fa 0x1eec2da81590d9e 0x16f42d785bb0cf6 0x172413b8a35029e) (w 0x1c5c1dd804901de 0x20b422b870e81f3 0x21438388af08d6 0x16ec3dd83a30682)) (q (w 0x241438f40fb829e 0x954370412f9302 0xadc38f81fb0eba 0x13b40b881a1099e) (w 0x4bc38380d509e2 0xb4416e882d0dde 0x1c3c06180c1057e 0x208c22b8131026a)))) (q (q (q (w 0xde41be837b01a2 0x3bc07d80f906e2 0x16d43dd86670b3e 0x28d40a785bb0b7a) (w 0x1c5c1dd81590d9e 0x30e025804904ee 0xc4417185ff02d5 0x1c1a077c2bb10aa)) (q (w 0x54406680d51016 0x684278866d0b86 0x344411882d01de 0x48a068c37106f6) (w 0x162c30a802b018a 0xe9c015c6290c5a 0x2140a885bd0b5e 0x12c0ad86bb01aa))) (q (q (w 0x3f406886cf01fe 0x28345a08a350092 0x1c5c1dd81590186 0xb742c9404b84ee) (w 0x274441540d185b6 0x1fe438f40f993d6 0x5442dd86671302 0x3bc0d080f9019a)) (q (w 0x10fc244882d090a 0x28340258707115e 0xe8c06180fd1682 0x9dc1dd8159146a) (w 0x18aa025c0490e2e 0xdcc50e83a70c26 0x404233882d0682 0x1b3c07e81051682))))) (q (w 0x9dc38b83bb02b2 0x2872061c04b06c2 0xee428840ef889a 0x1c3c51884550a52) (w 0x1eec077846b02b2 0x9dc51a814f0b76 0x3ee22283a3098a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,1950129011758071822),(11,68009751991583458383241356),(14,106115154051169),(21,6835865309149553551816672892035082),(22,5679292591859628314865799461519377),(24,62870636635062723996123271),(26,954875282531164297),(27,9335043359741414219832),(30,76171514204242622538997910),(32,15717659162145441464860687),(36,136348099674193),(37,70924943106122),(44,1094478076094898315),(49,10478133485467030732812),(51,166038738354190),(55,544755278406032920444406988938),(65,869298094525030544),(66,47834192224270),(68,130304007536784),(69,106115422937269),(70,1116993321895460961),(77,136352395354240),(79,836881924189790395489180909594),(84,28110587807869520008265734),(93,121510397894811),(95,9150593984536695742522),(97,70924943106075),(103,8117553796211801292946),(104,1747465378990456861),(117,14362787991),(118,12618090910408166268998),(119,1486308278991937546),(120,626472620216036572120250482865),(124,5111783780456443651942878536745110),(125,449214101486190244737695815183309622951946),(134,213858971246598),(137,27202970889757340920266758),(147,119859250954395),(148,15101231313),(149,119859250946183),(155,8154447284910452949134),(157,36574323099427467715772460),(158,842273747645841542),(159,58337496888945382551404692),(160,9334921799391759491232),(161,1089994819513278665),(163,8301994203254759858316),(166,19193348118),(167,19193348110),(168,19193315342),(177,222104838832168),(184,234211372496470026),(199,981886983817609243),(205,136905573990569),(219,130872972157224903070056462),(220,1414190210337841178),(229,515044717463179285298995609736),(233,8744666513181148037259),(239,1360118426768850985),(251,105565532856492),(258,17833685210871661313736710),(262,157236001726493),(272,1094478076094660755),(273,8966104026351219949714),(276,76471679376112044857458838),(285,8117544776917985763467),(292,891425031573989269032053137448),(313,1396182408629657622),(315,1572993),(318,1747464832456163372),(330,136352328261814),(332,136351858475181),(337,11142108172536653242382),(346,6899906535768945041547),(354,1139544310817661106),(357,4722929465262350942250),(367,37478951172067865624117276),(373,7121285486199533084817),(378,1414199006430904349),(380,1139516820207960209),(383,76473560966526660678877340),(387,136352328237113),(394,139103321989277),(395,76473708765680674818171053),(401,220457719136328),(412,936859786657513607),(413,1139534415615680711),(423,101167352135857),(437,9335146996416430424203),(447,199018182058061),(448,1121520016703283335),(452,1139540462124204220),(458,1089991520709730443),(460,554660008826812761434901012616),(462,138550948364331),(468,1139531116342124698),(474,123709286916241),(475,136905573728423),(477,87969588052049),(479,14942254558507151458323),(485,76471457997153916479946886),(486,869298094256513184),(489,9298280542512569057480),(492,1396215948163686450),(503,7627107077052457967525339045756980),(505,12765583798204147130397),(511,9298280542510085734567),(516,4722803382617142648891),(517,1540279456911474758),(518,1540279456911474710),(519,1540279456911376406),(520,1932092074401251350),(528,9150688575523980214422),(534,307038147393940325186381905948),(539,38690238436157450175053884),(540,1013430877001801888),(541,136903762043084),(542,1139534415615697111),(548,9150598488137800417440),(551,70375254483031),(552,133605361115283),(553,1558296054712647754),(554,1558296054712647706),(555,1558296054712582170),(556,1292583126337929242),(557,1139534415279661201),(559,8154375214670621786268),(569,4722803382067185033238),(573,68725986951197),(575,968376736503980166),(576,37480131907821365445066780),(577,139104933011666),(582,139104932815061),(585,121510733349021),(588,4206100871776380796943),(592,139103053611165),(594,86747548829256865489960986),(598,563013731606028348),(599,4722803382616403951638),(600,846778493180615152768106184710),(601,1089990971020722311),(602,94907539848284712645083162),(604,1585337444088905816),(605,921139219441970303187357696050),(606,4722803380417380696086),(608,76473118393306922014220424),(619,139104932741234),(656,986399382491603083),(657,36272091640008663909163026),(658,4575283464424284061736),(659,120410147537030),(662,1121529912375124149),(663,1139534415280079048),(664,4206132398073284059151),(668,842273745699758214),(669,9150593985088197378198),(670,1094477526070378630),(672,38690238458675448378826812),(674,1094492369746059398),(678,9187582058721449492648),(688,576529479565672540),(699,990912324880711814),(700,1121520017106198737),(701,3539072),(702,16913465473),(706,1139531660124684353),(708,14905550244087023272000),(709,213856219643910),(710,9298167940976341516444),(711,216055242899462),(712,23092294500366),(713,213308745809960),(714,34456636623030742931537938),(715,222652312666118),(716,224851335921670),(717,224853617901608),(718,1292601816491728922),(719,3449143),(720,26390829383694),(721,3514655),(722,3547451),(723,100065692762255),(724,216057524879400),(725,3481873),(727,3449113),(728,3383424),(729,70373106712593),(730,3416349),(731,1139547611231649980),(732,3383583),(736,9187573042176412975271),(737,3547423),(738,181972664418344),(739,220455571390504),(740,432391749152374856),(741,14757976291497346859072),(742,3187015),(743,120960977158283),(744,4722659249833994698790),(749,3547439),(750,34456378341592113233592338),(753,3350835),(754,3383607),(756,2029367051181713702926),(758,252231818252861462),(759,3547447),(760,3383611),(761,576493741612089370),(765,563016481593065532),(766,76171514204243722117767348),(769,136355885244595),(771,4464634531777360658488),(772,4722659249833994665998),(774,3547457),(775,576491542320398358),(776,2351232),(778,218258695880776),(779,3252563),(781,224306882355276),(782,3318091),(784,3187019),(785,3318097),(787,111060204527687),(791,157236001693722),(792,14352080346988189212690),(793,9334894775043940892811),(794,68725987041368),(795,4722911482202070597687),(796,70373106712624),(797,3449175),(798,19193348113),(799,3514711),(801,38689205310399632647012378),(802,9597616150),(803,3514715),(805,13356040359),(806,68725987041360),(808,139104597016753),(809,38690090862204860565749816),(810,3514721),(811,1099011914372661460),(813,3449191),(814,3481959),(817,540495181162938423),(819,3416427),(820,10402922518),(821,3481963),(826,9335038907827155951770),(827,103366643826860),(828,102816753819802),(829,3416435),(830,120410617364619),(831,70373106745400),(832,576524531696156722),(836,8929174493463661691014),(838,1585337444088873040),(839,14161502355),(840,1666395090153300018),(841,16308953235),(843,9335038892432046579850),(844,34456525915544701768908806),(845,70375254491216),(846,28790415386),(847,3408000),(848,3440768),(849,3473536),(850,3506304),(851,8590647322),(852,1288079527045947421),(853,9335174031209542385815),(865,12214345785),(869,70374851321870),(874,76171513983568989845381297),(877,14362787863),(881,1752057488901095439),(884,157244525592732),(897,1139547611231355047),(916,1139544861982433421),(917,139102986346675),(918,8929061902373466046632),(919,2629919),(920,576496490458308634),(921,73148129640485127040745618),(922,70373106745392),(923,1292603466162077744),(924,16644833369),(925,157236270161942),(926,86447346669393527331102742),(927,94017909022854),(928,4722659247634971279374),(929,103366643826715),(930,3449209),(931,1094475326778867880),(932,157234122432534),(933,414381199000559638),(934,576527280542253112),(935,76171514204247570609791144),(936,70375254458448),(937,70376462270502),(938,16308723859),(939,1013430325634900122),(940,14228791441),(941,166029947174954),(942,1094478076094898346),(943,119857237205085),(944,34759827421229969580310534),(945,391843957598208026),(946,105563585749051),(947,8966104026351018393747),(948,157236270161934),(949,68723839295536),(950,1094477525801844870),(951,11437526296992653131814),(952,1135043461848178866),(953,13423141001),(954,26391097851918),(955,837771247731761298),(956,139104596893867),(957,188024609235026),(958,1139547611231568050),(959,4722659249833994534926),(960,7084400972809869197339),(961,4612122915974116933661),(962,9298276039460415529095),(963,3416379),(964,2580767),(965,76169447916704787734986908),(966,3099395317540793450536),(967,123709890978001),(968,70375254491224),(969,139103322218696),(970,1139531664957218976),(971,139102919434394),(972,1139534415481012378),(973,3481903),(974,517963990832963598),(975,74961702846321466343612486),(976,2547999),(977,70372435509262),(978,3247018808627060670478),(979,139103053766856),(980,3416445),(981,1121530459983323305),(982,213310893555784),(983,1139547611231617208),(984,869297544769192109),(985,1139516821147631770),(986,8458366497383761163933457907425306),(987,18136064257745605194104854),(988,139104933011634),(989,3416411),(990,1139531665762640045),(991,1134992872366907451),(992,1008926173768187931),(993,8590114830),(994,16644833409),(995,1666470417237164082),(996,1135030266030686301),(997,1121520016233603229),(998,1121520016971997387),(999,3449203),(1000,1418697662014439474),(1001,8265127736155416256656),(1002,1121515067424448672),(1003,121504625598544),(1004,3506368),(1005,103366643761203),(1006,102816283836554),(1007,693273021172001792512732831754),(1008,1918659564040838266886),(1009,234210822807764998),(1010,4722659249833994698766),(1011,136351925076011),(1012,196819158614071),(1013,576524531696025650),(1014,1117027414004408500),(1015,1292565532004139034),(1016,123154966773775),(1017,990912328639144083),(1018,1139544861982597307),(1019,1103514963975757970),(1021,70372771192882),(1022,34457559077345613054541842),(1023,1121502421430042769),(1024,8043744272227918307342),(1025,1139544860908855483),(1026,9664208945),(1027,972895731106365619),(1028,1013428127752880278),(1029,123709488177302),(1030,1094495120404332698),(1031,9335174027360647741624),(1032,1013431426891849943),(1033,7084252354570109820987),(1034,995413729243398294),(1035,114362766647431),(1036,120410617782426),(1037,120410751983816),(1038,134704738697416),(1039,123709622509772),(1040,118211594076295),(1041,136904298930380),(1042,136352328261805),(1043,123709823844564),(1044,121510196502728),(1046,123709890977992),(1047,13872528070710125060152),(1048,130873119749151757940604950),(1049,986402681362366606),(1050,8965964399369407144070),(1051,30239791169550),(1052,136905573990600),(1053,1490983),(1054,16913268865),(1055,100617260548230),(1056,118761685926097),(1057,66524816007216),(1058,9335169528157993132214),(1059,7121280982050149761170),(1060,576511335945879578),(1061,9150454358654328406176),(1062,74962366798520776748540039),(1063,576527278595825714),(1064,9335043412525758087340),(1065,1094477526070542490),(1066,869297544030929050),(1067,101166680899713),(1068,123709823721632),(1069,9335169527061367455961),(1070,1139547611231781084),(1071,1094477526070509718),(1072,16309199026),(1073,133605361361050),(1074,1139544861244612796),(1075,100065222246415),(1076,8154384215269987958920),(1077,14362091609),(1078,9298140877039728304143),(1079,19193847834),(1080,133604757168311),(1081,139104597278924),(1082,76171514204247570341306537),(1083,576493191252230170),(1084,8590147606),(1086,1292566082363932698),(1087,391846156889833501),(1088,1121520016703504534),(1089,391843957598208014),(1090,1139544311488749772),(1091,916185041101049062167285293083),(1093,53332152991770),(1094,562985691509047338),(1095,111834825765780588316999730),(1096,576524531696156754),(1097,396364600662482970),(1098,963856088674541596),(1099,11879637126),(1100,576493741612023834),(1101,157236270129181),(1102,70374851567638),(1103,963849491604774928),(1104,1288147150836514842),(1105,66526963761232),(1106,70376462303274),(1107,70371965747238),(1108,106113609965617),(1109,1121523865061089449),(1110,1121530462735098056),(1111,1121520017039089872),(1112,101167352135848),(1113,995409880146993294),(1114,576496490189602833),(1115,68725584175163),(1116,37481017459623294560436276),(1117,30790016974862),(1118,119857236893723),(1119,1288149352678817814),(1120,15638003879),(1121,837748704118521878),(1122,1135043461848400082),(1123,986403780672577675),(1124,1396163716999209010),(1125,190221619183627),(1126,29058351126),(1127,123709354016928),(1128,869297544366366874),(1129,576509136654090262),(1130,136905506857129),(1131,123708816728209),(1132,76171514204269011489185972),(1133,157236270391325),(1134,1139540462862344379),(1135,75264561508571018922795192),(1136,103366643605651),(1137,1094477526070411402),(1138,117657408552975),(1139,136902151184556),(1140,9335142492817742848157),(1141,1139544860908806301),(1142,66526292623374),(1143,869297543829495962),(1144,869295894427861136),(1145,1666430276203339874),(1146,626472924439766858985140256938),(1147,1089987120515678387),(1148,120960977551387),(1149,118761684885527),(1150,13283268113554750586920),(1151,1558314196654506013),(1152,1121515066753458342),(1153,11289920815357093109783),(1155,1639378441399263276),(1156,8929206035155875692742),(1157,139104530129109),(1158,1139513522008572042),(1159,1139516821147566234),(1160,8929066404872709161106),(1161,9187347847351838892209),(1162,1950157048700657686),(1163,12987084357369814802520),(1164,136904768463029),(1165,846779546229678251),(1166,1094477526137757862),(1167,1121502422705299632),(1168,21542158350),(1169,118761685704839),(1170,11806492736650255753272),(1171,9335173998771600531624),(1172,1139547609687875765),(1173,8929070911221921120426),(1174,157234122432526),(1176,1135041812513849533),(1177,26391097819153),(1178,9298280542512233480392),(1179,14362534027),(1180,139104597278893),(1181,1044953873759264896),(1182,130306826453197),(1183,9335174031209341059223),(1184,869297544769175725),(1185,986403230916870298),(1186,1094478076094898330),(1187,869298644482162856),(1188,113648325319814054893584440),(1189,100065692762251),(1190,1139547611231355057),(1191,557135888794703072937349742737),(1192,1089992070801309901),(1193,139104932790485),(1194,130304208887976),(1195,1139547609688015048),(1196,7674566196924947456136),(1197,1089990971088363721),(1198,1612355193629237289),(1199,157236001693710),(1200,6368958884011645846577117779017768),(1201,1139516820946133137),(1202,1121502422705299616),(1203,121510599155912),(1204,1139516820879220880),(1205,1094493471136735379),(1206,136905506857170),(1207,11879669898),(1208,851282596369686674),(1209,1666430276136091730),(1210,1089990971155439762),(1211,85771570872335),(1212,9335169527058145902764),(1213,12618090910408166268950),(1214,1121529362753708233),(1215,1094493471136882835),(1216,1094495120471548105),(1217,3121280),(1218,1139547609419415733),(1219,1121523865128444088),(1220,1121502422705283248),(1221,1950089428668301334),(1222,869295344739156113),(1223,136904298930385),(1224,1139516820879220896),(1225,9298280542513306992820),(1226,70372704010266),(1227,846816880412436791966988501014),(1228,116008611299462),(1229,842273747041968275),(1230,8302030237549404053646),(1231,57128644878783260614418486),(1232,4722884447410435317786),(1233,1441220608355999797),(1234,213309618290737),(1235,123709890822301),(1236,1441222253865295925),(1237,222105711312945),(1238,102816485294234),(1239,1139531114798727325),(1240,68009973429083983533752335),(1241,14362288217),(1242,981904030141407378),(1243,15827824379233628250182),(1245,123709823656081),(1246,28723388481),(1247,7674741838959682371724),(1248,136905506644149),(1249,103366643761299),(1250,10552627601128924774514),(1251,968388282651123847),(1252,1139531116342476954),(1253,12765664862997775466522),(1254,118209782145162),(1255,1103514961828012178),(1256,1094495120403939478),(1257,2973824),(1258,66196252698791761784455307),(1259,98416425255046),(1260,14020102025498824507437),(1261,133605361377458),(1262,963870379036983310),(1263,118211795402887),(1264,8929061901821495361670),(1265,76473561110659443088392348),(1266,139101174407347),(1267,626472922447491476327232839853),(1268,11437499272096421175334),(1269,128107534688406),(1270,134706416558269),(1271,8929070911222122463402),(1272,9335174021314072215740),(1273,15906472113),(1275,1089992620221554834),(1276,1116971878398484496),(1277,1013431426690056349),(1278,139104932561077),(1279,1121520017039106208),(1280,9335169527061367193785),(1281,119311374540934),(1282,203417436708914),(1283,1139547611231379639),(1284,123157516910631),(1285,1540279456911474743),(1286,12483526683),(1287,123709017825295),(1288,133055739748507),(1289,9335169527061367193780),(1290,102816283992218),(1291,2482304),(1292,76473487157030168680571050),(1293,139104596877450),(1294,1486237360491945994),(1295,120960977617105),(1296,1117012560865607769),(1297,1013430877136027858),(1298,2580608),(1299,123708011454479),(1300,1139547611231781052),(1301,869297544769216672),(1302,139104597016748),(1303,869297544567799968),(1304,1135028616763613340),(1305,1139514072234369196),(1306,123703715831823),(1307,972895731106365586),(1308,1139516821147680944),(1311,53332488675393),(1312,9335174003719671251113),(1314,1540297600732454999),(1315,199018853187643),(1316,9187347846252058771629),(1317,1121502422369714342),(1318,1121523865061171383),(1319,136354475982937),(1322,134704335896755),(1323,75263602232830543892242582),(1324,8929061902373466046630),(1325,9335151503315465371820),(1328,9298167934925336166493),(1329,918845935957803149),(1330,106114953126033),(1331,1013428127618662560),(1333,1441218407722131516),(1335,15906472107),(1338,102265051635847),(1339,120406858768467),(1340,196820299743270),(1341,9150454358654328373421),(1345,101167351849095),(1347,1062225701984066208323351543830),(1349,1008927823371657360),(1353,1013431426757615773),(1354,117661100073106),(1355,1094477526137757873),(1357,1135041812513841332),(1358,138554706436213),(1360,136903225057464),(1361,1540294300586934359),(1364,1094495120471548039),(1365,990912328102273181),(1368,1094477526137757831),(1369,6899911046515666509959),(1370,9187491977930661314694),(1371,76473708765672976156090523),(1374,623997043402050974995499638963),(1377,172627352576050),(1378,229252201406514),(1379,1139547611231748280),(1381,1139516821147631786),(1382,102266795638827),(1384,117660226895895),(1385,50031738880017),(1387,1396163716999208998),(1388,1441222253865304119),(1389,1292601818639646749),(1390,27179237391),(1392,12886081585),(1401,166030215610406),(1403,233653469462570),(1406,123709554950289),(1407,1013428674152865937),(1408,1094494570581213330),(1409,213858702778378),(1410,13283268087714750464038),(1411,93702893101279751723859995),(1412,1121520013012082833),(1413,1121502422705283232),(1415,1121520017105748125),(1416,1121520016233332893),(1420,9298280542510085726375),(1421,139104060121269),(1422,203417369329714),(1426,108203288515468355166339110),(1427,103916131229862),(1428,136904298438801),(1429,292762566369886223),(1430,76169411027718040785748122),(1431,869297544769151130),(1432,35063091929836597465554958),(1433,9298262516566905512115),(1435,9187577550176570228920),(1437,1179663),(1438,138548934615101),(1439,981870491076804751),(1440,14631010331),(1445,119857237680263),(1446,11807051200050707832888),(1447,8707655931444491026493),(1448,837769592356388891),(1449,50032141623313),(1451,1139540462795194525),(1452,93698687838172068329078806),(1455,98967926169768),(1456,196820299743287),(1458,139104597057717),(1462,1523755),(1463,12148154512),(1464,869297544030847121),(1471,102264245534735),(1475,65894131933376787627720839),(1476,1135024762163830873),(1478,1121502421430018193),(1479,1135026965348057115),(1481,8929075414271926919334),(1484,1139547611231355048),(1485,76473745663671871773016233),(1488,8965959893569615552647),(1490,517963990832963601),(1491,76170370064724299151507543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542233,get4 s2542233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c1e083230b95 0x3bc3878a3108aa 0x56418280fb0e3e 0x1eec02583730a7e) (w 0x28d4061814f0b76 0x11ac1a082770776 0x12422283a3098a 0xf1c47f40ef8e2e)) (q (w 0xe9c311802b0b12 0xae13b8305010a 0x18c1f3808101e9 0x18c40684081818a) (w 0x139c0c180c10ad2 0x135426887df01ea 0x17241a58349069a 0x107419680cd0102))) (q (q (w 0xf4c1dc85030836 0x1e4c28c84550e46 0x22bc21f88ad08d6 0xe8c50e802b0e0e) (w 0x564367815b0d76 0x12c1b980490a7e 0x16ec3d487bb0b6a 0x53c2de865b0b5e)) (q (w 0x9dc1dd8a350186 0x342015c0ef0e2e 0x139c04f85690306 0x1464281870f08aa) (w 0x22b423583d3105a 0x134438388af087e 0xd241a1808509aa 0xe9c1a083210696)))) (q (q (q (w 0x185c2c486290ab6 0xe8c312861d0c42 0x14fc0ac86cf060a 0x1eec02583730092) (w 0x16f432d85bb0f52 0xeec51a80c3029e 0x1c3a040c71704ee 0x17241a0882d06c6)) (q (w 0x22bc2358131018a 0x16ec2da83730092 0x18451a80c3029e 0xac35d81590d9e) (w 0xeec0ad83a30102 0x126025871704ee 0x172403184250819 0x12438380d5010a))) (q (q (w 0x16ec2da804b06e6 0x30c0a785bd0c76 0x2040158061146a 0x56c35d81590d9e) (w 0xae38b82770776 0x12617682f102d5 0x12e08a81190011 0x1a7a030c27710f1)) (q (w 0x274c279406384ee 0x1bc413886e68103 0x1c3c08886ee810b 0x30614b8318813f) (w 0xa2c4b286d5063d 0x31656d889a8187 0x1c2068c78905e9 0x13604a8097009a))))) (q (q (q (q (w 0x89a04bc1610125 0xae44b781af1492 0x34c44e40ef8576 0x3ee1798b5681eb) (w 0x2cfa080c0750ee9 0x1d42d041238172 0x119c2c68468825f 0x4ce20a83d28263)) (q (w 0x7c074839b115d 0x52e41e87c2826b 0xf4c03980cd026a 0x8740cb84e11472) (w 0x4d652682570436 0x1fc02a890f0e9d 0x5ac4a081c105d6 0x7c109821d026a))) (q (q (w 0x15442a413584ae 0x25040e082eb00fe 0x95c00f821302d6 0x1fc02a890e82a7) (w 0x1fe52082eb0e7e 0x33403f8ab50295 0x7c09a815300e6 0x3343e1407f8436)) (q (w 0x4d603f827700e6 0x1394193835b1579 0x52e109821d1326 0xaea0a9c4cf0d01) (w 0xbac3e941a58cd2 0xba451c80ef12ca 0x7ae109821b043a 0x12b2107cb33166d)))) (q (q (q (w 0xfdc2aa427b857e 0x21e2141ca9b07c2 0x119407e80cd107a 0x87410d82130506) (w 0x95c09e80e5041e 0x25bc04a889e841f 0x15b422f83970972 0x1194234846b166e)) (q (w 0x1f0c32a80fd00ea 0x12341f086a510f2 0x7ac474816104ee 0x33410d821d041e) (w 0x6407282571506 0x29dc20641eb827a 0x83e350863b0f22 0x1a320f5c1eb0e2d))) (q (q (w 0x1bda142c27710d6 0x2b8418580610f02 0x15d40cb82bf0122 0x155c49a84e50ab6) (w 0xe0c1c28387088e 0xe841b783250652 0x15ec30682850746 0x6413b86a50caa)) (q (w 0x2a0c072802503d6 0x8740668257027a 0x1a843e78b1c850b 0x1c64382870d078a) (w 0x7ac07281fb050a 0xa1609e8277043a 0x1c1438687c11341 0xb9c00e87c90e32)))))) (q (q (q (q (q (w 0x87451c8319107a 0x108c33d888e8593 0x1d40a8879d0b76 0x1c1438686b9078a) (w 0x2e9435d42cd8e32 0x1c7c387870710d6 0x7ec16482eb059a 0x39410e81eb019a)) (q (w 0x7ae12b813d050a 0x15d4231838513e5 0x27144bd86b6850b 0x170c31d80751362) (w 0xb262bd86a10f86 0xb3638f8a0f1001 0xb343938ba70e15 0x56c21184c30592))) (q (q (w 0x1b3c5138b308593 0x1c3c166c71f0e0e 0xb9c16485550a32 0xb2441684648593) (w 0x236414182b309c2 0x28e418c831f02d6 0x39406681fb1492 0x7ac10d821304ae)) (q (w 0x52a141c21d027a 0xa0c12b821d10ea 0x12243fb82848593 0x7ac10d82c910ca) (w 0x244c09e80e5043a 0x49407742858506 0x244c4b28159050a 0x84c10d821d0506)))) (q (q (q (w 0x7240d240ef83d6 0x3340cb816b16be 0x8744c980ef04ee 0x298a0d2c21304ae) (w 0xe840b28157070e 0xecc0a58091012a 0x3343e180750d76 0x9400c82571506)) (q (w 0x4f4077827703d6 0x2440e281ae812b 0x2560d280948507 0x696094898f12a5) (w 0xa16244849b06dd 0x1cd437e89970de9 0x152c0b5819f03ce 0x15bc31d82bf05e2))) (q (q (w 0x1f341c286a10aea 0xa1426284231046 0x67e13b81a50742 0x252164c49b0f79) (w 0x334109821d033e 0x640728a8304b6 0x3bc12b81eb004a 0x10ec0744095827a)) (q (w 0x67e502871081df 0x67c0828a050da1 0x9dc03188790cf6 0x67e4358716820b) (w 0x8ea0f5c3fb07c5 0x2cf4185423b8946 0x7ac2aa42db8df6 0x2ad42aa42dd92ea))))) (q (q (q (q (w 0x1344267871e85eb 0xc3e19686a10cb6 0xc8609081190f91 0x237c54d884101d1) (w 0x4c217ac2f5156a 0x21e43e0852713aa 0xb9c17a883d003a 0xc06682b10566)) (q (w 0x87410d809500fe 0x52a03fc21304ae 0x264c03f8319032e 0x1fe1098257043a) (w 0x28e45af82b502bd 0x57a15ac2e90636 0x65c52680ef0476 0xc6c51c8003056a))) (q (q (w 0x12244be423b85d2 0x2ad44f880e90f26 0xba451c82eb0476 0x84c10d821d00fe) (w 0x1fe12b80950006 0x13841a988b30c65 0x1284082423b9542 0x14642ab823b0f4e)) (q (w 0x119c082423b8aaa 0xaec028805d028a 0x14613b887901fa 0xad600181210aed) (w 0x8ec06680cb00a1 0x7ec2aa85190a66 0x84c12b807f019a 0x14610d8095043a)))) (q (q (q (w 0xe2211dc417067d 0xda411d83a10716 0xc02880ef064a 0xe82028c21b012a) (w 0xda411d805f071a 0x8ee00180ef064a 0x14644f682b50209 0xbcc066823b0aaa)) (q (w 0x7ec02882b10566 0x86c12b809500fe 0x9dc0668645043a 0x4cc233405180fe) (w 0x4841ca8527118e 0xeb41cc41058006 0x3be0018ab501de 0x1364077830f0835))) (q (q (w 0x3a416e82771326 0x2cec3e140ef8006 0x13840ce810501de 0x33410d814b032e) (w 0x95c4c98277012a 0x14410e807f0426 0xa3401e4051826a 0x144109821d02d6)) (q (w 0x1fe2c18652807b 0x256389844f0e11 0x3be35285a30ed1 0x24b2082c0d502a1) (w 0x1e7438741338c22 0x1bb209ac71f0e0e 0x17ca0a5c01d0ff6 0x676066825f03f6))))))) (q (q (q (q (q (q (w 0xad636388db0de9 0x2c42175c4710811 0x19e40b542f58252 0xba4061430f831a) (w 0x2a0c4ce40c392ca 0x1d3c44b864b11ba 0x25040b280c310aa 0x40c43c40c38516)) (q (w 0x554191c6ed0d9a 0x56c191434182b6 0x22fa191c31f171a 0x2dc23286a50b46) (w 0x1c5c25f8ab50166 0xc7c0c8893b0646 0x26c14588971162 0x96c01180cd003a))) (q (q (w 0x2e4c0e4874684b7 0xa2c4c68965063e 0x33400e83411496 0x14a432843238136) (w 0xd260d389328683 0x79c00e86ed0d72 0x3443a4434d923e 0x3441a486ac81a3)) (q (w 0x1b021a9c8c30693 0xd4a1b1c39d1266 0xd8c0ac81fb019a 0x2dbc52c8341069a) (w 0x334145891f03ce 0x96c191809b1496 0x69c3f7814c869b 0x7ec06686ef141a)))) (q (q (q (w 0xd3415f814b02b2 0x96c04d8a4b03f6 0xd3600e87168297 0x260c2b2846b13fd) (w 0xd4c3fd86f286a7 0x154c5638519069a 0x1f5415f8b93032e 0x52c4b2831f11e2)) (q (w 0x96c52581fb0646 0x7920a5c09b0516 0x17dc3cd825b9676 0xc8e37781a70552) (w 0xd4e5798ac50ba5 0x5aa191c15b0645 0xc7c0c5837b8392 0x7ec0b682bf0646))) (q (q (w 0x26c21f8a568647 0x1ac4568812e86fb 0x1b2403a81048713 0x83438541058d5a) (w 0x168c082835305a2 0x5641c48af30bb2 0x247c4b281e702b6 0x41411c8322820b)) (q (w 0x97c0fd826102da 0x52c1be809b0516 0xa9c34e85f8820b 0x83638381a7141a) (w 0xa9e0ac82fd12c9 0x247c0f38a1715e5 0x7ec0b6820d057e 0x52c130837d04be))))) (q (q (q (q (w 0x26c08282a70516 0xbe44c8816a820b 0x23c20a5c15b131a 0x1bba106c31f0316) (w 0x8e41bd4105820a 0xa2c4b2831f131a 0x740828716854f 0x56c1a7831e820b)) (q (w 0x2b406443238516 0xbdc4c282450802 0x1ec11d40ad8a6a 0x105406781270012) (w 0x1cc09a40cf81d2 0x1194192836f0742 0x2dc3ac84471406 0x33c00380e30166))) (q (q (w 0x22ac4f685330846 0x6440d683b70e06 0x299418c82fb02d6 0xc8c41e8963015a) (w 0xa2c525825f0046 0x52c2be40ad820a 0xa2c49340cf8f8a 0x2b4153815b107a)) (q (w 0x247a093c105019e 0x5aa09ac2fb03e6 0x56c41e8135024e 0x41406780ad054e) (w 0x1464502871e824f 0x33413083b70e06 0x17d42d187cf0e92 0x1b3c50682ab0bf2)))) (q (q (q (w 0x20f40aa81fb0dde 0xafc05682a702b6 0xa2c09381f50632 0x1e5a056c105019e) (w 0x111c1958ab514ea 0xd6c355893f11aa 0x65c18c82fd0f5e 0x292c52c80b5158e)) (q (w 0x49e144816704c2 0x1c1a09acab502bd 0x1bbc09a80e310fe 0x1f4456141358d9e) (w 0x133c09a825f03f6 0xafc17e85190e3e 0xedc38188ab16da 0x62c0c8820d0632))) (q (q (w 0x2b4377812702f6 0x56418041278512 0x59c0c5820d0632 0x1bba09ac28902ca) (w 0x247c0f383630692 0x59c0b281590602 0x98452581fb019a 0x49c082883d026a)) (q (w 0x1f2a09ac289015a 0x1f543c584430252 0x414093883d026a 0x1dd2093c28902ce) (w 0xc6c0f382fd141a 0x12943ba4135863e 0x5643678a0d125a 0x1aec0d38075026a)))))) (q (q (q (q (q (w 0x49c3e2857d0dde 0x49e05681050512 0x4a420c84c10989 0x145c38384230052) (w 0x1dec07b80f310c2 0x1774055809d09c6 0x7ec39082470a06 0xec0b84029819a)) (q (w 0xddc277403b939a 0xef4282802d09e6 0xec383842f11da 0x334014871f0416) (w 0x8bc0fd816d04c6 0xab415781e504ca 0x16bc31d879b0632 0x79c0f787870cce))) (q (q (w 0x1dd42dd85bd0b7e 0x5643678a0d125a 0x1d45b687210dde 0x1e62014c57d0f8a) (w 0x2b4c3ba870f01fa 0x1d4014831d03ce 0x1aec5b681b305f6 0x25a43e286ef02d6)) (q (w 0x49c05681050afa 0x28342ce814e8053 0x1c8c0ac8a270d9e 0x247a01dc6ef107a) (w 0x5ac39682fb129a 0x414478803b12d2 0xa41458127015a 0xee5cc872c8053)))) (q (q (q (w 0x239204ec53516c9 0x402056c07513f2 0x67443c40f38206 0x7ec28c81528203) (w 0x2a5c1a786510e32 0x26c00e828b123e 0x22ca00ec02905d2 0x2cbc54188dd101e)) (q (w 0x62c325817d039a 0xd3c02882610452 0xa4174891f0516 0xd3200ec01d0f8a) (w 0x49200ec01d107a 0x15d44a286930912 0x4160d581c71402 0x2674196879f0e0d))) (q (q (w 0x1464166412782b2 0x1c3c09181271006 0x49e0fd81590afa 0x49c24483171445) (w 0x243c12b8ab71012 0x5640828acb0eba 0xa240b582c905d2 0x26c2be80cf12d2)) (q (w 0x26c2be82e90282 0x4140788a38820b 0x15f406782e912d2 0x26e00e80290136) (w 0x292c067c05104c1 0xa2c58c40f18516 0x7340e080c2820b 0x14408282291472))))) (q (q (q (q (w 0x26c078801d0516 0xba41ff40c38052 0x30c3d8808b0cee 0xa404d80f10516) (w 0x24dc05987dc8117 0x97c2e0843f156a 0x22c10e8ab10f62 0x7404d828b01e2)) (q (w 0x9442f401d8052 0x845d04027804e 0x266c0e188e08043 0x214c0e1830e8053) (w 0x53c3da85ba8117 0xc2436386f70e02 0x6ba04dc2771242 0x30e003899b0052))) (q (q (w 0x97c131808b1289 0x30c29e408b843a 0x10ac3c140c3800a 0x1ae435986c10d5a) (w 0x3c657088e500ea 0x2b8407886090df5 0x11841d087590252 0x1e142a7841f1602)) (q (w 0x9dc15f82f105de 0x2184045816d0186 0x5ac010802710e2 0x97c0c685130482) (w 0x1dd2082c21d04c6 0x1d640948ae101e2 0x47423085750742 0x218407e8b010176)))) (q (q (q (w 0x84013821d10e2 0xa6a093c75d0342 0x255409389230a9e 0x22c06181050eba) (w 0x144c1208263031a 0x7429e821d04be 0x9dc3a086fa8117 0x1d640948ae101e2)) (q (w 0x3945a584610742 0x218406680270042 0x1fc2078c871043a 0x1d640948321095e) (w 0x106404d83a10746 0x3a4090805b00aa 0x218413280f10012 0x30c13b88b110e2))) (q (q (w 0x3f40b282bf019a 0xbc410e82ef165a 0x2c9a04dc01d02d2 0x1dfa078c16702fa) (w 0x2b8435c86f900ea 0x2341d087590252 0xb144388a070832 0x46402d80550606)) (q (w 0xafc066801d04ee 0x151410e80f10136 0x41606180090116 0x2474146808d0fe1) (w 0x49e3f285d102da 0x2b8409389330d65 0x10641d087590252 0x5ac066827701d2)))))))) (q (q (q (q (q (q (q (w 0x15c02e887110c2 0x41442981a10012 0x26c15f80c3003a 0x3c610e80f10116) (w 0x181c320840d0e11 0x1a9c37a4105919a 0xa340948a4f020a 0x1464230816b0742)) (q (w 0x218458080fd0772 0x9dc47188710a26 0xc061821d003a 0x2ac41328021004e) (w 0x3c455880e5047e 0x22c06682bf0136 0x33400e80608043 0x844a280fd004f))) (q (q (w 0x21bc38340218116 0x9dc07e857b0b86 0x22e00e82b900c3 0x14341b083b908d1) (w 0x1a4426788a50e1e 0x7ec13b86a10f9e 0xaec383871f0342 0x26e010801d00c2)) (q (w 0x3c613b81530df9 0x2542082c4e10a99 0x5a450c41278922 0x5065378501026b) (w 0x9720a5c4290971 0x1c34b40cf819e 0xc9c1e789c882a7 0x5ec14680ce82fb)))) (q (q (q (w 0x67619488848317 0x24920d5c00508fd 0x239c13b41c38b02 0x8362bf891683df) (w 0x10da114c5830119 0x1429c423b8afe 0xa2e0e489e68513 0x25220a0c14109fd)) (q (w 0x9dc16d42a78afa 0xb362c38540855f 0xc2a07cc44101f1 0x15f216dc30504ee) (w 0x14fc11441ef83de 0x7c439b814e8453 0x1b8c0a742f780ea 0x44c01f895e8607))) (q (q (w 0xb3e16789d88227 0x21f2187c1590991 0x54218bc92d0206 0x168c3744321819a) (w 0xd2652a83b68647 0x1d445c4847b1129 0xd3e395816a869b 0x1c6c13a80d30c1d)) (q (w 0xa0437843538dbe 0x1b7c07a86ec86c7 0x8b434c437b8e1a 0xe2612a825306fb) (w 0x2d32042c0850dad 0x74442e438d8c1a 0xb6437943998b6e 0x22ca16cc7bf0d8a))))) (q (q (q (q (w 0xcec20d41238246 0x119c4fb84688677 0xe962e6865e8737 0x20721d3c36d0a41) (w 0xeee24f845b10b2 0xf0646b83b314cd 0x63a17cc2f90d75 0x2334324418f917a)) (q (w 0xd402643c788aa 0x14a40cd403583ea 0xf860d38898809b 0x5aa1f3cb510db9) (w 0x56c0fc43f5809a 0xb2441189f083f3 0x180c50f43ff85e2 0xbc42ba81c7056e))) (q (q (w 0x24e41ff87ed098a 0x1a44387440182d2 0x19ec217c7070e3e 0x7ec219c01d00c6) (w 0x71c225c2b7086f 0x100620082f10aea 0xffc20080270841 0xaec07e893902d2)) (q (w 0x9e1788575038e 0x112a1ffc7cf085d 0x9c24481c705e2 0xcec20b81228803) (w 0xf8c1648401102a 0x270c15d82b7092e 0x127c24481c705e2 0x9c24b8129004e)))) (q (q (q (w 0x1a840fd83fe8247 0xa240f5833b0116 0x7413b80270912 0x48c50985711046) (w 0xffe16482f102d2 0x1440f5833b0115 0x15c441183ff0052 0xb240b481231426)) (q (w 0x9e013848905e2 0x71c0048a291099 0x9c3ae80590186 0xf32014c01d05e2) (w 0x14615c82bb0432 0x134a02cc28f1455 0x4ca045c1890306 0x48e41e86cf00ea))) (q (q (w 0x1ebc026823f02d5 0x4e44f141338b6e 0x2f43bb82bb08ba 0x14a424187b907f2) (w 0xa6418e871f0732 0x5940b484b70526 0x6260e881cd038e 0x14441fc845d094d)) (q (w 0x10a43a841c78ae6 0x74633284de839b 0x15bc49c83850a01 0x4ce1cc8132847f) (w 0x233a14cc01d0df5 0xd92164c3b302ae 0xcee1bb81bf0b8a 0x60c19d84cf09dd)))))) (q (q (q (q (q (w 0x176c0f088a70086 0x8cc351866b0af6 0xf2404587e28307 0x13ac15b81fb0a1a) (w 0x1a8c32e81830342 0x18e4119869f0cf6 0x4a0c1c735057e 0xd9635e833b80ea)) (q (w 0x25ca0c1c57b0306 0x6843f182b70792 0x197426788a50116 0xd9434f867b0d46) (w 0x8cc450857b06cb 0x60c39a82bf0c72 0x60e22680fd1142 0x6840f0836511c9))) (q (q (w 0x1cd411982bf0576 0x9dc2bd85db0c72 0x60c1cd8361003a 0x1f642d1800b04ee) (w 0x2014010801d0532 0x7c419d41838532 0x1c5c52788a283e3 0x255c1d983a30e42)) (q (w 0xcee1d883ad0f4e 0x7413b8aab0699 0xecc38b83a3072e 0xecc19d87170fae) (w 0xcee00e82770746 0xd362458733098d 0x9842bd82650719 0x9dc01987730032)))) (q (q (q (w 0x25bc1414033803a 0xd9640b82608507 0x229406a81d902a1 0xd84157871f0e0e) (w 0x99435285a306ca 0x842bd860d169a 0x1f1a157c01d04ee 0x33c12e83c983f6)) (q (w 0x9dc34f867b0046 0x9941578021003a 0x9dc2bd860d169a 0x55c1a64023803a) (w 0xcec0108023023a 0x26a011c2990306 0xf63ee803d05de 0x1a7c33d83c90fb9))) (q (q (w 0x8401e801d04ee 0x5840e5403d823a 0xe8401283648137 0x8fc3f684c4804b) (w 0x84c0e58161050a 0x74130825d0032 0x9c1a7423f8006 0x72c0b08021050a)) (q (w 0x5ec00dc01b1162 0x84001801d047e 0x8fe03e802506ce 0x8fc0c5801b019d) (w 0xd9c010801d11d2 0x1f419d8265004a 0x6e00180050306 0x8c01e80330135))))) (q (q (q (q (w 0x99401283670036 0x1f414c833b003a 0x6e00180050306 0x9dc01e838d0af5) (w 0xc14c801b003a 0x53c1698b2a8047 0x233438386cf01b6 0x1c40e282bb01fa)) (q (w 0x19fc0f382bf012e 0xcec00d807d0c72 0x8c09380030532 0x9dc2bd86a50b46) (w 0x3ea00dc021003a 0x49c00d89af14de 0x216a00dc0210046 0xa426288230a02))) (q (q (w 0x49c19d801b0912 0x140c180210046 0xc941ac8b868037 0x7c1b240238006) (w 0x1d445434025804a 0x113c35c40338d4a 0x18e201ec6b50d6e 0x4ea038c265100a)) (q (w 0x151c38f81bb07e2 0xa042a48a6b0c72 0x16c4345857b0c1a 0x2543a8879106f2) (w 0x6c00e82770532 0x28b204aca4f0e2e 0x151c15f80270a32 0x1a2c140867f054e)))) (q (q (q (w 0x7413b80950b62 0x2a8c38940278532 0x18fc01387090e4a 0x9e00e801b0fb2) (w 0x8401389b30e41 0x2ac400d8432804f 0x9c0c588b103f6 0x6c10e8436812b)) (q (w 0x740308a148037 0x254143816b0036 0x21da00dc0270316 0x7c42bd4027873a) (w 0x256568887880c3 0x3f404a82c7004d 0x289415586ee804f 0x1c5a013c0fd004e))) (q (q (w 0x9c232846b147e 0x295411e80230076 0x9dc2ab855509ca 0x6c3838299003a) (w 0x8e45881fb1506 0xdbc52a802708c9 0x2a841ad83390aa6 0x261a013c1fb0006)) (q (w 0x9a04ac44709ca 0x1c5c3c8846b064a 0xd6c2a9823d0076 0x22c40118423012a) (w 0xa6400e82771506 0x43443740238036 0x183437789a9134a 0x1f642bd86390b46))))))) (q (q (q (q (q (q (w 0x994005801d04ee 0x1c1c14c8023004f 0x223439140238036 0x7ec5cd86ef16da) (w 0x5ec146825d14b2 0x6c14c802302ce 0xee04f886e8047 0x256262838306dd)) (q (w 0x743ec85a30075 0x9204bc3810e0e 0x131431c82650f9a 0xa6400d809704ee) (w 0x17f204dc01d0702 0x14ac29b863904ca 0x208c19581a51072 0xeac1d7801d04ee))) (q (q (w 0x122c16c830a81f7 0x183407d809b0912 0x9dc04b82990af6 0x26e1c0801b003a) (w 0x155428c85650e45 0x16c434a867f04ca 0xb64235801d04ee 0x25c24582990912)) (q (w 0x121c41183810036 0x3ee1c0801b012e 0x13143e680270049 0x25c14c870701f6) (w 0x2012013c3810036 0xa6404d80270766 0x1c0c43681e2804f 0x1e4413085db02da)))) (q (q (q (w 0x7413b83d70af6 0x108c0728821100a 0x25e01380231246 0x9404b881b0965) (w 0x110407289df0746 0x1d4401380231246 0x248c211801d04ee 0x9dc03880270046)) (q (w 0x20cc1954025803a 0x108c22087510746 0x39419e89df0966 0x1f400e82771246) (w 0x1c60138023004a 0x2d3a03ec0270045 0x25e186830903ce 0x2b0c375820d0de5))) (q (q (w 0x1f240958145057e 0x182c2f886550972 0x7ec1cc80970c0a 0x271c2898829070a) (w 0x5ac21d875900da 0x153c1eb80cb0362 0x277c01084230882 0x1f449180e51042)) (q (w 0x994143828d00e2 0x7413b80050006 0x97a012c025004e 0x39441082610692) (w 0x12442ba40238046 0x2c6421d84fd05e2 0x248c07284b31566 0x62c55880cf1162))))) (q (q (q (q (w 0x9c01280230036 0x8e14c80270e2e 0xf02012c0e51041 0xfb407b402782ae) (w 0x1ac52d402d805a 0x235c1da83bb028e 0x952035c49f0996 0x2c2c1e6406d82ee)) (q (w 0x1f63a1887880e3 0x162a04dc0d3025d 0x9b42c9830301fe 0x21e4150825081ef) (w 0x3ee2bd85ef01a6 0x143201bc46b006d 0x162c30a82030786 0x13ec292866f0ce2))) (q (q (w 0x10c00881bd030e 0x29e40f288a7068e 0x1a8c32e857b0bb6 0x2041bb869f0cf6) (w 0x44c0a640ff899e 0x49e18381c28227 0x4ae13b83070cfd 0xaea097c3b30989)) (q (w 0x39c5a5852d12aa 0x28a4026897f1016 0x4ee24482e9003a 0x51e236846f0f59) (w 0x1c7a0bdc1a70595 0x143c401418393b6 0x19ec502418b8176 0x1c7c37082510bce)))) (q (q (q (w 0x7436d87b303f6 0xc6413287790a32 0x7417481350382 0x7441d85ec8363) (w 0x3f400e86db0dc2 0x70418c82650362 0x4d6174801d026a 0x1de40e0852914f5)) (q (w 0x78a0d8c2e9003a 0x1aec3cd80751076 0x7540f3814d0b7e 0x21120e2c6db0ad6) (w 0x740ad81c50906 0x13c0ce83df01fa 0xba44e18315024a 0x13e09a81b110aa))) (q (q (w 0xc6c18e828b1095 0x7160b482e9003a 0x23742db808914f5 0x7560b282e9003a) (w 0x4d40e2815b009e 0x7140ad81d50912 0x213c36f404f826a 0x1e4438d41f18f22)) (q (w 0x2a2c0ea41f183e2 0x7140278a3903e6 0x13e09a81b110aa 0x5a414b818b0905) (w 0xadc027885502ca 0x7417481350362 0xba42948a2c809f 0x1c1134135809e)))))) (q (q (q (q (q (w 0x14d44958677035e 0x4d402782e9003a 0x29040c987aa8317 0x6c6027818b02d6) (w 0xc6c044815b166d 0x6c40b382371472 0x226174818b0fea 0x2be20280af0191)) (q (w 0x57a064c28f0489 0x65c0fa8559097e 0x3240b58a410326 0xadc0388139015e) (w 0xba40c580890572 0xba433b4071809e 0x6ba057c04f0113 0x24ac05789cf000e))) (q (q (w 0x4d403888031252 0x1c602782e9003a 0x2b5a057cb3b106d 0xc640bb859f04ca) (w 0x2bc0a881e70b7a 0x1c1c36d86e11676 0x2d62057c01d05d2 0x16442de81a10b3e)) (q (w 0x212a064c17702a2 0x2bc0ad831b1466 0x1c402782e9003a 0x11ac3c88352815f) (w 0xba403e81fb0e56 0x7436d801d0f8a 0x4d60578071149e 0x1b6c05787c50f85)))) (q (q (q (w 0x7c20afc01d00e2 0x7d40184167803a 0x24f41d0803d067e 0xc941c283930716) (w 0x59c23588dd0a02 0x1cc03a8a2d0c06 0x1f1452782e902be 0x2bc027813502d6)) (q (w 0x1f40fd870700e2 0x2bc3e282e90db6 0x1b82018c01d00e2 0x7436d403d81ae) (w 0x1f0c0818b7e809f 0x1c63e1897710f2 0x5bc56b818503c5 0x16fc3cd85bd0b3e))) (q (q (w 0x4cc09d879280fb 0xc544fe843f1256 0x2be00e82e90062 0x8640c981c502d5) (w 0x2b2c18d831d13de 0x9dc00e8b6d05d2 0x10fc2be41358342 0x28bc13b413b826a)) (q (w 0x140c498855282bf 0x7406286e082cf 0x440f1416f84ee 0x19043cd840f0962) (w 0xacc12a88310bd6 0x5bc1dc851703f6 0x6a441d81670e3e 0x1b8417386cf0e0e))))) (q (q (q (q (w 0xcac1b88277003a 0x108c01e882d0e1e 0x11141fe801d0e0e 0x79c09a813b0afa) (w 0x59e13b831b063e 0xccc2ea863b0961 0x5dc06b87a503c6 0x1b9438386c100ea)) (q (w 0xdc438a8277003a 0x7d40b38823105a 0x215c0f3816b032e 0x9dc21181a9063e) (w 0x4d409d857d088a 0x94c2f285ac81af 0xf441d86cf0fbe 0x9dc00e86e10d76))) (q (q (w 0x108c0d48371093a 0x35c132813b0e0e 0xff4195827714ca 0x4ee09a857d088a) (w 0x4ec18e82e503dd 0x16409a827701ae 0x27fc09a82770afa 0x132202cc1350afa)) (q (w 0x15f438384cd0af2 0x24ac3ea894681af 0x15f413b801d02be 0x57e00e86e08277) (w 0x68409d416784ee 0x59c3b180d68277 0x1f540b5885704ca 0x7ec13b857d0a5a)))) (q (q (q (w 0xb9442a82b701fa 0x4ec29687d502d6 0x68413b80590afa 0x1660d386ef026a) (w 0x27f418e83411255 0x2db441e87c505d2 0x68413b801d00b2 0xe3c09c81c680b3)) (q (w 0x24ac2948a290b6e 0x1f14174890f13fa 0x35e13b801d107a 0x1c3a057c0af04ed) (w 0x201c1dc83d7018a 0x20a062c2b71256 0x220a041c277051e 0x20da09ac1a10fb6))) (q (q (w 0x4d4132831903ce 0x2cec06980c50e0e 0x6840418277003a 0xefa041c1670e46) (w 0x21c0b187e3005e 0xae0d1802b04d2 0x208c2d0837102ea 0x4d4132831903ce)) (q (w 0x1f431d85ab081a 0x1d40a885bd0b7e 0x1c1c2118167096e 0x10fc36d8277087e) (w 0x1aec13b801d0106 0x15a423a870e805f 0x7ec38f84e913b6 0x20ec12a8b6109a6))))))))) (q (q (q (q (q (q (q (q (w 0x14643918277003a 0x10fc2ab855509b2 0x1ea40ac86cf02ce 0x16f432d859f0b76) (w 0x56c35d807502a2 0x209a03ec05904ee 0xaf428b88610176 0x199458284cf0e3e)) (q (w 0x95413481fb0b36 0x14fc0d1883b04a6 0x16f432d859f02fe 0x1f435d807502a2) (w 0xb940b5816701a6 0xbc15f831105c6 0x2bc0ac815b0d9e 0x740d0805901ae))) (q (q (w 0xef43c6408384ee 0x2ac3f182110662 0x68c2e385df034e 0x5d40eb802a810f) (w 0xb4134808704aa 0x103c50583710346 0x1c1c04184231046 0x167c31d85ab00fa)) (q (w 0x5442de85bf0b5e 0xb8c0b5817f01a6 0xbc15f82e50622 0x59c36786bb00ea) (w 0x56c0ac84b7015e 0x16413b81a101ae 0x15f417480c88057 0x59c069807504ee)))) (q (q (q (w 0x35c0ad802b0d76 0x2db402c81a104ee 0xb62678b048057 0x17542cf80d304a1) (w 0x7cc35d807503c2 0x7ec18d826503de 0x9dc015816703ce 0x1aec0698932805f)) (q (w 0x59c017805982b6 0x79c0158277107a 0x1f607986ba805f 0x9dc0ac815b0d9e) (w 0xbe407986ce8107 0x2e4058816b027e 0xc6c42382370326 0x9dc00e86ef0106))) (q (q (w 0x20e01781e70056 0x16413b801d1095 0x1660f3827702ce 0xd0421f88f7100d) (w 0xc4328823d00b2 0xac13b801d0106 0x1c4b74059805e 0x19444fe892b139e)) (q (w 0x20e1a08277003a 0xd0404189fd0449 0x9dc00e80590f8a 0x2f4241402f805e) (w 0x255406b877700b3 0xa4400e82371452 0x1072041c2770f8a 0x5ac47087790a9e))))) (q (q (q (q (w 0x89c47b803111ea 0x1f141488083044a 0xc6411b831d003a 0x22ea041c02f04ee) (w 0x21e0b386bb00ea 0x20c13b815b04ca 0x7ec13b831d0632 0x56c0434083805e)) (q (w 0xc64132883d04ee 0xbc0fd8277063a 0xed400b402f8106 0x132c24d8034802f) (w 0x17a201ac277076a 0x3840ad80839676 0x22040f78707063e 0x89c47b82e5016a))) (q (q (w 0x7ec13b801d044a 0x21e0b3857d0472 0xc7c0ad80d30105 0x59c13b82e503de) (w 0x1aec0ad80168107 0xc0403a8165039e 0x4a407087cb0bd2 0x2f4440896d0e0e)) (q (w 0x21c0418971016a 0x742be816702ee 0x8e40fd802b04ee 0x1e2431e4017805e) (w 0x1bbc50686bb0552 0x7ec015815b0107 0xbc17482fd057e 0xd4041408784ee)))) (q (q (q (w 0x8940ce816b010e 0x5c17482fd05f6 0x7ec0158277003a 0x5e0178239057e) (w 0x7d4367807d0ddd 0xac17482fd02d6 0x72413b81e70472 0x277201ac02f002e)) (q (w 0x10fc13b801d00ea 0x1aec2be82770faa 0x72401a816b03ea 0x9dc00b81e70626) (w 0x5e01782390056 0x89201ac48908c9 0x20f4174897100b2 0x8e413b801d0f8a))) (q (q (w 0x27a200bc02f002e 0x1e6c2cf875b1152 0x81c15485f70bea 0x1c7a017c17704ee) (w 0x1d418b40598ee2 0x20e28b871e80fb 0x21e13b801d0181 0x1c7a057c0fd0f65)) (q (w 0x246c56540b18f72 0xac06985908177 0x3060b3817702ce 0x9dc0ad807d0d75) (w 0x1f1203ec7c50056 0x132426588510756 0x15f413b88590f2a 0xbc04140c58f8a)))))) (q (q (q (q (q (w 0x17e432384550772 0x12243878107055a 0x1bbc03e80c508d6 0x1b3c0b380170056) (w 0x9dc2be87c5062a 0x5a40b280868057 0x9dc17486770176 0x21c0f98b3a805f)) (q (w 0x30413b816902ca 0x5c017802b057e 0x7e418c407d8afa 0x9dc0b582410636) (w 0x7d459d40878f8a 0xc72062c2770177 0x28b404380c5144e 0xbc01582bf00fa))) (q (q (w 0x5c13b857d0f8a 0x2ec060402b8182 0x289c18f402f84ee 0x30413b8291005e) (w 0x2740b5402f8056 0x304513827680fb 0xac03e8276810f 0x1114272407d805e)) (q (w 0xc6c12189190aaa 0x9dc03e81ef02d6 0xbe043802f0056 0x7cc18e83b3129d) (w 0x59413b8b3b02b6 0x9da017c0c1005e 0x34c3db407d94ca 0x1bbc3678103040e)))) (q (q (q (w 0x1b8415f82e905fa 0x21e41e8277003a 0x34c37780af0bd9 0x21c18c82650cc6) (w 0x1f441d87b90e3e 0x14fc06080171676 0x20f404e801d0dc2 0x5e13b802b005e)) (q (w 0x1c7a015c77d0e3d 0x5c308402f8a26 0x21e039815080fb 0x15ea04ec0170c89) (w 0x5c3e140af802e 0x1bec3b287348177 0x1a92060c0170dde 0x146c44840c5802e))) (q (q (w 0x183a064c017078a 0x1c7a06bc017019a 0x85438f40f387ae 0x4d628a871e820f) (w 0x89a09cc76d0e3d 0x140c1f1413b8a06 0x59e00b84b8827f 0x151a0b7c5290e3d)) (q (w 0x5c2a44175802e 0x64e00b85428317 0x1c7a0cbc3d10e3d 0x140c1f241b187aa) (w 0x71e1ee871e838b 0x1c7a0e4c3db0e3d 0x5c2b341cf8a1e 0x78600b856283ab))))) (q (q (q (q (w 0x1c7a0f7c0170ac9 0x5c18441f1843e 0x7d6406871e83e7 0x1e420fcc5030fd9) (w 0x218c38f4203802e 0x856462871e8423 0x12f210cc0170c1d 0x5c321421d802e)) (q (w 0x6760ce871e843f 0x1c7a112c5031211 0x5c2d842279216 0x8e600b874c846f) (w 0x1a7a11ec0170d41 0x5c351423f802e 0x91600b86368487 0x21e2134c01710ed))) (q (q (w 0x5c3534277802e 0xa2e32b871e850b 0x256a147c96b0e3d 0x25fc38f42a78a06) (w 0xabe4c0871e8553 0x26a2159c50312f9 0x5c3f242b7802e 0x88e111871e8597)) (q (w 0x1d42177c50313c1 0x140c49a42f1802e 0xbee4e0871e85f3 0x2842180c50313d9) (w 0x5c3a943038a06 0x886110871e8613 0x1c7a185c0171121 0xdac38f430d9552)))) (q (q (q (w 0xc4e00b869a8623 0x2a7218ac017095d 0x247438f43178a06 0xc7628189788637) (w 0x158218fc017105d 0x5c2f94331802e 0xce600b8ad88667 0x1cd219dc9d10e3d)) (q (w 0x16dc38f433d802e 0xd263d7871e8683 0xfba1a6cb010e3d 0x5c452434f802e) (w 0xd6600b88a686a7 0x11ca1adc0170811 0x5c44c4365802e 0xdc600b88b486d7))) (q (q (w 0x24aa1c0c017089d 0x140c3e343838a06 0x50e2818142870b 0x2321c5c0170b65) (w 0x114438f408d802e 0xb16162871e871b 0x22721c7c5030d11 0x140c2594393802e)) (q (w 0xed63b3871e873b 0x1c7a1cac5030729 0x5c39843bb8eaa 0xefe00b87a2877b) (w 0x21221e0c8350e3d 0x140c1e943c3802e 0x4e00b80128793 0x6da1e6c0170c71))))))) (q (q (q (q (q (q (w 0x14b438f41b7802e 0x3d600b80f487a3 0x2021e9c0170d95 0x5c0a54081802e) (w 0x83e00b820e8297 0x234a0a0c5030281 0x5c17543d5802e 0x86010871e85d7)) (q (w 0x40216ec50305b9 0x140c0784101802e 0xf5e281891081e3 0x1faa061c0c30e3d) (w 0x5c17b43db802e 0x7ae28181ea85ef 0xe6a167c017059d 0xe6438f439b8a06))) (q (q (w 0xf761fa871e8733 0x19fa028c0510e3d 0x5c4ca43e3802e 0x3be00b80ee87cb) (w 0xdea026c04d0e3d 0x5c030437b802e 0xf8600b83e080c3 0x25a099c1330e3d)) (q (w 0x140c47b4097802e 0x5c281803287db 0x3ee00b80fa8067 0x3fa0e6c0170399) (w 0x5c0bd40ff802e 0x5e00b807082f7 0x1a52038c7650ddd 0xfbe28c81ef046e)))) (q (q (q (w 0x7ba1fac26f07c5 0x133c57b43fd8a32 0x10a438943ff8486 0x8d41ed44018e1a) (w 0x2bc2d282011586 0x1c6c1f986d2846b 0xfce5b086d687b7 0x1b62202c46b0405)) (q (w 0x81c1f2440996c2 0x105e0d08080881f 0xcf2210c6db04ed 0x18ec11e442f857e) (w 0x10c4e5443392f6 0x51c2c5810f029e 0x37c45182030686 0x191c2d1843301b6))) (q (q (w 0x1b6c05d4437818a 0x111e0ab8afe888b 0xdbc1d080730889 0x122c1a8835d12b2) (w 0x111c1d984cb0892 0x55c0138b0911ae 0x1b6c43380ba86a3 0x10e4187444586a2)) (q (w 0xebc533430f82b2 0x56418789a7093a 0xc1c1c586ae861f 0xd44222830f0db2) (w 0xe2e4fd84c886a3 0xebe36c80610d5d 0x1b7221cc15902ae 0x110c17a444581de))))) (q (q (q (q (w 0x10e41a88b0f0992 0x146173805085eb 0x1c4a173c65d0485 0x92425d435187b6) (w 0x171c2cd86830cca 0x2c92124c26704da 0x111436b43db83da 0x26fc1ae841a8873)) (q (w 0x2d419d4443811e 0x88e11181830776 0x9da1ddc0f31041 0x153c0fc4445819a) (w 0x91628d824483f3 0x312138c27103e5 0x204c38044118822 0x994080444985b2))) (q (q (w 0xe76072839c8897 0x113e03d87590741 0x20e4228c08d0e2d 0xecc3ac83b107f6) (w 0x33404e89230742 0x33405d409d882a 0x1d405d43b180e6 0x9740678a5488ab)) (q (w 0x155455085571182 0x99422a82810d7e 0x2b8420a80cd079a 0x1154359425d803a) (w 0xec41d0825d08b7 0x27600e80cd013a 0x116212ec01d08b5 0x1ac445f83b18222)))) (q (q (q (w 0x10bc15d44598d6e 0x16c12e845508b2 0x2b84004836d00ba 0x9761b0801d0772) (w 0x1cea22ac28107c5 0x33412e43b18762 0x27420a8923016e 0x1054491899884bb)) (q (w 0x16e404f814c88b3 0x2c427f80970c0a 0xa9c0f58838812f 0x2404146816b012e) (w 0x16204bc2bd04ca 0xa6c01c8b1b054e 0x14040fb80910332 0xec43734059904a))) (q (q (w 0x741dc80970dee 0x741cb8059057a 0xda403d83611246 0x33402d805306da) (w 0x95c12c8415016e 0x17404e845904ba 0x1c5a029c09d08b2 0xb741fc808d098a)) (q (w 0x41202cc923044a 0x16e2aa8557039e 0x1144223818f04ed 0x840cb832b00b6) (w 0xdb41cb892300b2 0x105405b80cd06d2 0x24029825d013a 0x14e05b84151246)))))) (q (q (q (q (q (w 0xecc02cc1370989 0x103421180ad149e 0x1c1c05d823d0c76 0x3340748023003e) (w 0x16e02980b70772 0x103445f82c9149d 0x9dc31d85a3031e 0x20e4383823d018a)) (q (w 0x26d41dc80cd0042 0x7141ef83fb064e 0x14e029805b016e 0x2a5202dc8f904ed) (w 0x14e05b80530832 0x1f740d781690275 0x2cec0a8405d87ae 0x1b9a04ec07d012f))) (q (q (w 0x3aa056c44905b2 0x33404340e980a6 0x16c2358312810f 0x21c1d083a30e2e) (w 0x106406680c50b46 0x33404b405b81d2 0x2043c0c50b46 0x221c01f8231014e)) (q (w 0x2ec13b830b0a1a 0x1f3c00484cf0016 0x25e11f8667047a 0x13641f9820700d9) (w 0x174004801906be 0x8f404b85ef0cb6 0x3340438759015e 0x106420a80b70772)))) (q (q (q (w 0xd9c195846106c2 0x14c02d836d079e 0x1b5a02dc0e901e6 0x252a036c6dd0762) (w 0x2882043c053016e 0x20e45c782f10c9a 0xe8c13b837b10e6 0x24066801f0742)) (q (w 0x7ac153808706de 0x8941fc8329016e 0x3a402d84150832 0x3f402e409780a6) (w 0x14c05b80cd04ee 0x14c05b894b012e 0x33403e88be80bb 0x5dc1c4409780b6))) (q (q (w 0x2ec2f7803f10ce 0x2400580af04ee 0x2dc0668097053a 0x25e02e808700a6) (w 0x1b4229899f0575 0xdf2036c6dd0dbe 0x1d6c12a8253054a 0x3f401f806d02ee)) (q (w 0x2ec32385db0bde 0xee406280af04ee 0xe1c04881e70016 0x271c141836106de) (w 0x14c0668019003e 0x25c3ac808700b6 0x24074805d032e 0x16200cc087016e))))) (q (q (q (q (w 0xe8200fc3cf0252 0xecc04e4059812a 0x3342d3801f00b2 0x106420a8053016e) (w 0x14c4a5801901d2 0xd443784019816e 0x1661898716803f 0x1fd202dc4110c4e)) (q (w 0xbec1ee82930312 0x1760b78349009a 0xaa036c43b146d 0x104c50140878772) (w 0x25e23882cc812b 0x9da04ec6db0821 0x1cbc0f940a781a6 0xd740e540e9829a))) (q (q (w 0x2a6054840c81d7 0x416237846d1171 0x4de0de81ed0a49 0x2b740f28045029d) (w 0x8bc4d289ab1606 0x168c1ec82530146 0x4ac421859f0f36 0x20ec11e8243018a)) (q (w 0xc1418387210dc2 0x2c243bd87208313 0xd140c9419782ae 0xf8a0c9c4db09a2) (w 0x133c20b41998896 0x5320e2c2211386 0x220e5c2510f42 0xf8a0f5c11f0242)))) (q (q (q (w 0x24b20fbc6fb00e2 0x3041b585a303b2 0x1c436786ef018a 0x614020892c844b) (w 0x3042d18201036a 0x9dc199836b03ee 0x1c436786ef018a 0x26400e838d0083)) (q (w 0x30608b811f01fa 0x30437080fd014d 0x2e605c81828183 0xb6c0f9818512c1) (w 0x1fa08bc60d0b4a 0x2044390871704ea 0x1fe23584230882 0x1464201832b0552))) (q (q (w 0x206419d80b5026a 0x47e0e380c108ca 0x30401e886b041d 0x1c5c370811f0e0e) (w 0x1ea41fe81348307 0x1d2406885bb03f6 0x1b3c39182d101c2 0x11ac0c1848b006a)) (q (w 0x1bbc0e380c108ca 0x346370811f0e0e 0xfba08fc3a90e45 0x7c437d8135058e) (w 0x1bbc39181c7003a 0x1c5c52782028307 0x11ac0c1802b0912 0x7c406083b508ca)))))))) (q (q (q (q (q (q (w 0x20a068c1c701a2 0x71c06880050272 0x67c0b340d1800e 0x3445b683528307) (w 0x2f4234836103ef 0x283402042018182 0x20ec330802c8083 0x7bc27c851f0b52)) (q (w 0xe0c15f85fb03aa 0x1a540b581af02fe 0x90c32e8723046e 0xb417281c4805b) (w 0x1fd406080d1000e 0x1fcc23588190282 0x85c23483610436 0x34405e80c10402))) (q (q (w 0x3dc0df833c805b 0x76c08984f104ce 0x95403c807703ba 0x19ac07088c912be) (w 0x113411e859f0486 0x1f642d186fb053a 0x44e40a870681ef 0x7ec04c802d01ee)) (q (w 0x1fcc002800713ae 0xd8410d86e11032 0x30405e820108d2 0x1c10d87dc805b) (w 0x304234836103ee 0x2dc002838e817b 0x2c7205bc0d10d1e 0x19ec05b86e1040e)))) (q (q (q (w 0x1a3c37783b9047e 0x2f605e80b781a2 0x1bbc506817b023d 0x2f43708207081e) (w 0x1bbc06080b701a2 0x3de2fd8720817b 0x1c180802d0fb9 0x30405e80d10fe6)) (q (w 0x2040d082bb016e 0x2f42348361099e 0xb606880c1016e 0x1bec11082bf07e9) (w 0x1408a813911a2 0x3d437740b7800e 0x2de016870f016e 0xeac40f82850e0d))) (q (q (w 0x1b84010809f0996 0x3a205ec02d016e 0x1c1c163828101aa 0x2c3c54987230e42) (w 0x7437d80bd093e 0x1b84010809f0dde 0x2de1c5802d016e 0x7240b582410269)) (q (w 0x98c383818d104a 0x7406680d504be 0xb1c17b40bd83e2 0x1c8c24f839881a3) (w 0x5ac377809f01a2 0xb4143828d0186 0x55c35d81590df6 0x34c1b840d1816e))))) (q (q (q (q (w 0x56437d80d10dc2 0x99405b81570d76 0xa5405e837081a3 0x56437d826501a2) (w 0x2f605b81570d76 0xb404f844504bd 0x2f601081f1017a 0x56437d826f06e1)) (q (w 0x34c068c1570d76 0x2de05b80bd0dc2 0xafc16383c10ddd 0x2f600e86fb000a) (w 0x1bbc04f82c70331 0x3a600e86fb005a 0x18431f81970d75 0x1bec38783c5018a))) (q (q (w 0x3d605b802d003a 0x3d438389cd107d 0x1c00280e90436 0x1408a83ca81d3) (w 0x18437d40f5800e 0x10b208ac6bb003a 0x18ec1ba840d084a 0x3542de874b0762)) (q (w 0x1bbc38783c50076 0x1c1c0138114823f 0x4b425b802d023e 0x3a439180f5016e) (w 0x2a4c1d584ca81d3 0x1c8208fc38b103e 0x127c3918245161e 0x1c1c1e280e90dc2)))) (q (q (q (w 0xb438780b7023e 0x3f4063806e8283 0x132c43783ab0252 0x108c4bd86410b86) (w 0x47c38381410992 0x2dc016870f000e 0x1be07486e101a6 0x1b8406984230865)) (q (w 0xb438780b701d2 0x1c1a05bc06f15fa 0x9e03780b7004e 0x1bbc04f82070395) (w 0x34c068802680df 0x9da013c0e90dc2 0x34c01680271682 0x26400e8040816f))) (q (q (w 0x9c05b86e10356 0xf1406a83c68083 0x1c8c23a80410e0e 0xb45a086cf0e1e) (w 0x2d041424041804e 0x1c82063c027005a 0x108c21f843d0b0a 0x1c1c020801d0df6)) (q (w 0x10605b86e1018e 0x2d04387846b0785 0x10741dc802d004e 0x31c3838007139a) (w 0x4bc063c0b70dc2 0x31c26440d18082 0x74013804102ba 0x10606880b70dc2)))))) (q (q (q (q (w 0x7405bc0a70dc1 0x31c0618224818f 0x1040168b4101a3 0xb45a080b7004e) (w 0x2f459e4027804e 0x2de00e86fb0e46 0xfac2d285230555 0x83411d821f0cb2)) (q (w 0xac39180b708e2 0x26429f80c30dde 0x7c4123802d0e1e 0x108c0e480270e2e) (w 0x2dc04b40bd851e 0x1c8429d82c50e46 0x1c3c0e480e3017a 0x7437d81f1005a))) (q (q (w 0x41204bc0270e2e 0xc7c445818b068e 0x16f43a287210502 0x16e4327820d02ce) (w 0xadc058870710de 0x83439180f50dde 0x21bc2dc86050c9e 0x34404b8707033e)) (q (w 0x1c3c00e81f10df6 0x25e0138717005a 0xaac50581fb010d 0x23ac15f84230dde) (w 0x1c8c0b783410266 0x1c3c235875f08e2 0x16f431d85bb0f0e 0x18bc2dc864f0306)))) (q (q (w 0x9c01687070e2e 0x412043c0970dc2 0x5d40b3820d0462 0x16e41a187450c9e) (w 0x224c10e87630b7a 0x293c13a80e10c5e 0x1c3c38380870e42 0x1b840138717005a)) (w 0x87812e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,238048629882894),(11,102265051545622),(12,1728663),(13,117660295028871),(14,1581239),(15,856729468851422489244722987090),(16,12550856818),(17,16711606407),(18,118211594346631),(19,1843347),(20,1139534413333717165),(21,1139547609016713330),(22,1794195),(23,16376021106),(24,139102583791803),(25,67707889642668919230169110),(26,1139534415481421978),(27,9334597487985141751864),(29,157244794028119),(30,12214525975),(32,15100698739),(36,139100906021032),(37,102814874558598),(38,1139547609419292786),(39,14362877975),(40,7121285473553672781938),(41,14161469591),(44,15033139280),(45,67707299022586742903029782),(46,76473745542054338720841825),(48,532497),(49,3408064),(51,166038738354190),(53,9335065914578023194769),(54,9187446938089653977234),(55,8043618148893732560918),(56,105565599793213),(62,287),(63,66801232185011876815339575),(64,6577274922),(65,14094319730),(66,9150449853955188408377),(67,117657610108954),(68,1139516821147631788),(69,196819158507561),(70,136351723864161),(74,119311173214342),(75,100615179878426),(77,30239791300625),(78,963870381654556742),(79,14631256091),(83,450586),(84,56826383301802037027020098710056026118),(86,1135012671697158205),(87,432),(88,139104932479090),(92,986406526297202802),(93,180238),(95,9150593984536695742522),(96,14698111123),(98,428),(99,1581082),(100,4612231017210795745367),(103,1121499123901980838),(107,83016886444082),(117,4401797928711388312316342732701834),(118,12618090910408166268998),(119,6107389966),(120,864754907847589938),(121,120410953375858),(123,1116961434782892092),(124,623997043512744963981675020438),(125,33539064528951),(127,4575310504165265195046),(128,828762940777127962),(130,307044495029292585181373857844),(131,100617462112370),(134,213858971246598),(137,995410980061233238),(138,1499280),(139,1072090530805345312993221902378),(145,1135030261869142033),(147,96723216019022086316499003),(149,1116998272918495292),(152,76170591763467142023053466),(154,134154512908402),(155,4575283464425156542513),(156,842271545871089778),(157,819754100241612915),(158,842273747645841542),(159,981901281160478835),(161,1013429777355841651),(163,1747449987975569480),(165,1585333595798208599),(166,19193348118),(167,19193348110),(168,19193315342),(169,1139531114798833811),(175,1581110),(177,222104838832168),(179,193520556802136),(183,139104933027954),(184,234211372496470026),(186,1693419988130136120),(190,1139531116678127770),(196,16644489281),(197,1693419987324829752),(199,119859250954267),(201,13873563898624420364361),(204,824194469963718682),(205,136905573990569),(206,139103322153074),(210,139104932864209),(213,118210050842771),(216,120410819158130),(219,15975704609032015052814),(220,1414190210337841178),(225,1441220604597854264),(227,120410684416114),(228,118211661160562),(229,252231819058167830),(230,66526963753040),(231,134704335839346),(232,1837534625711849512),(233,8744666513181148037259),(239,1360118426768850985),(240,1711436585663037500),(245,120409073868934),(248,100617327632498),(249,175926223011896),(250,986406529451376754),(252,1103501218133999731),(257,6510313560),(258,17833685210871661313736710),(262,1585335794821455960),(263,8080367511959618904086),(264,120410818691186),(266,1135043459768008818),(268,30790016974870),(270,436897547735482390),(273,986406528377864306),(274,105565599793178),(275,139102651064434),(276,100614307520609),(282,63227422007349),(283,413),(284,66528238829624),(286,420),(287,416),(289,424),(292,61484056214735868180368122158783062060),(301,166035919814694),(308,32438948806682),(312,1441218405574606903),(313,1396182408629657622),(315,213014),(317,851249056835182683),(318,1747464832456163372),(324,102816619348115),(325,1098998170208862322),(332,1499200),(337,11142108172536653242382),(343,986407080079990898),(345,1121516168412733555),(346,10552501486045706805312),(357,292766964349485070),(358,4612231007314788229180),(359,1711436585662636077),(365,175926223011888),(367,37478951172067865624117276),(371,359),(373,563003285842878523),(375,6863013036624933077107),(376,6510280784),(378,123707273224246),(380,9298280528218313785459),(383,76473560966526660678877340),(385,121510196109427),(388,7718092838),(389,63779392733266),(390,986407080079450226),(391,123709488111773),(392,9335038899576925937778),(394,436899746758737942),(395,138546586230899),(397,842274297670320242),(398,9335169497370795016307),(400,19194372110),(401,235859606978716),(408,68727262249052),(409,32989308665882),(412,175926223011895),(413,986406526230118514),(414,4362567728),(416,1139547609687883890),(422,981902378457514098),(423,931043344219167655751412285492),(428,3221569574),(429,436899747497435195),(433,1116994966531817529),(434,436899197539819542),(437,32989308600346),(447,199018182058061),(448,6510305367),(450,1666470417236123698),(452,6287829244992428595538186706436102),(454,120408805367922),(457,6107389974),(458,986405978688807027),(461,8080637785666051260531),(462,981902928548782195),(466,2957639),(467,120409946300555),(468,1139531116342124698),(471,105565331259446),(475,136905573728423),(477,986406525961560178),(478,35738154885146),(479,3691331598),(481,50583642456090),(483,414381199000289302),(484,9298280530967361290355),(486,4362534960),(488,1121515067424546930),(489,6107144206),(490,48384350666774),(491,6899902032168378056819),(493,886401339518775316716456345638),(496,4027015194),(497,4362567736),(498,3959832602),(499,981886985562406939),(502,950359589014364275),(511,7718404138),(512,9150593986729276547159),(514,14831853656),(516,13208733547967770591296),(517,1540279456911474758),(519,63225878470682),(520,47834259308566),(528,14362787866),(535,12684107824),(537,517963990832963606),(539,36574249231378683272028231),(540,981886985562406926),(541,136903762043084),(545,532377693172994132397232603276),(546,1237018),(551,954874184965693579),(552,136354475729030),(554,8120705084),(555,1558296054712582170),(576,37480131907821365445066780),(585,121510733349021),(588,4206100871776380796943),(592,139103053611165),(598,563013731606028348),(602,94907539848284712645083162),(605,921139219441970303187357696050),(619,139104932741234),(658,4575283464424284061736),(663,1139534415280079048),(664,4206132398073284059151),(709,213856219643910),(711,216055242899462),(713,213308745809960),(714,34456636623030742931537938),(715,222652312666118),(716,224851335921670),(717,224853617901608),(719,3449143),(721,3514655),(722,3547451),(724,216057524879400),(732,3383583),(737,3547423),(743,120960977158283),(749,3547439),(750,34456378341592113233592338),(753,3350835),(759,3547447),(765,563016481593065532),(774,3547457),(781,224306882355276),(791,157236001693722),(793,9334894775043940892811),(794,68725987041368),(799,3514711),(803,3514715),(813,3449191),(814,3481959),(819,3416427),(826,9335038907827155951770),(827,103366643826860),(829,3416435),(830,120410617364619),(839,14161502355),(844,34456525915544701768908806),(852,1288079527045947421),(865,12214345785),(877,14362787863),(916,1139544861982433421),(924,16644833369),(926,86447346669393527331102742),(930,3449209),(939,1013430325634900122),(940,14228791441),(941,166029947174954),(943,119857237205085),(944,34759827421229969580310534),(949,68723839295536),(951,11437526296992653131814),(956,139104596893867),(957,188024609235026),(960,7084400972809869197339),(963,3416379),(966,3099395317540793450536),(967,123709890978001),(971,139102919434394),(973,3481903),(979,139103053766856),(985,1139516821147631770),(989,3416411),(992,1008926173768187931),(996,1135030266030686301),(999,3449203),(1006,102816283836554),(1008,1918659564040838266886),(1009,234210822807764998),(1011,136351925076011),(1012,196819158614071),(1017,990912328639144083),(1022,34457559077345613054541842),(1023,1121502421430042769),(1026,9664208945),(1029,123709488177302),(1032,1013431426891849943),(1036,120410617782426),(1046,123709890977992),(1052,136905573990600),(1053,1490983),(1055,100617260548230),(1066,869297544030929050),(1076,8154384215269987958920),(1077,14362091609),(1098,963856088674541596),(1101,157236270129181),(1110,1121530462735098056),(1113,995409880146993294),(1115,68725584175163),(1123,986403780672577675),(1124,1396163716999209010),(1125,190221619183627),(1128,869297544366366874),(1131,123708816728209),(1143,869297543829495962),(1145,1666430276203339874),(1149,118761684885527),(1150,13283268113554750586920),(1153,11289920815357093109783),(1155,1639378441399263276),(1158,1139513522008572042),(1159,1139516821147566234),(1162,1950157048700657686),(1169,118761685704839),(1174,157234122432526),(1184,869297544769175725),(1185,986403230916870298),(1193,139104932790485),(1198,1612355193629237289),(1203,121510599155912),(1207,11879669898),(1220,1121502422705283248),(1221,1950089428668301334),(1233,1441220608355999797),(1234,213309618290737),(1237,222105711312945),(1238,102816485294234),(1243,15827824379233628250182),(1245,123709823656081),(1246,28723388481),(1251,968388282651123847),(1252,1139531116342476954),(1266,139101174407347),(1269,128107534688406),(1278,139104932561077),(1284,123157516910631),(1286,12483526683),(1293,139104596877450),(1302,139104597016748),(1308,1139516821147680944),(1314,1540297600732454999),(1315,199018853187643),(1322,134704335896755),(1328,9298167934925336166493),(1330,106114953126033),(1340,196820299743270),(1382,102266795638827),(1384,117660226895895),(1390,27179237391),(1406,123709554950289),(1409,213858702778378),(1410,13283268087714750464038),(1411,93702893101279751723859995),(1422,203417369329714),(1426,108203288515468355166339110),(1428,136904298438801),(1431,869297544769151130),(1437,1179663),(1440,14631010331),(1449,50032141623313),(1462,1523755),(1464,869297544030847121),(1478,1121502421430018193),(1479,1135026965348057115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x834118834b0209 0x193c0ba818b02ce 0x72c2de85b90e8a 0x34c05bc14d043a) (w 0x1c3c01387170e42 0x9d404b86e1005a 0x1ce404b87210dc2 0xdcc22b40bd804e)) (q (w 0xc542dd87fd0f76 0x10d4238814d078e 0x2d401587230862 0x264211841d019a) (w 0x101c01387170e1e 0x2f401680870392 0xbf41de86fa810f 0x11ac3918341057e))) (q (q (w 0x1b3c3278167041a 0x34c0a683650b72 0x25c37080bd010e 0x9c38b802d0e1e) (w 0x64418d86c2804f 0x18340f982650aa6 0x1d7c37d81670cb2 0xafc179804905d2)) (q (w 0x10141a0404982de 0x18d422687230092 0x1c8c13d83188093 0x66c02682910a32) (w 0x93c4818252809b 0x862043c78d02e6 0x178c043822f01a6 0x12b419884f70c36)))) (q (q (q (w 0x10d4218801d0dc2 0x21e23880af0bde 0x15440fd80d713d5 0x21c28c802f1072) (w 0x1b8414e805d0e46 0x21ac13281b3003a 0x5aa017c9410092 0xbe1e8802f009a)) (q (w 0xbe01784230091 0x74370883b0135 0xf4453286bb03ce 0xbe01780490846) (w 0x1b8441d898b015d 0x9c4688b408093 0x2409c80b3005a 0x7400380e6804f))) (q (q (w 0x7ac19d4027804e 0x7ec41d8254809b 0x34c44d86cf11a2 0x3142d1870f0dc2) (w 0x9c02680af0bde 0x226c367405d803a 0x3142d1805d0096 0x9c026870f0dc2)) (q (w 0x11141dd8027803a 0x9c0028003024a 0x9d405b404b81fa 0x12dc01787210e72) (w 0x34c026c01d0dc2 0x474387830f0e2e 0x3f400e86e10096 0x23440fd82188097))))) (q (q (q (q (w 0x9d4069804d1682 0x1b84387802f0e42 0xbe0258717003a 0x226c367815900a1) (w 0x1c3c01780c50b46 0xbe025801d0dc2 0x146432c89150269 0x1c8413a807f02ce)) (q (w 0x259c408806d0e2e 0x206421180cd08d6 0xc34234833b08ca 0x14025802f01e6) (w 0x9e00e86e1004e 0x1b8413780d30091 0x9e01386fb0042 0x7e2017c26f0091))) (q (q (w 0x74112404b8482 0x46c010804d81fa 0x17603e892c80a3 0x1ab2036c6e70d8e) (w 0x184358407d80c2 0x176036807d00ba 0x6b2036c2a305b5 0xd5402f80910382)) (q (w 0x1ec3ac844f00ca 0xedc130407d86da 0xf3438b8265011a 0xc402883f14aa) (w 0x6c403e829900a6 0x1f6010836d08d2 0x8400e807300b9 0x74c394805e80bb)))) (q (q (q (w 0x295408382ff0ef2 0x8400e8003107e 0x14e1b6846900a6 0x12ac029807b00b9) (w 0x11a40d8832500fa 0xb2a029c36d08ce 0x1cc03d880516da 0x17419f83a080bb)) (q (w 0xc444a183a7015a 0x7d4010800300a6 0x14e00e836d0532 0x840fa83230189) (w 0xdb423380530916 0x64177405180a2 0xdb4003800308d2 0x136026805380a2))) (q (q (w 0x19a029c11b00a5 0x14c026405d80e6 0x1bec03086ba809b 0x1be403086b880a7) (w 0xf242284067811a 0x4542278337012a 0x202c416407d8006 0x1fc1e7807c80ff)) (q (w 0xdb423388c70032 0x14402683950242 0x107c21d806680fb 0x6433a8489089e) (w 0x231c3cb817d08ce 0xdb400183950242 0x14603e8051003a 0xcdc45983570835)))))) (q (q (q (q (q (w 0x132033c3030f4e 0xcb404e404d80a2 0x1aec09186ee80a3 0xe8419b8675074e) (w 0xe6c1fc80590746 0x119c2358469000e 0xc5c390405986da 0x250c20983a080fb)) (q (w 0xfe403e80f905f2 0x1c1cd801908ce 0x7ec3d9836d08d2 0x164267830b0a1a) (w 0xee4029823d0f9e 0x16a029c36d08d2 0x3cc38386e101c2 0x119c23583b900a6))) (q (q (w 0x14e1b68469009a 0x1fc1d080510e0d 0xee400c80530f1e 0x1341b6846908ce) (w 0x1b6c208870680a3 0xe443440538772 0x17c0d681650382 0x124c3d381310722)) (q (w 0x1441b680030b9e 0xdb4416846680b3 0x17e07b872280b7 0xae403ec1fb0709) (w 0x1f3c235805f057e 0xe8404a83c9047a 0x16423389430f4e 0xdb4001867d00b6)))) (q (q (q (w 0x113c19b839a80b3 0xdb40038059064e 0x134029405980a2 0x6c422781f5065a) (w 0xdb4028805908d2 0x13c07083ae80a3 0x1cc02687070176 0x1fa027c05100f6)) (q (w 0x173c02784690032 0x80c504405386da 0x107c1eb842300ba 0x176c02b8007073e) (w 0x134233846b015e 0xdb40fa805300a2 0x13c1b684690032 0x3f41118420809f))) (q (q (w 0x146026804f0242 0x13d415f80670ae9 0x1b5c52382ad0dca 0x3f42678acd096a) (w 0x2bc2d280550236 0x13c090823f0cce 0xf438380d3009a 0x13c07e805104ee)) (q (w 0x3cc232403d809a 0x13e1738a78809b 0xf3416b827f0b25 0x8dc30289a3067a) (w 0x14e506822480a3 0x15613780d300dd 0x1b9a02bc0ff07fd 0x51a02cc6f70222))))) (q (q (q (q (w 0x163c30f405b8b16 0x24c0ca803880bb 0x17e2218039811e 0x19e13b88fb0785) (w 0x3e00780110611 0x11602280470101 0x80a023c18503bd 0x10dc4db4037806e)) (q (w 0xde4054406f937a 0x18fc1a18011007e 0xf5413b80bb0406 0x10cc019870d018a) (w 0x1fe465858a8067 0x1fa043c02d0011 0xd6c0a380db01be 0x2fc200873d078a))) (q (q (w 0x1fe38384270852 0xf8a047c1e9022d 0x9fc1e64091815a 0x1c1c05f806e8127) (w 0x15602a86e080df 0x53c036810d1349 0x1dac163808e80db 0x2bc377872316da)) (q (w 0x1dc1a1805a812b 0x31431f80ef01da 0x1bc202dc2f10406 0x1be37586ed00de) (w 0x36c037805b0e1d 0xe74383807f0066 0x191c2d1808d0016 0x2e38b8055018a)))) (q (q (q (w 0x6e409b80930a49 0x119c1dc80fd046a 0x13bc1b0837708c6 0x2db426784950102) (w 0x2bc2d2855b00a6 0x1bbc39080630cce 0x133c0c9400b8016 0x11e423b81bd0f1a)) (q (w 0x146c4d182cd03c2 0x1dac0e181850e42 0x1a5432d8723058e 0x8dc11e86050d16) (w 0x1e3202ac00b0dde 0xb3c0c2837f07d2 0xf8c2fd89a30326 0x1a2c34a865b0cce))) (q (q (w 0xb1c3b5830b0c0a 0x146c11b823d00c6 0x133c376871b0e3a 0x202005c00b00aa) (w 0x12ec14f84ef120e 0xb0c2cd86730d0e 0x15611e87cf0582 0x1540c38181009d)) (q (w 0x15626783e3079a 0x20400680430b2d 0xa8414f8277029e 0x58c34384bb0416) (w 0x168c16082c30b36 0x3611e87cf018a 0x1c4402815700d5 0x115414083cd057e))))))) (q (q (q (q (q (q (w 0x2e39187210016 0x1c8437782c708a9 0x8a2005c6fb0016 0x5cc3b7405b9246) (w 0xd41d486cc80d7 0x1be3bd8706806b 0x11ac1018423055d 0x1c6079804d1392)) (q (w 0xfc411c827900d9 0xee420583430902 0xde40a480df08ca 0x7340a5820f08d6) (w 0x113403887070852 0x8dc32786050206 0x176c062863f0b46 0x3f43778721015e))) (q (q (w 0x1ba038c00b013e 0xd41dc800b01e6 0x31431f80fd0206 0x27c377872100e2) (w 0x39411440358e46 0x73c2b9406f8676 0x11ac080825f057e 0x108c01b820304ca)) (q (w 0x9dc066805b004a 0x7ec1f240378452 0x8a40028037069a 0xd400586ef0e42) (w 0x14c46b8b3a800b 0x89c38b880b0656 0xec3834037819a 0x168c0a78005006e)))) (q (q (q (w 0xd400580c504ee 0x22002c7230312 0xee05c8037804a 0xe3401e80f3006d) (w 0x16e06a8706806f 0xf4079803b0675 0x9dc066805b0077 0x16e00280350016)) (q (w 0x2c00282230db5 0x1601a805b04ee 0xb1c08884550e25 0x1437782c70332) (w 0x9cc2ca8250806b 0x1a64035859280b7 0x42c02d80dd1606 0x108c033405b821e))) (q (q (w 0x29a035c4710c6a 0x268c13882d700b6 0x1bc437586d7010a 0x8dc302823d0b3e) (w 0x49c0058035000a 0xd400282370c0a 0xd8c2458090806b 0x1bc4026806f0dda)) (q (w 0x8541dc877a80b7 0x3f402d87070422 0x2c01a80050ab6 0x16e062863f0de2) (w 0x2b742c589ab00a1 0x8dc30289a300ee 0x33401d8ad080a3 0xd4005805b04ee))))) (q (q (q (q (w 0x1b4c24782148077 0x3f4079804d08aa 0x91c3f3808e809b 0x16e16380af0ed6) (w 0x2ec208801100a1 0x52406f806c8023 0x84410a83b90022 0x1814383810901fa)) (q (w 0x176c06285a3046e 0xf8c02d8279015e 0xb1c2ad8103009a 0x1401d80350016) (w 0x8b40da85dc8023 0xccc1b5818501b6 0x1c1c3b583e304ee 0xec1638011006e))) (q (q (w 0xd4002800b048e 0x1bbc163812a8017 0x1637d80050016 0x2c1a005c0fd0ead) (w 0x1b84103840f02ee 0x176c11e859f034e 0x83a008c01d015e 0x3f407087170856)) (q (w 0x57c06285a30c5e 0x7400882230e0e 0xf9429883e0806b 0xf9c36e84390726) (w 0xde01a8011003a 0x1c5c391806b0e1d 0x168c04f862f0e0e 0x61c102403b818a)))) (q (q (q (w 0xb84096801f069e 0x180434283b90376 0x2b74058808306b2 0x7f4126824b00ee) (w 0x53c06c80dd03f6 0x27c13b83e507c2 0x168c323803b0ab6 0xdc11b80c50d16)) (q (w 0xd400881a7060a 0x8bc24c814e8023 0xf8413b85a30146 0xcd200fc0c507ca) (w 0x38406e80d900ba 0x8240ff87e2806b 0x167c05d825500f2 0x443774037847a))) (q (q (w 0x5dc03c83888023 0x17bc0a68151007e 0x27c13b403b8b86 0x34c0058276807f) (w 0x2e00e801105ea 0x26ec24380eb1059 0x1cc0ad83b315fa 0xf400880bb002e)) (q (w 0x34c370400b8016 0xfa005c01d0016 0x4400e82f501a6 0x63c06340118016) (w 0x14005c0110016 0x10ec4a9832a800b 0x22dc38740118566 0x9bc07d8338802f)))))) (q (q (q (q (q (w 0x1bea01fc2370c0a 0x1bbc01f804d8016 0x7b40ff82de807f 0xf8c1e6824f0376) (w 0x1d6a028c0af0bde 0xf6a02dc1a303d2 0x18140f983cd05aa 0x17611e865b046e)) (q (w 0x1c1a036c26d1649 0x1bdc02c806b05d6 0x1be400586e70e02 0x694297406b8016) (w 0x1b82037c43f0566 0x1a1425d4071807e 0x1e403b8add0002 0x1401180868003))) (q (q (w 0xab203fc03d00e2 0x27c02a8047001a 0x199c2ed8b6d099e 0x2c03180af0f0e) (w 0x13437780050a7e 0x11e2ad800d80fe 0x1ac00680170ddd 0x21a006c04700fe)) (q (w 0x11e0028023007a 0x2c3738059003d 0x27c1344055807e 0x1bbc05881fb16da) (w 0x7a02cc005008e 0x1bbc00b8059171e 0x1c401f804700aa 0x71c015400d801a)))) (q (q (q (w 0x8c01e800903e2 0x1aec5948052802f 0x2401e870f16a6 0x2c37d86ef0082) (w 0x3400280710046 0x6440588ac8017 0x5bc0ce84d70516 0x2540264017802e)) (q (w 0x340058017007e 0xa74002c00500e2 0x3610980048017 0x1200bc2e30009) (w 0x464002401985da 0xae1798004803f 0x1201fc2bd0009 0x1a3c00240418562))) (q (q (w 0x1363f98004808f 0x12029c90f0009 0x28e40024055921a 0x1ae42a800480b3) (w 0x12038cb2f0009 0x6ac002407f96e2 0x21631980048107 0x12043c2890009)) (q (w 0x23bc002408f8fba 0x24e46880048123 0x1204ac6770009 0x33c00240218042) (w 0x2661eb8004812f 0x1204dc1530009 0x1ecc00240298052 0x6e00d8004813b))))) (q (q (q (q (w 0x12018c0310009 0x224002409f935a 0x2a609e80048113 0xea002c0270009) (w 0x2c02840278016 0x600580008077 0x2e05180a51639 0x162028c4a10289)) (q (w 0x10744b78a1b0096 0x4ec1f680b5000e 0x1c3a018c09d0062 0x23c367803d1136) (w 0x3142d186e10126 0xc640b282968097 0x4ec003896f035e 0x1f02003c04b0082))) (q (q (w 0x56c01982770856 0x1c1c5c687ff0db6 0x80c3e080a68067 0x19a020c4230dc2) (w 0x1aa444a404b9682 0x80c211804b0e0e 0x56c0aa87170f92 0x1c3c06285a30dc2)) (q (w 0x1b840bb825a8097 0x44a02cc2430f36 0x994464804d1032 0x7ec09d83ed016a) (w 0xf40d7808f00e2 0x1fc3ff816a809b 0x1c02680590096 0x167c01881a10dc2)))) (q (q (q (w 0x1f401f4007847a 0x8f43e7800700a6 0xcc020841c8063 0x1ffc0ad8a61005a) (w 0xf4c3674033808e 0xcc016870f1676 0x26401f816b016a 0xc4029809100d6)) (q (w 0x62437d4007800e 0x1f8a018c007005b 0x7b400580dd05a6 0xec1e6804907c6) (w 0x197402b805b0492 0x90c184867b0f36 0x20ec37d84cf00c6 0x14fc003855b0dc2))) (q (q (w 0x99c12740338062 0x1b402e403b83fe 0xec020c4cf00b6 0x8f43cd865d0b3e) (w 0x1c8c41d86fb0486 0x14fc00380330dc2 0x147407840078062 0x2c06e87e303fe)) (q (w 0x13741848057006e 0x1bfc36c840902ee 0x8f43e782430cba 0xddc2c5827c8063) (w 0x7941ff808102f2 0x93a019c2430f36 0x58a01bc1ff04d6 0x68c267859712ba)))))))) (q (q (q (q (q (w 0xefc00580dd0352 0x1f3c121865d0176 0x8f42cf8177006e 0x13e402187e08017) (w 0xefc1ff8081001e 0x16640e8400f8fc6 0x78c00a8347030e 0x22201bc309009e)) (q (w 0x3a01dc16913ca 0x2c4ae820900f2 0x1c8439184cf070a 0x1f3c121865d0456) (w 0x27a005c03b047a 0x26240f3875b0342 0x90c3cd800b002e 0x3e1a380348017))) (q (q (w 0x644fe81890061 0x10437d40178ab6 0x5c016853f0e46 0x19743cd822b02ee) (w 0x1c370800b0486 0x1fa400784d2800f 0x5dc121865d099e 0x168c0a7807704ee)) (q (w 0x1e00380fd018a 0x1b82005c0570611 0xc840db4007800e 0x644fe400f8b86) (w 0xcc0eb8036802f 0x176c05084cf008a 0xe9419a4019815e 0xc2453c8b05068e)))) (q (q (q (w 0xb6267807903b6 0x5c4131851f11e5 0x284022803702da 0xb405d814f019a) (w 0x168c26781e903da 0x196c05785db018a 0x23f2016c23d0f9e 0x22c2d480970cc2)) (q (w 0xf3416b82d504ca 0x8f432d853f067a 0x142428e87e28063 0xfc18481fb002a) (w 0x7b401981a103ae 0x3f4050804503d2 0x2bc05d814f0026 0x8f43e780c50b46))) (q (q (w 0x76c0054013899e 0x157c1f1400b83b2 0x75c04b83ff04ca 0x16a43308b0502da) (w 0x8f432d853f0a3e 0x5601881ed03d2 0x59428c87811459 0xf404280f10dee)) (q (w 0x21c41f800903f6 0x2ec0a780cd01fa 0x3142d18023003a 0x26c00440338ab6) (w 0x7c0284035807a 0x1a402f81610056 0xeb400480cb027e 0x4404182b30652))))) (q (q (q (q (w 0x460038023003a 0x1be400883810de9 0x1d43598073002e 0x8c01a86f70066) (w 0xad2008c007003a 0x1bdc008806f1652 0xcc03a86b3006a 0x3142d18023003a)) (q (w 0x7a400c4011800e 0x14fc05d814f001e 0x3e06285a3015e 0x428480ab0615) (w 0x25c1db82330a32 0x2c19e83cd04ca 0x156c008800f099e 0x8f43e7853f048e))) (q (q (w 0x3040474001800e 0x4601e80090152 0x23ca00bc299000d 0x334267883f002a) (w 0x8f43e780bb001e 0xcbc27b8760801f 0xb4185830907fe 0xc400a81db03b2)) (q (w 0x1dc03c8723099e 0x5c011853f001e 0x1bda000c0070002 0x7437f86f5148a) (w 0xc72007c0c50c7e 0x360148095001a 0xecc0ab80650071 0x34005842e802b)))) (q (q (q (w 0x20fc0fd83850ab6 0x2d041e98277019a 0x2403d80150d9e 0x1c5c0a1870f0d76) (w 0x1f3c041829900c2 0x26008808d047a 0x40048011001d 0x2c009400f800e)) (q (w 0x3415f82db0e42 0x2e057860d0ab6 0x1c3c26780c90e45 0x1c5c00587210e0e) (w 0x2340088009001e 0x152004c0070002 0x271c18b81fb08c2 0x133c3ac830b0a1a))) (q (q (w 0xa6403087210d76 0x248c1ce83b907ee 0x24001801b004a 0x4003823d0f9e) (w 0x34c01380ae8003 0xe00080210db2 0x1436d802f0dc1 0xe00080210006)) (q (w 0x2bc00080d3004d 0x1801d0dc2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h76 h79 h95 h97 h103 h111 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u23 := (R (R (R Z4030 u56 56) u87 87) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u51 := (R (R (R Z4154 u56 56) u115 115) u120 120)
  have u53 := (R (R (R Z4158 u56 56) u117 117) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2542233 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1242,(R u98 Z2158 98),Z3603⟩,⟨Z366,(R u12 Z1413 12),Z2354,Z3841⟩,⟨(R u15 Z620 15),Z1551,(R (R (R Z2802 u114 114) u117 117) u120 120),Z4078⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R u63 Z3268 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R (R Z2222 u111 111) u123 123),Z3661⟩,⟨(R u1 Z417 1),Z1453,Z2374,Z3883⟩,⟨Z664,(R u34 Z1720 34),Z2978,(R (R Z4163 u56 56) u120 120)⟩,⟨Z1023,(R (R u103 Z2006 103) u111 111),Z3335,Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),Z2257,Z3724⟩,⟨(R u12 Z460 12),Z1501,Z2476,Z3917⟩,⟨Z719,Z1799,Z3087,Z719⟩,⟨(R u82 Z1103 82),Z2070,Z3465,(R u82 Z1103 82)⟩⟩,⟨⟨Z249,(R (R Z1392 u95 95) u123 123),Z2320,Z3794⟩,⟨(R u15 Z531 15),Z1526,Z2693,(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R Z826 u76 76) u79 79),Z1852,(R Z3198 u61 61),(R (R Z826 u76 76) u79 79)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2114 u97 97),Z3560,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1251,Z2174,Z3617⟩,⟨Z387,Z1425,Z2358,Z3854⟩,⟨(R u15 Z630 15),(R (R Z1629 u16 16) u31 31),(R (R Z2934 u59 59) u61 61),Z4122⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R Z3290 u56 56),(R u18 Z985 18)⟩⟩,⟨⟨Z141,(R Z1286 u81 81),Z2229,Z3689⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),Z2380,Z3890⟩,⟨(R Z668 u79 79),(R u98 Z1739 98),Z2992,Z4167⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z2034 u39 39) u56 56),Z3363,(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨(R u1 Z213 1),Z1343,(R Z2273 u76 76),Z3741⟩,⟨(R (R Z507 u66 66) u76 76),Z1506,(R (R Z2484 u111 111) u128 128),Z3950⟩,⟨(R u15 Z735 15),(R u34 Z1810 34),(R Z3096 u59 59),(R u15 Z735 15)⟩,⟨(R u82 Z1113 82),Z2080,Z3491,(R u82 Z1113 82)⟩⟩,⟨⟨Z277,(R u12 Z1397 12),(R (R Z2328 u111 111) u125 125),Z3805⟩,⟨(R (R Z560 u76 76) u79 79),Z1530,(R u53 Z2707 53),Z4054⟩,⟨(R u82 Z910 82),(R u103 Z1882 103),(R Z3202 u61 61),(R u82 Z910 82)⟩,⟨(R u23 Z1184 23),(R u34 Z2122 34),Z3575,(R u23 Z1184 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1260 u17 17),(R Z2196 u59 59),Z3632⟩,⟨Z402,Z1438,Z2363,Z3866⟩,⟨(R u15 Z634 15),Z1644,(R (R (R Z2959 u113 113) u123 123) u125 125),Z4130⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3321,(R u82 Z1000 82)⟩⟩,⟨⟨Z173,(R u18 Z1297 18),(R u12 Z2236 12),Z3697⟩,⟨(R u65 Z440 65),Z1478,(R u63 Z2394 63),Z3902⟩,⟨(R Z693 u16 16),Z1755,Z2998,(R Z693 u16 16)⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R u103 Z2044 103),Z3437,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1364 u31 31) u59 59),Z2285,Z3759⟩,⟨(R u15 (R u12 Z517 12) 15),Z1510,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3958⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u82 Z1120 82),Z2093,Z3536,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1401,Z2332,Z3813⟩,⟨(R u12 Z573 12),Z1535,(R (R (R u53 Z2724 53) u55 55) u61 61),Z4063⟩,⟨(R u51 (R u23 Z924 23) 51),Z1905,(R (R Z3225 u125 125) u128 128),(R u51 (R u23 Z924 23) 51)⟩,⟨(R u23 Z1190 23),(R u34 Z2134 34),Z3589,(R u23 Z1190 23)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1268,Z2211,Z3639⟩,⟨Z406,(R Z1445 u76 76),Z2368,Z3875⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),Z2965,Z4138⟩,⟨(R u82 Z1010 82),(R u119 (R u103 Z1990 103) 119),Z3327,(R u82 Z1010 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1319 82),Z2250,Z3718⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R Z2458 u16 16),Z3909⟩,⟨Z701,(R u103 Z1779 103),(R Z3015 u114 114),Z701⟩,⟨(R u18 Z1083 18),Z2064,Z3460,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R Z2302 u61 61),Z3764⟩,⟨(R u15 Z524 15),Z1516,Z2647,Z4035⟩,⟨Z819,(R u98 Z1837 98),(R Z3123 u128 128),Z819⟩,⟨(R u23 Z1132 23),Z2103,Z3542,(R u23 Z1132 23)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1407,Z2343,Z3833⟩,⟨(R (R u12 Z590 12) u16 16),Z1540,(R u53 Z2762 53),Z4070⟩,⟨(R u51 (R u23 Z936 23) 51),(R u34 Z1916 34),(R u63 Z3235 63),(R u51 (R u23 Z936 23) 51)⟩,⟨(R (R Z1231 u87 87) u120 120),(R u98 Z2148 98),Z3595,(R (R Z1231 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1245,(R u98 Z2160 98),Z3613⟩,⟨Z372,(R u12 Z1414 12),Z2355,Z3847⟩,⟨(R u15 Z621 15),Z1552,Z2912,Z4114⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R u63 Z3270 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1282 u81 81),Z2223,Z3663⟩,⟨(R u1 Z420 1),Z1455,Z2375,Z3884⟩,⟨(R Z665 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2989 u50 50),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z2011,Z3337,(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1332 82),Z2261,Z3733⟩,⟨(R u12 Z471 12),Z1502,Z2479,Z3944⟩,⟨Z720,(R u34 Z1800 34),(R Z3092 u59 59),Z720⟩,⟨(R u82 Z1107 82),Z2074,Z3467,(R u82 Z1107 82)⟩⟩,⟨⟨Z261,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3799⟩,⟨Z554,Z1527,(R (R (R Z2695 u114 114) u115 115) u120 120),Z4048⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u53 Z1872 53),(R Z3199 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2115 u97 97),Z3561,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1254,(R Z2191 u59 59),Z3618⟩,⟨Z393,Z1427,Z2359,Z3858⟩,⟨(R u15 Z631 15),(R (R Z1630 u16 16) u31 31),(R (R Z2935 u59 59) u61 61),Z4123⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3317,(R u82 Z997 82)⟩⟩,⟨⟨(R u12 Z146 12),Z1288,(R u12 Z2230 12),Z3690⟩,⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),Z2381,Z3891⟩,⟨(R Z670 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2994,(R Z670 u79 79)⟩,⟨Z1057,(R u103 Z2039 103),Z3395,Z1057⟩⟩,⟨⟨Z218,Z1344,(R Z2275 u76 76),Z3745⟩,⟨(R (R Z509 u66 66) u76 76),Z1507,(R (R Z2485 u111 111) u128 128),Z3951⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1811 34),Z3111,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u82 Z1114 82),Z2083,Z3493,(R u82 Z1114 82)⟩⟩,⟨⟨Z287,Z1398,Z2329,Z3806⟩,⟨(R (R Z561 u76 76) u79 79),Z1532,(R u53 Z2719 53),Z4055⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,Z3220,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u23 Z1185 23),(R u34 Z2125 34),Z3577,(R u23 Z1185 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1262,Z2198,Z3633⟩,⟨Z403,(R Z1441 u76 76),Z2364,Z3868⟩,⟨Z643,Z1646,(R (R (R Z2960 u113 113) u123 123) u125 125),Z4131⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z3323,(R u82 Z1007 82)⟩⟩,⟨⟨Z174,(R u18 Z1299 18),(R u12 Z2239 12),Z3701⟩,⟨(R u65 Z443 65),Z1479,(R u63 (R u15 Z2398 15) 63),Z3903⟩,⟨(R Z694 u16 16),(R u51 Z1766 51),Z3003,(R Z694 u16 16)⟩,⟨Z1076,(R u103 Z2046 103),Z3445,Z1076⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3760⟩,⟨(R u15 (R u12 Z518 12) 15),Z1512,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3959⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R (R u15 Z750 15) u31 31)⟩,⟨(R u82 Z1121 82),Z2094,Z3538,(R u82 Z1121 82)⟩⟩,⟨⟨Z300,Z1403,Z2333,Z3817⟩,⟨(R (R u12 Z586 12) u16 16),Z1536,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4064⟩,⟨(R u51 Z926 51),(R u34 Z1906 34),(R (R Z3226 u125 125) u128 128),(R u51 Z926 51)⟩,⟨Z1222,(R u34 Z2137 34),Z3591,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1273,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨(R u1 Z408 1),(R Z1446 u76 76),Z2369,Z3880⟩,⟨Z653,(R (R Z1655 u95 95) u128 128),Z2966,Z4139⟩,⟨(R u82 Z1011 82),(R u119 (R u103 Z1994 103) 119),Z3328,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2252,Z3719⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R Z2459 u16 16),(R (R Z3914 u56 56) u120 120)⟩,⟨Z707,Z1781,(R Z3016 u114 114),Z707⟩,⟨(R u18 Z1087 18),Z2065,Z3462,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2307,Z3787⟩,⟨(R u15 Z525 15),Z1519,(R u51 Z2655 51),Z4039⟩,⟨Z823,(R u98 Z1839 98),Z3177,Z823⟩,⟨(R u23 Z1135 23),Z2106,Z3543,(R u23 Z1135 23)⟩⟩,⟨⟨(R u103 Z330 103),(R u12 Z1410 12),Z2345,Z3835⟩,⟨(R (R u12 Z591 12) u16 16),Z1541,(R (R Z2779 u50 50) u56 56),(R (R Z4075 u56 56) u120 120)⟩,⟨Z951,(R u34 Z1917 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z951⟩,⟨Z1235,(R u98 Z2151 98),Z3596,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,(R u98 Z2161 98),Z3614⟩,⟨(R Z374 u16 16),Z1421,Z2356,Z3848⟩,⟨(R u15 Z622 15),Z1606,Z2932,Z4115⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R u63 Z3271 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1283 u81 81),(R u12 Z2227 12),Z3665⟩,⟨(R u1 Z421 1),Z1464,Z2376,Z3885⟩,⟨(R Z666 u79 79),(R u98 Z1735 98),(R Z2990 u50 50),Z4165⟩,⟨(R u23 Z1037 23),Z2029,Z3339,(R u23 Z1037 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1337,Z2266,Z3735⟩,⟨(R u12 Z472 12),Z1503,(R (R Z2482 u111 111) u128 128),Z3945⟩,⟨Z722,(R u34 Z1801 34),(R Z3093 u59 59),Z722⟩,⟨(R u82 Z1108 82),Z2076,Z3488,(R u82 Z1108 82)⟩⟩,⟨⟨Z275,Z1394,(R (R Z2325 u111 111) u125 125),Z3800⟩,⟨Z558,Z1528,(R (R (R Z2696 u114 114) u115 115) u120 120),Z4049⟩,⟨(R u82 Z906 82),(R (R Z1874 u33 33) u39 39),(R Z3200 u61 61),(R u82 Z906 82)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2116 u97 97),Z3572,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1256 u17 17),(R Z2193 u59 59),Z3619⟩,⟨Z399,Z1429,Z2361,Z3860⟩,⟨(R u15 Z632 15),(R (R Z1631 u16 16) u31 31),(R (R Z2938 u59 59) u61 61),Z4124⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z3318,(R u82 Z998 82)⟩⟩,⟨⟨(R u12 Z158 12),(R u18 Z1290 18),(R u12 Z2232 12),Z3691⟩,⟨(R u65 Z434 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3896⟩,⟨Z671,Z1746,Z2995,Z671⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R u103 Z2041 103),Z3432,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1355,Z2276,Z3756⟩,⟨Z512,Z1508,(R (R Z2486 u111 111) u128 128),Z3952⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u34 Z1812 34),Z3112,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u82 Z1115 82),(R Z2088 u33 33),Z3495,(R u82 Z1115 82)⟩⟩,⟨⟨Z289,Z1399,Z2330,Z3809⟩,⟨(R (R Z563 u76 76) u79 79),Z1533,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4056⟩,⟨Z917,(R u103 Z1893 103),Z3222,Z917⟩,⟨(R u23 Z1187 23),(R u34 Z2126 34),Z3578,(R u23 Z1187 23)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1265,Z2200,Z3635⟩,⟨Z404,(R Z1443 u76 76),Z2365,Z3873⟩,⟨Z650,Z1649,(R (R Z2961 u123 123) u125 125),Z4132⟩,⟨(R u82 Z1008 82),(R u103 Z1985 103),Z3324,(R u82 Z1008 82)⟩⟩,⟨⟨Z186,(R u18 Z1306 18),(R u12 Z2241 12),Z3715⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),(R u63 (R u15 Z2401 15) 63),Z3907⟩,⟨(R Z695 u16 16),(R (R Z1768 u33 33) u39 39),Z3004,(R Z695 u16 16)⟩,⟨(R u18 Z1077 18),Z2052,Z3452,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3762⟩,⟨(R u15 (R u12 Z519 12) 15),Z1513,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3960⟩,⟨Z817,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),Z817⟩,⟨Z1126,Z2096,Z3539,Z1126⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u12 Z1404 12),Z2339,Z3823⟩,⟨(R (R u12 Z587 12) u16 16),Z1538,Z2753,Z4068⟩,⟨(R u23 Z934 23),(R u34 Z1910 34),(R (R Z3227 u125 125) u128 128),(R u23 Z934 23)⟩,⟨Z1225,Z2140,Z3593,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1274,(R (R Z2219 u111 111) u123 123),Z3642⟩,⟨(R u1 Z414 1),Z1447,Z2370,Z3881⟩,⟨Z654,(R (R Z1656 u95 95) u128 128),Z2969,Z4140⟩,⟨(R u82 Z1012 82),(R u119 (R u103 Z1996 103) 119),Z3331,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1323 82),Z2254,Z3721⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R Z2460 u16 16),Z3915⟩,⟨Z711,(R u103 Z1790 103),(R Z3017 u114 114),Z711⟩,⟨(R u18 Z1089 18),Z2067,Z3463,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1389 u95 95) u123 123),Z2309,Z3789⟩,⟨(R u15 Z529 15),Z1520,(R u51 Z2656 51),Z4040⟩,⟨(R (R Z824 u76 76) u79 79),(R u98 Z1840 98),Z3190,(R (R Z824 u76 76) u79 79)⟩,⟨(R u23 Z1141 23),Z2109,Z3553,(R u23 Z1141 23)⟩⟩,⟨⟨(R u103 Z333 103),(R u12 Z1411 12),Z2348,Z3837⟩,⟨Z618,Z1542,Z2799,Z4076⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u34 Z1918 34),(R u63 Z3265 63),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨Z1236,(R u98 Z2154 98),Z3601,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1248,Z2170,Z3616⟩,⟨(R Z378 u16 16),Z1424,Z2357,Z3849⟩,⟨Z628,(R (R Z1627 u16 16) u31 31),(R (R Z2933 u59 59) u61 61),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),(R u63 Z3274 63),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1285 u81 81),Z2228,Z3668⟩,⟨(R u1 Z423 1),(R Z1468 u31 31),Z2377,Z3886⟩,⟨(R Z667 u79 79),(R u98 Z1736 98),(R Z2991 u50 50),Z4166⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z2032 u39 39) u56 56),Z3341,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨(R u1 Z212 1),Z1341,(R Z2271 u76 76),Z3739⟩,⟨Z492,Z1504,(R Z2483 u111 111),Z3946⟩,⟨Z723,(R u34 Z1802 34),(R Z3094 u59 59),Z723⟩,⟨(R u82 Z1109 82),Z2077,Z3489,(R u82 Z1109 82)⟩⟩,⟨⟨Z276,Z1395,(R (R Z2326 u111 111) u125 125),Z3803⟩,⟨(R (R Z559 u76 76) u79 79),Z1529,(R u53 Z2706 53),Z4050⟩,⟨(R u82 Z907 82),(R u103 Z1880 103),(R Z3201 u61 61),(R u82 Z907 82)⟩,⟨Z1182,(R u34 Z2119 34),Z3574,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1259 u17 17),(R Z2195 u59 59),Z3620⟩,⟨Z401,Z1433,Z2362,Z3861⟩,⟨(R u15 Z633 15),Z1643,Z2948,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z3319,(R u82 Z999 82)⟩⟩,⟨⟨(R u12 Z159 12),(R u18 Z1293 18),(R u12 Z2233 12),Z3694⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),(R u63 (R u15 Z2392 15) 63),Z3901⟩,⟨(R Z692 u16 16),(R u51 Z1754 51),Z2997,(R Z692 u16 16)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R u103 Z2042 103),Z3434,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1363 u31 31) u59 59),Z2283,Z3758⟩,⟨(R u15 (R u12 Z513 12) 15),Z1509,(R u53 (R u51 Z2499 51) 53),(R (R Z3957 u56 56) u120 120)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1826 98),Z3113,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u82 Z1119 82),Z2091,Z3496,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u12 Z1400 12),Z2331,Z3810⟩,⟨(R u12 Z568 12),Z1534,(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u23 Z922 23),(R (R Z1903 u97 97) u117 117),(R (R Z3224 u125 125) u128 128),(R u23 Z922 23)⟩,⟨(R u23 Z1188 23),(R u34 Z2131 34),Z3579,(R u23 Z1188 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1267,Z2205,Z3637⟩,⟨Z405,(R Z1444 u76 76),Z2367,Z3874⟩,⟨Z651,(R Z1653 u95 95),(R (R (R Z2964 u113 113) u123 123) u125 125),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u82 Z1009 82),(R u119 (R u103 Z1987 103) 119),Z3325,(R u82 Z1009 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u82 Z1316 82),(R u12 Z2242 12),Z3716⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),Z2435,Z3908⟩,⟨Z700,(R u103 Z1777 103),Z3007,Z700⟩,⟨(R u18 Z1081 18),Z2055,Z3456,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1370,(R Z2300 u61 61),Z3763⟩,⟨(R u12 Z522 12),Z1515,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4034⟩,⟨Z818,(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),Z818⟩,⟨(R u23 Z1130 23),Z2102,Z3540,(R u23 Z1130 23)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u12 Z1406 12),Z2341,Z3830⟩,⟨(R (R u12 Z588 12) u16 16),Z1539,(R u53 Z2761 53),Z4069⟩,⟨(R u51 (R u23 Z935 23) 51),(R u34 Z1911 34),(R Z3229 u128 128),(R u51 (R u23 Z935 23) 51)⟩,⟨(R (R Z1230 u87 87) u120 120),(R u98 Z2145 98),Z3594,(R (R Z1230 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1277,(R (R Z2221 u111 111) u123 123),Z3644⟩,⟨(R u1 Z415 1),Z1452,Z2371,Z3882⟩,⟨Z663,(R (R Z1657 u95 95) u128 128),Z2972,(R (R Z4162 u56 56) u120 120)⟩,⟨Z1021,(R u119 (R u103 Z2003 103) 119),Z3333,Z1021⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1325 82),Z2255,Z3722⟩,⟨Z459,Z1500,Z2474,Z3916⟩,⟨Z718,(R (R Z1796 u97 97) u115 115),Z3071,Z718⟩,⟨(R u18 Z1094 18),Z2068,Z3464,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,(R (R Z1390 u95 95) u123 123),Z2311,Z3793⟩,⟨(R u15 Z530 15),Z1525,(R (R Z2673 u50 50) u56 56),Z4041⟩,⟨(R (R Z825 u76 76) u79 79),Z1850,Z3195,(R (R Z825 u76 76) u79 79)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2112 u97 97),Z3559,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1412,Z2349,Z3839⟩,⟨(R u15 Z619 15),Z1547,(R (R (R Z2800 u114 114) u117 117) u120 120),Z4077⟩,⟨Z970,(R u34 Z1922 34),(R u63 Z3267 63),Z970⟩,⟨Z1239,(R u98 Z2157 98),Z3602,Z1239⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
