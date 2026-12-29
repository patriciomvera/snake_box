import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568941 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1080969475564880016) (lf 122609976631447) (lf 1056833)) (node (lf 3422773267) (lf 33539064487979) (lf 5973352481) (lf 3473729)) (node (lf 120409073868947) (lf 5839052807) (lf 131407411765419) (lf 3342709)) (node (lf 7046832169) (lf 663569) (lf 1099011914909499570) (lf 2031736))) (node (node (lf 891803995751907463) (lf 102266796662930) (lf 8120901705) (lf 3211543)) (node (lf 116558434312338) (lf 35738222026781) (lf 1612345848116297798) (lf 3342675)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 16175177963) (lf 3441023)) (node (lf 102816082649227) (lf 63228026216531) (lf 139104933028053) (lf 105565599039546))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 190221619183690) (lf 3211559)) (node (lf 963870386017198226) (lf 12953559197) (lf 1908841) (lf 3473761)) (node (lf 88521223381137) (lf 129207314784459) (lf 62129722695761) (lf 85772107743256)) (node (lf 26941189349415) (lf 981902380739747986) (lf 136905641107641) (lf 119861129461846))) (node (node (lf 97316510998665) (lf 66524279136281) (lf 990912328639266970) (lf 3408183)) (node (lf 7969822190145161576596) (lf 106115490054320) (lf 131957033582792) (lf 3539307)) (node (lf 56628003266567) (lf 13758980237) (lf 1085497268139327664) (lf 105563585773596)) (node (lf 62126769446959) (lf 14832803989) (lf 139104597409980) (lf 138553901154406)))) (node (node (node (lf 9799024774) (lf 63225878454323) (lf 999917878962176150) (lf 3227907)) (node (lf 12013707411) (lf 1414163272302936090) (lf 1585337443484827680) (lf 3178821)) (node (lf 981886983818403986) (lf 118210990497927) (lf 1062978719843958954) (lf 3449251)) (node (lf 58827831894059) (lf 7583965201) (lf 68727597867123) (lf 119858445107246))) (node (node (lf 110511187435657) (lf 4094074931) (lf 136903762043093) (lf 3277083)) (node (lf 47832446984211) (lf 35738221977629) (lf 131407277777123) (lf 3539287)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 139104396091597) (lf 83572547584016)) (node (lf 1450155) (lf 12470404365078758055954) (lf 138555110105300) (lf 128655343566906))) (node (node (lf 86321394720907) (lf 101167352135846) (lf 122610379350227) (lf 3309867)) (node (lf 48932092846103) (lf 1135012671898730652) (lf 66527500755017) (lf 3162467)) (node (lf 88521156264080) (lf 128657491853515) (lf 13577380161132188991568) (lf 105563317338136)) (node (lf 1360113478899417126) (lf 5973385299) (lf 1121530463204868280) (lf 133055269191766))) (node (node (lf 114910844559497) (lf 66524816023593) (lf 139103053766861) (lf 3522871)) (node (lf 1269787) (lf 630857) (lf 59930565173323) (lf 3342701)) (node (lf 100617059360903) (lf 15906611405) (lf 63228563054643) (lf 136349911810076)) (node (lf 62126769446929) (lf 48934106587159) (lf 3129472) (lf 138554169589866)))) (node (node (node (lf 581639) (lf 63225610002451) (lf 1777753) (lf 3326211)) (node (lf 12013756563) (lf 102816351084699) (lf 194621209362531) (lf 3342661)) (node (lf 33537319477275) (lf 126457260597382) (lf 62129722712141) (lf 3391869)) (node (lf 1342130966160039946) (lf 114912656949392) (lf 68727597867093) (lf 102266795671606))) (node (node (lf 1138699) (lf 7852204085) (lf 136903762043033) (lf 3244321)) (node (lf 118207768879251) (lf 11658630518499585720348) (lf 131407143526599) (lf 3391835)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 16175194347) (lf 102264245534736)) (node (lf 1548465) (lf 118211795902611) (lf 66528305946681) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 121510733373595) (lf 3457327)) (node (lf 119307280507029) (lf 35738221944865) (lf 13282160193960348811304) (lf 3457383)) (node (lf 434217) (lf 1679437) (lf 132507192074449) (lf 128653061865496)) (node (lf 1071953480082866342) (lf 14564368595) (lf 68727329366077) (lf 128657491050586))) (node (node (lf 936845490254913676) (lf 136902151184567) (lf 139103053652125) (lf 3506491)) (node (lf 50031738707979) (lf 1679561) (lf 1630362445917274154) (lf 3441009)) (node (lf 100067236438150) (lf 663623) (lf 1666395090623021106) (lf 1523770)) (node (lf 16174686383) (lf 1540279456911376406) (lf 8658067569) (lf 136355683172466)))) (node (node (node (lf 13355786375) (lf 102816619585683) (lf 5973401625) (lf 3514795)) (node (lf 10182981059645284720658) (lf 846779546229620890) (lf 16242229475) (lf 3457359)) (node (lf 121508719730843) (lf 7047094345) (lf 1639378441399517260) (lf 3506557)) (node (lf 15772016811) (lf 50033618231379) (lf 13724936103172250435636) (lf 128655075131446))) (node (node (lf 2885902347) (lf 31339772796951) (lf 977398781112287384) (lf 3260709)) (node (lf 118209782145171) (lf 139101174472891) (lf 1071984270166999206) (lf 3318163)) (node (lf 2214797329) (lf 7181393995) (lf 16040943791) (lf 128652524994576)) (node (lf 1941693) (lf 120410953375891) (lf 13872528070710125068344) (lf 131954281152576))) (node (node (lf 385035) (lf 35737953558569) (lf 999920078253867210) (lf 3277107)) (node (lf 119307280490633) (lf 11806492703664571285536) (lf 132506789404873) (lf 3359083)) (node (lf 56628003282983) (lf 5436448781) (lf 1085498367919587504) (lf 138548666662936)) (node (lf 1450033) (lf 14832836821) (lf 1711438235534458940) (lf 128658296356966))) (node (node (lf 5570207763) (lf 136352328261814) (lf 1135028616763637916) (lf 3350935)) (node (lf 120407060603027) (lf 1630279) (lf 131407546245291) (lf 3391859)) (node (lf 3288670247) (lf 663629) (lf 133605898215603) (lf 1884262)) (node (lf 12953460881) (lf 122610110881991) (lf 1056889) (lf 12953460881))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 122609976533143) (lf 3162371)) (node (lf 5570256915) (lf 33539064422427) (lf 193522637144144) (lf 3506497)) (node (lf 120409073868939) (lf 6912794631) (lf 1071986469458690250) (lf 3252619)) (node (lf 7046897705) (lf 7583965201) (lf 1099011914909499570) (lf 2064508))) (node (node (lf 84122371432583) (lf 133053122240658) (lf 5973286937) (lf 3277079)) (node (lf 116558702747794) (lf 68723839311931) (lf 1612345848116297766) (lf 3359063)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 139104127639757) (lf 3473791)) (node (lf 129205167055019) (lf 50033618214931) (lf 138555110105330) (lf 117660227125306))) (node (node (lf 13624369291) (lf 101717107957927) (lf 190221619183642) (lf 3309863)) (node (lf 963870386017198214) (lf 16980123837) (lf 66528037642343) (lf 3490145)) (node (lf 106113677893785) (lf 120410282221707) (lf 62129722695729) (lf 1245208)) (node (lf 3288719403) (lf 1089988771796639890) (lf 136905574121688) (lf 126458199326806))) (node (node (lf 114909770817677) (lf 35737953542169) (lf 999919527894007962) (lf 3424567)) (node (lf 7969822186296669536392) (lf 106115490054304) (lf 136355080093896) (lf 3178861)) (node (lf 56628540137479) (lf 14832771277) (lf 1990771) (lf 126454307012636)) (node (lf 62125695688721) (lf 16443416725) (lf 139104597278908) (lf 131957099724906)))) (node (node (node (lf 1105927) (lf 63225475784723) (lf 972895731106496662) (lf 3260675)) (node (lf 10403111059) (lf 1414162721943142426) (lf 1859683) (lf 3195205)) (node (lf 981886983818403978) (lf 127007083520135) (lf 1071985919098699946) (lf 3187075)) (node (lf 58827026554891) (lf 132505178579089) (lf 66528306159701) (lf 126455514972206))) (node (node (lf 109960827576454) (lf 7852171315) (lf 119311441764505) (lf 3293467)) (node (lf 47832446984199) (lf 68723839311925) (lf 128108608643271) (lf 3178841)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 16980517101) (lf 1179664)) (node (lf 1548459) (lf 12470512451469814947858) (lf 2039929) (lf 131953878499386))) (node (node (lf 9731940491) (lf 101167352135830) (lf 122610379350219) (lf 3326251)) (node (lf 48932092846101) (lf 1581121) (lf 66527500754985) (lf 3309923)) (node (lf 105563922071704) (lf 119860459298954) (lf 13577380161132188991536) (lf 117657945423896)) (node (lf 131403384971431) (lf 7852433491) (lf 136904768684216) (lf 136353804124246))) (node (node (lf 792721505079361672) (lf 66524816023577) (lf 121510733389981) (lf 3211577)) (node (lf 50029725442067) (lf 696393) (lf 58830516477995) (lf 3285391)) (node (lf 127005875364007) (lf 14832738445) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 11216124826914795094032) (lf 48934106488855) (lf 1958111) (lf 133057014022256)))) (node (node (node (lf 2617434119) (lf 11289668611578937106450) (lf 5973401685) (lf 3350935)) (node (lf 14161240211) (lf 103366643826858) (lf 194621209395299) (lf 3342663)) (node (lf 10478020867438799962132) (lf 1646665) (lf 68726792478797) (lf 3416479)) (node (lf 1342130966965346314) (lf 131955422757008) (lf 68727597867061) (lf 105565330604086))) (node (node (lf 221195) (lf 7852236853) (lf 136903762026649) (lf 3178789)) (node (lf 100615582834823) (lf 11658900734477227950108) (lf 131407143526567) (lf 3473755)) (node (lf 35736342732817) (lf 1663051) (lf 16175194343) (lf 105562780467216)) (node (lf 1450125) (lf 133605361361107) (lf 66527500640313) (lf 119859653066816))) (node (node (lf 13758603405) (lf 1515577) (lf 122610245066955) (lf 3522863)) (node (lf 88520954929289) (lf 35737953509409) (lf 13282196222757367775272) (lf 3211625)) (node (lf 19596214312) (lf 5436448843) (lf 132507057856721) (lf 131951596797976)) (node (lf 130853696299178) (lf 14832804051) (lf 1711438235534524524) (lf 131956025983066))) (node (node (lf 936845490254913672) (lf 136901614297241) (lf 1135028616763703500) (lf 3522875)) (node (lf 10404224881745549475850) (lf 1745097) (lf 1630361895557480490) (lf 3457393)) (node (lf 126456052433063) (lf 614471) (lf 134706483716307) (lf 1572928)) (node (lf 106114751783057) (lf 1540278906820018198) (lf 1056893) (lf 138554706460786)))) (node (node (node (lf 11208417415) (lf 133603213631667) (lf 66526426882073) (lf 3547567)) (node (lf 86321931657363) (lf 102816283967642) (lf 16242262243) (lf 3490127)) (node (lf 103914654638221) (lf 7047159881) (lf 1639378441600868428) (lf 3359103)) (node (lf 12550758539) (lf 47834460741651) (lf 139104933028083) (lf 131953610063926))) (node (node (lf 10403029131) (lf 1396146674501828646) (lf 1117012018828214424) (lf 3309861)) (node (lf 118209782145159) (lf 12685107357) (lf 1044962122311188646) (lf 3375457)) (node (lf 4362346521) (lf 6107521035) (lf 16040911023) (lf 131951059927056)) (node (lf 1941645) (lf 133605092909203) (lf 13872528070709319761976) (lf 133053792796736))) (node (node (lf 385031) (lf 35737953558553) (lf 8191345281055680184474) (lf 3309875)) (node (lf 119309428072601) (lf 11806492703664302850080) (lf 136904835915977) (lf 3391851)) (node (lf 56628540153895) (lf 14027432139) (lf 8892402629997261095088) (lf 1277980)) (node (lf 35737416622121) (lf 16443449557) (lf 139104664527069) (lf 131956831289446))) (node (node (lf 1812127763) (lf 136351858475160) (lf 1135028616360984732) (lf 3375425)) (node (lf 102814874558603) (lf 6912811079) (lf 130307900334251) (lf 3424627)) (node (lf 3825541159) (lf 7583965261) (lf 134156727894226) (lf 1917034)) (node (lf 16174817457) (lf 122610110881943) (lf 8658034753) (lf 16174817457))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 999917878962176198) (lf 3187075)) (node (lf 5570453523) (lf 1414163272303001642) (lf 193522637144096) (lf 3522881)) (node (lf 837755303000948874) (lf 12027736550504451858438) (lf 1071986469458690218) (lf 3375481)) (node (lf 1400875) (lf 7583965261) (lf 133605831098546) (lf 100067235512366))) (node (node (lf 110510650499207) (lf 133053390676114) (lf 8120901657) (lf 3162395)) (node (lf 1237015) (lf 68723570860085) (lf 1612345848116068390) (lf 3424599)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 16980484331) (lf 3506559)) (node (lf 129204361715851) (lf 63227757748243) (lf 136355885498580) (lf 119859250413626))) (node (node (lf 13624500363) (lf 101717107957911) (lf 190221619118106) (lf 3162411)) (node (lf 1253401) (lf 139101174472861) (lf 62129454243913) (lf 3514795)) (node (lf 106113677893777) (lf 129206375243915) (lf 62129722499121) (lf 100065759117336)) (node (lf 3288719399) (lf 1089990970819895442) (lf 136905574121656) (lf 128657222615126))) (node (node (lf 97317584773257) (lf 66524816023605) (lf 139103053766869) (lf 3473719)) (node (lf 7969822190145161576584) (lf 106115489988768) (lf 136355549880520) (lf 3244397)) (node (lf 10847144907794660253702) (lf 15906513101) (lf 64329148555347) (lf 128653330300956)) (node (lf 35737416572945) (lf 9003002018649834406036) (lf 139104060407996) (lf 133056611369066)))) (node (node (node (lf 188423) (lf 32439284424723) (lf 999917878962077846) (lf 3285391)) (node (lf 12013723795) (lf 103916399648939) (lf 63229100089443) (lf 3227973)) (node (lf 981886983751221386) (lf 127008023044231) (lf 1941613) (lf 3219847)) (node (lf 58827831861259) (lf 132505178546321) (lf 66528306159669) (lf 131953073193006))) (node (node (lf 109961364447366) (lf 4094107701) (lf 136903762043081) (lf 3490077)) (node (lf 10256632912558071889926) (lf 68723839311901) (lf 128108608643239) (lf 3211609)) (node (lf 1318945) (lf 14564270217) (lf 16175177933) (lf 95667175669776)) (node (lf 1400973) (lf 12470512453668838203410) (lf 66528306077785) (lf 136351925076026))) (node (node (lf 10537246859) (lf 828762948696850582) (lf 122610379350171) (lf 3359023)) (node (lf 84122774184073) (lf 35738222010417) (lf 66528037642313) (lf 3342691)) (node (lf 105563922071696) (lf 128656552321162) (lf 13577380161132188794928) (lf 119856968712216)) (node (lf 96768768688294) (lf 7852466261) (lf 1121530463204868280) (lf 138552827412566))) (node (node (lf 936836693155217544) (lf 94300641436780481642561560) (lf 139103053766813) (lf 3359035)) (node (lf 50031738724379) (lf 696397) (lf 1630362445917470794) (lf 3375473)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 1425454)) (node (lf 12953460911) (lf 1540279456911474758) (lf 1949918) (lf 136355548954736)))) (node (node (node (lf 10134560903) (lf 11289920813158069854226) (lf 5973401673) (lf 3449251)) (node (lf 14161436819) (lf 103366643826842) (lf 133606435250403) (lf 3342667)) (node (lf 10478020867438799962124) (lf 7047028807) (lf 68727060930637) (lf 3441021)) (node (lf 12550791339) (lf 131955422724240) (lf 13724918087124272185396) (lf 119858981978166))) (node (node (lf 352267) (lf 1499191) (lf 136903761928345) (lf 3195173)) (node (lf 118207768879239) (lf 12953559227) (lf 127008828350631) (lf 3490139)) (node (lf 2214830097) (lf 6107537483) (lf 16175194287) (lf 117657408552976)) (node (lf 1941681) (lf 120410819158163) (lf 13872528070710125199448) (lf 126456722931776))) (node (node (lf 139271) (lf 35737953558581) (lf 122610245001371) (lf 3211569)) (node (lf 101715631349911) (lf 11806492703664571351088) (lf 13282196226605859799080) (lf 3309929)) (node (lf 1368103) (lf 7315497035) (lf 132506789224625) (lf 133051108442136)) (node (lf 130853696299174) (lf 16443416787) (lf 14020102025498824900668) (lf 136354072559706))) (node (node (lf 7674638256168252833928) (lf 136902151184537) (lf 995415378645057692) (lf 3277117)) (node (lf 10404368996933625331722) (lf 1745101) (lf 131407546245347) (lf 3482023)) (node (lf 126455515504774) (lf 183623811153990) (lf 134706483716275) (lf 1753174)) (node (lf 132504104607919) (lf 122610110882003) (lf 8658067521) (lf 138555109113976)))) (node (node (node (lf 13355901063) (lf 133602945163411) (lf 8120901717) (lf 3383707)) (node (lf 117108525703317) (lf 1548349) (lf 1892455) (lf 3539279)) (node (lf 121508719763613) (lf 14027399367) (lf 139104396091627) (lf 3383707)) (node (lf 15772115115) (lf 63228026200147) (lf 136905641320661) (lf 136351656640566))) (node (node (lf 11476770955) (lf 1396146674501828630) (lf 1794139) (lf 3326245)) (node (lf 819738705199775878) (lf 16980091067) (lf 1071984270166769830) (lf 3408225)) (node (lf 4362346513) (lf 7181262859) (lf 1080995317913796782) (lf 136349106503696)) (node (lf 1062952877965000844) (lf 133605361344659) (lf 136905641238745) (lf 136352327729216))) (node (node (lf 1187857) (lf 66524816023607) (lf 999920078253867162) (lf 3326259)) (node (lf 6789122479188201341064) (lf 106115288670369) (lf 136905372803273) (lf 3457387)) (node (lf 30239724199943) (lf 14832738507) (lf 1085498367919390896) (lf 100066027552796)) (node (lf 62125695688745) (lf 14564368533) (lf 139104664395965) (lf 133056342933606))) (node (node (lf 3422740499) (lf 136352328261784) (lf 14967070935) (lf 3408193)) (node (lf 120407060603019) (lf 56630687899719) (lf 130307900137643) (lf 3277173)) (node (lf 7046766631) (lf 663625) (lf 134156727894194) (lf 1966192)) (node (lf 16174686353) (lf 119311441649815) (lf 1056881) (lf 16174686353))))) (node (node (node (node (lf 1204363) (lf 63225610018867) (lf 8191327264458147414166) (lf 3195139)) (node (lf 10403094675) (lf 1414163272303001626) (lf 193522637078560) (lf 3547567)) (node (lf 981870491076804746) (lf 127008023060679) (lf 1071986469458493610) (lf 3424633)) (node (lf 32438747488267) (lf 7583965257) (lf 2007157) (lf 105564793733166))) (node (node (lf 110511187370119) (lf 3825639475) (lf 103972048106303450790821912) (lf 3244315)) (node (lf 47832447000599) (lf 68723570860061) (lf 1612345298024710182) (lf 3490135)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 15906726093) (lf 3539327)) (node (lf 129205167022219) (lf 63228026183699) (lf 138554908754132) (lf 126456320278586))) (node (node (lf 909820593553113227) (lf 100617327796375) (lf 1558295504352788506) (lf 3244331)) (node (lf 31338296188951) (lf 16980091037) (lf 62129454243881) (lf 3539297)) (node (lf 106113677861009) (lf 129207314768011) (lf 62129454063665) (lf 102264782405656)) (node (lf 3154468903) (lf 1744981) (lf 136905573990584) (lf 131955757547606))) (node (node (lf 114909770817673) (lf 35737953443865) (lf 121510733455517) (lf 3506487)) (node (lf 7969822190145161560200) (lf 106115221553312) (lf 1925227) (lf 3309933)) (node (lf 10847144912192706764806) (lf 14027432077) (lf 64329148424243) (lf 131951865233436)) (node (lf 62126769446953) (lf 1761367) (lf 1139544861982818492) (lf 136355146301546)))) (node (node (node (lf 319495) (lf 63225878470707) (lf 999917328870719638) (lf 3293443)) (node (lf 14161207443) (lf 103916399648923) (lf 194620672491619) (lf 3293509)) (node (lf 1286173) (lf 117661167575174) (lf 68727060930667) (lf 3375485)) (node (lf 1342104577880973322) (lf 131955422757064) (lf 68727329415221) (lf 136351119769646))) (node (node (lf 109961364504713) (lf 3825639445) (lf 119311441666201) (lf 3522845)) (node (lf 100615582834835) (lf 68723570810909) (lf 128108608413863) (lf 3359067)) (node (lf 35736342732825) (lf 15638012041) (lf 16980484301) (lf 100065222246416)) (node (lf 1941675) (lf 133605092925651) (lf 66528306077753) (lf 138550948364346))) (node (node (lf 10537279629) (lf 101167352037526) (lf 121510733439131) (lf 3408175)) (node (lf 101715094462613) (lf 35738222010401) (lf 66528037642281) (lf 3424615)) (node (lf 105563922038928) (lf 128657491845258) (lf 13577380161131920359472) (lf 126454038577176)) (node (lf 1071953480082866342) (lf 5973385237) (lf 2072701) (lf 126458467762266))) (node (node (lf 936845489248239752) (lf 106115288719513) (lf 139103053717661) (lf 3391803)) (node (lf 50031738707987) (lf 178126521466952) (lf 1630362445917470762) (lf 3408241)) (node (lf 127005875298439) (lf 663627) (lf 1666395641519685682) (lf 1490998)) (node (lf 11879702673) (lf 1540279456911474710) (lf 8658067577) (lf 138554572243056)))) (node (node (node (lf 11208302727) (lf 11289920815357093109778) (lf 8120901719) (lf 3482023)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 15705358563) (lf 3359055)) (node (lf 121506840682651) (lf 5973352521) (lf 1639371844329750604) (lf 3473789)) (node (lf 11745452171) (lf 1728595) (lf 13724936101522781667380) (lf 126456051843126))) (node (node (lf 614411) (lf 31339772796967) (lf 1117012018962530504) (lf 3227941)) (node (lf 118209782161559) (lf 106115557187741) (lf 1071984270166999238) (lf 3539291)) (node (lf 4362346525) (lf 7181279307) (lf 16040943847) (lf 119856431841296)) (node (lf 1548429) (lf 133605361377491) (lf 13872528070710125199416) (lf 128655746220096))) (node (node (lf 385041) (lf 66524279136309) (lf 120410684874907) (lf 3162419)) (node (lf 119307280507017) (lf 11806492703664571351072) (lf 136905372803303) (lf 3342697)) (node (lf 30239724216359) (lf 7315529805) (lf 1085498367919587536) (lf 136349643374616)) (node (lf 130853629149350) (lf 14295916693) (lf 1711438235534524476) (lf 138553095848026))) (node (node (lf 1204243) (lf 105565532897432) (lf 1135028616763703452) (lf 3326269)) (node (lf 102814874558611) (lf 14228750536) (lf 131407546245323) (lf 3506545)) (node (lf 126456052375686) (lf 1712209) (lf 134706483585203) (lf 1785946)) (node (lf 132503030849681) (lf 119311441748119) (lf 8658034801) (lf 132503030849681)))) (node (node (node (lf 13356032135) (lf 133603213598867) (lf 5973385241) (lf 3277077)) (node (lf 85772108734610) (lf 35738222026805) (lf 57731273482279) (lf 3162451)) (node (lf 121508719730829) (lf 14564270279) (lf 132507057873101) (lf 3408255)) (node (lf 15771984011) (lf 63227623530515) (lf 139104664576213) (lf 138550679928886))) (node (node (lf 13624254603) (lf 1396146674501730326) (lf 50033349713947) (lf 3162407)) (node (lf 963853893275631750) (lf 139100906021021) (lf 1071983720075411622) (lf 3440993)) (node (lf 10625612834976674545680) (lf 12175328519691929477130) (lf 1974385) (lf 138548129792016)) (node (lf 1433647) (lf 1089990970954121427) (lf 136905641238713) (lf 138551351017536))) (node (node (lf 5436088337) (lf 66524279136297) (lf 999920078253801626) (lf 3359031)) (node (lf 7969714099905612644488) (lf 869298094524989600) (lf 136355549880550) (lf 3506539)) (node (lf 56628540203047) (lf 15906480331) (lf 1085498367650955440) (lf 102265050841116)) (node (lf 35737416622097) (lf 16443482325) (lf 139104597410012) (lf 136354877866086))) (node (node (lf 5570224147) (lf 1531963) (lf 14967062742) (lf 3440961)) (node (lf 120409073885339) (lf 6912925767) (lf 131407411962027) (lf 3309941)) (node (lf 3825606697) (lf 925777) (lf 134156727763122) (lf 1982578)) (node (lf 132504104607889) (lf 122609976631495) (lf 8657969217) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1a3fbc3b70809 0x1cca3c3c1e303d2 0x1cb63c3872d03c2 0xbda3c3c37f06e9) (w 0x10943a747f9864a 0x1ff638e867a8ff7 0x1ffe3f684250ea5 0x1f7a342c61b0d09)) (q (w 0x3a414a47fb8ff6 0x200e38487069003 0x1c2437848058cfe 0x125425b48078e0e) (w 0x202e21782f69013 0x1afa326c71d0c99 0x1224383c7070e12 0x16d2407c5b9101b))) (q (q (w 0x1c6c2f448118986 0x1c7438d461d8c3a 0x17a440ac6bb1027 0x19b240cc489102f) (w 0xe24395466d8e3a 0x1ae431d481b8efa 0xbbc40ec1530d1e 0x208630b86d0903f)) (q (w 0x204c3824823894e 0x2044412c5e91027 0x20a6129824a904f 0x1bb2415c35b0ff1) (w 0x17a42a7871b0e3a 0x20be1b682f6905b 0x1b92418c7070b71 0xbbc28c868d0e06)))) (q (q (q (w 0x20d60d181d69067 0x93a41bc15f0391 0xb6a41cc0b302d2 0x1c942f4483b83c2) (w 0x17a430d8726907b 0x21061508766907f 0x210e1c481390911 0x2062422c0b50819)) (q (w 0x16cc2a74847882e 0x1aec37682db0912 0x87c00448498cf6 0x195e38586569097) (w 0x21360a982150c66 0xb52427c25d0475 0xa942ea48518546 0x152a429c5ef0b26))) (q (q (w 0x103242ac1dd099e 0x156242bc31d064a 0x7c40e9485983e2 0x200242ec19910b7) (w 0x6bc2f04801853a 0x14742ab485f8356 0x218e21885ca90c3 0x1af2432c59b0afd)) (q (w 0xa52433c7110e26 0x1b143614869857e 0x121c436c68310d7 0x1a6637a869890df) (w 0x1a6a438c6010ee5 0x1854331469b8d8a 0x1c44389867c8c2b 0x3e407e80088cc7))))) (q (q (q (q (w 0x1abe38e86ae8cfb 0x1c4c33748738d76 0x21d633e87a48cdf 0x3dc43bc0fb0011) (w 0x1c3a43ac87510f3 0x1bac31c487b8d5e 0x26604c81530c3e 0x187e17181b105cd)) (q (w 0x19a2390c7210bd1 0x6d4172483f907e 0x202a43ec2c30bca 0x5ac0e7480b8856) (w 0x194630b865090ff 0x42608580070211 0x19ec085c71d0cbd 0x186630c86668cbf))) (q (q (w 0x1a8a352c7090d49 0x186c32946a38e3a 0x22060cb81d28ca7 0x220e16181ed05c9) (w 0xbda442c16b04a1 0x105c3c0488788d2 0x222e35186ba9113 0x171a446c7130e21)) (q (w 0x1c3431a488f8862 0x92a335c1530cd6 0xad43c8489184e6 0x85c30686589127) (w 0x1a24177460d8c72 0x54c309863c8cb3 0xbbc117881c8c27 0x20760d081d68c7b)))) (q (q (q (w 0xa4a44ac59b0b8d 0x225e15a82e10352 0xa4a44cc2b90529 0xb6244dc2950082) (w 0xee4204489d90da 0x22860d18506913f 0x15f2451c1f505c1 0x125428248a58b36)) (q (w 0x22a60b581d4914f 0x1ac234bc71d0d2d 0x17bc3de46b18e26 0x166c2e148ab8bea) (w 0x17f426b877c915b 0x17e43c048af8ef2 0x22ce294855c9163 0x22d630085f90f79))) (q (q (w 0xb9245bc5f90f39 0x22ee16188b983f6 0x75a45ec109008d 0xa843b548bf82d6) (w 0x1ff438d48c18546 0xab43fec5e905b2 0x231626184a49187 0x1dea40ec5eb1039)) (q (w 0x23263bf88c7891a 0x1022465c5f90fbd 0x138a1d8c42b0762 0x23362ae8559064e) (w 0x1fb2392c6c50e49 0x92a467c5fd0bf2 0x157a468c0af0432 0x1bca469c3250656)))))) (q (q (q (q (q (w 0x6e428348d58c2e 0x1c7436c48d78356 0xa9c0c482888db3 0x236e0ef82da91b3) (w 0x1aa37dc7090df5 0x198c16b48dd807a 0x80c14948df8bae 0x6540e948e1830a)) (q (w 0x239633d82d691c7 0x18cc473c70b0c05 0x62c474c1530002 0x23b621285b891d7) (w 0x1be2477c5890f01 0x19ec16c46f98e26 0x1f9c12e87b691e3 0x23be477878291e7))) (q (q (w 0x180e30286030001 0x1752302c88d0ddd 0x16242b746ef8b0e 0x96c12e875691eb) (w 0x1eb40c4878e91ef 0x23e60af823e8f1f 0x175a30dc61b0ce5 0x98447646738b12)) (q (w 0x23ee0af84a691db 0x199247ec66d0e1d 0x10c28548ff8c2e 0x78c2a749018082) (w 0x147428249038712 0x185e30b8680920b 0x75a483c5870bbd 0x1bca484c155030a)))) (q (q (q (w 0xa742f146178c2e 0x14742ef490b8b0e 0x243e12e8772921b 0x1692443c465110d) (w 0x197c11e491187b6 0x15ac28689068cbf 0x1b7637a86dc920f 0x74a489c1b503a5)) (q (w 0x245e0d589158362 0x23fc36849198bca 0x23fe2d285de8da3 0x13c248dc20f050d) (w 0x1c4c36d491d8312 0xf0a48fc6610db7 0x186c142492187aa 0x249626c85569247))) (q (q (w 0x1792493c15f0475 0x1c2c34f492987be 0x1282495c6890d3f 0x13042dd492d8982) (w 0xae42f1492f8abe 0x1e340ef873a9263 0x17623c6c1bf03c2 0x9843de49338a1e)) (q (w 0x24de1db8462926b 0x1b3a49cc50f0a99 0xa9c3b046cf8e12 0x24ee1ec82f68e13) (w 0x103249ec04103a5 0x138c2ab493f803e 0x250e10182509283 0x170a4a2c3d305ed))))) (q (q (q (q (w 0x106c2dc49478b4e 0x1ed424687b68837 0x241e48384ec9293 0x172a368c6d1047d) (w 0x2536129894b8982 0x13c24a7c4e10b85 0x5d412849518dba 0x25560ec82e692a7)) (q (w 0xbbc00088e70d11 0x14ec29c84968d13 0x81410688e891cf 0x25662ee85a892af) (w 0x15f24adc27b05c5 0x86c128495d8916 0x258610d829a92bf 0x177a4b1c2b5052d))) (q (q (w 0x18043df496587b6 0xc7c18749678be6 0x227644e848492d3 0x11de23b82f508f1) (w 0x102223cc6c50ded 0x202c42246f7876e 0x25ae1ef857a908b 0x1ba306c60d02a5)) (q (w 0x229a4b6c36306d6 0x2ec00448a78a6e 0xd7422e496f8172 0x86c2c2497188c6) (w 0x17a440985b892e7 0x12124bac5891027 0x1ac438f4977902e 0x25ee2f4844112f3)))) (q (q (q (w 0xcec344497d8be6 0x12542bd4335866a 0x1164021834c92ff 0x6e42ef498188ba) (w 0x17d415682d69307 0x261e28784ec930b 0x17ac4c4c4d70abd 0x26360a182e29317)) (q (w 0x1bd4391c7230bd1 0x157c0da85568deb 0x156429682f6931f 0x20342dd499191a6) (w 0x1b0a406c4c3084a 0x79c2a5447988f2 0x264e10d857c8d87 0x1b0a4cac2d10bb1))) (q (q (w 0x14942d446c3899e 0x8f24ccc57b132f 0x1864353499b907e 0xdfc2a44619847a) (w 0x267e0d38960933b 0x12124d0c37d0911 0x10f423f49a3884a 0x269e38f85e8934b)) (q (w 0x174a4d4c7110e26 0x1c6c38e89ab8e1e 0x1c94353471b8bd2 0xbfc1f8871d8bd2) (w 0x26b60d7850a8e4b 0x26324d7c3110815 0x1c4c38f49b1856e 0x1a4417747118e22))))))) (q (q (q (q (q (q (w 0x1c4e162898c8d23 0x176238fc2f50695 0x4ec16b86638cc6 0x154c2e149b38546) (w 0x1a9e36286a6936b 0x1c462f487110bb1 0xdd24dbc1a71095 0x186c39349b986ee)) (q (w 0x26f62f4828b1377 0x26fe36386851309 0x266a334c6870cd1 0x10224e0c0a704c2) (w 0x25da4e1c405003a 0x16744da49c58276 0x271e1538286936b 0x27262a484790905))) (q (q (w 0x272e26084110b95 0x27364e183110809 0x7412749cf8822 0xdfc2a649d1803e) (w 0x1bce37a86f293a7 0x6c0ba46f58a92 0x17b24eac2490496 0x20942dd49d78a62)) (q (w 0x276626184a0904b 0x92a4edc71d07d9 0x14dc2f649dd811e 0x260e4c185e293bf) (w 0x174a346c68d05dd 0xc3a4f0c5490c0a 0x278e25b84b9003e 0x170a4f2c4e5096d)))) (q (q (q (w 0x205c24149e789ae 0x27ae2cd85de93d3 0x172a4f6c5c10495 0x161c2eb49ef89c2) (w 0xfc4445848293e3 0x27d634782ee93e7 0x15ea4fbc48b0af5 0x1c1c2da49f98b52)) (q (w 0x27f61c5855c93f7 0x171a495c92b05dd 0x1b1435a49ff8866 0x280608184628d6b) (w 0x25024ddc9bb0bd1 0x2741f24a038a62 0x281e23285de940b 0xd2a4dfc9bf0909))) (q (q (w 0x28262828503008a 0x1a3c35c86e70a2d 0x26ec143468f85de 0x26ee0fe88cc8dcf) (w 0x20562f48815090d 0x25e42214a0b86ee 0x13042ac49798bd2 0x283e17f8374941b)) (q (w 0x22508c2ff0f0d 0x8740b84a13811a 0x285625c801f0012 0x128a50bc4d70aad) (w 0x96c16d4a1982aa 0x92c00d82489437 0x287e13885c6943b 0x24da510c0890145))))) (q (q (q (q (w 0xf7c4ac493788fa 0x20462fb881092b3 0xec2449c26f1125 0x22bc45843b18162) (w 0x23b62fc88ec915f 0x210a42ec53510b9 0x17dc42a48438bfa 0x2276300889c90ab)) (q (w 0x230a4e4c5fd1391 0x17e440648c38bea 0x21262fd8848901b 0x2307c60f0001) (w 0x181c00046118c22 0x182630480008c0f 0x54a000c60b0001 0x18d40a9460b8c66))) (q (q (w 0x18d631b81528c67 0x54a31bc63902a5 0x1a2c17741538c76 0x17a639385e885df) (w 0x18ba316c6c50c59 0x1c2c364462f8d0e 0x189638586248c73 0x191231dc70b0c7d)) (q (w 0x1c34303463f8e16 0x18ce38686328c0f 0x1822177c70d05dd 0x1c0c31a46098e06) (w 0x1916381868c8c6b 0x18da000c6eb0001 0x1ae431546378dd6 0x183e35c860e8c57)))) (q (q (q (w 0x192a343c6b913e9 0x19e432e464b8cf2 0x19de33c86768cbb 0x2142308c6790c21) (w 0x17cc4bb46798bea 0x1a362f988148d17 0xf0235cc16f0441 0x1b1604a8009061a)) (q (w 0x157a364c339141d 0x1bae4a081b509c6 0x882381c0ed138d 0xb342db470b848a) (w 0x2234382854b0baa 0x1c8c4d3861d11aa 0x1c9e00b81748e1b 0x269a428c2a105ad))) (q (q (w 0xce44bd49c78d62 0x27d61b4855c92f7 0x283e1e080950af9 0x288e26484cb103d) (w 0x2896002808f12a5 0xa54513c041020d 0x28ae0d582949453 0x28be0498a2d8536)) (q (w 0x110a518c61d0cf5 0x1c3c35885d71002 0x1532400c61d134e 0x183c32d46f38de6) (w 0x28d629489409467 0x16124b5c3d312d5 0x17b251bc57d07aa 0x12c42f64a398a66)))))) (q (q (q (q (q (w 0x6e42f14a3b880a 0x176443d8444947b 0x279a43dc2a701da 0xb041724a3f8b3a) (w 0x27de1cb89f69483 0xf02331c66305b1 0x16a42bf4a43811e 0x291e2458584948b)) (q (w 0xb6a524c16f049d 0xe5c2bf4a4b9462 0x1792527c203149b 0x9f41254a518a5e) (w 0x80c1cb8a4694a7 0x2576101895c948f 0x111252ac50f0e21 0x135c4c74a57938e))) (q (q (w 0x14340ec866294b3 0x198e26b85570abe 0x1bca52dc2b90bc9 0xe5c22e46f38a1e) (w 0x28ac4b04a5d81d2 0xeec2074a2b8436 0x298644685d694bf 0x175a1d3c3a70669)) (q (w 0x94c1714a639352 0x299e51882d694cb 0x25e2534c5210ab9 0x29c1f74a6b8742) (w 0x1b5634386d494db 0x29be31986d309a1 0x153a538c515103d 0xad41724a7383b2)))) (q (q (q (w 0x152253bc1fb14eb 0x186c3814a798a1e 0x29f62d0898294f7 0x171a53fc5a10bbd) (w 0xa8c3fe4a818b0e 0x2a1613885ca9507 0xa52512c0951449 0x2632543c0e90406)) (q (w 0xbe42074a8984de 0x2a361bf89e89517 0x1792547c86b0905 0x4dc44e4a91858e) (w 0x2a560d8855c9527 0x1102495c92b0755 0x441824a978672 0x11bc23882f6860b))) (q (q (w 0x2a6e1cb897a9533 0x28162cf83af1409 0x157254ec6130dd1 0xf644b24a9f83fa) (w 0x2a862c4871a92cb 0x133c2a7817f0b6d 0x2a961ff89e49547 0x1012553c50f0ba5)) (q (w 0x110417c8aa9872e 0x23c1e24aab8f0e 0x145a556c40d080a 0x136425b45178dca) (w 0x15b2557c3070a66 0xd443434ab18916 0x2ad60ff82e49567 0x282255bc307096d))))) (q (q (q (q (w 0xc742ab4ab985e2 0xc9c2ac4abb8642 0xc141ba4abd8aba 0x202629b8808860b) (w 0x2af255fc1ff0abd 0x7f42b04ac183fa 0x2b1601984449587 0xc06180800d07e1)) (q (w 0x140a563c0330c05 0x2b2e29b8ac9892a 0x165a566c1d90ff9 0x15ea567c5bb0462) (w 0x16d2568c59f075e 0x2dc2064acf959e 0x17ac298898095a7 0xdc006861095ab))) (q (q (w 0x13644c74ad786ea 0x2b5c3504ad98a66 0xfb41f8807f075a 0x2b6e1af834c875b) (w 0xea256ec14505c9 0xea62b6856b010a 0x1b256fc47d0bd9 0x14c44304ae186c2)) (q (w 0x2b8e0d5850490c3 0x1782572c6130dad 0xc1c2024ae78586 0x175c433848495d3) (w 0x21b6436848495d7 0x25ac4fc4aed85ae 0x2a9e2c48aa695df 0x2bc6081834708c1)))) (q (q (q (w 0x2b22579ca2101c5 0x2bde24a8af5935a 0xc8425c4af98a6e 0xae414b4afb897e) (w 0x2bfe07f829495fb 0x2822549c2a11525 0x2c0624a8ac906ba 0x1012581c30d0819)) (q (w 0xcac4304b059576 0x80c11e4b07864a 0x14745838b049613 0x15cc2f04b058a62) (w 0x2c3607d82969617 0x2c40044b0f834e 0x26c04b4b11816a 0x2c2e5858a089627))) (q (q (w 0x2c5622f80930785 0x2c5e0f382690cf1 0x2c661a580070781 0x175a58dc2ff07d9) (w 0x2545174b1d8b62 0x9a40f382d4945f 0x175c2c9859114e2 0x6742854b1f8bb2)) (q (w 0x2c8e0ce82969643 0x14542a44b25856a 0xc1c556437b86f6 0xe5c2b7454985e6) (w 0x117a594c203164f 0x86c1244b2b869a 0x204c48582d6965b 0x11ac23382f69217)))))))) (q (q (q (q (q (q (q (w 0x26b64d68502965f 0x175c12985870b89 0x1af4342888d05ae 0x198c1bb84870d8e) (w 0x18d432381908cc7 0x191e26b86628323 0xb82331c37f1029 0x6dc0384b3184e2)) (q (w 0x2cd6169823a9667 0x241a59bc01f02e1 0x117422f83970666 0x12e459b84b6920f) (w 0x2ce61128250966f 0x171a52cc53314b1 0x2cf61298b3b8822 0xb6a59fc2d712ee))) (q (q (w 0x137417b4b4184a6 0x10b421482f69687 0x2ade26d8ab6968b 0x278a5a3c4130905) (w 0xbda5a4c4b7063e 0x26325a5c4350866 0xb9a5a6c2750582 0xf7c4a34b4f84ea)) (q (w 0x2d4626b89e7128f 0x1fe61ec83630ff1 0x121a58acb1508b1 0x9d42e54b5386fe) (w 0x2d5e15182d696ab 0x2d6620684af049d 0x17925adc2a305b1 0xaf42f24b5d858a)))) (q (q (q (w 0x2441114b5f8a4a 0x2d8e1498b61852e 0x1a525b2c5370931 0x1bec2b546958c22) (w 0x2da62468b678e42 0x9425b5c4c1096d 0x12bc2054b6d8432 0x172c2e3824f07aa)) (q (w 0x2a425b7c273016e 0x6a42ae4a918a4a 0x140c504850506b6 0x14125b8c51d0a62) (w 0xccc2844b738916 0x15242f58ab696eb 0xe761ce83a696ef 0x179a1d3c12d00d9))) (q (q (w 0xe8458d45e7858e 0x1bec3904b798e3a 0x27b64f6857c96f7 0xa4a5bec3770ab9) (w 0x2e0610d8b7f833a 0x27aa5c1c3bd0b09 0x1abc5554b85910e 0xd7c22c4aab8d2e)) (q (w 0x11a44f54b8786d2 0x29260598a489713 0x2d125c5c86b0dbd 0x2e1e1db847d170e) (w 0x29e25c6c21b0529 0x2e1c5c44a7986fe 0x28f44f54b87968a 0x2e26101823a947b))))) (q (q (q (q (w 0xcfa5c7c2ab0c25 0x34176839b0d2a 0x1e1c1d683ed006e 0x27cc35d86970d46) (w 0x1aa19fc37f0906 0xafc23a439b809e 0x1a562cd89eb0bc2 0x27aa351c52b0bc1)) (q (w 0x15ea4f9c2f70a52 0xad41704a0f941e 0x2e4e10d89d49723 0x19525cac0030179) (w 0xbda0f5c1eb0c66 0x135c0ba465587aa 0x2e6629285e0972f 0x29b254fc521153d))) (q (q (w 0x9cc59b4a6d8832 0x29f417b4b9b8b96 0x221c53f82f694fb 0x2e7620c897694ff) (w 0x117a2e6c5870b99 0x1c1c2424b9f965e 0x2e8617984748e0f 0x128a5d1c1e70c25)) (q (w 0x8f20adc4cb02b6 0xb0c2f145678ace 0x2e9e113884c974b 0xb8426081d90a95) (w 0x9c41714ba98b8a 0x1a1c37f85949757 0x2ebe1ae893a975b 0xb925d8c3770905)))) (q (q (q (w 0xf345d64bb383f2 0x2e42044bb58466 0x16742bd4bb78776 0x174a5ddc3af1773) (w 0xbda5dac5d9176a 0x2c1e28e8b0712ca 0x10de17882f5086d 0x2e6a4a2c35d1289)) (q (w 0x1bfa5cdc5eb09ae 0x11e424446ff8d0e 0x6360c684f2977b 0x27925dfc3d10789) (w 0x16d25e0c4b70656 0x27ec2444bc38e0a 0xbd429488fe93f7 0x16ec2a382da978b))) (q (q (w 0x21ac401867b0912 0x151e41e87210c3a 0x153a5e3c2330b6d 0xe841f74bc988f2) (w 0x2f3642582949797 0x17925e7c2030491 0x1fe42e14bd18586 0x186c1444bd38bbe)) (q (w 0xbdc1b4855697ab 0x2f6600d80bc97af 0x2f6e0fd852b0ac1 0x169a5eec1b50bc1) (w 0x2f862e28bdf87b6 0x2f8e0aa848b0945 0x2f962c9859114e1 0x110a4a5c94b0a9d)))))) (q (q (q (q (q (w 0x12544f24be781da 0x6c047800897d3 0x182c31f819297d7 0x2fbe0d0829697db) (w 0xf3c11780790131 0x44c221817f0196 0x18bc35782d705b2 0xa8436386bb0d0a)) (q (w 0xd641e7863c80f3 0x26608a811302fe 0x1e72065c2ad1139 0x104004411384d6) (w 0x8be212868a822b 0x19e21acc86f16b5 0xa9c2ec43cf9462 0x18f60c281d28c5f))) (q (q (w 0x29c25f8c4250f39 0x2bb25f9c4cd099e 0xb5a5fac42504d6 0x175a5fbc2650556) (w 0x2fe615582d70462 0x22ca5fdc1db0c15 0xa8447848b38716 0x3fc14b48f18c3a)) (q (w 0x2dae2458b6a97fb 0x2ffe1ed83d10af5 0xd62600c1f703a5 0x2ffa601c13d03be) (w 0xf441e04c05892a 0x7540d481d6980f 0x302e0fb81d49813 0x2df2606c12d05c9)))) (q (q (q (w 0xf445214b7d8a1a 0x14141af834a9487 0x1bfc5674c0f8a16 0x2b3e0fc8a408dff) (w 0x4aa608c21f0529 0x1792609c127010e 0x174a60ac1b1036a 0x27dc4c34c178b5a)) (q (w 0xa5c04882929833 0x48c0db81249837 0x307e07688d8983b 0x1d6a610c08111d5) (w 0xa9c3ad4135826a 0x236447e89329847 0x221c22e48d9854e 0x251e4a385c291fb))) (q (q (w 0x2332612c1af03a5 0xd6c1c84c2783e2 0xbdc1ec845c9853 0x30b6123829a9857) (w 0xc42617c2210b09 0x30c62078409063e 0x30ba619c3b70b09 0x25c46154c35876e)) (q (w 0x30de29a81d29857 0x38261cc171097d 0x5d459c4c3b8136 0x5840ac88e8987b) (w 0x2ef65de8938987f 0x178c2f0836908e9 0x310e107856e9883 0x72231fc63f0c15))))) (q (q (q (q (w 0x83c11d4c458ca6 0x286e0f08a1a988f 0x1032624c1fb1721 0xa12625c32b0642) (w 0x17742d34c4d8382 0x10241838c2a989f 0xf4c22f4c2b881e 0x2f3a628ca010786)) (q (w 0x186c0e4828502aa 0xa941424bcf8ca6 0x5544a14c53840a 0x315625781749287) (w 0x175262bc48d0fa1 0x12342b64c598a1e 0x31762cd899298b7 0x317e27b84530bd9))) (q (q (w 0x88429282bd0bc1 0x166c2be857b012a 0x14141af850a98c3 0x319602b873a98c7) (w 0x1bc633c0570e55 0xe0e1c1854e98d3 0x1422635c32b09c1 0xd042938c6d833a)) (q (w 0x31be04a822105ee 0x29b2638c0c10041 0x1e5c3a780a70c32 0x5cc63846198f86) (w 0xd1c2f680090a72 0x1db2536c09508a6 0x17f419f4c71924e 0x1aa43348c710f36)))) (q (q (q (w 0x1dd420882ff07da 0x29b459085390c32 0x31bc18f8435065a 0x158c273843d076e) (w 0x94c5ff83970406 0x25463585c50442 0x120a19fc57d0af6 0x1c8230cc5fd06fe)) (q (w 0x21ac30c87ef0be6 0x104463886670c2a 0x78409d82da8d53 0x110c0748b250f26) (w 0x1b1c35d86850d5e 0x1e143a285fd0c32 0x88412987950f36 0x1ed409d8a1a8f0b))) (q (q (w 0x1abc22180e9164a 0x186436386bb0d0a 0x1e2c3ed874f0bfa 0x14e43c286a90f9e) (w 0x283c21883f50bda 0x17141298221067e 0xe5c1018c6118d6 0x10442be857b012a)) (q (w 0x114c57b433f97fe 0x277c29b83f5141e 0xcfe19f8bff0af6 0x283c2298b210441) (w 0xcfc4eb853107ea 0x15f42bd809517fe 0x14c42908504867f 0xa5c021834a8c33))))))) (q (q (q (q (q (q (w 0x14140dc850b0d53 0x67463182f70766 0x15ec2be80950442 0x1e2e634876c8f0b) (w 0x29b62bd8c5f141d 0x1aa2590c5ff0fdd 0x1e141798a6d076e 0x318c28585050372)) (q (w 0x15ec04a8221033a 0x319c3b647858afa 0xcbc29c878a94db 0x186429b894f064e) (w 0x15ec04a8221033a 0x1e1419f85c30afa 0x6c4354850898bf 0xd2a354c19d036a))) (q (q (w 0x317c0dd8509007e 0x253c17883b70d52 0x67430c87850a6e 0x15f42bd80950442) (w 0x115c14b46a9867e 0x6740dd81b70a12 0xa5c0d8878a98bf 0x254110819d08ae)) (q (w 0x31be09b875a88af 0x1e2a4cec5fd1339 0x317c22b8509036a 0xcbc19386a9141e) (w 0x14e429b894f05e6 0x8840ce86190f0a 0x15ec04a833f0b86 0x248c2f4433f8afa)))) (q (q (q (w 0x1922354c2a308af 0x317e0c786498c1e 0x74c0e6853b02ed 0x31d62f5891698e7) (w 0x31de22783d30789 0x169263cc16903ad 0x179463dc5e107be 0x216e29a885a98fb)) (q (w 0x31fe0b480b304a1 0x32062be8a370b51 0x16e2641c535039d 0x90c13c4c858e0e) (w 0x322657d830e990f 0x322e3da82ff0f61 0xaf42928c7b16bd 0x323615e8b6298f7))) (q (q (w 0x1692647c3d30781 0x6bc2f249299252 0x309e29a8c269923 0x14942824c938a56) (w 0x325e29c8199192b 0x1d022d1c9290b45 0x1d32494c769084a 0x20ba64cc7d5084a)) (q (w 0x1b342484c9b872a 0xce41ba4c9d8c26 0x32861dd8c30993f 0xd3623189710699) (w 0x12f2651c16904a1 0x15c39b4ca58a6e 0x32a62c487e4994f 0x32ae2988533092d))))) (q (q (q (q (w 0x20d2656c59b0bc1 0x68c28548358a72 0x29362c38a4c995f 0x2f2658c50f0ef5) (w 0x752659c4091386 0x154c1c74cb582da 0x11d22a9c365064e 0xf7c54c8363110e)) (q (w 0x6bc2f2885f196f 0x14e44714cb98356 0xa4a65ec1b51977 0x66430c4915922a) (w 0x171463585c6997f 0xf6c17989ee9983 0x174a4f7ccc10b4e 0x3f422f4cc38be2))) (q (q (w 0xe4c1788394998b 0xe563008a4a8727 0xe42663c417101d 0x6d40e74cc985ea) (w 0x152a665c5eb035e 0xa406f4ccd8986 0x334615f8bfc999f 0x2492669c2b905c1)) (q (w 0xd8c23a49258a66 0x178465b85e499ab 0x135c2998558996f 0xe340f88a6c99af) (w 0x336e29a8a6c99b3 0x14ac1c68cd9157a 0x337625681d099b3 0x1db429a81ab03a5)))) (q (q (q (w 0x336465b81b118ce 0x1e44bb4cdf8a56 0x180409b80ed090e 0x416021810480f3) (w 0x11f41d8845911fa 0x105c21287750e86 0x1e042ac84c113f6 0x11942ef83d50b0e)) (q (w 0x29fc2ef83d515aa 0x180403c877708ca 0x337c1c582f7026e 0xb0c3b8875b0ee6) (w 0x32dc15e82c70362 0x1e6295837719b2 0x15742b0853309c5 0x271630089c488cb))) (q (q (w 0x1dfa4fdc3390eed 0x23243bc45838b06 0x336619c844495ab 0xc4266fc38d05ed) (w 0x33861e28aad000a 0x1bd62f8850f0de9 0x1dea671cb45180d 0x54410a4ce58dea)) (q (w 0x183c321865b02ce 0xa14144800f0102 0x19ec326866d0392 0xa220a8c18905aa) (w 0x54433d866d0066 0x13ba0a8c18905aa 0xc7c404465b8312 0x4a43ad4ce78656)))))) (q (q (q (q (q (w 0x143443d81bb0372 0x11f4615487b8f06 0x179417a89f89857 0xc3c6158b010696) (w 0x6ac0cc8b370642 0x25410e8091011a 0x13f424a8537000a 0x2a542f24ce9808a)) (q (w 0xd6c36289f909ca 0x13f4580834b05ea 0x24185830d13c6 0x14dc24a804519d2) (w 0xa140948c228d8b 0x269c4de866f01d2 0x1e0c2f781ad0356 0xecc2bd83e30b3e))) (q (q (w 0x1b141a082f712d6 0x1dc467480090616 0x1140c28781092a 0xf02362c19d0406) (w 0x22611c30f000a 0x308a674c30d0776 0x22611c2f70682 0xbc41858a09077a)) (q (w 0x161451b8ce91846 0x14dc27e80450d8a 0xd1c00446c5892a 0x266458ccb19077a) (w 0x141417983070616 0x125429b86c518c6 0x234615830e9333 0x1392615c0050122)))) (q (q (q (w 0x2418689e30c32 0x28dc1a383b31856 0x1b14631899905ee 0x1c6a615c4950a6e) (w 0x15ec3c185870bde 0xc18783af15a2 0x266417b8c2b0696 0x1b142828c630a1a)) (q (w 0x1b163c084950a6e 0x2bd24ccc1af1595 0x1b1624a85370d8a 0x72463381d900dd) (w 0xc2c58c8af49597 0x167424a853705e2 0x26646314af58d8a 0x33a457a82f71846))) (q (q (w 0x1b142ce84950a6e 0x1d6c53d869c95eb 0x24404481290f0e 0x1a7610182f90012) (w 0x1400e824f0441 0x285425785bf0d3a 0x6ac0ce81990ee2 0xd843bb8a170efa)) (q (w 0xd041ad835d06be 0xbdc63189990666 0x1614362859d0a6e 0x14344d5469d892a) (w 0x1df428285f10c3a 0x14dc50a8cbf0332 0x161434e84db092a 0x1b1424a858715ea))))) (q (q (q (q (w 0x114c38f469d8f06 0x14dc4ef89ad1846 0x2418584950af6 0x15ec2be8ce9012a) (w 0x229a185c4950d3a 0x1a762cd852510be 0x170c1ff84db061d 0xc2bd8ce313be)) (q (w 0x142c1a38c63000e 0x1a74185819f0a6e 0x172a38fc4950d8a 0x266626d8afb0486) (w 0x1c7c2ce82f7063e 0x1a74185819f18c6 0x1c7e24a85370d8a 0xbdc26d8cbd166d))) (q (q (w 0x8844db850518c6 0xc24a85370b3a 0x1b1434e830b000e 0x14dc38f87850e3e) (w 0xc1c58c471f892a 0x14dc2858c6305ee 0x1b1434e830b0006 0x125438f8a370b0a)) (q (w 0x1b1434e830b033e 0x16fc1258c388617 0x15dc1e085a9000a 0x2fac404819907aa) (w 0x125429b830b097e 0x1ae4004469d833e 0x1ada362c0950d73 0x5c2208acb0ca6)))) (q (q (q (w 0x1ddc34e83bb0012 0x136c17b835b0682 0x1b142be8a370b52 0x67c0c28155072e) (w 0x6b40d78ac90666 0x173c0ce81990eda 0x202424a8537097e 0x87461c469d8616)) (q (w 0x1ae625f86b9000a 0xe0a362c0790ab9 0x78c0e4864d0dda 0xc9c197806f0e56) (w 0x1b143be84e50bee 0x1a743c1859b0f02 0x1db435c857d0b0a 0x6a40d68199033a))) (q (q (w 0x13040c2819f035e 0x125429b84bf02aa 0x32540cfc30b1012 0x882326c537092a) (w 0x1e2c34ec16b197a 0xc9c19785a90afa 0x202425f84e505e6 0x19340dd81b50616)) (q (w 0x14dc24a819f0a0a 0xbdc2ce87848e3f 0x318c185880909b6 0x1e1624a8537033e) (w 0x1dc435c804310f5 0xf5c3bb87850436 0x28dc2bd869d0766 0x136c17b859d12d6))))))))) (q (q (q (q (q (q (q (q (w 0x20243be85f10e3e 0x318c282830b097e 0x14dc0cf850b0666 0x18643268783092a) (w 0x1862326c495033e 0x2fa234ec495033e 0x1ae629b82f30b3a 0x1ae44fc84db05ed)) (q (w 0x202404a857b0a4a 0x67c63185050616 0x1a7432684950a6e 0xbdc26d89968c9b) (w 0x318c326857d146e 0xc2c404819f0a0a 0x4320cfc537092a 0x172c3c0430b8086))) (q (q (w 0x2e42326c411082e 0x17e43fa469d84e2 0x2a642f346b98be6 0x180412d8a4a8bcf) (w 0x208c391471f8276 0x7b40e94785891a 0x208e0768a569013 0x21ee20b84190ead)) (q (w 0x1d0a3a5c4250e95 0x2541124997884a 0x155461b49ab8aee 0x15624dbc32709c2) (w 0x161250ac1f1184a 0x1d2c3e54a57872e 0xcbc037474b90f6 0x21ee29d88be8f97)))) (q (q (q (w 0x273245fc53b0bd9 0xb8253dc4050642 0xb82564c1ed0586 0x2341124acb922e) (w 0x17b257ac24f0492 0x6640e94b198a72 0x2fae1c4848697d3 0x74a611c0b70ee9)) (q (w 0x67c3bf4c2b834a 0x300e2f98c0298c7 0x325620885cb0e95 0xa5414b81a11425) (w 0x33a615b82e299c7 0x4f43954ceb84ea 0x204c1678a60827b 0x1222530c68b134e))) (q (q (w 0xfdc5214ced86fe 0x313e1ef8c4e9487 0x1fda63bc09318ed 0x14e445047f788fa) (w 0x285e2998a169143 0x33aa677c13d0ee5 0x167c5034ceb8286 0x2d6e2fa8b5a940f)) (q (w 0x19ca49cc5f11271 0x17c449946738bde 0x328e05d8ca29267 0x2dda502c42b1409) (w 0x17bc5fb4b77885a 0x2d4e2fe8b5297ef 0x26ca678c5391855 0x17f453c49b38be6))))) (q (q (q (q (w 0x23662f888d894f3 0x209a065c1370195 0x17bc4ba48278bee 0x27862f889e092eb) (w 0x2a8a546c5fd1519 0x10a45b74aa38bee 0x237e2fa88de96df 0x2fe25fac5f917e9)) (q (w 0x17c45de4bf98bea 0x1c362f7870c977b 0x30a323c5330c8d 0x2812060c0c1000a) (w 0x17cc5a340c388de 0xdee2f8837a940b 0x286a553c5f7154d 0x14dc5804a1b8bfe))) (q (q (w 0xd6630083589603 0x2a0a5a3c13b17e9 0x17d43544a838bea 0x191e30086468d53) (w 0x7325fac27b1721 0x12342514cf38356 0x33de13d82e099eb 0x129267cc5350bd9)) (q (w 0x5540ea4cfb85fe 0x33fe1ad834a99fb 0x1032680c3971861 0x5ac4664d038622) (w 0x22344994d058a6a 0x5ac6604d078d7a 0x342e04985849a13 0x1d82684cd09049d)))) (q (q (q (w 0x2bec2724d0d8262 0x245c1724d0f8972 0x344e0d680709a23 0x34563f084c30fe9) (w 0x134a68bc04f00e1 0x135c2e244d395ca 0x34660b4800895cb 0x346e3ee84c30fe1)) (q (w 0x12fa68ec1ed0f69 0xce42234c899912 0x1f242c487cc9a3f 0x348e19c84f29a43) (w 0x16ea692c19510b5 0x14ac36247078e0e 0x349e04581068d8b 0xa52694c32f0059))) (q (q (w 0x7ec34e4d2b81ee 0x34be04582949a5b 0x1d0a698c0b70495 0x167c66a4d339846) (w 0x86c6404cd58aba 0x34de29585e49a6b 0x34e629585a30d45 0xa4a69dc1af0525)) (q (w 0xad40ca81cd0486 0x7b45c84d3d83da 0x35061ea85a69a7f 0x350e3f785890fd5) (w 0x1dfa33ac6370ce9 0x10c0834d4591de 0x16da6a3cc1b052e 0xedc2bd4d498986)))))) (q (q (q (q (q (w 0x35361db89c29a97 0x2b2683cd0716a5 0x24e2310c6070c42 0x3002302c9330c0a) (w 0xaec14b4c018a6a 0x141c5b285089a9f 0x354610d829296cb 0x86c596801b0495)) (q (w 0x354e5d18690965b 0x7526aac19503ad 0xc7c49d4d5782d2 0x31ea6acc409081e) (w 0x31ee15a819d1aa2 0x125c473830d0979 0x16841ec85c69ab7 0x2b5656a856c9abb))) (q (q (w 0x172a6afc0b301c5 0x169a6b0c327064a 0x14e428545a78436 0x359605b87429ac7) (w 0x14126b3c1b518f9 0x78c3954d69836a 0x35ae05c824a83c7 0x19ca6b6c28d05c1)) (q (w 0x175a6b7c5ef1352 0x1c3c526c443149a 0x35c641e861d0d6a 0x35ce46484c30945) (w 0x1c763bb871d1795 0x25da1d6c2ff0759 0x14343884d75882e 0x67c3bd4d778aba)))) (q (q (q (w 0x172a6bdc77f1af3 0x8f26bec5c517be 0x11f41874d7f841e 0x10402289369b03) (w 0x361613b85c69b07 0x306a6c3ca2f0afd 0x135c59b4d89832a 0xb0c0fd82e09b17)) (q (w 0x363e2cd85c49b1b 0x1cc26c8c6d509a9 0xe2c17b4d9380ae 0x196c48f823a9b2b) (w 0x247e107848d02be 0xa4a6cbc533166d 0xf2c36a4d998572 0xc540c084d506aa))) (q (q (w 0x129c27985710ada 0x62448f81c90946 0x1b744108651091a 0x8ec33086f90cca) (w 0x2412330c15f041e 0xae42f046658a62 0x241626b8d968dab 0x1db248fc5bf0d45)) (q (w 0x5146334d9b8a6a 0x16fc03c85609b3b 0x14ac6c682c30bc2 0x17e440a4d9f83f6) (w 0x368e21289769b43 0x17e440c4da58bf2 0x36a6076875a9b4f 0x36ae286833309e1))))) (q (q (q (q (w 0x17a26d6c20313a9 0x36be0af8c45988a 0x36c63ce815f0fbd 0x11726d9c5330971) (w 0x11f41db89711ab2 0xc8419587f69b6b 0xc7419287f69b6f 0x36ee2f887229b73)) (q (w 0x36f60e4803511d1 0x213c251858712b9 0x200c30a86cf0b6e 0x36fe0c281c892bb) (w 0x9026e0c1b1039d 0x371603d8dc3841a 0x371e0bd823102a5 0x1c02621c3a11885))) (q (q (w 0x8ac10a85950cba 0x1e3439687b8842b 0xf3e2fa83ce8cbb 0x292a396c50f0cb5) (w 0x7cc172478d84ba 0x372e0cd8d509b93 0x86c2bf4dcd856a 0x374604684089b9f)) (q (w 0x1c26e9c16b1995 0x24aa6eac1bb036a 0xd40c94dd78b22 0xa8c4994dd98392) (w 0x142a6eec70f1bb7 0x10844d04ddf868e 0x37862b18af49343 0x378e2c485931939)))) (q (q (q (w 0x59e0e4800f02cd 0x20d20b2c01302c9 0x120a6f2c84f02aa 0x95c3094c17982e) (w 0x68448a4de784be 0x37ae07b80089bd3 0x59a6f6c0831255 0x128a31dc60b0c76)) (q (w 0x27742c24def82be 0x1b7427749dd843a 0x37ce14e89329be3 0x18743878b1d12ed) (w 0x2062472c61d11ca 0x18d428b4b1d86fe 0x143c6f88dba8a2f 0x2f565ea85e89beb))) (q (q (w 0x74a4d4c9a90ba9 0x17d45314df783b2 0x1c042ca4df98546 0x161451b83c08b2b) (w 0x37f61c088149bf7 0x293644686b11499 0x2d4a6ffc1431481 0x7b46ff4e018d76)) (q (w 0x380e1c488149bff 0x73239ac7350be2 0x17c45f54e0582aa 0x2d2c51f82f697d7) (w 0x262e4c5838b071a 0x2a6256ec1f315b9 0x381e29585e5157a 0x221a704c3851aa5))))))) (q (q (q (q (q (q (w 0x18043fe4e0b957a 0x16661e585989c1b 0x28f2707c2c70bc5 0x6ec0944a3d8b36) (w 0x2c9e2c38b269c23 0x178a709c3dd0255 0x83c3734e158b36 0x386630086629c2f)) (q (w 0x267270dc1d91495 0xdfc4064e1d8a1a 0x387e2fb8d48901b 0x1bba710c1e11505) (w 0x1bbe453833f0a1a 0x2cfe2f48685167d 0x128c253831509a9 0x8346e286e689ab))) (q (q (w 0x7226e2c5e90cd2 0x17a432983cf046e 0xbda711c6a90bea 0x234e2ae88d306d2) (w 0x1c2377c4950ddd 0x55c11d4e2586d6 0x10842414e2784be 0x115e0c484569c53)) (q (w 0x16662b685990ae1 0x184c31c8701091e 0x12546304e2b8c16 0x123c2c6856c9c5b) (w 0x882365c6cb02a6 0x167c2f14e2f812a 0x1474298855c9c63 0x234e1ec88d29c67)))) (q (q (q (w 0x3296652849b0975 0x377271ac1ef03a9 0x6642834ddd8c3a 0xbbc35684269c6f) (w 0x1ab62f58be885df 0x213461f81db0391 0x6a40da85069c73 0x157c2968b429c77)) (q (w 0xe2c66f4b438aba 0xa1271ecb4319bf 0x2045d34e3f8312 0x2b325d3c289050a) (w 0x390e1518e418c02 0x1c3c30089f1167d 0x2cfe30089f18c3a 0x18046ee4e458546))) (q (q (w 0x37d62468df49bbb 0x15c26d6cdad08ad 0x5ac24b4e47891a 0x2af465b4e4983aa) (w 0x22726c55d1c97 0x31ac6c74e4f815e 0xcac54c4c6b912a 0x394644a8d8f1c2a)) (q (w 0x20ea70dc6011c35 0x6ac69c4a319462 0x2af40d58cb69ca7 0xf342cb4e559c66) (w 0x146a2cbc5b70b76 0xd5428d4e57953a 0x13641c6855e9cb3 0xb641bf886e9cb7))))) (q (q (q (q (w 0x20b2437c1e10c02 0x10d42e54e5d8986 0x13ca72fc27309b6 0x1352730c9a70db6) (w 0x252a731c6130dae 0x187454686ed0822 0xce448e494b86fe 0x168427b8b14923b)) (q (w 0x399e48b812a9ccb 0x38a734ca33042d 0x65414b4e6b802e 0x21b643682da9cdb) (w 0x353a737c3e708fd 0x6845864e7181f6 0x39ce1c08486961b 0x35d273ac1ef11c5))) (q (q (w 0x2d4c3f64e7792ce 0x4b473b87809cf3 0x39f60f781d29cf7 0x6e473fc1af052d) (w 0x3a0e0ea876c9d03 0x3a160ec8155038a 0x79612c81e505b5 0x1cac4b3812d1bf9)) (q (w 0x19d41594e878282 0x2cb4535877e8567 0x3ec07f80090eee 0x288233ac8d101d2) (w 0x3a262e380e30b3a 0x27c2293c5270a0d 0xbfc47d4e8b855a 0xab44b389f09d1b)))) (q (q (q (w 0x39ec09687830eb6 0x3a2c3ad4e7b9d0e 0x6e40d88cd69d0f 0x3a461a08b4a9d1f) (w 0xf8c00480231abd 0x9cc46885c70b4e 0x3a4e0fe8e3c9abf 0x1dca74ac19d0a4d)) (q (w 0x34fc5364e7b9cf6 0x1cf274bc275028e 0x205c7398485082e 0x3a5c35c8147025a) (w 0x37be2498dee9ce7 0x3a5e5c881a912c5 0x39ea74cc1ed0ed9 0x45c14a4e739ce6))) (q (q (w 0xf7c2d34e7b823a 0x187433d88da9d37 0xf6419584389d3b 0x1f2a74fc5c70b8a) (w 0x44c3a247cb9ac2 0x24d43a4411391ee 0x29c3a1493591ee 0x3a8e5bd856e9d43)) (q (w 0x169a752c19d0c31 0x135c57285cb07b6 0x3aa602b87329d4f 0x3a8a755c59b141d) (w 0x161c3bb877f0742 0xaf444d4ead8b8e 0xbdc29485e49d5f 0xaf469d4eb19532)))))) (q (q (q (q (q (w 0x17842c38c849a77 0x3ad615688e49d67 0x334423682bf1921 0xa5a75bc14d1923) (w 0xaf40d78983089a 0x2d8275dc59b1d73 0x3af615e8b61835e 0x3afe0af82ff0f09)) (q (w 0x11fc7398ebb1d79 0xaf46564ebb87ce 0x282e505806e9d7b 0x221c0d481ad0052) (w 0x40415e85e5052e 0x4b475d8ebd0446 0x39cc1f3847f1d6e 0x3adc69d8e729d6f))) (q (q (w 0x179422682949d77 0x3adc75d82bd1d7b 0x3ade73983e708fe 0x193275dc2bd1645) (w 0xaf473f464d8982 0x3b0640d88149cff 0x6a42d08e4b1685 0xaf473f82970d46)) (q (w 0xaf469b4e4b8bd6 0x392e725844d1d87 0x3b1630085fd0f72 0x3ade7398eb71cde) (w 0x77c39e825d0e5d 0x1df2763c2d905ae 0x3b263b7825d1462 0x1e02765c25d14cd)))) (q (q (q (w 0x7f42af4ec99d92 0x16ec24484c106ee 0x19fc341880310d6 0x105c2f5825d05ae) (w 0x1db42958ec89d9b 0x3acc14e8ecc9d9f 0x1e043b7841704ba 0x1db40968ecf1d92)) (q (w 0x39bc648814d0ee6 0x3ace7398eb7116a 0x13f602284fd15b5 0x38542f2892108c2) (w 0x11b415f80ff0bc6 0x7844a54adb99a2 0x3ade1398cd18efa 0x3ada4e9c1e113a5))) (q (q (w 0x284a75bc76d0a56 0xa407180b30336 0x28c1398b4b05ee 0x113423483df052e) (w 0x2b6c2f285e11d7a 0x3b261f3827311a2 0x21ac2a789cb0911 0xb64340868311aa)) (q (w 0x3b22340c1e106fe 0x5343b98eb7057a 0x3acc13988d115b6 0x3b1473983e708fe) (w 0x272e73983e708fe 0xa5410d8e7f18f9 0x1ba73fc2bd15b7 0xbcc1c780090046))))) (q (q (q (q (w 0x14bc0da8d510b4a 0x23440d78ec30376 0x113408185e50bc6 0x53473982bd15b6) (w 0x39bc73989cb1922 0x35d43f64eb79d66 0x28c466387bc9d93 0x3b0c2c38ec906fe)) (q (w 0x22d456d844d0bc6 0x39bc75b82bd04a6 0x4b43b68eb31396 0x38f427049cb9ce6) (w 0x3a242ce802900ca 0x17ac1498c1b0446 0xc4256dc5c70282 0x14517840b0f96))) (q (q (w 0x1040d481ad020e 0x218c218814115b6 0x274c23c8b5295b7 0x331e0f0877288f3) (w 0x2d4c36088d50a9e 0x135c737c77d06fe 0x218c260812d15b6 0x21c0514adb8eda)) (q (w 0x39ce179802901c6 0x21e04383e30145 0x38c033855d1cdd 0x17ac56d81b10372) (w 0x218c260876d025a 0x50421885c7010e 0xdfc5e48b5295b7 0x1f2c0ec877d1793)))) (q (q (q (w 0x30e474984c109c2 0x17ac11185750b3a 0x1abc66c47cb8b8e 0x1aec3bb877b1d13) (w 0x6c40378377090e 0x41c02587cb1136 0x2d405880d30806 0x504074812d15b6)) (q (w 0x142a069c8630862 0x306c6a382230aea 0x102a56dc5eb0526 0x1942ae84e10956) (w 0x17ac73980e300ce 0x41c04980b10282 0x235c0dc80430a0a 0x21c2f5819d15b6))) (q (q (w 0x218c2e380d30282 0x319c4b3847f0862 0x11f43ba40878eda 0x21e4e5808701a7) (w 0x288256dc1e11791 0x100c3e54e7387c6 0x18c07180b50162 0x39bc0fe855d00ce)) (q (w 0x13043b6812d0bd6 0x10c42e38e7310c6 0x34c4b3847f0282 0x21c5368a2d1d02) (w 0xdbc24340639396 0x1abc043c86b088a 0x1d6c4c2867b0d06 0x1f2e3b987830eee)))))))) (q (q (q (q (q (q (q (w 0x39be3b382ad0fdd 0x21ac213837d090d 0x237c34186ab079a 0xab44df89850c06) (w 0x1e0c3bb875b01d6 0x16ac02d80590f96 0x4b43b6877508fa 0x29b40a089670ee6)) (q (w 0x272c062806304a6 0x3ae743878280c7 0x1d6a213c3810d19 0x1aae3c187811d6a) (w 0x319c0a089670ee6 0x18e3b6812d00c6 0x2b6a3e5cb611a75 0x28c412988630982))) (q (q (w 0x15741c5847491bf 0x14ac0fe85a115b7 0x3a1e2f58ec30d46 0x3a1c3be88df0ee5) (w 0x4b43ba82bd08fa 0xaf474348df8282 0x18042fe8ec50f72 0x179246fc14111be)) (q (w 0x2b6a705c5eb1c16 0x1a8c2958ec307be 0x184a56dc1fd0bd6 0xb5c3488e878552) (w 0x1a1420e842106f2 0x17a44bb8da103b6 0x1e043ad825d0f1a 0x22d43b9876d0ede)))) (q (q (q (w 0x1dbc76587809d67 0x50446f8eb29d6b 0x4b43b6806314da 0x39ac0ba40639396) (w 0x93c2188b6f013a 0x1dd246fc273016e 0xf1420549cb9396 0x8c0ba8b6f095e)) (q (w 0x171c1278e7301c6 0x10c405b88630436 0x5044e5847d1a62 0x18c13988d114da) (w 0x1aae45a86aa96df 0xaf45188adb0ef9 0x11f410d8d3104a6 0x1df415e8d389cd7))) (q (q (w 0x1e047358da106fe 0x22d43b6812d0d56 0x50403189cb16de 0x1e0a031c77314da) (w 0x1dc4355c8c113e2 0x784362877c9397 0x1ff45b7c5eb03b2 0x1dc43ad82a11cd7)) (q (w 0x5043b6812d1396 0x272e0318a6d0c02 0x1dbc3b882a11d95 0x29b40a0875b0f02) (w 0x18c09689cb116a 0x18c3b849cb8ee6 0x3ade10186e69d67 0x1aaa762c1891379))))) (q (q (q (q (w 0x1aae0968c670282 0x1df469bc2c71a6d 0x534395846d1c06 0x3acc355812d08fe) (w 0x7f43624ec98eda 0xa843408ecb8efa 0x1aac76481410eb6 0x1db409685eb1d66)) (q (w 0x2f52340c9cb04e6 0x35d43c046ab8312 0x1a043ba812d1397 0x30a2340c7730c02) (w 0x14742838e33157a 0x38647654c298bd6 0x3ae30085eb01d6 0x299c1298eb71a61))) (q (q (w 0x36a415080eb1d6a 0x180453681410eb6 0x18c09687710eee 0x18e3b9868108fa) (w 0x1792075c4d70b95 0xd5c34746818a3a 0x6745b14e198ba6 0x7f468b4eb39c5a)) (q (w 0x24011806a9a2f 0xa5c608819b0352 0x1112764c2bb009e 0x269c40a86b106a6) (w 0x2f1e5e382b286a7 0xa5a765c19b1a9d 0x3b3e15e8ecd8336 0x41a768c04f024d)))) (q (q (q (w 0x39ba769c003000a 0x1b1c34282d71076 0x3b560ce85049cdf 0x39406e83dd1441) (w 0x13c0d4806a9daf 0x2b3276cc0231a9e 0x6b40904edb853a 0x3b5a76ec2bb052e)) (q (w 0x2cc50e824f002e 0xc002810c9daf 0x3b8614e81bc9dbf 0x172a768c2c71da1) (w 0x2d2c771c2f709ba 0xdb4609830a9dcb 0x119c04e81229dcf 0x275412380e488cf))) (q (q (w 0x168417b8e5f065e 0x9cc5a585cb0b8e 0xb1c2388a509dd3 0x3ba47288af494a3) (w 0x3bae13982c714a2 0x171c5cb859d15e9 0x17ac71e84330b96 0x18044364eed84e6)) (q (w 0x1e3e3c787e690db 0xc42777c0fb1d95 0x3bc61a5840b0006 0x2b6a779c2bd1701) (w 0x102a56dc5eb1c0e 0x3944d5801718aa 0x218c69885c7049e 0xb1c6564c5584e6)))))) (q (q (q (q (q (w 0x10c462a4ef58a4a 0x17ac4594c55816e 0x17ec0f0878c9167 0x34ae10c8d2a9def) (w 0x3be644d8a1d0011 0x37ea54fc5eb153d 0x110a77dc24b015e 0x1240364efd8742)) (q (w 0x9cc5248eec9dff 0x3c0e2d385c69e03 0x237c2e385a71a61 0x2e5a46fc43104e6) (w 0x218c46f824f1dae 0x141a5cbc0b704e6 0x29440ce85250696 0x49a76bc47d0bd6))) (q (q (w 0x2a44754ee79dce 0x1bca475c25904aa 0x2d245cd4f0586fe 0x230a783c4d71693) (w 0x26e42af4f09826e 0x129c26081fd09d6 0x57c17f84a5188a 0x20f434d85eb0ef2)) (q (w 0x13ae3bd87231042 0x1df427581fd1315 0x142a275c77b1e0a 0x614245829708aa) (w 0x57c17f8c45094e 0x17ac275819f0ef2 0x1de2275c7231042 0x3c1475f877d1e0e)))) (q (q (q (w 0x1dd42f5877b0936 0x3fc59149b98efe 0x2c8c784875a9647 0x1dbc30084eb1372) (w 0x1dc43c18c670eea 0x3fc76444eb88fe 0x25d4065877f0eb6 0x319c3c0825d082e)) (q (w 0x1dd43b8876f0f06 0x18c3b684eb08fe 0x8ec05588ea89d7 0x61414982030482) (w 0x23ae2f48669188a 0x3ce304862701e5 0x1ad422286098106 0x180441e8f0912f6))) (q (q (w 0xce43b249b98672 0x3c1e0c589b89d93 0x38542f282231a75 0x32b2785c44d0202) (w 0x322275cc59b1d72 0x3ae424d8223000a 0x1ddc2f58f0b052a 0x3ae60af877902aa)) (q (w 0x1e046488c6f0f19 0x1dd430088eb1d72 0x21b2475c77b0eee 0x105c12e875b026e) (w 0x23aa436c7811922 0x1ddc4368f0b1d76 0x153a436c76d0eea 0x17ac60748eb86fe))))) (q (q (q (q (w 0x2694436876e981f 0x13b44fb897a90db 0xce42cd8cad0a1a 0x27de2928cac934b) (w 0x1dc275cc48b094d 0x22275c4eb10da 0x55412780b30336 0x19d414b8185188a)) (q (w 0x1dd43c18f090eb6 0x19d613988d10c02 0x3b644648c890ef1 0x16240aa8c670ada) (w 0x6143bf849b188a 0xa5414b82030436 0x1c8437d847f01fe 0x32c3ad86010bd6))) (q (q (w 0x1dd433a8781082e 0x2c8c23f486d8f06 0x105c065875b10da 0x19d43ba87830f02) (w 0x17841b485e28197 0xe845a5856f0b0e 0x1dfc10187771d5a 0x9cc4688ef90436)) (q (w 0x19d47258cd08ceb 0x180413987210df6 0x3af423f46758eea 0x1792436c21b1a76) (w 0x5546224cd19a76 0x3bf40748e7e9a77 0x25da725c83d0d6a 0x1ddc648875b026e)))) (q (q (q (w 0x105c436877f1c96 0x1dd430086750f02 0x21b60598e4e8ceb 0x18c3b686750195) (w 0x311402d8f068197 0x32c3b846758c02 0x2b144dc40cb89d6 0x19d441e815d0d6a)) (q (w 0x1ddc3c183390c02 0x344a275c76f08fa 0x1de45bb8cb90352 0x614622815f18ce) (w 0x1dbc4d2849b16c6 0x1ddc3bd87230dba 0x16c07949a588fa 0x25ec222808300b2))) (q (q (w 0x26943c0878d026e 0x1dc4300883d0d6a 0x1ddc3bd83390ede 0x13ae3bd84eb08fa) (w 0x3114251818516e5 0x1c8c41085eb02be 0x135c475877c934b 0x1c6c28689a50ef2)) (q (w 0x218c2e384c10b0e 0x10c43c1861d0dda 0x8ec0af8778934b 0x2d8c101819f1373) (w 0x2694129819d0526 0x26962f486690ede 0x19a442788e11889 0xe7418248e18bd2))))))) (q (q (q (q (q (q (w 0x25d42b584210902 0x1a4c3bf848f0b12 0x1de45c7819f0d9a 0x23840ae815f02ae) (w 0x1e0412e878d05aa 0x1a6c34286fb134a 0x180441e85e90e42 0x1e0c273876f07ce)) (q (w 0x36ba182c47d0eee 0x2d8c3bc8693830a 0x26963b789f71d66 0x110a562c37d1c51) (w 0x3ca1cec445073a 0x80c02c899b00f6 0x2b141ce80e9052a 0x57c3bc819f0efe))) (q (q (w 0x1ad4435813702ba 0x180441e878d11c2 0x26943c0825d0ee2 0x18043b784eb060a) (w 0x1ee23e87770ee2 0x16402d817d11d1 0x16246b785b70556 0x1e043bf82530106)) (q (w 0x2e5c4af824f088a 0x1df40aa86b50e0a 0x19d44bd883d0c3a 0x2dc3b886011e0a) (w 0x1e0c23e87770672 0x3847398d30860b 0x10c413988df0b8e 0x294477444eb816e)))) (q (q (q (w 0x384698824f1ce6 0x2dc21882730b8e 0x257c0c28d3a8ceb 0x34e43be48df9aa2) (w 0x237c63e850d13a6 0x19d4300861d0dda 0x2dc3b8877b060a 0x15b42458ed4860b)) (q (w 0x237e2f582510406 0x16c14b80e90739 0x237c0aa8c45030a 0x1ad437d84210a1a) (w 0x20f43908a610e36 0x1e0c27588ef0f02 0x2e043bf80b70c02 0x274a46fc47d0eee))) (q (q (w 0x147430e877d0dda 0x237c33a8c7d0a1a 0x1dc403d83051702 0x18c3b686010196) (w 0x156421989b480f7 0x12942608e3d0abe 0x262c3bc815f05fe 0x362c3bc40cb8bd6)) (q (w 0x32c3bf849b1d7e 0x7843be81d90bd6 0x1c8c41081df0e56 0x32e3b786010ef6) (w 0x16ec2608bb10abd 0x1e0412e8417060b 0x187443587050196 0x76430085eb107a))))) (q (q (q (q (w 0x1dbc3ba81e10efa 0x21ac38283048197 0xc162f5883d0c3a 0x3a2a33ac25d082e) (w 0x1804591875b026e 0x147c4fe48df8f06 0x237c23f48e18bd6 0x764300830491bf)) (q (w 0x1e0420b81e10efa 0x237c3c0825d060b 0x1db4065876f0eea 0x14741c68cb691bf) (w 0x1cac06588df1c66 0x7840ec87710efa 0x32e3b6807b03be 0xddc28689951029))) (q (q (w 0x7642f5855f0ab2 0x237e300861d0e1e 0xa4a4c5c15f19f5 0x17ac2ac81af16c2) (w 0x269620b85ba932b 0x19d24dac60104ba 0x24b42e546758c02 0x10cc46482ff13fb)) (q (w 0x86c7538e3d0ef2 0x23443918ef91042 0x29863ba85eb04e6 0x180416982cd11c9) (w 0x35440d785589647 0x25d42dd877f0982 0x105c30e87051646 0x18042f58a610f02)))) (q (q (q (w 0x7843be877503b2 0x29863c181df0e56 0x3a6c4908af11abd 0x2d2c46885c71df2) (w 0x2c8c1824af184e6 0x11fc5788781060b 0x1e0c5308b8111c2 0x1dd43b8877d0e56)) (q (w 0x29860ef81e103b2 0x3b942e383e301c1 0x1ea578c2731696 0x2dbc065876d14c2) (w 0x2cd2065c07b0eda 0x15741bb88151d0a 0x80c0c284f10a1a 0x11140748295052e))) (q (q (w 0x1c8c35a86690dba 0x18042f5883d0bd2 0x1ddc3bd833903b2 0x2822530c47d0ede) (w 0x57c251848b0a42 0x13042f584d70ef2 0x1de259ac7231042 0x2fec0cf86391bde)) (q (w 0x16dc47785930efe 0x208459a878104ba 0x187439184c10e0a 0x298427388e111be) (w 0x1df40ec86010f06 0x11f40ef872b03c2 0x1df40ec8adb0ede 0x11f40ef872b03c2)))))) (q (q (q (q (q (w 0x23bc6e7877e94c3 0x1c141cb85b70b0e 0x1874591897b0982 0x1e043c1860111be) (w 0x16dc5c08d4495b7 0x2b6c26087050ef6 0x1e0446f861d1646 0x2984362878309d6)) (q (w 0x11f43b8877d0eee 0x1ec0ec81e10196 0x18c3b686010bd6 0x32e15d875a80f7) (w 0x18043ad813713e1 0x298614e82bb0f06 0x3ad4065c1370195 0x2b6e14e860114c2))) (q (q (w 0x1d6c09b86011cd5 0x1db414e8adb057e 0x1ea56dc07b0ee2 0x4dc73b4a6194c2) (w 0x1dd415d87810eb6 0x1ec15e807b14c2 0x32c4724a618ee2 0x180427587830f02)) (q (w 0x29843b882bd053a 0x1ee56d807b00c6 0x44252864d07e1 0x95430586030156) (w 0x31141e7818704b2 0x1c8c410883d0d4e 0x1804151815f1b8a 0x13ae04e80e08197)))) (q (q (q (w 0x15c404183a101e9 0x1dfc247820f1c2e 0x182c37786390c4a 0x96412a87790ef6) (w 0x32c0c281870312 0xa8c3b78e23079e 0x1c8437d861d0e1e 0x2cbc23f40cb8c02)) (q (w 0x38f4179809d0256 0x78409e877d009e 0x17ac1e782d703b2 0x18042f486850546) (w 0x32c16989f0830f 0x1dd4300818704a6 0x61e08787830546 0x7640f086750ef9))) (q (q (w 0x1e0412e83cf0c4b 0x1e0c3b78775030e 0x4dc59f8eb4830f 0x1e0c15181870eb6) (w 0x1bb447541878c02 0x1304772861d0efa 0x2d2c2e385cb0b42 0x3a41078ec48ceb)) (q (w 0x2a44768877f0ef6 0x11fc09e846d1c2a 0x1bbe3b786011462 0x1a8c29585bf0aad) (w 0x94c377877d00f2 0x18042f58a510cea 0x4dc478467596de 0x2dbc33a875b0ddf))))) (q (q (q (q (w 0x201c4e946758c02 0x17942c3850d0b72 0x180423f846d0bc6 0x1de2403c41704ba) (w 0x3114245849f1b2e 0x14743bd81890cb6 0x26d42f084c10a1a 0x204c38286dd0b0e)) (q (w 0x974300861d0e46 0x201c3be84170ede 0x1dbc3ba86250ede 0xa8457646258f02) (w 0x105c312875b026e 0x61c33a878104ba 0x18c3b686010ede 0x348a0c3c07b0eea))) (q (q (w 0xe842b846258312 0x18043774675841e 0x141c74885ca8ddf 0x274c2a7850d0982) (w 0x9cc30085eb06fe 0x171c7488506900f 0x175c2ec85870a1a 0x2d2c54048eb8bd6)) (q (w 0x23c6286851f0baa 0x6140c488eb0ef5 0x17a41518273179e 0x1ec3c1861d0e1e) (w 0x1dea475c6010eda 0x2cc77649f19b5a 0x3c044f888e115e2 0x7840ef877d0e56)))) (q (q (q (w 0xa8c47588e183b2 0x9cc300878308fe 0x1db403d827f030e 0x105c54648eb80c6) (w 0x17641bc851693e3 0x6244f88a618906 0x94c1328269179e 0x21ac2f48417079e)) (q (w 0xa8c30e870f107a 0x1e0418286010f06 0xddc49743058f06 0x17ac4bb848305a6) (w 0x1874382883d10d6 0xc12497c1d90c02 0x1ec3ba876d11d6 0x1bbc3ad48eb830e))) (q (q (w 0x27c613f8b6f1dd6 0x624278836f1b4d 0x1474409877b059e 0x178c2f285870a1a) (w 0x11fc546846d0efa 0x1b744f88781082e 0x1bbc3ad86010e46 0x11b4340877c86df)) (q (w 0x6243bd847f151a 0xdbc16a8253179e 0x1e0420b86ef0eb6 0x18042f4868513e2) (w 0x784497877c86df 0x27c43c0841706de 0x1ec3ba80630eda 0x32a0c3c8eb030e)))))))))) (q (q (q (q (q (w 0x17a434282d504a6 0x13044c540cb8c02 0x1df474785590ef2 0x6c40dc80cb03c2) (w 0x1c8c410810f0bd6 0x9fc3ba829d0592 0x32e3b787830c02 0x1df41b7c1b90ab1)) (q (w 0xf3c26081d903c2 0x32c3c0825d136a 0x187438285eb0ede 0x32e30087830eea) (w 0xd0402784671dc9 0x1df4478850708aa 0x6140c4877b100e 0x17ac3fe8bcf027a))) (q (q (w 0x187438786ed0bd2 0x1ec3c180630eda 0x11fc47082730c02 0x1804065830504e6) (w 0xa743ba80630eda 0x61c03d827f0592 0x1bbc163875a8197 0x1ec0c3830596de)) (q (w 0x2b8a065c76d0196 0x313462341878bd6 0x38bc2be4681841e 0x2a6423a48078af6) (w 0x17842f28abd07be 0x24743bd48e18bd6 0x22cc470850d0a3a 0x7840ef877d0e56)))) (q (q (q (w 0x16d2459c77703b2 0x32b41d58781083a 0x2324246849f0d42 0x2bec04187790c22) (w 0x161c54c897b088a 0x5542f085e50916 0x16402d850d09e6 0x62448e8339188a)) (q (w 0x20f435a85eb0ef6 0x1c8c36e861d0e0a 0x1a860fe8a6c8757 0x2822470c5eb1c0e) (w 0x161c238856d0916 0x274c28685e10bca 0x1dfc10788e10efa 0x17ac62a876f13ee))) (q (q (w 0x238623e827f0c02 0x17945368ac11531 0x168a475c5eb0a3a 0x130c2f08779033e) (w 0xdfc4e9854f0a1a 0x23843c088eb0efa 0x22cc377875b0756 0x187437683e7060a)) (q (w 0x1c8437d87230dba 0xc16300847d0eee 0x1594101848b0b05 0x25ec22b84f3072e) (w 0x1c8c36e81890672 0x2cd43b743ab8b0e 0x23322b2c47d18aa 0x1594477877f033e))))) (q (q (q (w 0x1cac46f855d0716 0x7640f081df0efa 0x1764286827f0bd6 0xeac3bd861d0e1e) (w 0x1ddc3c182a314c6 0x29820cfc60108fa 0x2b142d88269163e 0x94c118888f0f02)) (q (w 0x161c1d5819f079e 0xc143c182a314c6 0x187443586850e1e 0x11f43bb883d0bd2) (w 0x18c3b686010196 0x17ac5a4406380f6 0x15d42f0407b89ae 0x6e428240cb8526))) (q (w 0x18e0318772833f 0x1182136c66b04d9 0x10c45cd4305872e 0x1fc310407b80f6) (w 0x1d5c3f107da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(49,122608432824473),(60,16980517073),(61,75264524642109967832563865),(67,15828864731088716824602),(76,47189399185387287729603570768208437274),(96,117659959230615),(97,9335146994218279608473),(101,76473524271219437389439146),(105,14967070806),(117,1121528813870317752),(121,2139948428184489377798),(130,914332989407846546),(132,119859250954395),(133,3383607),(137,1116992773347090489),(138,94018647244934),(154,10469253137),(158,9664208929),(168,174243515532930815350438074963846827999279),(169,27112407080),(173,13208413748962376736809),(178,10847144907794660253719),(179,747804643539490373091471999016),(195,1062978719844131005),(198,13355924648406880313355),(200,3910943956098701656074),(207,1071985919098593450),(241,79172420902959),(242,96718788228417418722279441),(245,4132304886632685043728),(266,36272091640008663909163026),(279,68727597170713),(310,4427506839406015479832),(345,4575067281746565595164),(375,36271058496239748084465688),(384,188022394642439),(386,990912328102002771),(389,981896331680506002),(410,3357685765020355543046),(415,9187577560622870315190),(422,8634076146023963771018),(425,576510785250131994),(428,4612046342135665262624),(439,1085498367650799792),(445,1657393389933232205),(449,13577380161131920097297),(457,16107839632),(458,35737886392352),(461,792721505884709000),(462,12765664862996768440326),(467,936828446482432033),(468,916177787583101432530488442964),(469,846777586449280380360647065606),(470,6937411062853300212682059015684176),(472,999917329071677587),(525,113643749955257344492765209),(531,8388870161),(539,136354006221005),(555,4722848401019082522671),(562,9150670557826466250928),(563,66196547657538609962229900),(571,138553297944732),(572,4722875449005528440864),(617,4427691511731091570728),(618,891425031574052344718489354278),(629,65289853400915678606860438),(638,15906463915),(651,4132561623149539917864),(659,1071985917689413802),(675,38690090848689112069111840),(676,73148535482366097423524041),(681,15906709713),(691,93696068076206599713513494),(714,15053083660431359901748),(715,7627107077052457967525339045756980),(716,921139219441970303187357696050),(721,1117027414004564156),(723,9298262511619103187123),(742,1121523865061097589),(755,1139544861982654621),(756,3539072),(769,213856219643910),(770,4612194984014522056752),(771,216055242899462),(772,3062420740409147867142),(773,26038665256),(774,4206118886174890459154),(775,222652312666118),(776,224851335921670),(777,27447951400),(778,3449143),(779,3023169),(780,132506923581610),(781,3547451),(782,3383424),(783,12953518240),(786,13355924648408021164079),(789,3318043),(790,3514653),(791,14020102025498287628317),(793,26374209576),(794,26642645032),(795,26911080488),(796,3187043),(797,747746613329252432615714406440),(798,130853696299051),(799,20065976360),(802,218258695880776),(803,75264524642054431891226656),(804,164378196393990),(805,3350827),(806,101162116915287),(808,3481903),(809,3547439),(810,134704336044232),(811,3186995),(812,213310893555784),(813,13355929156955920621615),(814,8855301942176215605295),(815,1445686270402904086),(816,2434173912501107104681488659439663),(817,8590860320),(818,1139543212648317098),(820,3547447),(822,3383611),(823,3416379),(825,1711436585998639164),(826,111829881506892948957519927),(827,3350845),(828,11806479192865622130736),(830,120407060603014),(832,6369444173129812637842476311650351),(834,3547457),(835,222656742391880),(836,3099395317538511470598),(837,8389328928),(838,8389263392),(839,4132561623150076985416),(840,224306009833544),(841,6309362990589510287407),(842,626472924476854018960980017339),(843,3383631),(844,3481935),(845,3514703),(846,1121502422638190768),(847,3187027),(848,16174686382),(849,139104597450940),(850,3449175),(851,3514711),(852,562985691509047338),(853,4722848401019082498074),(854,129207582982319),(855,3383643),(856,3416411),(858,3514715),(860,16913465473),(865,111225898316026438285271081),(866,139104396099760),(868,12322906983029065572432),(869,1000367381845531653392973578280),(871,3449191),(872,1616823056242884630),(874,1139544861982597307),(876,3383659),(877,3416427),(878,3481963),(883,576493741612089370),(885,9150670558927454339272),(887,35738087718941),(889,4722929494952654798896),(890,563012083009781840),(891,8966117539351138853014),(892,3416435),(893,3449203),(895,62476312257366017395436919340032163912),(897,11585118278274758623261),(899,4722911475605067726880),(900,7084252354570109820987),(901,837771247530205330),(902,37783396497502685851615297),(904,70377133670460),(905,1139516820946133145),(909,70377133736044),(910,8043356940117492817942),(911,35737819283481),(912,3440768),(913,3473536),(914,576517383058546710),(915,126455515504777),(918,109412398870107956040917039),(922,7895855050621090185248),(933,136353804386393),(962,4722884455657577693222),(963,183626025746502),(965,936845491194396808),(966,4722911454162376327200),(967,9150639005139001606187),(997,9335142502711602667702),(1019,1094495120471548102),(1020,14832836817),(1021,1117019161626460249),(1022,576496490458251296),(1023,1117024659184681049),(1024,56523849684403634083422290),(1025,3449209),(1026,3088705),(1027,1099011914909302966),(1028,130854837149866),(1029,119311441690777),(1030,4464621029224211546137),(1031,38690090862199911957856288),(1032,13872496542763753201752),(1033,576527280542253112),(1034,8590589984),(1035,2891904),(1036,70374650413088),(1037,16107307089),(1038,1004405532986228875),(1039,378344154973241384),(1040,3481959),(1041,576510785049026589),(1042,576527279736946744),(1043,544999334170386520),(1044,100617260548153),(1045,119311240405195),(1046,576522881690370096),(1047,71334740879533037279838348),(1048,13023977843319485694008),(1049,4575283480919106224200),(1050,129205167055014),(1051,11142297321521979711530),(1052,828762948495417479),(1053,96718788444595699400957984),(1054,3506304),(1055,2547840),(1056,8855139778499468304443),(1057,1585329197147168785),(1058,8191322754810400415879),(1059,576527278596030496),(1060,124523824041323385426673696),(1061,1094477525801844870),(1062,4206100871776380977170),(1063,11437526296992653131814),(1064,96718788228419618752167965),(1065,14020088512500382261301),(1066,13577348635934796931113),(1067,999917328803635350),(1068,1085498367919587503),(1069,16174669994),(1070,16175161519),(1071,16980541611),(1072,1139543212648366288),(1073,1121523864993988761),(1074,1139547611231568050),(1075,3121505),(1076,1139513522008596634),(1077,3514721),(1078,100615582834826),(1079,508942496047685664),(1080,1572993),(1081,2892123),(1082,707150362641645626),(1083,842259452384133254),(1084,102814874558598),(1085,127005875364010),(1086,139102986444960),(1087,8781690611216795689130),(1088,130853696299147),(1089,139101174358176),(1090,1040432131183337622),(1091,139103053766856),(1092,16643727447),(1093,2892119),(1094,3416445),(1096,1121496924475826326),(1097,7121294494496553648182),(1098,1139547611231617208),(1099,106115422945458),(1100,1139516821147631770),(1101,103366643826827),(1102,396352505363431456),(1103,8191340775807120490643),(1104,1062978718233223343),(1105,1085473625686343855),(1106,1139547611231699122),(1107,1094504467595583658),(1108,1071983717189550255),(1109,136352327803005),(1110,1139547611231748312),(1111,15637422182),(1112,2031745),(1114,16644571265),(1115,136351656714294),(1116,132504104698016),(1117,139104395731104),(1118,65893910491366068329742475),(1119,15503966383),(1120,1134992872366907451),(1121,562985690770702365),(1122,13208413754460270542886),(1123,128650578813027),(1124,133056611278947),(1125,136354877939814),(1126,9150670558927857172656),(1127,16644964481),(1128,842274297670213779),(1129,8892402621749917253808),(1130,3481969),(1131,130857655943357),(1132,37783101309035418944249882),(1133,96718788228417968880746513),(1134,6494024117452704669832),(1137,130854434504879),(1138,4722929499347882573856),(1139,16040878255),(1140,234209172063862790),(1142,1693419988129865753),(1143,138555109056627),(1145,9150639008432972570679),(1146,13651153631026661179442),(1147,1116976274834137143),(1148,11437445227251558113302),(1149,13208332681418425950255),(1150,9335052420824927109274),(1151,9335169527061367455956),(1152,1071985919098314891),(1153,13577380161131920089105),(1154,9187564043226314096814),(1155,61484137663793644405439341881795108962),(1156,130853628108839),(1157,6490997537324055928353631408422944),(1158,1139544862318485724),(1159,105561236906039),(1160,136355885498585),(1161,130857789939882),(1162,1071959527598186666),(1163,15973458095),(1164,1139541563447935151),(1165,11585073225236054728730),(1166,13355929156955450859567),(1167,9335174030111037423801),(1168,1103514963975757970),(1169,1950091627960090666),(1170,1085497268072218825),(1171,11437445227251558137903),(1172,1116978479696125980),(1173,34457559077345613054541842),(1174,1612416766616289350),(1176,1139544860908855483),(1177,1711436585461702716),(1178,1116998270905163831),(1179,1094495120404332698),(1180,13577366650333239574576),(1181,121510599164104),(1182,1071953480082743435),(1183,8191327264455261339783),(1184,74962293218737005958660296),(1185,100615380688935),(1186,121510196502728),(1187,9298280542513307295960),(1188,8634112159971199967296),(1189,1121497470875869232),(1190,136903694032953),(1191,9187577558973267247304),(1192,1914089222441615402),(1193,8486326530506415587462),(1194,106115221422129),(1195,2176963526717463412742),(1196,136355885326525),(1197,9150454358654328242328),(1198,69955552220664109067963232467118645286),(1199,1094477526070509718),(1200,1094477526070542490),(1201,106115422830746),(1202,139104060383445),(1203,16913006721),(1204,119311374540934),(1205,133605831188693),(1206,995408229403074696),(1207,118209782145162),(1208,999919527894032538),(1209,1094498968359362743),(1210,563016481593032760),(1211,8590655520),(1212,70374851756058),(1213,70375925571666),(1214,68725584314442),(1215,1099011915513651410),(1216,8634076146574324023500),(1217,16980541660),(1218,11806479192865420607517),(1219,13356005721448725102666),(1220,9187564047074940551344),(1221,13208337187767973240879),(1222,869298094524833945),(1223,132507124957392),(1224,8892402627797231239344),(1225,1099011914909311159),(1226,599235825355049490743731601584),(1227,10201538649),(1228,616566079173800141666003640499),(1229,576491542320398358),(1230,202317723697256),(1231,8966176068551893532811),(1232,1585337445699362848),(1233,1585337445699026969),(1234,13872528070709319753784),(1235,3408000),(1236,576529479565672508),(1237,134704335896755),(1238,130857656139978),(1239,69521204589670402100478086),(1240,869297544769020057),(1241,4612172442925231702041),(1242,13872496536164938293303),(1243,1049465171041706154),(1244,11438017184404234190895),(1245,9150670558927857172625),(1246,576493191252230170),(1247,38690238310039066073366557),(1248,4722911466257004249113),(1249,999917878962176135),(1250,5906112537),(1251,2842752),(1252,508966138500808784),(1253,136348032491552),(1254,8486502191785355919560),(1255,8486502191235264479321),(1256,109413756493959),(1257,13577380161132188672047),(1258,1035929081647349934),(1259,16175161566),(1260,13208413754460270772294),(1261,576509136654188614),(1262,1094498966614499475),(1263,15772475614),(1264,4612208498113818460240),(1265,8781695141208057888968),(1266,74962256325246109491986630),(1267,1121530463808970968),(1268,8590655568),(1269,1139547611231781084),(1270,75264598406563314047271062),(1271,9298280542513844240568),(1273,76473745663681218024734920),(1274,8892402621749313249456),(1276,9298276039463033012434),(1277,14630608971),(1278,108208048306936699987705926),(1279,1121530461929537689),(1280,8191340772507713495179),(1281,74962293209729256948105416),(1282,1585335794150318160),(1283,1139544312226996437),(1284,8781713157805590659276),(1285,6493907012866672689184),(1286,1085498367919128681),(1287,9003105606939157643476),(1288,1504264404861640778),(1289,98416425255046),(1290,132507124957359),(1291,1121528814205984976),(1292,1612380482799722594),(1293,96718234826095207838384153),(1294,101167352135815),(1295,1121530462130938039),(1296,116560246309013),(1297,4464585000429071990836),(1298,1035943925054292115),(1299,981878737481195666),(1300,65893393987040003142942866),(1301,133603213631642),(1302,12550815898),(1303,14161502355),(1304,4722875425365424463904),(1305,168776242905094),(1306,626472622171621152804904214728),(1307,133605831123122),(1308,16175128798),(1309,8523418201229513908434),(1310,139104933011676),(1311,9187573055923462799573),(1312,106114684551325),(1313,119861331779735),(1314,9298276039462093471922),(1315,133597307232307),(1316,1040432681274515591),(1317,576496490189815840),(1318,1032515441575166157706720935962),(1319,134156726722611),(1320,16980222109),(1321,9150449852305653301398),(1322,576529479364337724),(1323,133605830836307),(1324,136905372786896),(1325,1139540462862344379),(1326,999920078252826651),(1327,8966117537150907105427),(1329,70377133735996),(1330,106115489857593),(1331,576496490458316832),(1332,1085498367852282032),(1333,576523980329639962),(1334,1425552),(1335,4132543606551738744872),(1336,37783101318056363772248104),(1337,13577600845760602898512),(1338,106115422879904),(1339,132504104689824),(1340,1657393389933256808),(1341,8597218688323234226386),(1342,1139547609688015048),(1343,9335174027361318961352),(1345,562985691509030944),(1346,1121523865061171383),(1347,103366642786331),(1348,869298094457725081),(1349,999917328870326343),(1350,925784),(1351,235853834813520),(1352,139103993299101),(1353,396352505296322589),(1354,1085498367919390909),(1355,190222692999250),(1356,139103053611165),(1357,116007067541595),(1358,24495161384),(1359,1085496717779533969),(1360,576529479901274220),(1361,113652604392412726822567977),(1362,5030631864864080928439485368787144),(1363,14020088512500852465771),(1364,999917878962077779),(1365,124829782202474913925390410),(1366,73148203422957272563351750),(1367,1085494518957662409),(1368,1666456664482406450),(1369,222664862629960),(1370,1085473625686147217),(1371,9187550532427432255689),(1372,8781713157805590659273),(1373,1085498367919333575),(1374,1085498367919333552),(1375,8892402627796627103889),(1377,1085497268139327633),(1378,193522637414473),(1379,213856823689222),(1380,139101174431919),(1381,1071962826535731375),(1382,797207507151323168),(1383,106113610784913),(1384,1139544311555875029),(1385,8191327264457341984921),(1386,111834567592453638510764082),(1387,15090940898555117887506),(1388,132506654998729),(1390,869298093920854161),(1391,15973703895),(1392,7674768884197953249416),(1394,1121530463808970936),(1395,139104597409985),(1396,8523395679932775022793),(1397,4722929496600647008288),(1399,9298276039463033086162),(1401,534854176828931903333271257224),(1402,1089973376754573478),(1403,1094505567107211466),(1404,133606435250378),(1405,1071983720075436198),(1406,1139516821147566234),(1407,986391685037965469),(1408,8966180598543021744346),(1409,8523395679932774531207),(1410,76473450479736795956920521),(1411,1139543212648243404),(1412,1396214294534086678),(1413,5132051340522759500811255714250940),(1414,846779546028187787),(1415,1058449279075721355),(1416,118207768879242),(1417,63475173277808086433841299),(1418,73148203431966121018425546),(1419,96718677800186443045756969),(1420,15772401839),(1421,1540287703315832914),(1422,70376328200224),(1424,1135039056150757441),(1426,129205569806490),(1427,1666466566462398514),(1428,1666447872617250931),(1429,70730351792736861997449354),(1430,1094477526137757831),(1431,121510733349021),(1432,1121502422705299632),(1433,936852638154358929),(1435,8781695141208057626798),(1436,8929061901822569136274),(1437,136905573728345),(1438,136905572950073),(1440,11806749443478283223072),(1441,9187564047073665482928),(1442,136903762043084),(1443,66524816048153),(1445,136903761952921),(1446,136902150955161),(1447,1121502421899804825),(1448,76171514204273961841959128),(1449,23623245856),(1450,1121523865061171353),(1451,96718788498638895130804256),(1452,576949881964397217394233630870),(1453,11806479192865622065184),(1454,1139540462862344349),(1455,139103993299131),(1457,1089974476467519658),(1458,1090000867967975594),(1459,576524531696156754),(1460,4722888963655520280658),(1461,1071983718195601507),(1462,842273746773524627),(1464,1139543212648317146),(1466,1062978719843696715),(1468,4722884453457749278807),(1469,3039360),(1470,1085498363892047953),(1471,129205234262194),(1472,1094503914685292727),(1473,1094498968963268755),(1474,9335174031210750632136),(1475,9335174031209609765079),(1476,1396214294534086694),(1477,2974049),(1478,1094478076094898330),(1479,1842040971433844776),(1480,106115422945456),(1481,8966153550553824026798),(1482,819738705199775883),(1484,139104597401788),(1486,70374582911001),(1487,8191340768109532520602),(1488,995415378108162204),(1489,1842034374364004401),(1490,139104597278913),(1491,777460801270952862130995806248),(1492,7464543302034975121872213387386988),(1493,1121502422705299616),(1494,36272091640008665385730100),(1495,121510599155912),(1497,106115489857681),(1498,7707632599821051413454918787891272),(1499,8966117537701804040339),(1500,1121529913046376658),(1501,1121529913046393045),(1502,37783101309051364077600800),(1503,1089990971155439762),(1504,74962256325246109492125894),(1505,15200693644017212915800),(1506,9335169527061703000269),(1507,62476312257366017026308366587310440476),(1508,576522881690107936),(1509,12618090910408166268950),(1510,8965964399367460831366),(1512,139104060408001),(1513,9335174031760506552529),(1514,576493741612023834),(1515,72846562326917117336223944),(1516,819746951604134034),(1517,1139543212446843073),(1518,139104597016753),(1519,138554908754137),(1520,9298280542513307263160),(1521,1612413472376422503),(1522,37783396502006285545832488),(1523,1558295504352665629),(1524,130857655730351),(1525,1585335795894714385),(1526,3910970980995000762378),(1527,846779546028163211),(1528,1116992769119141913),(1529,37783396483989687744757812),(1530,9150454358104572559512),(1531,11806479223652350337056),(1532,14020966716623857033248),(1533,1747432393037717551),(1534,986391685037899933),(1535,133605831155925),(1536,132502896590993),(1537,4612046342135665254417),(1538,1094503917571219669),(1539,981904030141407378),(1540,15973343398),(1541,1085498363825406097),(1542,106115489988641),(1543,8670987650769452613770),(1544,1094478076094660755),(1545,8117414157133615882380),(1546,16980345009),(1547,940940820051944595641477177424),(1548,896342341883292443312474710090),(1549,103366643761299),(1550,990879889489084564),(1551,94905289007702009469853725),(1552,264934886324505957350729015302),(1553,100615582834774),(1554,130857789948079),(1555,1117025214578606255),(1556,76473450479737343095160976),(1557,1071985915743035531),(1558,6899906535768877908119),(1559,8966135548799832473746),(1560,8486502191235264069766),(1561,1094498968963571890),(1562,73450582456316567458594962),(1563,132502963740842),(1564,71939609680754869359984774),(1565,65288783381671362860073107),(1566,599232499111764944048062873734),(1567,3800263492205931544586),(1568,9335151499467107565724),(1569,111829918476942290041921591),(1570,576487143736950822),(1571,11437499272096421175334),(1572,132504104689848),(1573,1049460773398061206),(1575,134706416558269),(1576,4908892835657731691631724427624587),(1577,11585118260682304167978),(1579,8634058074443668545626),(1580,114852675792886373922201660),(1581,13651113095330943262770),(1582,9335174031210079281335),(1583,2140029501773875068934),(1584,9335174031210683580598),(1585,15772475506),(1586,131951059927087),(1587,1179695),(1588,936845488912662575),(1589,9335174031211019157688),(1590,1062978719843958971),(1591,10469515297),(1592,11437765008663691845682),(1593,819751900950118534),(1594,14966825135),(1595,133055739748507),(1596,1071957328373563527),(1597,9335169523210190807223),(1598,1139547061408858300),(1599,824256600088977543),(1600,1135043461848514738),(1601,1085464278964977830),(1602,4722911482202137493536),(1603,1116998273120755879),(1604,8781690634858845749382),(1605,1035945574924869696),(1606,1139543759182545066),(1607,995415378779332754),(1609,1139547061341700271),(1610,1044952773643403353),(1611,139103993348271),(1612,1117012564556595289),(1613,594282553597862061690189906060),(1614,513466439257456680),(1615,1504261105521393734),(1616,73450730043779953600913542),(1617,968374537145409671),(1618,1089998668676251814),(1619,119856431841327),(1620,8929278042715825545322),(1621,16175194339),(1622,1139547611231781052),(1623,8781708649256550097071),(1624,128651249983597),(1625,67103352950441142543122578),(1626,1071983716719779975),(1627,1139540462124204220),(1629,129205167063215),(1630,130307900006575),(1631,132506923581615),(1632,1121530463741853880),(1633,1711436585663078508),(1634,8191345281055142944907),(1635,105560699969583),(1636,117112015749264),(1637,130307094601894),(1638,111225898316026438285582384),(1639,65289410570967669760229521),(1640,1139531664621789362),(1641,1139516821147680944),(1642,42041805158762564794876510475153440924),(1643,1121528814205984944),(1644,190222692999194),(1645,16175194256),(1646,71939683490265104851001514),(1647,132505379938449),(1648,4908912643605202259445476209877192),(1649,6936818041062713122950),(1650,1053911039865585744),(1651,1094503917571219657),(1652,869297544769044637),(1653,1121502422637977753),(1654,1585337445162614816),(1655,12886081569),(1656,129204428857483),(1657,103915661418662),(1658,13208386729564038815782),(1659,9150454358654328373400),(1660,16175055023),(1662,130853696299047),(1663,119860794843274),(1664,8486502191231237406803),(1665,69521425955105635021537414),(1666,74962293209700666021634215),(1667,563012083009421344),(1668,75264635363083714307678358),(1669,1094498966211616915),(1670,864776894657339417),(1671,9150666055327894225062),(1672,1071962825998852256),(1674,9298276032309361516649),(1675,1085481870144282769),(1676,824254950284607626),(1677,9150675058121249792105),(1678,1035925232819159104),(1679,1558304301049856026),(1680,9298249001915302977622),(1681,1630361895557619754),(1682,16174768303),(1683,981870491076845706),(1684,128103306305670),(1685,846779546565058707),(1686,1121528811319943351),(1687,846779546229465235),(1688,968375087236792473),(1689,100615448084504),(1690,9298276039463032807607),(1691,139104395952285),(1692,1139547061408899260),(1694,869297544836341935),(1695,106115422945455),(1696,138554908754131),(1697,9298249016208954138736),(1699,8043694750228364476572),(1700,113643749955257346237980728),(1701,1099011914909573335),(1702,8966117539351138852999),(1703,102815746990234),(1704,1094478076094898346),(1705,34155253799430815851380785),(1706,130854434496678),(1707,1071957328440713351),(1708,8191349782456284315798),(1709,70730720759141332610760839),(1710,1139547609755197624),(1712,136903225057464),(1713,1058470170803429546),(1714,118209782145048),(1715,1139547061408465073),(1716,1071985919098495146),(1717,968375087236792467),(1718,7121285486749288890539),(1719,68727597850684),(1720,73448811159008440851333146),(1721,108207790133549827401506854),(1722,70376865062944),(1723,72846562218805981629882428),(1724,16309346410),(1725,15503081578),(1726,1135044011537268920),(1727,11437499272096421175318),(1728,1004423126850265222),(1729,1094495120404078731),(1730,9187577545776577298584),(1731,1099011912291991699),(1732,103366643802259),(1734,139104395731128),(1735,1139547611231748280),(1736,36271907132035531643879464),(1737,102264245534767),(1738,1085484072456224913),(1740,1139516821147631786),(1741,16175194158),(1742,106113677893679),(1743,139104932995265),(1744,8120827936),(1745,70376864612377),(1746,8120434713),(1747,66526359715872),(1748,85768014356507),(1749,1630433370859986986),(1752,9150620988537844391975),(1753,1085495069049110694),(1754,1094495120403939478),(1755,1094502817254269129),(1756,1094495120404390089),(1757,28455182449),(1758,747731501535123798469728419846),(1759,1360181098931675174),(1760,1071960626908446886),(1761,11437247068317056942099),(1763,222109201014823),(1764,869298093920878737),(1765,1094478076094898315),(1766,1094480824873967755),(1767,1099011913835569335),(1768,8191327264458147258515),(1769,1067480120246591663),(1770,130306087846033),(1771,2535600817311252333751843924017170),(1772,91284894117785883143168038),(1773,14020088508102268690491),(1774,563012083009462331),(1775,8781708649257690808459),(1776,837770698042949747),(1777,4612231018310575874088),(1778,767593855648708609928449155122),(1779,224858248519735),(1780,1071959527598186635),(1781,842259452384067718),(1782,34457559077345613054541851),(1784,1914089222441812010),(1785,1711471770639147115),(1786,4612203994514123972650),(1787,130853629149233),(1788,68727261896763),(1789,8966135553199758000274),(1790,8590196753),(1791,106114617417881),(1792,27649777696),(1793,70376327741457),(1794,96768768688167),(1795,9335137999661731020957),(1796,34155253821948813988233265),(1797,76473450484240945608360112),(1798,35738154827808),(1799,139104597278877),(1800,8744747586220979339412),(1801,66498926925102680015872140),(1802,1139547611231649980),(1803,4722884429816101527578),(1804,7707632599820903830494030009606216),(1805,97311141593120),(1806,202326045237352),(1807,13872496542763753201720),(1808,4612194960923368480800),(1810,8154397742013869195409),(1811,11437526291494759424041),(1813,7504798598752878648182125481050152),(1814,9335174031210683621558),(1816,1139544311153205436),(1817,1139543212648169648),(1818,130853629116561),(1819,1071986469458493615),(1820,411080042828682736618591814021070752727050),(1821,130857655943345),(1823,11585037196439035723823),(1824,97311141625888),(1825,797205857883873312),(1826,1121465031054549024),(1827,13651108587333000773682),(1828,8781704146205403381935),(1830,9335137999664952344752),(1831,824242854582894726),(1832,9335174031207529119901),(1833,1139547061408899243),(1834,76473450493255292762325163),(1835,4575296993366718709800),(1836,1639378441600868427),(1837,8892402627246401388689),(1838,4722911480553876881456),(1839,1121523314298642585),(1840,576519582752784426),(1841,886401340035455312855132602406),(1842,344407132515148118647215148768832901570774),(1843,71939203622680774355091596),(1844,34456525915544701164929030),(1846,103366643802266),(1847,7160314584410144628837166914854944),(1848,102815746990219),(1849,134702188167317),(1850,130854434496657),(1852,1585403424383369248),(1853,995398333932773533),(1854,130853629149329),(1856,15906332826),(1857,130853696225326),(1858,15972311079),(1859,1842007985816403997),(1860,227056332529690),(1862,13208332681419566800943),(1863,136905372786877),(1865,1121528814340046993),(1866,1071985917689413819),(1867,106115422945434),(1868,12953460782),(1870,4722659247634904252433),(1871,9187577548526832779416),(1872,83568722632727),(1873,576524531696025650),(1874,132506923581627),(1876,105562780467247),(1877,76473745663672971553325268),(1879,139100771729547),(1880,9335137985368885264541),(1882,9150404786065225777184),(1883,806214706070511642),(1884,1612413468081176614),(1885,139103993028762),(1887,38689869460746877603864623),(1888,131951060058144),(1889,139104395952315),(1890,4722848400468722704410),(1891,6490985146439458115534816635379744),(1892,1053928080819183644),(1893,102814874550411),(1894,103366643630219),(1895,139100771532939),(1896,9335043381186522202257),(1897,119857237680263),(1899,76473229064760865743675530),(1901,851277644942549024),(1902,842261101785858196),(1903,119859250946183),(1904,1062946280492335165),(1905,9187564034979037544632),(1907,39216688545572550453213186462837874828),(1911,12550643851),(1912,4665494015986939928317479913848982),(1913,1139544312159625399),(1914,1139547611231772829),(1915,4464621008333423632416),(1917,601707171445247327774319198361),(1919,7674566196924947456136),(1921,623997043402050974995499638963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568941,get4 s2568941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319a1e7c50f13c1 0x15961718461828e 0x11842c1c2c305c5 0x33d2310c76d00c6) (w 0xe04395466b82be 0x22ce2fe877c911f 0x1dc246fc1ff18cd 0x1dbc470c15f188e)) (q (w 0x1c8430a877f0ef2 0xae43e58c7c91d7 0x1fc433087ac8f97 0xb0c69c46618fce) (w 0x232c2fc866091e3 0x1f2c47588b70bfa 0x18c310825304ea 0x3a343ba46218eda))) (q (q (w 0x123425184c110c6 0x1c84367815f0ef6 0x1d8a330c77f0ede 0x115c14e82a7131a) (w 0x1f643ee87e1041e 0x15c23e5c7a70f2e 0x83c4de84f3087e 0x1b6c39086fb0312)) (q (w 0x30842b648b7934e 0x95c2d7839d09e6 0x22dc3d683030672 0x269c36d86b10df6) (w 0x128c0c18785062a 0x57c39086cf091a 0x83c477856c873b 0x22de39086fb0b5f)))) (q (q (q (w 0x22dc3d28ebf01a5 0x1dbc3bd848d073a 0x1f2c33088eb0efe 0xe765f08b5481a7) (w 0x1b3c0af8cf50ef5 0x1dfc3bc876f0e42 0xe763b6839d0982 0x13cc074818512c5)) (q (w 0x1b6c3588339088a 0x1dda330c48d134e 0x3afc3e5c77508fa 0x80c44b46618cc2) (w 0x1e743cf85890ada 0x1bec1ce848d0cc2 0x1884069877b0e42 0x1dfc3bc876d00c6))) (q (q (w 0xb940d48b6281a7 0x23ac330877a873b 0x18c3b680d304a6 0x130c4ca879a8cc3) (w 0x2d8c2db81a90982 0x1e743cf88930b12 0x23ac13f86210cc2 0x18c069825304ea)) (q (w 0x1de43b6861d0e0a 0x17cc3c140d38efe 0x34e31080d30cc3 0xb94310c1f918cd) (w 0x115c14e85649127 0x34e46874565841e 0x9d414e8c4702aa 0x83c2b2845704a6))))) (q (q (q (q (w 0x34c24d85eb0ee2 0x1c8430a80630ef6 0x16da45bc76f0eda 0x2cdc260878111de) (w 0x17ac2b2825304ea 0x1dc430e87050eda 0x34c45b877b00c6 0xe722b2c76f0936)) (q (w 0x15942308063056a 0xe763bf80630eda 0x17f44588d9f0ef9 0x1fba2b2c063073a) (w 0x17cc2fe86b900f6 0xe74069849b0aca 0x1f8c6a487e680f7 0x237c17340d38fb2))) (q (q (w 0x15961dd840a873b 0x18c44982c300c5 0x1db403184610eda 0x78e0f1877c916f) (w 0x29b2465c14705c9 0x23ae5a788df83fe 0x1fd43b48c1f0fa9 0x382497c7ad0fce)) (q (w 0x1db24c6c40107ea 0x24ba1cec063073a 0x269c382866f0b6e 0x30e46c0892f8c3a) (w 0x201c1108587000a 0x94c3b685eb1902 0x27860588220932b 0x104454d857f0816)))) (q (q (q (w 0x161c24187770ef6 0x94c30e892f0d76 0x26943c0492f88fe 0x11f43ba861d0e0a) (w 0x13044ca84ab125e 0x15742ac8abd06ee 0xb9416081b9119a 0x23ac1ce825303f6)) (q (w 0x1ec3b680630bd6 0x1db40318461116e 0x23ae0fd8b4e873b 0x18c1ce86b908c2) (w 0xdb21cec8b70eda 0x2d3a030c06900c2 0x18c13a82e30362 0x17f42f987ee80d3))) (q (q (w 0x1df43968782925f 0x269c36d877b0ee2 0x201c245892f0eda 0xbd41c78070932b) (w 0x6dc4ca85a905e6 0x29b40fc8a6d05ca 0xe74034807b00c6 0x1db40318461116e)) (q (w 0x18c3108a7480d3 0x18c23080690eda 0x2bcc69840698eda 0x624491407b816e) (w 0x4d4395439d8d8e 0x22de49c8782826b 0x9bc491c1470c3d 0x1db4633806300d2)))))) (q (q (q (q (q (w 0x118430f806280d3 0x30a230fc0630eda 0x22ec0a382dd1caa 0x1dfa4cac5eb0a3a) (w 0x12543c187811ade 0x14840d58619119a 0xb9414e85eb04ea 0x1db4633814703fe)) (q (w 0x18c034861f132a 0xd6c014838e8c3f 0x235c0db807100d6 0x1a42f5814705ca) (w 0x188453680630c3e 0x393a031c0630eda 0x2eca034c24b143a 0x17f4632461f856a))) (q (q (w 0x1d4c09d87b88c43 0x269609d8742932b 0xb8c4f8c1f90291 0x1d6a50ec2e113ef) (w 0x522530c7430262 0x2a0617182e103fe 0x1f6a560c1f905c1 0x1d2c4bb4adb85fe)) (q (w 0x9c46d1878095c7 0x18c50e4aed8e86 0x2bc61bf8da6943b 0xb0c50e4af38efa) (w 0x29840df806315da 0x2eca50ec1bf00c6 0x2c7e6338aed828a 0x10943d64b23858a)))) (q (q (q (w 0x28765918a1c966b 0xe0439e84250e51 0xb8a591c485090e 0x28743b94b3f9b3a) (w 0x2d2666a85e4943b 0x1fd25b0caed0e55 0x1d1a5b7c759084a 0x1a3c2ec4b35966a)) (q (w 0xc5c1bf8339079a 0x208c1a98a630e1e 0x36a4153861d102a 0x18c4948b6f166a) (w 0x9c458f8977037e 0x1d2c23e8c9886a7 0x18c1a989771047 0x1d6a1a9c271037e))) (q (q (w 0x1d0c098813916c2 0x6fc031835316c3 0x1df259fcb3f06a7 0x2cfc4f84b7396a6) (w 0x18c1a982e305c2 0x2b046334353837e 0x1d6420c87cc93e3 0x18c41184849583)) (q (w 0x208e4f88271037e 0x6ec7698d2900dd 0xddc55f855d1d02 0x2d4c24387ff03f2) (w 0x10f4591848515da 0x6fc03185eb1046 0x205c4f8827106a6 0x8be117878086a7))))) (q (q (q (q (w 0x6fc0318b6106a5 0x1f2c5ce874286a7 0x2dca3e5c1bf00c6 0x17ac24383770aba) (w 0xccc46b877a9047 0x36a414484450312 0x1aec30d86af0ee2 0x6e43e588230d8e)) (q (w 0xa742f582c10362 0xa261a982b506a6 0x18c14482c114c1 0x1ffa144c353037e) (w 0xd4e242848706fe 0x4e43a147cb902e 0x1d9a4f8c72b1047 0x2a34098c7530262))) (q (q (w 0x49c1f080a095db 0xa243b94b3f8242 0x32ac69a4289943a 0xad45c04a1d8bda) (w 0x23c66cf88f096c3 0xb0417081b30251 0x2e060a2807096ef 0x32025cbc4b5081d)) (q (w 0xd8c2394b9b892e 0x2b3e0a28ace9763 0x1faa5e7c0050449 0x1fb25f0c7ef12ea) (w 0x1f7c3f3878f1bea 0x1fb23f8c7f50fe2 0x9c44f74be197c2 0x45c2278ed2983f)))) (q (q (q (w 0x30a60df89d49843 0x10ea5ccc2c31731 0xc7e204840f063e 0x2752626c4c31049) (w 0x2f3e57a8175179e 0x296c1728c210011 0x2eae1608baa9843 0x29844118acf0e55)) (q (w 0x3246062897718ab 0x135c4ea89ab1399 0x198c3be4cb989ba 0x2a142e38cb919ab) (w 0x1dd4212878104e2 0xa2464884110832 0x2eaa65cc1bf0596 0x2984411872b028a))) (q (q (w 0x324421287811972 0x36a41434bab818a 0x92c04581149923 0x2cb415a82950526) (w 0xa745d441158436 0x22342e989330b0e 0x121436086bd11aa 0x2bc43c04ba98a1e)) (q (w 0x1e0c51c877d1752 0xb2c14489df0ef6 0x161c2e9878295e3 0x1c5c46a8a789753) (w 0x135c3be850f1752 0x1e0454285c70982 0x1dec5788411084a 0x1e0c165828913be))))))) (q (q (q (q (q (q (w 0x4b46748a6095e3 0x2eac0628af11753 0x1e046968c1e95e3 0x2ea44bb4c1f884a) (w 0x31408a8af1183e 0x28745794af19756 0x1e0412989750efe 0xb2c144878304e2)) (q (w 0x9c43c084251756 0x28760628c5515e2 0x334c0ec894b1acd 0x454478877d0572) (w 0x203a08acbab143a 0x6a42c382e5025a 0x1e0415c8d5110be 0x203e51c877d06fe))) (q (q (w 0x359c172812d1031 0x28e43be837f101e 0x24c610480f8572 0x25cc14a81a9035e) (w 0xae410d8dcd1aa2 0x23c4626877c9297 0x203c3bc84971296 0x9c43c0842518f6)) (q (w 0x2eac50e811504a6 0x25a208ac2cb0512 0x240a1fec01d07fa 0x7c0ba480f8986) (w 0x252e2878ca89207 0x1f743ec858918b1 0x1d0a4b4c7db0fc2 0x30fc6224115822a)))) (q (q (q (w 0x9bc4918c66943b 0x12344834115822a 0x160e0a38582920f 0x1c2491c50f0e35) (w 0x205c5914af183f2 0x1d4c20c87c695e7 0x2eae2c488269753 0xb92576caed12ed)) (q (w 0xb21b7c1fb06de 0xca603580710652 0x353245cc2c11171 0x6fc32e4c1f88fa) (w 0x30862998e5a8cbb 0x34ba62cc5eb1aad 0x17fc41d4c7b811a 0x22a629d88a89077))) (q (q (w 0x752654c5f71999 0x17e45624cb98bd6 0x33367778ed6958b 0x361a407c5f7101d) (w 0x17cc5314ce9843e 0x28c63008a3099f7 0x305a4dfc5f3137d 0x17e44d04c178bf2)) (q (w 0x344e2f985d69343 0x274a5e4c5fd1791 0x17ec3c649d38bfe 0x1bce2f886f28f1b) (w 0x26fa23cc5ff08f1 0xb1c70345ff826e 0x33261798cc8937f 0xf0c1e982f51655))))) (q (q (q (q (w 0x13042b04b2b869a 0x34d617f87789a5f 0x117422c821d0209 0x306c43b41058b0a) (w 0x25d468a487792c6 0xadc5fe4d3b904a 0x21544298c9c97fb 0x2362429c50f0e5a)) (q (w 0x6fc29e485581da 0x32760d482e491b3 0x1f3a6a2c2b91aa2 0x226a6c76301da) (w 0x4b45714d578432 0x360609689769abf 0x343a6c3c26f1abd 0x1e8a6c5c16b0a76))) (q (q (w 0x34ec68d47a3882e 0x1aec73c4d3b904a 0x30944664d978c3a 0x368e3b681f50a6a) (w 0x1db26d3c1ed1481 0x14e42824dad822a 0x2f8669d8be09b5f 0x3a6269dc8e71901)) (q (w 0x130c3834dc5822a 0x1eb409687ab0f4e 0x37146c382e08e0f 0x1cd620b87349b0f) (w 0x1cd43e6c4170f99 0x1cd60a3812d1b02 0x4b439a8d750f8d 0x1fb449987e68e6b)))) (q (q (q (w 0x187438787350fea 0x2c646c3829d1abe 0x22a239ac1150eda 0x7b41734d5f83da) (w 0x313468e8a409b0f 0x1d2c1658d8704a6 0x210c567873c9a3b 0x1db45308d1d0eae)) (q (w 0x1d2c30e86bb022a 0x1cea3abcae30e6a 0x1d4c09c8131159e 0x361a098cae30eae) (w 0x1cd46af813104de 0x368a098c1150eda 0x4c451c8131022a 0x4e650c82488263))) (q (q (w 0x16da39ac4c30ef1 0x1bb439a854b1296 0x1cfa39dc61d0e0a 0x1bb439d8d150706) (w 0x35cc3bc43838c3a 0x34fc6d6473b8efa 0x1cfc69e8dac8e7f 0x1d5e58c8dac8e7f)) (q (w 0x1292421c7fb1b01 0x55412380951516 0x1cea50ccaf5044a 0x130c50c824902aa) (w 0x1faa39dc7210d9e 0x1c3c4b4873b1ade 0x4e239dc29d0c3a 0x123439086cf1432)))))) (q (q (q (q (q (w 0x1fbc3f487e11a2a 0x29543f341398fe6 0xa7409c873b0fda 0x3714098873f05c2) (w 0x7e41c18c648263 0x76412981ed0eda 0x7b43f841398262 0x1d5209cc73f0272)) (q (w 0x16dc5f08589084a 0x130c5b7861d0e0a 0x4c41298be104de 0x94c5f087fb0ffe) (w 0x380a098c13104de 0x2b3c172873d025a 0x143c31787690582 0x1eb43f3861d0e1e))) (q (q (w 0x4e409887f50fda 0x37cc17041318e7e 0x143c65481d90273 0x1bb438787830ef6) (w 0x214c74c43838c3a 0x1b7438781390ac6 0x1f646dd861d11aa 0x1cfc1c187e10f4e)) (q (w 0x51c40d41318262 0x4b44bb87ff102a 0x4c60988dc505ce 0x9bc1298b350e0d) (w 0xb9414e85d88273 0x4c42878dc50272 0x10942dd41398e7e 0x1d1c09c87151006)))) (q (q (q (w 0x4c413782530e7e 0xe2439441398986 0x24a21c1c145084a 0x1bd428783830c5e) (w 0xe0c6f982e48707 0x4e430e8c4d0e1e 0x3714098826f04a6 0x109462641398986)) (q (w 0x9bc12981390ea2 0x2dbc62641398262 0x4c413782530272 0x1d8c4218a408273) (w 0x143c30e870f0c5e 0x4e43f087a70fb2 0x3714098826f0e7e 0x18bc3b441318efa))) (q (q (w 0x1fd40968bea8273 0x31121c1cacf0e7a 0x1db43c7872d093e 0xb940ec81ed0a96) (w 0x1c3c09c82c10706 0x187446a86dd0d76 0x1f9c28787ad1b76 0x4c43ef87f50fda)) (q (w 0xb82098c7570e7e 0x29c4661413983da 0xe261db84588707 0x1dec3ad88550eed) (w 0x22fc6d6449f8ee2 0x1df2098c1310b77 0x2ba417b449f893e 0xedc57781048e0f))))) (q (q (q (q (w 0x4c467c8dac820b 0x1fb420b87c68263 0x1ca61378ac88e2b 0x4c46d68d811105) (w 0x15c44a184a68e77 0x1024206839705f2 0x1d5e09686628e7f 0x3b45a9887319b1)) (q (w 0x1fc639487fe8f8f 0x1cec3f887571105 0x1dda39dc1311b5a 0x324c6d647579b52) (w 0x359a098c1310e76 0x1cee15c82e51a8a 0x4c23f8c2c31765 0x8646b541318b76))) (q (q (w 0x1fee246873e8b77 0xc7a421c21d1ad5 0x87405c857f07b6 0x227a42ac3bb176e) (w 0x26943b948738172 0x1bc024814a9287 0x5d4127496980e6 0x1cc08d806e9433)) (q (w 0x290666381c88237 0x1d1e3d0813b0e8d 0x2e6a52ac21b1a75 0x257a4cfc21b133e) (w 0x2e44a94a8b82ea 0x143c6614ae38432 0x265c345878295d3 0x2db257ac1311286)))) (q (q (q (w 0x1e0a5d9c0af02ea 0x1df43bc877f1756 0x102459489529757 0x1ec42c48b29816e) (w 0x21225f5c7bf0f76 0x10445f581e106fe 0x1be430e876d082e 0x2e3c3484c65934e)) (q (w 0x345426785151ade 0x7842a7854d1a36 0x105c2088bea8a9b 0x3194240854c97d7) (w 0x1bb43b68421083a 0x269c37c8beb0c3a 0x2ca438a454d8262 0x1be42a68d430fd6))) (q (q (w 0x2eac2088af5134e 0x1eec55387b68a9b 0x354c6544b298f7e 0x16244a5837b0fba) (w 0x1f76210841d0b5a 0x130c386c50f0e19 0x1f924a5c7c30f8a 0x34a386cd1b0e1a)) (q (w 0x80c6988253154e 0x10241cb870d0ade 0x2fdc3ee894b016e 0x1bb433d84170822) (w 0x1be430e870f0e0a 0x2dc3fd470d934e 0x1fcc3e687e90fcb 0x2c64594870d0fc2)))))))) (q (q (q (q (q (q (q (w 0x187438784110262 0x1c8436789a70df2 0x1f762c987dc8e1b 0x175c069822d14e1) (w 0x1f7449185d31546 0x1c143768421083a 0x2ca43c1861d0e1e 0x2c6430e870f0902)) (q (w 0x2da2069c1310e1a 0x2dc20487e3072e 0x350c3f587151632 0x10442a680d30fb6) (w 0x267a069caf51756 0x4dc004875b01f6 0x35d4611454d8ee6 0x29545458bb30a9a))) (q (q (w 0x2bd409880d30bda 0x21241c2881e8e1b 0x19ec41d826904ca 0x784210841d0c3a) (w 0x2dc1f887748fbb 0x25459c47eb814a 0x2a343be47fb84a2 0x58407786029297)) (q (w 0xdec46284430cb2 0x20f446a88210d6a 0x1ecc2618dbb0062 0x1ed43df87a10012) (w 0x2ca672e8778933f 0x267c3ee81e10902 0x2edc210841d0eda 0xedc20682f9072e)))) (q (q (q (w 0x105c3ba80b70812 0x1c34069894b0822 0x1eda3eec13115ea 0x2d024cfc7b312f6) (w 0x554348824f1746 0x2fdc26188c506f6 0x1e9c6ed87d89673 0x2ce42408ce49683)) (q (w 0x1c3c3678b410986 0x1874390867b0dda 0x103417c8421083a 0x105c3ba80b70822) (w 0x1a6c1bf8c9e9673 0x2ce43f487d7107a 0xe5c3ee8b19133e 0x10241db840d05f2))) (q (q (w 0x104420b8775016e 0x2bd438680d31296 0x56440f47dd8262 0x164c2ec84a506aa) (w 0x33ec38786cf0b5a 0x1db44be861d0e42 0xa8c3ed8421083a 0x13a4250499f8f56)) (q (w 0x1c3c36785ad0bb2 0x25f430e872119f6 0xa8c4cf8b190fc6 0x1fbc3ed87ab0fa6) (w 0xedc17c87dd0f72 0x2dc204840d072e 0x252c20884170eea 0x4c457a870d01a6))))) (q (q (q (q (w 0x1c3615e829681a7 0xafc5868d2b0011 0x68415e8d508fbb 0x1dfc38e8774933f) (w 0x2bd66ab82948e3b 0x1dd259cc0fb0eb5 0x158c61e4b419aea 0x2fae54c8ed09757)) (q (w 0x18744244c238052 0xdfc594484983c2 0x4c43b6877303c2 0x1d2405b889e9653) (w 0x104420b84250eea 0x26c0a080dc913f 0x10243ba4c659846 0x330e20884171953))) (q (q (w 0x377a594cb290ef9 0x15fa663c539034a 0x5040904ce5875e 0x31be63787729a2b) (w 0x105c38e47dd8fba 0x346e236845c8e3b 0x2941f7871d072e 0x105c63782250496)) (q (w 0xe142414d1d8eea 0xfbc17e83cb0dfe 0x105c26180a50fd6 0x301c27542fd8ac6) (w 0x3b42275c57b141e 0x128c24584eb08da 0x347417e824f02aa 0x31bc67789430b9e)))) (q (q (q (w 0x187438286bb025a 0x1c84367883d0d4e 0x161c62682530986 0x1bfe3ba8417104e) (w 0x10343f5c42f17d5 0x4b40aa84a505f2 0x250c05b8c6f19de 0x1c442b831097d7)) (q (w 0x1204206854f03b2 0x93c1298c4d0822 0x1b3c37f80b717d6 0x130c30e87210dda) (w 0x31bc02489430fba 0x243bc812d19de 0x1f7615f8af48dff 0x105c626825318c9))) (q (q (w 0x2fac1274c078eea 0x1fea632c943015e 0x2fac2088cc3176e 0x301c6328253189a) (w 0x33bc26187210d9e 0x4b44a180af18de 0x31bc3ee87790262 0x34c09886ff000e)) (q (w 0x31ba37fc6631652 0xbf438e47dd81f6 0x1aec4a185cf014a 0x20f4353861d0e0a) (w 0xbf63ba8417104e 0x1c7600382250495 0x1c741278be309d5 0x209c129858705fa)))))) (q (q (q (q (q (w 0x4b43ba8417189a 0x130c6378943000e 0x1eca17ec7210d9e 0x1dc2275c7b71a3e) (w 0xe5c27582cf0dce 0xbe4245840f1ac6 0x80c0aa84a50946 0x2dc1298d31049e)) (q (w 0x381425244eb9286 0x10342a782f903b2 0x13ac62684110902 0x1ad436782fd016e) (w 0x187441e87210dda 0x3f43bc89430986 0x10c02087dd18de 0x37ac63742fd81d2))) (q (q (w 0x1de44148c4c89d7 0x24404580931986 0x4c437f82fd0012 0x1df43318b2901a6) (w 0xbf60f7807081a7 0x254a37fc21d1705 0x1f76045871d8122 0x2de2069c0d30f01)) (q (w 0x1ddc3ba877f082e 0xf4468147fb8ef2 0x12121e8c3c505e6 0x53406f4829882e) (w 0x2e0e57180089653 0x25025f1c3a11c8d 0xf446184beb85e6 0x301e4eb80d287a3)))) (q (q (q (w 0xe5c632c97b0ef5 0x10946b28cc31a07 0xbda68ec9771682 0x301c68e4a35946a) (w 0x28965128c309a3b 0x106a68fce530cc9 0x1484613441b84d6 0x34ee1518d6e9a57)) (q (w 0x1db269ec0b707a1 0x19ec4854d4399f2 0x34743bb490b8c3a 0x35164eb87b69a3b) (w 0x31426a9c1ab0cc9 0x2bd26b1c045000e 0x2da43db4bef97de 0x10241cb89d70f6a))) (q (q (w 0x10943d88749016e 0x16244bb8411082e 0x34c09887bb0f7e 0x2b3656681d296d3) (w 0x358e57a8d63052d 0x175a566c1a11599 0x358c6908d6b853a 0x187438784170f9a)) (q (w 0x1fa43f28b6e9a43 0x16c453187e10fe6 0x2e0c766829d05ae 0x19ec36786fb1a42) (w 0x2da468e861d0e42 0x1f223f2c9770822 0x2b323f9c7cd1ade 0x1bec39f4a638a6a))))) (q (q (q (q (w 0x2239fc48d0d9e 0xa743f9887314c6 0x347406987e517de 0x25dc20b841116d2) (w 0x14c456f8d208fcb 0x34744bb80d30fca 0x1fce48387b68fcb 0x351405b873f0e41)) (q (w 0x1ed43dd87b10e92 0x38cc3e2473f8822 0xea440a848d06ee 0x16c41328bfb0d3e) (w 0x76433d86fb05ae 0xa743fe861d0e42 0x10f46b187c30f92 0x2e0a1d4c41d082e))) (q (q (w 0x1db439f83a91d9e 0x4c44bb8417084a 0x33e406987e51a3a 0x359461e43a981a6) (w 0x330a2d8c41110e6 0x105c3ba84251aca 0x10942d887748d3f 0x34741d48977082e)) (q (w 0x1ed43f987ba8753 0x34c67c83a88b63 0xedc6b284088753 0x104420b84250eea) (w 0xea668e83a912ee 0x319a39fc2531431 0x1f160a587c380e2 0x105c3ba8d3307a1)))) (q (q (q (w 0x32a23e4c977084a 0xea43e4808b0126 0x22e4bb84170822 0x22c08081030011) (w 0x34cc61e47c98752 0x10943ba887319f2 0x34c4bb8411082e 0x342a045c08b0f92)) (q (w 0x1bbc3a447c98122 0x25dc2128b351252 0x36e42b080b703b2 0x221c2ed8d591b6e) (w 0x3f422c810508d2 0x352c4b980090086 0x34c0988b41076e 0x22c24b8d1d0f92))) (q (q (w 0x1dea045cc070752 0xea63bb810599b2 0x1e0c3b888ef1bf1 0x250a377c77f0ee6) (w 0x1fac06f47e59a7a 0x1bbc04d80b71846 0x31bc3fd87e515c6 0x4b4098894319de)) (q (w 0x3ec27546ef8116 0x1c743f244eb98de 0x1bbc4a187fb016e 0x1532377c08b0262) (w 0x250c10d8bb310d2 0x9a4412454d98de 0x2f540408a23109a 0x1c76151818908ae))))))) (q (q (q (q (q (q (w 0x1c743f2cac50d1d 0x17642c9859106ae 0x1e0c24182a319f6 0x105c30e870f0d76) (w 0xb4414f8a1c8e3b 0x80c4de845701de 0x125c3bd8dfb0312 0x14744dd47eb8eee)) (q (w 0x1dc438e87eb0a62 0x14fc11a87750ee6 0x4c43bc8cef0ac6 0x3404221471d8062) (w 0x62471c84568fd7 0x3ae428147f38546 0xcd419981610606 0x30c41cb8ac50882))) (q (q (w 0x14343f9877b0a62 0x176407785930b22 0x1e0c15187eb19f6 0x187438786bb0ac6) (w 0x17a432987210d9e 0x1ddc01889a70d62 0x1dec54d8c3082c3 0x312c43047f38eee)) (q (w 0x36523fdc531146a 0x30c3f987fb10ae 0x2dc3b9877102c2 0x34c11a80090e3a) (w 0x1de46378cef1286 0x2c6a061c1310116 0xe5c1dd8775082e 0x874057809b012e)))) (q (q (q (w 0x153439086a50186 0x1db44a18c6f0ef2 0x25e377808b0262 0x30e298851d0a0d) (w 0x2dc09887eb0f65 0x58406187f28a9b 0x1c7405b854d0ee2 0x8d4004830b0082)) (q (w 0x1ac44a180e901a6 0x22c2758779134e 0x25c3b687dd0262 0xd0c5cf40978dde) (w 0x31bc76580088187 0x153605b895282c3 0xbfc1f8800d0755 0x1dd21d5c031082e))) (q (q (w 0x1c8435283ab0a9a 0x8d40048161044a 0x22c3bc8943018a 0x2ecc4a141618262) (w 0x11b468f85b08757 0x1cfc4ba454d8932 0x1bec36d854d0f7e 0x1eec44f8721134e)) (q (w 0x5846378943015e 0x4c4069808b012e 0x1dc469d87828a9b 0x347c483877a8b63) (w 0x1b6c2d8877f08da 0x1dfc39089a70df6 0x12640b083ab0a9a 0x25c3bc8c6f01a6))))) (q (q (q (q (w 0x27e20b0c1310116 0x118c2368347092e 0x322c1f643ab88ba 0x105c17f89da8a9b) (w 0xeac1cb83b70eea 0x250c096804908ce 0xeae3bc8c6f19de 0xef410e80af1625)) (q (w 0x250c0b083ab0012 0x4c4045809718de 0x4c404b8c6f0cfa 0x1234691408b8116) (w 0x5864b58472812f 0x22e0698cf90115 0x119c03880291b29 0x7dc600804911ba))) (q (q (w 0x16c61018a568757 0x3392377c1a10535 0x7b4440471d8b3e 0x1f761dd85848e7f) (w 0x9f412747eb843a 0x1c0818c508fe7 0x21a61a184588ff7 0xd7e17a835f1629)) (q (w 0x117a03dc27300f5 0xc42439c3430206 0x25bc52f43218642 0x260244fc49b0012) (w 0x3a843ba486990d2 0x27e44a289ac91bb 0x57c427490792d6 0x254e15689329253)))) (q (q (q (w 0x28224b7c1a70011 0x24d43c949bb8a3a 0x17dc2f787ee93b7 0x17bc2f887ec9433) (w 0x288e25a81d4943b 0x2ec252bcc650eed 0xa8c75a4a5f9992 0x198c3e94a638ee6)) (q (w 0x336414189328cc7 0x1b7435a870f09e2 0x17c46dd883d0c3a 0x1c62141c3390a1e) (w 0x1df41bf8933151e 0x1c663bd87730546 0x11ca547ceb71ae1 0x1102566c2f105e6))) (q (q (w 0x62471f84f3148e 0x1b64357866d0672 0x291e6338d428cdb 0x1cca531ccef14c5) (w 0x7646778a83084e 0x25ac23983690aba 0x259c5318a59092e 0x752213ca5f19b6)) (q (w 0x1572531c16b03e2 0x25ac239836903e2 0x297c66d8a63092e 0x109e2138c670eda) (w 0xd8c1b48e430ab9 0x298e24b896b08e6 0x239615188e50f01 0x28fc4724ae394b2)))))) (q (q (q (q (q (w 0x298c571836308e6 0xe5c52b4a6392ce 0x14cc59ac9cd15c7 0x2b345318b418bd6) (w 0x24aa531c77312ce 0x13b45b4cac50a26 0x295c36d886b01de 0x1e044d3883d151e)) (q (w 0xf1c4b58a3f0916 0x158c6bb836308e6 0xf9c0fb877b0672 0x2ece03185ec9707) (w 0x109c4b389431706 0x2eca5c1c2a314c6 0xd8c1b4855d03ee 0x250c24b896b08e6))) (q (q (w 0x2d0453184271706 0x1ddc3b98967159a 0x12541b48160884f 0x259c47241619602) (w 0xdf45fc8bac91cb 0x1a1444683cd06f2 0x269c67d868b102a 0x14c45344a638bd2)) (q (w 0x23942d58a6294d3 0x23964b382a30ac6 0x14c44a1885d1765 0x109e3b988e5084e) (w 0x1762472c36313e9 0x21ac077859116d2 0x295c5478cfb111a 0x1dec2b189a7107a)))) (q (q (q (w 0x16443f285d893eb 0x20f467d888d10d6 0x1f961518781134e 0xde41d480ef1255) (w 0x205435883c90842 0x158c4d38a570d16 0x122c5774a638f02 0x4b445c847695df)) (q (w 0x28fc5d84a6394c6 0x17ac59a4b4194b2 0x25ac23981fb11ca 0xf9c5318b41092e) (w 0x298e2f98427159a 0x2da61b183691405 0x11cc5348acf1991 0x109c23b81fb11ca))) (q (q (w 0x2392213ca630a62 0x26ba531c35d1c76 0x2e025c1c005011a 0x2e061b5836303fe) (w 0x1dda5d6cb830441 0x287c5d64427884e 0x2ec61e983df0afe 0x1dea213c4270f05)) (q (w 0xa0e213877d0506 0x2a3a5d9c3970e0d 0x1bd25fcc2a701da 0xdfc54689230b5a) (w 0x1f4c3ea87d10b5b 0x30062138a1d0506 0x2312603cac517c9 0x2c5c3b94c3d82c6))))) (q (q (q (q (w 0x17642eb877d180e 0x269c44685e90d0a 0x2a8a2ecc83d10d6 0x267420e8a710ba2) (w 0x130c1bf8a8d158a 0xa8c15287b90f6a 0x21ac37687050bb2 0x1e0450e883d0c3a)) (q (w 0x1766600842702c2 0x30f2551c3bb0441 0x2b1420e83350606 0x1df43bc876f151a) (w 0xe5c221844101de 0x2b342ec8131139a 0x20f443589a70d62 0x30040b087210d9e))) (q (q (w 0x2c8a58bc427143a 0x21ac09681450286 0x38ec1724b23907a 0xa741998b23180f) (w 0x1ac423b8a8f088a 0x1842547ca1d134e 0x122c34889d90606 0x130c483841d06f6)) (q (w 0x3bc3bc8a8d158a 0x1bb441e886b01e2 0x287439086cf0c3a 0x2c5c2f5877d151e) (w 0x30040b08acd0bb2 0xc0c19a40f1884e 0x3c607887808607 0x29c42eb822d0b6d)))) (q (q (q (w 0x124c251817917ca 0x153c20e86590c72 0xdfc546899d158a 0x1bb438286cf06f6) (w 0x1874390888d10d6 0x139c2b189a7107a 0x30040b087cf0986 0x1f5421387d3143a)) (q (w 0x58414140f181e2 0x176615187728507 0x2b344a785870bae 0x109c14189a7111a) (w 0xbe45b5490781e2 0x235464f84ed14f2 0x1c3c38b86970db2 0xce4499850f06fe))) (q (q (w 0x1c5e046870a8d2f 0x1ee2538c2731a61 0x241c547c5f10bea 0xd8c7124907884e) (w 0x170c255857a962f 0x2bc65788c669647 0x1df25b5c1ed03a9 0x22342e98be59962)) (q (w 0x51440d84870d7a 0x2bc43b64c01825a 0x15f2578cc011b4e 0x287e50f857b1546) (w 0xdcc25285430391 0x25f40af86530d9e 0x1dbc2f487210e36 0x1db43bc877d022a))))))))) (q (q (q (q (q (q (q (q (w 0x142428181850a72 0x27341cb857314ae 0x2bc21b9c94f0b0e 0x3b02551c94f0b0e) (w 0x301a578c12d028a 0x17ac5518af10582 0xda41b5835d06e6 0x2b345d882f706c6)) (q (w 0x109c13f828308ee 0x3c62f980f1120e 0x1dda141cb230809 0x1fd2078c78301e2) (w 0xa8c4fa43739432 0x1ddc4b387730f02 0x1f943b9442787ce 0x252c273853f12ce))) (q (q (w 0x109c1a884110fcb 0x109e07883d908e6 0x234a483ca970ef5 0x250c4bb49f58a62) (w 0x259c21384311433 0x2472213c0f10822 0x2e045234a978a1e 0x11dc23984111296)) (q (w 0x2a8e21380f107b2 0x104438c81f111a5 0x18c35c87f90bd6 0xf645518acd0876) (w 0x18c6ff87e501e2 0x2b3423b84110876 0xf64551847306a2 0x16f42bd471981e2)))) (q (q (q (w 0x1f9652c8557092e 0x252a578c339130d 0xf6423983690fca 0x10442f583f50ff2) (w 0x1c660788aa30e32 0x2e044fa81f514d9 0x1fe438c84271296 0xf64208847708e6)) (q (w 0x2a6c4fc40f181e2 0x3c60788782884f 0x1ac44bd8be70ec9 0x36a40824719934e) (w 0x27d64d386b10fcb 0x1d9a422c3091089 0x101407682f90f0e 0x1ac434d839719b2))) (q (q (w 0xce44d3883d0e32 0x2a6e45a89f48e33 0x2b4423a82f11669 0x22d40788a39092e) (w 0x31bc54d86629547 0x1612331c8b51546 0x2a6e2048c2f011a 0xe5c54d869f0f01)) (q (w 0x25dc51c849714ae 0x2a6a34fc8b504fe 0x2a8e1cb8409016e 0x250c51c849714ae) (w 0x1a7e34f88b504fe 0x1c1c05b84971535 0xd4c52b83970812 0x11c413f883d10d6))))) (q (q (q (q (w 0x1c1a5d8c0f108de 0x11bc23888b51a06 0x295c55189429803 0x2ec4600849704fe) (w 0x1a7c33188b501e2 0x1ac404346638eee 0x21e6d489a7107a 0x37042f0469f916a)) (q (w 0x9442ba8dd310be 0x18c05b816b1b16 0x14ac4924aa38bd6 0xddc1bf877d1532) (w 0x22d434f80f1102a 0x301e0fb8c209803 0x2af461ec1fd0e55 0xe5c2bd8a990bb6))) (q (q (w 0xdfc1c08a570efa 0x3c46008497102a 0x198c34f88b50bd6 0x1240f7806a8d3f) (w 0x102c05880b50012 0x4b41838a57072e 0x250c014806318de 0x2af2600ccef116a)) (q (w 0x37a628c5eb03ee 0x38d2654c09b0162 0x30bc05b80e5190e 0x295c1cb85851952) (w 0x18c0148c01092e 0x9fc07889431532 0x33bc09688b50bd6 0x1ddc331869f18de)))) (q (q (q (w 0xb5c1358d3281cb 0x1d6c3c082a11d6a 0x110c1cb84090ee6 0x269c2f486b10d0a) (w 0x2af2135cda907ce 0x11d2331c51d0a62 0x2c0424a836915a2 0x2e861788ba08d3f)) (q (w 0x9ae45a826b0eed 0x2c143318edb1615 0x30063b9851d0a62 0x3004658c37f0ef9) (w 0x11c445a8a99102a 0x9ae072826b01e2 0x22d4600c0870eed 0x3594585840a9987))) (q (q (w 0x1e34212829d0ede 0x1dcc3c089770ffa 0x198c55d81d9116a 0xbdc45a8cd50a3a) (w 0x330c23885eb08de 0x9ae07880e504d6 0x27345b483d308e9 0x330e28e8b011742)) (q (w 0x130c20e88331339 0x1d9c3b18ac5151a 0x1bb435a8be70ed2 0x20ce30e883d0d76) (w 0xf4c23a83510eee 0x1a7c5d089cd072e 0x22d427385cf1986 0x2c2a661c0f101ca)))))) (q (q (q (q (q (w 0x14c417b8b05058e 0x336e23784710a3a 0x1aa672c1e105a9 0x16dc2c385e1023e) (w 0x153c28681d905a6 0x130c3768705133a 0x1e043be8cb10c3a 0x1dcc096877919de)) (q (w 0x22d467789430052 0x330c66d8a9913be 0x47e07880e504d6 0x82628c51d18a1) (w 0x2c441848cc382aa 0x122c0d280090946 0x336e0148a090a0e 0x125455185db100d))) (q (q (w 0x30ac1a54b019602 0x153c28681d919b6 0x130c37686cf133a 0x1df4658861d0e42) (w 0x314458087790f02 0x250c03180291952 0x31bc238846f05ee 0x47c2f588b519de)) (q (w 0x9fc072826b025a 0x1f1c3be40e581e2 0x135c3bb875b0ef6 0x3c4072859b0b86) (w 0x1db40d887c2823f 0xdac1398cf90296 0x11d4620822106c6 0x253c568857d0776)))) (q (q (q (w 0x225408f8497139a 0x3c40728ba10b36 0x1c2a08fcc6f04fe 0x125c53d857d0776) (w 0x47c54c84db1896 0x166c2e1889504fe 0x235a08fc0f101ca 0x253c4a2826b8a62)) (q (w 0x277c2cd8ba11882 0x18043dc470b87a6 0x3bd438547c38bfa 0x170c08f89df14f6) (w 0x47e07880e50b36 0x1c2e200871710c9 0x6c442f81cf00c5 0x102c1e98c4104ee))) (q (q (w 0x17ac40384ad0956 0x2c06591840a8e2f 0x1abc16b89070f65 0x121c36386bb0d0a) (w 0xa740d88b171036 0xe5c1e984751882 0x1c5c139814b1602 0x166c2e184d70f86)) (q (w 0x9fc44a870b04a6 0x6c4472471798de 0x253c56884751882 0x166c5d08717092e) (w 0x185c4ce47178bd6 0xa243be89431076 0x73c286876d0f86 0xb1c42f85e117ba))))) (q (q (q (q (w 0x15f4403824304e6 0x2a6426e84db092e 0x2254129827f0e2e 0x3942cd85c30982) (w 0x185e08f85eb01e2 0x235c1ae89451de1 0x1a7c4a7851d195a 0x3bd42f5859b1742)) (q (w 0x225408f870b0c2e 0x396078827f01ca 0x88408fc8b10261 0x125c2bd83bb0afa) (w 0x185e072827f1472 0x186c3bd81890515 0xa2e6d484430d6e 0x1ade20489e10afd))) (q (q (w 0x1adc1e982c31881 0x4c413f8c0114c2 0x3c40728617119e 0x1c1e38384968d6f) (w 0xb145ee8c0d1761 0x39430b86b7119e 0x22c452b461781e2 0x1c5e0fd84648d6f)) (q (w 0x185c4ac85db196e 0x25165d080f101ca 0x1ddc46787190ef5 0x1c1c54d4719928a) (w 0x1ddc4678c648e0f 0x1c1c1cb86b6928b 0x1c64238859f04fe 0x39408f861701e2)))) (q (q (q (w 0x103400d8c388c2f 0x14dc24a830715f6 0x1ddc46788328d6f 0xe5c1e9847506a2) (w 0x275c5d0869f139a 0x3c430b84e70b9e 0x2c2c58282f68e0f 0x1de238cc51d0a62)) (q (w 0x1b3c3c0877d13b2 0x2a6c17c848b0e42 0x1c64467827f080a 0x11bc16282f70d6e) (w 0x39458c870708e2 0x1292419c61701e2 0x130c0af841d0606 0x1de43b780ef151a))) (q (q (w 0x110422187810efa 0x20f439086b50d9e 0x20cc1cb8777119e 0x1c6417b83130d6e) (w 0x1c1c238846f058a 0x39430b8b190eda 0x275c46740ef81e2 0x39430b80ef0262)) (q (w 0x234511840a81df 0x11d44b5871d0442 0x4c62f581f511ca 0x1ddc181ca61010d) (w 0x4c403188b10c2f 0x2e0c2c2413184fe 0x9fc0988497185e 0x22c457941319742))))))) (q (q (q (q (q (q (w 0x7fc0fa813500c6 0x4c41e9847511ca 0x3bc07885eb01ca 0xf4c5d6871c8263) (w 0x4c434f8b6908ea 0x4c65d080f104fe 0x233c043812d1105 0x185a043c77701e2)) (q (w 0x4c4467808700c6 0x26fa043c0ef01ca 0x3bc2f5813183ea 0x185e07880e5010e) (w 0x102c25e801b02e1 0x1c1e2f584d9060e 0x176c0468abb0815 0x125c2bd8c2f0b0a))) (q (q (w 0x2b8c2f58a990e0e 0x21c07780f10c2e 0x27c230bc8b104fe 0xd4c383c12d1b92) (w 0x50c4414833919e 0xb1430e86bb1066 0x36744ad499d919e 0x26743b6806313c3)) (q (w 0x21c0778617058a 0x198a30bc0f101ca 0x205c419499d83f6 0x2a644ce8dff119e) (w 0x256a419c0f1058a 0x187435d8353025a 0x18c54dc8cf1447 0xb1454c899d1066)))) (q (q (q (w 0x394043861701e2 0x39244b5408781de 0x17ac0fa88e508ea 0x1db445881148c2f) (w 0xb0c65b46178c2e 0x185c34f851d1406 0x1db230bcba101e2 0x1ca418148338512)) (q (w 0x3940438617119e 0xb2c41980ef01e2 0x3940438617119e 0xa22181c77701de) (w 0x21c098876d0596 0x3bc07283030bd6 0x3b02098c8b101e2 0xb14544870715ba))) (q (q (w 0xb2c41988cf01e2 0x233c07280870606 0x102a043c0ef0262 0xbdc1e984050e16) (w 0x125c1b484db0956 0x287c1618b99195a 0x21c2cd88950b86 0x21e078827f01ca)) (q (w 0x22d42088c6f12ed 0x1a7c5b440e5810e 0x202c50c40ef9742 0x3c445a84710822) (w 0x1d9a072c0e5010e 0x25dc54687b9026e 0x1f8c0f08a928263 0x1ee2181c7b70eca))))) (q (q (q (q (w 0x2a344ca44ab9082 0x185e20889771016 0x392385c11305b5 0xda41b18ba10e2e) (w 0x1ca604383d908ea 0x1ca639488cf13e9 0x25dc0968ab513e1 0x21c45882c50822)) (q (w 0x202c07280f10e52 0x21c39480f108e2 0x39604384111296 0x20f44358cb10905) (w 0x3c423a80ef119e 0x39404383d90822 0x11c4583894a8e53 0x104407880e50e52))) (q (q (w 0x1db2072c777010e 0x80c1cb8cf90516 0x285c24b88a50af6 0xda41b180f10b36) (w 0x21c07283d908ea 0x19b633686ba8517 0x1214241837f1329 0x19b418147298f86)) (q (w 0x324452784428607 0x1abc363861b1b52 0x3b24220466d8d76 0x125c2bd839717ce) (w 0x1abc181876d117e 0x104414587290d76 0xf64620829d0862 0x3c404380e50b36)))) (q (q (q (w 0x125c50b87288517 0xa2c1fa857b0cda 0xda41b184310822 0xf64620829d08ea) (w 0x3c404380e50b36 0x166c1ec8c410586 0x1ddc04380e501e2 0x39421680f11532)) (q (w 0x19b4394428b810e 0x10c42cd841104d6 0x1ddc2cd8b99053a 0xf64620847506ba) (w 0x394078828b0b36 0x3942168a99010e 0x1efa043c0f1010e 0x39645587f50bf6))) (q (q (w 0x1d6a078c5a91325 0x4be3b98743025e 0x25ec36d85871831 0x9ae19c89a71246) (w 0xa2e4af893f1515 0x1df2181ca1d06e5 0x10ea1b9c77b04d6 0x1ca656683d914b2)) (q (w 0x47608b811d1cd9 0x374465947c38ee2 0x21065868bcc9067 0x336401980550c11) (w 0x121c35d86af0882 0x1dc202ac3390702 0x1543954609810e 0x11dc4b3810f0ef6)))))) (q (q (q (q (q (w 0x10746f64055810e 0xea63c08a570752 0x22ae43c82bb1081 0x15449fc1f7196a) (w 0x15623b86090a66 0x182402a893f19dd 0x1563bb84770a66 0xea249fc84b1459)) (q (w 0xdf44bb89a70d62 0xf9c1bec81506f2 0x257a1d4c9670ac6 0x37aa4cac16f0176) (w 0x26766a88b8d0082 0x1ca24fac9950576 0xf64218847306c6 0xea61d487299682))) (q (q (w 0x8fc018800f01e5 0x270c05280b10012 0x375a007c9430812 0x1044405881306a2) (w 0x33645628083001e 0x1ac435d8615072e 0x269c30e872112f6 0x1dec3c0876f04ba)) (q (w 0x3e4a183e70f06 0x158c4a180630ee6 0xea40438967021e 0x1dc44fa847700aa) (w 0x1ca43bb808708ee 0xe5c0728a5680ab 0x125c4b5849713f2 0x7c447243a980aa)))) (q (q (q (w 0x125c4b5853508e6 0x107c3474a1980aa 0xc5c3f48751176a 0x25dc40a897b111a) (w 0x7f4633468f934e 0x27342bd85bd0ac2 0x259c24b8a57072e 0x53c59f4a1d8eda)) (q (w 0x16140748b8303fa 0x10441cb829d19b2 0x25dc34787fd0d62 0x125c29f8563134e) (w 0x1dcc3bd81d912ce 0x28742f580630aba 0xd8c1a88acd0b56 0xea4239836b06d2))) (q (q (w 0x15424b896b08ee 0x10c459a468f9432 0x18c4a147fd9286 0x286434787fd143b) (w 0x1541d48967159a 0xea652189ec80ab 0x369a02ac0550eed 0x13b2347c0870f86)) (q (w 0x25ac495848b0a26 0x7fc4728473078e 0x33645628d930106 0x187435886db0d76) (w 0xf9c299897d134e 0x154347876d0ac6 0x17bc3d4833908ee 0x109a041c0870f5e))))) (q (q (q (q (w 0x17bc041849712d6 0x21c3d487af0f5a 0x45c5c6827a8107 0x18c0fd88b91722) (w 0x11921e3c2b71472 0x11cc1b1836911be 0xf1c24b896b159a 0x11dc02a868f0106)) (q (w 0x11cc5c08a6c8107 0x1a3c394849712d6 0x20e02a84770106 0xf1c0fa811d05c9) (w 0x2394239411d856e 0x329a1e3c1f50a6a 0xd8c1b4846503fe 0xf1c3c48acd08e6))) (q (q (w 0x1e9408e849712d6 0x11dc02a80870106 0x1cdc4118dfc823b 0x25ac23985f31702) (w 0x4746758729092e 0x15404187d70f4a 0x378a02ac477010e 0x1c3c57885d30d86)) (q (w 0x1acc35788d50dba 0x20e28783390882 0x1bb43878c1714f1 0x143c36f86d910d6) (w 0x2bbc578411d86fe 0x1eb40418397023a 0x1ea43d787a10f56 0x356a041c0e5093a)))) (q (q (q (w 0x210208ec16d09ca 0x4741e3cb0d1bd6 0x27e208ec0830576 0x22fc08e896b154a) (w 0x9ac3dc411d8a76 0x109e07287bf0f6e 0xf9c213800f06f9 0x154072810f0ac6)) (q (w 0x20c4fa808708ee 0x3e043847700aa 0x3942b1894306f9 0x257a041c3e700c6) (w 0x20c007437d8802 0x11dc02a8acd023a 0xb4449c400f810e 0x1b6443586ed16a6))) (q (q (w 0x1bb2041c37f0dbe 0x63c49c80391d12 0x1244366864b1746 0xaac041898709e2) (w 0xce434b850f06fe 0x1ea43d787a10f56 0x47629d81bf093a 0x22ac29d816d1aa9)) (q (w 0x12fa08ec563023a 0x63e29d830d02da 0x11dc02a80870239 0xdfc0418604823b) (w 0x1eac3b68af103c2 0x20e3d487af0f42 0x1e643f18a1b0ea1 0x1b64213cd230f6e)))))))) (q (q (q (q (q (q (w 0x121436386bb0d0a 0xa5c59f8185025a 0x122c4b3800901f6 0x3dc60844418822) (w 0x2f9423c44e58882 0x2674272876c8a27 0x13965a2836b0862 0x45c302c06d18cd)) (q (w 0x1dec578877c8c97 0x121435d86d90f06 0x1db43258b3f025a 0x14186840f002a) (w 0x2d143fc836b09ca 0x259c51d84110862 0x3c08e848b0106 0x103e043805508ee))) (q (q (w 0xa52272c8790529 0x1db458180150c96 0x1aec4a184848d1f 0x259c07484430d5e) (w 0x1a3c2088431052a 0x11cc1b1836b09ca 0x103c1cb83d30af2 0x3c08e848b0106)) (q (w 0x103e043805508ee 0x15d401e84411601 0xa5c00480bd0af2 0x267443c8c11052a) (w 0xd8c1b58604807b 0xf7c2ba84731cf6 0x102c00a82770b8e 0x122c0418995061a)))) (q (q (q (w 0x1106031876d010e 0x18c22085731b09 0x21c2458083132a 0xa5c0c284268883) (w 0x1abc36c810501d2 0x121436386bb0d0a 0x265422084111286 0x103c031876d007a)) (q (w 0x474245808312ce 0x21c02a8477001e 0x21c24580830576 0xf608e847700aa) (w 0x1d1c03184311555 0x143c49c84790dda 0x1db419c81e106fe 0x1ea43d787a10f56))) (q (q (w 0x103e4ca899c8107 0x212a213c5771b09 0x21e414a82970336 0x13960f08bc88883) (w 0xa52220c4410105 0x2d400a864b084e 0x1db422089c31606 0x103c041836b06c6)) (q (w 0x103e04182bb0106 0x28b2213c879127d 0x5c20585770c96 0x265425f8d850036) (w 0x109c3b68083061a 0x103c2f580631dde 0x20e041836b06c6 0x25ca207c4111295))))) (q (q (q (q (w 0x20a1d4c21b0752 0xf44b58473081e 0x11dc043800f023a 0x9ea007c77700aa) (w 0x45c6d3403d8286 0x2c7a041c2b71cda 0x20e041876d056e 0x11dc043800f0ee2)) (q (w 0xe5c1818a56801f 0x125c4b5805513f2 0x9ac3d4411d801e 0x9ae3d787ab0be2) (w 0xc0e5478b210f7d 0x109e4e68577129d 0x1e0a220c37f0d19 0xc0e02a830306e6))) (q (q (w 0xc0a1b9c11705c9 0x11dc043826b0106 0x13145da408380aa 0x269c54686f5111a) (w 0xd441bf850f0be2 0x16ac4b5856308e6 0x1543e987d10fae 0x125c08e80830f9e)) (q (w 0xd74450400f801e 0x29cc471405586d2 0x1bb41bf87790986 0x1df43c080e50c3a) (w 0x14e40b08d2b1012 0x20e304800f0346 0x2732072c25d12b9 0x11ca08ec3d307b2)))) (q (q (q (w 0x584566811d16d2 0x18544dc426b801e 0x2712262c7210607 0x44c262874517e2) (w 0x1e4c4ed89268c0b 0x1c8430a86050f6a 0xf7c2bf82030c0b 0x18c5b4847307a6)) (q (w 0x2b34041876d04d6 0x9ae00781610d72 0xa5c52f84fb1405 0x25ac4ad8117028a) (w 0x275c5b4806308e6 0x182423b826b056e 0x3c0b08acd0106 0xa6c27f8c8084d7))) (q (q (w 0xe5c27f89f88c97 0x3a408c84430526 0x15e4636468f8c96 0x31c43bc4697939a) (w 0x97454687ec8d67 0x185434b84110d66 0x17b434782030e42 0x1ae43b789a70d62)) (q (w 0xda41ae8773023a 0x182423b811d08e6 0x9ac0078161159a 0xcec734468f8106) (w 0x110c222800b010a 0xaac14a80e910f2 0xcee1018563053a 0x44c19d894305ad)))))) (q (q (q (q (w 0x1ac433d87830ee6 0x1ae44d3861d0c0a 0x21c3b6868f00c6 0x584041860908ee) (w 0xe5c522433b801e 0xadc14a80e90886 0x203c3cb468f823a 0x1314397879d0f36)) (q (w 0x26c4172825303f2 0x1a3c1018a230286 0x269c30e86b10dda 0x2b343b682b70d72) (w 0xcec007816104d6 0x131604184770c12 0x131403182b71445 0x182423b826b0676))) (q (q (w 0x3542041c6b90106 0x3a5432584ff0232 0x47423980f106ba 0x3c0b08acd08ee) (w 0xf7c6e740f18436 0x17ac74a426b87a6 0x11cc1ae80f10677 0x1824041800f04d6)) (q (w 0x141c0ec8dbe8107 0xd741b4853111ca 0x161c400878281e3 0x27344a78427072e) (w 0x57c3cd44c592ce 0x103c262464b8fb6 0x27342b9894e898b 0x4ec12d8a308d1f)))) (q (q (q (w 0x20c4eb84c48277 0x3c56681610c12 0x1db40ec8692898b 0x14c467c88e50a0e) (w 0x2cfa349c35d06d2 0x3a414e82e304ea 0xeec2c384430bae 0x4b44e6894f072e)) (q (w 0x205420886b1111a 0x1eac1bf8a8d134e 0x1e9c3c885f30d26 0xdac23b80870f5e) (w 0x2b340b0811d08e6 0xdae00784c50106 0xadc4eb842716fd 0x13141b589d7081e))) (q (q (w 0x584566808308ee 0x68c42d436b801e 0x57c38f874e884f 0x3c647280f103b2) (w 0x1dba221c3df1b09 0x1dcc2f4865301e2 0x3c64b3844308e6 0x17ac5d78e951689)) (w 0x109c031876d01e2 0xdac2f58771159a 0x21c007808302c2 0x1e3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,9298253516516758339799),(30,9150454357005060808861),(42,1058467422225785007),(48,71334740848004539675189385),(49,14966702233),(52,828762948696744074),(60,16980517073),(61,616559429491433382307091914888),(65,76171477315278418061484123),(67,1094496220117393467),(69,74961887318280646809354361),(75,13355960682153648021546),(76,47189399185387287729603570768208437274),(96,117659959230615),(97,67103463585864089290883211),(101,76473524271219437389439146),(105,74962256289212361784475776),(114,8539496120686536751460355525763110),(117,1121528813870317752),(119,42041866005991375639139762230770901148),(120,5111768931825248716213224849457243),(121,2139948428184489377798),(130,190231215824922),(132,119859250954395),(133,3383607),(137,1116992773347090489),(138,106115154051119),(141,7674696811760307019912),(142,8486502194534135013576),(143,136354341593271),(151,105563586494497),(152,1080969474155216984),(154,10470162465),(156,106115490054319),(157,508942495712141337),(158,9664208929),(168,174243515532930815350438074963846827999279),(169,27112407080),(173,13208413748962376736809),(176,9298253517067185266906),(178,10847144907794660253719),(179,747804643539490373091471999016),(195,1062978719844131005),(198,13355924648406880313355),(199,1040455773166362759),(200,3910943956098701656074),(207,1071985919098593450),(241,131951059410991),(242,96718788228417418722279441),(245,4132304886632685043728),(266,36272091640008663909163026),(279,136347830714393),(309,1094496219781619895),(310,4427506839406015479832),(321,616567893005273942676473569490),(324,1004403330808021039),(325,4929195053208780138374133886337174),(345,4575067281746565595164),(375,36271058496239748084465688),(382,936844940499099788),(384,188022394642439),(385,15533194368767754649647),(386,990912328102002771),(389,981896331680506002),(399,74961592138866218084008086),(400,128108541304966),(404,6493974573458757091462),(410,3357685765020355543046),(413,1058468521737535675),(415,9187577560622870315190),(422,8634076146023963771018),(425,12987624852550709149728),(428,4612046342135665262624),(431,73148756843296081651089613),(437,623995230234723031377409130587),(439,1085498367650832544),(441,8154330178673609777307),(445,1657393389933232205),(446,73450471757835527735664806),(449,940872213068905544127873450024),(452,8966117539901095993546),(457,16107839632),(458,35737886392352),(461,792721505884709000),(462,13023883234188380749871),(467,936828446482432033),(468,75264598406563866084860087),(469,4888602985113667842125120987603083),(470,6937411062853300212682059015684176),(472,999917329071677587),(483,8965964399368870273158),(487,4612208498113751351376),(488,599232500440088165882096926854),(510,14564253847),(519,1966297),(525,113643749955257344492838937),(539,136354006221005),(544,8389533728),(545,75263786704785876134051992),(555,4722848401019082522671),(560,106113677860911),(562,9150670557826466250928),(563,66196547657538609962229900),(571,138553297944732),(572,508966135883227168),(591,72544183234991230370684975),(597,8855301932278463569979),(617,4427691511731091570728),(618,891425031574052344718489354278),(626,508963936859971616),(629,864793943195303969),(638,15906463915),(649,72544182816116326743269408),(651,4132561623149539917864),(659,1071985917689413802),(675,38690090848689112069111840),(676,73148535482366097423524041),(678,846820508001899152269040566336),(681,15906709713),(690,8966090515553142882451),(691,93696068076206599713513494),(705,1139516820946100369),(714,15053083660431359901748),(715,7627107077052457967525339045756980),(716,921139219441970303187357696050),(721,1117027414004564156),(723,9298262511619103187123),(726,576529479901257835),(727,111834936590322284357967927),(728,133605830058035),(733,968376736571383955),(742,1121523865061097589),(748,105561505374267),(755,1139544861982654621),(756,3539072),(767,562998336295469085),(769,213856219643910),(770,614087779804545920535634526255),(771,216055242899462),(772,1094496220117393594),(773,26038665256),(774,4206118886174890459154),(775,222652312666118),(776,224851335921670),(777,27447951400),(778,3449143),(779,8855414554710915940480),(780,132506923581610),(781,3547451),(782,3383424),(783,106115422748817),(784,131951060066351),(786,13355924648408021164079),(789,3318043),(790,3514653),(791,14020102025498287628317),(793,26374209576),(794,26642645032),(795,26911080488),(796,3187043),(797,747746613329252432615714406440),(798,130853696299051),(799,20065976360),(802,218258695880776),(803,75264524642054431891226656),(804,164378196393990),(805,8855473083357954695207),(806,101162116915287),(808,3481903),(809,3547439),(810,134704336044232),(811,3186995),(812,213310893555784),(813,13355929156955920621615),(814,1080969473349263407),(815,1445686270402904086),(816,2064513),(817,1139543212648112304),(818,1139543212648317098),(820,3547447),(821,108203104088588605979025455),(822,106696706686559472394403899),(823,3416379),(825,1711436585998639164),(826,111829881506892948957519927),(827,3350845),(828,11806479192865622130736),(830,120407060603014),(832,6369444173129812637842476311650351),(834,3547457),(835,222656742391880),(836,3099395317538511470598),(837,8389328928),(838,8389263392),(839,5050921702712394331967299121766600),(840,224306009833544),(842,626472924476854018960980017339),(844,3481935),(845,3514703),(846,1121502422638190768),(847,626471110792954175489398464668),(848,16174686382),(849,139104597450940),(850,3449175),(851,3514711),(852,562985691509047338),(853,4722848401019082498074),(854,129207582982319),(855,3383643),(856,3416411),(858,3514715),(859,4929207435329477451757677033472174),(860,16913465473),(866,139104396099760),(868,12322906983029065572432),(869,1000367381845531653392973578280),(871,3449191),(872,1616823056242884630),(874,1139544861982597307),(876,3383659),(877,3416427),(878,3481963),(883,576493741612089370),(885,9150670558927454339272),(887,842270998598467723),(889,563012083009585200),(891,8966117539351138853014),(892,3416435),(893,3449203),(895,1094498968963309715),(897,11585118278274758623261),(899,869298093920813089),(900,7084252354570109820987),(901,792356585258758943291015036960),(902,139100771664026),(904,70377133670460),(905,1139516820946133145),(906,1117024663345430617),(907,9150670557826466250945),(908,42041764588989783355287841086356684988),(909,70377133736044),(910,1139544310817661106),(912,3440768),(913,3473536),(914,576517383058546710),(915,126455515504777),(918,109412398870107956040917039),(922,126451958292585),(925,9335169500120043937952),(927,130854837149835),(931,864793393237540897),(933,136353804386393),(939,119857236893723),(962,4722884455657577693222),(963,183626025746502),(965,936845491194396808),(966,544971292731113504),(967,9150639005139001606187),(977,963872582959571002),(994,62871226962404328078409775),(995,4169446095850226057245),(996,133605830647955),(997,1117024659184812064),(998,1135024762164027481),(1006,1094498968694833299),(1010,1558374124400369723),(1013,1094498968694874259),(1016,139101174235281),(1017,9150449852304847995030),(1019,1094495120471548102),(1020,14832836817),(1021,73148203427459771806474379),(1023,1117024659184681049),(1025,3449209),(1026,3088705),(1027,1099011914909302966),(1029,119311441690777),(1030,4464621029224211546137),(1032,13872496542763753201752),(1033,576527280542253112),(1034,8590589984),(1035,2891904),(1036,70374650413088),(1037,16107307089),(1038,1004405532986228875),(1039,378344154973241384),(1040,3481959),(1042,576527279736946744),(1043,544999334170386520),(1044,1585337445699477536),(1045,119311240405195),(1046,576522881690370096),(1047,71334740879533037279838348),(1048,13023977843319485694008),(1049,67103352950441142543343768),(1050,129205167055014),(1051,11142297321521979711530),(1052,828762948495417479),(1053,11806425149669892284448),(1054,3506304),(1055,2547840),(1057,1094492919300546707),(1058,8191322754810601742471),(1059,576527278596030496),(1060,38690090848684714022527008),(1061,1094477525801844870),(1062,4206100871776380977170),(1063,11437526296992653131814),(1064,96718788228419618752167965),(1065,517290349550174368700421426915617247027247),(1066,74962366933644158732271763),(1067,999917328803635350),(1068,1085498367919587503),(1069,16174669994),(1070,16175161519),(1071,16980541611),(1072,1139543212648366288),(1073,1121523864993988761),(1074,1139547611231568050),(1075,3121505),(1076,8634076146574324023435),(1077,3514721),(1078,100615582834826),(1079,508942496047685664),(1080,1572993),(1081,8191345281055344517259),(1082,707150362641645626),(1083,7121289991997579567238),(1084,102814874558598),(1085,127005875364010),(1086,139102986444960),(1087,8781690611216795689130),(1088,130853696299147),(1089,139101174358176),(1090,1040432131183337622),(1091,139103053766856),(1092,16643727447),(1093,2892119),(1094,3416445),(1095,1179729),(1096,1121496924475826326),(1097,106115489857583),(1098,1139547611231617208),(1099,106115422945458),(1100,1139516821147631770),(1101,103366643826827),(1102,396352505363431456),(1103,579424553117143850369313489030),(1105,1085473625686343855),(1106,1139547611231699122),(1107,1094504467595583658),(1108,127005875372207),(1110,1139547611231748312),(1111,15637422182),(1112,2031745),(1113,1966209),(1114,16644571265),(1115,13577938607485915627568),(1116,132504104468637),(1117,139104395731104),(1118,65893910491366068329742475),(1119,15503966383),(1120,1134992872366907451),(1121,562985690770702365),(1122,13208413754460270542886),(1123,128650578813027),(1124,133056611278947),(1125,869298093987930257),(1126,9150670558927857172656),(1127,16644964481),(1128,842274297670213779),(1129,8892402621749917253808),(1130,3481969),(1131,130857655943357),(1132,1080995317913796655),(1133,96718788228417968880746513),(1134,117657945169943),(1136,93698613726899766747914287),(1137,130854434504879),(1138,1085498366912733360),(1139,16040878255),(1140,234209172063862790),(1141,1121528811319722137),(1142,1693419988129865753),(1143,138555109056627),(1144,139104463233217),(1145,9150639008432972570679),(1146,13651153631026661179442),(1147,1116976274834137143),(1148,11437445227251558113302),(1149,13208332681418425950255),(1150,9335052420824927109274),(1151,9335169527061367455956),(1152,1071985919098314891),(1153,126457193283751),(1154,9187564043226314096814),(1155,190231215824978),(1156,130853628108839),(1157,626464155521392690510996897824),(1158,1139544862318485724),(1159,105561236906039),(1160,136355885498585),(1161,130857789939882),(1162,1071959527598186666),(1163,15973458095),(1164,1139541563447935151),(1165,11585073225236054728730),(1166,13355929156955450859567),(1167,9335174030111037423801),(1168,1103514963975757970),(1169,576529479565713515),(1170,1085497268072218825),(1172,93696215596106098189680687),(1174,1612416766616289350),(1175,16913399937),(1176,1139544860908855483),(1177,1711436585461702716),(1178,1116998270905163831),(1179,1094495120404332698),(1180,13577366650333239574576),(1181,121510599164104),(1182,1071953480082743435),(1183,1094477524124123270),(1184,74962293218737005958660296),(1185,12886147105),(1186,1117024664688476242),(1187,9298280542513307295960),(1188,8634112159971199967296),(1189,1966168),(1190,136903694032953),(1191,9187577558973267247304),(1192,1914089222441615402),(1193,14020088508102268690461),(1194,106115221422129),(1195,2176963526717463412742),(1196,136355885326525),(1197,9150454358654328242328),(1199,1094477526070509718),(1200,1094477526070542490),(1201,106115422830746),(1202,139104060383445),(1204,62871226962402128585384072),(1205,133605831188693),(1206,995408229403074696),(1207,1058448728246075526),(1208,999919527894032538),(1209,1094498968359362743),(1210,563016481593032760),(1211,8590655520),(1212,70374851756058),(1213,70375925571666),(1214,68725584314442),(1215,1099011915513651410),(1216,8634076146574324023500),(1217,16980541660),(1218,11806479192865420607517),(1220,9187564047074940551344),(1221,13208337187767973240879),(1222,67405547493827958780666004),(1223,132507124957392),(1224,8892402627797231239344),(1225,1099011914909311159),(1226,8966158069546815512711),(1227,10201538649),(1228,616566079173800141666003640499),(1229,576491542320398358),(1230,8965964399369407144070),(1231,9335146978823103701131),(1232,193522167259168),(1233,1585337445699026969),(1234,10201079841),(1235,3408000),(1236,576529479565672508),(1237,134704335896755),(1238,130857656139978),(1239,69521204589670402100478086),(1241,4612172442925231702041),(1242,13872496536164938293303),(1243,1049465171041706154),(1245,76473450493254742402875596),(1246,576493191252230170),(1247,1139543212849234077),(1248,4722911466257004249113),(1249,999917878962176135),(1250,5906112537),(1251,2842752),(1252,508966138500808784),(1253,136348032491552),(1254,8486502191785355919560),(1255,8486502191235264479321),(1256,109413756493959),(1257,1657386792527601711),(1258,1035929081647349934),(1259,16175161566),(1260,13208413754460270772294),(1261,9150449851754151936057),(1262,1094498966614499475),(1263,15772475614),(1264,74960522106096256759824431),(1265,8781695141208057888968),(1266,74962256325246109491986630),(1267,1121530463808970968),(1268,8590655568),(1269,1139547611231781084),(1271,9298280542513844240568),(1272,10201727009),(1273,76473745663681218024734920),(1275,7121289990348781879448),(1276,9298276039463033012434),(1277,14630608971),(1278,108208048306936699987705926),(1279,1121530461929537689),(1280,8191340772507713495179),(1281,74962293209729256948105416),(1282,1585335794150318160),(1283,1139544312226996437),(1284,8781713157805590659276),(1285,6493907012866672689184),(1286,1085498367919128681),(1287,9003105606939157643476),(1288,1504264404861640778),(1289,98416425255046),(1290,132507124957359),(1291,1121528814205984976),(1293,96718234826095207838384153),(1294,122608432824353),(1296,116560246309013),(1298,569519521387187744467288481926),(1299,981878737481195666),(1300,65893393987040003142942866),(1301,133603213631642),(1302,12550815898),(1303,14161502355),(1304,508942495779250208),(1305,168776242905094),(1306,626472622171621152805172674760),(1307,133605831123122),(1308,16175128798),(1310,139104933011676),(1311,9187573055923462799573),(1312,11142698173774585741350),(1314,9298276039462093471922),(1315,16175054992),(1316,1040432681274515591),(1317,576496490189815840),(1318,1032515441575166157706720935962),(1320,16980222109),(1321,9150449852305653301398),(1322,76171477315288311585497263),(1323,128657491230802),(1324,136905372786896),(1325,1139540462862344379),(1326,999920078252826651),(1328,10470228001),(1329,1085498367852388557),(1330,106115489857593),(1331,576496490458316832),(1332,132506923434160),(1333,576523980329639962),(1334,1425552),(1335,4132543606551738744872),(1336,1121514516997619865),(1338,106115422879904),(1339,132504104689824),(1340,1657393389933256808),(1341,8597218688323234226386),(1342,1139547609688015048),(1343,9335174027361318961352),(1344,8892199941622528704664),(1345,562985691509030944),(1346,1121523865061171383),(1347,103366642786331),(1350,925784),(1352,139103993299101),(1354,1085498367919390909),(1355,109412398870107955571154991),(1356,139103053611165),(1357,9150666030585996558488),(1358,24495161384),(1359,1085496717779533969),(1360,576529479901274220),(1361,5132063721434457185073231388139673),(1363,14020088512500852465771),(1364,999917878962077779),(1366,73148203422957272563351750),(1367,1085494518957662409),(1368,1666456664482406450),(1369,222664862629960),(1370,1085473625686147217),(1371,9187550532427432255689),(1372,8781713157805590659273),(1374,1085498367919333552),(1375,8892402627796627103889),(1376,1135024764043100249),(1377,1085497268139327633),(1378,23623311433),(1379,213856823689222),(1380,139101174431919),(1381,1071962826535731375),(1382,138553297944777),(1383,12953297041),(1384,1139544311555875029),(1385,8191327264457341984921),(1386,111834567592453638510764082),(1387,15090940898555117887506),(1388,132506654998729),(1389,1080990361923018823),(1390,869298093920854161),(1391,15973703895),(1392,7674768884197953249416),(1394,1121530463808970936),(1395,139104597409985),(1396,1711436585663078507),(1397,4722929496600647008288),(1398,1080949682677481560),(1401,1116976280136319008),(1402,6936818045460759527558),(1403,1094505567107211466),(1404,133606435250378),(1405,1071983720075436198),(1406,1139516821147566234),(1407,986391685037965469),(1408,616567893005273939377871536278),(1412,1396214294534086678),(1414,846779546028187787),(1415,1058449279075721355),(1416,118207768879242),(1417,63475173277808086433841299),(1418,73148203431966121018425546),(1420,15772401839),(1421,1540287703315832914),(1422,70376328200224),(1426,129205569806490),(1427,1666466566462398514),(1428,534848131166699065170480726152),(1429,599233709365912283561411625098),(1430,1094477526137757831),(1431,121510733349021),(1432,1121502422705299632),(1433,936852638154358929),(1435,8781695141208057626798),(1436,102814740209692),(1437,136905573728345),(1438,136905572950073),(1441,9187564047073665482928),(1442,136903762043084),(1443,66524816048153),(1444,42041805158762564794876508823872733340),(1445,136903761952921),(1446,136902150955161),(1447,1121502421899804825),(1448,76171514204273961841959128),(1449,23623245856),(1450,1121523865061171353),(1451,96718788498638895130804256),(1452,576949881964397217394233630870),(1453,11806479192865622065184),(1454,1139540462862344349),(1455,139103993299131),(1456,1094503915020837047),(1457,1089974476467519658),(1458,1090000867967975594),(1459,576524531696156754),(1461,130854837149862),(1462,842273746773524627),(1463,1135043455740772441),(1464,1139543212648317146),(1465,23624286240),(1466,1062978719843696715),(1467,8117436688325892325524),(1468,4722884453457749278807),(1469,3039360),(1470,1085498363892047953),(1473,69521204589670402100715667),(1474,9335174031210750632136),(1475,9335174031209609765079),(1476,1396214294534086694),(1477,2974049),(1478,1094478076094898330),(1479,1842040971433844776),(1480,106115422945456),(1481,8966153550553824026798),(1482,819738705199775883),(1483,69823841904471627846181014),(1484,139104597401793),(1485,9298276039463570030770),(1486,70374582911001),(1487,8191340768109532520602),(1488,121510666248348),(1490,139104597278913),(1491,777460801270952862130995806248),(1492,1080981568514555993),(1493,569508639874179046496250413171),(1497,69823657410009293120962643),(1498,7707632599821051413454918787891272),(1499,8966117537701804040339),(1500,1121529913046376658),(1501,1121529913046393045),(1502,37783101309051364077600800),(1503,1089990971155439762),(1504,74962256325246109492125894),(1505,15200693644017212915800),(1506,9335169527061703000269),(1507,62476312257366017026308366587310440476),(1508,62129386684448),(1509,12618090910408166268950),(1511,8929260061856649109678),(1512,139104060408001),(1513,9335174031760506552529),(1514,576493741612023834),(1515,72846562326917117336223944),(1516,819746951604134034),(1517,1139543212446843073),(1518,139104597016753),(1519,138554908754137),(1520,5111781311528574055189794104475704),(1521,111829881547431942942285874),(1522,131957099831405),(1524,130857655730351),(1525,74962293218737005958701264),(1526,3910970980995000762378),(1527,6936818045462168944774),(1529,37783396483989687744757812),(1530,9150454358104572559512),(1531,11806479223652350337056),(1532,8965694149300729634845),(1533,1747432393037717551),(1534,986394433816969373),(1535,133605831155925),(1537,4612046342135665254417),(1538,1094503917571219669),(1539,1085494517279613073),(1540,15973343398),(1541,1085498363825406097),(1543,8670987650769452613770),(1545,8117414157133615882380),(1546,16980345009),(1547,114860939934234144244834384),(1549,103366643761299),(1550,990879889489084564),(1551,1094495120471548039),(1552,1085494517279621265),(1553,76470461755878696518033545),(1554,130857789948079),(1555,1117025214578606255),(1556,1035929081647349807),(1558,6899906535768877908119),(1559,8966135548799832473746),(1560,8486502191235264069766),(1561,1094498968963571890),(1562,73450582456316567458594962),(1563,132502963740842),(1564,71939609680754869359984774),(1565,65288783381671362860073107),(1566,16174686224),(1567,3800263492205931544586),(1568,9335151499467107565724),(1569,111829918476942290041921591),(1570,576487143736950822),(1571,11437499272096421175334),(1572,132504104689848),(1573,1049460773398061206),(1574,4722911480553876947000),(1575,134706416558269),(1577,11585118260682304167978),(1578,12953255969),(1579,8634058074443668545626),(1580,1004403334030155911),(1581,13651113095330943262770),(1582,9335174031210079281335),(1583,2140029501773875068934),(1584,9335174031210683580598),(1585,15772475506),(1587,1179695),(1588,936845488912662575),(1589,9335174031211019157688),(1590,1062978719843958971),(1591,12886179873),(1593,819751900950118534),(1594,14966825135),(1595,133055739748507),(1596,1071957328373563527),(1597,103366643605651),(1598,1139547061408858300),(1599,824256600088977543),(1600,1135043461848514738),(1601,1085464278964977830),(1602,4722911482202137493536),(1603,1116998273120755879),(1604,8781690634858845749382),(1605,1035945574924869696),(1606,1139543759182545066),(1607,995415378779332754),(1609,1139547061341700271),(1610,1044952773643403353),(1611,139103993348271),(1612,1117012564556595289),(1613,594282553597862061690189906060),(1614,106115489947808),(1615,1504261105521393734),(1616,73450730043779953600913542),(1617,968374537145409671),(1618,1089998668676251814),(1620,65289927079803932852248712),(1621,16175194339),(1622,1139547611231781052),(1623,8781708649256550097071),(1624,1966161),(1625,67103352950441142543122578),(1626,1071983716719779975),(1627,1139540462124204220),(1628,122607359090854),(1629,129205167063215),(1630,130307900006575),(1631,132506923581615),(1632,1121530463741853880),(1633,891795198719352871),(1634,8191345281055142944907),(1635,1058470171944280203),(1636,14295900304),(1637,130307094601894),(1638,9335110969819441619101),(1639,65289410570967669760229521),(1640,1139531664621789362),(1641,1139516821147680944),(1642,16107175968),(1643,1121528814205984944),(1644,190222692999194),(1646,71939683490265104851001514),(1647,132505379938449),(1648,4908912643605202259445476209877192),(1649,6936818041062713122950),(1650,96718788444595699669467183),(1651,1094503917571219657),(1652,134156727574675),(1654,1585337445162614816),(1655,12886081569),(1656,129204428857483),(1657,103915661418662),(1658,13208386729564038815782),(1659,9150454358654328373400),(1660,16175055023),(1661,8389558332),(1662,130853696299047),(1663,119860794843274),(1666,74962293209700666021634215),(1667,563012083009421344),(1668,75264635363083714307678358),(1670,864776894657339417),(1671,9150666055327894225062),(1672,1071962825998852256),(1673,208915598835772),(1674,56825306493165181198278796),(1675,1085481870144282769),(1676,824254950284607626),(1677,9335052420824926757018),(1679,9335169527061703123170),(1681,1630361895557619754),(1682,16174768303),(1683,981870491076845706),(1684,128103306305670),(1685,1117025214511497391),(1686,1121528811319943351),(1687,1085497266528452713),(1688,968375087236792473),(1690,15435751495),(1691,139104395952285),(1692,1139547061408899260),(1695,106115422945455),(1696,138554908754131),(1698,1085489568872742976),(1699,8043694750228364476572),(1700,113643749955257346237980728),(1701,1099011914909573335),(1702,8486484144393913065499),(1703,102815746990234),(1704,1094478076094898346),(1705,1139543212648317117),(1706,130854434496678),(1707,842273747645841542),(1708,8191349782456284315798),(1710,1139547609755197624),(1711,127006546518191),(1712,136903225057464),(1713,4908892835657731628581331590660230),(1714,118209782145048),(1715,1139547061408465073),(1716,1071985919098495146),(1717,1711471770840572020),(1718,7121285486749288890539),(1719,68727597850684),(1724,16309346410),(1725,15503081578),(1726,1135044011537268920),(1727,11437499272096421175318),(1729,1094495120404078731),(1730,9187577545776577298584),(1731,106115221545120),(1732,103366643802259),(1734,139104395731128),(1735,1139547611231748280),(1736,36271907132035531643879464),(1739,1117024657574133792),(1740,1139516821147631786),(1741,16175194158),(1743,139104932995265),(1744,8120827936),(1746,8120434713),(1747,106114617442461),(1748,85768014356507),(1749,1630433370859986986),(1750,106115154428032),(1751,1062978719843737770),(1752,9150620988537844391975),(1753,1085495069049110694),(1754,1094495120403939478),(1755,1094502817254269129),(1756,1094495120404390089),(1758,747731501535123798469728419846),(1761,11437247068317056942099),(1762,106115154452608),(1763,222109201014823),(1765,1094478076094898315),(1767,1099011913835569335),(1770,130306087846033),(1772,91284894117785883143168038),(1774,563012083009462331),(1776,837770698042949747),(1777,4612231018310575874088),(1778,767593855648708609928449155122),(1779,224858248519735),(1780,1071959527598186635),(1784,1914089222441812010),(1786,4612203994514123972650),(1787,130853629149233),(1789,8966135553199758000274),(1791,106114617417881),(1792,27649777696),(1796,34155253821948813988233265),(1797,76473450484240945608360112),(1798,35738154827808),(1799,139104597278877),(1800,8744747586220979339412),(1801,66498926925102680015872140),(1802,1139547611231649980),(1803,4722884429816101527578),(1804,7707632599820903830494030009606216),(1805,97311141593120),(1806,202326045237352),(1807,13872496542763753201720),(1808,4612194960923368480800),(1811,11437526291494759424041),(1813,7504798598752878648182125481050152),(1814,9335174031210683621558),(1816,1139544311153205436),(1817,1139543212648169648),(1819,1071986469458493615),(1821,130857655943345),(1823,11585037196439035723823),(1824,97311141625888),(1826,1121465031054549024),(1830,9335137999664952344752),(1832,9335174031207529119901),(1835,4575296993366718709800),(1836,1639378441600868427),(1838,4722911480553876881456),(1839,1121523314298642585),(1840,576519582752784426),(1841,886401340035455312855132602406),(1842,344407132515148118647215148768832901570774),(1843,71939203622680774355091596),(1847,7160314584410144628837166914854944),(1848,102815746990219),(1849,134702188167317),(1850,130854434496657),(1853,995398333932773533),(1854,130853629149329),(1856,15906332826),(1857,130853696225326),(1858,15972311079),(1859,1842007985816403997),(1862,13208332681419566800943),(1863,136905372786877),(1865,1121528814340046993),(1866,1071985917689413819),(1867,106115422945434),(1870,4722659247634904252433),(1871,9187577548526832779416),(1872,83568722632727),(1873,576524531696025650),(1874,132506923581627),(1876,105562780467247),(1877,76473745663672971553325268),(1879,139100771729547),(1880,9335137985368885264541),(1882,9150404786065225777184),(1885,139103993028762),(1887,38689869460746877603864623),(1888,131951060058144),(1889,139104395952315),(1890,4722848400468722704410),(1891,6490985146439458115534816635379744),(1894,103366643630219),(1895,139100771532939),(1896,9335043381186522202257),(1897,119857237680263),(1902,842261101785858196),(1903,119859250946183),(1904,1062946280492335165),(1905,9187564034979037544632),(1907,39216688545572550453213186462837874828),(1911,12550643851),(1913,1139544312159625399),(1914,1139547611231772829),(1915,4464621008333423632416),(1917,601707171445247327774319198361),(1919,7674566196924947456136),(1921,623997043402050974995499638963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc5a283df129d 0x25345e44427959a 0x1df44d281e11462 0x18c3b6840f0ee6) (w 0x1dc4078842700aa 0x3c0b08083010e 0x45c45c40f186d6 0xd7474a44c5964a)) (q (w 0x3c430484c5084e 0x20c23b836b0bd6 0x298a078c00f02c2 0x25bc284436b8a62) (w 0xa2c3478bb70176 0x354408c89608517 0x17b414583a909fe 0xd741b48acd08ee))) (q (q (w 0x9ac239836b00aa 0x3c041816101e2 0x9ac239835d0676 0x1ddc078800f0c12) (w 0x20e2f98114801f 0x7842a780e50de1 0x339c35b40f18986 0x19a40528b088233)) (q (w 0xe5c2f48d590b0a 0x7643c6416192f6 0xcc62f428b91ca 0x348c66c81c50026) (w 0x1b74358807f109e 0x269c3c6899b0cd2 0x9744bd85e90e46 0xb5c14e86a28027)))) (q (q (q (w 0x80c009877a8677 0x11d44b5871d0916 0x1dcc3c085330516 0x3c63788b5010e) (w 0xe040fe87368027 0xb6c341886b090e 0x18a145c8e503b2 0x326420487371816)) (q (w 0x12140aa80a50702 0x21ac427823d090e 0x14cc33d86830216 0xcec10187d504ba) (w 0xf4c1ef871d07b2 0x1ecc12e828b08ea 0x14cc63780130faa 0x3352009c8b5001e))) (q (q (w 0x4c145c8b518de 0xe5c4e740138ede 0x1a2219dc97b12ee 0x16c02c807d083a) (w 0x213c11f84c9090a 0x1a0c08580e510d6 0x57c16d867b0cfe 0xcec3bd436b84ba)) (q (w 0x28d42f58c6f0eee 0x11d41b18ba1116a 0x3c009849715a2 0xcee20e881e8027) (w 0x3a009c0130515 0x4cc395428b8d3e 0xaa419d41338eb6 0x1afc16b8485158a))))) (q (q (q (q (w 0x644b642a98cfe 0x4c200cc40d0622 0x29400c81318822 0x76c1548615047e) (w 0x57c1b581d90cba 0x1fb43b387db04ba 0x1e0200cc8b506a2 0x665d080191dee)) (q (w 0x1e5c3cd84c309c9 0x3bc00c879d0553 0x47458c84750eda 0x2e84009828b001e) (w 0x280c15e8cb68033 0x3be0078ba10a3a 0x379219dcdf705b5 0x97419d867b0216))) (q (q (w 0x1c7410187810346 0x17ac007805508ea 0xcee518877c80ab 0x1543b68063126a) (w 0x64077876f116a 0x31bc009828b0c12 0x185c55440138ee6 0x28c43e987e312f6)) (q (w 0x11c451c878104ba 0x4c54c8307116a 0x1dbc45f876d001e 0x1dec0b087768033) (w 0x22d4238825d00ab 0x2b0a077c497001e 0x1cf42bd8a7b0bb6 0x15c1cb83770822)))) (q (q (q (w 0x1f9c4bd881512ee 0x33e43b680ef0faa 0x6424b8013116a 0x22d43e540ef801e) (w 0x1f4c0b087e28517 0x365c24b825d1dee 0xa2c42283c70eda 0x2a6445a847101de)) (q (w 0x3c0098609057e 0x1df200cc76f0032 0x4643c082a91dee 0x6438c8b190eda) (w 0xafc54c846f08e2 0x6600780130c12 0x250c52b842f1765 0x2a6445a846f08e2))) (q (q (w 0x6600780130032 0x11c400c849700a9 0x1e043b7825d116a 0x3c200cc00f0026) (w 0x1de4658877d02be 0x1c6458c876d0232 0x2a643c0876f0032 0x182415f846f08e2)) (q (w 0x1dcc0078013116a 0x65466580ca8033 0xafc1e3816d031e 0x7646108c6680ab) (w 0x44c19d81131496 0x22d402a876d00c6 0x1afc66180e48197 0x1f8c3ec8b530986)))))) (q (q (q (q (q (w 0x9c205839712f6 0xc243e5842f016a 0x200c5e382d6804f 0x1b1c35f81e70d0a) (w 0x1f4c2618b531792 0x365c12e80270f9e 0x22d408785cf1926 0x2a6404380cb078e)) (q (w 0x4c00782bf0032 0x2d43a240278c12 0xe5c20884250816 0x1e743cc897b12ee) (w 0xf1c18480270f2a 0x4c15f8a99116a 0x1812013c00f0c12 0x1ddc45a897b0b62))) (q (q (w 0x1db403184970ef6 0x6454c80cb004e 0x9e00780130c12 0x2692043c5eb1ce9) (w 0x9c677808700c6 0x6466686090032 0x1dcc00780130c12 0x68476980088027)) (q (w 0xeec2bb8d99052a 0x36c17240198572 0x273421d81ed19a6 0x22fc08e8c410032) (w 0x3c30480130572 0xae45ee8bf48033 0x21e46787ca804f 0x11d41b183690e2d)))) (q (q (q (w 0x32e2f6811d0a7a 0x4d2072c8cf19a9 0x28e4072812d0fe2 0x3c00980190196) (w 0xae45148d988033 0x665d080188197 0x13d46cc85750da9 0x15dc06540e589fe)) (q (w 0xd7463640ef8776 0x394568847506d2 0x4c30485ed0032 0x5145234019801e) (w 0x182400c82b912b6 0x4b4043800f0026 0x3c00982b912b6 0x6a443b40e58c12))) (q (q (w 0xae40a1884505ca 0x4664f0876c81e3 0x11c454c80f101c9 0x3c30480130032) (w 0x3964fd877a8033 0x2a6c15c827b1501 0x3c30480130572 0x5860f688e281e3)) (q (w 0x182400980f100c6 0x324a078c0190bd6 0x1824078801900aa 0xae40788119001e) (w 0x15600786090026 0x256c096814515e5 0xae40788055119e 0x15600786090026))))) (q (q (q (q (w 0x4660a18da700c5 0x6400980f100aa 0x6615e8c408027 0x15600c83d90885) (w 0x3c009859b0c12 0x182408e801881e3 0x2e8400780130b36 0xa0c1e980188287)) (q (w 0x182407884310286 0x6600780130b36 0x32b202ac59b00a9 0x18c15e81951226) (w 0x182400c85eb00aa 0x2f200cc00f0026 0x253c1e98b011da6 0x2bf460d8ba11882))) (q (q (w 0x2d1444a8275035e 0x367c15c86d506d2 0x4c2cd86090032 0x3ec0904019801e) (w 0x211406780d50012 0x74c03140559896 0x87c02a80cf8bd6 0x125c0dd88a51b0a)) (q (w 0x136c7288bdd035e 0x166c15f8b450b86 0x15654c84710a4a 0x6bc5ee837315f9) (w 0x11bc15f869500aa 0x4c2cd801908e2 0x3542009c00f0c12 0x264c4ac8b8d144e)))) (q (q (q (w 0x17b465580198fd6 0x3c615e8dca80ab 0x3c0a1c9950012 0x22141c0130c12) (w 0x264c65189591b96 0x86c14184970a7a 0x4c30480550bda 0x227c2588c3080ab)) (q (w 0x21541dd80af0fd6 0x17b402a8005000e 0x210c00440558026 0x7c40318eaf04fa) (w 0x86c4728a35132a 0xa0e1b185eb04d6 0x41a145c21b14a5 0x3c449f828b0172))) (q (q (w 0x62078c9951546 0x11d414180f1092e 0x9ac00780551742 0x211200cc0130c12) (w 0x2cb417b827d00c6 0x11c415f899d1946 0x182410d826b0032 0x319a00cc013001e)) (q (w 0x3bcc304405580d6 0x6600780130032 0x125c25a843b0815 0x2e43f58b6d04de) (w 0x2e8406580ef0b76 0xae4135821b1882 0x32c73d873a8197 0x182410d800f0032))))))) (q (q (q (q (q (q (w 0x643048b610026 0xeec0a140198026 0x125a065c59b1b9e 0x182462e80cb1de6) (w 0x3e00780130032 0x3c4e6811d19c1 0x660e9876c8027 0x23743b740cb80ae)) (q (w 0x3c60fd8b4281df 0xf942c08089013d 0x50e0e88a6c813f 0x13520e8c9171661) (w 0x108c348426b82aa 0x22a43b64283883e 0x32240cc849a8517 0x14ec0f78cb5039e))) (q (q (w 0x1bc027814a8553 0x171c26e86548613 0xde4243433b8b96 0xdce1ad838e86d7) (w 0x6840818c2d0399 0xea60d881cc86f3 0x26221f2c0ff1a9d 0x14ac54a441f8a66)) (q (w 0xc2618480728847 0x2892213c5a113cd 0x60c269443b800a 0x17e420b89e88887) (w 0x37c3fc8074898b 0x13fe1b28b648993 0x36609580d900d9 0x242a2c0c32d0059)))) (q (q (q (w 0x78444e45b18bf6 0x175e2fe8b9c8b77 0x17ee10c82911655 0x23e080808f0699) (w 0x12fa302c1b7008d 0x16243df46098a76 0x1956080847e8c2f 0x19760f880570ed9)) (q (w 0x1eaa33fc85b0ed9 0x14d448b4689841e 0x1d2405387928d1f 0x44e08989da8d27) (w 0x170a254c4a9092d 0x1a5e4f3869594f6 0x16841dfcce1077d 0x1ace43888148d3f))) (q (q (w 0x282235bc51d196d 0x15b235fc50306b6 0xaf42f146c396f6 0x278c18e84b68d8f) (w 0x1b7e0cc8e7c8dab 0xfca378c5eb16d5 0x21c441e46f58d4e 0x1c662f589988e2f)) (q (w 0x67a38ec02500e9 0x33720cfc5eb0332 0x8c03945558aaa 0x1ca64a887228e3f) (w 0x182a1d3c023074d 0x39d4031472f84b2 0x48a39dc5eb0e6f 0x1f1c3bd47898136))))) (q (q (q (q (w 0x1d6c3b8877d0eee 0x1e5e03184388f2b 0x26a23ccc2770b95 0x1bca3e1c50f0be2) (w 0x2d2c74f47c786fe 0x6543b647cf912a 0x1f5e5a588948fa7 0x2d8a3fec0950445)) (q (w 0x20060d481b5195a 0x20260af883f0475 0x1832407c07d0c19 0x60453748238452) (w 0x210629a88e2907f 0x1352421cbdf01d5 0x1a6c41e4855846e 0x210e4218ae490ef))) (q (q (w 0x1582394c3390e51 0x24c1e0489f99be 0x1a421e0c3d3089e 0x1b2220ac413082a) (w 0x222c5e5444f90ee 0x1c42364c4190912 0x125460747118546 0x1b3c20889fc9117)) (q (w 0xbfc24687210e4a 0x22ae43889a69143 0x1e821d4c1a10751 0x1e0a45ac7ad04ba) (w 0x23c4467449f893e 0x1aa246ec8710d72 0x14ac46648df830a 0x249e10789bc9217)))) (q (q (q (w 0x2b820e4c1e10391 0x28bc1a6492b86b6 0x333a49ac0070202 0xcb449d493f8282) (w 0x48206ec0dd01c2 0x18c20640f781ee 0x34a44db806e865b 0x234e3fc88d29277)) (q (w 0x1384179832b1e05 0x320a4a8c21b1afa 0x14e4657495d83e2 0x1b0e24686c292cf) (w 0x31e24b6c3fb0f2d 0x17ac6ab8c590352 0x1b408b814a92df 0x6d40d982970bca))) (q (q (w 0x261e15e83090352 0x261e4c381f919a5 0x262645586f915a9 0x35f44c3c98714d9) (w 0x25bc00a821b0656 0x355c05982451ac2 0x171c4c385a69333 0x35844b780151332)) (q (w 0x355c05982f3048a 0x1de4450877a802b 0x2286438877f0eea 0x250c4b7c1f905cd) (w 0x1df24c3c12d13e2 0x1c9443885fd1a5a 0x2cc05287430832 0x355c05d87790eea)))))) (q (q (q (q (q (w 0x26a605d847e9333 0x3aec4438a99020d 0x104457649b196be 0x1dfc2b685870b8e) (w 0x26a41f287210df6 0x135c0ce89b1125e 0x12fc652848b0936 0x80c2f580151332)) (q (w 0x91c12282190436 0x566ab801d0166 0x1dec3be8a790f05 0x1d0c5ce87749333) (w 0x2cc05d8987125e 0x22824d4c2451aae 0x26c651c89d71a5a 0x2ec052821b1352))) (q (q (w 0x26a600a82451aae 0x117c49084f70bbd 0x140423144f788ba 0x3a7c2ee83c3052e) (w 0x2d9227bc4f71aba 0x114674f85db08a2 0x11442f28e650bc5 0x114627b828f0522)) (q (w 0xa3c53e835f0bc9 0x12ec26d8b2b110e 0x26c422888d90936 0x86410d85ed1352) (w 0x2cc1228247014a 0x355c00a801d0176 0xd7e0f08938803b 0x20d40f685fb0399)))) (q (q (q (w 0x2ec123876d0436 0x114600e80151aae 0x86c2f6853b1141 0x5405d84f7814a) (w 0x74228876d106a 0x761228d57048e 0x1ecc3a486c90f61 0x13042a781e10f76)) (q (w 0x21c42448c951752 0x21ac45089d71962 0x21c4391883d11aa 0x1d0c364877488a3) (w 0x28e465887770efe 0x2cc4c3887108a2 0x355c05d8015003a 0x7610d80a5048a))) (q (q (w 0x1db42f6853519a9 0x9144388987003a 0x5600a8d570166 0x760f68d6d0399) (w 0x334c228c92f0229 0x7e431081148a03 0x74696876d0a02 0x561228247002a)) (q (w 0x1dd227fc35b09fd 0x30fc2e383a507f6 0x15c425185870b1e 0x1dfc30c88c90ada) (w 0xbec55981528a03 0xe5c0ac8405168a 0x228418883cb0b1e 0x15b42b884a10946))))) (q (q (q (q (w 0x208428089d71192 0x1db445587230df2 0x66c624895d10e2 0x130426e84990ef2) (w 0x80c6be88430f06 0xc40018247014a 0x86c3bf8245002a 0x161c5b2898882b3)) (q (w 0x3b3c50b85e10086 0x14ac15e80790336 0x80c3bf81591b3e 0x2fa0acc0150436) (w 0x1d921e5cb451696 0x2bf4228450198b6 0x2fbc0d8837888a3 0xde600a80030206))) (q (q (w 0xea612383a90029 0x31dc5d081311399 0x2c344a881b50bca 0x21c42f583a919c6) (w 0x7443d81d7039a 0x6841228003048e 0x56410d8379002a 0x86400a8003017e)) (q (w 0xde61ea83c48263 0x1db2098c1310ed9 0x761228247003a 0x4c405b824509ed) (w 0x54123881d1632 0x1dda00ec01d0eda 0x1be42c3856f0742 0x48406888ab0b8e)))) (q (q (q (w 0x1dd4024877f1ac6 0x33bc05b806301f6 0x4b4171898718de 0x54001821b0406) (w 0x34600e81bf048a 0x2d92098c0fb1d9d 0x16f4652853d034e 0x11a41ae83691882)) (q (w 0x329429e41a785ea 0x178c2f285bd0a46 0xbd44b685ed034e 0xc1e583fd05e2) (w 0x6ec1978c68834f 0x168429782f7036a 0x69c2e585530b8e 0x56400e81bf0262))) (q (q (w 0x86c10c8247002a 0x1df21d4c5e5048a 0x17f408a43d59792 0xf560ec83d487fb) (w 0x34414b803b037a 0x171c2ed85cb0982 0x4c41d48247034e 0x9140ac801d037e)) (q (w 0x4c610d80150432 0x5409882911d9d 0x69e1fb8a008263 0x564148c92f19a9) (w 0x319a068c13101a2 0x69c3fd41318612 0x25b47678e7108ee 0xf2c1ec832b06ba)))))))) (q (q (q (q (q (q (q (w 0xc62785c70b8a 0x18c23e80be834f 0x171c7678d40817f 0x2fc439845d0796) (w 0xde42e340bf8006 0xd243024309977e 0xa3c14681a7017e 0x5400e81bf01a2)) (q (w 0x169c17a821b0432 0x254205fc2450b8e 0x9140ac80bf13be 0x34414780151d9e) (w 0x6c40db87c4817f 0xbcc17a838f056a 0x2fc0318ecf0b4e 0x6fc068828f0b8e))) (q (q (w 0x91400a8159003a 0x1df42728772802b 0x56400e8c6f017f 0x91410d8d7d0982) (w 0x344147828d08a2 0x1dca0d3c159003a 0xae4637877d0b76 0xa7400a8411034e)) (q (w 0x353c0ac801d01a2 0x56068828d051e 0x1e0a00ec32706e5 0x3463be87730a26) (w 0x566096806b19dd 0xca20d3c9890efd 0xa2210cc0030096 0x68c6d7428990e2)))) (q (q (q (w 0x17ac56f800e8347 0xd262fc8c848653 0x1c1c56482530b0e 0x2b2413783290e96) (w 0xb0c2f085e50b46 0xdcc0f68c2486e7 0x2b2a1b9c7810bd6 0x2e6a1bcc1ed0bd6)) (q (w 0x74c0b582430332 0xea60f685eb0de2 0x1c3c3aa8aa70ea1 0x18745b784250ffe) (w 0x9bc1d48d0517c2 0x5ac0d7819904a6 0x245c37881d305c2 0xdcc3c086b90bd6))) (q (q (w 0x206a137c76d03da 0x32c21b9c3770aba 0xea62f583770aba 0x9bc0f685eb03a1) (w 0x14ac70541d1837e 0x2d24351426f8586 0x237416189bf0a56 0x1e0a1e5c5eb0d72)) (q (w 0x1db408a85f31b1a 0x1df21fbc27103a2 0x7441fec76d07fa 0xf2a1fbc3f708a3) (w 0x9be35c81fb04de 0x1db41fb8451022a 0x37a4693411583a2 0x9da1e5c53b110a))))) (q (q (q (q (w 0x167451f8ae50866 0x30221fbc5331d26 0xfc2219c16b0a76 0x48a228c419014e) (w 0x9c4564447781d2 0x5600a824e89cb 0x2227bc6f30f05 0x1b0c3dd451398f6)) (q (w 0x14f643887b70f6a 0x168e29d816d15f5 0x1ce200ac0150491 0x7840ef87e3113e) (w 0xedc5cb84968b4f 0x346c63745bb9866 0x177615f8afe8bb7 0x21c2099c1330ee5))) (q (q (w 0x11f41c445fb822a 0x18162cd857a8713 0x2d5a30cc5f30909 0x14ec65a46218bea) (w 0x144e6e585128a77 0x22a361c5fd19d9 0x17cc575408b8bf2 0x1c1e17888448d93)) (q (w 0x68a047c007011d 0x10c403d41a3997a 0x476179811c80f7 0x20023aac0951705) (w 0x14cc2aa47b18362 0x17c62f889228aab 0x151a3ddc5f71cb9 0x5041d545478c02)))) (q (q (q (w 0x169e0ec85a68757 0x1a7a2d6c5f90b59 0x21c416c45f98b7a 0x16ac04542d98596) (w 0x18062fb8c4c8117 0x2a8234fc5311375 0x17d438845ef8bde 0x9be13788708beb)) (q (w 0x10ea2fec5fd1639 0x3f41d5443b8172 0x17e62cd85f88757 0x1e1a388c431183d) (w 0x105c1a447878666 0x1bbe08186ee8693 0x1dba073c14d01cd 0x45408f47c5921e))) (q (q (w 0x1de469a88c4822b 0x47e3ba87810efa 0x4523f1c1ed1a21 0x139408a469d8d3a) (w 0x2cc2272c8b31b5a 0x4541fe81ed19e6 0x45413889dc8ff7 0x125c3fd81690012)) (q (w 0x27bc1fe81d1117e 0x13941fe81d1117e 0x74458c811504e2 0x1a3456041d187fa) (w 0x22cc40a47fb9032 0x7cc34e47ff9036 0x22f234ec7ff07fa 0x1fe441584390712)))))) (q (q (q (q (q (w 0x2a142c0806f064a 0x16740e5804b1276 0x139466089ef0e7e 0x5140e8869d0006) (w 0x9c40f982e7028e 0x732025c7ff022a 0x7440f9804b032e 0x12e4598dad0ffe)) (q (w 0x12c0968dc505cd 0x12e459811504e2 0x12e0258d5f07f9 0x4540258d9f0f05) (w 0x1a3c45140838106 0x45413880830eda 0x337c536404b8096 0x6e40d8855d0b3a))) (q (q (w 0x1e5a041ce8f179e 0x4562bd8bff07ea 0x48c021845519fd 0x20ac1ee8819025a) (w 0x21c408a84970a0e 0x456208804b06ee 0xf7409182190219 0x6c417b8b4b0722)) (q (w 0x72e1c587f9036e 0x4f43db84570f41 0x12c438812d0396 0xe7430c41cb853a) (w 0x7463df87b70f42 0x9c6338886b0911 0x38fc3f48c030e71 0x1cc40ef889c8713)))) (q (q (q (w 0x17b2138c2710712 0x6dc0d587f9022a 0xb240dc81b10aba 0x171c0258e8f179e) (w 0x69a041c4dd0106 0x27a420885c70b0e 0x2e4c025820310e2 0x2e4c24c8ea51d1e)) (q (w 0x6c42ae83770106 0x20e74789d50372 0x1f6417f81c70949 0x20843b88457050a) (w 0x21c42f487230c36 0x34a208ac04b0eea 0x1c9c0a0824f0176 0x6c4633806f1a2e))) (q (q (w 0xb242608115036e 0x15445c9876d0096 0x275410180830a62 0x1e2a08ac29d1d1e) (w 0x4545e780150e4e 0x6dc0d880830aa2 0x9c40e840839d1e 0x1fe466f84590396)) (q (w 0xddc208829d10e2 0x12c164882b064a 0x172c1ed85610406 0x156429885eb043a) (w 0x15dc3b681b90362 0x35f45c989d50b8a 0x283a041ce8f0106 0x234c4438cab001e))))) (q (q (q (q (w 0x363c4f5896509ba 0xaf45e7859b112a 0x6e474781b10106 0x268c3c040838d1e) (w 0x14ac4f541159162 0x4565a981150efa 0x1aec51e88b10c39 0x373c3b84115822a)) (q (w 0x161c2e3866d07ea 0x18642ff86c904a6 0x1dcc156847d0eee 0x27a0e3c75b0096) (w 0x27e24b83af0b3a 0x191c3958a9f1d26 0x121c3be83770702 0x71c208881716a6))) (q (q (w 0x17ac0258773055a 0x4543c1822f0be6 0x1d0c3ad8a610652 0xab412d8a66838f) (w 0x3c20e5c76f0be6 0x7ec20f8a69013e 0x2d4c243877d06ee 0x72c3b985f30bd6)) (q (w 0x4543c1822f038e 0x1d0c3ad8a610652 0x1e0c2f98411102e 0x1d0c5308329022a) (w 0x298408a87830d16 0x25da04fc3290e86 0x6d463940f194c2 0x240b581a5114e)))) (q (q (q (w 0xeec1ff818f0c12 0x27a08ac97f092a 0x74c09481a580c6 0x6e40d78c0f1202) (w 0xf8c19481bb036a 0x11f450483af0af6 0x4ba0e3c5eb05ea 0x1e0a097c12d024a)) (q (w 0x1e7a0e5c743045e 0x7463fa875911da 0x2d4205801f1aa9 0x240bb881c845f) (w 0x1d542f58063045e 0x74435c8d6a845f 0xd4c1bb86ea83a3 0x256c4a14271890e))) (q (q (w 0x8bc0e88271025a 0x187435d87050e1e 0x2eec35c85eb185e 0x2b441d7857b0b0e) (w 0x2ffc1798a370eaa 0x187435d827083a3 0x8be35c85eb1286 0x102c188801f1811)) (q (w 0x12c1178063016e 0x2ffc17985eb03a2 0x74656883af1776 0x5ac0ea81f11a1d) (w 0x7440318bbb0bd6 0x19c4c78794845f 0x384015812d0282 0x30242578c8701c6))))))) (q (q (q (q (q (q (w 0x8bc617808d0816 0xbcc2f58063031e 0xf8c5dd8a3717fe 0x11f40e383af0af6) (w 0xec095406783a2 0x72a084c10d0212 0x19c4a18ad11776 0x9ec5bb809e80cf)) (q (w 0x15ec1f18bbb0652 0x19c0258c2f0f92 0x51c3f141c7875e 0x6bc2ac8ec0845f) (w 0x4d437881d3095e 0x18c0f686b9045e 0x71c0318dff0bd6 0x12c617808d0816))) (q (q (w 0x2eec5688bff00ce 0x19e0e883af146e 0x39d442d881b0d19 0x74c1e381ed18de) (w 0x6842f58cfb053a 0x161c0c787831096 0x19c0e883af0af6 0x256a0e3cad1146e)) (q (w 0x4b44a18a61056e 0x12fc00d840a84e3 0x3bbc04f42c9861a 0x71c03182c91096) (w 0x2ffc51b81d100ce 0x241a033c5eb075e 0x34941a986bb0d5e 0xffc61c81150eee)))) (q (q (q (w 0x27e42d486b9072e 0x9c4033847d0bd6 0x244c2f241158436 0x21a0e3c195057a) (w 0x86c13883291d86 0x2f042054087822a 0x260c17b8577060e 0x102a08ac3290bd6)) (q (w 0x171a0e8c57b0b7a 0x9dc0e883f50aee 0x17ac25b8c3902c2 0x2f610f821b017a) (w 0x1db41ea821918cd 0x2e42164c14b14c2 0x207416482b513ee 0x130426b84af0b7e))) (q (q (w 0x2cdc0b087988593 0xfe41ff857b0592 0x21c4258eef017a 0x2ca2043c21b0bd6) (w 0x39cc73a80bd8056 0x2d5442584031dde 0x17ac55b8063096e 0xac07342c98862)) (q (w 0x17ac7778e751ce6 0x16fc00480631a7e 0x2adc10f857b0592 0xae04384310bd6) (w 0x3bbc73a8a210179 0xac200884b02c2 0x19c2f58ab70862 0x27e2015c08700c6))))) (q (q (q (q (w 0x534643898d038e 0x207473a81611442 0x19c19485eb1dde 0xac043884b00c6) (w 0x13c15d81288057 0x3240638484810f 0x21ac334823b0482 0x22bc05ec83d0bd2)) (q (w 0x12fc0aa87430ede 0x63c1868063096e 0x17ac101821b0056 0x271c223402b893a) (w 0x1ddc6bc88af0672 0xaf466840c9893a 0x28b407480c881cf 0xffc25b847d072e))) (q (q (w 0xae01585eb0b0a 0x1dc43c183590ee5 0x7bc677881b0193 0xf3a164c1d9031f) (w 0x35e43c1877d1962 0x161c26088a509ae 0x16141ff84b70afa 0x13644a243258bd6)) (q (w 0xddc637848686b3 0x20f421182c310d6 0x2944297826f0bca 0x12dc1ac82f713ca) (w 0x11f41cb83ff0bd6 0x61e0c385e484df 0xc94640826f0a4a 0x9be03383290b0a)))) (q (q (q (w 0x53a192c55318d1 0x154c04f812b00de 0x18c19481b50376 0x7f405f43598096) (w 0x104096814f037a 0xca41ac81290256 0x12c3b680630982 0x27c205fc1a5009a)) (q (w 0x1d0a10cc12d0432 0x2fc14e8781168e 0x34a414483f50b8e 0x90c00480670142) (w 0x18c4d5876d02de 0x88402584bf02d6 0x9bc1ff84b70776 0x45205fc5eb0056))) (q (q (w 0x14ac2978d0f048e 0x21fc0d242898bd6 0x179416381ab0362 0xca42f5859b0512) (w 0x16fc201824e8513 0xd662f584b9097e 0xe261fc84af0b95 0xe240e8c1d1096d)) (q (w 0x17ac1ac82470486 0xa242d443598af6 0x15ec137806706b2 0x337c0a14289817e) (w 0x179421181ab0362 0xbdc2cd852f1a1e 0x19c19485eb15f6 0x5c20a1c0bf0af6)))))) (q (q (q (q (q (w 0xbdc29485e5122e 0x14bc48c4359955e 0x50c1ac8171022a 0x19c19485eb0b36) (w 0x30bc04680050af6 0x9bc01580bf0512 0x50e2f581d0822b 0x6b40e8c129013d)) (q (w 0x31d419485eb03a6 0xd660b8827703da 0x4a21c8cc6f0f29 0x2d541c88053122e) (w 0xca423e85eb06b2 0x664445435982e2 0xd642968858873b 0x5c42578389073a))) (q (q (w 0xd661fc847d0bd6 0x127a1c4c5eb1811 0x4b406843c788fa 0x14c0918b77079f) (w 0xca41c4876d078e 0xb840168130878f 0x6a40d580630eda 0x2be4445839d003a)) (q (w 0x12e426b85bf078e 0x2adc17b814306b2 0x224046811513f2 0x30bc00280070f92) (w 0x9bc05f857b0512 0x19c23e85eb0056 0x17ac0d48d68803b 0x2840e8402b8d5a)))) (q (q (q (w 0x11f40028edf017f 0x45603180670652 0xbc408a802d18d1 0x6b40d786bf1412) (w 0x17ac0ce81a90356 0x45623e876d00c6 0x240401f81b9017d 0x303c2858505000e)) (q (w 0xca40158063022a 0xae2f5847d00ce 0xfe1dd821f0b09 0x2fe0968109025d) (w 0x34208ac37d12e5 0x4c6004812f8432 0x3b7c0a1c3cf1839 0x11f401583290262))) (q (q (w 0x1fac03380a10096 0x27e413983911d06 0xac033847d0bd6 0x4c612781150096) (w 0x84004804b025d 0x9cc1978cb90eda 0xac00e85c3129e 0xffc1fa824f0fd6)) (q (w 0x94408a81311356 0x4c6198882e825f 0x74613e81d500c5 0x93c02585eb025e) (w 0x7462f581d0825f 0x7543b68e9318cd 0x19c2f5812f03a2 0x1a82097c24f0096))))) (q (q (q (q (w 0x3443b641d183e2 0x2fc0eb804b0433 0xca423e85eb0142 0x7440d481b10096) (w 0x9440eb806284a3 0x19c2f5812f0352 0x4be08a87eb0056 0x53c0eb8e930431)) (q (w 0x4a4095810d0082 0x2fe02580bf0bd6 0x1340a7810d1839 0x25a4509404d809e) (w 0x13840e7832714da 0x2fc04181b10356 0x7419485eb009a 0x454025847d0056))) (q (q (w 0x172c69487eb0142 0x27e41fd8585048a 0x2ec05b80670802 0x4bc05b809f025e) (w 0x91c20085848107 0xcbc2bb89ae817f 0x1ec538843110c6 0x7403385a904e6)) (q (w 0x20c0318169017e 0x534032888080f7 0x90c1fa80e101c6 0x1ec2be857b0012) (w 0x28c04f806302d2 0x1fac02580670bd6 0x3b02032c083017e 0x216c03dc1ef19de)))) (q (q (q (w 0x240cb85eb03a6 0x5a402587eb0bf6 0x432051c08300c6 0x245c0e98129032e) (w 0x399c0a7804d03de 0x50a071c04b009a 0x5d476f8c671d26 0x11f42f580e30eda)) (q (w 0x12c015801d0652 0x28c05080650106 0x34208ac7eb00ce 0x4a40d881b9119a) (w 0x38c3b681751dbe 0x250c02585eb009a 0x19405180a1022a 0xac00e80670652))) (q (q (w 0x20c02587eb08fa 0x5642ac80d0809b 0x6bc0d481ad0eda 0x246a88169002e) (w 0x12c2f58eef0576 0x3b4c6f4817480cb 0x92c2df8065020e 0x264c10d8a2b0b52)) (q (w 0x1fac04180bf009a 0x74033847d0bd6 0x2f243dc404d8056 0x13042e382531496) (w 0x2d1420583310aee 0x1961c98cef10e2 0x27e426f83f50661 0xe4c1b682f700ca))))))))) (q (q (q (q (q (q (q (q (w 0x7640d981b50526 0x238c0ca8e751a4a 0x17ac48b832902c2 0x7bc1c9813080cb) (w 0x2852041c1b3036a 0x4b440a40a38bd6 0x4c41bb839300d6 0x20c0e981af035a)) (q (w 0xca42f580a3125e 0x5640378ec08107 0x16fc09c81d3035a 0xc9c49785eb122e) (w 0x30bc1fa808309c2 0x19440385a9000a 0x11f4001834f0036 0x5cc0bb8017003e))) (q (q (w 0x19c00e802b009a 0x20c2df81390592 0x16a40028c2f07ea 0xc1a78065100e) (w 0xac00d8017003e 0x5dc48b806708fa 0x7402681730bd6 0x38e67786b280df)) (q (w 0x20c2df81391d26 0x245c0028c2f07ea 0x1bc0f88b4306ee 0xd3c03288070b52) (w 0x6c00b801f0006 0x11f4015817302ee 0x17ac033804d003a 0x319c1c4876c8037)))) (q (q (q (w 0x17ac1c88e93003f 0x16a400d802b08fa 0x196033804d100e 0x7b40e781ab05c1) (w 0x1be2f5806304ea 0x16a400d8065013e 0x196033804d100e 0x6c0328acf003d)) (q (w 0x20e00d8388803f 0x45605080890fb9 0x6c40dc83731029 0x53c60e87c90212) (w 0xca423e85eb19de 0x45400f887100ca 0x4be033808300c6 0x1b4098c12d19a9))) (q (q (w 0x1e6469484e1064e 0x3b7c3e48c2f07ea 0x7c438847d003a 0x16a4749808300c6) (w 0x1342f58067100e 0x4e6032812f009e 0x3a4c09c81311839 0x20c0318115025e)) (q (w 0x16a4032801f10e2 0x19c19485eb100e 0x21c0a5401f809a 0x3a4c1484065829e) (w 0x6b413d81290292 0x1944b182b51d2e 0x13419485eb025a 0x1360338115003e))))) (q (q (q (q (w 0x1964b182b51939 0xdb440d871d05ed 0xd3c40a83770aba 0x6a40d6819b0012) (w 0x206a041ca61052e 0x1acc1bb855d00e2 0x21c404181b1036e 0x13476e8a6100ca)) (q (w 0xac19485eb1d02 0x45400f803f08fa 0x271c082403f80ce 0xfc07486610eee) (w 0x18a015c47d0056 0x6c00f802b1aaa 0x18c4f8401b8bd6 0x7444f588cc803f))) (q (q (w 0x7419485eb0a56 0x1094409402b8036 0x1dec48e8770807f 0x12c45586db0eee) (w 0x6ac0e981a4809b 0x1962f582c70362 0x20e096812718dd 0x3b7c094814b00a9)) (q (w 0x1db40ba8727022a 0x19c2f581d300c6 0x6ec0d7804b003a 0xca403285e5036a) (w 0x1fca02ac47d0036 0x17ac0e9805500c6 0x17940da81af0096 0x6c1948a3d00ca)))) (q (q (q (w 0x754026876c80ab 0x14340da8055017e 0xca42f580650bca 0x1df2026c47d0036) (w 0x1f1439088031a92 0x15646787790f02 0x1e42032c7c50f01 0x35243c04067916a)) (q (w 0x161c02a40878ef2 0x134403859b003a 0x21a02ac02b0036 0x233c3be87211006) (w 0xb9c0968b52810f 0x233c41e886b03b2 0x2fc39a854e817f 0x233c30e86ed06fe))) (q (q (w 0x166c043877d04a6 0x7402a87810b0e 0xac02688070b36 0x36a45ea402b8036) (w 0x11f42928a08809b 0x148c0c340558bd6 0x6c015832900aa 0x6c1948a3c8057)) (q (w 0x1d2440687b880ab 0x1d12043c7b50f7a 0x1e7205fc74f1012 0x57c05e403f807e) (w 0x44c05f803f0ef2 0x17f43f6403f90e2 0x178c2c3803e817b 0x9ec15e876d1722)))))) (q (q (q (q (q (w 0x305407382030436 0xac02a81c700c6 0xca42f5801d0036 0x2840a7812a8037) (w 0xae13881ca803b 0x3b0201fc21b00c6 0x34940f78cef0d72 0x17ac01f88e302c2)) (q (w 0xca400d85750d8e 0x15640d80e2807f 0x238c0b08d2503de 0x2a7c00e40a18bd6) (w 0xd6c27083611a8e 0x2d14214842d0a4e 0x17ac13b85c70b8a 0xec67f401d88fa))) (q (q (w 0x14840de855d0a0e 0xd841a540bf83f6 0xee0dd803b0a0e 0xbc1fd83f90041) (w 0x241788acf129e 0x11f4021834b1a8e 0xc92017c063052e 0x2d142e1894f065e)) (q (w 0xbc74a8e3b0a0e 0x5cc00e80bf0076 0x87c23e85eb092a 0x18c01f82970436) (w 0x6c2ba80a10eda 0x2b3c04f401d8652 0x250a017cc6701a2 0x319c017812d0c3e)))) (q (q (q (w 0x9dc0fd8990805f 0x279c57284d70852 0x1db400e8497005e 0x17ac01f80a100c6) (w 0x6c2ba86c70436 0x335c015401d8652 0x348c5c58b528057 0x11f43bb8d790efa)) (q (w 0x250c30f89f0805f 0x18c015802f025a 0x6540d781a9092e 0x122c00e8185033a) (w 0x6c2ba86c70436 0x2cec078401d8652 0x31bc43882770f96 0xbe48b80628057))) (q (q (w 0x15d410d85eb0056 0x6c00e82b50576 0x15642aa81a48057 0x17ac24b802b0aba) (w 0xaec0dc81b1051a 0x21a015c01b003a 0x233408983531cde 0x1574270403f90e2)) (q (w 0x1714214842d1056 0x1db413b803f0b8e 0x125446b86ad00c6 0x6c40dc8c6f0056) (w 0x1b1c00e82b50576 0xca42f585750436 0x1c4536401d8036 0x102c218814b0d5a))))) (q (q (q (q (w 0xbd42bf83110b52 0xd2c69383bb05e2 0x3b4c021800919fe 0xad415d81b111ae) (w 0x67424a82930076 0xca4073847d0bd6 0xae00d801d145a 0x17ac0d281951229)) (q (w 0x26443cc403b803a 0xa4c66480630352 0x135c52c83f71a4a 0x86201fc5eb1d1e) (w 0xec15d8293032a 0xca400e80e7007e 0xee00d802b092e 0xfe2e083f50afd))) (q (q (w 0xebc26d8acf1935 0x33a42bf85c3020e 0xd3c24b8a2d0652 0x6b40d7847d1136) (w 0x225c01f82b50526 0x12f463d8bd88087 0x27a043c5eb0816 0x16fc043830d10f2)) (q (w 0x335c01f80430ae6 0x18c14981af0352 0xec0b08897056a 0x125c00e8a2d0bd6) (w 0xa4a01dc01b0056 0x33ba01fc2b5193a 0x4b401f89430e6e 0xf6c2d4403f8bd6)))) (q (q (q (w 0xeec25a857f0816 0x6c40838d27039e 0x6546f482930576 0x39c00d847d0bd6) (w 0x72a021ca2d0652 0xfc01d804300c6 0x125c194801d01ce 0x69201dc01b0056)) (q (w 0xec4ca88790796 0x125c00e847d145a 0x172a00ec01b0056 0x10c40378275095a) (w 0x2406a85648057 0xde42f587e30e7e 0x6c24b84b502da 0xfd42158a448077))) (q (q (w 0x17ac01d81d48087 0x27c015804303da 0x32a015c01b092e 0x1aec36c8d23030a) (w 0x19843958381090e 0x2b7401dc7771af2 0x17ac24b802b0582 0x6c0f6848b08fa)) (q (w 0x3982015c1ed0d5a 0x1dec0c483390cc2 0x1be24587770ee2 0x2054043cacf111d) (w 0xac0318661013e 0x2b3c6d3801e8057 0x17ac017401f825a 0x4d40fc82e5005f))))))) (q (q (q (q (q (q (w 0x2984015812d003e 0x412015c02b003e 0x7b435686710d6a 0x1d6c6d480630e06) (w 0x1ddc3c18771013e 0xac101801d08fa 0x1db4283806e8143 0x6ec02981d30696)) (q (w 0x4a45bb82dd035a 0x22405082c1024a 0xac11080070122 0x6c194847d0bd6) (w 0x102a015c04b003a 0x9ec06d830701aa 0x167c24b82e105ee 0x149429781b50ae6))) (q (q (w 0x21f42f285e31c2a 0xca4025802b0586 0x30942f2402b8036 0xca403185eb122e) (w 0x63a029c329182a 0x22037c1d903e2 0x13c6098127127a 0xab475a40a18282)) (q (w 0x1d6c3c1877307ee 0xec29d80a10f2a 0x1bc24b88710916 0x31bc29d80a0817f) (w 0xca42f580bf19de 0x18c029806f092e 0x11f400d801d0056 0x14e03185eb122e)))) (q (q (q (w 0x14c356885d00f5 0x14e015887100c6 0x1bc356803b092d 0x29b44f8848b0bd6) (w 0x14c00e801b08fa 0x96c4d9403b8056 0x1e0c3b887730e86 0x1e0c5f2806f8ede)) (q (w 0x17ac0ea84ad0146 0x125c00e80530056 0x6c01d81ef0d5a 0x7f41d4881480f7) (w 0x1bc09d850d0efa 0x1db43b787730e86 0x21c400e803b00f6 0xee01580531286))) (q (q (w 0x1d0c3c084250b61 0x28f408989430ee6 0xca401580530076 0x1dc43128d788077) (w 0x22ac3b686db0eee 0x14940da84971152 0xb1c04f40538916 0xca423e80530bca)) (q (w 0x1be28683a880a7 0x2a0c2fa881503b2 0x21c43c187710ee6 0xe22029c0531286) (w 0x26ba03dc06302d6 0x29c42d4804305e6 0x2dc1dd821d0afe 0xac01d805300f6))))) (q (q (q (q (w 0x33c2021c01b003a 0x7a4395409f83de 0x324050c7730efa 0x125c42e8cef1036) (w 0xec029806300f6 0x2fe00d801d0056 0x7bc04f8d19039d 0x125c0cc821d017e)) (q (w 0x14c2f5806300f6 0x7400d803b0056 0x2404f80be8193 0x18c0648ca30086) (w 0xec029807b092e 0x10e00d801d0056 0x125c02185251231 0xec029806300f6))) (q (q (w 0xca42f5801d0056 0x202c654401b8036 0x1d7c15687ae803b 0x424092402b9182) (w 0xf643fc8bd68077 0x14e29c876c8087 0x64205fcd3507d9 0x32614382850072)) (q (w 0x250a04cc3170131 0x2982065c12d05ca 0x13ba068c943056e 0x34406540d59bc6) (w 0x32c0f989428197 0x31bc0f98a748197 0x26c07b40db825a 0x39e011839a81c7)))) (q (q (q (w 0x2c340f78d890012 0x4b406580db0576 0x14cc0218b5081b7 0x9cc5ac404389ae) (w 0x12344ec40f1816e 0x106c3a640f785fe 0x21c43e087b30faa 0x29ac5438ea2820f)) (q (w 0x1b410041098742 0x9cc52441138366 0x4a649b800e822b 0x4be002801b1941) (w 0x370a098c2550e5d 0x5ec25141398152 0x10ac204413b8306 0x38c20a1c01b075e))) (q (q (w 0x8dc33c414b88de 0x187422b8c450cf6 0x1c6a0a6c2a30312 0x2714686414f8be6) (w 0x1d0409b874882db 0x12343d3416d82da 0x272c3ba41738f52 0x62441b417b919e)) (q (w 0x63e2cd87ce830f 0x66e6028ce705ed 0x1de20d2c6b710c1 0x1df43c081e10f76) (w 0xb5c0ec8ee0835b 0x24c51541b785b6 0x6f610d89731bf6 0x15820e3c9030659)))))) (q (q (q (q (q (w 0x25720e7c36306d2 0x17d20e8c169032a 0x75654188150a8a 0x75e14e8dcb0055) (w 0x2e3c34885910ba5 0x1874387867b05aa 0x1874376854b099a 0x8062c3834883d3)) (q (w 0x86613282690705 0x1aec24185410bdd 0x379c3ae421f8c3a 0x173c01587610096) (w 0x2fcc11486ca8487 0x17dc2db8d49099e 0x9fc15842298b12 0x8a410c822d0486))) (q (q (w 0x145434886870cee 0x35bc2f7870f0df6 0x17c42fb861d0e42 0x108430e87050b12) (w 0x8663b485f7083a 0x86430e821f1785 0x8663b485890bee 0x8a611089590afd)) (q (w 0x25ea121c1ed1975 0x5411242458732 0x3ac4ea81750eaa 0x14ac48f856081d7) (w 0xdac141897682eb 0x292a123c83d10d6 0xfc2128c1db04ce 0x262133c2ff082e)))) (q (q (q (w 0x1a2c3468a670c5a 0x16cc6c84099907a 0x1ada0c1c1830636 0x32dc2ae426f8cc6) (w 0x9de36a855e84e3 0x22a13ec3e31c21 0x38ca144c16902d6 0x29542f6426f84de)) (q (w 0xac62e8856c851b 0x15c215bc0ed0ec1 0x180c322820b073e 0x146c72b86e30dca) (w 0xdc00881810a86 0x208467a8c45062a 0xd544d386f90e46 0x9a008c48d1cc2))) (q (q (w 0xa9c6b740278096 0x82e2c487c2806f 0x1dfa164c877193d 0x14342fa430798c2) (w 0xc56619877e861b 0x83c4938a5d1d45 0x10745f98c16864b 0x16244ba85b70902)) (q (w 0x187438787050d76 0xf0430243278be6 0x15dc49843299c2a 0xca40bd432d8782) (w 0x14d4473819512c6 0x58415c82e5025a 0x654646417b83da 0x33520bdc04b02f6))))) (q (q (q (q (w 0x4b447883299166 0x12c64682b9193a 0x6a42cd8cf6865f 0xcc615c804b10be) (w 0x12c17287b112b5 0x6d467b434b8572 0xae40258a5b1c2a 0x105c4188482869f)) (q (w 0x17842c387811036 0x94c13a81b5119e 0xb8c1728a770c3e 0x1db423082b90eea) (w 0x45c0a4417b82f6 0xd2c66981f9069e 0xcbc0bd833112c6 0x3b4c0168a0a85c7))) (q (q (w 0x32b40dd82dd1742 0x385445981170292 0xb8c4b1827b1b3e 0x5ec198834b025a) (w 0xb602582b9065e 0x12c425980250041 0x11342f688870012 0x30460d802d0206)) (q (w 0x2e6424b81170292 0x385419686050b36 0xd2c171896304f6 0xcbc0bd83310526) (w 0x9c2010c04b0572 0x22c2012c2f10a52 0xb633088711b3e 0x1dfa060cc810efd)))) (q (q (q (w 0xf445d41178b0a 0xf66cf804b1b1a 0x45a0a4c7e50eed 0x5ee1cb848b0ad2) (w 0x1dfc45284a91b1d 0xb601688b28377 0x1dfa138c8650efd 0xb42f4427b900e)) (q (w 0x1dfa171c66905bb 0x82c3dc412f825e 0x582196c7bf0f6e 0x29944cd41618bd6) (w 0x6c3b780ef01a2 0x18c096821b0406 0x269434940d1805a 0xcc64d28748865f))) (q (q (w 0x34603180d11285 0x33ba065c0cb13e1 0xfc068816101b6 0x34600f8a60807f) (w 0x250a0b0c063143a 0x7bc45440d181a2 0x80c31e86a88697 0xd3e02587730bd6)) (q (w 0x65c49e8453008d 0xd3c2c280691df6 0xd2c24b81ef009e 0x17ac63787830ee2) (w 0x6c0258161007e 0x12c67780d104e6 0x33bc00f81348697 0xd3e0f98b4e803f)))))))) (q (q (q (q (q (q (w 0xd4e0b081ef003d 0xd663c18be50be9 0xd3c3b9803f0ee2 0x4b40b080d1003e) (w 0x80c51b8e9286c3 0x125c0e981850d52 0x1e0c3b8836107ee 0xfc1a585eb0ee6)) (q (w 0x584068801f069e 0x21fa00fc353025a 0xb4672403f8bd6 0xd2e016882c82c3) (w 0x32210cc2190ecd 0x3260bf820f04aa 0x1e021a9c8a70efd 0xedc3bf4361932e))) (q (q (w 0x8962b1822486d3 0x1dfa1b9c57b0efd 0x12543bf43798afe 0xe0e2b185a486fb) (w 0x126a1c4c84b0efd 0x15d43bf43918ac6 0xe662bc877e8727 0xb5216dc02d05b5)) (q (w 0x158c11142d5805a 0xe762b183c48447 0x1dfa1cfc02d0909 0x167c3bf43b78b36) (w 0xf1601685b88783 0x16da1e3c02d0b69 0xebc3bf43cb805a 0xece1d9877e875f)))) (q (q (q (w 0x1dfa1e1c5630785 0xeec3bf43bd877a 0xf3e2bb877e8777 0x17521eac02d0a95) (w 0xb424343db805a 0xfc6016848287bb 0x1dfa10dc21b0efd 0x8743bf43f58b3a)) (q (w 0xb5e01682d6843b 0x12621fcc02d0a9d 0x158c48843fb8ac6 0xffe016897687fb) (w 0x1dfa200c02d1335 0xb44e0440392be 0x10b62b188fe8837 0x1dfa21cc5631559))) (q (q (w 0xb430e444d947e 0x1186016881288b3 0x269a240c02d0e41 0xb441e4483805a) (w 0x121e0168722890b 0x1dfa244c96b0efd 0x281c3bf4495946e 0x126e2b185488933)) (q (w 0x1dfa24fc02d1769 0x2e1c3bf44a38fee 0x12b62b18b148953 0x2f12257c02d16f1) (w 0x30d43bf44b18ac6 0xcfe19f877e8967 0x251a25ac02d1031 0xb43c244b78ac6))))) (q (q (q (q (w 0x12f62b189ee8973 0x1dfa25fc02d16cd 0xb40a844cd914a 0x136660f877e82a3) (w 0x205226fcd4b0efd 0x158c69c44e1805a 0x141e596877e89cb 0x1dfa285c9930efd)) (q (w 0x32b43bf451b9aa2 0x149e2b18c7c8a4b 0x1dfa294c5631acd 0x30bc3bf452d9b1e) (w 0x15166c1877e8a87 0x1b9a2a4cb850efd 0x36e43bf454b805a 0x15466da877e8a9f))) (q (q (w 0x115a2a9cdb70efd 0x38543bf4457805a 0x159644a877e8aab 0x1dfa2b4cc6b0efd) (w 0x1dfa2b9c02d149a 0xb42cb45759c5a 0x15e60168c448aef 0x236a2bdc02d1d69)) (q (w 0xb470c457d805a 0x79601681e48aff 0x2d8a2c0c02d1d7d 0xb470b45858ac6) (w 0x166e2b18bce8b2f 0x20922cec56311e1 0xb4317459f805a 0x16c60168e9c8b4b)))) (q (q (q (w 0x1dfa069c02d01a5 0x158c68f45b38dfe 0xf462b183d08b6b 0x1dfa2dbc99f0efd) (w 0x3c3bf45b98f92 0x16fe016870a801f 0x1dfa2e0c99d0efd 0xb44bc45c39dea)) (q (w 0x174e0168a568b8b 0x17563bf802d17f1 0x29aa1b5c02d06d5 0x158c65245e9805a) (w 0x17ce4b0877e8be3 0xefa2fac5631655 0x3aac3bf43bf8ac6 0x17ee302877e8bef))) (q (q (w 0x1dfa2ffc8ad0efd 0x158c154460593e6 0x18263eb877e8553 0x214230cc02d124d) (w 0xb4763461d805a 0x18b601687248c4b 0x1ca2317c02d1cc1 0xb4227463d805a)) (q (w 0x19160168828889f 0x35f21fbc3f70efd 0x158c18446478ac6 0x14f62b1853c8613) (w 0x1dfa330c02d0ff5 0x144c3bf46639456 0x13fe2b184fe8a27 0x1dfa2ddc5bb0efd)))))) (q (q (q (q (q (w 0x158c0d3466d8e22 0x19c60168ea2834f 0x1dfa33bc5631919 0x28f43bf468f9772) (w 0x4a6094877e8d27 0x299a34ecaf70efd 0xb476246a1805a 0x6e00d877e8d5b)) (q (w 0x132084c02d0211 0x75c3bf404d805a 0x52e0a5877e83af 0x1dfa128c02d04a1) (w 0x158c021418f831e 0x1aae01686aa8087 0x1dfa0cdc19b0efd 0xb410f42298452))) (q (q (w 0x75601681d4843f 0x91a357c02d1091 0x158c0754247805a 0x1ace37b877e81d7) (w 0x7a20a1c1430efd 0xb40db41e9805a 0x158e2b187fc836f 0x2620a6c02d0299)) (q (w 0x6f43bf4099805a 0x9160168244837b 0x211a146c28d0efd 0xb400846b7805a) (w 0xb2601682c88023 0x1dfa016c02d0649 0x12ac3d5401f803e 0x12ae22c870e864b)))) (q (q (q (w 0x138235cc3690699 0x83c20046bf8702 0x121c2468df08d8f 0x1b2e22c867a8d93) (w 0x1de43bd88c70cb5 0x304c08681268dc7 0x1e9c3358790821b 0xe1c70446e58f52)) (q (w 0x14be29785e68dcf 0x1bae3c9820f0a79 0xffa356c20f0d59 0x4dc35046f18822) (w 0x1bfe22c86ba8def 0x1202381c13707fd 0xb52385cbcb0d4a 0xf8406e46cb8d96))) (q (q (w 0x2441bc40dd85ea 0xf861b180708123 0xdca388c12d1b4d 0xdf40d1471b872e) (w 0x1a8412e87808347 0xb640f28e868e3b 0x1da43de873d082a 0x11641ff867b082e)) (q (w 0x153c2ab47218266 0x97475445578aa6 0x1e043b681330692 0x17842c385570eea) (w 0x7f40fd81f10362 0x11b42958cab157a 0x105c1ff4557910e 0x7ec09987810e47))))) (q (q (q (q (w 0x121a392c46d03fa 0x94c10047279042 0xb0c6c6812d0bc2 0x8063ba852b1176) (w 0x1b3c1bb8d2f0949 0x57c17f8481098a 0x14ac55e85350eda 0x1c0c3da4729910e)) (q (w 0x80420b87290ec6 0x1c9455e85330f02 0x221c236852b0eea 0x23dc32f85be8403) (w 0x40c3b980090e0e 0x7f40d482970266 0x2564101854303b2 0x2940468bdb0ac2))) (q (q (w 0x154c2a784df062a 0x80400d83691ab2 0x14ac11a88870aae 0x1312100c46908da) (w 0x16e422e454f86ee 0x9742a645438a86 0x1204352877508c2 0x180a2a6c775082e)) (q (w 0x4dc16b813100b6 0x1ef43d680590272 0x1a1411a87691b62 0x1dd42a682dd0cd2) (w 0xe5c1b48c930eda 0x242c2f58cab0a86 0x161c161829d1a6e 0x6c411a8ec31306)))) (q (q (q (w 0x150e29582010bca 0xa742a6c57b0ee5 0x14cc2118cdf0266 0x34dc24c82350a86) (w 0x14ac10085e50586 0x13745e985608403 0x149423481b114fe 0x14ac1008693076e)) (q (w 0x1ccc12981b68403 0x7f40d481b30b96 0x13841bb83810ac2 0x6de16e868509ba) (w 0x8042ce852b110e 0x150c208839e8a87 0x2b0a2a1c4590d76 0x4cc2a1438d871a))) (q (q (w 0x14ac44384dd071a 0x150e100859d08da 0x33d435082370ad9 0x1e9c3d087a902e6) (w 0x154e24086fb0d9e 0x165c2b780e90609 0x4cc2a94305841e 0x108c749835b060a)) (q (w 0x120437d85871a6e 0x137453f84c10b3a 0x3a3c0d583fb0cca 0x3b0c29585e5053a) (w 0x150c4c185a10402 0x60b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,121510666362994),(8,2515303550009019421672902249234470),(9,69521425977625283500105928),(10,1121499123901980838),(12,130853696258094),(13,14967038066),(14,64987289796530653948436616),(15,9298280538114655928353),(16,139102583791803),(18,9335137999662871969968),(19,9335169528157993132184),(21,1135009371148263485),(22,549711876442984031727257051178),(23,14966825113),(27,563016481592795165),(29,544759510679549847462585991314),(30,139104395731101),(31,8523400165387843002538),(33,76171514199764863985188979),(37,1581239),(38,702611573675876394),(41,16040943662),(42,16107700368),(48,71334740848004539675189385),(49,14966702233),(50,136352328237113),(51,9150449853955188408377),(52,828762948696744074),(55,122607358550097),(60,16980517073),(61,127008559784089),(65,8117432186925086769185),(67,12953296977),(69,1035949972367917177),(71,8634076146022420242579),(72,1098993768202395762),(75,13355960682153648021546),(76,37781330209929661776109594),(79,129204361502859),(80,131954281414705),(81,132506722230447),(94,1117024657037000736),(95,1540357522304196690),(96,1135043460707270770),(97,67103463585864089290883211),(100,52174531574125303540517569615538561070),(101,102816082493473),(103,122607359049881),(104,14966521889),(105,9150666050929243381894),(106,7342541798106049106441000790081576),(108,4462667441651496664702395689869452),(109,102816082436129),(110,8154420248466060157078),(113,56826413324833400894414988),(114,15705260107),(115,6493974576208073072775),(117,41377109964375070710318123545596575859),(119,117659959230487),(120,616564568016507608981965299865),(121,2139948428184489377798),(123,108203325485551235583762519),(130,190231215824922),(131,931005870987166365753912754266),(132,6936818008624502366295),(133,3383607),(134,544759510679549847462585925770),(137,72543223887200860568289416),(138,1121523313090437255),(139,124258908258418),(140,122608499794073),(141,7674696811760307019912),(142,1035949974918717653),(143,13208985781440458965030),(148,995413728706117746),(151,1035946121862733938),(152,213309618331703),(153,105563586428961),(154,10470162465),(156,11437373171306787553299),(157,1612345298024603689),(158,9664208929),(161,968391028141899890),(164,1558374128561651771),(165,1139527816330846322),(166,37782879758955350617096239),(167,8389558380),(168,18943669410322057190275958781503733807),(169,27112407080),(172,864787894874734625),(173,13208413748962376736809),(176,11806425149670160793647),(178,10847144907794660253719),(179,747804643539490373091471999016),(182,864776900563370017),(185,8634112156672665083962),(186,76473745654655874680430768),(189,97863179329587),(193,4132543599405718667321),(195,91277847448039477437923375),(198,13355924648406880313355),(199,76473745564587181741637746),(200,3910943956098701656074),(205,1058472920589369458),(207,1058470172212830383),(209,1058472918575865970),(210,9335137998015416565948),(211,8634112159971267207218),(214,9150666050919712956463),(219,75264524664622466935029792),(221,76473745645662968808358002),(222,8338910223695779127410),(227,69521204589650608676610198),(228,11142342363015744405542),(229,138555109343264),(231,1085495068377850032),(232,1085470326815842439),(234,563012080190840864),(235,76169078846690581281251389),(241,131951059410991),(242,11806208971389213605905),(244,2535600816102105108162437013962792),(245,4132304886632685043728),(256,1139543211573657655),(261,4612231017211802509372),(266,36272091640008663909163026),(268,9150666010240803037212),(269,102816619585650),(270,100617327632498),(271,4612231017211802493016),(273,100067571810419),(274,102266595065971),(276,614085060385566118166249226354),(279,1071962825931563153),(289,129205569806511),(290,58829979705429),(291,27380678681),(296,292759817054060569),(307,1540297599927115798),(309,891425033308082321392344514600),(310,4427506839406015479832),(311,1139543212648005808),(312,1139547609016713330),(315,72846562326922615833936048),(317,1099002566376079474),(318,74055451198996003905839258),(321,224306345377817),(324,999899734335611001),(325,127005875372078),(326,76171477220684131839893618),(328,16913399840),(340,8523359628592478822515),(344,111830250518345513156714546),(345,4575067281746565595164),(347,7084252335878412132379),(356,58829979648070),(362,1441187618913452080),(363,1441187618913452064),(364,1441187618913386528),(365,1441187618644951072),(366,432),(369,311),(375,36271058496239748084465688),(382,936844940499099788),(384,188022394642439),(385,15533194368767754649647),(386,76473745654672370375024695),(387,9335174026812032729202),(388,9187460449436949430387),(389,981896331680506002),(390,130300517031995),(394,1017933926738837618),(399,74961592138866218084008086),(400,128108541304966),(402,8855301948774091194429),(403,37783396492999082734157857),(404,1966112),(406,623994323982949520452337795132),(407,7084369463005371703319),(408,105563317084184),(410,3357685765020355543046),(413,9187564034978970435768),(415,9187577556224219463794),(420,544999332425170976),(421,62129386946608),(422,8634076146023963771018),(423,9187347839653445312657),(425,1062978720179241074),(428,1135039063196704827),(431,111225787599529898595065903),(432,16644243545),(436,120410953375858),(437,23622950944),(439,1085498367650832544),(441,134155586912370),(444,134154512908402),(445,1657393389933232205),(446,129208120270962),(449,136355885252723),(452,842271545871089778),(454,1085497268139270289),(456,15705333875),(457,134705409581170),(458,35737886392352),(460,124808731189362),(461,792721505884709000),(462,981901281160478835),(463,23623041056),(467,7674534665130150518817),(468,129757338796113),(469,72845861093901949281116299),(470,6937411062853300212682059015684176),(471,118211795902578),(472,999917329071677587),(473,120410819158130),(475,139104933027954),(477,118211661160562),(478,120410684416114),(479,569519521498016848592064020595),(480,139104664330354),(481,963886882650996851),(482,1693419988130136120),(483,1693419988130267224),(485,1693419988130267192),(487,134704335839346),(488,569519521498012310903213572211),(490,1657386792527921200),(493,1711436585663037500),(494,23622975520),(496,8154384215270994616460),(498,120409073991837),(504,23623041104),(506,136905641074802),(507,75264524642091273383190642),(508,1657386792259289136),(509,15436898419),(510,136355885293683),(511,720928),(512,30790016974870),(513,842273746773524594),(519,1966297),(522,224306345467980),(525,544983387359035417),(527,1121528813870252208),(529,1139543212849496253),(531,9335174030110903435477),(534,9335169523761758765171),(537,15503646895),(539,136354006221005),(540,67103426741923787801411699),(541,8486502191233452327059),(544,8389533728),(545,4427691511731091611700),(550,9187564043225643262066),(551,481941791085092944),(552,1540278906014588953),(555,481918149437308975),(556,413),(560,66528238829624),(562,9150670557826466250928),(563,66196547657538609962229900),(571,8117288054694178029595),(572,508966135883227168),(576,420),(577,416),(578,428),(579,424),(580,124259646742642),(586,124259109585010),(588,1139540462795399282),(589,69823657419017042332819571),(591,940872213216484013512457814088),(593,986407080079966322),(596,9335174018015335997554),(597,381),(598,67103500542410331765948531),(599,517970588104065111),(600,9335169526510537777267),(601,68312389450507019835555954),(602,5906235424),(603,9298280537015010918515),(604,517972787932479526),(606,9298280541413661147251),(607,63779392733266),(610,8120885328),(612,4482848325663525781442146834940040),(614,1139547610090455154),(617,4427691511731091570728),(618,891425031574052344718489354278),(620,986407080079450226),(623,1099002568590942322),(624,655392),(626,1139547061341356147),(629,864793943195303969),(635,1134969235685638192),(638,15906463915),(639,1058460825155879027),(640,916146356987535491015058538524),(643,842274297670066290),(645,1099002566443196530),(649,6936818045460558168178),(651,4132561623149539917864),(653,846779546565165170),(658,1139547610761625714),(659,1139547061005811827),(660,1139547057784496243),(662,1139547610493157490),(663,1139544859902279837),(669,127005405601927),(670,70730646814484620961644594),(673,9335174030110232371255),(674,986406527370879090),(675,4464621020978478514208),(676,9335174027361318928498),(677,32989308665882),(678,1116998272918454304),(679,14026743895),(680,986406526230118514),(682,1139547609687883890),(689,116010692010099),(690,1139547609419415666),(691,93696068076206599713513494),(692,9335174029561080250482),(697,126037084298727963754987546),(698,9335174026812368273522),(699,931043344219167655751412285492),(700,26391433527334),(701,1116992767508578336),(702,11806208971939372072977),(703,940872213068901052623679529032),(704,4243233078744013266991),(705,1139516820946100369),(706,846779546498056307),(714,15053083660431359901748),(715,517946946456313882),(716,921139219441970303187357696050),(717,8486340044604436758643),(718,139104395731059),(719,66527433523256),(721,1040455772226838663),(722,1711436585125765149),(723,584378429263391017159820189743),(726,68727597834347),(727,111834936590322284357967927),(728,292764765259038737),(729,1017933924591100018),(730,9335169526511544582259),(731,9334894775044410531954),(732,124255217016946),(733,579423041849188856644397875314),(736,6936818045460960821362),(737,1139547610694262898),(738,6107578394),(742,1121523865061097589),(745,15705260114),(746,563012631691485213),(747,62128245702681),(748,105561505374267),(749,76472749431397802342301729),(750,1139531114798792861),(755,1139544861982654621),(756,63228026216474),(759,68727597850732),(760,1044962120431878259),(761,842273747041992818),(762,579423041849184339849221587059),(763,76473745587107379573063794),(764,5132066197918740406719914658390216),(765,1139547610090717298),(766,7584022560),(767,1139547610493419634),(768,544997684231733304),(769,213856219643910),(770,76473745654662473360932978),(771,216055242899462),(772,9335174009766783688818),(773,26038665256),(774,4206118886174890459154),(775,222652312666118),(776,224851335921670),(777,27447951400),(778,3449143),(779,9298023770806375309376),(780,517946396431958042),(781,3547451),(782,11806208973589243494429),(783,106115422748817),(784,11806479192865622130720),(786,792356585258722879859044245536),(789,3318043),(790,56630755123222),(791,58830449360938),(793,26374209576),(794,26642645032),(795,26911080488),(796,3187043),(797,747746613329252432615714406440),(798,59380809293866),(799,20065976360),(802,193522167373856),(803,1135044010865786995),(804,164378196393990),(805,8855473083357954695207),(806,101162116915287),(808,3481903),(809,3547439),(810,1004420377198420115),(811,3186995),(812,213310893555784),(813,13355929156955920621615),(814,16174686225),(816,1135024764042739744),(817,102816619380850),(818,1139543212648317098),(820,3547447),(821,108203104088588605979025455),(822,9187464955233519591538),(823,3416379),(824,63779392602162),(825,1711436585998639164),(826,111829881506892948957519927),(827,1139513522277138547),(828,11806479192865622130736),(830,120407060603014),(831,16174628910),(832,6369444173129812637842476311650351),(834,3547457),(835,222656742391880),(836,8855274888140710928435),(837,8389328928),(838,8389263392),(839,1121520566325100658),(840,224306009833544),(841,139104932823154),(842,75264635318068610969821394),(843,75264635367608206870896850),(844,3481935),(845,3514703),(846,1071985919434244210),(847,9335137998015014060236),(848,35738154893344),(849,139104597450940),(850,3449175),(851,3514711),(852,562985691509047338),(853,481918149437284378),(854,4243233054552609906714),(855,4464621016580431929376),(856,3416411),(857,8191340775807120490610),(858,3514715),(859,66526292607008),(860,70730351788231059991249010),(863,262161),(865,193521630511136),(866,139104396099760),(867,517946396499173398),(868,517973337956999210),(869,35738154893360),(871,3449191),(872,1616823056242884630),(874,8781695141208057888977),(876,3383659),(877,3416427),(878,3481963),(879,130857655722129),(881,109416420787241579843117103),(882,7261682063565781206096727329161263),(883,4169342507561641214001),(885,579425458704555253046377447483),(887,986391134678147211),(888,1777696),(889,563012083009585200),(890,1932092074401251350),(891,35738154893341),(892,3416435),(893,3449203),(895,353),(899,999917328266371207),(900,7084252354570109820987),(901,517963990832963606),(902,139100771664026),(904,106114617417761),(905,1139516820946133145),(906,1117024663345430617),(907,3506368),(908,616563963369134864528970277043),(909,134155586125907),(910,1116928445742768160),(911,7674638256168789745799),(912,614076293680922835727929499696),(913,8120885280),(915,359),(918,109412398870107956040917039),(925,122608097108113),(931,864793393237540897),(933,136353804386393),(939,119857236893723),(963,183632065863750),(964,66496823744058005826723980),(966,544971292731113504),(967,9150639005139001606187),(977,963872582959571002),(989,544997684231667760),(993,563013732679901244),(995,68727060914224),(998,1135024762164027481),(1001,12550758446),(1016,139101174235281),(1020,14832836817),(1023,16107307040),(1025,3449209),(1026,3088705),(1029,119311441690777),(1031,4206118886174890459159),(1032,13872496542763753201752),(1037,16107307089),(1039,378344154973241384),(1040,3481959),(1041,4206132400272307453970),(1043,544999334170386520),(1049,67103352950441142543343768),(1051,11142297321521979711530),(1052,828762948495417479),(1053,11806425149669892284448),(1055,4132543606551738744881),(1056,132503701946543),(1062,4206100871776380977170),(1063,11437526296992653131814),(1065,517290349550174368700421426915617247027247),(1066,59822521210098784730594229708680224808),(1067,999917328803635350),(1070,16175161519),(1072,1139543212648366288),(1073,1121523864993988761),(1075,3121505),(1076,8634076146574324023435),(1077,3514721),(1078,100615582834826),(1079,508942496047685664),(1082,707150362641645626),(1084,102814874558598),(1088,130853696299147),(1089,139101174358176),(1091,139103053766856),(1092,16643727447),(1094,3416445),(1095,1179729),(1096,1121496924475826326),(1097,106115489857583),(1100,1139516821147631770),(1108,127005875372207),(1109,3408064),(1115,13577938607485915627568),(1116,132504104468637),(1117,139104395731104),(1119,15503966383),(1121,562985690770702365),(1122,13208413754460270542886),(1123,128650578813027),(1125,869298093987930257),(1126,9150670558927857172656),(1128,842274297670213779),(1130,3481969),(1131,130857655943357),(1132,1080995317913796655),(1135,770184260119650354),(1136,93698613726899766747914287),(1138,1085498366912733360),(1139,16040878255),(1140,234209172063862790),(1141,1121528811319722137),(1142,1693419988129865753),(1143,138555109056627),(1145,9150639008432972570679),(1146,13651153631026661179442),(1148,11437445227251558113302),(1149,13208332681418425950255),(1150,9335052420824927109274),(1154,9187564043226314096814),(1155,190231215824978),(1156,130853628108839),(1157,9335169526511745941680),(1158,1139544862318485724),(1161,130857789939882),(1165,11585073225236054728730),(1170,1085497268072218825),(1172,93696215596106098189680687),(1173,923349534779777160),(1174,1612416766616289350),(1177,1711436585461702716),(1178,1053964373293752467),(1180,13577366650333239574576),(1182,1071953480082743435),(1183,65289410557456870878118033),(1184,74962293218737005958660296),(1185,12886147105),(1188,8634112159971199967296),(1189,1966168),(1190,136903694032953),(1193,14020088508102268690461),(1194,106115221422129),(1195,2176963526717463412742),(1201,106115422830746),(1203,1058470170803527855),(1207,106115221422225),(1208,999919527894032538),(1210,563016481593032760),(1214,68725584314442),(1216,8634076146574324023500),(1217,16980541660),(1218,11806479192865420607517),(1221,13208337187767973240879),(1228,1657463217445486696),(1232,193522167259168),(1238,130857656139978),(1242,13872496536164938293303),(1249,999917878962176135),(1250,5906112537),(1252,508966138500808784),(1254,8486502191785355919560),(1256,109413756493959),(1257,1657386792527601711),(1259,16175161566),(1260,13208413754460270772294),(1263,15772475614),(1272,10201727009),(1279,1121530461929537689),(1280,8191340772507713495179),(1282,1585335794150318160),(1284,8781713157805590659276),(1286,1085498367919128681),(1288,1504264404861640778),(1293,96718234826095207838384153),(1304,508942495779250208),(1305,168776242905094),(1308,16175128798),(1312,11142698173774585741350),(1320,16980222109),(1324,136905372786896),(1328,10470228001),(1332,132506923434160),(1334,1425552),(1339,132504104689824),(1340,1657393389933256808),(1341,8597218688323234226386),(1345,562985691509030944),(1350,925784),(1352,139103993299101),(1355,109412398870107955571154991),(1356,139103053611165),(1358,24495161384),(1359,1085496717779533969),(1368,1666456664482406450),(1370,1085473625686147217),(1372,8781713157805590659273),(1375,8892402627796627103889),(1377,1085497268139327633),(1379,213856823689222),(1383,12953297041),(1385,8191327264457341984921),(1387,15090940898555117887506),(1388,132506654998729),(1389,1080990361923018823),(1395,139104597409985),(1396,1711436585663078507),(1402,6936818045460759527558),(1414,846779546028187787),(1415,1058449279075721355),(1416,118207768879242),(1417,63475173277808086433841299),(1420,15772401839),(1421,1540287703315832914),(1427,1666466566462398514),(1431,121510733349021),(1433,936852638154358929),(1435,8781695141208057626798),(1436,102814740209692),(1438,136905572950073),(1445,136903761952921),(1446,136902150955161),(1449,23623245856),(1453,11806479192865622065184),(1454,1139540462862344349),(1464,1139543212648317146),(1465,23624286240),(1466,1062978719843696715),(1470,1085498363892047953),(1476,1396214294534086694),(1479,1842040971433844776),(1482,819738705199775883),(1484,139104597401793),(1487,8191340768109532520602),(1488,121510666248348),(1490,139104597278913),(1491,777460801270952862130995806248),(1493,569508639874179046496250413171),(1502,37783101309051364077600800),(1509,12618090910408166268950),(1512,139104060408001),(1513,9335174031760506552529),(1521,111829881547431942942285874),(1522,131957099831405),(1524,130857655730351),(1525,74962293218737005958701264),(1526,3910970980995000762378),(1531,11806479223652350337056),(1533,1747432393037717551),(1534,986394433816969373),(1539,1085494517279613073),(1540,15973343398),(1550,990879889489084564),(1552,1085494517279621265),(1553,76470461755878696518033545),(1555,1117025214578606255),(1556,1035929081647349807),(1560,8486502191235264069766),(1563,132502963740842),(1565,65288783381671362860073107),(1566,16174686224),(1569,111829918476942290041921591),(1571,11437499272096421175334),(1577,11585118260682304167978),(1578,12953255969),(1579,8634058074443668545626),(1585,15772475506),(1587,1179695),(1591,12886179873),(1599,824256600088977543),(1604,8781690634858845749382),(1605,1035945574924869696),(1607,995415378779332754),(1609,1139547061341700271),(1611,139103993348271),(1614,106115489947808),(1615,1504261105521393734),(1617,968374537145409671),(1620,65289927079803932852248712),(1621,16175194339),(1624,1966161),(1625,67103352950441142543122578),(1627,1139540462124204220),(1628,122607359090854),(1631,132506923581615),(1632,1121530463741853880),(1634,8191345281055142944907),(1635,1058470171944280203),(1643,1121528814205984944),(1647,132505379938449),(1655,12886081569),(1658,13208386729564038815782),(1660,16175055023),(1661,8389558332),(1662,130853696299047),(1667,563012083009421344),(1668,75264635363083714307678358),(1672,1071962825998852256),(1673,208915598835772),(1674,56825306493165181198278796),(1675,1085481870144282769),(1677,9335052420824926757018),(1681,1630361895557619754),(1682,16174768303),(1685,1117025214511497391),(1688,968375087236792473),(1690,15435751495),(1691,139104395952285),(1695,106115422945455),(1698,1085489568872742976),(1702,8486484144393913065499),(1705,1139543212648317117),(1707,842273747645841542),(1714,118209782145048),(1719,68727597850684),(1725,15503081578),(1727,11437499272096421175318),(1731,106115221545120),(1732,103366643802259),(1740,1139516821147631786),(1741,16175194158),(1743,139104932995265),(1744,8120827936),(1746,8120434713),(1749,1630433370859986986),(1751,1062978719843737770),(1753,1085495069049110694),(1758,747731501535123798469728419846),(1763,222109201014823),(1770,130306087846033),(1772,91284894117785883143168038),(1774,563012083009462331),(1776,837770698042949747),(1786,4612203994514123972650),(1791,106114617417881),(1792,27649777696),(1798,35738154827808),(1799,139104597278877),(1800,8744747586220979339412),(1801,66498926925102680015872140),(1805,97311141593120),(1806,202326045237352),(1807,13872496542763753201720),(1808,4612194960923368480800),(1811,11437526291494759424041),(1813,7504798598752878648182125481050152),(1819,1071986469458493615),(1823,11585037196439035723823),(1824,97311141625888),(1826,1121465031054549024),(1830,9335137999664952344752),(1835,4575296993366718709800),(1836,1639378441600868427),(1839,1121523314298642585),(1841,886401340035455312855132602406),(1858,15972311079),(1862,13208332681419566800943),(1863,136905372786877),(1865,1121528814340046993),(1872,83568722632727),(1874,132506923581627),(1880,9335137985368885264541),(1889,139104395952315),(1894,103366643630219),(1895,139100771532939),(1896,9335043381186522202257),(1905,9187564034979037544632),(1907,39216688545572550453213186462837874828),(1915,4464621008333423632416),(1919,7674566196924947456136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15bc074839711f9 0x1db4372820f0b2e 0x137418285eb0a6a 0x1b3c2c382350982) (w 0xfec33284810df6 0xa744c18e8f0356 0x150c761852b0bca 0x115c2d343058402)) (q (w 0x8d410786eb05b2 0x1cc40ef8e0c86b7 0x4cc3b6835b0f42 0x15842ac8cdf0a6a) (w 0x199416e8685060a 0x6ac2c385a107f6 0x260c14e8e8f0362 0x150c2f28d371d86))) (q (q (w 0xc16100859d0a56 0x1e843af80670ded 0x1edc49487d886b7 0x83c14284570f1e) (w 0xb74334861b06b6 0xfec64985b50eda 0xaf414e859d046a 0x80418284e5058e)) (q (w 0xd6c29986c486b7 0x80418284e50362 0x1eb43d184608403 0x294182c401041e) (w 0xd6e11a827901c2 0x1a9c3828bcb020d 0xcbc6bf86670216 0x4b41ad87470e96)))) (q (q (q (w 0x2e82083c2350eea 0x804083410b858e 0x10b2083c12d1176 0xbcc29584e50216) (w 0x1192197c2010217 0x179c099838b03fa 0x22ec295838305ee 0x4dc3b4435b825a)) (q (w 0x83c33843838f7a 0x118418287a307d2 0xd6c1f185e70706 0x1dd42958107065e) (w 0x31ba083c12d1176 0x4b445d852b0bce 0x80408581070b0e 0x42e16384e4820f))) (q (q (w 0xcac2b081b109c9 0x1fe41ec843705ee 0x41c1fe89830a56 0xc1615e8526820f) (w 0x5b2083c52b020e 0xb1c637416d8e96 0xcbe20b84608657 0x11d45d0838b08c9)) (q (w 0x161c197877486b7 0xcbe29585e10f02 0x5b21c1c1b11665 0x8a41bc808d01ba) (w 0x337c1e085df07a6 0xb0c13c81330706 0x41c19782bd058e 0x376096852b046a))))) (q (q (q (q (w 0x1792083c2c30655 0x41c29584e5001e 0x22ec032820101ba 0x31ba06ec235025a) (w 0xe32083c0dd1b3e 0x2a6469b413389ba 0x33bc0b6c52b0266 0x41e06e8d9f020e)) (q (w 0x8a666b81f11209 0x2a646cf852b036d 0x13820dbcd37020e 0x1bc40db427986ee) (w 0x42e08581b7820e 0x1aec322800f0ee9 0x14ac08585e508b2 0xcae1008107058e))) (q (q (w 0x3c260898b0ee9 0x61c159432f871a 0x15f40ef81e504aa 0x1b3c19786250e7a) (w 0xb7424086850ca6 0x1ef43f387df1d62 0x173c649876d0656 0x43c0838201046a)) (q (w 0x42c2f2814b036e 0x24920f2c2c70a56 0x41c0f28eb104f2 0x14ac163810b0296) (w 0x1e3435f87328217 0x7640fe878103cb 0x6dc083810b04de 0x119201ec03d058e)))) (q (q (q (w 0x14ac2f28ba1196e 0x80416181fb1b3e 0xa842cb410b807a 0x1b5c42a8598836f) (w 0x96431b86130dfa 0x70c69142c384aa 0xa7472685350eda 0xb0c70d83950d42)) (q (w 0x173c29f87a90f4a 0x1bec36781070a56 0x80424386dd0902 0xcbe0ed8e628657) (w 0x386c420876d02be 0x1204367853f072a 0x161c2b682070586 0x14fc19582bd0bc2))) (q (q (w 0x1b3c083852b0b9e 0x1ce2195c4810df6 0x14ac7268e930cba 0x16f42fc8a7a86f3) (w 0x1dd42bc85a709ba 0x17ac33b8109030a 0x16843b6815f06f2 0xaf42f08d250b0e)) (q (w 0xcac24681730fa2 0x2dc42d5852b046a 0x1612084c20107f6 0x12343db8d23030a) (w 0x1ecc3d087b7057a 0xfec11a8b710212 0x80408584870dba 0xa7435087a08213)))))) (q (q (q (q (q (w 0x14ac272830500ce 0xcac08487788657 0x4260858107046a 0x35343b181b70f69) (w 0x199462b82c2836f 0xa1412e80ed030a 0x14fc150861d1236 0x83c1fd81070b9e)) (q (w 0x1b3c16e861b0d0a 0x4240db84810df6 0xcae100803d0216 0x19942f085870dd5) (w 0x18642cb8185053a 0x8d419587b301da 0xfec100810b0a56 0x12343b240ed8212))) (q (q (w 0x161c5b885008657 0xb0a1bcc52b0bc2 0x1a84332825d0656 0x1d841bc829d0356) (w 0x1b3c37d81b701da 0xfec084820f0902 0xf408385cf0a7e 0x8a2076c2010216)) (q (w 0x178427285871562 0xadc3d941098a56 0x42413c8422836f 0x14cc0838235041e) (w 0x42624086fb01da 0xe440d28ba10bc9 0x14ac11484d71d1e 0x1a0c43583dc834b)))) (q (q (q (w 0x8a603387a105ae 0xade1e5880505ad 0x108c1bb81090451 0x6942728305053a) (w 0x14ac11a80ed0a66 0x42c01e81070402 0x42612e82b681db 0x15720d2ccab04f5)) (q (w 0x14ac1db81a504f2 0x8d40db871d0453 0x42c01e81070402 0x1a820dbc27f01da) (w 0x14c43558d4511e6 0x324c485876d0bd6 0x138215bc10b020e 0x14cc2ae8377020e))) (q (q (w 0x6de29581b7056e 0x149413f81a50845 0x6dc13c83b70a56 0x6960768107046a) (w 0x149470681e50f79 0x6940ec81fd0362 0x3b408581070a56 0x12240fe835a834b)) (q (w 0x1afc15e85e50e66 0x6de655852b0f42 0x138c23a8e41039d 0x1a820e7cba10912) (w 0x6dc0e78ec300ce 0x80411a85331956 0x3b4085803d020e 0x283408441b7834a))))) (q (q (q (q (w 0x3b0c2f287ad0362 0x28320e7c1070a56 0x1eb403381091c36 0x39044724067846a) (w 0xaf42f083df08ea 0x41c100852b00ce 0x6dc0e7810b007a 0x1c843ba4067834a)) (q (w 0x11d4084c351001e 0x39341ef81d903fa 0x1e8415e85e50bc2 0x80429581b700ce) (w 0x694076810b007a 0xaf40d8822880cf 0x14ac11a80670a4a 0x1192033c0ed020e))) (q (q (w 0x8045d081b104f2 0x1a8c29585df007a 0x8a408380670b0e 0x161c35182bd0362) (w 0x3b4083823500ce 0x7f40ec810880cf 0x11d41b184650216 0x8045d085e107be)) (q (w 0xa74292803d0bca 0xf6076852b00ce 0x19e11e81650475 0xa40fe804f00e9) (w 0x3743b7407599be 0x31bc06ec04b1b3e 0x33bc03a894281db 0x11bc23882f7025a)))) (q (q (q (w 0x17fa03ac0dd01da 0x224c3b640dd89b6 0x3b6162812d0e22 0x1612083c4170c01) (w 0x220c3b64109993a 0x4b43f88c6e8217 0x4dc3b14165826a 0x2342a841a58f6a)) (q (w 0x6de25983150b72 0x12120e7c25d05ad 0xcb43de41e58dea 0xac38487be8403) (w 0x8f625589328453 0x9e612e84170a8d 0x1e8215bc6e709c1 0x1fd2162c7ab1462))) (q (q (w 0x1adc3de43058f9a 0x8a401587a08657 0x8a62e882848057 0x28c2196c0cd1dfd) (w 0xd6e3be877300ca 0x11ac1bcc39d001d 0xd04256438d85ea 0xe5c138439d85ea)) (q (w 0x1004353820307de 0x8ea053c0a7090a 0x80c0e6815505c6 0xb8412981950526) (w 0xad4025876f03e6 0xe0406584e0832b 0x1e0a065c1950e56 0x9d469f41958d1a))))))) (q (q (q (q (q (q (w 0x4f2065c7710196 0x19342fe413d81b6 0x335a138c77d1332 0x3245ad42e383f6) (w 0x9ba064c2a30c42 0xb6c0e781d9053a 0x11b40b243df84ba 0xf8e2908e3682cb)) (q (w 0x26021fecb0f15e9 0x31bc350442388f6 0x2cf221bc02b0ee6 0x19c4200870b0b0e) (w 0x11be007869288cb 0x11fa23accdf0ab9 0xaec28d44898036 0x12b60f781cc8957))) (q (q (w 0xada130c2610f01 0x76c72b42b785a2 0x16430144b383c2 0x14065fd84e380b6) (w 0x91e12382510c25 0x2fa40f781f100a9 0x8e435440558bd6 0x74c3b881850c42)) (q (w 0x1e0c5b981f11082 0xd4417b42398bd6 0x9c430984dd082a 0x94c12c82550b96) (w 0x45c34782030802 0x104469a81e5072e 0x7c24388d5092e 0x1a1403187750472)))) (q (q (q (w 0x6c22c86bb05ba 0x1543b9876f003e 0x11242fd401b80c6 0x15424b801b0d26) (w 0x10da00dc0630912 0x94c04485051c22 0xe240048199033e 0x45c26d85a30b96)) (q (w 0x114c22a83f505ee 0xcfc66383410896 0x17ac2ba837d0d3a 0x22635b878080ab) (w 0x1bfc09a888f07b9 0x9c60a3834e8473 0xb6416b817f174d 0x13420bfc6850c36))) (q (q (w 0x9cc684433f8dae 0xed417b434f80c6 0xe76597845d073a 0x10221dac1af1225) (w 0x11f435944378162 0x88602582208893 0x323a22ec5390dbd 0x14e45f4437986f2)) (q (w 0x137623e85ba89a3 0xf8a290c47d0d71 0xc8c03643e38a6a 0x65c0d980468647) (w 0x78c40d88b6832f 0x23120d9c77d0ef6 0x112417c80a50da2 0x1c9c67a41e38946))))) (q (q (q (q (w 0x149e07e8b9e8947 0x86c28385130495 0x9742b383c48497 0xe54134860a8a0f) (w 0x144e22c867b17ee 0x204458d85870e35 0x63619e818c8a87 0xe61428039050d)) (q (w 0x382143c3810989 0x1dd4218886d04e6 0x165c2f487810ede 0x15ca070c12d1ade) (w 0x3842a584830406 0x1e0c6378943013a 0x1dc42ec8771000e 0x12400440e18f06))) (q (q (w 0x250c09680710e3e 0xa1219eccef18de 0x185430d8d7f059e 0xa16107848105ba) (w 0x38322a9c0110d91 0x1e0a04cc2ad0132 0x1a243cd42ad92ea 0xe0461e8cb08aaf)) (q (w 0xc6c177455989c2 0x8b418d844285df 0x1aec16c82db0d86 0x17ac36242d98cf6) (w 0x1de2221c5590652 0x13b40c2848d007e 0xfe24386dd0c7a 0xfa2b0ce850945)))) (q (q (q (w 0x1dec072868d00de 0x11f4244877710ba 0xfe22187830ab2 0xcec4e880bb0815) (w 0x3ae23e848901d6 0x94c35082ab048d 0xbcc17a842901d6 0x1cac6d287811d26)) (q (w 0x1db403181df0e86 0x110c3c185eb007e 0xfe194804b0ee6 0x311c3bd89670ee1) (w 0x94c0bc856109fa 0x7ac3bc83fb186e 0x161c2c7841f0b8e 0x13042f7814f0f02))) (q (q (w 0x1044334855f0a1a 0xdfc1c08cb10752 0x1a341ff82dd06ee 0x12243b6876f0bd6) (w 0x110c3c1847d0ab2 0x2a7c3bd40eb807e 0x1cac26087790cd6 0x32c4367855f083e)) (q (w 0x12040e583770702 0x3ac0df80630d1a 0x12242f5803f0ede 0x110c3c1847d0ab2) (w 0x5242c28770807f 0x2b3c0d78a9f0372 0xea435a804b0e56 0x12143b983770702)))))) (q (q (q (q (q (w 0x122412983950d1a 0x110c3c1847d0ab2 0x1bc6d0403f807e 0xfc194406f8bde) (w 0x171c2c3814e807f 0xffc1d484110a1a 0x1bc3c0803f0d1a 0x1e0c23e85590912)) (q (w 0xb641fc403f8886 0x7bc0f68cee80df 0x53e6c4806281d7 0x33bc00481ef01cd) (w 0x6be031812d18de 0x4b40d7804b0211 0x53c01f847d0912 0x31bc30f81348213))) (q (q (w 0xfc0968109161a 0x3ac172410980c6 0x7bc677414f825a 0x77e01f8063029e) (w 0x53c677804f18dd 0x11ca0f6c03f00c6 0x3454074877701c2 0x2c426480291532)) (q (w 0x434677809b03be 0x11f4096810903da 0x18c0a78c6f035e 0x7b408683e1007e) (w 0x33bc637812d08fa 0xfc0848063029e 0x27417b40e183be 0x48404183630052)))) (q (q (q (w 0x12449e833d02b2 0x33bc0ef80e1000e 0x4b42f5814f18de 0x3440178063007e) (w 0x31c1204007807e 0x1daa017c20f188e 0x232c62a403f8432 0x78a063c1f90582)) (q (w 0x175430087770822 0xc9c1578d6e81c3 0x1de40af80e08213 0x424153823d1af6) (w 0x239c655876d0efa 0x17b42ea8777036e 0x1d6c3b8876f000e 0x187c3c18771006e))) (q (q (w 0x94c13a87810fe2 0x1d6c62a804b025a 0x4b44b740c7818e 0x37fc53640c7818e) (w 0x31e063813518aa 0x1aa048c3bb0121 0x33ba070c07306ce 0x31c4a180c7074e)) (q (w 0x56606389428213 0x31c084804f19dd 0x33ba084c0c718de 0x8c4a141af818e) (w 0x4320d7c0c7035e 0x142426c83990526 0x1e0c379877b09fe 0x270c1bb80030bca))))) (q (q (q (q (w 0x7641b283671256 0xbdc07081b10352 0x27466f877d0e0e 0x250c0d780b501be) (w 0x33bc003810918de 0xbdc1c6812d018e 0x1400387071386 0x4b405a80df013a)) (q (w 0x31c6378943035e 0x10ac66f840e816b 0x2d408480df99de 0x116a05ac0c71286) (w 0x38600383b901f2 0x1c0708cc50011 0x3860638c6f016a 0x1243b988df008d))) (q (q (w 0x83c0638cef18de 0x11e05a80090ee2 0x1dbc05b885700d9 0x1240968007008e) (w 0x33bc4a18b2f0052 0x2407e80e10252 0x11e0638c6f016a 0x26c597880b127d)) (q (w 0x38423580470162 0x31c6778c6f1286 0x3e42ed8782808f 0x31c63780070772) (w 0x1e0c236845e81c3 0x11c070800901fa 0x31c63780b5000e 0x11b407e8ed0808f)))) (q (q (q (w 0x4b407087830012 0x31c6778c6f016a 0x1240d8812681c3 0x764379877c8213) (w 0x1b4035837719be 0x119c3bd82f70052 0x4b402483470686 0x31c6778c6f1286)) (q (w 0x2cbc014801c821b 0x2404d8c1d08d6 0x250c05a812d021a 0x19f40638cef18de) (w 0x31c637804701c2 0xb3c3634047816a 0x24c61140e18b2e 0x1c4ef410d9952))) (q (q (w 0xddc17c82c90ef6 0xc7405a83110eee 0x37c4a14127808e 0xebc20240df818e) (w 0x1c5694129800e 0xf4c23b80e0835f 0x1c2068405014a 0x38604e8129025a)) (q (w 0x250c0d7876f19be 0x31c6778c6f0092 0x77e0e6876c8253 0x104365816103b2) (w 0x19ec01d8123053a 0x5744ab41e388b2 0x7bc1a5876d02fa 0x334035803103b2)))))))) (q (q (q (q (q (q (q (w 0x250c096877d03c6 0x33bc63780490ee2 0x97411f81550802 0x19a43b780a50f02) (w 0x1dea0f1c37705ba 0x73419c817706a6 0xd940748041088e 0xa4066838f0246)) (q (w 0x250c09681ef00d6 0x1066778c6f0092 0xfc428a83cd05dd 0x274c67d81e10696) (w 0xa8c020876d0efa 0x78c2d586930f06 0x121435d86ed0d6a 0x1ddc1bb83e708b2))) (q (q (w 0x4a44a181af018a 0x10343b880b50012 0x10141bc8439072e 0x49c00380c701be) (w 0x2402480e1008e 0x1dc46778c6f016a 0x49c06f81af0ede 0x1032020c0c71286)) (q (w 0x49c06f80410162 0x1dcc0638943000e 0x10ec5d54041818e 0x1dcc12e876f016e) (w 0x31c05a80070a72 0x245888c3a80d7 0x1ac2818a09068a 0x387c12985ef0a1a)))) (q (q (q (w 0xfec0ac80b5025a 0x11c22c870518de 0x31c3c085890ef2 0x14c455c894080d7) (w 0xfec020806b0efa 0x1e043c185ef0a1a 0xa0467d406b808e 0x1dec24680970ada)) (q (w 0x162445586f90db6 0x1df2066c0c70f02 0xf1c41384c11586 0x33bc020806b0822) (w 0x17bc066850d0b12 0x116438287830f02 0x1dc402387770ef2 0x162c40f406b818e))) (q (q (w 0x83c0ad856d0b1a 0xbe417d81af0ede 0x1b3c246851113b2 0x43420340cd8902) (w 0xbc40048b110622 0x1c2818a09068a 0x33bc63780b5025a 0x33427640df818e)) (q (w 0x1dca066c48d0672 0x14e43b6837f035a 0x387406f40e1818e 0x130c066877b01c2) (w 0x1bb43c0877707f6 0x22ac37c86db08b2 0x31c3b8806b0ef2 0x3363be804702b2))))) (q (q (q (q (w 0x1db4216853517d5 0x25c27681890a1a 0x1a7c3bd848d0672 0x1ddc1fd80750962) (w 0x37e3bc88ab0db6 0x25c0c482fd0ed9 0x1ddc3b8812d0ef6 0x3866378cef00a2)) (q (w 0x2a6407085230859 0x334215842f1016 0x22ac36d806b01be 0x31c63787710ef2) (w 0x1ae0ac8041008e 0x252a066c0b1025d 0x241c1a2836d0a3e 0x121435a84111016))) (q (q (w 0x37e0638cef0092 0x37c20683230621 0x4b40038c31072e 0x11c3bb800f0082) (w 0x56406680090092 0x33bc0358c6f016a 0xe5c2e240df818e 0x35c4e640e18eee)) (q (w 0x3a4036802901c2 0x12406f832d0246 0x4b40038cef0012 0x31c6378041016a) (w 0x1ac0668047001e 0x1b1c3b7406b82b2 0x172c05280b704a6 0x10e400e832107a2)))) (q (q (q (w 0x4c08e82f10052 0x31bc05a8007001e 0x4b44a1843119de 0x29ec4314013818e) (w 0x1dbc36382530612 0x1c1e880a5016e 0xefa00ec431016a 0x26c1d88c31127e)) (q (w 0x2d4003801d0162 0x250c2188cef18de 0x11c0358771018e 0x27403082f6803b) (w 0x424095830b036a 0x3bfc03880290362 0x250c09680090092 0x1c2030ccef18de))) (q (q (w 0xee01d80d78362 0x4c00e80cd00c1 0x250c3b88047016a 0x4e03580c70082) (w 0x102404980d70241 0x2c4020812d000e 0x17646b7401d8136 0x74218878100c3)) (q (w 0x1dc43c18051001e 0x11c0638a9905ee 0x24fa00ec0070762 0x1ad4222406b885e) (w 0x6e41b68333090a 0x48c09580e90eee 0x1ac17b801d00a2 0x2c40208047025a)))))) (q (q (q (q (q (w 0x33bc04d80070762 0x760638c6f018e 0x163c0f081e70321 0x33ec11e834b0d52) (w 0x1304078876f041e 0x32c41518007096e 0x35bc3c080430efa 0x2401887710546)) (q (w 0x2a643c180b5003a 0x1c023800f0936 0x1dcc0638c6f0026 0x7dc3b64013818e) (w 0x104096803a8063 0x740048049008e 0x31c6778c6f016a 0x4b406b403b8026))) (q (q (w 0x7400480490082 0x31c6378cef016a 0xbdc0da8ee68087 0x10c03680710052) (w 0x124009803b013a 0x4b46378cef0012 0x10402380b5018e 0x4b406c4013803a)) (q (w 0x1e0a014ccef18de 0x31bc2178a9900c2 0x3c06384310f02 0x11c3b880410052) (w 0x2d400e80090092 0x31c0098cef18de 0x33bc004804901ae 0x31c096801d18de)))) (q (q (q (w 0x31c4a18041016a 0x2407d8ecc8027 0x4b402782bb01c6 0x31bc4a18013016a) (w 0x1d4a009c0c719de 0x172c43184110bfa 0x207a00ec2530026 0x1312014c59106f6)) (q (w 0x95c1e38029070e 0x167c376870504be 0x182a014c41708b2 0xee12c825509c6) (w 0x1fa2020c4591c01 0x8c468940438882 0x11fa023c26d045a 0x7443b64049800e))) (q (q (w 0x1d0c20c877480c3 0x136c443406b800e 0x24b2036c6930bfe 0x3a408240718916) (w 0x904101817a8127 0xffa04ec15f1d1a 0x90c3b6406b80d6 0x1a9428383ee8163)) (q (w 0xbda05ac8030c2a 0xecc34740c78e32 0x45c0638054819b 0xd04229819b0d1e) (w 0x1562f5837d135a 0x1dd43bc84af0eed 0x11341ec8e12818f 0x35e0278e931d1e))))) (q (q (q (q (w 0x2e62035c0d100d5 0x1c3ba40d1876e 0x1ee206cc3ff1112 0x1ec03540df96a6) (w 0x107c0fb872a80f7 0x3861bb8cb10702 0x364035806309c2 0x1c0b582a881c7)) (q (w 0x181c14e803881e3 0x19c23686410bc6 0x2a4055858711de 0x83c623846102fa) (w 0x1dbc03289b5016a 0x4f420b877101e2 0x18c0df87810ee6 0x33bc637849d00d6))) (q (q (w 0x19bc22c87050902 0x1dd416e86690906 0x19e003847f01c6 0x90205ac1ef1971) (w 0x19a42f582851212 0x123a078c20f05ba 0xdd43668415066e 0xfac0548ad70ae2)) (q (w 0x1a6c24e80f107d2 0x1dd424186f9090a 0x1dbc1f8820f000e 0x4f403d80e10ee2) (w 0x1ac03180670ee6 0x19e07184590d76 0x1df2071cb530e29 0x1dcc3c080650a8e)))) (q (q (q (w 0x129426080a281e3 0x120436780fb85fe 0x7c43ba877919fa 0x19c2f5806b00c6) (w 0x1aec0714109800e 0x17f43ed40e388b2 0x4260848328821b 0x1df408ec7871359)) (q (w 0x17ac3bc8cbf05fe 0x19c1fd806b00c6 0x2d2090c0070eea 0x33bc17f84b902aa) (w 0x19c03580630ef2 0x4243bd80070eea 0x19e242869b0242 0xcd2084cbfb0a25))) (q (q (w 0x19ec0644121879a 0x326241866f08b2 0x48e0358dff0269 0x1e0447782530691) (w 0x51c13882e71106 0x1dd46ff823903e6 0x1ac031800700ce 0xea443383f0824f)) (q (w 0x1e0c0dc84170ce6 0x9c4441829d0f02 0x4b4091814f03e6 0x1c0338775024e) (w 0x28a033c06b00c6 0x2d2c06e40a389ae 0x1ac3498a511532 0x130c01440dd80ce))))))) (q (q (q (q (q (q (w 0x1f9c1bf844e8247 0x49e3ea87ed0fbe 0x28e03580a300c5 0x4a62f581f708e9) (w 0x4ae3b98c6f0af5 0x5ac05a402b8056 0x14ac24c8128816b 0x124035806300ce)) (q (w 0xc9413c87808253 0x1dcc637876f0256 0xac09480070eea 0x1ac11c8063016a) (w 0x22a403383f68057 0x2d6035806303de 0x1b434984691695 0x2d4148806700d6))) (q (q (w 0x12463782390056 0x4a6151857a8057 0x1154225827d0b51 0x9ec0cf8c970a0a) (w 0xdf44d681990866 0x1ac03180670bd6 0xed42f2412b8092 0x18c2f5846d058e)) (q (w 0x2b620acc04900d6 0x2cbc1ee815b86ee 0x5de094877082d7 0x5dc39983810655) (w 0x3e43c441778eea 0x14ec0b5800902f7 0x21ac0a0804f0756 0x1c015848502ee)))) (q (q (q (w 0x18c0f880490f06 0x2cbc0bd416b80d6 0x13c1d58c070012 0x5ac0968cef01ce) (w 0x124035806303e2 0x16b43be416b8056 0x1e0c0b587810ef6 0xac095807b02b2)) (q (w 0x19c00f87fe80f7 0x18c02a80a30257 0xac03380dd00d6 0x1dca02ac07b0092) (w 0x1df43b88d7b1bba 0x3743c18055016a 0xae03d802b00ce 0x8e202ac81b0111))) (q (q (w 0x1ee035806308ba 0x12403d846d1521 0x33bc69580548147 0x1c3ba806b00c6) (w 0x3e458940558056 0x241de821d015e 0x5040f7809f01ce 0x1ac031807b00aa)) (q (w 0xdca03dc0670092 0x161c06788cd09f6 0x2fc1e281f7072e 0x1a9c382877d00ca) (w 0x105c2428459151a 0x19c2f580550f02 0x1c3ba806b00c6 0x152202ac07b0056))))) (q (q (q (q (w 0x159421a8b4b0a46 0x1a203dc06700d6 0x19c04f8009043a 0x9cc031806b1072) (w 0xe4c663406980d6 0x87442e8009069e 0x20e402480671122 0x27e035806304e6)) (q (w 0x1dc43b980a11505 0x2bc004834707c6 0x1e0c0348cef013e 0x18c139883900f6) (w 0x1a6024805500d6 0x1ac03181f709a1 0x1ac00d83fe80f7 0x32c450283ac813f))) (q (q (w 0x21ac1ff8cef00f6 0x121400d869b0d4e 0x10f4033806b0ef2 0x28c3c180070eea) (w 0x124015805500d2 0xe04391873c8037 0x15600387750112 0x3ea034c02b0ef1)) (q (w 0x1dd42f581f719fa 0x1a4071807b800e 0x15400384810d9e 0x1561ff806b00c6) (w 0x105c2a1807b0ef9 0x125c3ba806b00c6 0x1de43c08cef00ce 0x116438284850d4e)))) (q (q (q (w 0x1c00d84810d9e 0x220202ac0550056 0x2202034c5eb03de 0xe041ba8333032e) (w 0x1a6c11c872b0cfa 0x34d4004848500d2 0x16cc00387750bd6 0x19c015801b092e)) (q (w 0x15413988390092 0x27a03dc06b00c6 0xac03d808980ce 0x1a4004407b80aa) (w 0x19c13985b31072 0x1a6024806b00c6 0x19c04fc3b704f5 0x1ec6778069003e))) (q (q (w 0xac00d849700aa 0x1954331401b80ce 0x86c3778c7f0012 0x1ac0318067000e) (w 0x19c0d140078092 0x1aa00fc06b00c6 0x3494095802b8e76 0x38425a841100da)) (q (w 0x7c024806b00c6 0x22400d80d900ce 0x1e06c801b000e 0x6c003802b19dd) (w 0x17ac1178238800f 0x6e003806b00c6 0x6c003811900d5 0x6e0948782800f)))))) (q (q (q (q (q (w 0x7e24986110d99 0x28e2015c15f023d 0x1c58c4049800e 0x1db40038cf880ab) (w 0x19e00389d680c7 0xb72034c00713bd 0xdfc037406b82fe 0x22600388be80f7)) (q (w 0x184c050c283073d 0x337a051c36b04c6 0x5040278d1708ce 0x15602a876c809f) (w 0x17b203dc6ed00f5 0x1c3c2bf40b5800e 0xbb42c48459098a 0x10741cf40cf85d2))) (q (q (w 0x3661b589a10d22 0x1db206ec8690011 0xfec2da40898112 0xb62c3802c81c3) (w 0x1fba071c51707b5 0x396431740f98082 0x1c042cc828109de 0x1bec14f86130dd2)) (q (w 0x5e425140fb8902 0x1a841ca80fb0302 0x1aec06f4119891a 0x2ec045411f88b2) (w 0x1043d54129800e 0x184c38085768083 0x37600380dc8257 0x2432069c00701a5)))) (q (q (q (w 0x168466f41598782 0x5ae28e886117a6 0x337c36a8429084d 0x5de26b853314b2) (w 0x5e612c81e705b5 0x1b205cc0b9025d 0x3f4061412f8952 0x6a413740c3800e)) (q (w 0xffa07ecd530cca 0x12a434b417b882a 0x5fe0038369076e 0xda41db84a90d29) (w 0x11b43494191800e 0x5ac1c88176832f 0x3243f4416b89ae 0x66635487e082ef))) (q (q (w 0x1be22c86ed00dd 0x66e2b685871305 0x361a0cfc3f513fd 0x11b45ae41a3825a) (w 0x6d46d5845e836b 0x13820e6c00708da 0x48c3ba41d1870a 0xa9422b41238026)) (q (w 0x7d468841e38412 0xb8c5f241ed8a6a 0xac20f7c7830a1a 0x7c63bc86e3091a) (w 0x57c008c01111f5 0x1b3c3bc86e3091a 0x62424186db0902 0x17ec04a822083e7))))) (q (q (q (q (w 0x22e43ad4095899a 0xde3c18781006e 0xdba0fbc0670651 0xee421b41f989ae) (w 0x4432d4209800e 0x1dc401e80368023 0x1db40f88e3e806f 0x1dc43c1820f03da)) (q (w 0x1bec36d80371b3e 0xb7424084830c36 0x7e401b41ed8ef6 0xca40fb81ed0a66) (w 0x115c0f881f2806f 0x1b6c24086fb041e 0x2740f241ed8906 0x16409c801f0156))) (q (q (w 0x139c0af82ff1d1a 0x120436782dd0cd2 0x1d0c475878083e3 0x34d41ff8451082e) (w 0x28e424b81b70eea 0x1c24286a70096 0x1a34043814883e7 0x1e0c24286b503e6)) (q (w 0x7dc194803d0ee2 0xde025876f006e 0x1db44c181890059 0x1dd2016c007117e) (w 0xbac2ca4087836e 0x61411486c8836f 0x1db42b681f503a6 0x1de40f688c7041e)))) (q (q (q (w 0x120437d82dd0c36 0xf419441d38f06 0x1cac1c0819483e7 0x7b46cd4195828e) (w 0x21c0a441d383a6 0x1cac0a2868b0832 0x1d0c0e984e10702 0x1ad40f98783032a)) (q (w 0xdc0258771090a 0x7dc24b877b0652 0x21e003840c806f 0x118a0a2c00708bd) (w 0x1c2044195800e 0x7b6003897083a7 0x32ca0f9c0071401 0x1c61841f5800e))) (q (q (w 0x8660038a7a83f3 0xc7a10ec0070699 0x1c0454221800e 0x8a60038d1a8117) (w 0x17d2117c0071065 0x1c0474231800e 0x8e60038934811f 0xa22121c0070519)) (q (w 0x1c2114247800e 0x98e003839c84af 0xda003c0070a4d 0x23ea01bc3290092) (w 0x231c2d7426d95b6 0x2dd2137c7710ef2 0x6fc0b842718a1a 0x5a60b4876c82e3))))))))) (q (q (q (q (q (q (q (q (w 0x1db20d0c1a10ed9 0x6fc59b427991ce 0x9f6613876c84f7 0x1db2141cc7f0ed9) (w 0x6fc48242899946 0xa460df859a851b 0x1db2152cdaf0ed9 0x36c3b642a78dde)) (q (w 0x44e0df811281b7 0x1db20dfc1bf038d 0x16dc3b641c78486 0x91e123876c8487) (w 0x1db2065c0cb0ed9 0x12b43b6413d827a 0xac6604876c8553 0x1db20a7c14f0ed9))) (q (q (w 0x68c3b640eb81d6 0xb2600987748347 0x68a16cc1230f05 0x41c36782530056) (w 0x1de4009877d0902 0xae01b82c90f02 0x22e409a88d71569 0xe0a171c531025a)) (q (w 0x4d41ba8ab506ee 0x4b417188b90666 0xac242869b1a6a 0x310a171c0370592) (w 0x4b408542e591de 0x94c2c187428217 0x1dc4623802f18ce 0x42c068877902be)))) (q (q (q (w 0xb8c01b82dd0cd2 0x311c2638046805f 0x9d40d1815f1316 0xb2c69a84510e86) (w 0x116438785ab0ef2 0x1b3c35282dd0cd2 0x1e0c3be82c90902 0x11c0f88054808f)) (q (w 0xb243bc8771005e 0xbe03382e3006e 0x11e0d18955030d 0x9f2068c03d0055) (w 0x23a2085c14f0372 0x262c02c8c530996 0x1fc055810b0312 0x3443c180bf04ce))) (q (q (w 0xb7430d877b0ef2 0xbc24086cf0d4a 0xb243c084170ee2 0x11a015c02b006e) (w 0x34d4228874304ea 0x120432986a50056 0x1de4017877b05ba 0xdc164812d0ee2)) (q (w 0xbe1d084648057 0xaa023c0690055 0xcc07a40bf8112 0x23d431a83a50c4e) (w 0x10f40e6878303c6 0x1b6c24086fb0312 0x1d6c07487810906 0x1ddc07682e481a3))))) (q (q (q (q (w 0x389c088875b01a2 0x1dec10786ad08ae 0x120437d82dd0cd2 0x32c2068c2c90f02) (w 0x1e0416484c5007a 0xa1c09f410b806e 0x106c71386350c62 0xb7430d8c530cd2)) (q (w 0x302088c1890592 0x514199862f0916 0x196c2e88460827f 0x30416f848b04a6) (w 0x1e0424186db03f6 0x4fc07486ab0f06 0x56c262413f8312 0x444101813f165e))) (q (q (w 0x4b4165810f0582 0x1e0c429877d082e 0x1e0424e80d10e1e 0x1b6c22c86ed0ef6) (w 0x1312088c2c90906 0x4d42d281ff16fa 0x1df429981110eb6 0x1274085878310a6)) (q (w 0x116438786ed0ef6 0x1e0416484830db6 0x2fc3b8804701a2 0x522085c02b006e) (w 0x167a088c4830d62 0x2afc16f84c104a6 0x17c395413f83fe 0x1df429982c1027e)))) (q (q (q (w 0x1e0c262837710a6 0x344085811101da 0x12740968781082e 0x1bb43bd87710056) (w 0x120c36d84590e1e 0xdc1648047017e 0xb60b2802c80bf 0x15240da843514c1)) (q (w 0x1b4245865b0a1a 0x1dc4015802d012a 0xdc24186db0ef6 0xa3456781b2805b) (w 0x196c2d2848b0eb6 0x12c016878303de 0x1c3c37687710ef6 0x2fc24186db08b2))) (q (q (w 0xb6015805f008e 0x1d5c75082750e25 0xb2410786ad005e 0xa74026402f8eee) (w 0x196c286852501da 0x62401780950916 0x120c36d87710ef6 0x17c01b8047017e)) (q (w 0x18f2017c02d0eee 0xb43bb802f03de 0x11c3bd818900be 0xae05f802b0ee2) (w 0x1dba016c4171295 0x54a015c04b0056 0x73c0e886870466 0x107421081790796)))))) (q (q (q (q (q (w 0x180433d87050592 0xac3b98459020e 0x8d4032877d0986 0xbe01587810ef2) (w 0x7f423a403781c2 0x56428e853119de 0x116433d83df00ea 0x1dcc3c0802f006e)) (q (w 0xb64350402f8056 0x1dcc3b887830546 0xc342ad40378056 0x26d426084c506ee) (w 0x1b2c38282c903b2 0x1df429884590d42 0xbc3c182a3006e 0x1e043bc877300ca))) (q (q (w 0xbe01582350ee2 0x1c140f3829f0255 0x97422c878d0d42 0x13042a78860806f) (w 0xea023c4170b3e 0x2c9c10c404d8272 0x3a02fc5cb0b8e 0x36f204ac6930322)) (q (w 0x57c12081390156 0x2fb2068c281017f 0x3863d38837006a 0x38410780bf1c55) (w 0x21bc0bc8a31045a 0x194c22c867b03c2 0x120437d82dd0cd2 0x94c0c78554817f)))) (q (q (q (w 0x3b64378a31053a 0x116435d802b01bd 0xd5c54e851881bf 0x74260834b07aa) (w 0x78422c86ed0b9e 0x2fc3ba401d845a 0x21bc0bc8a31003a 0x19ec2e785ab1436)) (q (w 0x17a00ec0df08b2 0x2ac301405f8862 0x1d4c02f87750272 0x4c402c825304b6) (w 0x192c2ab8c470482 0x8d406f801d0f56 0x120437d82dd0cd2 0x1e840f887b4803b))) (q (q (w 0x148c292405f8056 0x2fe43780ed053a 0x17c05f826d0fb5 0xc1c24580950eea) (w 0x1b3c2738235003a 0x7601780550902 0x192202fc8e10ef1 0xd4006819300fa)) (q (w 0x20dc623823b047e 0x55c71540bf82be 0x1e9c1078c47053e 0x3b60f08161017e) (w 0x2d2c12980a70661 0xb242ff852d0822 0x42e0158772814f 0x284205fc1e1017d))))) (q (q (q (q (w 0x20dc0c289d304e2 0x38aa088c1e107f6 0x83c076825904aa 0x16ac27381110f4e) (w 0x3b616485cf005e 0x1eac325804d188d 0x19ec11a810b01da 0x19a432984590dda)) (q (w 0x1bec242869b05ba 0x7416480550902 0x12043678e8c809b 0x170c0d240ed8592) (w 0xc1c245802b01da 0x74026802f046a 0x954070401d80aa 0x1eac16281e102f2))) (q (q (w 0x116433d802b0f42 0x1732017c2dd0ca6 0xe5c25286710982 0x29404381d305f2) (w 0x1b3c16e86690482 0x3243c1404d8902 0x1dc400e84e701be 0x1df47108782810f)) (q (w 0x21c017801d0216 0x10c4026402f89ce 0x1a6c08e87b8809b 0xc341524087890a) (w 0xbfc04386a9030a 0x83c3c180530592 0x7401587790ee2 0x42a029c02f07f6)))) (q (q (q (w 0x17c0af81390076 0xbc16487790ee2 0xbe02982dd0cd2 0x7407c81d50ef9) (w 0x1dc200ec04101be 0xb24017877903e2 0x8fa00ec055003a 0x964068402f80fa)) (q (w 0x38341ca8837045a 0xee16e86690ca6 0x1065a5819f1dc5 0x18a200ec0670039) (w 0x2a405580f50002 0x186c200854b0072 0x1a400e405385ba 0x105c02382ac803b))) (q (q (w 0x186c3408678808f 0x17e15186850cd2 0x21e055815d0481 0x1df2064c4310411) (w 0x66a068c7731bba 0x1ddc068878302ca 0x1dc4246820f0cea 0xca4164877b0ef2)) (q (w 0x7424086fb0056 0x5f40b188e881a3 0x163c25c84a1074a 0x1bac645818d0ae2) (w 0x1ed43df87b71292 0x120c36d86cf046a 0x37e24086fb041e 0x57c0c382cd188d))))))) (q (q (q (q (q (q (w 0x664070c20f08ae 0x342076c20f0312 0x61400c40f98112 0x6654186a903b2) (w 0x1ea088c02b06b5 0x42c22c849d03c2 0x34407c81110b56 0xf0a03dc77d046a)) (q (w 0x8a409283d70136 0x55c474409b88da 0xa140e4829f0152 0x62435684570066) (w 0x83c04386530ef6 0xb2400e82dd0cd2 0x3e408587710efa 0x8d404f403380f6))) (q (q (w 0x9e405a407b8066 0x143423c408780f6 0x27e437829d0a4a 0xe14387849f0d15) (w 0x7843798459070e 0xaca068c50f1dee 0xe140f440f98b9e 0x11c426d80a68223)) (q (w 0x29e16385551532 0x1de43c084c3006d 0xcc2e787710ee6 0x41a01bc77d0056) (w 0xb243bc878100ca 0x1df401b802b046a 0xa7c15b8394806f 0x15ec0328781083a)))) (q (q (q (w 0xac3b8877301e2 0x22401b40f1846a 0x3c6078877c820f 0x124432d85410989) (w 0x133c14f860b0c72 0x1e0403289b502c2 0x19ec16482350ee6 0x120c36d84590e0a)) (q (w 0x12740158771020e 0x3c43bd8033006e 0x21c01bc77d003a 0x1dcc04f877c810f) (w 0x104403687b2813f 0x1b63dc8a8d0672 0x12cc16a82370af1 0xa7471f820500da))) (q (q (w 0x196c28683550a4a 0x18bc33d861b0db6 0x62422c82dd0906 0x122c24b80870ef6) (w 0xac2e7803700f6 0xd643b88033003a 0xce085801d0ee2 0xb0a01bc17f08dd)) (q (w 0x120437d86cf091a 0x6240af801080db 0x1b3c3db87b51292 0x4624084830db6) (w 0xec30182cd0071 0x1343ba80ab0272 0x38412087510262 0x186c334865302be))))) (q (q (q (q (w 0x96c129820f05ba 0xee01e80328073 0x1363de86170a79 0xec24086fb04dd) (w 0x18843c1407b803a 0x1f82043c4590cf6 0x5dc043801900da 0x366c2d5853f0ee6)) (q (w 0xec03d8771041e 0x66015801d0066 0xb5c1ca82ab065d 0x120436784590cf6) (w 0x95412c8e6280db 0x1e9c3d7815f00da 0x14fc01587a102e6 0xec24086cf0066))) (q (q (w 0x174432d406d803a 0x14f44a4801108ae 0x83c24186db0f6e 0x1f6401c805e8023) (w 0x1b400880ed0fd2 0x19a403d85ab0032 0xec01582dd0ca6 0x18ac07a4011803a)) (q (w 0x14c25c85971b8e 0xe940c682ff0546 0x43c2b6857101be 0x1de4637848d17c6) (w 0xb24009802b0f06 0x120437d80110ef6 0x7401d84830db6 0x203a008c771041e)))) (q (q (q (w 0x8ec11f82ab03b6 0x116433d82d7072a 0x6a00cc2dd0cd2 0x1e0a00dc03b046a) (w 0x42c00d80399c8a 0x3a4a00dc7710076 0x164c0f54053819a 0x105c33c818108c2)) (q (w 0x1e04032805d136a 0x14fc11a8cef0f06 0xb2422c87050cf6 0x42c00d803b0066) (w 0x2b1a02ec7710056 0x8345fd823f001a 0x1aa4629815f0d56 0x1de403282a3029a))) (q (q (w 0x186c33482350f06 0x1dc402e818905ba 0x743bd803b0056 0x366c029400d8216) (w 0x37542ae405399de 0x14c3bb844f06ee 0x125c67787790062 0x366c3bd82c9025a)) (q (w 0x7400880330056 0x1402006c00d0036 0x5343548c53041a 0x62416e861b0f06) (w 0x1dec0858771001a 0x15e2006c01d0076 0x97c0ab859f0302 0x6e5c7833e8023)))))) (q (q (q (q (q (w 0x3600680490065 0xac63780751a6d 0xc60aa8de0803b 0xedc3048e5f0a5d) (w 0xa8c035403384e6 0x14e0aa85788077 0x1dda02ec0310971 0x6bc22482f9193e)) (q (w 0x104421283611aca 0xdfc24285fd0d36 0x25341a5405f8f02 0xb22035c1e11462) (w 0xb63c08329005a 0x9cc02a805d0ef5 0xac3bc82ff1286 0xca43b7802d0592))) (q (q (w 0x5a4127405d801a 0x9cc2b4406d8166 0x330203dc00d0ede 0x1e0c15187c30b0e) (w 0x250c139877100f6 0x343b780550ef6 0x42c02e802b0652 0xa443b7405d805a)) (q (w 0xac4a18273001a 0xca403dc00d0ede 0x1dda043c05d005a 0x152c074843f032a) (w 0xe5c2b287830546 0x80c31681e50822 0x9cc1278249014a 0xccc16482ff1286)))) (q (q (q (w 0x142428689d281bf 0x6140c4848b0ef6 0xbfc3b88a41094e 0x45a070c2c90056) (w 0x10441cb85cb00e2 0x934052862d03ca 0x1c6243882105fe 0xccc070815501bd)) (q (w 0x174043810b1422 0x235432886991042 0xac3b88779090e 0x34194876f0592) (w 0xac677405d805a 0x174075828a810f 0x34194876f0efa 0x1df4034805c81bf))) (q (q (w 0x6240188a4081c3 0x9cc3b880e10ef6 0x37c006876f1286 0xca43be84870ca2) (w 0x932018c02d0056 0x140b780b3044a 0x38fa059c00d0ede 0x196c370861b0bb2)) (q (w 0x31bc01987830916 0x1dec006876f1286 0x3ae101802b0ee2 0x2a5c36c86ed14f1) (w 0x12ec06184c10eee 0x397c0cf830f05ee 0x924057800901d6 0x9cc3b88013049e))))) (q (q (q (q (w 0x1dec287811501be 0xc4019878301c2 0x250c3be805d18de 0xac016800d0ede) (w 0x161c57440af8652 0x1c26d84350b92 0x1ddc19985b30012 0x1cb454b84f10916)) (q (w 0x290432786db111a 0x62428780af02aa 0x1dc408a80e10ef6 0xcc3c180df04e6) (w 0x1df402e8c6f0062 0xb4006876f1286 0xe6a003c3290056 0x22c011800703fa))) (q (q (w 0xb63c0800d0ede 0xb60168049000d 0xb4018c36107fd 0xb40a08030805b) (w 0x1c6cd82b0805b 0x1e04006876f048e 0xb60168c670067 0x36202ec063000d)) (q (w 0x21ac13282690c26 0xa843c087170d42 0x1d6c01587710ee6 0x164000402d805a) (w 0x2c6c03f80ad0c46 0xac38b862d0d4e 0x105c00582c9001a 0x343b787810116)))) (q (q (q (w 0x1de4019802d0592 0xac0168943018a 0xe440ec82768003 0x167c02382d50982) (w 0x19ec00385330ee6 0xac3c0841708b2 0x6240298c888017 0x14cc009877b0722)) (q (w 0x33c0714053800e 0x139c00e878311de 0x99413480b300a6 0x14fc005825305a6) (w 0xb243b987710f02 0xac00984590e1e 0x5bc6d9400b800e 0x11c260839100a6))) (q (q (w 0x2c16882cf0b3e 0x1dbc3b98771000e 0x1e041648417001a 0x76c426400b8056) (w 0x1aac0a8822b0102 0x5f42bc401d88ae 0x7414f82d10c76 0xb7432984610b3e)) (q (w 0x204307401d8312 0x1aac02c805b0c86 0xb3c134816708ae 0x35ec0c4801d05a6) (w 0x1e0400684170016 0x127416487730ee2 0xb401582dd0ca6 0xb44a180010066)))))))) (q (q (q (q (q (q (w 0x6fc12740018056 0x395a005c2730862 0x3ec19b8457044e 0x62408c813b09e6) (w 0x3f43bd88c70dc6 0x16ac003853f0b9e 0x1b6c3bc87730ee2 0x121c410802b1156)) (q (w 0x3594005401d87f6 0x28c310400b8e86 0x1e0c00e8036805b 0x944435867b005a) (w 0x1dcc3b8871708b2 0x1dbc02e800b0056 0x2e0038001001a 0x1dcc3b8801d0071))) (q (q (w 0x76000805d0056 0x4cc53488870291 0x14ac03c816d03fa 0x1dc400080070d26) (w 0x104c0c184a4805b 0xffc310836b0382 0xb43c18a830076 0x17402b872b003a)) (q (w 0x1dc4003853f001a 0x1dd469a87790ee6 0x1ac422c86bb0cf6 0x121c410802b1156) (w 0x2e00380490016 0x2a00ec067000d 0xb602e800100f6 0xac4a182730c8d)))) (q (q (q (w 0x135c006800b0ede 0x4003802d02d6 0xce03a8604805b 0x46a01cc53301ad) (w 0x20c00481fd002e 0x30c23585b300e2 0x1dbc4a182730592 0x31bc02882f1001a)) (q (w 0xac04380070716 0x344c1228214802f 0x80c04080170eee 0x125c355845701d2) (w 0xa8c387801d0ef6 0x1de4031877308b2 0xbc401987830072 0x1dc41398041033e))) (q (q (w 0x21c0168c6f1286 0x2c09682c90ede 0x3401580010b56 0x1e13f8001800e) (w 0x2005c7d30001 0x36c09a400d8cee 0x765fe8000802f 0x1e0a00bc0170001)) (q (w 0x674000402b9bea 0xce1c48000805b 0x201cc1030001 0x3fc000403b8202) (w 0x1461478000808f 0x2029c2930001 0xa640004057852e 0x1c614a800080bb))))) (q (q (q (q (w 0x203dc2bf0001 0x1c0c9407f8536 0x20e00382168103 0x2043c0070425) (w 0x68400040ad8436 0x2ce15c8000815f 0x2061c2bd0001 0x1c43a40c58576)) (q (w 0x35e4688000819f 0x206cc9630001 0x29dc00040df8806 0x38e0f9800081c3) (w 0x2075c50b0001 0x1c6ec40ed8a36 0x3d615a800081e3 0x3ca07dcd990001))) (q (q (w 0x187c00040f3800e 0x3fe767800081fb 0x2080cb390001 0x9c000410389d6) (w 0x41e43c8000804f 0x2085c5c10001 0x161400041178be6 0x23e04780008233)) (q (w 0x208dc3e50001 0xa9c000411d8472 0x4ae2ee8000824b 0x200ac0150001) (w 0x1c30641318cc6 0x4e675280008267 0x206dc0db0001 0x2c4000413f9132)))) (q (q (q (w 0x50676180008163 0x20a2c1bd0001 0x84000406180c2 0x5260e380008043) (w 0x32a0a6c2430001 0x4f400040cb800e 0x53e6ab8000827b 0x20a8c4ab0001)) (q (w 0x1c34000415987fa 0x6125800082b7 0x3e20aec0071045 0x1c00c40f9800e) (w 0x7b40628256800f 0x5a00cc36900ae 0x48c3b14017821e 0x5c3be87830ed2))) (q (q (w 0x5e0098021003a 0x5c00ec0db19dd 0x5e194876f0016 0x2c065811b18dd) (w 0x12d200bc329002e 0x36e1bf82830e96 0x17f402189530609 0x11c0618201007e)) (q (w 0x14c03f8289053a 0x1164387877d0096 0x1a844a4404381a6 0xe5c127857104a6) (w 0x8c410e829d0252 0x1bec025878100ae 0x14a40ef41238902 0x76416d804c8253)))))) (q (q (q (w 0x116433d81df0252 0x2ec461830482c7 0x76401f85fd009a 0x94c0ef8129049e) (w 0x48c023805102c6 0x140b480430406 0x1df402580d30006 0x1df406d80d28007)) (q (w 0x2c00180ad062a 0xe02a8017092e 0x30c154881b0cc1 0x240b482890506) (w 0x14c03f81250076 0x12f201dc0170016 0xa7408f86a104a6 0xfe025805702b6))) (w 0x53c0b482a90ffd 0xec005803f0072 0x1c0170006 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,103366442541170),(1,8855473103699121127456),(3,309519466605533047057358831648),(5,1400878),(6,139100436119667),(7,121510666362994),(8,4464508412844644319273),(9,1761313),(10,136901547188390),(11,1080990369104445486),(12,623992510040921409120189497458),(13,309518863618569940569451634728),(14,12885278753),(15,4206335084793312657414),(16,16980295873),(18,9335137999662871969968),(19,1139547061542723736),(20,4612231016111686737975),(21,9297676989236350083114),(22,1925291),(23,11437233557519047376915),(24,16644243488),(25,98415552807026),(27,1139547611097391218),(30,16980516919),(32,9187564028380088311922),(35,14698127515),(36,1974503),(37,1581239),(39,8892317018168396816529),(42,1925166),(43,12617859226),(46,103366039781530),(47,74961333740280115494740000),(48,132503433175086),(49,1974318),(50,136352328237113),(51,1974507),(52,1925351),(53,75263601773401251372195872),(54,828762947018874926),(55,36271944012010680419221536),(56,12617924762),(58,139104395960353),(60,16980517073),(61,16980091037),(63,11946770586),(64,163834346430474),(65,1378164161628233746),(67,1378131176279400466),(68,1892398),(69,126456119214201),(71,128657558528147),(72,1098996516981465202),(73,190231216349275),(74,1139547610359193714),(75,13355960682153648021546),(76,562985689696935962),(77,5131991912145547659635698408038515),(78,886458763679773548573985464342),(79,76473745650143473992851488),(80,1837662167114186777),(81,12986800593206069428249),(83,626472924033933969266663940129),(86,12282388594),(87,11476754478),(88,15772164142),(89,16980123837),(90,238),(92,1035946124077326450),(94,1117024657037000736),(95,51513710409126157980705782282666303535),(96,1135043460707270770),(97,2072765),(98,1548445),(99,1035947775424880728),(100,1121516718168154259),(101,16711688238),(102,1121520566727778418),(103,86322065752154),(104,309519468376650167212566765600),(106,7342541798106049106441000790081576),(107,101167351931027),(108,12953403546),(110,8634067138824708964486),(111,100616455241842),(112,16174817440),(113,120410617757835),(114,15705260107),(115,6493974576208073072775),(117,134155586691186),(118,103366375325810),(119,117659959230487),(120,11143175551486863466534),(121,126115634181390342),(122,1581245),(123,108203325485551235583762519),(124,1139444244319371292),(125,139101174382762),(126,12953321617),(127,16979804299),(128,10403012636),(129,105563519238177),(130,190231215824922),(131,10537361542),(132,117270416733608749864181792),(133,846777345796784242),(134,1080990361251938336),(136,2535600816102105130680435150815272),(137,72543223887200859628568623),(138,1121523313090437255),(139,100616723710066),(140,103366308216947),(141,14698234013),(142,15705268371),(144,35364437932010921852551174),(146,120408469757998),(147,74962256307231160689164375),(149,139102919213213),(151,9335174024612539981938),(152,12282183794),(153,513438948245438482),(154,10470162465),(156,16175161570),(157,1612345298024603689),(158,4362453025),(159,139101174382746),(160,16980517084),(161,968391028141899890),(162,1017933376915955826),(164,1135043457821065262),(165,1139527816330846322),(166,1139511320367743022),(168,100616723734642),(169,27112407080),(172,8670816491989286207622),(174,513443896047763474),(176,11806425149670160793647),(180,100616522227758),(184,100066766405679),(186,76473745654655874680430768),(189,224306211160096),(202,120410617757850),(203,1139547609620521074),(211,8634112159971267207218),(214,9150666050919712956463),(219,15053083660431359811636),(221,76473745645662968808358002),(228,11142342363015744405542),(229,138555109343264),(231,11806461178467179749408),(235,76169078846690581281251389),(239,96768433111086),(247,9298280538115193446509),(250,7969961829223346929810),(251,1925152),(252,1035946125889290374),(261,4612231017211802509372),(270,1053962723422060682),(271,4612231017211802493016),(272,9150553451042148909206),(273,100067571810419),(279,7969961829223347151000),(286,68727060914236),(296,292759817054060569),(304,136343267500057),(305,581898015048859899945064489075),(309,891425033308082321392344514600),(317,8781695141208057626671),(324,968374537145081902),(356,704545),(363,1441187618913452064),(364,9297704010833845477409),(366,432),(384,188022394642439),(385,15533194368767754649647),(394,1017933926738837618),(404,1966112),(421,62129386946608),(429,9150666030035836985376),(431,111225787599529898595065903),(436,120410953375858),(437,23622950944),(458,35737886392352),(480,139104664330354),(482,1693419988130136120),(485,1693419988130267192),(487,134704335839346),(507,75264524642091273383190642),(509,15436898419),(511,720928),(548,986407080079573106),(556,413),(560,66528238829624),(576,420),(577,416),(578,428),(579,424),(586,124259109585010),(591,940872213216484013512457814088),(604,517972787932479526),(606,9298280541413661147251),(607,63779392733266),(610,8120885328),(617,4427691511731091570728),(618,891425031574052344718489354278),(622,70730241089731879131857010),(623,1099002568590942322),(624,655392),(625,26105733138),(626,1139547061341356147),(635,1134969235685638192),(656,8634062633022300176498),(674,986406527370879090),(678,1116998272918454304),(680,986406526230118514),(681,307043890308155370335036063782),(682,1139547609687883890),(689,116010692010099),(704,4243233078744013266991),(719,66527433523256),(728,292764765259038737),(729,1017933924591100018),(745,15705260114),(747,62128245702681),(756,63228026216474),(760,1044962120431878259),(763,76473745587107379573063794),(766,7584022560),(777,27447951400),(778,3449143),(793,26374209576),(799,20065976360),(808,3481903),(811,3186995),(812,213310893555784),(820,3547447),(822,9187464955233519591538),(831,16174628910),(834,3547457),(835,222656742391880),(837,8389328928),(838,8389263392),(845,3514703),(848,35738154893344),(849,139104597450940),(850,3449175),(851,3514711),(855,4464621016580431929376),(856,3416411),(865,193521630511136),(868,517973337956999210),(869,35738154893360),(871,3449191),(874,8781695141208057888977),(876,3383659),(877,3416427),(878,3481963),(893,3449203),(913,8120885280),(966,544971292731113504),(989,544997684231667760),(995,68727060914224),(1032,13872496542763753201752),(1040,3481959),(1051,11142297321521979711530),(1053,11806425149669892284448),(1055,4132543606551738744881),(1063,11437526296992653131814),(1077,3514721),(1078,100615582834826),(1079,508942496047685664),(1094,3416445),(1096,1121496924475826326),(1109,3408064),(1123,128650578813027),(1130,3481969),(1132,1080995317913796655),(1142,1693419988129865753),(1143,138555109056627),(1148,11437445227251558113302),(1149,13208332681418425950255),(1180,13577366650333239574576),(1185,12886147105),(1210,563016481593032760),(1214,68725584314442),(1218,11806479192865420607517),(1250,5906112537),(1252,508966138500808784),(1257,1657386792527601711),(1272,10201727009),(1282,1585335794150318160),(1304,508942495779250208),(1305,168776242905094),(1383,12953297041),(1395,139104597409985),(1396,1711436585663078507),(1446,136902150955161),(1449,23623245856),(1476,1396214294534086694),(1479,1842040971433844776),(1482,819738705199775883),(1490,139104597278913),(1502,37783101309051364077600800),(1512,139104060408001),(1522,131957099831405),(1531,11806479223652350337056),(1552,1085494517279621265),(1556,1035929081647349807),(1578,12953255969),(1585,15772475506),(1587,1179695),(1591,12886179873),(1624,1966161),(1655,12886081569),(1667,563012083009421344),(1688,968375087236792473),(1690,15435751495),(1719,68727597850684),(1798,35738154827808),(1799,139104597278877),(1811,11437526291494759424041),(1862,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568941 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x240d8816903bd 0x2b42d980ed024a 0x15424b800b0006 0x82c0a44003802e) (w 0x4ac0388783053a 0x1e0463780470efa 0x3dc056400b8096 0x1dec3be87810016)) (q (w 0x1de416484871042 0x2e02a80170006 0x35c03680af0011 0x31bc00582730236) (w 0x5c02580031286 0x1e343b9400380c6 0x2c400e400b8ede 0x1df416c8778802f))) (q (q (w 0x841648017024e 0xca4009876f003a 0x32c3b940178006 0x5c194801d827a) (w 0x3dc3c0401780c6 0xca4164877b0ef2 0xe624388210efa 0x19fa01dc0610115)) (q (w 0x1f543f38097030a 0xec24386dd0fbe 0x15400b80030072 0x240a685a88073) (w 0x3ac24a82890172 0x125c01c80ad028a 0xe00b800300aa 0xc00e80630651)))) (q (q (q (w 0x1de4015877a8007 0x1dec04b8776802f 0x5c3be401d8ef2 0xae0c28056802f) (w 0xa01cc8ef034d 0x140fc40038112 0x841118563011a 0xb400b4005827e)) (q (w 0x1606c8005030a 0x1de200bc3030901 0x3c201dc1e1106e 0x18fc040403f8c7e) (w 0x121c328803a8087 0x1dcc437829d0056 0x95411d402b8ede 0xac3be403b840e))) (q (q (w 0x10a015c0050006 0xec0e48259006a 0x1de43b9815f017e 0x19443be876f09ce) (w 0xc2408615090e 0x57c69a84b88087 0xc02187790ef6 0x14015876f0592)) (q (w 0x250c03d809a800b 0xae009812d18de 0x6a021c0670009 0x73c1e583c50636) (w 0x13612e867b0e0a 0x231c47d837109c1 0x10c24388210ef2 0x1dea021c76f0006))))) (q (q (q (q (w 0x1dbc3bc80670b02 0x1400180430592 0x20ec12c803e800b 0x51c07e403f83c2) (w 0xb407a81188087 0x14e04e83f280a3 0x1df40af803b007d 0x14427387790ee6)) (q (w 0x121c32884590cf6 0xc03384810c2a 0xdc4346403b8ede 0x1e0c001815f0972) (w 0xfe3bc803b0ef6 0x32028c5530971 0x1dec0af8051030a 0xc01f85cf0ef2))) (q (q (w 0xca4024876f0076 0xee5c780a0801b 0x1eec208806b0f01 0x78403487790bfa) (w 0x3402587730efa 0x2d201fccb10006 0x1abc037405591b2 0x12c3b981e11962)) (q (w 0x1274001877d001a 0xfe001803f00aa 0xec35040558092 0x1214435836b0146) (w 0x54369826a8077 0xaac129813b0c66 0x1b3c2d58e0d072a 0x4e401f40618902)))) (q (q (q (w 0x142031c05507f6 0x1392028c1c3038a 0x1460288e0d053a 0x1cac61481fd02e9) (w 0x13840d383810406 0x1e406186a30b0e 0x1fa034c0670096 0x11610e8195008a)) (q (w 0x1d6c4c282531851 0x12c3b98045008e 0x94c2e886a0808b 0x5540e080150d92) (w 0x163c31986d309aa 0x76c24086cf0b56 0x11400e406b80c2 0x12fc10183970386))) (q (q (w 0x1e0c030806b034e 0x120c34286db00d2 0x19c3bd88c705ba 0x12c3b9803f0a7e) (w 0x1543bc8003001a 0xfc0288782803b 0x74006804b0ee6 0x1de400180630ef6)) (q (w 0x195c084403f80aa 0xe425f8085010e 0xfc2e7858917ee 0x18c16e88c70d0a) (w 0x1543bc801d0f02 0x12c11a80030ee6 0x11c637400d801a 0x4d200ec00d0056)))))) (q (q (q (q (q (w 0x52015c12d01fa 0x31402e401584e6 0xc4c32c4039805a 0x11c03b826309c6) (w 0xfc1118038807f 0x11c001800d0026 0x1bb450289d30a2a 0x121422c877b10d6)) (q (w 0xb2400e87830f8e 0x1dcc0f0800d18de 0x84409040398006 0x15c41f683750626) (w 0x122c17c830f0ad6 0xe840b8827b0be2 0x1bec24286a70d36 0x3cc2f4403f8902))) (q (q (w 0x1b5424585710422 0x1bec3bb83a10026 0x14dc00682c90902 0x1ddc009803e808b) (w 0xd2c260805b0a6e 0x32c401c81e10592 0x34001877d0ede 0x44c039403f8ee6)) (q (w 0x4b4022803f0046 0x1dbc09b894319de 0xd2c260805b00b2 0x784658800d0072) (w 0x174c00187730efa 0x32c401c87770742 0x8e3be800d0592 0x1dea01cc4c50f01)))) (q (q (q (w 0x240ac80ff09ee 0x45406280d70206 0x7844a18c6f04e6 0x8c01c80030ee6) (w 0x32c43be800d0592 0x11c2f487768047 0x12f201cc2c901d2 0x1dec016805700f6)) (q (w 0x9cc00a81550972 0xe40d680050ef2 0x1dcc1648cb11a6a 0xc006894318de) (w 0x1d470740238046 0xf143c18587007f 0x124011404592ea 0x55425c877a80a3))) (q (q (w 0x1e0a00ac01500ce 0x31c167801d1ade 0x543c08417008a 0x4c69a8039000a) (w 0x8c4a18c6f0ee6 0x1443bc84590e0a 0x27c2002c00d0592 0x560158acf169a)) (q (w 0x12c3b7821f0051 0x105c00980210f06 0x5616480150f02 0x4b400a80e10ef9) (w 0x14a002c00d000a 0x19c3be400d85fe 0x76002812e802b 0x1544290808f1729))))) (q (q (q (q (w 0xc01b809e8047 0xa64a18031000a 0xa43ba84191389 0x1e0a014c7730e86) (w 0x1dcc12880290076 0xa64a180030e86 0x235427881c31271 0x2d4c35d86c10db2)) (q (w 0x6e00d86ca8057 0x1dbc00280070005 0x2b9c27a84de8063 0x1d0a01bc021016a) (w 0x884052823f04c2 0xdc3bc83c102be 0x19a400183690ede 0x14dc010809505ba))) (q (q (w 0xa400280b50096 0x43440880bc806f 0x3ec1e7822f0822 0x2f445d284f90b0e) (w 0x11643828037001e 0x19c29b877d012a 0x1405a80210096 0x7400740378052)) (q (w 0x1d0a00ec0050aaa 0x1164382878111da 0x7401385870ede 0xa401080b30096) (w 0x12c01e876e803b 0xc00e88d90052 0xa00ec037016a 0x6dc574400d801a)))) (q (q (q (w 0x77444684d30c26 0x341c5de86bd055e 0x1d6c20886c31392 0x8c1b4804703ea) (w 0xc014804b023a 0x1e0c3bd80050b56 0x861bf81f7003a 0xc01080e50055)) (q (w 0x7dc00e87830ef6 0x175c3ba402186fe 0x7bc3be87430042 0x14cc24e81f7003a) (w 0x1dda010c029016a 0x3bc18a80710126 0x94c00b823f0406 0x125c00280f505c2))) (q (q (w 0x1ac4240861502be 0x12c3b787790906 0x23640fd80030052 0x7dc01480b50042) (w 0x315400e81cb0006 0x57442740178052 0x2a400f401d82be 0xc0068e8d00b6)) (q (w 0xb240e48035000a 0x194400a800302be 0x121c30a86a50d9e 0x7dc3b784e70902) (w 0x1463187790ee6 0x8fc03e8132802b 0xb40a8401f909e 0x7dc6378015000a))))))) (q (q (q (q (q (w 0x38c1ae847a802b 0x32418a803301ba 0x33400b866d06d2 0x151400c4021800a) (w 0xc5401080cf0066 0x33421e80170cda 0xfda00cc005092e 0x27c0014021800a)) (q (w 0x3443c14023800a 0x14001877d0046 0x1dec3b780238ee6 0x1dea013c049002a) (w 0x1dd2011c0150046 0x1dbc01e801902f6 0x13a41e4897c8033 0x1a2c18b849f0d0e))) (q (q (w 0x135400c877709c2 0x54c30983510dae 0x94c12c82550082 0x1204003888d0d9e) (w 0x14fc01e87831156 0x9c3bc815f0046 0x16ac3b9876f0ef6 0x5400b80050006)) (q (w 0x1400e8002800f 0x29447c40198c2a 0x104402484490ef2 0x185439183ff0eea) (w 0x14001835b0902 0x763c080650ede 0x1b6c02685d101a9 0x28c40ab815f0382)))) (q (q (q (w 0x2c2a688ab08b2 0x1dcc00187830062 0x1dec3c080650ede 0xf0417b4023802a) (w 0x308400780250bc6 0x213a012c0050a66 0x1de40af8019005e 0x1cac3918775004a)) (q (w 0x7640ed829d0c2a 0x2c2a684810b62 0x1e04011801d06b6 0x1c3b9876f00ca) (w 0x6ec05a40078006 0x14056801704e6 0x2dc26e80de8017 0x6600280ad002e))) (q (q (w 0x24416b81d70011 0x16a424b816f020e 0x37c098814304a6 0x5c05b8d310182) (w 0x402004c005015a 0x6ac08b80e90132 0x2c43680010f06 0x2b400b889104e6)) (q (w 0x63b98005002a 0x64005c7230ee9 0x5043be40198f02 0x2c002800f00be) (w 0x243ba400b8f02 0x1164345867b082e 0x6400587830f02 0x1c3b980010ef6))))) (q (q (q (q (w 0x125c2fb4001802a 0x65c03d814b014e 0x40028c6f0026 0x32c41af4007802a) (w 0x1dcc67780210efa 0x1c3c184590dda 0x43b780150ef6 0x2e2402e40098006)) (q (w 0x61411e829d059e 0x1df2005c0030392 0x1de40af800b009e 0x31bc00b80470012) (w 0x1e0c3b98cef0ef6 0x121c32884810c2a 0xc000876f000e 0x1640794007802a))) (q (q (w 0x341d183e90602 0x31bc08785d3020a 0x1a9430a88ab0d62 0xc16484810d9e) (w 0x1de40008777002a 0x1e3b780070012 0x584267823301f1 0x1dcc637810f0efa)) (q (w 0x167c23084590cf6 0x1e0420b800300ca 0xfc00082c9000e 0x19463784610b0e) (w 0xb240038781082e 0x133c08840098002 0x1df45f281e106be 0xb2420b859f0ee6)))) (q (q (q (w 0x2e3bd84590dda 0x20c0c580ab1465 0x389c008823f00fa 0x1854002800302ae) (w 0x20fc00d400d8902 0x167c3b984c50632 0x164c006800b0a7e 0x105c004878308c2)) (q (w 0x1dbc003878100ca 0xb2400a877b0006 0x57c00f400b8002 0x18542c9800d0016) (w 0x243c1848108c2 0x1e043b98065082e 0xb24002876f000e 0x5400180010ef6))) (q (w 0x42c0d480e6800f 0x3140028151002e 0x4b46378cef000e 0x319c00b80430002) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568941 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1233 u84 84),Z2209,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u1 Z423 1),Z1452,(R u48 Z2453 48),Z3617⟩,⟨Z663,(R u39 Z1764 39),Z2742,Z3849⟩,⟨(R u18 Z983 18),(R u48 (R u39 Z2020 39) 48),(R Z2962 u123 123),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1282 u81 81) u90 90),(R u48 Z2240 48),Z3424⟩,⟨(R (R Z509 u66 66) u90 90),Z1503,(R (R Z2615 u55 55) u59 59),Z3706⟩,⟨Z718,(R u98 Z1828 98),(R u86 Z2783 86),Z3883⟩,⟨Z1063,Z2076,Z3003,Z4050⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3500⟩,⟨(R Z561 u79 79),(R u86 Z1540 86),Z2647,Z3761⟩,⟨Z814,Z1886,Z2871,Z3918⟩,⟨Z1130,(R Z2112 u97 97),Z3113,Z4114⟩⟩,⟨⟨Z391,Z1404,(R Z2327 u125 125),Z3574⟩,⟨Z614,(R (R Z1654 u95 95) u128 128),(R (R Z2696 u84 84) u114 114),Z3809⟩,⟨Z936,(R u98 Z1938 98),(R Z2911 u128 128),Z3946⟩,⟨Z1191,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128),Z4157⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1242,(R Z2219 u123 123),Z3321⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R u48 (R Z2460 u47 47) 48),Z3632⟩,⟨(R Z667 u79 79),Z1781,(R Z2751 u125 125),Z3861⟩,⟨Z1038,(R u48 Z2031 48),Z2966,Z4024⟩⟩,⟨⟨Z185,(R u18 Z1293 18),Z2252,Z3446⟩,⟨Z528,Z1512,Z2621,Z3724⟩,⟨Z722,(R u98 Z1838 98),Z2793,Z3895⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2086 u33 33),(R (R Z3017 u90 90) u114 114),Z4060⟩⟩,⟨⟨Z275,(R (R Z1389 u95 95) u123 123),Z2303,Z3524⟩,⟨Z575,(R Z1549 u90 90),Z2655,Z3765⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1899 u97 97) u103 103),(R Z2880 u55 55),Z3925⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),(R Z3121 u123 123),Z4121⟩⟩,⟨⟨Z398,Z1412,Z2363,Z3579⟩,⟨Z618,(R u34 Z1719 34),Z2706,Z3817⟩,⟨Z960,(R u98 Z1948 98),Z2932,Z3959⟩,⟨Z1202,Z2174,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1251,Z2223,Z3327⟩,⟨(R u65 Z449 65),Z1490,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3641⟩,⟨Z674,(R (R Z1795 u97 97) u103 103),Z2756,Z3874⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z2059 u103 103) u112 112),Z2977,Z4034⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2259,Z3471⟩,⟨Z542,(R Z1521 u22 22),Z2632,Z3735⟩,⟨(R u48 Z790 48),Z1850,(R u127 Z2834 127),Z3902⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2094,Z3087,Z4068⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),Z2311,Z3540⟩,⟨Z595,Z1620,(R Z2670 u50 50),Z3789⟩,⟨(R u18 Z891 18),Z1905,Z2891,Z3935⟩,⟨(R Z1178 u71 71),(R u98 Z2145 98),Z3195,Z4128⟩⟩,⟨⟨(R Z403 u71 71),Z1427,Z2375,Z3595⟩,⟨Z638,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨(R (R Z964 u81 81) u84 84),(R u39 (R u7 Z1965 7) 39),(R (R Z2938 u59 59) u61 61),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u86 Z1212 86),(R (R Z2195 u47 47) u59 59),(R u63 Z3266 63),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1273,(R u48 Z2230 48),Z3337⟩,⟨(R Z483 u2 2),(R Z1498 u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3684⟩,⟨Z707,(R u34 Z1811 34),(R (R Z2778 u22 22) u50 50),Z3878⟩,⟨(R u86 Z1053 86),Z2065,(R Z2991 u50 50),Z4045⟩⟩,⟨⟨(R u1 Z211 1),Z1344,(R Z2271 u112 112),Z3493⟩,⟨Z554,Z1530,(R Z2642 u123 123),Z3756⟩,⟨(R u48 Z795 48),(R u39 Z1866 39),(R u127 Z2847 127),Z3913⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2103,(R Z3094 u59 59),Z4075⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),Z1399,(R Z2323 u125 125),Z3559⟩,⟨Z606,(R Z1630 u31 31),Z2679,Z3801⟩,⟨Z924,(R u34 Z1918 34),(R Z2907 u128 128),Z3939⟩,⟨Z1182,(R u98 Z2154 98),(R (R Z3201 u46 46) u61 61),Z4153⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1442 u84 84) u90 90),(R Z2379 u112 112),Z3613⟩,⟨Z651,Z1746,Z2730,Z3835⟩,⟨(R u18 Z971 18),(R u48 (R u39 Z2013 39) 48),Z2958,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u86 Z1222 86),Z2201,(R u63 (R u48 Z3270 48) 63),(R u86 Z1222 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2214,Z3317⟩,⟨(R u1 Z424 1),Z1455,(R u48 (R (R Z2456 u46 46) u47 47) 48),Z3618⟩,⟨Z664,(R u39 Z1765 39),(R Z2747 u125 125),Z3854⟩,⟨(R u18 Z985 18),(R u39 Z2021 39),(R Z2963 u125 125),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z172,(R (R Z1285 u81 81) u90 90),(R u48 Z2241 48),Z3427⟩,⟨(R (R Z510 u66 66) u90 90),Z1504,(R (R Z2616 u55 55) u59 59),Z3716⟩,⟨Z719,(R u98 Z1829 98),Z2787,Z3884⟩,⟨Z1064,Z2077,(R (R Z3013 u90 90) u114 114),Z4054⟩⟩,⟨⟨(R u65 Z238 65),Z1369,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3505⟩,⟨(R Z563 u79 79),(R u86 Z1541 86),Z2652,Z3762⟩,⟨Z815,Z1887,Z2872,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u7 Z1132 7),(R Z2114 u97 97),(R (R Z3118 u123 123) u128 128),Z4118⟩⟩,⟨⟨Z394,Z1406,(R Z2328 u125 125),Z3575⟩,⟨Z615,(R (R Z1655 u95 95) u128 128),(R (R Z2697 u84 84) u114 114),Z3810⟩,⟨Z937,(R u98 Z1942 98),Z2912,Z3955⟩,⟨Z1192,(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128),Z4158⟩⟩⟩,⟨⟨⟨Z88,Z1245,(R Z2220 u123 123),Z3323⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),Z2488,Z3633⟩,⟨(R Z668 u79 79),Z1782,(R Z2752 u125 125),Z3866⟩,⟨Z1039,Z2053,Z2968,Z4028⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1297 18),Z2253,Z3447⟩,⟨Z532,Z1513,Z2623,Z3725⟩,⟨Z723,(R u98 Z1839 98),(R u86 Z2794 86),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2088 u33 33),Z3071,Z4061⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1390 u95 95) u123 123),Z2304,Z3525⟩,⟨Z581,Z1606,Z2656,Z3773⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1900 u97 97) u103 103),(R Z2881 u55 55),Z3929⟩,⟨Z1168,(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128),Z4122⟩⟩,⟨⟨(R Z400 u71 71),Z1413,Z2364,Z3582⟩,⟨Z625,(R u34 Z1720 34),Z2719,Z3823⟩,⟨Z961,(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R Z1205 u22 22),Z2179,(R u127 Z3260 127),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1256 u17 17),(R u48 Z2224 48),Z3328⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3651⟩,⟨(R Z694 u46 46),Z1799,Z2761,Z3875⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z2061 u103 103) u112 112),Z2978,Z4035⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1306 18),Z2265,Z3488⟩,⟨Z546,(R Z1525 u22 22),Z2633,Z3738⟩,⟨Z791,Z1852,(R u127 Z2837 127),Z3903⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2096,Z3091,Z4069⟩⟩,⟨⟨(R u86 Z293 86),Z1394,Z2313,Z3543⟩,⟨Z596,Z1623,(R Z2671 u50 50),Z3794⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u34 Z1906 34),Z2897,Z3936⟩,⟨(R (R Z1179 u71 71) u95 95),(R u98 Z2148 98),(R (R Z3198 u46 46) u61 61),Z4129⟩⟩,⟨⟨(R Z404 u71 71),Z1430,(R Z2376 u112 112),Z3596⟩,⟨(R Z639 u15 15),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨(R (R Z965 u81 81) u84 84),(R u39 (R u7 Z1971 7) 39),Z2946,(R (R Z3966 u15 15) u79 79)⟩,⟨Z1216,(R (R Z2196 u47 47) u59 59),(R u63 (R u48 Z3267 48) 63),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1274,Z2233,Z3339⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3686⟩,⟨Z711,(R u34 Z1813 34),(R (R Z2779 u22 22) u50 50),Z3880⟩,⟨(R u86 Z1057 86),Z2068,Z2992,Z4046⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1363 u31 31) u59 59),(R Z2275 u112 112),Z3495⟩,⟨Z558,(R u86 Z1534 86),(R Z2644 u123 123),Z3758⟩,⟨(R u48 Z796 48),(R u39 Z1867 39),(R u127 Z2850 127),Z3914⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2106,(R Z3096 u59 59),Z4076⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),Z1400,Z2324,Z3560⟩,⟨Z610,(R Z1631 u31 31),Z2681,Z3803⟩,⟨Z926,(R u98 Z1932 98),Z2908,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1187,(R u98 Z2157 98),Z3220,Z4154⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1444 u84 84) u90 90),(R Z2381 u112 112),Z3614⟩,⟨Z652,(R u39 Z1752 39),Z2733,Z3837⟩,⟨(R u18 Z972 18),(R u39 Z2014 39),(R (R Z2959 u123 123) u125 125),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u86 Z1223 86),Z2203,(R u63 Z3271 63),(R u86 Z1223 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R Z2217 u123 123),Z3318⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),(R u48 (R (R Z2458 u46 46) u47 47) 48),Z3619⟩,⟨(R Z665 u79 79),(R Z1770 u33 33),(R Z2748 u125 125),Z3858⟩,⟨Z1023,(R u48 Z2025 48),(R (R Z2964 u123 123) u125 125),Z4017⟩⟩,⟨⟨Z174,(R (R Z1286 u81 81) u90 90),(R u48 Z2242 48),Z3441⟩,⟨Z512,Z1507,(R (R Z2619 u55 55) u59 59),Z3719⟩,⟨Z720,(R u98 Z1836 98),(R u86 Z2788 86),Z3885⟩,⟨Z1065,Z2080,(R (R Z3015 u90 90) u114 114),Z4055⟩⟩,⟨⟨(R u65 Z239 65),Z1370,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3517⟩,⟨Z565,Z1542,Z2653,Z3763⟩,⟨Z817,Z1888,Z2875,Z3923⟩,⟨(R u7 Z1135 7),(R Z2115 u97 97),(R (R Z3119 u123 123) u128 128),Z4119⟩⟩,⟨⟨Z396,Z1407,Z2361,Z3577⟩,⟨Z616,(R (R Z1656 u95 95) u128 128),(R (R Z2699 u84 84) u114 114),Z3813⟩,⟨(R Z940 u17 17),(R u98 Z1943 98),Z2920,Z3956⟩,⟨Z1199,Z2166,(R (R Z3227 u125 125) u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1247,(R Z2221 u123 123),Z3324⟩,⟨(R u65 Z446 65),Z1478,Z2499,Z3635⟩,⟨(R Z670 u79 79),Z1792,Z2753,Z3868⟩,⟨Z1043,Z2056,Z2969,Z4030⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1299 18),Z2257,Z3456⟩,⟨(R Z533 u15 15),Z1516,Z2624,Z3726⟩,⟨Z777,(R u98 Z1840 98),(R u86 Z2795 86),Z3900⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2089 u33 33),Z3085,Z4063⟩⟩,⟨⟨(R u86 Z281 86),(R Z1391 u123 123),Z2306,Z3536⟩,⟨Z593,Z1617,Z2664,Z3774⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1901 u97 97) u103 103),(R Z2883 u55 55),Z3930⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 Z2131 34),(R Z3123 u128 128),Z4123⟩⟩,⟨⟨(R Z401 u71 71),Z1420,Z2365,Z3589⟩,⟨Z628,(R u34 Z1723 34),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨Z962,Z1955,(R (R Z2934 u59 59) u61 61),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u86 Z1210 86),(R (R Z2191 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1259 u17 17),(R u48 Z2228 48),Z3333⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),Z2525,Z3670⟩,⟨(R Z695 u46 46),(R u34 Z1802 34),Z2767,Z3876⟩,⟨(R u86 Z1051 86),(R (R Z2062 u103 103) u112 112),(R Z2989 u50 50),Z4040⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1341,Z2269,Z3489⟩,⟨Z547,(R u86 Z1528 86),Z2636,Z3739⟩,⟨(R u48 Z792 48),(R u39 Z1854 39),(R u127 Z2841 127),Z3907⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2097,(R Z3092 u59 59),Z4073⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),Z1395,Z2317,Z3546⟩,⟨Z597,(R Z1628 u31 31),(R Z2673 u50 50),Z3799⟩,⟨Z917,(R u34 Z1911 34),Z2904,Z3937⟩,⟨(R (R Z1180 u71 71) u95 95),(R u98 Z2151 98),(R Z3199 u61 61),Z4131⟩⟩,⟨⟨Z405,Z1439,(R Z2377 u112 112),Z3602⟩,⟨(R Z640 u15 15),(R u98 Z1739 98),Z2727,Z3830⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2947,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1217,Z2197,(R u63 Z3268 63),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1277,(R u48 Z2235 48),Z3341⟩,⟨Z498,Z1500,Z2594,Z3688⟩,⟨Z713,(R u98 Z1826 98),Z2781,Z3881⟩,⟨(R u86 Z1058 86),Z2070,Z2994,Z4048⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1364 u31 31) u59 59),Z2276,Z3496⟩,⟨(R Z559 u79 79),(R u86 Z1535 86),(R Z2645 u123 123),Z3759⟩,⟨(R u48 Z797 48),(R u39 Z1868 39),(R Z2855 u103 103),Z3916⟩,⟨(R u86 Z1126 86),Z2109,Z3111,Z4077⟩⟩,⟨⟨Z353,Z1401,(R Z2325 u125 125),Z3561⟩,⟨Z612,Z1649,Z2690,Z3806⟩,⟨Z934,(R u98 Z1936 98),(R Z2909 u128 128),Z3944⟩,⟨Z1189,(R u98 Z2158 98),Z3222,Z4155⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1446 u84 84) u90 90),(R u127 Z2420 127),Z3615⟩,⟨Z653,Z1754,Z2736,Z3847⟩,⟨(R u18 Z974 18),(R u48 (R u39 Z2016 39) 48),(R (R Z2960 u123 123) u125 125),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u86 Z1224 86),Z2205,(R u63 (R u48 Z3272 48) 63),(R u86 Z1224 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1239,Z2218,Z3319⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),(R u48 (R (R Z2459 u46 46) u47 47) 48),Z3620⟩,⟨(R Z666 u79 79),Z1780,(R Z2750 u125 125),Z3860⟩,⟨Z1037,(R u48 Z2028 48),Z2965,Z4019⟩⟩,⟨⟨Z176,(R u18 Z1290 18),Z2247,Z3445⟩,⟨Z522,Z1510,(R (R Z2620 u55 55) u59 59),Z3722⟩,⟨Z721,(R u98 Z1837 98),(R u86 Z2789 86),Z3886⟩,⟨Z1069,Z2083,(R (R Z3016 u90 90) u114 114),Z4059⟩⟩,⟨⟨(R Z244 u71 71),Z1381,(R (R Z2302 u47 47) u61 61),Z3521⟩,⟨Z571,(R u86 Z1546 86),Z2654,Z3764⟩,⟨Z820,Z1898,Z2878,Z3924⟩,⟨(R u7 Z1141 7),Z2117,(R (R Z3120 u123 123) u128 128),Z4120⟩⟩,⟨⟨Z397,Z1411,Z2362,Z3578⟩,⟨Z617,(R (R Z1657 u95 95) u128 128),Z2700,Z3816⟩,⟨(R Z941 u17 17),(R u98 Z1944 98),Z2922,Z3957⟩,⟨Z1200,Z2170,(R Z3229 u128 128),Z4160⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1248,(R Z2222 u123 123),Z3325⟩,⟨(R u65 Z447 65),Z1479,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3639⟩,⟨Z671,(R (R Z1794 u97 97) u103 103),Z2755,Z3873⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z2058 u103 103) u112 112),Z2972,Z4032⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u18 Z1302 18),Z2258,Z3458⟩,⟨Z541,Z1519,Z2630,Z3733⟩,⟨Z789,(R u98 Z1841 98),(R u86 Z2799 86),Z3901⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2093,Z3086,Z4064⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1392 u95 95) u123 123),Z2309,Z3538⟩,⟨Z594,Z1618,Z2665,Z3787⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1904 u97 97) u103 103),(R Z2884 u55 55),Z3934⟩,⟨(R Z1177 u95 95),(R u34 Z2132 34),Z3177,Z4127⟩⟩,⟨⟨(R Z402 u71 71),Z1426,Z2374,Z3591⟩,⟨Z637,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨Z963,(R u39 (R u7 Z1962 7) 39),(R (R Z2935 u59 59) u61 61),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u86 Z1211 86),(R (R Z2193 u47 47) u59 59),(R u63 Z3265 63),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1260 u17 17),(R u48 Z2229 48),Z3335⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3680⟩,⟨Z701,(R u34 Z1810 34),(R (R Z2776 u22 22) u50 50),Z3877⟩,⟨(R u86 Z1052 86),Z2064,(R Z2990 u50 50),Z4044⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1343,(R Z2270 u112 112),Z3491⟩,⟨Z548,Z1529,(R Z2641 u123 123),Z3741⟩,⟨(R u48 Z793 48),(R u39 Z1855 39),(R u127 Z2843 127),Z3908⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2102,(R Z3093 u59 59),Z4074⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),Z1398,Z2320,Z3553⟩,⟨Z600,(R Z1629 u31 31),Z2678,Z3800⟩,⟨Z922,(R u34 Z1917 34),(R Z2906 u128 128),Z3938⟩,⟨(R (R Z1181 u71 71) u95 95),(R u98 Z2152 98),(R (R Z3200 u46 46) u61 61),Z4132⟩⟩,⟨⟨Z406,(R (R Z1441 u84 84) u90 90),(R Z2378 u112 112),Z3604⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2729,Z3831⟩,⟨(R (R Z967 u81 81) u84 84),Z2011,Z2948,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1218,Z2200,(R u63 Z3269 63),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1280,(R u48 Z2236 48),Z3417⟩,⟨(R (R Z506 u66 66) u90 90),Z1501,Z2598,Z3697⟩,⟨Z717,(R u98 Z1827 98),Z2782,Z3882⟩,⟨(R u86 Z1059 86),Z2074,Z2997,Z4049⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1366 u31 31) u59 59),Z2294,Z3498⟩,⟨(R Z560 u79 79),Z1536,(R Z2646 u123 123),Z3760⟩,⟨(R Z798 u15 15),(R Z1877 u33 33),Z2859,Z3917⟩,⟨Z1129,(R Z2111 u97 97),Z3112,Z4078⟩⟩,⟨⟨(R u7 Z362 7),Z1403,(R Z2326 u125 125),Z3572⟩,⟨Z613,(R Z1653 u95 95),(R (R Z2695 u84 84) u114 114),Z3808⟩,⟨Z935,(R u98 Z1937 98),(R Z2910 u128 128),Z3945⟩,⟨Z1190,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128),Z4156⟩⟩,⟨⟨(R u1 Z421 1),Z1447,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3616⟩,⟨Z654,(R u39 Z1763 39),Z2739,Z3848⟩,⟨(R u18 Z981 18),(R u48 (R u39 Z2019 39) 48),(R (R Z2961 u123 123) u125 125),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1228,Z2207,(R u63 Z3273 63),Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
