import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576198 : Store4 := (node (node (node (node (node (lf 2113554) (lf 16913441010) (lf 2113554) (lf 2113554)) (node (lf 62126769446957) (lf 3178821) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115490054304) (lf 1277980) (lf 106115490054304) (lf 106115490054304)) (lf 1612345848116297766)) (node (node (lf 7969822190145161576584) (lf 14020102025498287898684) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396146124410372118) (lf 3309923) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 614471) (lf 126456320278586) (lf 614471) (lf 614471)) (lf 1630362445917470762)) (node (node (lf 157232310468630) (lf 8657969217) (lf 157232310468630) (lf 157232310468630)) (node (lf 136901614297241) (lf 3539315) (lf 136901614297241) (lf 136901614297241)) (node (lf 188022394503190) (lf 2031736) (lf 188022394503190) (lf 188022394503190)) (lf 16175194347)) (node (node (lf 15503646887) (lf 3227941) (lf 15503646887) (lf 15503646887)) (node (lf 68723839311931) (lf 3473791) (lf 68723839311931) (lf 68723839311931)) (lf 8389369933) (lf 1666395641519816786))) (node (node (node (lf 1245333) (lf 13872528070710125199448) (lf 1245333) (lf 1245333)) (node (lf 63225878470707) (lf 3359063) (lf 63225878470707) (lf 63225878470707)) (node (lf 598087) (lf 133051376877596) (lf 598087) (lf 598087)) (lf 130857454854310)) (node (node (lf 237595) (lf 139104597410012) (lf 237595) (lf 237595)) (node (lf 101167352135830) (lf 3342697) (lf 101167352135830) (lf 101167352135830)) (node (lf 7583965257) (lf 138550948364346) (lf 7583965257) (lf 7583965257)) (lf 15839617194)) (node (node (lf 4362346521) (lf 3293443) (lf 4362346521) (lf 4362346521)) (node (lf 33539064487979) (lf 3252619) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 133056342933606) (lf 5973385241) (lf 5973385241)) (lf 1958119)) (node (node (lf 1400875) (lf 3211559) (lf 1400875) (lf 1400875)) (node (lf 139100906021021) (lf 100065759117336) (lf 139100906021021) (lf 139100906021021)) (lf 14967087313) (lf 1999091))) (node (node (node (lf 204823) (lf 136905574121688) (lf 204823) (lf 204823)) (node (lf 16241836211) (lf 3391835) (lf 16241836211) (lf 16241836211)) (node (lf 5973352521) (lf 1490998) (lf 5973352521) (lf 5973352521)) (lf 66528037642343)) (node (node (lf 483355) (lf 3129472) (lf 483355) (lf 483355)) (node (lf 35737953558581) (lf 3342701) (lf 35737953558581) (lf 35737953558581)) (node (lf 679955) (lf 131954281152576) (lf 679955) (lf 679955)) (lf 68726792478797)) (node (node (lf 12953329821) (lf 3514795) (lf 12953329821) (lf 12953329821)) (node (lf 1414162721943142426) (lf 3219847) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711884953) (lf 136355146301546) (lf 16711884953) (lf 16711884953)) (lf 13577380161131920359472)) (node (node (lf 15704998059) (lf 3424567) (lf 15704998059) (lf 15704998059)) (node (lf 1581121) (lf 128653061865496) (lf 1581121) (lf 1581121)) (lf 122060556402848) (lf 68727597867123))) (node (node (node (lf 450583) (lf 2072701) (lf 450583) (lf 450583)) (node (lf 31339772796967) (lf 3539291) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755211) (lf 136351656640566) (lf 6241755211) (lf 6241755211)) (lf 16712016103)) (node (node (lf 2214813719) (lf 8658067569) (lf 2214813719) (lf 2214813719)) (node (lf 66524816023577) (lf 3457393) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852499029) (lf 1884262) (lf 7852499029) (lf 7852499029)) (lf 139104396091627)) (node (node (lf 1368103) (lf 3440927) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 3359103) (lf 1548349) (lf 1548349)) (node (lf 190221686226970) (lf 138554572243056) (lf 190221686226970) (lf 190221686226970)) (lf 132507124957392)) (node (node (lf 15973302438) (lf 3522875) (lf 15973302438) (lf 15973302438)) (node (lf 11806492703664571351072) (lf 138548666662936) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 63229100089443) (lf 13724936101522781667380)))) (node (node (node (node (lf 1253513) (lf 16913465589) (lf 1253513) (lf 1253513)) (node (lf 1466419) (lf 3293509) (lf 1466419) (lf 1466419)) (node (lf 12953551008) (lf 126454307012636) (lf 12953551008) (lf 12953551008)) (lf 1612345848116068390)) (node (node (lf 7969822190145161560200) (lf 139104664527069) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957911) (lf 3424615) (lf 101717107957911) (lf 101717107957911)) (node (lf 183623811153990) (lf 131953878499386) (lf 183623811153990) (lf 183623811153990)) (lf 1630362445917274154)) (node (node (lf 1318945) (lf 3162371) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 3277173) (lf 12953526425) (lf 12953526425)) (node (lf 188021991850006) (lf 2064508) (lf 188021991850006) (lf 188021991850006)) (lf 16175194343)) (node (node (lf 1515687) (lf 3260709) (lf 1515687) (lf 1515687)) (node (lf 68723570860085) (lf 3506559) (lf 68723570860085) (lf 68723570860085)) (lf 16980353181) (lf 1666395641519816754))) (node (node (node (lf 1278101) (lf 13872528070710125199416) (lf 1278101) (lf 1278101)) (node (lf 11289920815357093109778) (lf 3424599) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 843847) (lf 136349911810076) (lf 843847) (lf 843847)) (lf 15571148966)) (node (node (lf 3959660571) (lf 139104597409980) (lf 3959660571) (lf 3959660571)) (node (lf 101167352037526) (lf 3391851) (lf 101167352037526) (lf 101167352037526)) (node (lf 1974481) (lf 1572928) (lf 1974481) (lf 1974481)) (lf 15973834922)) (node (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414163272303001642) (lf 3375481) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 8120901705) (lf 136354877866086) (lf 8120901705) (lf 8120901705)) (lf 13577380161132188991568)) (node (node (lf 58827831877675) (lf 3244331) (lf 58827831877675) (lf 58827831877675)) (node (lf 139101174472861) (lf 102264782405656) (lf 139101174472861) (lf 139101174472861)) (lf 14967087265) (lf 16376553650))) (node (node (node (lf 3691192343) (lf 136905574121656) (lf 3691192343) (lf 3691192343)) (node (lf 16241868979) (lf 3440987) (lf 16241868979) (lf 16241868979)) (node (lf 7047094345) (lf 128655075131446) (lf 7047094345) (lf 7047094345)) (lf 1621361844068098120)) (node (node (lf 1523867) (lf 1958111) (lf 1523867) (lf 1523867)) (node (lf 35737953558553) (lf 3285391) (lf 35737953558553) (lf 35737953558553)) (node (lf 7718199315) (lf 133053792796736) (lf 7718199315) (lf 7718199315)) (lf 68726792478765)) (node (node (lf 12953329817) (lf 3547567) (lf 12953329817) (lf 12953329817)) (node (lf 103916399648939) (lf 3375485) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241804363) (lf 138554169589866) (lf 6241804363) (lf 6241804363)) (lf 1085498367919587536)) (node (node (lf 3288703019) (lf 3506487) (lf 3288703019) (lf 3288703019)) (node (lf 35738222010417) (lf 131951596797976) (lf 35738222010417) (lf 35738222010417)) (lf 122060556337312) (lf 68727329415253))) (node (node (node (lf 1491095) (lf 14020102025498824900700) (lf 1491095) (lf 1491095)) (node (lf 1396146674501828646) (lf 3318163) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 7315497035) (lf 138550679928886) (lf 7315497035) (lf 7315497035)) (lf 16712081641)) (node (node (lf 270363) (lf 8658067521) (lf 270363) (lf 270363)) (node (lf 12953526455) (lf 3482023) (lf 12953526455) (lf 12953526455)) (node (lf 5973368903) (lf 1917034) (lf 5973368903) (lf 5973368903)) (lf 16108069098)) (node (node (lf 19730448423) (lf 3490079) (lf 19730448423) (lf 19730448423)) (node (lf 35738222026805) (lf 3383707) (lf 35738222026805) (lf 35738222026805)) (node (lf 190221015138330) (lf 136355683172466) (lf 190221015138330) (lf 190221015138330)) (lf 132506990739664)) (node (node (lf 1949866) (lf 3375425) (lf 1949866) (lf 1949866)) (node (lf 11806492703664571285536) (lf 100066027552796) (lf 11806492703664571285536) (lf 11806492703664571285536)) (lf 194620672491619) (lf 13724936103172250435636)))) (node (node (node (node (lf 13959954568) (lf 2039929) (lf 13959954568) (lf 13959954568)) (node (lf 32439284441139) (lf 3457359) (lf 32439284441139) (lf 32439284441139)) (node (lf 12953518240) (lf 128653330300956) (lf 12953518240) (lf 12953518240)) (lf 1612345298024710182)) (node (node (lf 1269787) (lf 139104664527037) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 3457383) (lf 100617327796375) (lf 100617327796375)) (node (lf 1712209) (lf 133053390143546) (lf 1712209) (lf 1712209)) (lf 1630361895557480490)) (node (node (lf 2214830105) (lf 3187075) (lf 2214830105) (lf 2214830105)) (node (lf 16711688377) (lf 3309941) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 128658296356966) (lf 1777753) (lf 1777753)) (lf 1974511)) (node (node (lf 1908903) (lf 3309861) (lf 1908903) (lf 1908903)) (node (lf 106115557187741) (lf 3539327) (lf 106115557187741) (lf 106115557187741)) (lf 16913244316) (lf 1666395641519685682))) (node (node (node (lf 1237015) (lf 13872528070709319761976) (lf 1237015) (lf 1237015)) (node (lf 133603213631667) (lf 3490135) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973286983) (lf 102266795671606) (lf 5973286983) (lf 5973286983)) (lf 15973802150)) (node (node (lf 3959644179) (lf 139104597278908) (lf 3959644179) (lf 3959644179)) (node (lf 100617260679318) (lf 3441003) (lf 100617260679318) (lf 100617260679318)) (node (lf 696403) (lf 126456722931776) (lf 696403) (lf 696403)) (lf 1941613)) (node (node (lf 10805813401) (lf 3449251) (lf 10805813401) (lf 10805813401)) (node (lf 1414163272303001626) (lf 3449251) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 5973286937) (lf 138553901154406) (lf 5973286937) (lf 5973286937)) (lf 13577380161132188991536)) (node (node (lf 163834346438699) (lf 3309875) (lf 163834346438699) (lf 163834346438699)) (node (lf 105565801365660) (lf 105563317338136) (lf 105565801365660) (lf 105565801365660)) (lf 14967054545) (lf 1990834))) (node (node (node (lf 3691175955) (lf 136905573990584) (lf 3691175955) (lf 3691175955)) (node (lf 7852204085) (lf 3473755) (lf 7852204085) (lf 7852204085)) (node (lf 630859) (lf 131953610063926) (lf 630859) (lf 630859)) (lf 136905372803303)) (node (node (lf 51131384602653) (lf 1949918) (lf 51131384602653) (lf 51131384602653)) (node (lf 66524816023607) (lf 3375473) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852433491) (lf 136352327729216) (lf 7852433491) (lf 7852433491)) (lf 68727060930637)) (node (node (lf 1581217) (lf 3383707) (lf 1581217) (lf 1581217)) (node (lf 103366643826858) (lf 3391869) (lf 103366643826858) (lf 103366643826858)) (node (lf 190221686292554) (lf 133057014022256) (lf 190221686292554) (lf 190221686292554)) (lf 132507124990184)) (node (node (lf 7315267629) (lf 3522871) (lf 7315267629) (lf 7315267629)) (node (lf 35738222010401) (lf 133051108442136) (lf 35738222010401) (lf 35738222010401)) (lf 122060287901856) (lf 68727329415221))) (node (node (node (lf 48930482233367) (lf 14020102025498824900668) (lf 48930482233367) (lf 48930482233367)) (node (lf 1396146674501828630) (lf 3514795) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 6241787981) (lf 105565599039546) (lf 6241787981) (lf 6241787981)) (lf 1925227)) (node (node (lf 270359) (lf 8658034801) (lf 270359) (lf 270359)) (node (lf 12416639129) (lf 3391859) (lf 12416639129) (lf 12416639129)) (node (lf 188022394601542) (lf 1966192) (lf 188022394601542) (lf 188022394601542)) (lf 16913375466)) (node (node (lf 1499303) (lf 3522847) (lf 1499303) (lf 1499303)) (node (lf 35738222026797) (lf 3408255) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 138555109113976) (lf 1810525) (lf 1810525)) (lf 1990771)) (node (node (lf 1949862) (lf 3522881) (lf 1949862) (lf 1949862)) (node (lf 11806492703664302850080) (lf 102265050841116) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 194621209395299) (lf 139104933028083)))) (node (node (node (node (lf 3422773267) (lf 66528305946681) (lf 3422773267) (lf 3422773267)) (node (lf 32439284424723) (lf 3490127) (lf 32439284424723) (lf 32439284424723)) (node (lf 178126521466952) (lf 131951865233436) (lf 178126521466952) (lf 178126521466952)) (lf 15973810407)) (node (node (lf 3959660571) (lf 139104664395965) (lf 3959660571) (lf 3959660571)) (node (lf 101167352135846) (lf 3506535) (lf 101167352135846) (lf 101167352135846)) (node (lf 7583965261) (lf 136351925076026) (lf 7583965261) (lf 7583965261)) (lf 15973843179)) (node (node (lf 4362346525) (lf 3195139) (lf 4362346525) (lf 4362346525)) (node (lf 16711622809) (lf 3342709) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 131956831289446) (lf 8120901717) (lf 8120901717)) (lf 1958123)) (node (node (lf 1908921) (lf 3326245) (lf 1908921) (lf 1908921)) (node (lf 139101174472891) (lf 85772107743256) (lf 139101174472891) (lf 139101174472891)) (lf 14967087321) (lf 1666395090623021106))) (node (node (node (lf 3691192343) (lf 136905641238745) (lf 3691192343) (lf 3691192343)) (node (lf 12483739827) (lf 3359067) (lf 12483739827) (lf 12483739827)) (node (lf 7047028807) (lf 105565330604086) (lf 7047028807) (lf 7047028807)) (lf 1908841)) (node (node (lf 221203) (lf 139104060407996) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 3457387) (lf 1515577) (lf 1515577)) (node (lf 942163) (lf 128655746220096) (lf 942163) (lf 942163)) (lf 68727060930667)) (node (node (lf 1319069) (lf 3482023) (lf 1319069) (lf 1319069)) (node (lf 1414163272302936090) (lf 3187075) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 8120901657) (lf 131957099724906) (lf 8120901657) (lf 8120901657)) (lf 13577380161132188794928)) (node (node (lf 15772115115) (lf 3408183) (lf 15772115115) (lf 15772115115)) (node (lf 138551150198940) (lf 1245208) (lf 138551150198940) (lf 138551150198940)) (lf 14564335777) (lf 2007157))) (node (node (node (lf 188435) (lf 136904768684216) (lf 188435) (lf 188435)) (node (lf 1499191) (lf 3490139) (lf 1499191) (lf 1499191)) (node (lf 876619) (lf 133053121708086) (lf 876619) (lf 876619)) (lf 16175145191)) (node (node (lf 8117414157133615939732) (lf 8658067577) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136281) (lf 3408241) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852466261) (lf 138551351017536) (lf 7852466261) (lf 7852466261)) (lf 13429788193594314162220)) (node (node (lf 19596214316) (lf 3408159) (lf 19596214316) (lf 19596214316)) (node (lf 103366643826842) (lf 3416479) (lf 103366643826842) (lf 103366643826842)) (node (lf 190221686292506) (lf 136355548954736) (lf 190221686292506) (lf 190221686292506)) (lf 132507124990160)) (node (node (lf 1392806) (lf 3391803) (lf 1392806) (lf 1392806)) (node (lf 35737953509409) (lf 136349643374616) (lf 35737953509409) (lf 35737953509409)) (lf 120960776274080) (lf 13724918087124272185396))) (node (node (node (lf 48932092911641) (lf 14020102025498824769596) (lf 48932092911641) (lf 48932092911641)) (node (lf 1396146674501730326) (lf 3260771) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 7315529805) (lf 1523770) (lf 7315529805) (lf 7315529805)) (lf 1630362445917470794)) (node (node (lf 221207) (lf 8658034753) (lf 221207) (lf 221207)) (node (lf 16711622839) (lf 3424627) (lf 16711622839) (lf 16711622839)) (node (lf 188022394601494) (lf 1982578) (lf 188022394601494) (lf 188022394601494)) (lf 16913400045)) (node (node (lf 1892519) (lf 3178789) (lf 1892519) (lf 1892519)) (node (lf 35738222026781) (lf 3441023) (lf 35738222026781) (lf 35738222026781)) (lf 8389369941) (lf 64329148555315)) (node (node (lf 15973302438) (lf 3547567) (lf 15973302438) (lf 15973302438)) (node (lf 12953551032) (lf 105563585773596) (lf 12953551032) (lf 12953551032)) (lf 1612345848116297798) (lf 16645005554)))))
set_option maxRecDepth 65536 in
private def p2576198 : Prog := (q (q (q (q (q (q (q (q (w 0x1021afc2db04f5 0x94c13e43618062 0xd8e0c8820884fb 0x95612a82d90461) (w 0x9921b2c2db05b1 0x41c02b82830536 0xa9612782a484cb 0x2b605680630151)) (q (w 0xd9611883650595 0x1fa1b3c0af0151 0xb8c118407f80de 0x8c412982e486d3) (w 0xca212ec25d06d7 0xc721b6c33701ca 0xdb61b680eb01d2 0xa1a142c2bb0509))) (q (q (w 0x9341384287853a 0x9c616d828e849b 0xb4a13bc2d704ed 0xb7c118427184e2) (w 0xb7e1b58274851f 0xa2a139c25104e5 0x50412c828b859a 0xb2c16d828886d7)) (q (w 0xb5c16a42898282 0x946128825a85b7 0x99a12dc281020d 0x9ba125c0570496) (w 0x284066826784ee 0x9be030807c8143 0xcd21b7c2d70521 0xd221b8c23d0482)))) (q (q (q (w 0xd7c16c4373825e 0xcca16cc23101f6 0x6440c1435f825e 0xb8e14e82e286eb) (w 0xafa127c24f0571 0x6f40ea4377859a 0xb3e167824286f3 0xdee02b800104be)) (q (w 0x215ec2d70579 0xada121c2450486 0x2d417b424585b6 0x3bc07f42b78166) (w 0x94e129827881df 0xd0210fc1f1043d 0xaba13cc32b016a 0x22406642af8576))) (q (q (w 0xaae16b82aa86fb 0x67c15f82cd0559 0x94c06542ad83c2 0xdfe0d78220857f) (w 0xa8a1c0c0b70669 0x5e419742a3859a 0x19c10a42cd865a 0xabc0d140678422)) (q (w 0x416782808707 0x21c1bd4281820e 0x3940b24087810a 0x94c06640e581ce) (w 0xb3e008804082cb 0x95a1c2c08d03d9 0xdbc16e438785ae 0xe2e11881550713))))) (q (q (q (q (w 0x67a1c6c1150501 0x12c080419f835e 0x4061c382908097 0xa46098812d0501) (w 0xaec170c2e10461 0x45c01481588577 0xe3e0138040870f 0xe460c380650319)) (q (w 0xa3216fc2df0139 0x974020427384e6 0xdae1b580408727 0xb7411843958032) (w 0xe6616a82d7072f 0xb8e11882e30519 0xe76085839b8282 0xb721cfc25d06c1))) (q (q (w 0x12a16ac2d505ae 0x641cd404b81d6 0xa3614e828c85af 0xb5611882d50441) (w 0x34416ec25305c9 0x9fc13a40d18462 0x4c05b82de84eb 0xe6e05f821684ff)) (q (w 0x10215cc2bb0571 0xd9410642bb8032 0xe860c8817e86cb 0x9160e582450435) (w 0x41a1d1c1950421 0x80c0f441078506 0xa5e14e82968507 0xa7606682dd0461)))) (q (q (q (w 0x55a16ec0d901fd 0x48a1c4c2310712 0x6540e943a58216 0xd8e11e8362832b) (w 0x2124c2490001 0x97c02b4001848e 0x97e1308056848f 0x8c202bc26300ad)) (q (w 0xb44000423185ca 0x97e164825e8003 0x15a130c2b3053d 0xa6c12440578566) (w 0x41e14d81068493 0x50a131c14b028e 0xdbc145815b007e 0xe9214dc397051e))) (q (q (w 0xa161708285022e 0xc414fc11702b5 0xb2606f80f88567 0xe2a168c36f072d) (w 0x95413d42e5822e 0x73e15c81ce8717 0xaea136c24904d9 0x6f40e942b98052)) (q (w 0xe960178248837b 0x3f21d3c1090501 0x1ac13240fd8716 0xea601482ce84cb) (w 0xb721b3c08306cd 0x6bc0e742dd815e 0xeae12e82ce839f 0x5fc0aa8297054d)))))) (q (q (q (q (q (w 0x3e20bfc1170216 0x4bc1c442a78716 0xeb6084838c8717 0xb621d7c011027d) (w 0x20c06b43b181c2 0x7fc11443b3804a 0x83404a81f88453 0x46409141f98412)) (q (w 0xa840bd4119823a 0x82608a82908247 0x72a106c10b0279 0x8a0dac127036a) (w 0x9ac036400b8016 0x38407d402384be 0x35604880d480db 0x72e147837703c1))) (q (q (w 0x97e171812f0419 0x92a135c00f0081 0xb140fb42e38102 0x641b04107820e) (w 0xed6097813e858b 0x33a09ec12f0279 0x31410b43b784a6 0xb0404481648773)) (q (w 0x2e605c831882cb 0x412160c06900f5 0x23c0f643bb8186 0xef604481e4811f) (w 0x26a0f2c2bd03c9 0x89c100409b8112 0x21407180ca8403 0xefe0fe81e881c7)))) (q (q (q (w 0x8c21e0c019027d 0x1ea15fc0e1057e 0x42c19643c3838e 0xf1e031807c878b) (w 0xf0a1e4c06300ed 0x71c03f43c380de 0xf2e062810480ff 0x3fa115c1bb0455)) (q (w 0x5621e6c0c501ce 0x6640c443cf822e 0xc9c0a782ea87a3 0xc640a782e887a7) (w 0xbbc0a7834087ab 0x2ee05d810487af 0x29a1a9c11706a5 0x71c11a40938126))) (q (q (w 0xf6e032807c87b3 0x652135c04504d5 0x14c1dd41958386 0x1b611d806c80a7) (w 0xdfa0e1c237043d 0x1141d4421f8472 0x91611c824486ff 0xec20dac2390369)) (q (w 0x8ec15f43a98476 0xec60e28234857f 0x60a1eec05d00f9 0x42c1a643df8216) (w 0xd140c8835087c3 0xf9608b81a487c7 0x1ea0b7c16f03b5 0x53c1da41db838a))))) (q (q (q (q (w 0x8ae0ff822a87cf 0x70a1f4c12f02fd 0x2720e1c2370732 0x174055409d8112) (w 0x5e41f443eb817a 0x85c112816e87d3 0x3fc0cd83cb0426 0xa417e40c5818a)) (q (w 0x84e00882ea82df 0xfb600c801105d1 0xb821f7c08906b5 0x6404f43f18472) (w 0x2cc02480f887e7 0xfde0cc83b887eb 0xd5a1dec12f0779 0x3f21fcc241047e))) (q (q (w 0xb8c16343fb816a 0x6221fec09503ee 0x54410a418987b6 0x17e02f83d087ff) (w 0x8721dbc3b70461 0x8fc1fd43998732 0x4d609a81fa87a3 0xa7200ac0150485)) (q (w 0x7141e341fb8112 0x614087819287f7 0xb4121410f8302 0x78c09a81e6805b) (w 0x6e40e081d6826b 0x5e40f341818256 0x24e02e8092830b 0x69208dc11b036d)))) (q (q (q (w 0x5e40c9c3970556 0x6de05a82fa834b 0x1f2045c26d0115 0x1c04541d780b2) (w 0x22e0588246800f 0x2e615b80b905d1 0x9b615b838105d9 0xa0215bc0830539)) (q (w 0xc41864381805e 0x41e08981068803 0xc2a0d5c2330355 0xdb417f41b7836e) (w 0x86e138821a86db 0xca204dc0590135 0x6441b242718062 0xd9611983dc8653))) (q (q (w 0x1f2137c1c904dd 0x8e40e744038466 0x10160bc8338839f 0xe3a203c011071d) (w 0x114184438f808a 0xa7c197440985ea 0x61609781848817 0xed40a0810b0691)) (q (w 0x71402e80788693 0x10360bc83e480f3 0x99e04e826706f9 0xd62207c26d061d) (w 0xd5a208c23d046e 0x55a11bc2370472 0xd8408083578062 0xbfc02282ec8827))))))) (q (q (q (q (q (q (w 0x105602482e685ff 0xf3a20bc0490655 0xd7210dc1af0436 0x11c20a44118822) (w 0x67e08b819e882b 0xdc61b883f90661 0xbfa067c2c1019d 0x8dc20842c1882a)) (q (w 0xc64014826a846f 0x17a135c2f70616 0x66c1dc405f8392 0xd0c11d832a85ff) (w 0x6f40b682348773 0x7a410783bf038a 0x7640b683b0837b 0x7a410781bd0382))) (q (q (w 0xefc1dc41bd85fe 0x50a0dec33f037a 0xd840b741c18216 0x1a41db416f8082) (w 0xbfe11981a6841f 0x8cc0ecc19b03b1 0xc4014836c86c3 0xfe6097815a86db)) (q (w 0x45c15681870809 0x66c0de833b025e 0x8fc0dc83410466 0x8b40f7822f035a) (w 0x10460318402855b 0xab419e4415842e 0x10660b1832b0482 0x24a0b2c1650779)))) (q (q (q (w 0xd540b28315017e 0xc8c01881ef03fa 0x42c02f834682cb 0xbcc024801106d6) (w 0x594033814502a2 0x9041b883230062 0x5b403341658656 0xfbc05041fd86c2)) (q (w 0x17418c81e90032 0xc40fe807d00b2 0x8fc0b2831f0466 0x66c0ea40a18656) (w 0xd04112819b8466 0x36407481650142 0x286195823f0832 0x76a0b2c23f0681))) (q (q (w 0xa5415781a300d2 0x75608b812f02b6 0x7f2080c10102b5 0x7f61958165044a) (w 0x7f4195819b02c9 0x5fe0bc817e8337 0xbfc19c83e90675 0x5a40ca81d3031e)) (q (w 0x5a6119822f02ba 0x8440c7817f0675 0x6e40ae81670446 0xa40ea417f825e) (w 0x5fc1d183450606 0x6b415681670446 0x5940de81690372 0xcf4050832b0336))))) (q (q (q (q (w 0x2861dc832b0482 0xae20b2c0890645 0xcaa080c0290202 0x103a0b4c33d0482) (w 0x2841d840b98172 0x75c04f40a182d2 0x5fe097814282d3 0xa3a0cac25d02dd)) (q (w 0x4120cdc1e306ee 0x15408241b9878e 0x74e0a783ae837b 0x6220eac08305bd) (w 0x12416741898466 0x7f6146814283c7 0xe5a03dc23300f5 0xe040ad41e583ca))) (q (q (w 0x4241b7816102be 0x45c14d839705ca 0x4840a14211825e 0xe0c170422382b6) (w 0x6bc11c8398844b 0x8fe20880fe845f 0x89204cc099021d 0x7141ed410f822e)) (q (w 0x9061af840a844b 0xc5c189812f053d 0x27410383bc852b 0xa6413a80190782) (w 0x4bc14983770516 0xa661d0832c840f 0xe5a14dc0e105a9 0x224068429f8142)))) (q (q (q (w 0x504139809c855b 0x7da0a0c14f0026 0x38414d821d0272 0x91a0fbc25505a6) (w 0xfc00a80cd01b6 0xb7c016808a802b 0x94c04380150726 0x5607880a10462)) (q (w 0x95413d80fb01ba 0xe7a016c0f10142 0x5e40cd4087801e 0x33605284028117) (w 0xf640e484050675 0x28408b819281e3 0x1dc03480d301fe 0x1fc19d823501e2))) (q (q (w 0x23419f80a50146 0x6fc0d34077819a 0x5fa046c23300ff 0xed419940a38216) (w 0xe741b9813e814b 0x3c60508392819b 0x2a600682b70151 0x3ee0608151042d)) (q (w 0x2aa054c0a90725 0x614199407780ee 0xcca055c32f065a 0x284197832d0116) (w 0x31c1ed82168117 0x1de03b80a6818f 0x502053c045080d 0x8f4194413f816e)))))) (q (q (q (q (q (w 0x66e11d829a8283 0x7020dfc2390435 0x15405d41c18032 0xc2c11e83068177) (w 0xc8c11e8326842f 0x87611983908437 0xde02180370581 0xda05ac0b505bd)) (q (w 0x1c16f40338066 0x1e00780870726 0x3e06580730045 0xbba011c0c107fd) (w 0x5e41d040378776 0xf1c00540738216 0x58c0b3816b0466 0xa401882fc8017))) (q (q (w 0x2e001800a810f 0xa4c14581d3006d 0xde0b5815d02ae 0xdbc0ac81090411) (w 0xaec0a78257072a 0x4bc204831705ea 0x2c05d815d006e 0x114209403782c6)) (q (w 0x30618582f7064e 0x5ac081822703d1 0xd6c09780c08197 0x40c0728087006e) (w 0x2ec1f6815d0796 0x32c0b1816b0016 0xb040508194806f 0x58c00580370183)))) (q (q (q (w 0xb941e183048197 0xe4c0148309025e 0x2c160815d0196 0x32e01b80a102c6) (w 0x2c065836507d9 0x4405c81d48197 0xe140f683bf0622 0xb9a05cc0a105de)) (q (w 0x84c13e82ed0592 0x2841c982310022 0xe1c17840e58582 0xda4008829705ce) (w 0x2840ae80870726 0x58c00580370582 0x32c01b800b0172 0xfb40b180c08173))) (q (q (w 0xf0c1b280370016 0x1c17a400b8172 0x440784007862e 0xfb201bc2c1010e) (w 0x39414e800d06ce 0x37c16080a10726 0xdc17682e705d6 0xd941864037810e)) (q (w 0xbf402382b90173 0x2841b48251063a 0x94c06f80ce8183 0x2f404940cb8462) (w 0xc241de82fb019f 0xef4067830e81bf 0xddc06f80cb0666 0x21c11980a1051e))))) (q (q (q (q (w 0xdc11681ef0182 0x90201bc0ed0016 0xcaa060c0a105a2 0x23a065c301008e) (w 0xdc11980cf87ba 0x37e1e380fe806f 0xdc072c0bb011d 0x27416e837c81db)) (q (w 0x964126825704ee 0x3c41f3831881e3 0x55e12c828b0176 0xfcc0cb80590315) (w 0xd6c0a780b70692 0x9341458157062e 0x2de05d838f04b2 0x81c09f812102b5))) (q (q (w 0xc2418582fb025e 0xbc205bc0bb016e 0x4bc10382b30302 0x2dc17482f705ea) (w 0x2ec1f680ed010e 0x2de01b80c500a6 0x1141ca81210201 0xbf41e9830d025e)) (q (w 0x31405b82eb064a 0x14c07680870176 0xfdc19040b7806e 0xed40a181450216) (w 0x9641d5828b0436 0xbf41bf812f008a 0x3b404382eb064a 0xdc02980bb07da)))) (q (q (q (w 0x1541e54045816e 0xbec044827e818b 0x55c05382170616 0x14c1f68087018a) (w 0x3141ad40a78176 0x10241aa8393047a 0x40605d805307da 0xd5c0b7803503f5)) (q (w 0x4bc0788207047a 0xb9c17982e905ee 0x11408080c5014e 0x2ec02983ed016e) (w 0xd60768087006e 0xde07580510205 0x40a022c3dd061d 0x116021804501d6))) (q (q (w 0xb3a043c17b0395 0x8cc01881e3008a 0xf741744045806a 0x8cc1b48251008a) (w 0x11601a80370142 0x29e0228097011d 0xbd41998049000d 0x25c16f8089010a)) (q (w 0x6413680078142 0xd401b80a7008a 0x640578006816f 0xe7c004803281db) (w 0xdc05080450032 0xbd2004c00b006a 0xfd419940338166 0xaf413e83bd05ea)))))))) (q (q (q (q (q (q (q (w 0x364050829f0462 0x29c02281ef0012 0xca004c035006e 0x1c14680a5076a) (w 0x3b410a814506d2 0x2dc01b80a10012 0xd40228019014e 0x8c413a8168800f)) (q (w 0xc7405c82330166 0x1c17582130142 0x12a003c035006e 0x2601a80070186) (w 0x8cc11680cf03fd 0xc415b40338016 0x28406c831f03da 0x1201bc0330012))) (q (q (w 0x1c02680030256 0xc41074005806a 0x24050831f0356 0x8a2004c03301b2) (w 0x2b414a40338376 0xca01ac00d0032 0x2400280338016 0x5440634005806e)) (q (w 0x1c00280098466 0x1e09781c0800b 0xde20a823307b5 0xda41f6828d0199) (w 0x1160cc806500ee 0x3341f6805d00ed 0x61a025c369051a 0x12c0a28151008a)))) (q (q (q (w 0x141e680a10466 0x10441df8151028a 0xf0c0024045806e 0xd601a83928097) (w 0xce022804b0065 0x11400581ff0459 0x34c03c80908017 0x1361b680c08097)) (q (w 0x6da023c0470601 0xd407c802906ca 0x364026804b008e 0xdbc050825504f6) (w 0x2c07380e9053e 0x11401980050432 0x2d2005c0330302 0x7b418880830032))) (q (q (w 0x2841958341070a 0x39c00580450053 0x2c014823f000a 0xd1a002c005008a) (w 0x792005c34f030a 0xa6097838b0766 0x68c0d281af0699 0xd602482f68067)) (q (w 0x11617c8271059d 0xe3415081f3010d 0x7da023c1170492 0xb8c0ef804b858e) (w 0x6bc07181a1057e 0x8c412983f1055e 0x12a026c0e1045e 0x41c0e6404b85c6))))) (q (q (q (q (w 0x68415f804d03be 0xfc4157824f01c6 0x8bc09c823104a6 0x6bc0cd811d01c2) (w 0x1340898264809b 0x93c0e781cd023a 0x384117813907e2 0x6f2026c1af0336)) (q (w 0x5c1114079878e 0x75c0c140878262 0x2960e283788123 0x67a053c16302e1) (w 0x1411a40ad82f2 0x2d607380de8167 0x7bc085828906c5 0x4c0f48339067a))) (q (q (w 0xbbc1eb81c9038a 0xefc1a080c3016a 0x39c05d80ff0622 0x2d600283b08027) (w 0xf3406a806f0456 0x4e00980e70176 0x2ec18a823d0631 0x7b419f40b78142)) (q (w 0x10607880408173 0x41401580af04cd 0x40a015c0b70142 0x28202ac0a100aa) (w 0xcfc01880430082 0x14c05d83cb07da 0x39205bc3bf0142 0x306050805501ce)))) (q (q (q (w 0x85c00c80270081 0x1540758043016a 0x30419f80a1016e 0x85c00c802a804f) (w 0x364013810507f6 0x28405b805501d6 0x2ec18880c1067e 0x31405040278142)) (q (w 0x86c1fd81bc8057 0x15407380270056 0xf1c07740278142 0x28411b81c500a2) (w 0x7140dc4041804e 0x10401380a1046e 0x8dc1e180a48083 0x8da020c0270082))) (q (q (w 0xac0138041044a 0xae15d825d004f 0xa42020c0270461 0x1da028c129024e) (w 0x1a403d405580ca 0x9c0d7810f0143 0xd3c1088358814b 0x5b401b40b5804e)) (q (w 0x9241d28086806f 0x1a4087817d0542 0xa3c145802700f6 0x2de0138369052e) (w 0xa141a680a5068d 0x9c0958125000a 0x30e1f1834e8183 0x2de0d381ad016d)))))) (q (q (q (q (q (w 0x63c0c380c10186 0x77409580370466 0x77411980b6818b 0x42c1518090816f) (w 0x30405b8345051e 0x24601380c50466 0x1960c380650311 0x232048c2330122)) (q (w 0xd12046c12b000a 0xca05bc0c307be 0x2da019c027022e 0xdc119803303ae) (w 0xb84157828f0546 0x4ac19f808d016a 0x1a40328027000a 0xce048807b0466))) (q (q (w 0x9c09781f10395 0xcc05083e4806f 0x23419d82e1055e 0xbc0434033804e) (w 0x21e14c833080cb 0x3a046c14b0719 0xcfa007c0890162 0x7ac19f409183d2)) (q (w 0x2d6013820a8143 0x74205bc0270441 0xe1419f40c1804e 0x31601382de8187) (w 0x952063c02705ad 0x9c14740cd804e 0x34e0138396819f 0xb8206ac02706d1)))) (q (q (q (w 0x9c0fc40df804e 0x34601380d081c7 0x97a072c0270725 0x77410040e7804e) (w 0x3ae141833e81d3 0xeda076c02705b1 0x9c0fd40ef804e 0x24e0ee809281e3)) (q (w 0xe2207cc027073d 0x23c19f40ff804e 0x406013838a811f 0xcfa07ec02701f9) (w 0x9c1564103877e 0x41e013839c820b 0x64a089c0270421 0x9c087411d804e))) (q (q (w 0x49e0138284821f 0x2a2055c1dd0155 0x77404540a9804e 0x4a601382a68117) (w 0x132014c0270051 0x9c023404d804e 0x9e013804a808f 0x312025c0cd05a5)) (q (w 0x22404541318112 0x5441f6408b861e 0x50e14580ce827f 0x20c0504157876a) (w 0xaa404c81348143 0x2c402b824b0586 0x2660ae810080af 0x100a058c3ad02a9))))) (q (q (q (q (w 0x5140ab406180c2 0x5a60fe80d482cf 0x2a2025c04b043d 0x4e41fe40a9815e) (w 0x8bc025812901da 0x2be20b82ee8097 0xd0c03f80a50675 0x1401981d9067a)) (q (w 0x20c05c407f8466 0x55408c8280814b 0x4bc0a58147071a 0x2a605481288173) (w 0xd1400281130699 0x2fc02a839a8273 0x51e0a9820c80ab 0x5dc1d38145018d))) (q (q (w 0x31e0ae815f02c2 0x552054c0e10151 0x15a0b5c3a702c2 0x5e406e82a506ee) (w 0x3b406f80cf01fa 0x3b61a783d10752 0x63207ec1af021d 0x7241c8416d8392)) (q (w 0xcec07e833c82df 0x9e207ec3c3038a 0x64416580b50026 0x7bc1d8833d019a) (w 0x40c1a082330122 0x30c18880fd0686 0x4e034816f0672 0xcec0bc81170239)))) (q (q (q (w 0xce403480130786 0x71c038401382de 0x2cc1a140138026 0xc4405d832b01c2) (w 0xc7c018810501de 0xabc206833b00de 0xce4009806901be 0xa440b4406f82de)) (q (w 0x42c083811f0222 0xf0c19d810f024e 0x1a401f8031063e 0x34201fc16f0672) (w 0xc44061831f014a 0x1a401f80e50032 0x6c010403f80de 0xc031827902a2))) (q (q (w 0xe03e8059013e 0x10c1888079015e 0x4c1ee80cf049a 0xc52009c03f007a) (w 0xc418e401b82ca 0xfe1e481bc8043 0x16607880f50261 0x39201ac0350669)) (q (w 0x4407c4063805e 0x2ec05482ec80df 0x1bc07c803107da 0x94400283d3008a) (w 0x31c0aa406f81aa 0x9ac0328121009e 0xa5c146825106ba 0x44c091404f81aa))))))) (q (q (q (q (q (q (w 0xbe41d280370146 0x5fc09d804f029e 0xd941ea83ed01ca 0x1401980d5051a) (w 0x5a41c6816a806f 0xa5c146812f00ca 0xfb4002804501aa 0x5240a680d504a2)) (q (w 0x17c1f0404586ca 0x17c1a2404f800a 0xa3405181130786 0x4bc0b4804f01aa) (w 0xd941f68037008a 0xbac1e182f0806f 0xbe417482c50226 0xd9406a8251006e))) (q (q (w 0x1940584037800a 0x52400e817f025e 0x36401483d2808b 0x70c097835703e2) (w 0x1402282f705f2 0xcc021817702ba 0x35414b828d028a 0x840804029806e)) (q (w 0x1160ae80430796 0x13e014814500a9 0x15606b80e900cd 0x20c02a80250201) (w 0x1140278311018a 0x10c0bb815d0092 0x7401481450066 0x961778037003e)))) (q (q (q (w 0x1a412d81b1021d 0xf0c03d824306a2 0xd74008806f00c6 0x140a7814d0292) (w 0x282014c2ef00fe 0x2ec1ea80c50406 0x740128005006a 0x1fc014814f003e)) (q (w 0x3ac008815705de 0x4603f82ef000a 0x1b404e80f3001d 0x3e13e827504a6) (w 0x7600880bd0125 0x34c15e801b0015 0x6e1e1801c8017 0x44051800d07d5))) (q (q (w 0x354146801b0272 0x3c18f400d80c2 0x394200802104e2 0x3e0068041000a) (w 0x3400780190621 0x760898312801f 0x3a003c0070635 0x72007c19d0786)) (q (w 0x4e405180070032 0x3541468005001e 0x5da006c21d001a 0x5a40a280390132) (w 0x3541468043027a 0x59c0bb400f825e 0x5541fc815d0072 0xa5c0218353025e))))) (q (q (q (q (w 0xec1fc401d81aa 0x1940858109008e 0x4bc06a8297051a 0x3c002801b003a) (w 0xeb200dc033001a 0x5ec0aa81e1026e 0x9240bb82a102ba 0x3c0ab8065028a)) (q (w 0xa340218007025e 0x34c15e80d5052e 0x11a003c3110032 0x43406a828d0146) (w 0x554017812f02ae 0x5140bb815d0202 0x10c097800f02ae 0x64007c0d5052e))) (q (q (w 0x6c0ce80070622 0x1e0198005001a 0xcc002800f0039 0x6c1888019000e) (w 0x14c0084007801a 0x3840254007800e 0x3e013804c801b 0x24003800501d5)) (q (w 0x1e1ec80058022 0x5b2004c0050761 0x9d418882790136 0x46137831f0082) (w 0x23a00dc01900b1 0x52008c26f0022 0x68200ac02d0102 0x47200ec06b0366)))) (q (q (q (w 0x4d406481a10236 0x37412582b1058e 0x7e067837701b6 0x9603580750341) (w 0x7e0bc801f0251 0xdd2013c031063d 0xcf419c810b00b6 0x25c008800104d2)) (q (w 0x39400b80cf0546 0x601383410012 0x35412882bb0621 0x2e2000c0270002) (w 0xa1c073810b00ca 0x5e06a8297051a 0xa341a5803d0145 0x4419c402781aa))) (q (q (w 0x401380170053 0xec00040278022 0x41c0a58290805b 0xce0ad802f807a) (w 0xcc0a9808d0419 0xa34032816102be 0x38a01ac0d5052e 0x564096811504c6)) (q (w 0xa5c06682cb01fe 0x98416182a101aa 0xcc1318146806f 0xa1c15080370232) (w 0x42c06a8297051a 0x45c08c8032806f 0x41a019c10b079e 0x4ac0ba8145007a)))))) (q (q (q (q (q (w 0x30201cc0050086 0x514092814101ee 0x10c0b180a702e6 0x5f201dc0050322) (w 0xa5c1438033006e 0xf841d0803381aa 0x32c19e81910076 0x33c15180cd056a)) (q (w 0xa401c833c806f 0x6d4017403b8002 0x3fc0c880cd056a 0xb401c8037005f) (w 0x401380290682 0xdc01a803b0022 0xd04013802d0072 0x9e00880010052))) (q (q (w 0x6440198035005d 0xe41518331010e 0xcd40108017019e 0x401383c5065a) (w 0x2fc04940018022 0x7c01280568023 0xc8200bc0ed02f2 0xaa00fc1430146)) (q (w 0xfa010c31f0062 0x140ba40258026 0xa60028170804f 0x10c0658005014d) (w 0xae0128000800b 0x2ba00fc019003d 0x6a002c00502a2 0x4c0d4401b84e2)))) (q (q (q (w 0xa8c00b8346805b 0x33c1bb80d30556 0xddc04480aa802f 0x541a7402f819e) (w 0x81400a80168067 0xbc10c80330056 0x5e0128007003e 0xcdc19880ad065d)) (q (w 0x34c1558015065a 0x7c0038017004a 0x2e00380970016 0x2c01280050055) (w 0x7d4099837a802b 0xb34045801d03ce 0xaac04b8337065e 0x33c1bb808901a6))) (q (q (w 0x6c089833a802f 0xc7c00a8025002e 0x2e0b780070016 0xcaa00ac02b0206) (w 0x4fc0624017804a 0x57404a80850052 0x6bc05b822f001e 0xcac1a1833b01c2)) (q (w 0xb6c0158205067a 0x2c04b8025053e 0x540108043063e 0x64001400b800e) (w 0x9d404b8025015e 0x71401080430082 0x4418880038016 0x3419d400b8056))))) (q (q (q (w 0x5c102831f0686 0x2c01580070206 0x6b4016400b867a 0x5740df82450676) (w 0x7bc0c78343024a 0x3ec00280270052 0x401881510046 0xc440218025015e)) (q (w 0xcf418f80030016 0xe06180018012 0x2fc02e80770001 0x49c02881688003) (w 0x1c19d80190216 0x40398340800b 0xa8c00283110006 0xcf4003833b019e))) (w 0x4c0ed816f0672 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576198 : (runProg 5 (evenMask 217) (s2576198,get4 s2576198 0) p2576198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h39 h55 h59 h61 h79 h84 h95 h97 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R u97 (R Z3905 u8 8) 97)
  have u17 := (R u97 Z3990 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u43 := (R (R u97 Z4082 97) u107 107)
  have u45 := (R (R u97 Z4084 97) u109 109)
  have u50 := (R u97 Z4089 97)
  have u88 := (R u87 (R u84 (R u72 Z1214 72) 84) 87)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2576198 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z1197,Z3632,Z1197,Z1197⟩,⟨(R (R Z1655 u95 95) u128 128),(R u97 Z3948 97),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z616,(R Z3201 u61 61),Z616,Z616⟩,⟨(R (R Z1367 u31 31) u59 59),Z3773,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u39 (R u7 Z1971 7) 39),Z4059,(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u63 Z3273 63),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1430,Z3841,Z1430,Z1430⟩,⟨(R (R (R u43 Z2195 43) u47 47) u59 59),(R u97 Z4100 97),(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R (R u43 Z2195 43) u47 47) u59 59)⟩,(R u127 Z2834 127)⟩,⟨⟨(R u87 Z961 87),Z3491,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1504,Z3884,Z1504,Z1504⟩,(R u45 Z2337 45),(R (R Z2933 u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R (R (R Z509 u66 66) u73 73) u90 90) u106 106),(R Z3092 u59 59),(R (R (R (R Z509 u66 66) u73 73) u90 90) u106 106),(R (R (R (R Z509 u66 66) u73 73) u90 90) u106 106)⟩,⟨Z1248,Z3716,Z1248,Z1248⟩,⟨(R u43 (R u39 Z1751 39) 43),Z3958,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),(R (R Z3224 u125 125) u128 128),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3800,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u39 Z2017 39),Z4064,(R u39 Z2017 39),(R u39 Z2017 39)⟩,(R (R (R Z2751 u101 101) u113 113) u125 125)⟩,⟨⟨(R u15 Z783 15),Z3325,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1452,Z3854,Z1452,Z1452⟩,⟨(R u43 Z2227 43),Z4155,(R u43 Z2227 43),(R u43 Z2227 43)⟩,(R u127 (R u87 Z2850 87) 127)⟩,⟨⟨Z1023,Z3500,Z1023,Z1023⟩,⟨Z1536,Z3923,Z1536,Z1536⟩,(R u112 Z2463 112),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z3118 u123 123) u128 128),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),Z3735,(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,⟨(R u34 Z1810 34),(R u97 Z4037 97),(R u34 Z1810 34),(R u34 Z1810 34)⟩,Z2652⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1395,Z3817,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2077 43) 45),Z4075,(R u45 (R u43 Z2077 43) 45),(R u45 (R u43 Z2077 43) 45)⟩,Z2761⟩,⟨⟨(R u112 Z819 112),Z3337,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3868,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u112 Z2268 112),Z4160,(R u112 Z2268 112),(R u112 Z2268 112)⟩,(R Z2884 u55 55)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z3575,(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨Z1606,Z3935,Z1606,Z1606⟩,(R (R u112 Z2484 112) u128 128),Z2966⟩⟩,⟨⟨⟨(R u43 (R u15 Z531 15) 43),Z3177,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1343,Z3741,Z1343,Z1343⟩,⟨(R u34 Z1910 34),Z4048,(R u34 Z1910 34),(R u34 Z1910 34)⟩,(R u84 Z2682 84)⟩,⟨⟨(R u15 Z725 15),(R u63 Z3266 63),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1413,Z3829,Z1413,Z1413⟩,⟨(R u34 Z2134 34),(R u97 Z4092 97),(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z2781⟩,⟨⟨Z917,Z3463,Z917,Z917⟩,⟨Z1500,Z3880,Z1500,Z1500⟩,⟨(R (R (R u45 Z2300 45) u47 47) u61 61),Z4164,(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R (R u45 Z2300 45) u47 47) u61 61)⟩,(R (R Z2910 u88 88) u128 128)⟩,⟨⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z3596,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R Z1629 u31 31),Z3939,(R Z1629 u31 31),(R Z1629 u31 31)⟩,Z2499,(R Z2990 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u84 (R u72 Z184 72) 84),(R (R (R Z3017 u90 90) u106 106) u114 114),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1235,Z3639,Z1235,Z1235⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),Z3955,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z617,Z3220,Z617,Z617⟩,⟨Z1370,Z3787,Z1370,Z1370⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z4061,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z777,Z3317,Z777,Z777⟩,⟨(R u84 Z1437 84),Z3847,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R u43 Z2196 43) u47 47) u59 59),(R u97 Z4102 97),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R (R u43 Z2196 43) u47 47) u59 59)⟩,(R u127 Z2837 127)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z3493,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1507,Z3885,Z1507,Z1507⟩,(R u112 Z2371 112),(R (R Z2934 u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106),(R Z3093 u59 59),(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106),(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106)⟩,⟨(R Z1260 u17 17),Z3719,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3959,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩,(R (R (R Z2644 u99 99) u113 113) u123 123)⟩,⟨⟨(R u45 Z628 45),(R (R Z3225 u125 125) u128 128),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3803,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u112 (R u72 Z2057 72) 112),(R u97 Z4066 97),(R u112 (R u72 Z2057 72) 112),(R u112 (R u72 Z2057 72) 112)⟩,(R (R (R Z2752 u101 101) u113 113) u125 125)⟩,⟨⟨Z815,Z3328,Z815,Z815⟩,⟨(R (R Z1469 u31 31) u61 61),Z3858,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u43 Z2231 43),Z4156,(R u43 Z2231 43),(R u43 Z2231 43)⟩,(R Z2880 u55 55)⟩,⟨⟨Z1032,Z3521,Z1032,Z1032⟩,⟨Z1542,Z3924,Z1542,Z1542⟩,(R u112 Z2465 112),(R (R (R Z2961 u105 105) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R (R Z3119 u123 123) u128 128),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),Z3737,(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,⟨(R u34 Z1811 34),Z4045,(R u34 Z1811 34),(R u34 Z1811 34)⟩,(R (R Z2673 u20 20) u50 50)⟩,⟨⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u109 109),(R u127 Z3260 127),(R (R (R (R Z670 u69 69) u73 73) u79 79) u109 109),(R (R (R (R Z670 u69 69) u73 73) u79 79) u109 109)⟩,⟨Z1400,Z3823,Z1400,Z1400⟩,⟨(R u43 Z2080 43),Z4076,(R u43 Z2080 43),(R u43 Z2080 43)⟩,Z2762⟩,⟨⟨(R u72 Z820 72),Z3339,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1478,Z3873,Z1478,Z1478⟩,⟨(R u45 Z2281 45),Z4161,(R u45 Z2281 45),(R u45 Z2281 45)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u18 Z1077 18),Z3578,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1617,Z3936,Z1617,Z1617⟩,(R (R u112 Z2485 112) u128 128),Z2971⟩⟩,⟨⟨⟨(R (R (R (R Z564 u67 67) u73 73) u79 79) u107 107),(R Z3198 u61 61),(R (R (R (R Z564 u67 67) u73 73) u79 79) u107 107),(R (R (R (R Z564 u67 67) u73 73) u79 79) u107 107)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3756,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1911 34),Z4049,(R u34 Z1911 34),(R u34 Z1911 34)⟩,(R u84 Z2691 84)⟩,⟨⟨(R u15 (R u7 Z726 7) 15),(R u63 Z3268 63),(R u15 (R u7 Z726 7) 15),(R u15 (R u7 Z726 7) 15)⟩,⟨(R u84 Z1425 84),Z3830,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u43 Z2172 43),(R u97 Z4094 97),(R u43 Z2172 43),(R u43 Z2172 43)⟩,(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),Z3465,(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨Z1501,Z3881,Z1501,Z1501⟩,⟨(R (R (R u45 Z2302 45) u47 47) u61 61),Z4165,(R (R (R u45 Z2302 45) u47 47) u61 61),(R (R (R u45 Z2302 45) u47 47) u61 61)⟩,(R (R Z2911 u88 88) u128 128)⟩,⟨⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),Z3614,(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨(R Z1630 u31 31),Z3944,(R Z1630 u31 31),(R Z1630 u31 31)⟩,(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z2991 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u72 (R Z404 u71 71) 72) u88 88),Z3071,(R (R u72 (R Z404 u71 71) 72) u88 88),(R (R u72 (R Z404 u71 71) 72) u88 88)⟩,⟨Z1236,Z3684,Z1236,Z1236⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),Z3956,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z618,Z3221,Z618,Z618⟩,⟨Z1381,Z3789,Z1381,Z1381⟩,⟨Z2011,Z4062,Z2011,Z2011⟩,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u15 Z778 15),Z3318,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u84 Z1438 84),Z3848,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2223,Z4153,Z2223,Z2223⟩,(R u127 (R u87 Z2841 87) 127)⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z3495,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1529,Z3886,Z1529,Z1529⟩,(R (R (R Z2380 u102 102) u106 106) u109 109),(R (R Z2935 u59 59) u61 61)⟩⟩,⟨⟨⟨Z512,(R Z3096 u59 59),Z512,Z512⟩,⟨Z1274,Z3722,Z1274,Z1274⟩,⟨(R u34 Z1801 34),Z4034,(R u34 Z1801 34),(R u34 Z1801 34)⟩,(R (R (R Z2646 u99 99) u113 113) u123 123)⟩,⟨⟨(R u15 Z630 15),(R (R Z3226 u125 125) u128 128),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3805,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u45 (R u43 Z2065 43) 45),Z4073,(R u45 (R u43 Z2065 43) 45),(R u45 (R u43 Z2065 43) 45)⟩,Z2753⟩,⟨⟨(R u112 Z816 112),Z3333,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3861,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u43 Z2232 43),Z4157,(R u43 Z2232 43),(R u43 Z2232 43)⟩,(R Z2881 u55 55)⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z3560,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3925,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u112 Z2466 112),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u15 Z524 15),(R (R Z3120 u123 123) u128 128),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u18 Z1303 18),Z3738,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u45 (R u39 Z1854 39) 45),Z4046,(R u45 (R u39 Z1854 39) 45),(R u45 (R u39 Z1854 39) 45)⟩,Z2678⟩,⟨⟨Z687,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z687,Z687⟩,⟨Z1401,Z3826,Z1401,Z1401⟩,⟨(R u34 Z2125 34),Z4077,(R u34 Z2125 34),(R u34 Z2125 34)⟩,Z2767⟩,⟨⟨(R u112 (R u72 Z823 72) 112),Z3341,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3874,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R (R u45 Z2297 45) u47 47) u61 61),Z4162,(R (R (R u45 Z2297 45) u47 47) u61 61),(R (R (R u45 Z2297 45) u47 47) u61 61)⟩,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨(R u18 Z1089 18),Z3579,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1618,Z3937,Z1618,Z1618⟩,(R (R u112 Z2486 112) u128 128),Z2972⟩⟩,⟨⟨⟨Z572,(R Z3199 u61 61),Z572,Z572⟩,⟨(R (R Z1364 u31 31) u59 59),Z3763,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 Z1916 34),Z4050,(R u34 Z1916 34),(R u34 Z1916 34)⟩,Z2700⟩,⟨⟨(R u15 (R u7 Z729 7) 15),(R u63 Z3269 63),(R u15 (R u7 Z729 7) 15),(R u15 (R u7 Z729 7) 15)⟩,⟨(R u84 Z1428 84),Z3835,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R u43 Z2191 43) u47 47) u59 59),(R u97 Z4096 97),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R (R u43 Z2191 43) u47 47) u59 59)⟩,(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,⟨⟨(R u87 (R u84 Z948 84) 87),Z3467,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z1502,Z3882,Z1502,Z1502⟩,⟨Z2329,Z4167,Z2329,Z2329⟩,Z2912⟩,⟨⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),Z3619,(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨(R Z1631 u31 31),Z3945,(R Z1631 u31 31),(R Z1631 u31 31)⟩,(R (R (R Z2513 u17 17) u33 33) u50 50),Z2992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z423 1),Z3087,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1247,Z3686,Z1247,Z1247⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3957,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R (R Z2641 u99 99) u113 113) u123 123)⟩,⟨⟨(R u15 Z621 15),Z3222,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3791,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 Z2014 39),Z4063,(R u39 Z2014 39),(R u39 Z2014 39)⟩,(R (R (R Z2747 u101 101) u113 113) u125 125)⟩,⟨⟨(R u15 Z780 15),Z3319,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u84 Z1440 84),Z3849,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u43 Z2226 43),Z4154,(R u43 Z2226 43),(R u43 Z2226 43)⟩,(R u127 (R u87 Z2847 87) 127)⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),Z3496,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1530,Z3918,Z1530,Z1530⟩,(R u112 Z2462 112),(R (R Z2938 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u15 Z518 15),Z3111,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z3733,(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨(R u34 Z1802 34),Z4035,(R u34 Z1802 34),(R u34 Z1802 34)⟩,Z2647⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R Z3227 u125 125) u128 128),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1394,Z3806,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2076 43) 45),Z4074,(R u45 (R u43 Z2076 43) 45),(R u45 (R u43 Z2076 43) 45)⟩,Z2755⟩,⟨⟨(R u112 (R u72 Z818 72) 112),Z3335,(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3866,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u43 Z2233 43),Z4158,(R u43 Z2233 43),(R u43 Z2233 43)⟩,(R Z2883 u55 55)⟩,⟨⟨(R u87 Z1064 87),Z3574,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R Z1551 u86 86) u90 90),(R u97 Z3927 97),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u112 Z2479 112),Z2965⟩⟩,⟨⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z3122 u123 123) u128 128),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1341,Z3739,Z1341,Z1341⟩,⟨(R u45 (R u39 Z1866 39) 45),Z4047,(R u45 (R u39 Z1866 39) 45),(R u45 (R u39 Z1866 39) 45)⟩,(R u84 Z2680 84)⟩,⟨⟨Z720,(R u63 Z3265 63),Z720,Z720⟩,⟨Z1404,Z3827,Z1404,Z1404⟩,⟨(R u34 Z2131 34),Z4078,(R u34 Z2131 34),(R u34 Z2131 34)⟩,(R Z2779 u50 50)⟩,⟨⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z3462,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3875,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R (R u45 Z2299 45) u47 47) u61 61),Z4163,(R (R (R u45 Z2299 45) u47 47) u61 61),(R (R (R u45 Z2299 45) u47 47) u61 61)⟩,(R (R Z2909 u88 88) u128 128)⟩,⟨⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),Z3591,(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨Z1623,Z3938,Z1623,Z1623⟩,(R (R u112 Z2487 112) u128 128),(R Z2989 u50 50)⟩⟩,⟨⟨⟨Z584,(R Z3200 u61 61),Z584,Z584⟩,⟨(R (R Z1366 u31 31) u59 59),Z3771,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 Z1917 34),(R u97 Z4052 97),(R u34 Z1917 34),(R u34 Z1917 34)⟩,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u15 (R u7 Z735 7) 15),(R u63 Z3271 63),(R u15 (R u7 Z735 7) 15),(R u15 (R u7 Z735 7) 15)⟩,⟨(R u84 Z1429 84),Z3837,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R u43 Z2193 43) u47 47) u59 59),(R u97 Z4098 97),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R (R u43 Z2193 43) u47 47) u59 59)⟩,(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,⟨⟨(R u87 (R u84 Z950 84) 87),Z3488,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z1503,Z3883,Z1503,Z1503⟩,(R u45 Z2335 45),Z2921⟩,⟨⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),Z3620,(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),Z3946,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩,(R (R Z2615 u55 55) u59 59),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576198 ok2576198)
