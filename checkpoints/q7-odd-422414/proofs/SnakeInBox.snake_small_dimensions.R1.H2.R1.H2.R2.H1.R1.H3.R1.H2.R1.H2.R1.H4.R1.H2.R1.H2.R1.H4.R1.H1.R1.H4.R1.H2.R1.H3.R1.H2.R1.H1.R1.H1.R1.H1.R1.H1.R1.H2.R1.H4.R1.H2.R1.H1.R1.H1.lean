import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2546409 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3825623079) (lf 194620672491619) (lf 123159127523406)) (node (lf 114909770817679) (lf 15638012041) (lf 132506789224625) (lf 114909770817679)) (node (lf 157236471267342) (lf 132506252353743) (lf 3424537) (lf 157236471267342)) (node (lf 837765199746654346) (lf 51133398278171) (lf 3424615) (lf 837765199746654346))) (node (node (lf 1140924423) (lf 102816351084699) (lf 15504007367) (lf 128657893703776)) (node (lf 14161436819) (lf 129207314800843) (lf 16309313715) (lf 14161436819)) (node (lf 160532187676712) (lf 63227757764691) (lf 3162411) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 1810525) (lf 3424627) (lf 1360112928808026126))) (node (node (lf 10403045515) (lf 630857) (lf 1630362445917470762) (lf 10403045515)) (node (lf 3959660571) (lf 15906513101) (lf 2072701) (lf 3959660571)) (node (lf 126455112851590) (lf 7852433491) (lf 3309885) (lf 126455112851590)) (node (lf 11879702697) (lf 139103053766813) (lf 3506559) (lf 11879702697))) (node (node (lf 3154239499) (lf 127008023109831) (lf 132507057873101) (lf 3154239499)) (node (lf 981886983818403978) (lf 114363102478478) (lf 3187075) (lf 981886983818403978)) (node (lf 1400875) (lf 119311441748167) (lf 3408215) (lf 1400875)) (node (lf 7717937171) (lf 778327) (lf 119857237147676) (lf 7717937171)))) (node (node (node (lf 9799024774) (lf 20804157478) (lf 16242229475) (lf 1687630)) (node (lf 7674638256168252850316) (lf 58829174317131) (lf 132506722107568) (lf 7674638256168252850316)) (node (lf 2214830097) (lf 123709085556881) (lf 3408159) (lf 2214830097)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3342697) (lf 7315234859))) (node (node (lf 109960827576454) (lf 102816283967642) (lf 1908841) (lf 138553498501216)) (node (lf 3557007381) (lf 1053955576194228362) (lf 2007157) (lf 3557007381)) (node (lf 12081004712) (lf 12470512453668838203410) (lf 3440943) (lf 12081004712)) (node (lf 96218744414351) (lf 68725987057749) (lf 3342709) (lf 96218744414351))) (node (node (lf 13624369291) (lf 1745101) (lf 130307900334251) (lf 13624369291)) (node (lf 6107127827) (lf 1695823) (lf 14020102025498287898684) (lf 6107127827)) (node (lf 2751782921) (lf 16443416787) (lf 3293509) (lf 2751782921)) (node (lf 132503030849681) (lf 123709890863261) (lf 102264245534736) (lf 132503030849681))) (node (node (lf 5301985295) (lf 1035941177416278150) (lf 139104396091597) (lf 5301985295)) (node (lf 121506840682651) (lf 53331750412365) (lf 3293443) (lf 121506840682651)) (node (lf 32438747488267) (lf 14430134423) (lf 3391835) (lf 32438747488267)) (node (lf 133603213598867) (lf 106390194929471084095471648) (lf 1277980) (lf 133603213598867)))) (node (node (node (lf 9597689991) (lf 12416614568) (lf 57731273482279) (lf 1753174)) (node (lf 5570256915) (lf 50033081278475) (lf 1666395641519816754) (lf 5570256915)) (node (lf 6509830161) (lf 132505178546321) (lf 3522847) (lf 6509830161)) (node (lf 15906218125) (lf 121510733373595) (lf 3457387) (lf 15906218125))) (node (node (lf 1812062219) (lf 68723570860061) (lf 132506789404841) (lf 138553901154406)) (node (lf 10134634630) (lf 5167996941) (lf 139104664330421) (lf 10134634630)) (node (lf 3154436103) (lf 120410953375891) (lf 3309875) (lf 3154436103)) (node (lf 96218677297294) (lf 123709890978005) (lf 3219847) (lf 96218677297294))) (node (node (lf 95118293082253) (lf 56630687948871) (lf 129758144315562) (lf 95118293082253)) (node (lf 102814874558611) (lf 12322848423588720590862) (lf 16980541660) (lf 102814874558611)) (node (lf 15637749927) (lf 14564368533) (lf 3244363) (lf 15637749927)) (node (lf 16174686377) (lf 8265136760400524181660) (lf 123154966773776) (lf 16174686377))) (node (node (lf 113811198713999) (lf 5973286983) (lf 1135039063399170220) (lf 113811198713999)) (node (lf 990879889489084564) (lf 62127843418129) (lf 3482023) (lf 990879889489084564)) (node (lf 10994736874783114616842) (lf 6510288983) (lf 3342685) (lf 10994736874783114616842)) (node (lf 3825639475) (lf 123709622460577) (lf 123157785346106) (lf 3825639475)))) (node (node (node (lf 13355835527) (lf 1414163272303001642) (lf 15638257891) (lf 131956025983066)) (node (lf 10403111059) (lf 12175328513094859710474) (lf 16443662547) (lf 10403111059)) (node (lf 123705863938193) (lf 8855378520966094717072) (lf 3309861) (lf 123705863938193)) (node (lf 25841409253391) (lf 120960977617050) (lf 3375473) (lf 25841409253391))) (node (node (lf 80396297311661228071944203) (lf 1507504) (lf 131957033337000) (lf 138554572243056)) (node (lf 1261056277933719560) (lf 14832738507) (lf 1990887) (lf 1261056277933719560)) (node (lf 96218610196615) (lf 1089990970819895442) (lf 3522871) (lf 96218610196615)) (node (lf 62125695688745) (lf 139103053766869) (lf 3383707) (lf 62125695688745))) (node (node (lf 1140973575) (lf 127007486189767) (lf 68727060930667) (lf 1140973575)) (node (lf 120409073868947) (lf 114912858267791) (lf 8658067553) (lf 120409073868947)) (node (lf 12416524425) (lf 12617996333166656897094) (lf 3490127) (lf 12416524425)) (node (lf 1466419) (lf 6376087639) (lf 1179664) (lf 1466419))) (node (node (lf 927820697673220230) (lf 15638012103) (lf 13577380161132188794928) (lf 927820697673220230)) (node (lf 157232310468622) (lf 123709085573325) (lf 3391755) (lf 157232310468622)) (node (lf 129205167038635) (lf 123159866687700) (lf 3514795) (lf 129205167038635)) (node (lf 16443154611) (lf 123709555343520) (lf 1523770) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 170428060811302) (lf 194621209362531) (lf 126457662455886)) (node (lf 6493974569610265067656) (lf 8560262142083443769480) (lf 132506990739664) (lf 6493974569610265067656)) (node (lf 157236471218190) (lf 123709085573265) (lf 3391773) (lf 157236471218190)) (node (lf 1053937981860438154) (lf 50033349713947) (lf 3457383) (lf 1053937981860438154))) (node (node (lf 2751602697) (lf 12550815914) (lf 15504007335) (lf 131956428636256)) (node (lf 7748434236364146507923) (lf 120410416439435) (lf 16309182643) (lf 7748434236364146507923)) (node (lf 1417385) (lf 63228026216531) (lf 3244331) (lf 1417385)) (node (lf 97318524510375) (lf 68725987057755) (lf 3473779) (lf 97318524510375))) (node (node (lf 11476787339) (lf 178126521466952) (lf 1630362445917274154) (lf 11476787339)) (node (lf 6107144219) (lf 14027432077) (lf 70926889558109) (lf 6107144219)) (node (lf 1384489) (lf 6241853525) (lf 3350935) (lf 1384489)) (node (lf 132503030849705) (lf 139103322218709) (lf 3539327) (lf 132503030849705))) (node (node (lf 5301723147) (lf 118211393151111) (lf 132507057873069) (lf 5301723147)) (node (lf 85837127537679366701088780) (lf 114363102445710) (lf 3195139) (lf 85837127537679366701088780)) (node (lf 32438747504683) (lf 14564384979) (lf 3424599) (lf 32438747504683)) (node (lf 11289920815357093109778) (lf 778319) (lf 123155772080156) (lf 11289920815357093109778)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 16242262243) (lf 138552290541646)) (node (lf 7674638256168252850312) (lf 43435877294091) (lf 1085497268139327664) (lf 7674638256168252850312)) (node (lf 6509830173) (lf 132505178579089) (lf 3440927) (lf 6509830173)) (node (lf 11879686315) (lf 12765570287405265141786) (lf 3359083) (lf 11879686315))) (node (node (lf 109962438189190) (lf 102816283967642) (lf 62129454243913) (lf 128658296356966)) (node (lf 5704491029) (lf 1053962173263995018) (lf 1675407238955171892) (lf 5704491029)) (node (lf 1368103) (lf 120410953392339) (lf 3457327) (lf 1368103)) (node (lf 96768768688294) (lf 68725987057741) (lf 3252619) (lf 96768768688294))) (node (node (lf 13624500363) (lf 14228750536) (lf 130307900137643) (lf 13624500363)) (node (lf 3959644171) (lf 43435743043599) (lf 139104664527069) (lf 3959644171)) (node (lf 7046897705) (lf 14295916693) (lf 3342661) (lf 7046897705)) (node (lf 11879686289) (lf 139103322218653) (lf 113259361976336) (lf 11879686289))) (node (node (lf 81605370723237347941498886) (lf 1035945575462789254) (lf 139104396091565) (lf 81605370723237347941498886)) (node (lf 121506572230797) (lf 62128917192783) (lf 3326211) (lf 121506572230797)) (node (lf 58827831894059) (lf 972895731106496662) (lf 3473755) (lf 58827831894059)) (node (lf 133053390684339) (lf 106390194929471083827036192) (lf 1425454) (lf 133053390684339)))) (node (node (node (lf 11208302727) (lf 1531963) (lf 1612345848116297766) (lf 123159932829786)) (node (lf 5570453523) (lf 58829174300683) (lf 1666395641519685682) (lf 5570453523)) (node (lf 2214830097) (lf 132506252353681) (lf 3178789) (lf 2214830097)) (node (lf 1062946280693907596) (lf 120410684874907) (lf 3506539) (lf 1062946280693907596))) (node (node (lf 2885804043) (lf 11658900734476825231388) (lf 132506789159081) (lf 1917034)) (node (lf 14362534034) (lf 6241787981) (lf 138554908754132) (lf 14362534034)) (node (lf 6912598055) (lf 133605361344659) (lf 3408183) (lf 6912598055)) (node (lf 1450033) (lf 123709890977997) (lf 3375485) (lf 1450033))) (node (node (lf 918828891648401546) (lf 56630687883271) (lf 1062978719843958954) (lf 918828891648401546)) (node (lf 102814874558603) (lf 12322848423038629232654) (lf 16980476124) (lf 102814874558603)) (node (lf 12416589993) (lf 16443482325) (lf 3342667) (lf 12416589993)) (node (lf 132503030800529) (lf 6510338139) (lf 126453501706256) (lf 132503030800529))) (node (node (lf 113811198697611) (lf 7047028807) (lf 1974385) (lf 113811198697611)) (node (lf 990879889489084556) (lf 62128917192777) (lf 3514795) (lf 990879889489084556)) (node (lf 10994736881380184383498) (lf 5973401673) (lf 3318163) (lf 10994736881380184383498)) (node (lf 4094107701) (lf 123709823844560) (lf 126456320278586) (lf 4094107701)))) (node (node (node (lf 11208417415) (lf 1414163272303001626) (lf 15638257863) (lf 1785946)) (node (lf 12013723795) (lf 120410416455883) (lf 16443662515) (lf 12013723795)) (node (lf 15100813469) (lf 8855446076609772716176) (lf 3326245) (lf 15100813469)) (node (lf 1360113478899417126) (lf 120960977551514) (lf 3457393) (lf 1360113478899417126))) (node (node (lf 9597722763) (lf 1507488) (lf 1925227) (lf 1982578)) (node (lf 1269787) (lf 15906480331) (lf 1990871) (lf 1269787)) (node (lf 127005338443943) (lf 1744981) (lf 3391803) (lf 127005338443943)) (node (lf 62125695688721) (lf 121510733455517) (lf 3408255) (lf 62125695688721))) (node (node (lf 3154255887) (lf 113812943986823) (lf 62129722712141) (lf 3154255887)) (node (lf 837755303000948874) (lf 113813078204559) (lf 8657969249) (lf 837755303000948874)) (node (lf 15637881001) (lf 1540282755513507922) (lf 3539279) (lf 15637881001)) (node (lf 3959857203) (lf 6376087631) (lf 138548129792016) (lf 3959857203))) (node (node (lf 927837190347636870) (lf 14564335817) (lf 132507057856721) (lf 927837190347636870)) (node (lf 1288081172622163982) (lf 132505178595533) (lf 3244303) (lf 1288081172622163982)) (node (lf 102816082649227) (lf 119311374647496) (lf 3162467) (lf 102816082649227)) (node (lf 12416622741) (lf 1013430876934635680) (lf 138550948364346) (lf 12416622741))))) (node (node (node (node (lf 1204359) (lf 20804206642) (lf 194621209395299) (lf 128656685744206)) (node (lf 7674566190327676371080) (lf 1663051) (lf 132506990739632) (lf 7674566190327676371080)) (node (lf 1318945) (lf 132505178595473) (lf 3490077) (lf 1318945)) (node (lf 1053944578930204810) (lf 12765570287955625001034) (lf 3506535) (lf 1053944578930204810))) (node (node (lf 4899086345) (lf 12550815898) (lf 15503777959) (lf 133055940280416)) (node (lf 1220629) (lf 129207314768011) (lf 133605898215603) (lf 1220629)) (node (lf 1482921) (lf 50033618214931) (lf 3309867) (lf 1482921)) (node (lf 97318524510351) (lf 53332555816989) (lf 3506547) (lf 97318524510351))) (node (node (lf 13624270987) (lf 1679561) (lf 1630361895557480490) (lf 13624270987)) (node (lf 50031738724379) (lf 15906611405) (lf 70926889558077) (lf 50031738724379)) (node (lf 3288670247) (lf 14564368595) (lf 3547567) (lf 3288670247)) (node (lf 11879702673) (lf 123709890928797) (lf 3277185) (lf 11879702673))) (node (node (lf 3154239495) (lf 127007486173319) (lf 139104127639757) (lf 3154239495)) (node (lf 85837127663781805736280084) (lf 113813011087502) (lf 3227907) (lf 85837127663781805736280084)) (node (lf 58827026571307) (lf 14564384967) (lf 3490135) (lf 58827026571307)) (node (lf 102816485367955) (lf 1843297) (lf 126454307012636) (lf 102816485367955)))) (node (node (node (lf 4764852231) (lf 466997) (lf 1892455) (lf 119861129461846)) (node (lf 7674638256168252833928) (lf 58829979623499) (lf 1990771) (lf 7674638256168252833928)) (node (lf 270353) (lf 132506252353737) (lf 3473695) (lf 270353)) (node (lf 15906218155) (lf 121510733439179) (lf 3391851) (lf 15906218155))) (node (node (lf 1138699) (lf 68723570860085) (lf 1621357445551554600) (lf 131956831289446)) (node (lf 116558702747794) (lf 5436448843) (lf 139104664576213) (lf 116558702747794)) (node (lf 3154452519) (lf 133605361361107) (lf 3506479) (lf 3154452519)) (node (lf 96768768688270) (lf 68725987057693) (lf 3449251) (lf 96768768688270))) (node (node (lf 15944059559947) (lf 1630279) (lf 129758144512202) (lf 15944059559947)) (node (lf 6107127819) (lf 12322848423588720623686) (lf 139104597410012) (lf 6107127819)) (node (lf 11879653543) (lf 14832836821) (lf 3211591) (lf 11879653543)) (node (lf 16174686381) (lf 139103053717661) (lf 117657408552976) (lf 16174686381))) (node (node (lf 113809185431691) (lf 1646665) (lf 1080994218401956012) (lf 113809185431691)) (node (lf 720662262378037388) (lf 53331750412305) (lf 3350935) (lf 720662262378037388)) (node (lf 58827026554891) (lf 1777753) (lf 3490139) (lf 58827026554891)) (node (lf 133052988022930) (lf 123709890961569) (lf 113262180548666) (lf 133052988022930)))) (node (node (node (lf 10134610055) (lf 33539064422427) (lf 1612345848116068390) (lf 126458467762266)) (node (lf 10109185075051814354963) (lf 58829979607051) (lf 1666395090623021106) (lf 10109185075051814354963)) (node (lf 6509830173) (lf 8855446076609906966728) (lf 3227941) (lf 6509830173)) (node (lf 1433647) (lf 120960977617098) (lf 3539307) (lf 1433647))) (node (node (lf 2885902347) (lf 12416589985) (lf 131957033582760) (lf 138554169589866)) (node (lf 14362534022) (lf 7315628109) (lf 138554908754100) (lf 14362534022)) (node (lf 6912532487) (lf 981902380739747986) (lf 3424567) (lf 6912532487)) (node (lf 26941189365777) (lf 139103322218715) (lf 3416479) (lf 26941189365777))) (node (node (lf 918828892453707914) (lf 12027736546106405347334) (lf 129207784521898) (lf 918828892453707914)) (node (lf 120407060603019) (lf 114912858300615) (lf 25636634718) (lf 120407060603019)) (node (lf 11879653513) (lf 9003002018649834406036) (lf 3408207) (lf 11879653513)) (node (lf 16174686353) (lf 6510338127) (lf 128652524994576) (lf 16174686353))) (node (node (lf 113811198697607) (lf 14027399367) (lf 13577380161132188991568) (lf 113811198697607)) (node (lf 990879889489035404) (lf 62127843385361) (lf 3547567) (lf 990879889489035404)) (node (lf 102816082665643) (lf 123709622509781) (lf 3375457) (lf 102816082665643)) (node (lf 7852204085) (lf 123709823844512) (lf 128655343566906) (lf 7852204085)))) (node (node (node (lf 13356032135) (lf 1414163272302936090) (lf 15638257831) (lf 138553095848026)) (node (lf 12013756563) (lf 129206509478091) (lf 134706483716275) (lf 12013756563)) (node (lf 15100813457) (lf 1728595) (lf 3211559) (lf 15100813457)) (node (lf 1360113478899417102) (lf 990912328639266970) (lf 3482023) (lf 1360113478899417102))) (node (node (lf 10403029131) (lf 1441952) (lf 59930565173323) (lf 2064508)) (node (lf 1946378259) (lf 13758980237) (lf 1892567) (lf 1946378259)) (node (lf 127005338427527) (lf 5973385299) (lf 3506491) (lf 127005338427527)) (node (lf 11879702701) (lf 139103053766861) (lf 3441023) (lf 11879702701))) (node (node (lf 5301739535) (lf 118210990497927) (lf 62129722712109) (lf 5301739535)) (node (lf 981870491076804746) (lf 114363102478534) (lf 1729453183732678752) (lf 981870491076804746)) (node (lf 15637749897) (lf 1540282755513507910) (lf 3277139) (lf 15637749897)) (node (lf 3959840787) (lf 778331) (lf 102265050841116) (lf 3959840787))) (node (node (lf 1187857) (lf 15638077641) (lf 132507057856689) (lf 1187857)) (node (lf 157236471267354) (lf 123709085573321) (lf 3457297) (lf 157236471267354)) (node (lf 129205167055019) (lf 123159866687688) (lf 3309923) (lf 129205167055019)) (node (lf 16443187381) (lf 1859683) (lf 117661569302606) (lf 16443187381))))) (node (node (node (node (lf 1204363) (lf 20804206630) (lf 15705358563) (lf 131955220676686)) (node (lf 7674638247921714299016) (lf 50033081294923) (lf 132506990543024) (lf 7674638247921714299016)) (node (lf 270365) (lf 132506252353741) (lf 3359007) (lf 270365)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3539303) (lf 4094009387))) (node (node (lf 92368641532038) (lf 12550750362) (lf 1044962122311188646) (lf 1835104)) (node (lf 1946329107) (lf 981897982156300426) (lf 1099011914909499570) (lf 1946329107)) (node (lf 1482925) (lf 63227757748243) (lf 3408175) (lf 1482925)) (node (lf 97318524477583) (lf 68725718605853) (lf 3539315) (lf 97318524477583))) (node (node (lf 11476885643) (lf 1745097) (lf 130307900334283) (lf 11476885643)) (node (lf 3959644179) (lf 15906480269) (lf 68727329235005) (lf 3959644179)) (node (lf 3825541159) (lf 14832804051) (lf 3178821) (lf 3825541159)) (node (lf 16174686383) (lf 139103322218701) (lf 85771570872336) (lf 16174686383))) (node (node (lf 5301723143) (lf 963883583378350214) (lf 139104127639725) (lf 5301723143)) (node (lf 85837127663781805736280076) (lf 1712209) (lf 3260675) (lf 85837127663781805736280076)) (node (lf 58827831877675) (lf 14430134471) (lf 3539287) (lf 58827831877675)) (node (lf 133603213615283) (lf 106390194929471084095537184) (lf 131951865233436) (lf 133603213615283)))) (node (node (node (lf 4765048839) (lf 466985) (lf 57731273482311) (lf 123159664394326)) (node (lf 3422773267) (lf 58829979639883) (lf 1666395641519816786) (lf 3422773267)) (node (lf 794657) (lf 123709085524113) (lf 3490079) (lf 794657)) (node (lf 15906250925) (lf 121510733439131) (lf 3441003) (lf 15906250925))) (node (node (lf 2885787659) (lf 68723570860077) (lf 132506789404873) (lf 1884262)) (node (lf 116560313417877) (lf 6241755211) (lf 139104664576181) (lf 116560313417877)) (node (lf 6912548903) (lf 133605361377491) (lf 3522863) (lf 6912548903)) (node (lf 96768768655502) (lf 105181121517887267174711324) (lf 3187075) (lf 96768768655502))) (node (node (lf 24740957921293) (lf 47834058006599) (lf 129758144512170) (lf 24740957921293)) (node (lf 6107389979) (lf 12322848423588720623630) (lf 16980541676) (lf 6107389979)) (node (lf 12416524455) (lf 16443449557) (lf 3293511) (lf 12416524455)) (node (lf 11879653521) (lf 139103053652125) (lf 119856431841296) (lf 11879653521))) (node (node (lf 96216999387271) (lf 5436416071) (lf 1135037413930401964) (lf 96216999387271)) (node (lf 8117288054694580748428) (lf 62127843434513) (lf 3449251) (lf 8117288054694580748428)) (node (lf 10994520702001000833034) (lf 53332287348821) (lf 3539291) (lf 10994520702001000833034)) (node (lf 1482805) (lf 123709890896033) (lf 119859250413626) (lf 1482805)))) (node (node (node (lf 11208351879) (lf 32439015923739) (lf 1612345298024710182) (lf 128657491050586)) (node (lf 12013707411) (lf 12175256455500821782538) (lf 16443662563) (lf 12013707411)) (node (lf 10805813393) (lf 8265082710607389065360) (lf 3260709) (lf 10805813393)) (node (lf 26941189316623) (lf 990912328639266970) (lf 3285391) (lf 26941189316623))) (node (node (lf 5033517067) (lf 12349472928) (lf 128108541313192) (lf 1966192)) (node (lf 1261056277933719572) (lf 14027432139) (lf 134706416484532) (lf 1261056277933719572)) (node (lf 10847144907794660253702) (lf 1089988771796639890) (lf 3506487) (lf 10847144907794660253702)) (node (lf 62125695688749) (lf 123709890977949) (lf 3359103) (lf 62125695688749))) (node (node (lf 1171471) (lf 118211393167559) (lf 1941613) (lf 1171471)) (node (lf 120409073885339) (lf 114912858300559) (lf 8658067569) (lf 120409073885339)) (node (lf 15637815465) (lf 1761367) (lf 3457359) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 794719) (lf 131951059927056) (lf 8855234388183685070992))) (node (node (lf 783705509597364358) (lf 14564270279) (lf 13577312604388730732592) (lf 783705509597364358)) (node (lf 2214813711) (lf 62128917192721) (lf 3383707) (lf 2214813711)) (node (lf 129204361732267) (lf 123709622509769) (lf 3490145) (lf 129204361732267)) (node (lf 12416622771) (lf 123709823778976) (lf 131953878499386) (lf 12416622771)))) (node (node (node (lf 7305658333200028598407) (lf 1414162721943142426) (lf 128108608413863) (lf 126458870415456)) (node (lf 14161240211) (lf 129207314784459) (lf 134706483585203) (lf 14161240211)) (node (lf 123156108116112) (lf 50033618231379) (lf 3309863) (lf 123156108116112)) (node (lf 1360113478899384334) (lf 120410617757850) (lf 3391859) (lf 1360113478899384334))) (node (node (lf 13624254603) (lf 12349472928) (lf 1630362445917470794) (lf 13624254603)) (node (lf 1946378251) (lf 14832771277) (lf 16242229462) (lf 1946378251)) (node (lf 95668787273862) (lf 6241820755) (lf 3522875) (lf 95668787273862)) (node (lf 132503030849709) (lf 121510733389981) (lf 3473791) (lf 132503030849709))) (node (node (lf 43433863553039) (lf 127007083520135) (lf 139104396091627) (lf 43433863553039)) (node (lf 981886983818403986) (lf 936862535504150670) (lf 3162371) (lf 981886983818403986)) (node (lf 8560118009301034123400) (lf 1540282755446358086) (lf 3342675) (lf 8560118009301034123400)) (node (lf 7718002739) (lf 6376054863) (lf 113260167282716) (lf 7718002739))) (node (node (lf 82209907429036952849072140) (lf 15638143177) (lf 132507057660081) (lf 82209907429036952849072140)) (node (lf 1288081172622163982) (lf 132505178595529) (lf 3424531) (lf 1288081172622163982)) (node (lf 129204361715851) (lf 1794139) (lf 3342691) (lf 129204361715851)) (node (lf 1098979476296319124) (lf 63229100089443) (lf 119860592590926) (lf 1098979476296319124))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb8231fc27b0495 0x672320c2e504ea 0x16e4283464380b6 0x19162d685288a0f) (w 0x1da323c0cf01f9 0x2ec11246498086 0x193606785f08c97 0x17ca327c3d707d5)) (q (w 0x1352328c615019e 0x16da27bc4f70b6e 0x16de26a85750b72 0xbdc2e943eb87d6) (w 0x13c42c146538c5a 0xe5232ac4170b07 0xadc31f46578542 0x144627a85108cb3))) (q (q (w 0x66a32dc17d0361 0x170426a465d8266 0x198628784f30cbf 0x198e295859d0a19) (w 0x672332c0cf01fd 0x7a4004466782d6 0x19ae18182e28cd3 0x107e13c841f086d)) (q (w 0x9d413482fb0495 0x19be33180fe8cdb 0x1962338c45f0905 0xe641fa83f7068a) (w 0x117c22646598736 0x19d618083f88ce7 0x155a2bbc5790aed 0xc341fc46778b3a)))) (q (q (q (w 0x15662bc85588cf3 0x13bc29a467b8a5a 0x19f62da853a89df 0x34c004467f8a12) (w 0x13b42a5468181a2 0x92a341c51b0486 0xf1c1e1868585fa 0xb72343c3f507f2)) (q (w 0xecc342468984c2 0x16f62de84d48d0b 0x1a2e1e383c30495 0x1a36269818f0479) (w 0x1a3e1de829b0735 0x37a348c4f10a55 0x92a06fc0e1000e 0x13cc29b40e185f2))) (q (q (w 0x1a5628782070d27 0x142c2b1c5ad0ac5 0x142a34cc35d0d2f 0x16742df469b89de) (w 0x67c295c4d50a56 0x14be27a852e8d3b 0x92a34fc1bd0479 0x13cc28743bd877a)) (q (w 0x143e2a3824289e7 0x13b609084ed0a35 0x146e11280470445 0x8e2350c17d0355) (w 0x16d42b446a3838e 0x1a2a2b0c5610d4b 0x19dc28646a7861a 0x1aae26c86268d53))))) (q (q (q (q (w 0x14d2356c4db0c4d 0x11403b45358c8a 0x402322c2e305ba 0xf7430d46998d32) (w 0x1ac61f186088d5f 0x184a359c3e10c21 0x40235ac5e30186 0x122235bc19f0cc6)) (q (w 0x9f421b466d8cda 0x179235cc487090a 0x170235dc5f30182 0x198408045c18af2) (w 0x1ab635686368d7b 0x1afe13d827f0911 0x162a278c4f10b35 0x994171458b8b72))) (q (q (w 0x8c40b5821c8b37 0x48c09382108b73 0x89c04e81ec8d83 0x16b42d046c38446) (w 0xb9415b82aa8b43 0xb0423746c585c6 0x56c363c489090a 0x1b2e13182e28d93)) (q (w 0xe641cf82b90551 0x1b3e09986148d9b 0x1b460b081d90445 0xb8a1ebc3d70c4d) (w 0x7dc11246d385ce 0x68429a82028dab 0x1b6629a81a08daf 0x144c36dc5af09bd)))) (q (q (q (w 0x5b436ec1210002 0x16d42cf416d82ca 0x1b860b581a08dbf 0x18bc371c4bd0c21) (w 0x1b9e142843e8dcb 0x1ba631d84bb0c21 0x137e27084df0001 0x149a270c18b0309)) (q (w 0x13840d746eb8b6a 0x74411c44e18362 0x17e40b585ea8ddb 0x1bc609982068ddf) (w 0x682379c2ff0495 0x13d429f46f58266 0x14fe099841689eb 0x1bde023804908a9))) (q (q (w 0x115237cc2a105c9 0x113a37dc043008a 0x5f40d646fd88be 0x1c0625484d08dff) (w 0xb9417082570635 0xef61dc83bc8637 0xd3c25b4703872a 0x1c1e0fc84d08e0b)) (q (w 0xe622cfc6eb0b3d 0x16742c8470981b2 0x1c2e0a681ac8b23 0x110a386c1df0435) (w 0x16d42c6470f82d6 0xb8a389c5330e23 0x11fc236471585fe 0x1b941ff86e88e2f)))))) (q (q (q (q (q (w 0x1c6e22b84d28e33 0x163238ec42f0905 0xd4c269458d8dd6 0x1a161d886848dd7) (w 0xe7a38fc30107e5 0x6cc23c47218542 0x132622c84c88e47 0x11e2392c32f073d)) (q (w 0x16b42c0472788b2 0x1ca61d9824a8b03 0x92a395c3b30729 0x95c16e472d869a) (w 0x121c0ab84368e5f 0xddc12547318906 0xc04243473386ea 0x1cde13b824a8e6b))) (q (q (w 0x6c2394c3b10e51 0x1644221473982fe 0x38617e80e08e77 0x8fa39ec30105b9) (w 0x75c11e473f8366 0x81a3a0c125024e 0x1b6c2a347438a6a 0x1b722a3c2430002)) (q (w 0x84236dc1db03ba 0x8f411d874582a6 0x1d26186824a8e8f 0xdec1fc82bf07e9) (w 0x4823a5c2450492 0x9ec1fa46838d06 0xd3c266474d87ee 0x1d3e13b8266899b)))) (q (q (q (w 0x13423a8c2a105b9 0xf8407e4753876a 0x1d5e2da85088eab 0x1d6608e830907ed) (w 0x16ea3adc5b707cd 0x12f4204475d8d4a 0xa442a3475f8976 0x1241544287850e)) (q (w 0x4023b0c399072a 0x12da34dc2050d36 0xc6224fc1f9093e 0x91c1f983f50232) (w 0xb1423747638492 0x1d9e0e884848ecb 0x15a23b4c459087d 0xe2432385698eae))) (q (q (w 0xc7c2a34757819e 0x16fc26a476b864a 0x1db621484888b7f 0xe223a4c3070e91) (w 0x1d923b7c28f0186 0x1dc62448483031e 0x3f23b9c1f90445 0x4401547758182)) (q (w 0x6c2044c08d0112 0x104170470b8e16 0x150c2a947778092 0xa66000829909d6) (w 0xbce21582f308e9 0x10ae10286930ac9 0x1a4e1ad86970201 0x13523bcc66101f9))))) (q (q (q (q (w 0x1dee2da85bb8b76 0xd7426a85c10ac9 0x198633086468b83 0x90a3bec3a30eb5) (w 0x56411f454b8a96 0x15962bc85648eff 0x135410f84f50b85 0x14e62a285388f03)) (q (w 0x151626a82050b86 0x1e0e170801905b9 0x1e0a3c2c20b047d 0x74411e47878602) (w 0x1e2e29c82088f13 0x1e3616e878304d5 0x1e3e16282c107e5 0x87429dc77b0a75))) (q (q (w 0x5841428450843b 0x1e46067821e8ef7 0xe22395c29f0e55 0x15241214793819e) (w 0x15262db83e88487 0x155c2ce850d01fd 0x15b62bc856c8aaf 0x113c226804b054d)) (q (w 0x14ee29d821a8f2b 0xe1a3cbc20b0475 0xfe23aec4d50eba 0x195a3ccc3f7069a) (w 0x56c11c479b8762 0xb3612882cc8f3b 0x191a3cfc05d01fd 0xf143b1464787ba)))) (q (q (q (w 0x1df61e9877c8ec7 0x2274c4e90001 0x138c00044eb89d6 0x1396272800089c7) (w 0xe2000c4e70001 0x13fc04a403989f2 0x139e2898120812b 0x48227cc5150241)) (q (w 0x146409044ff8a2e 0x13562e184d48243 0x140a26ec5c509b9 0x16d401c45038b6a) (w 0x14062d685008073 0x13f204ac5ad0129 0x15e428244fd8b3a 0x144e2d7857a8a0b))) (q (q (w 0x138a28ac5af0a41 0x16ac27244e38b62 0x13e62d584f889cb 0x13fa000c5970001) (w 0x15cc2a744ff8b2e 0x13a62b984e88a2f 0x13aa121c5730485 0x54420f44eb8a86)) (q (w 0x127e1a4849e883f 0x1d5a160c2c10e2d 0x13643be451987ba 0x150e1f085c08a43) (w 0xb322a7c24d05b9 0x1a942aa42cd851e 0x48c21b84888ae7 0x60a2bcc46f031e))))))) (q (q (q (q (q (q (w 0x27c112457b808e 0x14c627485308b2f 0x1e322cec4f30ea9 0x12b426845ab8536) (w 0x8142ce85368b5b 0x16be23487308b3b 0xaaa2abc55705a5 0xb8c16e8045808a)) (q (w 0x12240c7846e8b63 0x4641fb45b58906 0x170e1e483090b83 0x8e22e2c4eb0abd) (w 0xc741cc47178416 0xadc1ca47578176 0x1c8e22b87228efb 0x11543d0c18d08e1))) (q (q (w 0x6cc38b47a3889a 0x1e9e00b80088f4b 0xe4c3bb87830011 0x1dde15087a28727) (w 0xe9e06183a7070d 0xf3e1e683cf0495 0x8f2266c34d0999 0xc8c1ad478383aa)) (q (w 0x9e413a84828f47 0x121c13e84848f53 0x1eb60ea84888f57 0x8f23d7c2bb0551) (w 0xa7c22647b1822e 0x117c269429f88c2 0xad4157843e8f67 0x1ed61c88224856b)))) (q (q (q (w 0x1ede13d827f0ce1 0x89a3dcc27f0905 0x27c19b40d381a6 0x1d241fb47bb8736) (w 0x1efe05085968f7b 0xfd23e0c449094d 0x16d23e1c7bd06ea 0x134a3e2c245085e)) (q (w 0xaa41cd47c788d2 0xcdc003809f0f93 0x10bc20447cb8ec2 0x1e5622f86710f2a) (w 0x92a3e6c6a9059d 0x1e821ddc3bf0776 0xefe2268455058a 0x5c627c852302e1))) (q (q (w 0x13e61a682bf0c7d 0xe52291c4610905 0x119c269463f8f76 0x1eee3a486708f43) (w 0x92a291c7490a45 0x11ac26747cf857e 0x153e142854e8fa3 0x1e3616e82770f19)) (q (w 0x9523e9c3450cad 0x6340c042418482 0x1f5e23384ce8fab 0x1f661a983490cad) (w 0xe4a3e9c34d0fa5 0xa8432b839b013e 0x1f6e12383d08727 0x8ea3eec28505c1))))) (q (q (q (q (w 0xae439647df822e 0xccc06c839e8e5b 0x1f8e15d84828fc3 0x1cba17dc2fb0de5) (w 0x133412546f385fe 0xb8a397c45f0f6e 0x1161308689008a 0x16d22bcc2bb0af1)) (q (w 0x15e439847e38fc6 0x1d9e21887668af3 0xe243f2c5690205 0x15942d247e7819e) (w 0x1fa60a6813e8b4b 0xb8a3f5c24908d9 0x19a411247ed84b6 0x1a4e19186928fdf))) (q (q (w 0x16c23f8c11b07ed 0x1edc2d847f384ee 0x13423fac24504ee 0x12bc26747f7895e) (w 0x1fee2ac85928ff3 0x1ff612582c50905 0x133a3ffc3450ec1 0x6cc11c4801831e)) (q (w 0xaf615e80529007 0x114a402c0c5070d 0x14540b94453893a 0x5ec113417389ce) (w 0x8ae0be822a893b 0x145606380cb09d5 0x201e1e483c50495 0x89a404c3c309a5)))) (q (q (q (w 0x69c3f4480b81ae 0x10740d541a7802e 0x1be03781ae8fd3 0x6c2406c17d044d) (w 0x6c2407c70b0282 0x27c1ca4811803a 0x41411e48138736 0x101c25384be902b)) (q (w 0x20663a6837a902f 0xdea40dc1e70445 0xaec153434f869e 0xdf2153c455089e) (w 0xfda1bcc379048e 0x7a4112437d8606 0xb8c15c873683d3 0x9e421b473785c2))) (q (q (w 0x10940a0481d8836 0x5741408088884b 0x5440a04089811a 0x89c04e8222811b) (w 0x30c1ee80fe903f 0x12641a484b69043 0x208e0fc81ec8933 0x1f3a412c09b0011)) (q (w 0x9d41cf839b068e 0x209e0c386dc8f9f 0x1f5622a87d50899 0x20a60ce858d0885) (w 0x4cc37a85350411 0xb943e782e08a6b 0x1f3e15084548deb 0x124a415c1df0925)))))) (q (q (q (q (q (w 0x14bc0cd482d8dbe 0x20c60ef8202905f 0xcda419c1cd0471 0x4cc30f4835868e) (w 0x1c5612d8714906f 0xbfc2da827905c5 0x1db6173876c8b6b 0x8b60ed822d0431)) (q (w 0x20e61fc83c501c1 0x9aa41dc2590d15 0x13c36e483d84f2 0xaec22a46dd809a) (w 0x16c2e5483f889e 0x944168484180d2 0x14ae29581a09087 0x1a72422c0690d79))) (q (q (w 0x3042ef469d8266 0x3042f348478bda 0x118c22748498bee 0x212e17582ce88c7) (w 0x5be0b784e90a49 0x14960e081bd0251 0x6b40d580410f4d 0x2136113881f0f4f)) (q (w 0xce61c783470671 0x213e2678353096d 0x2841cf485189a6 0x54c0a781aa90a7) (w 0x119c42787a090ab 0xcd61a383348f43 0x88a375c6eb096d 0x1bac25a484f83ee)))) (q (q (q (w 0xbb417b8606896b 0x1bae3a4848885db 0x50242bc45f0909 0x15fc2014859829e) (w 0x217615d873290b7 0x217e36a81ed0449 0x20c04582c300a9 0x22e162846c8107)) (q (w 0xb0e26884cf02fa 0xa9a430c1fd109e 0x5f422a42a782fa 0x219625c881690c7) (w 0x219e25c840b084d 0x22e267808b09a1 0x5f4363486983fa 0x218411d486b8356))) (q (q (w 0x12ec1c7833490c3 0xc3c1254335894e 0x6c0d743098612 0xef41e8438f802a) (w 0xd4c1e782bf0d16 0x21b60bb8462857f 0xfa2437c249062d 0x10c0c2487185d6)) (q (w 0x48c42a8873835e 0x1f1243ac153029e 0x134a3e2c2470e92 0xfca15fc4cf057e) (w 0x117c26748778e92 0x21ee182811e90f3 0xe2243ec52f0acd 0xc44125487f851e))))) (q (q (q (q (w 0x21ee180887a9103 0x9fc21c4883890e 0x1102443c15b110b 0x8c341488982d6) (w 0xa841704023804a 0x1aae355863c9117 0x19561ff86550b7d 0x189a446c27d0871)) (q (w 0x92418c488f86e2 0x223c3084891848e 0x22561b885fc9127 0x6aa44bc1bd0471) (w 0x1252021c1af0086 0x169619187a30b4a 0x22660ab8151035d 0x19022dac2450b69))) (q (q (w 0x3f244dc2450556 0xedc32c489d820e 0xfdc1ba80e08cb3 0x228639983f8913f) (w 0x228e3a4830903ad 0xb02452c4b10495 0x27c19c42c1831e 0xaf601f82bc8673)) (q (w 0x1e4a212c01d0849 0x135c393479387ba 0x132626b84c88e4f 0x1e8a453c3e106b5) (w 0xf6c3b747a387b2 0xb361ed82cc8edf 0x1e7a1d3c3dd074d 0xf74332479f87c6)))) (q (q (q (w 0x1fd613d87f48ccb 0x21c2454c3e10201 0x49c3d0487189b6 0x1cde1a687368f43) (w 0x16aa430c12710c1 0xf7434945ab848a 0x1a661f086988d27 0x2ce05980050169)) (q (w 0x212a05ac4db05e5 0xf5443842f387aa 0x212e27c873687ab 0x1e521eec3dd0fcd) (w 0x6342364795848a 0x139427d806a8fcf 0x13ee0fe823880d7 0x108e21184a10811))) (q (q (w 0xaaa438c6c10471 0x36a155c0490722 0xe6206dc003000a 0xffc20948ab8742) (w 0x10c0c68184915b 0x91423748af8356 0x22ce12884149163 0x15c45ac12b035d)) (q (w 0x22c64588436916f 0x1e9a44dc89b04d5 0x12c0c048b9808e 0x133a0c0c44f089a) (w 0xbbc30048bb896e 0x20fc23848bd8ba2 0x1e8c30748bf889e 0x1112307c6250c26)))))))) (q (q (q (q (q (q (q (w 0x91c1344625851e 0x23060be884c84d3 0x1f32461c09901b9 0x47a07dc0fb051e) (w 0xb1c02a47cd81d2 0x231e04c8224918b 0x134a464c57b0449 0x12d43e848cb876a)) (q (w 0x12406e44b588d6 0x892024c81f044e 0x1b723e8c0d910a6 0x39c07280a70152) (w 0x39e093886881cb 0x133a1bcc3ed06f1 0x84412281fd0fce 0x12da429c15b0872))) (q (q (w 0x1fae04588510fd6 0x1b1a024c3910091 0xc7445548699162 0x22c618084889157) (w 0x1e9a39ac1d10e69 0x77c10248cd81b2 0x213c42a8128919f 0x234e099860291a3)) (q (w 0x199446ac0c10bc1 0x167c0cd466581fe 0xffc30a459f8922 0x235606788d491af) (w 0x4cc44487130405 0x178a389c1df07fe 0x14a46cc5d10226 0x14e07a80f1007a)))) (q (q (q (w 0xc00b81850359 0x236e06185dc81eb 0x174246ec0f50281 0xb3a46fc10d021e) (w 0x110a470c19d0cf6 0x1352471c457050a 0x4cc317482f905e 0x239e182848891cb)) (q (w 0x209a2abc3e30aad 0xce0cf819b0066 0x822413c0c11139 0xb1c23848e983ba) (w 0x51c0fa8120858f 0x11c6034860083eb 0x20aa307c5650c1d 0xbec338482b8646))) (q (q (w 0x116444446718966 0x23b60e2823c91d7 0x3e2477c139035d 0xea42a548f18182) (w 0xa9422a43a98756 0x23ce2be84028757 0x1f7247ac0d10011 0x164422047dd80ae)) (q (w 0x23e61d183e891ef 0x1e1a47dc0cb09bd 0xc4c24347878542 0x23fe18183f891fb) (w 0xfe41fa83c50611 0x24060e3823c878b 0x16aa481c1fb00a5 0x15c07c490585f2))))) (q (q (q (q (w 0x135c17b88f8920f 0x1ec60e287b091f3 0x215a484c1f70d45 0x15a43b7490b8862) (w 0x23600b808c8edf 0x12aa486c0e107e5 0x77c29d43418682 0x14ee0fe84d08957)) (q (w 0x215e0ad885710e9 0x10b2487c53b0471 0x9ce209841704e6 0x92a216c42911cd) (w 0xb1624386bf058a 0x239a216c1d50859 0x31c47d491183aa 0x4c409684e711f7))) (q (q (w 0x8641168209045e 0x135427a85390f02 0x24560cc82089227 0x100424883410929) (w 0x139c27685130b52 0x19403084e88683 0x1bc638b86f08b53 0x121a0cdc19b0366)) (q (w 0xc4c2e0491788be 0xdf608e837c9233 0xcd2162c34d0589 0x3e204fc4a7013e) (w 0x1a2c1fa433580b6 0x1bec02386f49237 0xc2c44046fb88aa 0x22060b582188617)))) (q (q (q (w 0x133a42bc1c310ad 0xc44244491d83fa 0xedc2e04311885e 0x247e219824a8b83) (w 0x110a387c28f0e1d 0x14c40f147dd8fba 0x18f41d1861a83c7 0x34e0bd80d28747)) (q (w 0x682298c43111cd 0x89a331c1010cc6 0xb9c0434921831a 0x249603a81ae9247) (w 0x78a493c1af0bd5 0x94429f41e3811e 0x24a603a81b08a7f 0x171a495c0571151))) (q (q (w 0xbac2eb492d80b6 0x188a176c2ed0b96 0x5e4231492f89ae 0x24c6034810088c7) (w 0x18ca499c05b0bad 0x24de31b893588be 0x1de42b2838106b5 0x207a1adc65f0eb6)) (q (w 0xe060f680070306 0x60a464c8c90445 0x24841ce804b0896 0x134411284d3093e) (w 0x248640583c101ae 0x1ebe025844b0f5d 0x6723b7c76f1041 0x13cc4104939842a)))))) (q (q (q (q (q (w 0x14602880f29043 0x3ce001800501b9 0x18ca49dc1f90251 0x74c29846ef8dde) (w 0x14c636c820883a7 0x89236cc1331165 0x116430348b383ce 0x1aa4454493d8c0a)) (q (w 0x88c0ec8208927f 0x1e460b587909283 0x22b24a1c18b0251 0x4442e348ad8266) (w 0x49c04541118216 0x17a406085b8928b 0x18e22dcc5f90c7a 0x75a4a3c4db09b2))) (q (q (w 0x17b24a4c125024e 0x3042e3494b80d2 0x21240dd894d8b92 0x89428d80dc929f) (w 0xd6e1b8835a92a3 0x1de24a9c45f0ecd 0xbac1f54955908e 0x186c06785f892af)) (q (w 0x256e02d85c892b3 0x25762ef83ad0c15 0x18e631c83ad0bcd 0xfa430482eb0c6d) (w 0x24f430545b78b6e 0x45608a85e6927b 0x179e07f856910fd 0x1e0a3eac2a10fa9)))) (q (q (q (w 0x21144aa495f822e 0x1a4e02d869292ab 0x60225ac1270969 0x12941df496188be) (w 0x1872252c39b073e 0x18ca2fdc5fb019e 0xbac31c45b98b72 0x1c6e38d84408c73)) (q (w 0x1b1a400c8010115 0x258e09181d10862 0x17ba4b2c18f03ad 0x17824b3c5dd0186) (w 0x6724b4c7750c8e 0x132430c466f8cde 0xaae15c82aa8993 0xb1a462c1911189))) (q (q (w 0xf7c42141918322 0x26e04d88c6858f 0x13421e9c3d311f1 0xf8434d43df8786) (w 0xf8e1f1884487c3 0x392024c049044d 0xf6c43f40e58226 0xf7e25683de87b7)) (q (w 0x21ba1ecc3d90b49 0x9243e445a5848e 0xcde3668337068e 0x22923e4c18d0251) (w 0x210e1de84d10f8e 0x1882422c18b0305 0x35c112486f88b2 0xfcc3ec889090ff))))) (q (q (q (q (w 0xed43a98705096e 0x229622b88ca9123 0x231e1fc879906f5 0x1d2247cc74b0632) (w 0x4342e7496b8762 0x41c08685c692db 0xfd438284d092df 0xfe43f988c692e3)) (q (w 0x25ce17782c68fe7 0xfda3f9c74b0fe5 0x3043aa4975876a 0x21a643486b892ef) (w 0x17aa46cc11111b1 0x1dd42f249799202 0xbd4121497b8be6 0xbd608385e28487))) (q (q (w 0x174a4bec10d0bb1 0x3ea4bfc62d0376 0xbc412140fb8186 0x1e7e3cf85d68487) (w 0x8c611880c10435 0x6aa4c0c4b71001 0x4ac270487390e6 0x25c61e589709307)) (q (w 0xfdc11e82c109a5 0x5d409449858796 0xa841df8812930f 0x17b433085fe9027) (w 0x5fe0bf83aa9313 0x92a1d5c3c10731 0x12d44b045af8b5e 0x91415d873092c3)))) (q (q (q (w 0x18924c5c5b105ba 0x11fc11e498d87fe 0x264615086f4931f 0x264e1be884b11fd) (w 0x1fc24c2c11b1309 0x1f643a947f1876e 0x6c40a989868fb3 0x9c1414995835e)) (q (w 0xddc2d74997886a 0x1c221bac30106ea 0xd8c39545af8662 0xa6c39949998e66) (w 0xb724cdc3d70537 0x1ac44cd839506c2 0x3e21b0c3d707e6 0xd84359499d8a22))) (q (q (w 0x267e39983d686c3 0x1c9c02d81b3124d 0x162c288859901f2 0x1c642ec87690b2a) (w 0x6c31b863d0c66 0xb541b580990162 0xe5405d828505ae 0x267c1ab83030732)) (q (w 0xc0408282e705f2 0x6e35883d706c2 0x6c04cc32b01c1 0x6e35883d706c2) (w 0xfd2058c0990cad 0x2c417c899f0036 0x6e1eb86b106c2 0x134c160887108d9))))))) (q (q (q (q (q (q (w 0xcac17c83010f36 0xf5c1b0801b01c2 0x6e35786b30d62 0x1cca058c29d0e65) (w 0x2c4344873108c2 0x382058c71f06ee 0x1a8c03b40f987be 0x266c16e429d823a)) (q (w 0x21a216bc6b106ca 0xed414e86c1046a 0x12f41fc801b07ae 0xed43a887e30866) (w 0xe341b582e3002a 0x1bcc15182d704ae 0x6c1d883b30496 0x8e214ec6b107ae))) (q (q (w 0xa0a17cc1c102b2 0x265c0e082f90f3a 0xf5c1fc811d00ee 0xf5c1d883b30496) (w 0xa8c17180150036 0xb741c6836b05ba 0xa741d8824b04ae 0xecc16b86b1097a)) (q (w 0x1ac200ac01b07ae 0x5400d83d70d0a 0x73409440158d66 0xa761c682de8037) (w 0xb5e34482b90089 0x1d8200ac0150d5d 0x258217cc249065a 0x5540134361844a)))) (q (q (q (w 0x8a013c4890506 0x8e05b80b90152 0xaa2054c17b101d 0x1ca417c40b7856e) (w 0xaa600a84f682ab 0x121a15bc4c90c2d 0x135c31b42f9915e 0x1af402e85ce871b)) (q (w 0x544c480150cc2 0x54067838687af 0x10ce323856907bf 0x1d6a264c0150cbd) (w 0x47411e44d7802a 0x54099852a89ef 0xc3e18783f88a57 0x188a2a4c0150a91))) (q (q (w 0xa3c3b4458b90de 0x5434a80fc8cbf 0x7260e483108d5f 0x1f6a358c45f0f55) (w 0x19fc10f46b3848a 0x6e0e8801a8de7 0x1f92245c1cd0915 0xf7e00a83df019e)) (q (w 0x1762187c11d061d 0xddc34542ef85de 0x122e235848a8e4f 0x177a1c6c38d0c79) (w 0x30c44e4731820e 0x177a3adc0150bd2 0x1a42954769874e 0x1e7609985d28f37))))) (q (q (q (q (w 0x1fba3edc1e7130d 0x1f6c11247e381a6 0x4f403747db844e 0x179e00a85e680df) (w 0x1f8a3f2c1c311dd 0x18a2069c0d311ea 0x54498458b8b16 0x1fbe0bd80088fc7)) (q (w 0x8f411d87410e89 0x1d16099862c8e83 0x18a23cdc79b0c59 0x1722437c947125e) (w 0x542de48f580ba 0x5434a89308b7b 0x24be31581330d2b 0x21c22dbc0150b6d))) (q (q (w 0x1d72498c08b1002 0x5407e475d802a 0x40600a810081fb 0xf9a1acc01506b1) (w 0x5407f43e7802a 0x40e00a810281ff 0xe1a1c4c0150711 0x541c24387802a)) (q (w 0xfa600a83e8870b 0xd7a1aec01506b9 0x541c5435f802a 0xb3e00a82ce8717) (w 0xb4a168c01505a1 0x5435e42d3802a 0x1ade00a86b68d7b 0x1dd234dc0150d35)))) (q (q (q (w 0x542a24775802a 0x135600a84d48a8b 0x16fa2ddc0150b75 0x543c045bf802a) (w 0x1de600a87788f03 0x20121f5c01507d5 0x5432a4805802a 0x227600a889c8cab)) (q (w 0x1992470c01511c1 0x544134665802a 0x244e00a8912904f 0x1a72417c015105d) (w 0x5410e469d802a 0xd6e00a835a843b 0x19ba255c0150955 0x5407d466f802a))) (q (q (w 0x198e00a866281f7 0x25ea4a3c01512d1 0x544aa4961802a 0x255e00a895692ab) (w 0x132200ac0150cc1 0x15941ae46619042 0x229a2c2c5851043 0x234c104442b8856)) (q (w 0x25ee34b835e92d3 0xa0a4c3c25106bd 0x1772008c0190022 0x17bc2f685f50ede) (w 0x234c33b82ce8edf 0x262608086630a1a 0x5024cbc5110201 0x14fa4cdc1ad002e)))))) (q (q (q (q (q (w 0x6ba29fc2510b0a 0x1a941c3458580f2 0x2340d6499f8a12 0xc8c3b4408d8356) (w 0x17f62fe860b0bfe 0x182e07e864711b5 0x2624469828f125d 0x13cc08047698cc6)) (q (w 0x1b0a46dc19d0a5a 0x174080492f824e 0x131426180e49313 0x268616283f88987) (w 0x236a354c6a905a1 0x2442a349a380b6 0x3ac0424547867e 0x3ae16283f6810b))) (q (q (w 0x13524d2c0bb0205 0x6724d3c1030a22 0x22e23bdc2cf0ef6 0x5f438548b9800e) (w 0x265e4cb85668e17 0x1d424d4c16b0f01 0x190a13dc27b04ee 0x15cc16746438376)) (q (w 0x26ae1bd878e8ae7 0x18ca4d6c3230715 0x70c2f549af87fe 0x21f643e835e9363) (w 0x50400984250505 0xb3c4ce855a884b 0x1743548988933b 0x21c01f88c48d53)))) (q (q (q (w 0x20ec2d8403f85c2 0x26ce42786c29077 0x16c24cdc99b0355 0x77c2cf49b584f2) (w 0x19ec0d0459f8266 0x26de1da87ca8cf7 0x10aa3e3c3c70f8d 0x77c10449b983be)) (q (w 0x246e33c891a9377 0xfcc265871d0d15 0x1a2c1f78794937b 0x2ec07f49bf876a) (w 0x270e079885e9383 0x1de24e2c0570d79 0x182c2f749c78176 0x117c15f460b928e))) (q (q (w 0x27260ab8434928f 0x16ea4e5c56506bd 0x1a4081482d905a 0x171e4c485c6939b) (w 0xe2c08182cb06bd 0xe2e061889c8597 0x121a4e7c6770b7d 0x71c42649d1860a)) (q (w 0x1cec2df49d382fa 0x275621884888e77 0x275e0ba81bd1099 0x16fa00cc01904cd) (w 0x62c43842678b22 0x276611188c90317 0x7b20c7c18f1181 0xbdc1f449db8142))))) (q (q (q (q (w 0x27760c6885087d3 0x7e43f549df9366 0x278e0ba89e18116 0x6bc24482d9084d) (w 0x279e48e885093cb 0x1a2c1e1842f0dd5 0x109c13a801893d3 0x10c409d89d5035e)) (q (w 0x109c0d382e28033 0x27ae25884ce834f 0x213c36a845f0af5 0x1b04419457b923a) (w 0x1cee147873a93db 0x13524f7c1c70bd5 0xa1416749f18f16 0x27d618987ac93e7))) (q (q (w 0x6b60d688b900f1 0x191420480f306c1 0x191612289b486c3 0xd9625e83651315) (w 0x1ffe12587290ffd 0x1ffe3ff872907e9 0x16fa45cc2b905b9 0xab414b49b58d22)) (q (w 0xb364e782cc855b 0x8f411d81531285 0x13641d685489287 0x1a2c1f68282875b) (w 0x9442a1428387de 0xa5614a876a89b3 0x13441cc849f0449 0x114c3eb449f876a)))) (q (q (q (w 0xcfc071445388ce 0x252411c40ab8156 0x119e07387ea867f 0x1772133c2670889) (w 0x17da2f0c5e10f26 0x8923b5c619019e 0x73435c47d78936 0x48c35586ad08d6)) (q (w 0x84411c49cf8972 0x27e6246892e93ef 0x109a3c0c1df0f01 0x19fc118425f84be) (w 0x19fe0ef88270463 0x101c26784490445 0x125e25c84970942 0xd741af833d0651))) (q (q (w 0x1bee15086fa8943 0x1c06c87bf0d99 0xc563b183148f7f 0x23823b1c2a10c81) (w 0x16c33749fb82c2 0x8ec0fb89428cdf 0x216074808493fb 0x22a24ffc05b0d6d)) (q (w 0x13e4162497b92f6 0x28060df8128858b 0x158c26b88ab114d 0x22f431148ab8b7a) (w 0x268c2e942ed85da 0x28160be844e9407 0x281e0a786d50251 0x282608e81c5047d))))))))) (q (q (q (q (q (q (q (q (w 0x122505c01d0d89 0x88c113870701d2 0xb8416082be941b 0xaec3f346418c82) (w 0x89432082ab09a6 0x22c0d7852503f2 0x1dd2155c9d702fa 0x16c35e42318462)) (q (w 0x283e02d85d88c83 0x1a2a337c0c10cdd 0x1a1c4ba83f70fea 0xd3c26846878602) (w 0x247e48f86ea8feb 0x1f9e3f3892f08d9 0x148a508c2fb0911 0x41c4bb45238492))) (q (q (w 0xfa626d83e892ef 0x2812322c27d0c89 0xc04058418f831e 0x15ee093857a8163) (w 0x621adc10f06b5 0x91c18a40198386 0x25c608d8970862b 0x8a4f1c17d13c5)) (q (w 0x136c4ab40238226 0xc56124831489b7 0x129a4abc12713bd 0x1744bd47d78fae) (w 0x1d4477497b84a2 0x134424b809e93bf 0x16340d04497844a 0x46c1fa4a138886)))) (q (q (q (w 0x285e1e0811e942b 0x17e2177c2ef0c6d 0x1d8250cc5e90182 0x1ef418383450e5e) (w 0x15cc1c4430792ea 0x18644b986148ae7 0x8f2306c60d0b9e 0x1a3634683c31302)) (q (w 0x4a217ac10f05e9 0x15a407f472f8e0e 0x33c2f64387870e 0x5dc4cd45698bfe) (w 0x19944b380fe82ef 0x1400380788ccb 0x18842c5873a9303 0x162e43786130c02))) (q (q (w 0x8e2437c1f103c5 0x24da391c4d30e46 0x18244ce861b051e 0x9d418b499d88e6) (w 0x121424484690616 0xc5e00a85ec8617 0xbce16782f31179 0x17fa3fdc7fb059d)) (q (w 0x70c5004317862e 0xd6612883588bff 0x20d61cd8835073d 0x1ff2410c24d1041) (w 0xc521a6c34d09f2 0x1ccc18183090626 0x1b8a18ac5c31142 0x12ec45d44f98646))))) (q (q (q (q (w 0x1b8e14782ce8b87 0x15ca3fec8d512cd 0x3f22b9c28f05de 0x5ac10e48bb933e) (w 0x17417782c6917b 0x27524b3c62f0bb2 0x1c5c467499f83a2 0x20aa500c50b09de)) (q (w 0x17aa380c6df0e02 0x3cc113482b9132 0x286e0dd86369133 0x8e250ec11d03ad) (w 0x22341fc4a1f829e 0x148c3994885910a 0x94c09a84168a47 0x1e8c2b0880484a7))) (q (q (w 0x79c4a144178646 0x104a2b0c225044e 0x16b20a5c14b028e 0xffc2f943cd879a) (w 0x5ac32e4a218bea 0x1f4c13d824a9447 0x1d7e3af845484f7 0x8aa3e9c55905a5)) (q (w 0xeec32b4a258cd2 0x91c4c8832d01b6 0x10dc13f867481b7 0xfac30743bb886a) (w 0xd6c2e844358992 0x186a1adc5cd0b9e 0x1736308863b0f46 0x64615e81910899)))) (q (q (q (w 0x2a215ec565114d 0x10e2039c00300e6 0x22fa054c28102ba 0x16a4479418f831e) (w 0x183e0b586670cba 0x144c2d4852b0805 0x6dc0dc84e70242 0x144e0b588eb0c1e)) (q (w 0x26e22cbc59712a1 0x944308460f8646 0xc5608c83148caf 0x63a475c1ab0bd5) (w 0x15c4d3418f82fa 0x254638b869a91e7 0x268a19ac1090669 0x192c3bc49b98376))) (q (q (w 0x1f3c21084088c97 0x1e1c39e888b0c92 0x1f52210c2a10602 0x16443ee46fb8df6) (w 0x19d239ec5bf0d7a 0x26841fb40eb81d6 0x1f5606487788f9f 0x218c3618a0d10c1)) (q (w 0x71c0d747dd82fa 0x4ec0e189e49343 0x5f43b949e58862 0x1cde39b83f8944f) (w 0x121a358c6b1128d 0x245a4a3c7ab057e 0x13cc41346b18d62 0x28a60ba892e922f)))))) (q (q (q (q (q (w 0x135a165c3250595 0x12c3624a2b8742 0x107c171404b85ca 0x28b6244841f835e) (w 0x19e61628679100d 0x232517c1d90455 0x4344c44a3188fa 0x208641084c89467)) (q (w 0x12ca51ac0cf0205 0xc0438f89bd06a6 0x26f625c863a8967 0x1b1a51bc4bb0c75) (w 0x197a51cc1c710e2 0x13341bd465f87fe 0x1c3a1bdc45f0f6e 0x15ac2c884cf08ae))) (q (q (w 0x5ac48944cd87b6 0x76c0ee85128ad7 0x15ac297859103be 0x20b2289c4d50b7e) (w 0x1d5e0ef87810eae 0x620f9c1f309cd 0x8443f589e5097a 0x267200cc40b12ae)) (q (w 0x20417d811f01ae 0x121424486eb05ce 0x7f4256821102b6 0x8e411e8105092e) (w 0x213411080bb00ae 0x18dc17b864e8f6f 0x1ab444986270bb2 0x26aa327c5070aea)))) (q (q (q (w 0xa52489c46d048a 0x18bc1c48135051a 0x9b41af86af0c36 0xe84141868b049a) (w 0x18cc48984d31196 0x214c105864f0972 0x8440ac84ad109a 0x23043db808b03fa)) (q (w 0x1a9411c89d70c22 0x3fc28585630a12 0x15c05d823d020a 0x47435689a6851b) (w 0x2ec02b823d051a 0xf82146c4bb0f6e 0x41425d861103b2 0x89411c820b047a))) (q (q (w 0x125a146c057051a 0x53c1108129095e 0xa340d74295940e 0x8e44eb884d052a) (w 0x176402e8608851b 0x206c25782c2852b 0x71c0e081bd0252 0x108c39c428d851a)) (q (w 0x5f4111880d0082 0x22641da811e8587 0x207c3ee82c30012 0x22c406817d01d2) (w 0x21840e2828d09a2 0xb0e0e381c10252 0x218408286ad0ef1 0x71c0fc82250176))))) (q (q (q (q (w 0x108e0e081290586 0x182430d82950ae5 0x134c46583a10c66 0x71c0e284231226) (w 0x89405d84b1144e 0x70409482c303f2 0x1dcc0d281a30556 0x71c0e081290586)) (q (w 0xb0e4f484d0852b 0x224c3aa86970b99 0x184408f83111086 0x134407482c3020a) (w 0x6436a81fd0176 0x26cc0be8467047a 0x12fc14682950472 0xa361468a29051a))) (q (q (w 0xa56497812713b9 0xb0e30c89b90b9d 0x16c0cf84b911c9 0x3f428685d90d22) (w 0x24c426581930366 0xa3405d85eb023a 0x207c4c280dd007a 0xf614a818b044e)) (q (w 0x21c206ec1270e8d 0x64e09184d312ca 0x4740c981050079 0x114a01ec28d01ba) (w 0xed4074803d0092 0x88c06e811d0326 0xa54146818b044e 0x1f340c9403d93da)))) (q (q (q (w 0xa3411c88330396 0x62c11380dd007a 0x26cc19f403d8d82 0x1b4434d40498d86) (w 0x283c47286b68317 0x13bc10582068327 0x25fc28582390266 0x283c0c981010366)) (q (w 0xa343a081050bd6 0x58427789408327 0x4cc08086630a16 0x4143178a0f033f) (w 0x1d1a14ac28d0bd6 0x64c14a823b0af6 0x125c25f4193851a 0x8ec3a381fd03ee))) (q (q (w 0x64e0c9811d052b 0xcfe1d084d70c4d 0x108e25781e7092d 0x12fc24d833f09a1) (w 0x1ab414a81051126 0xa54082864b0326 0x4a219fc1930d5a 0x244411c815b0af6)) (q (w 0xf414685d903aa 0x67a19fc609067e 0x41419f862f00b6 0x67e14682950bd6) (w 0xd742b385110fc5 0x4140cf862f04a2 0x64c44982950bd6 0x23220c9c28d0c22))))))) (q (q (q (q (q (q (w 0x934433419f93c2 0x81429b856506ba 0xa5648588c903b2 0x2324045849b08cd) (w 0x11244108426867f 0xcfc25c89b313ce 0x53c0ad82950d5a 0xcfe0e782390416)) (q (w 0x1cba229c44b1419 0x2ec35a82251456 0x79441a44978ef2 0xf40948423044a) (w 0x1ab44498497138e 0x1ed41e84497807a 0x133c4f582b903f2 0x67c24b845309a6))) (q (q (w 0x224c19f81290846 0x18441468193020a 0xf4608e8117007a 0xf440ea857b0471) (w 0x474449833f0252 0x64c01e828d0c22 0x1764349861a867f 0x184408f85eb1242)) (q (w 0x224c19f8105051a 0xa521e8c4230c76 0x10c411c820b029e 0x18441e8812903a2) (w 0x224c0c9803d051a 0x21e425989be852b 0xa5425c837b0f66 0xed441d437b8326)))) (q (q (q (w 0x108e28888a887a3 0xd7c229c3230c35 0xa0c0098026892f 0x93443383ef0d16) (w 0x21042118567092e 0xfbc267847d07a2 0x1cbc0fc8379076a 0x1844092857b0472)) (q (w 0x18ec2f5833f020a 0xa540c984b90f8e 0xa3401e837b1192 0x12e41bd88c90702) (w 0x4e0c9803d051a 0xa340cf84b90325 0x125a013c03d0026 0x1124213824d132e))) (q (q (w 0x75c0a6815710a2 0x25440a6c63b1292 0x88424f8a0f0092 0x76401384b90092) (w 0x4140c9803d0c22 0xa342f58013067e 0x1261d088ba804f 0x223416183f30646)) (q (w 0x4ac213888702b6 0x82c4f382070892 0x934507814d0472 0x17ac009833f092e) (w 0x12e431d822302c2 0x64c146803d1192 0x1d54285856309de 0x184401382250176))))) (q (q (q (q (w 0x112c31f414d820a 0x1d4c46588910962 0x88c25c814d076a 0xf414680271192) (w 0x9e009833f0326 0x17ac356864106b5 0x9c1468013020a 0x9c08f8921067e)) (q (w 0x189a009c28d067e 0x1d54283857507ce 0x23cc042402785ea 0x2ec21380a9111a) (w 0x6cc41785ea807b 0x97c1e74085847a 0x4ac01e841b0012 0x1ab401380d1010a))) (q (q (w 0x54c0c986111126 0x2ec2bd874102c2 0x8f414688450892 0x247442786d5008e) (w 0x1d1c0fe84d10742 0x1d3a013c0130476 0x1a2c213830f04b2 0x1d040c980f3027e)) (q (w 0x1b5402388450892 0x13441e5891d109e 0x54c44281fd0ea6 0x8ec3a3857b047a) (w 0x4e013828d0026 0x9e04e849b1045 0x1de435e80c112b5 0x176201ec6bd125a)))) (q (q (q (w 0xc1c48d40859346 0x1bba04ec3b50d0e 0x37409440a9832a 0x8f44d981e702a6) (w 0x58405482230476 0x88c013822681bb 0x17e40b0838d1262 0x2a2013c63302d6)) (q (w 0x374082805b0316 0x206c3768128827f 0x9c054883302c2 0x18bc1ff8272829b) (w 0xc9c372415391ca 0x5b405380bd012a 0x6cc35b81310402 0x18ec0a9840d0472))) (q (q (w 0x1aac08d85e9029a 0x404285858108e6 0x82c06e810500b6 0x8342768589004e) (w 0x4fc107863302ca 0xf943e6872e812b 0x89c11c84dd03a2 0x58404a84c10446)) (q (w 0x20cc03e847301ba 0x13fc01380a90416 0x83c3198165041a 0x7542ec4095827e) (w 0x13bc102820b0472 0x76405d80fd0a16 0x2540828223044e 0x58406e80270152)))))) (q (q (q (q (q (w 0x4140d988da804f 0x15c1718840812b 0x7545078094814f 0x8ec0fb8128812b) (w 0x7440e68027012a 0x2a60828084812b 0x176205ec0950719 0x46c08e85e90cde)) (q (w 0x42433740dd820a 0x41408e80848213 0x7e40d98747010b 0x2f404a80271002) (w 0xe0204ac0950d5a 0x2f60fb81eb12ae 0x122443d83cd05f5 0x1a4304821102b6))) (q (q (w 0x2f425d861107c2 0x8f408281d9032a 0x25411c81f70416 0x16c34d40bd8d5a) (w 0x82c09fc1050bb2 0x8f411c80bd023a 0x4fa05ec09503b2 0x82c355813f823a)) (q (w 0x2540ec823d0472 0x82c2ce4095817a 0x25bc08040bd8ffa 0x54e1da8398829b) (w 0x16e2075c30101d5 0x404284867d1192 0x47436085d900b6 0x8f411c81050236)))) (q (q (q (w 0x55e3558095032a 0x23220b2c30105c1 0x55c0e68095032a 0xeec3b883f682db) (w 0x944374418b8602 0xa3c31282d307fe 0xb9c16386108327 0xfe20cfc3f70f86)) (q (w 0x25ac39487650f72 0x17c0c9861b033e 0x1c442ac818b0c12 0x18bc32e85270a5a) (w 0x1aac0d980a903a2 0x7542ec81cd004e 0xf6a0c5c63302ae 0x1ca4403861b11aa))) (q (q (w 0x1d2c3ff41938742 0x64c3e18a350c36 0x149c29686a509e6 0x2a4164805f033a) (w 0x7542ec80270366 0x5b42fc863302ae 0x5b6355818b0f8a 0x92c39482d70e95)) (q (w 0x1824180879907ee 0x2a40c587c502da 0x1aac0ab81b303aa 0xc7443e4157804e) (w 0x6cc50188170cba 0x9e430884cb0cda 0x93412b87a904b6 0x16c4082811d07a2))))) (q (q (q (q (w 0xed404a80270d0e 0x55c1e3868b0786 0x6cc4f488d282db 0x41442088db0cc6) (w 0x62e345891b061e 0x6cc0ea81090b95 0x1c9c00985ed058a 0x9c0b685df0316)) (q (w 0x4260ab86a70796 0xd3c13b80a711b5 0x6cc23484d10e66 0x1c7c45881050906) (w 0x9c343830106fa 0x29e084860902ae 0x1fd438f84bd06e9 0x29c304871f04fe))) (q (q (w 0x1342053c1570212 0x11a4094824b0962 0x102c0d3410988d6 0x10bc12c87f70912) (w 0x134c23581090252 0xffc31d416d933e 0x4a422b87f70882 0x62e0e881cd09a6)) (q (w 0x115c20a854f1425 0x62c24484870852 0x149c29487110b02 0x5b431781330342) (w 0x18240ab8633004e 0x18ec1ff871a82db 0x68429387110b5a 0x18cc013862f0266)))) (q (q (q (w 0x62e0ab85d900b6 0x109c0af82650051 0x14c41f0812b0416 0x4c2fc81df11be) (w 0x11ec08484bd0c22 0x18ec20584d30582 0xbec0c582ff004e 0x55c2ec805b02da)) (q (w 0x62c25c80a70c12 0x176402d816d05f6 0x42426940298c12 0x55c0ea890e82bf) (w 0x15c01f416d8052 0x8fc3ef81050cc6 0x56c0ae862f0266 0x11ac0b6812903a6))) (q (q (w 0x75448889d1060a 0x18240ab80270052 0x176421688ac8053 0x14d43c5805b0b0e) (w 0x2f20b6c1df0266 0x8e408281171086 0x2f60ea87830622 0x16c4d187a50d35)) (q (w 0x184405e85d911be 0x77c0b6862f097a 0x9c0ca88c90bf2 0x4a43048633012a) (w 0x55c053848d096a 0x9640d38488817b 0xee41de82fb085e 0x62e25a88c882db)))))))) (q (q (q (q (q (q (q (w 0x66a0c9c4bb0025 0x229c2b3852f0a72 0x12bc0998817063a 0x4a431786111126) (w 0x9c4e784b90976 0x18ec0538157012a 0xd1c50840bd817a 0x132c11c881702b6)) (q (w 0xd1c40b419b83a2 0x66c24382fb06a6 0x66e0e884bb0972 0x186a0cfc1d1128d) (w 0x5b430888930c1e 0x17e4389862f097a 0x115c11c88c90416 0x7440918633033e))) (q (q (w 0x2f40cd840b0c76 0x55c05386090052 0x2142014c195012a 0x82c34a40a7891a) (w 0x74411e8239020a 0xa43b3862f0266 0xc744498358817b 0x1b643b682c682db)) (q (w 0x16042ac84bb0c22 0x1a40d085290a5a 0x4cc0e88029004e 0x66c25c862e8337) (w 0x67e3fd84428337 0x219a0d3c24d084d 0x26941ce41d3943e 0x156c26885110692)))) (q (q (q (w 0x93418582d10772 0x11020ebc1d10592 0x4cc1ff81a10b1a 0xa3c0eb861a83cf) (w 0x74c173819f050a 0x79c317843113aa 0x115c0cd863b00d2 0xa401381d1017a)) (q (w 0x42205ec1570c66 0x1b5a0cdc2bf077a 0x8e42fc820b03be 0x219c25e812b0026) (w 0x66c13a81e70c5e 0xb9c0cf828f0c36 0x2f43198029004e 0x19ec16341d382ae))) (q (q (w 0x184425c862f0266 0xb040e9863b0976 0x74e014802705ce 0x4c09589bb0bf1) (w 0x79c31784bd084e 0x12bc277863b0816 0x7340ce81290a52 0x74c26789470366)) (q (w 0xa3c30d819b04ea 0xa401382e7033e 0x9f40ab80bd0c66 0x67c147861b0336) (w 0x18cc014802705ce 0x129a0cdc157017a 0x122c09484af02da 0x12ec30886d90852))))) (q (q (q (q (w 0x18ec29485630b02 0x18bc09981e70342 0xa404a8027080e 0x66c0ab80bd0c66) (w 0x1f2c1e0814c82db 0xa3c25e861b0972 0x14b438884f30886 0x1eb40d9819d0a4e)) (q (w 0x914123842f0912 0x18cc01482c9004e 0x67e0b6819b02ae 0x18441d083230709) (w 0x6cc24384bd0212 0x164c297856d033a 0x42614784430b2a 0x42430d83bd02bd))) (q (q (w 0x55c3198029004e 0x66c0b6819f017a 0xe12084c16d137a 0x18ec26983a109f2) (w 0x1fe4421861b051e 0x73409486330e3a 0x23242cf85f882bf 0x18bc1ff84cf0952)) (q (w 0x18cc04a819502be 0x6cc0ce85270d4a 0x4a43fc863b004e 0x1a40848457039a) (w 0x57e0ab80bd0052 0x12440ef88c90bf1 0x238421e84cf0952 0x1fe431d815f05ce)))) (q (q (q (w 0x67409485270dbe 0x9c0ca81b3039a 0x42422b8633012a 0x55c01480bd00d2) (w 0x133c27d812882bf 0x4a20b6c48d096a 0x67e3fc819b93da 0x115c0af816d0c76)) (q (w 0x55c05e80690212 0x25bc46d40bd8052 0x4a43fb83cb1082 0x67c23581b303aa) (w 0x9c01482c9017a 0xf7c367410982ae 0x41403486630ede 0x219418e89e9047a))) (q (q (w 0xe841e584bb0026 0x9c25787f70ea6 0x2f401482c9012a 0x42608489f702ae) (w 0x24da0afc90f02ad 0x55c23980cf099a 0x79a0b6c61b0052 0x23242fa85f31296)) (q (w 0xed426589e902da 0x9c0ca815f0742 0x115c01482c9012a 0x27dc05e815708d6) (w 0x55a0afc1090c76 0x25b43f1416d926a 0x1c44279816d0e1e 0x21040ce85270a5a)))))) (q (q (q (q (q (w 0x115c01482c9004e 0x5b60af81d50366 0xfcc39984b1136d 0x20a20cfc3b50ea6) (w 0x17bc2e4828f00be 0x4a40cf816d0bea 0x6cc0ea82c11192 0x115c235846902be)) (q (w 0x55c04a8027032a 0x42405e80290592 0x57e08e878280bf 0x67429684f30cc9) (w 0x8e408281b31082 0xed425b891d0476 0x134c40484cf130a 0x57c01482c9004e))) (q (q (w 0x2540ab818b017a 0x17e084805f032a 0x1b3a084c1050cc5 0xd2438188670ed2) (w 0xb442688285049a 0xb9c18683ef059e 0x4ac16484890dd6 0x19dc10580270212)) (q (w 0x8e40ad814d0a1a 0x46c08e81d100d2 0x55c02f8789020a 0x18ea014c029017a) (w 0x1b6c10c405f82aa 0x1e740dd8744817b 0x8e2084c1a1033a 0x4a40fe823b143a)))) (q (q (q (w 0x73c507414d8d5a 0x87c48b853c82ab 0x280432341578182 0x62e37988f082db) (w 0x474105894f0d5d 0x6cc11e8239020a 0x1e5c103419f8d5a 0xa4356802701ba)) (q (w 0x67c32e852909de 0x12e44c2862f0266 0x64c2fc86ad004e 0x251206ec63b0052) (w 0x77c0c5419f895e 0x62e2f485f91432 0x15c03489930c11 0xcd42ec811d0206))) (q (q (w 0x286410f853d09e6 0x17e40ef86ad004e 0x9e01485e901ba 0x65404a81231192) (w 0xa4356812512e2 0x1a320e9c0dd091a 0x1ab411d814d03fa 0x12340ca823d1002)) (q (w 0x37601481d301ba 0x37408d89d9004d 0xa404a81950d5a 0x268a013c029071a) (w 0x7dc11c4029821a 0x18f41d385e8812b 0xa42ec40dd8646 0xe34014c1b303aa))))) (q (q (q (q (w 0x75e0b0823d03a7 0x17640f3c10d13fd 0x7ae0d9838d03aa 0x1c5c10341f9847a) (w 0x7ac080850b09de 0x41408e85d900b6 0x286c0f341eb83f2 0x47435881f98bb2)) (q (w 0x1aba100c027046e 0xf2c06785e9020e 0x7f43a984d10c36 0x1aba100c2010416) (w 0x8f410580bb020a 0x8042fc82390daa 0x10bc3d483608403 0x24ec3a487bb0f2a))) (q (q (w 0x83e1da83cb0d16 0x21e40ea87f91012 0x49c0ca845f0f66 0x9160f58201004e) (w 0x129c29b831d0579 0x8ec10581f7040e 0x14fc30442478c22 0x91c1fe84470f1a)) (q (w 0x12bc3fc84b90c5e 0x4c2fc84170c76 0xc3c450836d0c22 0x1a2c30d88a30bd2) (w 0xf1c1da83c30796 0x47401381270742 0x8040ca82451292 0x1ccc1a7424783d6)))) (q (q (q (w 0xfd43ac874d09a2 0x9144a4811d048e 0x7ae0f58201032a 0x1fe4404815f041d) (w 0x65422f87b310f2 0x17e20afc027024e 0x8060ec81df0446 0x1f3a107c1d511f9)) (q (w 0x1f3a122c1d50626 0x231a123c47b08fa 0x8f423f83f904ee 0x39212cc427097a) (w 0x12442f480bb098a 0x141436f83b7073e 0xc7429b85330c36 0x804215820507b2))) (q (q (w 0x1eb41b686110bb2 0x18f41fb83f91142 0x1e5c4c783f70742 0x4ac12c83fd088e) (w 0x4cc3178131025a 0x9c230815f03d6 0xa14126855681cb 0x12441fe8455084e)) (q (w 0x186c21086090986 0x80437280bb01ba 0x140c35286df044e 0x40433f85090bf2) (w 0x47408d85d90bd2 0x4ac0ca80e5020a 0x18bc098812d004e 0x57c31e81eb0266))))))) (q (q (q (q (q (q (w 0x27d442040e5891a 0x21412c844702ca 0x39402b8199032e 0x4cc31780270256) (w 0x26cc11c408583d6 0x46c2f4867f0bf2 0x18f4042847d048e 0x8a042c48d02be)) (q (w 0xa2c190854b06e6 0x13a424786090072 0x78426184210dba 0x37409f80bb0c36) (w 0x1004372820b0daa 0x1a9436f85010472 0x142c2fc857f0a06 0x19fc27681210a12))) (q (q (w 0x6cc0cb81b50202 0x46c05485d90bd2 0x10ec0ca8105023a 0x4c409681ef004e) (w 0x8e246863d0266 0x1124011824704b1 0x9c095808502c2 0x57c0f581330c5e)) (q (w 0x7ac099862f137a 0x8f424088c68073 0x113c25e81610046 0x18bc21784b90c76) (w 0x17a2011c0270266 0x18f4082811b0462 0x18bc20c8022810b 0x24410d40238266)))) (q (q (q (w 0x5a4262812109d2 0x67424a849102c6 0x155429784f50dbe 0x75c22840a98ab6) (w 0xff405482cf050a 0x18ec2fc81df004e 0x17e40ef80850302 0x18f4098812d03de)) (q (w 0x4cc31784b90c76 0x12140d98195024e 0xc04420860905ce 0x7ac0af80230906) (w 0x2160138039041e 0x1134227828513f5 0x3760b081d28153 0x8ec1678105127d))) (q (q (w 0x37422889b3050a 0x182442080850dca 0x121424182e70602 0xe425c820f0046) (w 0x9c0af81330c5e 0x12f4009402383d6 0x15bc288875a8073 0xf2c19185e9100a)) (q (w 0x18ec308861b0742 0x12e425e875309a2 0x17e40938195029a 0x7ac099862f0072) (w 0x1762011c023071a 0x72c082813313fe 0x8e43a3862f0366 0x84409487a10972))))) (q (q (q (q (w 0x66a042c0270046 0x8e042838d0046 0x58433b89f308a1 0x4344c486630a1a) (w 0x18bc2ec82e70266 0x83c24386091082 0x74401387350ece 0x5ca042c023071a)) (q (w 0x8340da803703be 0x1a540f386630412 0x142c27780270876 0x4743e740dd8202) (w 0x28042fc40e58626 0x4ac21384490d86 0xb3c31d824d01ba 0xc0430484b90d52))) (q (q (w 0x4944ea843105ce 0x143433b80850286 0x176402d810d0202 0x8c1c681d101ca) (w 0x1bc43174085804e 0x40428584ef010a 0x3942ec810d00b6 0x2161c6802303a2)) (q (w 0xc8c1c383a10e01 0x18ec448861b019e 0x12f430884b901bb 0x49408681010a12) (w 0x1f401c89530bf2 0x9c011808500b6 0x1f427b85d880fb 0x25dc06e850880fb)))) (q (q (q (w 0x25c408286110bd2 0x12e43a084bd02aa 0x4940ca807d039e 0x2144a980390bf2) (w 0x1d1a03ec0270046 0x7e206ec023024a 0x18bc09980dd023a 0x744358407d80fa)) (q (w 0x9c011808500fa 0x1f60348a348047 0x33c19180490e01 0x1ac2024c6470a12) (w 0xae422881610052 0x134c43c83530496 0x8c35586ad08be 0x19dc3bd4029804e))) (q (q (w 0x6cc2d385a30a5e 0x1824034871d05ce 0xd4c014842f0ce2 0x73409487f909a6) (w 0x254c43c845f0d62 0x8c35686ab004e 0x77c01c85f8810b 0x18ec43c84a90922)) (q (w 0x1ac40e681290ff2 0x9c355845f12a6 0x21604280230d5a 0x1a404283fd0151) (w 0x1c7433882e70c12 0x4a43fc8029085e 0x21e40d981cd06a6 0x117c4a984d30d62)))))) (q (q (q (q (q (w 0x8c35680270d56 0xe441c4861a8053 0x149c11286a50176 0x74432e893b0302) (w 0x21e41d081b3039a 0x117c0ca84d30d62 0x1bf40b080290c5e 0x1aac3568673050a)) (q (w 0x6a042c0270046 0x21420486b10ff2 0x1ab4355845f0052 0x251a011c0270046) (w 0x8c2f586ad038e 0x17e4307863a804f 0x1844009889310ca 0x1142f386088053))) (q (q (w 0x17ac0e3808700ae 0x22d2022c6330046 0x15435780450102 0xac112851b0176) (w 0x18ec0b6806f0bf2 0x186c01484bb023e 0x92c1de83cf068e 0x8f4082820b0d62)) (q (w 0x7f44848469038e 0x17ac23581290d46 0x9c1d086ad0046 0x89428c85f88053) (w 0x186c359828f01d2 0x1ac4319823d020a 0x8c2f58909038e 0x182450b83a10d5a)))) (q (q (q (w 0x724217848905fe 0x4a40e3823d0052 0x8c2f5802708d6 0x1a8c0fe84d10d5a) (w 0x17ac013846b0252 0x22ba014c6ad0046 0xae01185eb11ba 0x5041c7801d06d5)) (q (w 0x7601185eb038e 0x144400e89071341 0xb141ff84410b2a 0x134431d80bb0672) (w 0xac1468193044a 0xa4317899b02c2 0x1a8c094890903fa 0x1ac4319823d020a))) (q (q (w 0x115c01185eb038e 0xa6356802708d6 0xdac33682d90b49 0x894002809b13b6) (w 0x1a8c16287cd10be 0x12240408193051a 0x8c2f581c7047a 0x894340811e808b)) (q (w 0x12442d281d9124a 0x11426884a9096e 0xffc220858f0b42 0x18ec00c80810c5e) (w 0x64c2448161132a 0x215c0ad8855029e 0x9c22b8029024a 0x1a8c11e86b10c66))))) (q (q (q (q (w 0x8c2f586ad038e 0x1e44c089c28033 0xfcc3f383010ec2 0x1c1435084990492) (w 0x64c4ca8043096e 0x134c11e811b023a 0x13440fe89f7029e 0x8c2f582390032)) (q (w 0x24944b38608804f 0x2cc05780a30012 0x12ec25680df0c22 0x76433b83950972) (w 0x143422584990c76 0x134402b818b02ae 0x10c0b0877509a6 0x21542fc85e9035e))) (q (q (w 0x27dc42b8875029e 0x46c08e81050472 0x6401185eb047a 0x9e11c853b004e) (w 0x11c07986450b09 0x1b544278437003a 0x56c14684bd0b2e 0x760fb80230bd6)) (q (w 0x7417c841d0055 0x1224243815b0252 0x1b0408d811d0d62 0x8f41f783ed0472) (w 0x9c1da80230bd6 0x1f043fc401d8032 0x44004402983fa 0x27dc057815b0146)))) (q (q (q (w 0x614059868b0052 0x6bc02181ab0976 0xfbc1e183ed0d82 0x4ac1d088bb063a) (w 0x76408280c30d5e 0x17e40ef863b01be 0xe2c28584ef040a 0x17a401383b50c36)) (q (w 0x8f411c820b0236 0x4600c80230bd6 0x5f4073846d0b85 0x764008828d0446) (w 0xe2c28584ef040a 0xed400e85e90c36 0x1b0401383c3078e 0x8e411e820b0236))) (q (q (w 0x4600c80230bd6 0x1c4430d88a50881 0xbbc02e850901f6 0xaac05d8609113a) (w 0x5840d281a3044a 0x18cc3b9893b07fe 0x18ec20487dd1002 0x18bc0e285d90976)) (q (w 0x17a4082828d097a 0x70409488610236 0x440e38019037a 0x186a00ec0230bd6) (w 0xd5c02489131196 0x142436f84910e32 0x18ec08981df104e 0x67c2f484a90962)))))))))) (q (q (q (w 0x17644c288010c66 0x6f40e08129038a 0x440e3801d0bf2 0x9e00c80230bd6) (w 0xbc23b80ab0485 0xd040b884570822 0xff40a38121089e 0x8241028161030e)) (q (w 0x87c38684910926 0x19f436f84ef09e2 0x142c28686370a06 0x17a450c88270a12) (w 0x18ec082811b03be 0x12a40fe84af0476 0x7142ec81b30982 0x6f40e0812903de))) (w 0x71c00e85f90032 0x10ec01185eb0022 0x2b804e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,16979984513),(9,16980295867),(10,70374851567648),(12,16980377729),(13,16174710961),(14,16980074625),(17,1056815),(19,16980459649),(20,626471110792859580103531053227),(21,16980549761),(25,6125438744705404038538038238920710),(28,16980435131),(30,6862891436135250518048),(31,586846450401634976841080094856),(36,9334570465287798743072),(37,8634058125027579355278),(40,8117346603139205382289),(41,66498447125093785481150608),(47,70730462468694406227099762),(53,23575750664013640577925126),(57,1035941726299480203),(62,1288079526509109295),(65,435806883542358030672054009992),(68,8597119583838905966732),(69,1139544862251368620),(70,1049465168827113642),(74,12148170928),(76,8302021239699354034383),(78,1139543211977171104),(79,9003105606939358675099),(83,139104060080243),(88,8892389113150259781839),(89,1753239),(90,13577312604388663763017),(91,1053957225595887754),(94,777444480735427014248030617606),(105,1094477525533565062),(109,601709891565230457882338771079),(111,119859250954395),(112,123709286916303),(117,1085491219147391136),(122,70729023428980979902242951),(124,1139544311488717007),(126,19193397274),(127,157232310468622),(128,19193397262),(129,19193348110),(132,91282754853966965561966606),(136,85771571437601),(138,1080949679992872993),(144,222104838832168),(165,1612345298024603689),(169,1139534415481421978),(178,1085491219147604110),(183,17531121683048928624328710),(184,32038452888361113923944458),(187,8671005639326553186472),(191,1058470171944280203),(199,9298240006267967332527),(200,76171182131347187381174413),(211,1044962122310926407),(214,62266173752290751940788358),(241,34456525915544701768908806),(244,133603213394067),(249,1747430194349965352),(250,1819518574713471015),(270,576493741612023834),(277,1058448728716075162),(278,1414199006430928938),(288,12027736546106740891654),(290,132506251952273),(291,1085497817962389664),(297,1612345298024849415),(307,576519582752784426),(308,1035945026109628550),(317,1058466323519627468),(323,27506161805062804009533446),(332,32039412254177976394006534),(333,8302021240799134081227),(334,66801232157986431163744398),(335,1085496717980950733),(339,71032730812578761746538634),(340,3383424),(341,626470203065373612714256285838),(342,12175256457150223441930),(346,1630361895557636173),(347,940906974040123966614305194044),(354,132505983983792),(357,856757880895007686586643202067),(358,38689574294820702671994959),(359,1504246261309063182),(374,1080987069696835665),(375,131951059673167),(377,827011653689239581708784320526),(378,15033663521),(380,72846414644858892733243558),(381,132505379938511),(388,123709286916241),(391,123709555286161),(394,123709487816849),(395,8043708259923774783520),(397,594278926635913260167079264398),(411,599233709255209296722970951818),(412,133055739748507),(422,1085495068377948360),(430,188022394642502),(431,188022327492678),(434,72846414689911934054695119),(446,123709823770769),(454,16913399937),(455,96768768532615),(457,1058466873409667279),(465,138553095626845),(468,1837537373954220104),(469,1139531116342124698),(470,563003285104230429),(477,8597218689971897303200),(479,9298240006267967611082),(482,1013428674152865937),(489,106390084321065885076029457),(490,12987016787981905813536),(491,65894058065304362475282464),(494,414381198463688718),(497,70374046162976),(500,12987016787981905428497),(501,576514084523606048),(527,8597119600882410184846),(530,70126184012814280738275495),(534,132505043869801),(537,414381199000559648),(538,599230686903766729117231874080),(553,119854485659731),(561,1085496717980688557),(563,9335142504363957100716),(568,1008919572671488015),(587,1540350927046369350),(590,102816082509963),(592,103375628089504463476801554),(594,623995230898868868974619549850),(597,576523978249035802),(602,139104463233197),(612,3506304),(618,3539072),(619,576514084792107040),(620,576517383058546767),(621,508960090113040416),(623,213856219643910),(624,8633913992245169733770),(625,216055242899462),(626,218254266155014),(627,213308745809960),(628,222652312666118),(629,224851335921670),(631,3449143),(632,3481969),(633,3514655),(634,3547451),(638,3481873),(640,3449113),(641,3416349),(647,213310893555784),(648,3547423),(649,4722929494952654626863),(650,224854087524358),(651,3318087),(652,414381198463688736),(656,563003285842886688),(657,8892389116998886039767),(658,12081045679),(661,576517380306714638),(663,3547439),(668,3547447),(669,139102986379445),(673,70374650470470),(674,8590393394),(675,28110587807869520008265734),(676,576514084792041504),(684,3514703),(688,133603213443226),(689,3449175),(690,3514711),(692,981897980947316763),(693,4722929491650898444335),(694,3514715),(699,3514721),(700,76171219020333936612565192),(704,3449191),(705,3481959),(709,623994323983093688972834766890),(712,3481963),(717,1040445877024571527),(720,3449203),(724,222654258888719),(725,8486488679886492393677),(727,990912328974688403),(728,8634058125577939419334),(730,9298244509316563935374),(731,8855364967279077589024),(732,11585690314051039756335),(733,3408000),(734,3440768),(735,3473536),(736,1013430326641533073),(738,186368428949510),(739,10552240250873872384028),(752,104580127014836859749089308),(765,1135026965348057115),(766,856730677555863171585989828686),(767,132503232192687),(773,1288149352678916128),(774,6774919088359793276237139554197518),(786,13355924648408021327914),(796,76171181775491893016797263),(799,8929215044004330766538),(801,1360149213027319825),(803,157236270161952),(804,783720353071489158),(806,1008908577555570715),(808,1035947773545725979),(809,8855473062466563088465),(810,4722884455657577693222),(811,117654657032263),(812,1013430323420307610),(813,1058448728514674830),(814,1360143715536330794),(815,896306371617738378730550288463),(816,576510782230208526),(819,11142315338119512449038),(820,1094477525801844870),(821,1013423728900579470),(826,1085491219751624864),(827,3481935),(828,8892344074952009580701),(830,3416379),(833,3099395317540793450536),(834,1013431426891784399),(836,1040449725382910154),(837,139103322218696),(839,1139531116141191322),(840,3481903),(844,396364600662294542),(845,30789681283086),(846,576517380373864462),(847,11745468576),(849,16174743727),(852,360331405596819473),(853,16913268865),(855,30788875976730),(856,139104396075184),(860,1085497268004847784),(861,1035930179346415643),(862,8590196750),(863,132505715417264),(864,1515693),(865,133053457793194),(866,8634058125027579117706),(867,9298244509318241452204),(868,76171219020309195453202601),(869,968388282986643591),(870,8634062630277010899082),(871,1035947767102824487),(873,113812742193233),(874,102816753819802),(877,2176945508470663233542),(880,11142315338119445266446),(881,12322906976431257542670),(883,1630414672786972770),(884,933974),(886,16174743721),(890,986402131404865678),(891,129207784136843),(892,1058466322848465038),(893,8670987648569691291822),(895,1058448728581857422),(899,139102986346675),(900,990912328639144083),(901,1058448728514699406),(904,3416427),(906,1085481323139809415),(912,1058466323049865370),(913,111230510447940262788210768),(914,1094495120404332698),(916,123709890977992),(917,1058469622188753101),(918,121510599155912),(920,113260167282721),(921,123709622509772),(922,1085497267669557417),(923,8302030243050049241230),(925,4722852930459380867114),(926,62871780148527365951406112),(927,12349341745),(929,20334444582),(930,1080990361922691111),(931,1474720),(932,132506252378321),(933,123709421101216),(934,123709823721632),(936,1058466322915647686),(937,139104597319899),(938,157236001505306),(939,66499000329233421088284714),(941,19194413147),(942,576511335945879578),(943,129207046324394),(945,1058466322848489614),(946,1135037413930541228),(949,1080983769819512859),(952,9298244509318241820880),(954,157234122457117),(955,76171182131347190535807180),(956,8590196762),(958,990912328639324365),(959,96768365953161),(960,576523978181787674),(961,16174547089),(962,11812470841),(963,8892389113150192607367),(966,8486479672687237652682),(967,130307229155533),(968,11585037213481465954351),(969,1558296054712582203),(971,1310777),(973,72544035255673987132678186),(974,1035907082286850064),(975,86447051188181290870636570),(977,1540294300586934359),(978,466993),(979,792729753094414482),(981,132506990485680),(982,132506722107537),(983,130305953980587),(984,11745337489),(990,1085491220020101280),(991,1053962723153895571),(993,1085491220020125856),(995,139104395993293),(996,130304208887976),(999,1085491219214500000),(1000,120410080764051),(1001,1932087675817869326),(1002,70374851346451),(1003,8966135548799899549850),(1004,9335110970919221895375),(1005,1094477525533655194),(1008,1094495119531794579),(1009,157235464757280),(1010,1085463728806281351),(1012,1049465718582927530),(1013,9335142504363957059756),(1014,936862535436583047),(1015,842269349062525062),(1016,123709756670109),(1017,70730462464191356489818272),(1022,119859250954267),(1025,1507377),(1027,123709890822301),(1029,120409073991837),(1030,129205167055002),(1031,1035924132972314758),(1032,896312544523829383),(1033,76171182131347190535807123),(1034,1441825),(1036,8302025744398694383776),(1037,133603213615274),(1038,15637995688),(1039,12550750355),(1041,134706416214162),(1042,98416425255046),(1043,19193618461),(1045,128104447197230),(1046,576524531696025650),(1047,576487143736950822),(1048,1396179110363332646),(1049,16174743725),(1051,1035951066040360999),(1052,8302030247448095752349),(1054,1049465171377447046),(1055,129207784546474),(1056,113259361722383),(1057,1139543211574362293),(1058,1053939631262097546),(1059,927843788289327131),(1060,1080966175620202523),(1061,121510599188622),(1062,102816149790890),(1068,126456253702278),(1069,224308023312483),(1070,1067476821309317323),(1072,9335133468024087371936),(1073,1058470170803527855),(1075,1053969871657287846),(1076,76171219020333934464827560),(1077,623994626140594960057253593254),(1078,1085496717980590253),(1079,34456525938062699905761286),(1081,8633913992795529773222),(1083,1085491220020134100),(1087,120409074057373),(1088,11585037196439035723823),(1089,8892393606851329269916),(1090,1080992018774425760),(1092,13355929156955920621615),(1093,1058466322915647630),(1094,131957033410728),(1095,15033114711),(1097,15034138713),(1098,963883576465236046),(1099,12349464749),(1101,4746653365566915461945481910894726),(1103,8302025744398761451680),(1104,1013428127618662560),(1107,188022394642514),(1108,157236001505294),(1109,66194370797589734380724256),(1111,8744810635517526139046),(1112,1085495068646301872),(1113,133603213615258),(1115,96768767614991),(1116,995409880751382726),(1118,4722848401019082498074),(1119,9298240006267967209642),(1121,981870491076845706),(1122,130302598029450),(1123,1013427577862815904),(1126,8080516174183870578843),(1127,170432020308024),(1128,842274846889312426),(1129,1035941169227751463),(1131,8486484121854260568154),(1132,123155772473377),(1135,15033565217),(1137,1630433370859986986),(1138,15435423783),(1139,1085495067438088337),(1140,170428262039571),(1141,96768433111086),(1142,11745362065),(1143,792729753027199111),(1146,837748700830187535),(1147,1914089222441812010),(1148,72543851175594503158628496),(1149,213858971246598),(1151,1013428677307007121),(1152,16174669984),(1153,544755279328478220417351524496),(1154,8486515704233438339277),(1155,157239759601690),(1156,132503299317935),(1158,1013430876934668495),(1160,132506722099345),(1162,1396143375430017039),(1164,1085491220019650705),(1167,8892344070006086434985),(1169,6493907013966452818001),(1170,932341891634348167),(1171,96768164479022),(1172,932341341542989959),(1173,157239760052256),(1177,1080943082922696719),(1180,91276150149420264703877134),(1182,9298240005716868702286),(1185,12080996512),(1187,139104396083376),(1190,837755302261776400),(1194,7600896313669523464224),(1196,14631256091),(1198,9298086840441269624910),(1199,16174522513),(1200,10552573540341209940000),(1201,1135039612953878697),(1204,11438017266869149777967),(1206,119856431841313),(1207,10470162465),(1209,100949475365900790123339790),(1210,1139534415481405600),(1212,16174546990),(1213,3800421137437027467281),(1214,1179681),(1217,8633913992243559088167),(1219,1540287703248683087),(1220,157235464634385),(1221,72846414743955678869184710),(1222,109412029908202684592807978),(1224,1058466322848104590),(1225,1013423726350442638),(1228,1058469622188810455),(1229,1035924683063902376),(1235,8590147598),(1236,4722848400468722704410),(1238,12765664862997775466522),(1239,128650578813027),(1240,132503030800430),(1241,133053457834154),(1242,2482304),(1245,170432020308006),(1246,1892466),(1248,157240564908046),(1250,9597616160),(1251,10402922528),(1252,131957033582769),(1253,235851083300934),(1254,157235464757274),(1256,1085497266461343889),(1257,132506923262127),(1259,12550791341),(1263,932341891634372743),(1265,76473487395723697643184299),(1271,16174686254),(1272,8590344230),(1275,12081037480),(1276,102815948423283),(1278,12013887648),(1282,1062978719843836079),(1284,123707407589521),(1285,70730204160208885702017159),(1286,9334966834837874622625),(1287,9664061455),(1290,123709823844509),(1296,8634112156672665083962),(1297,11142315362309506465839),(1298,73450914353572713774268550),(1302,8892267506061763010702),(1303,1058448728514576435),(1304,8892398124748231794858),(1305,19193782289),(1307,1761394),(1308,1135039612953886895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546409,get4 s2546409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c30881610ebd 0x5c2017c1df0092 0x8240c38037025e 0x19f4011821f0436) (w 0x209c28584ef0a12 0x1e41648298806f 0x94c0d882b1009a 0x11240718005000e)) (q (w 0x129c05280ad07fa 0xc9401b81d903fe 0x27243178611084a 0xbc31d84b90976) (w 0xa14281867d0b02 0x1464284850b063a 0xfb41f788270866 0x133c21d81ef046a))) (q (q (w 0x9c34583c30742 0x6f40e081290226 0x17a406281c50bb2 0x742fc84d10796) (w 0x6401587530c36 0x8c2f58011038e 0xac40278682806f 0x18dc17882988087)) (q (w 0x1764021807f05de 0x2449486088087 0x15c021802d0522 0x4bc09a831f0146) (w 0x18bc30880b30362 0x24c25c84bb0052 0x13f401782050c76 0xa14095867d09de)))) (q (q (q (w 0x1424285850d063a 0x10cc28c80df0d5e 0x10ec0f781b3104e 0x9c345826d0742) (w 0x3140e285d90226 0x17e426883cb0bd2 0xac3a9861b003a 0x7ec0fb820b0032)) (q (w 0x70409480370476 0x17ac00881bd038e 0x1744b940118046 0x1aa432b862e8033) (w 0x18ec17384b90976 0x82c0ad88cf0912 0x71c08685f90dda 0x4401185eb071a))) (q (q (w 0x17ac480838c803b 0x1822013c0110046 0x1bb400e815b1162 0x1aac013811d0bb2) (w 0x17ac008838d038e 0x7628584ef0046 0x5c0d68a2f0411 0x22c437f817d0256)) (q (w 0x13bc0918a3910d6 0x17ac1c681c70a16 0x74013811d0046 0x1a8a00bc0110d56) (w 0x17ac00b838d02b6 0x1e3a00bc0110046 0x414080401d86ca 0x1cd420f824700ae))))) (q (q (q (q (w 0x71c35583011162 0x8c2f58011071a 0x26242ec4029802e 0x1aac11f8a09020a) (w 0x8c2f5838d038e 0x440148609002e 0xb651985d88057 0xac0ad84890626)) (q (w 0x1aac00b80290c12 0x17ac008838d038e 0xc0451640178046 0x1aac02b805d0c12) (w 0x17ac008838d038e 0x217434440298046 0x145c12a86990c22 0x8420681370a3e))) (q (q (w 0x2e421b8149004a 0x140400b836d0d7e 0x182444188b10602 0x17ac1c681c70236) (w 0x142c27782070046 0x4742ec80290202 0x9c08280110d56 0x112c40e82dc8043)) (q (w 0x6ac01083f30eca 0x13bc00b82070256 0x176401481010a16 0x46c4418105023a) (w 0x1aac4588301004e 0x8c2f5838d038e 0x1a8a010c0110c12 0x49c01080258416)))) (q (q (q (w 0x4401185eb071a 0x17ac1c681c713ee 0x8600880170046 0x441c681c713ed) (w 0xae00b80230bd6 0xe340e387e91335 0x4400b80230bd6 0x18bc4bd8610805f)) (q (w 0x129c25c831d0976 0x22bc46784490c76 0x6ac0fe89090bf2 0x82c103812b0042) (w 0x142c277802b0d46 0x4742ec80290202 0x71c01381050d56 0x8c2f58011071a))) (q (q (w 0x12f431f861a806f 0x110c124828f0972 0x21a4319846f0eca 0x5843d7803702fa) (w 0x82c103812b0356 0x115c01581270d46 0x8c2f5838d038e 0x13bc2848711002e)) (q (w 0x176401481010a16 0x41400886ab023a 0xae01082c9004e 0x137c308824f0a1d) (w 0x186c0f0800f0656 0xa2434d820706aa 0x7f40fd86e30526 0x1a8c319863b0416)))))) (q (q (q (q (q (w 0x5d40be84b90252 0x5c35c850b09de 0x19dc16783ef07e2 0xcec01481010a1a) (w 0x121c17386a90e92 0x17ac1c681c70056 0x1aac08e85d90046 0x9c08280210022)) (q (w 0x82c46789bc801f 0x13bc00785f90d46 0x1ae401481010a16 0xe340e3802b002e) (w 0x4742ec80230bd6 0x9c08280110d56 0x71c0158485005e 0x8c2f58011071a))) (q (q (w 0x2712008c9c7001f 0x3c26a4017801e 0x4340e285d88043 0x207c11387a70022) (w 0x9e00784c88047 0x27c2014c0c90595 0x3c3c081df0332 0xbe03486088057)) (q (w 0x18ea01bc32f0c75 0x123420540438cd2 0x11e24681ec808b 0x18ea024c32d0c75) (w 0x128c31d404d8666 0x1be0078478809f 0x12fa03fc00f08e9 0x3c35e4081891a)))) (q (q (q (w 0x21e392863a810b 0x135a049c48d0811 0x3c2a2409b801e 0x29600785428147) (w 0x16f2054c00f0551 0x3c2dd40ab801e 0x2be00785be815b 0x18fa059c00f0ef1)) (q (w 0x1f8431d40b9891a 0x31600783ea8187 0x18ea064c48d0671 0x3c32a409f813e) (w 0x37e0f4863a81bb 0x1faa071c00f0a91 0x3c41740e5891a 0x3ce007869c81cf))) (q (q (w 0x87207dc00f07c5 0x12343614113801e 0x49600784aa823f 0x12d2096c4a50c75) (w 0x3c4aa413f891a 0x5600780148287 0x14aa069c0d30c75 0x1f6c31d4149801e)) (q (w 0x53e007875c829b 0x1e6a0aac00f07ad 0x123419b4157801e 0x5b624689b282bf) (w 0x26d20b8c48d1045 0x3c26c4173801e 0x61600786608303 0x1cea0c3c00f04cd))))) (q (q (q (q (w 0x12344f1418b801e 0x65e00782cc8327 0x269a0ccc00f1155 0x3c416419b801e) (w 0x6ae3eb863a833f 0x18ea0d6c00f0b6d 0x3c4d441b18ac2 0x7260078316836b)) (q (w 0x18ea0e5c00f0e45 0x206c31d41cd9166 0x75e00788bc83a7 0x18ea0f0ca250c75) (w 0x36c31d40f981f2 0x3c246843481b7 0x7a6007873c83cf 0x15aa0f5c00f0fa9))) (q (q (w 0x3c28941ed801e 0x7de007875683df 0xf20fcc48d08cd 0x48c364400f801e) (w 0x37c3f78226807b 0x2bc1ff88f681bf 0x806301860503ff 0x16440c588d70881)) (q (w 0x3742f9418b815e 0x15c36940dd8bea 0x83e0ef81b4841b 0x8761b580c9146d) (w 0x2e210fc0670205 0x2aa05cc395068a 0x8d63d182318ac6 0x285208cc1190789)))) (q (q (q (w 0x2282121c11b113e 0x90c40383c905fa 0x20e41fa42438236 0x48c0ba899a848f) (w 0x13c41d081ca8493 0x66a127c0af01c6 0x7d4248402b8056 0x225430042538802)) (q (w 0x96e1d1862684b3 0x7fa12fc9cb004d 0x28142f5426788b2 0x9d63fe80b284e7) (w 0xf7213bc29d07e5 0x7bc2ed428380ae 0x9da144c5c90baa 0x18ba13bc32b01c2))) (q (q (w 0xf4434428b897a 0x174402e82f2807b 0x1714194428d8c02 0x60412f833d0122) (w 0x2cc018806704a2 0x33407f4091810a 0xedc1fd406380c6 0x196c3858140819b)) (q (w 0x506383804681ff 0x5da043c2a1010d 0x151c45341778246 0x98405286108523) (w 0x1ebc2694261849a 0x70e0e184888527 0x8240fa813509d1 0x5cc3334295840a))))))) (q (q (q (q (q (q (w 0x3d607a887282e7 0x1bd20aac21302a9 0xa242eb42998546 0xa6403688de8513) (w 0x28541a58818853b 0xa8c1db839701de 0xa7408282990076 0xee14c806d12de)) (q (w 0xfda077c3b712dd 0xa7407783970132 0x1b415181050076 0xee14c80170532) (w 0x1b601d80d505e9 0x354036830312dd 0xa8c01d804105c2 0xe6201dc03b0022))) (q (q (w 0x6240b74037806e 0x1061478625087e 0x1b61fa868507f1 0xd610c80350435) (w 0x7145048859035d 0x9443e980268133 0xb3c15780e282df 0x626013855905d2)) (q (w 0xa3e0ef87970145 0xeea14cc1c51029 0xd3439681d10d12 0x19d43e187cf06ee) (w 0x5a436d429d8602 0x13d410d811302c6 0x1d0c32e41138042 0x43c18a862682d3)))) (q (q (q (w 0xa8e08385e88437 0x138c2a6421b8436 0x86e10d897c8553 0x17c208ac1150c45) (w 0x17aa0b9c62102e6 0x1452079c05701e6 0x260c10442af80ce 0x84042853900ae)) (q (w 0xae64eb85ea8563 0x17f20bac1750bd5 0x43c31342bd80ba 0xb061e085e2857f) (w 0xa42161c80d0bd5 0x9bc00680310566 0x2cc042809b0aca 0x79c3098027014a))) (q (q (w 0x6f40bb400d846a 0x5de43185ea8137 0x6f609b84e90a3d 0x9220f3c64d0c25) (w 0x136c31641bf837e 0xbac0cb42358c06 0x186c31b862f0c66 0xf5430441978c12)) (q (w 0x18bc04886088493 0x1014275857e84df 0x185403e85f28523 0x172418a861080fb) (w 0xb2e45c85b0858f 0xb361da87d91219 0x662124c2490c6d 0x2ca167c0b30176))))) (q (q (q (q (w 0x822157c085055e 0x35405b42d1842e 0xfdc1fa86590172 0x3e44ba40b7876e) (w 0x3560c582008173 0x3e60a983ab0bc5 0x5920c5c3b50581 0x59618085b50af2)) (q (w 0x264402680750011 0x40a160c03b0e42 0x40e12682e300ae 0x1fe22d82b300fd) (w 0x9440b7838306bd 0xc241b680cc84a3 0xe6418e8049114e 0x86c30881050176))) (q (q (w 0x6241d740cd876e 0x19c08041898ae2 0xace1df839a80cf 0x28220c4c3430311) (w 0x13bc0aa88cf0416 0x51c0de42d38156 0x4dc07d8608837b 0x2c0a384e30a3a)) (q (w 0x13bc01880c71376 0x28c05580850166 0x4de20685f903be 0x51e1fa830f0e51) (w 0x2ec16bc11b0cb1 0xb76059814305b3 0x173a0a3c11d028d 0xba6323860b0f62)))) (q (q (q (w 0x82209bc1371379 0x77c46780c7037a 0xbbe4ac80b2837b 0x316042820d0189) (w 0x264415881df0bf1 0x21405980570176 0x984062420d8076 0xbbc1068136818b)) (q (w 0xdb40a38a0e841b 0xc040a9828885e3 0x229c171866b063a 0x264431382f104c2) (w 0x159402b805b0176 0x4dc01380850166 0x17ac17784bd0c22 0xdc43084153841a))) (q (q (w 0x54c25e8137018a 0x13ac42d40c5937a 0x1fca09bc16b030e 0x5ca0a9c3010236) (w 0x4141474173821e 0x97a062c5f9018a 0x1c44c9418788a6 0x83608685c880e3)) (q (w 0xc620cfc4a9033d 0x3bc12fc3f70e9a 0x13a42bf825284c3 0x864063851502c6) (w 0x77c0928881006a 0x8427a80ab0b42 0x3dc49c40358262 0x41439f80350056)))))) (q (q (q (q (q (w 0x28c10580210a5e 0x2ac27789bb03be 0x8340ea80ea8057 0x43c3104035820a) (w 0x23ec0f98204824b 0x6dc09886db017a 0x32c0ce86e1028a 0x14bc05584ef01ee)) (q (w 0x2f60b5802109ea 0x8dc36d820b0409 0x6cc0dc81b70262 0x32c3b581730dc2) (w 0x2ac277810501ee 0x49609280210a5e 0x452062c0c51379 0xa141cd83c1017a))) (q (q (w 0x31c3708131026e 0x14bc05d80f70196 0x1e1410340bd8042 0x4c60d7812b022b) (w 0x13bc082819b00ae 0x273439841458156 0x7b431841638ffa 0x13bc0ef82090266)) (q (w 0xf0426941738156 0x174c028846c833b 0x179432183c1033a 0x3043a281330d1e) (w 0x77c10782090176 0x14bc05584ef02d6 0x14606281730042 0x179432181170ba5)))) (q (q (q (w 0x82406087450266 0x5ac02881df041e 0x14bc05584ef0c66 0x622028c0c50042) (w 0xabc11a83d500d2 0x20dc3a2813311a6 0x77c10782090182 0x13bc054857500a2)) (q (w 0x18cc0b984c10156 0x26ea028c37f018a 0x822015c02b0266 0x77c3c881738d9e) (w 0x13bc27a802b00a2 0x18cc06280ab0042 0x6260f7863080a3 0x6e40db86db0411))) (q (q (w 0x32c0c48a230266 0x7ce1b8819883df 0x13bc31981ef0c46 0x2ec010852f0156) (w 0x13cc45480650eaa 0xe6a0f7c5eb004e 0x8161e0819d11c6 0x6de0dc81b70db5)) (q (w 0x288c09982091092 0x1940f782050bca 0x22a43ba80bb0196 0x1844319816b0eaa) (w 0x13cc2f58051146e 0x14bc05584ef004e 0x31405687110042 0x6260c4862c8373))))) (q (q (q (q (w 0x288c09981b30229 0x2ac2778189022b 0x62608280210a5e 0x5ac07b81490179) (w 0x12841208296817b 0x15742a8854d026e 0x427284e3022a 0x6d4032806103ba)) (q (w 0x62405e89cd0336 0x13bc29781b9020a 0x2ac01084f30aca 0xdfc51b8611004e) (w 0x17ac0288633018a 0x2f63aa86e88003 0x5241048065036d 0x32c3b58a230266))) (q (q (w 0x2ac277816b0ca2 0x13cc05e80210a5e 0x14431980c5004e 0x8ca09bc0010bd6) (w 0x100c085888908ba 0x15f42a0861f0c5a 0x1c4426085a9022a 0x76c0ee84ef0a5e)) (q (w 0x8405681890336 0x4940da81d70156 0x1440008137020a 0x631980c50bd6) (w 0x1461728811101d 0x7d422e816703fd 0x13a40de83ff0922 0x21446782090016)))) (q (q (q (w 0x2ac2d084ef032a 0x18dc0ef80c70196 0x28dc0f986108017 0x431386330016) (w 0xab4221400b8176 0xadc07183d5042a 0x16cc2ba85530752 0x116405687110152)) (q (w 0x21402c82e8822b 0x116405a81150a2a 0x2c328876b0bf6 0x189c31980cf0196) (w 0x13cc05485990002 0x2e05980c5004e 0x194c23686c10395 0x6743d8839b0576))) (q (q (w 0x166431686bb0782 0x2d605d80c50152 0xa1422281670529 0x1254248831d073e) (w 0x168427781df07fe 0x45605687110156 0xebc15a840f00fd 0x157c2b883e90942)) (q (w 0x16642ba851500d6 0x1c4401385650152 0x31c06580c1015a 0x17a2035c0cf0122) (w 0x4d41048217040a 0x2b438880ab09de 0xdbc035407f8176 0x1844454819900fe)))))))) (q (q (q (q (q (q (q (w 0x9c2798115146e 0x30406380cb0982 0x84444b406b8176 0xaec23681270246) (w 0x21241e0819d0736 0x2ec0ca80b500d6 0x2c05980cf0c36 0xafc00086270c66)) (q (w 0x2e062862e8003 0x1ae268831d033d 0xe840fb84c70c79 0x77c0b08219035a) (w 0x26c45f802109ea 0x24c05d82b30542 0x33c30d8001018a 0xdc1d081ac80ff))) (q (q (w 0xb041374037810e 0x256406280370c22 0x1fc06780bb006f 0xbb4127407f8002) (w 0x4ac4c881af038a 0x233c10480570416 0x2ec05584ef010a 0x403f863703be)) (q (w 0x93c10588ce810f 0x1ff43d885cf05ee 0x13bc06780870ed6 0x401b807f0156) (w 0x20c201bc0cf0176 0x23ec273820b025e 0x45c033822f046e 0x18041168219038a)))) (q (q (q (w 0xa141508161051a 0x2ec31482b3117e 0x77c06085e30c46 0x62c03580f880ff) (w 0x26c04981df00fe 0x156427980c10176 0x13d405584ef004e 0x2644300406b8042)) (q (w 0x1844454809100ae 0x9c279806b146e 0x4062803703ce 0x2cc00580cf0176) (w 0xde07d89688017 0x13bc2f580010df6 0x314049800b0156 0x33c0b9406b83be))) (q (q (w 0x31405584ef0bd6 0x1ac059807f83be 0x6dc32e406b8016 0x180c3038087842e) (w 0x15c0328991006e 0x2ec065808501f6 0x8429780ab09de 0x2d601384f3017a)) (q (w 0x2141048065010d 0x32c328876b0d9e 0x14bc05584ef019e 0x2d405e80c50042) (w 0x13cc2f5800100d6 0x6062800b004e 0x2e09982d10291 0x2a000c10f0001))))) (q (q (q (q (w 0x4313400b81ee 0x2ac27781308003 0x92c06d826a80d7 0x81a043c7630df2) (w 0x15c0d7812b004a 0x71c05584ef010a 0x81431840258002 0x1b3c09986bb03da)) (q (w 0x77c05d80cf0412 0x2ac277816b041e 0x2d606280ad0e22 0x36e2f58a0f0109) (w 0x28dc3088371059d 0x9c27987e30ad2 0x115c0f440f9816a 0x5ac07c830513a2))) (q (q (w 0x2d406d80bd03aa 0x942f5802709e6 0x822012c0010c66 0x2ac2778085116e) (w 0x40e381df016b 0x9bc4c8861a81b7 0x28dc042861100ae 0x2ec062802501b6)) (q (w 0x1b3a06dc0b3019e 0x17ac01b82090df6 0x24c06780ab09de 0x36c01280b303be) (w 0x10b42094037818a 0x19442b486cf0b9e 0x264412c819881f3 0x21402b861101f6)))) (q (q (q (w 0x19402d829101f2 0x31405580850b02 0x28dc05d80fb0876 0x17ac06780cb018e) (w 0x401280db006e 0x2402000c6270166 0x43c0004025820a 0x81a000c5f90c4e)) (q (w 0x4cc032820910de 0x14e407e81010062 0x1e3c3bb40318a22 0xde150844d059a) (w 0x401b89990101 0xde17780c50126 0x3144828017010d 0xbbc0008037146e))) (q (q (w 0x46c2e385de806f 0x233c0e2820b0476 0x9c27981df016a 0x2cc06080ab09de) (w 0x21e00082dd0bd6 0xb5c4b080910bbd 0x2ec0608a370c22 0x31401380b309e6)) (q (w 0x21e043800106fe 0x405982d300fd 0x17e401b808700ff 0xc540488610816b) (w 0x5543fe86510ad2 0x406280b3002a 0xdc04380b5002b 0x71c45840378bf2)))))) (q (q (q (q (q (w 0x9ec187827900ee 0x1d441c983b30e52 0xc0401d87871116 0x47404487ac80ef) (w 0xb5c2e480550626 0x1740e3886d02fe 0x2cc04285eb0176 0x403b85ed01f6)) (q (w 0xdc0628093053e 0x401b8077010e 0x17b404886e880ab 0x1dc1bf80c50be6) (w 0x21c02a8001006e 0x15601b800100ee 0x1cda02ec6a30bd5 0xfdc48081b301e6))) (q (q (w 0x1944180811b0f9e 0x2cc00080c50ffa 0x172203bc03700aa 0x182c4c4811b11da) (w 0x9c07d84f30bd6 0x1dc02a80010bda 0x1dc02a807e810f 0x19e448c407f810e)) (q (w 0x17ac08d85c9038e 0x13cc018860b1312 0x17cc2f680270042 0xdc00a80c50002) (w 0x5603f807700aa 0x641b681470b91 0x17cc2fb85ed0302 0x9c2ac86110002)))) (q (q (q (w 0x20200cc0c50436 0x31400a80378436 0x1b4482827a80ab 0x1d2c425890280ef) (w 0x86c08282470476 0x15c035852512de 0x1c44b680cf0336 0x41410d80770136)) (q (w 0x40c005861480ff 0xe84142835d0f26 0x23fc1be878d06da 0x86c30881050606) (w 0x52c0198112810f 0x82414881f1036e 0x174c3ce88e9040e 0x184032805b1266))) (q (q (w 0x21c4b680cf0336 0x14e42c0807f0bd6 0x13cc2b2856d0a5e 0x10ec01380210156) (w 0x17e4082821b00ee 0x314000801500aa 0xa14141896c8067 0x1e340ea83a10e6e)) (q (w 0x19d4075803507ee 0x31403b80330602 0x5410d81050002 0x41407783f48067) (w 0xc743958260806b 0xa6401a836d114e 0x159430881050002 0x5410d8033004e))))) (q (q (q (q (w 0x273406686ba806b 0x51c304836d0302 0x159427986110002 0x1de062821b004e) (w 0x30400582d70bc9 0x1dc420819b0176 0x8429c80190002 0xd42f54077818a)) (q (w 0xcc02a801500ee 0x960128014806b 0x21044b782d90335 0xd401285eb048a) (w 0xcc00a81050002 0xd614c8014804b 0x53c3c9831f050d 0xa413683a1043e))) (q (q (w 0x182447c825f019e 0x1844082874b12da 0x15b42b284f30436 0xd4014c20d004e) (w 0xcc01280150002 0xdb40c0807c806b 0x9c27981190c12 0x13cc012816280ab)) (q (w 0x1f600a8033004e 0x19442b482510c19 0x1f402a88410336 0x156401286110002) (w 0x86c01980270aca 0x17aa03ec0c5002a 0x240401ac07d006a 0x17ba03ec015020a)))) (q (q (q (w 0x19442b482510016 0x840cd85650a72 0x1f42f58841004e 0xcc0128035048a) (w 0x184406281050002 0x3c2005c0150436 0x3841a880b30176 0x46c1db83f707ea)) (q (w 0x60416340158002 0xdb400a85ed1312 0x13cc08d83b707ea 0x3142f98001004e) (w 0xb9422e86e6804b 0x3740a5824d0242 0x16427481e31442 0x82c0f88a090b92))) (q (q (w 0x15c270812b040e 0x2cc042808f017e 0x8429c803b0562 0x2b438880ab0b02) (w 0x17d406285f30002 0x1a7c07a40338016 0x15c08e81c50132 0x17b44c480850b92)) (q (w 0x17dc01285dd0066 0x2c062802709e6 0xb6405940258002 0x47403840338002) (w 0x13cc3ba85e8806b 0x960198025004e 0x38434f835100a5 0x241407783f712de))))))) (q (q (q (q (q (q (w 0x86c082803500da 0x23b43be825e8067 0xfdc1b688a7063a 0xd6013856507ea) (w 0xd41db88ed12dd 0x41410d86110066 0x960628001004a 0x21400780571325)) (q (w 0x3a019c0150002 0x400a8033023a 0x56012800f8bd6 0xac05c810d0511) (w 0x40108539041a 0x16e2019c1050016 0xcc18189750b82 0x8427a8015020a))) (q (q (w 0x942f5800b0002 0x17ac16e8000802b 0x1da019c015004a 0x5401980190056) (w 0x8429c80250bd6 0x231c13f8770802b 0xa74036809d07ee 0x6a404640198602)) (q (w 0x71c17c88b1145a 0x4180800b018a 0x4744b78015001e 0x2c18087f10032) (w 0x17a007c001002a 0x1f0c3a687bd016e 0x400a811b076e 0x17aa00cc00b001e)))) (q (q (q (w 0x3c00a89010286 0x26244a640258032 0x9c27980b3108e 0x40078025023a) (w 0x1e0c4b7400f8032 0x5400c800f020a 0x46c18187f2801f 0x12c001880e802b)) (q (w 0x283c2f540198d8a 0x33c0cd80570032 0x17e4177801512da 0xdb430880a5049a) (w 0x408d82470486 0x5600580c5001e 0x6600a800f04e9 0xb7c14281070bc1))) (q (q (w 0xdb41d080a5049a 0x41418188ff06fa 0x3c3fe819b00ae 0x86c013856d0c22) (w 0x5400c896f0002 0x6600782ee802b 0x6040e286510289 0x154304836d0bd6)) (q (w 0x31400a800f0232 0x400c821b0c22 0x3c00080190052 0x3c13a8025802a) (w 0xae47685ea8053 0x13cc082801502c6 0xa40078025004e 0x56012802912de))))) (q (q (q (q (w 0x54a012c11b0f05 0x55447a40298486 0x15a2019c1c9010a 0x184407b865104a2) (w 0x71c03540358436 0x15c02ac8410bd6 0xcc4b680350336 0x9401480270aca)) (q (w 0x400580c50236 0x1e32012c015001e 0xfdc165873705b6 0xa6180829d0cea) (w 0x66c02b824500a9 0x400580c50052 0x3c01287fd002a 0x408280188003))) (q (q (w 0x2e02483988003 0x1e743a283d30c61 0x96c124400f8266 0x661d6863c802b) (w 0x17aa012c28b1125 0x5f42f54029838a 0xd603a85ea8067 0x17aa02ac13d0bd5)) (q (w 0x65432440598272 0x1ae0ca818280bf 0x17aa036c17b0bd5 0x6a42f540758382) (w 0x1ee0ca807a80ef 0x17aa03ec1a50bd5 0x68c2f5407f8276 0x22640785ea810f)))) (q (q (q (w 0x17aa046c49d0bd5 0x21842f5408f8a4a 0x26642685ea8123 0x17aa04ec86b0bd5) (w 0xe3c2f540a5854e 0x2de47785ea816b 0x17aa05cc8d10bd5 0x24242f540bf919a)) (q (w 0x31606985ea8183 0x17aa063c14d0bd5 0x274c2f540cb8456 0x33e0c985ea819b) (w 0x17aa069c1951089 0xaac2f540db8fca 0x3ae4ef85ea81bb 0x17aa077c5ff0bd5))) (q (q (w 0x1cc2f540f183c2 0x3ce0c785ea80e7 0x17aa07ac9250bd5 0x8c2f540f79462) (w 0x3e651685ea8047 0x17aa07dc7ef0bd5 0x37c2f540fd837e 0x3fe07f85ea81bf)) (q (w 0x17aa081c1c30bd5 0x1442f5409b8136 0x1c603885ea80a3 0x1b12083c21b0c21) (w 0x26242ea410d9136 0x45610980008227 0xcc22a82a10c11 0x270411341198002)))))) (q (q (q (q (q (w 0x15c0b781070002 0x24c22a828501fe 0x88a07fc0010066 0x1411383910282) (w 0xcc22a80f301fe 0x3fe00080930232 0xbac085816d049d 0x3fc316861f0bca)) (q (w 0x202c01085110232 0x4019809301e6 0x451b801281ff 0x32c152812c8233) (w 0x23ac05f805901e2 0xae40e9812900ea 0x3fc08c80010066 0x30c01a800880b3))) (q (q (w 0xcc03982a100a2 0xa840bb80930002 0x1e7c30340518002 0x21c06e82ed049e) (w 0x8e405d807d0052 0x5d406781f9044a 0x4009821b0c4e 0x22e0b8808a8187)) (q (w 0x30c4fc8223103e 0x30e01085110002 0x99c31e40cb80b2 0x18cc31b81610c5e) (w 0x8e011800081bb 0x8a078c80b0001 0x32e02c80cb01ba 0x43aa80bb044d)))) (q (q (q (w 0x486113800081ff 0x2092c1e50001 0xcc000412782f2 0x10e02180008067) (w 0x206cc0d90001 0x88400040d781ae 0x3460688000825b 0x2097c2290001)) (q (w 0x5d40004131844a 0x1b60368000826b 0x209bc6d50001 0x23400041398e12) (w 0x2460488000811b 0x204cc0990001 0x294000409d813a 0x4ee3e88000814b))) (q (q (w 0x205cc0b90001 0x31400040bf817e 0x31e0638000818b 0x208fc11f0001) (w 0x334000413d8586 0x5061398000819b 0x20a1c7bf0001 0x16bc00040cf819e)) (q (w 0x52e2318000828b 0x20a6c1ab0001 0x6c4000414f941a 0x5560e6800082a7) (w 0x20b1c1d30001 0x3cc000407380e6 0x59e43f800081e7 0x2009c0130001))))) (q (q (q (q (w 0x3f400040fb81f6 0x37e06f800081fb 0x102000c0390001 0x4540184039822a) (w 0x31c04780ea8063 0x10606b80c502aa 0x3ec021804d0299 0x4a403a80eb018b)) (q (w 0x456036813502aa 0x144408a80bb0179 0x32c02c84070042 0x18441bf826e817b) (w 0x2f606580bd146e 0x144451b80ff0c21 0x2f605e80cb0042 0x10407fc02b0221))) (q (q (w 0x189c05e80cb020a 0xc7444788a68083 0x3fa065c06d0d9a 0x41c08280cb01ae) (w 0x10402c82310c4e 0x42c2f44041817a 0x2f4020862701e2 0x1664d880ea8083)) (q (w 0x184431789870c11 0x32e4f78868817b 0x2d435f821d0a75 0x210c12e89ef00ba) (w 0x20403680d90012 0x241c06d40b58082 0x3f405a812901b7 0x2401085110082)))) (q (q (q (w 0x2d605d806d01b2 0x32c010851101b5 0x2402080fd016a 0xcc05d806d01b2) (w 0x16ac12540b58262 0x36601a82fb0e2a 0x36405ec2310179 0xc7402680490012)) (q (w 0x28dc0368041029a 0x440198407016a 0xb6c16a80f88013 0x3bc04082c506d6) (w 0x49409d81390d9a 0x10407d88250142 0xcc004812d00da 0x1364d7862e8093))) (q (q (w 0x1405ac0c1008d 0x12600480410092 0x1b3451b831d0179 0x12402180c700b2) (w 0xcc0368009025a 0x27bc05f40098082 0x2600480410242 0x24021c10512f1)) (q (w 0x49407240098082 0xd450580f48083 0x16609e80c28093 0x16404980f301b9) (w 0x2f608c80598242 0x4a403a804901bd 0x4d4039800902aa 0x12609080590066))))))))) (q (q (q (q (q (q (q (w 0x2f405485750029 0x41a02cc0490012 0x240198059032e 0x162a02cc1210092) (w 0x484061c1610066 0x2405e804900b2 0x242004c2bf0022 0x3cc22a811f029e)) (q (w 0x263430340498126 0x29202cc62d0c32 0x23405240918dee 0x7ac01c40918122) (w 0x29649e82008073 0x24205ec0cd0011 0x7fc31740918126 0x251c04c845702c2))) (q (q (w 0x2f44f781190c66 0xf402e40998012 0x26400480fd13de 0xffc01c4009817a) (w 0x2bc2c886310c6a 0xe6010851100c6 0x1ca412b801705c5 0x20400481450d0a)) (q (w 0xe6201ec12101f6 0x98c17182770d0a 0xd404086f50536 0x1b3201ec009007a) (w 0x48401980fb0662 0x18e01e8081011a 0x2661da82930735 0x2de094808f016d)))) (q (q (q (w 0xb601384f30059 0x5840528009028e 0x1b341b180090132 0x234090803302be) (w 0x2f60318005007a 0xa0403e8087003d 0x1ca43b287710f56 0xd9c05e874910ee)) (q (w 0x26409a836906c6 0xcc0af86cd0656 0x18c0028121011a 0x92a00fc009007a) (w 0x2a01ec0e10fda 0xd401e400b8762 0x101c51b80c5120a 0x2c01d80510242))) (q (q (w 0x1b4062400b8012 0xf6027812e8077 0x4f4203803b0241 0x55405b403b803e) (w 0x7c01d8135009f 0xc366803d002e 0x7c005813d0076 0x1740ad81028007)) (q (w 0x49406781290602 0x2e00481350262 0x3ec01a82630095 0xc09e80810016) (w 0x7e02081308017 0x3bc1b58269123d 0x49405088250252 0x1f1c04087330262))))) (q (q (q (q (w 0x2409e80fb003e 0x4c200fc06d026a 0x2d4098403b8116 0x2c00f80050076) (w 0x249a005c135027a 0x185a00fc23910b2 0xee30a861d04ce 0x13cc308892b0219)) (q (w 0x15c0c2403d804e 0x90c03a85e9003e 0x4c409281290012 0x3ec31b803b007a) (w 0x2c036813502c2 0x184201ec003027a 0x9341318041892e 0x159401e80350096))) (q (q (w 0xf6001813d004e 0x121c41e801d08dd 0xd403b807d013a 0xf418081651316) (w 0x4d40048003027a 0xa4016401d8016 0x2c00e80a5003e 0x174a00fc13d02c2)) (q (w 0x44c4c480390cbe 0x164401384f300ce 0x15c080402d815e 0x7e01384f3003e) (w 0x47436380791055 0xe64bc89ef0196 0x1b1c4348151124d 0x4d401c801e807b)))) (q (q (q (w 0x4f400e800b00da 0xec30c401f8012 0xee04a80468073 0x162025c0050262) (w 0x12c0148113005a 0x2bc2c8802709e6 0x4f40b08039014a 0x27bc00b803c805b)) (q (w 0x2c00e801f005a 0x484001813d026a 0x13a005c0df0007 0x4d4001800b002e) (w 0x1b2a001c0110242 0x230c1b5400b806a 0x22406480e905b6 0x228400585230162))) (q (q (w 0x12418080f70102 0x2422a883f0282 0x23a005c0730126 0x20409e80bf02c6) (w 0x7601980030436 0xcc048800b0279 0x1d411f400b803a 0x26c0b180b90252)) (q (w 0x2c00181050066 0x7601b80028017 0x54a00fc07112dd 0xb600e8003020a) (w 0x35c082802b12dd 0x1d2c04f8052806f 0x8ec0fe81fb12de 0x4d4096802b1286)))))) (q (q (q (q (q (w 0x8f2015c21b020a 0x240158163011e 0x2c2038003020a 0x482001c02d003a) (w 0x61c308400982c2 0x1d400b89268017 0x10e200bc12900fe 0xb8c213827d1056)) (q (w 0x7602a8265006a 0x9942cd888d10cd 0x1d4047812501f6 0x82c095823900fa) (w 0x8429c80a30412 0xcc001813103b2 0x15dc00a86268057 0x46c15e4015804e))) (q (q (w 0xa42ec8015010a 0x12f40af89fd0076 0xc000813100da 0xcc01580270ada) (w 0x540928016802b 0x26f40018131026a 0x4144fe40158006 0x560908131002a)) (q (w 0x258c09480c10261 0x4d400a80030002 0x106c17140158066 0x5600a8120802f) (w 0x7c31340298022 0x3442f4810b020a 0x114001801d01f6 0x69c020401d8066)))) (q (q (q (w 0x8f40438075110a 0x414022810f0186 0x401b80330436 0xa400e80270aca) (w 0xa200ac0150006 0xc4de80150086 0xe9430d40038046 0x68200ac0e30bd2)) (q (w 0xb9c170805711ca 0x86c08b8627002a 0xc05786910026 0x7402f831a803b) (w 0x7600981610006 0xb9c03781bb0bb1 0x18dc08e805f05c2 0x2a42cc8005003a))) (q (q (w 0x248a00ec0030276 0x231411c801502b2 0x86c08b81cf0c4e 0x210408440138026) (w 0x4a00ac0af0d22 0x7403d8015023a 0x1ac22584650276 0x29c22b87c9031a)) (q (w 0x1c00281610006 0x4e09889fd008e 0x4c200ec75b0c35 0x45c4a1401f808e) (w 0x9c279801d0047 0x822014c0931026 0x414313861b001e 0x13bc013857701da))))) (q (q (q (q (w 0xae09881d90156 0x3e367800f106d 0x3c07387a50405 0x9c2bb802b11b2) (w 0x4c40ec80ab09de 0x27f408d801c801f 0x6440988097001e 0x204c01384f30052)) (q (w 0x3e0b08093024e 0x34c035812313ed 0xc00f8007001e 0x18e44ae400f8026) (w 0x52200cc1ad0032 0x6400ec61f08e2 0x42c00e40198bd2 0x5200cc5e90032))) (q (q (w 0xa00ec1610046 0x1dfc04140198032 0x1c03d8019023a 0x49c09481cf000a) (w 0x7c00e8161002a 0x160018013001e 0x18ac318845901a9 0x2940ab80690292)) (q (w 0x3c00f80050286 0x48400981610006 0x3e08e8992800b 0x11c358800700d5) (w 0x484098813f0036 0xfa003c0050006 0xc144e8812902ba 0x1764009c95f11ce)))) (q (q (q (w 0x15c02d81b3005e 0x2bc34881490cba 0x260a580090006 0x16c30180130ba5) (w 0x744001805700d2 0x52c00480850252 0x1762004c0050126 0x1a402d86091222)) (q (w 0x1342098429010a 0xc05785830266 0xc142bc82e08027 0x16c30185d30b6a) (w 0x4c042805700d2 0x1c00280090006 0x8fc0e88128800f 0x4cc103820b1066))) (q (q (w 0xc05584ef020a 0x1600380050c5e 0x2bc34888030cb9 0x48409b81610c5e) (w 0x160088003000a 0xbc00140018002 0xaa412a4007810a 0x2c30d827103d6)) (q (w 0x1762004c611001a 0x12f4004c009001e 0x103405980bb1322 0x19403080570592) (w 0xc003808500b6 0x2454221400d800a 0x1bd4098828503b2 0x8429c80570006))))))) (q (q (q (q (w 0x116400480ad0e22 0x19403082c9081a 0x2cc02d86330176 0x21400684bd00ae) (w 0x1400080070c7a 0x2442000c6370006 0x16c2ec8305002e 0x14003808500ae)) (q (w 0x3c2000c0010006 0xa8c082816713fa 0x27f409040058002 0x41405d80098262) (w 0x344e68608801b 0xc000802709e6 0x260828008801b 0xb9414289ad0c35))) (q (q (w 0x2405d819b00ae 0x93408380270ada 0x1410d800d0016 0x164de80018002) (w 0x462004c0310041 0x148430a400b8002 0x3631880250c3e 0x224c01882cf0c3d)) (q (w 0x840008a370c22 0x32008c0050006 0xc01080110062 0x2e002800b0002) (w 0x2600080090005 0x15c02d800f0ba5 0xc0058009010a 0x5a2002c005000e)))) (q (w 0x8ec0d981610416 0x414000823d02c6 0x18bc00180050266 0x41400089bd0e8e) (w 0xa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h15 h27 h31 h55 h59 h60 h61 h76 h79 h94 h95 h96 h97 h123 h124 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2546409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u27 Z1343 27),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4105⟩,⟨Z388,(R u98 Z1841 98),Z2904,Z388⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),Z2045,Z3434,(R (R u15 (R Z749 u11 11) 15) u31 31)⟩,⟨(R Z1070 u81 81),Z2283,Z3787,(R Z1070 u81 81)⟩⟩,⟨⟨(R u12 Z146 12),Z1490,(R u123 Z2634 123),Z4136⟩,⟨(R u65 Z452 65),Z1892,(R u123 Z2953 123),(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2067,Z3517,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2329,Z3837,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),(R u65 Z231 65)⟩,⟨(R u15 Z621 15),(R u98 Z1943 98),Z3177,(R u15 Z621 15)⟩,⟨(R (R Z967 u81 81) u91 91),(R u34 Z2125 34),Z3603,(R (R Z967 u81 81) u91 91)⟩,⟨(R u96 Z1213 96),Z2365,Z3885,(R u96 Z1213 96)⟩⟩,⟨⟨(R u15 Z314 15),Z1789,Z2782,(R u15 Z314 15)⟩,⟨(R Z668 u79 79),(R (R Z2008 u111 111) u119 119),Z3318,(R Z668 u79 79)⟩,⟨Z1023,Z2198,Z3718,Z1023⟩,⟨(R u27 Z1251 27),(R u63 (R u15 Z2401 15) 63),Z3951,(R u27 Z1251 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4112 u60 60) u124 124)⟩,⟨Z403,Z1855,(R (R Z2910 u119 119) u128 128),Z403⟩,⟨(R u15 Z779 15),Z2052,Z3462,(R u15 Z779 15)⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3800,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1498 u94 94) u125 125),Z2647,Z4140⟩,⟨(R u12 Z471 12),(R Z1901 u97 97),Z2965,(R u12 Z471 12)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2089 u33 33),Z3539,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2341,Z3849,Z1167⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z2733,(R u65 Z238 65)⟩,⟨(R u15 Z631 15),Z1958,(R Z3201 u61 61),(R u15 Z631 15)⟩,⟨(R u18 Z973 18),(R u98 Z2151 98),Z3639,(R u18 Z973 18)⟩,⟨Z1218,Z2370,Z3902,Z1218⟩⟩,⟨⟨(R u15 Z320 15),(R Z1795 u97 97),Z2793,(R u15 Z320 15)⟩,⟨Z701,Z2013,Z3325,Z701⟩,⟨Z1037,(R u123 Z2212 123),Z3735,Z1037⟩,⟨Z1280,Z2459,(R (R Z3959 u60 60) u124 124),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2598,(R (R Z4122 u60 60) u124 124)⟩,⟨(R u1 Z424 1),Z1867,(R (R Z2934 u59 59) u61 61),(R u1 Z424 1)⟩,⟨(R u15 Z786 15),Z2056,Z3467,(R u15 Z786 15)⟩,⟨(R u82 Z1121 82),Z2311,Z3806,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1510,Z2680,Z4157⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z1912 34),Z3010,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u27 Z934 27),Z2103,Z3560,(R u27 Z934 27)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2356,Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1763,(R (R Z2750 u119 119) u125 125),Z287⟩,⟨Z650,(R Z1983 u55 55),(R (R (R Z3226 u94 94) u125 125) u128 128),Z650⟩,⟨(R u82 Z1000 82),(R u98 Z2158 98),Z3665,(R u82 Z1000 82)⟩,⟨(R u96 Z1226 96),Z2377,Z3909,(R u96 Z1226 96)⟩⟩,⟨⟨Z336,(R u34 Z1801 34),(R Z2805 u114 114),Z336⟩,⟨(R Z720 u94 94),Z2027,Z3335,(R Z720 u94 94)⟩,⟨(R Z1046 u17 17),(R u12 Z2230 12),Z3749,(R Z1046 u17 17)⟩,⟨(R u18 Z1290 18),Z2479,Z4056,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u61 61),(R u123 Z2622 123),Z4129⟩,⟨(R u65 Z443 65),(R Z1875 u33 33),(R u123 Z2941 123),(R u65 Z443 65)⟩,⟨Z818,Z2060,Z3495,Z818⟩,⟨Z1141,(R (R Z2325 u111 111) u125 125),Z3826,Z1141⟩⟩,⟨⟨Z218,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R Z2699 u114 114) u124 124),Z4164⟩,⟨(R u12 (R Z590 u11 11) 12),(R u98 Z1936 98),(R u127 (R u123 Z3055 123) 127),(R u12 (R Z590 u11 11) 12)⟩,⟨Z949,(R Z2115 u97 97),Z3579,Z949⟩,⟨Z1189,Z2361,Z3881,Z1189⟩⟩,⟨⟨(R u15 Z305 15),Z1778,Z2755,(R u15 Z305 15)⟩,⟨Z663,Z1991,(R u63 Z3267 63),Z663⟩,⟨(R u82 Z1010 82),(R Z2191 u59 59),Z3686,(R u82 Z1010 82)⟩,⟨Z1235,(R u63 Z2394 63),(R (R Z3916 u60 60) u124 124),Z1235⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1828 98),(R Z2883 u55 55),(R Z348 u79 79)⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),Z2039,Z3363,(R (R u15 (R Z745 u11 11) 15) u31 31)⟩,⟨Z1058,(R (R Z2272 u76 76) u124 124),Z3763,Z1058⟩,⟨(R u82 Z1323 82),(R (R Z2486 u111 111) u128 128),(R (R Z4063 u60 60) u124 124),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4108⟩,⟨Z400,Z1850,(R (R Z2906 u119 119) u128 128),Z400⟩,⟨(R (R u15 (R Z750 u11 11) 15) u31 31),Z2046,Z3452,(R (R u15 (R Z750 u11 11) 15) u31 31)⟩,⟨(R Z1072 u81 81),Z2294,Z3789,(R Z1072 u81 81)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u123 Z2635 123),Z4137⟩,⟨Z455,Z1893,(R u123 Z2954 123),Z455⟩,⟨(R u82 Z906 82),Z2076,Z3521,(R u82 Z906 82)⟩,⟨Z1156,Z2332,Z3839,Z1156⟩⟩,⟨⟨(R u65 Z232 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2724 u55 55) u61 61),(R u65 Z232 65)⟩,⟨(R u15 Z622 15),(R u98 Z1944 98),Z3189,(R u15 Z622 15)⟩,⟨Z970,(R u34 Z2128 34),Z3613,Z970⟩,⟨Z1215,Z2367,Z3886,Z1215⟩⟩,⟨⟨(R u15 Z315 15),Z1790,Z2783,(R u15 Z315 15)⟩,⟨Z693,(R (R Z2009 u111 111) u119 119),Z3319,Z693⟩,⟨Z1025,(R u123 Z2199 123),Z3719,Z1025⟩,⟨(R Z1260 u17 17),(R u63 (R u15 Z2402 15) 63),Z3952,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4113⟩,⟨Z404,Z1856,(R Z2911 u128 128),Z404⟩,⟨(R u15 Z781 15),Z2053,Z3463,(R u15 Z781 15)⟩,⟨(R u82 Z1103 82),(R Z2302 u61 61),Z3801,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),Z2653,Z4153⟩,⟨(R u12 Z472 12),(R Z1903 u97 97),(R (R Z2991 u50 50) u60 60),(R u12 Z472 12)⟩,⟨Z917,Z2091,Z3540,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2343,Z3854,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,(R u65 Z239 65)⟩,⟨(R u15 Z632 15),Z1971,Z3220,(R u15 Z632 15)⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),Z3641,(R u18 Z985 18)⟩,⟨(R u96 Z1222 96),Z2371,Z3906,(R u96 Z1222 96)⟩⟩,⟨⟨Z323,(R Z1796 u97 97),Z2794,Z323⟩,⟨Z706,Z2019,Z3327,Z706⟩,⟨Z1038,(R Z2218 u111 111),Z3738,Z1038⟩,⟨(R (R Z1283 u81 81) u91 91),Z2460,(R (R Z4032 u60 60) u124 124),(R (R Z1283 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1447,(R (R Z2616 u55 55) u59 59),Z4124⟩,⟨(R u1 Z426 1),Z1868,(R (R Z2935 u59 59) u61 61),(R u1 Z426 1)⟩,⟨(R u12 Z788 12),Z2057,Z3488,(R u12 Z788 12)⟩,⟨(R Z1126 u94 94),Z2320,Z3808,(R Z1126 u94 94)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1526 u32 32),Z2692,(R (R Z4160 u60 60) u124 124)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u34 Z1916 34),(R (R Z3012 u114 114) u124 124),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R u27 Z935 27),Z2109,Z3574,(R u27 Z935 27)⟩,⟨Z1182,Z2357,Z3873,Z1182⟩⟩,⟨⟨(R Z296 u66 66),Z1766,(R Z2751 u125 125),(R Z296 u66 66)⟩,⟨Z652,(R Z1984 u55 55),(R (R (R Z3227 u94 94) u125 125) u128 128),Z652⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3670,(R u82 Z1007 82)⟩,⟨Z1227,(R u63 Z2385 63),Z3912,Z1227⟩⟩,⟨⟨Z342,(R u34 Z1802 34),Z2859,Z342⟩,⟨(R Z721 u94 94),Z2028,Z3337,(R Z721 u94 94)⟩,⟨(R Z1048 u17 17),(R u12 Z2232 12),Z3756,(R Z1048 u17 17)⟩,⟨(R u18 Z1299 18),(R (R Z2482 u111 111) u128 128),Z4059,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1470 u31 31) u61 61),(R u123 Z2628 123),(R (R Z4131 u60 60) u124 124)⟩,⟨(R u65 Z446 65),Z1880,(R u123 Z2942 123),(R u65 Z446 65)⟩,⟨(R u96 Z819 96),Z2063,Z3496,(R u96 Z819 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3829,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2700,(R (R Z4165 u60 60) u124 124)⟩,⟨Z618,(R u98 Z1937 98),(R u127 (R u123 Z3056 123) 127),Z618⟩,⟨Z950,Z2117,Z3591,Z950⟩,⟨Z1192,Z2362,Z3882,Z1192⟩⟩,⟨⟨(R u15 Z308 15),Z1779,Z2756,(R u15 Z308 15)⟩,⟨(R Z665 u79 79),Z1997,(R u63 Z3272 63),(R Z665 u79 79)⟩,⟨(R u82 Z1011 82),(R (R Z2193 u11 11) u59 59),Z3688,(R u82 Z1011 82)⟩,⟨(R u27 Z1236 27),(R u63 Z2396 63),Z3917,(R u27 Z1236 27)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1836 98),Z2897,(R Z352 u79 79)⟩,⟨(R u15 (R Z746 u11 11) 15),Z2040,Z3385,(R u15 (R Z746 u11 11) 15)⟩,⟨Z1063,(R (R Z2273 u76 76) u124 124),Z3765,Z1063⟩,⟨(R u82 Z1328 82),(R Z2487 u128 128),Z4064,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4109⟩,⟨Z401,Z1852,(R (R Z2907 u119 119) u128 128),Z401⟩,⟨Z777,Z2047,Z3456,Z777⟩,⟨(R Z1074 u81 81),(R Z2297 u61 61),Z3791,(R Z1074 u81 81)⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u123 Z2640 123),Z4138⟩,⟨Z459,Z1898,Z2958,Z459⟩,⟨(R u82 Z907 82),Z2077,Z3524,(R u82 Z907 82)⟩,⟨Z1158,Z2333,Z3840,Z1158⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),(R u65 Z233 65)⟩,⟨Z628,(R u98 Z1948 98),Z3190,Z628⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),Z3620,(R u18 Z971 18)⟩,⟨(R u96 Z1216 96),Z2368,Z3890,(R u96 Z1216 96)⟩⟩,⟨⟨(R u15 Z317 15),Z1791,Z2787,(R u15 Z317 15)⟩,⟨Z694,(R (R Z2010 u111 111) u119 119),Z3321,Z694⟩,⟨Z1027,(R u123 Z2204 123),Z3722,Z1027⟩,⟨Z1267,Z2435,Z3955,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u27 (R u12 Z1397 12) 27),Z2594,Z4114⟩,⟨Z405,Z1860,Z2912,Z405⟩,⟨(R u15 (R u12 Z782 12) 15),Z2054,Z3464,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u82 Z1109 82),Z2307,Z3803,(R u82 Z1109 82)⟩⟩,⟨⟨Z194,Z1507,(R (R Z2673 u50 50) u60 60),Z4154⟩,⟨(R (R Z507 u66 66) u76 76),(R u34 Z1906 34),Z2997,(R (R Z507 u66 66) u76 76)⟩,⟨(R u27 Z922 27),Z2096,Z3542,(R u27 Z922 27)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2345,Z3861,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1746,(R (R Z2747 u119 119) u125 125),Z249⟩,⟨(R u15 Z633 15),(R Z1979 u55 55),(R (R Z3224 u125 125) u128 128),(R u15 Z633 15)⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),Z3644,(R u82 Z997 82)⟩,⟨(R u96 Z1223 96),Z2374,Z3907,(R u96 Z1223 96)⟩⟩,⟨⟨Z330,Z1799,(R Z2802 u114 114),Z330⟩,⟨(R Z718 u94 94),Z2020,Z3328,(R Z718 u94 94)⟩,⟨Z1039,Z2223,Z3739,Z1039⟩,⟨(R (R Z1285 u81 81) u91 91),Z2474,Z4053,(R (R Z1285 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1455,(R (R Z2619 u55 55) u59 59),Z4127⟩,⟨(R Z429 u11 11),Z1872,(R (R Z2938 u59 59) u61 61),(R Z429 u11 11)⟩,⟨(R u12 Z790 12),Z2058,Z3491,(R u12 Z790 12)⟩,⟨Z1129,(R (R Z2323 u111 111) u125 125),Z3809,Z1129⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1649 96),(R (R Z2695 u114 114) u124 124),Z4161⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u34 Z1922 34),(R (R Z3013 u114 114) u124 124),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨(R u27 Z937 27),(R Z2112 u97 97),Z3575,(R u27 Z937 27)⟩,⟨Z1185,Z2358,Z3875,Z1185⟩⟩,⟨⟨(R Z298 u66 66),(R Z1769 u33 33),(R (R Z2752 u119 119) u125 125),(R Z298 u66 66)⟩,⟨Z653,Z1985,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z653⟩,⟨(R u82 Z1008 82),Z2166,Z3682,(R u82 Z1008 82)⟩,⟨(R u96 Z1228 96),(R u63 Z2390 63),Z3913,(R u96 Z1228 96)⟩⟩,⟨⟨Z345,(R u98 Z1826 98),(R Z2880 u55 55),Z345⟩,⟨(R Z723 u94 94),Z2030,Z3339,(R Z723 u94 94)⟩,⟨Z1051,Z2250,Z3758,Z1051⟩,⟨(R u18 Z1303 18),(R (R Z2484 u111 111) u128 128),Z4060,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1471 u31 31) u61 61),(R u123 Z2629 123),Z4132⟩,⟨(R u65 Z449 65),Z1881,Z2947,(R u65 Z449 65)⟩,⟨(R u96 Z823 96),Z2064,Z3500,(R u96 Z823 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2327 u125 125),Z3830,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2706,(R (R Z4167 u60 60) u124 124)⟩,⟨(R u15 Z619 15),(R u98 Z1938 98),(R u127 (R u123 Z3061 123) 127),(R u15 Z619 15)⟩,⟨Z962,(R u34 Z2119 34),Z3595,Z962⟩,⟨(R u96 Z1210 96),Z2363,Z3883,(R u96 Z1210 96)⟩⟩,⟨⟨(R u15 Z309 15),Z1781,Z2757,(R u15 Z309 15)⟩,⟨(R Z666 u79 79),(R (R Z2005 u111 111) u119 119),(R (R Z3290 u32 32) u60 60),(R Z666 u79 79)⟩,⟨(R u82 Z1012 82),(R (R Z2195 u11 11) u59 59),Z3703,(R u82 Z1012 82)⟩,⟨(R u27 Z1247 27),(R u63 (R u15 Z2398 15) 63),Z3945,(R u27 Z1247 27)⟩⟩,⟨⟨Z353,(R u98 Z1837 98),Z2898,Z353⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),Z2042,Z3395,(R (R u15 (R Z747 u11 11) 15) u31 31)⟩,⟨Z1064,(R (R Z2274 u76 76) u124 124),Z3773,Z1064⟩,⟨(R u82 Z1329 82),Z2488,Z4103,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4110⟩,⟨Z402,Z1854,(R (R Z2909 u119 119) u128 128),Z402⟩,⟨(R u15 (R u12 Z778 12) 15),Z2051,Z3460,(R u15 (R u12 Z778 12) 15)⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3792,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2643 u119 119),(R (R Z4139 u60 60) u124 124)⟩,⟨(R u12 Z460 12),(R Z1900 u97 97),(R Z2963 u125 125),(R u12 Z460 12)⟩,⟨(R u82 Z910 82),Z2080,Z3538,(R u82 Z910 82)⟩,⟨Z1161,Z2339,Z3841,Z1161⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z2732,(R u65 Z237 65)⟩,⟨(R u15 Z630 15),(R u98 Z1950 98),Z3196,(R u15 Z630 15)⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3632,(R u18 Z972 18)⟩,⟨(R u96 Z1217 96),Z2369,Z3896,(R u96 Z1217 96)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1794 u97 97),Z2788,(R u15 Z318 15)⟩,⟨Z695,Z2011,Z3323,Z695⟩,⟨Z1032,(R u123 Z2210 123),Z3724,Z1032⟩,⟨Z1268,Z2458,Z3957,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u27 (R u12 Z1402 12) 27),Z2597,Z4115⟩,⟨(R u1 Z423 1),Z1866,(R (R Z2933 u59 59) u61 61),(R u1 Z423 1)⟩,⟨(R u15 (R u12 Z784 12) 15),Z2055,Z3465,(R u15 (R u12 Z784 12) 15)⟩,⟨(R u82 Z1115 82),Z2309,Z3805,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1509,Z2679,(R (R Z4156 u60 60) u124 124)⟩,⟨(R (R Z511 u66 66) u76 76),(R u34 Z1910 34),Z2998,(R (R Z511 u66 66) u76 76)⟩,⟨(R u27 Z926 27),Z2102,Z3543,(R u27 Z926 27)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2354,Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1751,(R (R Z2748 u119 119) u125 125),Z261⟩,⟨(R u15 Z634 15),(R Z1982 u55 55),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u15 Z634 15)⟩,⟨(R u82 Z998 82),(R u98 Z2157 98),Z3649,(R u82 Z998 82)⟩,⟨(R u96 Z1225 96),Z2375,Z3908,(R u96 Z1225 96)⟩⟩,⟨⟨Z332,(R u34 Z1800 34),(R Z2804 u114 114),Z332⟩,⟨Z719,Z2021,Z3333,Z719⟩,⟨(R Z1044 u17 17),Z2224,Z3741,(R Z1044 u17 17)⟩,⟨Z1288,Z2476,Z4055,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1464,(R (R Z2620 u55 55) u59 59),Z4128⟩,⟨(R u65 Z440 65),(R Z1874 u33 33),(R u123 Z2940 123),(R u65 Z440 65)⟩,⟨(R u96 Z817 96),Z2059,Z3493,(R u96 Z817 96)⟩,⟨Z1135,(R Z2324 u111 111),Z3823,Z1135⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R (R Z2697 u114 114) u124 124),(R (R Z4163 u60 60) u124 124)⟩,⟨(R u12 (R Z588 u11 11) 12),(R u98 Z1932 98),(R (R Z3015 u114 114) u124 124),(R u12 (R Z588 u11 11) 12)⟩,⟨(R Z940 u17 17),(R Z2114 u97 97),Z3578,(R Z940 u17 17)⟩,⟨Z1186,Z2359,Z3880,Z1186⟩⟩,⟨⟨Z300,Z1777,Z2753,Z300⟩,⟨Z654,Z1988,(R u63 Z3266 63),Z654⟩,⟨(R u82 Z1009 82),Z2170,Z3684,(R u82 Z1009 82)⟩,⟨Z1231,(R u63 (R u15 Z2392 15) 63),Z3914,Z1231⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1827 98),(R Z2882 u55 55),(R Z347 u79 79)⟩,⟨(R u15 Z726 15),Z2031,Z3341,(R u15 Z726 15)⟩,⟨Z1053,Z2254,Z3762,Z1053⟩,⟨(R u82 Z1316 82),(R (R Z2485 u111 111) u128 128),Z4061,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1473 u31 31) u61 61),Z2630,Z4135⟩,⟨(R u65 Z450 65),Z1886,Z2948,(R u65 Z450 65)⟩,⟨(R (R Z825 u76 76) u79 79),Z2065,Z3505,(R (R Z825 u76 76) u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3835,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2721 u55 55) u61 61),(R u65 Z227 65)⟩,⟨(R u15 Z620 15),(R u98 Z1942 98),(R (R u123 (R Z3068 u91 91) 123) u124 124),(R u15 Z620 15)⟩,⟨(R (R Z964 u81 81) u91 91),(R u34 Z2122 34),Z3596,(R (R Z964 u81 81) u91 91)⟩,⟨Z1212,Z2364,Z3884,Z1212⟩⟩,⟨⟨Z310,Z1782,Z2781,Z310⟩,⟨(R Z667 u79 79),(R Z2006 u111 111),Z3317,(R Z667 u79 79)⟩,⟨Z1021,(R (R Z2196 u11 11) u59 59),Z3706,Z1021⟩,⟨(R u27 Z1248 27),(R u63 Z2399 63),Z3949,(R u27 Z1248 27)⟩⟩,⟨⟨Z377,(R u98 Z1839 98),Z2901,Z377⟩,⟨(R (R u15 Z748 15) u31 31),Z2043,Z3405,(R (R u15 Z748 15) u31 31)⟩,⟨Z1065,Z2276,Z3774,Z1065⟩,⟨(R Z1337 u94 94),Z2499,Z4104,(R Z1337 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
