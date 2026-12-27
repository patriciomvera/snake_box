import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 90119) (lf 1548429) (lf 5839167571) (lf 3326257)) (node (lf 25840603750411) (lf 1499191) (lf 1008925627771322520) (lf 105563317338136)) (node (lf 118209782161559) (lf 16980091067) (lf 15571108038) (lf 102266795671606)) (node (lf 53328528777241) (lf 1663051) (lf 2007157) (lf 15033368672))) (node (node (lf 9597689991) (lf 97318524510351) (lf 5973385237) (lf 3162443)) (node (lf 1187857) (lf 35737953558581) (lf 68725987057749) (lf 10469531676)) (node (lf 119309428007061) (lf 106115490054320) (lf 130307900137643) (lf 117660227125306)) (node (lf 123708011454617) (lf 7315529805) (lf 7986896951) (lf 123708011454617))) (node (node (lf 110511187370119) (lf 1450159) (lf 531473140380483654) (lf 3162479)) (node (lf 5570256915) (lf 106115288719513) (lf 1843415) (lf 1597470)) (node (lf 3959676955) (lf 1745091) (lf 1941709) (lf 138551351017536)) (node (lf 12282355879) (lf 495439944778072078) (lf 139104664527069) (lf 12282355879))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 66526426882121) (lf 105562780467216)) (node (lf 116558702747794) (lf 102816283967642) (lf 15101206689) (lf 16241279011)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 65428794531923) (lf 117661569302606)) (node (lf 11745452171) (lf 53331750395921) (lf 3244301) (lf 11745452171)))) (node (node (node (lf 1138823) (lf 1433647) (lf 7718199315) (lf 3211577)) (node (lf 43433863667727) (lf 531455546046693414) (lf 6174621722) (lf 123155503644696)) (node (lf 963870385950048390) (lf 139101174472861) (lf 1908841) (lf 113261912113206)) (node (lf 35736342700049) (lf 7181262859) (lf 112434528969722038816768052) (lf 983141))) (node (node (lf 10134610055) (lf 96768768688270) (lf 16443416787) (lf 3277139)) (node (lf 97316511015053) (lf 35737953558553) (lf 68725987057693) (lf 123155772080156)) (node (lf 6789122479188201341064) (lf 581699) (lf 129207784521898) (lf 133053390143546)) (node (lf 1008911880453030032) (lf 7315496973) (lf 66528440164409) (lf 1008911880453030032))) (node (node (lf 1138699) (lf 12953460881) (lf 14564384979) (lf 3309941)) (node (lf 10403094675) (lf 1531963) (lf 1843297) (lf 827422)) (node (lf 85772310036618) (lf 116561924391106) (lf 7449731119) (lf 14362894422)) (node (lf 3288670247) (lf 14027448519) (lf 139104597278908) (lf 3288670247))) (node (node (lf 86321394720907) (lf 133053390700723) (lf 66526963769417) (lf 123154966773776)) (node (lf 30238650343447) (lf 68723839311931) (lf 13060772240729089523746) (lf 102266258800686)) (node (lf 1318945) (lf 5436416009) (lf 531488535422451762) (lf 133054732320846)) (node (lf 15771984011) (lf 14027448521) (lf 3326229) (lf 15771984011)))) (node (node (node (lf 1597579) (lf 61026049810471) (lf 963886882651390098) (lf 3178821)) (node (lf 113809185431687) (lf 101717107957927) (lf 6510321741) (lf 10201530392)) (node (lf 3246879176145877778452) (lf 35738221944865) (lf 61030211084387) (lf 128655075131446)) (node (lf 88521223381137) (lf 129206509461643) (lf 138554908754132) (lf 138554169589866))) (node (node (lf 13355901063) (lf 35737416622121) (lf 16443482325) (lf 3162467)) (node (lf 6493974569610265067656) (lf 66524279136281) (lf 123709890863261) (lf 10469965852)) (node (lf 7969822190145161576584) (lf 1630403) (lf 1639378441399468108) (lf 13087801408)) (node (lf 811043) (lf 13758980237) (lf 545000433883217976) (lf 811043))) (node (node (lf 11476770955) (lf 1466419) (lf 14430036119) (lf 3219847)) (node (lf 12013723795) (lf 32989308600346) (lf 436899747296051232) (lf 16912449566)) (node (lf 3394471143134332141580) (lf 12027664485213765386246) (lf 15906513073) (lf 15704342595)) (node (lf 3288670217) (lf 13893197967) (lf 966766) (lf 3288670217))) (node (node (lf 112710479126669) (lf 4094074931) (lf 123709622509781) (lf 9664659472)) (node (lf 47830836371475) (lf 35738221977629) (lf 827491) (lf 113261375242286)) (node (lf 53328528793629) (lf 14564270279) (lf 134706483716307) (lf 14362124374)) (node (lf 129205167022219) (lf 123709085556881) (lf 3260709) (lf 129205167022219)))) (node (node (node (lf 4764803079) (lf 495422350444281870) (lf 6241820755) (lf 3293509)) (node (lf 927820697673220230) (lf 101167352135830) (lf 6241820701) (lf 95667980976156)) (node (lf 101715631349911) (lf 35737886392352) (lf 495455339820105802) (lf 105565599039546)) (node (lf 123705863938193) (lf 5436448843) (lf 8121147507) (lf 123705863938193))) (node (node (lf 22541666164743) (lf 1369121227842846736) (lf 1761367) (lf 3211625)) (node (lf 7674638256168252850312) (lf 66524816023593) (lf 1135030266232471756) (lf 12214255646)) (node (lf 2080612379) (lf 630857) (lf 16980484331) (lf 12885729344)) (node (lf 30239724216359) (lf 15906480269) (lf 68727262249052) (lf 30239724216359))) (node (node (lf 13624270987) (lf 92484965266054652776169490) (lf 66526426882133) (lf 9663963152)) (node (lf 10182981059645553156114) (lf 846779546229620890) (lf 15101305049) (lf 13825064995)) (node (lf 121508719763613) (lf 13893165191) (lf 15839396016) (lf 983107)) (node (lf 32438747488267) (lf 53331750412365) (lf 3293443) (lf 32438747488267))) (node (node (lf 17043571204103) (lf 3825639445) (lf 119311441666201) (lf 10200834072)) (node (lf 100615582834835) (lf 12953559227) (lf 15638225095) (lf 128654538260526)) (node (lf 35736342749201) (lf 14027399305) (lf 134156727894226) (lf 138552827412566)) (node (lf 1941675) (lf 14027399313) (lf 3211559) (lf 1941675))))) (node (node (node (node (lf 155655) (lf 1941693) (lf 7718215763) (lf 3162419)) (node (lf 43432789794827) (lf 65424767508531) (lf 6241804363) (lf 13087473688)) (node (lf 118209782145171) (lf 139100906021021) (lf 15571108006) (lf 105565330604086)) (node (lf 35736342732817) (lf 5302231115) (lf 68727597867123) (lf 138553498501216))) (node (node (lf 10134560903) (lf 97318524477583) (lf 7852433429) (lf 3342667)) (node (lf 2951623176328392572936) (lf 31339772813337) (lf 53332555767837) (lf 13087506460)) (node (lf 101715631349897) (lf 106115490054304) (lf 129758144512202) (lf 123157785346106)) (node (lf 123708011454609) (lf 5436448781) (lf 7986667575) (lf 123708011454609))) (node (node (lf 110511187435657) (lf 106114751783057) (lf 531473140380483606) (lf 3285391)) (node (lf 5570453523) (lf 12886417590) (lf 1843407) (lf 13825064990)) (node (lf 3959644179) (lf 1679561) (lf 16980484301) (lf 13825065027)) (node (lf 11745419399) (lf 495439944778039310) (lf 139104664395965) (lf 11745419399))) (node (node (lf 1155085) (lf 133602945163411) (lf 66526426882073) (lf 9664225296)) (node (lf 1237015) (lf 1548349) (lf 123709890896033) (lf 983075)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 64329148424243) (lf 123159127523406)) (node (lf 15772016811) (lf 53331750363153) (lf 3326221) (lf 15772016811)))) (node (node (node (lf 1204359) (lf 26941189349391) (lf 102158438002440724053245970) (lf 3277117)) (node (lf 96216999387275) (lf 531455546046693398) (lf 5503533082) (lf 10201374744)) (node (lf 1253401) (lf 16980091037) (lf 1621353596925313064) (lf 117659958689846)) (node (lf 53328528744465) (lf 99740291179273090748661770) (lf 112434676543674628493180980) (lf 16912449637))) (node (node (lf 11208351879) (lf 96768768655502) (lf 14832836821) (lf 3211609)) (node (lf 88520417992841) (lf 66524816023607) (lf 139103322218709) (lf 10469810204)) (node (lf 7969714099905612644488) (lf 614467) (lf 1941613) (lf 12483231802)) (node (lf 319523) (lf 14027432139) (lf 66528305946681) (lf 319523))) (node (node (lf 5033385995) (lf 1581233) (lf 14564384967) (lf 3342709)) (node (lf 12013707411) (lf 33539064487979) (lf 53332555800657) (lf 15704342558)) (node (lf 102264984453258) (lf 1630279) (lf 1648378493627121710) (lf 15033172035)) (node (lf 3825541159) (lf 114912858267791) (lf 139104060407996) (lf 3825541159))) (node (node (lf 9731940491) (lf 133053122240658) (lf 53332287234073) (lf 9664503824)) (node (lf 47830836387863) (lf 33539064504349) (lf 13060808269526108487714) (lf 105564793733166)) (node (lf 18144022470681) (lf 5973286921) (lf 531488535422320690) (lf 13825409102)) (node (lf 102816082649227) (lf 15101206735) (lf 3178789) (lf 102816082649227)))) (node (node (node (lf 1597587) (lf 61026049810447) (lf 1089988771729391762) (lf 3195205)) (node (lf 113811198713999) (lf 101717107957911) (lf 8389402717) (lf 138548666662936)) (node (lf 3246879176145877778440) (lf 35738154893360) (lf 61030211084363) (lf 133053121708086)) (node (lf 106113677893785) (lf 927853687049044106) (lf 16913441010) (lf 16241328242))) (node (node (lf 13356032135) (lf 26941189333009) (lf 14832803989) (lf 3309923)) (node (lf 7674566190327676371080) (lf 35737953542169) (lf 139103322218653) (lf 138548935098396)) (node (lf 7969822190145161560200) (lf 1663171) (lf 16980484331) (lf 113262583201856)) (node (lf 434217) (lf 14832771277) (lf 545000433077911608) (lf 434217))) (node (node (lf 13624254603) (lf 32439284441139) (lf 972895731106496662) (lf 83572547584016)) (node (lf 12013756563) (lf 32438948806682) (lf 53332488683552) (lf 11677319203)) (node (lf 121506840682651) (lf 13893181639) (lf 15638077617) (lf 15705071722)) (node (lf 3825541129) (lf 13893165199) (lf 3162371) (lf 3825541129))) (node (node (lf 13758603405) (lf 3557187605) (lf 119311441764505) (lf 138548129792016)) (node (lf 30238650327047) (lf 68723839311925) (lf 860261) (lf 117659421818926)) (node (lf 18144022437905) (lf 15638012103) (lf 134706483716275) (lf 128657222615126)) (node (lf 1450155) (lf 14027432081) (lf 3309861) (lf 1450155)))) (node (node (node (lf 2617368583) (lf 495422350444249102) (lf 7852433491) (lf 3342661)) (node (lf 927837190414786698) (lf 101167352037526) (lf 8389369933) (lf 100066027552796)) (node (lf 101715631349909) (lf 106115557171361) (lf 495455339820105770) (lf 12482797626)) (node (lf 123708011454621) (lf 6241755211) (lf 8121147479) (lf 123708011454621))) (node (node (lf 40133852274697) (lf 1369129474381381648) (lf 65426915254355) (lf 3309929)) (node (lf 7674638256168252833928) (lf 66524816023577) (lf 1008927826794610844) (lf 12482723870)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 15906726093) (lf 128655746220096)) (node (lf 30239724199943) (lf 1695823) (lf 68727262249020) (lf 30239724199943))) (node (node (lf 11476885643) (lf 92487031301390908245950482) (lf 53332287348809) (lf 95667175669776)) (node (lf 86321931657363) (lf 103366643826858) (lf 15101305041) (lf 14362001443)) (node (lf 6936696433977169445004) (lf 14430036103) (lf 15570960560) (lf 1597560)) (node (lf 58827831894059) (lf 53331750412361) (lf 3326211) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 7852204085) (lf 123709622493337) (lf 95667712540696)) (node (lf 118207768879251) (lf 106115557187741) (lf 15638225063) (lf 133052584837166)) (node (lf 53328528793617) (lf 15638143177) (lf 134156727894194) (lf 15033213024)) (node (lf 1548465) (lf 15101206673) (lf 3162411) (lf 1548465))))) (node (node (node (node (lf 155659) (lf 1941645) (lf 7718232147) (lf 3277107)) (node (lf 25840603750407) (lf 65424767508519) (lf 6174687306) (lf 113259898847256)) (node (lf 118209782145159) (lf 12953559197) (lf 15570878630) (lf 12214362166)) (node (lf 53328528777233) (lf 7181295691) (lf 68727597867093) (lf 15704342629))) (node (node (lf 11208302727) (lf 96218744414351) (lf 14564368595) (lf 3211601)) (node (lf 2951695242168969052172) (lf 66524279136309) (lf 68725987057741) (lf 113260167282716)) (node (lf 119309428072601) (lf 106115489988768) (lf 129758144512170) (lf 12483076154)) (node (lf 1008894837687255184) (lf 7315628109) (lf 66528440393817) (lf 1008894837687255184))) (node (node (lf 109960827576454) (lf 12953460911) (lf 531473140380385302) (lf 3309935)) (node (lf 3025491222364862709779) (lf 12416630936) (lf 1761487) (lf 14362001438)) (node (lf 102814874558611) (lf 1745097) (lf 7449960527) (lf 13826023502)) (node (lf 12282290311) (lf 495439394686681102) (lf 139104597410012) (lf 12282290311))) (node (node (lf 15944059559947) (lf 133603213598867) (lf 66526963769429) (lf 113259361976336)) (node (lf 17044108140563) (lf 35738222026805) (lf 1013430876934635680) (lf 16912449571)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 65428660052019) (lf 13825253454)) (node (lf 12550758539) (lf 12396576851988690042896) (lf 3178773) (lf 12550758539)))) (node (node (node (lf 1597575) (lf 61026184060971) (lf 133605092925651) (lf 3326269)) (node (lf 113809185431691) (lf 531455546046595094) (lf 1810525) (lf 128653061865496)) (node (lf 48932092846101) (lf 1581121) (lf 1908937) (lf 123157516910646)) (node (lf 53330676293657) (lf 129206509478091) (lf 112434676557187076642734132) (lf 133056611369066))) (node (node (lf 13355835527) (lf 96218677297294) (lf 16443449557) (lf 3277145)) (node (lf 114909770817679) (lf 31339772715033) (lf 123709890928797) (lf 128653330300956)) (node (lf 7969822190145161576596) (lf 680003) (lf 68726792478797) (lf 138550948364346)) (node (lf 352291) (lf 14832738507) (lf 545000433883349080) (lf 352291))) (node (node (lf 2730307288387953983499) (lf 1450129) (lf 14430134471) (lf 3252619)) (node (lf 14161191059) (lf 32989308665898) (lf 53332555800609) (lf 16241279006)) (node (lf 1286173) (lf 47834058006599) (lf 15906709713) (lf 15033983072)) (node (lf 2751782921) (lf 14027448463) (lf 1139544861982818492) (lf 2751782921))) (node (node (lf 10537246859) (lf 133053390676114) (lf 66526963769369) (lf 128652524994576)) (node (lf 47832447000599) (lf 68723570860085) (lf 16309379299) (lf 11677491246)) (node (lf 18144022470673) (lf 7047028745) (lf 522480785270915122) (lf 138552290541646)) (node (lf 129205167055019) (lf 14027448465) (lf 3195173) (lf 129205167055019)))) (node (node (node (lf 106662426919046) (lf 216198623455920142) (lf 1744981) (lf 3227973)) (node (lf 113811198697611) (lf 101717107859607) (lf 6510321693) (lf 10469228572)) (node (lf 88520954929301) (lf 35738154893344) (lf 59930564976683) (lf 12214796342)) (node (lf 123705863938201) (lf 1053954476615417994) (lf 16443654356) (lf 138554706460786))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 16443416725) (lf 3342691)) (node (lf 7674638247921714299016) (lf 66524816023605) (lf 139103053717661) (lf 286750)) (node (lf 1269787) (lf 1728707) (lf 15906726093) (lf 117660629778496)) (node (lf 1315106070263562274) (lf 15906611405) (lf 2072701) (lf 1315106070263562274))) (node (node (lf 10403045515) (lf 32439284424723) (lf 1777753) (lf 85771570872336)) (node (lf 14161240211) (lf 103916399648939) (lf 53332488618016) (lf 12214255651)) (node (lf 121506572230805) (lf 14430052551) (lf 15839592656) (lf 16241279043)) (node (lf 7046897705) (lf 936862535504150670) (lf 3187075) (lf 7046897705))) (node (node (lf 1171471) (lf 7852171315) (lf 123709622509769) (lf 85772107743256)) (node (lf 47830836371463) (lf 68723839311901) (lf 893029) (lf 123156980039726)) (node (lf 35736342749209) (lf 14564335817) (lf 134706483585203) (lf 133055269191766)) (node (lf 1548459) (lf 15101206729) (lf 3326245) (lf 1548459)))) (node (node (node (lf 4764917767) (lf 495421800352890894) (lf 5704933397) (lf 3162439)) (node (lf 927837190414786694) (lf 100617260679318) (lf 6241755165) (lf 102265050841116)) (node (lf 119307817394325) (lf 106115288670369) (lf 495455339819909162) (lf 13087752250)) (node (lf 106113677861009) (lf 5167996941) (lf 8121147447) (lf 106113677861009))) (node (node (lf 9740205152083657170950) (lf 12953460911) (lf 65426915254343) (lf 3244397)) (node (lf 1204243) (lf 66524279021593) (lf 1135030266232471708) (lf 12885426206)) (node (lf 2080595987) (lf 1646787) (lf 16980484301) (lf 133053792796736)) (node (lf 10846928731713944436742) (lf 61028331806795) (lf 68727262117948) (lf 10846928731713944436742))) (node (node (lf 13624369291) (lf 92487031319405306755432466) (lf 66526963769431) (lf 100065222246416)) (node (lf 117108525703317) (lf 103366643826842) (lf 15101304993) (lf 15033172003)) (node (lf 8117288054694580748428) (lf 7896134315035445444742) (lf 129757943038128) (lf 16912449603)) (node (lf 10994736881380117200906) (lf 44535523123217) (lf 3350935) (lf 10994736881380117200906))) (node (node (lf 43432789811215) (lf 4094074901) (lf 123709622395033) (lf 100065759117336)) (node (lf 100615582834823) (lf 139101174472891) (lf 15637995687) (lf 11677925422)) (node (lf 53330676293663) (lf 14564270217) (lf 134156727763122) (lf 128657893703776)) (node (lf 1450125) (lf 8265082710607389065360) (lf 3326251) (lf 1450125))))) (node (node (node (node (lf 9518817198302440800262) (lf 1062952877965000844) (lf 5839151123) (lf 3326259)) (node (lf 43432789794823) (lf 252231819058266134) (lf 6174687258) (lf 117657945423896)) (node (lf 963853893275631750) (lf 16980123837) (lf 15168225446) (lf 13087719478)) (node (lf 53330676293661) (lf 5302214667) (lf 68727597867061) (lf 16241279077))) (node (node (lf 13355786375) (lf 96768768688294) (lf 14832804051) (lf 3162451)) (node (lf 2951695242168969052168) (lf 35737953558569) (lf 53332555702301) (lf 117658213859356)) (node (lf 119309428007049) (lf 106115221553312) (lf 129758144315562) (lf 128655343566906)) (node (lf 1008911880453062800) (lf 6241755149) (lf 66528440393785) (lf 1008911880453062800))) (node (node (lf 109961364447366) (lf 11879702673) (lf 531472590289027094) (lf 3277173)) (node (lf 10134659219) (lf 12886417560) (lf 15034138830) (lf 15033171998)) (node (lf 102814874558603) (lf 1745101) (lf 7449960495) (lf 14362001475)) (node (lf 100067236438150) (lf 14027448523) (lf 139104597409980) (lf 100067236438150))) (node (node (lf 1207006483456303114) (lf 102266796662930) (lf 53332287332377) (lf 117657408552976)) (node (lf 17044108140551) (lf 35738222026781) (lf 1859683) (lf 100067235512366)) (node (lf 17044242358287) (lf 7047094345) (lf 531488535422451794) (lf 128656685744206)) (node (lf 15772115115) (lf 14027448525) (lf 3277077) (lf 15772115115)))) (node (node (node (lf 1204363) (lf 61026184060967) (lf 133605092909203) (lf 3350935)) (node (lf 96216999387271) (lf 531454995955236886) (lf 6510321749) (lf 133051108442136)) (node (lf 2066179465188917542920) (lf 35738222010417) (lf 1925227) (lf 12214640694)) (node (lf 53330676293649) (lf 129206375243915) (lf 139104664576213) (lf 15704457322))) (node (node (lf 11208417415) (lf 1450033) (lf 14564368533) (lf 3318163)) (node (lf 114909770817673) (lf 66524279136297) (lf 139103322218701) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 811075) (lf 1639370194860933196) (lf 12885450816)) (node (lf 417827) (lf 15906480331) (lf 545000433883349048) (lf 417827))) (node (node (lf 10403029131) (lf 12953460881) (lf 14430134423) (lf 3187075)) (node (lf 10403111059) (lf 32989308665882) (lf 53332488683600) (lf 983070)) (node (lf 3394471143134332141588) (lf 12027628456416746422278) (lf 15906709681) (lf 1597541)) (node (lf 3825606697) (lf 13893198023) (lf 974959) (lf 3825606697))) (node (node (lf 10537279629) (lf 3825639475) (lf 103972048106303450790821912) (lf 133050571571216)) (node (lf 30238650327059) (lf 68723570860061) (lf 133056612294850) (lf 13087653934)) (node (lf 35736342749213) (lf 14027399367) (lf 531487984525656114) (lf 123159664394326)) (node (lf 129204361715851) (lf 15101206733) (lf 3227941) (lf 129204361715851)))) (node (node (node (lf 2617319431) (lf 495422350444281894) (lf 5973385299) (lf 3260741)) (node (lf 113811198697607) (lf 101167352135846) (lf 8389369941) (lf 10469269532)) (node (lf 88520954929289) (lf 35738154827808) (lf 61030076604459) (lf 138550679928886)) (node (lf 106113677893777) (lf 1679437) (lf 16913440980) (lf 16912449656))) (node (node (lf 13745036271623) (lf 35737416572945) (lf 9003002018649834406036) (lf 3178857)) (node (lf 7674638256168252850316) (lf 35737953443865) (lf 139103053652125) (lf 11677319198)) (node (lf 32437673631771) (lf 1859779) (lf 1941739) (lf 123158187999296)) (node (lf 1368103) (lf 14832738445) (lf 68727329235005) (lf 1368103))) (node (node (lf 11476787339) (lf 63225878470707) (lf 53332287348821) (lf 9663922192)) (node (lf 14161436819) (lf 103916399648923) (lf 53332220182560) (lf 12482723875)) (node (lf 121506572230797) (lf 14430101703) (lf 15839592624) (lf 16241942642)) (node (lf 1400875) (lf 1712209) (lf 3285391) (lf 1400875))) (node (node (lf 17043571204107) (lf 4094107701) (lf 123709622509721) (lf 10200793112)) (node (lf 47832447049751) (lf 11658900734477227950108) (lf 958565) (lf 11677769774)) (node (lf 53328528793625) (lf 15638077641) (lf 133605898215603) (lf 14362280022)) (node (lf 1400973) (lf 123709085524113) (lf 3162407) (lf 1400973)))) (node (node (node (lf 4765048839) (lf 97318524510375) (lf 7852466261) (lf 3211591)) (node (lf 927837190347636870) (lf 1515577) (lf 8389369885) (lf 105563585773596)) (node (lf 119307280490633) (lf 869298094524989600) (lf 495454789460115498) (lf 113262180548666)) (node (lf 123705863905425) (lf 6241787981) (lf 7986896983) (lf 123705863905425))) (node (node (lf 84122371432583) (lf 11879702673) (lf 65426781003847) (lf 3309933)) (node (lf 3422724115) (lf 94300641405253634983526424) (lf 1135030266232406172) (lf 548894)) (node (lf 2080595979) (lf 1679555) (lf 2072813) (lf 12885884992)) (node (lf 100617059360903) (lf 61028197556295) (lf 68726725247036) (lf 100617059360903))) (node (node (lf 13624500363) (lf 102816619585683) (lf 53332287348761) (lf 102264245534736)) (node (lf 116558434312338) (lf 103366643761306) (lf 15101272273) (lf 15704342563)) (node (lf 8117414157133615939732) (lf 1646665) (lf 1990771) (lf 16913031292)) (node (lf 12550791339) (lf 53331750412305) (lf 3227913) (lf 12550791339))) (node (node (lf 43433863553039) (lf 7852236853) (lf 1008925627905638600) (lf 102264782405656)) (node (lf 118207768879239) (lf 12685107357) (lf 15235342503) (lf 138550143057966)) (node (lf 35736342732825) (lf 15638012041) (lf 133605831098546) (lf 133055940280416)) (node (lf 1941681) (lf 1728595) (lf 3244337) (lf 1941681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8623ccc3750691 0x8d418c479b80f6 0x1e7e17383168f3b 0x14023d0c13505b9) (w 0x11e41a447a389da 0x1e960be84d688f3 0xa223d3c2630029 0xcdc29147a98556)) (q (w 0xa7c14c47ab8666 0x1ebe2ce85ae8f5b 0x8b23d8c18f09ad 0x6fc14d47b383da) (w 0xf5c26b47b581fa 0x1ee62b885228f6f 0x16b23ddc26105b5 0x166c37947bd8a12))) (q (q (w 0x168c38a47bf8dfa 0x167438547c18b36 0x8623e1c7c10eee 0x5e433447c583b6) (w 0x99400a47c782fa 0x180e32786028f93 0x1f2e0da825b0bd6 0xd223e6c2e90625)) (q (w 0x16429347cf87ce 0x90429b87d18452 0xb8c3d047d383c6 0x7d40fc85c68f43) (w 0x1f5e17483148fab 0x14cc2aa47d982fa 0x1d0417d872c8fb7 0xc2418187188fbb)))) (q (q (q (w 0x1d2400a47dd8fba 0x1c8c18187828fbf 0x1f8e3af80148fc3 0x523f2c7310029) (w 0x1c7400a47e78e9a 0x1fae0fd83268fd3 0x177430d47ed8646 0xd223f7c5f50676)) (q (w 0xc923f8c4af0956 0x1fce18385cb03fe 0x89a23cc47308f1 0x94416747f58382) (w 0x1de42cd87968fef 0x1dac2ce87088ff3 0x1cd42d187028ff7 0x1ae42d186c48ffb))) (q (q (w 0x200638380148fff 0x1dda401c23d0649 0x201639a870b0556 0xa72403c5a30e2d) (w 0x117438a48098382 0x1e02405c70d0e16 0x203638687370556 0x6d430486510bd9)) (q (w 0x1dbc2cd87808c13 0x9742eb8604901f 0x184419d45d78be2 0x204e18383249023) (w 0x1c8440ac59b0e55 0x1b142cd86ce902f 0x11de23b87c29033 0x206e35c859d0d9d))))) (q (q (q (q (w 0x17760da85dd0be9 0x17d619d82790c36 0x20760f580950459 0x5440fc0550459) (w 0xb7c16d80d30522 0x7cc16d482183be 0xb6a411c2f90642 0x89a412c2dd00b6)) (q (w 0x7b4293482783da 0x1cfc2cc873c9053 0x1c0c2ce873e9057 0x20be2ce8780905b) (w 0x91419048318e1a 0x20d627685249067 0x121a41bc4ed0afd 0x14f42ac4839880a))) (q (q (w 0x20f612583249077 0x704282483f860e 0x210e0e0822c9083 0x211636185450d95) (w 0x211e17482e70d65 0x212635782e70e51 0x1b0435d881d0029 0x212e202873c903b)) (q (w 0x213635682f50f21 0x213e37585490e65 0x214619883370a0d 0x1564429c1f9044d) (w 0xafa42bc24110ab 0x18263c482bf8c12 0x207e0f5881f05bd 0x5242cc6ef0029)))) (q (q (q (w 0x4e4354485b8e8a 0x2540f5822890bb 0x12dc185816290bf 0x3e412f829890c3) (w 0xdd41bd855a90c7 0x17429384ee90cb 0x117437e48678022 0x151c3be48698de6)) (q (w 0x127c3c1486b8dea 0x80c293486d8d52 0x160c2d8486f83ea 0x21ce17a831490e3) (w 0xbbc43ac1db05a1 0x21e623185b090ef 0x16f243dc257059d 0x21fe254887d85ea))) (q (q (w 0x15a2440c46d0b61 0xbbc2df488384ae 0x221e0eb821c910b 0x222616e81f505c1) (w 0x17ac445c64f0ba5 0x16ba446c1b5000e 0x160c367488f8a12 0x224e11785589123)) (q (w 0x1a448c8910da1 0xa3a2e9c5d50ba6 0xac444045d584a2 0x22562c085ba9103) (w 0xb4244bc2570599 0xc5a44cc22903ae 0xb8c18a489b845e 0xa3244fc2dd113b)))))) (q (q (q (q (q (w 0x8bc18c48a1836e 0xaa415586909147 0x1cac0ed86fc914b 0x1b9c15586ea914f) (w 0x22ae15885b09153 0xb4a456c3e90691 0x14ac2df48af84ae 0x22ce17785bc9163)) (q (w 0x14a245ac4a90b71 0xff245bc05b00ba 0x22e62ab855906ee 0x149245dc2ab0631) (w 0xb9c18a48bd8a66 0x230621884ba917f 0x1722461c2570511 0x1712462c58105c6))) (q (q (w 0xaac35e48c78a66 0x1cc4155875a9193 0x2336074828a9197 0x16042e448cf8562) (w 0x8a2469c48d11a3 0x146246ac1f503f6 0x16042e348d78a56 0x21d643a86f291b3)) (q (w 0xa2246dc50d0aa9 0xb8c18b48dd84a2 0x238621885ca91bf 0x1844313c64f0c4d) (w 0x23962c085b091c7 0x1db2310c64f0c41 0x14242d948e78b06 0x23ae158873e91d3)))) (q (q (q (w 0xd22476c42b0691 0x159a477c47108ea 0x14ac2dc48f18b06 0x23d6293873a91e7) (w 0x15aa47bc07f0431 0x139c28c48f984ae 0x1a0e341801491f7 0xcec003888b0c21)) (q (w 0x170e2e185968c23 0xd22445c2c50645 0x98414e48fd87ea 0x240613082e091ff) (w 0x6d2481c2f905bd 0x16042de47ef8fde 0x241e21685c4920b 0x16fa484c13b0d4d))) (q (q (w 0xdc41ae490b893e 0x12f41a384be86e3 0x12fe1eb83c0897b 0x134a486c4310af1) (w 0x175c0da490f88be 0xecc1db80b48baf 0x108c1d487ee876f 0x16f42df82b50572)) (q (w 0xea618a814f02a2 0x2202488c48d09a5 0x9842bf48818b3a 0x245617482ce9227) (w 0x184248bc5990ba1 0xea248cc383070e 0xea60b782f50272 0xb4248dc4ed0af1))))) (q (q (q (q (w 0x64c191491d826e 0x24860a08488923f 0x184620384010c21 0x248e23e847b0691) (w 0x249611785090ab5 0xaec493c3190b66 0x23f61f788fc9253 0x24ae1c281390911)) (q (w 0x156c496c1ff0aa9 0x24c61c2851e925f 0x21942ab85410691 0x24d61ef84d69267) (w 0x24de075845f0889 0x110249cc4930911 0x15242e8493b88ba 0x176c3078622927b))) (q (q (w 0x15ea311c0070716 0x9442be493f84c2 0x250e12783269283 0x25024a2c0ed0889) (w 0xf7c1e049418b02 0x11124a4c07d128f 0x1254269494b81ee 0x253e1ed84d6929b)) (q (w 0x134a4a8c46d09a5 0x12a426949538926 0x255e181869892ab 0x19ea30dc61b0675) (w 0xc2448f4959825a 0x2576019850292b7 0xc524afc1010cf5 0x13524b0c2e9031a)))) (q (q (q (w 0x124c267496387ae 0x259e0bd84d692cb 0xb3a4b4c1f10f91 0x1ada4b5c2ef0276) (w 0x634269496d8272 0x25c60a0891492df 0x1112455c4631155 0x504243497381d6)) (q (w 0x25de0b884d492eb 0x1baa4bcc3810909 0x25ee0b4817d064a 0x162c30c862f0c91) (w 0x21a4269497d8676 0x26061c0852892ff 0xd7230ac6150675 0x260e28085030066))) (q (q (w 0xd6428349858a12 0x26260a082d0930f 0x13524c5c135090d 0x504169498d8926) (w 0xcea4c8c6e9131f 0x165c2bc46198c32 0x26561f985589327 0x1ada4cbc17709a5)) (q (w 0x7cc2ac499982fa 0x1ba24cec5271337 0x255e0a0813912ae 0x196a471c8e30675) (w 0x5f40bd86eb049e 0x268607b828a933f 0x12224d1c9630ab1 0x37421b49a58276))))))) (q (q (q (q (q (q (w 0x148c02f8392934f 0xaec4af49a98a4a 0x1712454c6eb1152 0x1bfa4afc58f0956) (w 0x26ae24684930b8a 0x155a4d6c48d09a9 0x1fc42e249af8a12 0x1adc0f389909363)) (q (w 0x13b42bf825103ae 0x121a4c8c537106a 0x26d634c89b38272 0x26de14c802f052d) (w 0x10424dcc0cb01c1 0xcc41ae4411866a 0xe4e199839286bb 0xe52209c3350825))) (q (q (w 0xcc41b843958666 0x170e21885c286e3 0x162a285c4f30a15 0xca41a8458b89ee) (w 0xe2e195838a86a3 0x16320eec1ad03b9 0x13dc2c4458d89ee 0x9760d7825c8b13)) (q (w 0x96212dc1af04b5 0x13d42984259835e 0x14be27a852e8a63 0x6f2205c32d0815) (w 0xca41a741bd8356 0x13ae0d884ea869f 0x2182274c1b109d1 0x6bc3e5486180e6)))) (q (q (q (w 0x182637186088f97 0x2462311c32b0c45 0xcb430849198656 0x252e2d1894a8c23) (w 0x1a4ddc5a30ba1 0x176c00345d98bb2 0x176e2f581b4800f 0x6d22f5c5ed0369)) (q (w 0x17c40da45ed8bde 0x6d62f981b48bdf 0xcea2f8c6130675 0x19142a5433b8c2e) (w 0x152e320854a8be7 0x1872309c64f0c61 0x193c2fb46178c9e 0x17ee32785fa8bef))) (q (q (w 0x17aa2a5c64f0a95 0x19442f845eb8ca2 0x177e32685de8be3 0x18522f6c64d0bd9) (w 0x190c2f746158c9a 0xcee321833a8bdf 0x18622ecc62f0bb1 0x183c2f146198c5e)) (q (w 0x17a630785e88bc7 0x18022fec60f0bf9 0x183c30346018c1e 0x1836307860c8c0f) (w 0x13aa003c60f000d 0xcbc27444eb865e 0x13a627884ea865f 0x52197c4f1065d))))) (q (q (q (q (w 0x1d3c00a44eb866e 0x187636080148c1f 0x52317c7570029 0x1d4c00a46318eb6) (w 0x190e2ce87a88c83 0x24d2322c05b10cd 0x116430c464d82f6 0x59c1e2445988c2)) (q (w 0x111a0b3c48b088e 0x714133464f81ee 0x541ad84108ca3 0x7d42e547a981ae) (w 0x104406b857b0b2e 0x130c1c98347075a 0x20d4291805f0982 0x219e29b899109da))) (q (q (w 0x15e420880d70af5 0x26f61c28484926b 0x5224dfc3b50ab1 0x22224e0c2dd00b6) (w 0x1e8424349c381aa 0xba418b47a18b7a 0x271e0a082ce938b 0x5044e4c3850915)) (q (w 0x273622c81b49397 0x15fa486c4271219 0x1742214c57b0852 0xaec18a49cf8a8a) (w 0x146028815c93a3 0x1be2485c2ef1215 0x1efc2e849d3939e 0x275e182832493ab)))) (q (q (q (w 0x27524ecc49f1255 0x130c37885450982 0x2612433c8670df2 0x165c2be498589ce) (w 0x276e0e2829a93ab 0x17424eec8a30ab1 0xffc2be49df8b3a 0x278e29588fa93c3)) (q (w 0x172a4f2c2bb0b61 0x9443d649e78a86 0x25b64b684888f5b 0x1adc4f4c4051365) (w 0x159a4f5c4c10de6 0xa7c19149ed89ce 0x1a6424689ea93df 0x1bec3778349095a))) (q (q (w 0x158c24349eb90ce 0x27ce26086f293e3 0x27d62df852b0ab1 0x25aa4fbc13b090d) (w 0x4ec17785bd13e2 0x27ee29b855893f3 0x15aa4fec3150dd5 0x110a3d0c7a104a2)) (q (w 0x280623189ff81d6 0x280e0ca867b0d6e 0x2562502ca010cf5 0x1bac14f88a90576) (w 0x25664ff86b69153 0x1bc2503c4051401 0x16645034a0993a6 0x282e2cc8958940f)))))) (q (q (q (q (q (w 0x21c2506c02b0029 0xbe441e4a0f8b32 0x26a42a689829423 0x151437c89ed1427) (w 0x159a50ac5830ba2 0x284c2e284e70b02 0x17442a286f90a66 0x1bcc20285990dde)) (q (w 0x285437f4a138de2 0x130437984051426 0x1bbc26184e50de2 0x1bec37e859913d6) (w 0x115450549eb90ce 0x219c37d86f3080a 0x159c4c285ac9417 0x282c33d49858b32))) (q (q (w 0xd244f5847108f6 0x27a2238c6fd0dde 0x3c448c49e9893e 0x122c1df844701ea) (w 0x1adc34c81390ba2 0x118c230867b032a 0x1102230c6d30dee 0x4e42e8848b077e)) (q (w 0x11840ca86b70d32 0x1b4c4ac867a8da7 0x1bc42cc840508c2 0x186431f44618986) (w 0x11844f946d38a5e 0x1bec3778349082a 0x118637e847110ce 0x122a238c29f0631)))) (q (q (q (w 0x245c37e4919826a 0x27ae29b855692b3 0x26d24f9c49f13f1 0x1014230848d0962) (w 0x121a4fcc8670df6 0x1392505c139093e 0x1bcc35b89f907de 0x28124fcc4610982)) (q (w 0x127c4da4a05832a 0x165446349b58d32 0x17442a286f91427 0x101450289b50dfe) (w 0x137426086f30d6e 0x16643788461068e 0x27e443386fb0dfa 0x14d43de855493f3))) (q (q (w 0x26123dec5830b32 0x1bbc26086f3080a 0x219c37d858308aa 0x14f423049858dfa) (w 0x28562ca85c4940b 0x12bc4338347140a 0x27e44c286ff08c2 0x172c185869888c3)) (q (w 0x148c4bc848d092a 0x14dc4c883ff09da 0x1efc37d8a09130b 0xc2c2e549f98dfe) (w 0x1234504c53d140b 0x15e250bc4950d32 0x163c20689ab13c6 0x28663778a170692))))) (q (q (q (q (w 0x156250dc18709a5 0x133c1eb8a1d83f6 0x61c1ef84d0943f 0x92c12686eb0cb6) (w 0xecc25b85590d32 0x14f4268ca1f0b96 0x287e50f85c69443 0x287a471c8e30815)) (q (w 0x10342bc84e711ae 0x286451083490b1e 0x1bec3778545070a 0x25e64bc852291af) (w 0x1bec46b89850df1 0x235e37f86f113f2 0x14dc4c2c1e70a49 0x12141de84ce93f3))) (q (q (w 0x14cc5024a1f8ba2 0x25642a286f91443 0x123424a8a238d32 0x142a512c6f10dea) (w 0x267c35b41d583aa 0x133c26983d70ab2 0x151437c8533144f 0x1bc437a8a2512b2)) (q (w 0x235e37a88d70dfe 0xb8c18488a913f9 0x26ac50a85cb086a 0x125434c848d0dfa) (w 0x25642a286f90a66 0x13362af8869099a 0x22a625a84b70691 0x1bac18489ab8b96)))) (q (q (q (w 0x1bbc0b8817d0d32 0x1564126865a93fb 0x289626a83d707be 0x27f629989fd0d6d) (w 0x4e44ab89ab0d31 0x255e24486b70dde 0x1be429989fd1449 0x1bc426689170a8a)) (q (w 0xffc4bc44cd8dfa 0x255a4bcc99109da 0x255e4bc86f9070a 0x10344bcc8fb0af1) (w 0x1be41a483850b1e 0x1bbc29585370a7a 0x1bec43486f112ae 0x172a4fec6ff099a))) (q (q (w 0x28a62ac8a2583f6 0x26a429183ab075a 0x151437c84ed0a6e 0x269a515c6f10dde) (w 0xd22516c58f081a 0x1a645168a17942e 0x28ac4fe848d092a 0x11b433d84cd0df6)) (q (w 0x1bd437788d710d2 0x274a266c6ff0dfa 0x1bf42cc86ff0a66 0x241e215890691af) (w 0x28541d683b31339 0x151437c89070692 0x1bbc2af88d7122e 0x25e246bc6ff0dfa)))))))) (q (q (q (q (q (q (q (w 0xd241c2858f084a 0x14ac29b853d0df2 0x115426849798dde 0x1bbc4bc89070692) (w 0x1bd446b86fb1456 0x134626686ff0de2 0x1be446bc545122d 0x241c50a499d8a66)) (q (w 0x1bf42af899d13fb 0x28ac4bc86f0933b 0x285a4bcc6ff0df6 0x12344ce8979120e) (w 0x1bd437784cd09a2 0x171a266c6ff0de2 0x5f437583090b2a 0xd1450a84bb0d6e))) (q (q (w 0x1bfc26685330686 0x20f437544d18992 0x14bc2dc49799332 0x14be31e852e9333) (w 0x26761aa850d0a01 0x13461dd84d109a9 0x134450ac16909a9 0x13462a286f90abe)) (q (w 0x13340c8896d0d31 0xf7c2aa865b0a1a 0x14cc26883d7077a 0x1be426483bb0dfe) (w 0x11b433d89590a8a 0xc1434c44d18dfa 0xb8c4bc496d8dd6 0x121a4bcc5830b7a)))) (q (q (q (w 0x25e426a4a1787fe 0x185431e899892f3 0x1bb437b83d91457 0x28544bc4a2f8a8a) (w 0x11a42688583145e 0x134637e895908ca 0x13324bcc24f0649 0xf5c0b485550a1a)) (q (w 0x14cc26484cf09a6 0x151437c83bb0dfe 0x1212266c4d112b2 0x266431e86150806) (w 0x15141de83db07b2 0x1bdc26684cf0b06 0x13444ac86fd0dda 0x125451186fe8807))) (q (q (w 0x100e201848d0926 0x100c37d89570dfd 0x13461a189a8899b 0x102a30ac4ed1339) (w 0x14dc37c463d8182 0xdbc2aa4957939e 0xddc2ab495986e6 0xeac4cd49998ab2)) (q (w 0x20d427685231352 0x1bbc4e786f912ae 0x255e20186fb0776 0x14ac2dc853f0dfd) (w 0xd6c0e28506942b 0x26441c7840f10b2 0x1bbc27685231352 0x169450a84cc871f))))) (q (q (q (q (w 0x1212266c6fd12ae 0xcec31489390c7a 0x1bb437b85b90a5a 0xc2c25d4629870a) (w 0x114c2b885c50b8e 0xd0c1a28959133a 0x1be431486ff099a 0x1b9c0808a15071e)) (q (w 0xeec4ab859d0b4a 0x117423484550992 0x100c37d886908ca 0x133637e846d0cf6) (w 0x1bfa314c24f0ab5 0x106c1a485b90a7a 0x18f629586ef082a 0x1bea377c4ed1325))) (q (q (w 0x274c50f83ff1322 0xe3a42cc4cd0806 0x18f4471438f8a6e 0x1bdc24484850182) (w 0x23ec4ce40c18dda 0x133c1ed83d90182 0x166c2e784cd0a56 0x1b9c1c786f9070a)) (q (w 0x21643df86fd0b3a 0x289c1dd84030df6 0x13b429140c1899a 0x16cc13d858a871f) (w 0x162e2068578899b 0x1464273899d1431 0x14ac29b86f9070a 0x162a31ec4930dfe)))) (q (q (q (w 0x13342d6458b8b1e 0x3042e7863c899b 0x100c37d89570f7e 0x125434c848d140a) (w 0x30606084930dfe 0x6d2201c16909ad 0x7542d8463d8572 0x5f418a41d58b5a)) (q (w 0x21664dc812e8df3 0xdce28383730a05 0xc5247dc2fd05bd 0xf5c2aa4957853e) (w 0x14cc3dc88c69323 0xe3c1d689a88f73 0x15cc2e349a989da 0x28561dd84c6940b))) (q (q (w 0x1f6a50cc26b05c1 0x172a50fc37506f6 0xb7a511c5330602 0x28be0f88a27828e) (w 0x115423e89ff0cf5 0x18cc197856688fb 0x121c24d84970c32 0x118435b835f0282)) (q (w 0x143c1dd86ed0dee 0x1efc20286ff0b06 0x1bf406086f50de6 0x1ba43df89d30df6) (w 0xd7e06086f510ce 0x125e1c9800f0821 0x26d233dc48d0f41 0x30437a86fd1406)))))) (q (q (q (q (q (w 0x1ba637984050f7e 0x11f4374867b09c9 0x1adc202846107ea 0x1bf41dd86fb0b06) (w 0xd7c3df86f30dfe 0x16f21afc0c10dea 0x127c1d4447d8b56 0x16ae286892e8753)) (q (w 0x219c1af467b87ea 0x270a1afc0c10dea 0x79c16f46e981ae 0x1bd4260835e8def) (w 0x14343ed435f8182 0x16641fa89d30f43 0xeec1af84610dfa 0xd7e37d80c10dea))) (q (q (w 0x382230c261052d 0x31e0988133018e 0x30437a886706bd 0x4ce1c283c08183) (w 0x27721afc59b0ba1 0x177432546fd8a66 0x219e12785588f7f 0x140c2808033038d)) (q (w 0x26d6136829c8a07 0x1e924e1c5350a45 0xecc3cc49d388aa 0x14d42aa47998856) (w 0x14e443785ca9407 0xb7c069826a9463 0x97c14e426b85b6 0x28d627c85229467)))) (q (q (q (w 0x159c0fa84e70a49 0x1f6a51bc5c50b02 0x23f45014a3991fa 0x28ee1eb85589407) (w 0x98451ec1e705b5 0x290610185c8947f 0x24ba521c1411271 0x276a522c4d507ae)) (q (w 0x98416e49db81fa 0x292603780b0948f 0xc82525c53f0b8d 0x18841c54a4d85f2) (w 0x14e42e3438b9022 0x14dc12685588c43 0x110400e834e949f 0x241c23f401d8886))) (q (q (w 0x270a220c533143e 0x160c2de49c3871a 0x187e2f8861e94a3 0xb6a529c3450975) (w 0x19242c44a5585fa 0x1efc2c44a578c32 0x9fc20f8a568f7f 0x22b213fc5bf0b72)) (q (w 0x241c1a448ad87ce 0x11fa52cc533143e 0x11252dc343068e 0x92c2ac4a5d804a) (w 0x1564101832494bf 0xb82531c24b14c3 0x25b44bd4a6584ca 0x25b64cf817d02e2))))) (q (q (q (q (w 0x1bc4262897f0de9 0x1adc37a896d0182 0x25ee128857a92db 0x14124bfc593086d) (w 0x1bfa4cfc1c506b2 0x299e4b686f50926 0xc2c534c53f0b95 0x1a64536c48d14d7)) (q (w 0x1bd44b68a67092a 0x186432484cc8d33 0x19262028442899b 0x19224b6c7c905b9) (w 0x284a533c59f01d6 0x94414b4a138fe2 0x30426186f094df 0x14fc2aa40c18d32))) (q (q (w 0x29c624a84888d33 0xc82539c4050909 0x100c1934a75845e 0x29de4a6869a8807) (w 0x29e638885450e11 0x17d253dc9530e2d 0x53c0e783a30842 0x75c10c442182a2)) (q (w 0xf0c21e84d68beb 0xaec38a443d8ba2 0x29fe24a84d494fb 0x135a540c4ed0a51) (w 0x11943f74a8388be 0x2a1e44d8228950b 0x2a2615a82f30629 0xbcc18a827b0b79)))) (q (q (q (w 0x2a3611885da9517 0x2a3e09e813f0bb1 0x5c438183090d35 0x12b41a44a9182fa) (w 0xe842984a938962 0x286e24a8a1a8a63 0x2a5617282b30629 0x6d241dc3f31075)) (q (w 0xae42ee4a978462 0xdec49688649533 0x88c0e3437586ea 0x14142ad837b8056) (w 0x2a6e15d8318925b 0x131452dc4c314b5 0x2a7638885450e12 0x17c54fc2410451))) (q (q (w 0x215a550c3d1072a 0x2a841ea892d09f6 0x1c242a386e70af2 0x1c5a496c7110a8a) (w 0x5ec550c9530a7e 0x24c1bd865d0ab2 0x27f43e38a7a86f7 0x914123854f0e06)) (q (w 0xf541ca805f0452 0x13bc280850706f6 0x10ac2168425125a 0x1ae43868a9d0692) (w 0x151437387090986 0x115438387110a8e 0x80c2ac437b86ea 0x1c0c1278a60872b))))))) (q (q (q (q (q (q (w 0x5a40bd817d0cba 0x27f64a986b9125b 0x1ef449189ff0cf9 0x130438586b9080a) (w 0x1c1c38a89fd0e1a 0x1c4c1bd85cf08aa 0x91c326865c8f7b 0x1c2435c85490dce)) (q (w 0x284c3868441098a 0x241c383837508aa 0x1c5c29985590a66 0x15e2220c37b0f7a) (w 0x1b9a212c42d084a 0x20d4384821f0a92 0xd2429a89c30ab2 0x11042768507084a))) (q (q (w 0x87e1bd83750e0e 0xdee33e89230e19 0x1ae2220c08f0455 0xfbc32e870d0c9a) (w 0x1ef610f845507e6 0x1c3438b83d712c9 0x1e6422a84df118e 0x1ef41a4842d043e)) (q (w 0x8a23dec70706ea 0x8d44e24907848e 0x1c241f5821e93fb 0x154411449ff8f7a) (w 0x10922a8c1ed1052 0x2a4426b4a1389da 0x1e641eb84550b92 0x124c38b842d0e0e)))) (q (q (q (w 0x27fc38683d7099e 0x27fe22a821f0d72 0x87c1ba87070f9d 0x1ef64ff87bd0e12) (w 0x1f3e27d85530455 0x1c341eb845512cd 0x87c1f6865d07d6 0x1ef438885450e12)) (q (w 0x13e42aa421f8d72 0x87c4e183e70a6a 0x1c2c4b9867c8aab 0x115438388ef1246) (w 0x1ef610f834b0b9e 0x259426983d71259 0x296438b84550926 0x1c3435c85550e0e))) (q (q (w 0x1ef435c45558986 0x8ac0f9822c8f7b 0x10ac261847e925b 0x11fe10f835706ea) (w 0x259610f835714b5 0x224c4b3c4551541 0x224e3de870d062e 0x156c27e83d30455)) (q (w 0x173453d4973848a 0x224c38682e312ce 0x10b423f84550f7a 0x1c0c38383750692) (w 0x1c442a386e712e6 0xdea23fc21f0aaa 0x1c0c23f817502fa 0x1c1c4b286b912e6))))) (q (q (q (q (w 0x1c442a386e7043e 0xf2410f437b8aaa 0x91c115437b86f6 0x19741ef87b088ff) (w 0x155612282470e06 0x152437384550ab6 0x274a2e6c37b0e12 0xa7c20147b187ae)) (q (w 0x1ec438185cf0b62 0x115450987130b06 0x10b446387170e2a 0x1c4438383490856) (w 0xff412383d70a8a 0x1b9c26483750b9a 0x1ae41bd87090a92 0xb422583708807))) (q (q (w 0x100c2aa84fd0456 0x1524373821f08aa 0x15621b8c37b0e12 0x15542a287110a6a) (w 0x155a201c5490dce 0x100c1d58555146a 0x1b9c1b88535043e 0x1c242a287110a92)) (q (w 0x15621b8c45506f6 0x152437384df0482 0xdec38483710e1a 0x9144f287028807) (w 0xb401985830456 0x284c1ae867d0e26 0xd2447789230e2e 0x1c3420185350a66)))) (q (q (q (w 0x1c44373871506e2 0xdec38485450a92 0x1c1c2e78375043e 0xebc1c9403388aa) (w 0x275a10fc5290a4a 0x99416e43718492 0x584064816486eb 0xdee0ff85ca8193)) (q (w 0x34c16d440383f6 0x167c324442d85be 0x574100815e8aab 0x192609d88768b9b) (w 0x1a523d8c3850911 0x76c28d47bd830a 0x21de45085068a37 0xff2449c1db0a3d))) (q (q (w 0x34400a48a18756 0x23be133857e918f 0xa6a4b2c1eb1431 0x7e42ab49678382) (w 0x274e0e3850692e7 0x19a24f2c1830f3d 0x148a4ffc23507da 0xc62509c52903f2)) (q (w 0xed425d4a19900a 0x293251ac5c90b8e 0x76c1664a5b8496 0xac016850694c3) (w 0x2a460db821694f7 0xb32537c1b714dd 0x8d418b4a9d84a2 0x196032888c9543)))))) (q (q (q (q (q (w 0xebe29283af0a51 0x2a8e03f80890cad 0x2a8c361807b0cc9 0x1af40bd86609547) (w 0x4dc3524aa58e6e 0x2aa638f8aa78d86 0x1af2555c5370a49 0x1872556c7330112)) (q (w 0x89c0158055085a 0x2abe0ef82df0452 0x8a411380551419 0x2ac616f842d141b) (w 0x10142b54ab383be 0x171c2188594956b 0x165a55cc5cb156f 0x159a55dc57b0852))) (q (q (w 0xf7c26a4abd880a 0x2b0614882c2957f 0xd2561c3df0265 0xdcc1ae403586b2) (w 0x2b1e1c28938958b 0x288a564c4ed0a0d 0x2ade1808539156e 0x9aa565c34b0a0d)) (q (w 0x23842ca4acd8602 0x238652085c48b2b 0x29060ef88d505bd 0x1aca2cac5950b25) (w 0x19d2567c493092a 0x156a568c6b108da 0x125434e4ad391fa 0x6fc14e4ad58e46)))) (q (q (q (w 0x2b664a6869e95af 0x19ba56dc8e70ed1 0xb7a56ec6730b06 0x7b410f4adf80ae) (w 0x27862c089e095c3 0x1042436cacf10d9 0x70c1154ae38982 0xfdc1a44ae594f6)) (q (w 0xbc11543f787e2 0x231e4638ae78052 0x22a41d987f10975 0x172c3ea8ae98862) (w 0x3023eac1f503f2 0x2bb62a38aeb8382 0xf2577c1e31555 0xff201ec36b002e))) (q (q (w 0x1f541134af1868e 0x7e40ff822695e7 0x2a8c2a4821a95eb 0x143434c88ad0d86) (w 0x1a660db86c1068a 0x1ada57bc53f11b5 0x266411782410d32 0xddc1b783f90a0a)) (q (w 0x1a6629f8af706ef 0x172a57cc3b30975 0x29fa574c5c715d2 0x1af457dc6c7030e) (w 0x2bfe2cc86ce95fb 0xf5c2c788fd15f9 0x26c457e4b018d82 0x1a5457f86cd1602))))) (q (q (q (q (w 0xf5c574830b060e 0x28724d8c53f0d82 0x2bf64d88a1d8a7e 0x1b2c3618aa31585) (w 0x195c35b8527098a 0x93412081f31032 0xd2436383ad0ab2 0x171c2e584310fe2)) (q (w 0x14fc36089b115fa 0xdda34cc6990b9e 0x8d44f243778a7e 0x1a5432b83010d76) (w 0x2ba418386bd0616 0x26c6360853f06ee 0x2aac561c4fb044d 0x2ba40fd855703ea))) (q (q (w 0x26c435b83770d82 0x211448b49b18a7e 0x1b3436789b115fb 0x1fc447e85c50b1e) (w 0x26c6360853f06ee 0x28c457fc8450ba1 0x26c41fe88a10766 0x1b1a34cc3770d32)) (q (w 0x60c34c83eb14fe 0xc2c34a83d70cae 0xddc57483070d7a 0x2bea34cc6c10a7e) (w 0x1a5435e869907f6 0xddc574830b060e 0xdde29f86c107ae 0xd2234cc4050add)))) (q (q (q (w 0x206c2e849b187f2 0xe3429d838e9463 0x130c49d86c6871b 0x1a5417181628a77) (w 0x1b141ff853a95f7 0xe3c0fc85288a77 0x25ac34a4b0189da 0x7d40fb81631607)) (q (w 0x1492582c6bb04a2 0x1b1c2498b0511e6 0x18743e480d30986 0x163c3688b010722) (w 0x14ec2bc8581086a 0xe341a4890d0852 0xd641a986cf1032 0xd2c27686c106ae))) (q (q (w 0x1ea4514899286a7 0x26a41c983470756 0x1b041a9805f0a42 0x2c208435789da) (w 0x103c30e438d86ba 0x13441c6453b86b6 0xd5c2bf84290a76 0x13b4360852100be)) (q (w 0x14cc4c9435786a6 0xd4c1a28355092e 0x13b41ab83af0a4a 0x16ec24f8afa871b) (w 0x1b442c084350b72 0xd74206858b0af2 0xe4c004805300ba 0x14ac1c68349121a))))))))) (q (q (q (q (q (q (q (q (w 0x1b041ab8525075e 0xd4e580835309da 0xd221abc22f0169 0x18721c6c5350a1a) (w 0x2aec06b84978ca2 0x141c2da81e703d2 0x274a268c35309da 0x141c24b800b04c6)) (q (w 0x14ee1bb8558892f 0x125c2bf84d10da2 0x7e40f981e303ce 0x2aac1a984ed03d2) (w 0x21a437a435389da 0x1cac231867e892f 0x1174231868889a3 0x1a4422f87808ca3))) (q (q (w 0x11b434348698ca2 0x35c1364a298ede 0x28a43bb4afb8aea 0x12544fb486990d2) (w 0x2c161c2879093ef 0x2c1e347845f0efd 0x8f4584c3070641 0x15e02b82269617)) (q (w 0xa6c14b80d104d9 0x2c360fa87f484db 0x8aa3e8c1ef0fa1 0xd4c366405780ae) (w 0x63c3634b0f8b32 0x25323e3c7c70cae 0x75c2934b1182e2 0x2c563e185d09627)))) (q (q (q (w 0xbbc58bc137059d 0x2c6e2a385d09633 0x13ba3e2c5470f89 0x1f1c55244ef866e) (w 0x19463288a28954b 0x2b5a01ec1cd0079 0xcd43d441cd820a 0x28a62398a2c8f53)) (q (w 0x295a471c32d11c5 0xcac1c54a2d89ee 0x295e0c389548717 0x21da455c5a31155) (w 0x2404e48778b3a 0x17c1c9409b8136 0x28a204ec5230a4a 0x151c28d4a29896a))) (q (q (w 0x259600789648a37 0x2802498c5451261 0x6344e84a018b36 0x2b5e0df89b493a3) (w 0xd7258ec49f14a1 0x25763d184ed12ba 0x19ca58fc2c50641 0x1a92590c76d07be)) (q (w 0xe4a591c65507be 0xa414d4b258756 0x2ca606a857e964f 0x2102595c05b1419) (w 0x20d2596c5090696 0x23942e34b2f83e6 0x2cc6202848a91cb 0x141a599c3050645))))) (q (q (q (q (w 0xe1447a4ac5958a 0x15543b748f58702 0x1de259bc77f166b 0x2cee3ba8b398b06) (w 0x52229dc53f0a75 0x78c1134b3d819e 0x2d0617c8832967f 0xb725a1c37f008d)) (q (w 0xe0425f40cf819e 0x2d161258320897f 0xa625a3c5331571 0x2c743664b498202) (w 0x2d2e36886cf0d2a 0xb6c37481e50291 0x98455d4b4d85ba 0x9845a6857c969f))) (q (q (w 0x2d4629f8ab8969b 0x5225a9c1f905b5 0x127c3584b558016 0x182e2f7860a96af) (w 0x5225acc5830e29 0x2d6e21682df00ba 0xb7a073c0e7000d 0x23c1164b5d85fe)) (q (w 0x2d860cb832496bf 0x984230802f0531 0x2d9643484d296c7 0x14125b3c4630aa9) (w 0xac5934b6986b6 0xb8402a88d4964f 0x2db6120822696d7 0x15a5b5cb6b05b5)))) (q (q (q (w 0x29443664b6f83f6 0x283e2318a0e96e3 0xa5a5b9c1030531 0x27842de4b758382) (w 0x130c36149e1890e 0x2de652886ce96ef 0x134a5bdc9630ab5 0xd4c3654b7d88ba)) (q (w 0x15f25c0c6cd16ff 0x115c3f746e98dd2 0x13541d381d306d6 0x29405383190f4a) (w 0xdae0ef842c83a7 0x2d125c1cae90ab1 0x4dc3564b85860e 0x2e1e16682cf03b6))) (q (q (w 0x14760ed85470a39 0x24825c4c3850ec5 0xbf42e34b8b870a 0x6dc0eb8226971b) (w 0x2e4602b87e8971f 0x2e4e07b80e90d0d 0x2e5612b85a10515 0x2e5e39189510cfd)) (q (w 0x4ee09d81410d29 0x1c825ccc1390d39 0x2e6e33f86bb01d6 0x2e4c33e80eb0e15) (w 0x1c4409987089727 0x5cc0bb8668973b 0x151c0ed879a973f 0x19a45528aa08f37)))))) (q (q (q (q (q (w 0x2241e24ba18e6e 0x2e9607b828c9747 0x85a5d3c1e71179 0x5d418a4ba983ae) (w 0x22410d4bab8552 0x282c3544bad8a92 0x8441464baf923e 0x23e25d8c5d105a2)) (q (w 0x22b43ed48f9880a 0x181c32545918b22 0x96e13a825b0b12 0x181e2d085a30ee9) (w 0x2ece2a485470ecd 0x89a5dac2430649 0x264a5dbc2db0522 0x2ee619b83350682))) (q (q (w 0x219a5ddc2610af9 0x640894bbd8a66 0xf261e4855a977f 0x2e563858b931729) (w 0x2da5e0c1c115e9 0x237a5e1c20503fe 0x199c1f5876f031e 0x130c3b04bc587da)) (q (w 0x2f2603d86c4978f 0x1a9a5e5cb3b0b5d 0x18625e6c19110e6 0xbcc2ee4bcf8942) (w 0xad4172831497a3 0x2f561018ab097a7 0x128625284a10c35 0x25ea5ebc41f1459)))) (q (q (q (w 0x11a44a7497b8b02 0x12962528bce929f 0x261a136c55f04d9 0x201418a4bcf8386) (w 0x86400d81bc97b3 0xa942ee401b842e 0x119430c42a5855e 0x2dae0f58b6a97b7)) (q (w 0xb725eec1450fbd 0x17dc00d4bdf828a 0x75c169401b8bb6 0x1dd459d88828bef) (w 0x181e27686069107 0x2b125f0c0950451 0x5043624be394f6 0x2f9e04b892c97cb))) (q (q (w 0x12845f4c47d09a5 0x2a2418a894f0bba 0x2fa65f4831497d7 0x2fb62de85a70629) (w 0x27125f7c2e91311 0x225c3ba4bf1845e 0x5f41748bd8912f 0x17b42974bf38e6a)) (q (w 0x1b145f787348a5f 0xe342ac4bf583ae 0xfec2ac4bf791fa 0x2fd65fa872097f3) (w 0x290a5fdc3990c35 0x22542bd4a438702 0xba441a84ed0a56 0x130c3b748958e6a))))) (q (q (q (q (w 0x22543b947d98fb2 0x1dd412b8970912b 0x2254362870b0e6a 0x15143ec8760912b) (w 0x14623ecc8050e6a 0x1f6458a4971870a 0x1c845fa88950d8a 0x22564e386c48fb3)) (q (w 0x2fd62bf84290821 0x238a5fec2ab0fad 0x16f420f8bff86ca 0x134c26a83e1090e) (w 0x24c3b786670926 0x2b4a600c7710986 0x20d41228429071a 0x131c2a2877309da))) (q (q (w 0x9540eb8c010ec2 0x157c3a482cf05a2 0x15fa600c6c50282 0x13ec2ad4c03942e) (w 0x135411583d7180b 0x5042498c03048a 0x10a45fb8ad2980f 0x15143b984ed048a)) (q (w 0x301c3b784c30ec2 0x1c8436287491802 0x300a5fbc7d90e16 0x64c1624c018282) (w 0x300e1228833064a 0x1a9a603c19b1005 0x2fdc17182ef1806 0x28b25fbc7d90e42)))) (q (q (q (w 0x94c1cc841706ca 0x121c2de84d509a6 0x167424982cf1272 0x94e0a0855f0ba2) (w 0x127c353819b13ad 0x1dbc0a0824513c2 0x94e3a3870b04a6 0x238c28a825505a5)) (q (w 0x181c20b827f0ee6 0x121c269839906ca 0x124c49c84d51802 0x5042af87710e8e) (w 0x1dba28ac70b0b3a 0x1a9c2e88515180e 0x1b1412982e305de 0x14560c989d684a7))) (q (q (w 0x89a01bc0370145 0x2fdc12940a3836e 0xc92129c7d90e42 0x8f428a460791aa) (w 0x2e5414f883297ef 0xb8c17786a717ee 0x1c2c12b86c5112a 0x28a44ac7210eea)) (q (w 0xc9c14f828903ea 0x94c44a40a3864a 0x2fdc34342538fb2 0x2e560b881770d4e) (w 0x1d8441a85450ee5 0x7d410186670126 0x145430386a702da 0x1a9a600c169064a))))))) (q (q (q (q (q (q (w 0x3004343816b060a 0x30060b48245064a 0x30043ba82570145 0x8f4390870b0b9e) (w 0x1f6412981690d8a 0x242416740a3962a 0x1f6612889c684a7 0x1c8439a82e90146)) (q (w 0x144c2f94c018d8a 0x119c328827f0c32 0xeec26a839906ca 0x131c249892112a6) (w 0x132410487710e8e 0x1b145fb8687172a 0x2d861218b608be7 0x1b1458c85f30d4d))) (q (q (w 0x28c1288b150abe 0x300444a8c010e42 0x225617189c68be7 0x944390819b1006) (w 0x1dbc3628c010146 0x2c6435345f38be6 0x28c12887210be6 0x266445440a38d8a)) (q (w 0x1d242f9c53f0b96 0x8ac1e98506938f 0x271e18589c69803 0x300e05187790482) (w 0x186a603c45509c9 0xb9c5ec4c0988ca 0x300c39a87210d4e 0x28c29f877897b3)))) (q (q (q (w 0x223e402888e9807 0x28c3bc8c030b95 0x302e1fd84e49807 0x271a58bc2e7162d) (w 0x1a9c0bc8667047e 0x2f64051877902de 0x13924e3c7350d8a 0x95c1294bd987ee)) (q (w 0x123429f89a284a7 0x300c1838778981b 0x3032601c0a3138e 0x271c6018245172a) (w 0x1b143b780a30ef2 0x2e5426e8812972b 0x28c3bc8c03048a 0xba44ab40a3938e))) (q (q (w 0x1de45f9876e9027 0x15245e349c78d8a 0x1f0c5e3c5d1172b 0x2e565ca86f297e7) (w 0x1bca28ec3850a39 0x28c39089c717e6 0x21941da8348938f 0x13b455d48658ab2)) (q (w 0x64c434895297e7 0x1c8454e8bf29807 0x28c37985470ee6 0x225e390870b112e) (w 0x290e3bc8a431501 0x290c54ec8c30ee9 0x225c0eb82110b9e 0x1dcc3b787210e16))))) (q (q (q (q (w 0x303605186f30a8e 0x303e0c9891d0d4d 0x18d41978a431105 0x303444b81d7054a) (w 0x1c8438586db0ee2 0x1dcc2e7876f0d8a 0x1ddc05186f30a8e 0x1de40b48c02912f)) (q (w 0x7dc5554c038ede 0xa2a606c0dd02ca 0xd244868c0d1726 0x1d2410a81b706e6) (w 0x270c2e786c50e16 0x1dcc2a4876109da 0x15624e1c2510a8e 0x199c12783ed1786))) (q (q (w 0x2fcc4e1807500f6 0x15243b085470ee6 0xbbc3538c0305c6 0x271c3628779112e) (w 0x270e39080a30de6 0x177431a832f1105 0x151c2e786db0ee2 0xa22441c77905da)) (q (w 0x1dd412b88830372 0x173c38587211386 0x225c3bb80a30de6 0x2cbc2a785028373) (w 0x27bc0dc454f89da 0xbbc3538c0305c6 0x1c844e38779112e 0x3cc157888c8373)))) (q (q (q (w 0x1dd414788c301de 0x8440ec82cb1486 0x225c17681b903ae 0x1c8436d87710e8e) (w 0x1dbc36287790e16 0x1bcc2a387730b9e 0x1a9a077c7770146 0x23745f941b985de)) (q (w 0x151c3b985cf0e16 0x303a157c0a30de6 0x6e63bc8c030372 0x6e418f81f51485) (w 0xabc14f82b10d0e 0x1dbc4e3870b0e42 0x28c37985470ee6 0x173c46141b98eee))) (q (q (w 0x18d2157c775041e 0xabc2b4832f054a 0x6e43ba8b3b04ae 0x3bc117820d041e) (w 0x1c2c36d87710eee 0x151c2e786c50e42 0x3be58a80a30de6 0x6e6177813710f5)) (q (w 0x1f0c0518b950ba1 0xfec4fd40ef81de 0x92c4fd42a58cce 0xbb623484ce855f) (w 0x148c18fc3c70ab1 0x133e29984ed165e 0x151c2a487730ec2 0x220e07780a30de6)))))) (q (q (q (q (q (w 0x1c8454e888d8ba2 0x83c18948978e16 0x28c37988970ba2 0x230e0be86c4912f) (w 0x1cd440287c3112d 0x237629e8348912f 0x1642446c7c31119 0x171c25a88a90a1a)) (q (w 0x1dcc3b085330b96 0x16463a485470a92 0x28c379888d0ba2 0xb9c35382e301de) (w 0x1f0c39a8721112e 0x94c1848590911b 0x1c2c39088830eea 0x223407780a30de6))) (q (q (w 0x1762129c7c30ba2 0x1dca040c0850102 0x1bcc2a38883168e 0x94c17180ef0146) (w 0x28e2c785c8810b 0x2163e180850ba1 0xfec077c5330ab1 0x94e11782350cce)) (q (w 0x2192441cb930d89 0x50443d48658856 0x124c0a089e0911b 0x270e2498be8912f) (w 0xba43b786c502fa 0x271e3bb87210ef2 0x1fde0a087f7112d 0x11ba4f7c1e30a4d)))) (q (q (q (w 0x149a315c5f10c56 0x26c2521c1f303fe 0xf645eb49b187e6 0x134c54585bd07b6) (w 0x1bc05b4a9d89aa 0xa5c02b88c6968f 0x2e560e088c792ce 0x2bca4e3c9c70e69)) (q (w 0x9042ac89990382 0x2bce04287490a7e 0x2ba231ec63d0631 0x300e2ac8bd79332) (w 0x212579caf3138d 0x1dd2606c749172a 0x22a425d4c0f8b32 0x2bce57986f29823))) (q (q (w 0x236a609c1fb16a1 0x7d45744c1587f2 0x20d460bc0ef1332 0x30662998749165e) (w 0x15243b04c139826 0x2f165e28c1b8ba2 0x8d433383ed1835 0x3bc4cc8ae9178a)) (q (w 0x30643ba85991826 0x2bcc3bb87490a66 0x2ea25e2c735138e 0x2f2410c4ba9836e) (w 0x1a9c2f9824d0cce 0x1d2418b82e305ce 0x2f2639081db0a8e 0x156a609c9170ee9))))) (q (q (q (q (w 0x1ec260cc50d07f2 0x163c2e28909091a 0xfcc18587610692 0x14fc2ac8ae907da) (w 0x242660c87210e92 0x8bc11a86671826 0x1dcc2a387771792 0x244648885ca9793)) (q (w 0x30760ed85470035 0x271c39a8bc51791 0x26a42ca49c795e6 0x30544d54af38b8e) (w 0x1dbc46189c69357 0x2f1626189c78e6a 0xc54117829f1729 0xb425e4c2e9138a))) (q (q (w 0x1d245e44c1585d2 0x1cd439087791793 0x8bc1524c1f810a 0x1de44e389c513fa) (w 0x307c37987350e42 0x1c845e48084854b 0x1de41748be510ea 0xa943b987350e42)) (q (w 0x199c4848774854b 0x94c11a85990ee6 0xa7c60686f3178e 0xa9418b8315045e) (w 0x94e4e387350eee 0xb9c35384b314d1 0xa944e387350e42 0x2e52129c25305c6)))) (q (q (q (w 0xa9612380bb024e 0x1dd459d85990b59 0x280c2ac8509165e 0x21d63bb87490a6a) (w 0x22443a87c50ee5 0x248c03882a50de6 0x2143a4845508f6 0x1c845e2876102d2)) (q (w 0x5d4343816f0d4e 0x1b140bc866707f6 0x21d64e382530e6a 0x934458c8b11331) (w 0x123425684b10692 0x199c1fd887509ca 0x1b140b781790d4e 0x94c0b489c70e92))) (q (q (w 0x1cd4390877905d2 0x1dcc28e86f290eb 0x248c0388535054a 0x5a404287210e92) (w 0xfec2ac852b04a6 0x22c41a442a5938e 0x139424684ad0962 0x199c34383fb054a)) (q (w 0x5bc0bc81750d4e 0x8bc26186c50ec2 0x1d243bc82e910ea 0x271c12981690e42) (w 0x282449142a58e6a 0x1a1c25983fb09ca 0x5e40ba86a70cce 0x1d2415286c502de)))))))) (q (q (q (q (q (q (q (w 0x94c0b489c70e6a 0xa960b786c484a7 0xdc412948758d4e 0x242615583149163) (w 0x1da24e3c7410e2e 0x1a6a501c78d0a8a 0x167c3c94a098556 0x124c3cb4b2f8b36)) (q (w 0x2f1e0ef8228978b 0x227a5e4c1b70ba9 0xaac44fc9a104a2 0x254c3a087170da2) (w 0x30364a9879697cb 0x131c04b89530fc5 0x30345f28147028a 0xdaa5f2c7c10872))) (q (q (w 0x156429585bf05c6 0xf3404b84930c62 0x6d242fc4c710be 0x307e18a82a1054e) (w 0xbcc2ee823703a5 0x135425084a5183e 0x117442f8796894b 0x5a421c8bc717ca)) (q (w 0x8d445d485f834e 0x254c3a08717178f 0xa9c3f74c1f981a 0x129418c83e10542) (w 0x1b3c11a807b1843 0x1e24371873f0f2e 0x116c22b880b0eb2 0x217c0608c1f08ba)))) (q (q (q (w 0x1c5a42fc1690872 0x30963a08c239176 0x3036606822f12a6 0x1844003813d090d) (w 0x124c26a83e10c36 0x1b3c610807700f2 0x1e24371873f0f2e 0x116c22b880b0eb2)) (q (w 0x217c1178c0d08ba 0x231a03bc1690872 0x2d7203cc00d037e 0x217e0f58611828e) (w 0x133430b84050039 0x156c284848f1022 0xf5c1ef83e3073e 0x1fe43cb84d309ae))) (q (q (w 0x10e44a9875d0f16 0x289e0f58a26918f 0x51c613c1f316b9 0x254c4ed87e31853) (w 0x18c2463c8c710c6 0xe2a03cc07910be 0x121424385470096 0x9fc2cf84050ba2)) (q (w 0xf5c1f085590a56 0x131c1dd849309aa 0x1d6422b845b0872 0x304025c45d0f12) (w 0x262a03cc45d00f2 0x2d8c3c98c27080a 0x217c614863090bf 0x1e442fc8630926))))) (q (q (q (q (w 0x231c22e879700f3 0x5a40d3807710c6 0xc542db84d280ef 0x21b426945b78b62) (w 0x197415585b69317 0x166c330867302d2 0x5a44a94c2788ba 0x19cc3388c2988ba)) (q (w 0x2e94367407780ee 0x8ac0db85b70e2a 0x303460f80c117ca 0x6d2606c7c1053e) (w 0x8dc30c8c2b9516 0x124c2528c2107c2 0x8ac0db8ba4894b 0x1292616c29f1843))) (q (q (w 0x1b8c252c7890eb2 0x30c614f88a2985f 0x30c403d8c2d092d 0x202c3678c2f00ea) (w 0x303422e845b08ae 0x308224bc7c10872 0x30c460f86ff17ca 0x1e5c38b86d108ba)) (q (w 0x125e3e0829f092e 0x1cfc37fc45d12a5 0x69c24b8be58e82 0x19c224bc07702d2) (w 0x30224bc497184e 0xbfc5db4c0d8f3a 0x303414f88a303be 0x30360d3829f02d2)))) (q (q (q (w 0x6fc1168097098d 0x208617f81df1042 0x125c0b48c0d17c9 0x1bfc338407780ee) (w 0x1de0b480770ce6 0x11741558a570d35 0x125e22e87c10b6e 0x249e26b83d7124d)) (q (w 0x117424b87170556 0x131a606c7c1092f 0xf5c4fa4c1f8126 0x1ac4254816909aa) (w 0x1e5c17a87970322 0x1dc0c88c0d0d62 0x1e5c17a889b02d2 0x1dc0c88c0d0d62))) (q (q (w 0x11744aa489b82d2 0x25563a0873f0d3e 0x2a5c30c83a10b7d 0x226c4aa4c0d8542) (w 0x226e03b819102d2 0x2a1a4c5c45d1315 0x18c417a81eb0116 0x1ed44c587970d62)) (q (w 0x6dc44347b590c6 0x30860fc82de910f 0xe442634c278406 0x30b60f882df10de) (w 0x18c46168b1b0f1d 0x304431843913b6 0x5a40c8898b0f6a 0x30b613088888f6b)))))) (q (q (q (q (q (w 0x27823dac7b5165e 0x1e4a617c13504c2 0xbd43da8c2f13d2 0x1e5c35886cf0952) (w 0x25540c881691316 0x1dc0c881691136 0x166c14f85b68f6b 0x1d0244dc95508ba)) (q (w 0x166c22e889b124e 0x21cc358489b853e 0xa7c44d873f0f2e 0x5a403b81910f6a) (w 0x203c44f86c680ef 0x25c11547b58872 0xc640db80c1045e 0x1f9c2638ba5178e))) (q (q (w 0x20343da8147028a 0x1e0421c880f0e1a 0xb723dac7370d8e 0xe944e6489f85fe) (w 0x2b121d2ca890b76 0x160c55a49278382 0x94413089558efe 0x1e0421c880f113e)) (q (w 0x2d8c1288954939b 0x1bd24aac0fd0532 0x255414f88210f3a 0x27340a381450fce) (w 0x10e440781690f6a 0x1e0c3a687810e6e 0x21ca37ac0770cd2 0x1bd40d347b5901a)))) (q (q (q (w 0x1cdc3da86a88deb 0x21ac2e847b58f06 0xe944d785ac9043 0x16ec15c822f0a56) (w 0x160c43983170b7a 0x22241d2c2610efe 0xbd43a586dd0ef6 0x25563c187370d52)) (q (w 0x29444d7c9e10efd 0xe9409a878310da 0xbd43a586dd0ef6 0xe964aa87830d52) (w 0x1e0437a81910f6a 0x10e403b880f0e6e 0xcb4223407782d2 0xe8436946f58652))) (q (q (w 0xa9c11b83188743 0x273628986d292ab 0xe6422d845709ea 0x24e426984d50b72) (w 0x151c0604c2f8926 0x10145168c2e9863 0xf8424386f51516 0x115c22d80f709aa)) (q (w 0x151c3884a2d8926 0x30be0ef81e70182 0x30ce269843b090d 0xd3a305c60b05ed) (w 0x124c2de461f8c3e 0x30de27683ae986b 0xf9261cc2f50d49 0x21121f2c5f10c4a))))) (q (q (q (q (w 0x7b45af462586a6 0x30ee2d189a096bf 0x135261ecabf0cb9 0x7ac4834c3f90da) (w 0xa7c4d04c418116 0x311642785d09887 0x8b24e6c9cd04fd 0x2f241134c47812e)) (q (w 0x10143bf4c4985c2 0x134c125804a9897 0x134c22e86710f2e 0x202c2694c4d90da) (w 0x313662680c0989f 0x2df2628cb7d0f2d 0x1e4a629c6cf159e 0x282c1ff8405106e))) (q (q (w 0x11743c787970d62 0x21b42e884d30a8e 0x273241bc0c10f82 0x282c1f08939080a) (w 0x1e2435886710272 0x134c22e845b08ae 0x3dc2e886f509aa 0x5a421c8c4f02d2)) (q (w 0x21b4628886d0f82 0x64c0b48c5302d2 0xb0452d49cd833a 0x273603b89cd18a3) (w 0x2d045268a4310d5 0x21742e884890702 0x1b1c38685a310da 0x1b1c1288c4318a7)))) (q (q (q (w 0x314a621c70d0b46 0x314e03b8193139a 0xb6c0ef81e71041 0x168c6218c530636) (w 0x1dc4e681930e1a 0x160c2cf8ab48637 0x1dfc3c182510f02 0xc6c160882304c2)) (q (w 0x155203bc077139a 0x1cfc39e831b88ba 0x3dc155828a9043 0x5640a982dc939b) (w 0x313e4d08c4e9887 0x19c2629c45d118d 0x1e5a03cc45d00f2 0x241a629c67318a6))) (q (q (w 0x71c428490783be 0x29f433e4c55801a 0x23ac3404a7d914a 0x3b433b48a5914a) (w 0x1742475c4391726 0x31660608c579766 0x316e16d81f90b95 0x317e1818c5d9886)) (q (w 0x29a2630c0f70aa9 0x31962698c63891a 0x79c29c8b5b0a4d 0x31a629f855898cf) (w 0xc044124c6b849a 0x22a44f3834898db 0x31c614f879c98df 0x14cc1c783c713b9))))))) (q (q (q (q (q (q (w 0x31ce338866d0556 0x172c63ac8db1151 0x1e3c0e9853307ae 0xa843ac87890dc6) (w 0x1ec18c82ab1196 0x31ce2a38c73046a 0xc6e338831b0cdd 0x14cc20288d90ad5)) (q (w 0xc64155878f0f26 0x151c639831b046a 0xc6e18180f70ba2 0x172c0a98c2f05bd) (w 0xc0c2a387110a66 0x3040b4831b0ba2 0x187a18dc7c104a2 0x6ec20083e107c6))) (q (q (w 0xa3c221844509ae 0x1984381845d01ee 0xc6c39c872f0e7e 0x94406083bb02d2) (w 0x234c269431b8f82 0x2f1c32b461f8b62 0x236635c88d38d9e 0x5a40c8831b0d7a)) (q (w 0x1e4a18dc0c100ee 0x12242028381071e 0x14cc24a8139090e 0xaac617c78f0d62) (w 0x26862e885471342 0x6d263bc7c104a2 0x29da63cc2b9056a 0x131463b8c7b9016)))) (q (q (q (w 0x31f622e894c98ef 0x31de63b873f0d3e 0x31fe3678c7d0d29 0x3040b4831b18ee) (w 0x14cc3c7431b80ee 0x1744640c54718ef 0x3216299866c9907 0x185c2f8832d0039)) (q (w 0x75427986370c72 0xf8c2e485810b5a 0x1e942468491091e 0x11742a38c8509a6) (w 0x30464185d1003b 0x7561818ab9165e 0x17c62a385330e75 0x134c24688d10ad5))) (q (q (w 0x1cf42b5c45d080a 0x1b2a31bcb2f0e7e 0x1b3231cc5470a66 0x18dc0ea86cf0ad6) (w 0x2cbc0b481910606 0x15ae1c8852683ab 0x1ab231bc3011571 0x117429988d1929a)) (q (w 0x151c31b8c771907 0x2cbc2e8463784c2 0x5a431b8261190f 0x9840ea80770182) (w 0xeec03b82510636 0xc6e61786ce83ab 0x320a31bc45d11a1 0x2c4e94c2f8a8e))))) (q (q (q (q (w 0x13b41c78bf5079e 0xaac53b4c83898a 0xc6c22e8c2f13ba 0x29de06083ed0a8e) (w 0x1cec07b8c831041 0x29dc35e87030be2 0x3ba410c0c10a8e 0xf5c3c78c2f849a)) (q (w 0x32263e085d09907 0x15aa5a9c30116a5 0xc0463341f183e2 0x7600e86388ad7) (w 0x322e2a3856b0f1d 0x28fa646cc330ba1 0x322c2e84c8f8602 0x1ac424a81391866))) (q (q (w 0x30ce06081690d9e 0x304468c54711a1 0x322e22e835f0ad6 0x1b2c648c3ed185d) (w 0x322c6194c938a8e 0x1dc0ea8c5f02d2 0xc6410785d083ab 0x5a4386880d174a)) (q (w 0x14cc4354c338e6e 0x98455c85d118bf 0xb243f08c5d1917 0x15ac43547e18b6a) (w 0x1f8464bc5d1192b 0x754363880f1866 0x75606084c500ee 0x20145e38bcd0ccd)))) (q (q (q (w 0x1ddc39a81690e16 0x14443694bcd8ef2 0x16642dc85690ba2 0x94413087751676) (w 0x14463bc87710e8e 0x160459d84ed127d 0x151c3b98a2b0da7 0x24fe3bc87710e8e)) (q (w 0x2fa417185f505b5 0x11a41f08511127e 0x1ec26984d508ca 0x14463bc8493046a) (w 0x2fa2369c6d30b79 0x644353893f85ea 0x124c5e685110cce 0x1ddc39a81690ef2))) (q (q (w 0x2f365e386669457 0x1bf2619c73502d2 0x151c3b986fd87da 0x326e64887729933) (w 0x1f0c6198c990ba1 0x1cd40b4870b100a 0x1dbc3628a2b0eee 0x30ce26280c103aa)) (q (w 0x16442e582611885 0xc0c2a387730a66 0x1dd41308c5c993b 0x69c1818c9d122e) (w 0x1dbc3628a2b0eee 0x30cc26280c103aa 0x13142a38c9a98bb 0xc5c03183569937)))))) (q (q (q (q (q (w 0x209404682e302a2 0x3e426a87df07ae 0x12540b4811701fa 0x1b140c886a70272) (w 0x1d410e4063898a 0x7cc25d83b7022f 0x172c3dd858f03ae 0x2d4c5a68123036e)) (q (w 0x18c14c88ff0602 0x326c48b877504c2 0x28ac6198c5d0322 0x1dbc39a86c50eee) (w 0x18e26280c103aa 0x131a091c3010ded 0xd5e21c81d580c6 0x2eca37bc3011841))) (q (q (w 0x8d447b4a2b8a66 0x2d361808a6891ef 0x30863b58bc70cc9 0xf5c3d24c338e12) (w 0x1bdc55c4c5d8ab2 0xc0437bc2dd04c2 0x32762498abe9937 0x199264fc4930ce5)) (q (w 0x1b42650c7330f3a 0x1540a44ca38926 0x28ea653c0b5194b 0x309c18c84d5045e) (w 0xf5c47985589953 0xb8c5504cab89aa 0x1c246108732995b 0xbcc30c8a969843)))) (q (q (q (w 0x254c37c88bb08ca 0x196433586710556 0xf7c1ed83d90cc6 0x19ca32ccc3d09aa) (w 0x19643cb8717178e 0x20b42e8465991b2 0x124c61187968cc7 0x198c32c8c9f046a)) (q (w 0x24f232ccc210a92 0x1d8c38688d98b3a 0x19660b486590f02 0x1dac35282ab10e5) (w 0x308e3b687090e66 0xbd42e885a11539 0x277c2a487590d62 0x24fc38a4caf8a92))) (q (q (w 0x2a12657ccaf0d36 0x134c11882f107b2 0xc644e3894f09aa 0x1e5c38b86b30556) (w 0x32bc3ae878b0dca 0x1b3c49f8694938f 0x271c3314a858da2 0x271e4368c230a92)) (q (w 0x5a432c81910f6a 0x19c232cc0c100c6 0x30f455f8c2393be 0x30461080c10a92) (w 0xe1445d8c76987b 0x15241ef82350782 0x12342e585491846 0x15242998b9c995f))))) (q (q (q (q (w 0x172c657865d07be 0x30f42a48663091a 0x69c55183031842 0x1dda610c0c102d2) (w 0x18c6104c3d978e 0x2f1c3c04c218cb2 0x308439b870d0cd2 0x24aa610c0c102d2)) (q (w 0xfcc25d4caf892a 0xf646044cb18ab2 0x129c251861a9813 0x135460484d28947) (w 0x28ac57985ca894f 0x32c2579c7451766 0x292c29f8b4d0862 0x171c1f988c09813))) (q (q (w 0x230629980ef0b96 0x872604c24d1811 0x1772658c1ad0356 0x24243674cb385e2) (w 0xc046044cb58d72 0x19646108191196f 0x17744a784a68cb3 0xc5c17883190572)) (q (w 0x30861308bf2894f 0x159c17980c304b1 0x1da42c183170ad2 0x2ecc2a3832f1842) (w 0x1dac14082c90b9e 0x16a418c4cb98eda 0x180c65c8cbb8ba2 0x11a41f088110c26)))) (q (q (q (w 0x124c4a984d508ca 0x1d94332876d046a 0x19c265cc76b0e86 0x174264ec797193a) (w 0x32f618c84d30b52 0x221e3dd888711fd 0xb8c4438add1955 0x8bc11a867317d2)) (q (w 0x15245518101197a 0x32ec26b4cab8182 0x32ac64f83df046a 0x32e464e80c10a92) (w 0x51400a4c9d8182 0x71465cc1471957 0x1dfc13088ff113e 0x1d8c3c08549122e))) (q (q (w 0x3040808c9d0e9a 0x1da41308b48993b 0x2bcc18c8917053e 0x3043b58665046a) (w 0xe6c247862a9977 0xf0426a84d706c6 0x1e0433883df0786 0xd8e2a487590f12)) (q (w 0x221a1cdc5491979 0x245c337462b8202 0x1524315839b046a 0x318c0608aa31976) (w 0x16643bf439b8606 0xd8c1cd87e10c56 0x32741818cbb0a92 0x69c32c81690216)))))))))) (q (q (w 0x30403181d51546 0x5a44c6435786ae 0x1f8648b873c8737 0x12342e58b5304c2) (w 0xe6c3a087dd09aa 0x213c39f866107be 0x69c1ab87370e66 0x196403182c902d2)) (w 0x6af 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(13,2231312660731958065068960574144546),(14,23112637534517196755871640852505532949728380444704),(25,119309226336310),(26,7637699726526800527495),(27,24179697096512638378147847),(30,1188999232510689289),(37,4543695543894313560996608888537105),(40,66497229585940075653529739),(43,96768768655499),(49,67707483715259694008508569),(50,16616688715103144019930474951534026758),(59,9298167922281287983191),(60,20463108292786934797046771863762064707585701503008),(64,122406174417886809864421391),(66,117660227911766),(77,113261375783055),(78,1062978719843991756),(81,1139544311153205436),(96,1425454),(99,65289816507427531120648328),(100,8117414157133615882380),(103,846779546229465235),(115,1012654900665982928595003260938),(119,139103993200816),(139,644075223007969318),(145,139103993028762),(153,495454788252196878),(157,10469466139),(179,292187097941491954609080025119),(218,1819509228529057826),(220,4612203964823819771933),(222,1324087979945549830),(230,968374537145409671),(233,9135466937891829281239810894720436752733215793166),(234,67707741969676725942231193),(238,1342130966965346314),(248,1062978718568767627),(271,1058470171071824010),(297,117660630597718),(300,11289668611578937106450),(301,36272091640008663909163026),(302,11289920815357093109778),(309,1089974476467519658),(310,837770698042949747),(319,20771621605574722358532351492748804162),(338,963817603619627037),(343,15772287169),(351,297135834677153679077911314456),(374,544988887400448073),(397,9334755128816714915927),(399,129756265275568),(407,23757406307),(413,14794739153262386675778),(423,1468216364308684806),(424,1468220762355195910),(425,16309379102),(427,67706930290412336887046288),(430,963883583378350214),(431,8121073751),(433,4543616314220236148713119753109518),(437,103366643802259),(440,106113610784913),(441,15168250022),(442,1094478076094660755),(443,16980254750),(445,139102986404017),(453,262473514573395310948597170186),(454,1067482319941173442),(455,133606502392010),(457,113263389532298),(458,13960192176),(461,88519075438672),(464,32947139744648419097509954),(466,2810198819920884839263834448120294523821105184),(468,2535600812171767983805587358212125),(471,129207784546474),(475,8154384215269987958920),(484,127557241987248),(498,247613398288011824690650169360),(507,1013426478418247825),(513,16980345009),(517,12470512451469814947858),(520,117661972979858),(521,133055269986450),(528,9135411188751258165245873797788206449078548275226),(530,133605831155925),(532,133605831123122),(534,103366643761299),(542,33249039099609755305639950),(544,792729752825897095),(556,122408203798455938494070850),(560,1094477526137757862),(568,101709188038688),(571,1013429225385042039),(572,977399330331181209),(574,4612231004565807792185),(575,96218408689806),(587,5111617877447092433769234312994848),(592,123315045737123898500644930),(593,123314123386407213708361757),(594,11419319718403606309533754402070770675027265331214),(595,164713282907303064164845349045716333625373),(606,138553499295900),(607,941363929933275150),(614,168800160959828339726026707254448675684418),(615,139104530292943),(616,837753099548024890),(628,23757471843),(629,124804368777350),(631,16242262243),(641,127558516916398),(645,197919140020264),(648,2810185207795359221198911067152149301948571665),(650,106114684526745),(653,486447590205251631),(654,486447588930183215),(663,32947139744644019104579618),(664,200119438647377),(669,16979984414),(677,1751961285056643118),(679,1094503914282557614),(680,8670911078028834889870),(682,63227824889878),(693,139103993028764),(708,13724918087124272185396),(709,1139544311555875029),(710,13724936103172250435636),(712,626470807786542330760772894767),(714,134706416681148),(725,1704137),(731,309521584181256910199499194400),(737,16443482301),(742,990879889489084564),(745,14351864145614343323654),(746,806209208176656406),(747,282280554242613596177530372114),(748,14942159955973048975366),(749,1747451634491129890),(750,1842027226665910306),(751,3252489),(753,3350797),(756,3350805),(757,1769969632627982370),(758,1787984031137464354),(759,1805998429646946338),(760,9335119959969285799983),(761,1139517370970538141),(762,770176012641493006),(763,94012204007450),(765,3186987),(766,3350827),(768,3350833),(769,3186995),(771,869291496851112078),(772,4427475312559356444696),(773,307039355139028688265290203164),(774,3350845),(775,80273610948709),(776,102815746990219),(777,3187043),(778,133606435119305),(779,3187015),(780,14942313105852063088706),(781,15052993570294320398402),(782,80273610948638),(783,626454483856567850596129243168),(784,139104597401788),(785,262466865186225991416331452422),(786,133604488110110),(787,3187027),(788,127557309046929),(789,4929157904730662054951379100098574),(791,1089951383434608754),(792,80273610948728),(795,70727916376600639638790176),(796,1139541005302095902),(798,1000292125438272181959240466464),(800,1053922586415644778),(801,544971292731129894),(802,1090000867430719627),(804,563008781253206045),(806,436897547668414481),(807,4353823459647710224415),(808,1008923974476701785),(812,67706930290416735806038169),(817,105565330980928),(829,1843401),(833,684627416971264024),(844,531487984525697074),(873,41875448763376568987300639031371153468),(884,1099011912291991699),(887,1135040712532459730),(890,64877025058838),(891,1139514072368603290),(892,436884902009831455),(894,76473228992664780610666528),(895,563016480385064992),(972,121510599205058),(973,3947868970543292342289),(974,292764765259038737),(975,292766414593589277),(976,139103993200841),(977,133606435258566),(978,436897547735801887),(979,8965991418767879520390),(980,954879132835405962),(981,15839617219),(982,100615380738099),(983,544999333566021687),(984,58830046748698),(985,1058448728514674830),(986,76170591641857854368645152),(987,114905475383328),(988,9335147005213866090698),(989,1094478076094898346),(990,702614870398582801),(991,297140974715023048830643142690),(992,12214788183),(993,14362787959),(994,481917598943272974),(995,123154966519841),(996,8965991420966902775942),(997,34458075451054643992657938),(998,562985691509096496),(999,1049463521774264462),(1000,1062978716488294539),(1001,15772016779),(1002,1139525618113200299),(1003,562985691509096480),(1004,98410317701151),(1005,139103993397456),(1007,963850593868234838),(1008,1089976671061000256),(1009,1134987379708313724),(1010,864771402066083904),(1011,1008886590141939808),(1012,837749804301860922),(1013,106115557163168),(1014,12953518240),(1015,247613398103517356856889901090),(1016,1139534415615557826),(1017,139102986444960),(1018,100617126535338),(1019,8965680623106604359711),(1020,138552827412599),(1021,113261912449102),(1022,963875885588340800),(1023,117659958960158),(1024,819735405792378934),(1025,106115489980576),(1026,963875885588070457),(1027,1135007169977966679),(1028,100617260753046),(1029,1008923976489705526),(1030,1008911881861857337),(1031,123159664582752),(1032,14315123807345938333762),(1033,833234654902837280),(1034,102262568050746),(1035,117660227395642),(1036,14362271774),(1037,12214788126),(1038,62568368273160669619503134),(1039,846779546028261515),(1040,2821326053319098102597109604159347286990315552),(1041,106115422945458),(1042,103366643826827),(1043,1058448728581857446),(1044,1062978718233223343),(1045,133053792837696),(1046,105565331054656),(1047,123153289052215),(1048,123157517099104),(1049,106115490054319),(1050,133606502391978),(1051,41875225577640045889665710169621004319),(1052,63228093325338),(1053,139101979672721),(1054,12953551008),(1055,16980123808),(1056,127556637876399),(1057,100617059385486),(1058,128656685785118),(1059,1134992872366907451),(1060,8929061886975671803965),(1061,1089976668779077696),(1062,9298212941231439749181),(1063,927847088032440384),(1064,1597606),(1065,130303940485286),(1066,114361021882534),(1067,13960077478),(1068,534854176828931903333271257224),(1069,927821796849270862),(1070,1008892084880662555),(1071,31074436817979035575418382897667383383),(1072,1139523416203935892),(1073,842274297670213779),(1074,995414828620726448),(1075,129756332302481),(1076,123159664853081),(1077,1053965469784858720),(1078,138553498763357),(1079,15772238013),(1080,4612231018861204013112),(1081,562985691307573277),(1082,963856087936147489),(1083,8338820100567148716054),(1084,4464643554371254550553),(1085,517946946456313882),(1086,563013731270271005),(1087,563013731605815325),(1088,544999333096251417),(1089,963870386016665623),(1090,563009333223710749),(1092,12550815898),(1093,869298094390640792),(1094,517946946456313887),(1095,576944742922706036728861196374),(1096,138546317778974),(1097,4058765635257266298927),(1098,103907808657439),(1099,73448811145482246726049823),(1100,6494042121949904592922),(1101,623979815065171096090912153632),(1102,103908211359776),(1103,102816283861146),(1104,8265082710607321956496),(1105,97311141593120),(1106,105563317280823),(1107,837765196256469035),(1108,1139532215182966941),(1109,544999332425162777),(1110,116562259992770),(1111,517946396431958042),(1112,7896044221049846505558),(1113,563013731270221853),(1114,563013732344274973),(1115,129207784136843),(1116,8707872122370828664976),(1117,544971292731113504),(1118,139103993348266),(1119,292766415130460189),(1120,76473229069249621225865361),(1121,963823652343128097),(1122,139102985822269),(1123,343035700293123944161880098426462161600529),(1124,864757652734271518),(1125,107215269077047),(1126,4353683833214512390169),(1127,4464643520833666670617),(1128,70727916331559694958452768),(1129,5312955057443854090270),(1130,12685009038),(1131,66528171876431),(1132,66525755531311),(1133,15839396041),(1134,1139541012081344706),(1135,103908211294240),(1136,16980541660),(1137,282280555275775397087943393298),(1138,76473265800571344527228984),(1139,9298086821201158496334),(1140,1049405241550372920),(1141,819738700904062999),(1142,995414828352340162),(1143,8966135548799832473746),(1144,4612231018861204095058),(1145,130300517449820),(1146,8707727987383154073664),(1147,4058639516323945988113),(1148,4353954082179986710583),(1149,1139516821147566234),(1150,123709286916290),(1151,1094477526070509718),(1152,1094477526070542490),(1153,106115422830746),(1154,134698563764284),(1155,102816082436238),(1156,544971293066715168),(1157,68726724976669),(1158,133605831188693),(1159,436899747228549145),(1160,9335115454169695846432),(1161,1094498968359362743),(1162,562985691509047322),(1163,8121114734),(1164,10402545738),(1165,134156727967954),(1166,270248416054075421),(1167,869298094524833945),(1168,50582501416991),(1169,1013429226861772953),(1170,13959503921),(1171,8338892204898954633350),(1172,62868607263499693699891225),(1173,481935742965375005),(1174,11745411214),(1175,1900752),(1176,58830449401898),(1177,1044954424790237360),(1178,1099011914909532372),(1179,4353868498392762802201),(1180,68725986902042),(1181,4464643543925894299718),(1182,7919493167),(1183,37783396411922745173213213),(1184,133604756594739),(1185,106115221422225),(1186,4353827965996116664345),(1187,4058720588815631785998),(1188,4058720588815631900689),(1189,396364600662482975),(1190,53332219789341),(1191,544988886527975456),(1192,544988887400054809),(1193,68725987016736),(1194,292764215100571665),(1195,101709188136992),(1196,15839338695),(1197,1139516820946133145),(1198,8966176093292985958600),(1199,1139544312227045589),(1200,4612122903329330626585),(1201,114905475416096),(1202,8929066404873044705419),(1203,101167352111254),(1204,73450914385104509913620614),(1205,68723436568605),(1206,73449401725068866288173190),(1207,436899747295928345),(1208,495455339820105807),(1209,15570698411),(1210,50583038287903),(1211,436899746758778909),(1212,106115489857681),(1213,133605830336563),(1214,2515308503280075497729613917339700),(1215,76171255850763993002688660),(1216,129207784259659),(1217,8560307181378587918530),(1218,129758144512187),(1219,124258706833543),(1220,32989308600351),(1221,76170591479694728719163424),(1222,68725986951200),(1223,32438948806687),(1224,15839592529),(1225,1135040711928479954),(1226,129756130836625),(1227,436899747295649817),(1228,15839338672),(1229,15839396011),(1230,15168364745),(1231,127557241856135),(1232,42039999714779303073670666727413112863),(1233,1062946275592994848),(1234,50582501416989),(1235,73752592536779443454320793),(1236,8966180598542350532802),(1237,9335115457474338201745),(1238,121502545084448),(1239,554650939411022695720722858010),(1240,116562259886225),(1241,50583038058525),(1242,8929061901822569136274),(1243,101167352135815),(1244,116560246309013),(1245,7382687799),(1246,58830046773327),(1247,121509995192496),(1248,6936818042713121456274),(1249,4612231007312976248864),(1250,562985691509030944),(1251,5111721879524584876816469695258656),(1252,58829375660058),(1253,481930245407465503),(1254,36574359866792833389576223),(1255,7919722575),(1256,544988885588344857),(1257,1017922379652120710),(1258,1135040710988939442),(1259,106114684551325),(1260,563008782595252253),(1261,101167351931015),(1262,1062963865631260704),(1263,8121073719),(1264,8965919329282165276698),(1265,1067477913639411786),(1266,292766414593564689),(1267,139102986543292),(1268,563013181178634269),(1269,15772483760),(1270,1022381994384711762),(1271,129758144315567),(1272,526984384495378458),(1273,68727194738717),(1274,936845487905669180),(1275,53331817357341),(1276,15772434619),(1277,15772287152),(1278,4611978784841914384401),(1279,67707557569739948162424879),(1280,544983389170819097),(1281,1089999766509469807),(1282,9335147005764091478195),(1283,544998782669152281),(1284,6715317470896962609180),(1285,68724979916829),(1286,7158129430352400441490),(1287,4612231017210057261081),(1288,12953542816),(1289,15772434634),(1290,15034138703),(1291,14160723994),(1292,64684615718809380858495008),(1293,53332220059677),(1294,16980246717),(1295,139103993274569),(1296,139103993299101),(1297,139103993299131),(1298,139104060407985),(1299,846779546028187787),(1300,9335146994218279608473),(1301,1139541011677962287),(1302,11419319746991313078593361538881404898664299839505),(1303,1058449279075721355),(1304,12214714398),(1305,842273746773524627),(1306,9335151502765642449052),(1307,626468995172720292693543903314),(1308,9335110974767915237570),(1309,15839133777),(1310,129205234262194),(1311,1094503914685292727),(1312,102816082509966),(1313,15772238001),(1314,127549859135520),(1315,1094478076094898330),(1316,6493974576207536177288),(1317,16980541628),(1318,106115422945456),(1319,15772287121),(1320,563016481593065532),(1321,1008927826257715356),(1322,1139516821147631786),(1323,563003285641371677),(1324,1139539912905294018),(1325,12953542840),(1326,109962371137673),(1327,15839396033),(1328,481918149437308975),(1329,13960224928),(1330,1094477525197996179),(1331,517962341497954329),(1332,16980345020),(1333,16980344989),(1334,16979828829),(1335,101167351095335),(1336,53331280240666),(1337,63228093325386),(1338,106115490054193),(1339,344400152790210057874878838927503187779616),(1340,1053955574717079606),(1341,15167774855),(1342,100065759207481),(1343,53331682918429),(1344,133606435012778),(1345,436896997979717657),(1346,76168082456772381138747422),(1347,6457126115804684189728),(1348,563016478237302816),(1349,563000535318700064),(1350,117269494144196338226946082),(1351,14942159955973921529862),(1352,752161614132011050),(1353,1013431425616593053),(1354,292766414929133593),(1355,122105197422654854925770786),(1356,123617129618057371515781154),(1357,544971292261220377),(1358,20771621605571397517321946642887704608),(1359,11745443982),(1360,292766964282294289),(1361,113259361722383),(1362,123158188392481),(1363,927827290380263451),(1364,927843788289327131),(1365,15772434602),(1366,927847080649941007),(1367,846779546095443998),(1368,7158183480145401471146),(1369,873801694353686703),(1370,531488535422361650),(1371,139104463184059),(1372,139104463192252),(1373,138554774405298),(1374,531488535422451799),(1375,436899746691678225),(1376,105565532872871),(1377,1049463519559671978),(1378,1017931177355690118),(1379,563008783803605018),(1380,133606434980006),(1381,15167963207),(1382,1139543759182545066),(1383,138548934877277),(1384,702645111263797276),(1385,1044958822836748464),(1386,1008908581582118970),(1387,73146875099735434166681735),(1388,7084252339178557669408),(1389,9298248997517256466510),(1390,9298248963432396005392),(1391,846779544618786955),(1392,8670987641421523443850),(1393,123709286932626),(1394,124256626532487),(1395,96768768532615),(1396,9335115465721481019580),(1397,12282290222),(1398,100616522031211),(1399,15772434607),(1400,8265100726655300206736),(1401,9334980346181814173743),(1402,15906234534),(1403,16980246729),(1404,1008927826794651804),(1405,134704335896755),(1406,1053955570623471646),(1407,128656685842462),(1408,16309379274),(1409,702630265306365982),(1410,1135035757279961163),(1411,8929233021562488823895),(1412,139101174431920),(1413,139101174431919),(1414,103916131188911),(1415,129200737411102),(1416,53332219781149),(1417,129758144315435),(1418,14362787950),(1419,292766414727798813),(1420,562982392370028573),(1421,7919722543),(1422,563016481592803357),(1423,869298094390771864),(1424,9298086833846011830353),(1425,7600761199081552486428),(1426,114912791191690),(1427,101167351849095),(1428,1094498966211616915),(1429,7158129430351393734795),(1430,100617058852935),(1431,16241320023),(1432,63227757674522),(1433,106115221422237),(1434,8265105178570498179094),(1435,8929233055646141317142),(1436,9298122849998177460310),(1437,9298249001915302977622),(1438,85772310077578),(1439,129204428857510),(1440,106115422945455),(1441,128103306305670),(1442,12953551032),(1443,7674638256169058181262),(1444,968375087236792473),(1445,1135040157473800222),(1446,16980345019),(1447,1135040711928275127),(1448,16980525244),(1450,85772309971079),(1451,85770296557661),(1452,819723859510845494),(1453,914334090999971996),(1454,102815746990234),(1455,8670811983992216232071),(1456,869298093920854161),(1457,1094477526137757831),(1458,8265105198911530434592),(1459,544998782669103126),(1460,127557778587783),(1461,102816284008587),(1462,11745444006),(1463,103915594236043),(1464,8928787148155472281630),(1465,968375087236792467),(1466,101167352135855),(1467,15100133406),(1468,563013181514416158),(1469,1044931877083512864),(1470,544988887400505376),(1471,16308322334),(1472,7651278878),(1473,9335115460773275992240),(1474,16980123832),(1475,70727916101855220691492895),(1476,1008919573410086987),(1477,481935742965604383),(1478,1139544861982597307),(1479,96768767647783),(1480,56221544654215406439940154),(1481,963870386016215063),(1482,873799495061995695),(1483,67706708771828323725033504),(1484,837755296490446875),(1485,963872585039691799),(1486,70729761325729785745686542),(1487,1008885483583037465),(1488,8265006115321614401583),(1489,4058639521273291857951),(1490,4353823445353052291103),(1491,139103993348283),(1492,770207352883642415),(1493,292766964819157017),(1494,355810761995763743),(1495,4543737652899440944576460583747615),(1496,292171985335611996830397841430),(1497,128656685785135),(1498,869298093920878737),(1499,56826413437437686773571754),(1500,16913424579),(1501,1099011913835569335),(1502,1139539912301224081),(1503,26598987721399481596559367),(1504,15906300079),(1505,1067467471634702478),(1506,138546518958173),(1507,4464404830053214715921),(1508,806236150439534614),(1509,623994927707669807594994319416),(1510,529881862608148295450599219232),(1511,124258706907271),(1512,123617277192009961460531234),(1513,544971292999589920),(1514,8744630492082187133098),(1515,9335115465721078317232),(1516,68010194893609404044935313),(1517,1002768005516987078039959044162),(1518,64684431138816591129526358),(1519,846779546229514387),(1520,932341891634380939),(1521,1017931177355690127),(1522,9298023757610222092320),(1523,113811198886023),(1524,37783396411922745173442592),(1525,170161290062386623195773580339346078449696),(1526,37783396511001936975593504),(1527,562985691508981791),(1528,797205857883873312),(1529,138554774479026),(1530,1094498968627724434),(1531,106114617417881),(1532,129757473013905),(1533,123314123327853821684154434),(1534,4612230989720387510304),(1535,2312442309725920209139147519655954),(1536,1017927327051800742),(1537,1139540461117472944),(1538,124808529838247),(1539,1013430876397371481),(1540,9335061410980207755409),(1541,1013430876934242449),(1542,93545240200359732375862656399881901963303197692256290),(1543,1089988765688979542),(1544,76472823227382396752560322),(1545,1089988765688905814),(1546,562985691508981786),(1547,9335115480014729380011),(1548,13490323601),(1549,963883577874497583),(1550,2170465433432234133306648727715874),(1551,1008923976020402319),(1552,1135040712532254903),(1553,79172219625488),(1554,76169411005169252497227808),(1555,15906332826),(1556,725148267604353111),(1557,1000293334364213400924642885664),(1558,133603213631642),(1559,139103993200785),(1560,11677851755),(1561,62266394973557464431452192),(1562,68727262158908),(1563,133606435037354),(1564,7600761188634916823101),(1565,391843957598208031),(1566,64680704482127554392883217),(1567,9298167905234562187296),(1568,102816082436235),(1569,995398333932773533),(1570,927847088032497728),(1571,932341341542989959),(1572,463042773885921388901270216726),(1573,1089994261569134675),(1574,5111721875594911763182083952533536),(1575,304928561301738840796504910409280050692127),(1576,106115422937241),(1577,343035700293123944161880310115436528853024),(1578,13087719598),(1579,128656685842479),(1580,128656686301302),(1581,1139531664621789362),(1582,8707655889657545629727),(1583,9335119977565700087904),(1584,517962341498150943),(1586,1139514066328027168),(1587,1139539910958997660),(1588,16980246704),(1589,16980246673),(1590,139100771729547),(1591,9335007374382219100317),(1592,833201668345823249),(1593,1551067340454308246702162810114858507797912673134213070879),(1594,9335115472319087657117),(1595,139104126697578),(1596,14905514202092173467682),(1597,67707741924623682070036512),(1598,544988887064510493),(1599,702614874022477854),(1600,1139541005906599983),(1601,1139490428371681361),(1602,1139541007517171728),(1603,16241246295),(1604,12214714455),(1605,5132004283687885896050097743904864),(1606,4058720595963329904666),(1607,1139544312159625399),(1608,139103993192593),(1609,9334984826141941293086),(1610,76472823074239115479081056),(1611,76472823074239115479138400),(1612,42041176314904149858726616778322337824),(1613,139100771770522),(1615,1134986277444886544),(1616,62266763908438938018504736),(1617,138544975421470),(1618,85772310036623),(1619,515036254834863527255426039944),(1620,56522964101058362211762208),(1621,7158178960051690094726),(1622,851216066855305233),(1623,481938491744444445),(1624,60476293931022),(1625,123616354697178088592392221),(1626,819690870336127006),(1627,1139533863577682065),(1628,873801142584434822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dac352893f0ed9 0x2a723eec86d0ec6 0x174450585bd0ac2 0x1e043cb86b105ea) (w 0x255a443c86d0eb2 0x9843158b4905c6 0x2a7648b86ae927f 0x2d4e2a48be905ea)) (q (w 0x15245a989170f29 0x294617a8a5096a7 0x2d4c3bf87830d52 0x21b40448887127e) (w 0x2a14363493f8a92 0x2a1643687dd127e 0x13525a9c30115e5 0x1ac424a892b1906))) (q (q (w 0xc043154c638f02 0x2a762a48a9c9907 0x1e34253822f1181 0x24ac37087550f0e) (w 0xc042a48a9d122e 0x129c2468b4c894f 0x129e2a480891906 0x129c460c9170efd)) (q (w 0x15240448c631906 0x32dc5424a9d8182 0x754060806302d2 0x318e1ab81910cb2) (w 0xf5c64ec22f13f5 0x24ac26a821b0e76 0x125439e88ff036e 0x1a7c35e8aad122e)))) (q (q (q (w 0x1cdc399884f0e7e 0x4041ab819118c6 0x18c32c80c103aa 0x2fbc339406382d2) (w 0x1ec109865f03ab 0xd5e0a08c8c8427 0x95c147821105a5 0xc5a108c5cf01ee)) (q (w 0x50432cc2d1041a 0x14ea631c84717df 0x1bfc3964cbb845e 0x1bfc3684cbd8e56) (w 0x2f1c32f4cbf8d9e 0x1e4a660c7010e56 0x83c5d24c7398e6 0x31cc1558cc38632))) (q (q (w 0x1f0432c82e30422 0x234c3e085d10282 0x123c1f187ee8423 0x1e9417282b90922) (w 0x8d418b879d09a6 0x1ae432e87151016 0x84438786d50e0a 0x234e50d869a8423)) (q (w 0x31ce3958c7d0d39 0x211c4d082511041 0x31cc0a085d10cb2 0x2ec2410c7c10182) (w 0x1c8c354885d05ce 0x30407b8821101a 0x202c46948218f82 0x208612988210e1a))))) (q (q (q (q (w 0x1ae435d82e71211 0x208641086950d9e 0x86c17881cb057d 0x2fba178c3170632) (w 0x173c55a48d385d2 0x31ce64f83569343 0x288456a4cc580f6 0x1cb4663c4d3091a)) (q (w 0x5a42a387271852 0x2882614c45d0182 0x30a42e84cc9891a 0x18c12988170e56) (w 0xae424787ee9853 0xf8c1f0879d09a6 0x1e5c339845d03a6 0xb943ae878b0dca))) (q (q (w 0x8340ea4ccb85d2 0x332c18b41d5846a 0x75610981d5041b 0x5a40ea819118c5) (w 0x331411a820c8427 0x2b3c1ab420d98e6 0x5a4109820d0322 0x84e1858ab8841b)) (q (w 0x32143368c63899e 0x3204631878e98e7 0x1e143f74c638a8e 0x172c29987510dbe) (w 0x1234248848f07c6 0x117415c84d30f4a 0xb94639879d18c6 0x3042a3831705c6)))) (q (q (q (w 0x321422e8c5c98c7 0x318c11782350ce2 0x30a41068169034e 0x18c060854704a6) (w 0x31ce299891098bb 0xb9c35886ad08ba 0x332e18b8cc585c6 0x6440a08cc50cb1)) (q (w 0x8340b4854718ba 0x18c06082531852 0x19c43cd8c7698bb 0xc5c17185cb06be) (w 0x19c2666c357091a 0x333411a8ccf86be 0x33461af86b0999b 0x33340c88357092a))) (q (q (w 0x5a4614820d18ba 0x83603182530182 0x69a614c8d30ba1 0x1e7c3544c5d8426) (w 0x1c8c0b48c5d0322 0x18c43584cf18be 0x8bc4ff80ee8f3f 0x1744060886b0f3e)) (q (w 0x203c3918c290f06 0x18c0608169041a 0x197c1ef87a4841b 0x27fe17386588f3f) (w 0x16b262ec0ef0ecd 0x131a279c4f709e6 0x84c34a420d841a 0x1b2c1a984d3092a)))))) (q (q (q (q (q (w 0x1b3c22e85470c72 0x206465f85d10b5b 0x18c12980c102d2 0x83610686c7041a) (w 0x151c2468a210e75 0x254c3a085d109a6 0x334e39b8169034e 0x5a4669819115b1)) (q (w 0x1cfc22e859b0182 0x83439b806304a6 0x3bc4cc88a0841b 0x1c9a56cc5330a4e) (w 0xe1424684530f72 0x1354394834b0702 0x115448b83c30782 0x4041cd872d0f3e))) (q (q (w 0xf7c39588d90e02 0x5a438f865f0a92 0x30ca1cdc4c51546 0x177c2f0479f898a) (w 0x13541d38067007a 0x76405380a50436 0x8d41ef82190c9a 0x308c32e403d8a92)) (q (w 0x2a8c3cf8549007a 0x26a4109403d898a 0x1db41718a2b0b96 0x1d140a088d30cb2) (w 0x29626285491766 0x29e0db829f0535 0x84e11a821b0f3a 0xe9e2628aa30cca)))) (q (q (q (w 0x29e10d80a70631 0x32122efc2e90fed 0x19b22f0c52b0a3a 0x22841e0838f070a) (w 0x17844cc855907ae 0x29c11785df0ce6 0x84c33889170cde 0xf408080a5074e)) (q (w 0x2a8c0b4810b0736 0x53403180c1098a 0x29a1cdc20d034e 0x1e0445d870d0202) (w 0x1d8c3348549046a 0x3040b48aa30736 0x2a621cdc20d098a 0x8bc18c831704ee))) (q (q (w 0xea430d872d01de 0xf641ed872b08ca 0x1354269872707ae 0x1c7c34e8ad51256) (w 0x178636b871b0e4a 0xb9c18b820b05a1 0x13140448aa70d4a 0xe8c2b28bfe8417)) (q (w 0x135426984170186 0x27dc2e88151059e 0x2a9c35282e7092a 0x27fc26284390eca) (w 0x1ac21d1c4c50d4a 0x1c422b2c69b0b3a 0x8bc14183d701de 0xc5416784d51256))))) (q (q (q (q (w 0x15941738495062e 0x15242e88141138e 0x134c1c18bda8c9b 0x18623dcc94f1242) (w 0x1ee424888d3891e 0x2f4c54b47b9929e 0x1aac34b86b10f72 0x9445a446978d42)) (q (w 0xc54355c2cf053e 0x29c34b82e711b3 0xe8c2a4864d0202 0x5a42f0820b0282) (w 0x83426280630182 0x1c32105c39b0322 0xc5414f82831692 0x31aa141c2510ba2))) (q (q (w 0x1d8c29f8527097e 0xa0c16744bf898a 0x1aa442e854905ce 0x64410587230ec6) (w 0x18c06081690736 0x29a105c20d098a 0x40411a82838a92 0x8d436788bb0d72)) (q (w 0x1b0c0b486571546 0x83410580c1098a 0xb9c46c8cb48737 0xe6c0c886950276) (w 0x18c0b4820b0d76 0x28843a0420b841a 0xf7c26a848d0926 0xf7c1e083850e76)))) (q (q (q (w 0x1cdc0b48661034e 0x2a021cdc4c50e66 0x20ac47180c30bee 0xcec316846f122e) (w 0x135426983db082e 0x50439787390ba2 0x1cec1c08383092a 0x12544fb892b1242)) (q (w 0x2ab41cd81910d3e 0x1c6435e8733109e 0x10e4262820b0e6e 0x5a403180c1041a) (w 0x209427540638216 0x82e1308b6317ea 0xc5a106c70f057d 0xe0e11a82bf82fa))) (q (q (w 0x134c22e8a2d1015 0xe6e2e7817d0926 0x1292237cc250f2d 0x1174405845b08ae) (w 0x5f410a84d30356 0x75c249807b046a 0xe6e1cd813505be 0x12964058c730e21)) (q (w 0x25543c486e30c15 0xc5c13b84a5178e 0x151c0a682c90f3a 0x5f411a839b08de) (w 0x53461e870a829b 0x5360be8cad02fa 0x327c1818c850b95 0x19c422e84d3091a))))))) (q (q (q (q (q (q (w 0x5f40a682778cce 0x31c442f414d8a8e 0x124c269845d0096 0x2642025c17d0182) (w 0x16cc3d285090a6e 0x1e5c3c8829f08ba 0x151c2e7804b18a6 0x236a025c17d0182)) (q (w 0x2ae42c788a9115a 0x1d6c63b85c70b96 0x74488439b8606 0x12c181839b08ba) (w 0x5f406085470b9e 0xc0c51f8590803b 0x743bb87730a22 0x3040a6854702fa))) (q (q (w 0x5f4060854704ee 0x231c03c8c52803b 0x5f4638817d10c6 0x218c1058c868097) (w 0x12c1818319053e 0x30411a8b1502fa 0xa7c431820a8097 0x245c18187750632)) (q (w 0x8d402587770a22 0x12e0608b1502fa 0x12c03ccccf0ccd 0x1e7200ec4c7003a) (w 0x115c269404b82fa 0xf841f184a30c32 0x1ac40e985dd036a 0xa843ac87890dc6)))) (q (q (q (w 0x5f402582ab054e 0x30f4025c07b046a 0x31f432a414d82fa 0x9de33381d38ce2) (w 0x5f40608c7b029a 0x15ac359414d803a 0x5f435886ad0dfe 0x13b4489439b8a8e)) (q (w 0x101422e87930f1e 0x125424384d307fe 0x5f42a3839b0272 0x11be0608cd10737) (w 0x11743c486e305e1 0xe6c237849509a6 0x1ec11a82810216 0x1e72178c17d0182))) (q (q (w 0x11941f0861918f2 0x125426984d508d2 0x1dc436d87770d4e 0x5f406082f10e8e) (w 0x740a6817d04ee 0x5361d085b8803b 0x9de19b83310a01 0xbc62e7817d1985)) (q (w 0x2d1a1cdc1e704d5 0xc621d0c3ed049a 0x303418b446f82fa 0xe6453944a382fa) (w 0x2f44325861b0b12 0x124c26a814d0946 0xa9c15082ab02fa 0x26aa153c45708b6))))) (q (q (q (q (w 0x128e18183999902 0x1e5c24982a709a5 0x232c3c486e30946 0x5f42a382f10556) (w 0x30407b86f50ba2 0x12960be89528947 0xc0c2998c551355 0x1c5c2e885470e22)) (q (w 0x304251880b094a 0xa32251c7c3003a 0x5f418c820f841e 0x151c64e8772894b) (w 0x20142e8846f07da 0x1f0c00e80c10946 0x2534153879688df 0x1e2437186b10636))) (q (q (w 0x151c17882ab0eb2 0xa9e0be80c10ba2 0x1c5424b8a771911 0x1de2153c17d054e) (w 0x17440be8c9910e6 0x11bc15388050d4e 0x131c00e80c10f86 0x51c0f28b5c854f)) (q (w 0x11be04683a08637 0x125e0be88df0415 0x125c1178963016d 0x3f40e2829c892f) (w 0x51c0a28bf509d6 0x98444f84a384c2 0x15ae5be86308a23 0x3f404881c50069)))) (q (q (q (w 0x15ae2b58035807e 0x15ac24980350fc5 0x16260a381450ad7 0x227a237c46f0ad5) (w 0x11be2c4846f04be 0x15622b5c14717b9 0xd42b5824d184e 0x2d42237c46f07da)) (q (w 0xc0c37b83030946 0xd4275446f88de 0x164660987768b13 0x2a5c31e462d990e) (w 0x11be0be846e8c7b 0x2341f68bc303e1 0x218c4c581490f1e 0x1b6e0048b548c97))) (q (q (w 0x1e3c37bc3ed149d 0x5f4031864b1136 0x1b4a325c0c10a8e 0x1a9c3bc877305ea) (w 0x11bc567864b0eee 0x151c031801d054e 0xa9c2378cb70182 0x125a325c063003a)) (q (w 0x22743dd449782fa 0x32342c846d3853e 0x125a397cacf02fa 0x218c0a4808d009e) (w 0x1b4e02d86d2892f 0x3e451984fb1489 0x125c5a786d30292 0x4d40be8acf0e5e)))))) (q (q (q (q (q (w 0xa9c237864b196e 0x190224bc063003a 0x2612325c547006a 0x262c3ef46d3984e) (w 0x1b4a42fc8630c62 0xc7a2c4c64b0b12 0x1ac16f806103f6 0x16240468c2703ca)) (q (w 0xa9c060888904be 0x26e2030c497003a 0x10be0988129085e 0x162601f80fd136e) (w 0x17c27f896307a9 0x9842308bf505c2 0x217c0468863159e 0x1ac2046c17d0b12))) (q (q (w 0x1cbc09c86a71316 0x32a2046c17d011a 0x2b3c030808d053e 0x74153846f02fa) (w 0x1e3a00ec49700c6 0x326c00e40618c6e 0x7626382a7092e 0x26dc14d8025085d)) (q (w 0x22842ac408d81fa 0x285400e42a79332 0xc2c25b89e6803b 0x10be24a835687ab) (w 0x1e5a237c17d1979 0x1c5a24bc2ab1852 0xbc22c4c17d1852 0x3042378589092e)))) (q (q (q (w 0x1f0c12985d102fa 0x151c37e8726892f 0x1c0439582ab0ba2 0xe622c4c17d1982) (w 0xb8c17882ab1196 0xbc60a0817d0cb2 0x151c1788c910e21 0x94c3e185890422)) (q (w 0x17440be80c1092e 0x74a108c4c70f86 0x3044108c7b0096 0x131c108825302fa) (w 0x30a452787908097 0x173c1f6854702fa 0x8460be865883a7 0x30423781d303a9))) (q (q (w 0x117466341d382fa 0x26aa0eac72b0e4e 0x1d6c0be8c630616 0x842178c0c11902) (w 0x5f40a082f1198a 0x318a178c0c10a8e 0x76410a439982fa 0x6d40db85d30102)) (q (w 0xa7c15c829b0bb6 0x2060be82e50632 0x10641b0849107c9 0x1bd4221844509a6) (w 0x85622e84d709e6 0x122c279832d0101 0x6b40ec84910c46 0xa6412882d309a6))))) (q (q (q (q (w 0x85407180f501e2 0x50415f8319053e 0xeec0be83990142 0x117406085470b9e) (w 0x74c0ea82f11996 0x94c02580c10a8e 0x1ac2025c17d003a 0x1d6c64086711356)) (q (w 0x20422e861e8103 0x84417182e7061e 0x75402582350282 0x3042e7854703a6) (w 0x12e00e825302fa 0x1e5c040c49306ad 0x5f465e835f03a7 0x76640b85d083ab))) (q (q (w 0xc4a108c8a70f1d 0xb8c5344215853e 0xd5c24681d5057e 0xfb463442bf82fa) (w 0x75466682bf045e 0x12c0ec817d0182 0x76263801d04a6 0x11942448bfb09a9)) (q (w 0x2a5c54785b708d2 0x5f424982f317a2 0x2ba462e404b8462 0x3cc025876d1456) (w 0x8bc3328c19094a 0xc5418c879d05c6 0x173c0be87090556 0x1d9436c87430a8e)))) (q (q (q (w 0x1524262876b0e8a 0x218c4ed885a81e7 0x1f745178319053e 0x15242628bb315e6) (w 0x7560be88df0182 0x12c00182590ad1 0x2a343018583061e 0x160c309832f0b7a)) (q (w 0x124c5448769151a 0x7545a9876d1842 0x1d943b580f30502 0x151c5d987430db2) (w 0x5f406085cf0a92 0x12e164801d098a 0x5f418c82851759 0x105c4de852e81e7))) (q (q (w 0xf641ed861b04fe 0x75624984d309aa 0x75213fc0f30ba1 0x2f440eac5d10b42) (w 0x1e243ac817d05e6 0xa16118876b0dc6 0xc5415085dd03a9 0x1e243ac817d050a)) (q (w 0x756118876b0dc6 0x1e4c29e8a290691 0x1d6c2d08c191356 0xc0c2e882858e2a) (w 0x8d43cb8671196e 0x12c13f822f03aa 0x30400e84c50ed6 0x5f4053427f8e2a)))))))) (q (q (q (q (q (q (q (w 0x13143b580890543 0x107c2dc42bf8202 0xf6c2ac861b0a56 0x135426983d707b2) (w 0x1d64178c49317a2 0x13143b586e30f12 0xbce118822f02fa 0xbcc3cb85f31539)) (q (w 0xafc117875b05c6 0x13143b5808906c6 0x9fc085817d0872 0xafe060801d0096) (w 0x2d440f286111509 0xa7c43189db0c62 0x2243158315098a 0x221a179c4c50ed6))) (q (q (w 0xafc17982ff0602 0x9fc0be84c50ed6 0x9fe060801d0096 0xafe3dd8ba911fd) (w 0xb8c2e885990ed2 0x1f72179c101098a 0x2d221b1c30105fe 0x16643b48261042a)) (q (w 0x1da210ac4c50ba2 0xbcc10a43998b32 0xbce2f98c08842b 0xbcc42d81450fb9) (w 0x13143a282dd104a 0x98447f81c506c6 0x40426285990ed2 0x8bc11a86650ba2)))) (q (q (q (w 0x5f44ef8709042a 0x23744d54215898a 0x124c30543639832 0x17442d484d3092a) (w 0x1c3c15c82b50592 0x5f418c82ab0daa 0x12c4ef827e87cb 0x8bc0be82f08833)) (q (w 0x31541b142f18462 0x17442cc87131452 0xb8c1788717196e 0x1c1436a870f045e) (w 0xf9411a84190cba 0x12c13f801d042a 0x5f448443e58182 0x134c1ec88d28833))) (q (q (w 0x17444a785a90f4a 0x107e15a8a9702fa 0x1c1418b870f0df2 0xf9420c817d0daa) (w 0x74025827f042a 0x1e1c17843e58182 0xa842e885990eaa 0x22408082e30c56)) (q (w 0x2d443ca446f8182 0x18ac23785d10b32 0x11be060808905c6 0x18ac23789170dc1) (w 0x11be060808905c6 0x125e26282ff1509 0x1d543c3841f0629 0xa842e885990dc2))))) (q (q (q (q (w 0x30408080890c56 0x19ba20fc17d08de 0xc0c2538c830706 0x107c2e88599092e) (w 0xf94237808902fa 0x12c13f80c1042a 0x15243b5404b803a 0x1daa10ac4c50182)) (q (w 0x8bc142427f898a 0x1744079803d0f2e 0x1c5432682e705d2 0x5f408582e30e56) (w 0x12c10a827f098a 0x83201ec0c1003a 0x8c4167831504de 0x1b5438083170282))) (q (q (w 0xd2461b878e841b 0x1e5c51481d7114e 0x19340a082d11832 0x1d6c0ea87930ce2) (w 0x168411782350e56 0xf42e8820d01e6 0x9fc262817d0216 0x30400e804b042a)) (q (w 0x1ac42f98796807b 0x1d6c17182e705d2 0xb3c137860881e7 0x8bc11880f3062a) (w 0x1dac0a08089014e 0xf414081010e56 0x5f4060810b042a 0xf6025801d098a)))) (q (q (q (w 0x1db42e88a2b1355 0x504174859d0746 0x1c7c3a2879f0e12 0x3ce17184c502fa) (w 0x7562a489df0e01 0x1b5438287b90c79 0xb942e8859d0e1e 0x5f4079854903aa)) (q (w 0x75620c870881e7 0xc543dc826f152d 0x1c0418b8141059e 0x167438786d50e0a) (w 0x3cc0ea85490ba2 0xd8a079c4c502fa 0x3cc06041d59452 0x83618585f281e7))) (q (q (w 0x2242a481010541 0x30210ac4c50e3e 0x1c741b1427f927a 0x1ca4178872d1452) (w 0x8d432f827f0b32 0x1c7c2f08215045e 0x5f436b871b0e4a 0xb8c06080f3098a)) (q (w 0x2960be80a4842b 0x1d9c51085391351 0x1b6414082b9183a 0x16643b487450eca) (w 0xe8c17285d10632 0xba4262876d0282 0x7543b4428582fa 0xa1411785d10b32)))))) (q (q (q (q (q (w 0xe8c3b680a5074e 0x404262817d0e8a 0xba4060814105c6 0xa163dc8a96814b) (w 0x5f4372878b0eba 0xa160be82848543 0x1d3c33581d50f0d 0xca419583c483ab)) (q (w 0xbc4658828485e3 0x8bc34b82a103aa 0x22410980a7122e 0xb9417480a50a92) (w 0x5f4171821505ce 0x12c01e80f30202 0xd22052c0c1003a 0x3064514883b0e3a))) (q (q (w 0x197c13f85990e52 0xc5c396822f046a 0x5f438f85e11386 0x1be2053c0c1098a) (w 0x29405381410d56 0x74025803d01e6 0x273201ec781003b 0x228c05c404b8b36)) (q (w 0x51400a8091007e 0x28bc025825105ba 0x1e74334874d10d6 0x1ed2025c2ff0182) (w 0xfb42e8804b192a 0x1c34406879d0cd2 0x166c00e80c100c6 0x26841288a3c8097)))) (q (q (q (w 0x1e0c288877f0b06 0x2963b7859b0ba2 0x322c44f84a31571 0x174443580a518be) (w 0x304656876f0b36 0x317c0f887e6814b 0xa7c3c18863011a 0x1aa45d0879d05ea)) (q (w 0x19a42e8886b014a 0x12c2cd80c100c6 0x743b7803d098e 0x1f9c12f8bde811b) (w 0x21ac01a82ff145e 0x131c3b7859b0ba2 0x325c2cd83a4806b 0x131c025808d006a))) (q (q (w 0x743b7803d0b36 0x174437b886a806b 0x1f1c2cd84c70097 0x7401a803d0ede) (w 0x51c0a287e6806b 0x2364078c28807b 0x317c2e384cf0b29 0x1e0c40785d110d6)) (q (w 0xd439180c1011a 0x9ec2dd40a5803a 0xa6407c8bf4814f 0x756407804a81e7) (w 0x1f1a0f8c80f0ba1 0x29600e80a503aa 0x304046830b0f05 0x29400e80350e46))))) (q (q (q (q (w 0x23402587c6811b 0x12e00e880f003a 0xb8c0a086590181 0x12c354816f0ba2) (w 0x7401a8723014a 0x87201ac01d101e 0x1df2025c2cd14de 0x75c0ed82070a6e)) (q (w 0xd601a84c6811b 0x1314052c93d0ec5 0x7406080351062 0x79c29b820683ab) (w 0x20bc2e8421380de 0x9ee18082f2842b 0x13143b180890505 0x227a141c1010182))) (q (q (w 0x98447f81c5007a 0x17443c085990efe 0x1524141816f0d52 0x30400e84c50ec6) (w 0x75439180350202 0xbfc3154283803a 0x24fc05285990efe 0x13143b180890a92)) (q (w 0x27a052c7810e46 0x2dc6138021028e 0x27e03785590176 0x23fc21484ff08a5) (w 0xd243bf840d04c2 0xfcc1fc88d708f2 0xbfc109877d013e 0x1e04052816f0d52)))) (q (q (q (w 0x19a411784c50ec6 0x1d340608283046a 0x75401a810100c6 0x19a413d801d0e46) (w 0x304141822f046a 0x18e00e87230e9a 0x79c29c83930a4d 0x2ba204fc4c507aa)) (q (w 0x9445f940a58602 0x17442cc82cf0efe 0x1f143be85490f02 0x1d8c044878305d2) (w 0xd40608141098a 0x20d20eac063003a 0x76c046877d040a 0x1df2046c2d103ae))) (q (q (w 0x7d416881db106a 0x245c3bf808d0406 0xba40ea822f0f02 0x13143b185490f06) (w 0xd403181410182 0x854386408d803a 0x1d8c04487c483ab 0x14e44d485ca842b)) (q (w 0x1df446084c50e9a 0x13143b18549042a 0xc2c35442158f02 0x854171831702de) (w 0x7401a80630182 0x2f5c6354063811a 0x19a4117874d0a7e 0x2e243be4215846a))))))) (q (q (q (q (q (q (w 0x7d41eb84bf0782 0x8d4334821518d6 0x1524044808d00c6 0x7401a84c50ec6) (w 0x21c4366401d8182 0x11742a386cb06a6 0x168c36782ab0ba2 0x1adc36286b90da2)) (q (w 0x168c58d4035803a 0x1b0431c89aa80c7 0x18c5bf86cd122e 0xc640c387c70d2a) (w 0x18e36286cf0556 0x2360c3818f0ca9 0x1ae400e80630d6d 0x1b2a01ac035003a))) (q (q (w 0x1f1a031c8191636 0x1b4426389530dee 0x18c36286cf08ba 0x2cbc6078776842b) (w 0xa0e40c85d084f7 0xa1607e80f90c39 0x28fc55c86390ba1 0x18e10a80631032)) (q (w 0x1ada10ac1c509d5 0xd435d801d00c6 0x206c49e4035803a 0x1b0a031c4c50d86) (w 0xbb2150c4c5127a 0xafc36642e587b6 0x1aec15086cf0b32 0x131436181010a92)))) (q (q (q (w 0x7435b803500c6 0xafe29a8994806b 0x14ac2df8311197d 0x131c65183ed0ab2) (w 0x8d432b86c5045e 0x167c4e742ed8da2 0x1adc176803485e3 0xd400e8cbb003a)) (q (w 0xbce27d855685db 0x98447f81f91576 0x14ec2cc86cd0f76 0x18c08085d10d9e) (w 0x131435d86c30a92 0x1adc01a822f05da 0x28243584035803a 0x1c24155876a80c7))) (q (q (w 0xc46403877885db 0x2fa40c382ff0d29 0xb8c3688ca30d9e 0xd400e86bb0602) (w 0xd8e12b8698806b 0xd4c5b8438389ce 0xe8e2a386cb0926 0x1b3c36882e90ba2)) (q (w 0xe9601a801d0d6e 0x1e421d3c2030aad 0x324c3e343e58926 0x17442a486c30b5a) (w 0xd41648253074a 0x14921d2c01d0d6e 0x10c460843f383ea 0x10662e385cb1332))))) (q (q (q (q (w 0x7435b82a10749 0xe961998a128543 0x7440c441f866e 0x2a4414d446f8542) (w 0x31d434a44978202 0xb9c29f83770b96 0x125c14f831305c6 0x173c65d81db0d82)) (q (w 0x206c3678b0f0d96 0x1f2c2c385bc892f 0x76c1408231059a 0x169c2de42cd85d2) (w 0x12240a182cd0626 0x125c3688ca305d2 0x2c3c2cc86cb070a 0x1b24361881b0d9e))) (q (q (w 0xd4150846f098a 0x172a01ac01d0d6e 0xfcc04e8523075a 0x14ac50282da8287) (w 0x13bc28f851903ae 0xd436342a189ce 0x934330401d803a 0xd61eb83df0ab2)) (q (w 0xb361c2853f0782 0x20b43758b1b0e75 0x2f242bf446f803a 0x175416d44978a0e) (w 0x12964168c448947 0x2b2a253c969075d 0x7425244bf836e 0x1af463087028a23)))) (q (q (q (w 0x131439a873f08ba 0x147e00e87370a22 0x11141ff834b092d 0x147c39e84ed0886) (w 0x1ff407b873f08ba 0x11bc28884c50e6a 0x7435e87030e6e 0x125e0b8869e88df)) (q (w 0x1a7a288c1db131d 0x944288451f892a 0x14fc01a453b8e32 0x1cdc55682cc8ad3) (w 0x1ccc375873b0a8e 0xd7c39a42cd803a 0x151c2d4c73f0b13 0x16b600e873b0dd6))) (q (q (w 0x2aea2dbc7e10e7d 0xb6a29dcb4f0a76 0x86c0eb822f074e 0x6dc27d8547043a) (w 0x248438c826111fe 0xe1424985b70a76 0x16b408086bd155a 0x1bac2a3846f0e6e)) (q (w 0x1cec16687410e66 0x13142c442cd803a 0x1bac166873b0a8e 0x3112166c01d0e7e) (w 0x50a29dc01d1056 0x24e20a1c4ed0a72 0x5042fb8a810702 0x308455d871904a2)))))) (q (q (q (q (q (w 0x13b435e81430e82 0xb3423787370a76 0xc7c437453b803a 0x14e45a881fb063f) (w 0x16de0a387e48b5b 0x134c2eac6f71549 0x11742d687410926 0xb3429d84c50e6a)) (q (w 0x16b600e87370e7e 0x1f941c881e91501 0x13144ed80f304c6 0xf3c58040f389da) (w 0x3cc55d82910a0e 0x14ec2d684ed099e 0x7600e846f059a 0x2d42079c1710d39))) (q (q (w 0xbe416e4291860e 0x64c3f5891e859b 0x16642d087148723 0x1e4a237cc59079f) (w 0x11bc3898c590b3a 0x14ee17e8b5088df 0x16b60c983091079 0x14fc2e58af90ab1)) (q (w 0x1f0c2c583070496 0x11bc06085ad18ae 0x103c22945ad803a 0xc1c00e45e181f6) (w 0x15641d984188be7 0x17cc125853f0b96 0x16b600e85ad066e 0x17ce62b8a7f0ac9)))) (q (q (q (w 0x17de0b8817b0ca9 0x1e3c3cb86490d61 0x112409646098e56 0x25dc2b2460b889e) (w 0xf5c4368c571036 0xc9418282030ab2 0x16b4060801d0496 0x15641eb8c3e8c23)) (q (w 0x1c02311c2030c3f 0x134c2ce85a51166 0x2c8459184a90c12 0x64c0ce85f318ae) (w 0x30400e861102d2 0x284400e44a98b5a 0x1c5c2ce87968b4b 0x10dc2d583488be7))) (q (q (w 0x282c45a83ff0b02 0xf5c2ac852b0a82 0x206c2b285f314fe 0x49408d84bd0ba2) (w 0x64c0b48bb9149a 0x2ecc00e85a50496 0x12a42d6846f0182 0x3045d981d48237)) (q (w 0xf7c53f411b8236 0x10de3b3866d0d5a 0x11be08088591691 0x7408d82c11611) (w 0x250a254c01d0496 0x10f439045a5833a 0x10f60608a610e3e 0xa5e14b84fb1575))))) (q (q (q (q (w 0xf5c14b82510879 0x18b410185590aae 0xb8c0b480c11766 0xd1c22a846e852f) (w 0xf5c1fe804509ae 0x80c2ac899913b6 0x5a42548437052e 0xc9c55183210326)) (q (w 0x7408d82c10b4a 0x1ef432b42978182 0x92c14b43fd8bee 0x76c0254297803a) (w 0x74628811a8097 0x29d43e24297852e 0x19a403f804b05c6 0x1c8a025c2c10b4a))) (q (q (w 0x74060804b18a2 0x46c14b87630efa 0x72025c0c11766 0xa9c437407f8fda) (w 0x92c190811b8a6e 0x1fe03f819d0096 0x305c56c4297803a 0x14cc41f819d063a)) (q (w 0x21ec3b442a7883e 0xf0221bc7091552 0x10dc38f443d8112 0xe042768b4b087a) (w 0x7d44378aab07ae 0xc9417189d7149e 0xc9221bc19d049e 0x14dc30f411b8236)))) (q (q (q (w 0x10dc08d819302d2 0x12c14b82a70182 0x46e00e824b003a 0x20d435281b90ed1) (w 0x1a9221bc1f5060a 0xc940b4819314fe 0x14dc2ac83d7086e 0x1c24361876d0496)) (q (w 0x30408d85490e3e 0x740258297054e 0x160c1c7877e8237 0x14241e085af0702) (w 0x14dc2ac855707ae 0x1524044859d0496 0x1d8c38686c70f02 0x12c153811b0f06))) (q (q (w 0x7414b829f0182 0x1c042ce872a8237 0x67450842979242 0xbec0c98324854f) (w 0x9ac5ad8a80886f 0x10de21b82f903ce 0x142c186270815 0x105c1c5814d1022)) (q (w 0xf8c49c848709a6 0x1653f813907c2 0x74025824b086d 0x5b4354404b8236) (w 0xe2e2cd876a8237 0x7402582c100fd 0x1fe1f683948097 0x188a1cac837197d))))))))) (q (q (q (q (q (q (q (q (w 0x7419381690326 0x32fc1288c4e87c3 0xc1443683fd072a 0x2141f0829f0f86) (w 0x12c262830700fe 0x76c4c4407f803a 0x1fc3be87230d8e 0x1fe0fd80c105c6)) (q (w 0x14fc20c83e70ab1 0x23442e843958eb6 0x5a40c9839508ba 0x92c26287c3064a) (w 0x7403f80850182 0x1321f0c04b098a 0x6ec2ec80650712 0x87417581b504aa))) (q (q (w 0x1e6c16882330a22 0x674354866900f6 0x20fc0ed81410326 0x1df438687230d8e) (w 0x1dec36e874b10d6 0x13600e80c107c2 0x74a032c1931079 0x32f42698cbf08ba)) (q (w 0x1314042832502d2 0x19403dc86d0496 0x95c3fb878c8377 0x1e4435682ef1632) (w 0x151c36587110e4e 0xb420ddc0650376 0x194354823385de 0x1b1c3c181db0282)))) (q (q (q (w 0x1340dd877d0e46 0x1fc025801d0182 0x1fe12580ee809b 0x172c2e38431115a) (w 0x6ee20f8533060e 0x1341258537063d 0x7212ac04b003a 0xe8a032c25500ca)) (q (w 0x1a5436886cf05de 0x9a441b42eb8d76 0x15640b483c7071e 0xbac1258537064a) (w 0x131404280c100f6 0x12c00e804d0376 0x312a03dc06504aa 0x9a61908baf0a9e))) (q (q (w 0xbbc134829f1761 0x217435480f70b46 0x1c3439186c70f06 0x6ec12a806500f6) (w 0x1314042801d0182 0x2842026c04d0096 0x131458a40658326 0x5c4030407b8096)) (q (w 0x13143b986cb0d5a 0x151c02680650096 0x18600e80c100f6 0x6ee03282fd18cd) (w 0x151c0dd80610ef9 0x13400e80c100f6 0x1ec626801c80f7 0x1433341bb87fa))))) (q (q (q (q (w 0x1de43a387710eee 0xff40dd86a70d8a 0xeec153806510da 0x13400e804b098a) (w 0x16030850f00f6 0x2842030c2f912f1 0x143b7806580ee 0x12c262804d00f6)) (q (w 0xb045c24005803a 0x522026c005003a 0x323203bc2dd104a 0xff203dc3571732) (w 0x1b120a4c1691666 0x5240ddc4c5197e 0x14160804d0b4a 0xe420a4c04b003a))) (q (q (w 0x94444b42558582 0x1644134cb1905de 0x1ec35387790e42 0x1acc37f86b080f7) (w 0x1e5c134872a854f 0x134c202845d0f26 0x9a61538139090e 0x11a444b8b3b0299)) (q (w 0x254c53f825108ca 0x1c843bb8b1905de 0x1a9c3bc87470ee2 0xff403d854704d2) (w 0x82c17189e080f7 0x151c0a6420b84c2 0x105c1058b3b0b22 0x29fc1f1848709a6)))) (q (q (q (w 0x1d1c3bc86a70272 0x19433387770ee2 0x16941fe807b10c6 0x95443681490582) (w 0x13400e84c5000a 0x9444d7407b8096 0x526177896b13e6 0x1dbc0a480650e45)) (q (w 0x1aa442e886d098a 0x14363878304aa 0x12c02680c100f6 0x5dc3404005803a) (w 0x63433b401d82fa 0x166c39f404b82fa 0x236a032c5d1009b 0x1cec51088a907d2))) (q (q (w 0x1a7c2d485470be2 0x1cc400e845f129a 0x1435e86810e6a 0x1ee26284c90412) (w 0x31920a4c19712f1 0x82400288690612 0x194a105c4c50992 0xa0c0bd81770492)) (q (w 0xc241058169064a 0x13142648209000a 0x9564a686b08417 0x9542cd894d0d4d) (w 0x1324104800510d2 0x9a628487da84ab 0xc8419182490349 0x82c12a85d0854f)))))) (q (q (q (q (q (w 0x5c433a4255898a 0x60434a42eb82ee 0x9540c0c2eb0cee 0x132410480050416) (w 0x1ab42678b508417 0x14434894c84ab 0x95426284c90412 0x6041058547060e)) (q (w 0x9562648209000a 0xe52175c3091689 0xc24125853f11ca 0x1314264800510d2) (w 0x173c10482eb053e 0x20f2105c2550416 0x82c03d425582d2 0x1a14236876a80f7))) (q (q (w 0xbae63b8a5e8417 0x11b43468bbd0ca5 0x29fc1eb83df05d6 0x3194568820b195e) (w 0xc1c2648209000a 0x1b3c236894c85d7 0x1417586950cee 0x140c084c90412)) (q (w 0x22e2175c4c90412 0xf540a4853f0496 0x1caa18fc4c90612 0x11b43c7432388da) (w 0xc7c17543898d1a 0x19c4236865285d7 0x134c26a820b07be 0x2884099873a863f)))) (q (q (q (w 0x742b484d5091a 0x1ccc2648209000a 0xbac35e8aad109e 0x29fa1cac20900f6) (w 0x824002801d0ad2 0x1ccc1ca869f0992 0x1ee03d82eb0d7a 0x134c1ef8149193d)) (q (w 0x131438f42eb89ae 0x1db42628778872b 0xbae17584d30926 0x205a1cac3950e41) (w 0x10e42e7859b03a6 0xf5c15783e483a7 0x174426b84d30a8e 0x131c0dd81d3055f))) (q (q (w 0x6ee26482eb0872 0x74e349846d0f2d 0x74c2498149063d 0x140dd8869098a) (w 0x2b420ddc4c90412 0xc8c33f42eb9216 0x14ac1eb88668647 0x1314175831f09aa)) (q (w 0x824002832310d2 0x82400281d30992 0x21b426984c910da 0x6ee12a84c90376) (w 0x135c26984931641 0xc7c24981d285d7 0x2d0c65343a385d6 0x7e410286db085a))))) (q (q (q (q (w 0xf5c3148559184e 0x52456784d5049e 0x132410480050746 0x1fe415741bb8376) (w 0x131443484d30926 0x132410480050376 0x2b3c4d141bb84aa 0x6ec18281fb0406)) (q (w 0x954182818084ab 0x6ec2648209000a 0x5ec0c586768377 0x195c0bb86528317) (w 0xe2c3b0418b8316 0x1ac42cd86a684ab 0x744a98740855f 0x132410480050d7a))) (q (q (w 0xf7c52786608717 0x1ec426a873b07ae 0x131439981410926 0x1a041c5845f0e6a) (w 0x1af400e87410e32 0x6ec2648209000a 0x2c0439d438b80f6 0x1d021eac381070a)) (q (w 0x4d43d843e18926 0x293c613873b07c7 0xf5c1ef8661006a 0x1cd4262873309aa) (w 0x1af400e83e1121e 0x132410480050d02 0xd61c5807b0376 0x56c0b0843301bd)))) (q (q (q (w 0x6ee01488fe80f7 0x58a1c5c1971161 0xf86182832103fa 0x1cb21f3c30d0069) (w 0xecc25c440b8282 0xdc60cb83708833 0x107e081810509d5 0x1cac3cb8b190d61)) (q (w 0x1cb40ed8790886f 0xe661cc876a887b 0x1a9222fc59b0ee5 0x1caa232c6ad0a3a) (w 0xe9c1924469972e 0xde4023446f8496 0x20f21bcc0b1016e 0xa0447544a9860a))) (q (q (w 0xe2e1c58252899f 0x2e92067c0d1019d 0x166c43c451d8b46 0x27e18d809e8a9f) (w 0x1ba2109c24d0425 0x13d4297456984ca 0x16462a488f68a5f 0x8622d2c1790f39)) (q (w 0x143c15045a98a92 0x133627984cc8543 0x23e2109c2ff0425 0x168c1b145ad8b46) (w 0x17660b88a7e86c7 0x1e3a2f8c34515e1 0xbbc48e445f88be 0x182619a85788bef))))))) (q (q (q (q (q (q (w 0x1846362859f0d99 0x2c72268c4d10e41 0x3ac59b461f85de 0x1dbc36388690d12) (w 0x189e37a87468c47 0x18a63b984630d19 0x1eec315c1f30649 0x97c00a463785fa)) (q (w 0x1c8422e87228c73 0x192e21b86ce8c7b 0x19360e088511729 0x1b1a335caed0d95) (w 0x46e1fe86690236 0x1a5e3c1845d0ef1 0x1aa234cc3051005 0x2b4435446ab82d6))) (q (q (w 0x1b5618288328da7 0xc9a36bc057083d 0xc0de46dd8582 0x6bc2f587cb0bf2) (w 0x13c427a851a8007 0x87413881c90006 0x76c3e2851105a2 0x1caa001c1410a8e)) (q (w 0xa545c841bd8c7a 0xa138c1050206 0x97c5b942958112 0x1446295888489eb) (w 0x16ca28dc26316e5 0x12c35e45eb8b36 0x35c4da45f9803a 0x5142db40d7853a)))) (q (q (q (w 0x16de35e81710d3e 0xb722fac5f505c1 0x125c35e42dd8c72 0x18e6206857c892f) (w 0x56a372c1031465 0x5f434a46e98322 0x18720c3c497030e 0x5f4361449782fa)) (q (w 0x125c3f246f78e66 0xb7618182dc8dfb 0x1bfe39d89c90e65 0x61c2db8145092d) (w 0x16de10882d0892f 0x1b3a053c0a70629 0x6c42b7472182fa 0x254c39641b1835e))) (q (q (w 0x1cbe0698b288e4b 0x125a3a7c8c30e69 0x12e224bc187028e 0x614330477b921a) (w 0xb3a046c08d0d3e 0x27920c2c3150f5a 0x7144c3479f845e 0x1ed60df8be68f5b)) (q (w 0x8b23dcc1750d09 0x163c31c47bd83be 0x98c207857e8f8b 0x1f764e2871e8f8f) (w 0x1b0c3528b190e3d 0x133e26788828fc3 0x23ba3f5ca7d0631 0x200e19b83350026))))) (q (q (q (q (w 0x272403c0e10255 0x167438848218a66 0x159417785f29057 0x20de4528702905f) (w 0x20ee3c887b10ed9 0x1ab22d4c1db0b51 0x24ac34e483d8f62 0x1aec42cc71f0e4e)) (q (w 0x217e09d87b090bb 0x5bc32a48638d96 0x1f4339465582f2 0x21c62ce89ce90cf) (w 0x106243cc3ff12e9 0x17c425c44198be2 0x221e49086c69107 0xc7c44bc77d1712))) (q (q (w 0x1d9c3cd8664863f 0x2e7c363479b8d86 0x25220c5c18b0d12 0x32d244dc545070a) (w 0x1d8a44fc6bd05d2 0x5f439d46f78dee 0x5d434448a18efa 0x229e49086bc914b)) (q (w 0x1af2458c8a10d95 0x22ce34f868102d6 0x1e3a45ac1750ce9 0x1ec439d482b9056) (w 0x16440a086569173 0x229c0ed83850912 0x27f43364591870a 0x12e22c8c5910e76)))) (q (q (q (w 0x273a453c343068a 0x17cc4e748c1905a 0x199411a879a9187 0x164655285910e66) (w 0x1e6e39985450e75 0x20c2463cbed0ed5 0x227c33185d10bbe 0x2fc442a4663954a)) (q (w 0x30420c8aa50382 0x1646331848d0b22 0x1af4331cb8b0e75 0x1644469c73311a3) (w 0x177c3b14591891a 0x237e2ef877c91bb 0x18943cd88dd0a8a 0x1646260859111bb))) (q (q (w 0x12344e2822f13e9 0x1f6444f48e585d2 0x12e421384310afa 0x1f6617488e50766) (w 0x1b3c4e2823117d5 0x1b2435f86b50d86 0x237a44fc2e90d8e 0x227c61488c7052a)) (q (w 0x215244fc2e90abe 0x237e12388c78382 0xa04246889f0182 0x114c016801491cb) (w 0x704149822b00ae 0x98c0608247172a 0x109c218857d113e 0x123447283b30972)))))) (q (q (q (q (q (w 0x13043ec82810982 0x26f4365402d8b22 0x134c23e86f88fb3 0x123401688d288fb) (w 0xa7404787a6805b 0x70411580570f4f 0x227e1238a310202 0x161c30c8a970625)) (q (w 0x273c17285a70b0a 0x16f42df852d0d9e 0x1b2c2fc889f0182 0x1b1c36486bf0d6a) (w 0xb437b8591091a 0x2282172c2e90982 0x1bdc172848d1716 0x123446884c1005a))) (q (q (w 0x2374260802d0dee 0xed43bd402d8982 0x26fa172c9a909da 0xb94016452d8766) (w 0x65c441402d8982 0x704192852d10aa 0x91425e8585860a 0x2bfc40d83e70182)) (q (w 0x161e01684c10d8e 0x16463b187b10ef9 0x9142c245a78282 0x1c242c2c3e70182) (w 0x169c25e876b13be 0x52432e46b5891a 0xdc43384149860a 0x16742c281488d93)))) (q (q (q (w 0x1ad455f85d10d92 0x52625e848d0b4e 0x12f40a481690951 0x52601684c10b0e) (w 0x12e44fd83710be1 0xb425e824b0a5a 0xb120a4c4c10292 0xdc40c98419118e)) (q (w 0x30412284a90daa 0x52417284bd1766 0x20ea016c4c1005a 0x1b440a082e5091a) (w 0x16f2016c4c1005a 0x19b20a4c2cf12f6 0xf6c4714419957e 0x1a9220bc41707b2))) (q (q (w 0x22d22c2c2ef107a 0x17e4269458782de 0xe1424688868b4f 0x1ad63b185f18efa) (w 0x2192364c7fb0ba1 0x120400287990482 0xb421584d9114e 0x1b0c0bc8664805b)) (q (w 0x2e244d2477b8e66 0x1b1a3ccc77d0d52 0x61c39b86a902de 0x1f664ba87d8907b) (w 0x220e3b185450ef9 0x4ec244851705a1 0x221e352876705ce 0xa7c1558b950e21))))) (q (q (q (q (w 0x19b41738247062a 0x151455f86ad0f1e 0x2ecc0608883110e 0x221e24685d10f36) (w 0xb9c4e888d90d09 0x1ccc3b586a50ff6 0x1594657882a913f 0x89c60c87d4914f)) (q (w 0x140e0824710aa 0x19b417389d10d1a 0x2e2c26086ad0f1e 0x32bc34f47d5957e) (w 0x229c3ea88b58e76 0x221c44b889f10c6 0x4ec260802d091a 0x218e4ab89668fab))) (q (q (w 0xa34071887908a5 0x6dc36182ed0e12 0x1410584d2910f 0x2104443489f8ec6) (w 0x227c1aa850d0a0a 0x123439988a90982 0x3062443c7d5005a 0x19b4454889f848e)) (q (w 0x2ecc2a280c1157e 0x221c3ea802d0ba2 0x221e24684c1112e 0x82c002850d1081) (w 0x1fec454835509a6 0x229e260848d0ec6 0x210427388930181 0xe141aa850d133a)))) (q (q (q (w 0x173c365881b1152 0x12343d8882a9127 0xa541c448d18282 0x134c42080c1000a) (w 0x13042af83550a1a 0x123444988d10502 0x229c45484c10be2 0xe2601687d5110e)) (q (w 0x225c2fc889f0009 0x123445484c1154a 0x13041c4883d005a 0x17c629989988713) (w 0x13b41da858b0975 0x21e448d47d59352 0xb424689a90b82 0x21061c484c10d8e))) (q (q (w 0x1f5243cc34314a5 0xd22443c02d0992 0x221c25b84b50c2a 0xe2601683891082) (w 0x24c230ac08b0df9 0x25d4361484183b6 0x13fc4298556910f 0x99c068845309f2)) (q (w 0x14b425d890d0f8a 0x206a27cc4c1048a 0x20ac2b287fb195e 0x3045d985d11062) (w 0x13e616484c109f2 0x91408d8005063d 0x109c25d852d049e 0xb41c4848d09f2)))))))) (q (q (q (q (q (q (w 0x130401687d50982 0x65c0c9831e89f3 0x1234122832502d2 0xe2427c83090982) (w 0xbc0e3431f805a 0x14341aa84530a0a 0x1f6444347c59152 0x123418f87c507fe)) (q (w 0x62a18fc4f9005a 0x17c23e2c169176a 0xc7c443c8a90496 0xc7e1c4802d09f2) (w 0xc1c57a8ae910a9 0x130443c82450382 0x3041f3889689f3 0x1304016848d09f2))) (q (q (w 0x224e09d82ce89f3 0x130401687d509f1 0x229e1608b0a89f3 0xc7e18f84f90711) (w 0x225a27cc2450419 0x1304186848d006a 0xe2418f84f90182 0xe240168887005a)) (q (w 0x11d43f8431f863e 0x1e6441e84d28713 0xc7c1c48455091a 0xc7c1c487d5005a) (w 0x25bc3424475805a 0x287c44b44f98e66 0x136422a848d0b4e 0x11d425b84791152)))) (q (q (q (w 0x1e6223ac31f005a 0xb418f848d0712 0xe2425986b48713 0x12bc52c4389805a) (w 0x296425b87d48b4f 0xc7c1c485a70d6b 0x9144324389805a 0x21e42408475000a)) (q (w 0xc7c21584bb0766 0x62a215c3890992 0x134c0b485a792f2 0x13241848455091a) (w 0xb42158389063e 0xb425b847908ea 0x12e2016c31f0856 0xc7e19f83410982))) (q (q (w 0x170429187b10ea5 0x15e43608141063e 0xcdc19a83330e8a 0x1aea016c48d005a) (w 0x24ac35e43899256 0x10ae399873b0d3e 0x161c33b817f0d29 0x30e43b6417f9166)) (q (w 0x11e650586ba88eb 0x12e6359816f0e81 0x1c9c38f848d0711 0x1a721c4c02d0d3a) (w 0x1b0a23cc72d08f2 0x12f22c3c6a51416 0x19ec1a447998982 0x1c8a256c4ad0962))))) (q (q (q (q (w 0x12c638f865f157e 0x219639588710e01 0xb7a459c71f0e4e 0x54c0ac88d183be) (w 0x197c44d872291a7 0x234c38f87270d76 0x644469846891b3 0x12b40b4848d11b2)) (q (w 0x2376513896c91a7 0x234e3cc802d11a5 0x1e6425680050351 0x239611787ea91c7) (w 0x13e63b1820b09f1 0x13e449e84d51061 0x934613855907ae 0x12b40a98169091a))) (q (q (w 0x11a452381910182 0xb424688e30322 0x12b40a9815902d2 0x1e9a0acc8d30f32) (w 0x2e54115805704e2 0x197c43282470382 0x130439186bb1292 0x1c7c39383850a8a)) (q (w 0x20c44e74271805a 0x195a3d3c7630efa 0xe144154865957e 0x1972469c9490ba2) (w 0x234c336867110e2 0x234e3d386c910ca 0xd6c07f8a1708a5 0x4d40a3814510b6)))) (q (q (q (w 0xbfc46840ff891a 0x1e641d180ff11c7 0x10662a2841881ff 0x106407f845505d5) (w 0x9c424688d31106 0x40416340ff8982 0x9840e0829d08c2 0x1db4461879085d7)) (q (w 0x9c417580fe8833 0xbae0e1844081ff 0xbac65c82ff11b9 0x9c407f8441848e) (w 0x110455240ff8f32 0x1e64260827101fe 0x123425684b081ff 0x9841f185f484e3))) (q (q (w 0x1cdc33488d3046a 0x2a8c5d987630efa 0xf8c00283a287c7 0x123413884c10182) (w 0x9c607f8799005a 0x3fc246800508d1 0xf8e0168799095a 0x11060608bb30d91)) (q (w 0xdd4037800500f5 0x1ec409a847d05c6 0xdd624685d11056 0x12141e0841709a5) (w 0x1ec409e83750f12 0x2242e8882b070a 0x157c21c84411462 0x9c406087a71766)))))) (q (q (q (q (q (w 0x3fc1f184c102b2 0x3fc252848d0f32 0x41447f40ff8832 0x16c6554159838a) (w 0xbfc138c7bb148e 0x1e6407f837582b2 0x5f435d40ff87c6 0x1e9a1f1c7190e46)) (q (w 0x206c4e744178982 0x1cea20cc17d0d96 0x1bdc20b84191182 0xf8c1ba80ff0982) (w 0xb43cc84c101fe 0xdc446c869881ff 0x1c8a1bac02d0982 0xdd406084c107ce))) (q (q (w 0x105e016879901fe 0x29340a98a470589 0x1304002824b0952 0x3fc1ba841705f6) (w 0x51427540ff8f32 0x105e24b803c86eb 0x10661ad81c30a0d 0x11065138cab11b9)) (q (w 0x216a1bac14706e9 0xb920a3c147028a 0x2ac207fc0ff0982 0xb9618a822f05c6) (w 0x11a61da83ad1051 0x125e21384311775 0x3fa252c02d1165 0x12c626084ad8faa)))) (q (q (q (w 0x228c2f845f5894a 0x22a435d817d0f33 0x3fc38c82ab0bea 0x1c8c3958701094a) (w 0x2afa3d3c02d0982 0x221c2fa47d582f6 0x129625280ff0f4e 0x1ac43c7892b0d9d)) (q (w 0x1e9e495873a8beb 0xed44ee485b8d3e 0x7e455843b58766 0xc5411782e30b8e) (w 0xed425d84310632 0x1fec2e88bb30de2 0x3fc41e873305da 0xed2378c4c1094a))) (q (q (w 0xb8c52543b58556 0xed425d8431062a 0x10ac24685f50556 0x130407f883d091a) (w 0x32bc35c43b58de2 0x1c24388870d0d36 0x195a1dac4c1076a 0x17d632a86950306)) (q (w 0xed2172c2e50631 0x1c843c043b58962 0x1c340be86b88963 0x70c2868b688cab) (w 0xa82378c3030882 0x267462b882b070a 0x30400284f91766 0x12cc24683030de2))))) (q (q (w 0x3fc1da84a51152 0x12c45286c689f3 0x1c8629988288de3 0x1437888e50be1) (w 0x13e451783930e42 0xc0c45484b3096e 0x13e607f83b5094a 0x1cec1c282a11339)) (w 0x27c39983030f36 0x12941da88a909f2 0x9f81fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458333727990773306351630),(2,15033811097),(3,15089733908562725388294),(13,2231312660731958065068960574144546),(14,864774697848676383),(22,1094496219915993147),(25,119309226336310),(26,6510084143),(27,24179697096512638378147847),(30,8264983604474263158880),(37,83569393803297),(38,105561102934080),(40,66497229585940075653529739),(43,96768768655499),(48,106115422748817),(49,819740898450939932),(50,105560498954304),(59,846779546229506194),(60,117657408749584),(61,56825417187140972361957516),(63,139103993200833),(64,37782990583550374381355039),(66,117660227911766),(70,864776900026572833),(77,113261375783055),(78,1062978719843991756),(79,73450397970856484588224694),(81,1139544311153205436),(82,9335115465721481019579),(83,4612172442925298786336),(96,1425454),(99,65289816507427531120648328),(100,8117414157133615882380),(103,103366643605651),(107,8929174493463661822102),(115,1012654900665982928595003260938),(119,139103993200816),(121,6862891410292029530143),(127,9298253509369530007746),(139,644075223007969318),(141,123155772473377),(145,139103993028762),(153,495454788252196878),(157,10469466139),(161,139104530292942),(163,7600900817820719300686),(164,73450582032910574063935514),(166,2535588434585796994196948690468930),(172,1094492919501873287),(179,292187097941491954609080025119),(191,105563586494497),(192,85772108308513),(194,55313890563358362695893018),(195,105563586043937),(197,123155504037921),(216,64878904229923),(218,1819509228529057826),(220,4612203964823819771933),(221,8965959893569615552647),(222,1008923976758140986),(230,968374537145409671),(233,1134990677303369817),(234,123157517025376),(236,117660227321914),(238,1342130966965346314),(248,123159664509024),(261,927825092632322126),(262,139101241475229),(263,35667407108047743165521942),(264,1053944579064004651),(265,129205166907537),(266,1022417731935420554),(271,1058470171071824010),(281,562982391833141274),(297,117660630597718),(298,117661569572942),(300,11289668611578937106450),(301,36272091640008663909163026),(302,11289920815357093109778),(308,139103993200745),(309,1089974476467519658),(310,837770698042949747),(312,73449401725068868234485894),(315,1900739),(317,16242098295),(319,11677909071),(321,14362198046),(322,824242854582894622),(328,16980525249),(330,34458333818065515102724127),(331,6863008515979251105823),(338,963817603619627037),(339,8265010643116403949720),(343,117658214129692),(351,129206375022737),(358,106115422896282),(366,626456299680560257235109888134),(370,58639802121816479986286624),(373,96768768483463),(374,927841584031473721),(376,63229099958351),(377,129757607231655),(392,1135024766056366199),(397,12550643851),(399,138553297920195),(401,837753100084912186),(407,23757406307),(413,14794739153262386675778),(423,1468216364308684806),(424,1468220762355195910),(425,16309379102),(427,33249039122131600391012383),(430,963883583378350214),(431,8121073751),(433,517967839056322615),(437,103366643802259),(440,12953297041),(441,15168250022),(442,1022419930287661190),(443,16980254750),(444,53198639705774138227523718),(445,139102986404017),(449,8375353297447923703863),(452,73450877613228947408371868),(453,963872585375948886),(454,1067482319941173442),(455,133606502392010),(456,106115221397657),(457,113263389532298),(458,102260353384506),(460,133054732361806),(461,1090000315057922230),(464,932333094333194382),(465,9298086838245400518688),(466,15772434627),(467,15570804912),(468,2535600812171767983805587358212125),(471,129207784546474),(475,8154384215269987958920),(484,127557241987248),(487,12214788211),(490,1094480267869511744),(496,8117436688325892325524),(497,1008911882129981473),(498,1135035756072149085),(499,12952805423),(505,129758144512189),(507,1013426478418247825),(510,85771571437601),(513,16980345009),(517,1135009369000501275),(520,117661972979858),(521,133055269986450),(523,67706930290402990635401249),(524,124259243778183),(527,1022435325195247754),(528,9135411188751258165245873797788206449078548275226),(530,133605831155925),(532,133605831123122),(533,8634004073582894481472),(534,103366643761299),(535,33249039099598207279423517),(539,9297996768450265366559),(542,9298212957725321977899),(544,73449401725068867697614982),(556,122408203798455938494070850),(559,128657222721642),(560,1094477526137757862),(562,70729761208635094513082396),(564,1058467422225785007),(567,15570837664),(568,101709188038688),(570,9298086840439994327101),(571,1013429225385042039),(572,1135009371148402746),(574,309521583406471128460841713695),(575,96218408689806),(587,1094496219781619895),(592,123315045737123898500644930),(593,56826413369847950113816598),(594,73450397970856484588175542),(595,601709891823448838970495361158),(596,12953321629),(598,601709891749733931815842365596),(600,123153355907105),(604,9298023790048297885727),(606,138553499295900),(607,15167184935),(614,20605488398416545376658199142807961666),(615,963870386016411671),(616,963872585039945786),(628,23757471843),(629,124804368777350),(631,16242262243),(633,66528373153880),(634,968376736571383955),(641,127558516916398),(645,197919140020264),(648,1067421837338042397),(650,106114684526745),(653,1094492919300546707),(654,391843957598109727),(655,864776896872423488),(662,14832738480),(663,4021867631414115368994),(664,200119438647377),(669,139104462839995),(677,1751961285056643118),(679,544999332425170969),(680,8670911078028834889870),(682,63227824889878),(690,100066028085276),(692,134156727574675),(693,7896048723000072126550),(706,579418203821215273587717922842),(707,927827293534568526),(708,963875881494626368),(709,1139544311555875029),(710,13724936103172250435636),(712,8634085146068742012954),(714,134706416681148),(722,292764765259030545),(723,8265010643114793304097),(724,3947959048583220944910),(725,1704137),(726,522480784532529207),(731,70729023419943536560660506),(737,16443482301),(742,990879889489084564),(745,14351864145614343323654),(746,1058469071627485217),(747,282280554242613596177530372114),(748,53331682910237),(749,1747451634491129890),(750,1842027226665910306),(751,8965680623106939904031),(752,8966090515553142907027),(753,3350797),(756,3350805),(757,544992735422767160),(758,1787984031137464354),(759,1805998429646946338),(760,139103993143472),(761,138550679928951),(762,85771571175457),(763,562982391833157661),(764,105563317608481),(765,3186987),(766,3350827),(768,3350833),(769,3186995),(771,869291496851112078),(772,134156727894211),(773,7933050312382290796692),(774,3350845),(775,80273610948709),(776,133055269232670),(777,3187043),(778,475421870977296535680889659425),(779,3187015),(780,14942313105852063088706),(781,15052993570294320398402),(782,80273610948638),(783,563016481592795165),(784,139104597401788),(785,1089994269488513120),(786,133604488110110),(787,117655663566870),(788,8634040080387332194393),(789,106115489947808),(790,16242098286),(791,1089951383434608754),(792,80273610948728),(795,9335146982121907085472),(796,1099011914171326642),(798,8265105217604838694970),(800,1053922586415644778),(801,544971292731129894),(802,1090000867430719627),(804,563008781253206045),(805,1135009371148714034),(806,101167352119471),(807,4353823459647710224415),(808,1008923974476701785),(810,1008906376451637281),(812,33550089841283958229434394),(817,70729244411554711910965279),(821,1053942929326727198),(829,1843401),(833,684627416971264024),(843,9298167937122211668057),(844,106114617442461),(853,8264843959342521901081),(858,5132051339615622351191570533433538),(868,113261912375374),(873,1008892088639234076),(874,106115221545117),(875,68614473187337401349226647),(877,10470252679),(878,869295345208918169),(882,968376736504135827),(884,56825306493165181198278796),(887,1135040712532459730),(890,64877025058838),(891,1008919579114192929),(892,436884902009831455),(894,7084207325725359611937),(895,8634004073577928196122),(914,9297996736012524929056),(919,133605830647955),(935,963875879883816993),(957,927847086018904097),(972,9335110957714746310688),(973,1053955575388168256),(974,292764765259038737),(975,797172872132141073),(976,139103993200841),(977,133606435258566),(978,436897547735801887),(979,70729244411554711910735901),(980,954879132835405962),(981,15839617219),(982,124258706972807),(983,544999333566021687),(984,58830046748698),(985,1058448728514674830),(986,113811735830663),(987,114905475383328),(988,7600743148397011410975),(989,1094478076094898346),(990,102816082608270),(991,297140974715023048830643142690),(992,12214788183),(993,14362787959),(994,8265010643115799937057),(995,1094498968694874259),(996,8965991420966902775942),(997,34458075451054643992657938),(998,562985691509096496),(999,1049463521774264462),(1000,1062978716488294539),(1001,15772016779),(1002,436899746691670033),(1003,562985691509096480),(1004,1053892895843147835),(1005,139103993397456),(1006,62266542461941661187833888),(1007,963850593868234838),(1008,7600896313669322391602),(1009,1134987379708313724),(1010,864771402066083904),(1011,1008886590141939808),(1012,837749804301860922),(1013,819738699427610656),(1014,12953518240),(1015,247613398103517356856889901090),(1016,1139534415615557826),(1017,139102986444960),(1018,100617126535338),(1019,8965680623106604359711),(1020,138552827412599),(1021,113261912449102),(1022,963875885588340800),(1023,117659958960158),(1024,819735405792378934),(1025,133603750527158),(1026,963875885588070457),(1027,534854175943384603354314457224),(1028,100617260753046),(1029,1008923976489705526),(1030,1008911881861857337),(1031,123159664582752),(1032,14315123807345938333762),(1033,833234654902837280),(1034,102262568050746),(1035,117660227395642),(1036,14362271774),(1037,12214788126),(1038,62568368273160669619503134),(1039,846779546028261515),(1040,1139539913509290188),(1041,106115422945458),(1042,103366643826827),(1043,1058448728581857446),(1044,1062978718233223343),(1045,128655075237994),(1046,105565331054656),(1047,9297978754051688865851),(1048,123157517099104),(1049,106115490054319),(1050,133606502391978),(1051,864791194214334521),(1052,63228093325338),(1053,9298212968720438624282),(1054,123158188490785),(1055,16980123808),(1056,481939041500487727),(1057,100617059385486),(1058,128656685785118),(1059,1134992872366907451),(1060,8929061886975671803965),(1061,1089976668779077696),(1062,9298212941231439749181),(1063,927847088032440384),(1064,1597606),(1065,130303940485286),(1066,114361021882534),(1067,13960077478),(1068,70729761343769473827946527),(1069,70729244699792235894931487),(1070,8634004070284359598138),(1071,702620371916546107),(1072,1139523416203935892),(1073,6752296543380220379168),(1074,5313099192975042543646),(1075,9297807599670978142223),(1076,123159664853081),(1077,1053965469784858720),(1078,138553498763357),(1079,15772238013),(1080,66527634776119),(1081,562985691307573277),(1082,963856087936147489),(1083,8338820100567148716054),(1084,123160135016604),(1085,517946946456313882),(1086,563013731270271005),(1087,563013731605815325),(1088,544999333096251417),(1089,1053965471932342368),(1090,563009333223710749),(1092,12550815898),(1093,869298094390640792),(1094,517946946456313887),(1095,576944742922706036728861196374),(1096,138546317778974),(1097,85765933981746),(1098,103907808657439),(1099,8634085146068742012987),(1100,6494042121949904592922),(1101,481938491744444433),(1102,103908211359776),(1103,13490315409),(1104,8634085138372831223839),(1107,1139516820879171737),(1108,1139532215182966941),(1109,544999332425162777),(1110,116562259992770),(1111,517946396431958042),(1112,1053965470992777249),(1114,70729244699794984674000927),(1115,129207784136843),(1116,8633940968207362293786),(1117,544971292731113504),(1118,139103993348266),(1119,292766415130460189),(1122,139102985822269),(1123,114361491652783),(1124,864757652734271518),(1125,107215269077047),(1126,4353683833214512390169),(1127,4464643520833666670617),(1128,103366643802266),(1130,12685009038),(1131,66528171876431),(1133,15839396041),(1135,114361491644561),(1136,16980541660),(1137,102816082534554),(1139,9298086821201158496334),(1140,1049405241550372920),(1142,995414828352340162),(1143,8966135548799832473746),(1144,4612231018861204095058),(1145,130300517449820),(1146,8707727987383154073664),(1149,1139516821147566234),(1150,123709286916290),(1151,1094477526070509718),(1152,1094477526070542490),(1153,106115422830746),(1154,134698563764284),(1155,102816082436238),(1156,544971293066715168),(1158,133605831188693),(1161,1094498968359362743),(1162,562985691509047322),(1163,8121114734),(1164,10402545738),(1165,134156727967954),(1168,50582501416991),(1169,1013429226861772953),(1170,13959503921),(1171,8338892204898954633350),(1172,62868607263499693699891225),(1174,11745411214),(1175,1900752),(1176,58830449401898),(1177,1044954424790237360),(1178,1099011914909532372),(1179,4353868498392762802201),(1181,4464643543925894299718),(1182,7919493167),(1184,133604756594739),(1186,4353827965996116664345),(1187,4058720588815631785998),(1188,4058720588815631900689),(1189,396364600662482975),(1192,544988887400054809),(1193,68725987016736),(1194,292764215100571665),(1196,15839338695),(1197,1139516820946133145),(1198,8966176093292985958600),(1199,1139544312227045589),(1200,4612122903329330626585),(1201,114905475416096),(1202,8929066404873044705419),(1203,101167352111254),(1207,436899747295928345),(1208,495455339820105807),(1209,15570698411),(1210,50583038287903),(1212,106115489857681),(1214,2515308503280075497729613917339700),(1215,76171255850763993002688660),(1216,129207784259659),(1217,8560307181378587918530),(1220,32989308600351),(1222,68725986951200),(1225,1135040711928479954),(1227,436899747295649817),(1229,15839396011),(1230,15168364745),(1231,127557241856135),(1232,522480786143371314),(1233,1062946275592994848),(1234,50582501416989),(1235,73752592536779443454320793),(1236,8966180598542350532802),(1238,121502545084448),(1240,116562259886225),(1241,50583038058525),(1242,8929061901822569136274),(1243,101167352135815),(1244,116560246309013),(1245,7382687799),(1248,6936818042713121456274),(1253,481930245407465503),(1255,7919722575),(1256,544988885588344857),(1257,1017922379652120710),(1258,1135040710988939442),(1260,563008782595252253),(1262,1062963865631260704),(1263,8121073719),(1264,8965919329282165276698),(1265,1067477913639411786),(1266,292766414593564689),(1268,563013181178634269),(1269,15772483760),(1270,1022381994384711762),(1271,129758144315567),(1272,526984384495378458),(1273,68727194738717),(1275,53331817357341),(1276,15772434619),(1277,15772287152),(1280,544983389170819097),(1281,1089999766509469807),(1283,544998782669152281),(1285,68724979916829),(1286,7158129430352400441490),(1287,4612231017210057261081),(1288,12953542816),(1289,15772434634),(1292,64684615718809380858495008),(1293,53332220059677),(1294,16980246717),(1296,139103993299101),(1297,139103993299131),(1298,139104060407985),(1299,846779546028187787),(1304,12214714398),(1305,842273746773524627),(1306,9335151502765642449052),(1307,626468995172720292693543903314),(1308,9335110974767915237570),(1309,15839133777),(1312,102816082509966),(1313,15772238001),(1315,1094478076094898330),(1316,6493974576207536177288),(1317,16980541628),(1318,106115422945456),(1319,15772287121),(1320,4612231017210392879133),(1322,1139516821147631786),(1323,563003285641371677),(1325,12953542840),(1326,109962371137673),(1328,481918149437308975),(1329,13960224928),(1330,1094477525197996179),(1331,517962341497954329),(1332,16980345020),(1333,16980344989),(1334,16979828829),(1336,53331280240666),(1340,1053955574717079606),(1341,15167774855),(1342,100065759207481),(1343,53331682918429),(1344,133606435012778),(1345,436896997979717657),(1347,6457126115804684189728),(1348,563016478237302816),(1349,563000535318700064),(1353,1013431425616593053),(1354,292766414929133593),(1355,122105197422654854925770786),(1357,544971292261220377),(1359,11745443982),(1360,292766964282294289),(1361,113259361722383),(1362,123158188392481),(1365,15772434602),(1367,846779546095443998),(1368,7158183480145401471146),(1369,873801694353686703),(1370,531488535422361650),(1371,139104463184059),(1372,139104463192252),(1373,138554774405298),(1374,531488535422451799),(1375,436899746691678225),(1376,105565532872871),(1377,1049463519559671978),(1378,1017931177355690118),(1379,563008783803605018),(1380,133606434980006),(1382,1139543759182545066),(1383,138548934877277),(1385,1044958822836748464),(1386,1008908581582118970),(1387,73146875099735434166681735),(1389,9298248997517256466510),(1390,9298248963432396005392),(1391,846779544618786955),(1392,8670987641421523443850),(1393,123709286932626),(1394,124256626532487),(1395,96768768532615),(1396,9335115465721481019580),(1397,12282290222),(1399,15772434607),(1402,15906234534),(1403,16980246729),(1405,134704335896755),(1406,1053955570623471646),(1407,128656685842462),(1408,16309379274),(1409,702630265306365982),(1410,1135035757279961163),(1411,8929233021562488823895),(1413,139101174431919),(1414,103916131188911),(1416,53332219781149),(1417,129758144315435),(1418,14362787950),(1419,292766414727798813),(1420,562982392370028573),(1421,7919722543),(1423,869298094390771864),(1424,9298086833846011830353),(1426,114912791191690),(1427,101167351849095),(1429,7158129430351393734795),(1430,100617058852935),(1431,16241320023),(1432,63227757674522),(1434,8265105178570498179094),(1435,8929233055646141317142),(1436,9298122849998177460310),(1437,9298249001915302977622),(1438,85772310077578),(1439,129204428857510),(1440,106115422945455),(1441,128103306305670),(1444,968375087236792473),(1446,16980345019),(1447,1135040711928275127),(1448,16980525244),(1451,85770296557661),(1452,819723859510845494),(1453,914334090999971996),(1454,102815746990234),(1455,8670811983992216232071),(1456,869298093920854161),(1457,1094477526137757831),(1458,8265105198911530434592),(1459,544998782669103126),(1461,102816284008587),(1462,11745444006),(1463,103915594236043),(1466,101167352135855),(1467,15100133406),(1468,563013181514416158),(1469,1044931877083512864),(1470,544988887400505376),(1471,16308322334),(1472,7651278878),(1473,9335115460773275992240),(1474,16980123832),(1475,70727916101855220691492895),(1476,1008919573410086987),(1477,481935742965604383),(1478,1139544861982597307),(1479,96768767647783),(1481,963870386016215063),(1482,873799495061995695),(1485,963872585039691799),(1486,70729761325729785745686542),(1489,4058639521273291857951),(1491,139103993348283),(1493,292766964819157017),(1494,355810761995763743),(1497,128656685785135),(1498,869298093920878737),(1499,56826413437437686773571754),(1500,16913424579),(1501,1099011913835569335),(1503,26598987721399481596559367),(1504,15906300079),(1505,1067467471634702478),(1506,138546518958173),(1507,4464404830053214715921),(1509,623994927707669807594994319416),(1510,529881862608148295450599219232),(1511,124258706907271),(1512,123617277192009961460531234),(1514,8744630492082187133098),(1516,68010194893609404044935313),(1520,932341891634380939),(1521,1017931177355690127),(1522,9298023757610222092320),(1526,37783396511001936975593504),(1527,33550089841283958229434399),(1530,1094498968627724434),(1531,106114617417881),(1532,129757473013905),(1534,4612230989720387510304),(1536,1017927327051800742),(1537,1139540461117472944),(1538,124808529838247),(1539,1013430876397371481),(1541,1013430876934242449),(1546,562985691508981786),(1549,963883577874497583),(1551,1008923976020402319),(1555,15906332826),(1556,37783285587324971690229791),(1557,1000293334364213400924642885664),(1558,133603213631642),(1559,139103993200785),(1560,11677851755),(1562,68727262158908),(1565,391843957598208031),(1568,102816082436235),(1569,995398333932773533),(1571,932341341542989959),(1572,463042773885921388901270216726),(1579,128656685842479),(1581,1139531664621789362),(1584,517962341498150943),(1588,16980246704),(1590,139100771729547),(1591,9335007374382219100317),(1595,139104126697578),(1597,67707741924623682070036512),(1599,702614874022477854),(1603,16241246295),(1604,12214714455),(1607,1139544312159625399),(1615,1134986277444886544),(1616,62266763908438938018504736),(1617,138544975421470),(1618,85772310036623),(1623,481938491744444445),(1625,123616354697178088592392221),(1626,819690870336127006),(1628,873801142584434822),(1636,139103992782941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8617e89c114a9 0xa9a1dac40f0aea 0x27c26082fd058a 0x2aca153c0ff094a) (w 0xa9c00282fd048a 0x130407f84a5013e 0x15cc0fc8b8c854f 0x26740a98c4311f6)) (q (w 0xbf415388a91116 0x54e07f84a5013e 0x54c0c986990009 0x27e260809f054e) (w 0x15144ce89e311b5 0x1aec4a4865f07f2 0xe1439187270a8a 0xe2425988a90e4e))) (q (q (w 0x54e07f802d0e3e 0xa9e523805b0f75 0x31b4163851b0029 0x14b40ac8241000a) (w 0x130425d84c104c2 0x27c0a9849701fe 0xfe600282c68713 0xc0c13881cd16c6)) (q (w 0x54c13083890966 0x12b40a9c09f01fe 0x15dc22941cd8982 0xaec33f81011692) (w 0x1ad44ac809d053e 0x27c07f85330f32 0x1c8c35d817d0e56 0x12dc454802d0982)))) (q (q (q (w 0x3fc0168719039a 0x323c04f41cd82a6 0x54e0a981cd01fe 0x229c33f8323132d) (w 0x1aec18680350182 0x54c07f84c10e46 0x736246802d013e 0xb0427f848108a5)) (q (w 0x13d408187c71466 0x28d443c82a1076a 0xa8617e849704c2 0x13041508c430c6d) (w 0x73413080ff02a6 0x148c3a9409f813e 0x20042e0875b10e2 0x1c7418f89130af2))) (q (q (w 0x4400983330e8a 0x27c19b800d066a 0x2b6c3b5402d805a 0x16742d08792813f) (w 0x1c4c2cc871481ff 0x15143c7415381fe 0x15143c841cd8ed6 0xef426a42a18eda)) (q (w 0x2dbc40f431f8912 0xed651d85d88713 0x18221dec19b0951 0x133c35c4481866e) (w 0xbe413344a59726 0xcdc47e44a98642 0x12de24f89a4895b 0x122a267c5370139))))) (q (q (q (q (w 0x30ec36044f58282 0x1b2c42f86ba89f3 0x17dc38f451b8d86 0x15d63b686a50d86) (w 0xfbe1f7854d0139 0x1d843b684050b0d 0x7b45ad85288b0f 0x18260ef82068bef)) (q (w 0x18de233846b0c35 0x9ea35ac2b70bb9 0x7dc05a46f18982 0xf6424884d48e43) (w 0x1ca42498b8a8f33 0x78c0ef87950f1a 0x89c3b486cd0522 0x91413d81c1098a))) (q (q (w 0x3fc38983e70182 0x207e39e86f10efe 0x40e08281030c5d 0x1a3a082c0e5000d) (w 0x259c08085f91536 0x207c18686f10efe 0x89c117879304f6 0x18be07f87130382)) (q (w 0x8fc337818f0631 0x89c117862f053e 0x70440f86f10efe 0x1e520c7c0ff0e26) (w 0x34c1b981631152 0x212427787d70196 0x78c0fb8729136a 0x1d5c18a82e303be)))) (q (q (q (w 0xa7414f818f103e 0x3fc38981c10536 0x18be0be86cc831f 0x207c378877f031e) (w 0x17e41178a9a831f 0x40c08080570d1e 0x9ec3c981c1031e 0x1bc43bf80ff0e26)) (q (w 0x41a07fc81f061a 0x85a081c009001e 0xadc0da418f8396 0x135c3bf41b58566) (w 0x29a10bc6f10397 0x1e5425085dd17a2 0x1d543c3852b0a7e 0x207c378877f0dc2))) (q (q (w 0x3fc37d82310ab2 0x1bc43bf84d3103e 0x1da41ed83d7045e 0x29e378877f042e) (w 0x1dfc29f84930f29 0x1434742318de2 0x1e1c5e882b7061b 0xc5c07f86f10dc2)) (q (w 0x1e54250881f0632 0x1e1c18b82e30b96 0x207c378877f0eaa 0x1da41ed8231091a) (w 0x29c378877f042e 0x29e378877f09a6 0x29e05384c504f5 0xc3210bc4c50ee9)))))) (q (q (q (q (q (w 0x1bc43bf879308da 0x6a053c0a701fe 0x18bc053401b831e 0x29e378877f103e) (w 0x5dc36640ff8ba2 0x8c649e8768831f 0x2ea186c00f1655 0xf6e038815d023e)) (q (w 0x67e0cf892309c9 0x1dfa250c4631251 0x7245e8462f8986 0xe4a0e4c319062a) (w 0x48c41484690c8a 0x11a629c8a23174e 0x1ef2322c1bf0f65 0xffc5dd46e1812e))) (q (q (w 0x311c04a80148de3 0x207e20289188f67 0x24c2414c49f13c1 0x21c60eb885f89ce) (w 0x1cda378c5810de1 0x289c2fb4887806a 0x111a2fbc4c315c2 0x27da25fc28f097e)) (q (w 0x80405d48a3880a 0xe143c748a583f6 0x22ce1d68392914f 0x23061208973153d) (w 0xf0241bca7d106d 0x9dc4c148c380fa 0x1c345d5868891a7 0x1eac57448d98e6e)))) (q (q (q (w 0xeac04e47ab8a66 0x90455943ab8a46 0x23960f682e491bb 0xdbe4c1836f0a01) (w 0x10c0938a9309c9 0xc62093c06f0176 0x170449a48eb82de 0x130426189a90956)) (q (w 0x17445945c189da 0x23de5218a230246 0x235247cc2ed0e65 0x2a0410f85f700b2) (w 0x1660f684c309da 0x27822fbc23d0455 0x5043f082510596 0x1a9424f86c30e3e))) (q (q (w 0x1f860b786a48597 0x190247dcb670e55 0xfb42ac464185e2 0x91417c8ab09217) (w 0x24462a98ac2921f 0x90411384fb13d5 0xfc05c491983da 0x1d24559491d811e)) (q (w 0x91c2ac8203048e 0x94c36e8084923f 0x1dbc030874e8dbb 0x5a436e891f07f6) (w 0x5d436246dd848e 0x1d3c03087348e9f 0x1b7636e868702d2 0x94c0428b0d12f1))))) (q (q (q (q (w 0x1b760b482470dba 0xb04343816b0d89 0xe2c12786a7064e 0x93e0b48253010a) (w 0xe2e127816900c1 0x1d3e1c5874f0e69 0x1d2400283fb024d 0x1d3c34386dd02d2)) (q (w 0x49e1c5873510ea 0xa961c582a50e69 0xee40218a93033d 0x309a1c5c0b70172) (w 0xee449148758ad6 0xfc01480bb0262 0xfec2ac838b10ea 0x49c15286a7000a))) (q (q (w 0x5a43a4874f0d0e 0x49e126824f0dba 0x4c609580290165 0x5e439a824b0a29) (w 0x93e09386670d8a 0x93c353816d0d89 0x1b12127c1270cce 0x199c127868702e6)) (q (w 0x7cc16f4127824e 0xf5c12680ba849f 0x64417f8160854b 0x1d24491807109b2) (w 0x145650c87348717 0x48405d8391045e 0xbfc2b58165007e 0x137c49180710716)))) (q (q (q (w 0x2140c8812709b2 0x644605438b8e92 0x55426d81308723 0x15ac01f839102ae) (w 0x93c05d41318322 0x2a4c26d804300de 0x55617f87490322 0x57c27280dd07ed)) (q (w 0xe2c09882ff02aa 0x4c63a480850322 0x4c400289070109 0x644037815a82ab) (w 0x131a1c5c08505fe 0x214098856b0122 0xa9426a439182aa 0x1352152c127007e))) (q (q (w 0x2b7c3ef43f7824e 0x1bc0b0848d054a 0x5541c8838b01b6 0x644098876f05fe) (w 0x10cc0704131810a 0x77c48c852481c3 0x151406087730a6e 0x21620aac7610a92)) (q (w 0x77c48742a595aa 0xe460d080048717 0x311a219c12714fd 0x49c45d46dd8386) (w 0x1f7e0f688bc8e9f 0x1cd23a7c74f0e15 0xf223a7c74f0522 0x153405243c989fa))))))) (q (q (q (q (q (q (w 0x21d61128ab0814b 0x140428680a518d1 0x2143a48c010792 0x2b4a052c74f045e) (w 0x1d3e3f884ab0a1a 0x1f0c05289cf0ec1 0x1ddc04287df0ee6 0x1f7e5ea8556814b)) (q (w 0x8bc12288bb0e69 0x16ba45dc70b024e 0xbe4447490f900a 0x1d2445d8ab10fbe) (w 0x243a3efc0850f86 0x2014439488f8f86 0x1f7a45dc1270e6a 0x2143bb8b3b03be))) (q (q (w 0x246427740a5814a 0x212052c085014a 0x13bc04281e7159a 0x2141cd84ee8fbf) (w 0x2f321cdc08505f2 0x16c432881318262 0x29437987c3024e 0xe6c39a870b0556)) (q (w 0x194635387df1676 0x49c1fd879d0ccd 0x1dbc43f8650921f 0x1de405286f3121e) (w 0xe6c39a870b0556 0x2772328c7df1676 0x49c15586510a6e 0x1c2c1cd873509de)))) (q (q (q (w 0x1f0c60d439b8eee 0xfda328c0a50de6 0x19441f5876f07ae 0xf5c093898c87ef) (w 0x1eac3bc83eb0ede 0x151c3b9865107d2 0xfa605286f3162a 0xc0c3bc849307ed)) (q (w 0xf5c04284330d4e 0xfa432883eb0ede 0xfde59d888e87d3 0xe6e1cd80a50a05) (w 0x245a219c12713b9 0x1dd429987730a8e 0x10cc1fb87770de6 0xfa40528735100a))) (q (q (w 0x2961cd87770a12 0x1ddc28487c31795 0xe6c17c8321053e 0x92c042853b010a) (w 0xe4416240a5814a 0x1d2446e8a11170a 0x2f321cdc08505fa 0x49c3a489dd1362)) (q (w 0x163c3798777100a 0xc0429f8a4b11ba 0x214052870b0e92 0x1222052c39b0e6a) (w 0x1a9a1cdc5bf0a26 0x21417c82ff1176 0xe421f4c0a50ef2 0x2141f4874911ba))))) (q (q (q (q (w 0xfa41928321058a 0x29445d877887ef 0x29409886a6814b 0x29639a870b024e) (w 0x2e4c3f5820f0ba1 0x1cd43e1870b024e 0x27e2098c6c5100a 0x294098420f89da)) (q (w 0x237406040a58eee 0x2143a483f7014a 0x92c052408587d2 0x91428a40a5810a) (w 0x21411780a50182 0x212c37f4085824e 0xb442958b12814b 0x186a098c2ef110a))) (q (q (w 0xf021f4c45708b6 0x87a1fbc3850a8a 0xe14461443389da 0x14ee0b788be8a2b) (w 0x19463c8849f0d59 0x1bce39582ab0e31 0x1a7237fc1390d59 0x1ac2385c6951242)) (q (w 0xd7c3efc73f02de 0x7439b47eb824e 0x201661d86c6803b 0x8f40ef82f9176d) (w 0x118c4a2484b9682 0x2216155879290ff 0x3bc2f8c5f10f55 0x223e0698ca48f57)))) (q (q (q (w 0x4a4096837d11d9 0x4bc055812c8253 0xdf621a812a8157 0x8aa45dc4c30009) (w 0x5d400e48ed83e6 0x762fc86890d8e 0x141a487c9530ef1 0x1b1a228cac508a2)) (q (w 0x2c455249199946 0x1ac1bc40b182d2 0x1304443406b8012 0xf9c31143798e6a) (w 0x212c13080c1000a 0x1d8c2cc893c8c47 0x3041f387810efe 0x212c1308623098a))) (q (q (w 0x247e0f685248c47 0x45a411c6231045 0x11c47f83b7036e 0x12ec59e81a50db6) (w 0x172c2c78c4310f2 0x75c41285c71572 0x18ac16081f303f2 0xb6c0f3886b059a)) (q (w 0x208c311884b05f2 0x23fc20f81f0808f 0x16ba08bcabb09f6 0x45c3bf85830b32) (w 0x11c3c185570a12 0x209414f83e710d6 0xb6c0f381f303f2 0x208c311884b05f2)))))) (q (q (q (q (q (w 0x11c1f38780808f 0xb2023c84b0182 0x1f14269402d898a 0x2c2c160802d10d2) (w 0x171c2e5848d0b2a 0x2d9208bc53f060e 0x19c455f876b098a 0x1a640b481970326)) (q (w 0x65e08b87970926 0x30c20d856304b5 0xbbc24989f70b7a 0x65c35882810c96) (w 0x11c39581170f2e 0xc9c12183fc832f 0x1a640c081690582 0x17da0d2c0c102d2))) (q (q (w 0x70459f42438382 0x13541eb88c684b7 0x1fe447442cd847a 0xe8c1eb84c50ab6) (w 0x64c14f81d309ae 0x124c43686d506e2 0x8f40cb8117059a 0x1a6456782cc832f)) (q (w 0x30408b81a5032e 0x65e1e68558822f 0x65a08bc209022d 0x96c44141978406) (w 0x4ce099877c834b 0xf340f18763034a 0x7042ac822707ae 0x45c1218075047a)))) (q (q (q (w 0xe0425b41179782 0x299c3bf41a58a46 0x96e344876f0d8e 0x2cda166c3e70d8d) (w 0x1dbc1e380eb1602 0x14dc262855910d2 0x17442a4886b0ec6 0x1a2406082cd0496)) (q (w 0x15621dbc117000a 0x13b412585370756 0x1dfc3b182950efa 0xedc4078599098a) (w 0xb3414087230f02 0xf9c02381170182 0x1efa08bc1170182 0x53c43e8a8b0846))) (q (q (w 0x1b3c3c486e30272 0x73c24f859b0b3e 0x1cfc43982f5062e 0x10fc1e242cd8b36) (w 0x20245b58b3c876f 0xb1c07e88fe87cf 0xbfc1388b63038a 0xb342cd86b10eb6)) (q (w 0x241c32e43fd965e 0x1d4044807d0182 0x168c1fe87148837 0x24b21fec8150b36) (w 0x107e0e08ac514f6 0x1f2a25bc8350f1d 0x168c2cf859b0f12 0x17422b1c26f039e))))) (q (q (q (q (w 0x304302825917de 0x1c543c4864d0bde 0x73c14f81af045e 0xaa415d856304de) (w 0xed43524259861e 0x1da21dac20304df 0x1d842ba88390596 0x1b0c38f81410982)) (q (w 0x130c352876d093e 0xb2e08b83bd022e 0xc1c29f874f0b95 0x45c26187450596) (w 0x27a435242cb8496 0x1da42608761077a 0x130c148876d0d86 0x15622b1c2cb008e))) (q (q (w 0x13843dd857583f2 0x11c508824b05f2 0x6ea023c2cb0ac6 0x1ee436141bb8056) (w 0x13ac19a89128597 0x17be0678563802a 0xc5439f854f0d01 0x17be15385ee8c0b)) (q (w 0x1a7c35e816d0cc1 0x4418646238bea 0x192e2a48ba2861b 0xdba36dc5a30c9d) (w 0x6441ed436f84ee 0x6ae0d581c887b7 0x1a4a0e4c3eb07dd 0x20dc30243ef9402)))) (q (q (q (w 0x1d3e46486b88c0b 0x9fa3dcc3010b91 0x13844fd8047048a 0x1efe08b84c11032) (w 0x21143e2c4c10505 0x11c08b87bf0776 0x4c448988168f7f 0xe0422f827b09da)) (q (w 0x2764505848907fe 0x1fe4157849f0272 0x1efc0cd80470ba2 0x231a098c1170982) (w 0x4c42a480c1047a 0x4c608b804709c2 0x1e5c35889d90f1d 0x127424c861888bf))) (q (q (w 0x13a429885188933 0x230c1ee8498893b 0xf7609c83850f62 0x4c408b84e100fd) (w 0x153c14f8b8480ff 0x12644e7868c8933 0x172224cc59b008e 0x68424c8581060e)) (q (w 0x1fc098811709ba 0x18cc31f849c8933 0x15141c283dd1186 0x199c3b886a70ee6) (w 0x66c02384990e8e 0x4c42da87bf0346 0x157c03f81170982 0xf1421f848a87bb)))))))) (q (q (q (q (q (q (q (w 0x4e41c285d10933 0x1ac40e687770f1e 0x130403f83dd0776 0x11c08b819b0f7e) (w 0x196a03fc1310522 0x1d4044807d0486 0x11c0d187bf00fe 0x8f4303407f822e)) (q (w 0x68e03f80750263 0x22426088191279 0x45c02381a30182 0x92c58683248347) (w 0x18a42f5424380fe 0xe14437878f0ee6 0x11bc28483c10702 0x90c06084c10a92))) (q (q (w 0xa7c1608a6307ae 0x11c12587ed064a 0x11e03f81a3022e 0x260203fc7f90ba1) (w 0x219c368411783ae 0xeec5c488c28347 0x1ae02a806a8487 0x1d8c36382430cd1)) (q (w 0x26c404c42438efa 0x5241f2877c8583 0x504168843d03b6 0x195c11a85a88293) (w 0x52436586bd0d86 0x2fb410841499546 0x5042e882d11076 0x21b442e88470a36)))) (q (q (q (w 0x10e41bc84c1107a 0x131402380c11766 0x1e3c15d868c87bb 0xde4168831503b6) (w 0x119224ec0470872 0xb8c17385cb0a56 0x13141528141093a 0xde4260883d005a)) (q (w 0x29c21bcc0470872 0x1a5435d813b070a 0x119636186c70d96 0x304232837907b9) (w 0x1cca1bcc4c50982 0x1fda1eec737116a 0x21b444b883b0b0a 0x1aac34444658282))) (q (q (w 0x119442e449d8302 0x21b428d886d09d3 0x1b1c4a886ce8a33 0x6043638695092a) (w 0x146e33b84c10d8e 0x14c618f85450dfd 0x20d22c2c1c10a0d 0x1e8c00a81ef071a)) (q (w 0x103c226840d0832 0x7be240891b09da 0x149a240c4ed15dd 0x1f4c1208559164a) (w 0x13142d4c53703c6 0x1ab22f5c5490182 0x5a445081710d32 0x1c9c17f8ab28c0f))))) (q (q (q (q (w 0x1d4c18f85310282 0x152406082410a8a 0x125410686ac8a63 0x904303853107ca) (w 0x15143a985490182 0x13042f585319106 0x9ba2f5c4c50c4a 0x9043a2820d0a7e)) (q (w 0xb4c4a085b884df 0x24841ff85170a26 0x144e249814112ea 0x1d1455982ff0769) (w 0x144c38f43b58482 0x30413782a1076a 0x1d8c3128bb30ece 0x9be26084c50bd6))) (q (q (w 0x266a289c4c50b52 0xeae1d785350756 0x20843b6820b12a5 0x1a140bb84ed0756) (w 0x1d8c1378513000a 0x130426286250bd6 0xd1c26284ce84df 0x87c45b82de875f)) (q (w 0x541208056899f 0x10641a087c70382 0x2aa289c4c1000a 0x2ae49680990586) (w 0x24ba28bc5f30ba1 0x4bc0968045015e 0x114c05584fd1582 0x144c477800f01a2)))) (q (q (q (w 0xd1426280050832 0x10d42608429084a 0x17ca022c40d0af2 0x58a055c5d10926) (w 0xb8c2b280af80de 0x20b42f985bd10fa 0x1cbc1d180ab0ba2 0x9bc01684c511de)) (q (w 0x10342bc84350b02 0x4b602285f90b16 0x4be368840b1075 0x17e42c584c50745) (w 0xb1c4b343a3808a 0x10640e084510817 0x1cb2289c4c508a3 0x1db43688791052a))) (q (q (w 0x16f417180ae8a6b 0x19fc15d872a815f 0xc044876a8b73 0xba45f686cf0f1e) (w 0x1ec409a80ae8bd7 0xde42f5871f0e4e 0x14d42608887005a 0x13142fc82810182)) (q (w 0xe8c28985d10abe 0x15e421a858104de 0x1142c583af081a 0x124c29a40af825a) (w 0x114406043a38502 0x11409680af0746 0xebc2c584c50abe 0x1314274851a808b)))))) (q (q (q (q (q (w 0xf8428c40af8982 0x130401684c5058a 0x162c1d78579086a 0x11402388ef0e5e) (w 0x16f428b412d881a 0x11c0ce8bb505c6 0x8a427e897288a3 0x8f422880990bee)) (q (w 0x145fb886d000a 0x3c0688453025a 0x11402388ef0016 0x109413784c1098a) (w 0x15e42c084290b16 0x11c0ea4045881a 0x34448a873681a3 0x1b1c3c187230282))) (q (q (w 0x10a4128826f008a 0x752022c58b0982 0x984068c4c104de 0x20b2096c429008a) (w 0x110411e856505ea 0x17cc61a82e31562 0x7ac130826f0ba2 0x16041a084190f92)) (q (w 0x10a4022840d0af2 0x222a228c12d0b16 0x5a42fc818105f6 0x1a4423e868089d3) (w 0x20b42d844fd8d26 0x1e5a289c9d108da 0x20dc27e85130b7a 0xb5416b89030a27)))) (q (q (q (w 0x98427480ab05c6 0x141628a5a85af 0x4d43d8884c8a2f 0x79421582df08ea) (w 0xbc229442b8636 0x144a017c35b0a0e 0x13a405582d70856 0x1f2418d851b04c2)) (q (w 0x11440028517005e 0xebc0228261025a 0x162c21485790b02 0x13141a0840d084a) (w 0x216a017c26f0982 0xb8c22f84fd13a2 0x146c1c588dd076a 0x274c0f7831b10da))) (q (q (w 0x264c2cb87c9089a 0xbc26084c51772 0x2d32022c26109d2 0x2aca022c045005a) (w 0x264c18085cb03fe 0x26e40d38ac10c16 0xc6c1c48c410716 0x14017802d0022)) (q (w 0x2d345dc40ab8982 0x2ae01680ab0f92 0xaa41724045808a 0x4b63a6838b0e6e) (w 0xd245c484a70ef9 0x2241a58355078a 0x127409680c113a6 0xbc137831b03ca))))) (q (q (q (q (w 0x1f9c26287630e9a 0x1c34055868904ca 0x130402286c704c2 0x8bc5268736808b) (w 0xa1c10d829f0552 0x1c34344808901d2 0x8ea055c6c70ec6 0x17b41ea85ff128e)) (q (w 0xa8c15684a90e72 0x6b4143829f0552 0x2245d6821d045e 0xa3a096c0e904a2) (w 0x4b412884c50ff6 0x994130826f01d2 0x2d2096c507036e 0x197434d81a780de))) (q (q (w 0x1c441eb83df195e 0x8bc0eb8433173a 0x106c384821b043a 0x9bc262812d0e12) (w 0x4b628381b704c2 0x19d41eb81a70ca5 0xe1465783c1128e 0x8bc0eb84330d1a)) (q (w 0x1a14044821b043a 0x9453d8009025a 0xd6c28381b70156 0x11420c80050182) (w 0x1304137825104c2 0x9bc1308a31098a 0x1161808c5a804b 0xb4012857b0b2e)))) (q (q (q (w 0x2e242454025805e 0x20241fc82988157 0x504055412d808e 0x2ae36387230efa) (w 0x12540b889631439 0x29ac29f85650b96 0x131405585d11036 0x1304227812d07fe)) (q (w 0x14e41f985ca8157 0xb42bf8abb0156 0x11e2055c02504de 0x80c0b1886d1242) (w 0xe0402988350a72 0xd4c58088b703d2 0x15405a81a880a7 0x15341bc816302ca))) (q (q (w 0x1401681ff040a 0xde205ac0470982 0x81a0d3c4c1000a 0x59402d81a9049a) (w 0x1401680b502c6 0x69c03680470982 0x26c40a4865e80b7 0x1b618b82350ab2)) (q (w 0x5a40c5806b0b99 0xb8c0fd820300da 0x14c44381a700b6 0x5401780df1686) (w 0x140608335038a 0x99c02385070382 0xffc2268501081e 0x130401680250156))))))) (q (q (q (q (q (q (w 0xb457d88e1098a 0x69a029c0ab004a 0x7d40fd88350fea 0xb429f85cb0616) (w 0x15e4012802f0b2e 0x2e1c152405b80a6 0x7ec1bb82270182 0xeac50e82e303ea)) (q (w 0x94443085430b96 0x131440183730692 0x1cbc017802d0982 0x9402d88ef0196) (w 0x2352035c0530156 0x172c0e38a1d0582 0x1ac4ce83490a7a 0x200c017802d098a))) (q (q (w 0x16c477800f0016 0x14c4c9802500a6 0xec42914025805e 0x9942bf402f8772) (w 0x211c4c44053881e 0x1ae02a814a80b7 0x1b4439689cb0f21 0x177c39d406d8eda)) (q (w 0x1fa2055c6cb0e4e 0x1f8c30e87e50bbe 0x26205ac08b0fce 0x62a04cc00b001e) (w 0x58441e4149800a 0x12c439f41a782d2 0x71e3a786ce835b 0x1a020f4c6f30e01)))) (q (q (q (w 0x7be37c8703119a 0x20aa099c1330ec5 0x17442f987fb158e 0x4d413081d5046b) (w 0x130426284ed05be 0x942b987b904de 0x230c64f423b805a 0x9961c284d51232)) (q (w 0x1564293804f1649 0x24c4415404f840e 0x75c0f385d10ff6 0x139c13784c50476) (w 0x1592103c02504c2 0x20dc0f782350272 0x2444002851b11b2 0x9bc26285590aae))) (q (q (w 0xb54171826104a2 0x15cc3dc820303f6 0x81c17c82ff005a 0x9427684c1004a) (w 0x174592855883df 0xb6c0fd820310de 0x7bc44484c503ce 0x9bc262823480bb)) (q (w 0x7bc0228889026a 0x346068805d005a 0x117c36982f508f9 0x21b42c8883b09a6) (w 0x11d44e8876a840f 0x221c2c882070d0a 0xf9c00280c10a36 0x5641ba886d107a))))) (q (q (q (q (w 0x130426280d1008e 0x7bc0228889026a 0x116012805d005a 0x21b411e84fb16f5) (w 0x174202ec4c1004a 0x75c1528989105e 0x11cc4ea40d1844e 0x17406841ef8892)) (q (w 0x114023826f098a 0x9bc51884c1047a 0x2464432405d808e 0x2e2c32f40d18d86) (w 0x230a103c7d50cda 0x124c64f83851642 0xd4211ac20707ca 0x178c30b8067006e))) (q (q (w 0x2fdc16286d4806f 0x176023805d00cf 0x225a11dc04700cd 0x174391823b10da) (w 0x9426084c509da 0x21043be405d808a 0x1b2211dc7630e46 0xa1e0ed80471262)) (q (w 0x1c7c15283710469 0xdc423242a38d76 0x1b2c3b383e5040e 0x139c11d82a3050e) (w 0xa1e06084ed040f 0x9bc26084c500ba 0x52202ec045004a 0x5260b483710d32)))) (q (q (q (w 0x22c27f85e10029 0x7bc46a82270056 0xc940fa8337000a 0x13040a4811b0492) (w 0x7be012805d02d2 0x5240f7849d0a35 0x89a02ec4c100ba 0x22545da41ef85e6)) (q (w 0x26405782a5033a 0x2be260886d098a 0x2bc2fb84fb1181 0x99c012825109da) (w 0xa1c02e8047008a 0x9413784c1098a 0x2c0c35d40af808a 0x94402280af0da2))) (q (q (w 0x149c10340af80ba 0x1cc11483930182 0x26418e81f7040a 0xdc40af816307c2) (w 0x34c06580af060a 0x131402e8267001e 0x94137802d0982 0x114a02ec047008a)) (q (w 0xb1409283550232 0x15c42c783210692 0x172c2e4854303fe 0x11c02e83070fe6) (w 0x1760128337005a 0x1ce0fa820303dd 0x94260800514d2 0x2be0168403005a)))))) (q (q (q (q (q (w 0x32e3b687dd0e65 0x1b1a08cc2650f21 0x4643b640d181a2 0x90a08cca3b131a) (w 0x226208cc1191476 0x50451d813300ea 0x1e0c391873705d2 0x58418684ea824b)) (q (w 0x4ce0c8806f0192 0x21b412089a30249 0x1af417a8cb4824b 0x4cc09286950da2) (w 0x496120811905d6 0x2a9441e82eb0265 0x114c23989328267 0xcdc05a840f01f6))) (q (q (w 0x2bd40e184ff09f6 0x9bc1208133024a 0x130400284c5005a 0x211c2df812e8323) (w 0x4be43683dd054a 0x6763fd89711055 0x20ac44d85df0cbd 0x174441887fb105a)) (q (w 0x47422983ff00da 0x4bc0b18161022a 0x6440688099141a 0x81457a822909fe) (w 0x4cc092852b03f2 0x2bc1208337005a 0x94022805d000a 0x1cc26284c104de)))) (q (q (q (w 0x130400280250482 0x130426280050b52 0x4bc506807a80e7 0x7e410282290132) (w 0x464068852b0406 0x62c19b824109da 0x8d4068407b8352 0x13b40c584e70476)) (q (w 0x1314065807b0182 0x62c022802504de 0x1ee260805d00e6 0x37c21a82670c71) (w 0x80c10281650192 0x9bc01685190232 0x1cc0d4818b008a 0x1ec262822f0982))) (q (q (w 0x1ee01284ed00ba 0x4bc06480ad0ab5 0x814101852b005a 0x8a405a8af509f6) (w 0xbac022805d03f2 0x9411f84c509da 0x2582057c4c100f6 0x1aec35e86770552)) (q (w 0x2d636386b90da2 0x17402284c1015e 0x2b406440af80e6 0x1f3c02b81f5002a) (w 0x156403784fb1222 0xbac19b85190aae 0xb426080af047e 0x9403d84ed008a))))) (q (q (q (q (w 0xba45d5407b898a 0x1c7c3998685015b 0x24c43c840af8e12 0x13b411d40cb8eda) (w 0x10f406540df89ce 0x124c1c282968197 0x32c05780ab0ba2 0x2d406f84e709da)) (q (w 0x9bc262807b0182 0x1740398045004a 0x14ac0ce407b8982 0x1c545d582e30b96) (w 0x125453585648157 0x2ac2ce87011242 0x1744415882d070a 0x19f44ef86908157))) (q (q (w 0x1b2427384ed0156 0x1ec0128a31098a 0x9bc022805d00e6 0x9bc26081d5005a) (w 0x19345e08a2480e7 0x1ec535837880f7 0x1ee276802d058e 0x1b3a055c5a90181)) (q (w 0x1af433b82e913a2 0x2be36386d10d76 0x124c2ef86630e65 0x1e5c276872b098a) (w 0x32e120864c816b 0x221c17483a308f9 0x37e00e82810a6a 0x14d406f832312a5)))) (q (q (q (w 0x2d416380cb0182 0x13b400e82810abe 0x2be26284c1015e 0x218c0e082410dad) (w 0x1cdc11d82e90182 0x13b405787830e46 0x1304262801d00f6 0x16c152407b89ce)) (q (w 0x344090816307ba 0xd6c04781a708a6 0x540eb81f703ea 0x17141208057044e) (w 0x15cc2bb826300d6 0x7044048967125a 0xb426284ed1782 0x4042608005066e))) (q (q (w 0x1cc022805d00f6 0x124c3b64025804a 0x16e0568736808b 0x211c34e82f50e59) (w 0x1ae3d9822c80bb 0x272039c2231809 0x1ee2728523075a 0x2b612980470109)) (q (w 0x1aa439b81830cd1 0xaec367408d811a 0xa7c5a480af8cee 0x3461b28420816b) (w 0x2de2029c0531589 0x292206fc6cd091a 0x1af208ac08f007e 0x1b4434a804714a2))))))))) (q (q (q (q (q (q (q (q (w 0x2d420841198d9e 0x15a45dd849704c2 0x16f432485810d76 0xbd414f80cb0182) (w 0x2dfc36886950d7a 0x1fc454981190d9a 0x2d6023848d0d82 0x14ac1178bf90be9)) (q (w 0xbd42df8313062a 0x2a4c36886950d7a 0x11c24686c10fe2 0xb43ff40b5816a) (w 0xb42618afe805b 0x37c016c353016a 0x37e36087f10da2 0x30448b854916ed))) (q (q (w 0x4663678325048a 0x22ac08ec4c10109 0x1af408c81a10cee 0x224406f82e305ea) (w 0x1ae401686cd0d9e 0x1a543f886d1016a 0x21ea016c6c11526 0x1ec43b940b58276)) (q (w 0x4660d087f281bf 0x31a090c53f17f1 0x4be18c8125853e 0x2bfa099c5450d59) (w 0x64659781838f42 0x67606387bb0585 0x6a605d88a503ee 0x6760fd81f30339)))) (q (q (q (w 0x6a203bc0cf00ed 0x12cc2618191033a 0x136426e84db0956 0x33e01684c10d8a) (w 0xa7c189822f0241 0x33c35d82e7018e 0x12ac25986950d7a 0x1222067c4d909ba)) (q (w 0x2a4090419191ea 0x1a74180824e8153 0x48609a81390276 0x67616f888f05b5) (w 0x67452183810e15 0xb8c3d886ad03e6 0x1234352869f0626 0x6a6090822f053e))) (q (q (w 0x23ac39981ff0321 0x8bc09081a903e6 0x123426180a90176 0x33c26e84db0966) (w 0x7f405c40a9853e 0x137426d80a90166 0x137425584b3018e 0x20843a940a989b2)) (q (w 0xcdc3a280b38f62 0x1e8442d40b98272 0x136c24684c30e66 0x23aa067c7f10966) (w 0x130c05c80cf024a 0x137425784ab091a 0x48611784b309b2 0x12ac090812f0d3d))))) (q (q (q (q (w 0x12cc31184d909ba 0x1aea090c0a9045e 0x49635e869513ca 0xc0403b82930585) (w 0x201c0f9842c80ef 0x494063830100ee 0x12cc11781210cae 0x2a426c84dd0956)) (q (w 0x2a62ba822880ef 0x1dc063c4db18d1 0x48651c885880ef 0x49609c813b0d39) (w 0x4be25986a30fe1 0x4820c8c71d0fe1 0x1c7435d819106fe 0x12ac259848d0986))) (q (q (w 0x2794356412180ee 0x1ec42ad87db045e 0x10142e0866e8323 0x12343d884870cda) (w 0x12340c884b30276 0xcf4259813b09b6 0x64603b804306fe 0x1a94332879f0ab5)) (q (w 0x136c25984c30322 0x2b403b804306fe 0x1fc20c8c1210982 0x12bc24684c30172) (w 0x2ca05cc12f005a 0x1fc43a283370276 0x12cc257848d0986 0x1af2059c1210322)))) (q (q (q (w 0x2ce0598731019e 0xc0421681f3018d 0x2e419e8041002a 0x2d42063c0770166) (w 0x4a408480cf8f76 0x3c0f2830101c2 0x12bc26e833d0082 0x2cc05c84b30982)) (q (w 0xc04067404180ee 0x79402082c30166 0x137441f80b3018e 0x11c183888a8083) (w 0xc5a03bc04109ba 0x22fc424889304b2 0x1cf434786af0e52 0x4942438407080a))) (q (q (w 0x5fc24684c1015a 0x106259804100ee 0x3042e884691405 0x1ab203bc769127a) (w 0x4e435289cf0246 0x1dc2028487026a 0x5543164077965e 0x1304261804100ee)) (q (w 0x60a020c4b3091a 0x130c020802d0c22 0x13a016c4db0982 0x14e409181e711ee) (w 0x2c52020c3010986 0x1d143a989130a8a 0x2bda027c337066a 0x10402787f109b6)))))) (q (q (q (q (q (w 0x106260802d0986 0x2ecc10c835f0421 0x90412680c11546 0x130c29f8559045e) (w 0x10426080ad09b6 0x14e4276807a8083 0x137426d84c30082 0x1a92016c02d09b2)) (q (w 0x2f400a40418266 0x40c12887cb136e 0x1ac417381851126 0x20dc2dc87890eb6) (w 0xaa414f817f024a 0x130415d82b70566 0x1ac429d872a809f 0xb8c2e485810a9e))) (q (q (w 0x2b4016804f062a 0x1daa027c17f0982 0x2d9c2458447077e 0x17442cf84c3080a) (w 0x3ac02780778b3e 0x13e09284c1015a 0x130405680eb00ed 0x17440a1879a80ef)) (q (w 0x13c03b873d009a 0x49426080ad0986 0x15140a1868c809f 0x166c34840778d0a) (w 0x2b403b807b8ba2 0x3042d4868c80ef 0x2cbc2e885490a8a 0x130c027868500ee)))) (q (q (q (w 0x1cca027c4c1015a 0x29a203bc6a505ce 0x321c05640b3805a 0x193417640b98982) (w 0xa7c11786590182 0x1a940b7853b062e 0x2b1205ec1250986 0x1c440e0886301fa)) (q (w 0x280c356887b02de 0x30417185a909de 0x130c05e85490a8a 0xb8c02781250982) (w 0x1c9a027c0b90166 0x15242a280c10b52 0x2e402780bd8e3e 0x14cc51b404f8986))) (q (q (w 0x13c39e8405014a 0xb42618b2f0166 0x13e09284c1015a 0x168c001c0030f1d) (w 0x174405688170b36 0x1a8c0b78730814b 0x2e61fd819e8167 0x2bac5d98aa30149)) (q (w 0x12b40e488511006 0x15645fc855711fa 0x14fc2e5895f03f6 0x1304261804f0abe) (w 0x16a4422404f805a 0xa0a052c04f0986 0x1ada063c4c1009e 0x1b0c0638549014a))))) (q (q (q (q (w 0x2c7a027c4c3009e 0xc1c2e5811903fe 0x13e0278047005a 0x29612b8405097d) (w 0x31e43d88c50b59 0x29aa067c3bf088d 0x302027c04f005a 0x5e432e40e18902)) (q (w 0x15cc26741098e06 0x2d34027411985b6 0x118c33b402d805a 0x185c2f2404f8d9e) (w 0x9cc01d80d9069e 0x30c0888113083a 0x23345df84631402 0xac423185a301d2))) (q (q (w 0x30e16587328077 0x48610081f70f75 0x155c2ac89110a49 0xcdc19985288247) (w 0xa32097c8e503da 0x16ec3cb41338356 0x12da09dc52b18ee 0x15ec2c0813b03ae)) (q (w 0x76c108825109da 0x9ec09b82d1059e 0x28a09dc8170182 0x201438640a3896a) (w 0x42608486b88287 0x60e2c182571341 0x221a0c8c1bf08fd 0x1f920cfc0470986)))) (q (q (q (w 0x3020d4c0470f6a 0x19120cfc1a9033e 0x6fc37041a9812e 0x6fe0f987208357) (w 0x13c43c38abd0ee1 0x11c55241d589ee 0x13bc1638b6283b7 0x130c00280470f5a)) (q (w 0x79c0d5c1ab03cb 0xf1c2a6852683df 0x1e4c250868e83ef 0x2adc13d890f0aaa) (w 0xa6a0fec00510d2 0x7f20ffc047058e 0x7fc07181ef03ee 0x2c0cf886904b6))) (q (q (w 0x6a400281db0012 0xd64564899f0986 0xfb40cfc1ab038a 0x1a4453386ce8353) (w 0x1b3a0d5c7770f26 0x7920edc69102ea 0x6440cf81a9149e 0x2b5a048c19f0122)) (q (w 0x35461641918016 0x67e130891317ea 0x11c0d4c4c11079 0x64607e819083cb) (w 0x29a0f7c49b0c35 0x168c04285a1004a 0x23ec33f41f78502 0xb140c9819c83fb))))))) (q (q (q (q (q (q (w 0x28445a082f9153e 0x1ac20c9c04703be 0x25431841b98372 0x81658382168403) (w 0x81e0538b1b0f19 0x17442a484c30ed1 0x1e3210cc6fb014e 0x135c2a383d7149e)) (q (w 0x1dd40c78b070ba2 0x29c00284c50d1e 0x1da410c877f0df6 0x2c4401d8792831f) (w 0x1a3c3ba8b07126e 0x11c3898005098a 0x63c337817b0ed2 0x29c36682190efe))) (q (q (w 0xee05386fb127a 0x63e01d896f0e79 0x63c2498c2f0f29 0x8141f686fb040e) (w 0x3fa0c7c68f0992 0x1bec0c787690a92 0x1cf415d8792831f 0x1a3c0c6879d0076)) (q (w 0x63c337803b0e7a 0x29c118862f0df6 0x864002403b8df6 0x305439e403b8076) (w 0x11c033803a831f 0x19c11986ae80cf 0x117410b4067831e 0xfac3bf84d70f26)))) (q (q (q (w 0x31a41eb85f11406 0x90401d418f85c6 0x1e54168818f040b 0x2dd4389406780ce) (w 0x63e14f803b110a 0x1aba033c06701fd 0x5c4347873d17ee 0x5f601d817702fa)) (q (w 0x1ca2103c1410e51 0x4e40a086af05fe 0x7ec16f8206842f 0x48a103c13503e6) (w 0xec50181e30a6e 0x85c55987288247 0xec3ab82070282 0x8a41e88528840f))) (q (q (w 0x7b40338728842f 0x5f4103803b03ae 0x1ca033c4c30efe 0x8a41138217079a) (w 0x1332033c03b00ce 0x254c247849106c2 0x11745be844509ae 0x1d542ad87930a12)) (q (w 0x1aba039c17d014e 0x2c1c39e879512b6 0x72c0c78493092a 0x94403983d709aa) (w 0x3dc146829f051e 0x30040db81c10e26 0x1dd40be806709de 0x29c26184c50efe))))) (q (q (q (q (w 0x81407f81230076 0x41431b403b8d9a 0x1ce0e18b5e80cf 0xb6a053c1c116d9) (w 0x3fe0e0822703f6 0x1bac0e08241167d 0xf2c2ac4105808e 0x28ec1e141238b0a)) (q (w 0xd2c091879b0e66 0x41427780750b0a 0x88442980470dd6 0x24b402386eb0382) (w 0x48e02386eb0382 0x11c00a80f9058d 0x1bac09180a682fb 0x2cb42224123808e))) (q (q (w 0x1cfc2cd84630b66 0x38c07c829f0d02 0x944048b750e6a 0x25c04a87e504c6) (w 0x63e09180470dd6 0x4143cd80250b11 0x11c39f8123031e 0x48e4768842820b)) (q (w 0x11c37581c1020a 0x63e48b803a820b 0x11c12283a7163d 0x72e564803a8387) (w 0x81624784911021 0xea025c04b0d11 0xbf455942078fee 0xb6c12884f8842f)))) (q (q (q (w 0x11c383829f03be 0x11c0428321042e 0xb4002824505fa 0x85c1628b84842f) (w 0xb43864217808e 0x8c655d803a8433 0x2ae2119c57f0075 0x12344ba42358abe)) (q (w 0xea063c405018e 0x12942aa423b804a 0x5c426187808487 0x73c3f742498d62) (w 0xc5c18a839d04f2 0x1cfc0a8814f0912 0x2c4422d84570326 0x4d437187890eb2))) (q (q (w 0x13143bb86cf0492 0x1e0424a842d05c6 0x53e0a286b10986 0xbe439f82e3150d) (w 0xc5c1178c4882a3 0x25404b8631029e 0x1cfc171871502a2 0x8bc3fa415185f2)) (q (w 0xbe439f8151062e 0x97c16c415185c6 0x25404b8631029e 0xb7a127c1511086) (w 0x544251425382a2 0x5460db824f0e2a 0x54462382010459 0x1dda0a8c253029e)))))) (q (q (q (q (q (w 0x546262815101ee 0x1c5417f86cf0492 0x53c21682e104be 0x2f8404b80148403) (w 0x1d6c16f81fb11aa 0x210c38a422d8402 0x1cfc338817902a2 0x1ac111838b047e)) (q (w 0x1d6c100822d141a 0x13143e1406b8d9e 0x1ac0a8c0951086 0x1b7453286308403) (w 0x88e100806b02a6 0x25c0e086e50c61 0x88c480884304f6 0x18c204bc06b0402))) (q (q (w 0x25c0a786dd02a2 0x943e1406b80d6 0x174404bc0a702a6 0x2c9427d855c814f) (w 0x73443787d1123e 0x7ec1018227014e 0x16a2053c06b05be 0x29a0a7c1ed00d6)) (q (w 0x22c31840a783da 0x8845724151811e 0x1d6c04b81eb002a 0x52100c14f09de) (w 0x25c3e081eb0376 0x217c20c42218eb6 0x7ac00a82210eee 0x1d6c04b820103ae)))) (q (q (q (w 0x2643b5814f0f1e 0x53c0e685d10142 0x9ec372815283d7 0x54c42f805282a7) (w 0x23c04b81d7044a 0x5440a7878f0ed6 0x7342e881eb0ce2 0x77c0354053829e)) (q (w 0x1f7a029c053012f 0x794056814f8b36 0x1ff20a8c6bd0592 0x54641e81510982) (w 0xafc1c6890d0171 0x227c12388d30ab2 0x130c3cd884f09da 0x188c0d485d107f6))) (q (q (w 0x54e398883d02fe 0xb43a089f30075 0x54a0d4c69f107a 0x49a0a8c1a902a2) (w 0x20f42608819029e 0x54e3f08732829f 0x130c312814f0ba1 0x13b41d541a9907a)) (q (w 0x6a426087ea83cb 0x24341a441eb907a 0x227c27681e50172 0x15242a280c10d5a) (w 0x5bc261815303d6 0x5fc41e81a90166 0x16442740b38c46 0x174402cc4c30f36))))) (q (q (q (q (w 0x53c05981510e32 0x144404e40b3907a 0x174402c84ed0e32 0xb43a0849f0986) (w 0x4e424f82cd1172 0x130c01687330e82 0x53e01287350d7a 0x1ff40a8c8870209)) (q (w 0x2c4422e873e82ff 0x1cdc39a869f0d7a 0x1a7c0a781a9804a 0xe340d2414f8166) (w 0x16438c84ed12ba 0x130c39880250ba2 0x1343d3802d0e82 0xb43998741093e))) (q (q (w 0xd0c1a381a90986 0x1af434f8735029e 0x73c297404d804a 0x2a2c2df8873062e) (w 0x1b7c356884d0ca2 0x4e41cd414f8a8a 0x11d43528767093e 0xce41d441a58542)) (q (w 0x1e1436f87510d5a 0x7340d28545029e 0x13426185d10542 0x1d820a7c02d0166) (w 0x6963b686a5059a 0x4e4166849f01bd 0x3040e0812281bf 0x1264091c0750112)))) (q (q (q (w 0x37c1888b050ef2 0x173c01680250272 0x130c016814f034a 0x13d206fc0b3004a) (w 0xe1434d8123076e 0x1acc35685a307fa 0x173c0d280df0d4e 0x130c01280b3029e)) (q (w 0xb342e840df805a 0x1a5436286250da2 0x9405980df0247 0x48a06fc02d0986) (w 0xb426180250166 0x193409d82ae8247 0xc5c18a822f053e 0x17405680b30b36))) (q (q (w 0x13b40cf802d009a 0x176091802501be 0x24f43b68c290e3d 0x4ec20f80c08277) (w 0x94059819f00ba 0x48c261802d009a 0x38202ec0df09da 0x27e4261802d0276)) (q (w 0xb3434d40e189da 0x21407085a30622 0xb406f812300ba 0x9602680250166) (w 0x121c1ff89051235 0x12c340405d8272 0x13240a4818081c3 0x52660f80048247)))))))) (q (q (q (q (q (q (w 0x53e261877b1941 0x4c1998a130c81 0x69619b800d0022 0x6a617f82f90049) (w 0x46626181e70232 0xb42cb84ad1269 0x5d432941cf8982 0x5e433b41e58cae)) (q (w 0x9da0c4c1e50312 0x1d1417887530392 0x23f426080ad0986 0x73e0e7803b095a) (w 0x7962a480ab1089 0x79e26186c30f8a 0x1e6c38882e910f5 0x151426186d50b52))) (q (q (w 0x7ae01d85490182 0x5040f583bd0585 0x33c59841eb83ce 0x173c30f869b01ee) (w 0x1c52067c4050282 0xec0f580cf0372 0x33e0f384c1015a 0x264488826717e9)) (q (w 0xc9446a846f03ea 0x13842608025048a 0x5e45fe40998986 0x1e6c0e687110cda) (w 0x151426183bd0b52 0x30404c85490182 0x33e0f380cf0a92 0x6e627681c912b9)))) (q (q (q (w 0x1dec47c87d70e65 0xbbc02e8bb28393 0x26435280c1093e 0x79c06781c9077a) (w 0x27c2d6405d8986 0x33c384805d0076 0x130c26080ad005a 0x2662a480aa80bb)) (q (w 0xd8c055c4e7097d 0x3dc01d840504ae 0x17438b82a10372 0xd1426080ad005a) (w 0x173c0f384c3039e 0x2f626180bc80bb 0x304067c4c30b51 0x5e440941c98a92))) (q (q (w 0x11c336879b0196 0x79c26185a90a8a 0x152406080bd00ba 0x784573817c83d7) (w 0x90432687f510c6 0x1ccc61482e90182 0x73c1a081eb0ef6 0x11c2e781e70986)) (q (w 0xa8202ec0bd00ba 0x17405ec76d0132 0x2dd202ec4c3005a 0x94406087d7053e) (w 0x50417489151542 0x73e02380ad00ca 0x2b40e7817900c9 0x297414e41cf808e))))) (q (q (q (q (w 0x73c03c412b8256 0xb40f3805d00fe 0x17426081d90982 0x176260805d162a) (w 0x19b20e7c4c11629 0x15242a280c10b52 0x7662618665039e 0xd34242813303dd)) (q (w 0x5e415586db077e 0x284407b84150e76 0x1e143a8875311fa 0x138406782a10e22) (w 0x7643e1808500ba 0x3042a284c10986 0x175a099c02d0a92 0xc6461d82371512))) (q (q (w 0x284439d81790556 0xa8438886df0f0a 0x130c04282c9005a 0x101420380cf0982) (w 0x21402e84e10266 0x3042a284c103b2 0x16a43c741338a92 0x15242a280c10266)) (q (w 0x13043e185d10986 0x78631285d08267 0x1f0c0f5c1c90ba1 0x130c0998aff0982) (w 0x23e2099c4c10f86 0x1384261829f0fda 0x1a141be857c83df 0x9c018846307fe)))) (q (q (q (w 0xd2c1ae894b088e 0x147412881b70a0a 0x138426f84c11876 0x1d1447e83f50ed6) (w 0x21426186c301ee 0x130c38484c10f86 0x9e09981ef09de 0xc602e81df044d)) (q (w 0xc40608a11029d 0x7bc013855309f6 0x9e099805d09c2 0x23e439985a50181) (w 0x13840d48a111566 0xc626186c30e8a 0x1c243b588f90f5d 0x27c50884c3029f))) (q (q (w 0xdbc28485530062 0x174270802d004e 0x130c09981d90982 0x23e41728732804f) (w 0x7b4508877b0063 0x4cc3a2805d09c2 0x1cca0d4c0270986 0xec5e38587077a)) (q (w 0xfd43b581d90372 0x9c26184c10e12 0x4cc01681a90182 0x9c508877a804f) (w 0x17427084c30266 0x2804378854e804f 0xaec5b381338076 0x27a401d41a981d6)))))) (q (q (q (q (w 0x1db436180250d4a 0x130c2608761005a 0x484209897e8373 0xbfc0af8165028a) (w 0x6a434281b901ba 0x1d843b5873311fa 0xb426187450d86 0x138426f84db0982)) (q (w 0x486013804700ba 0x269c0af80d50825 0x136c17f88fd01ba 0x130402e84e109be) (w 0x27e20afc02d0b26 0x59650586ad13da 0x6e63588b571365 0x6940af81650b06))) (q (q (w 0x1014260827b00ba 0x57e090803b05e2 0x484260827b03d5 0x57c3cb88d70f22) (w 0x57e090802d0076 0x13ac1ba80511201 0x37409580fd01f2 0x137c26d83f511fa)) (q (w 0x940168bb909c2 0x1740cf8261008e 0x57c028c0270982 0x245c0e481208257) (w 0x4ac3bb88d70ee6 0x1304028803b0242 0x166c49e81048257 0x57e02387350e7e)))) (w 0x4ac4e780cf0d19 0x1658242 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,579392210366269798401792270350),(2,15033811097),(3,15089733908562725388294),(13,2231312661638726234771175894237218),(14,123158188458017),(18,133605763842204),(19,123709085368464),(22,2072801),(23,129207784546445),(24,4178656757122826078416913241325600),(25,119309226336310),(26,6510084143),(27,37363973216282748095184817526441980697895193657354),(29,1982578),(30,8264983604474263158880),(32,1053955572972249116),(34,1135020362305347662),(35,1581239),(37,1008889883777048600),(38,133603548954688),(39,83568857112606),(40,1094498418536161424),(41,102816082419832),(43,96768768655499),(44,8966131035304666980416),(45,554655170651310261786093281305),(46,123709085401232),(48,106115422748817),(49,819740898450939932),(50,105560498954304),(51,136129065463146919049809389030130734678022),(53,932347938948333688),(54,9298212968724599636050),(57,1058448728514502791),(59,7600923335263932358715),(60,117657408749584),(61,83570266398744),(63,138552827412590),(64,37782990583550374381355039),(66,14362787926),(70,1008911880117420065),(72,963884132261617799),(75,113812004266104),(76,129206441599055),(77,113261375783055),(78,1062978719843991756),(79,1135040160829710414),(81,1139544310683238557),(82,68308662757789733688369174),(83,1058448728514576504),(84,114361021882510),(85,35666964525816406394421270),(86,14362820694),(87,83567246254110),(88,67706930240855147390500897),(89,133603548954657),(90,702624767815409719),(92,8302025737250526142609),(94,138552290541679),(96,1425454),(97,927847086555775009),(99,76468801233607855362531354),(100,8117414157133615882380),(101,12349530287),(103,15772426415),(104,1115162498626862554142646482961081441754259482),(107,8929174493463661822102),(111,1094503367412547740),(112,1008911879848075288),(115,1012654900665982928595003260938),(119,139103993200816),(121,6862891410292029530143),(127,842273747579035818),(129,117657945956491),(130,12281446446),(132,864791193677381665),(138,53199193144131744341041287),(139,129207783481387),(140,1103515515140972731),(141,123155772473377),(142,15100985430),(144,123709085057102),(145,106113073422369),(146,102265050619931),(147,14362001441),(148,547231159739103878495264227476),(149,1013424825392300063),(150,123157584691350),(151,8670811983985437507616),(152,106114617442446),(153,463044887513605116124761153561),(157,623984046342262067864921178143),(161,8264961052936457617458),(163,7600900817820719300686),(164,1008923974544007311),(166,2535588434585796994196948690468930),(167,7600923349560134008910),(168,123158188712000),(169,7600923335263932129311),(170,963883582505214038),(172,1094492919501873287),(175,117660025741376),(178,68009788880554809215934488),(179,292187097941491954609080025119),(190,7158169967145818079366),(191,1008923977161039936),(192,85772108308513),(193,37783396492997985302962231),(194,55313890563358362695893018),(195,105563586043937),(196,83572547919905),(197,123155504037921),(199,16241336430),(200,8929061901823173140615),(201,12953542831),(203,113812138492047),(206,846779545692635279),(207,1094498968627798199),(209,1134986279256711183),(211,67707963330606158870315041),(212,56524034120298279643373593),(213,1089988767769362520),(214,123158188195873),(216,64878904229923),(218,14905419607258008141849),(220,702630269400268831),(221,1094477526070321287),(222,1008923976758140986),(223,936842740469186696),(225,127556302266520),(227,105565330546718),(228,129207716667471),(229,129205905178738),(230,128656685858927),(231,15100985454),(233,1134990677303369817),(234,133055269224549),(237,83570937307169),(238,1342130966965346314),(240,133604488167454),(242,113257147392030),(243,1843230),(244,864793395250806841),(248,123159664509024),(251,974903),(254,6862873405791071059990),(255,100616455258262),(258,14315123814493904764994),(259,4612199482115249102879),(261,927825092632322126),(262,139101241475229),(263,16309379259),(264,1053944579064004651),(265,129205166907537),(266,1022417731935420554),(267,139102583791803),(268,139100435513398),(271,1058470171071824010),(280,138553633161330),(281,124258908258418),(282,139104060145779),(285,1761394),(289,7896026202250471473239),(298,117661569572942),(302,11289920815357093109778),(308,139103993200745),(309,1089974476467519658),(310,837770698042949747),(312,73449401725068868234485894),(317,16242098295),(319,11677909071),(321,14362198046),(322,824242854582894622),(328,16980525249),(330,34458333818065515102724127),(336,1135035762783256687),(339,1094478076094898315),(351,129206375022737),(366,626456299680560257235109888134),(370,58639802121816479986286624),(376,63229099958351),(390,96768768565387),(397,12550643851),(399,4095614084110212136986),(407,23757406307),(413,14794739153262386675778),(424,1468220762355195910),(427,33249039122131600391012383),(431,8121073751),(433,517967839056322615),(437,103366643802259),(440,12953297041),(442,1022419930287661190),(445,139102986404017),(449,8375353297447923703863),(453,106665581437103),(455,133606502392010),(456,106114550341785),(457,113263389532298),(458,102260353384506),(460,133054732361806),(461,4612185976816072622106),(464,932333094333194382),(466,15772434627),(467,15570804912),(484,113812809580711),(487,12214788211),(493,4462667441652123926058495919726737),(497,1008911882129981473),(500,123314123386405015691821122),(503,76167935004432925796745247),(505,129758144512189),(507,58829241442318),(510,7084112739684669931552),(517,864791745514373270),(523,67706930290402990635401249),(535,33249039099598207279423517),(539,9297996768450265366559),(544,73449401725068867697614982),(556,122408203798455938494070850),(560,1094477526137757862),(568,101709188038688),(571,1013429225385042039),(575,96218408689806),(576,16309379247),(590,1008892088638775327),(592,62868607263499143944077337),(594,117659959230487),(604,9298023790048297885727),(606,138553499295900),(607,68308662631686195074449430),(614,20605488398416545376658199142807961666),(616,963872585039945786),(631,16242262243),(633,66528373153880),(634,45084943278111),(641,127558516916398),(645,197919140020264),(650,4058765625361996963857),(655,864776896872423488),(662,14832738480),(664,8634085146069748539423),(666,623992509561175410432276873263),(669,292766415130451997),(677,1751961285056643118),(680,8670911078028834889870),(682,63227824889878),(689,8965959893568273334406),(693,7896048723000072126550),(706,124258102993071),(710,13724936103172250435636),(714,134706416681148),(723,8265010643114793304097),(724,15772270767),(725,1704137),(726,522480784532529207),(731,70729023419943536560660506),(737,16443482301),(745,14351864145614343323654),(746,1058469071627485217),(748,53331682910237),(749,1747451634491129890),(750,1842027226665910306),(751,8965680623106939904031),(756,3350805),(759,8965964399369407094918),(764,105563317608481),(765,3186987),(766,3350827),(768,3350833),(769,3186995),(770,58035154640955951536373792),(772,8707709982337003806860),(774,3350845),(775,80273610948709),(777,3187043),(778,475421870977296535680889659425),(779,3187015),(780,14942313105852063088706),(781,15052993570294320398402),(784,139104597401788),(786,133604488110110),(787,117655663566870),(788,8634040080387332194393),(789,106115489947808),(795,123314123386405014953541657),(798,8265105217604838694970),(801,544971292731129894),(805,355825057190502431),(807,4353823459647710224415),(810,1008906376451637281),(821,1053942929326727198),(829,1843401),(833,684627416971264024),(843,9298167937122211668057),(844,106114617442461),(858,123616354697175890374443033),(874,106115221545117),(877,391858252256043039),(878,113811198918791),(884,56825306493165181198278796),(887,1135040712532459730),(890,64877025058838),(891,1008919579114192929),(894,7084207325725359611937),(914,9297996736012524929056),(919,133605830647955),(957,927847086018904097),(972,53331616178208),(973,1053955575388168256),(977,133606435258566),(978,436897547735801887),(980,954879132835405962),(981,139103993036976),(983,544999333566021687),(984,58830046748698),(986,113811735830663),(987,114905475383328),(989,1094478076094898346),(990,102816082608270),(992,12214788183),(998,562985691509096496),(999,1049463521774264462),(1003,562985691509096480),(1004,1053892895843147835),(1007,864776898415435807),(1016,1139534415615557826),(1018,100617126535338),(1020,138552827412599),(1024,819735405792378934),(1025,133603750527158),(1028,100617260753046),(1029,1008923976489705526),(1030,1008911881861857337),(1031,123159664582752),(1032,14315123807345938333762),(1035,117660227395642),(1036,14362271774),(1038,62568368273160669619503134),(1039,85219869384778),(1043,1058448728581857446),(1044,8965919329280017539098),(1048,123157517099104),(1049,106115490054319),(1050,133606502391978),(1051,105565331324985),(1052,63228093325338),(1054,123158188490785),(1055,16980123808),(1057,100617059385486),(1058,128656685785118),(1063,927847088032440384),(1064,1597606),(1066,114361021882534),(1067,13960077478),(1073,6752296543380220379168),(1076,123159664853081),(1077,1053965469784858720),(1078,138553498763357),(1080,124806046244943),(1082,58639839069351128851603599),(1083,8338820100567148716054),(1084,123160135016604),(1085,517946946456313882),(1087,4464643538427195088921),(1088,544999333096251417),(1089,1053965471932342368),(1092,12550815898),(1094,517946946456313887),(1096,138546317778974),(1102,103908211359776),(1103,13490315409),(1105,517967289300508701),(1107,128650914160715),(1108,1139532215182966941),(1110,116562259992770),(1111,517946396431958042),(1112,1053965470992777249),(1113,121509860958346),(1115,129207784136843),(1117,13892960409),(1118,139103993348266),(1123,114361491652783),(1125,107215269077047),(1126,4353683833214512390169),(1127,4464643520833666670617),(1128,103366643802266),(1129,1044959372726878408),(1133,15839396041),(1134,106665245892783),(1135,114361491644561),(1137,102816082534554),(1139,9298086821201158496334),(1140,1049405241550372920),(1144,4612231018861204095058),(1145,130300517449820),(1150,123709286916290),(1151,1094477526070509718),(1156,544971293066715168),(1157,129756265054353),(1163,8121114734),(1164,138553498247198),(1166,62870636662092568835793031),(1169,1013429226861772953),(1170,13959503921),(1171,8338892204898954633350),(1172,62868607263499693699891225),(1174,11745411214),(1175,1900752),(1178,1099011914909532372),(1179,4353868498392762802201),(1181,4464643543925894299718),(1182,7919493167),(1187,4058720588815631785998),(1189,396364600662482975),(1193,68725987016736),(1194,292764215100571665),(1202,8929066404873044705419),(1203,101167352111254),(1212,106115489857681),(1214,2515308503280075497729613917339700),(1238,121502545084448),(1240,116562259886225),(1242,8929061901822569136274),(1245,7382687799),(1255,7919722575),(1256,544988885588344857),(1257,1017922379652120710),(1262,1062963865631260704),(1268,563013181178634269),(1270,1022381994384711762),(1271,129758144315567),(1272,526984384495378458),(1275,53331817357341),(1283,544998782669152281),(1285,68724979916829),(1286,7158129430352400441490),(1287,4612231017210057261081),(1288,12953542816),(1289,15772434634),(1293,53332220059677),(1294,16980246717),(1296,139103993299101),(1299,846779546028187787),(1305,842273746773524627),(1312,102816082509966),(1315,1094478076094898330),(1317,16980541628),(1319,15772287121),(1323,563003285641371677),(1328,481918149437308975),(1329,13960224928),(1333,16980344989),(1334,16979828829),(1340,1053955574717079606),(1345,436896997979717657),(1349,563000535318700064),(1353,1013431425616593053),(1354,292766414929133593),(1355,122105197422654854925770786),(1357,544971292261220377),(1359,11745443982),(1360,292766964282294289),(1362,123158188392481),(1365,15772434602),(1367,846779546095443998),(1370,531488535422361650),(1371,139104463184059),(1382,1139543759182545066),(1390,9298248963432396005392),(1392,8670987641421523443850),(1393,123709286932626),(1406,1053955570623471646),(1410,1135035757279961163),(1416,53332219781149),(1418,14362787950),(1419,292766414727798813),(1420,562982392370028573),(1426,114912791191690),(1427,101167351849095),(1432,63227757674522),(1434,8265105178570498179094),(1436,9298122849998177460310),(1440,106115422945455),(1446,16980345019),(1447,1135040711928275127),(1448,16980525244),(1452,819723859510845494),(1454,102815746990234),(1456,869298093920854161),(1457,1094477526137757831),(1458,8265105198911530434592),(1459,544998782669103126),(1466,101167352135855),(1470,544988887400505376),(1472,7651278878),(1473,9335115460773275992240),(1474,16980123832),(1479,96768767647783),(1482,873799495061995695),(1485,963872585039691799),(1493,292766964819157017),(1497,128656685785135),(1500,16913424579),(1501,1099011913835569335),(1504,15906300079),(1505,1067467471634702478),(1506,138546518958173),(1511,124258706907271),(1512,123617277192009961460531234),(1516,68010194893609404044935313),(1521,1017931177355690127),(1522,9298023757610222092320),(1530,1094498968627724434),(1531,106114617417881),(1532,129757473013905),(1534,4612230989720387510304),(1536,1017927327051800742),(1537,1139540461117472944),(1539,1013430876397371481),(1549,963883577874497583),(1557,1000293334364213400924642885664),(1558,133603213631642),(1559,139103993200785),(1560,11677851755),(1562,68727262158908),(1565,391843957598208031),(1579,128656685842479),(1584,517962341498150943),(1591,9335007374382219100317),(1595,139104126697578),(1597,67707741924623682070036512),(1599,702614874022477854),(1604,12214714455),(1625,123616354697178088592392221),(1628,873801142584434822),(1636,139103992782941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088249 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69601381c103fd 0x6a43c780530aa1 0x40c4e78165164a 0x9c0af805d034a) (w 0x48409584c30982 0x273c09787728207 0x40c3bb86870576 0x62402e893d0182)) (q (w 0x1304013812102be 0x6a432941038256 0x59626086670ce2 0xff427685150ee5) (w 0x173c13d87f9033e 0x59408180470592 0x4840af818900ba 0xb426083d7004e))) (q (q (w 0x78401d405d8256 0x130c33b80af141e 0x1b1401686d10d9e 0x11c35e84c11032) (w 0x130c0e488448207 0x1440c7812100ba 0x9c02e86cf0206 0x2b40cf808480a3)) (q (w 0x1461fd805080bb 0x16c2081c8350075 0x16043104121813e 0x57e2be803a8257) (w 0x13ba0b2c4ed0075 0x163c01d418f8abe 0x726130803a834b 0xea0ecc2630075)))) (q (q (q (w 0x1bbc01d41e191fe 0x7be3d1803a83d7 0xea0ffc38f0075 0x157c4da4201926a) (w 0x88e2af89648443 0x2ada116c55f0b29 0x157c56e42498abe 0x94e5a7803a849f)) (q (w 0xea12cc55f16a1 0x1eec01d425b96c6 0x986230803a84bf 0xea131cbb90075) (w 0x2fd401d42659776 0x9ce312803a84df 0x9aa13bc55f04f5 0x157c1cc426b8abe))) (q (q (w 0x9ee2af829084f3 0xea06bc55f01ad 0x56401d42878e5e 0xa3e220803a82b3) (w 0xea148c2a70075 0x200c01d427184e2 0x27e2af809e8527 0xea14bca470075)) (q (w 0x158c01d42a39052 0xa9e616803a854b 0xea154c5ef0075 0x157c56641bb8376) (w 0xabe2ef803a855b 0x752051c0a30075 0x157c0d541d58abe 0x6462af81908357))))) (q (q (q (q (w 0xea0cfc19f0075 0x2cc01d405980b2 0x136026803a8167 0xea06fc0df0075) (w 0x83c01d42c18902 0x96012803a841f 0xea08cc1190075 0x157c090403b80ba)) (q (w 0x9e01384e480bb 0x1a4a090c4950f01 0x151439342cb92a6 0x52c0b042cd8e3e) (w 0x63402540c98192 0x1c5401989168297 0x6360ef82ac82c3 0x862156c1710d71))) (q (q (w 0x12167c6b902e2 0x1954381830916c2 0xb3c34d42d5805a 0x5dc10c42cf85aa) (w 0xb3e167867d0d72 0x197435c817b0431 0x11dc2e8417b859e 0x19741f884e50066)) (q (w 0x1ae40b5816d0cfa 0x1c3210cc69b02d2 0x86634d8219055a 0x19f438680b90cb9) (w 0x1ae40b5817102da 0x5ae34d87070432 0x5ae0b5817b0979 0x5c60b683fb0cb9)))) (q (q (q (w 0x2c542a28a4f0e21 0x5c426084c30e12 0x1a6c0b5816d0cba 0x1954381416b8d72) (w 0x5c6069815e82db 0x2a4c06e811f17b1 0x1a64381411f8086 0x5a445d84c30caa)) (q (w 0x5a434c421982d6 0x140b682ad82d6 0x1b9c2a48b1482db 0x8643848109055a) (w 0x2b8a084c16d0982 0x93408440d581aa 0x200406a8170859f 0x1540b0847b0b2e))) (q (q (w 0x47c549815d09ca 0x2ec05b8043007e 0x14408482cf00de 0x5ec0b4870702da) (w 0xdc4381403f82d6 0x19f40b586b902ea 0x5cc35c4055807e 0xfc33e80550cba)) (q (w 0x15648e828e807f 0x1394060889f1525 0x66438380330a92 0x73c261870900a2) (w 0x17442cf811c8067 0x236c5ac88f281ab 0x144383848d1526 0x1c52084c02d0e2e)))))) (q (q (q (q (q (w 0x654381867d0942 0xfc08480270336 0x14401985cf02c2 0x9e260808501aa) (w 0x152438882c10dcd 0x9c3e085d10a8a 0x9e08e84c30e12 0x13542e884950081)) (q (w 0xcc44185d08067 0x22f447e808d03ee 0xa4c1eb88ad1362 0x2d341838a1d03ea) (w 0xce0d285cb14d6 0x23440683190e6d 0x140c28687f11152 0x8bc126824b0482))) (q (q (w 0x1d32020c5c31806 0x32ca020c041005a 0x19c41f4831712aa 0x1e2437186b10e7e) (w 0x234269845d0eb2 0x22a41cb808d8992 0x55c46840d58692 0x274c25d82410c12)) (q (w 0x34198833f0526 0x140c28680d48213 0x8bc126824b0482 0x42411d8c03010a) (w 0x12340d280410992 0x962019c0330b86 0xc0411a40418616 0x426185883c81ab)))) (q (q (q (w 0xb4126890b098d 0xb441f8aa50a7e 0xc1c084411d82d2 0x96411d4109805a) (w 0x315a084c11d0212 0x47619e88db115a 0x171c14083370065 0xce29f830b0082)) (q (w 0x47408fc2410181 0x7dc0198c6f041a 0x14fc18580410146 0x1eac0f981028067) (w 0x14fc18580410066 0x156427184ba8067 0x21e45c14041867e 0x1045c282c50342))) (q (q (w 0x14fc2e585c70862 0x106183883f0496 0x1c8c31e8b110d75 0xa0402041038d3a) (w 0x16cc0e6411d8066 0x23439b41578ba2 0xc5438c415d8632 0x96417180b503d2)) (q (w 0x14fc084811d01aa 0x16ba06ac2810066 0x48426a41618556 0x1352090c3d70d62) (w 0x7dc09081610a3e 0x142408e80330212 0x14fc2ac83d70aae 0x1e040b087368243))))) (q (q (q (q (w 0x14fc2ab85090242 0x582090c11d03ee 0x1430241618a12 0x21408e82410212) (w 0xa0409080d50476 0x8ec04680848243 0xf5c08489ac811b 0x171452581fb0ab2)) (q (w 0x5ae09085810a7e 0x2140b5880d0285 0x109c0af82510476 0x7ec2ac83b30976) (w 0x292c29f85c50066 0x47406a81210b02 0x2032090c02d0502 0x123408e8281011a))) (q (q (w 0x1564126822f072e 0x171c21884bb0766 0xb8c01985cb005a 0x23606a853f0242) (w 0xa0411d815d0109 0x8bc126808d091a 0x12ec1cb83b30ab2 0x172c2e38431005a)) (q (w 0x47406a812105c6 0x23629f81090066 0x3400886fd0e99 0x140a4847e801b) (w 0x93403780ba81ab 0x42618485a68177 0x8ca090c1810d8d 0xf3c2e840cd819a)))) (q (q (q (w 0x57607685548287 0x2f8a0afc5830b59 0x89c11581ed031e 0x5b65e2878082d7) (w 0x1e5a0b8c5b7102d 0xe6c2e8417b8d2e 0x95c118418190da 0x89c58c84fb04a2)) (q (w 0x1e0c1d387230d52 0x4745a086d503ea 0x91436380470e1a 0x234386411d9066) (w 0x4dc0c04199808e 0xb145fb86a905de 0x6643c181930e46 0x11c41886c70efa))) (q (q (w 0x1b041c5411d823a 0xbfc55741378d76 0x1d1c07b86268303 0xcac27a86be8333) (w 0x3dc37a419b865a 0x168c11d8746834b 0x1d0c4e781cf8b42 0xca432586be83db)) (q (w 0x13143a341f78656 0x66435f42338b46 0x6660f68233098a 0x13143a381cf0349) (w 0x73e2d48750834b 0x1bb20ccc1a50332 0x6943a181990c96 0x66635f832b0652))))))) (q (q (q (q (q (q (w 0x69619683291275 0x1d0a0cdc19b0e35 0x59c35f41ed83ee 0x59e196832b0652) (w 0x1a820fbc53713dd 0x124c24a875d14d6 0xcb41958485091a 0x59411d819e8467)) (q (w 0x59a0ccc1990e0a 0x151411d87470b36 0x1d0c3ac81990ea2 0x6660d2874a82cf) (w 0x6620b3c1670335 0x13143a3859b0986 0x1d2a0b3c75902ce 0x130c0f641998466))) (q (q (w 0x73a0cdc6ed0332 0x130c3a3874305e2 0x66c0b381990982 0x46608c826682cf) (w 0x8041a383931425 0x130c11d826f0232 0x2c0e581c502ca 0xb044e941198012)) (q (w 0x58a0ccc11902ca 0xfcc0ec8287019a 0x22cc2908015005e 0x284c10f83330726) (w 0x284c02f8aaa805f 0x5942618025005e 0xbe0cc80470232 0x8c2066c1651555)))) (q (q (q (w 0xbc0b281eb0f52 0x3340ff805f005a 0xd1c261809c805f 0x284a017c165005e) (w 0x594066802f0a42 0x168411d817e805f 0x17c0a8870280bf 0x59c07280e680bf)) (q (w 0x33611d84c6813b 0x1af2072c2ff04bd 0x624340866102e6 0x36009800c81cf) (w 0x466071829b0949 0x59c248848f12f9 0x7840a2821482c7 0x3f41488297033e))) (q (q (w 0x2a612080a8828b 0x2d920b9c2ff04e1 0x11c11d81510296 0x2a7a0a5c4930992) (w 0x78c2d481f707a2 0x2b8445b822282ff 0x254c13a81628313 0x30ec1b085b109a6)) (q (w 0x6662d1894b09ae 0x254c13a836702c5 0xa2c2d885b309a6 0x59c22c416389ae) (w 0x1e0b380068337 0x18620d2c1670675 0x59c40841cb82ce 0x7ae0b3861a839f))))) (q (q (q (q (w 0x13320f6c1670ba5 0x59c0a641f782ce 0x7fe0b38636829b 0x812068c16701a1) (w 0x59c033420182ce 0x59e16480ac80cf 0x2b2102c56b0159 0x11c0a8415582aa)) (q (w 0x48624e812082a3 0x110a10ac59b10fd 0xeec298421f8b36 0x135424881fe8447) (w 0x71411042318f4a 0x1d0455086728467 0x8ee261883c846b 0x92e1eb88e90ab5))) (q (q (w 0xf12126c555005d 0x5640a24259960a 0x1a4c07281f504e2 0x1d043af81750166) (w 0xdd40124145808e 0xa9c0f08047038a 0x1cb40e4812d0e5a 0x4b4080807e825b)) (q (w 0x77c07f412d9862 0x1e4402382c7025a 0x3fe39682530392 0x1cb407f816504a5) (w 0x242c5fc80cc81ff 0x11c10181fb046a 0xa62096c2e30182 0x5660e4825b0552)))) (q (q (q (w 0x4b40ac82c901fd 0x3fc0e48b7481ff 0x77c44e82da825b 0x1d040e4812d053e) (w 0x1b4207fc0ff008e 0x1de207fc0ff028a 0x9642e8843f0982 0x68c01782a100da)) (q (w 0x1c5c05080ff0eda 0x24c23f406d8986 0x14d406040a18382 0x3fc14083fb11be) (w 0x1b4339412d805e 0x26a036c281025a 0xb1c0ca80bb10ae 0x2c9c01084c300a2))) (q (q (w 0xa40158221004a 0x302010c0470016 0x2e0412880a914c2 0x2c07e8233053a) (w 0xa60e2802100a2 0x2bc2d989250f99 0x20643678029009e 0xba426080ad00a2)) (q (w 0xb4449682108053 0x174413b859b005e 0x71401084c1015a 0xa617480290282) (w 0x1304056804700c9 0xac014807e8057 0xfba014c4c1005a 0x1b4119840501fa)))))) (q (q (q (q (q (w 0xb400586d10f2e 0xae26080ad0986 0x1960e2892d0181 0x4ec11980fd0185) (w 0x15245d9884f005e 0x2c02380650412 0x173c01084c3005a 0x2bc073831480cb)) (q (w 0x8cc060828508fe 0x1b0c13982e90a92 0xa401580650d7a 0x130c0058009008e) (w 0x7f2004c1c50042 0x304119819101c6 0x2c1668549005e 0x130c38f84c1015a))) (q (q (w 0x2440b85d10012 0x6fc07340098982 0x9401180fd01ca 0x167c1fe81e10376) (w 0x71400482c900a2 0x130439a802d0e82 0x4142a485d1008e 0x2e02384c30e66)) (q (w 0x24f43b588e71569 0xa7412884c3005a 0x1daa010c1c501fa 0x24f436186850352) (w 0x2c00484c30042 0x9dc26084c31836 0x9040b5400b8982 0x1304261800b0182)))) (q (q (q (w 0xb1a005c1c50012 0x2c0f0826101fa 0x260048047038a 0x27c2005c08f08fd) (w 0x69412e813f0922 0x17942f3860303da 0x5c05f842301b2 0x5dc089811106da)) (q (w 0x22042d9828d04ea 0x8623680e9119a 0x8e3b582b10d09 0xa612282c5064d) (w 0x740c583710241 0x592015c10b0992 0x1852032c4e706c6 0x1a437e406d811e))) (q (q (w 0x17e40b480b7123a 0x1324552806d030e 0x1fe0f286c280db 0x130406689170d9d) (w 0x23e262807f098a 0x26e0c484fb104d 0x2a60f981fb05bd 0x1d8a05dc549023d)) (q (w 0x130426288830132 0x8bc238826c817f 0x95c46740e78382 0x2a6c0a8870901d3) (w 0x142a486850ed6 0x33411782410182 0x173c04784c1098a 0x4ec3db80ee81fb))))) (q (q (q (q (w 0x15245d9820b006a 0xb242e780c1000a 0x3be1eb8928806b 0x173c342820b09ae) (w 0x47e02387330ed6 0xba403b820d0ed9 0x1ccc08f8101030a 0x131405f80fd0e8a)) (q (w 0x16a41114077808e 0x3f405f803500ee 0x50426284c1011e 0x2fdc3464077811e) (w 0x47e2d4879b0d5a 0x4b63218b8f05a5 0x173c12b80e9023e 0x50418f84950a8a))) (q (q (w 0x33404780fd006a 0x3a605f84c50982 0x73208fc5a90e21 0x151408f80e90b52) (w 0x2fc07e803500ee 0x3a626284c1011e 0x95c3b5812d0e65 0x6dc144411f8e12)) (q (w 0x75c1908227053e 0x95c43d82d305c6 0x5040748709023e 0x33407e803500ee) (w 0x173c04784c1098a 0xe2c0184035817e 0xd41ca874503be 0xa0426280318872)))) (q (q (q (w 0x1c240ef87f480ef 0xd41ca84c500ee 0xc8439940778872 0x30d414f82bb05c6) (w 0x9243b6809f00ba 0x145d986850416 0x1dac1ca80770182 0x130426280cd0872)) (q (w 0x1de01a80bf0b9e 0x1dc04780990445 0x1c7a03bc4c50982 0x4d405440bb8176) (w 0x2fc01a80bb063e 0x1da054c077098a 0x4ac02e40e98482 0x274415d85b105c6))) (q (q (w 0x145d986850416 0x130406680e90182 0x1ccc3b580bf0b9e 0x17626280a9008e) (w 0x17426280a90061 0x8c58880208063 0xc400286850416 0x1b643b5805d0e12)) (q (w 0x130426280a90eca 0xd405f85cf011e 0x152407480c08043 0x1a94181837a8047) (w 0x123424a8023008a 0xd403b80bb0042 0x1742010c4c5017e 0x842e8402384f2)))))))) (q (q (q (q (q (q (q (w 0xd6120820c8063 0x130401080230199 0x4f40f64023898a 0x166453586b0808b) (w 0x1e5c26084c5019a 0x130426280cd0b32 0x134c4a9848d092a 0xdc0e7405d8062)) (q (w 0xf0c3cc8231070e 0xf7c03e85d9128e 0x8c010808f0872 0x1304018804700be) (w 0xde02e846b08ce 0x4345ba82510189 0x8ac1178319053e 0x19c0f684090382))) (q (q (w 0x1d404480830182 0xf0c23582010922 0x19c09f804480cf 0x11ac100861706a2) (w 0x1634128856c808b 0x30414f82b316ea 0x63a033c21b0632 0x3342c287f503c6)) (q (w 0x77203bc4c1098a 0x30410e8a97152a 0xcbc033822f00ee 0xfdc1a5801f0906) (w 0x404383c30782 0x11c02f8599008a 0x23c01080230062 0x10e426084c5019a)))) (q (q (q (w 0x17ec30981cb0926 0x12440d286470402 0x1b8c02e846708d6 0x131406680310b32) (w 0x74a000c4d50982 0x42c338878f185e 0xc426280cd0b32 0x1ec42b0814d0982)) (q (w 0x132c1eb8037090e 0x174233846b0002 0x131406680230062 0x87411c401f8982) (w 0x6cc15981dd0632 0xadc01c810e808b 0x17a454580d91856 0xf141c280448073))) (q (q (w 0x9f40878019002e 0xe40da831505ee 0x4e404e8007010e 0x7c0a0813f027a) (w 0xc4023805f006e 0x132c260808f0042 0x17f423584670396 0xf640ff860d0c02)) (q (w 0x1b8c02e80230002 0x131406680310b32 0x33401883cf0982 0x1e22000c4c1098a) (w 0x33400080310b32 0x1c62000c4c1098a 0x171c12c40078282 0xb8c17481e3045a))))) (q (q (q (q (w 0x39c43180750fea 0x1cac229834b125a 0x544011802101ae 0x140808bc10382) (w 0x131406680310b32 0x14c3de40178982 0x7040188599002e 0x130400284c5019a)) (q (w 0x16140bf818e802f 0x33400280170896 0x2d7200bc4c1098a 0x1a4200cc55903f2) (w 0x13140668017122e 0x50c00080210982 0x130426280cd0042 0x3342cc87808003))) (q (q (w 0x130400084c5002f 0x2902000c0210ba2 0x174200fc2ff10ea 0x130400b4021817e) (w 0x8f45524017898a 0x5c0104023847e 0x13041b58004802f 0x1bf411f81148043)) (q (w 0x140b4883d154a 0x11c315826a8063 0x131406681690062 0x8426080170002) (w 0x20f4030811a8043 0x40b48021144e 0xc92010c4c1000a 0x2a92011c1690046)))) (q (q (q (w 0x13040028023048e 0x1bc41e40378002 0x40028023154a 0x202416140398982) (w 0x3ec37480d30252 0xe40648aa501b6 0xc400981690042 0x5c0028023107a)) (q (w 0x32429684c10002 0x8c41e81690072 0x401084c1000a 0x3741a44013806e) (w 0x56c0d383b30086 0x22c186806d0162 0x4c008800f00d2 0x8c41e8aa5006e))) (q (q (w 0x1400b800102d2 0x3cc35d400f8982 0xb8c5088305016a 0x1402382ad02d2) (w 0x15142d488b08023 0x3c00889170dee 0x400b8005019a 0x440d684c50982)) (q (w 0x130426280cd001e 0x19fa007c0170002 0x4617182fb111a 0x426081230039) (w 0x1b42000c00f002e 0x5bc35d400f8972 0x5e433640138d3a 0x76c39f40179702)))))) (q (q (q (q (q (w 0x8e2ee81ea8043 0x2422018cbb30181 0x144497403785c6 0x63c33d88d28073) (w 0x1742021c4c30002 0x14e023804587fa 0x214102831b05b9 0x1760008749015a)) (q (w 0x1742030c00110d1 0x193a033c00104ee 0x1dac20284f5077e 0x130c000815480d3) (w 0x73404c876a80db 0x16a4314406f8986 0x1a142a485450182 0x130c000806f08c6))) (q (q (w 0x19c037c06100da 0x9c415d889c80eb 0x11c00480250e6a 0x40428777015a) (w 0x184016807504c6 0xbc45384f480ef 0x426885d10876 0x130c3b5804f00ea)) (q (w 0x14c3cb404f80c2 0x32241648463005a 0x18403b8463009e 0x941ba8888809f) (w 0x11c00481c9033e 0x1ec34340538002 0x13e02780778002 0x322203dc02f0399)))) (q (q (q (w 0x118c010807d808e 0x4037804f024e 0xbc3ec867e8107 0x168c21d803f00a6) (w 0x1234000812700ea 0x1bc027816909ca 0x20c342845500a2 0x1bc2e880610986)) (q (w 0x14e59c85b0809f 0x244588805d0d4d 0x1dbc05684c70d8a 0x1cd415d80530002) (w 0x9dc3bb8001008e 0x40d540538002 0xf5c4ee405d809e 0x1552030ca830a66))) (q (q (w 0x29b45be406f809e 0x1d620289f70d2a 0xaec03a87d70da1 0x3ac0238b9b0d7a) (w 0x14c000805d00de 0x1bc0294075809e 0x28cc40e4083809e 0xb24365866b1862)) (q (w 0x16c2043c0010122 0xaec04382491122 0x20c07180eb0d7a 0x11c0008277098e) (w 0x174027806700a6 0x281c363407580ea 0x13c029805d00ea 0x1294037808480a7))))) (q (q (q (q (w 0x1be027824280bb 0x14e000805300b9 0xac36380eb1669 0x13c0008053024e) (w 0x176181827080a7 0x1de402e8b110d4d 0x33436280910296 0x40568749009e)) (q (w 0xc3c00d407580a6 0x1e2406081710422 0x764083401b8dc6 0x6c3da896716ea) (w 0x4140829f1442 0xda40e880228037 0x2a5400d81130632 0x1fe42468491091e))) (q (q (w 0x2041ab86b109ae 0x1e243718b110282 0x42cd881700be 0x14c0668047009e) (w 0x6e2e8807501d6 0x1ac2011c0010505 0xff458880ff00ba 0xcdc16480470b36)) (q (w 0x6c04885d1033e 0x13c00080cd0046 0x277200dc07500a6 0x442011c5330f6e) (w 0x7ac2f380d90d6a 0x1004203839f034a 0xd842218a9509a6 0x1e24395893709ae)))) (q (q (q (w 0x2c44023873f0dc6 0xa9a02ec6cf01d6 0x67c048805f86ea 0x1b3c58886b100ba) (w 0x173c0008777019a 0x1d60778a8280bb 0xb1c06540818b9e 0x13c0404083808e)) (q (w 0x182040c001015a 0x2040a840618576 0x13c029801b00ba 0x16041ff82648103) (w 0x125409c85b1090e 0x9c417189d08117 0x1b1415d808b0d4e 0x67c19b80470e6a))) (q (q (w 0x23e15d81328117 0x21c4e882e30551 0x23c000809100c2 0xb8c138869480c3) (w 0x18436889d114ae 0x22c0cf8337011e 0x42e780cd0122 0x6c02e808102a2)) (q (w 0x7c200dc04f00a6 0x7ba02ec01b0002 0x3ac222834b11d2 0x203c3b786c700c3) (w 0x1cdc3c082bb0002 0x20c4354081808e 0x174029804f0102 0x6e023801d0036))))))) (q (q (q (q (q (q (w 0x17600d80011629 0x1e5a040c16510ed 0x13c38a8953011a 0x2143e080750036) (w 0x1d600d804f0002 0x5b41848c770b95 0x2c4435884d3091a 0x21e39f86cf0a1e)) (q (w 0x72c0fb863b0a15 0x134c4a984010922 0x24dc26b83610886 0xac415e870f0d72) (w 0x22c03086b88117 0x236279816280c3 0x129404280610116 0x13c0438001009e))) (q (q (w 0x6c04287c100a6 0x5b2030c0750002 0xf5c26985590a7e 0x1e3c618824509ae) (w 0x91412540878e7e 0x1c0c3888c3109ae 0x4042808b011a 0x14c02784a5010e)) (q (w 0x400d80850f82 0x176030807500ba 0x3b410a834b0101 0xac4000808500c3) (w 0x28c3c140758e1a 0x16c35482e3115a 0x1b1c29d8bab1252 0x21ac441811d0e6e)))) (q (q (q (w 0x17443a6872300ea 0x141202dc70d0562 0x6dc1e688770f9e 0x252c14689290696) (w 0x1cdc36380ed0562 0x83c4358883023a 0x1e0438685d100b6 0x1f04029804f00ba)) (q (w 0x16e000801b010a 0xac4030402b8056 0x16c01f802b0f02 0x14c000801b010a) (w 0x21ac08e801c80a7 0x16c01580530ba2 0x400d80850f82 0x7603689168037))) (q (q (w 0xae0008777005e 0x1ae438b89e90d35 0x15540154053804e 0x283a02dc04f0036) (w 0x3ac36886bd015e 0x6ac029804700b6 0x6c015802d0002 0x57400d802f009e)) (q (w 0xbc027801b0056 0x21c4072402b8036 0x11c00e803b01be 0x1ddc05687610ee6) (w 0x762618001010a 0xee3c782f10ed5 0x3ac57e405396ce 0x74261803b00a6))))) (q (q (q (q (w 0x2e5201dc01b0056 0xa5418b80c1045e 0x5cc395405385d2 0x1e5c3c7826300a6) (w 0x1f5c02240538e2a 0x1c540048053053e 0x1dac016879700f6 0x37c39f86cf0986)) (q (w 0xec03d80211376 0x6c015801d0986 0x74261807b00fa 0x8601d801b0056) (w 0x1442e889290f35 0x74010859b0986 0x116015801b009e 0x174413981750f35))) (q (q (w 0x166c01d84c3008a 0x6c015801d0042 0x11653c85d08077 0x3040e1850902ad) (w 0x11415885d11766 0x74010859b0986 0xec023804f0056 0x1554343401b8036)) (q (w 0x7600d804f0002 0x1004248826903ed 0xd841eb844309a6 0x16d42cd844509ae) (w 0x1a1c348801d0043 0xb2c00d804f0002 0x19d2015c01b009e 0x5044fb84871992)))) (q (q (q (w 0x6c34384050cfe 0x6c33b82490002 0x19e434585da8077 0x1240e28682808b) (w 0xa640ec804503da 0xa7c15c82b50232 0x129407186910cf2 0x1a1c33b80f501e2)) (q (w 0xec01180010036 0xb2c00d8681009e 0x13c344804b0056 0x9fa011c01b0d02) (w 0xa7c2d8402b92ce 0x166c02785830056 0x1a4c00086870d22 0x38c252802f0036))) (q (q (w 0xb42618685049a 0x4343804f0046 0x426340238036 0x50406380208057) (w 0x1a1c0278677094a 0x1a24023867d0d22 0x8c10b867f005a 0x482010c01b0002)) (q (w 0xb401081690212 0x93426340218046 0x4343804f094a 0x6c1dd8023008e) (w 0x403786868077 0x11600d8023008e 0xb8c17d82070cfd 0x254c0b4818b12f2)))))) (q (q (q (q (q (w 0x19dc5888675008a 0xec34284c30d12 0x13c01180210d26 0x102c61840218036) (w 0x7407184a506be 0x1a3434880010d0e 0x254a00ec01b0042 0x6c03b4023809e)) (q (w 0x19f441b808c8077 0x1a442cd804f0106 0x1a2400e80010d0e 0x30c4340802d0096) (w 0x6c010868d0076 0x7404184a4803b 0x1a34000803b1862 0x1a4a00ec01b0042))) (q (q (w 0x7600d801d0046 0x1a2426189cf0d09 0x1a1c348859b003a 0x8400d868d0002) (w 0x130c4e780c2803b 0x1a442cd801d01c2 0x8434680010d0e 0x44419401d8036)) (q (w 0x2c4443b8675053e 0x130c60086890792 0x15146188685048a 0x19f43468691009e) (w 0x129433b8021031e 0x7402380010036 0xa7c04640118076 0x1a442cd83090642)))) (q (q (q (w 0x129461882450022 0x130c3448b110cea 0x43438677009e 0x1a3401d85450d0a) (w 0x74023867d0042 0x130c34482cb0036 0x13c01d85450d0a 0x4600d80210d1a)) (q (w 0x1a3401d80291861 0x74023801b0042 0x92008c01102d2 0x17c0cf401b804e) (w 0x30409d884e803b 0x14453140218b9e 0x440bf80048047 0xf4c0f988428053))) (q (q (w 0xa40c785851802 0xa600880050382 0x2140de8c610e01 0x117404b403b8002) (w 0x40428011000a 0x254c0c68716808b 0x44002803b008a 0x114630802b0052)) (q (w 0xa401d8001010a 0x804243403b8056 0x116c20281410f12 0x59a022c16708ba) (w 0x29ac38b404998c2 0x134c4a9869b091a 0x114024840513ee 0x14104850f0a96))))) (q (q (q (q (w 0x40b383bb0022 0x19c015803b0052 0x202c07b80a4808b 0x1c5a024c00102ce) (w 0x9044a9869b041a 0x59c383840513ee 0x63c0248c610002 0x173c0088005008a)) (q (w 0xec014800102ce 0x12201dc0670056 0x40b3880b0706 0x1409787230aaa) (w 0x1dbc38680f70022 0xdc46e40458002 0x1c343a68011000a 0x1c8c0248554806f))) (q (q (w 0x3dc022818f006e 0x1cdc014870d101a 0x401d876f0f02 0xa601580670b9e) (w 0x3dc20280ab0add 0x288434a403784ae 0x134c2468919092a 0x1b1c00086c508ba)) (q (w 0x71c474403b8052 0x30041e4866b0a02 0x117401d818f0482 0x173c00880050d9e) (w 0x1b1401586c700ce 0x2902014c0010052 0x1cc0158093082e 0x2a9441e8011000a)))) (q (q (q (w 0xdc10c403b8052 0xec1f1802b0142 0x19c2e78011000a 0xa45528001024e) (w 0x35465c801e806f 0x440028001048e 0xf8c12b84be803f 0x86420280f7003e)) (q (w 0x151437b80a1179e 0x1401b88b1031e 0x49c03385cf0022 0x34552883d0002) (w 0x1754015400d8052 0x24c5e1401f8052 0x211412383ed1216 0x5a4552800d003e))) (q (q (w 0x4400280670052 0xafc54980b8801b 0x7e0088247113e 0xa6033806d0019) (w 0x34261802d0179 0x33c006402b80ce 0x2d740f98018806f 0x152450586a5028e)) (q (w 0x14401b80c10042 0x101403384c3005a 0x34004802b0052 0x173c47881b88033) (w 0xefc40f4021880a 0x101439586db014e 0x19447885490182 0x342738021004e))))))))) (q (q (q (q (q (q (w 0xac01484050b9e 0x1a6a01dc0670032 0x126c24f819b18c2 0x13c419786331072) (w 0x10140dc8021024a 0x173c034872a8043 0xc6411b8bd0808b 0x18d400f865f1212)) (q (w 0xcbc38c871d03d2 0x7540d885670306 0x8401380450b06 0x130c000803b0312) (w 0xa420285cf001a 0x30400c802b0a1e 0x53a010c0670a92 0x8401c8509013e))) (q (q (w 0x6400684c3005a 0x400489268033 0xaac3d740218986 0x160c284802114f2) (w 0x1e6c0e680c10086 0x640c78bb30542 0x19c00684c3005a 0x30400f86728033)) (q (w 0x1d043af854902f2 0x130c016876d001e 0x1524527877a801f 0x130c02880370182) (w 0x9e006801900ce 0x63c5d980210181 0x19c00684c3004e 0x4c00f865e8043)))) (q (q (q (w 0x14404d855a804f 0x93c2b3402b8986 0x9c01582470ce2 0x173c19b84e700ca) (w 0x1014010803f00ce 0x5e4006802d0052 0x57c009402b8032 0x93c2d640138fbe)) (q (w 0x5e4013801f0ce2 0xfc033800f0026 0xb401480190042 0xac0c483a5001a) (w 0x4e010800d0986 0x101403385cf13d9 0x45c598401f8052 0x62438c8007115e))) (q (q (w 0x4c39f8583003e 0x3c010803f0052 0x34261801900ce 0x87c5498c06800f) (w 0xe40a9850d0ed6 0x130c02885490e8a 0x3dc0b48067001a 0xa400c8021007e)) (q (w 0x10c2c18160801f 0x1c150879b039a 0x130c016800f0182 0xfc03385cf001a) (w 0xa420280190042 0x34261806700fe 0x445fb811a800f 0x440d08022801b))))) (q (q (q (q (w 0x212009c007001f 0x49413d886d1072 0x1c0088bf7008e 0x77c13540198002) (w 0x1c023801905f2 0x298a00cc007001e 0x1402880070722 0x1a5200cc0110032)) (q (w 0x1b1c5fb86bb1146 0x40038047010a 0x7e00880050032 0x440028019026d) (w 0x4c003801f0592 0x1cac21786b0800f 0x2b42cd85cf101e 0x463d40138002))) (q (q (w 0x1ac422e808c8033 0x34200fc0f700c6 0xc5c26a81af0f12 0x12545888b170556) (w 0x6400f853b05ce 0x49400080ad000e 0x203429d86a88033 0x90446340198032)) (q (w 0x3340e0892d079a 0x7e0088005000e 0x64010c1030e55 0x1c009804d0002) (w 0xcc3924013803e 0x43918701037a 0x5ea00cc013003e 0xabc3cb4023855e)))) (q (q (q (w 0x40114027800e 0xaac0cc4023800e 0x9c4a987170f16 0x405680070046) (w 0xd400080ad17ca 0x1c1498011000a 0x1f5c01a87828047 0x640118737101a)) (q (w 0x7c1498011000a 0x332009c0070026 0x1c05981690742 0x440008aa50292) (w 0x286c34a40138026 0x1b1c367845d0d7a 0x254c01a86d08033 0x1b0400880050032))) (q (q (w 0x405686cf08ba 0xe82009c0130d8e 0x5a40598aa50292 0x33400080110026) (w 0x1a5c5884013800e 0xa8a00cc6b30f2e 0x1ac421b82ef04a2 0x2b400c800708ba)) (q (w 0x400c89530002 0x5fc010811d024a 0x140008bf70082 0x6600980470022) (w 0x5a400681490261 0x3600880050002 0x31fa00cc0130032 0x1400c86c717ee)))))) (q (q (q (q (q (w 0x3400080ad0022 0x254152400d8026 0x2440f0892d01f2 0x1c00880010382) (w 0xc040ce82288027 0x2a7a00cc1df0482 0x77c12088dd032e 0x44002801904c6)) (q (w 0x6600380cd001a 0x200422e88cb0331 0xdac0c086fd0c1e 0x90436e806b11ba) (w 0x21418d81df05fe 0x3400380cd0026 0x640008011000a 0x77c40682e48033))) (q (q (w 0x34009874d0e6e 0x8ec00c8011000a 0x1b72009c007019a 0x14471803d03be) (w 0x33400c800d0022 0x12009c013000e 0x3400980110326 0x5f40ec8808800b)) (q (w 0x91c0058057002a 0x70442880070196 0x1402888568017 0x3224056400d8382) (w 0x2ff415040138002 0x4c166879b039a 0x130c016800d0036 0x4e0038005005e)))) (q (q (q (w 0x95440b82950f1d 0x405684c30b36 0x17440038005005e 0x1c0178bb30502) (w 0x4c06080050986 0x130c5d980010506 0x1401780130182 0x3045d98c89000e)) (q (w 0x405684c30026 0x4e0038005005e 0x1200ac9bb0035 0x4e009800f801e) (w 0x1c00080090039 0x540424009800a 0x9400980010012 0x660078007000a))) (q (q (w 0x1394491854113b9 0x98c0e68a930556 0xb4028802f0b56 0x6c008819500b2) (w 0x3c00980250012 0x1c00284c30032 0x400580788027 0x4c104810502f2)) (q (w 0x49c00380148017 0x6600280010026 0x1c2cd8003102d 0x2240008013024e) (w 0xbc14085d10182 0x640058007000a 0xc12a85d08007 0xe00284c30002))))) (q (q (q (q (w 0xc2a4800d0181 0xbc46f80308017 0x14261800700a2 0xc009800b0ef6) (w 0x2832005c0050986 0x2dc27d8225050e 0x1c42ad885507b6 0x3627280b9048e)) (q (w 0x16ac3cd8a93002e 0x5a40288011005e 0x130c00380250026 0x15240608545000a) (w 0xc003800b0526 0x2a4c00680c08033 0x4401785ab1766 0x1c009816900a2))) (q (q (w 0x643bd80050986 0x130c00180250026 0x1c0058293000a 0xc00480148007) (w 0x49c0028007004a 0x152000c0010026 0xbc00b824705fe 0x4c0b480510022)) (q (w 0x3042a28005000e 0x1c01682630a92 0x24740a34009800a 0x2ecc06088e3048e) (w 0x4c0b480510022 0x1dec10980050986 0xc00080590012 0x1401280130986)))) (w 0x3c00281e7000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h61 h64 h79 h84 h86 h90 h95 h109 h115 h119 h120 h123 h124 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u86 (R u82 Z1119 82) 86),(R u45 Z2065 45),Z3551⟩,⟨Z314,Z1341,(R Z2275 u124 124),Z3925⟩,⟨Z548,(R u86 Z1535 86),(R (R (R u115 Z2641 115) u119 119) u123 123),Z4034⟩,⟨Z790,Z1852,Z2965,(R Z4139 u124 124)⟩⟩,⟨⟨(R u65 Z115 65),Z1158,(R u34 Z2132 34),Z3661⟩,⟨Z353,Z1395,Z2341,Z3947⟩,⟨Z607,(R (R Z1654 u95 95) u128 128),Z2736,Z4054⟩,⟨Z822,(R u34 Z1917 34),(R u63 Z3031 63),Z822⟩⟩,⟨⟨Z176,(R u120 (R u86 Z1212 86) 120),(R (R Z2191 u47 47) u171 171),Z3818⟩,⟨(R u1 Z424 1),Z1426,(R u127 (R u111 Z2414 111) 127),(R Z3968 u79 79)⟩,⟨(R u45 Z634 45),(R u98 Z1732 98),(R u120 (R u86 Z2795 86) 120),Z4078⟩,⟨(R u115 Z961 115),(R (R Z1982 u47 47) u167 167),Z3220,(R u115 Z961 115)⟩⟩,⟨⟨Z244,Z1274,Z2231,Z3903⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1499 u95 95) u125 125),(R u111 Z2470 111),Z4011⟩,⟨Z721,(R u34 Z1800 34),Z2915,Z4103⟩,⟨(R u86 Z1052 86),Z2026,Z3375,(R u86 Z1052 86)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1129,(R u45 Z2083 45),Z3582⟩,⟨Z320,(R (R Z1363 u31 31) u155 155),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3931⟩,⟨(R Z564 u79 79),Z1542,Z2647,Z4038⟩,⟨Z794,(R u45 Z1872 45),Z2989,(R Z4149 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3703⟩,⟨Z382,Z1400,Z2345,Z3952⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z4062⟩,⟨(R Z828 u79 79),(R u34 Z1924 34),Z3081,(R Z828 u79 79)⟩⟩,⟨⟨Z194,(R u86 Z1222 86),(R u111 Z2197 111),Z3848⟩,⟨(R u65 Z437 65),Z1447,Z2435,(R Z3973 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2826 63),Z4082⟩,⟨(R u18 Z971 18),(R u111 Z1989 111),(R (R Z3226 u125 125) u128 128),(R u18 Z971 18)⟩⟩,⟨⟨Z275,(R (R Z1283 u81 81) u90 90),Z2240,Z3909⟩,⟨Z518,Z1504,(R Z2511 u51 51),Z4018⟩,⟨Z777,(R u34 Z1812 34),(R (R Z2934 u61 61) u185 185),Z4111⟩,⟨(R u86 Z1059 86),(R u120 Z2043 120),Z3420,(R u86 Z1059 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1142,(R Z2112 u109 109),Z3632⟩,⟨Z333,Z1369,(R u45 Z2331 45),(R Z3938 u124 124)⟩,⟨(R Z588 u140 140),Z1620,Z2701,Z4045⟩,⟨Z814,Z1894,(R (R Z3012 u114 114) u124 124),Z4161⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R u98 Z2160 98),Z3765⟩,⟨Z400,Z1404,Z2370,(R Z3959 u124 124)⟩,⟨Z616,(R u98 (R u65 Z1689 65) 98),(R (R Z2779 u22 22) u56 56),Z4066⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R (R Z3094 u64 64) u188 188),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R u111 Z2214 111),Z3868⟩,⟨(R u65 Z446 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2457 u47 47) u176 176),(R Z3980 u79 79)⟩,⟨(R Z695 u142 142),(R Z1770 u51 51),(R u120 Z2901 120),Z4093⟩,⟨(R u18 Z982 18),(R u111 Z1999 111),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u64 64) u191 191),(R u18 Z982 18)⟩⟩,⟨⟨Z288,(R u18 Z1293 18),Z2250,(R Z3916 u124 124)⟩,⟨Z525,Z1512,(R u34 (R u18 Z2551 18) 34),Z4022⟩,⟨Z781,(R u98 Z1827 98),Z2946,Z4116⟩,⟨Z1069,Z2052,Z3493,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1153 u31 31) u151 151),(R u34 Z2122 34),Z3639⟩,⟨(R Z348 u79 79),(R (R Z1390 u95 95) u123 123),(R u45 Z2336 45),Z3943⟩,⟨Z597,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2721 u61 61) u181 181),Z4050⟩,⟨Z818,(R u34 Z1906 34),(R u63 Z3019 63),Z818⟩⟩,⟨⟨Z149,(R (R Z1205 u22 22) u56 56),Z2170,Z3794⟩,⟨Z404,Z1412,(R Z2376 u109 109),(R Z3964 u79 79)⟩,⟨(R u45 Z622 45),(R u34 Z1719 34),(R u86 Z2788 86),Z4071⟩,⟨Z922,(R u98 Z1950 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1256,Z2226,Z3898⟩,⟨(R Z484 u2 2),(R Z1494 u95 95),(R u111 Z2462 111),Z3993⟩,⟨Z713,(R u115 Z1791 115),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z4099 u124 124)⟩,⟨Z1037,Z2013,Z3325,Z1037⟩⟩,⟨⟨Z305,(R u18 Z1302 18),Z2258,Z3920⟩,⟨Z541,(R u86 Z1528 86),(R u115 Z2623 115),Z4029⟩,⟨Z785,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z4123⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u120 Z2056 120),Z3500,(R u86 (R u82 Z1109 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u86 (R u82 Z1120 82) 86),(R u45 Z2070 45),Z3553⟩,⟨Z315,Z1345,(R u45 Z2281 45),Z3927⟩,⟨Z554,Z1536,(R (R (R u115 Z2642 115) u119 119) u123 123),Z4035⟩,⟨Z791,(R u45 Z1854 45),Z2966,Z4140⟩⟩,⟨⟨(R u65 Z116 65),Z1161,(R u34 Z2137 34),Z3670⟩,⟨(R Z375 u136 136),Z1397,Z2342,Z3948⟩,⟨Z608,(R (R Z1655 u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z4056⟩,⟨Z823,(R u34 Z1918 34),(R u63 Z3037 63),Z823⟩⟩,⟨⟨Z185,Z1216,(R (R Z2193 u47 47) u171 171),Z3823⟩,⟨(R u1 Z426 1),(R (R (R Z1442 u84 84) u90 90) u124 124),(R u127 (R u111 Z2416 111) 127),(R Z3969 u79 79)⟩,⟨(R u45 Z637 45),(R u98 Z1735 98),(R u86 Z2799 86),Z4079⟩,⟨(R u115 Z962 115),(R (R Z1983 u47 47) u167 167),Z3222,(R u115 Z962 115)⟩⟩,⟨⟨Z247,Z1277,Z2233,Z3904⟩,⟨Z512,Z1500,Z2476,(R Z4013 u124 124)⟩,⟨Z722,(R u34 Z1801 34),Z2922,Z4105⟩,⟨(R u86 Z1053 86),Z2029,Z3380,(R u86 Z1053 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1132,Z2088,Z3602⟩,⟨Z329,(R (R Z1364 u31 31) u155 155),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3932⟩,⟨Z565,(R u86 Z1546 86),(R (R Z2670 u51 51) u56 56),Z4039⟩,⟨Z795,Z1875,Z2990,Z4151⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3726⟩,⟨Z384,Z1401,Z2367,Z3953⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z4063 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3087,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u120 (R u86 Z1223 86) 120),(R u111 Z2201 111),Z3849⟩,⟨(R u65 Z440 65),Z1452,Z2446,(R Z3976 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z1746,(R (R Z2829 u51 51) u56 56),Z4085⟩,⟨(R u18 Z972 18),Z1991,(R (R Z3227 u125 125) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1285 u81 81) u90 90),Z2241,Z3910⟩,⟨Z519,Z1506,(R Z2512 u51 51),Z4019⟩,⟨Z778,(R u34 Z1814 34),(R (R Z2935 u61 61) u185 185),(R Z4112 u124 124)⟩,⟨Z1063,(R u120 Z2045 120),Z3488,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1145,(R Z2116 u109 109),Z3633⟩,⟨Z336,Z1370,(R u45 Z2332 45),Z3939⟩,⟨(R Z590 u140 140),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2703,Z4047⟩,⟨Z815,(R Z1900 u109 109),(R (R (R Z3013 u90 90) u114 114) u124 124),(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1188,(R u98 Z2161 98),Z3773⟩,⟨Z401,Z1406,Z2371,Z3960⟩,⟨Z617,(R u98 (R u65 Z1692 65) 98),(R u120 Z2781 120),Z4067⟩,⟨(R u18 Z891 18),(R u98 Z1942 98),(R (R Z3096 u64 64) u188 188),(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1236,(R Z2220 u123 123),Z3895⟩,⟨(R u65 Z449 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3981⟩,⟨Z701,(R u115 Z1778 115),(R u120 Z2904 120),Z4094⟩,⟨(R u18 Z984 18),(R u111 Z2002 111),Z3317,(R u18 Z984 18)⟩⟩,⟨⟨(R u86 Z293 86),(R u18 Z1296 18),Z2253,Z3917⟩,⟨Z529,Z1513,(R u34 (R u18 Z2557 18) 34),Z4023⟩,⟨Z782,(R u98 Z1828 98),Z2947,Z4119⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u120 Z2053 120),Z3495,(R u86 (R u82 Z1103 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1154 u31 31) u151 151),(R u34 Z2125 34),Z3641⟩,⟨(R Z350 u79 79),(R (R Z1392 u95 95) u123 123),(R u45 Z2337 45),Z3944⟩,⟨Z603,Z1644,(R (R Z2722 u61 61) u181 181),Z4051⟩,⟨Z819,(R u34 Z1910 34),(R u63 Z3024 63),Z819⟩⟩,⟨⟨Z159,(R (R Z1208 u22 22) u56 56),Z2173,Z3799⟩,⟨Z405,Z1413,(R Z2377 u109 109),(R Z3965 u79 79)⟩,⟨(R u45 Z628 45),(R u34 (R Z1729 u2 2) 34),(R u86 Z2789 86),Z4074⟩,⟨Z934,Z1958,(R (R (R Z3199 u61 61) u64 64) u190 190),Z934⟩⟩,⟨⟨(R u65 Z237 65),Z1259,Z2228,Z3900⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),(R u111 Z2463 111),Z3995⟩,⟨Z718,(R u115 Z1792 115),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4100 u124 124)⟩,⟨Z1038,Z2016,Z3327,Z1038⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2262,Z3922⟩,⟨Z542,Z1529,(R u115 Z2624 115),Z4031⟩,⟨Z786,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4133⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u120 Z2057 120),Z3517,(R u86 (R u82 Z1113 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u86 (R u82 Z1121 82) 86),(R u45 Z2076 45),Z3559⟩,⟨Z317,Z1350,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3928⟩,⟨Z558,(R u86 Z1540 86),(R (R (R u115 Z2645 115) u119 119) u123 123),Z4036⟩,⟨Z792,(R u45 Z1866 45),Z2977,Z4143⟩⟩,⟨⟨(R u65 Z117 65),Z1167,(R u98 Z2145 98),Z3690⟩,⟨(R Z377 u136 136),Z1398,Z2343,Z3949⟩,⟨Z610,(R (R Z1656 u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z4057⟩,⟨(R Z825 u79 79),(R u34 Z1922 34),Z3074,(R Z825 u79 79)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u120 Z1217 120),(R (R Z2195 u47 47) u171 171),Z3824⟩,⟨(R Z429 u137 137),(R (R (R Z1444 u84 84) u90 90) u124 124),(R u127 (R u111 Z2425 111) 127),(R Z3970 u79 79)⟩,⟨Z650,(R u98 Z1736 98),(R u63 Z2820 63),Z4080⟩,⟨(R u115 Z963 115),(R (R Z1984 u47 47) u167 167),(R (R Z3224 u125 125) u128 128),(R u115 Z963 115)⟩⟩,⟨⟨Z249,Z1280,Z2235,Z3906⟩,⟨Z513,Z1501,(R Z2487 u128 128),Z4015⟩,⟨Z723,(R u34 Z1810 34),Z2928,Z4106⟩,⟨(R u86 Z1057 86),(R Z2034 u56 56),Z3412,(R u86 Z1057 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1133,Z2093,Z3604⟩,⟨Z330,(R (R Z1366 u31 31) u155 155),Z2329,Z3935⟩,⟨Z581,Z1606,(R u120 (R u115 Z2679 115) 120),Z4041⟩,⟨Z796,Z1881,Z2991,Z4159⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3729⟩,⟨Z388,Z1402,Z2368,Z3956⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),Z2761,Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R (R Z3092 u64 64) u188 188),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z218 u133 133),(R u120 (R u86 Z1224 86) 120),(R u111 Z2207 111),Z3854⟩,⟨(R u65 Z441 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2448,(R Z3978 u79 79)⟩,⟨Z671,Z1751,(R u120 Z2897 120),Z4086⟩,⟨(R u18 Z973 18),(R u111 Z1993 111),(R Z3229 u128 128),(R u18 Z973 18)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1286 u81 81) u90 90),Z2242,Z3913⟩,⟨Z522,Z1507,(R u115 Z2525 115),Z4020⟩,⟨Z779,(R u34 Z1815 34),(R (R Z2937 u61 61) u185 185),Z4113⟩,⟨Z1064,(R u120 Z2047 120),Z3489,Z1064⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1150 u31 31) u151 151),Z2117,Z3635⟩,⟨Z342,Z1375,(R u45 Z2333 45),(R Z3940 u79 79)⟩,⟨Z592,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2710,(R Z4048 u124 124)⟩,⟨Z816,(R Z1903 u109 109),(R (R (R Z3015 u90 90) u114 114) u124 124),Z4166⟩⟩,⟨⟨Z139,Z1190,(R u98 Z2163 98),Z3774⟩,⟨Z402,Z1407,Z2374,(R Z3961 u79 79)⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),(R u120 Z2782 120),Z4068⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1948 98),Z3177,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u65 Z231 65),Z1247,Z2223,Z3896⟩,⟨(R u65 Z450 65),Z1478,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3983⟩,⟨Z704,(R u115 Z1780 115),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4097⟩,⟨(R u18 Z985 18),(R Z2007 u119 119),Z3318,(R u18 Z985 18)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2254,Z3918⟩,⟨Z530,Z1516,(R u34 (R u18 Z2560 18) 34),Z4025⟩,⟨Z783,(R u98 Z1836 98),Z2948,Z4121⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u120 Z2054 120),Z3496,(R u86 (R u82 Z1107 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1155 u31 31) u151 151),(R u34 Z2126 34),Z3642⟩,⟨(R Z351 u79 79),(R (R Z1393 u95 95) u123 123),(R u45 Z2338 45),Z3945⟩,⟨Z604,Z1649,(R (R Z2724 u61 61) u181 181),Z4052⟩,⟨Z820,(R u34 Z1912 34),(R u63 Z3025 63),Z820⟩⟩,⟨⟨(R Z165 u2 2),(R u86 Z1210 86),Z2178,Z3813⟩,⟨Z406,Z1414,(R Z2378 u109 109),(R Z3966 u79 79)⟩,⟨(R u45 Z631 45),(R u98 Z1730 98),(R u120 Z2793 120),Z4076⟩,⟨(R Z941 u51 51),Z1961,(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z238 65),Z1260,Z2229,Z3901⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R u111 Z2465 111),Z3999⟩,⟨Z719,Z1794,(R (R u120 Z2911 120) u128 128),Z4101⟩,⟨(R Z1048 u22 22),Z2018,Z3328,(R Z1048 u22 22)⟩⟩,⟨⟨Z309,(R u18 Z1305 18),Z2267,Z3923⟩,⟨Z546,Z1530,(R u115 Z2630 115),(R Z4032 u124 124)⟩,⟨Z787,(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z4136⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2059,Z3525,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 Z1126 86),(R u45 Z2077 45),Z3561⟩,⟨Z318,(R (R Z1362 u31 31) u155 155),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3929⟩,⟨(R Z560 u79 79),(R u86 Z1541 86),(R (R (R u115 Z2646 115) u119 119) u123 123),Z4037⟩,⟨Z793,(R u45 Z1867 45),Z2978,Z4147⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3697⟩,⟨(R Z378 u136 136),Z1399,Z2344,Z3950⟩,⟨Z611,(R (R Z1657 u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z4060⟩,⟨(R Z827 u79 79),(R u34 Z1923 34),Z3075,(R Z827 u79 79)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u120 Z1218 120),(R (R Z2196 u47 47) u171 171),Z3847⟩,⟨(R u65 Z434 65),(R (R (R Z1446 u84 84) u90 90) u124 124),(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z3972 u79 79)⟩,⟨Z652,(R u98 Z1739 98),(R u63 Z2821 63),Z4081⟩,⟨(R (R Z964 u81 81) u84 84),(R u111 Z1986 111),(R (R Z3225 u125 125) u128 128),(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R (R Z1282 u81 81) u90 90),Z2236,Z3907⟩,⟨Z517,Z1503,Z2488,Z4017⟩,⟨Z735,(R u34 Z1811 34),(R (R Z2933 u61 61) u185 185),Z4109⟩,⟨(R u86 Z1058 86),(R u120 Z2040 120),Z3417,(R u86 Z1058 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1136,Z2106,Z3613⟩,⟨Z332,(R (R Z1367 u31 31) u155 155),(R u45 Z2330 45),Z3937⟩,⟨(R Z586 u140 140),Z1617,Z2700,Z4042⟩,⟨Z797,Z1888,Z2997,(R Z4160 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u98 Z2158 98),Z3756⟩,⟨Z397,Z1403,Z2369,Z3958⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),(R (R Z2776 u22 22) u56 56),Z4065⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R (R Z3093 u64 64) u188 188),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u120 Z1228 120),(R u111 Z2209 111),Z3866⟩,⟨(R u65 Z443 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R Z3979 u79 79) u124 124)⟩,⟨(R Z694 u142 142),(R Z1769 u51 51),(R u120 Z2898 120),Z4089⟩,⟨(R u18 Z981 18),(R u111 Z1995 111),(R u63 Z3241 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u86 Z287 86),(R u18 Z1290 18),Z2247,Z3915⟩,⟨Z524,Z1510,(R (R Z2539 u81 81) u114 114),Z4021⟩,⟨Z780,(R u98 Z1826 98),(R (R Z2938 u61 61) u185 185),Z4115⟩,⟨Z1065,(R u120 Z2051 120),Z3491,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1151 u31 31) u151 151),(R u34 Z2119 34),Z3637⟩,⟨Z345,(R (R Z1389 u95 95) u123 123),(R u45 Z2335 45),Z3941⟩,⟨Z596,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2716,Z4049⟩,⟨Z817,Z1905,(R (R (R Z3017 u90 90) u114 114) u124 124),(R Z4167 u124 124)⟩⟩,⟨⟨Z146,Z1199,Z2166,Z3793⟩,⟨Z403,Z1411,Z2375,(R Z3963 u79 79)⟩,⟨Z621,(R u98 (R u65 Z1695 65) 98),(R u120 (R u86 Z2783 86) 120),Z4070⟩,⟨Z917,(R u98 Z1949 98),Z3196,Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1248,Z2224,(R Z3897 u79 79)⟩,⟨(R u65 Z452 65),Z1479,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3985⟩,⟨Z706,(R u115 Z1789 115),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4098⟩,⟨Z1023,Z2011,Z3324,Z1023⟩⟩,⟨⟨Z302,(R u18 Z1299 18),Z2256,(R Z3919 u79 79)⟩,⟨Z531,(R Z1525 u22 22),(R u34 (R u18 Z2561 18) 34),Z4026⟩,⟨Z784,(R u98 Z1837 98),Z2958,(R Z4122 u124 124)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2055,Z3498,(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1156,(R u34 Z2131 34),Z3644⟩,⟨(R Z352 u79 79),Z1394,(R u45 Z2339 45),Z3946⟩,⟨Z606,(R Z1653 u95 95),(R (R Z2726 u61 61) u181 181),Z4053⟩,⟨Z821,(R u34 Z1916 34),(R u63 Z3030 63),Z821⟩⟩,⟨⟨Z172,(R u86 Z1211 86),Z2184,Z3816⟩,⟨(R u1 Z414 1),Z1418,(R Z2379 u109 109),(R Z3967 u79 79)⟩,⟨(R u45 Z633 45),(R u98 Z1731 98),(R u120 (R u86 Z2794 86) 120),(R Z4077 u124 124)⟩,⟨Z960,Z1970,(R (R (R Z3201 u61 61) u64 64) u190 190),Z960⟩⟩,⟨⟨(R u65 Z239 65),Z1273,Z2230,Z3902⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1497 u95 95) u125 125),(R u111 Z2466 111),Z4007⟩,⟨Z720,Z1799,Z2912,Z4102⟩,⟨(R u86 Z1051 86),Z2020,Z3353,(R u86 Z1051 86)⟩⟩,⟨⟨Z310,(R u18 Z1306 18),(R Z2270 u124 124),Z3924⟩,⟨Z547,(R u86 Z1534 86),(R u115 Z2636 115),Z4033⟩,⟨Z789,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z4138⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2064,Z3547,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
