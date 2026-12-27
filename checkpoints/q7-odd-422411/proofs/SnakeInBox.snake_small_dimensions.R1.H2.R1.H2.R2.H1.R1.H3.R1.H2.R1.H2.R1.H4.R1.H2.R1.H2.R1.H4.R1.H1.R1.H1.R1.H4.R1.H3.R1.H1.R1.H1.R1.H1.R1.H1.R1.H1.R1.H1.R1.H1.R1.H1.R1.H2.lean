import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2442714 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123158187999296) (lf 141838208024582) (lf 141838208024582)) (lf 130853696225422) (lf 120410819158163) (lf 134706483716275)) (node (lf 5301739535) (lf 170428060852262) (lf 136903762043093) (lf 3260675)) (node (lf 1261056275853246472) (lf 1745101) (lf 123709890863261) (lf 3162443)) (node (lf 1008911880453062808) (lf 15906480269) (lf 66528037642343) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 16174817457) (lf 7852433429) (lf 136905641320661)) (node (lf 114908697043081) (lf 35737953542169) (lf 8265118743802991411352) (lf 3244315)) (node (lf 1946378251) (lf 118211393151111) (lf 778331) (lf 3490139)) (node (lf 127005875314855) (lf 8781650092016033906830) (lf 136904835670185) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 131956428636256) (lf 900812294115631238) (lf 900812294115631238)) (lf 11289920815357093109778) (lf 1540282755446358086) (lf 1693419988130267192)) (node (lf 10403094675) (lf 12550750362) (lf 999920078253867210) (lf 3211569)) (node (lf 120409073868939) (lf 14564335817) (lf 1585320401457315920) (lf 3244397)) (node (lf 11879653513) (lf 123709085573321) (lf 131957301805228) (lf 126454307012636))) (node (node (node (lf 7453250302387237781643) (lf 136355683172466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074931) (lf 53332287348821) (lf 1711436585662906428)) (node (lf 117108525703317) (lf 68723570810909) (lf 53332555702301) (lf 3277117)) (node (lf 990879889489084556) (lf 119860459298954) (lf 1982691) (lf 3187075)) (node (lf 11879686315) (lf 8855446076609906966672) (lf 132507192107185) (lf 136351656640566)))) (node (node (node (node (lf 9799024774) (lf 133053792796736) (lf 9799024774) (lf 9799024774)) (lf 62126769446957) (lf 133605361344659) (lf 134156727894194)) (node (lf 9731956875) (lf 12282380454) (lf 123709622509721) (lf 3350935)) (node (lf 119307280507029) (lf 56630151028807) (lf 9298167940976811344076) (lf 3490127)) (node (lf 1417385) (lf 44535523106831) (lf 66528037642281) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 14295916693) (lf 139104933028053)) (node (lf 6493974569610265067656) (lf 66524816023577) (lf 51133398278219) (lf 3440927)) (node (lf 3959644179) (lf 963883583378350214) (lf 15101321435) (lf 3318163)) (node (lf 127005875298439) (lf 53331750412361) (lf 1117020816129196200) (lf 1245208))) (node (node (node (lf 5033287691) (lf 1884262) (lf 5033287691) (lf 5033287691)) (lf 102816485367955) (lf 122610110881943) (lf 136905574121688)) (node (lf 12013723795) (lf 35738222026797) (lf 999919527894007962) (lf 3359031)) (node (lf 981886983818403978) (lf 14564270217) (lf 123710025179345) (lf 3408241)) (node (lf 1400875) (lf 123709085573265) (lf 1974511) (lf 136349911810076))) (node (node (lf 112709673787531) (lf 4094074901) (lf 66526963769431) (lf 16980541676)) (node (lf 118207768879251) (lf 35738222010417) (lf 123709890978005) (lf 3440961)) (node (lf 157236471218190) (lf 6241787981) (lf 1612345848116297766) (lf 3416479)) (node (lf 15906250925) (lf 50033618231379) (lf 132506789224625) (lf 117660227125306)))) (node (node (node (node (lf 2617368583) (lf 119860592590926) (lf 2617368583) (lf 2617368583)) (lf 11216124826914660876304) (lf 1089990970819895442) (lf 68727597867123)) (node (lf 13892722831) (lf 35737953558581) (lf 136904298930389) (lf 3547567)) (node (lf 720660063086346376) (lf 12027664488512367419398) (lf 9298154428528259072156) (lf 3359063)) (node (lf 1368103) (lf 12322848423588720590862) (lf 132506789404873) (lf 133050571571216))) (node (node (node (lf 84122371432583) (lf 126458467762266) (lf 84122371432583) (lf 84122371432583)) (lf 8855301943827363070096) (lf 16443482325) (lf 1117027414004367540)) (node (lf 7674638256168252850312) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 3178789)) (node (lf 6107389979) (lf 5436416071) (lf 14967070927) (lf 3490145)) (node (lf 3825541159) (lf 62128917192781) (lf 68727060930605) (lf 138548666662936))) (node (node (node (lf 11476770955) (lf 138553901154406) (lf 11476770955) (lf 11476770955)) (lf 133603213631667) (lf 118211661586583) (lf 16712007896)) (node (lf 14161436819) (lf 33539064438813) (lf 68725987057755) (lf 3178809)) (node (lf 10478164998020038606868) (lf 50033081294923) (lf 8302034753247350751392) (lf 3391859)) (node (lf 102815948431499) (lf 132505178579089) (lf 1974385) (lf 113261912113206))) (node (node (lf 112710479126669) (lf 16443154611) (lf 66526426882073) (lf 3129438)) (node (lf 118209782145171) (lf 175926222979120) (lf 139103053766869) (lf 3547567)) (node (lf 123705863938201) (lf 14832738507) (lf 128108608413863) (lf 3441023)) (node (lf 11879669903) (lf 50033618214931) (lf 1085498367919390896) (lf 1523770)))) (node (node (node (node (lf 10134560903) (lf 131955220676686) (lf 10134560903) (lf 10134560903)) (lf 12953460905) (lf 6241820755) (lf 68727597867061)) (node (lf 10035389090457605750792) (lf 35737953558553) (lf 123709622395033) (lf 3457297)) (node (lf 972865490711134344) (lf 113812943986823) (lf 6510338127) (lf 3178841)) (node (lf 12282306727) (lf 8191291231262545068174) (lf 128108608430249) (lf 100065759117336))) (node (node (node (lf 110511187370119) (lf 136354072559706) (lf 110511187370119) (lf 110511187370119)) (lf 63225878454323) (lf 1761367) (lf 66528306077785)) (node (lf 3422773267) (lf 102816351084699) (lf 121510733439179) (lf 3309861)) (node (lf 102814874558603) (lf 14027399367) (lf 53332555800657) (lf 3342691)) (node (lf 7046897705) (lf 101553901283135817486237712) (lf 139104396091565) (lf 113260167282716))) (node (node (node (lf 13624270987) (lf 2064508) (lf 13624270987) (lf 13624270987)) (lf 1089971177462849682) (lf 972895731106496662) (lf 68727329366077)) (node (lf 86321931657363) (lf 68723839311925) (lf 68725718605853) (lf 3359035)) (node (lf 121506572181645) (lf 113813212455051) (lf 1013430876934635680) (lf 3252619)) (node (lf 3288703019) (lf 132506252353681) (lf 1657386792527921232) (lf 126456051843126))) (node (node (lf 918828892453707914) (lf 31339772796967) (lf 53332287234073) (lf 3187075)) (node (lf 963870386017198226) (lf 12953452704) (lf 139103053766813) (lf 3293509)) (node (lf 106113677861009) (lf 15906513101) (lf 8781695141208057757862) (lf 83572547584016)) (node (lf 16040419495) (lf 12470512453668838203410) (lf 1666395641519816786) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 130853293572238) (lf 133605361377491) (lf 134706483585203)) (node (lf 5301723147) (lf 170427993702438) (lf 119311441764505) (lf 3285391)) (node (lf 1261056277933662228) (lf 14228750536) (lf 139103322218653) (lf 3342667)) (node (lf 1008911880453062800) (lf 8707854109071898132620) (lf 66527500755017) (lf 113259361976336))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 16174686353) (lf 14564368595) (lf 136905641320629)) (node (lf 97317584773257) (lf 66524816023605) (lf 9150562459341049888920) (lf 3391773)) (node (lf 3959660571) (lf 127007486173319) (lf 6376054863) (lf 3539291)) (node (lf 12282290311) (lf 1712209) (lf 1117024664621465800) (lf 119856968712216))) (node (node (node (lf 900812294652502150) (lf 133055940280416) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619602099) (lf 122610110882003) (lf 1693419988130136120)) (node (lf 12013707411) (lf 102816283967642) (lf 999920078253867162) (lf 3162419)) (node (lf 837755303000948874) (lf 15638077641) (lf 123710025212121) (lf 3309933)) (node (lf 15637815465) (lf 132505178595529) (lf 138554371571884) (lf 1277980))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 4094107701) (lf 66526426882133) (lf 1711436585126035516)) (node (lf 954862087250813074) (lf 68723570745373) (lf 68725987057693) (lf 3350935)) (node (lf 990878240020267148) (lf 119860593516682) (lf 1892455) (lf 3219847)) (node (lf 11611234445) (lf 8855446076609906933904) (lf 132507192074417) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 1089990970954121427) (lf 134156727763122)) (node (lf 113809185431691) (lf 12282380438) (lf 136903762043081) (lf 3449251)) (node (lf 119307817394327) (lf 56629748359175) (lf 8265136760400524181660) (lf 3211601)) (node (lf 1482921) (lf 43435743043599) (lf 13282160193960348811304) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607913) (lf 14832836821) (lf 139104933028021)) (node (lf 7674566190327676371080) (lf 94300641436780481642561560) (lf 51133398278171) (lf 3473695)) (node (lf 6107127827) (lf 1035941177416278150) (lf 15101321431) (lf 3375457)) (node (lf 1035927981128999046) (lf 62128917192783) (lf 1117024664621220008) (lf 131951596797976))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 133603213615283) (lf 119311441649815) (lf 16712106216)) (node (lf 14161207443) (lf 35738222026781) (lf 1810525) (lf 3424567)) (node (lf 981886983751221386) (lf 15638012041) (lf 123710025179297) (lf 3457393)) (node (lf 163830185680906) (lf 132505178595473) (lf 16040911055) (lf 138548935098396))) (node (node (lf 95118293049483) (lf 7852236853) (lf 53332287348761) (lf 16980541660)) (node (lf 100615582834823) (lf 1441187618913452080) (lf 123709890977997) (lf 3473729)) (node (lf 19193905166) (lf 7315529805) (lf 1612345848116068390) (lf 3359103)) (node (lf 15906218125) (lf 63227757764691) (lf 1085498367919587536) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 123159127523406) (lf 4764852231) (lf 4764852231)) (lf 12953460909) (lf 1089990970954113170) (lf 66528306159701)) (node (lf 13892706443) (lf 31339772813337) (lf 123709622493337) (lf 3383707)) (node (lf 7969714099905612644488) (lf 12027736546106405347334) (lf 9298167940976408625308) (lf 3424599)) (node (lf 56628540153895) (lf 114912858300615) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 92918464454791) (lf 1785946) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 14832803989) (lf 1135041812513849524)) (node (lf 7674638256168252833928) (lf 1414163272303001626) (lf 12765570287955624935450) (lf 3195173)) (node (lf 85232590957988797898440714) (lf 5973286983) (lf 14967038159) (lf 3514795)) (node (lf 3825606697) (lf 53331750395921) (lf 1639371844329504812) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 1966192) (lf 13624254603) (lf 13624254603)) (lf 133602945163411) (lf 122609976533143) (lf 136905574121688)) (node (lf 1220629) (lf 68723570860077) (lf 53332555816989) (lf 3211577)) (node (lf 88521223397525) (lf 50033081278475) (lf 1013431976714764448) (lf 3424627)) (node (lf 12550758539) (lf 132506252353737) (lf 62129722695729) (lf 117659958689846))) (node (node (lf 112711552868493) (lf 16443154581) (lf 66526963769429) (lf 1958111)) (node (lf 118209782145159) (lf 1581232) (lf 121510733455517) (lf 3178821)) (node (lf 106113677893777) (lf 15906480331) (lf 127008828350631) (lf 3473791)) (node (lf 16040468651) (lf 63227757748243) (lf 1085498367650955440) (lf 131953878499386)))) (node (node (node (node (lf 11208302727) (lf 133054732320846) (lf 11208302727) (lf 11208302727)) (lf 11879653521) (lf 6241853525) (lf 13724918087124272185396)) (node (lf 88520417992841) (lf 66524816023607) (lf 136904298930329) (lf 3277077)) (node (lf 972865490711117960) (lf 127008023060679) (lf 794719) (lf 3211609)) (node (lf 11342766215) (lf 8781587041621250719886) (lf 136905372803273) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 138553095848026) (lf 92919001391241) (lf 92919001391241)) (lf 32439284424723) (lf 12617996333166656897094) (lf 66528305946681)) (node (lf 5570256915) (lf 102816283967642) (lf 121510733439131) (lf 3326245)) (node (lf 120407060603019) (lf 14564270279) (lf 12986944728738600517712) (lf 3424615)) (node (lf 11879653543) (lf 123709085573325) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 133057014022256) (lf 11476885643) (lf 11476885643)) (lf 1089973376486105234) (lf 999917878962077846) (lf 68727329235005)) (node (lf 99516071190675) (lf 35738221912093) (lf 68725987057749) (lf 3391803)) (node (lf 720662262378037388) (lf 120410282221707) (lf 23757373539) (lf 3375481)) (node (lf 4094042157) (lf 8855446076609906966728) (lf 1657386792527921200) (lf 1490998))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 66526963769369) (lf 3195139)) (node (lf 963870386017198214) (lf 178126521466952) (lf 139103322218709) (lf 3342661)) (node (lf 123705863905425) (lf 14027432077) (lf 1071984270166769830) (lf 85771570872336)) (node (lf 96768433111182) (lf 120410953392339) (lf 1666395641519816754) (lf 113262583201856))))) (node (node (node (node (node (lf 1204359) (lf 1572928) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 120410953375891) (lf 133605898215603)) (node (lf 5301723143) (lf 100617327796375) (lf 123709622509769) (lf 3293443)) (node (lf 1261056277933662216) (lf 1630279) (lf 139103053717661) (lf 3359055)) (node (lf 1008911880453030032) (lf 1695823) (lf 66527500754985) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 132504104607917) (lf 14832804051) (lf 139104664576213)) (node (lf 114910844559497) (lf 35737953443865) (lf 9150593986187708924056) (lf 3359007)) (node (lf 6107144219) (lf 127008023044231) (lf 778327) (lf 3244381)) (node (lf 15503646887) (lf 53331750412365) (lf 1117024664621465768) (lf 123155503644696))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 100617462112403) (lf 119311441748119) (lf 1693419987324829752)) (node (lf 14161191059) (lf 102816283967642) (lf 999920078253801626) (lf 3277107)) (node (lf 981870491076804746) (lf 14027399305) (lf 123710025212113) (lf 3285391)) (node (lf 15637749897) (lf 114912858284177) (lf 16175194343) (lf 131951865233436))) (node (node (lf 86321394720907) (lf 3825639445) (lf 48934106603545) (lf 139104664527069)) (node (lf 954862087519248530) (lf 95509714816837451367415836) (lf 105180088500219139439820828) (lf 3375425)) (node (lf 990879889489035404) (lf 1679437) (lf 57731273482279) (lf 3375485)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 132507057856689) (lf 105565599039546)))) (node (node (node (node (lf 1006706695) (lf 138551351017536) (lf 1006706695) (lf 1006706695)) (lf 62126769446953) (lf 981902380739747986) (lf 133605831098546)) (node (lf 9731956871) (lf 12282282134) (lf 119311441666201) (lf 3482023)) (node (lf 119307817394325) (lf 56630687948871) (lf 9298167940976811344028) (lf 3293523)) (node (lf 1482925) (lf 12322848423588720623686) (lf 13282196222757367775272) (lf 1179664))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 16443449557) (lf 136905641074869)) (node (lf 7674638247921714299016) (lf 1531963) (lf 51133398212635) (lf 3490079)) (node (lf 3959644171) (lf 1035945575462789254) (lf 15101321423) (lf 3408225)) (node (lf 1384489) (lf 53331750412305) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 5033517067) (lf 133056342933606) (lf 5033517067) (lf 5033517067)) (lf 133602810945683) (lf 122609976631495) (lf 16712106200)) (node (lf 12013756563) (lf 68723839311931) (lf 53332555817045) (lf 3506487)) (node (lf 1286173) (lf 8560262142083443769480) (lf 123710025113761) (lf 3482023)) (node (lf 12550774955) (lf 132506252353741) (lf 1958119) (lf 102266795671606))) (node (node (lf 112711552835723) (lf 7852171285) (lf 66526426882121) (lf 16980476124)) (node (lf 118207768879239) (lf 175926223011896) (lf 139103322218715) (lf 3506497)) (node (lf 88521223381137) (lf 7315628109) (lf 128108608643271) (lf 3383707)) (node (lf 1062946280693907596) (lf 63228026200147) (lf 1085498367919587504) (lf 123157785346106)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 1744981) (lf 66528306159669)) (node (lf 13892706439) (lf 66524279136309) (lf 136903762026649) (lf 3211529)) (node (lf 972865490711134356) (lf 118211393167559) (lf 6510338139) (lf 3490135)) (node (lf 56628540137479) (lf 122609439662223) (lf 136904835915977) (lf 138548129792016))) (node (node (node (lf 110510650499207) (lf 131956025983066) (lf 110510650499207) (lf 110510650499207)) (lf 32439284441139) (lf 16443416725) (lf 1135043461982617780)) (node (lf 1204243) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 3227941)) (node (lf 102814874558611) (lf 7047028807) (lf 1008928926708973774) (lf 3539297)) (node (lf 3288670217) (lf 62128917192777) (lf 1639378441399271468) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 1982578) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 999917878962176198) (lf 2072701)) (node (lf 10182981059645284720658) (lf 68723570860061) (lf 68725718605909) (lf 3309881)) (node (lf 121506840682651) (lf 1486237360156401674) (lf 1013431976714698912) (lf 3309941)) (node (lf 102266125508746) (lf 123709085524113) (lf 62129722499121) (lf 119858981978166))) (node (node (lf 112711552966797) (lf 134152566751380) (lf 53332287332377) (lf 1949918)) (node (lf 819738705199775878) (lf 1581216) (lf 139103053766861) (lf 3195205)) (node (lf 123705863938193) (lf 13758980237) (lf 1071984270166999238) (lf 3506559)) (node (lf 11879637135) (lf 63228026183699) (lf 1990771) (lf 133053390143546)))) (node (node (node (node (lf 13355786375) (lf 136353267253326) (lf 13355786375) (lf 13355786375)) (lf 16174686377) (lf 7852466261) (lf 13724936101522781667380)) (node (lf 114908697059465) (lf 66524279136297) (lf 136903761928345) (lf 3326229)) (node (lf 1269787) (lf 118210990497927) (lf 6376087639) (lf 3359067)) (node (lf 15503532199) (lf 8781650092566125297806) (lf 136905372803241) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 63225878470707) (lf 1540282755513507922) (lf 66527500640313)) (node (lf 5570453523) (lf 12550815914) (lf 122610245066955) (lf 3309863)) (node (lf 120409073885339) (lf 15638012103) (lf 1585320401457348696) (lf 3211625)) (node (lf 11342766217) (lf 132505178595533) (lf 139104127393965) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 136355548954736) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 999917328870719638) (lf 1711436585663037532)) (node (lf 99516339626131) (lf 68723839311917) (lf 53332555767837) (lf 3506491)) (node (lf 8117288054694580748428) (lf 120410416439435) (lf 23757471843) (lf 3424633)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 1657386792527724592) (lf 131953610063926))) (node (node (lf 1140973579) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3219847)) (node (lf 963870385950048390) (lf 1679561) (lf 123709890928797) (lf 3211591)) (node (lf 123708011454617) (lf 15906611405) (lf 1071983720075411622) (lf 100065222246416)) (node (lf 130853696258214) (lf 133605092925651) (lf 1666395641519685682) (lf 117660629778496))))) (node (node (node (node (node (lf 1204363) (lf 131954281152576) (lf 1204363) (lf 1204363)) (lf 35737416605713) (lf 133605092909203) (lf 134156727894226)) (node (lf 9961593089371192508422) (lf 100617260679318) (lf 136904298930391) (lf 3326211)) (node (lf 84122774184073) (lf 47834058006599) (lf 139103053652125) (lf 3457359)) (node (lf 160532187676712) (lf 44535523139599) (lf 66528037642313) (lf 119856431841296))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 16443416787) (lf 139104664576181)) (node (lf 114910844690577) (lf 66524816023593) (lf 1794139) (lf 3408159)) (node (lf 50031738724379) (lf 1035945575865450695) (lf 778319) (lf 3342685)) (node (lf 15503515783) (lf 62127843434573) (lf 1080992019110232232) (lf 126454038577176))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (lf 133602945179827) (lf 122610110881991) (lf 136905641238745)) (node (lf 10403111059) (lf 35738222026805) (lf 990912328639266970) (lf 3309875)) (node (lf 981886983818403986) (lf 15638143177) (lf 123710025212065) (lf 3375473)) (node (lf 1044931881915957384) (lf 132506252353743) (lf 16175194319) (lf 133051376877596))) (node (node (lf 95117487743115) (lf 7852204085) (lf 53332287348809) (lf 139104597410012)) (node (lf 100615582834835) (lf 1581121) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 19193905178) (lf 6241755211) (lf 1612345848116297798) (lf 3391869)) (node (lf 11879686285) (lf 1728595) (lf 132507057660081) (lf 113262180548666)))) (node (node (node (node (lf 4764803079) (lf 117661569302606) (lf 4764803079) (lf 4764803079)) (lf 62126769446929) (lf 1089988771796639890) (lf 2007157)) (node (lf 113809185431687) (lf 100617260679318) (lf 136903762043033) (lf 3514795)) (node (lf 119307280490633) (lf 47834057990151) (lf 9298167940976811278492) (lf 3342675)) (node (lf 12081004712) (lf 12322848423588720623630) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 9740205152083120300038) (lf 123159932829786) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132504104607889) (lf 14564368533) (lf 139104664330421)) (node (lf 7674638256168252850316) (lf 33539064487963) (lf 12765570287955625001034) (lf 3522847)) (node (lf 6107127819) (lf 1646665) (lf 14967070935) (lf 3440993)) (node (lf 3288670247) (lf 62127843434513) (lf 68727060930637) (lf 136349643374616))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (lf 102816619585683) (lf 122609976631447) (lf 136905574121688)) (node (lf 14161240211) (lf 33539064504349) (lf 53332555817037) (lf 3522871)) (node (lf 10478164980977407000588) (lf 1663051) (lf 1013431976714764496) (lf 3506545)) (node (lf 11611234443) (lf 123709085556881) (lf 1958095) (lf 105565330604086))) (node (node (lf 95118293082253) (lf 12148170901) (lf 48934106505241) (lf 139104597410012)) (node (lf 118209782161559) (lf 175926223011888) (lf 123709890977949) (lf 3522881)) (node (lf 106113677893785) (lf 14027432139) (lf 128108608643239) (lf 3408255)) (node (lf 11879669927) (lf 63228026216531) (lf 8892402629997261095088) (lf 126456320278586)))) (node (node (node (node (lf 9597689991) (lf 1687630) (lf 9597689991) (lf 9597689991)) (lf 16174686381) (lf 5973385299) (lf 68727597867093)) (node (lf 927820697673220230) (lf 35737953558569) (lf 136904298930377) (lf 3244303)) (node (lf 972861642219094152) (lf 127007486189767) (lf 6510338135) (lf 3539287)) (node (lf 1324114368224616454) (lf 8781650092566125297862) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 133055537627226) (lf 92919001325703) (lf 92919001325703)) (lf 63225610018867) (lf 9003002018649834406036) (lf 2039929)) (node (lf 1812111379) (lf 1414162721943142426) (lf 122610379350227) (lf 3260709)) (node (lf 120407060603027) (lf 5973352521) (lf 1843297) (lf 3162467)) (node (lf 7046832169) (lf 62128917192721) (lf 139104396091597) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 2031736) (lf 11476787339) (lf 11476787339)) (lf 837769598330101906) (lf 999917878962176150) (lf 68727329366109)) (node (lf 10182981059645553156114) (lf 35738221977629) (lf 68725718605901) (lf 3326265)) (node (lf 121506572230805) (lf 120410416455883) (lf 1013431976446263456) (lf 3342709)) (node (lf 1417261) (lf 132505178546321) (lf 62129454063665) (lf 123157516910646))) (node (node (lf 918828891648401546) (lf 1499191) (lf 66526963769417) (lf 3162371)) (node (lf 963853893275631750) (lf 12953452704) (lf 121510733389981) (lf 3227973)) (node (lf 123708011454621) (lf 14832771277) (lf 1071984270166999206) (lf 3539327)) (node (lf 16040468647) (lf 12470404365078758055954) (lf 64329148424243) (lf 136351925076026)))) (node (node (node (node (lf 10134610055) (lf 138552290541646) (lf 10134610055) (lf 10134610055)) (lf 12953460881) (lf 7852499029) (lf 139104933028083)) (node (lf 114909770817679) (lf 66524279136281) (lf 9150593986187843240136) (lf 3490073)) (node (lf 1946378259) (lf 127008023109831) (lf 6376087631) (lf 3391835)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 132506789159081) (lf 113259898847256))) (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 63225610002451) (lf 1540282755513507910) (lf 1693419988130267224)) (node (lf 10134659219) (lf 12550815898) (lf 122610245066907) (lf 3162411)) (node (lf 120409073868947) (lf 13490512009) (lf 1585320401457348688) (lf 3342697)) (node (lf 15637749927) (lf 114912858316945) (lf 138554573168812) (lf 123155772080156))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 1777753) (lf 1711436585663037500)) (node (lf 99516339658901) (lf 68723839311901) (lf 68725987057741) (lf 3522875)) (node (lf 990879889489084564) (lf 113263389532298) (lf 1884387) (lf 3449251)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 1657386792259289136) (lf 133053121708086))) (node (node (lf 1140973575) (lf 170428060852274) (lf 123709622509781) (lf 3227907)) (node (lf 1253401) (lf 1745097) (lf 139103322218701) (lf 3342663)) (node (lf 123708011454609) (lf 14832738445) (lf 1908841) (lf 102264245534736)) (node (lf 130853696258190) (lf 133605361361107) (lf 134706483716307) (lf 119859653066816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21961d585190719 0xe72433c3410605 0x1a92434c3a10672 0x21b6372886b8eda) (w 0x11ec3d3486f82ce 0x1b92439c58110e3 0x21b417748758eda 0x210423d87aa90ef)) (q (w 0x4c40b3487990ba 0x20e43fb851510f7 0x1bbe34886ee90fb 0x21c642788711079) (w 0x1ab4178868f0dd9 0x220608e82be90ff 0x1ba4441c75f0eb9 0x221e09887ec910b))) (q (q (w 0x1cba444c48d0605 0x1d763ae888b8ebe 0x223e321888d8a82 0x18fa448c51b0a81) (w 0x4c43f748938b02 0x21ac39548959062 0x1a4c3b58670912f 0x226e3b6875a9133)) (q (w 0x1daa44ec76d0e55 0x2286395889f8eda 0x22962a088a38ce2 0x1e2a36cc76d0db1) (w 0x1d6a453c84b076e 0x22a6338889f913e 0x16aa44dc89b0d91 0x6fc2d548ab8686)))) (q (q (q (w 0x22be00f839e915b 0x219a458c0590011 0x22ce1cf886786de 0xc0a45ac2fd06c1) (w 0x2245bc3bf078a 0x1a4435748b980ba 0x1bdc3ac87409177 0xa322dac2fb0b6a)) (q (w 0x22fe07588bd8346 0xaf2460c11d0581 0x134c3e248c384a2 0x1dd433848c5906a) (w 0x19c43488776918f 0x145c43d46af8d5e 0x232e16587c49193 0xa2a466c305073d))) (q (q (w 0xedc2a048cf81ce 0x234e076845a91a3 0xe8246ac13102d1 0x18f42ef48b39166) (w 0x1cac3a382f10a82 0x954004463d8dca 0x23661e4839e91af 0x9f2361c7610d85)) (q (w 0x15c42d448db8536 0x79433448dd867a 0x1b6636c86e491bf 0x238634186b7030d) (w 0x238e0b781711001 0x1554472c42310cd 0x14a426284c30aa6 0x1c943ac86f691cf))))) (q (q (q (q (w 0x72a272c4e505f6 0x19420e5c6790d7e 0x187c30546bf891e 0xbbc436816a91d3) (w 0x23b60e9800891d7 0x23be15f82c1049e 0x23c63b387690e59 0x1cc2349c6930ec9)) (q (w 0x23d637688f38e66 0x1d3438348f78a7e 0x23e61e985568e0f 0x1b2a384c7330e11) (w 0x1a4c352468b8d16 0x1a9644b853e8d27 0x1b2e09b813b0011 0x23ee09a81390011))) (q (q (w 0x1cac47ec76d0e39 0x1b6e3b486da91ff 0x240647d86cb0fd5 0x72e0c381cb0d61) (w 0x1aec17d86890df5 0x13ec1e083029207 0x24162a9855709fe 0x19c2483c31f072d)) (q (w 0xeec2aa47718ee2 0x1264249830309fe 0xc0a482c52d120a 0x1312484c4ff09f6) (w 0x2222485c4f506ae 0x100c22a48898906 0x5240038146921b 0x5262e787fa828f)))) (q (q (q (w 0x124c487c3bb0605 0x24462a985550932 0x1b94364c76d0d91 0x245611982b29227) (w 0x1ab4140868f0d99 0x245e3af87128d9b 0x246e21f89198d52 0x1d6c388c76d0e21)) (q (w 0x247e34586a8923b 0xc0a490c21305ed 0x11a43f0492389ea 0x1caa3e9c7d70fa6) (w 0x1da43b349258e22 0x1ab634786ac924f 0x2112494c48f0c99 0x24ae3eb88010536))) (q (q (w 0x61c36987630d65 0x1a3c398853e8da7 0x24b6109818e8d1f 0x1adc12086830d89) (w 0x1ade37982fa8d07 0x1a260c386890d75 0x131235dc0550405 0x187c32646c586ba)) (q (w 0x24b610c892c925f 0x1acc0c3493185e6 0x1b4c155467d8cfa 0xafc02d82bc8d67) (w 0x24ce47a82ee8da7 0x19d249ac37106bd 0x88417949378b9e 0x24ee30f86089273)))))) (q (q (q (q (q (w 0x2249ec05b0011 0x14b433a493f849e 0x250e0d282009283 0x1c16395876d0e09) (w 0x217a3b6c7690e3d 0x187c32449458442 0x252638386aa928f 0x15ea4a5c199031d)) (q (w 0x23724a6c19d0b26 0x5f417a48dd837e 0x254648d816a929f 0x80a4a9c35d0981) (w 0xb2c3e54955834a 0x21d43b54957859a 0xb7c4acc67105de 0x25762c0856a92b7))) (q (q (w 0xb0243fc87f02d5 0x1aee33981d30d76 0x304219815701c9 0x258628d883e92bf) (w 0x20ba4b1c26f01c9 0x7fa4b2c7bf024a 0xd0c2d4496783a6 0x1f024b4c5f10bda)) (q (w 0x1dd24b5c7ef0246 0x1abc0b547758e66 0x25be12182bc92db 0x25c6073824f0515) (w 0x25ce1a083470be5 0xe841a0836f07c9 0x1a343a54975873e 0x211c26c882e92ef)))) (q (q (q (w 0xc041f249798f7e 0x33412c497b85fe 0x1d4a4bec2bd0582 0xdbc1b047538ebe) (w 0x14402b80a892ff 0x17b41bc85c29303 0x16a42f949838be6 0x170c17e8379130b)) (q (w 0x24d4264498792d2 0x1d6c32249358986 0x262e37282ec9313 0x19da36cc6d90565) (w 0x4358898d8ec2 0x11ec321498f830e 0x1d463b487509323 0x20124c9c42f01c9))) (q (q (w 0xa1a4cac8570536 0x24cbc1910466 0x1d2233bc6790cee 0x9c1cf4679924e) (w 0x266630885fc8e93 0x226e140889b0c89 0x8044cdc1e103a9 0xa6c3d7499d8406)) (q (w 0x8ac179499f8532 0x268e1e183029343 0x2642348c6910dbd 0x138c32e46df853e) (w 0x269614d82f09323 0x1baa4d3c75d0c89 0x19aa346c74b0d1a 0xedc2ef474b8c1e))))) (q (q (q (q (w 0x13c449149a98b02 0x26ae21686309247 0x19aa4d6c91304fd 0x4fc26149af84e2) (w 0x26ce0dd81fe9363 0x9624dac23d0565 0x179c2e049b784e2 0x26e610d82008bcf)) (q (w 0x1c024ddc5ad0cd9 0xf1c2a747018ec2 0x26fe14f880a937b 0x117422b833b0655) (w 0x270e20184c89383 0xe8239dc75f0e75 0x241a3afc5cb063e 0x13ac18149078b96))) (q (q (w 0x271e2158302938b 0x116a4e4c18d0461 0xdbc1af48e591ca 0x17c40e185a89397) (w 0x10b418149cd8bd6 0x11fc2428302939f 0x274e190845c93a3 0x27124eac4970605)) (q (w 0x11c432149c589d2 0x243e1e0890e93af 0x1bca4ecc7470bb9 0x1bce17d8001131a) (w 0x263a4c6c5cd0abd 0xc0a11dc2350476 0x94414743d387a6 0x155c1bb855293b7)))) (q (q (q (w 0x128e17e83010946 0xb124eec5c10ccd 0x240c0c349df84a2 0x15541a085529207) (w 0x278e19d832893c3 0x143a499c9330a79 0xe82286c50d0602 0x1ccc3a7450f80ba)) (q (w 0x279620184568e9f 0x181a469c88911a5 0xffc26189e78862 0x1b6636c82ee93d3) (w 0x61a4f5c4ed0cd5 0x225c29e46838d06 0x13241b884c293db 0x27c6292816693df))) (q (q (w 0xa2a4f9c2510c19 0x1da435349f5848a 0x19c444f864293ef 0x14f24fcc611113f) (w 0x1db43b748a39146 0xd441a986f293f7 0x130402e835e93fb 0xb7c17649ff8986)) (q (w 0x9c430186309403 0x154c0ba83de9407 0x281618082ff0a9e 0x17ca503c37d0b85) (w 0x24942a04a098b1e 0x5bc17a4a0b887e 0x1c7e4fb871e941b 0x27de1f883e90de5))))))) (q (q (q (q (q (q (w 0x283e24c84930605 0xf4a4eac49113a9 0x7a450343d3879a 0x63a503c5f30bd6) (w 0x284e0048a11839e 0xaf250ac1a7033a 0x225c2a04a1784e2 0x2041d681691433)) (q (w 0x287609181669437 0x160423d888d0c89 0x27c4235891a911b 0x14cc18f845c9237) (w 0x288626884b2943f 0x26ce2e789b30405 0x23fe25888ff0a79 0x9fa398c74f0e61))) (q (q (w 0x222c29e474f923e 0x28640b347138e26 0x247e1d585d89117 0x150250cc4d31145) (w 0x11ec29e4a238752 0x289e11482f8944b 0x10fc33887750e29 0x28a63b786708eeb)) (q (w 0xa32515c4e31145 0x13444514a2d833e 0x1d9c3b4876e945f 0x1dbe32e87678ce2) (w 0x14ea37dc6fb05f5 0x1c5229dc76b113a 0x1a443bb47158e66 0x227633882b70ed7)))) (q (q (q (w 0x1ddc367c6f10d9d 0xa7c378c67104fe 0x115401384569463 0xe7401183969467) (w 0x28cc1958454946b 0xe5c51a832c946f 0x14cc196839a946b 0x121c3264a398ce6)) (q (w 0x28f6243854e9477 0x28fe1be83790a9d 0xa2a520c22f05f1 0x165c3284a438196) (w 0x1bde37b82fa948b 0x19e62ec86790cb9 0x15d42bb80290651 0x2926191857c948f))) (q (q (w 0x22b62ba88ad0af9 0x199a324c58f0c91 0xc40554a4b8c3e 0x293e0df85a6949b) (w 0x182a528c60f0cc1 0x12ca529c623048e 0x1be417d4a558262 0x295e29086708df3)) (q (w 0x181c30682710c69 0x296e0ee85b494b3 0x28da52ec75d0c7d 0x14ec3384a5f890e) (w 0xe3c382853e8a77 0x152c17a47058102 0x1c86399872094c3 0x19c2531c1410991))))) (q (q (q (q (w 0x21d438e476b8ed6 0x10de07084368e3b 0x28da43ac4f10ccd 0x1dac1594a6588fe) (w 0x295c450853e8ed7 0x27ec25848a189a2 0x10ac2ab49fb8ce2 0xc344324a578aaa)) (q (w 0x26f629689bc94cf 0x17aa534c31f08a9 0x2040b44a6b8b1e 0x29be14c82f094db) (w 0x29c614580250511 0x242a4b1c0c312c5 0x14bc4e1490b8a62 0x241e29989069387))) (q (q (w 0x5aa51ec52b1479 0x14c44a94a738a36 0x274e29989d292a7 0x28b243dc52110f5) (w 0x14545104a2d81d6 0x29d628d88d49443 0x282a502c4fd1409 0x149c50d45178a2e)) (q (w 0x286e28a8a2e9417 0x222a48dc51b1235 0x145447f488b8a36 0x228628d88a091ff) (w 0x2342c6850001 0x19ec00046878d0e 0x19fe33f80008cf7 0x61a000c6810001)))) (q (q (q (w 0x1ad40c346818d62 0x61e35c81868d63 0x19c217dc6f505f5 0x1dcc33846b58eee) (w 0x1a8e3b486a28ce3 0x1a7a34cc74d0d31 0x1d8439b469f8e66 0x19ee3b1867a8d73)) (q (w 0x19fa17dc76305f5 0x1d64358467f8eb2 0x1bd63ac86f68d63 0x1c32000c7450001) (w 0x1ca434246f78e52 0x1be639486f88d0b 0x1b5a34ec6e30d39 0x1b8c34346d78dc6))) (q (q (w 0x1b8e2138a028d0f 0x1dd22f3c3790bcd 0x118c37c470d8a4a 0x6244c2472988da) (w 0x2734399c5c303d2 0x1d1617486408e6f 0x249c3ad85db0cbe 0x19c4514889912ee)) (q (w 0x1d6616582ec8e9b 0x240a3b0c37d0be1 0x1b922c1c5830b0a 0x1a1436345859132) (w 0x1d8e10681868d8f 0x27c23b4c3571469 0x16dc4e64773824a 0x1dde21289e68eeb)))))) (q (q (q (q (q (w 0x261630484270c19 0xd824f3c5c50ce9 0x280e1cf839700b2 0x17ac2f981e90b85) (w 0x28be16e86888b87 0x29de18783070de5 0x1032349c6930cc5 0x3442064a798196)) (q (w 0x29f631a860a94f7 0x14041e781750aa9 0x2a062c282f094ff 0x15fc17888850c89) (w 0x22162f885eb040a 0x182a387c6870e1d 0xc1c4fb4a8387ce 0x10f421f80850106))) (q (q (w 0x15bc1444a8582d6 0x2a262c78a06950f 0x2a2e07880f30011 0x10f408e83e70985) (w 0x2a3e12882be951b 0x28f4201836f0981 0x27c2548c4eb0a52 0x1ab40b34a938d5e)) (q (w 0xfd44fe4a95918e 0x2a5e37782ec87eb 0x19aa2c2c58505d9 0x840044a99884e) (w 0x1d6c3a586429537 0x1be43a14a9d8e22 0x2a7e0ef87438b66 0x1cf633e873d0b15)))) (q (q (q (w 0x233621f807b1199 0x2a862d885af1205 0xc4e34386ff0625 0x291a37fc6290cd5) (w 0x1a342ef4aa38b1e 0x1364258468d85e2 0x3445214aa5824a 0x2a9e11982be9487)) (q (w 0x5940b080c101c5 0x2aae1bc866c9553 0xc0a29dc3ab0a75 0x63a282c5050a0e) (w 0x1042113c22d044e 0x8b622d84550196 0x15d22d9c7410b65 0x1d0618d85c50b22))) (q (q (w 0x15d2556c271057d 0xd0c2f64aaf8636 0x99c30e4ab18be2 0xff43034ab38c8a) (w 0x2acc31f4ab58c4a 0x2ade077845a9567 0xa3255cc6270c11 0xd9c1c64abb8342)) (q (w 0x16442e14abd86d2 0xd7a55fc5c505fa 0x32c0044ac186e6 0x1bd439284e69587) (w 0x17e405e83f68deb 0x1241aa40bd8bf6 0x296a024c391071a 0x16042ec85df06da))))) (q (q (q (q (w 0xfde344873e86ab 0x1c962be833d0aed 0x59a52dc13d057d 0x1b941784ac58d4a) (w 0x2b2609c82c0958f 0x2b2e07680e90011 0x2b3626280cf081d 0x2562567c3d30aa9)) (q (w 0xf9c21d4ad1859a 0x2b5631d866095a7 0x2a84153820d05d5 0x198c33086190c2e) (w 0x2b5e2d785d885d7 0xce411643a7874e 0xc6c1164ad985fe 0xd3c2624adb85fe))) (q (q (w 0x2b7e1af84c495bb 0x27fc2078007019e 0x2b8e128828895c3 0x46408d80bf01c9) (w 0x2b963a5889e817f 0x13de27b84f30605 0x1c0602487010d6d 0x2a22347c68f118d)) (q (w 0x117c3264a898b8a 0x2ba61f9844095cf 0xc0a575c59b0605 0x15d2576c48b0902) (w 0x16545574aef8b2a 0x127424a8302955f 0x2bce2c7865095e3 0x130257ac59b0ca1)))) (q (q (q (w 0xb341764acd959a 0x2be616682ee95ef 0x19aa57dc62b0c95 0x1a1c3814afd8c56) (w 0xe440248083010a 0xafa57fc30d15d2 0x18ac0c74b018486 0x2c16295822c9607)) (q (w 0x17ca1f6c3ed07e9 0x9c4f143f58746 0x2c1e223857493c7 0x1932584c3a30be1) (w 0x248c5254b0b8c46 0x2c361bb83029497 0x182a569cad30c0d 0x2a2587c6230496))) (q (q (w 0x16e43344b1180de 0x181c53d86089627 0x172c18f857494f7 0xe5c19d8a34962b) (w 0x84433e86c0946b 0xc84457845a8423 0x1b06314864c8cfb 0xc0a457c4270605)) (q (w 0x1bfc1814b178c52 0x2c6e06482be9633 0x14f258ec6110cc1 0xbec37e475d8eba) (w 0x2c7e17f850a8dfb 0x1a22590c17905e9 0xbd2591c209041a 0xdc44e34b2582e6)))))))) (q (q (q (q (q (q (q (w 0x2ca62bf857a964f 0x2cae1fe86210c0d 0x127a4d1c3bd1345 0x1cca596c2fd0602) (w 0xb12399c9cd06e6 0x9343054b2f84aa 0x2cce182843e9663 0x150259ac6f90ea9)) (q (w 0x292259bc5d90e62 0x108c2084a498352 0x116c0658a689673 0x22b259dc31f0a66) (w 0x150259ec575068e 0x16dc3364a5d94ba 0x2d062dc818e967f 0x2bbe2e5831715dd))) (q (q (w 0xbc25a1c3010b81 0x1b942a086450bae 0x1dc444c88f31106 0x1cc42ef4b45918e) (w 0x2d1e1f7843c8e63 0x177a5a4c3ef0875 0xcec5014b4b8b02 0x2d3e46b82be969b)) (q (w 0x2d46201831508a9 0x19aa5a9c62b0c99 0x1a4415a4b558c4e 0x2d661dd89d496af) (w 0x18ca5adc4ed1379 0x2a825aec64b085a 0x177a30bc6190c2e 0x2b0a30cc9770afe)))) (q (q (q (w 0xc8422d4ac3804a 0x1f8615487e096bf 0x23de26888f715f1 0xc8422d84231165) (w 0x16245504b6193a6 0x11cc48145878b0e 0x4a409686868b13 0xa8c16c82ec96c7)) (q (w 0x99e133866096cb 0x1a125b3c2d905da 0xc0a5b4c12b025e 0x153c5b5c50109fa) (w 0xb1c15082ec96db 0x23fe26988fe8543 0x2dbe21684230c0d 0x4425b8c08d0401))) (q (q (w 0x85c0ff4b738306 0x2dde04983a096eb 0x80a5bcc4230819 0x15da5bdc9b30356) (w 0x16b45844b7d833a 0x2dfe06589349613 0x2aca53cc42314f1 0x95415f4ab3966a)) (q (w 0x37409a815e966b 0x584060816481bb 0x2e060f4866c8183 0x18225c1c1bf0355) (w 0xaf25c2c24b0c46 0xc0a5c3c2c1019a 0x15fc2f74317862e 0x248c26145ef840a))))) (q (q (q (q (w 0x1154561845a9713 0x15fc0c8889a9717 0x25a244dc5750afa 0x225c6c189042e) (w 0x10945864b8f8192 0x95a586c4c9098a 0x2e46306860704e2 0x63a4bfc97f073d)) (q (w 0x23941cf4b9383ca 0x2e5620289c091cb 0x18325cbc4030c19 0x2e66201860704e2) (w 0x100c5cc82570c19 0x2e6e576864c9733 0x26725cec1d30581 0x6941464b9f8346))) (q (q (w 0x2e8e0f285ec9743 0x116a5d2c2cb05dd 0x2e9e19089d30846 0x2c325d4c31f0af9) (w 0x2c361d0839d0672 0x142a5d5c8931089 0x2eb6335866906fa 0xc425d7c23d0bf9)) (q (w 0x1d442fe43118dfa 0x9f611e827c8dfb 0xc7c3af88e5143d 0x2ec611282f291cb) (w 0x2ece01080230af9 0x26625dac6110c81 0x242c1814bb78466 0x103c21284c49217)))) (q (q (q (w 0x10942074a6394c6 0x2eee2e386749773 0xf0c2e1833d073d 0x2a645c443c38b8e) (w 0x243a2e1c2ff09e2 0x154c54cc55709fa 0x2c9e5938554977b 0x19b230bc46d0c2d)) (q (w 0xd841d04bbf8b7a 0x2f0e1b883609783 0xcb25e2c5f50ac1 0xcec1964bc7867a) (w 0x2f2e1d785de9793 0x1ee259bc3ab166d 0x1f125e6c7e70246 0x1efa5e7c7f30246))) (q (q (w 0x2f3c59b87ed0246 0x138c29e4b37979a 0x16b4265866c97a3 0x7f402a8a9a97a7) (w 0x7340c74a9b83fe 0x2f5e47682c097ab 0x2f661608b871535 0x10c43184bdb839a)) (q (w 0x2a6a5eec66d0cd2 0xa3a5efc5c9042e 0x7f25f0c1a301d6 0x1d743214be38b92) (w 0x2f9639283288ebb 0x2f9e401830d0ff9 0x17025f4c4250819 0x19ac334837d0b92)))))) (q (q (q (q (q (w 0x17245c648df91be 0x7341604b8d8b72 0x20625f6c18f17d7 0x1f2a5f7c3ad076e) (w 0x1e5a5f8c4d109a6 0x1e8a5f9c7c908f6 0x17ca5fac83908f6 0x17144b94bf787a6)) (q (w 0x1fb426987b497f3 0x2ff60d1828e97f7 0x2fc43de84e31075 0x2ffe308885497e3) (w 0x18443c84c0190b2 0x11ec3d447918f2a 0x17862f086689807 0x19a2602c1e1031d))) (q (q (w 0x1c4c5a34c078c3e 0x2c41bd80788e27 0x7841604c098152 0x4644c981109817) (w 0xd4c1a889f69327 0x19a41be85c0981b 0x24b41004c0f8cd6 0x2a0e3078a829823)) (q (w 0x144617e82ff0a21 0x182a4bccbf112f1 0x260a609cb35019e 0x12ec5f44c158b92) (w 0x14a4295840c8977 0x30660d38200982f 0x63c60dc19b16e1 0x30760e681d30012)))) (q (q (q (w 0x23460fc0890011 0xc0a60ecc1d03fe 0x8021e7c3cf07aa 0x19cc610c01f004a) (w 0xa341448b8f1847 0x309e10b818e984b 0xd1c5274c29843a 0x1942615c64b0c9a)) (q (w 0x18cc21682ff149e 0xbf41f14c2d9856 0xc041ee43e187c2 0x30be0f7828887c7) (w 0x9c450b805b057d 0x7940f481fc942f 0xeac29f4c318ce6 0x80402b81d49867))) (q (q (w 0x30de2c085da986b 0x30e617f83d3157d 0x30ee2c785c50bd9 0x30f629b89611145) (w 0xc0a61fc3d30a9d 0x14ac52f4c4187ae 0x8b4002832a94bf 0x1740a54c438822)) (q (w 0x311e2e58674988b 0xe661cc86730735 0x1e921b8c3711405 0x21121cdc46908e2) (w 0xe6e1cd87af08d6 0x1e86411847b0f41 0xf7a3d7c21905f1 0x20aa624c2ff0602))))) (q (q (q (q (w 0xa223d0c39b0f42 0x17344aa4c4b84e2 0x31363a385d892ab 0x28da627c1a301ed) (w 0x1ea2628c455067a 0x209c629c83f08d6 0x315e10982f298ab 0x15c0fe4c59831e)) (q (w 0xa24064825a98b7 0x13ec4ee4c5d851a 0x3b408c49dd8602 0x316c1004c5f806e) (w 0x13c1c0807698b7 0x31860af81650cda 0x23e617e8a0f11f1 0x70c631c1bf0401))) (q (q (w 0xf0e17e83c298cb 0x21a617e836110d1 0x1942633c59d1305 0x1e82634c455067a) (w 0x19d2635c45f0ca2 0x22a44494c6d8b9a 0x31be02980789153 0x239a638c4f702bd)) (q (w 0x11fc4874c7389de 0x27442ab447f8aaa 0x31de06f811a98eb 0x34c119860f04e9) (w 0x249c0a882b30cc2 0x34e16a86a30db6 0x128213ac62f0605 0x179a63cc2fd0602)))) (q (q (q (w 0x14bc48645e783d2 0x29ae2e28a6a921b 0x289a3afc5330ebd 0x14cc5344a2782f2) (w 0x21d6312887494d3 0x253252ac52114a9 0x14cc5d3494d8b8a 0x31ee292843c974f)) (q (w 0x2ea25a3c51d168d 0x3cc5fe4ba98b96 0x2a962908aa497fb 0x2b62536c52714d9) (w 0x148446a4ad98682 0x19f6299867c8a43 0x2d4246ac52515d1 0x14940b54ae98a66))) (q (q (w 0x122e2458c6896a3 0x23925bdc5cf16f5 0x62463348e58a66 0x1da617e876898d3) (w 0x2c3247bc51511ed 0x14944a84b0d8a62 0x14962928a9292a3 0x2bfa59bc961166d)) (q (w 0x149c5424aff8a4e 0x3e400280fa950b 0x3ee28e8b4881f3 0x304a5a4c5191865) (w 0x172c4724c1384aa 0x1da6298876891cb 0x2d8229dc5190a75 0xb2c4ac4b618a66))))))) (q (q (q (q (q (q (w 0x31f60f285c09867 0x21e33f8697010d 0x1a5e4c286350c11 0x31fe00180050285) (w 0x1e52640c4cb0985 0x1ee2641c81f075a 0x752642c77b075a 0x321e0fe8c5b03ca)) (q (w 0x17240d2819912d1 0x322600f828c92d3 0x30aa61acc3503f9 0x73c0044c8b834a) (w 0x91c1298a12991b 0x322e645828c9427 0x2a6a49ec93d1535 0x1c942d54c8f80b6))) (q (q (w 0x16044314c918aee 0x271c2ab4c9390a2 0x205a64ac4a30aaa 0xfdc2c64c97861a) (w 0x1e241d7881287ef 0x326604980088b1b 0x173c3a4c0950e91 0x327612382889937)) (q (w 0x218264fc01f1339 0x215a650c84d0b02 0x177c651c8490b02 0x2f965f2857c994b) (w 0x210c4178b471045 0x329e138818e9087 0x1312654c3a30e6d 0x2440564cab8a52)))) (q (q (q (w 0x32be09a8008995b 0xa2a658c199050d 0x16e43364cb381de 0x32de0f282bc996b) (w 0x2502171c2e3030d 0x90c0c749418b9e 0x32ee21386329973 0x32f642f861110b5)) (q (w 0x32fe4b781ef05e5 0xbca370c8e10dc1 0x160432048e18432 0x330e2018a329983) (w 0x3316090811f0d0d 0x22663c13d0989 0x29443264cc9917e 0x172411181fe94a3))) (q (q (w 0x307610d8c1c9997 0xa2a666c0270519 0x333e1288ae3004a 0x67c668ccb90515) (w 0x2c8c37d4cd3804a 0x324610800899ab 0x117419d89c699af 0x11c45a34cd988ae)) (q (w 0x3376281814499b7 0x303c5ee8b430c61 0x2634192857a9687 0x3ac08b4cdf8abe) (w 0x32260108c8899c3 0x338e1a183410ca1 0x18ca672c3190731 0x80a673c2510486))))) (q (q (q (q (w 0x31c1454ce98346 0x33b612782bb19d7 0x33be5a181e917b9 0xa22678c0f10515) (w 0xf9c6404cf3834a 0x33d60d08be49903 0x19823b3c7671639 0x1d94541c4b11506)) (q (w 0x2c7646388990e42 0x16745aecb5d0ca1 0x33e6297867499ef 0x18fa67dc5330ce9) (w 0x33f6550858708da 0xca267fc23d04fd 0x270a680c52f0a62 0x22681c05b00be))) (q (q (w 0x6641464b3b9676 0x341e0e68b869a0b 0x1ef2684c2450511 0x5a42908d0b8246) (w 0x19a42f2864a9a1b 0x8944d08b0305e6 0x48c3e1422585e6 0x2c0e30f864a9343)) (q (w 0x342a687c3d10605 0x6ac62d4d0b8262 0x344e11e87f09a23 0x5940af804f00ed) (w 0x840ea81fe9a2b 0x4943da4d178006 0x346e35685209a33 0x100c4f78cd90985)))) (q (q (q (w 0x92c55c4cd98a5e 0x347614c82ec9573 0x2eba421c7151085 0x2740204baf87de) (w 0xc34424409d868a 0x283a690c3911a3f 0xa6c5404d238a02 0x32e465f82889503)) (q (w 0xbcc62b8219031e 0x349610f82f6997f 0xe42693c2510c15 0x132c0b04d29861a) (w 0x34b60cd82009a57 0x28ba697c2a905d9 0xec456b4a2f85b2 0x80404688d695af))) (q (q (w 0x86c0c74d3198b6 0x136c37d4d33842a 0x11dc5114d3589be 0x6a4075828c9447) (w 0x34e62fa8c5c9a6f 0x324269dc249057d 0x1a2269ec57718ca 0x176a14ac29d052a)) (q (w 0xa222edc6410cb2 0xdb42da46599972 0x259e04489668b6b 0x7fa69fc4d10a7d) (w 0x2ecc5f24d418126 0x35163438d349a87 0x351e23984771541 0x26726a4c2950df5)))))) (q (q (q (q (q (w 0x68c1004d4b812a 0x2b544514d4d812a 0x22644c588990eca 0x2b0e1ae8ac29317) (w 0x192a56ac12d0ced 0x126c3264d4f8b1e 0x16ce35885b29aa3 0x260a358c1230f75)) (q (w 0x17c26a9cc3b03ca 0x2d5c35a4d5587b2 0x161628d858496af 0x355e29683c90aad) (w 0xf3a6acc4cb0ab1 0x356e2ab855309fa 0x19d26aeca7f141e 0x83c5e54d5f8a62))) (q (q (w 0x18344c2840c9797 0x358e1d6868e9ac3 0xa0a6b2c1bb0355 0x1db45414d678322) (w 0x26a43c24a83924e 0x35a603d82009353 0x239e277817711cd 0x2d226b5c5c90ce9)) (q (w 0xeec3b44d6d8e56 0x1da61db8d3e8777 0x208c1db84e30d1d 0x48c3b54d3f92c2) (w 0x2b126b7c51b05aa 0x35c628d813109a2 0x16e43368ab10a09 0x17745e9853e9563)))) (q (q (q (w 0x1bac376897711e6 0xd2c1a285f28dd7 0x46c06c80fc97a7 0xec466a4d738232) (w 0x266e001899a99ab 0x157a5c1c0211705 0x243c2a74d758b2e 0x35e629484c29aef)) (q (w 0x72a6bdc3cf0ab1 0x12442a94d7d83b2 0x10bc0b24d7f959e 0x155424983ce885f) (w 0x187c3354d818aa6 0x1abe3578a6c9b07 0x17c44b9837d0605 0x2b560948ad49b0b))) (q (q (w 0x15742b44d878d02 0x362e26886609b13 0x2752510c8fd1441 0x36362aa85570a02) (w 0x2a0a6c7c0d104ad 0x4c448a84d10262 0xbec38d847c922b 0x17cc2dd8aea8e37)) (q (w 0xf4462045bb8be2 0x284650881fe87a3 0x2e841448c5b19ad 0x9c46164a83834a) (w 0x316c6124aeb9856 0x30ae0738008984b 0x2c0c6c183470a09 0xd1c3264c41925e))))) (q (q (q (q (w 0x335e57d862b0b4e 0x18726c8c1910ad5 0x10763208645083a 0xf5e2c883d70be5) (w 0x19426c9c16d02c1 0x155a6cac595093a 0xc0a52bca571b0a 0x1d1461b4d858b3e)) (q (w 0x66462e47458b02 0x2b762658adc9b2f 0x36026ccc9d50aa5 0x18443e54d8182f6) (w 0xa6c17647c78f8e 0x367614d87b29b37 0x9026cfc46910ad 0x134441c46c78d8e))) (q (q (w 0x2045a84da190c6 0x369634b88549b47 0x1d6c176865b0c85 0x369e45d89f08c87) (w 0x2b226d4c1a31849 0x32e415f4dab83a6 0x19fc35081329b5b 0x19fe12888548267)) (q (w 0xb02350cccf0011 0x2541004daf83ca 0x36ce000869a9b63 0x81403d81910401) (w 0x1b1e05c86c69b6b 0xa0a6dbc5310f0d 0x25460c4db99b6a 0x36ee18283989833)))) (q (q (q (w 0xbc26dec11d1529 0x1d3c4f84dbf8416 0xb9637082e48e9f 0x1ee2370c0931365) (w 0xec08b49b385be 0x370e14886809b83 0x371604180850265 0x145a6e3c5a10ca1)) (q (w 0x372618384670752 0x63a670c03119c1 0x2541014dcb942e 0x373e092877a9b9b) (w 0x27c26e8c07b16a1 0x1dcc3e14dd39102 0x2fbe5f7878c9bab 0x102115c22b18cd))) (q (q (w 0x22ec6e94c678696 0x37662ce818e9baf 0x2d426e5cdcb0011 0x165c2bd4ddb8d5a) (w 0x377e0aa82be9bbb 0x150426883ad1021 0xd1c2504de18a7a 0x1934325842b1bc7)) (q (w 0x73410a81fe9bcb 0x267c3f087989bcf 0x267c4df879c8f33 0x267e50d88108fc3) (w 0x26fe10d81990401 0x29ea6f4c61f10a9 0x134c4f64deb8c3e 0x1b4c00449ed8ee6))))))))) (q (q (q (q (q (q (q (q (w 0x16e42f84ded94e2 0x37c659f83029bdf 0x2a5438a84ab0879 0x205a21ec8c71146) (w 0x12744914df38756 0x1e4c14d877c9beb 0xfd62bf83f49bef 0x1ffa560c05f1581)) (q (w 0x2d226fcc80d1142 0x1e1a398c3ab0e62 0x258a6fdc79509a2 0xb7c42f4dfd886a) (w 0x49441a4dff8f8a 0x4745564e018f8a 0x3816199871a9c07 0x63a703c32b08b1))) (q (q (w 0xeb44504e09955a 0x38366b187809c17 0x137627084dd0df5 0x383e1608b870289) (w 0x2a52708c29b0b09 0x48c54a4e138262 0x385e641868e9c2b 0x17b270cc2330ed5)) (q (w 0x6441464e1b8376 0x387e1198cb29c3b 0x2a7a710c1a115c5 0xdae32e866106d6) (w 0x193254fc9130501 0x388e08e8aad955a 0xbc2712c1250f85 0x7441604a9f953e)))) (q (q (q (w 0x63a713c139031e 0x1bc0b04e298076 0xc00281449c57 0x38be1d180b29c5b) (w 0x52a517ca2f1a69 0x1f32718c003000a 0x10c43264e338262 0x38de2ce86509c6b)) (q (w 0x233a71cc0410235 0x3840ae48cf819a 0x141c5df4e3b89e6 0x38fe06f815e9c7b) (w 0x2cfa0dec1bd0519 0x14cc40b44f589ea 0x390e29788329c83 0x1932722c2471965))) (q (q (w 0x19cc6a14e4799ce 0x12cc1f684b09a87 0x3926268885087db 0x214a725c24b057d) (w 0x36743e44e4d8756 0x1f4414d881c9b3b 0x1bec14886889c9f 0x216426888329ca3)) (q (w 0x181c6c786089ca7 0x395e3118d4e9cab 0x396615e86010cd1 0x131a0dec1bd0231) (w 0xfac3794e5b87ce 0x214c11288569cbb 0x6346074e5f90b2 0x113c22181149cc3))))) (q (q (q (q (w 0x39962ef88529cc7 0x209a733c5210ff1 0x5e45204e699b3e 0xbde0b782f69cd7) (w 0x39b63bf81230ef5 0xbe2358c6b10fd1 0xef42f84e6f82f2 0x6343138c0e877b)) (q (w 0x39ce1db88a49ce3 0x20b44148d3f0f09 0x1b4c0a24d3f8f76 0x37943354e75857e) (w 0x19cc5838a449bcb 0x10f6235843c960f 0x207273bc30d1095 0x1fda73cc79f08f6))) (q (q (w 0x1fda73dc8390262 0x11ec3bc4e7d88f6 0x14fc73c83ad0f26 0x11ec4314e7f8a7a) (w 0x39f43cd4e818f62 0x1e842978bf49cfb 0x2f344f84e838a6e 0x14f42688c829d0b)) (q (w 0x138c3e245418a82 0x13447404e8790be 0x11ac4164e899cfe 0x3a242a04e8b8f62) (w 0xbe01781009d13 0x14fc73c83ab10f1 0x38a080c5370a7a 0x3a360ad81610866)))) (q (q (q (w 0x1dc454a89171519 0x25b448b88cc951b 0x22941d188cd8ee2 0x2dbc2d084a09d1f) (w 0x2542748cb03125e 0x107c5594951861a 0x22a41da83691106 0x229445187710b02)) (q (w 0x2d1c48c887a9567 0x117401489c09d27 0xeac452445d851a 0x20ec5fa8de09d2b) (w 0x378673f8e891bf6 0x39fe3fc81311075 0x142274bcb3d08b5 0x9441454e9986ee))) (q (q (w 0x8be11782f29d37 0x1fdc4318d6f0f91 0x217c4fc885a9d3b 0x3a5e18f8e969d3f) (w 0x1f1e3e388930f81 0x29a456d8ac3120d 0x2c5459e88ad1156 0x2172456cc91063e)) (q (w 0x1e444494ac39d3e 0x1e463c988a70f1e 0x116a114c22905e5 0x22644c44adb863e) (w 0x96a74fc5811313 0x2fec3f54ea184e2 0x226432b8c4c97f7 0xeac2c088a90a76)))))) (q (q (q (q (q (w 0x31362c989828a77 0x1faa735ce6b0f19 0x27d2751c7b5024a 0x30b462e49f581ce) (w 0x287443d87bc98bb 0x6840e185769d4b 0x1e441db8e869d4f 0x22643ad88a3114a)) (q (w 0x3a1c2348d3e9d0f 0x20a269fc6370a6e 0x217a743c7ab08d6 0x1eea739c7951ce6) (w 0x22a23cbc79708d6 0x6f402047bb8c22 0xd1402141bd8232 0x272021c0a9015e))) (q (q (w 0x14bc661409d802e 0xd162918d288153 0x37321ebc5c507ad 0x19cc6d445238b9e) (w 0x2c1e2cb8b069987 0x288a694c51b1439 0x173454145198a32 0x1da628a87689447)) (q (w 0x19aa541c6731849 0x5b46ae4c2589f6 0x27b628a89ec9abb 0x348228dc51b1589) (w 0x145450c451d8a3a 0x1c4e28a87129433 0x1aba562c5331d2d 0x89411546af8a4e)))) (q (q (q (w 0x22b629988ac8457 0x309228ac5151229 0x147c1f649158c4a 0x147e1d6834487db) (w 0x1e421f1c2ff07c5 0xc0456f4791876e 0x2b7e49a840f084a 0x30962ef83b70f19)) (q (w 0x9d247fc12711fd 0xd3213ac66b167e 0x184442c4b3f860a 0x36a623887a89a43) (w 0x27e64c489f91925 0x10be27e842f0aa5 0x324e3fc887b1075 0x219e2aa88671599))) (q (q (w 0x124e2a98493159d 0x10fc5a3830d1061 0x155c5a68c94959b 0x2d361d78344959f) (w 0x209a251c4a3159d 0x13b42aa4acf9b52 0x34fe69f883e9b53 0xa2a6e6c21f10ae)) (q (w 0x30bc6768289189e 0x234441a4c2f9972 0x39cc50d872b1bf6 0x1e8441f88991146) (w 0xbcc10f8dcd02de 0x1e445468828989f 0x228c452875b0996 0x87c3d0883f1132))))) (q (q (q (q (w 0x2a345068d3e951b 0x215c179821f189e 0x6942e68c90951b 0x23842b08a8d189f) (w 0x1fa423487ec951b 0x30be1098c2e99db 0x27e64c489f91941 0x328641284710f4d)) (q (w 0x5f44708c2f05e5 0x48c4f84c2f951a 0x212460088a89a7f 0x2f3c4f84c01959e) (w 0x231c3568c011052 0x1fdc70a87c89803 0x5dc6178c011b9b 0x313a546ca8d02fa))) (q (q (w 0x23845468c018ac2 0x30be50e87c4951b 0x2162546cd6b1519 0x66461a46938d26) (w 0x2f4c0204c4f831e 0x2a3654682f497a7 0xbe24fcc9f91585 0x7dc33a42f98442)) (q (w 0x24b412382891587 0x5cc3e04a8d951a 0x38564528a2b114e 0x39ce3f78a1d0f81) (w 0x1f22617cc2f0fe5 0xbca74bc7f7143a 0x385441e4a8d951a 0x11a441f4e1590a2)))) (q (q (q (w 0x211c234882c9d53 0x3ab62c08c249d57 0xc42757cab310a1 0x252a188c569002a) (w 0x15a6145828d0486 0xa240f78dbd0575 0x7be179892d0486 0x20fa4a5c8711c29)) (q (w 0x1d1c4a58581184a 0x28743e1494b9132 0x22ec4a581770fe2 0xa324a5c8530d6a) (w 0x8144a54ac39586 0x215c17a81ef043e 0x7bc0778ac283df 0x37ea0f7ca8d05e6))) (q (q (w 0x173c5f7494b876e 0x2b0e74e8844951b 0x22b2612c18b1b2d 0x2c545d48ac5037e) (w 0x12c441948ad8b96 0x31b40f74ac58eda 0x30e661c830283df 0x7ba6cbce251065)) (q (w 0x7cc4b741ef9ad6 0x7bc33a82f319de 0x230c0fc828892df 0x24e44b7867504a2) (w 0x2294546867483f3 0x7dc6258c0e92df 0x2fbc466878483ef 0x23cc45288d10746))))))) (q (q (q (q (q (q (w 0x23363d0883f118e 0x21044528e8f17dd 0xbcc0fb88cd1052 0x315c61287a1031e) (w 0xbca0fbc1f903de 0x7de0fb88cd843e 0x2092546c96f107d 0x1f224d4c4691352)) (q (w 0x20a270ac7f71a52 0x20fc70a84691352 0x5bc54682f3040a 0x231c35681f702f2) (w 0x7de0fc867112ee 0x27ac3f886ad1d49 0x220c449860f02ee 0x5dc7398c2f0ee2))) (q (q (w 0x3a5c56788c70d5a 0x7bc0fb817702fa 0x7de0fc88c70d5a 0x21024d4c3b31205) (w 0x2a3642e882908d2 0x22a4186860f15a5 0x2b4e6e68e731d0a 0x20fc18683ab0a2d)) (q (w 0x214c4138849102e 0x30be67687f68a2f 0x145c42b8ea9104d 0x1ab438a8ad28a2f) (w 0x1ac43574ad3918e 0x1abe569880f0f0a 0x1abc4148bcf1525 0x145c0bf81770abe)))) (q (q (q (w 0x7e40fb86750b9e 0x1abe567885683ef 0x173c28b817d03ee 0x1f9a0bec2f50cea) (w 0x134c41c41f7926e 0x23cc468878c8a2f 0xbcc10f883f118e 0xbcc10f896e8d63)) (q (w 0x2572358c6b11082 0x116c14683050322 0x1ea4549c0ef12df 0x1dc439d847b08be) (w 0x315c3718c0e959f 0x21c40778cb308ae 0x5f4358845f159e 0x214c42b883f03de))) (q (q (w 0x1ac64968a1082fb 0x303a508c1911339 0x215c454860f18ae 0x1fc2569c1ef1092) (w 0x26ec2ec4ced83f2 0x3a94276854f0746 0x231c33886ad12ee 0x5f40bb858119da)) (q (w 0x7be0f78ad308be 0x215a569c96b1529 0x5dc0fc8ad303de 0x38744ae417d82fa) (w 0x214c0be82f483df 0x33c20becc6d1ad6 0x3ab442441f9849e 0x220c3c888a495a7))))) (q (q (q (q (w 0x1eec3fa47918ee2 0x33b63fc87f30fde 0x33c26e6c19918b5 0x16045da4e1584a6) (w 0x3a0443c875b0f5a 0x27e444c847b10e2 0x7fc0f180429c3b 0x20343dd88089d1f)) (q (w 0x1ea23ddc803100e 0x38763dd8e1d0552 0x9442af8b010d2d 0x34be1668d2e9603) (w 0x5243f3881f0f3e 0x3a5e74a86750b9e 0x217c3f98d2f0f55 0xe8c6dd4d2f900e))) (q (q (w 0x300c29b8e1c9b77 0x36f45804c0382fa 0x22e42604c039806 0x3a5c69748b98986) (w 0x300c0be88990dca 0x2b445b28b229a5f 0x25dc3728ad70df6 0x21cc3ce86711132)) (q (w 0x11dc73e8e8110f2 0x300c697847b08e6 0x364a439c53702fa 0x286c3e3890100ca) (w 0x132c44c875b1456 0xab43c888591146 0x214c43989710012 0x215470f85fc8f23)))) (q (q (q (w 0x209c077845707ce 0x1d44234845f17fe 0x1e4442c87c79452 0x157c6b0479190e6) (w 0x3bc0048b010282 0x1e441288e9b12e2 0x175432f479190e6 0x21341668ad10c22)) (q (w 0xb244ac487990a2 0x1be437d81871646 0xed443c88a9083e 0x1d9415382a30762) (w 0x22644fc88a51146 0x5f43c887bb19da 0x160c0ee895890f3 0x137c26d863f0cbe))) (q (q (w 0x1d9c3ad87650546 0x32f4425889913f2 0x1eec42f82cd10b6 0x1e44676887902fa) (w 0x25743e388508f77 0x116c18287710e76 0x3bc22f828d0322 0x1eec4398469104e)) (q (w 0x14ec0fb47bb90a6 0x2d9448141f78fde 0x136c1da820d0412 0x229456886e509be) (w 0x3abc0fb88991146 0x1e443dd85f5100a 0x19405741f782fa 0x7de0fb88528a77)))))) (q (q (q (q (q (w 0x1dc439d81ef1091 0x3bc22f845b060a 0x21cc0fb8469104e 0x134c38941f790a6) (w 0xb040e88dac8f23 0x1f1e1ae88148f77 0xafa439c3151215 0x132c3624879927e)) (q (w 0x384c41846c58ff6 0x384c40849018fde 0x3a54362490b8fce 0x5b408846c59146) (w 0x115c41349f981b2 0x1f92580c45f08d2 0x2a4c3ce4c039c26 0x117c234847b104e))) (q (q (w 0x1cec60187ff0d8a 0x30da362c8030ee2 0x2c8c344895903be 0xa9c151841f0df6) (w 0x22643a38e9f1152 0xec41da89011527 0x2fd2601c8a51146 0x32f60778e7d10f6)) (q (w 0x116c18281ef1201 0x117c2348827197a 0x1cec46386ad1806 0x1f1c26241ef8ee2) (w 0xec41da84cb1526 0x1f1e74a88a51146 0x24062348acf104d 0x20545a48add10c9)))) (q (q (q (w 0x116c1fd830510e6 0x240443880ef1602 0x1f1c22f8469104e 0x231c395870903de) (w 0x5f436285371132 0x1b160b68e2a83df 0x7be0fb8b9d03dd 0x228c1d883b51525)) (q (w 0x173c1d047c7914a 0x7be6de81ee9203 0x22549c3fd0c15 0x28444ae4acf83f2) (w 0x1e04048839f060a 0x23441d181490ff6 0x226439588a51d2a 0x25ba0a4c7710e76))) (q (q (w 0x11a4413896f81e2 0x1cec004814908be 0x25bc00441498ee2 0x1f1c22f8469104e) (w 0x5263b8873b0292 0x2442e78b33073d 0x1c541d188a7102a 0x209c46388a51d2a)) (q (w 0x300c2028b888f8f 0x2442e7839f062a 0x3a541d188a7102a 0x5f440187c7114a) (w 0x229e0b6815a8f8f 0x3bc58080d119e1 0x1f1c2348871104e 0x5f443c81490012))))) (q (q (q (q (w 0x36f40f781f70a6e 0x5f627c84c28293 0x52642b814910a5 0x44a0f7c30d1035) (w 0x22466541f78306 0x21c62e383a08f8f 0x2d1c21f81ef1099 0x21361538dbe83df)) (q (w 0x52243cc7750605 0x8746e6496f9ad6 0xbf41b989cc95bb 0x45a580ca03072e) (w 0x1fea19dc33b067e 0x16c4614b3397ce 0x300e724883097cf 0x33606680cf0c19))) (q (q (w 0x38ec057803d1a1d 0x1f1c03280891302 0xfcc72e4cbd8446 0x1b6c16685149997) (w 0x343e2138a3a99db 0x2672697c35713a9 0x68c6c9c0950b9e 0x149e29388169b5b)) (q (w 0x274a16fc2df0f69 0x274e0028ba70822 0xb12580c5c71601 0x18945494ba783a6) (w 0x36f63108a3a9527 0x94c6dfc4070c19 0x1c0a08a629b9b 0x25864a0896094c7)))) (q (q (q (w 0x149a1adc35b0981 0x338c1ef452792c2 0x3c60788b9492c3 0x26c25cac33d0655) (w 0xd6c4ff49b1880a 0x27fe55589d086b7 0xe62531c35d14c5 0x27142a744b98972)) (q (w 0x387e238879e9c3b 0x1f443be8bcb0fb9 0x39260e98b7a9c77 0x1f3a22ac33908a9) (w 0x149c56247cf8fc2 0x25b40408786958b 0x149c48585271c26 0x149c09884b09217))) (q (q (w 0x3a5e43d871f1cbb 0x29ca74cc3e31d31 0x1c741784e9d8102 0x149c70c8b1c8e3b) (w 0x149c4378d1c963b 0x2b462938ad090df 0x386617e82ff0a11 0x149c3fd8e0d1001)) (q (w 0x262e293898a9c1b 0x149c1d686a514d9 0x3ab61c38a548d4b 0x384a3b0c3770ec1) (w 0x3247034e138a4e 0x384c4194e07800a 0xb540938b1c9d5f 0xa740c9828085ab)))))))) (q (q (q (q (q (q (q (w 0x3ac62ca8650963b 0x1452759c5271131 0x3ad635385158db6 0x20d275bc1771b19) (w 0x155a75cc8110756 0x5ec2ab4ebb87aa 0xc74469455787aa 0x215c51287a8863b)) (q (w 0x149c46388f3107e 0x20bc5fa88a291a7 0x88c10048a38a4e 0x149c3668166944b) (w 0xf5e11183d68d9b 0x2c7a75ec7570839 0xa8c3404b1f85fa 0x35b647e8d6c9d7f))) (q (q (w 0x95a75dc17f1d75 0x149c0804c7798ee 0x121624289088203 0x14f2465c8cb100d) (w 0x149c4ac453d8a4e 0x38b402d8ace92b3 0x2b3e12888c3057e 0x2a524d9c9b3103d)) (q (w 0x3b067128a958a4e 0x2992761c52b0ce9 0x1a32532c52b084a 0x3b04419468d875e) (w 0x3b1e75787f09d8b 0x1db4764caa50f85 0xf9c42c85271452 0x31b2532ca6514b2)))) (q (q (q (w 0x3b362868ecb8a56 0x1444766855f14c9 0x59a532c8330a1a 0x149c3e48ecf824a) (w 0x3b4e2958d6a9da3 0x28a276acaa50f71 0x39d43f84ed78a4e 0x101c243864d0c06)) (q (w 0x14447578ecd14be 0x30e2286c50d14ca 0x2f52288c4fd0a02 0x377c1608a5f8496) (w 0xeb4382415582aa 0x5560aa87f08e0b 0x171474c8a070b26 0x17140c48c4c94cb))) (q (q (w 0x2994111815517ab 0x36ac5a741558a22 0x1434757815494cb 0x1c16293870482ab) (w 0x82c23984771351 0x286c34782d905ba 0x1f443c1898b1502 0x1e323c1c527103a)) (q (w 0x383441f87831c16 0x378473c89a68f07 0x1c724d3c527103a 0xf9c10084b1040a) (w 0x3b40898459002e 0x55c0048325034e 0x132c08e8139026a 0x297c15f41398a4e))))) (q (q (q (q (w 0x269c09c81578582 0x4e62e2857f0b26 0xa041788db502d5 0x1cd437788bb0d9e) (w 0x281a38ec5271bc2 0x3a642e28e4f0272 0x1e3209cc50d0a22 0x19124d3c5271ac6)) (q (w 0x1bbc44182f10bde 0x15041be87350e5e 0x4e438e845f1112 0x269c40e8e4f0fa2) (w 0x17142658805107e 0x144474c81551d8e 0x2b8a09cc5270a1a 0x2a247638139034a))) (q (q (w 0x4e628685111d32 0x29920aac1a716e1 0x88c0aa851191f6 0x143476385c50272) (w 0x1e0c70b41399066 0x16c65745418a4e 0x27322f7c8c3151e 0x3864284837706fa)) (q (w 0x157c3bb85c91da6 0x30a43b0471d8272 0x35ac5c2852b0a12 0x157c3bb85c91d8e) (w 0xa0209cc71d0272 0x5dc17a471d8d16 0x23ee293896c8f07 0x12c209cc9390271)))) (q (q (q (w 0x2206514876d1102 0x1a3a2a0c541107d 0x25b640b883f1c9a 0x25b24d4c44f13b5) (w 0x4e42658ecb0a4e 0x27365a4885292db 0x297e2e6819d1bb9 0x173419281a70af9)) (q (w 0x2dc6301864c9513 0x2da416e82d90ec5 0xcbc25882eb0bb6 0x1d1c3ad85810536) (w 0x2dac3b689270dca 0x215c42487db10a6 0x2014514889910b2 0x132c288800b199e))) (q (q (w 0x1ddc52c83e70fe2 0x143409c896d0abe 0x14343c185271d5e 0x5b40468a4c85b3) (w 0x144466788d30a82 0x3abc28687f10996 0xb64284837f06ee 0xbae4b6855f0eee)) (q (w 0x92c49682f711a5 0x1db4258811d057e 0xb6417585271452 0x143475784cb0fe2) (w 0x157c3bb8a5907ce 0x3b5a16cc83312da 0x180c44042eb8eda 0x144451983e70c9a)))))) (q (q (q (q (q (w 0x14ac24384cb0a4e 0x143416c8eaf0fe2 0x214c1d588a085b3 0xb6440b8859107e) (w 0x28da09cc8330272 0x3af216cc4250856 0xb5c44181930d12 0x21bc35486cd05b6)) (q (w 0x1426293829b02ce 0x1a32286c5270d1d 0x1ea42ab878d041e 0x214c09285810a12) (w 0x17d414d87c31092 0x142642b88050a56 0x149c040820f10fd 0x195428488328a83))) (q (q (w 0x242424288171da6 0x12163ed81391d96 0x1426372886b1d9d 0xa6c3b0820505e2) (w 0x149c28445db8a4e 0x63c0d682108a13 0xbb416d82d71626 0x494352850905e2)) (q (w 0x10c4549824b107e 0x17142e885db0a16 0x215c3e1829b0996 0x12147638139100a) (w 0x89c3c34509902e 0x107429f825d075a 0x1bb43aa888311e6 0x11cc17886f90dd2)))) (q (q (q (w 0x2214102857f08ee 0xddc1be87610bd6 0x176e29384cb06ca 0x26b2346cc5b11ad) (w 0x1b3611988390536 0x11dc441858b0839 0x187429f888f0e5e 0x17cc39f87570746)) (q (w 0x63c0d685930d12 0x81416d82d71626 0x92c36682f105da 0x142c20a84311526) (w 0x1ffc417829b0bb6 0x205c28487bd1072 0x17d426585d10b8a 0x121476381390caa))) (q (q (w 0x146a16dc5270ac6 0x1f0c42981250756 0x36d40b4441d907e 0x2cd4120811d11b6) (w 0x74c3618009016a 0x1e1c5ec868102aa 0x83c104820d05ae 0x1b3c17882ed040a)) (q (w 0x1cd42e686ef1176 0x20d4417829b1692 0x17d43de88390ffe 0xb6c40b841d0a4e) (w 0x12147638eaf0996 0x172443c42418fb6 0x2ad42858377163e 0x121409c82410abe))))) (q (q (q (q (w 0xb5c23b858885b7 0x1bbc44182ed0c8a 0x1cd43978209041a 0x160414d8b490e62) (w 0x1ffc4188835105e 0xd9420e87bd1072 0x4e42af8ab50a16 0x121412082db102e)) (q (w 0x1ea2120c7db0996 0xeac2938849111a 0x1f8442b883f10a6 0xb5c18e851085af) (w 0x140c2838d6b102e 0x4e41208ec70a0a 0x396216bc7db18da 0x39c40c781cd1862))) (q (q (w 0x2a2466f85910b32 0x20fa16dc511034e 0x8742f983a30d1e 0x132c5c6818f0b3e) (w 0x149c2af8ab90ce6 0x214c1d5850c883b 0xb6c40b841d107e 0x4e428182d70a0a)) (q (w 0x9062658ec70482 0xbca16bc52713f5 0x39c449842db83e6 0x4e4120841d9272) (w 0x10c6243892e8483 0x187c5d6842b1c69 0x10ae09c82410862 0x10aa218c44311d1)))) (q (q (q (w 0x4e609c82411882 0x3b1a120cbe7151d 0x17ba215c139159e 0x4e4763842b199e) (w 0x28dc16c8c428273 0x149c3ae42d98272 0x59e29381668857 0x10ea0b5c52702d5)) (q (w 0x149c0b4443b8a4e 0x121629388d082d3 0x12c2259c5270965 0x149c25744b18a4e) (w 0x141e293853e895f 0x110221fc527087d 0x149c25a44418a4e 0x1426293863c896b))) (q (q (w 0xe421c7c527071d 0x149c1c643918a4e 0x142e29388ea871b 0x256a29fc52710fd) (w 0x149c49945898a4e 0x16662938a1c8b17 0x28c22edc5270de1 0x149c44f461d8a4e)) (q (w 0x1916293874c8c7b 0x1dc2347c5270d69 0x149c46346b58a4e 0x19c629386708d87) (w 0x2272024c5270091 0x149c55e46cd8a4e 0x1bc629387008dd3 0x2972380c5271149))))))) (q (q (q (q (q (q (w 0x149c44747318a4e 0x1d3629388a88e7f 0x34323aac5270edd 0x149c3b3475d8a4e) (w 0x1d8e293876a8ec3 0x1baa3b3c5271501 0x149c5ab46eb8a4e 0x1dbe2938e888ed7)) (q (w 0x10f23b8c5271865 0x149c559443d8a4e 0x22062938e9e90ff 0x3a92446c5271599) (w 0x149c739488f8a4e 0x22762938bd09133 0x262244fc5271bc1 0x149c51548a58a4e))) (q (q (w 0x231e293896e9153 0x5220f7c52703dd 0x149c74a41498a4e 0x234e2938b4491a3) (w 0x33a2293c52715c9 0x271416c48e9803e 0xf1c6978a3485b3 0x23ae29484870b8e)) (q (w 0x3332496cc971091 0x347c22049338052 0x25b604286c692b7 0x11024b7c6210c99) (w 0x840d549199232 0x26b64ea86509313 0x27ee5f18b8303fd 0x207c40883ef1da9)))) (q (q (q (w 0x1474413480f901e 0x20c41a288208a3b 0x21ec68c4a1d8a3a 0x109c3264a2982ce) (w 0x373c3c34a2b8822 0x28d6040816a9463 0x177c2ee81df07ed 0xfde032815c83bf)) (q (w 0x142e040820f0a15 0x22422dac4cd0b69 0x1932526c2f111ea 0x9c1944a5d9896) (w 0x291452f84971742 0x2e9443681689503 0x9146784ab38246 0x14cc0798b5e848b))) (q (q (w 0x19342cd88ae9573 0x18b40c748af8ca2 0xe942678506957b 0x381c2998456959b) (w 0x1bae37582f0959f 0x3c2572c12302d1 0x17245ba40f18a5e 0xc00380f69627)) (q (w 0x106405d86f2968b 0x1bce2e28a088833 0x2b6a504ca6b03d2 0x2dc0b34a6b8a66) (w 0x22ec34740b78206 0x3b5a5abc16915b7 0x1c6474b5f924e 0x57408780b296eb))))) (q (q (q (q (w 0x276675989d88167 0x283c2ac4b838b5a 0xe541004b8582f6 0x2eb65a387fe974b) (w 0x32625e8c0891bcd 0x25fc4804be38a46 0x2dfe09f8b7e92ff 0xa3414581a3127d)) (q (w 0x184448e89d697cf 0x6942be491d99b6 0x30e61f782d69867 0x310611e81230e9d) (w 0x1942625c3ef0969 0x1c7c25a4c4d8a92 0x32662958826991f 0x2e8e10b8ba31625))) (q (q (w 0x1e4a657c23d0fe5 0x33a63c08ccd8ece 0x2b823e7c7990f9d 0x5d42a94cf189da) (w 0x8f41414d0d8a06 0x102e621840a9a33 0x29b2621c2070d11 0x1e324a4c38f1292)) (q (w 0x4740b44d1f8102 0x2b1e7598ac69a5f 0x2d06328859d1681 0x17c410b8dd90ca1) (w 0x2d065a985c71682 0x11026b1c07b1339 0x1b044d14dcf87de 0x28a43f549a39682)))) (q (q (q (w 0xc5e0488f911e 0x172410b8bda9683 0x376629688169783 0x15d26eec1991505) (w 0x19c26efca470672 0x70c2d24de192ee 0x381e72787fa8b4b 0x1772705c47118f5)) (q (w 0x3a5c3f34e0d841e 0x136416a4e179022 0x350c632857685ab 0x80226cc6731922) (w 0x30424cdc2031336 0x1c542204c118ce6 0x94467586a09c33 0x1a8612882bf0da6))) (q (q (w 0x19b2675cceb057d 0x21643698cb719ba 0x1b4e15f852919d6 0x2faa66ec5291065) (w 0x30e442a4ceb828a 0x1eec08e8e35904e 0x14ac265850319d6 0x1a84369824f0a52)) (q (w 0x1b4e0c4865519ba 0x2e4c0f4867317b1 0x1eee336818d0312 0xfbc37ec6fd1dad) (w 0x396609586769c9f 0x1102739ca350ef5 0x12d4744c1690716 0x3a664a785349d2b)))))) (q (q (q (q (q (w 0x278e14689e30ca1 0x2c254bca970d1d 0x124a058c08d0062 0x17ca249c8f916d6) (w 0x39247cc5930b8a 0x84c5ec4e9f8866 0x8c1944213839a 0x33c25f840c9d4b)) (q (w 0x92c15f860d130a 0x7fc4c481fc819f 0x26261388e60897f 0xe741cf8357062d) (w 0x13c437f4317916e 0x1bfe1db850689e3 0x24242abc4990aad 0x9843414e619b02))) (q (q (w 0x1a0e1d5889084c3 0x303a757c1a70a45 0x1d1275ec18d0c56 0x1e123a2c60f0b5a) (w 0x6dc39e46ff8dfe 0x15e419c8ea48e7b 0x164c0ce88f90402 0x5c424945798b92)) (q (w 0x23e638486c28927 0x182a752c1f5073d 0x62c12581570976 0x2d7c33144bb9826) (w 0x3b2e0918a9496bf 0x3b3623084670df5 0x1f524a4c0811291 0x24945a34ecf968e)))) (q (q (q (w 0x1432492c46b1122 0xc343864ed589c6 0x76c134898e9db3 0x2dc08181b5001a) (w 0x360b5810505e2 0x1d5205bc2cd16bd 0x82c75f41b58c22 0x81e17782ed040e)) (q (w 0x14ac51e848705b1 0x3600682ec84d3 0xb663fb829b0fc9 0xf242968499164d) (w 0x2c9c5e18550964f 0x355a593c3c90a5a 0x2c9c1ac8b5f941e 0xd641ab8b5e86b3))) (q (q (w 0x2c9e03d88fa86b3 0xe642e580311791 0xdfc593839d0156 0x355c6c08489141e) (w 0xd661ac83c90a5a 0xdfe41a81310fe5 0x2bda366c23d0d99 0xd041f249139226)) (q (w 0x197c20f861a8683 0x3acc3b282cd016e 0x107e163818687cb 0x2a542ed8ad51b85) (w 0x20c042861b8476 0x23ec164829716bf 0x3acc37282ef05e2 0x2c6e0638b1a9787))))) (q (q (q (q (w 0xf6a5e4c039022d 0x5c42aa43db940a 0x3ac6154a058a06 0x355e47985069857) (w 0x44408a8349138d 0x45c04d81148693 0x246648c8b50938f 0x21de107887714d9)) (q (w 0x169c17f83471c8d 0x370e121825116ba 0x376433683af1705 0x25425c1c4a11212) (w 0x212441388170102 0x3a343368b1f0a62 0x125c03b8c7d030a 0x117c2168b8305fa))) (q (q (w 0x19443258b5d10a6 0x26fc0e1821d0f1a 0x301475382b9039a 0x30444748561040a) (w 0x90c12782511986 0x3cc0758c89050a 0x193224bc673127e 0x103e65d840f0846)) (q (w 0x1de24a8c11d1529 0x320463d4b1f88d6 0x2e0e35a8917187a 0x205c186891b107d) (w 0x47442488270f52 0x19d42e785cd15be 0x3cc075824f04a2 0x3b3248dc93f092e)))) (q (q (q (w 0x19b47294c118d0e 0x31ac2bf85d90b5a 0xeac5a488d10996 0x25dc4798817107e) (w 0x173c42986710d86 0x3cc07586750b92 0x246e48d8497127e 0x2dac53f81751b31)) (q (w 0x32ee1f788329903 0x20cc661c30d1b9d 0x173440b89351092 0x209c4f8811d1282) (w 0x1ad445d891710aa 0xdd46374d998d1e 0x103c24b8d9898df 0x944127893f01e6))) (q (q (w 0x125c33a82431236 0x2eb65d687fc881f 0x13fc5df48099012 0x2a540f988c09b33) (w 0x19b451f8647038e 0x63c6cc84ff181e 0x140c6754e479b32 0x338c2d0854f031e)) (q (w 0x1944360830319e2 0x19d44a08e4713aa 0x90c1278251081e 0x125c00c80f3050a) (w 0x125c6b5893f1236 0x125e4608a94881f 0x23063c58ed90f09 0x17f248dce871081)))))))))) (q (q (q (q (q (q (q (w 0x109c20845fd9976 0x23bc0a08ec49977 0x103c6d5840f0006 0x7460e881ec881f) (w 0x19cc5f284530af9 0x201c6ff82ee83db 0x28ae59c8a2a99d7 0x16365f7858d1081)) (q (w 0x267e40f899f1025 0x10a59cc43d1065 0x370a021c00300ce 0x74c04986e112aa) (w 0x2b74589818e80cf 0x19c12181d30126 0x4745ab40678ce6 0x1e244b28a6c8dc3))) (q (q (w 0x267c347850d1176 0x117c250852f12f2 0x339c4b1864d0222 0xe8c207818307c6) (w 0x22ec6cb81688943 0x17c425085290d1e 0x36bc5e9807b0b36 0x2f7c10b8b1316ba)) (q (w 0x1f1c2b48e271762 0x93c1288cf703a6 0xc339840f0486 0x694616406780ce) (w 0x93e12182510d76 0x93a250c40f0519 0x1bfc414406780ce 0x2fbc234872b0a66)))) (q (q (q (w 0x87c2868c3d1d66 0x19b426582f31272 0x33e467d8138849f 0x12dc53d46ff8ce6) (w 0x377225bc7770c0e 0x26223bbc18f0432 0x27624b2c2891272 0xde41b98a3917de)) (q (w 0x68c10f820505fa 0xbcc4b281f5034a 0x16b4470818f1272 0x93c49c85c1049e) (w 0x206445d8a349313 0xbf41b98a390d1e 0x26243c785e70b82 0x25940d181a503ea))) (q (q (w 0x63c1798939043e 0x215c62b824f11c2 0x14c443d8838849f 0x34fc44b889c86e7) (w 0x20e4297882b1d06 0x1a943c9821f1cde 0x14c440e84e30246 0x225c0b549659072)) (q (w 0xeb404089899122 0x5cc0b787931d06 0x20744b287c905ea 0x14f24b2c8390a62) (w 0x14cc3d08373112e 0x1e4c09886a5103a 0x134417a817302de 0x218c65f87f712ca))))) (q (q (q (q (w 0x3b2c3e44373849e 0xdce1b98cbf0fee 0x87c44bcbef0a19 0x2596299893905e6) (w 0x14f439a88bb02cd 0x2594098882708d2 0x252c445496586e6 0xbcc74089450262)) (q (w 0x25e417a8a0d02e6 0x93c253896509a2 0x1b0a127ccbf0fe2 0x17c45f749659a36) (w 0x14c4729499f8746 0x207c1d5885e93b3 0x2d76330850716af 0x30025d8c08111f5))) (q (q (w 0x6946798a5d048e 0x25dc569885297bf 0xdcc102821f0ce2 0x24e41388c8b05e6) (w 0x2b4e41f828b1742 0x177c5f783b71b6d 0x28d440c4c018b02 0x300441a878f0a62)) (q (w 0x19c436189770d5a 0x14c45d888149803 0x93c60088310f16 0x884102883f06e6) (w 0x1864338424f843e 0x39921b9c91b18d6 0x15fc5f7867112ee 0x2fbc380845f0ca2)))) (q (q (q (w 0x87c102883f0a62 0x1ed230cc24f0442 0x1e6c47e8a0d154a 0xedc3b489250e56) (w 0x1fac3bf87e907de 0x1da63f987f50ff2 0x1c045f88a0d06e5 0x384c3c343738a1a)) (q (w 0x3a5a1b9c373076e 0x216c41483ef09a2 0x1da41b98945106a 0x29e45854373840a) (w 0x20fc65f837314a6 0xdce569821f0442 0x14cc3b4c90b0fe1 0x87c65f861906e6))) (q (q (w 0x42c6f24373849e 0xdcc5a9862b0892 0x93e1798ad3049e 0x2b4c0c5810b17bd) (w 0x42e1278a230442 0x3dc5a28c891339 0x2b4c0858d09197e 0x42e12781a50ce6)) (q (w 0x884085844917bd 0x62c569824f1446 0x315c3bb410b85ea 0xebc1c8410b8216) (w 0xdce24d8650849f 0x2f940018bb31339 0x349230cc1a50b9a 0x42c33a462b82fe)))))) (q (q (q (q (q (w 0x42e40b85cf1282 0x1dde1d0836f073d 0x5123dacde10bbd 0x15c452747e989da) (w 0x128625082888feb 0x20a6014802713b5 0x2b242dcb1b1d35 0x6344be4035806a)) (q (w 0x25166c28bf6924b 0x276e1818973187d 0x29e663e89250b81 0x2732552c5c90be5) (w 0x11a429e49cd8996 0x2f7e234889095a7 0x2fc617f83fb1711 0x2fde1d583551691))) (q (q (w 0x219a0cfc19f0941 0x154c6d4842d13fe 0x27fe63d882690cf 0x181a56ec5c915b9) (w 0x14bc4d84c018c3e 0x12de37f84b69363 0x3c25bbc5cf16ed 0x17340aa40f1800a)) (q (w 0x30662e58c1882ab 0xd6a5bec5cd16f9 0x14c4531435b92a6 0xc7617e831c92a7) (w 0xd62531c00716fd 0x624021435982f6 0x27ee2e489fa8087 0x2b3a4bfc5cf12fd)))) (q (q (q (w 0x14ac63a4acf81a2 0x15e610e857896ff 0x3a3a1edc2ff07b5 0x5b465e4c2d8312) (w 0x31d61d6850c98d7 0x2fc263ec637118d 0x6241154bf18a5e 0x2b3e0648ace8457)) (q (w 0x30b21edc30107b5 0x4ec6354c2d842a 0x322e2948cf098d7 0x4ce099804516a1) (w 0x34d265ec5cf1abd 0x2546964cbf9646 0x2a7463d4ce78b9e 0x26e603d89b8953b))) (q (q (w 0x46a5d3c141174d 0xdf46034cf18306 0x187c2ca83030cd6 0xeac3a5873e99ef) (w 0x34266da82808e97 0x33ea68dc2051ad1 0x1a0c4294cfb8b9e 0x5dc2a94683902e)) (q (w 0x12bc08e8d2a9a4b 0xcf43fa4d2b896a 0x1b0c356888e8feb 0x42e5d8810a9a5b) (w 0x1e5a6afc1a50941 0x1e5e3808e8b1daa 0x1e3247cc8f91439 0x1caa085c8cd0216))))) (q (q (q (q (w 0x1d442fe4d699d66 0x3a2c26887a28bfb 0x10e4448850708d6 0x35062e78d409b0b) (w 0x365e3f88adb0eb9 0x26bc0c74da98a5e 0x235c54983029b5f 0xc946438c5b0b6e)) (q (w 0x6742f68bd50636 0x19cc2c9821d129a 0x12c438f81689527 0x2be428a86e68e3f) (w 0x3ad453a4515859a 0x1b7c3f146e7859a 0x29d642388630f62 0x1e8c41c86df0fa9))) (q (q (w 0x187442246df89a2 0x2be63eb861d8f4a 0x29d43aa86df8dbe 0x45a5eaceb30eb6) (w 0x760768459003a 0x19cc35d8d6517b1 0x740048d6583a6 0x1b7c53a401d959e)) (q (w 0x40236fceb30eb6 0x2be453ac5071952 0x3acc395801d0dbe 0xc0429986731722) (w 0x183c2958b2b0466 0x14bc1fe8607086a 0xbfc4c28acf156a 0x4c43b1401d96de)))) (q (q (q (w 0x20bc3f68801059a 0xaa431e4acf908e 0x1e8c74187ff1953 0x3a04654880c9b6f) (w 0x36846db84d10f62 0x19cc759872b14ea 0x8c014899a94eb 0x29d407784590656)) (q (w 0x740858251159e 0xbfc29585330ce6 0x8cc5958b6f0602 0xff4303860f130a) (w 0x324200ecab50a5e 0x2455d8c5b184e 0x19cc6e680ef034a 0x266e00e8a891656))) (q (q (w 0x29d64ce89c7012d 0x309e3fc8ecb0f95 0x309c4c5895705bd 0x25e416fcac3100a) (w 0x45c08a804102da 0x1c0648a75033a 0x19cc544899b1722 0x8cc5b782ff0a66)) (q (w 0x10d42958b2b130a 0x2ad429783fd0c0e 0x35a4080499b803a 0x2f54584850c94eb) (w 0x8cc36f8673044e 0x89c6b4876e844f 0x14cc36f88a314ea 0x14ac59589850466))))))) (q (q (q (q (w 0x14bc1fe86070c1e 0x592113c99b156a 0x51e0a58147009e 0x7b60d281ed1741) (w 0x1fda36fc5331512 0x723b7c79b0552 0x89e49882270dbe 0x57a36fc16f1241)) (q (w 0x187416a87bf02de 0x42c5c887d7019a 0xb343b142d58fda 0x1fb409882d51002) (w 0x1bfc1138847105e 0x14ac59589850466 0x14bc1fe8607086a 0x14ac41f4227956a))) (q (q (w 0x2c4c5f788a085ab 0x6740fa818f1bce 0x74c33986bb17b2 0x20cc299885911ae) (w 0x89c00e852f1512 0x7616a8ab5130a 0x1cac47e8ec910b1 0x25e44518bc10202)) (q (w 0x15f40ce818f1c4e 0x296446b83e7089a 0x14ac29785330ce6 0x70c34641f5803a) (w 0x15da113c19d16fa 0x16dc0c785931c36 0x1d2a2c9c673196a 0x205c3ed829f08f6)))) (q (q (q (w 0x18763d4885710a6 0x180c18d8b3d08b1 0x1bfc339866b0606 0x1a3614f863c8637) (w 0x1ea442b847b0fb6 0x1bfc299861c8e97 0x164c181492184a2 0x7437f89210e82)) (q (w 0x191c22c41f583ea 0x110c5b845938c0e 0x3d433985750b26 0x1aea323c25504a2) (w 0x191c22386510ae2 0x7da0fac1f511ae 0x10467841f78082 0x19cc7138bd11bfa))) (q (w 0x181c004818f18ae 0x123c3398aaf04aa 0x191e29581f5160e 0x389c5e8896303ed) (w 0x191c22788d70426 0x2c1c557848f031e 0x14ac0fa801d0ce6 0x3ef))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,792368073669318855703874707466),(14,8966135555948604465332),(23,5679728347962234942316563449118726),(26,62871559003791606865297543),(33,53199119357152700186869899),(36,100957481194278136622710854),(51,76171514118675878886400139),(67,2877773149089082458118),(78,114910240563337),(84,1094495120471548039),(88,7674638256168789745799),(89,36558171682005433899783182154179158156),(91,563009333223759931),(94,916177787583101432530488442964),(95,65289816489413132611166344),(96,990879889489027212),(102,133605830647955),(103,8966135555948537143477),(105,126037194979180309236654106),(110,8117409665079062012051),(120,8486488680436113793171),(124,117659959230615),(125,12618090910408166268998),(128,106394622792125097779667036),(133,1581239),(153,708128906512173539397554290694),(156,1094496220117393614),(163,66498963696978243997565074),(164,74962256289212361784475745),(170,127005405356167),(171,133603213508762),(179,2342938),(180,19193348110),(181,2342926),(190,9335052420824926757018),(195,222104838832168),(207,1121499123834757255),(218,563016481593196636),(222,534850550014494001255939178630),(229,234211372765085706),(232,8707705472689860870283),(239,61146921975063847792725458119500890152),(246,8523413698178971000966),(247,103372086837123639960862807),(250,330792846689907232601691708583463028310113),(251,338961617439422911176000807696936580726881),(252,118210050842771),(259,14316114619604186660881),(264,4132304886632550826000),(265,130854837248173),(274,139104932995265),(275,601710798702375562422819037318),(276,12953395345),(277,1121528814339891369),(278,73148203422957272563351750),(279,16174817425),(285,17833685210871661313736710),(288,133603213631627),(290,118209782390931),(295,12322933991431280402446),(304,34456636623030742931537938),(307,14020088496554242416693),(308,75264118786712700137881800),(314,1139543211641471157),(318,11437499272096421175334),(330,1842038771873669164),(336,1441187618846318617),(362,14967038048),(363,50583642456090),(364,9150449853946866901047),(365,16040599723),(367,5111781306086636781349894649249842),(369,14905532195049333653533),(370,37478951172067865624117276),(373,347),(379,106114684526745),(380,16174817440),(381,216059672625224),(392,59485062437019035034756677438475403335),(393,30830486416546749686562822),(395,589329282357264529294382735502),(397,2821381868102278120628330756325637748931584150),(398,999917328266371207),(413,905332936777318548),(416,8855446081008154804368),(418,12322888959833724805134),(420,8154379702874804502676),(426,7464233779847732961745848897241160),(428,123708950913169),(429,999920078253867147),(437,940872213068901044927098134600),(440,589326562237272402432670392518),(441,136904768757913),(447,1080983769819512859),(454,1504246261309063238),(455,1504246261309063182),(456,1504246261309030414),(460,936862535504150670),(461,1117015863091470423),(467,13577366650333038239821),(477,71939572782774669333356749),(478,8892402629995583348912),(481,9298244502719494168718),(487,123709286916241),(488,132505379938449),(489,132506252378321),(491,132506654941329),(493,72543740504141109051113629),(496,1080987069898670224),(497,1008923428546789520),(498,921065172587917929112461074484),(502,856689267197407851383156326406),(506,1085498363892015185),(507,66496823744058005491163275),(517,4908912643605202259443826875285704),(519,1121499123834839191),(524,28110587807869520008265734),(526,16980533441),(527,14905261979072161218600),(533,4464634536726975152184),(535,8302034749395301539980),(536,76473745663671322218782898),(539,73752592536779443454320793),(541,1540279456911474758),(542,53332421566489),(543,188022394642502),(544,188022327492678),(554,8191327264458147504329),(558,69521425950599287018021014),(575,68010268698602847581364384),(578,1585329197751664657),(581,1121518367436062921),(585,1085491220153868441),(587,1532074),(592,136901748514982),(593,41210895639958182262732954759022772376),(599,1558296054712647754),(600,1558296054712647706),(601,1558296054712582170),(602,1558295504352788506),(603,1099011914909606109),(604,66801232157986431163744398),(605,9003105604190109917365),(607,8781686107067412463784),(620,614090803558139192279956045990),(622,1837521980522823709),(626,29017651170518961222123548),(632,139104932815061),(634,139104395944141),(635,121510733349021),(642,139103053611165),(643,193520556802128),(644,124523824041332732282282032),(645,508950192964730897),(646,6510313552),(647,71939277553793147855814795),(648,133603213418630),(650,73446855664506345747865648),(651,9150566911255912357917),(652,1585333595798102089),(653,53332488618010),(654,100953792403915795887415310),(655,100949106403997718168084494),(656,157236270161934),(657,113810863341703),(658,712730),(659,1139531660124684344),(669,62870636594536924620898443),(670,193520556802136),(671,35737886392334),(672,508950192964698129),(683,1013431975439179921),(692,102816619528342),(700,8892371099301103386793),(705,36573880323514957748928556),(706,53330676514872),(707,37783396483989687744757812),(708,68723839205405),(709,3579082729848245289008),(710,1080987069696835665),(713,616567590404861635698158518422),(716,19193618461),(722,1117024664621465777),(729,4132561606655254822952),(730,37480722235161870351269932),(733,75264524673627467636146349),(737,1139532766214004890),(749,3758546994),(752,1139544862318518449),(755,15906513073),(759,1094477526070435974),(766,15385566405971925458994),(779,309521584144435491192600977448),(780,8523413693231168700599),(781,19647221532260593261690886),(782,626472622134646586668307644513),(789,15101075601),(798,66528238829624),(801,1020159311048953521966351392824),(802,37783396497502685851615297),(804,1121530463808970968),(812,842273747176325286),(824,424),(827,213856219643910),(828,37783212016548400826384464),(829,216055242899462),(830,8781623074816718921863),(831,102816619585650),(832,213308745809960),(833,1585399024054968408),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(838,544999332492271641),(839,432),(840,3547451),(841,1292671638768943164),(843,9298276039463032750258),(844,3481873),(846,3350805),(847,3514649),(848,16308986039),(849,3416349),(850,436899746691629073),(854,3514655),(855,136353804386393),(856,8781519472781151027339),(857,36270136028414079079350296),(858,420),(859,213310893555784),(860,3187043),(861,122608097214603),(863,136904768675993),(864,139104932790485),(865,428),(866,8117346601489736605841),(867,34456525915544701768908806),(868,3383607),(869,120407060603014),(870,517946396431958042),(871,3547447),(873,76472860129882690087739565),(875,3350841),(876,2398346977998832795674),(877,3416379),(879,106114483200153),(880,1269774),(881,136355885244595),(883,73446855664506345747865614),(884,1504253408134668358),(885,76468727491679102341414960),(887,3547457),(888,826971150172988688578250342470),(889,1121528813870252208),(890,37480131907821365445066780),(891,3318099),(892,222656742391880),(893,224306009833544),(894,63779392602162),(895,133605629862103),(896,6510280784),(898,436899746692022289),(899,3481935),(900,3514703),(902,5906292806),(903,186368428949510),(904,3383639),(905,4243188036700694315095),(906,3514711),(909,36271058496239748084465688),(910,231450956193830),(911,414381199000289294),(912,3514715),(914,1071983720075436198),(916,1824024375511933004),(920,4464634540575601393744),(921,623996742093050392255105949896),(923,623996742093050392255105958088),(925,3449191),(926,33853797224871843798065196),(927,4464634536726706651192),(928,1085494518957662409),(929,4132561611054912176172),(930,7627097208897392872371151748735037),(932,8781650092566124880007),(933,1116992773347508321),(934,544999334170386520),(935,391843957598208026),(936,3416435),(937,3449203),(938,68727262249052),(940,1441187618846343197),(942,1288149350664855566),(943,1040449725315760270),(944,563016481593065532),(945,32989308665882),(947,66524816007216),(948,119860593377424),(949,32989308600346),(950,3416411),(951,9150422813657874776121),(952,35738087718941),(953,157236270391325),(954,626472622171621152804904214728),(955,8781650092016235233422),(961,15101075613),(968,4243188036150737166365),(971,9298122869241979609168),(972,1116992773347090489),(976,1117015867252736089),(983,12953395360),(986,62129386946608),(989,1139533316036714669),(995,132502560841867),(999,1116998272919207993),(1001,9150593984536427307062),(1008,1116998270905163831),(1012,76472860120839754557309066),(1018,131957033328807),(1028,103372086783084849256923200),(1031,856730677555863171585989828686),(1044,1094484123408851079),(1057,129666223386726832070721624),(1062,1441218405574451217),(1069,133603213631635),(1074,12322934001327489499206),(1075,626471715514091378788045381792),(1076,71939277603337694646222986),(1077,3383583),(1078,2629919),(1079,292766964819116057),(1080,8892330556458291216526),(1081,76472638732920062094139546),(1082,1139544312226996437),(1083,4169319980767075581969),(1084,626472622171621152805172674760),(1085,19193880635),(1086,10552654622728702066785),(1087,37481165033591828967596120),(1088,544997684231733304),(1089,3449209),(1090,596759038729620380977033912376),(1091,1008908577555570715),(1092,119311441690777),(1093,53332220182554),(1094,103371644061172647422779471),(1095,157244794028188),(1096,193520556769360),(1097,13872496542763753201752),(1098,1035947773545725979),(1099,1080977169931051100),(1100,1288155949748682854),(1101,589329282504743856256118620215),(1102,1585335794821431325),(1103,871585959134110393705593700449),(1104,68725987041360),(1105,9150593986733437321306),(1106,66527433523256),(1107,5792971277609987088524),(1108,68725987016733),(1109,1117024664621293736),(1110,74962330121229603585056975),(1111,1121528812863643852),(1112,111610229284998),(1113,71939277598836844201033870),(1114,119860392173706),(1115,116562259992721),(1116,8191345281055679725702),(1117,3547423),(1118,12282151047),(1119,12282175623),(1120,8486466123397394456592),(1121,133603213631658),(1122,8855419025868775497821),(1123,9150621010532305518689),(1124,1288082825849528379),(1125,8855301932278463569979),(1126,1581201),(1127,100615717068947),(1128,62128917250127),(1129,4464621025927824416824),(1130,1540294300318351379),(1131,1094477525801844870),(1132,71939388301816535211712654),(1133,11437526296992653131814),(1134,136355079839911),(1135,139104597434539),(1136,1581225),(1137,725165861937872960),(1138,1040449725315334286),(1139,1013430325634900122),(1140,1071957328037863559),(1141,75264524637605818181296335),(1142,102815814008966),(1143,102816619380870),(1144,3121505),(1145,3514721),(1146,2892097),(1147,37782510941179012280967216),(1148,8486484176278274039822),(1149,14),(1150,3383643),(1151,3579078226249758760989),(1152,999912930287337614),(1153,3099395317540793450536),(1154,1139534414675706009),(1155,1040449725382910154),(1156,139103322218696),(1157,981897980947857467),(1158,1094495120471548102),(1159,123709286916303),(1160,8302034753246746378393),(1161,1400688207951519800),(1162,139104530211029),(1163,3449175),(1164,47834259308558),(1165,8855446079355061403737),(1166,37783396492986990186659865),(1167,13577312604388730871887),(1169,139103053766856),(1170,1089973926376087722),(1171,3416445),(1172,136905573982361),(1173,9150593972441799458873),(1174,126457662332999),(1175,139104933011672),(1176,1581236),(1177,13356163207),(1178,8191340772507981660298),(1179,1818831),(1180,1974465),(1181,1139547611231699122),(1182,1071953478740492422),(1183,842273747645841542),(1184,1843407),(1185,1071983717189550222),(1186,72846562295386971605172393),(1187,1139547611231748312),(1188,360331405865205777),(1189,76170370064718250629636177),(1190,132506654916777),(1191,15101075609),(1192,155),(1193,8929210537655454359691),(1194,127005875323022),(1195,1134992872366907451),(1196,4362567728),(1197,1540357522237046863),(1198,13208413754460270542886),(1199,121508115734677),(1200,9187559527530716823696),(1201,116560246309013),(1202,6107389966),(1203,1071959527463723147),(1204,9150670557824788332711),(1205,1035930179346415643),(1206,282274207382060619373490593802),(1207,136905506881749),(1208,102816619372691),(1209,1085498366644265136),(1210,4868367632043137972941084997845134),(1211,3481969),(1212,1135030266030686301),(1213,1080987070167130256),(1214,1089973926376145066),(1215,8191336267258549878922),(1216,6494024117452704669832),(1217,9298244511517264707756),(1219,623996742093050392252958212264),(1220,53332220182542),(1221,4612231007314788229180),(1222,1958115),(1223,1918659564040838266886),(1224,14020088509751603503133),(1225,54407565543407564495143048),(1226,136352327213111),(1227,100615380688935),(1228,13651153631026661179442),(1230,1071958977036796042),(1231,71939794058111516729417809),(1232,10469466139),(1233,1139547611097399503),(1234,1441218405574565936),(1235,79171347513423),(1236,73450471757835527735664806),(1237,1117027414004408500),(1238,136904768757964),(1239,139102986346675),(1240,990912328974688403),(1241,9298086840439994327101),(1242,11585073225236054728730),(1243,1103514961828012178),(1244,1071949631187984399),(1245,16980344941),(1246,1085491220020134095),(1247,1071957327970705550),(1248,69521425950599287017750662),(1249,1094495120404332698),(1250,123709890977992),(1251,7969682573058819367055),(1252,8855301946026721869968),(1253,114912791191690),(1254,1585399025061601359),(1255,134704738697416),(1256,123709622509772),(1257,8929206034605582499975),(1258,136904298930380),(1259,13872496542762007986201),(1260,1135029715536191581),(1261,596759038323855116184355176624),(1262,9335151511562608091308),(1263,1094477526070542490),(1264,1013431976714641568),(1265,75264192524144450668519590),(1266,8966117539351138853014),(1267,16175128798),(1268,8966135555399117086874),(1269,139104597319899),(1270,436899197540294685),(1271,999919527894032538),(1272,19193847834),(1273,1094498968359362743),(1274,100617461899411),(1275,27506272503542194532073478),(1276,5792966772361025167496),(1277,8892380108697233653930),(1278,27506161805062804009533446),(1279,188030850367570),(1280,1441220604597829661),(1281,71939277603338244805198022),(1282,9335065933272942092441),(1283,9298244511517265076432),(1284,1121528813870252205),(1285,436897547668373521),(1286,12953297049),(1287,123709622419609),(1288,1071958975426150439),(1289,8965941876972418564230),(1290,1040430481446068370),(1291,134702725243019),(1292,53332421574685),(1293,68725987041368),(1294,100953792421997814362005518),(1295,1040449725517127830),(1296,15237573608169932406810),(1297,15503646896),(1298,1085498363221254286),(1299,106114214731921),(1300,157242646298715),(1301,1121529362753675410),(1302,100616656593031),(1303,37782510950181813489213480),(1304,981870490337632272),(1305,999917878962176135),(1306,19193782289),(1307,69521425955105635693084872),(1308,569519823360496332880223518854),(1309,136905574064343),(1310,1121520017039089872),(1311,1067476821644869837),(1312,132504104468625),(1313,14161469587),(1314,136904701575337),(1315,71939646596776410226475208),(1316,8781690634858376126599),(1317,9335174031210750632136),(1318,3579064711051689263152),(1319,1080992019110232231),(1320,14020647011082119643196),(1321,1121529911972389045),(1322,1558296054712582203),(1323,596759038323855116733842325664),(1324,9298276039463033012434),(1325,120409074057373),(1326,1121515066753458342),(1327,136904701427881),(1328,123710025179329),(1329,8191340770307683311763),(1330,1094477524325580934),(1331,100949475365906288218857546),(1332,1040450275608510671),(1333,1040450275608486038),(1334,157235464585233),(1335,1441187618577842201),(1336,12282380423),(1337,19193929742),(1339,26297235985448724523532298),(1340,8929305125891811532982),(1341,9003105606939157643476),(1342,76171477315273469722001586),(1343,1013431975707648145),(1344,75264155680200297666764969),(1345,122607828861094),(1346,103373709524536906742358092),(1347,1049465722005545138),(1348,127008761372807),(1349,118209782145162),(1350,9150666047630171045977),(1351,133603213631642),(1352,9187573047126564462797),(1353,8966203114341598421161),(1354,26),(1355,4362567736),(1356,68010268703105896915665053),(1357,1071953479747199122),(1358,76472675203001666765471800),(1359,292764765796040742),(1360,37783101318056363772248104),(1361,616566986126441793166385987784),(1362,132506722107568),(1363,12550619187),(1364,66498742309027761852973196),(1365,139102986576077),(1366,1121515067021893786),(1367,9187550532427432255689),(1368,9335137999660925690013),(1369,292766414593564686),(1371,8191327264457341984921),(1372,972895730905047175),(1373,127005875314838),(1374,1121531011685253288),(1375,1135039612752363721),(1376,130305953980587),(1378,1878120897555611674),(1379,4362534960),(1380,102815746990219),(1381,118207768879242),(1382,1585320401255915597),(1383,76170591758956944251682866),(1384,68723839295536),(1385,1585333595798208599),(1386,213858971246598),(1387,13577366650333038387277),(1388,8929224050653896777929),(1389,287),(1390,132503433453707),(1391,599230082477750452835446833290),(1392,599230082514666463382942105804),(1393,133603213631654),(1394,157234122432526),(1395,16712106073),(1396,8966104026902922125513),(1397,76171514204273412018692263),(1398,136903762043084),(1399,1121523315976560841),(1400,136903761952921),(1401,136905372786904),(1402,136905372664009),(1403,1441220604597854264),(1404,9150593966942228054066),(1405,139104932921525),(1406,139104932823221),(1407,6937411063155531667585166083743820),(1408,614091105752682590642139422918),(1409,139104933011688),(1410,73148314103421714820661446),(1411,9187519004481060266153),(1413,136905506881717),(1414,8781636581217151434894),(1415,1121529911972421813),(1416,53199119357155448965939336),(1417,132502762373262),(1418,1044962122311327951),(1419,1139547611365736648),(1420,1139547609688015048),(1421,12550594707),(1422,1396182411850997801),(1423,5608458770086332391440),(1424,12953264273),(1425,1842034374364004401),(1426,12953297041),(1427,143),(1428,1071983718196101225),(1430,1117015867454570701),(1431,1094477525197996179),(1432,1099011913835520147),(1433,8486466157489234174016),(1434,133603213394067),(1435,4868332964280543353680240044605467),(1436,119853277700121),(1437,8523368657784717525126),(1439,8560262142083443261511),(1440,589326562126542396194884272263),(1441,9335169527061635563692),(1442,117657945956491),(1443,1540294300586934359),(1444,1585329197751697487),(1445,13577348635934461657136),(1446,100949475365900790123339790),(1447,1094477524124123270),(1448,19193847822),(1449,139104932790453),(1450,139104530170037),(1451,9298239990318202888273),(1452,1121520016837714127),(1453,9335137992516986142927),(1454,7708187235346473669495804486451260),(1455,23878683279861125979897871),(1456,8781618566815152193671),(1457,224854087524358),(1458,1441220608355999797),(1459,14020966716625669070901),(1460,222657211752454),(1461,123709890822301),(1462,8302034751047790559389),(1463,133605831155925),(1464,1121529912375271603),(1465,554655171795265149568866713736),(1466,130853696135307),(1467,999912930287337611),(1468,981904030141407378),(1469,8486434619096227233926),(1471,1013428127618662560),(1472,139102986313901),(1473,8191340741714340675671),(1474,8302025739450220486801),(1475,12550750355),(1476,9335052420824927109274),(1477,8191327264457341853834),(1478,1139547061341700269),(1479,98416425255046),(1480,8966135548799832473746),(1481,130304208887976),(1482,1049465170840576134),(1483,1094498968963571890),(1484,73450582456316567458594962),(1485,136905573982412),(1486,12550619275),(1487,8781487949231282012295),(1488,15503646870),(1489,1085498367650668686),(1490,8781654595615459770534),(1491,120409074057355),(1492,1040455773166624934),(1493,931005871208085898440947269720),(1494,103371201321342812893675584),(1495,111829918476942290041921591),(1496,647185),(1497,1071983720074961031),(1498,13872514559911175979064),(1499,13651396827605965365330),(1500,1089992620221554834),(1501,16175055055),(1502,8302034751047723122845),(1503,139102986543277),(1504,16174768301),(1505,355820108650045488),(1506,1859699),(1507,1049465171377447046),(1508,7969898747490334834823),(1509,13577312602188029632529),(1510,927843788289327131),(1511,1080966175620202523),(1512,1071959527262396555),(1513,72846562074686396581355654),(1515,102814673158278),(1517,130854434504877),(1518,1139547061408858292),(1519,1585333595798167632),(1520,100617260572807),(1521,932338592495321231),(1522,71939609680763667063554182),(1523,102816619348106),(1524,995415378779332754),(1525,12550774938),(1526,102816418168986),(1527,1080977169931051089),(1528,1139531116678127770),(1529,9150287705671201398812),(1530,9150566928848098377817),(1531,61151627521332319459810089664795762760),(1532,1085494518353567920),(1533,8265123232005697019962),(1534,118209782366343),(1535,133049296560245),(1536,1139547611231699154),(1537,9298194960917522554973),(1538,98967926169768),(1539,139104933011692),(1540,435806883542358030672054009992),(1541,102816216883354),(1542,27506272503543844001349638),(1543,139104597442732),(1544,29319735037954828017942534),(1545,134156727574675),(1546,1135039612819210412),(1547,1013432525933666450),(1548,127007485984903),(1549,1071953479680008327),(1550,8781492451183453946001),(1551,80274080784518),(1552,130853696102535),(1553,122607358894215),(1554,133053390708905),(1555,138550948626556),(1556,16174710961),(1557,100615582834826),(1558,71937469561179452394815622),(1559,9150593984536695742522),(1560,130307094585510),(1561,1071983720075411639),(1562,1071958977708130470),(1563,13577348635934797389872),(1564,517964540790104090),(1565,1121528814205984944),(1566,6510313560),(1567,8892344075504718643412),(1568,4243142982560129671197),(1569,15089729414860783288337),(1570,981896331680506002),(1571,15503966415),(1572,1080981022584717456),(1573,12765664862997775466522),(1574,1121523865665396945),(1575,8781487949233832460460),(1576,70428415494743934782554318),(1577,123155503587415),(1578,123159664853081),(1580,12953485480),(1581,130853696225419),(1582,623997044361407791257596911796),(1583,7969961806681882173575),(1584,76472675432724834878128272),(1585,1071984816231358606),(1586,130857521455246),(1587,1049431081818857606),(1588,9298280541963953766569),(1589,8892317018168329642123),(1590,1892574),(1591,111611974221965),(1592,8080574712181725282452),(1593,1013430323420307610),(1594,53332488609809),(1595,4381461043096104420541146531512456),(1596,1008925627905581208),(1597,188022394642514),(1598,8486502173637977514081),(1599,102265051635847),(1600,9187491980682728808593),(1601,9298086833846011830353),(1602,7600761199081552486428),(1603,1071987015925760166),(1604,12282093703),(1605,626470808192510343313691885772),(1606,95119232614534),(1607,1292583126337929242),(1608,74962256325246109491724454),(1609,1288168046524317820),(1610,614086269754220192650973413528),(1611,113256610586695),(1612,15101321302),(1613,999913480378310791),(1614,133602945179814),(1615,8781487939886037155975),(1616,8486466127797655748697),(1617,136354877808745),(1618,13577920657409239023664),(1619,134702188298408),(1621,1013430877135913114),(1622,7674777876552794341512),(1623,8855274888140710928435),(1624,100617260703894),(1625,118209782366361),(1626,139104395952301),(1627,130304678707373),(1628,842273747646120104),(1629,1103514964244193426),(1630,1794255),(1631,309519165554836406650746077233),(1632,13872496542763753201720),(1633,12618090917005437362255),(1634,224852074258438),(1635,8191345281055143190685),(1636,100615582793866),(1637,34759827421229969580310534),(1638,9150233614644098236432),(1639,133603213631623),(1640,842273747176325270),(1641,842273747176317063),(1642,279803768429039432424491483185),(1643,9335174029561080225960),(1644,1094495120403939478),(1645,12618117945200271351833),(1646,15101321306),(1647,1044959922549473415),(1648,7969817682696907923591),(1649,16711819465),(1650,7674777890850203615367),(1651,113811266019463),(1652,9150449830856921317392),(1653,96723363809152957745594416),(1654,126039482375448200147902523),(1655,9335169527061635563697),(1657,15503646898),(1658,589329282504815960585776996486),(1659,9335174031210549403860),(1660,15973703895),(1661,1761487),(1662,62476251402708055010567876863376916520),(1663,1396179110363332663),(1664,1004423126850265222),(1665,1094495120404078731),(1666,12282306710),(1667,12550774931),(1668,11438053213201253146639),(1669,119857236893723),(1670,9335065933273478963345),(1671,1121520016703529171),(1672,71939572589096242768863366),(1673,102262299353139),(1674,66498447125093785481150608),(1675,8781487945385004818567),(1676,1396179110363324454),(1677,130853024178191),(1678,1441187618913443865),(1679,9664323599),(1680,138546586230899),(1681,1013431426757140633),(1682,8302034753247350628509),(1683,1099011913835569335),(1684,157236672815133),(1685,104577987061911124087291978),(1686,14631256220),(1687,19194404878),(1688,73451025034039356531458193),(1689,12081045649),(1690,1837537373954220104),(1691,127005875183751),(1692,837770148085809267),(1693,102816485163155),(1694,74962256325246109491708046),(1695,157236001726493),(1696,113811266027659),(1697,69823805015486530030190735),(1698,37782510950181810334679046),(1699,309521583996843517607345029160),(1700,36573105438660073663946796),(1701,8781582526474334847111),(1702,1071970523050016903),(1703,136905574195431),(1704,136905574064281),(1705,623997044324505297013454536875),(1706,8892402629996791070865),(1707,235851754471504),(1708,1013428677374115933),(1709,8302034751044568981649),(1710,1013431972486389905),(1711,136904701337783),(1712,8966135553199758000274),(1713,1071958977036763151),(1714,8486506679439849513094),(1715,170435509936178),(1716,353),(1717,1974494),(1718,1562811199614845007),(1719,563003283695091741),(1720,563003285842821179),(1721,534854781217969166509856063622),(1722,136904835883177),(1723,8302034753247350784207),(1724,1013430877135978650),(1725,8302025743848803926161),(1726,234214121544155146),(1727,9187564039927511089312),(1728,1013431976714248337),(1729,139104933011676),(1730,106394770266968805148909648),(1731,2176950012070290743302),(1732,13209463093723271061542),(1733,14020088509750865256508),(1734,9187491980683265704093),(1735,950361788171845811),(1736,1612380482799722566),(1737,932347388588277895),(1738,136904701452441),(1739,119859250954254),(1740,139103322087597),(1741,1441218405574606903),(1742,9150404801458388541468),(1743,136345952133207),(1744,9298276025712023183453),(1745,157236001890321),(1746,9298276030114096889970),(1747,29058850842),(1748,1004420926887133198),(1749,12550643851),(1750,932347389729128583),(1751,1139531664017686696),(1752,1071970522580172935),(1753,152283568488454),(1754,130845172359183),(1756,11438053212651161788431),(1757,932356183070220359),(1758,1121529912979284181),(1759,1094498968694833299),(1760,7969754632302258978961),(1762,27203745788116975902408719),(1763,136903694819497),(1764,53332153065545),(1765,9039746863817274048646),(1766,1094498968694874259),(1767,1540294300586926150),(1768,19194306647),(1769,157242713587799),(1770,157240632500311),(1771,238056818229335),(1772,15101321294),(1773,28790415374),(1774,122607828861097),(1775,71939646596776410226499790),(1777,8597191663976556691608),(1778,9335174031759701098648),(1779,1071959527262396558),(1780,139104933027954),(1781,76473745663672971553325268),(1782,102816619577490),(1783,9335137999663073198253),(1784,1139543211641569480),(1785,113257281757265),(1786,9335174019114981859481),(1787,9150404794861318774800),(1788,9298140903428007264320),(1789,9298140877039728304144),(1790,134702188167317),(1792,1080983767806246939),(1793,134702725242907),(1794,36271058496239748084457496),(1795,9150512907648506642489),(1796,1103484724587069594),(1797,1540297598853333017),(1798,13577312604387119996945),(1799,981887534513750154),(1800,544988885588344887),(1801,745531),(1802,133605092679827),(1803,8043708259921358897230),(1804,235851083300934),(1806,8302034752697594937544),(1807,7600743172038122463310),(1808,1094501715594895529),(1809,1121515067021893659),(1810,10469728283),(1811,842272097640358027),(1812,810742501195522185),(1813,8117346603139205382289),(1814,119857237680263),(1815,6493974569610130817105),(1816,119859250946183),(1817,837769592356388891),(1818,1089988763742593050),(1819,136905372663977),(1820,534850549461091679044518412422),(1821,911196412064095052748571549750),(1822,139101979648157),(1823,8117382631936224346265),(1824,14967038030),(1825,14967038042),(1826,1094492919233421465),(1828,69520872422160888706982022),(1829,133603213615258),(1830,131947905556559),(1831,522480784801194034),(1832,207996898847140476067099541544),(1833,138553095626845),(1834,9003105606937009897652),(1835,1121529914053157045),(1836,1751950284638208006),(1837,990912328102002771),(1838,1558296054712647739),(1839,106111194562672),(1840,1139534415682281617),(1841,8228216246803560079508),(1843,10552672619530864517134),(1844,136353803935833),(1845,132504104411152),(1846,837755302261776400),(1848,139104530333877),(1849,1288115264999251996),(1850,981887535050621074),(1851,8855473044873370263623),(1852,9150512885652569923662),(1853,1117012566838542363),(1854,9150422813660022513722),(1855,1135026965348057115),(1856,9298275989428407902297),(1857,9150589446846235230297),(1858,10552465453950152925262),(1860,103373709506519209161089050),(1862,54407565547911714012545164),(1864,626472924476808986263375126680),(1865,517963990832963643),(1866,856757880895007686586844962842),(1867,50583642456123),(1868,8228229759254796968089),(1869,133603213631638),(1870,157236672978961),(1871,995394484165582994),(1872,1103514962096447634),(1873,981886983817609243),(1874,71939277558301698171478183),(1876,123153423212631),(1877,9298167937122211668057),(1878,104575478007447087783305231),(1879,127007485935751),(1880,136904701575369),(1881,413),(1883,9187491980683265974429),(1884,8855419053355559501905),(1885,8302034751047320739985),(1886,139104932987061),(1888,1278043),(1889,15973753047),(1890,1786012),(1891,1786042),(1893,483357),(1894,1837521980254511180),(1895,103371201177185291808202806),(1896,1288165843339771995),(1897,16175079639),(1898,68725986951197),(1899,416),(1900,56630755123279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442714,get4 s2442714 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442714 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296433681e917b5 0x84c4b181831cc6 0x1bfc3398e2717a2 0x235c0c7852b003a) (w 0x19cc11381f703ea 0x7d6544852b107e 0x394c4298d6d0961 0x205c15f811d1066)) (q (w 0x11342ba893b0b1e 0x14bc30683e70ce6 0x32dc33641f78a66 0x18d40fb883e844f) (w 0x15f40df818f044e 0x1834304844d0aea 0x1bfc295867303ea 0xf841c141f5803a))) (q (q (w 0x13c54d821503d2 0x7de622814b039e 0x1e043ca88f70f0d 0x252440b46478efe) (w 0x1c1672987049243 0x20443f388f70ff5 0x191c4908e7f0e0a 0x7fc102821517de)) (q (w 0x1ac61a780590d62 0x1c1640881310fcd 0x39fc1bf8e530cf1 0x247c429467997de) (w 0x205c0b486ab12ee 0xf841c185ad0cf2 0x1ac4030807b0112 0x6fc0c7857f00da)))) (q (q (q (w 0x1fc2030c57d0aea 0x19e6419806d8262 0x2a2450a80610011 0x18240fb893b0c1e) (w 0x163c00e8aaf0606 0x15f42ba81bf031e 0x7d43068407089a 0x14cc297852b0dfe)) (q (w 0x186295883f0ce6 0x214c72e85b5123d 0x13346a441f79066 0x207470b8641099e) (w 0x1db40fb88110fa2 0x1d1c35a88831dae 0xcbc2c887f11d66 0x2efc18141f78afe))) (q (q (w 0x20fc32a81d703ee 0x15f42ba81bf031e 0x14ac1f3844d0ce6 0x113c14585330a5e) (w 0x182430780610d2e 0x7d400e86ff0c1a 0x204c28a87e680c3 0x30cc12b41f79022)) (q (w 0x7d4030844d080e 0xa1418d42578ce6 0x19cc2dc85bd1922 0x1bfc30f866d0312) (w 0x15f4229828c889b 0x19422dac6730b23 0x15d22b8c4470ae2 0xa142b885758b26))))) (q (q (q (q (w 0x16422c9c6730b6a 0x18d4226818f0342 0x18400e86730b26 0x2be2226c2570c0e) (w 0x63c0e281170e96 0x15dc30f860f0466 0x111c3928303177e 0x1bfc29586730afa)) (q (w 0x2e4406480c3003a 0x181c03081f5089a 0x1d046f8457784ae 0x63c5df831a8b23) (w 0x187c2bb8591033a 0x324303801d0dfe 0x7d412b844d1722 0x19cc2ba431b80c2))) (q (q (w 0x20fc6ab86dc8aeb 0x20122bbc7f10562 0x15dc2c8c7f112ae 0x72417a815d12f2) (w 0xe0c0fe83a3013e 0x267404b8073042a 0x1bfc29586731862 0x15c4297853306c6)) (q (w 0x2abc0c783030aea 0x32418d8a59160e 0x1400380cd0186 0x8cc12b844d1722) (w 0x7433981f500c2 0x20bc70987ec80c3 0x37f46df80e480e7 0xb340988876813f)))) (q (q (q (w 0x210447187ed0f12 0x5b44178813108e 0x1d74751816883eb 0x101c12a860c83fb) (w 0x19cc5718c4e84af 0x26a44f9431b8312 0x19440e1831a889b 0x74224844f14b2)) (q (w 0xc6e0cc828d0332 0x80c2b8c0550295 0x19cc0b1814b00b6 0x6140a5815e8aeb) (w 0x15d4035c06f00d6 0x42c29786ff0a56 0x63c6e680e3089a 0xa34077801d0636))) (q (q (w 0x26740e782028aeb 0x15d46d4807b0aef 0xc6c339844d031e 0xa14227860c889b) (w 0x164e226828b0aeb 0x201468589570db1 0x32340ff87f1040a 0x8cc0c7810b0346)) (q (w 0x19cc6d4807b0b26 0x14bc226831b1b9a 0x63c10a88968b27 0x2c4c7298233159e) (w 0x2b3c33981ff031e 0x1b9c40245b58466 0x216434bc8330fe2 0x284c2da807b0d63)))))) (q (q (q (q (q (w 0x14cc3048233159e 0x68c18d810b0a5e 0x11622dac44d0a56 0x123c35f8603172a) (w 0x68c2da86351966 0x15d4030801d0a66 0x73c0a545b5889a 0x8540a5c1ff02c6)) (q (w 0x5940c28c1f00d6 0x63c085806b0346 0x14ac37f852f0ce6 0x38c2c9844d0636) (w 0x3a6c6e6801d0b6a 0x1162035c44d0aea 0xd3218dcaed16e2 0xc6c52c85a50886))) (q (q (w 0xaf41f083830606 0x379c5e081e703d2 0x14ac2998bdb039a 0x2e8a18dc6730dfe) (w 0x25e4286444d8ce6 0x1cb46858ac48aeb 0x2fbc4bc85070fe2 0x1bfc07180730296)) (q (w 0x12fc0f180ad0a56 0x194452783430ce6 0x145c883e70886 0x9418d8e550c6a) (w 0x14bc299800306c6 0x6c010801d0052 0x624030806b0356 0x2fbc729850c8b27)))) (q (q (q (w 0x2f2408c809f03ea 0x78c056859303eb 0xd0c2958673097e 0x2e442218651149e) (w 0xc6c72a8635000a 0x14cc0018363004a 0x6c01080290a5e 0x18403581890356)) (q (w 0x14cc0fa4593803a 0x145c884430a5e 0x14ac00e806b1caa 0x16965f7857483eb) (w 0x7d4071807302c6 0x293c2c981e7042a 0x194471886ff0a56 0x18d40028b910886))) (q (q (w 0xc1b1831b1caa 0x9400d80290a66 0x6ac010801d0a5e 0x79e0c4806100d6) (w 0x38c039814b0ae9 0x78c002852b0dfe 0x85c2dd83a31626 0xc6c72a863503ce)) (q (w 0xa4299800306c6 0x6ac012801b0042 0x1ac030852f0312 0x15aa0a5c673003a) (w 0x1cec20d8c031c0a 0x15fc28686b50e02 0xe8c0a580ff107e 0x85c45785bb06ca))))) (q (q (q (q (w 0x110c31b865103ce 0xc6c72a8b910c6a 0x6c010802906c6 0x6ac0018005004a) (w 0x14cc33984390322 0x14bc030801d0a56 0x15da010c18900d6 0x23ec03d814b8ce6)) (q (w 0x1c04b40218042 0x6240ab41e7800a 0x73410140218042 0x254401041f580f6) (w 0xc6e0a98a648043 0xd8e40b8e53134d 0x30722bac25f0d8d 0x19cc010818f04ae))) (q (q (w 0x20fc297853306c6 0x2d2440b43638a56 0x214c36188f31ca6 0x14ac41f852f0a66) (w 0x19cc10e8c688aef 0x395431a8577031e 0x74035802106c6 0x1ae70987f08043)) (q (w 0x19aa1b1c52f1d8d 0x164e01085778dfe 0x1ab43f2887b0ffd 0x34122dac6c312b2) (w 0x148441945bb81de 0xb6616c87cc8a43 0x187c60084430c99 0x254415f461f8042)))) (q (q (q (w 0x164c30183630db3 0xf4419c83dc8b27 0xce62f685f30b6e 0x17021eec6731a61) (w 0x1b76001832b05fa 0x1c9630688d706c5 0x27cc03080ed1aca 0x3d23a0c3630b26)) (q (w 0x164c4f987411846 0x20fa3a5c36304ae 0xd3443c861d8c3a 0x7429586730bce) (w 0x19b4030861f0a66 0x6422986ff0042 0x95c4f9874101ea 0x164c3a581c306c6))) (q (q (w 0xc0c2cf83388e83 0x1baa19cc5b7043a 0x1f6c429829b17de 0x1bae402883f10ae) (w 0x8c10082050436 0xce436e88d70052 0x27cc0c486ff0cda 0x14ac498867300c2)) (q (w 0x164c306874108b2 0x14cc01083630c3e 0x38b46b24023803a 0x110c3924339828a) (w 0x1b76468885c8b27 0x66c015808d16e5 0x11242958593006e 0x74303809f088e))))))) (q (q (q (q (q (q (w 0x27cc19c82c103a6 0x18412b80230886 0x1baa04fc3630a5e 0x16dc2d181c7040a) (w 0x66c0158889011a 0x27c6d58593006e 0x184295848d11c2 0x27cc22384490c3e)) (q (w 0x8433680230886 0x27e29983630dfe 0xbf42e0821d12e5 0x14ac339809f094a) (w 0x8c0c4861f003a 0x7637f80210cda 0x94433681e9097d 0x740c78227039a))) (q (q (w 0x19cc030802106c6 0x862af801d8dfe 0x5a428881a703e9 0x1b0c28686ad12f2) (w 0x2f0410a883f17de 0x14cc339802117b6 0x19ac0c7852b0a5e 0x47437f801d0c02)) (q (w 0x228474140218582 0x73401040238e02 0x2b9c61e4021831e 0x8601086d880c3) (w 0x27e221848314f9 0x394c3c6806d0d49 0x41c0b18d9680db 0x2a6c04483e1069a)))) (q (q (q (w 0x116403d80e90012 0x7fc2b78573034e 0x17fc31288890606 0x16f45c981eb1862) (w 0x19cc336866b0b72 0x84297852b0a66 0x1bfc00e818f0abe 0x7d60c786ff1702)) (q (w 0x7de40f81f70ff5 0x2fbc32380810d2d 0x85441f885903ee 0x20e2113c205042e) (w 0x33b43fd43399c22 0x33b43f8434d8fce 0x1344283872d100a 0x267c1b1c8591066))) (q (q (w 0x24f40b043e1907e 0x12960b6806f0182 0x39341a6c34d1dad 0x17c475c8b570b27) (w 0x89c41f83630746 0x69c2528d968b7b 0x1bfc11385bd1862 0x157c33985330a5e)) (q (w 0x1a4a252c07b0a56 0x20140fe87f112ae 0x25943f8461f92f2 0x1a4e14d8af68c8f) (w 0x1f543f587ff1072 0x216475986e50c8e 0x58c0b0810d0ca2 0x12940f38a9b0c3e))))) (q (q (q (q (w 0x30c40ff856f00f6 0x16f42d68b9303d6 0x89c2af86ff0ce6 0x63c0108c5903ea) (w 0x14cc297852b003a 0x7d6358883e821b 0x3a32113c227031d 0x1ec0f3861f1536)) (q (w 0x16b45c981eb03fe 0x63c339822707c2 0x842978533030a 0x89e2958c59021a) (w 0x3164010852b03e9 0xb3443741f58a5e 0x1c143f387fb0f3e 0x35c441943e18fa2))) (q (q (w 0x214c1f087f10756 0x15bc226883f10b2 0x19cc0fa807b0402 0x840868c590a56) (w 0x89c0c782150abe 0x7d600e85330a5e 0x20e2113c47b0a4d 0x89c3fb83e19c26)) (q (w 0x7d46c187cf0f52 0x1bfc0108c59021a 0x14ac29780730a5e 0x288c2af410d8042) (w 0x7d637f866d03d2 0x1b9c102807b1285 0x201433988330a2a 0x20fc42c87f10a5e)))) (q (q (q (w 0x7d629581f50abe 0x432113c0ef1741 0x63c0108c5903ea 0x19cc60d4021803a) (w 0x3a44fc410d8436 0x1f94040896483eb 0x12963ff87fb0f02 0x25622decdf91001)) (q (w 0x8c740461f841e 0x70c2f540238e02 0x157a2f5c6730be2 0x191e010801d1576) (w 0x2a2c2bd81c318b5 0x19cc0d0864708a6 0x191e00e855f0042 0x165c52f84470ca1))) (q (q (w 0x2b1c68d89648d2f 0x20443fd8e070fce 0x86c666877c8d4b 0x1ec0408201040a) (w 0x1fc44b288328dcf 0x1292352c6a50dce 0x1ffc3f289651372 0x19cc0ce86970d4a)) (q (w 0x157c010852f0a66 0x2312252c647003a 0x2112352cc3d11a2 0x1a96352892b0a4e) (w 0x1a94703863d1039 0x1164307845f013e 0x101c0fa856d0c16 0xec1ee8009038e)))))) (q (q (q (q (q (w 0x14ac297853302aa 0x2b2c25286470dfe 0x157c010819d18b6 0x264a04fc673003a) (w 0x2f2c3c441f58306 0x1c043a388011082 0x15b62c688171d66 0x45c0a98605057d)) (q (w 0x15b422f8c5f08b2 0x337c01b857f03ea 0x27c04b81e7064a 0x19cc62d82011596) (w 0x674252852b0a66 0x27e00e80210abe 0x46408b831b0305 0x15ec66f8453088e))) (q (q (w 0x27c0e181c10436 0x674252852b0ce6 0x27e00e855f0042 0x1f3c56380231001) (w 0x191c37f82050c3a 0x14cc295858d013e 0x19ac011883e82a7 0xc9461184590bfe)) (q (w 0x54c62d8201012e 0x14ac29986730b1a 0x842af819d0dfe 0xafa011c09f003a) (w 0x1ec36186ad1a5e 0x19cc10d83dd0402 0x842af819d094a 0x2ca42b6409f803a)))) (q (q (q (w 0x27c011845f088e 0x67429585330ce6 0x1a5c00e855f0042 0x2a4c00e855f0042) (w 0x238400e855f0042 0x10c45a9401d8042 0x8600e86ff135e 0x176c47d812f12d9)) (q (w 0x218a011ce13152a 0x189c431409f8cd6 0x5cc3e541538c46 0x39fc5058a190f2a) (w 0x117c2218b0f05ea 0x84585883b103e 0xb5400e852f0a66 0x17d414f80228637))) (q (q (w 0x1e52192c83b04ba 0x28344bc8c751642 0x1f8c40f83250f62 0x14cc18d809f0cd6) (w 0x7437f852b0a5e 0x31d43ca409f85aa 0xc6e506817912f2 0x10ac641817312f1)) (q (w 0x1ec4740829f0e7e 0x1f8c40f82f50636 0x183c311862702a6 0x14ac2978533013e) (w 0x227a04fc2d5003a 0x233432a81539ad2 0x24e42d241738c46 0x14cc0b98a0d02f2))))) (q (q (q (q (w 0x195416a852b0a5e 0x5ce00e82f5013e 0x1e4c39a88bb1d39 0x1954466881d113e) (w 0x30f4592897882f3 0x40218dc65508f6 0x3acc39584d1045e 0x54c0bc831b0f46)) (q (w 0x134403041538caa 0xb5404f817302a6 0x20cc299852f0a56 0x304c73a409f8a5e) (w 0x283469681538496 0x5cc04f852f003a 0x14cc16a8593013f 0x5e62038e7482e7))) (q (q (w 0x14bc117c24b0c16 0x5cc75c431b803a 0x19ac4bc850d184e 0xb5437f852f0a66) (w 0x1fea0b9c31b0a56 0x33ac5ae83ab1366 0x143449386e50e56 0x189c4bc8ed71d66)) (q (w 0x14cc11181730c1e 0x27c16a801d0a5e 0x46a0b9c2050a56 0x462088c1110892) (w 0x9bc3058443089e 0x44600e811104e6 0x32143c087710efd 0x7de0fb850d075a)))) (q (q (q (w 0x25e404f82d50a66 0x15dc117852b0a5e 0x5cc102801d0a5e 0x4542468040845f) (w 0x285c73a8acb000a 0x9cc138818b0a5e 0x189c4bc81f70637 0x14bc2998111045e)) (q (w 0x60c10282d5003a 0x5ce04f852b02e6 0x14bc00e824b02f1 0x5e418d860a82f3) (w 0x5e600e824b0222 0x19cc00d80170401 0x2f4c2c6836283ef 0x14cc339811103ee))) (q (q (w 0xb5400e818b0a5e 0x14ac0c1817902e6 0x189c2bb4111813e 0x3ae2088c01d0222) (w 0x74c2868c270b26 0x2242b781ff1306 0x157c0aa800918b6 0x2cc20bcc979031a)) (q (w 0x5e2117c01d080e 0x7429785330ce6 0x5cc295809f05aa 0x5e611785770222) (w 0x1824119824b05bd 0x27c16a801d02f2 0x14ac297857712f2 0x15cc10041799252)))))))) (q (q (q (q (q (q (q (w 0x3a42af8459138e 0x34b473a840704ae 0x9c408881730ce6 0x25e461e845f04e6) (w 0x740bc86270a5e 0x1e72088c2d50a56 0x2fcc5008ed108f6 0x30f437286ad1d02)) (q (w 0x228c3e78eb30d86 0x14ac16a852f12f2 0x1bfc5aa8111013e 0x18416a4111803a) (w 0x844bc801d0c46 0x86295852f0222 0x18640285150fe1 0x20343b38b9b10c5))) (q (q (w 0x16fc1c180610fc6 0x31141028223014e 0x1940b2816316ea 0x634297867300da) (w 0x1bfc0108b5505aa 0x9c4126826f0496 0x9ea010c09f003a 0x20ec3f582991226)) (q (w 0x1863ea87ff0f46 0x18416689290671 0x1f543ff883b0fd6 0x33b43e640618a5e) (w 0x2592036c8db0fc6 0x1f942de84d11d5a 0x33b43fb4111901a 0x1a2c088806d10c6)))) (q (q (q (w 0x1b676b86b50eda 0x286c088ce7f1529 0x184036864d08be 0x27c16a852b0a5e) (w 0x9c411986ff16aa 0x1fda030c01d0496 0x358a036c7670a2a 0x14bc33986b10042)) (q (w 0x92c37f8b5505aa 0x7404f80610322 0x18619c87d48043 0x24a43d182990b09) (w 0x20ec3f582cd00c2 0x14bc01087d50ffe 0x1bfc5aa809f05aa 0x8600e824b04e2))) (q (q (w 0x14cc408834d103d 0x2d5404f82d50a5e 0x5ce00e824b0dfe 0x5ca0a3c14702bd) (w 0x5ce36c80218042 0x2d540b984d10221 0x14bc16a86ff003a 0x188c49487a28223)) (q (w 0x1fac16680611a3a 0x2d543ea87ff1076 0x7416a809f0dfe 0x1fc2030c1730a5e) (w 0x5e630583e71cba 0x19040ee85830e79 0x2d2432e806d08e6 0x1fe416c87f7159a))))) (q (q (q (q (w 0x384c3f387e50f9a 0x1cac12e860f0c46 0x143419b8eb30eb6 0x1840888179187a) (w 0x3acc3b689270dca 0x1bfc5aa80211dae 0x14cc00e82d5013e 0x113c145402182e6)) (q (w 0x186010801d048e 0x51c39a88bb111d 0x34a036c185113e 0x3a0c73e8e81024a) (w 0x21ac395853d17e6 0x27e4bc888f0d4e 0x197420b82d30e85 0x17442588d8b159a))) (q (q (w 0x3a0c73e8e791d02 0x146c29e8101066e 0x1cac35389270eda 0x474729816710d6) (w 0x1b404f806502c6 0x38541458ded1516 0x294c30782730c4e 0x91c72280610c16)) (q (w 0x7416a80210216 0x14cc297852b0dfe 0x86186843a803b 0x177a030cbe30405) (w 0x2ee4264406d9be6 0x98c171409f898a 0x4064fa8cc881a7 0x3642088ce771031)))) (q (q (q (w 0xd9c37841738afe 0x7743404179871a 0xbb40d9866316ce 0x12c6be422f85de) (w 0x3772126c2b30562 0x2a4413427b843a 0x1392169c45f08d2 0xf5464042d586da)) (q (w 0xf641ed42df9b1a 0x27844e742e3879e 0xb8a18dc5031a1a 0x29fc5bf89d10792) (w 0xc964758e1c85c7 0x6241a18b171155 0x1f6c4d288568673 0xb043f8434d900a))) (q (q (w 0x1f0c61c811d024e 0x2e04265850303c2 0x21545c084ed1066 0x209a093c1e9180e) (w 0x242419e8127160a 0x13b40f48c0709f6 0x2cfa093c6511702 0x264127857f005a)) (q (w 0x25dc34c87071796 0x39d2016c20f075e 0x2fc08d896301b6 0x2fe28187c28133) (w 0x28a21b1cb1b1ce9 0x140c1edccdd15b6 0x13ec294809907bb 0x26628185430a8e)))))) (q (q (q (q (q (w 0x1bec42682a31885 0x1f1442e87591566 0x81455987c2880f 0x29541a884070be6) (w 0x1db401686e507d2 0x1a9c355886b0e3e 0x1e341978a6d0102 0x150c2a284cb0ce6)) (q (w 0xd2c2818cdd0262 0x19446ec8099007a 0x209c04c85430696 0x201448487f10a56) (w 0x2f744af8b4e805b 0x2e1c5c983490ca2 0x150c2a384ff1636 0xfc01c80090696))) (q (q (w 0xcbe04c802d1212 0xcbc06d8b1b0229 0xb42a185470012 0x36e04c89090072) (w 0x258c65c80fd0691 0x3f2197c18d1cea 0x63c74f83490da6 0x151c01c8007065e)) (q (w 0x14a429584fb09fe 0xb44848503007e 0x3a62016c0db0132 0xb429585290a5a) (w 0xe66858ea2805b 0xb5a01fc54705e9 0x209c42a83ef1c4a 0x26628184cb0a56)))) (q (q (q (w 0x36e08e8beb0071 0x26629480991065 0x63c28180db1529 0x62460740db8a52) (w 0x8744a242d781b6 0x13fc27d867305ae 0x43451842d781b6 0x20142a081d30012)) (q (w 0x4747008b350582 0x32c2197c7cf152a 0x3764197825106c6 0xf7416b86650bd6) (w 0xb42a285030a52 0x26406d892f007e 0x8c41b402d8a86 0x189c25d40238fbe))) (q (q (w 0xf74016852b0132 0x19cc03d81fe805b 0x2661e78b84807f 0x57a06dc5b71289) (w 0x38ac0c7866b04e6 0x1e1c03d8175137e 0x4c43ea8a3502d6 0x14b4339811d0e0a)) (q (w 0x59c1ed802d0a52 0x275c42b42d795b6 0x1f8435a88830f52 0xb43358d830c1e) (w 0x1e0c295882705ae 0x8c40d432f87b6 0x9dc2ed823d046a 0xb5c19787e10047))))) (q (q (q (q (w 0xf6c3c1852d0a52 0xd262f38558846b 0x20141b1c2990f59 0xa643ff43dd975e) (w 0x1d441ee83e98f46 0x14a42968ed70046 0xcbc16b852b104e 0xf7630783db0f06)) (q (w 0xfa44048b4706c5 0x117c36180230e2a 0x8d43c183dd0c9a 0x14a429682d7065e) (w 0x1fc41ed852b104e 0x1dc71481128047 0x59400380c703d6 0xc04070814702be))) (q (q (w 0x26203bc6311356 0xb40b28c6100e2 0x44e1ed802302e2 0x7940b080c11535) (w 0x5c433981e903d6 0xb433683db0046 0xe047188160846b 0x15ec2e084990652)) (q (w 0x179c0e1821d0ab2 0x14b4339819d190e 0x8c0b885290a56 0xb5e016866d07b6) (w 0x341462781090691 0x305c2af8b910ce6 0xb5c3128c6101b2 0x19ac03b8235031e)))) (q (q (q (w 0xf6c01181710cda 0x15c2084c529005a 0xe0405581610182 0x42401d809906f2) (w 0x1dc3128235031e 0xb4294866d0cd6 0x1de1ed802302e2 0x44a04cce330fa9)) (q (w 0x63406f866b0c5e 0x4261ed8023005a 0x19b41bc83d30b81 0x8c0b8849b0ab2) (w 0xb4335862907b6 0x1472089c10900ee 0x1c2419c803f1bbe 0x7946ec85610d86))) (q (q (w 0xde40898cb5024e 0x19cc336866b1b06 0x14a4419852b0a5a 0x1dc24d85590746) (w 0x8c0b8802d0212 0x2f2c3c5402387b6 0x1de1868b330222 0x23ec084c07b18c9)) (q (w 0x14a476241138ce6 0xb5e4f88826846b 0x1ab401182bf023a 0x2152197c52b0d86) (w 0x8cc41988271c9e 0xb4335860f065e 0xca2197c52b0a52 0x1ab46ea43399052))))))) (q (q (q (q (q (q (w 0x23840c743498d86 0xcbc335862706c7 0xebc3c643db805a 0x8746ec88530bba) (w 0xebc70643dd840a 0x189406d866c880f 0xb43358627031e 0x1e3206dc32f0ce6)) (q (w 0x36c6ec8853080e 0x201433685ad07ba 0x189c0c7867112ee 0xf6c016832f0cd6) (w 0x14441a4883281b7 0x189c0c780db021a 0x8c197802d0cd6 0x1eec29588270a52))) (q (q (w 0x125a011c02d0046 0x742016c66d03ca 0x366402789d5024e 0x341c0e682c1028a) (w 0x13b4281818d17ba 0x38d4419404f805a 0x132c0fd828508ba 0xb0402a811d057a)) (q (w 0x13ec5c384111c1e 0x250402781e903ca 0x8c016850309da 0x13e61c8826805b) (w 0xb6016802318d9 0x79433685030fd1 0x230c1208a8f10b6 0x36cc06b402d805a)))) (q (q (q (w 0xe7c02c8b3a81b7 0x159a093c67d120e 0x1b7442241d18622 0x119c26e4241903a) (w 0x1bca188c5071122 0x1c02197cc3b06f2 0x19cc25f437988d2 0xf762ab89c487b7)) (q (w 0xa3a203c2050b11 0x714633428f9972 0x12641e085508857 0x10ee08588048863) (w 0x2932221c5cb1491 0x215c3d4883f0552 0x326c1d183c70736 0x90c118828701d6))) (q (q (w 0x148c0e6810b0316 0x173c04a8201040a 0xa1a1cdc1a30942 0x27c48082b9004e) (w 0x148c04a85310d42 0x2d9467e409f8346 0x212442c8c3717fe 0x33bc181841510ae)) (q (w 0x1284102802b0632 0x3292223c5610886 0x1d6c2238c9b0746 0x1a3c75986ef0e8e) (w 0x6b410e81c110a6 0x148c0e6839b031e 0x173c04a8201040a 0x128435085610886))))) (q (q (q (q (w 0x14c404f83570346 0x1c0204fc43b104e 0x20f20e0c841151a 0x3acc3ad87011756) (w 0xe6c67087a08737 0x183c21684350382 0x110c1e483a30cd6 0x2c6445b86a10ac2)) (q (w 0xf141e583bf1246 0x10a467087968383 0x224422f84c1198e 0x193a1cdc6c311e6) (w 0x3ac0188117086a 0x117c0cf85a718aa 0xc40d1802a833f 0x22440cf87a101d6))) (q (q (w 0xe6c1c986c311e6 0xf2445b83c5011e 0x158422183a30796 0xf2441f85310d42) (w 0x67c265850c833f 0xe8c1e481c1107e 0x326c10d828e833f 0x173c0d182011bce)) (q (w 0x27c0cf8531011e 0x17f476b409f800a 0x18446e78838833f 0x20ec31d80fa8383) (w 0x1c540cf81c110c6 0x2b1c42a88270d86 0x62c143823319de 0x8141188305004e)))) (q (q (q (w 0x80425081cd12fe 0x173c04a81a30a46 0x1a84001843b0216 0x1c0442140fb813e) (w 0x2f7c41e41c18d86 0x3ea143c825109e 0x10f43c440fb9776 0xa3e3c287870ef2)) (q (w 0xe4e45e80250941 0x23cc2428c2910a5 0x20fc12186c3051e 0x68c10087a114e2) (w 0x3ac2b4428f8ce6 0x68c29181cd051e 0x14b404f8393012a 0x2d1c41c409f81f6))) (q (q (w 0x196207dc82b10c2 0x68c2e789bf1bce 0x173c6a5809f011e 0xc0a047c0030346) (w 0x27e671864d086a 0x27c2147c46b1879 0x384c417439386fe 0xefe38a8c7a8737)) (q (w 0x2ae2216c0031b59 0x2d82221c08f090e 0x111e04780f3012a 0x2941cf444f8b8e) (w 0x3cc19089750056 0x80404785331572 0x110c2e780950346 0x173c6a64443889e)))))) (q (q (q (q (q (w 0x35840658e9a889f 0x3922128c25113e6 0xe5a229c0030126 0x8c730437186e2) (w 0x14342ea80b6872f 0x62c4e440b795a2 0x2ecc0d38d3c88bb 0x12161e5874888f7)) (q (w 0x1c5c38886ef0c85 0x1e341078804891b 0x2ea42f48ea4892f 0x12662e2831f162a) (w 0xc0a15bc1c9056d 0xff451b44a58eee 0x120600e82ff0902 0x129222ac455146d))) (q (q (w 0x7453483fd063e 0x12962e68c32863f 0xf92258c2471ac1 0x2b521f2cb230eae) (w 0x13060b5816700fe 0x1cc2171c17505c5 0x13262e985d51a8e 0xc6c217806f13b9)) (q (w 0x8c2aa8a7f079e 0xa846c3431b8a06 0x1396234889c885f 0x2227dca570aa9) (w 0x56408d44ff8a76 0x14560958a9482b3 0x10fa059c16d0165 0x19b228ec30d08d2)))) (q (q (q (w 0xabc13f453b9582 0x1a3c3678a950a83 0x15462e48a248a8f 0xd7c1ba836f0159) (w 0xd7e1d58ed4815b 0x30d21b7c1dd0b65 0x3a522b3c189037e 0x163c6ef43f187e2)) (q (w 0x17c4bf456d9412 0x163c6a945739202 0x11cc13589028aef 0x229432081db066e) (w 0x1b9435a888305da 0x69463e426b9d66 0x1d7c07e43378346 0x316c049805f034a))) (q (q (w 0x176a2c1cc19000e 0xabe54a8a97055e 0x1dd22c2c5e513f5 0x13bc2a9459385fa) (w 0x288c1238c288b4b 0x4cc0b345bd99e6 0x16fe1078ad08267 0x1ada2eec2cd14a1)) (q (w 0x21522f3c4cd099e 0x2043e845eb972e 0x20440e45fd8efa 0x88460746098f26) (w 0x187413886d88c3b 0x8661798219031e 0x107410c81cd1249 0x11c441c42198216))))) (q (q (q (q (w 0x10fc22083ef0f46 0x18760018be4883b 0x13f627e83d31b19 0x35e22f0c5e10ce9) (w 0xf1c1ce462589da 0x183442a439d8b8e 0x8ee11d82b08c53 0xb3e16782390565)) (q (w 0x2d32317c3e7077d 0x2cbc42a46438102 0x19cc6f38cd08c8f 0x198e63286508cb3) (w 0x25541008c9d1809 0x19cc03d8a81034a 0x84a332c52d003a 0x24429a42138ce6))) (q (q (w 0xec55e8d508cfb 0x19cc0ff81cf1302 0x354234bc3cf0a9a 0x1a9669986998c5a) (w 0xf3c35280890d2d 0x203c68f8a1c8d2f 0x3b5c3b683a30a56 0x14b429486c30e12)) (q (w 0x78c0b246a58046 0x46a0f1c67303fe 0x78c0c7409d813a 0x1a94070809d03c7) (w 0x19cc42a85611546 0x1a6417f85450a56 0x15242968c491c6e 0x2762a4896f0a9a)))) (q (q (q (w 0x2742a485e90ca1 0x52a04ec52d1892 0x14a42b88b910ade 0x69c5d982028ae3) (w 0x15c415e85110c02 0x8d40608161182e 0x11741188c050c66 0x15342a280230ce6)) (q (w 0xf7c1bd81c30b4e 0x35444a7852d0686 0x306626809d07a6 0x33cc31986010949) (w 0x354469b845d0652 0xd0c2d380c10216 0x14b41e98c4d0386 0x30604e852b0046))) (q (q (w 0x15f21bdc601150d 0x305c1bd860d050a 0x34dc19481bd01ce 0x1524295852d0ce6) (w 0x169a0dec3430a9a 0x8c31981bd1bba 0xd0c6a880c1013a 0x29c471c41bd86e6)) (q (w 0x9c60c5827104e6 0xd0c13883d30379 0x15242a683731aa2 0x308407e41bd813a) (w 0x71408d811901b2 0x30433985a7046a 0x19441e98ce30a9a 0x27429581bd0a92))))))))) (q (q (q (q (q (q (q (q (w 0x308c0fb8118813b 0x3062a4854d0182 0x8d406080411ae5 0x338c29581bd0a9a) (w 0x2762a4809d148a 0x31c15f815d1a59 0x28434b8b8f0012 0x10d408a811b0062)) (q (w 0x15342a280230c66 0x15246a88529013a 0x28431683ce8143 0xf3a050c09d1aa2) (w 0x2746a880c18c42 0x1ec0f1409d8142 0x57a050c54d0a8a 0x15342a280a10dc2))) (q (q (w 0x16742f483cd013e 0x345204fc5490ca2 0x151404f818d04e6 0xf642a4864d0a9a) (w 0x23ea04fc235079a 0x374a050c205007e 0x14ac41381bf194e 0x1ec6a18a1c818f)) (q (w 0x14a429686730402 0x73406340d98a56 0x36436186ad0142 0x19341d187b5040a) (w 0x37642a486510afe 0x27c42986c30e12 0x3a2462540a18ac2 0x1f943ff813107de)))) (q (q (q (w 0x245c76b876d10aa 0x31e36186ad0d6a 0x23ec042842f0fe1 0x1b94295882713e2) (w 0x17640ee86c30d5a 0x1ed41068eb30e8e 0x1524328857f1bb2 0x8e40e540d98746)) (q (w 0xad43b18c4b009a 0x1ec43d182cd0262 0x1b6c42a80d90f36 0x17640ee8ed70eda) (w 0x31c1068eb30e8e 0x19442bf8dd90f6a 0x1ab41c983a30a92 0x28441380230d86))) (q (q (w 0x14a404e809f0a56 0xbd2026c54d05ea 0x1bc1ef40a18a9a 0x14b40c78aa900ea) (w 0x338c04e854d0a8a 0x19343108623013e 0x27602682350a92 0x1c2403b81090721)) (q (w 0x19cc75986c30e8e 0x37642bf83a30a56 0x194404e85970142 0x209c296809f0a92) (w 0x30402640778a56 0x13603b85490c9a 0x1b0a03bc5bf0fd5 0x118c63d409d9bb6))))) (q (q (q (q (w 0x5a44fb812b13fa 0xc1c187835306a2 0x1ab43848391071e 0x215c35a86c3122e) (w 0x13429588270746 0x376466e878d0102 0x2866518852813f 0x14b4339857f1bbe)) (q (w 0x27c1ec804d0a56 0x1cec6da856a8183 0x212435a87b5061a 0x14a433988f910a6) (w 0xf646ec83a30a56 0x1362060c0c1013e 0x3046ef85ab037e 0x134295852d0ce6))) (q (q (w 0x209c04f83d907aa 0x16bc3aa40c18a56 0x20c1c740c789ae 0xc3c1838c0d13ee) (w 0x42609583f081b3 0x22ac2bd81a90bdd 0x19cc19c82351c42 0xf64026852b0a5a)) (q (w 0x157c2b0809f07aa 0x18ac402415d8182 0x11b44fe41bd8536 0xca41c6870d0016) (w 0x6b430b41e3860a 0x16ac2ec8641114a 0x6440f1857b0afe 0x1c8408481bd0502)))) (q (q (q (w 0x1a2c48b86ad0e12 0x1b0c42b87470eb6 0xf543ed8eb30d6a 0xf646ec83cf082a) (w 0x14ac1d1804d013e 0x3042af86730a5a 0x1ab416b404d9932 0x1fc409880c18d86)) (q (w 0x20cc295804d02ba 0x27c1ec88530a52 0x932026c02310b2 0x5760d9823d0522) (w 0x96a0dec40310a9 0x91c42a41e38bea 0x8e6125885483ef 0x2152123c62310a9))) (q (q (w 0x181c42a424b8c4e 0x9c6305885484b7 0x215215ac5f50c61 0x180442a42d791ae) (w 0xce630288548653 0x9621a8c5ff10a9 0x17d420842598bea 0xdce1fe885486a7)) (q (w 0x104a1bdc3ff10a9 0x102442a43938bea 0xf4e3018854879b 0x21521eac62110a9) (w 0x94c42a425584aa 0xfc64e1885484a7 0x21521fec5f51355 0x296442a43ff93d2)))))) (q (q (q (q (q (w 0x102652988548807 0x2152208c91510a9 0x17d411644139522 0x105643a8854845b) (w 0x2b8222ec90d10a9 0x17d456c446d8bea 0x136653d8854894b 0x21522a2cb0b10a9)) (q (w 0x2ba442a454996de 0x15865cc88548a9b 0x21522b8cb3510a9 0x24ec42a459d9826) (w 0x2a605488548b7f 0x21522ffcccf10a9 0x17d45a1460195c6 0x18162fa8cee8c07))) (q (q (w 0x2152303cd2710a9 0x2c3c42a460b9606 0x185e68188548c1b 0x2152310ca4b10a9) (w 0x360c42a462399b2 0x18b649788548c4f 0x2baa318cd6110a9 0x39c442a46338bea)) (q (w 0x1a662fa8c5c8d2f 0x2152352c5f51159 0x17d461246ab9d22 0x7be2fa81ee8d63) (w 0x274a369cdbd10a9 0x17d44a946d98bea 0x33606688548dbb 0x215209cc13910a9)))) (q (q (q (w 0x17bc42a45118a22 0x55e0ab88548bdf 0x2b7a370c9df10a9 0x17d464546e78bea) (w 0x1bc62fa897c8dd7 0x2152205c5f50815 0x300442a46ff9bd6 0x1c964a388548e3f)) (q (w 0x2152398c5f5136d 0x12ec42a40cf819e 0x1cf62fa8a788977 0x2152350c6a110a9) (w 0x12dc42a473f9cae 0x1d062fa8a2a896f 0x21523a1ccf710a9 0x17d443347499d36))) (q (q (w 0x1d5e42d88548e97 0x21523acc5f51975 0x54c42a475d96aa 0x7600e885482a7) (w 0x2152169c2d310a9 0x392c42a425784ae 0x12c625888548ebf 0x215207dc5f501f5)) (q (w 0x279442a431f863e 0x1dd62fa8ea08ee3 0x2152240c48110a9 0x17d40e0425184a2) (w 0x16f62de88548383 0x1e022fac66510a9 0xf746c046659bee 0x154c04f855887bb))))) (q (q (q (q (w 0x1dde46587f2813f 0x211a28bc5171089 0x15c45eb47839d02 0x1e5e0de89348f0b) (w 0x34f23cec299152d 0x11a441c47a18b9a 0x3aa442b47ad905e 0x1f7e0c58cd68f77)) (q (w 0x1ad23f4c3b519a9 0x1562404cb47122e 0x35ea0acca0f02b2 0xf45b580e1021e) (w 0x2ac0388158821f 0x8cc13840ab8076 0xb8e29582e282b3 0x3492406c1751ab5))) (q (q (w 0x2dfa23fc17708fe 0x11fc5b585010782 0x2a6404f43c182ee 0x14b40bb8eb716b2) (w 0x8c5558a0488ff 0x195e32b850c8a03 0x45a407c55f0c61 0x145c3e4442b8856)) (q (w 0x350228bc50d06f2 0x16dc1de481b839e 0x209633e8a24877b 0x18a22cac5950e49) (w 0x9cc6fe80e5018a 0x3243114435886a 0x15862b085eb019a 0x13fa0acc60f02b1)))) (q (q (q (w 0x96227fc2230162 0xafc0af826f0186 0x20a65e28be48e4b 0x20a236fc6df031d) (w 0x2f142bc4837834a 0xc601881188af3 0xcbe24f832f0605 0xcba420cb1f0f11)) (q (w 0xcbe5fc86f307c6 0xe321f1cda11089 0x23d45694843869e 0xe8c2ec48559b36) (w 0xa6c23488d290b7 0x219e07988bc90c3 0x1b623f4c7e90a19 0x5d42d246d981e6))) (q (q (w 0x1a8436e83928b4b 0x14cc59389008dbb 0x21ec0988c8e90df 0x614214890e90eb) (w 0xe42658d2b02c6 0xbac1f384b5095e 0x1fc21741858216 0xbc40b58167054a)) (q (w 0xb2434786ef1176 0x6143d187ff0fd6 0x16d20c2c10b0576 0x14c0c282bb0216) (w 0x80c142878d073e 0x17c02e81ff040a 0x2ae42e7800906ba 0xd3c07780cb088a))))))) (q (q (q (q (q (q (w 0x20fa0c2c53310de 0x22c40c242bb918e 0x21bc2228ab90196 0x293c32782ba830b) (w 0xaec32686a48577 0x111455c85330406 0xf141b98bc5084e 0xe7c1e488b70796)) (q (w 0x17c0c2808b0a66 0x2ae400485cf10de 0x3da0c2c0cb088a 0x30ac0c280cb011e) (w 0xbae25c854e8577 0x12c2052c0a50235 0x160c1e2c18f0abe 0x26fc0528d411036))) (q (q (w 0x2965a280930ce6 0x2944bd8add1c71 0x10a417f8b790006 0x2d140658393081a) (w 0x29615d852d030a 0x16f42d4844d0789 0xf1617f897b15ba 0x288c142c285101d)) (q (w 0x19341e280a718b6 0x109c5bc8399014a 0x19cc0658393081a 0xaec29681850126) (w 0x25541428202814b 0x19cc04980a500be 0x32c0c283930576 0x20bc43a87ec814b)))) (q (q (q (w 0x1db425a8832814f 0x58c44780390d4e 0xf9c1a7805300ba 0x1b74206842917d2) (w 0x61606581850576 0x1fc4142c8751065 0x2940c28b76878b 0x14c45bb40a58576)) (q (w 0x29615d80a506ba 0xf9c0c2ce190d85 0x2942288827060a 0xaee0b683f6814b) (w 0xd761e4817b0ab1 0x2a521e5ceab10c5 0x14b44bd43f7979e 0x173c1b083990742))) (q (q (w 0x3f400f80270006 0x32f42068301014a 0x157c067442f8196 0x17a4602857b0963) (w 0x308c2918d4b043a 0xc1b088710732 0x171c00f8027004a 0xe4c05280fd085e)) (q (w 0x32c65e840d0602 0x171c4128484885f 0x9c5a04485804a 0x32f42068301003e) (w 0x12d605280cb01fa 0x15ec00184b11a95 0x43469985450b56 0x12142e784b51846))))) (q (q (q (q (w 0xe4c17f842f06ba 0x32f45bc8be9081a 0x3f407c8025004e 0x146a013c0a50196) (w 0x3502053c0a70072 0x14cc24c80930ae6 0x15cc5bd435d978a 0x14cc5c5835d0126)) (q (w 0x29c1428bfa86bb 0x114c49486a4814f 0xd3c02e82bb014e 0xd744bd808b0742) (w 0x3d42e78a030746 0x2941f38b8b004a 0xc045e280cb0eb2 0x114411684250852))) (q (q (w 0x32f40138533088a 0x24c2b9820280bb 0x32f429984510b9e 0x2fd2045c02700ba) (w 0x193473f87011142 0xe8c54a80730cd6 0x2400f80ed0732 0x32c3ac808b06c2)) (q (w 0x114411684250602 0x9c65e8533088a 0x7e00f897e8117 0x14cc22880cb0012) (w 0x114c053ccbd004e 0x2f1402e8ba90116 0xb1202ec027014a 0x17c1a18b150672)))) (q (q (q (w 0x172c09383a1063e 0x143a045c0930a66 0x114c2e5808b00aa 0x114402e84450a66) (w 0xf1202ac0a5004e 0x14cc1f38b77069e 0x9c2288cbd00aa 0x24299801e80ab)) (q (w 0x9c02a8cbd08a2 0x243c175401f8196 0xf1202ac53307f6 0x2f1449486a508a6) (w 0x243c1e38373084e 0x2ddc02a839f069e 0xc07a85cf0126 0x1114228801f014e))) (q (q (w 0xf9c05280270a66 0xd5c206401f8196 0x120c45940278602 0x9c202ac5330896) (w 0x41c06f863518ee 0x1760b0815b0866 0x42c0018a0d01e9 0x2ec38783f88117)) (q (w 0xc3476c8185082e 0x23ec54a8045010a 0x29e3a1855e814b 0x1282065c13702bd) (w 0x7c535410799a6 0x15044f8412794d2 0x80209bc2991a3a 0x346c0b5415b843a)))))) (q (q (q (q (q (w 0xa1637788bb05e2 0x14042aa849307bd 0xaee4f08397120a 0x2012162c0cd0289) (w 0x229a175c591152e 0x5a2028c05b00a2 0x56a097c083025e 0x28f20adc5cd033a)) (q (w 0xf442f84301879e 0xd0e00e8534863f 0xbb60b3886d05d9 0xd7640a8a6d0f15) (w 0x9621b9c20f158d 0x30f40394393935e 0xf162af82508743 0x15d21efc41918f5))) (q (q (w 0x2d441418281008a 0xfe645d86cf13e2 0x19442ac85a116d5 0x1362206c2350936) (w 0x37a43058495014e 0x217a053c01d0c5a 0x224450d8c3d1296 0x20fc20bceb30e56)) (q (w 0x194422f8833084b 0x109e10e821b0386 0x19cc0ce8ba514bd 0x240668570885f) (w 0x194422f84248867 0x316c6d88432884b 0x20cc21281bf0ace 0x10bc2af867318d2)))) (q (q (q (w 0x32b20dfc4270686 0x22dc51c8af106ea 0x194424e84950122 0xec086809118ca) (w 0x198a01dc42f0ce6 0xec0df437580f6 0xee1a180a7084e 0x13411a81710819)) (q (w 0x44c328403b8076 0xe2406380d8814f 0x31ec21f884b10a2 0x1ad448b8ed911f6) (w 0x136430786710e0e 0x209c053845f0a92 0x7401188330abe 0x2a1441340c79bb2))) (q (q (w 0x1ad436189170d5a 0x6844f1857a81b3 0x3620d0c5970ce6 0x29c4d6845f06ca) (w 0x31c00e85971bb2 0x8c3398c691066 0x209c76c8848818f 0x70c328845f003a)) (q (w 0x1c3206ccdd9018e 0x3642bd8827060a 0x117c0dd801d0ce6 0x31e06381c30ca2) (w 0x210206cc6730455 0x105c6c2891b076e 0x209c41f8eb30e56 0x20cc00e822901b2))))) (q (q (q (q (w 0x379206cc0c70076 0xec00e80d91bd2 0x35d430540d9818e 0x7401d80c70d56) (w 0x20cc22f8a1a837f 0x1a3c1198dd68453 0x1e9414c85db00e6 0x3643ed82291002)) (q (w 0x74413803b018e 0x211c21e87b080e7 0x20cc00e882700e6 0x1ce0df80c70076) (w 0x1ec40638b39108d 0x6fc00e882d0076 0x94c07b8d0481b3 0xd0c221801d0076))) (q (q (w 0xa220dfc073018e 0x1ce03981bf0332 0x37720dfc01d0789 0x1ce03986510386) (w 0x209a114c8f10cb9 0x1ea4268801d051e 0x20fc41980d90076 0x1bbc1a6403b818e)) (q (w 0x1c7435a40d98d1e 0xa3e00983128457 0x61423380450256 0xfbc40488fb152a) (w 0xa5c517885e8627 0x19442bf8e3b0bbe 0x16342868ac712b2 0xf1633889770a6e)))) (q (q (q (w 0x10363fd80a51005 0x6ac0b6801b1621 0x2fac699814b12d6 0x28d403d811d0f16) (w 0x209c47d8a95014a 0x22ec0c4845f0a8a 0x351220bc01d0d1e 0x6ac2ee81290016)) (q (w 0x1145f5814b0fce 0x2d444f8807b023a 0x14c42068417103e 0x22ec76b89270312) (w 0x209c23388330d1e 0x117c316801d08be 0x63c1ba8b50881b 0x1a3c45d85450ce6))) (q (q (w 0x117c206801d104e 0x105e294883e881b 0x1ee434788bb1a51 0x109620b85310fce) (w 0x2d4c0c782171bdd 0x1092213ce370ce6 0x10be34788bb1ce6 0x10bc6948da30efd)) (q (w 0x109420b852f104e 0x224220bc68f1176 0xfc572442588d6 0x1dac35682050392) (w 0xb2c09186c312b2 0xf7629483dc885f 0xe2638683890e01 0xe9418686e90a19)))))))) (q (q (q (q (q (q (w 0x1a1c35e8ecd032e 0x4b404283890d0a 0x1b0c3848a9511f6 0xe3425480208867) (w 0x44436187090e2a 0x2442010c8191096 0x1c3221ecbbd1a46 0x156453b844388be)) (q (w 0x111626584d509ae 0x176a21ec1710879 0x33a0acc63d02b2 0x8c502401d803a) (w 0x112e01189e0819f 0x22a228c52f0ee1 0x14b4218408b800e 0x11ae2e78db08863))) (q (q (w 0x35da1e0c52b0781 0x17142bb44838a5a 0x126627e8d7e890b 0x182254cd171869) (w 0x173423d40618b9e 0x12c62e2856c88f7 0xc9225ac52f0f2d 0xab448543258a62)) (q (w 0x1356091876a8973 0x215a26cc5990f85 0x1f6c40287f10d26 0x1bd227ec6ef10b2) (w 0x2244374846708c2 0x1cac33887070a1a 0x20a40fb45019d66 0x34dc5118cf3180a)))) (q (q (q (w 0x19cc4aa81a50342 0x6f4261450f8a5e 0x95e12b85608a47 0x15142048a4316f1) (w 0x6e416381de8a83 0x1ed456389590e8e 0x17dc1df41b99d66 0xa7c34685db0d86)) (q (w 0xcc41b48418877f 0x30f402280130aab 0x1cac53989f1084a 0x1c5463d86ad1d66) (w 0x190c3c044258d86 0x2e7a2acc803100e 0x159e64486730006 0x135e53b84d7095d))) (q (q (w 0x6a44998bc50af9 0x159c0d486010ce6 0x15b666188268353 0x1c544248dd91066) (w 0x14ac2af82510d86 0x6a62b385290352 0x330c18688d51b89 0xac402582b28acf)) (q (w 0x11e02381ca8097 0x1c2c03e80830771 0x133c2f382fb0cee 0x134438942b1899a) (w 0xbee65787dc8567 0xee611b829104fd 0x149a2bac50504e9 0x112452e45278996))))) (q (q (q (q (w 0xd9c28644499a72 0x1b0c38483a5071e 0x2a540428e588aef 0x1b0c356812f11f6) (w 0x2b342c1c6b70afb 0x11e423a8eb30e56 0x13341d4858288eb 0x2b3423a8c3d1122)) (q (w 0x3904759872b1c86 0x5a404283ec88eb 0x2e84250844887db 0x14bc2998343034a) (w 0x290c3a044498a56 0x1afc2478b9508b2 0x11243d480ef117e 0x14ac29785330686))) (q (q (w 0xadc3f8444988ea 0x5b432c81ff0072 0x45c020809b0146 0xd4c17f8429022a) (w 0x26e45f86731486 0x9bc0048e2703c5 0xbfc19d80c312c6 0x8cc04d84590656)) (q (w 0x14cc1a18cb3117e 0x16ec077852b0a5e 0x1ffc09887e48137 0x1a3c348809a8147) (w 0x233c004409b844e 0x2bc05980b10112 0x37ec0b6806f042a 0x63c265866b12f2)))) (q (q (q (w 0x5b40a340af87fa 0x9bc4d789791bf6 0x2bc4fa828b0486 0x30f41d183ad0996) (w 0x16ec04d845f0e02 0x14bc299834301de 0x26e2248e410a56 0x26e04d84750f51)) (q (w 0x4c19986770bcd 0x4ac256838d071e 0xa6c14040af825e 0xbdc10087ff0322) (w 0x1ef40b68e3f1a66 0x1c6435b847d09c2 0x2c620d84cb0ce6 0x23b40b68acb0061))) (q (q (w 0x1fac16087bd173a 0x19dc56a80b5023e 0x20c04287870162 0x11d43d4807b0102) (w 0x1a3c36784391c82 0x23ec297811d08be 0x1b0c3568709015e 0xc6720850d0e02)) (q (w 0x1b3c11e8db91785 0x319470440b18d1e 0x2fac059c6bf1252 0x2c843ff80b10fd6) (w 0xe4403d80810f0e 0xc428c83331072 0x1ea4339811d015e 0x14bc1a18e4108ea)))))) (q (q (q (q (w 0x1c04286852b0a66 0x1c243568eb30e56 0x379c05940318d86 0x2a52059c67300f6) (w 0xc604d87db0062 0x1f6a061c4d10369 0x30c42c41478136 0x7f43fb87f31562)) (q (w 0x7a4378803f12ca 0x1ab4339818d03ca 0x8420dac5ad0d86 0x366c3b381db0772) (w 0x63c0d68a27100e 0x3acc372885d0b1a 0x17ca0d6c68f0d9e 0xe8c339821d0226))) (q (q (w 0x6d41d681ad031e 0x31408b41138756 0x14cc1a1845906a6 0x31617f852b0a5e) (w 0x3140768d111595 0x16a44b9833d0696 0x316111818b0ce6 0x5b4004808909fd)) (q (w 0x399c06187f68113 0x75401f40c392ca 0x15d404480070186 0x5541eb85ad0d5a) (w 0xe8c33985f3018a 0xc41d581b50226 0x1ea411181470d86 0xd0c72084750136)))) (q (q (q (w 0x22629585330a5e 0x12cc0e486cd17f5 0xe40fe8387007e 0x22436187210d5a) (w 0x39040a380310446 0x14cc297852b0686 0x5a408e8d3a807f 0x30f2044c6c30d5a)) (q (w 0xac435b80c388e6 0x224042867710ae 0xfc4b38009016a 0x88c2f980c502aa) (w 0xe941d483a30ce6 0xeac36186ad025e 0x1ea401881470226 0xd0c720809b08ea))) (w 0x1e34299852f0a56 0xfe7208031075a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,792368073669318855703874707466),(14,1017936123883069554),(15,14161666199),(16,4868347819558284376384506373529680),(17,16980386015),(19,7896156836882275721362),(22,1139534413333717165),(23,5679728347962234942316563449118726),(24,122609975697488),(26,62871559003791606865297543),(28,119859250954267),(29,1121518917392867442),(31,74962293214226258498166875),(33,53199119357152700186869899),(35,234211372765085711),(36,100957481194278136622710854),(37,1414163272303001611),(38,15101321425),(39,963833548350644250),(40,6309493622472736645259),(42,71939093122386155447443598),(46,188591442939127396651307973301886851889700617858416754),(48,113810863341714),(51,76171514118675878886400139),(53,1523803),(54,13577731441902855397424),(57,9187482971283310059634),(59,65893319920804791843299345),(67,2877773149089082458118),(69,106113409409163),(71,117661637206151),(76,981886985562406939),(77,122609976402017),(78,712718),(79,1013430876934242448),(80,136355549855849),(81,981890284365807643),(82,513466988409577551),(83,136904164704425),(84,986407080079450226),(85,557135888056761243597829972110),(86,62267169880960587116134536),(87,6775032938642011789044591419318299),(88,71935329374027497741934607),(89,616561545111505101974343393295),(91,4612194978517769265211),(94,916177787583101432530488442964),(95,139103322218524),(96,1753114),(97,66526963794005),(99,9187491981233692680306),(101,8117553768722064375955),(102,124255217016946),(103,1139534414742790297),(105,14905532195049669197853),(108,136352328237104),(109,25389360799403214108704774),(110,8117409665079062012051),(120,8486488680436113793171),(124,117659959230615),(125,103372308144013728939925592),(128,100617461899402),(131,1121499123834781831),(132,104584702257691367991533587),(133,1581239),(134,122606889083015),(135,68007981018575742270840969),(136,8855473096552094556231),(147,127008090284239),(151,157236270325771),(153,86441516908224309008416774),(155,792375327445592968764011765785),(156,995415378846400626),(163,122609975697462),(164,74962256289212361784475745),(165,1004404983096197262),(169,9002992995505513136242),(171,102815612747890),(172,7748177509190992330807),(173,132506654679182),(174,777461103686879711224725430321),(179,2342938),(180,19193348110),(181,2342926),(185,1612416770911297606),(188,826972057088732343383112613958),(190,9335052420824926757018),(194,5839142982),(195,222104838832168),(207,981848498159411250),(208,75264155671193098412023977),(212,123710024900743),(220,297139765346391497843694592048),(222,120410953375858),(223,8486506696482615648370),(224,8265123247396108304464),(229,234211372765085706),(232,7261360160768925175141195976376392),(239,61146921975063847792725458119500890152),(241,837768498751094899),(243,113259563843727),(246,8523413698178971000966),(247,103371644007129452095668311),(250,4543735174600477716932271952494728),(251,100617462112370),(252,118210050842771),(254,1288149352678916110),(259,14316114619604186660881),(264,4132304886632550826000),(265,122608500039853),(268,16980123835),(274,139104932995265),(276,1589839395724034140),(277,3758546982),(278,67103426741923787801411699),(279,117279825469335655615569980),(282,15101321372),(284,102816485367922),(285,6368825186185023938097789209231366),(288,9150666047629634240600),(290,118209782390931),(291,136905640812658),(293,139104664068210),(294,94902890714778204033654824),(295,12322933991431280402446),(296,8338910223695779127410),(297,100617327632498),(298,102816350888050),(299,8338914727844826472562),(300,819754100241612915),(301,134155586912370),(304,34456636623030742931537938),(307,14020088496554242416693),(308,75264118786712700137881800),(309,2454429082889463320898804423991336),(312,134154512908402),(314,1139543211641471157),(317,132506117922985),(318,11437499272096421175334),(322,1950189491675734072),(323,106394622747099001271402576),(327,30830486416546749686603786),(330,1842038771873669164),(336,1441187618846318617),(343,35738087784503),(344,2271870064087491429548119468138502),(345,4612203985716957085783),(346,1117027411990839411),(349,76472860125378538892402841),(354,8338910191807794069618),(359,11585073224685896048666),(361,8080281956762583310425),(362,32946770778245046251094044),(363,842271545871089778),(364,9150449853955188408377),(365,16040599723),(367,9187491980680044454033),(369,123709487816849),(370,37478951172067865624117276),(373,1135012671697158200),(374,35738154893338),(380,16174817440),(381,8855274924974552252467),(384,9187491979584224264337),(392,15054128484547981606941),(393,4243210557447610228814),(395,589329282357264529294382735502),(397,9335133488913398866065),(398,999917328266371207),(399,8892402629995918655633),(402,616566985831266862540575596744),(404,134705409581170),(407,5050916748231932690344004375937168),(411,999899733798363233),(412,124808731189362),(416,8855446081008154804368),(417,1008928926708908146),(418,12322888959833724805134),(420,10469728343),(422,1441288233086795824),(424,134705409843314),(426,7464233779847732961745848897241160),(428,123708950913169),(429,999920078253867147),(430,10552573551335520911386),(431,563012082338488349),(433,12953485484),(437,940872213068901044927098134600),(439,4132561606655254863912),(440,71939277616854541312581830),(441,62126769504273),(442,1121527163595857935),(444,66526963753040),(445,120410819158130),(447,1080983769819512859),(452,436897548205678607),(457,9335043393282626437235),(459,139103321661585),(460,936862535504150670),(461,123159932829755),(462,8892344075503846113422),(464,1008926175781421144),(467,13577366650333038239821),(477,71939572782774669333356749),(478,9335137999663006326960),(479,4464630028179209642009),(480,1013428127551463581),(481,9298244502719494168718),(482,343046002945987933917392894879980575006768),(485,9298276029016866521177),(486,120410684416114),(487,123709286916241),(488,132505379938449),(489,134704335839346),(490,136905641074802),(491,132506654941329),(493,8486506676690668044456),(494,123709756219537),(495,6936814367895756473024914393219078),(496,136354072559675),(497,9298276029017134923869),(498,2535598340524442603861469882122289),(500,8043645190834743615543),(502,856740949624751114368181665818),(504,986406529451376754),(506,1085498363892015185),(507,131953878859888),(508,130870426222777471049449478),(511,8338928240844812271730),(513,9298276030116244635762),(515,97315168198685),(516,1121511768218574962),(517,4665503920111754023666188860063859),(518,41376886875193639104253563676354363481),(519,1121499123834839191),(520,139103322153074),(521,9187491979034468393074),(522,1139540462795399282),(523,1004423125910388880),(524,28110587807869520008265734),(526,103372308143979643743690822),(527,14905261979072161218600),(530,436897548205613081),(531,9335174030110366564560),(533,70427898675125208245993606),(534,113811937222791),(535,122599909056541),(536,8302025738900263403673),(537,29319661214940391788568594),(538,1103506163989913714),(539,73752592536779443454320793),(541,1499200),(542,1013431975841865881),(543,188022394642502),(544,188022327492678),(545,14563336262),(546,37388756518826913407556672838206373898),(547,130855776739463),(549,1139534415548457120),(550,1085495068511805582),(551,113811735838855),(552,986407080079573106),(553,1035941726299537547),(554,69521425955105635693109454),(558,986407080079966322),(565,113811265994887),(566,549711876443425437826919530611),(570,122609975697433),(573,1117024664487215239),(575,9187491972435921838224),(576,9187514494833447780466),(577,1013430876934668495),(578,9298280541963484004523),(581,1121518367436062921),(582,103670001262959567227592760),(585,1085491220153868441),(587,105562780868657),(588,9187564039927510597789),(592,136901748514982),(593,41210895639958182262732954759022772376),(594,8191336271657335070835),(596,1071958977708130439),(599,1558296054712647754),(600,75264524642109967228846253),(601,1558296054712582170),(602,8080642291464701821042),(603,1099002568859426930),(604,119860593033275),(605,9003006521148205080690),(607,8781686107067412463784),(608,213874205220881),(612,2535600817008984088950525611352104),(618,32989308600349),(619,470971566851927673633430077178274692349962),(620,19194413115),(622,1837521980522823709),(626,12987070844371909402653),(632,139104932815061),(634,139104395944141),(635,121510733349021),(637,72846562295392469431746720),(638,15976015411290897334454),(640,307038449514705753353537241116),(642,139103053611165),(643,193520556802128),(644,124523824041332732282282032),(645,508950192964730897),(646,6510313552),(647,616563963258436380189437141134),(648,102814874386546),(650,745491),(651,74961665939322517894914128),(652,1585333595798102089),(653,53332488618010),(654,12618117938603604238415),(655,100949106403997718168084494),(656,157244792987662),(657,8191345281056015335538),(658,712730),(659,1139477232420061240),(669,1139531665829879979),(670,193520556802136),(671,35737886392334),(672,9187460451086150049906),(674,136903694655602),(675,33539064528951),(676,124259378307186),(678,8080646800015688802418),(680,132502292406414),(682,28110587830386968389304326),(683,1013431975439179921),(684,827016490278177945588622549056),(688,8338914727845095194738),(691,6936868841790956866814971727798287),(692,102816619528342),(694,12618536779966422147151),(696,102814673166450),(697,8191336267258550116494),(698,1139543210299138205),(699,53331616178190),(700,8892371092703496446067),(702,26106093647),(706,8892398124748231852202),(707,37783396483989687744757812),(708,68723839205405),(709,3579082729848245289008),(710,1080987069696835665),(712,1135012671697158205),(713,76473708761184222754504909),(714,9335174024612338540658),(716,19193618461),(718,134152969150578),(722,8302034752697594519697),(729,4132561606655254822952),(734,132506654793842),(735,1139547610090455154),(737,1139532766214004890),(749,3758546994),(750,114857140314784724117102651),(752,1139544862318379185),(755,1747449987975569480),(757,1017933926738837618),(759,842273746169413746),(762,75264155680205243925020687),(766,927841588460568591),(767,102816619225202),(768,102816619479154),(769,9335169525958097338483),(770,9335169525958097379443),(771,1098993770350174322),(772,1117005966950203407),(774,1121511768487010418),(779,986406527370879090),(780,8523413693231168700599),(781,19647221532260593261690886),(782,71939609680763667063554187),(783,62126769537041),(784,9335174027361318928498),(785,986406526230118514),(786,1139534415481421978),(787,139104932823154),(788,124258908258418),(789,15101075601),(790,139104932790386),(791,235859404849239),(792,8338910223695174844530),(793,76171514195260711783161971),(798,66528238829624),(801,12322934004626561294353),(802,37783396497502685851615297),(803,842266599142613106),(804,1121530463808970968),(811,563014282167197776),(818,9150449851753615007760),(824,424),(827,213856219643910),(828,14631256091),(829,216055242899462),(830,8265145767599912657039),(831,102816619585650),(832,213308745809960),(833,1585399024054968408),(834,222652312666118),(835,224851335921670),(836,224853617901608),(837,3449143),(839,432),(840,3547451),(841,11806479223652350386231),(843,139104328523890),(844,623997044287575754777027838067),(846,3350805),(847,3514649),(848,12550856818),(849,3416349),(854,3514655),(855,136353804386393),(856,102266863689843),(857,36270136028414079079350296),(858,420),(859,213310893555784),(860,3187043),(861,122608097214603),(864,139104932790485),(865,428),(866,8117346601489736605841),(867,34456525915544701768908806),(868,3383607),(869,120407060603014),(871,3547447),(873,1121520016703529074),(875,3350841),(876,8043748803868984664179),(877,3416379),(879,869293695404581017),(880,842273747041992818),(881,136355885244595),(883,549711574027467032745647095923),(884,1504253408134668358),(885,626465670036393533157133615219),(887,3547457),(889,1121528813870252208),(890,37480131907821365445066780),(891,3318099),(892,222656742391880),(893,224306009833544),(894,63779392602162),(895,76473745587107379573063794),(896,6510280784),(898,981897980947316763),(899,3481935),(900,3514703),(902,5906292806),(904,3383639),(905,4243188036700694315095),(906,3514711),(909,36271058496239748084465688),(911,1139547610090717298),(912,3514715),(914,66497819980831275630149747),(916,1824024375511933004),(920,1103481976277581939),(921,623996742093050392255105949896),(923,623996742093050392255105958088),(925,3449191),(926,8855504620655008465011),(927,1121528813870030962),(930,7627097208897392872371151748735037),(932,102816619348082),(933,626471714886888568383459295347),(934,544999334170386520),(935,391843957598208026),(936,3416435),(937,3449203),(938,68727262249052),(939,102816619323506),(942,139102986346610),(943,102816485163122),(944,563016481593065532),(945,32989308665882),(947,66524816007216),(948,119860593377424),(951,9150422813657874776121),(953,157236270391325),(954,1103484175300837491),(955,8855301948774091194429),(961,9298276029012705771609),(962,102814673059954),(968,4243188036150737166365),(972,1116992773347090489),(974,35738154885145),(976,9150666051479267491982),(982,9150593986729276547159),(983,12953395360),(989,136354474958935),(995,132502560841867),(999,1116998272919207993),(1001,9150593984536427307062),(1007,1139547611030405301),(1008,1116998270905163831),(1012,34155733486840923407417393),(1018,131957033328807),(1028,63228026224727),(1030,1013431976445845649),(1044,71939609626716070803980403),(1051,71939609626716071944831091),(1057,1504313881341321286),(1062,1441218405574451217),(1066,36573585126071831024336951),(1069,1657439569421631592),(1072,4464621025927757307959),(1074,12322934001327489499206),(1075,14429905031),(1076,71939277603337694646222986),(1077,3383583),(1081,76472638732920062094139546),(1086,10552654622728702066785),(1087,37481165033591828967596120),(1088,544997684231733304),(1089,3449209),(1090,596759038729620380977033912376),(1091,1008908577555570715),(1092,119311441690777),(1093,53332220182554),(1094,103371644061172647422779471),(1095,157244794028188),(1096,193520556769360),(1097,13872496542763753201752),(1098,1035947773545725979),(1100,1288155949748682854),(1101,589329282504743856256118620215),(1102,1585335794821431325),(1106,66527433523256),(1108,68725987016733),(1109,1117024664621293736),(1114,119860392173706),(1116,8191345281055679725702),(1117,3547423),(1120,8486466123397394456592),(1124,1288082825849528379),(1128,62128917250127),(1129,4464621025927824416824),(1130,1540294300318351379),(1132,71939388301816535211712654),(1134,136355079839911),(1135,139104597434539),(1136,1581225),(1138,1040449725315334286),(1139,1013430325634900122),(1140,1071957328037863559),(1141,75264524637605818181296335),(1142,102815814008966),(1143,102816619380870),(1145,3514721),(1149,14),(1150,3383643),(1151,3579078226249758760989),(1155,1040449725382910154),(1156,139103322218696),(1159,123709286916303),(1164,47834259308558),(1166,37783396492986990186659865),(1167,13577312604388730871887),(1169,139103053766856),(1171,3416445),(1172,136905573982361),(1173,9150593972441799458873),(1174,126457662332999),(1178,8191340772507981660298),(1179,1818831),(1183,842273747645841542),(1184,1843407),(1190,132506654916777),(1191,15101075609),(1192,155),(1196,4362567728),(1197,1540357522237046863),(1198,13208413754460270542886),(1200,9187559527530716823696),(1204,9150670557824788332711),(1208,102816619372691),(1211,3481969),(1215,8191336267258549878922),(1217,9298244511517264707756),(1219,623996742093050392252958212264),(1220,53332220182542),(1221,4612231007314788229180),(1222,1958115),(1223,1918659564040838266886),(1224,14020088509751603503133),(1226,136352327213111),(1227,100615380688935),(1228,13651153631026661179442),(1230,1071958977036796042),(1232,10469466139),(1233,1139547611097399503),(1238,136904768757964),(1240,990912328974688403),(1242,11585073225236054728730),(1245,16980344941),(1246,1085491220020134095),(1248,69521425950599287017750662),(1250,123709890977992),(1253,114912791191690),(1254,1585399025061601359),(1258,136904298930380),(1260,1135029715536191581),(1261,596759038323855116184355176624),(1267,16175128798),(1269,139104597319899),(1270,436899197540294685),(1271,999919527894032538),(1272,19193847834),(1278,27506161805062804009533446),(1279,188030850367570),(1283,9298244511517265076432),(1286,12953297049),(1287,123709622419609),(1288,1071958975426150439),(1293,68725987041368),(1295,1040449725517127830),(1296,15237573608169932406810),(1297,15503646896),(1302,100616656593031),(1303,37782510950181813489213480),(1305,999917878962176135),(1306,19193782289),(1308,569519823360496332880223518854),(1309,136905574064343),(1310,1121520017039089872),(1311,1067476821644869837),(1312,132504104468625),(1314,136904701575337),(1315,71939646596776410226475208),(1325,120409074057373),(1326,1121515066753458342),(1327,136904701427881),(1328,123710025179329),(1329,8191340770307683311763),(1331,100949475365906288218857546),(1334,157235464585233),(1335,1441187618577842201),(1337,19193929742),(1345,122607828861094),(1350,9150666047630171045977),(1354,26),(1355,4362567736),(1357,1071953479747199122),(1358,76472675203001666765471800),(1359,292764765796040742),(1360,37783101318056363772248104),(1362,132506722107568),(1363,12550619187),(1364,66498742309027761852973196),(1366,1121515067021893786),(1371,8191327264457341984921),(1375,1135039612752363721),(1379,4362534960),(1380,102815746990219),(1381,118207768879242),(1384,68723839295536),(1385,1585333595798208599),(1386,213858971246598),(1387,13577366650333038387277),(1394,157234122432526),(1399,1121523315976560841),(1400,136903761952921),(1401,136905372786904),(1402,136905372664009),(1403,1441220604597854264),(1405,139104932921525),(1406,139104932823221),(1407,6937411063155531667585166083743820),(1408,614091105752682590642139422918),(1414,8781636581217151434894),(1421,12550594707),(1422,1396182411850997801),(1424,12953264273),(1425,1842034374364004401),(1426,12953297041),(1427,143),(1430,1117015867454570701),(1435,4868332964280543353680240044605467),(1443,1540294300586934359),(1444,1585329197751697487),(1445,13577348635934461657136),(1448,19193847822),(1449,139104932790453),(1453,9335137992516986142927),(1455,23878683279861125979897871),(1457,224854087524358),(1458,1441220608355999797),(1460,222657211752454),(1462,8302034751047790559389),(1468,981904030141407378),(1469,8486434619096227233926),(1473,8191340741714340675671),(1476,9335052420824927109274),(1478,1139547061341700269),(1479,98416425255046),(1481,130304208887976),(1486,12550619275),(1488,15503646870),(1491,120409074057355),(1494,103371201321342812893675584),(1496,647185),(1498,13872514559911175979064),(1499,13651396827605965365330),(1501,16175055055),(1502,8302034751047723122845),(1504,16174768301),(1505,355820108650045488),(1506,1859699),(1507,1049465171377447046),(1509,13577312602188029632529),(1510,927843788289327131),(1520,100617260572807),(1523,102816619348106),(1525,12550774938),(1526,102816418168986),(1528,1139531116678127770),(1531,61151627521332319459810089664795762760),(1534,118209782366343),(1540,435806883542358030672054009992),(1541,102816216883354),(1543,139104597442732),(1544,29319735037954828017942534),(1546,1135039612819210412),(1548,127007485984903),(1549,1071953479680008327),(1558,71937469561179452394815622),(1559,9150593984536695742522),(1560,130307094585510),(1562,1071958977708130470),(1564,517964540790104090),(1566,6510313560),(1567,8892344075504718643412),(1568,4243142982560129671197),(1571,15503966415),(1575,8781487949233832460460),(1576,70428415494743934782554318),(1577,123155503587415),(1578,123159664853081),(1585,1071984816231358606),(1586,130857521455246),(1589,8892317018168329642123),(1590,1892574),(1591,111611974221965),(1592,8080574712181725282452),(1593,1013430323420307610),(1594,53332488609809),(1596,1008925627905581208),(1597,188022394642514),(1598,8486502173637977514081),(1599,102265051635847),(1604,12282093703),(1609,1288168046524317820),(1610,614086269754220192650973413528),(1611,113256610586695),(1615,8781487939886037155975),(1616,8486466127797655748697),(1619,134702188298408),(1621,1013430877135913114),(1622,7674777876552794341512),(1625,118209782366361),(1628,842273747646120104),(1630,1794255),(1631,309519165554836406650746077233),(1632,13872496542763753201720),(1633,12618090917005437362255),(1634,224852074258438),(1635,8191345281055143190685),(1637,34759827421229969580310534),(1645,12618117945200271351833),(1649,16711819465),(1650,7674777890850203615367),(1651,113811266019463),(1652,9150449830856921317392),(1657,15503646898),(1658,589329282504815960585776996486),(1660,15973703895),(1661,1761487),(1662,62476251402708055010567876863376916520),(1663,1396179110363332663),(1664,1004423126850265222),(1667,12550774931),(1668,11438053213201253146639),(1671,1121520016703529171),(1673,102262299353139),(1676,1396179110363324454),(1678,1441187618913443865),(1679,9664323599),(1680,138546586230899),(1684,157236672815133),(1686,14631256220),(1689,12081045649),(1690,1837537373954220104),(1691,127005875183751),(1692,837770148085809267),(1693,102816485163155),(1695,157236001726493),(1703,136905574195431),(1706,8892402629996791070865),(1708,1013428677374115933),(1710,1013431972486389905),(1711,136904701337783),(1715,170435509936178),(1717,1974494),(1719,563003283695091741),(1724,1013430877135978650),(1731,2176950012070290743302),(1732,13209463093723271061542),(1735,950361788171845811),(1737,932347388588277895),(1738,136904701452441),(1742,9150404801458388541468),(1743,136345952133207),(1745,157236001890321),(1746,9298276030114096889970),(1747,29058850842),(1749,12550643851),(1751,1139531664017686696),(1754,130845172359183),(1757,932356183070220359),(1760,7969754632302258978961),(1763,136903694819497),(1764,53332153065545),(1765,9039746863817274048646),(1768,19194306647),(1772,15101321294),(1777,8597191663976556691608),(1779,1071959527262396558),(1780,139104933027954),(1782,102816619577490),(1786,9335174019114981859481),(1789,9298140877039728304144),(1792,1080983767806246939),(1793,134702725242907),(1795,9150512907648506642489),(1797,1540297598853333017),(1801,745531),(1807,7600743172038122463310),(1809,1121515067021893659),(1815,6493974569610130817105),(1819,136905372663977),(1822,139101979648157),(1823,8117382631936224346265),(1824,14967038030),(1830,131947905556559),(1832,207996898847140476067099541544),(1833,138553095626845),(1837,990912328102002771),(1839,106111194562672),(1844,136353803935833),(1845,132504104411152),(1846,837755302261776400),(1853,1117012566838542363),(1855,1135026965348057115),(1858,10552465453950152925262),(1865,517963990832963643),(1867,50583642456123),(1870,157236672978961),(1879,127007485935751),(1880,136904701575369),(1881,413),(1884,8855419053355559501905),(1885,8302034751047320739985),(1886,139104932987061),(1888,1278043),(1889,15973753047),(1890,1786012),(1891,1786042),(1893,483357),(1894,1837521980254511180),(1895,103371201177185291808202806),(1897,16175079639),(1898,68725986951197),(1899,416),(1900,56630755123279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442714 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc7208e4d0061 0xac406186fa807f 0x2a54042812b0d0e 0xea41d5885d11f6) (w 0x1b0c356812f074a 0x2d63b387808113 0x814111822119d1 0x19cc01f80890be2)) (q (w 0x390401883ad0746 0x380c3bf403f828e 0x1e542ee83ed1252 0x109c0c787811bf6) (w 0xe8c10b82230442 0x1d9401883ad0752 0x1b0c39086ad1d66 0x1ea401f848f1c6e))) (q (q (w 0x14ac1a18e4108ea 0x1d52044c5330a5e 0x24a430788591ca6 0x16b42c28b9316a6) (w 0x2242f885f30de6 0xc41d186731c6e 0x26c3d4803f091e 0x23ea044c52f08ea)) (q (w 0x2a5408e837f0166 0x1ea401f80890b1a 0x390401883ab08ea 0x20cc295852f0a66) (w 0xc6295883f0a5e 0x2201fc29f1101 0xb843b040898116 0x239402a81268117)))) (q (q (q (w 0x226074808880ab 0x2ada04dc55f0805 0x6c435940b38062 0x19443fa828c8187) (w 0x1f3a062c0ef0166 0x15ea089c2a90876 0x1902095c1bb0386 0x195c69a85b1052a)) (q (w 0x28423b83550bb2 0x106c429884910ae 0x51e50687c2825f 0x178c42985cf00d9) (w 0x1d1c2bf82f3040a 0x194401886751d66 0x28cc044406d891e 0x51a044c03108ae))) (q (q (w 0x1a3c45d87f11a52 0x161c14e864082ab 0x11dc239836b1542 0x22a476a899109c6) (w 0x3acc3b2875b0c22 0x6b410c8858835b 0x215c08587db046e 0x28343e1815500da)) (q (w 0x115c1f386fc836b 0x16c46f8acb0c1e 0xc433a82bd057e 0x1cc458d84568377) (w 0xbca0e4c0310dc6 0x19ac1be873d0bc2 0x42c0dd81c90cd2 0x22c0d641bb8062))))) (q (q (q (q (w 0x6d40dd885909c6 0x1f6c0aa8a0d0f86 0x22e03688570216 0x39aa0aac8d1102d) (w 0x2eec40b8701075a 0x22c22f81ad8062 0x6ee590878c836b 0x6d44298701076e)) (q (w 0x148a045c08b08be 0x394c3e18561027a 0xc461e88a90996 0xc46b541b590b2) (w 0xeac0978b488393 0x1adc35c855d03a2 0x6d456b847708e6 0x215c21c87db10b2))) (q (q (w 0x1cac05088530abe 0x1cec759875b0e8e 0x205a097c8490d6a 0x33ec23b847317ee) (w 0x1d1c097865510fe 0x215c0858eb30e56 0x724045884910a6 0x3a40a1406d80da)) (q (w 0x1144291835b0112 0x132c7098833037a 0x117c09388171692 0x1fc4036808b0062) (w 0x1482097ceb30e56 0x241c444807b06ae 0x205c2e5812700aa 0x4bc38088d10746)))) (q (q (q (w 0x1b0c35687f100da 0x6f404484d880ab 0x6b422f8e131066 0x1b0c356805510a6) (w 0xb0202ac7f10116 0x3a400486170282 0x156045805501da 0x114450f845f02a9)) (q (w 0x279c42981bd00aa 0x156036808b0062 0x1ab438480af1529 0x23441d586c30a1a) (w 0x20cc6238853102e 0xc403689e700aa 0x209c506834880ab 0x1702036c83300aa))) (q (q (w 0x7ac1c082b5044a 0x584336866b01c2 0x1f0c0b78e3f02be 0x1fc454a811d0246) (w 0x2b4c16880c28113 0x1cac4da82cf0506 0x1aa443586db0d16 0x48c6948c410d4e)) (q (w 0x22426584f90f86 0x15441380ff05ce 0x1f6c3f8823d00da 0xcc444840898216) (w 0x137c69a8ecd087e 0x21646b781468117 0x1f6c3f8823d0112 0x98c0a840898216)))))) (q (q (q (q (q (w 0xa0c0d882ab04ca 0x1a2c35386a30e9e 0x6ea061c9f10d52 0x1a1c06a814f00c6) (w 0x1b5c061823f046e 0x1a8c07f82e70d3a 0x42c3ed89f10d4e 0xecc735885280c7)) (q (w 0x4fc47640d58762 0x2c11982bf057a 0x3b3436a80630186 0x146c23080d50df2) (w 0x227427284e308ce 0x21ac3958a0d0f86 0x209c07f82e713e2 0x2164036810b0fb6))) (q (q (w 0x2e02a80890432 0x1b245a880110505 0x34c133406390d6 0x9fc14181b10556) (w 0x1fe03f81ba8187 0x35434586f90185 0x1cac5a885070d52 0x2a9c031876500fe)) (q (w 0x119c50687c3198a 0x1f6c173846108d2 0x216441380ff0216 0x47402a80890432) (w 0x1a1a031c6d70016 0x10fc02283f30026 0x22ec3888b5118f6 0x18c29e87350e56)))) (q (q (q (w 0x18e0058055104e 0x15441384691879 0x1b4455380c281a7 0x2d4403f86770d0a) (w 0x1cb445d86cf124e 0x3b3406a85070e6a 0x1f0c090811f187a 0xb9c03180d3141a)) (q (w 0x209c07f810b0fb6 0x154044821910b2 0x1c92031c00b023a 0x132c27187c302de) (w 0x2164005811d00c6 0x2e08580890432 0x18e0b787af0dbd 0x1f0c0b7815f01be))) (q (q (w 0x2264a884cb09c6 0x2164005875d00c5 0x1f0a031c4cb0112 0x1fc403180c39d96) (w 0x18e04488590432 0x1fc08f80d51821 0x23ec54a850d008a 0x1f0c02a882700c6)) (q (w 0x31d40dd407f941a 0x18c0368531102e 0x22ec4f8811d1706 0x18c29e806d0e6a) (w 0x15603f8055104e 0x3d400180190159 0x1014432830508b6 0x87c26284c3069e))))) (q (q (q (q (w 0x2a5403d878d023a 0x1c242658a731d3a 0xeac361850d0d5a 0x35ac2e78853102e) (w 0x315422f810b0cea 0xa0a00cc0550a6e 0x23ec367807b1422 0x35ac42940638d1e)) (q (w 0x24dc40b801911a2 0x1c041fa88a48033 0x3154212870c80db 0x14dc00c852f104e) (w 0x1b200cc0550f52 0x1f6c50d8e5f053e 0x20cc02a87a90216 0xedc429822110a6))) (q (q (w 0x134c3e18b250f1a 0x644198c3d0e02 0x1fe40b85cf00db 0x234442985c900d9) (w 0x15f42f3406d80fe 0x20cc40b83ab0a1a 0x1ea40e4885308f2 0x64036805518aa)) (q (w 0x315401889370a6e 0x6602a853700da 0x183c308866b10b1 0x15942ad406d8996) (w 0x133c17280bd04fa 0x1bdc37c873909ba 0x9fa03fc1870d12 0x6dc517807f046e)))) (q (q (q (w 0x3acc3ad806d0c82 0x1a3c3678ed70ea2 0x64402847308ee 0x214a036c1db08d2) (w 0x19042bf85d7154a 0x84203fc3a3040a 0x8ac0d7826b0766 0x1fc31c86150fd2)) (q (w 0x2a5c0ed806d0a1a 0x642398805069a 0x3acc3ad86e504ee 0xc4413406d8c6e) (w 0x1f5c15787ec80ff 0x314c03f40899002 0x19e033893e815b 0x2f654a811d17d5))) (q (q (w 0xf82069c0310d5d 0x111425740d588e2 0x17740ba8d5881c3 0x20403587eb0f0e) (w 0x23ec44787050146 0x42c296804d13e2 0x3acc3b286c30d5a 0x8c22f8c930a52)) (q (w 0x14a436186ad01a6 0x63a035c07f015a 0x19c15f40ed817a 0x6a401189f1023a) (w 0x34c03586c30d5a 0x135a033c0ad00fe 0xfbc084818513fa 0x27c402287210e2a))))))) (q (q (q (q (q (q (w 0x23ec04286c30d5a 0x5d417a80a280d7 0x1ac3f58787026e 0x223c38280810fb6) (w 0x1ab429689f111f6 0x1b3c75986e50d86 0xc441385290d1e 0x1b0c35680231926)) (q (w 0x119423780ad0a52 0x19e0188067104e 0x3b2035c0310181 0x1ac08e8aad014e) (w 0x34c22f806700d7 0x29441840678f52 0x3062948ec6814f 0xb343ce40ed815a))) (q (q (w 0x2a54711818e81eb 0x14a406380ff817a 0x31c07f80ec823f 0x2b4294845f01a6) (w 0xefc767406780ce 0x2b6361871501f6 0x30f415485271059 0x208c41087fd1436)) (q (w 0x32069c0311056 0xaa44f880ed808a 0x2d1c5d6883902d6 0x42c069803100ce) (w 0x1c54356869f00ce 0x34e75986e50d86 0x19c06980ad104d 0x149c61e40ad8062)))) (q (q (q (w 0x3ee1c488fa81a7 0x32090c81d108a 0x1b0c356869f0552 0x11421d8eb30dca) (w 0x1ab44f888fb0242 0x19c03f85310d86 0x3ec3eb4127815a 0x209c09083bf0fa2)) (q (w 0x14c40188067024e 0x132c54e40ad815a 0x2a5a090c3ef0e26 0xaa461e863d0cb6) (w 0x49c0698858824f 0x215c40280670552 0x1f6c069c83f0216 0x1b0c3178158824f))) (q (q (w 0x215c0568799025f 0xc40698827024e 0x6440240ad80ce 0x200a056c83f015a) (w 0x2472069c7fb1db2 0x215c41988590226 0x216414f891c824f 0x49c08587db1066)) (q (w 0x1fc011852910ae 0x108406d4127815a 0x40c21f800f04da 0x1a7c38a8045020a) (w 0x2a5447d863d0a2a 0x14a4419814d0d86 0x1fc42b8113046a 0x4ba007c0ad00ce))))) (q (q (q (q (w 0x215c09387db053e 0x3c085806700fe 0xda41ef400f8f52 0x1c541988013008a) (w 0x1c3454a88fb187a 0x20240e0882f0d86 0x30f42aa8700815b 0x2a5447d80450026)) (q (w 0x36e361871518f6 0x1a5415280d7005d 0xc1c21782a10d36 0x433d800d146a) (w 0x36c40088130fda 0x11463d83f307d6 0x1ab438a86e50026 0x1c3454a88fb0d3e))) (q (q (w 0x2b429886c31d66 0x6018806700fe 0x2232017c0db0e19 0x6a438a8811106e) (w 0x19cc05686c30a5a 0x19c03f88090062 0x41c5e281ec81af 0x204c76c80bd107a)) (q (w 0x14c42948001005e 0x1fc007806701ae 0x1ab437280ec8003 0x2a5447d83e90d3e) (w 0x1ffc3ea86c31d66 0x1f5c14c800c81af 0x1ab437280451002 0x2a5447d802f0d3e)))) (q (q (q (w 0x35c29486c31d66 0x19c03f88090002 0xdec1a383028003 0x91c2048c790c96) (w 0x3c018818f0a8a 0x784474400d8a52 0x288c67980c901ee 0x32601886731742)) (q (w 0x189c30384cb0741 0x1a1c04540d79bd2 0xe8473f84ab105e 0x31ec05d804511e6) (w 0x1c5421f8013152a 0xafa05dc8fb0d86 0xf9c06b80bb0cfe 0x2a5438a811d18f6))) (q (q (w 0x35e00780670d86 0x30b207bc0310a81 0x2042fa88c102ea 0x2a5447d870500f6) (w 0x6a429680670ce6 0x1cc01880f7031e 0x8d40d485ef001e 0x36c21f407381ae)) (q (w 0x1b0c76c87151026 0x205407d883c81af 0x340d080d781ae 0x14c400780670062) (w 0x403f80730a52 0x19c06480d6801b 0x1fc03985290a62 0x1d72006c00d0002)))))) (q (q (q (q (q (w 0x1ce1d080bb0996 0x2ab42118de30c95 0x1cc3068525023a 0x3c12380670062) (w 0xa6436385da80e7 0x28c0228085026e 0x376435686e50d9e 0x3acc3478a9511f6)) (q (w 0x2de2064c7db0d86 0x18342a1854b01ba 0x1cc11a80c9023e 0x4007803104ba) (w 0x189a039c00d00fe 0x2f41d080bb0996 0x1fc01d8073031e 0x2ee033800f0002))) (q (q (w 0x1ab437280ed0145 0x2a5447d82930d3e 0x19c06486c31d66 0x3405d87db00fe) (w 0x1d44ea40a38002 0x150c2a584911552 0x2ec11a80a3023e 0x3c01d8073031e)) (q (w 0xa6404440738002 0x10fc06d88010fae 0x63a03ac6c30e2a 0x1c5463d83e70c1a) (w 0x3c03380898d86 0x1f5c0c883f88147 0xc1406d80130af6 0x35c38a8597087e)))) (q (q (q (w 0x19cc361868f11f6 0x4051800f00ce 0x14c42948075055a 0x19c03f800d00e6) (w 0x1cc2948075017a 0x6033807f001a 0x363f582b30ff1 0x1ce14281910501)) (q (w 0xaf203ac29904fd 0x28e0e686bb05ae 0x2b205dca2f0f39 0x6400040ad8062) (w 0x18ac3c340c9907e 0x1a3c40888bb146a 0x14a441380671012 0x401880c90a5a))) (q (q (w 0x36e530854480cf 0x20cc70980bd0fe1 0x31c00080db031e 0x3c064852900ce) (w 0x3600687ec8003 0x1ea2007c019107d 0xccc14740018002 0x27c40c28515008a)) (q (w 0x1ab41c2856316a2 0x1fc3d683ef0d86 0x20a200cc0310a6a 0x401886731a6e) (w 0x34ec0044067834a 0x15440c781a7018f 0x2fac30480310af2 0x63a064c11d00f6))))) (q (q (q (q (w 0x1e8423d819d018e 0x2fac5ce8bc50192 0x11a440580b1185e 0x4745a8807b0ce6) (w 0x1ab403387d313e2 0x64298807f0d86 0x342456340c78062 0x1b3c339892b1002)) (q (w 0x1b0c3568b510d1e 0x11a4063881c8193 0x1fc03387d30192 0x6601880190a62) (w 0xbc063c0c90fad 0x32603f801900ce 0x32406dc5310159 0x223a00cc01900fe))) (q (q (w 0x353c118826f00a2 0x1ab42988061039e 0x2e3c3ba86b11a72 0x1284361806701ce) (w 0x34dc5d08cf31446 0x14600c8001034a 0x1f7456a83a70d6d 0x5b463840618f9a)) (q (w 0x81411889590b22 0xbec1af813280cf 0x644141823d047e 0x9cc03080670402) (w 0x63c328857f0c9a 0x3acc3a380010ce6 0x1a3c36786c30d5a 0x1ec54a811d094e)))) (q (q (q (w 0xc441388fb010a 0x132c362406790b2 0x1f742178b490f66 0x1cac00087cd0bfa) (w 0x2a5408e88fb1d66 0xa5c11f898e8193 0x32414082830522 0x63c0eb814b0322)) (q (w 0x1ec34786cf16a6 0x23ec0428a95008a 0x18468982828193 0x291c0a5857f0322) (w 0x32442c8eb100ce 0x1b3c75987470ce6 0x1ec54a8a450d1e 0x23ec0428bc515e6))) (q (q (w 0x1872030c8050062 0x8f414180630322 0x2f1403087d10fce 0xc434786cf0ce6) (w 0x18e5568bec80c3 0x291454a811d00c2 0xc4413846108ce 0x2ab40c7406188be)) (q (w 0x4743c487ed1bce 0x27c451a807b0162 0x200440987d716a2 0x1ab4339853500c2) (w 0xc402888270d86 0x18600c845f148a 0x17e411e83ef0fd5 0x1adc35c855b0bf6)))))))) (q (q (q (q (q (q (q (w 0x19342bf860f15ae 0x1d1c5a98e7f0ca2 0x117c76b87511d66 0x1faa033c46708c2) (w 0x644141823d0626 0xdfc033818f0296 0x2a5434786cf0132 0xc441388fb00f6)) (q (w 0x266443882e80cf 0x18c04c8af300cd 0x1442b18a95023a 0xe1400c845f148a) (w 0x18a030c0610a62 0x332c3f6836515e2 0xc3c18380b114be 0x200440987d7060a))) (q (q (w 0x1c3463d811d008a 0x19cc54a88fb005e 0x1b0c38a80190002 0x1840188051104e) (w 0xc4413806101b6 0x146174815c8033 0x2622030ca350efd 0x1f442fe877d075a)) (q (w 0xb64090800c80c7 0x209c3f58c2f0fee 0x4d469d400d8062 0x1f643e98ed880cf) (w 0x1b3c2a881911a32 0xc447d868f00f6 0x368c3c540c98032 0x1df42fe851e81b7)))) (q (q (q (w 0x34640c9843281bb 0x1c2436780db01ba 0x1b0c34781290d5a 0x2c45a840dd952a) (w 0x1ab433988030fb2 0xd9c57f40ed8d86 0x3de5338b490756 0x14d2006c5310019)) (q (w 0x31ac3c541038062 0x3b2c1d681010f82 0x20543f78287031e 0x3b62080c0010062) (w 0x41641387e7185e 0x209c42b84691db1 0x1ac408088170062 0x640818eb30e56))) (q (q (w 0x19440b98a5c8203 0x44c22f80d68227 0x44e64b86b50e76 0x209c080818f1092) (w 0x40600c80310d62 0x15aa08fc0191091 0x19cc186834507ea 0x1ec2bf844c8243)) (q (w 0x85c18681210ad6 0x64408f8121902e 0x209c080818d1a72 0x1ad439d86c30e12) (w 0x3a4a080c83f0062 0x394c74b411f88d2 0x23fc3e141279066 0x268c2cd845f0aea))))) (q (q (q (q (w 0x47c42b812715f6 0x1fc4419818f07de 0x14c43588031104e 0xef4578411f8202) (w 0xfbc0938b8d1346 0x47c10b87f11066 0x209c00c80010ce6 0x20fc08085310062)) (q (w 0x103c5d380088203 0x35c29a846910ae 0x42b480e701d6 0x1fc5e0811f8062) (w 0x38dc6e5864c824f 0x39c22f846910ae 0x1f0a099c0010ad2 0x243c881d31592))) (q (q (w 0x15a407381331066 0x49c03f808f0a62 0x20fc5e080010062 0x1fba047c0190202) (w 0xc4413881501da 0x207406480dc81db 0x3b40188827020a 0x10aa064c019011e)) (q (w 0x1934328855104e6 0x32471b818f0356 0x64000845f08d2 0x23c00380fd104e) (w 0x15e02b80310006 0x30f463d84cb1cb5 0x209c02d805f00ae 0x40c01886c30e2a)))) (q (q (q (w 0x37c215865080af 0x11a40648e37031e 0x1c07e882708be 0x105c0188003011e) (w 0x40c00080570f8e 0x80c10e81aa800f 0xf9c263805903fe 0x1c61e8c7b0996)) (q (w 0x15c3e384170276 0x23c41386730006 0xc400c86c30e2a 0x25c4ce40078206) (w 0x327a02bc6730356 0x80a012c673004a 0x9408b80170036 0x105c02b818f01be))) (q (q (w 0x32471b84bf0446 0x4339845f08d2 0xc404788270032 0x35c00381d50206) (w 0x1e0188019104e 0x14c400688c90f59 0x28e2006c031104e 0x194457a8c350bd2)) (q (w 0x117c0068e370356 0x17c36186ad0ce6 0xc00c809316f6 0x10fa00bc08f000e) (w 0x17c00b87011b76 0x209c001809316f6 0x643618715011e 0x2dea00bc0070062)))))) (q (q (q (q (q (w 0x15e0ea8019164e 0x46408b80df0305 0x364c0c780250036 0x38dc25f822300ae) (w 0x4339845f001a 0x6436186ad011e 0x3600b81d5000e 0x1c29880ad104d)) (q (w 0x482003c031001a 0x1ad439d86c30e12 0x6445938200801b 0x85c41380ed001a) (w 0xc400c8673000e 0x132c33689d9011e 0x7942f883a30a1a 0x1c0c4821707b6))) (q (q (w 0x1e04780190ce6 0x20fa006c0b111f5 0x117c07f4007800e 0x117c23488571c6e) (w 0x35c00bc031104e 0xc400388270032 0x14c400b80ac8037 0xc400388270036)) (q (w 0x34d442c4007907e 0x6e412e87df1646 0x63c4278b490756 0x200c40a884b0fde) (w 0x332a00bceb30e56 0xc3404281850dd2 0x1cac546881d1692 0x11a436187091d66)))) (q (q (q (w 0x23ec54a804508ce 0xc40c781130037 0x1fc2348467002e 0x5e3588019000e) (w 0x9640a88d11095 0x5c0128ed9102d 0x5e00c800700fe 0x1a642bf89bb123d)) (q (w 0x213c5a486510996 0x1d1c39588151096 0x15aa02bc18d1d66 0x34e42bf8191192e) (w 0x11a402b801b0ca2 0x1c35a873b08be 0x1a0c0c680310032 0x1c03f8eb30e56))) (q (q (w 0x2f408f4017802e 0x5e00c807f002e 0x15e00b85311d8d 0x37b202dc8091065) (w 0x25c4307819f0466 0x117c23488570c9a 0x1fc05685310002 0x20fc00b853100ae)) (q (w 0x1fcc00687dc802f 0x363398819100e 0x129c00680f7102d 0x3acc39588490206) (w 0x1c36187150e12 0xc400b88270032 0x20cc46487f0801b 0x14c441386c30d5a))))) (q (q (q (q (w 0x3641f8031001a 0x1cac42480f710a5 0x1b0c38a87091d66 0x209c0038103094e) (w 0x1e40b80190062 0x19cc5a8837501fd 0x215c00bc6c30d5a 0x11a422f8031104e)) (q (w 0x2b40188827001a 0xc441380070a62 0x1c3422f8016800f 0x1e003883e801b) (w 0x6641d80770f0d 0x1b94568805115ed 0x15e76b86db1d66 0x1f0c1c5817101c1))) (q (q (w 0xfbc3b98109030a 0x1c8438a804d0002 0x1b0c3568b510106 0x1c2948dd91066) (w 0x8c42c8031104e 0x28340004007800e 0x4005883e80bf 0x253c003400b800e)) (q (w 0xa22003c00b0002 0x2e00381a503ee 0x16f203bc0070e7d 0x1b3c039407f800e) (w 0x23e003869680e7 0x24e0ad83951299 0x224419880150831 0x23cc21f8c7b0502)))) (q (q (q (w 0x123426f812d0d92 0x215417686e50dda 0x5614d82cd0d26 0x1652039c67300e5) (w 0x189c71e850515e2 0x2056c0070002 0x27b4419405580aa 0xc441387c31b3e)) (q (w 0x3262c687008163 0x3763398223063d 0x38600381a50c01 0xc412584bb0cd5) (w 0x1dcc3e440ed800e 0x1a3c3d684691176 0x1c8a07fc827187a 0x209c3d684b31b4e))) (q (q (w 0x12cc31f88388203 0x1cac39788fd1106 0x1f8a080c1010a7a 0xa6c3ad87d51442) (w 0xf8c23488850c7e 0x9c138860f0202 0x15fc1cc834f06c2 0x69c2bd85e50bd2)) (q (w 0x47419180951832 0x20140ab8dab0a22 0x19cc11c806701da 0xc476380e1104e) (w 0x1c1a180930162 0x9c5e0818e804f 0x3b1c00383430126 0x16ac45a8398804f))))))) (q (q (q (q (q (q (w 0x2540d3857b1156 0x62c6d585110646 0x1442049c0070ce6 0x63c0e680ed9d5e) (w 0x339a049c093000e 0x144433983230256 0xd0c05880270126 0x1d7a013cec7000e)) (q (w 0x16745bc4093800e 0xc43068545048e 0x40601380071d8e 0x15bc32583290579) (w 0x63c0e68eaf0146 0x40400383430076 0x191a051cec7004e 0x7d2066c007019a))) (q (q (w 0x73406680fd0082 0x4003803b031e 0x379a020c0311d8e 0x28c57780410cfa) (w 0x4040c781cd1d5e 0x357c01886730686 0x1c013803b1d8e 0x19c5bc85448083)) (q (w 0x19e00380310c1a 0x63c0e680ed0685 0xec763804100ce 0x72013c007004e) (w 0x6fa00ec0070abe 0x341c0a24041800e 0x10422984bf1816 0x74339818f039a)))) (q (q (q (w 0x339c2b8800880cf 0x1c0208453043a 0xd841a08ce48147 0x46c5968549093e) (w 0x7d400f825b086a 0x25408680370306 0x1c1a180310012 0xf9c63d401f8002)) (q (w 0x3fc31487150a72 0x7c12a86c30a2e 0x114c2af82c50146 0x740338041104e) (w 0xc476380070686 0x19c1a1401f804e 0x7c01d8ec7000e 0x55a00fc027000e))) (q (q (w 0x19e0038ec712a2 0x339c051c20501b1 0x104229803b0012 0x3b1c013834300ce) (w 0x142884027800e 0x3b1c00f8007004e 0x9e0038156803f 0x2c200fc01f107d)) (q (w 0x3b1c0038153048e 0x63c01d80b080cf 0x7c003821300ce 0x7c02f883f1d8e) (w 0x36bc1bd8270803f 0x17cc491824b07a2 0x63400386731306 0xb642178d9c80bf))))) (q (q (q (q (w 0x226a033c805152e 0x215c3ed80b18536 0x340402f856f0f76 0xf5c1118c350952) (w 0x201401888270ce6 0x7c20b800b031a 0x3362c8806680bf 0x2c003805f0d2e)) (q (w 0x15fc59b8a9480bf 0xe0c1d1870081db 0x12f41e6800900d2 0x12a42b7825b096e) (w 0x16444ac8205186a 0x192c07685ad0c42 0x1dc22f849d15e2 0x63402f8545048e))) (q (q (w 0x420b85310ce6 0x17e00f8007100a 0x6940c782151505 0x16e420a80dc80d3) (w 0x3760c7801f000e 0x19c3bb886110ad 0xc441388050fb6 0x105c03480cd01ba)) (q (w 0x189a033c05f003e 0x1c000862d1bea 0x21430d86c6819b 0x1146da8bcd0506) (w 0x1c3398b5113e2 0x1b3c36186ad0a62 0x256401888270d1e 0xbac3ed8291052e)))) (q (q (q (w 0x19c51180cd0b22 0x17c0c781d7042a 0x17e00f8805082e 0x6240ce821b1869) (w 0x17c41f40678ce6 0x17e00f841700ce 0x33600384f90eb9 0xba031c7d300c5)) (q (w 0x1ab45a8860908d2 0x22a017c8270d86 0x445b187170e6a 0x2a7c17680730b16) (w 0x1fc414d82cd0a7e 0x1eec40288570fb6 0x22e42c8031104e 0x1eec40280b110ad))) (q (q (w 0x209c298867300c6 0x15bc00f800b0062 0x81461a898311ba 0x2c0c686730116) (w 0x18e00f805f019a 0x13dc25480cb0011 0x5b463583d70446 0x63400f867300c6)) (q (w 0x18e000805f01be 0x23c045c4fd0d1d 0x592005c00b00c6 0x13dc064816d00e2) (w 0x1dc22f849d15e2 0x7c298800b0a8a 0x1c000805f01be 0xde442b400b907e)))))) (q (q (q (q (q (w 0x209c034807f0b1a 0x2c00f85310062 0x1a604e882680c7 0x7a40ff807b0062) (w 0x19cc27c866d1726 0xe8c55f4071803e 0x1de26584f70a0e 0x215c3ed80150fe1)) (q (w 0xc441387bb100a 0x63c031807110b2 0x5641f805f0016 0xce43658059098d) (w 0x33cc27b82530012 0x34dc6ca86190a1e 0x14c400080070062 0x8a403b4063803e))) (q (q (w 0x25c02c84c70996 0x2a6c0d3860f06a2 0x79c2d68c310c92 0x11342f6832f090a) (w 0x19cc258858f042e 0x7c42c85310062 0x394202cc0ad000e 0x1a3c1e280730366)) (q (w 0x14c42c6850d09be 0x1e02038c01f10b2 0x1ab403887fb1b46 0x1f6c22f846108ce) (w 0x209c02c80c90d86 0x18c05681d70062 0x14c4005818f00be 0x38ba00ac015003e)))) (q (q (q (w 0x132c27b8507007a 0x4740b0403d82da 0x1ab4479803d13e2 0x5b403782150d86) (w 0x40188827002a 0x7c005818f00be 0x13e4333400b907e 0xf6166850a802b)) (q (w 0xde43fb879310ba 0x2b443f64059902e 0x170400a885900b2 0x8140958d0105fa) (w 0x33cc511858d0652 0x10ec516827b19ea 0x7c29880070ce6 0x40c48031104e))) (q (q (w 0xbc063401580ce 0xc44138531002a 0x7c005806700be 0x29141828442802b) (w 0x209c005801514be 0x2b4c40e400b8062 0x29440e40159692 0xbe06b8469109e)) (q (w 0x1472005c00b1091 0x1f6c14d80730e2e 0x201442b88171092 0x166413801f0a62) (w 0x209c25380a50015 0x205c00f80070062 0x204a005c01f0a62 0x35a02fc83d014a))))) (q (q (q (q (w 0x129c0038001081a 0x24073874880c7 0x1c33f8ba717c2 0x77a033c01f0002) (w 0xa5c148885d0756 0x36d4039855105de 0x1e4c1fc880b0322 0x1ec04287d308d2)) (q (w 0x23ec07d8dc91762 0x1bbc15680070ce6 0x209c75987470d1e 0x158c00580670062) (w 0x381c234812e80df 0x1c037881d0fa2 0xc4413801f0a62 0x1be41f800b00ce))) (q (q (w 0x117c1828a5f0111 0x1bc035800d017a 0xc40058827000e 0x19c0188059001b) (w 0xc441380c70016 0x18a02cc00b00ce 0x34413801f0a62 0x16400580670062)) (q (w 0x129c003800d00be 0xc4413801f0a62 0x304005c83f00aa 0x28d405a8608801b) (w 0x8046ec80ab040a 0x24c0c7803b033a 0x1ab403d811d17d6 0x1f6c36188fb152a)))) (q (q (q (w 0x14b4026867301c2 0x411a8171001a 0x7e003800b0a52 0xee00585290081) (w 0x176c7038a350cc9 0x157c0558da50466 0x1ab403d811d004e 0x13436188fb152a)) (q (w 0x1f6c00081710a5a 0x3411a801d0076 0x1c0058023003e 0x1c24d8016800f) (w 0x3400588270002 0x253c00040078062 0x2292000c0070016 0x190c3bd400788be))) (q (q (w 0x360008d6a8017 0x107a00bc3970efd 0x1a14103884d0592 0x41b8401d8cee) (w 0x8e0ba831a803f 0x9e10783b70a11 0xc61d284df0a0d 0x3b3201dcad51529)) (q (w 0x2143958b630062 0x23ec07d8eb3152a 0x8241068b5e8083 0x2172026cbc311f6) (w 0x19d200acad3002a 0x463640558002 0x13b43a5866a80b3 0x24418b405f8002))))))))) (q (q (q (q (q (q (q (q (w 0x1eda031c0010b96 0x39a402d40678b32 0x1ae16584d480b7 0x1be36186ad10f9) (w 0xde423488091d71 0x219c63e4071904e 0x1c43ed80738002 0x1be02c800d00de)) (q (w 0x1bc1f0829b055d 0x219c0a4406f8736 0x11cc1aa40718002 0xeac4688b490a32) (w 0x1be03787f080ef 0x52436c805b104d 0x40378059001a 0x1b4469405b8fb6))) (q (q (w 0x214c02d806d8536 0x16e41f800d10ae 0x904038801b104d 0x3b64413401b909e) (w 0x20644258073151a 0x184c37a406f8036 0xed40128893029a 0xde42348c7f06d2)) (q (w 0x1cc41386e7002a 0xc002801b00de 0x1d6c39586550292 0x129c00680591d66) (w 0x1f6a00ac00100b6 0x6e42b885300da 0x52200ac00d002a 0x6c0008059085a)))) (q (q (q (w 0x5641f800d002a 0x209a00dc36f0cbd 0x5442c405b9966 0xa8c153801a80db) (w 0x262c54b876509be 0x17441668eb315a2 0x1fc403688570c22 0x197c26488528037)) (q (w 0x6cc42b861116ca 0x21641668ad115ee 0x6c75986e50eca 0x5641f80150fe2) (w 0x6e34084c10421 0x13b42e18a0f187d 0x29b40fe811d09ea 0x1b600084930102))) (q (q (w 0x1ef401c8315009d 0x2d6c2658909003e 0xf1c2c98a0f137a 0xe5c3bd806d0f72) (w 0x1ab42e487a90926 0x7e00080590d86 0x7a027c3970ef5 0xb2c00a801f8552)) (q (w 0x276c17f827480db 0x42db85030b92 0x1f6c6278c3512d2 0x1ad43458cff0f86) (w 0x2e342e48ac7040a 0x215c00a82cb00da 0x7a036c7f100b2 0x2a5c0618015029a))))) (q (q (q (q (w 0x216442b87f100da 0x1dbc1078016803f 0x2b9200bca9712b2 0x1b0c356806b008e) (w 0x1b62d6885a808f 0x13e3e2820f009d 0xe5c21e813106b9 0x30e2037c0011062)) (q (w 0xdfc41a843d0042 0x209c0378b4b0002 0x154c1d1845f0912 0x140c0b880cf00be) (w 0xaa417487a90f86 0x1b0c3568eb30e8e 0x6a010c0010596 0x6e011878f0416))) (q (q (w 0x19ba011c0230f15 0x117c307854f00da 0x8c2c088811982 0x1f0c281801b06e6) (w 0x1ab4759875b0e8e 0xb2416382cb0d86 0x6e0008021158e 0x864ac8ecb009d)) (q (w 0x8428181710575 0x6c54b82a90f52 0x7c42b80150fe2 0x5642c800100b2) (w 0xa8c32f836d06dd 0x2a5c3b087650366 0x18442e88eb315a2 0x5442b87f1059a)))) (q (q (q (w 0x25744cb89988037 0x2cc22b830507ce 0x61c394882701de 0x1dbc15385af0b62) (w 0x19043228b6505b2 0x1b943ad873b0ea6 0x3acc35a858108be 0x18443f787f30e9a)) (q (w 0x1ca402d401f8002 0x61c126863f0466 0x774166884b0ba6 0x8cc67e805a8043) (w 0x16cc449824d0836 0x1a443ad87db0042 0xa8c14d81b30d1e 0x7743b0836d152e))) (q (q (w 0xb3475987650cbe 0x1ea456888570c22 0x7c1668a970552 0x5402c801b10ae) (w 0x2bc5a44015900a 0xf3c2258c948037 0x140c1cb82e302ea 0x2d243f3401f8002)) (q (w 0x11745f884cb10e6 0x21fc22f8c2f0a46 0x43fc87f70a6e 0x19b43a289ea8043) (w 0x843f684ed002e 0x1d1c3ad800d0fe6 0x1fe43f78eb30e56 0x5e00a80590fee)))))) (q (q (q (q (q (w 0x8641384691705 0x4312817d0f7d 0x13e279809a8047 0x2d2422f854d0f71) (w 0x2e2426587c5187a 0x1cac0de852302fa 0xa3202dc0011d66 0x8202fc001066e)) (q (w 0x5c42b812300b6 0x3400a8679023a 0x25043cf40218002 0x1de43d587a70c86) (w 0x20fc639801f02e2 0xdec38480591342 0x540de88271c16 0x474091802307ce))) (q (q (w 0x215c01086c30e2a 0x3433c811d002e 0x5b4029805c803f 0xfc407481490012) (w 0xb4c3ca81bd0c46 0x9c22f83cb0f06 0x217c428853710fe 0x10c418140218002)) (q (w 0x5c4052881f06ae 0xdec4138e0b0f62 0x35e4262852307ce 0x1f2c010884709de) (w 0x1c54006801f10a2 0x48c42b8eb30d86 0x16433c84a7002e 0x5e000811d002a)))) (q (q (q (w 0x7e00080f318f9 0xaa402f80eb0f3d 0x5e00b8a948043 0x20c10682090c35) (w 0x1f400e40239786 0x9e00088b8803b 0x2b44102844f18f9 0xd6400c40538002)) (q (w 0x14c04c849306fe 0x171c399839c80a7 0x43c00c405b8002 0x5c408a811906fe) (w 0x401c84890926 0x6402f80988033 0x2a5c15487a301de 0xb3432a81311072))) (q (q (w 0x6600b87f1152a 0x41e383c300b5 0x17609880a680b7 0x1e8c02e80530e09) (w 0xe409888390552 0x195475986e515ee 0x209c3f88a950002 0x5c00a80590032)) (q (w 0x6600b86550116 0x1f2201cc4a70149 0xaa454b404f809e 0x148c077804f0f52) (w 0x408e81bd0c46 0x294017883c809f 0x204c0108c7c805f 0x41668a97005e))))) (q (q (q (q (w 0x4c00e80868043 0x3acc37288fb030a 0x100c1f38021070a 0x474253855f07fe) (w 0x215c4138129025a 0xb3432a8123009e 0xb5433040138002 0xccc231863b0cbe)) (q (w 0x100c1f3818518f6 0x129c32a855f07fe 0x3acc3b286c30e2a 0x215c00985370002) (w 0x48c0278827152e 0x5432a8059023a 0x5c3f882cd0032 0x2c741304013952a))) (q (q (w 0x176c34582dd0172 0x5400b86b5152e 0x1f3402c87ef0fee 0x5654a801305b2) (w 0x1b9442b86930fb5 0x5c00980151d66 0x330c41c4013900a 0x15dc2734015909e)) (q (w 0x83417840178e4e 0x7619980488033 0x5aa00cc2970031 0x1044284021810a) (w 0x1067668ed8805f 0x60409d806502c5 0x3acc39589cc8093 0x34cc0248042809f)))) (q (q (q (w 0x38c004818f0f1a 0x214c468845f0d82 0x32cc47d807b009e 0x2ec407887df03c6) (w 0x219c7638059001a 0x8ba021c0130d62 0x2d2442f82cd0076 0x3acc3b2872b0dca)) (q (w 0x11e465f8ad08077 0x3143d488590542 0x1b9442988d108be 0x23ec042803b1d66) (w 0x4c00687f10086 0x11b417e85a68077 0x132c01786c10ca2 0x212c0128b4908be))) (q (q (w 0x960008eb30e56 0x1040a683a50a01 0x1402021c30d07ee 0x1cac02183ab0622) (w 0x102021c30d1d66 0x20c34380430062 0xc3446a88fb010a 0x1b0c38a8eb30e56)) (q (w 0x10435880248083 0x343f8803b104e 0x16476384a70026 0x157c38f4025902e) (w 0x117c05480268077 0x6f428d888b0996 0x144c24584f6804f 0xec24084c313de))))))) (q (q (q (q (q (q (w 0x1644a88001037a 0xee0098ec7004a 0x212a020c0a50fdd 0x2940174043814a) (w 0x10c468845f0c5a 0x129c01d88270082 0x3b1c012800d00b2 0x29441340258026)) (q (w 0x20fc0128816805f 0xee02b8858804b 0x840118b6302d1 0x5a020c6c30d5a) (w 0x2d2401180410836 0x3b2c759872b11a2 0x214c36186ad0042 0x1fc440b8655094e))) (q (q (w 0x94763800d0fb6 0x8e01287da802f 0x5c011803b0fe1 0x106c05d871a802f) (w 0x154c75d89c48047 0x10e08e88e68083 0x106000817f0081 0x423f817705bd)) (q (w 0x13e70f881c8093 0xf1c24981770945 0x421e40538002 0x1e8c06a803e80af) (w 0x384c1bf88951cf6 0x10c54a405d952a 0x17e2e780548087 0x39b2021c043001d)))) (q (q (q (w 0x23ec5e680810c56 0x19602f800f152a 0xfc3fb40438086 0x1743f787f30f36) (w 0xf0401fc45f104e 0x5dc024843d177a 0x10c007810b0fb6 0x126032800100b2)) (q (w 0x357416f803f1019 0x1f6c0bb804305c6 0x402c800f0216 0x12e40308704807f) (w 0x124021803f02ce 0x10c69686c30d5a 0x1260bb8a40807f 0x12642e383c100a5))) (q (q (w 0x1243b4800102ee 0x34b401f8043001e 0xc340bc403f8086 0x119c23083ab1692) (w 0x16fc6c7871e8087 0x14e000854e8093 0x154a02ec001073d 0x451940618002)) (q (w 0x1b600084a480cb 0x2db2037c001147d 0x44e040718002 0x1f60008c5080e7) (w 0x21a203fc0011269 0x46ae40838002 0x2260008148810f 0x155a045c0011601))))) (q (q (q (q (w 0x418e408f8002 0x24e0008cc68123 0x25fa04cc0010dcd 0x4205409d8002) (w 0x2a60008a62814b 0xb7a055c0010459 0x422a40ad8002 0x2c60008572815f)) (q (w 0x1692059c00109f5 0x446c40b58002 0x14c2cd8a068003 0x171c1e388eb064a) (w 0x27c40088d868173 0x25641648b511a32 0x22ec157829100a2 0xa5c34786910d9e))) (q (q (w 0x28d43c04051855e 0x5d405640bb85c6 0xa642a38d1c815b 0x2f675986e50f62) (w 0x76381801d0df5 0x4a060c03f1009 0x5c41f40c3807e 0x5e02f803f0182)) (q (w 0x212201dc03b0181 0x214c42b881700ee 0x3acc3a3872b107e 0x120a062c65500ef) (w 0x14441384870d82 0x14600b803f0026 0x2fa026c04d102d 0x1fc406080511d96)))) (q (q (q (w 0x5e3f8803b002e 0x5c402804d10a5 0x12200bc03f0fe2 0xee00b82771d7a) (w 0x30c01d80590abd 0x12541bd84368077 0x12603183d509e6 0x15aa026c03b10b1)) (q (w 0x174c42481950616 0x136c0e5823b1542 0x1a4405b820907ca 0x2b4435a873b0d1e) (w 0x2bdc14b8291059a 0x3622028ceb30dca 0x174c39c884904f2 0x1441f28b230096))) (q (q (w 0x1ad439d868f0d22 0x2bdc14882cd15a2 0x1344298eb30dca 0x30c31b87f1002e) (w 0x7440b404b8182 0x1ea43c687010092 0x137c2ea8e530f86 0x2c8c27184db09a2)) (q (w 0x18dc05b861f07ca 0xb34361870915a2 0x3d454b829110a6 0x12c061803b002e) (w 0x3043f8804d059a 0x17746494017907e 0x21c04f84cb09de 0x3b2c3e1849b02e2)))))) (q (q (q (q (q (w 0x30c06080170fe2 0x1a3c45d8eb30eca 0x3d43d440178076 0x30401d8017017a) (w 0x2ca00bc00d0fe2 0x762e483d90446 0x20fa00bc0170fb5 0x125c568403b8112)) (q (w 0x97c023404990b2 0x1d8c54b81d9041a 0x48c165806b12b2 0x274041832c808f) (w 0x94402404b8b9e 0x5e00b805f007e 0x7ba012c05f102d 0x2232026c811009e))) (q (q (w 0x13418680151942 0x2ec033404d883a 0x17c01f87e50ff6 0x1f0a027c68f1176) (w 0x1461718047808e 0x144031ca350f19 0x22ec02787f1004a 0x2d2012c0170d1e)) (q (w 0x34fc76c87b708be 0xfc3f287fb0ab2 0x8bc3fc404f80be 0x19dc31286e90b22) (w 0x11bc1f38ccb029a 0x4742b38045010a 0x2a5447d8ed9030a 0x1dfc46a83dd0f36)))) (q (q (q (w 0xfc3f38bb1061a 0x19c4383882700be 0x3acc3b2868f0dde 0x3a12022c6c30e2a) (w 0x2b4023405180be 0x19e321878c808f 0x114023806b902e 0x19c43838827009e)) (q (w 0x17c012868f1176 0x2262022c0170186 0xcd40dc4047815a 0x2041d78bcb049e) (w 0x2054023878b041e 0xfc02288030fde 0x1c1c4bb8637002e 0x30c34788bb0ce2))) (q (q (w 0x2b4447404580be 0x11e34788bb002e 0x1aa027c0450186 0x1ae338870700be) (w 0x960128827009e 0x9444a804706b9 0x17c34788bb008a 0x26b2012c8530186)) (q (w 0x121c0de841300fa 0x2b40178050808b 0x1a3c45d8827094e 0x114413806b002e) (w 0x5c02f80250186 0x114017404f9092 0x13c40c884b0026 0x17c00b803f094e))))) (q (q (q (q (w 0x4e41804013804a 0xf43c6402f8da6 0x216406087f1102e 0x17c09c802f0c4e) (w 0xbe0098025002e 0x1bfa01ec013008d 0xf406140458822 0xf402487f0807b)) (q (w 0xfc01780c1008a 0x5c061855f0026 0x3402c8853004a 0x1e8c66187a68027) (w 0x22a440f40178f3e 0x4a012c8130f72 0x1cc4607402f855a 0x195402f8076807b))) (q (q (w 0x2844ca8bb4807f 0x1d6c3ed885710b2 0xfc00780459d66 0x11e1608012807f) (w 0x4a024c2430025 0x8e4009404f8492 0x1ae0a0801280a3 0x4a03ec13f0025)) (q (w 0xae40094083827a 0x21e15e8012810b 0x4a04fc2c30025 0x73400940a1857e) (w 0x2d60e980128167 0x4a05bc2550025 0x2fac00940bb973a 0x2fe65c8012817b)))) (q (q (q (w 0x4a060c1f90025 0x23bc00940c38bfe 0x3260ab8012818f 0x4a049c0930025) (w 0x2f9c00940cb8dc2 0x2a60548012819b 0x4a067c9b10025 0x296c00940d58d42)) (q (w 0x37e250801281bb 0x4a070c40f0025 0x1d7c009402d805a 0x39e128801281c7) (w 0x4a074c2190025 0x1e1400940eb91da 0x3be49f801281db 0xfe2078c1070025))) (q (q (w 0x1d5c009402f805e 0x6045658dc08027 0x7cc01980e51812 0xe4c02a818f01ba) (w 0xfec04680b315fa 0x2d4067800900ca 0x24c184884280cb 0x3b5401887c30046)) (q (w 0x2ec43c6806510b2 0xeac413845f0996 0x6407b88d11692 0x20fc42988171092) (w 0x1b9425388050fb6 0x19c43838eb30e56 0xfc31b86c30e2a 0x11a007c05f001e)))))))) (q (q (q (q (q (w 0x474023401992a2 0x205a011c82713e2 0xc642c87c306be 0x12d2007c00f0031) (w 0x306a00cc5eb010a 0xe4409403f8436 0x10c40b4039907a 0xf9c0c281111092)) (q (w 0x27c406b811d00fe 0x22ec759872b094e 0xe433887070d1e 0x157c05a8019104e) (w 0x9200cc00f00be 0xeac013402591a2 0x11c08e883f102e 0x3c2af885304ae))) (q (q (w 0x8a007c05f0032 0x64007868f1176 0xec2e78446801f 0x1dc5db88568033) (w 0x26403f8bfd07ce 0x1d4c0448005016a 0x20c01840238d6a 0x35442980c50046)) (q (w 0x660078019107e 0x215c04c801f0519 0x8e30281fa803f 0x201407985890795) (w 0xa3410287c3004a 0x20c64481fb0046 0x68c0438049003e 0x42c0448003000a)))) (q (q (q (w 0x32f406a883f10a6 0x37a00cc00f0032 0x1f4050401f8332 0x2d407880eb01de) (w 0x8e00780190166 0x18cc06f4025810e 0x11c03580cc804f 0x6401280e10046)) (q (w 0x261a007c00d001e 0x215a00cc5c90442 0x13c30140239a42 0x11ac014809c804b) (w 0x6c4684029812a 0x1cac34788bb0756 0x214c36187091d66 0x22ec0b38833102e))) (q (q (w 0x3e007805f0d1e 0x20fa00dc0a71021 0x3aa007c00d001e 0x205a018c0b301e2) (w 0x1c5442488330ada 0x1ea201dc6c30073 0x2504007404380ea 0x3ac202807e8093)) (q (w 0x19605d804700bf 0x13b4375806f0cd9 0x10403380da80d7 0x11436187090d5a) (w 0x1ac0068853102e 0x100438a8c7b08be 0x3ac03f86c307ce 0x12403288270176))))) (q (q (q (w 0x32aa020c047001e 0x3b0a032c4ed0a76 0x194769804505b6 0x10400280470132) (w 0x10600780bb0092 0x243c181831900b9 0x13a41bd8d7880bb 0x6f4312809a80cf)) (q (w 0x3b2033c00f00ce 0x272c029406b8082 0x8141a640759956 0x24b468f891880ef) (w 0x1440c7803f102e 0x2cc03f83e70142 0x19c413806b0006 0x199201fc041197a))) (q (q (w 0x1b3c13f87e107ba 0x246422080810e2e 0xbcc40b892d0fb6 0xfc0f980a10466) (w 0xf9c0338827001e 0x32f4035800300fe 0x282001c0470082 0x2cc075800d004a)) (w 0x3401e80a0804b 0x960598025000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8781663602814647148686),(1,1117019166123409562),(3,119305132638264),(5,826991099662770250787360202780),(6,241),(7,1884384),(9,12282126450),(10,846825948758500339643409162319),(11,846820508149536190439751344152),(12,76171477306276164930994344),(13,8486484171882509320279),(14,132506251952273),(15,16711606441),(16,19193782279),(17,138555109056627),(18,9335169494071656005747),(19,76171514195260712051695731),(20,981898530032533639),(22,139103321907373),(23,15975393826022439043078),(24,136901479981202),(26,62871559003791606865297543),(28,15828342363018220912755),(29,1035947775425626227),(33,1396199451731091506),(34,76171477301772565236596851),(35,1392794),(36,1884367),(37,69521278372141444151459974),(38,6937198172229635205747204971978839),(39,12148170899),(40,12148170866),(41,123709823844560),(42,238),(43,123708950945945),(44,231),(45,76171477306276167078764686),(46,71939388256780539340636295),(47,66196621651688184240750726),(48,123709823844512),(49,19194314831),(50,9335065931623540547738),(51,9150621008885185724530),(52,1753102),(54,981902930294153331),(55,130307229155533),(56,1013428677374443677),(57,8486470663288824971398),(58,68010194907122402755559562),(59,1441288233086795953),(63,986403780940742794),(69,74962293182698311858643142),(71,123708548259985),(72,118210990121095),(76,66196584758190690435940467),(79,11946770586),(80,1458330),(81,136352328237233),(82,569518312498392242719450267763),(84,120410348904595),(85,8043753311868605218931),(86,136904298438801),(87,8486475169637500330190),(88,981898531509198990),(89,1417387),(90,1400971),(91,12013690994),(92,76171514199764314497966287),(93,1261707),(94,1417370),(95,100617327837352),(96,14429905043),(97,12282028146),(99,12282183814),(100,11275550834),(101,100616723710066),(102,12282151050),(105,8486430120988654624832),(108,136352328237104),(113,12147966066),(115,1017933376915955826),(116,2072769),(117,11476811910),(118,10335862898),(119,100617327558790),(124,117659959230615),(156,995415378846400626),(181,2342926),(243,113259563843727),(290,118209782390931),(300,819754100241612915),(308,75264118786712700137881800),(380,16174817440),(433,12953485484),(477,71939572782774669333356749),(480,1013428127551463581),(487,123709286916241),(489,134704335839346),(490,136905641074802),(494,123709756219537),(515,97315168198685),(526,103372308143979643743690822),(577,1013430876934668495),(587,105562780868657),(632,139104932815061),(684,827016490278177945588622549056),(708,68723839205405),(749,3758546994),(766,927841588460568591),(772,1117005966950203407),(788,124258908258418),(792,8338910223695174844530),(839,432),(854,3514655),(865,428),(871,3547447),(887,3547457),(894,63779392602162),(900,3514703),(906,3514711),(923,623996742093050392255105958088),(953,157236270391325),(999,1116998272919207993),(1136,1581225),(1149,14),(1184,1843407),(1191,15101075609),(1192,155),(1197,1540357522237046863),(1200,9187559527530716823696),(1217,9298244511517264707756),(1219,623996742093050392252958212264),(1222,1958115),(1250,123709890977992),(1258,136904298930380),(1272,19193847834),(1279,188030850367570),(1286,12953297049),(1302,100616656593031),(1306,19193782289),(1309,136905574064343),(1310,1121520017039089872),(1335,1441187618577842201),(1354,26),(1414,8781636581217151434894),(1427,143),(1460,222657211752454),(1479,98416425255046),(1507,1049465171377447046),(1534,118209782366343),(1546,1135039612819210412),(1585,1071984816231358606),(1586,130857521455246),(1591,111611974221965),(1619,134702188298408),(1622,7674777876552794341512),(1645,12618117945200271351833),(1649,16711819465),(1660,15973703895),(1671,1121520016703529171),(1706,8892402629996791070865),(1715,170435509936178),(1763,136903694819497),(1768,19194306647),(1792,1080983767806246939),(1795,9150512907648506642489),(1881,413),(1888,1278043),(1889,15973753047),(1890,1786012),(1897,16175079639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442714 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x12a01ec3c11d81 0x1b0c35688271ba2 0x20cc01e8044807f 0x9405a803f001e) (w 0x1074413403d8006 0xfc4a78044807f 0x25405883050642 0xc3618715007a)) (q (w 0x2f1a01ec025001e 0x2540f88c151da6 0xf41e3805b0116 0x94059800f0006) (w 0x3445c78072807b 0x3ac01e80b50142 0x5466d8016807f 0x27c409287c3141a))) (q (q (w 0x1c54356803f104e 0x20cc01e88170d86 0x5601280450006 0x5fc4c1809718c9) (w 0x172417c82210032 0x260c6318986802f 0x1c03740198b92 0x740bd87370f9e)) (q (w 0x215c0f383d91aaa 0x261c00c857f0b3e 0x1dc00785c91306 0x2cc0758015002e) (w 0x3acc3728025016a 0x18a003c00f007a 0x1b0c35682f3043e 0x6200ac045102e)))) (q (q (q (w 0x28200bc221164e 0x8144c3818b04b2 0x542e4801701b2 0x9401e8007000a) (w 0xd8a003c0470166 0x56059800701c6 0x9fc703829b0ab1 0x1c2403485fd0c12)) (q (w 0x209c34786cf0d86 0x6600380ec802f 0x2d400c80a30051 0x381a00cc003002a) (w 0x1b3c140802f0042 0xdc2d181c6803b 0x1f3c2ed40218122 0x8cc3ed819b0042))) (q (q (w 0x5407680c90142 0x23c2d14021800e 0x63c01987cf038e 0x8cc028801704fe) (w 0x2cc00e81910c62 0x1b3c36186ad0abe 0x1f6c41380050d1e 0x1c00780ed0042)) (q (w 0x1dc0018019002a 0x3400a8eb30dca 0x169a001c951008e 0x24329805d05fe) (w 0x2840c78ca7009e 0x275447d807b11c2 0x3b0c07483bb0172 0x1e059800f0b9e))))) (q (q (q (q (w 0x205c17a817f00c5 0x3c00386c30d5a 0x1e02380bb0006 0x3c17a81771d89) (w 0x359c0fd4007800e 0x1b3c47d807b0bfa 0x254400340098d1e 0x13c42768482800f)) (q (w 0x216424b8588802b 0x5440288530f86 0x173c67c83bb13aa 0x1c00783dd00ae) (w 0x101c42c40178006 0x271419f8cad0f86 0x2b4000805318de 0xeec4ea80150792))) (q (q (w 0x2f4586800f19f2 0x29bc3d440018b9e 0x20140008853092e 0x1c0b5807b0fb6) (w 0x1a3c37786c30d5a 0x27fa000c003002e 0xd200ac45f090e 0x5e67c805f03e6)) (q (w 0xf3c00b895b104d 0x5ac51a807b0f1a 0x205c27489c50d5a 0x11c05984ef00f2) (w 0xf9c00a807509d6 0x2ec361871500fe 0x3400780030002 0x294057400192a2)))) (q (q (q (w 0x121c0578d0f00da 0x194419e80aa802f 0x121c00b826905fe 0x3c00180490076) (w 0xf4c05040178002 0x4e451e80af1476 0xf3c1ea864c8033 0x380400587b8803b)) (q (w 0x2401580ea8017 0x5c419381c301f2 0x2c67185a7038a 0x2da432886bd032e) (w 0x9fc0c881b10022 0x28411980b70506 0x1ec0308053003a 0x1dcc34786cf0e12))) (q (q (w 0x1f6c36186ad0036 0x644138069152a 0x5c00689410002 0x2582004c00f0006) (w 0x322005c01d06ee 0x2c3e180711b8e 0x1ab400d87730012 0x3400c88270d86)) (q (w 0xc00b80011282 0x8cc0214001801e 0x541f386290fb6 0x1a3c06987150d9e) (w 0x121c24d88270d86 0x2544000400988be 0x1544a0898d0012 0x3c0018007002e)))))) (q (q (q (w 0xe05f809e8003 0xf9c11980230df9 0x17c032807f17fa 0x4033800f016a) (w 0x31c0004007808e 0x1404c80c28013 0x1c00080b50012 0x332002c0470092)) (q (w 0x3aa003c00101e6 0x405a80070182 0x39c0268826800f 0x436187150abe) (w 0x28405f80ef145a 0x12405980b5000e 0x1602380050002 0xa2c36180a90071))) (q (q (w 0x63c05f8013048a 0x400f80b30062 0xe0168002800f 0x32c0018027013d) (w 0x3c002801f000e 0x254400680490002 0xb2 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h16 h31 h53 h55 h59 h61 h64 h79 h87 h92 h94 h95 h117 h123 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2442714 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R u87 Z1180 87) u95 95),Z2097,Z2947⟩,⟨(R u15 Z309 15),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2252,Z3323⟩,⟨(R (R Z587 u11 11) u16 16),(R u98 Z1739 98),Z2370,Z3661⟩,⟨(R Z826 u79 79),(R u98 Z1950 98),Z2652,Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1217 87),(R u34 Z2137 34),Z2994⟩,⟨Z392,Z1406,Z2271,Z3445⟩,⟨(R u15 Z620 15),Z1790,(R u63 (R u15 Z2398 15) 63),Z3739⟩,⟨Z952,Z2010,Z2693,Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4137,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1260 u17 17),(R (R Z2196 u11 11) u59 59),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u65 Z437 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2323 u125 125),Z3546⟩,⟨Z664,(R u98 Z1836 98),(R (R Z2460 u16 16) u64 64),Z3813⟩,⟨(R u82 Z1008 82),Z2042,(R (R Z2802 u114 114) u117 117),Z3955⟩⟩,⟨⟨⟨Z244,Z4165,Z244,Z244⟩,(R u18 Z1293 18),Z2224,(R (R Z3200 u61 61) u64 64)⟩,⟨Z498,Z1519,Z2344,Z3602⟩,⟨(R Z721 u94 94),(R (R Z1903 u97 97) u117 117),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3866⟩,⟨(R u82 Z1103 82),Z2061,Z2889,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4076,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1197,Z2109,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u87 Z329 87),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2256,Z3328⟩,⟨Z595,Z1752,Z2376,Z3686⟩,⟨(R u82 Z906 82),Z1965,Z2665,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1225,(R u98 Z2152 98),Z3003⟩,⟨Z400,Z1413,Z2281,Z3463⟩,⟨(R u15 Z630 15),(R Z1794 u97 97),(R u127 Z2411 127),Z3756⟩,⟨Z963,Z2016,(R Z2697 u114 114),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4153 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1267,Z2203,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1502,(R Z2328 u125 125),Z3572⟩,⟨(R Z668 u79 79),(R u98 Z1840 98),Z2466,Z3827⟩,⟨Z1023,Z2046,(R u127 (R u87 Z2841 87) 127),Z3959⟩⟩,⟨⟨Z277,(R u18 Z1305 18),Z2229,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z542,Z1617,Z2356,Z3616⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u34 Z1916 34),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u82 Z1115 82),Z2065,Z2904,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1205 u23 23),(R Z2115 u97 97),Z2966⟩,⟨(R u87 Z336 87),Z1395,Z2261,Z3339⟩,⟨(R Z612 u92 92),(R Z1768 u33 33),Z2380,Z3716⟩,⟨Z917,(R Z1983 u55 55),Z2679,Z3915⟩⟩,⟨⟨⟨Z172,Z4127,Z172,Z172⟩,Z1234,(R u98 Z2160 98),(R Z3015 u114 114)⟩,⟨Z404,(R (R Z1469 u31 31) u61 61),(R Z2299 u61 61),Z3488⟩,⟨(R u15 Z634 15),(R u34 Z1800 34),(R u127 Z2422 127),Z3762⟩,⟨(R u18 Z972 18),Z2025,Z2768,Z3939⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4157,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1274,Z2211,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z452 65),Z1508,Z2332,Z3581⟩,⟨(R Z694 u16 16),Z1854,Z2483,Z3835⟩,⟨Z1057,Z2053,Z2859,Z4038⟩⟩,⟨⟨Z288,(R u82 Z1323 82),Z2233,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z554,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2361,Z3620⟩,⟨Z816,(R u98 Z1936 98),Z2630,Z3883⟩,⟨(R u87 Z1158 87),Z2077,(R Z2909 u128 128),(R (R Z4060 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4110,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u87 Z1213 87),(R u34 Z2122 34),Z2978⟩,⟨(R Z378 u16 16),Z1400,Z2267,Z3395⟩,⟨(R Z616 u92 92),Z1779,(R u63 Z2390 63),Z3725⟩,⟨(R u87 Z948 87),Z2006,Z2683,Z3923⟩⟩,⟨⟨⟨Z176,Z4131,Z176,Z176⟩,Z1242,Z2170,Z3085⟩,⟨(R u1 Z423 1),Z1490,Z2307,Z3495⟩,⟨Z652,(R u98 Z1826 98),Z2446,Z3774⟩,⟨(R u18 Z985 18),Z2034,Z2794,Z3949⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4161 u53 53) u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1285 u81 81),(R Z2220 u123 123),Z3195⟩,⟨Z486,Z1513,Z2339,Z3589⟩,⟨Z715,Z1882,(R Z2487 u128 128),Z3854⟩,⟨(R u18 Z1077 18),Z2057,(R (R Z2880 u55 55) u64 64),Z4044⟩⟩,⟨⟨(R Z298 u66 66),Z1343,Z2241,Z3318⟩,⟨(R Z561 u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2365,Z3639⟩,⟨Z820,(R u98 Z1943 98),Z2643,Z3895⟩,⟨(R u87 Z1168 87),(R Z2089 u33 33),(R (R Z2933 u59 59) u61 61),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u87 Z1181 87) u95 95),Z2102,Z2948⟩,⟨(R u15 Z315 15),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2253,Z3324⟩,⟨(R (R Z588 u11 11) u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2371,Z3670⟩,⟨(R Z827 u79 79),Z1955,Z2655,Z3906⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z1218 87),(R u98 Z2145 98),Z2995⟩,⟨Z396,Z1407,Z2273,Z3452⟩,⟨(R u15 Z621 15),Z1791,(R u63 Z2399 63),Z3741⟩,⟨(R u87 Z960 87),Z2011,(R Z2694 u114 114),Z3930⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4138,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1262,Z2197,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u65 Z440 65),(R (R Z1498 u94 94) u125 125),(R Z2325 u125 125),Z3553⟩,⟨(R Z665 u79 79),(R u98 Z1837 98),Z2462,Z3816⟩,⟨(R u82 Z1009 82),Z2043,(R (R Z2804 u114 114) u117 117),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,(R u18 Z1299 18),Z2226,(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z509 u66 66),Z1520,Z2345,Z3613⟩,⟨(R Z722 u94 94),(R (R Z1904 u97 97) u117 117),Z2594,Z3868⟩,⟨(R u82 Z1108 82),Z2062,Z2892,Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4077,Z88,Z88⟩,Z1199,(R Z2111 u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨Z330,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2257,Z3333⟩,⟨Z598,Z1756,Z2377,Z3690⟩,⟨(R u82 Z907 82),Z1971,(R Z2670 u50 50),Z3912⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,Z1226,(R u98 Z2154 98),Z3004⟩,⟨Z401,Z1420,Z2283,Z3464⟩,⟨(R u15 Z631 15),(R Z1795 u97 97),(R u127 Z2414 127),Z3758⟩,⟨(R Z967 u81 81),Z2019,(R Z2699 u114 114),Z3936⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1268,Z2205,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1503,Z2329,Z3575⟩,⟨(R Z670 u79 79),(R u98 Z1841 98),Z2468,Z3829⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z2047,(R u127 Z2849 127),Z3960⟩⟩,⟨⟨Z281,(R u18 Z1306 18),Z2230,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z546,(R (R Z1628 u31 31) u64 64),Z2357,Z3617⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31),(R u34 Z1917 34),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u82 Z1121 82),Z2067,(R Z2906 u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4105,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1210 87),(R Z2116 u97 97),Z2968⟩,⟨(R u87 Z342 87),Z1397,Z2262,Z3341⟩,⟨Z613,(R Z1769 u33 33),Z2381,Z3719⟩,⟨Z926,Z1985,Z2680,Z3916⟩⟩,⟨⟨⟨Z173,(R (R Z4128 u53 53) u117 117),Z173,Z173⟩,Z1235,(R u98 Z2161 98),(R Z3016 u114 114)⟩,⟨Z405,(R (R Z1470 u31 31) u61 61),(R Z2300 u61 61),Z3489⟩,⟨Z643,(R u34 Z1801 34),(R u127 Z2425 127),Z3763⟩,⟨(R u18 Z981 18),Z2026,(R (R Z2776 u50 50) u53 53),Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4158 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1277,Z2214,(R (R Z3123 u92 92) u128 128)⟩,⟨Z459,Z1509,Z2333,Z3582⟩,⟨Z698,Z1867,(R Z2484 u128 128),Z3837⟩,⟨(R u87 Z1063 87),Z2054,Z2872,Z4039⟩⟩,⟨⟨Z289,(R u82 Z1334 82),Z2235,(R u127 Z3260 127)⟩,⟨Z558,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2362,Z3632⟩,⟨Z817,(R u98 Z1937 98),Z2636,Z3884⟩,⟨(R u87 Z1159 87),Z2080,(R Z2910 u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1214 87),(R u34 Z2128 34),(R Z2989 u50 50)⟩,⟨Z384,Z1401,Z2268,Z3417⟩,⟨(R Z617 u92 92),Z1780,(R u63 (R u15 Z2392 15) 63),Z3726⟩,⟨(R u87 Z949 87),Z2007,Z2690,Z3924⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,Z1247,(R Z2191 u59 59),Z3087⟩,⟨(R u1 Z424 1),(R (R Z1494 u94 94) u95 95),Z2309,Z3496⟩,⟨Z653,(R u98 Z1827 98),(R Z2456 u64 64),Z3787⟩,⟨(R u82 Z997 82),Z2039,Z2795,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4162,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1286 u81 81),(R Z2221 u123 123),Z3196⟩,⟨Z488,Z1514,Z2341,Z3591⟩,⟨(R Z718 u94 94),Z1887,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3858⟩,⟨(R u18 Z1087 18),Z2058,(R (R Z2881 u55 55) u64 64),(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨Z300,(R (R Z1362 u11 11) u31 31),Z2242,Z3319⟩,⟨(R Z563 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2367,Z3641⟩,⟨Z821,(R u98 Z1944 98),(R Z2645 u123 123),Z3896⟩,⟨(R (R u87 Z1176 87) u95 95),Z2091,(R (R Z2934 u59 59) u61 61),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4074 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2103,Z2958⟩,⟨(R u15 Z318 15),Z1381,Z2254,Z3325⟩,⟨(R (R Z590 u11 11) u16 16),Z1746,Z2374,Z3680⟩,⟨(R Z828 u79 79),Z1958,Z2656,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1223,(R u98 Z2148 98),Z2997⟩,⟨Z398,Z1411,Z2275,Z3460⟩,⟨(R u15 Z622 15),Z1792,(R u63 (R u15 Z2401 15) 63),Z3745⟩,⟨(R u87 Z961 87),Z2013,(R Z2695 u114 114),Z3931⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1264,Z2200,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R Z2326 u125 125),Z3559⟩,⟨(R Z666 u79 79),(R u98 Z1838 98),Z2463,Z3823⟩,⟨(R u82 Z1012 82),Z2044,(R u127 Z2837 127),Z3957⟩⟩,⟨⟨Z275,(R u18 Z1302 18),Z2227,Z3220⟩,⟨(R Z510 u66 66),Z1525,Z2351,Z3614⟩,⟨(R Z723 u94 94),Z1905,Z2598,Z3873⟩,⟨(R u82 Z1109 82),Z2063,Z2898,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4078,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1200,(R Z2112 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u87 Z332 87),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2258,Z3335⟩,⟨Z604,Z1763,Z2378,Z3704⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R Z2671 u50 50),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z1227,(R u98 Z2157 98),Z3007⟩,⟨Z402,Z1447,Z2285,Z3465⟩,⟨(R u15 Z632 15),(R Z1796 u97 97),(R u127 Z2416 127),Z3759⟩,⟨Z970,Z2020,Z2753,Z3937⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4155,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1271,Z2207,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1504,Z2330,Z3578⟩,⟨Z671,Z1850,Z2470,Z3830⟩,⟨(R u87 Z1051 87),Z2051,(R u127 (R u87 Z2850 87) 127),Z4034⟩⟩,⟨⟨Z283,(R u18 Z1308 18),Z2231,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z547,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2358,Z3618⟩,⟨Z814,(R u34 Z1922 34),Z2623,Z3881⟩,⟨(R Z1126 u94 94),Z2070,(R Z2907 u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1211 87),Z2117,Z2969⟩,⟨(R u87 Z345 87),Z1398,Z2265,Z3352⟩,⟨(R Z614 u92 92),Z1777,(R u63 Z2385 63),Z3722⟩,⟨Z937,Z2002,Z2681,Z3917⟩⟩,⟨⟨⟨Z174,Z4129,Z174,Z174⟩,Z1236,(R u98 Z2163 98),(R Z3017 u114 114)⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),(R Z2302 u61 61),Z3491⟩,⟨Z650,(R u34 Z1802 34),(R Z2430 u79 79),Z3764⟩,⟨(R u18 Z982 18),Z2028,(R (R Z2778 u50 50) u53 53),Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4159 u53 53) u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,(R Z2217 u123 123),Z3177⟩,⟨(R Z483 u2 2),Z1510,Z2335,Z3586⟩,⟨Z701,(R (R Z1877 u33 33) u53 53),(R Z2485 u128 128),Z3848⟩,⟨(R (R Z1074 u81 81) u117 117),Z2055,Z2875,Z4040⟩⟩,⟨⟨Z293,(R (R Z1337 u92 92) u94 94),Z2236,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z559 u79 79),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2363,Z3633⟩,⟨Z818,(R u98 Z1938 98),(R Z2641 u123 123),Z3885⟩,⟨(R u87 Z1161 87),Z2083,Z2912,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u87 Z1215 87),(R u34 Z2131 34),(R Z2990 u50 50)⟩,⟨Z386,Z1403,Z2269,Z3420⟩,⟨Z618,Z1781,(R u63 Z2394 63),Z3733⟩,⟨(R u87 Z950 87),Z2008,Z2691,Z3925⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,Z1248,(R (R Z2193 u11 11) u59 59),Z3091⟩,⟨(R u1 Z426 1),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2313,Z3505⟩,⟨Z654,(R u98 Z1828 98),(R (R Z2458 u16 16) u64 64),Z3794⟩,⟨(R u82 Z999 82),Z2040,Z2799,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4163,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,(R Z2222 u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨Z491,Z1515,Z2342,Z3595⟩,⟨Z719,Z1893,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3860⟩,⟨(R u18 Z1089 18),Z2059,(R (R Z2883 u55 55) u64 64),Z4046⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1363 u31 31) u59 59),Z2247,Z3320⟩,⟨(R Z564 u79 79),(R u98 Z1735 98),Z2368,Z3644⟩,⟨Z822,(R u98 Z1948 98),(R Z2646 u123 123),Z3901⟩,⟨(R (R u87 Z1177 87) u95 95),Z2093,(R (R Z2935 u59 59) u61 61),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4075,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1196,Z2106,(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z323 u23 23),(R (R Z1388 u92 92) u95 95),Z2255,Z3327⟩,⟨Z593,Z1751,Z2375,Z3684⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1962,Z2664,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4119 u53 53) u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,(R u98 Z2151 98),Z2998⟩,⟨Z399,Z1412,Z2276,Z3462⟩,⟨Z628,(R Z1793 u97 97),(R u63 (R u15 Z2402 15) 63),Z3749⟩,⟨(R u87 Z962 87),Z2014,(R Z2696 u114 114),Z3934⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4140,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1265,Z2201,Z3111⟩,⟨(R u65 Z443 65),Z1501,(R Z2327 u125 125),Z3560⟩,⟨(R Z667 u79 79),(R u98 Z1839 98),Z2465,Z3826⟩,⟨(R Z1021 u92 92),Z2045,(R u127 Z2840 127),Z3958⟩⟩,⟨⟨Z276,(R u18 Z1303 18),Z2228,(R (R Z3224 u125 125) u128 128)⟩,⟨Z541,Z1606,Z2354,Z3615⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31),(R u34 Z1910 34),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u82 Z1114 82),Z2064,Z2901,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,(R Z2114 u97 97),Z2965⟩,⟨Z333,(R (R Z1393 u95 95) u123 123),Z2259,Z3337⟩,⟨Z606,Z1764,Z2379,Z3706⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1982 u55 55),Z2678,Z3914⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4124,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1228,(R u98 Z2158 98),Z3010⟩,⟨Z403,Z1453,(R Z2297 u61 61),Z3467⟩,⟨(R u15 Z633 15),Z1799,(R u127 Z2420 127),Z3760⟩,⟨(R u18 Z971 18),Z2021,Z2767,Z3938⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1273,Z2209,(R (R Z3121 u92 92) u123 123)⟩,⟨(R u65 Z450 65),Z1506,Z2331,Z3579⟩,⟨(R Z693 u16 16),Z1852,(R Z2482 u128 128),Z3831⟩,⟨(R u87 Z1052 87),Z2052,(R u127 (R u87 Z2852 87) 127),Z4035⟩⟩,⟨⟨Z287,(R u82 Z1322 82),Z2232,(R (R Z3229 u94 94) u128 128)⟩,⟨Z548,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2359,Z3619⟩,⟨Z815,(R u98 Z1932 98),Z2624,Z3882⟩,⟨(R u87 Z1156 87),Z2076,Z2908,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4109 u53 53) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1212 87),(R u34 Z2119 34),Z2977⟩,⟨(R Z348 u79 79),Z1399,Z2266,Z3385⟩,⟨(R Z615 u92 92),Z1778,(R u63 Z2388 63),Z3724⟩,⟨(R (R Z940 u17 17) u23 23),Z2005,Z2682,Z3918⟩⟩,⟨⟨⟨Z175,Z4130,Z175,Z175⟩,Z1239,Z2166,Z3071⟩,⟨(R u1 Z411 1),(R (R Z1473 u31 31) u61 61),Z2303,Z3493⟩,⟨Z651,(R u34 Z1810 34),Z2435,Z3765⟩,⟨(R u18 Z983 18),Z2031,Z2793,Z3946⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4160 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1282 u81 81),(R Z2219 u123 123),Z3194⟩,⟨(R Z484 u2 2),Z1512,Z2337,Z3587⟩,⟨Z704,Z1880,(R Z2486 u128 128),Z3849⟩,⟨Z1076,Z2056,Z2878,Z4041⟩⟩,⟨⟨(R Z296 u66 66),Z1341,Z2240,Z3317⟩,⟨(R Z560 u79 79),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2364,Z3635⟩,⟨Z819,(R u98 Z1942 98),(R Z2642 u123 123),Z3886⟩,⟨(R u87 Z1162 87),(R Z2086 u33 33),Z2922,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1216 87),(R u34 Z2134 34),Z2992⟩,⟨Z388,Z1404,Z2270,Z3437⟩,⟨(R u15 Z619 15),Z1789,(R u63 Z2396 63),Z3735⟩,⟨Z951,Z2009,Z2692,Z3928⟩⟩,⟨⟨⟨Z187,(R (R Z4136 u53 53) u117 117),Z187,Z187⟩,Z1251,(R (R Z2195 u11 11) u59 59),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z434 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2315,Z3517⟩,⟨Z663,(R u98 Z1829 98),(R (R Z2459 u16 16) u64 64),Z3800⟩,⟨(R u82 Z1000 82),Z2041,(R (R Z2801 u114 114) u117 117),Z3952⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),Z2223,(R (R Z3199 u61 61) u64 64)⟩,⟨Z497,Z1516,Z2343,Z3596⟩,⟨(R Z720 u94 94),(R (R Z1901 u97 97) u117 117),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3861⟩,⟨(R u18 Z1094 18),Z2060,(R (R Z2884 u55 55) u64 64),Z4047⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2250,Z3321⟩,⟨Z565,(R u98 Z1736 98),Z2369,Z3651⟩,⟨Z823,(R u98 Z1949 98),Z2647,Z3902⟩,⟨(R (R u87 Z1179 87) u95 95),Z2096,Z2946,Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
