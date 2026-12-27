import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2082322 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416622771) (lf 110016824881924623227781164) (lf 9518817198302440800262)) (node (lf 12013756563) (lf 103916399599773) (lf 136905641238713) (lf 12013756563)) (node (lf 811043) (lf 1712209) (lf 3391803) (lf 811043)) (node (lf 8633859947400709554314) (lf 6510288977) (lf 3441023) (lf 8633859947400709554314))) (node (node (lf 13356032135) (lf 101717107957927) (lf 13577380161132188991536) (lf 13356032135)) (node (lf 101715094462613) (lf 1679561) (lf 139104060407996) (lf 101715094462613)) (node (lf 30239724199943) (lf 16309182611) (lf 3342675) (lf 30239724199943)) (node (lf 26941189349415) (lf 57731273482311) (lf 786467) (lf 26941189349415))) (node (node (lf 13624500363) (lf 101717107974297) (lf 134706483716275) (lf 13624500363)) (node (lf 12550627475) (lf 15638012103) (lf 3293443) (lf 12550627475)) (node (lf 8486285992611741450374) (lf 1540279456911376406) (lf 3309929) (lf 8486285992611741450374)) (node (lf 62126769446957) (lf 108807751488355205353373736) (lf 15435874368) (lf 62126769446957))) (node (node (lf 79174434898054) (lf 1414163272302936090) (lf 139104664576213) (lf 79174434898054)) (node (lf 532509) (lf 6241787981) (lf 3211559) (lf 532509)) (node (lf 32438747504683) (lf 1728667) (lf 3539315) (lf 32438747504683)) (node (lf 63225610002451) (lf 1630362445917470762) (lf 136355548954736) (lf 63225610002451)))) (node (node (node (lf 1204363) (lf 12685090997) (lf 139104127639757) (lf 1204363)) (node (lf 86321931657363) (lf 139100905906333) (lf 136905573990584) (lf 86321931657363)) (node (lf 1859747) (lf 6510223377) (lf 3522881) (lf 1859747)) (node (lf 7315365933) (lf 1859683) (lf 83572547584016) (lf 7315365933))) (node (node (lf 110511187435657) (lf 101167352135830) (lf 132506990739664) (lf 110511187435657)) (node (lf 972878684850667656) (lf 5839069255) (lf 8658067553) (lf 972878684850667656)) (node (lf 88859811084653856798556166) (lf 7852433491) (lf 3490135) (lf 88859811084653856798556166)) (node (lf 1360113478899384334) (lf 1612345298024710182) (lf 11677466670) (lf 1360113478899384334))) (node (node (lf 95118293082253) (lf 136901614297241) (lf 134156727894194) (lf 95118293082253)) (node (lf 990878240020267148) (lf 15638143177) (lf 3482023) (lf 990878240020267148)) (node (lf 3825541159) (lf 66526426882133) (lf 3441003) (lf 3825541159)) (node (lf 97318524526737) (lf 136904835915977) (lf 16643981376) (lf 97318524526737))) (node (node (lf 792713258540826760) (lf 103366643826858) (lf 139104933028021) (lf 792713258540826760)) (node (lf 794649) (lf 14832738507) (lf 3506479) (lf 794649)) (node (lf 58827831894059) (lf 68725987057749) (lf 3375481) (lf 58827831894059)) (node (lf 102816485367955) (lf 129207851638955) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 1105927) (lf 9002857885867424759956) (lf 139104396091565) (lf 1105927)) (node (lf 1237015) (lf 4362575929) (lf 14020102025498824900700) (lf 1237015)) (node (lf 1482915) (lf 132505178546321) (lf 3260741) (lf 1482915)) (node (lf 15906218155) (lf 128658297348258) (lf 85772107743256) (lf 15906218155))) (node (node (lf 9597722763) (lf 35737953558581) (lf 1085497268139327664) (lf 9597722763)) (node (lf 3959644179) (lf 13423403142) (lf 8658034753) (lf 3959644179)) (node (lf 100616656707719) (lf 16443416787) (lf 3375457) (lf 100616656707719)) (node (lf 96768768688270) (lf 127558852591782) (lf 12482773050) (lf 96768768688270))) (node (node (lf 139279) (lf 1116994424628740264) (lf 68727597867123) (lf 139279)) (node (lf 990895282651824268) (lf 7181262859) (lf 3244315) (lf 990895282651824268)) (node (lf 12416524455) (lf 66526426882073) (lf 3309933) (lf 12416524455)) (node (lf 132503030849681) (lf 136904835670185) (lf 827488) (lf 132503030849681))) (node (node (lf 3422773267) (lf 1548349) (lf 1135041812513849524) (lf 3422773267)) (node (lf 6509797401) (lf 15906611405) (lf 3359031) (lf 6509797401)) (node (lf 129204361732267) (lf 14832803997) (lf 3187075) (lf 129204361732267)) (node (lf 133602945163411) (lf 1062978719843958954) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 11208351879) (lf 1396146674501828646) (lf 1135037413930401964) (lf 11208351879)) (node (lf 100615582834835) (lf 581699) (lf 139104664527037) (lf 100615582834835)) (node (lf 98967590600866) (lf 63227757764691) (lf 3440975) (lf 98967590600866)) (node (lf 15906349229) (lf 860261) (lf 10469769244) (lf 15906349229))) (node (node (lf 11476787339) (lf 31339772715033) (lf 63228563054643) (lf 11476787339)) (node (lf 10537361555) (lf 7047094345) (lf 3162371) (lf 10537361555)) (node (lf 127005875364007) (lf 16443416725) (lf 3342691) (lf 127005875364007)) (node (lf 35737416622125) (lf 62129454243913) (lf 548928) (lf 35737416622125))) (node (node (lf 3154239495) (lf 33539064422427) (lf 112434676557187076642734132) (lf 3154239495)) (node (lf 1812127759) (lf 128656552321162) (lf 3178789) (lf 1812127759)) (node (lf 15637815465) (lf 1810643) (lf 3457393) (lf 15637815465)) (node (lf 1466419) (lf 1925227) (lf 16241279072) (lf 1466419))) (node (node (lf 12013707411) (lf 68723570860061) (lf 13872528070710125199448) (lf 12013707411)) (node (lf 6510092313) (lf 183623811153990) (lf 3506487) (lf 6510092313)) (node (lf 129205167055019) (lf 139103053717661) (lf 3416479) (lf 129205167055019)) (node (lf 8929061900174174208146) (lf 68726792478765) (lf 8929061900174174208146) (lf 8929061900174174208146))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 139104396091627) (lf 1138823)) (node (lf 14161240211) (lf 139100906021037) (lf 136904835801273) (lf 14161240211)) (node (lf 1368227) (lf 6510223437) (lf 3522875) (lf 1368227)) (node (lf 8633913990596238000266) (lf 8657838169) (lf 3473791) (lf 8633913990596238000266))) (node (node (lf 7305658333200028598407) (lf 101717107957911) (lf 13577380161132188794928) (lf 7305658333200028598407)) (node (lf 119307280507029) (lf 1745101) (lf 3129472) (lf 119307280507029)) (node (lf 56628540203047) (lf 133055135768722) (lf 3359063) (lf 56628540203047)) (node (lf 26941189316623) (lf 1612345848116297798) (lf 1335392) (lf 26941189316623))) (node (node (lf 7453250302387237781643) (lf 136901614297269) (lf 134706483585203) (lf 7453250302387237781643)) (node (lf 12550627467) (lf 13490512009) (lf 3326211) (lf 12550627467)) (node (lf 8486322021408760414342) (lf 1540278906820018198) (lf 3342697) (lf 8486322021408760414342)) (node (lf 62126769446953) (lf 136905372803303) (lf 15704342592) (lf 62126769446953))) (node (node (lf 95667176464522) (lf 1414162721943142426) (lf 139104664576181) (lf 95667176464522)) (node (lf 794653) (lf 7315529805) (lf 3260711) (lf 794653)) (node (lf 58827026571307) (lf 1663131) (lf 3309941) (lf 58827026571307)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 138555109113976) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 139104127639725) (lf 1335435)) (node (lf 99516339658901) (lf 1135011022429913260) (lf 136904768684216) (lf 99516339658901)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 3547567) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 63229100089443) (lf 85771570872336) (lf 11879686315))) (node (node (lf 1138699) (lf 101167352037526) (lf 132506990739632) (lf 1138699)) (node (lf 972878684850651272) (lf 6912925767) (lf 8658067521) (lf 972878684850651272)) (node (lf 100617059377319) (lf 6241853525) (lf 3539287) (lf 100617059377319)) (node (lf 1360112928808026126) (lf 128108608643239) (lf 11677728814) (lf 1360112928808026126))) (node (node (lf 112710479126669) (lf 136901614280857) (lf 134156727763122) (lf 112710479126669)) (node (lf 990895282651873428) (lf 15638012041) (lf 3514795) (lf 990895282651873428)) (node (lf 7046766631) (lf 53332287348809) (lf 3457387) (lf 7046766631)) (node (lf 132503030849709) (lf 136904835915945) (lf 16912449600) (lf 132503030849709))) (node (node (lf 936845489248256140) (lf 103366643826842) (lf 136905641074869) (lf 936845489248256140)) (node (lf 532497) (lf 15906480331) (lf 3522863) (lf 532497)) (node (lf 58827026554891) (lf 68725987057741) (lf 3424633) (lf 58827026554891)) (node (lf 133603213615283) (lf 129758144512202) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 11208302727) (lf 1499191) (lf 132507057627309) (lf 11208302727)) (node (lf 5838659603) (lf 4362575921) (lf 14020102025498824900668) (lf 5838659603)) (node (lf 1417385) (lf 131955422757064) (lf 3293509) (lf 1417385)) (node (lf 12685025453) (lf 133056343859362) (lf 10201071640) (lf 12685025453))) (node (node (lf 10403029131) (lf 31339772813337) (lf 1990771) (lf 10403029131)) (node (lf 3959644171) (lf 5436416071) (lf 8657969249) (lf 3959644171)) (node (lf 127005875314855) (lf 14832836821) (lf 3490145) (lf 127005875314855)) (node (lf 96768768655502) (lf 127008761233574) (lf 12482953274) (lf 96768768655502))) (node (node (lf 3154255887) (lf 1116994424494424216) (lf 66528306159669) (lf 3154255887)) (node (lf 221207) (lf 15772262603) (lf 3408159) (lf 221207)) (node (lf 11342766217) (lf 136903762026649) (lf 3342701) (lf 11342766217)) (node (lf 132503030833297) (lf 1080992019110232232) (lf 15435874400) (lf 132503030833297))) (node (node (lf 5570256915) (lf 68723839311931) (lf 1135043461982617780) (lf 5570256915)) (node (lf 4362313745) (lf 14832738445) (lf 3408183) (lf 4362313745)) (node (lf 102815948431499) (lf 16980353229) (lf 3219847) (lf 102815948431499)) (node (lf 133603213598867) (lf 129207784521898) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 13355835527) (lf 1396146674501828630) (lf 1135039063399170220) (lf 13355835527)) (node (lf 100615582834823) (lf 680003) (lf 139104597410012) (lf 100615582834823)) (node (lf 1368103) (lf 63227757748243) (lf 3457359) (lf 1368103)) (node (lf 15906218125) (lf 893029) (lf 131951865233436) (lf 15906218125))) (node (node (lf 13624270987) (lf 66524279136297) (lf 1666395641519816786) (lf 13624270987)) (node (lf 102814874558603) (lf 7047159881) (lf 3187075) (lf 102814874558603)) (node (lf 127005338427527) (lf 48934106488855) (lf 3424615) (lf 127005338427527)) (node (lf 35737416622121) (lf 66528037642313) (lf 704576) (lf 35737416622121))) (node (node (lf 385039) (lf 32439015923739) (lf 139104933028083) (lf 385039)) (node (lf 157231907782670) (lf 1679437) (lf 3195173) (lf 157231907782670)) (node (lf 15637881001) (lf 1810635) (lf 3482023) (lf 15637881001)) (node (lf 32439284441139) (lf 59930564976683) (lf 16643981408) (lf 32439284441139))) (node (node (lf 10403111059) (lf 68723839311917) (lf 13872528070710125199416) (lf 10403111059)) (node (lf 6510092305) (lf 183623811153934) (lf 3522871) (lf 6510092305)) (node (lf 129204361715851) (lf 139103053652125) (lf 3359103) (lf 129204361715851)) (node (lf 1482805) (lf 68727060930605) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1204359) (lf 12148170901) (lf 132507057873101) (lf 1204359)) (node (lf 14161436819) (lf 139100906021021) (lf 136905574121688) (lf 14161436819)) (node (lf 1400995) (lf 6510223433) (lf 3350935) (lf 1400995)) (node (lf 1417261) (lf 8657838161) (lf 3506559) (lf 1417261))) (node (node (lf 84122371432583) (lf 100617327796375) (lf 13577380161131920359472) (lf 84122371432583)) (node (lf 828746454143238280) (lf 14228750536) (lf 8658067577) (lf 828746454143238280)) (node (lf 56628003266567) (lf 1744981) (lf 3424599) (lf 56628003266567)) (node (lf 1360113478899417126) (lf 1612345848116297766) (lf 15435874339) (lf 1360113478899417126))) (node (node (lf 86321394720907) (lf 101717107875993) (lf 133605898215603) (lf 86321394720907)) (node (lf 1286173) (lf 14564335817) (lf 3350935) (lf 1286173)) (node (lf 1384489) (lf 1777753) (lf 3359083) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 132506789404873) (lf 16107044928) (lf 91882494582086001678942224))) (node (node (lf 97316511015053) (lf 103916399648939) (lf 134706483601589) (lf 97316511015053)) (node (lf 204817) (lf 7315628109) (lf 3359023) (lf 204817)) (node (lf 58827831877675) (lf 120960373571738) (lf 3342709) (lf 58827831877675)) (node (lf 100617462112403) (lf 130307900334283) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 130307900154029) (lf 1335443)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 2072701) (lf 117108525703317)) (node (lf 1384611) (lf 101553901350691461164236816) (lf 3178821) (lf 1384611)) (node (lf 12684992683) (lf 106993846205060452603936802) (lf 9664200720) (lf 12684992683))) (node (node (lf 2885902347) (lf 100617260679318) (lf 132506990543024) (lf 2885902347)) (node (lf 1269787) (lf 5839052807) (lf 8658034801) (lf 1269787)) (node (lf 96218610196615) (lf 7852499029) (lf 3244381) (lf 96218610196615)) (node (lf 97318524477583) (lf 127558852821190) (lf 12214337590) (lf 97318524477583))) (node (node (lf 918828891648401546) (lf 136901614182553) (lf 133605831098546) (lf 918828891648401546)) (node (lf 990895282651873420) (lf 1663051) (lf 3547567) (lf 990895282651873420)) (node (lf 7046832169) (lf 66526963769431) (lf 3506539) (lf 7046832169)) (node (lf 97318524493969) (lf 136905372803273) (lf 786499) (lf 97318524493969))) (node (node (lf 936845489248256136) (lf 103366643761306) (lf 1135043461982863572) (lf 936845489248256136)) (node (lf 794641) (lf 14832771277) (lf 3178801) (lf 794641)) (node (lf 102816082665643) (lf 12839366271999003951132) (lf 3449251) (lf 102816082665643)) (node (lf 102816619585683) (lf 129758144512170) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 13355786375) (lf 31339772796967) (lf 139104127393965) (lf 13355786375)) (node (lf 5838659591) (lf 4362543153) (lf 14020102025498824769596) (lf 5838659591)) (node (lf 1482921) (lf 114912656949392) (lf 3342661) (lf 1482921)) (node (lf 15906250925) (lf 133056612294818) (lf 10201333784) (lf 15906250925))) (node (node (lf 11476770955) (lf 35737953558569) (lf 64329148555315) (lf 11476770955)) (node (lf 10404224881745549475850) (lf 7047028807) (lf 8657969217) (lf 10404224881745549475850)) (node (lf 127004935774343) (lf 16443449557) (lf 3514795) (lf 127004935774343)) (node (lf 96218677297294) (lf 1908841) (lf 12483035194) (lf 96218677297294))) (node (node (lf 3154239499) (lf 1531963) (lf 68727597867061) (lf 3154239499)) (node (lf 221199) (lf 13758980235) (lf 3490079) (lf 221199)) (node (lf 15637749927) (lf 136903761928345) (lf 3285391) (lf 15637749927)) (node (lf 132503030800529) (lf 1117020816129196200) (lf 15704342624) (lf 132503030800529))) (node (node (lf 10134659219) (lf 68723570860085) (lf 2039929) (lf 10134659219)) (node (lf 4362280977) (lf 15906480269) (lf 3424567) (lf 4362280977)) (node (lf 129205167038635) (lf 14832738461) (lf 3375485) (lf 129205167038635)) (node (lf 6863008549520194945170) (lf 1941613) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 11208417415) (lf 1396146674501730326) (lf 1974385) (lf 11208417415)) (node (lf 83573018345606) (lf 811075) (lf 139104597409980) (lf 83573018345606)) (node (lf 30239724216359) (lf 12470512450370236071954) (lf 3490127) (lf 30239724216359)) (node (lf 8707709976289488486540) (lf 958565) (lf 524323) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 66524816023605) (lf 1666395641519816754) (lf 11476885643)) (node (lf 10537361547) (lf 14027399367) (lf 3195139) (lf 10537361547)) (node (lf 127005875298439) (lf 1540279456911474758) (lf 3457383) (lf 127005875298439)) (node (lf 62125695688745) (lf 108807456308923179341512744) (lf 786496) (lf 62125695688745))) (node (node (lf 96216999387275) (lf 1414163272303001642) (lf 136905641320661) (lf 96216999387275)) (node (lf 237593) (lf 5436448843) (lf 3309861) (lf 237593)) (node (lf 15637749897) (lf 1810587) (lf 3391859) (lf 15637749897)) (node (lf 32439284424723) (lf 58830516477995) (lf 16912449632) (lf 32439284424723))) (node (node (lf 12013723795) (lf 103916399665309) (lf 13872528070710125068344) (lf 12013723795)) (node (lf 319523) (lf 183623811121166) (lf 3211577) (lf 319523)) (node (lf 129205167022219) (lf 6510321753) (lf 3383707) (lf 129205167022219)) (node (lf 4094107701) (lf 68726792233005) (lf 4094107701) (lf 4094107701))))) (node (node (node (node (lf 1335431) (lf 16443154611) (lf 132507057873069) (lf 1335431)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 136905574121656) (lf 7748434236364146507923)) (node (lf 1466531) (lf 7584096337) (lf 3375425) (lf 1466531)) (node (lf 4094042157) (lf 12987084341976316444752) (lf 3539327) (lf 4094042157))) (node (node (lf 92919001391241) (lf 101167352135846) (lf 132507057856721) (lf 92919001391241)) (node (lf 972878684850667668) (lf 1630279) (lf 8658067569) (lf 972878684850667668)) (node (lf 56628540137479) (lf 5973385299) (lf 3473751) (lf 56628540137479)) (node (lf 1360113478899417102) (lf 1612345848116068390) (lf 15436374118) (lf 1360113478899417102))) (node (node (lf 112710479093899) (lf 136901614297257) (lf 134156727894226) (lf 112710479093899)) (node (lf 846763051944411276) (lf 15638077641) (lf 3449251) (lf 846763051944411276)) (node (lf 3288670247) (lf 53332287348821) (lf 3391851) (lf 3288670247)) (node (lf 91882494649641645356941328) (lf 132506789404841) (lf 16241279040) (lf 91882494649641645356941328))) (node (node (lf 97316511015049) (lf 102816351084699) (lf 139104933028053) (lf 97316511015049)) (node (lf 532505) (lf 14027432139) (lf 3457327) (lf 532505)) (node (lf 32438747488267) (lf 1810525) (lf 3252619) (lf 32438747488267)) (node (lf 133602945179827) (lf 130307900137643) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 89070240874630) (lf 16443154581) (lf 139104396091597) (lf 89070240874630)) (node (lf 954862087519248530) (lf 35738222010417) (lf 68726792364093) (lf 954862087519248530)) (node (lf 1417379) (lf 132505178579089) (lf 3227973) (lf 1417379)) (node (lf 11611234445) (lf 133606435250403) (lf 9664462864) (lf 11611234445))) (node (node (lf 5033385995) (lf 1515577) (lf 132506722107568) (lf 5033385995)) (node (lf 3959660571) (lf 15436677319) (lf 8658034785) (lf 3959660571)) (node (lf 127005338443943) (lf 14564368595) (lf 3318163) (lf 127005338443943)) (node (lf 96768768688294) (lf 127558852821158) (lf 12214599734) (lf 96768768688294))) (node (node (lf 1171471) (lf 833265998702641304) (lf 2007157) (lf 1171471)) (node (lf 8117414155484147122316) (lf 7181279307) (lf 3383707) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 66526426882121) (lf 3539307) (lf 11879653543)) (node (lf 132503030849705) (lf 136905372803241) (lf 786518) (lf 132503030849705))) (node (node (lf 936845489248239752) (lf 102816283967642) (lf 1117027414004367540) (lf 936845489248239752)) (node (lf 794689) (lf 15906513101) (lf 3211569) (lf 794689)) (node (lf 96218878664843) (lf 16980353237) (lf 3539321) (lf 96218878664843)) (node (lf 133603213631667) (lf 129758144315562) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 30239992635415) (lf 1080994218401956012) (lf 10134610055)) (node (lf 5838921751) (lf 11806492703664571351088) (lf 14020102025498287898684) (lf 5838921751)) (node (lf 1482925) (lf 1728595) (lf 3359055) (lf 1482925)) (node (lf 12684992653) (lf 827491) (lf 10469507100) (lf 12684992653))) (node (node (lf 10403045515) (lf 66524816023607) (lf 64329148424243) (lf 10403045515)) (node (lf 102814874558611) (lf 5973352521) (lf 8657838145) (lf 102814874558611)) (node (lf 100617059360903) (lf 14564368533) (lf 3162467) (lf 100617059360903)) (node (lf 1450033) (lf 66528037642343) (lf 136351925076026) (lf 1450033))) (node (node (lf 122891) (lf 33539064487963) (lf 112434528969722038816768052) (lf 122891)) (node (lf 188431) (lf 15772246155) (lf 3522847) (lf 188431)) (node (lf 12416589993) (lf 119311240331416) (lf 3375473) (lf 12416589993)) (node (lf 1080961228892078224) (lf 1117024664621220008) (lf 16107044960) (lf 1080961228892078224))) (node (node (lf 10403094675) (lf 68723570860077) (lf 66528306077785) (lf 10403094675)) (node (lf 6509764625) (lf 5436432455) (lf 3473719) (lf 6509764625)) (node (lf 102816082649227) (lf 16980353181) (lf 3391869) (lf 102816082649227)) (node (lf 8929043885775664726162) (lf 68727060930667) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 13355901063) (lf 1396146124410372118) (lf 13577380161132188991568) (lf 13355901063)) (node (lf 1253401) (lf 11953940565911115726914) (lf 139104597278908) (lf 1253401)) (node (lf 56628003282983) (lf 16309199059) (lf 3244369) (lf 56628003282983)) (node (lf 1433647) (lf 1892455) (lf 1335360) (lf 1433647))) (node (node (lf 13624369291) (lf 94300641436780481642561560) (lf 1666395090623021106) (lf 13624369291)) (node (lf 12550643867) (lf 14564270279) (lf 3227907) (lf 12550643867)) (node (lf 6715398561535624495238) (lf 1540279456911474710) (lf 3506535) (lf 6715398561535624495238)) (node (lf 62126769446959) (lf 108807751456828358694338600) (lf 827456) (lf 62126769446959))) (node (node (lf 96216999387271) (lf 1414163272303001626) (lf 136905641320629) (lf 96216999387271)) (node (lf 237585) (lf 7315497035) (lf 3326245) (lf 237585)) (node (lf 1400875) (lf 1728715) (lf 3424627) (lf 1400875)) (node (lf 63225878470707) (lf 1630362445917470794) (lf 131957099724906) (lf 63225878470707))) (node (node (lf 14161207443) (lf 139100906021045) (lf 13872528070709319761976) (lf 14161207443)) (node (lf 352291) (lf 183623408467982) (lf 3277113) (lf 352291)) (node (lf 6862972516324592599178) (lf 6510321745) (lf 3408255) (lf 6862972516324592599178)) (node (lf 7852204085) (lf 110016382146554406048989228) (lf 7852204085) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9217cc30705f1 0xedc2ed45e5858a 0x133428445e78ba6 0x17a62b6856a8a13) (w 0x13922f5c38f0759 0xedc23c44e58afa 0x133c2bd84a28bdb 0x17be2be8568899f)) (q (w 0x14c42bdc57d0af5 0x132429e45f18946 0x15a22f9c3a90a7b 0x17d6251857b8af6) (w 0x1792278c5ef09e1 0x15f42ab45ef85ce 0x135e26684d68bef 0x8aa2fcc1790369))) (q (q (w 0x155a2fdc09b026e 0x161425144e589ca 0x17fe26a84cb0bfb 0x180625184cd0b0d) (w 0x69a301c0910451 0x3ac2c7460582d2 0x7cc007460781de 0x9cc14b41f3820e)) (q (w 0x115413a84928c13 0x8040fa4455894a 0x6340c8849c8c17 0x183e20184288c1b) (w 0xa7c29685670a1d 0x4e41d7436d86da 0x172c14285b08a5b 0x14ce29a85328c23)))) (q (q (q (w 0x87a309c55b0a35 0x14d428e461584b6 0x131e26384f48a3b 0x134c27ac5790a01) (w 0x16d414285dc89a7 0x186625585dc8c2f 0x3a2cfc59f001d 0x131428a45a38b46)) (q (w 0x128a30dc4df053e 0x180427d45818b02 0x187609c81ae8c03 0x87230fc4c909cd) (w 0x15b429244f189e2 0x148e2be85228a4b 0x128c273855b0b05 0x133427544e78352))) (q (q (w 0x18860b781b089d7 0xa92311c1390459 0x15e42bb462586e6 0x132e26584d48c4f) (w 0x176a26ac1550231 0x18a62d785bd046e 0x42c27e857309b5 0x18ae286829e89fb)) (q (w 0x131608584c509bd 0x3c26fc0370369 0x9b413480810442 0x116c244462d82da) (w 0x122c22f84d48c5f 0x9a226ac1030912 0x6ba318c26b007a 0x116c224463382f2))))) (q (q (q (q (w 0x18de1c783ec8c6b 0x121231cc57d0a2d 0x12942ed463b88b6 0x12cc2ed463d8952) (w 0x12bc2e4463f895a 0x12c42ed46418b7a 0xec2320c641096e 0x4e40da46438272)) (q (w 0x191e1db83a68c8b 0x137e0bb84df04d9 0x23a324c38b0ba9 0xdd4064408f840a) (w 0x19360bb81b08c97 0x10ba0a0c1030281 0xb1c1ea464f82aa 0x16121eac42d0856))) (q (q (w 0x12bc2f045858a6a 0x8a22f0c63f0bae 0x10ba31fc09903da 0x1562328c2c50592) (w 0x6641f744c98992 0x15f42a24653831a 0x15f627284208a8b 0x1a232ac56d0abd)) (q (w 0x10aa01ac0350072 0xbbc20c465787ea 0x1966217842b0833 0x196e100820904d5) (w 0x136432ec5710971 0x5ac32fc10b0002 0x15e42ae416382c6 0x12ec25c80008abb)))) (q (q (q (w 0x12ee0c581828973 0xea2266c4cd0a05 0x4241c945038246 0xf401f83f28727) (w 0x198620183ec807f 0x145e21285f70a2d 0x18922fbc15f0369 0x15f40d3462586de)) (q (w 0x152e2ad854a8afb 0x198e250820d0935 0x151a332c1df04bd 0x199e27985478af2) (w 0x1522334c3310645 0x9722a4c55f0ada 0xf14214455f899a 0x139627281a68cd7))) (q (q (w 0x155a336c3f7092d 0xfdc21145238a46 0x14ee2b6853a8cdf 0x94a278c4f108f5) (w 0xed424546718226 0x432e850c8ce7 0x77432f450d853e 0x19d6090865d83b6)) (q (w 0x8b2086c10d001d 0x7bc137467783de 0x186e30d810a8cf3 0x19ee25484b70b95) (w 0x122233ec2bf0561 0x113233fc48502b6 0x794114468183de 0x128c2bd847c8d07)))))) (q (q (q (q (q (w 0xec2342c4510af7 0x111a343c2c7057a 0x66424d4689871e 0x81c221846e8d17) (w 0x11be1fb83de8887 0x128a346c3c3085d 0x156e2ad85838b06 0x9a2347c3b5085d)) (q (w 0x11f2348c207041a 0x10241f54693845e 0x1a5e0f784488d2b 0x86a34cc2d707e5) (w 0x3bc2d446018c02 0x156c28d469b8b56 0x107a34ec2ff0a37 0x114021469f860e))) (q (q (w 0x1a8e2bf84a28d43 0x1a9e2bb86a58af2 0x161429446a98926 0xaac2c2c3410946) (w 0x4c4122822a8d57 0x15dc2bc857e8263 0x15e635384908aef 0x161228ac515053d)) (q (w 0xe241f9457f812e 0x14a629a85288b0b 0x14d62518577092d 0x161a2bbc17d03e5) (w 0x98e2518263099a 0x122a27dc50b09f5 0x156c2ac450b848e 0x5022adc41f0ab3)))) (q (q (q (w 0x1ab61138229003a 0xaac20f85230679 0xcf2291c4b3060e 0x17d423f46af8556) (w 0x1ac61db83a28beb 0xf2c1d781510915 0xf2c09983ae8d67 0x117c0f384488d6b)) (q (w 0x143e287829e8d6f 0xac235cc0970435 0xeb435dc3af0042 0x140635285008d7b) (w 0x834135426184c2 0x1afe1e184848d4b 0x126a2f8c5f1070d 0x5541e946c188b6))) (q (q (w 0x144e289829e8d87 0x111c226820708e5 0x1b1e187842c8d8b 0x97a1b7c36f0935) (w 0xd9c1c345018a02 0x1b2e15582f88d93 0x14662b5856d0a32 0x89a2b5c3c30851)) (q (w 0x23a2b6c229003a 0x4241c8408f80f2 0x7e608381f88723 0xe5209fc103027d) (w 0x41c0fb43958212 0x5fe082817e83ef 0x6020c1c1050305 0x40c0a14181820a))))) (q (q (q (q (w 0x7d608381f48287 0x12ea305c1070c15 0x12b42f644bb820a 0xef61cc83bc8bdb) (w 0xf021dfc399077d 0xe7422c43c18732 0x115e1ce845688b3 0xffa200c39b0801)) (q (w 0xa6c18e43ff8736 0x4a607e8128863b 0x4c21c6c1010719 0x3fc0b141318136) (w 0x18b6087862c82c7 0x2260c4c10001 0x12f400044c38986 0x625f8000897b))) (q (q (w 0x42a25fc4d90215 0x137408544d989b6 0xa7e288829e8217 0x14da251c5870945) (w 0x15cc25e44db8ae2 0x13662b984d8897b 0x143a000c5670001 0x155427144dd8ace)) (q (w 0xa7e2aa829e89c7 0x144a260c52f0981 0x1414261450f8a5e 0x40e081800e8987) (w 0x3a088c111001d 0x41400741098212 0x41e083800e820b 0x3a087c10f001d)))) (q (q (q (w 0x1c08c400f8b4e 0x2e0058118800f 0xe32006c00d0231 0x110a08cc397053a) (w 0x12ac304429d8662 0x2c0038106871b 0x110e178842c872f 0x141a282c6a70929)) (q (w 0x15642114511899e 0x1124198844c8847 0x144e22e86be8663 0x186a09ec13d0455) (w 0xeac113416582ca 0xfdc211452f890e 0x14de1fa83ea8847 0x15561f981910835))) (q (q (w 0x180a2b3c0190205 0x14a419f457183b2 0x150628785408ae7 0x15422c3c4c30a85) (w 0x6260c483ff0a1e 0x10aa2a8c3f7083d 0xc1c2f845a7880e 0xde41bd82a48be3)) (q (w 0x154a301c4a106f3 0x81c1354609898a 0x10b4163842a8c37 0x1b161c786c48d7f) (w 0x1122366c38f07d5 0xa9c1d646cf88c6 0xb6617582d88da3 0xfaa369c1930855))))))) (q (q (q (q (q (q (w 0x150a36ac40505a6 0xb5c1b246d7898a 0xb041d746d98186 0x2fc13542c18766) (w 0x9b410181f68db7 0x2ec13646dd84de 0x21e04480868dbf 0x106a368c3b50da1)) (q (w 0x1b861f983eb02ea 0x89a371c44f0af5 0x6dc32b46e583de 0x1b9e0af825c8caf) (w 0xdd61ba83710549 0x1ba6117844f090d 0x4fa375c541077d 0x861d783ad0042))) (q (q (w 0x8b4115820103f1 0x1bbe16982a48ddb 0x1bc618d80930685 0xe1a379c3cd0549) (w 0x1af237ac369068e 0xa9237bc3ad057e 0x179237cc35506a6 0x1282199c33305da)) (q (w 0x121a2f2c40b0ca6 0x1a5237dc4690486 0x9fc24f469585a6 0x2040fb46fd88d2) (w 0x1c0613486ff84da 0x1a3229bc2cd0a6d 0x90c24447038602 0x9f40f1826a8e0b)))) (q (q (q (w 0x102c14484a08e0f 0x1c2e01380a88e13 0x1c12386c01f0cf9 0x1acc010470588be) (w 0x1c46190844c8e1f 0x10c2389c6250d81 0x127a218c41303a6 0x26c09e47158332)) (q (w 0x1c5e1b38496827b 0x154238cc1ef04d5 0x1240344551860e 0x1c76208849c8e37) (w 0x1894152840f0d81 0x7bc356471f863e 0x1c8e20282a48e43 0x1222392c19102fd))) (q (q (w 0x1364277472788d6 0xf0c0a041c5838a 0x119c15244d9879e 0x101c0e9842c89df) (w 0x122c124870e8e53 0x1a9610386a48e1f 0x1312395c4510929 0x86a0e0c1c10386)) (q (w 0x158c22b41c3886e 0x8d408544378a1e 0x1cb622e84468ac7 0x112a18fc31f088d) (w 0xf0c387472f889e 0xf2c126848a8e63 0x1cd60f9826a8e67 0x121239bc1d9044d))))) (q (q (q (q (w 0x11c2242c49b0666 0x1cee2438739866a 0x109239ec3070849 0x18a423d46738ce6) (w 0x1d060af81a68e7f 0xfca3a1c17904dd 0x14441c64745871e 0x2c405984c28a23)) (q (w 0x1d2605f826c8e8f 0xcbe19a832f088d 0x10a3a5c05f0365 0x7440d8474d82f6) (w 0x1d460bc826c8e9f 0x6c23a9c38f065d 0x80c24f47558396 0x6cc25d81b48eaf))) (q (q (w 0x1d660e881b28977 0x1de066807701a1 0x15523adc1550285 0xa922aac6cd071e) (w 0x117c224475d8592 0x4bc0d7475f83d6 0x9b404082688ec3 0x1d960c9842c8ec7)) (q (w 0xf523b3c1df0879 0x13923b4c1130396 0xc52272c66f02d2 0x80c14642e785ce) (w 0x19be03e8106851b 0x1134223820703e9 0xfe61fc84928ed7 0x8aa3b6c1770db9)))) (q (q (q (w 0x40c0da476f8272 0x6442154771820a 0xecc0aa813e8ee7 0x1c941f5413f875a) (w 0x47c32f472587e6 0x77c10c465f824a 0x1dde16683e28eeb 0x1de600c801b0765)) (q (w 0x97439bc11b0e6d 0x1dee27584cd034a 0x1a3a3bec3c3075d 0x9d412e468f8602) (w 0x1054250477f83b6 0x1c8e3288722882b 0x10a23c0c45b0d2d 0x1d742434783879a))) (q (q (w 0x9940fa475d8c16 0x1274174820307e2 0x127a3c2c4090936 0xd7c1f9826506b2) (w 0xa9416484870c16 0x112422380850f0a 0x12723c2c32f08b6 0x8041cb840b0506)) (q (w 0x1e14244867f0c16 0x116c2248447010a 0xfb417583f28f0b 0x12d40df857c85d7) (w 0x16f429185c08afb 0x166a291c57d0b76 0x148a2bec5d701c6 0x28c063857d00b6)))))) (q (q (q (q (q (w 0xabc03780630046 0xfd417a869b06ae 0xed41a2831707d6 0x1b0c223832f054a) (w 0xb241e9815902ba 0x18e15582fc8047 0x8a037c30b0849 0x99c2bb826505a6)) (q (w 0xa940af817902fa 0xf4c08a81f5065e 0x112422380850592 0x57609184e68047) (w 0x16320bec097067d 0x3b630385bd01da 0xb24152802305d5 0x5d41f84023865e))) (q (q (w 0xd5c1268397081a 0xabe10082a105a6 0x1e14157835f0dc1 0x8c243860b065e) (w 0x8e2248447010a 0x5fc001867d027d 0x7c00a80a4855f 0x5ec083813b0766)) (q (w 0xe5c0f58205055e 0xa8424183cb06ae 0x15541f986f7081a 0x2143c2835f0d9a) (w 0x561978449088e 0xd7c1f582ef0625 0x5401182c5088e 0x19440ab8486802b)))) (q (q (q (w 0x5d41cb82a507a2 0xd7c3ae83f30ebe 0x21419780150daa 0xfb200ac449088e) (w 0xd7c2234023880e 0xe5c305817507e6 0x5433f84890402 0x562248447010a)) (q (w 0x1a7a150c30705f5 0x157c25142af8966 0x6ba1abc273065f 0x2c00381050206) (w 0x6bc01b856687e3 0x120e3b1840d8362 0x9b21f8c00d07e1 0x342cf44838906))) (q (q (w 0x8b2273c0070016 0x9aa291c1370136 0x9422aac26f031a 0x9460a882010442) (w 0x16ea2afc2c10561 0xeba2b3c5c10556 0x8241344577871e 0x55c0a881ae8afb)) (q (w 0x194638a849a8b37 0x19f60da81710975 0x1a7e0b8840b07d9 0x8b22bec2010af9) (w 0x100c21546c38206 0x1b8622d849c8d9b 0xfca20bc2f1082d 0x105c24f471582f2))))) (q (q (q (q (w 0x4ec0d94417893a 0x4b43a5475d8ef2 0xb1c2138312825b 0x740d9431385de) (w 0x1d7e3378427802e 0x8a3c3c22b044e 0xf4135402382e2 0x1e26103820d0d22)) (q (w 0x1e2e0d980390305 0x55c0a881130b36 0x1d2614287488f1b 0x10aa3c7c6250941) (w 0x9fc24e47918786 0x100c24e479388d2 0x1e5e18882a48f2b 0x156e25383f70ab5))) (q (q (w 0xf823ccc287093d 0xafc2f5479b82d2 0x88424542bf8592 0xa923cec3c90582) (w 0x178a3cfc405078a 0x178e31e85dd095e 0x186633d86190b79 0x17ce1c585f30b05)) (q (w 0x7e231ec039035d 0x19ee115822700fa 0x13231ec63d0365 0x344250803305ea) (w 0xcd439140338196 0xbd62458659090e 0xcd60ac81550365 0x19ba391c3cf0cb1)))) (q (q (q (w 0x1e86135826d02ee 0xe6414c82a90dd5 0x11ae23582a48533 0x2aa375c0910151) (w 0x1e8e37c824b0116 0x10c21b7c46106dd 0x341cb4431861e 0x1186252872a872f)) (q (w 0x10da336c4a70cd9 0x12cc2a84437873a 0x1c8e08987228aa3 0x1a1214cc2ab0531) (w 0x12cc2f84685894a 0x197e07e865e8be3 0x1db2254c4a90de9 0x12ac1ab46f58012))) (q (q (w 0x139625384e486af 0xaac184805305f9 0xcc423984488e57 0x1db609b86ec8663) (w 0x17ae2f5838f0d75 0x60a177c2ef0629 0xc560d7863d0322 0x140a046bb8856)) (q (w 0x5c115414183f2 0x20e041844c8f4b 0x7c4273816f021d 0xf420647a783ce) (w 0xebc16083d6807b 0xed4153864287af 0xfac16682a08f53 0x1040bf47ab87ea)))))))) (q (q (q (q (q (q (q (w 0xefa0bfc3ed07d6 0xf0c24343bf8dae 0x121c10382288daf 0xfb4175841a8f5b) (w 0x106e006877085d7 0x9aa2afc55f0765 0x104425047af80f6 0xcc409983908f63)) (q (w 0x9a23d9c1ef0dca 0x53c37247b58322 0x3408447b78e42 0xe5a3dcc0070016) (w 0x3408147bb83c6 0xede1db847a8f7b 0xd0a241c1790905 0xa043dd47bf8a52))) (q (q (w 0x6d23e0c26f04da 0x643d247c380be 0xb1c162848a8f4b 0x1f1609b81b4858b) (w 0x10823e3c1930c79 0x6541f647c98aae 0x4e411347cb85d6 0x8ac09987ba8f9b)) (q (w 0x4cc2af47cf8452 0x129435384608fa3 0x1a9e060840c894b 0x122a3e9c2ab0751) (w 0x86a3eac4870e72 0x166c3dc421b83be 0x91c3dc47d78afa 0x4ac11547d98486)))) (q (q (q (w 0x5b43b147db848a 0x3400381048ec7 0x1e6c2a4843c8fbb 0x822a4c1df0716) (w 0x116c24340218786 0x1f8618782a48fbf 0x48c3cd86670431 0x1502333c1df0716)) (q (w 0x5341e082df0652 0xf8c21f843d056a 0x199c0d283a50752 0x14f430f838b02d2) (w 0x13cc2ae84f70a96 0x86609181df0432 0x2c00680070b45 0x640c181b085bf))) (q (q (w 0x1cc21f44f38006 0x1506253858289ef 0x199e155805b05fd 0x16123f1c0970439) (w 0xaac33383a9059a 0x186423486408fcb 0x177423185d88fcf 0x1fae3f385fc8fd3)) (q (w 0x8343c487af0205 0x82c1138229003a 0x117c2ec401d840e 0x124c1fa86368f5f) (w 0x57c0b482590baa 0x15d402d81ab01b6 0x178c25184cf09d6 0x46c22784630bba))))) (q (q (q (q (w 0x81c1148091044e 0xdc423645e38416 0x2bc2cc80cb06ee 0x178c02d80db015a) (w 0x8a4048820f041a 0x1412236c20b040e 0x16f43f3836704e6 0x2b405785990196)) (q (w 0x834227805b01b6 0x11a42ee8505841e 0x16d43f584cb08da 0x8a43568091003a) (w 0x16ac1058207022a 0x1f9c314860088db 0x17640ef85e38b5e 0x11b42d7846308d2))) (q (q (w 0x132c30c85fc8fdb 0x2443f685dd0a0a 0x132c3f545058b56 0x9ac056805b01b6) (w 0x83410385050b6a 0x1eba282c0910b56 0xaec1de47eb83be 0x176c314847d08f6)) (q (w 0x1e441e182f48577 0x174c2a182bb08d2 0x6fc09184c50bae 0x6ac0db81470372) (w 0x45c2d085d1034e 0x16ac105844f03f6 0x17a425184eb0b7a 0x11b42d787e70b02)))) (q (q (q (w 0x87c3f586288577 0x1eba1dec5af043a 0x77408c85e3087a 0x42c26284c10a72) (w 0x17340b3816902c2 0x113c0fd85a10ba2 0x48408e85810caa 0x128c27d83bd0246)) (q (w 0xd5a23dc5af0fce 0x117c2ee85d903be 0xe343f4454388d2 0x68c2a186290436) (w 0x13ec1de847b0576 0x16bc2d584a30a12 0xef63f385bd08da 0x29c23dc0e70b29))) (q (q (w 0x176c314857b068a 0x11b4105820f089e 0x29e3f385bd0a0a 0x42c02ac0550981) (w 0x4840d1829704f6 0x180410e81e1023a 0x14242d085d10b9a 0x10820f0c4a309f6)) (q (w 0x175c1da84c507f6 0x46401083af0a72 0x8542e9843d0712 0x17440d2811b0246) (w 0x16ac0fd81150b42 0x132425184eb0b5e 0x82e2c086550b06 0x124c2a982e507fd)))))) (q (q (q (q (q (w 0x6fc14784c5092a 0x78411a820b0372 0x176426782bb0aea 0x29c234845f0bba) (w 0x1a440af818107b2 0x17441de85b50f12 0x113c0fd81170b42 0x16f423685af0b56)) (q (w 0x25c2e740a78fce 0x11b42d780a703c3 0x82e2558510814f 0x112a107c3f70f35) (w 0x45c338427b83de 0xaee1b4850e851f 0x14521dec1790e91 0xaea1b4c36b06d2))) (q (q (w 0x10cc33d42bb86d6 0x7a60f4826a86d7 0xcd61d7833507ad 0x6c21fdc5f707c1) (w 0x1de415843ff82f6 0x1d32236c2c10766 0x2f416b805d008a 0x141602e864c8983)) (q (w 0xbe2288c54b07c1 0x1eac15742f9859a 0x150e05984b88a73 0x14461fb85110a81) (w 0xfba2a9c0ef0b9d 0x87a2d5c40505a6 0x134c06d45e38236 0x17de3a3851489a7)))) (q (q (q (w 0xc4437c85130549 0x1b32326c68d061e 0x1afc1bc4671878e 0x1d6a348c4110942) (w 0x95c300474d8032 0xca6194845884af 0x122a108c08b0421 0x103c1e784598df2)) (q (w 0x116c24f475b849a 0x1ebe0ef85008f57 0x15aa1dbc4ad076d 0x692256c3f50602) (w 0x128c275820b042a 0x87a0d2c3570956 0x150a06cc1ab01b2 0x150e25f82158162))) (q (q (w 0x36413b8121023a 0x13ac131825d0efe 0x36625184cd09f6 0x59c090811d0cb9) (w 0x5a419747e982c2 0x1be42048712865f 0xca421f471386aa 0x136c2b28119087a)) (q (w 0x1e1208cc4bf098a 0x6dc0d44329871e 0x15602c8054897f 0x1cf202cc08503e9) (w 0x100c21641f58966 0x136e2ff80da898b 0xfba2ffc38f0abd 0x1bca39ec18b032a))))) (q (q (q (q (w 0x104e216842f0826 0x104c379c30f0f2d 0x89c31e875e8827 0x1e1a3afc1390ede) (w 0x1afc3c747858c7a 0x1e5e08d83148f0f 0x1f7c3d582c906f1 0x79c36742c98c5e)) (q (w 0x19ae188866a8d9f 0x10ba200c6090801 0x180a188c3c50622 0xd5424543c58cd6) (w 0xf8a301c2490792 0x19ca304c6a30a8e 0x89a335c557068a 0x19ea339c2030412))) (q (q (w 0x22c14547eb8256 0xbd617a842a8fdb 0xec236fc1770dbd 0x2c36147ef854e) (w 0x1b0e3dd800d000e 0x600084d10169 0x66405ac19104d9 0x68c0d9869a89a3)) (q (w 0x68e0db804f0236 0x140a3f8c32306c9 0xf3c17a45038556 0xa3413747f383aa) (w 0x1f0a146c17904da 0x64c3c847c382f2 0x73409647f58332 0x1e263c4800a8fef)))) (q (q (q (w 0xea4166815f0b09 0x48c15586670356 0x1fe61e583b08b0b 0x1fee0b681c90361) (w 0x6ca3fec05d0361 0x1f723ffc1cd0256 0x92c24447dd8016 0x904361480188d2)) (q (w 0xa0c3da46c3848a 0x1b0e36182288f6b 0x1bfe08b81910dfd 0x200e1e781d50855) (w 0x20163dc87dd07d9 0x2d2403c3450e65 0x102437c40b58506 0x9b40c587869013))) (q (q (w 0x1ec23c3c283016a 0x1d6c40147b18506 0x1e1c1ae87b09017 0x1041f381808f63) (w 0x128414e80b506ca 0xa1405f849f04d6 0xb6205ac74906ee 0x19a41b2804107ce)) (q (w 0x2fc24f87ab0942 0x1063a48377050a 0x89a0c0c2d707dd 0x1c005829d8206) (w 0xf9e029858c85b3 0xaac2f986990ba9 0x1f3c08d85d30726 0x186a334c5d90456))))))) (q (q (q (q (q (q (w 0x1f74137461b84fa 0xc0c2864749872e 0x1d6c20882de901b 0x754327822a901f) (w 0x1eec361464f848a 0x1be440084e68d87 0x127438e82f10eb6 0xbbc3c842f1893e)) (q (w 0xe741cc847885df 0x1c4e389862e873b 0xfbc26286bf05cd 0xb8c0c444c58806) (w 0x1f720c4c491092a 0xe5a171c2690f6a 0x1c02171c2e30dfe 0xca4171880502ea))) (q (q (w 0x1eac17184a08653 0x122417986f885c7 0x9f430d80cb018e 0x1ce2179c08b0496) (w 0x1b5c24583550bd6 0x53c03444918786 0x5cc13645eb804e 0x1bfe02480cc8c37)) (q (w 0x2a40528337011d 0x1240c58068811f 0xe42f543378f82 0x9ac13782810fba) (w 0x11438381ef0dca 0x1e9419b80068073 0xcde38380250262 0xb8a2f5c2810c35)))) (q (q (q (w 0xa0c3a442e38dfa 0x81c1cb427f84fe 0x8ac009808e8c37 0x142a047c09b0ada) (w 0x9c01a81590e76 0x1bf612481730016 0x1ee40058021001d 0x1222007c007001a)) (q (w 0x1e8c37c802908d6 0x169e0e985a68e73 0xa1c39c837b093d 0x1bfa39cc24b08d2) (w 0xf3424546ff8512 0x122a39dc6f9054a 0x1fb40644749879e 0x23415247b5819a))) (q (q (w 0xf441cb86ac8f83 0x3221e8c2490c06 0x292046c371011a 0x89405443718116) (w 0xa9430182cb0d5a 0x1be4245848908ce 0xdec20a42cb8492 0xf4427744158512)) (q (w 0x1be4400848b0912 0x55433d43d18492 0xca277c48b0c5e 0x40a019c08b050e) (w 0x13bc33d800b000e 0xe5c16c44ef8c5e 0x7e40aa87de85b3 0x32405182290456))))) (q (q (q (q (w 0xb64098810d008e 0x11e1bd824909de 0x3411581530149 0x11e02380890132) (w 0x105416582c90cf5 0x92408b81130512 0x1c009837082a7 0x55604d81310456)) (q (w 0x2e414ec1070539 0x92402342c9817a 0x11c39c8032808f 0x54c1e881550592) (w 0x19ea019c3770492 0x122c24484d908ba 0x92408b841306a6 0x54e38182fa808f))) (q (q (w 0x1f3a0aac3c7085d 0x1c2a16cc6c3048a 0xae421b4371848a 0xb7c403817c86f7) (w 0x9b4000828100e6 0x174c090815f005a 0x16840ae81a9034e 0x14a42cc82550b9a)) (q (w 0x132c06d84a309d6 0x54a21bc0970bfa 0x48c00085d3005e 0x1f8c2eb80710242) (w 0x6dc14a81bf0c02 0x147427d80db086e 0x16c2fe84a30996 0x168434d80bf05e6)))) (q (q (q (w 0x16642ed82550b9a 0x54e2e7809701c2 0x175c405837705c5 0x54c30c84b5050a) (w 0x166430385db0b5e 0x19a20a9c0ef01c2 0x1be432586190146 0x23437e84710912)) (q (w 0x168c2f580450072 0x10405f82f3066e 0x16640a982490c7e 0x173c2ed80e10c0e) (w 0x15b408240a381de 0x5520a9c2690c62 0x6fc17d85d70602 0xa5c16f802f036e))) (q (q (w 0xa0413e80010ba6 0x1c4090812304e2 0x76406d87e304d6 0x132c28e850909f6) (w 0x16c2fe84a30c02 0x16bc3148097017e 0x9542e685a10d36 0x173c05184b108ea)) (q (w 0x55607780e10b32 0x9b2171c2410d59 0xcde13882930e82 0xb94195834f06d9) (w 0x129414a84930af6 0x57c2ec81a708a2 0x1744135826d03de 0xcdc26785750b9a)))))) (q (q (q (q (q (w 0xcae25884a309d6 0xe5433387d10ba5 0xd9c1b286d9059a 0x2342ec8323094a) (w 0x18fc2d180450072 0xa0416f82450262 0x147427583370656 0x177438385fd0946)) (q (w 0x55405a80bf00b6 0x12c407086070b32 0x173c34d80a308ea 0x158c10e403981de) (w 0x76c3f480db00aa 0x132c27d816103ba 0x17f425182610a02 0x150a02ac2730956))) (q (q (w 0x28e11881610242 0x82c0d281a9046a 0x1f8c33a860082ab 0x55414a81b90376) (w 0x15427584fb0166 0x174430c85dd0946 0x15604b85cd0b42 0xcbc08c8161034d)) (q (w 0x8d411884eb0caa 0x128c2c0815d0522 0x77c25a81bf0c02 0x1eac40785d90bae) (w 0x16842e884750e72 0x197208cc4a1091a 0x48408e82970372 0x36c3f180b304ae)))) (q (q (q (w 0x1804265850909f6 0x190431485fd0946 0x25c2e685a10ba2 0x28c0d441218b5e) (w 0x13ac06d8297034e 0x17f425184cb0a12 0x202c2eb84b5037e 0x9c414482df028a)) (q (w 0xddc09087390232 0x384303859900aa 0x16842e885af012e 0x1c5a02ac05b0b9a) (w 0x1140c080cd07ea 0x8ac04d866f0592 0x57c2ea811b044e 0x13ac3bd86050352))) (q (q (w 0x14042b880da8147 0xbd208cc5fd0996 0x92409e83c3008e 0x137428f830c808f) (w 0xd0c16e8327056e 0xaac33380630682 0x6fc2eb80470ba6 0x16c2e685d1036e)) (q (w 0x6640c040478d36 0x19cc04d866f0516 0x175408d82270456 0x6a4051c0a302be) (w 0x34c023877b0c0a 0x15402d82490232 0x166430380eb0b9e 0x16d42ee827301c2))))) (q (q (q (q (w 0x17f4294851d0072 0x133c2ba84a309d6 0x11e34d80ef0c32 0x69c0d4822f0145) (w 0x1774139820b0c0a 0x15d425184eb0b6a 0x6aa051c619099e 0x5a419780d38e6e)) (q (w 0x972090c4a309d6 0x12c3e040d381a6 0xc441ba80cd0196 0x57c0d087e50ba6) (w 0x2b409085d501a6 0x17f428e805b0232 0x14f425184cd09d6 0x17520aac1b70b06))) (q (q (w 0x57c0b4819d080e 0x31c050822c82bb 0x6ac05681d90236 0x1240ae826104ba) (w 0x554122824105be 0x128c26684eb00b6 0x23437740a1836e 0x168a0aac0490ca6)) (q (w 0x80c02282290132 0xdd40aa828b0f6a 0x1f942e9813d0622 0x2b42ea815f0342) (w 0x16c08c812101a6 0x133427585fd0a3a 0x6dc2c1853d0946 0x5562da86190142)))) (q (q (q (w 0x23419d80ad01b5 0xed417e82a508fe 0x10ac35f8301061e 0xb7c0248199085a) (w 0x2840aa82450482 0x6dc14a81bf0bae 0x15a402385db0146 0x133c13984cb0a3a)) (q (w 0x16c30c85dd0bfa 0x173c01c85b500aa 0x3842cc86070d36 0x2441b8404781de) (w 0x1c2406d834505be 0x29c2ea82590af6 0x127c30281a7089e 0x1a6c13882910526))) (q (q (w 0x132c07085990c0e 0x28e25184eb0bfa 0x3343a2828703f1 0x197c02282d70ba6) (w 0x2c404d80990cde 0x464113822b015a 0x57c0b381610236 0x6a4117823d0baa)) (q (w 0x174414b8605034e 0x14241bb85b50b9a 0x174a053c4a309d6 0x57c0d086710fca) (w 0x91409080d30baa 0x284144828705be 0x29c0db81bf0bae 0x13ac266853d0146))))))))) (q (q (q (q (q (q (q (q (w 0x17f425185830a3a 0xcc1bb86410bb6 0x16d402a805b008e 0x181c34d85cf0072) (w 0xe607780e10b32 0x1cc2023c0e10b31 0x202440040558dee 0xaac35840a18f26)) (q (w 0xdf4371849e8147 0x9343a440a786ce 0x92c22f84888163 0x46620286c681a7) (w 0xc1c267866b0be1 0x12441e187ac82ab 0xa2c0cb80c882bb 0xfb40c6817e82c3))) (q (q (w 0x1124042860a82cf 0x1642244085888e 0x117c36b4059888e 0x1561e1805482ff) (w 0x1e3c1f782710dcd 0x119c24582c50bde 0x6641f64181890a 0xbc43fa84e6832f)) (q (w 0x1f7c22d824b049a 0x100c242860e834b 0x1a1c17341b98786 0x3c08d85a70e7a) (w 0x604117824d0eea 0x1e441e1839f03be 0xca20c0c4030ad6 0x3e1cf800f0506)))) (q (q (q (w 0x199c28183dd0355 0x17f428e812300b6 0x160c29e84a309d6 0x6ee2dd85a90b86) (w 0x87c18b87bf09f1 0x18d422d81d9088e 0x6ee0dd85c0837f 0x1474105c05b0b09)) (q (w 0x14f425184eb0bfa 0x8c62e085ad0b06 0x198416682a10b89 0x8c42dd423d87e6) (w 0x184c29e820a8463 0x82e295852709d6 0x16b42d482310375 0x74c2c641bb8072))) (q (q (w 0x8c61808309085a 0x14fc28e838500c5 0x6fc2e3838b0a06 0x16c2dd8567012e) (w 0x190430c85c10246 0x48e1c885c30b7a 0x16b20dfc4fd047d 0xe0c1a041238246)) (q (w 0x16ec2b380970416 0x48c2de85ad0b82 0x48e01c85a90376 0xecc37f813509cd) (w 0xa9c1bb8739027e 0x36c17e8597015a 0x132c28e80e301da 0x25c2d4805b0bfa))))) (q (q (q (q (w 0x171418385ad0b76 0xe42de812300aa 0xfd43cd86108377 0x165c1bb86c10f56) (w 0x16a42c1854b01c6 0x934273420b891a 0xe24105839484af 0xe42e185bd0376)) (q (w 0x46c25f806c8377 0x4fc1d987790026 0x126c10684e68027 0xb1c189878f0dfe) (w 0x4c0568377026a 0x165c09f83b3075a 0x38c07682a701b6 0x128c2bf84cb09d6))) (q (q (w 0x16a402d85bd0bfa 0x1b62d685bb012e 0xc0418480130b19 0xd340364013854e) (w 0x1b62de85c90b76 0x16c41b281690eed 0x2b418b80b506ee 0x38c06d833f0b2e)) (q (w 0x160c26585290a96 0xd342d4805b0bfa 0xe2405ac5c90b76 0x6ec2dd809700da) (w 0x170c09185ad0b7a 0x1b4417e406d8072 0x171428e83070ab6 0x48c2de80550bfa)))) (q (q (q (w 0x4d601c85a900b6 0x16a417f801305f5 0xc5c36483648027 0x15fc19f80ad05ee) (w 0x16ec04b834d01b6 0x14cc2758013059a 0x128c265851d0a52 0x16f409a85c90bfa)) (q (w 0x16a402d81230b5a 0x12b42e241358072 0x152c15082fb07be 0x4fe2fe85830a3a) (w 0x181427382f30b61 0x19340db81d503a6 0xbf40de82988377 0xc1c2ad84230952))) (q (q (w 0x4fc16781bb0b8a 0x17f4299851d08ea 0xd9209fc4a309d6 0xe1c0ddc2cd06ce) (w 0x5ac00041d585f6 0x75417b83e302d2 0xcfc156831700e6 0x4fc2e4834d0afe)) (q (w 0x3b406d8597015a 0x14a4299854b01c6 0x17f42c184cb0a3a 0xe241ca85bb012e) (w 0x16c03685cb026a 0x16b42de85b90b3a 0xe42d485c30246 0x4c29b82ae80db)))))) (q (q (q (q (q (w 0x133c28e84eb0aae 0x1c3a09ac5fd0946 0xed409a413f8dee 0x16f402a85c5027e) (w 0x16a402d806d0246 0x6042d8416b8072 0x16c2105c5ad001e 0x18340ba844f0ece)) (q (w 0x171415082cd07de 0x2004273840b0416 0x82e39985ad0b7a 0xcfc169831706c9) (w 0xddc10583450df2 0x25c2d4805b0246 0x82e01c85ad0b76 0x77c10d86e90879))) (q (q (w 0xbcc12b849084b3 0xf0c2d382590b62 0xda40d0815484af 0x1d1c10f80d9045e) (w 0x128c27d81df0436 0x403884f681b3 0xbc15682a901b2 0x171418382a105fa)) (q (w 0x165c10585cb04ae 0x36c07180ed015a 0x133432a85bb012e 0x132c28e852909f6) (w 0x16fc2fe84a30b02 0x16c2de85b90b3a 0xe3c2e383890b52 0x16b4036812302d6)))) (q (q (q (w 0x202c076402f8072 0x171a007c0a1001e 0x124c2278451063e 0x143c0fd810b030e) (w 0xf1c2e5832509ce 0xc0c18284030f3e 0xa9c09a82fd0b8a 0x4741d783b3076a)) (q (w 0x6440d381ab0236 0xfcc1f5815f07ea 0x16742df8013059a 0x14742d685a90b72) (w 0x15d425184eb0bfa 0x17dc3084013899e 0x165c0ea83c50606 0xab415483170632))) (q (q (w 0xcfc07180ed015a 0x25c1a680db0afe 0x16742df84030b76 0x132c2e485bd0b72) (w 0x17f429985290a3a 0x752038c48d0b8e 0x36c19f80ad062e 0xc1c2dd8097069a)) (q (w 0x16c2de80710b8a 0x147426585c90b52 0x1c62fe85330a52 0x754183837f0311) (w 0x36c2bf80ad0552 0x16ec04b834d0632 0x172c228843b062e 0xe241c785c700e2))))) (q (q (q (q (w 0x14cc2ba86550026 0x133c2c084cb0a3a 0x16f42dc85bf0bfa 0x16a402d83d90b5a) (w 0x48c01c802f0b92 0xf0c0d2401380da 0x1d6c0a78790805f 0x861e18021075e)) (q (w 0x158427d84cd0301 0x841c481df087a 0x16c2036c1b9089e 0x6e43f3806d001e) (w 0xbc2e38021072a 0x186432084b30b8a 0x16f42d681230026 0x161c1e0400f8072))) (q (q (w 0xb4418281250296 0x18c37885f30746 0x184c1c582ab0cce 0x160429285830a7a) (w 0x16e42ce841d0b76 0x16a402d84750b7a 0x18c2dd40138072 0x4c2e283070043)) (q (w 0x16f402d85830c26 0x16a2009c0390b52 0x85406d406d80b6 0x71c11584ed0122) (w 0x61c08d8125023e 0x5a409086050356 0x17f426585830c3e 0x1e04391872080e3)))) (q (q (q (w 0x171403885b10f6e 0x1674031872b060e 0x184c1c885c30b72 0x16ec2d485c10b06) (w 0x92400985c700da 0x170c2e0800f0b7a 0xc6428640138072 0xb3c18281250143)) (q (w 0x1bc42f9833d05a2 0xaac1a6866700c6 0x160429285830c26 0x16742df805b0b76) (w 0x1c206cc5a90b72 0x111c2d8844f0d26 0xcf418383170d02 0x184c29282fd0e56))) (q (q (w 0x133c2c185810ad2 0xd3415585b90b3a 0x16f406c85c700da 0x4c2e4800f0722) (w 0xe42e085a90b86 0x139a009c0390b76 0x1fcc37c873b0e4e 0x171420384050806)) (q (w 0xb342c6830707d6 0xaac333872b05fa 0x9242de851b00e3 0x16ec01c800f0b52) (w 0xe400985c100da 0xac392406d8726 0x101c32784c30d86 0xc641f585c50a2a))))))) (q (q (q (q (q (q (w 0xc0c1828091012a 0xb342c68301060e 0xbf43788341067a 0x184c29286670e56) (w 0x16742df85830b02 0x16c15585a90b72 0x171c2e085a9069a 0x1b42dd85c90726)) (q (w 0xe4009800f0b7a 0x89c220848680db 0xea41d1811b076a 0x184c29e80710712) (w 0x16f42c182ab0492 0xe42d4805b0b76 0x79c1714071801e 0x1714394864f09ce))) (q (q (w 0x163418083070122 0x149439580630682 0x16a42c185810c26 0x8f206cc5c10556) (w 0x187c30981ab02be 0x47e1ad84a0823b 0x362091c3eb02ce 0x16c2e485bd069a)) (q (w 0x1704009806d00e2 0x16ec01c85a9001e 0x38c2cb40138072 0xce12a803300db) (w 0xdcc16a80c30fe1 0x23c1e8859f0546 0x16c431f80410f62 0x190412486190066)))) (q (q (q (w 0x4c25985c5001e 0x111a019c0390b7a 0x18bc22d83550e3e 0x190412486190066) (w 0x4c25985c5001e 0xce1c880390b7a 0x48c34a817507a1 0x92438983930cc2)) (q (w 0x171430c80330806 0x190401c85bd0966 0xa82009c00f0026 0x184c15781ab07b6) (w 0x17141da811b09d6 0x157c25185830aae 0xe542678055027e 0x165a019c5c30b52))) (q (q (w 0x139c07180ed0e72 0x116c3ef86510796 0x3b2020c5bd0c4a 0x1be409984e70862) (w 0x1b5c24583b108be 0x3c12480130786 0xed42ad40718072 0xa62047c307027e)) (q (w 0xbf42548551059e 0x147429985570542 0x83c0de854d0a8a 0x1e2206cc30709ca) (w 0x30c243826f02e6 0x1b942cf81330756 0x3642d881ef0c7e 0x1c42e2808f0712))))) (q (q (q (q (w 0x16c01980410b96 0x16a42de82b10b76 0x92409e860308ea 0xe42e1800f0026) (w 0xbc1ca80548067 0xcc30c84b30b8a 0xbe00980390b7a 0x157a019c24902b9)) (q (w 0x4f434a86b50596 0x80c25040418492 0x17941e884e70812 0x89c1e5866f05ae) (w 0x92409e83b10456 0x139a038c6030c4a 0xeac16986fb0bca 0x10403881330596))) (q (q (w 0x4f430182b10c4a 0xed429c40418492 0x15602a813f0b8a 0x16c406d825b0355) (w 0x74048811b087a 0x124401983b1089e 0xac42d483c30dae 0xce124813d0c06)) (q (w 0x10fc22781d90a5d 0xb241b283170876 0xb34071859706ea 0xe2401985c50542) (w 0x13ac26b861300aa 0x128c2c185570caa 0x180c2e384cf0b02 0x16a402d8249027a)))) (q (q (q (w 0x155c30980548067 0xcc1c784cf0b06 0x16a42de805b0082 0x3c0098039005e) (w 0xcc02086188067 0xe40078013005e 0x30c13f826c805f 0x5a42d8863f0b3e)) (q (w 0x128c27581ab02be 0x1f442af811b00b6 0x16a42e18641072a 0x4c09e8039005e) (w 0x18443484033801e 0x6ac2cb81d302d2 0x128c27580e301da 0x1bfa020c5bd091a))) (q (q (w 0x3b41b385970592 0x16f41a685f101c6 0x46c02085c500ab 0x1f44367855f09ce) (w 0x1c602d813d0b76 0x46c099804109cd 0x106114822b03ce 0x139a047c0910169)) (q (w 0x79c09985c500aa 0x23c114822b0082 0xcc02d80710712 0x4c00785bd027a) (w 0x16ec2d485c30c82 0xce01c802f0b92 0x6ac0d4814d02c5 0xcf418d805b012a)))))) (q (q (q (q (q (w 0xeb408d82a70682 0x114c23f83b5075e 0x15ec2b4852509d6 0xe5426785810946) (w 0x170c2dc85bf0b8e 0xed411083ae8083 0x15a4227847f0892 0x1c611784cf0af6)) (q (w 0x23e20886d30e39 0x17c41b3868b014d 0x11fc1da808f0b8a 0x133c2bd8569089e) (w 0x91412084e7011f 0x16ec1a68033045e 0x1724320800f0b7a 0xd02019c039005e))) (q (q (w 0xeb415382c30dd6 0x11e41da86f70d7a 0x16ec2e3839508a2 0x1a5c00e8330814f) (w 0x6ac0b485b103de 0x762d4855f0236 0xab401581690001 0x4440d580e300e6)) (q (w 0x46c19f834101b6 0x8a411380910132 0x14942dc859d03ce 0x128c26b84eb0b02) (w 0x150a000c5a900b6 0x36c13a8277055a 0x2440ec832f0682 0x1ecc11582270b62)))) (q (q (q (w 0x16742df81450266 0x135c2c085250b72 0xae2e185cb0946 0xfd42478231070d) (w 0x484107879b0b8a 0x1a8c2a384cf0a62 0x634061826e80e7 0x7bc31f81530b3e)) (q (w 0xac27380730b62 0x29c00e83890002 0x4c007813d00b6 0x133c2b485bd069a) (w 0x128c27585810a4a 0x19042d485c90b76 0x170c01985cb005e 0x195c2e240018072))) (q (q (w 0x7610786050f36 0x7bc13d83610aa9 0xe2402d801d0b62 0x139c038844f076a) (w 0x904020857b08fe 0x13ac000822f048a 0x1a8c25185690a8e 0x16f42dd834d099e)) (q (w 0x17243208013001e 0xcc2e585a9005e 0x172a000c0390b86 0xddc1b2401d811e) (w 0xc5c05682d70b2e 0xcfc06d859f01c6 0x16a402d80910132 0x128c26b85810a4a))))) (q (q (q (q (w 0x139c1b387568057 0x113c2e280550be2 0xeac0db843d0d9a 0x4cc08e81a90712) (w 0x8a411581d90236 0xd342e380010056 0x16c2de85c90b76 0x3c009813d0b52)) (q (w 0x13ac2c086550b06 0xbc01c86410946 0xb440681d48057 0xc6415682a9015a) (w 0x36c0d583170636 0x24408d833f0682 0x133c2988229044e 0x135c27585810a4a))) (q (q (w 0xb62c186130946 0x1bdc11282c30151 0xe242af83ad0d7a 0xed401681d9087a) (w 0xac2e5845108f2 0x133c2c085690caa 0x19042dc859d0b7e 0x17242dd834d0b8e)) (q (w 0x16a402d85bd005e 0x3c009813d0072 0x1a1400e84e68057 0xac11782450482) (w 0x3c2de85bb069a 0xe42e385c90c82 0x7c4083401d805e 0x1d141af82d7089a)))) (q (q (q (w 0x13ac02d81ab02be 0xbc32085a90946 0x4f42af811b0072 0x400e838f001e) (w 0x16ec1a680710026 0x1724320800f0b7a 0x741c78039005e 0x167a000c0010026)) (q (w 0x62c3ee400f8176 0x80c10684488027 0xae1c48510803b 0x89c2b680990205) (w 0xe2c3cd402d8452 0x45c2318416805f 0xe607485928067 0x67c000804181de))) (q (q (w 0x16e1cb863480ab 0x1ef2038c0170ced 0x7e2039c00b000e 0xf1c32c408f840e) (w 0x2a604c8682814f 0x19ea037c55900dd 0x15e205ac6ad0282 0x5641d740bb87ee)) (q (w 0xe641df40d98266 0x47608987f281d3 0x108a090c39b0801 0x74c2094123894e) (w 0x4d60c887dc824b 0x17d209fc3f70ba9 0x664175414186a2 0x34081855e828b)))))))) (q (q (q (q (q (q (q (w 0x41a0a5c0070016 0x4e41eb414f83da 0x16cc1a685b482a7 0x57608a87ea82ab) (w 0x58e13c80af04bd 0x6ba051c38b0145 0x5542db41678f16 0x5ae095863c82d3)) (q (w 0x17120b9c05d07fd 0x2dc007417581de 0x292007c0e30b2e 0x5ec34c40a58112) (w 0x5e40f6826e81c7 0x1b6077806c8303 0x167a0c3c0ef0b81 0x3bc007418981de))) (q (q (w 0x64601380a4801f 0x1d3a0d0c1f10e21 0x41c13741a580ba 0x5aa0c0c18102f2) (w 0x4ac0d7416b839e 0x101c3b441a7839e 0x16c401785c68353 0x20a017c5c30b82)) (q (w 0x3e42c440818102 0x3bc273408381f6 0x1ac01487e081f3 0x11402e8035011a) (w 0x282014c1d1034a 0x5dc13740358636 0x3ac070858a80d7 0x28607785c2811b)))) (q (q (q (w 0x11ec2de40fb8baa 0x165c06e859282ef 0x696073859081bb 0x20c2ca80f50b1d) (w 0x1cf417684428107 0xf3c28540f585d2 0x177407785ca8357 0x2ec23b855a8373)) (q (w 0x69205dc3070be2 0x3bc2ed40e181c2 0x4fc2eb41a58b92 0x1b402385bc827f) (w 0x6f60e88310808f 0x17120e3c05d0311 0x3720e9c4b3096e 0x37c2c640dd81c2))) (q (q (w 0xfdc253857881bf 0x7ac0b6839681c3 0x29e08980a683ab 0x16d2105c6df0e69) (w 0x9aa107c5b101de 0x1d2a0eac26d03aa 0x72407642158276 0x8c609787f88443)) (q (w 0x7cc05b810504d1 0x177205bc6df0416 0x1040bb413f827e 0x175a105c00102ef) (w 0x61c2e9423d82ea 0x95e01c85bc84ab 0x16a12cc1cd01d9 0x1a4076405b8f72))))) (q (q (q (q (w 0x41c00b81b480d3 0x1f1212dc1ed044a 0x1f1c26f425f802e 0x14c0d8869a84db) (w 0x3942c64053809e 0x50e00c814284df 0x9d6180804f00c5 0xe520cec16d0339)) (q (w 0x8540d7855f02e2 0x1240ce42798392 0x66c067419d8502 0xa2e0ab815c84ff) (w 0x27600180090139 0x1a32149c4110ec9 0x171a14ac56b032a 0x2401e429981de))) (q (q (w 0x1cf40c9811e807b 0x1743fd411f8816 0x39607285928543 0x16f2151c1390765) (w 0x904114405580aa 0x139c0e580b48553 0x15ac21483cf0902 0x181205ac469085a)) (q (w 0x139c0e5869b07ce 0xccc35f81ab036e 0x74c05a86f30f1e 0x119c23484a10b7a) (w 0x16c43208619093a 0x93c0e58000855f 0x1afc162815709ce 0xac624e84690f1e)))) (q (q (q (w 0x164c11982390241 0x410c802f0243 0x6140e585c30d36 0xa9427382db01ea) (w 0x10a43c185c1079e 0x16b4158842d0ad6 0x16742df848d08ea 0x74c25985c70b72)) (q (w 0x119c23484a10b7a 0x16c43208619093a 0x147439585ba805f 0xeb415785c109d2) (w 0x163415e83950b86 0x1a6c23382c70de6 0xccc0d584e70396 0x1e3c35f84690942))) (q (q (w 0x190424e802f016a 0x47c2de81d30c32 0xccc35f81ab09ce 0x74c01780b50f1e) (w 0x190424e84690b7a 0xbea017c6190942 0x1cf434d82cd07ce 0xabc27385c30396)) (q (w 0x13ac28e86bf0356 0xc04379878f0666 0xbc05a854f0a9a 0x128437085bd03a6) (w 0x186424e846708d2 0x1e0c312402f8c82 0x18642de81d30942 0xd743c340b58c82)))))) (q (q (q (q (q (w 0x2d419981ab09ce 0x12842de81d3005e 0x190430c849d08d2 0x8640908548805f) (w 0x1a6c00085c30b62 0x62c0e580f50e02 0xa9427382db030a 0x10a43c185c1079e)) (q (w 0x16b4158842d0ad6 0x113c2348467005e 0x1b8424e84a10b8e 0x1864246864108ea) (w 0x12cc2dc859d0b7e 0x1222017c5bd03a6 0x83410486630666 0x407b8592816b))) (q (q (w 0x200c215858d039e 0x16f40e98641079e 0x1334057866481eb 0x170c1c5843d0ac2) (w 0x1bcc2e384c503be 0x1904227846708b6 0x3de2de81d30c32 0x43aa874d035d)) (q (w 0x126c1998489049e 0x2d4138821301ee 0x64c215818d0226 0x1fd42e082830b62) (w 0x165c32085bd03a6 0x3de30c802f0512 0x122412480f10b25 0x19042de849b0666)))) (q (q (q (w 0x186401782890b2e 0x82078c0f70b5a 0xe2c1d2853f0a3a 0x131408d80530b86) (w 0x1bcc2e3867b0b1a 0x3c4233845b0902 0x17041da80f70b5a 0x64c14187f50856)) (q (w 0xc042de81d3031a 0x190430c802f016a 0x8407a84e68043 0xbc30c8641016a) (w 0x139c31286628043 0x10a43c18293079e 0x16f40e9802f0042 0x126a010c6190c82))) (q (q (w 0x175c3c186190c4a 0x190401084b7096a 0x163c0798598805f 0xb7c1528125082a) (w 0xf3c017846908ce 0x186432084290f06 0x8425b84b50bae 0x1f9c05a849c805f)) (q (w 0x14e01786190c82 0x10ac0e780010105 0x12d42eb83cf1006 0x1bcc0764083896e) (w 0xbc25a85d708ce 0x8425b86410c32 0x12741448046805f 0x14c04182df005e))))) (q (q (q (q (w 0x18643208021096e 0x2c440082de8043 0x1044207847b0df2 0x842de84b50bae) (w 0x102017c6410c32 0x14e01786410496 0x14c24486f90071 0x74c20786410fce)) (q (w 0xbc25b86190042 0xbc04f80408073 0x20e37c80b080a7 0x139c04180530b25) (w 0x12dc208840f0072 0x1864010802f03a6 0x37c2cb40218c82 0x2c003841a805f))) (q (q (w 0x72c3b98754800f 0x93412587dc8073 0x2c6142804680a7 0x16f205ac07b0b3d) (w 0x1ae206fc04101ce 0x4ac3c240e783b2 0x1f72079c24701e3 0x26416c40f582e2)) (q (w 0x48601086a281ef 0x6ae10682030895 0x122a0cbc171032d 0x16ea0e9c22b0e1a) (w 0x842fe420d8aa6 0x86604480c88427 0x8ce1fb84a70d51 0x113211cc3070245)))) (q (q (q (w 0x7ac00e826b06c2 0x6640ca84828507 0x6c40a181ae8527 0xabe01084ce8287) (w 0x14d2158c1790cc1 0x1de432242b784e6 0x6d402e81d6857b 0xdc12d42c38c7a)) (q (w 0x98a12dc225036a 0x73c3b042c583be 0x58c05784d2858f 0x124c1968456815f) (w 0x133c2ba8273056e 0x167c07785a282c7 0x1f540ac80f28597 0x88e11181e303de))) (q (q (w 0x6bc16ac1cb072d 0xe5a0d3c1e3034e 0x88c11281e304da 0x88e32485d283c7) (w 0x53e0a7809b02ed 0x1b7c02341e383c6 0x78c058869b029e 0x67c10540b18d36)) (q (w 0x5e41f640b18162 0x78e1ac8446829f 0x93a112c1e70551 0x117428986d706a6) (w 0x93e0898117024a 0x1f72136c30b05f9 0x5fa0a8c1510cb6 0x1de433e417f8486))))))) (q (q (q (q (q (w 0xaa609c855f0006 0xace15982b5083d 0xad61f8812b02cd 0x1c2058c0b10455) (w 0x6340a840198032 0x8a411687190cf2 0xd342f6407183de 0x8a609d82c082a3)) (q (w 0x2058c0b1044d 0xa1436d42c18f9a 0xbe046802e85b3 0x37a046c45b088d) (w 0x90405440df813e 0x53e149814e8153 0xd212dc26704b5 0x12bc05d40358536))) (q (q (w 0xa4e0bc81b08177 0xa214dc4ab056d 0x93c20c4029817a 0x1aa05ec7910d1a) (w 0x9dc1fc406b8186 0x93e3e581b08187 0x2da0b0c1610195 0x5c40a142b7850a)) (q (w 0x14004806085b7 0x176c2f3873e85c7 0x1fea173c5e10bae 0x104076800100be) (w 0x1b02007c555001e 0x5ca0ccc7ab0332 0x118c3cc42e98392 0xb560e782d485d7)))) (q (q (q (w 0xbb61f5813507e5 0x90405485fb0539 0xe3c35982ec8153 0x117c35b801485e3) (w 0xb0e0bd82c285eb 0xdb2078c1cf01e1 0x9438d42e585ca 0x842c1402580be)) (q (w 0xc0622d867e85ef 0x1b0a09ec2490279 0x82402d43038fb6 0x16e3d5862f0602) (w 0x8260f8807b0c45 0x2042c0850911 0x90427343018286 0xc260f98742860b))) (q (q (w 0xa9202dc19900b5 0x7ca15fc753057e 0x56c3dd412d825a 0x1db2115c22b045a) (w 0x4ec19a4005800a 0x26c002422d8ef2 0x5160a283ec800b 0x1ce03987b90ef9)) (q (w 0x13c0d687ef05f9 0x58e2b28162835b 0xf841ab81c1086a 0x15042a583f70efe) (w 0x9cc11984a3099a 0x58e0e0816285fb 0xbf421a837b0841 0x13243bf83e106ae))))) (q (q (q (q (w 0x128c26685410a96 0xb841398233065a 0x5920e0c3f70536 0x8d417081c10572) (w 0x13241c681230842 0xcb425185090a82 0xfdc14d82730466 0x3fc08083e082cb)) (q (w 0x5143e5848281ff 0xd341a0414582f2 0x19bc3a141c18556 0xa6e1258458846b) (w 0x9fa14cc2990bb1 0x64c3eb42b98672 0x1f342be84e685c3 0x6bc0d382c70396))) (q (q (w 0xb8413441a78272 0x9a609c81af0f9a 0x1f5c2c981c904dd 0x11442e480b10492) (w 0x764351855d087a 0x12340a2838904d2 0x69c09c81af0042 0xed428b426f82f2)) (q (w 0x6c18583b105f6 0x72431682cd0b1a 0x55c3dd81930e7a 0x6dc2fc804f0042) (w 0x69c2e28139035e 0xa14017419382f2 0x9bc3a8805d0b96 0x1dbc3d2825b053a)))) (q (q (q (w 0x7b40f782990326 0x167a017c1390bf2 0x9a403d825f007e 0x5e401786230e86) (w 0xde01b80b4805f 0x139c01fc2410139 0x4e40d786230e7a 0x191401d87cd0b36)) (q (w 0x2761da81ac80f7 0x18203dc07b0b3d 0x37205ac0090392 0x18403280dd818e) (w 0x1d405a84e70ce6 0xdc03d80090132 0x4e432281af0b36 0x5da004c6230f9a))) (q (w 0x240bd859f0132 0x5042e440098c46 0x164c2dd83b50fb2 0x26c33e83b10766) (w 0x24001801f002e 0x8431187cd045e 0x4c02f0272 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(2,8929061901823173140615),(3,810744151738220686),(4,8671010146774672597056),(5,98967590600843),(6,98967590600851),(7,102816283992161),(9,98967926169768),(10,9187577560622870315190),(12,1094477526070321287),(14,133605830926517),(16,129),(17,1085496717980590253),(18,53199193202678539496857735),(20,8892118859784725340299),(21,1022385842474016810),(22,828762948696744074),(23,8671010148974031396928),(25,9335147007963584495797),(26,2332724718724998253256490438705158),(27,698140964967989312),(28,1085495065290580110),(30,96768768565387),(31,833266548525424779),(32,1245281),(35,156),(41,1121498023584948377),(42,524335),(44,9003105606937009897652),(45,1139547611231650008),(49,1504258906229702670),(52,96766553849992),(53,102816284008587),(54,1278049),(55,576522881690107921),(56,1094477526070411414),(57,9187564043223227007144),(59,990895282651816076),(64,133605830647955),(65,1121528812057993369),(66,75264635376617605148655798),(67,63475173277808086433841299),(70,1139547611231699154),(71,1103514962096447634),(78,100953829130816940810248272),(80,15704342625),(81,108203325485551235583762519),(82,6789108968389319221384),(83,9298244509318174343337),(84,824258249356419210),(87,4611951758295139794958),(88,1121499123901980838),(91,8965964399368870273158),(93,4612231016111888146524),(94,5111783787710920992413176068178065),(97,114852675792886373519155245),(105,1121529912375025817),(108,1040455771018895529),(110,846761402542751884),(111,25),(112,563013732679901276),(113,129207784300683),(114,10201071633),(115,1396214296614469687),(116,297137347494716228791800496162),(118,144),(120,1085468677548400809),(121,1121496924341788841),(122,1058444880224018600),(123,8523238035800989048979),(124,98967590600801),(125,1917034),(127,199018853261347),(129,91819019944070),(130,94018043199622),(131,98416089710726),(132,124804368777350),(133,14905419600110310195234),(134,92918531571846),(135,95117554827398),(136,99515601338502),(140,1085496716571312273),(142,9298280541960329830545),(143,139103992946861),(144,416),(145,563012083009585200),(146,1121528812594897041),(148,10847144907794660253702),(150,601695382979488905655938588810),(152,100616656593031),(154,130304208887976),(158,1121523313090437255),(159,1135039063197065312),(161,8486322025807343861928),(162,9298240006267967332527),(165,1040455770817527976),(167,1058470169796796589),(168,113643491678320666228826199),(169,74962256293718160435437736),(170,102262702284858),(174,8929061902373466005673),(176,76170444040882567483965588),(177,1427417853830152761565665606005765183031877666),(178,11693407058576445147532184591507060052734196973602),(179,8633913992795529773222),(180,136351924822074),(181,1085468127255666827),(185,1058442681200550027),(186,16107044961),(187,152),(190,1540279456911474743),(191,9187573055923462529205),(192,71031291808897980798419078),(193,1053944578930204810),(195,15435874401),(196,80273610948705),(200,55616823408919120069157009),(203,1058470169931014317),(204,1139547611231649965),(206,71333523232276441975726225),(208,133605830877331),(209,3288653839),(210,2031736),(212,9150670557278186627245),(213,133604757184693),(220,2064508),(221,115459056443467),(222,1085494517279613073),(223,2434136759790973803798492227059736),(224,12618117938603604238358),(225,93696068076206599713513494),(226,2271877479334687806636249575604240),(227,6457018031068129837153),(233,9187523493234663153830),(234,8965964399368870363290),(240,6442901527),(241,134156727894237),(244,846779546430816403),(249,1094477525801844870),(250,1657386792259428400),(251,1089971177462849682),(252,1089973376486105234),(260,8966158051953823932563),(261,174),(262,86),(263,1523770),(264,73751411801025943633633433),(265,428),(266,1040428282691068039),(268,8117274542246364078220),(269,11437499272096421175318),(272,11879702701),(273,1053968764360220768),(274,1094475326912929942),(276,1040455772226838663),(277,8597025012095827361942),(278,9150666051479267565703),(280,1121523314097250473),(281,563013732679901244),(282,71031291772857638706036870),(284,563012083009724464),(286,1966192),(295,76171182131347187582713998),(296,136351858450599),(298,1884262),(299,1245248),(300,11879702697),(304,576493741612023834),(305,576493191252230170),(310,1504264402646474766),(314,1504317184104259671),(316,8929264559408224190609),(317,1099011913835569335),(319,71636972226331059042861204),(321,133605830910133),(325,8929061901823307538601),(326,76170997447705630625464474),(327,136351858401432),(329,1058448728581857422),(330,1121528813870252205),(332,1982578),(333,1121523864255766681),(334,828762946549137542),(335,14794739153262386675778),(336,842269349196734603),(337,1040455772025577647),(340,8523413677836462317741),(343,413),(344,9335137998015013806255),(345,13577380161132188737607),(346,70729023460508926341406892),(347,9335146978822566682758),(348,606662256222175263997708968090),(349,122408351372412926619615298),(350,8523413676186657964167),(351,1094503917571219660),(352,1040432681274720409),(353,72544219934816898037104779),(354,4722884429266077171738),(356,828762947287474310),(357,9799024774),(362,1085466478256726191),(364,139100771729565),(365,71032878224385271357874344),(367,98967590600800),(369,9866182799),(370,269901155251897008759276847132),(371,113648177709826068980858976),(372,1058442131310518411),(373,1139544311152943261),(374,1058470170803470504),(375,75264524642100620440240272),(376,75264598447103409489789108),(377,9187320821354014654617),(378,1121529913650462901),(379,424),(380,1504313883556061254),(384,8486322025807008301209),(385,6899906538517992513686),(386,6826119560573618430016),(388,73450914353572713774268550),(394,8744810635517526139046),(398,1522279351851835410),(408,9298276039463032750258),(437,6863017558368784269427),(439,139104530301141),(442,14832697501),(444,139103053611165),(454,11806479192865622130736),(456,15705358563),(457,16242229475),(458,16242262243),(459,98968060395688),(462,1693423836756484184),(475,13872496542763753201720),(478,1139539910891790493),(490,9150670557827942449320),(491,9150666051479267508390),(504,810744701695393960),(509,109414243783225349371682914),(518,792729753094414482),(522,139101979648157),(531,96768768532615),(554,14020088512500382261301),(560,14020088512500852293692),(565,1121531011081502901),(566,127008760971407),(567,13356005721448725102666),(593,3539072),(604,14351864145614343323654),(605,8633913992245169733770),(606,14499438098204019736582),(608,1058442130236776587),(611,3449143),(613,3514655),(614,3547451),(615,3383424),(616,130304678666394),(618,9187573042176412975271),(621,70370489188366),(625,3285287),(627,98967590600768),(632,316949224343213723158590046230),(633,70729023428980979902242951),(634,3416379),(637,3547447),(642,842269899086766219),(644,3547457),(648,563012083009732650),(650,15052993570294320398402),(652,13909353994966253887562),(653,2744448),(654,3514703),(657,824256600088977543),(658,3449175),(660,3514711),(662,1044962122311065775),(669,3449191),(675,3416427),(677,3481963),(680,13577366650333239771233),(682,102816283992218),(685,563012083009781840),(686,3416435),(687,127008760971398),(697,1932092624492707862),(699,1094503917638443174),(701,576527280542253112),(703,576509136654090295),(704,3440768),(705,3473536),(719,80273610948672),(725,132506923409578),(753,1396207697397170198),(755,1117019159009239136),(756,3449209),(758,13872496542763753201752),(761,4722884455657577693222),(762,576527279736946744),(765,828762948495417479),(766,3506304),(767,1094503917570801798),(768,576491542320398358),(769,1121523314298642585),(772,576519582752784426),(777,3481935),(778,93693927983656080322551830),(779,851266649558089786),(781,134702188298408),(782,1040432131049119914),(784,792729753295634571),(785,1040432131183337622),(787,3416445),(788,136351656443961),(789,14315123807345938333762),(793,1058448728581857446),(795,1094504467595583658),(796,3383631),(797,1139547611231748312),(798,96768768655499),(801,1044962120432017583),(802,1040432130981970062),(803,13208413754460270542886),(805,923324245609709708),(813,102816753819802),(822,14020088508102268911676),(827,1094477526070509718),(828,1094477526070542490),(832,1094498968359362743),(835,127007620407462),(836,1099011915513651410),(839,132502963167313),(846,70373710807054),(847,1139539913509036205),(848,61057026490673648194666635),(850,134702725243034),(851,842269899086971035),(853,576517383058546710),(855,1540287703315832914),(857,1121523315976634537),(859,1121529913046130869),(860,1396163716999209010),(861,72846414752945283790135462),(866,76171477315286115515269330),(869,12322934004627232448586),(874,132506923581645),(875,1121530463808970936),(878,8929066404872709161106),(881,1103452285570842680),(886,8929061901822569136274),(889,132505379938449),(890,8929066404873044705419),(891,127558852821209),(892,136903761952921),(898,1121529912375042229),(899,842273747780214938),(900,1139539913106366621),(906,1058470170803527855),(913,9298280541963685331113),(918,1121529913046376658),(919,133604757094517),(921,1121523315305160857),(926,129206173704365),(929,1058448728716075162),(930,1094503917571096746),(931,15089733922307694616582),(940,1085463728604979342),(942,1040455770549117063),(943,1040432681274704047),(944,1040428282691272873),(945,846779546028318867),(949,8966135548799832473746),(951,1040432681274695830),(952,788210208669253766),(956,127008760782983),(959,11585118260682304167978),(962,828762948562706598),(966,1053944579802652841),(970,1139544862318485692),(971,8744810635517526138919),(974,75264155684704996470218931),(976,6936818041062713122950),(977,9187397382547679944840),(979,601694174053664785228046057536),(980,1040432130981437511),(983,4722884429816101527578),(988,124806650757288),(989,842273747646120104),(991,1932092074401251350),(993,8670811983992216232071),(996,15200693639618629533744),(998,1040432681274720431),(1001,1612345298024849446),(1004,1121521114201645228),(1005,824254950418882710),(1006,98967590625448),(1009,1396163716999208998),(1019,96218610016391),(1021,842269349196734606),(1022,792729753094332555),(1023,824254950418817166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082322,get4 s2082322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x109203dc51b04d9 0x160c2ab8613013a 0x16340db830b099e 0x139c2e286450392) (w 0x840f282d50026 0x16a4017828b0012 0x2bc0638596813b 0x13c01b80310b96)) (q (w 0x5ec16186450f2a 0x45c10182050122 0x23c0fc86ed020e 0x16c409c828b013a) (w 0x164c002800903b2 0xbe2d4802f01be 0x6bc100824501e9 0x37c2c9802f0ebe))) (q (q (w 0xbe2d480090272 0x6bc3ae815b0f4d 0x18da018c1390ebe 0x56400984e7032a) (w 0x15dc1c781e70062 0x16a401780090272 0xbe09c855e8013 0x241ca87790b52)) (q (w 0x12ec001855e806f 0x241ca8139006e 0x36421340038b52 0x99c3dd822b0f42) (w 0x4e4001816d04ca 0x16a400483950a5a 0x43c04c828e8007 0x7c01740378306)))) (q (q (q (w 0xe5400182a30c46 0x157a001c5a90012 0xc0048395057a 0xd02001c5a90272) (w 0xfc005401f8f52 0x5c030863d0396 0xd241678514802f 0x17d43048747069e)) (q (w 0xe2400885bb04c6 0x6bc018815f0f4e 0x16c40ec820105aa 0x56c00b86770c46) (w 0x16e42ce8021076a 0xc00485c30b7e 0x8bc2e485a90272 0x5e12080e48023))) (q (q (w 0x5ac31e81cb0016 0x44321801b00c2 0x462c685a90272 0x1f343af81e705a9) (w 0x72c34382ee8037 0x5fc1238073052a 0x16a409c801b0022 0x12742e540118006)) (q (w 0xad4220818d0a22 0x643118389062a 0x57c2cf84270eba 0x16a409c81af0c7a) (w 0x171400180090b86 0x841da806e805f 0x1ea018c58d0b8a 0x6dc0188643054e))))) (q (q (q (q (w 0x442e285a90042 0x640c140318b1a 0x18f4017859f022e 0xb8c0048031035e) (w 0x442d481390006 0xa9c010807a8023 0x17140eb81590c86 0x6cc322818b0b1a)) (q (w 0x662d481390022 0x6c0e7801709cd 0x19140d9818b0032 0xc2d481390022) (w 0x55c18240118b1a 0x44028858c802f 0x17d4294801e8023 0x17242dd83510bfa))) (q (q (w 0x8bc00b82430b26 0x79c31187cd0122 0x840e481cd09ce 0x5e00880030b52) (w 0x6601b865b04a5 0x1f640c6818f01b9 0x24104875f0032 0x157c31180750132)) (q (w 0x18f4001859f03e2 0x5c10a8139035e 0x1b8a00cc5a90022 0x1e342e4827b06a2) (w 0x16ec2c98019048e 0x7c4311807f0132 0x18f410a822f0b3e 0xc00880170ebe)))) (q (q (q (w 0x842d481390012 0x2622682988007 0x4618b83890872 0x8fa00bc3170ae5) (w 0x178c1d9401989fe 0xbe1988298803f 0x1aaa018c0850531 0x6ec237403f8042)) (q (w 0x73427340518cda 0x1ce0e8811880df 0x4b2037c06f01d9 0x1bc07684e70a0a) (w 0x940f9406f83d6 0x3b403682a10392 0x1be077806f04ae 0x3bc037800104ad))) (q (q (w 0x8cc03f872e80df 0x17142cf8271014a 0x1fdc08e8505016e 0x139c12681cd004e) (w 0x3c07780fb0b96 0x3e03780ed00da 0x117c036827d0421 0x5dc037800f0496)) (q (w 0xd7c021400f8416 0xb40b7805d007a 0x1ff40c44043889a 0x12402181f10f4e) (w 0x9242fd82b501e6 0xc1c886b700da 0x7242734043833e 0xe4435b8043039a)))))) (q (q (q (q (q (w 0x67c00780ef0006 0x10e07680410416 0x1b60e481cd01f1 0x17141fb84cf0f91) (w 0x8407780fb0b96 0x92c22f8487076a 0x3b40db81d100da 0x139a020c20b0082)) (q (w 0x1be22f845d024a 0x21418b8345067d 0x14940378075888e 0x2f439183910b02) (w 0x185406d406f8042 0x6c40d7804f0236 0xacc074407b82be 0x156c2bf814d0742))) (q (q (w 0x3841bf837d0246 0xe2403a844f0186 0x131c03d877f0a22 0x14a427a86270aae) (w 0x48426785810996 0x1bc2e285fd07ee 0x16742e585b1012e 0x10407780fb0b5a)) (q (w 0x10c007820d08ea 0x3e010820b01da 0x1a22020c27d0f71 0x3c2021c6c508ca) (w 0x174350406f848a 0x1fe1c782f480eb 0xa62042c1e70531 0x118c14c408f88be)))) (q (q (q (w 0x2962238298813b 0xa62057c44b0531 0x7cc14c40b5871e 0x36621983948187) (w 0xa5a06dc4450531 0x10cc0fb40dd8042 0x38622d829881bf 0xa62072c02108f9)) (q (w 0x8424b40e98642 0x3d6010842081e3 0x125207cc0210925 0x7bc14c41198042) (w 0x48e22e8298823b 0xa62092c1f10531 0x10cc1c9412d89aa 0x55e34082988283))) (q (q (w 0x15fa0acc0210c01 0x842bd415b8042 0x5be01084a282d7 0xa620bfc0210b01) (w 0x1c1414c418386de 0x5600a82988317 0x17ca0c6c4330de9 0x1dac14c418f8042)) (q (w 0x69e010869c8327 0xa620d6c6b70531 0x841ce41bb8e8a 0x7960108260839f) (w 0xa6202cc0590531 0x843d7401d803a 0xce019829883cf 0x5720f5c6890531))))) (q (q (q (q (w 0x68414c415d8866 0x20604082988343 0xa6205bc0b70531 0x19e414c41d583aa) (w 0x7be219828a83db 0xa62046c08d0531 0x10cc13c41f18c76 0x7de141829883e7)) (q (w 0x13c20fcc0210589 0x6ac14c42018042 0x80e01084da8357 0xa6205ec0bd0531) (w 0x1c414c41e383c6 0x82621986dc80e3 0xa62105c72d0531 0xadc14c41998332))) (q (q (w 0x8ae17882988423 0xa62121c2eb0531 0x840b24253857e 0x16219800482cb) (w 0xa6202dc05b0531 0x840b142578612 0x6e00d82988043 0xa620b1c5ff0531)) (q (w 0x89414c40d381a6 0x3e0078298844b 0xa62021c0430531 0x82412b407f80fe) (w 0x724005420982f2 0x3642af400b839a 0xabc283425b82f6 0x118417280f884bf)))) (q (q (q (w 0x3bc2d640f988a2 0x97c06e42618b5e 0x98e0ec80ae84bf 0x292132c0b503c5) (w 0x155c07a4267862e 0x4ec1c483fa81eb 0x552134c05f045a 0xff407841558436)) (q (w 0x7c61e481f081e3 0x37a131c44f04c5 0x9ac065820500f2 0x11b40b880d881bf) (w 0x4e41f881b3035e 0x96c3b84205848a 0xe02a800284b7 0x6cc0bc80d908d9))) (q (q (w 0xd9c0b04055835e 0x9b63df821282c3 0x9c414880e704d5 0x6760e4819c81cf) (w 0x2e407481ab0195 0x173407785b88357 0x604060810284d7 0x7a209bc13701c6)) (q (w 0xa043b1418184fa 0x7520c0c18109ce 0x1bcc21640418082 0x9be08982da83d3) (w 0x9e605a86f70d65 0x91c09981d30761 0x2740f541338796 0x88413740438086))))))) (q (q (q (q (q (q (w 0x4043e985a483a7 0x74c00740fd81fa 0xd6404641018002 0x74c1c8810100b6) (w 0x4b202dc3450002 0x13c1f881b3049a 0x3b40c3806300da 0x16c17b86130702)) (q (w 0xd1400080d3041a 0xfb413f804680b7 0x43c0b8819700f2 0xa9400482290c36) (w 0xd6c1af83630246 0x8ac00a80e305a6 0x1a7c1274015816a 0x294004861b02e2))) (q (q (w 0xf5c030810301d2 0x18605a822d01c6 0x40ae81ef0409 0xf8c2ef4079822a) (w 0xd9c1b282cd07d2 0xbdc2ba854b0232 0x2360af8389055e 0x4060c782170685)) (q (w 0x18aa091c26b053d 0x9ac25c412d84d6 0x74e13584bc8367 0xaea0f5c26b0e8d) (w 0x9ac0b241ef84d6 0x3e613580f882cb 0x5ae0b5826302b1 0x212102c4f302cd)))) (q (q (q (w 0xb0404c801304b6 0x4cc09e876f0ebe 0x412486450272 0x4b60d9812c8027) (w 0x39611b81c301c9 0x99a099c05f0eb1 0x6ce2f686af089e 0x5ec39e807503ad)) (q (w 0x70e0e885c480eb 0x3420e3c05f038d 0xbb2068c0490512 0xd340ad41d78f72) (w 0x984114c2ab042f 0x86c148825c8457 0x5fc0b784c7099a 0xaac0d3423783be))) (q (q (w 0x9c04587dc834f 0xf403481b10192 0x11c076804500ba 0x224068800c807b) (w 0x11618b8008801b 0xba034c1ef0215 0x31a064c109020e 0x48a063c08b04fa)) (q (w 0x6fc27f827701e2 0x7fc08c40d1847e 0x1222068c0d103fa 0x42078c65b0d4a) (w 0x5c0b5401183b2 0xa040ea40178426 0x39419f40418082 0x3962f484c70a4a))))) (q (q (q (q (w 0x9e2085c79d0549 0x42c00a41238796 0xd7c129820b0012 0x48c05a82ed05a6) (w 0xe24008801e802b 0x7e07882de8023 0x74c02b80b30405 0x87c11d812909c2)) (q (w 0x5bc27d81df0436 0x4ec0c0810280af 0xed40fa40b3825e 0x1541d881b70386) (w 0x83c05f818d0166 0xa9c156831b00ae 0x16b404b815b02fa 0xd34077859d0006))) (q (q (w 0xe7c0bb8001033e 0xabc2ab80ed008e 0x15e10682130a52 0x157c05484c101b1) (w 0x7cc03c800505be 0x1e60bb80010272 0x2c04d81090abd 0x15418180f70e0e)) (q (w 0x4e40f98079017e 0x3e203cc1770002 0xb6405f81b901ce 0x7640b4834f0692) (w 0x25c0ac821b01ca 0x174403c82610c52 0x31407680570b7a 0xabc2ba817f008e)))) (q (q (q (w 0x694106816f09f6 0xc077807880af 0x139c23481b88007 0xdf4399848901a2) (w 0x27c1a283470696 0x167423a820d02ee 0x6203cc22f0b7e 0x4a421e84e303fe)) (q (w 0x5f415382ad0022 0x5240f9807902b6 0x77c10d821f0236 0xe7c0cf8177013e) (w 0x84c29482af0aea 0x5bc27d81210aba 0x3bc106809708ea 0x154179806c8023))) (q (q (w 0x83c05f818d0166 0x5dc00080ef0022 0x3b4001826100ae 0x22c3254011808e) (w 0x19c03282df0f46 0x6d41108259015a 0x57c03d811b03ce 0x86c11b821f0522)) (q (w 0x132c0bb800103be 0x25c0b784fb0426 0x13440ce4019841a 0x5dc399801e80ab) (w 0x31c11882de803f 0x1be40ad804b054e 0x2fc02a801f068a 0x442de8019041e)))))) (q (q (q (q (q (w 0x5dc000800304c2 0x15c0768047041a 0x1f412881908007 0x1d0c14682090286) (w 0x18cc353805f026e 0x5dc0bc82b10526 0x460d481d101c6 0x5dc054806f07e1)) (q (w 0x8d2025c0e3003f 0x4dc18183630f86 0x38c0bb814f0e2a 0x744011804a80af) (w 0x12241e6846a8097 0xc041f880530536 0x5dc00080830df2 0x5dc122815c80a7))) (q (q (w 0x18c34783a680cb 0xed401c40678556 0xaac03383a7009e 0x81c1b540398396) (w 0x13e1248227090e 0xe8c2ed811b076a 0x5dc15580a3031e 0x92405840678b9e)) (q (w 0x28c0c785db0236 0xbe417640798556 0x2a4155817500ca 0x3b4071804b00ae) (w 0x5040bb8001030e 0x1aea025c20d0006 0x13c0d2407d83a2 0x403e81750146)))) (q (q (q (w 0x63c08d80ed02ee 0xc0c3820d0556 0x9143c2404f8142 0x1c1c02a806d09ce) (w 0x46c02780bf01de 0xaac1d1818f076a 0x61c02380ed0716 0x83400181770002)) (q (w 0x147429d804b0142 0x1da025c21302fe 0xb2c1ad81970092 0x1403282ed05be) (w 0x407180570152 0x12c001814102ee 0x175a002c0ed008e 0x5dc000806700fa))) (q (q (w 0x74400f404f8baa 0x2fc11e80550052 0x46c1da804f00f2 0x4155818f0746) (w 0x3b42ea820d02ee 0x1411185d3008e 0xc0bf853b0096 0x14c10b81a4800b)) (q (w 0x401181d10daa 0x14130814102ee 0x61c10682ab01da 0x3540fc404b8006) (w 0x13c38a820e809f 0xb3403183f302be 0x12c0ba86cb060e 0x8340a081770002))))) (q (q (q (q (w 0x84c28e800504c2 0x10ba025c003030e 0x13e0e8875904ea 0xb4401a8101087d) (w 0x5d436583b9059e 0x49c1cc83b5009e 0xaac0c783a30236 0x8340bb800101fa)) (q (w 0x14a428e800504c2 0x14ec090855d0426 0x61c1c580ed02fe 0xd602580a10006) (w 0x694008862902a9 0x8c36a81d100a6 0x3b40a081770002 0x141308097007e))) (q (q (w 0x83400180350ba6 0x64314821a8023 0x11c0b784fb0b7a 0x83401a809701da) (w 0x51200cc00504c2 0x5dc0008011077a 0x4602380030282 0x6e430b837701bd)) (q (w 0xed402785d700a2 0x88c0c783a30236 0x2fc00880e70baa 0x9b418b8019041e) (w 0x16f40bb80010556 0x147415785750ba6 0x13ec09085470426 0xc0bf853b02de)))) (q (q (q (w 0xd404b80ed008e 0xe0028261041a 0x4e41208085044d 0x1b5a002c00302ee) (w 0xc0bb824b011e 0x6603781768023 0xa1c04e82650065 0x7c2011c0030486)) (q (w 0x66420a83790df2 0x9ba019c00302ee 0x78c24f40358392 0x12e001801d013a) (w 0x7da027c1d103d1 0x10600181150082 0x41411681d10eb9 0x38c1af80e90376))) (q (q (w 0x400180b50086 0x494311405182ee 0x187401bc10f006e 0x74409982b50c7a) (w 0x6e09c80030036 0x1e1430e8215006d 0x54c3dc81c90c7a 0x6e00181390036)) (q (w 0x104401bc183009d 0x13e0bb80010006 0x1d7a029c7b90295 0x13c05e40558492) (w 0x40e480550006 0x58c0b3404f82ee 0x44c09781cd0fee 0x1560bb80010006)))))))) (q (q (q (q (q (q (w 0x18406786d50099 0x74071836106b2 0xc05a804300a2 0x5dc04581170002) (w 0x10e1bb8242803b 0xdd410281ab0221 0x3b401481bd03a2 0x4023808b022e)) (q (w 0x622026c00302ee 0xd9c134803d0356 0x8e405d83f7036e 0x3b40d280a102ea) (w 0x8c0dc81210a8e 0x45c001801d009a 0x11c0bb808b0002 0x44011800e807b))) (q (q (w 0xc023803d00fe 0xe3401181b8807b 0x46c0b381b703a2 0x3b428484fb0fc6) (w 0x11c314801d02de 0x16bc2da85bd022e 0x5dc0008005007a 0x8407a4005841a)) (q (w 0x4fc15783b50372 0x92c24380230bae 0x11d403f808f0022 0x16842e885b5000a) (w 0xc0fd803d0b7a 0x11ca002c04702ee 0xfb41b1835b0572 0xaa402c81970d3e)))) (q (q (q (w 0xc05a82ed02e2 0x4602981770002 0x5dc000801b01d9 0x6e02380050022) (w 0x5dc006840d0199 0x66c07684a1026a 0xddc14484a1032a 0x862006c1770002)) (q (w 0x6f40c483750172 0x3b401280490052 0x11c0bb80010396 0x3fc22a8068803b) (w 0xfdc0e7814d0776 0xd3405d85510472 0x83c0d280a102ea 0x155c2b485750a8e))) (q (q (w 0x6e400e82af0242 0x14c0c2820d001a 0x7602380050022 0x942af802b0389) (w 0x1ec08d814703b6 0xe34076822101d6 0x6e40f087e30d72 0x6c00685af0c52)) (q (w 0x5bc265850909f6 0x16842e885b50426 0x4400e85d50b7a 0x8340bb8001033e) (w 0x140298185008e 0xb2401d8364801b 0xdd4092810701b6 0x180c15480130582))))) (q (q (q (q (w 0x40018249027a 0x54007401182ee 0xc01981770002 0x340028053008e) (w 0x1dfc01081648027 0x13c03d85d7027e 0x13ec26680ed0442 0x25c109816f0996)) (q (w 0x17442da85d50b5e 0x6e400985bd0b42 0x11d400a80110066 0xc0028053001a) (w 0x11c10681770002 0x361bb849a800b 0x16002805501d9 0xe5c0eb835f0011))) (q (q (w 0x1c24008c0030f72 0xc02383770486 0x5cc08281ae8027 0x3b40bb8001039a) (w 0x1f6c098812b0132 0x5dc0008013002b 0x7440b9801e8027 0x1d40b9401b8352)) (q (w 0x2a42fd82c905ae 0x760bb80010482 0x49404c80b9010d 0xba401280c901d2) (w 0x6c00e80110392 0x5dc000804701da 0x540018013000a 0x982009c1770002)))) (q (q (q (w 0x100c01b4015812e 0x6e0bb80010006 0x5dc000811f04dd 0x440218046803b) (w 0x14009801d0006 0x12641f28058803b 0x14640a8401f8006 0x8f410681a504aa)) (q (w 0x113c166801b000a 0x3a41b2801f001a 0x43405c80890196 0x1fdc00181cd02e6) (w 0xddc0bb800101da 0x11c009801d022a 0x3740d182fe8043 0xaac10085090c72))) (q (q (w 0x179c2b78569002a 0x174c2ed85af0c52 0x113c01082e70b7a 0x9c4166801f001a) (w 0x2e404480cb06ca 0x434074804706ee 0x7343fb8173047a 0x3b400d801d022a)) (q (w 0x1410681770002 0x952006c0030026 0x8340d282610452 0x7aa00dc013000a) (w 0x87429081e5024e 0x6dc1a4831d00f6 0x9b40ee84cb09f6 0x84c0b7825f002e)))))) (q (q (q (q (q (w 0x9cc00a82ab02b2 0x174c2ed85af0c52 0x6c2de85a10b6a 0xc009800d0372) (w 0x1410681770002 0x121c2d583d2801b 0x23c1aa86f902f6 0xc08a818b0152)) (q (w 0x4e0bb82490002 0xba408781250059 0x5e0bb85fb0006 0x5c00881cd01e5) (w 0x5dc12480010026 0x46006800501da 0x1be4243807307a5 0x34c047824b06aa))) (q (q (w 0x4e0018177022a 0x95400bc05b007d 0x8340018177002a 0x6e008800d000a) (w 0x5cc16580890155 0x7343fb8027049a 0xd14009803505be 0x5401f804701da)) (q (w 0x34008801b0ba6 0x1410681770002 0xf543cb8038801b 0x4610681d1056a) (w 0x6cc0488175044a 0x71c1a681c10ffe 0x68410681770002 0x69407680030722)))) (q (q (q (w 0x84c294851d04aa 0x5fc29d82af0ad2 0x42009c005001a 0x2c3c240118032) (w 0x46c11785fb053a 0x442eb8647076e 0x240528085089e 0xe440d081770002)) (q (w 0x4610682ab0006 0x18c16882dd0259 0x2541a4834f034e 0x9b435780d70126) (w 0x4c2e88011062e 0x14a42b4853b01fa 0x84c157817f0a3a 0x69412a80fb0556))) (q (q (w 0x14006820d01da 0x9b40ec80448023 0xd3431481e102b2 0x98412a82ab02b6) (w 0x8340018011034a 0x46002800d0722 0x2c3ff8621000d 0x6842fd829d00ba)) (q (w 0x40018249035a 0x12c02c400782ee 0x462005c00301c2 0x113c040808902c2) (w 0xc5c06980310326 0x9cc0ad826d068a 0x6e400785bd03c2 0x15d400382610016))))) (q (q (q (q (w 0x83c12a82ab055e 0xe44008804701da 0x5dc1068005001a 0xd840f640058006) (w 0xc084810502ae 0x2640608070800f 0x4740358523000e 0x1e0bb80010006)) (q (w 0x17c35380c30aa9 0x5b415087fb0392 0x2e0bb80010006 0x9c422782330119) (w 0x3a405781b9014e 0x30c10880b701f6 0x18cc3b082cb0abe 0x4bc0e687f70a0a))) (q (q (w 0x104076800b00a6 0x140018047017e 0x832006c1770002 0x95400280070456) (w 0xe44017400f801a 0x1414061821104ae 0x3c16f81cd0fee 0x104076800b034a)) (q (w 0x140018047017e 0x3e00681770002 0x8341308097002d 0x5dc0028003000e) (w 0x1e007800d04aa 0x95c07483910011 0x1fdc28282cb0186 0x3400382df039a)))) (q (w 0x3b405f800b0082 0x40018005008e 0x2ee 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h95 h96 h97 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have good : Claims4 f s2082322 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1316 82),Z2779,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z449 65),Z1534,Z3112,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3591,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1072,(R u16 Z2453 16),Z3883,Z1072⟩⟩,⟨⟨(R u65 Z130 65),Z1369,(R Z2881 u55 55),(R u65 Z130 65)⟩,⟨Z594,(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),Z594⟩,⟨Z934,(R u109 Z2109 109),Z3706,Z934⟩,⟨Z1130,Z2597,(R Z3999 u112 112),Z1130⟩⟩,⟨⟨(R u65 Z239 65),Z1423,Z2947,(R u65 Z239 65)⟩,⟨(R u109 Z663 109),(R u98 Z1828 98),Z3325,(R u109 Z663 109)⟩,⟨Z966,(R (R Z2195 u47 47) u59 59),Z3799,Z966⟩,⟨Z1197,Z2673,(R Z4073 u96 96),Z1197⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1471 u31 31) u61 61),Z2997,(R (R Z348 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u34 Z1916 34),Z3500,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1025,(R u111 (R u109 Z2315 109) 111),Z3841,Z1025⟩,⟨Z1251,(R (R Z2722 u55 55) u61 61),Z4163,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),Z2787,(R u65 Z28 65)⟩,⟨Z486,Z1546,(R (R Z3120 u123 123) u128 128),Z486⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2020 39),Z3619,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1094 18),Z2488,Z3895,(R u18 Z1094 18)⟩⟩,⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R (R Z2906 u119 119) u128 128),Z185⟩,⟨(R Z616 u80 80),(R u39 Z1751 39),(R u63 Z3267 63),(R Z616 u80 80)⟩,⟨Z940,(R u34 Z2125 34),Z3722,Z940⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2620 u55 55) u59 59),(R Z4019 u96 96),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z287,Z1430,(R (R Z2960 u123 123) u125 125),Z287⟩,⟨(R Z719 u80 80),(R u98 Z1839 98),Z3335,(R Z719 u80 80)⟩,⟨(R u18 Z972 18),Z2226,Z3805,(R u18 Z972 18)⟩,⟨Z1211,Z2681,(R Z4077 u96 96),Z1211⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1495 u95 95) u125 125),Z3004,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z784 15) 16),(R u98 Z1936 98),Z3542,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1038,Z2341,Z3858,Z1038⟩,⟨Z1267,Z2745,Z1267,Z1267⟩⟩⟩,⟨⟨⟨Z88,Z1337,Z2794,Z88⟩,⟨Z512,(R u16 Z1618 16),(R Z3198 u61 61),Z512⟩,⟨(R u82 Z903 82),Z2056,Z3637,(R u82 Z903 82)⟩,⟨(R u82 Z1109 82),(R (R Z2537 u97 97) u114 114),Z3918,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1395,(R Z2911 u128 128),(R u65 Z221 65)⟩,⟨(R u15 Z630 15),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u63 Z3271 63),(R u15 Z630 15)⟩,⟨Z951,(R u98 Z2151 98),Z3758,Z951⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R Z4050 u96 96),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z1442 u96 96),Z2966,(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z723 u80 80),(R u39 Z1868 39),Z3445,(R Z723 u80 80)⟩,⟨(R u82 Z998 82),Z2233,Z3816,(R u82 Z998 82)⟩,⟨Z1218,Z2693,(R Z4133 u112 112),Z1218⟩⟩,⟨⟨(R u1 Z423 1),Z1500,(R Z3016 u114 114),(R u1 Z423 1)⟩,⟨(R u16 Z790 16),(R u98 Z1948 98),Z3572,(R u16 Z790 16)⟩,⟨Z1053,(R u109 Z2362 109),Z3866,Z1053⟩,⟨Z1277,(R Z2751 u125 125),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),(R Z2804 u114 114),(R u65 Z126 65)⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z3221,Z541⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2067,Z3683,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2557 18) 34),(R Z3952 u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1402,Z2932,(R u65 Z232 65)⟩,⟨(R u109 Z651 109),(R u34 Z1811 34),Z3317,(R u109 Z651 109)⟩,⟨Z961,(R u98 Z2163 98),Z3774,Z961⟩,⟨Z1184,Z2653,(R Z4065 u96 96),Z1184⟩⟩,⟨⟨(R u15 Z317 15),Z1455,Z2991,(R u15 Z317 15)⟩,⟨(R u15 Z735 15),(R (R Z1901 u97 97) u103 103),Z3488,(R u15 Z735 15)⟩,⟨(R u82 Z1009 82),(R u111 (R u109 Z2303 109) 111),Z3829,(R u82 Z1009 82)⟩,⟨Z1235,Z2700,(R Z4138 u112 112),Z1235⟩⟩,⟨⟨(R u65 Z440 65),Z1510,(R Z3092 u59 59),(R u65 Z440 65)⟩,⟨(R u16 Z796 16),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3578,(R u16 Z796 16)⟩,⟨Z1064,Z2374,Z3875,Z1064⟩,⟨Z1286,Z2762,Z1286,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),Z2781,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z1535,Z3117,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2013 39),Z3596,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1074,(R u16 Z2454 16),Z3884,Z1074⟩⟩,⟨⟨Z139,Z1370,(R Z2883 u55 55),Z139⟩,⟨Z595,(R u98 Z1739 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z595⟩,⟨Z935,(R (R Z2114 u97 97) u107 107),Z3716,Z935⟩,⟨Z1135,(R (R Z2615 u55 55) u59 59),(R Z4000 u112 112),Z1135⟩⟩,⟨⟨Z244,Z1424,Z2948,Z244⟩,⟨(R u109 Z664 109),(R u98 Z1829 98),Z3327,(R u109 Z664 109)⟩,⟨Z967,(R (R Z2196 u47 47) u59 59),Z3800,Z967⟩,⟨Z1200,Z2678,(R Z4074 u96 96),Z1200⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1473 u31 31) u61 61),Z2998,(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z781 15) 16),(R u34 Z1917 34),Z3503,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1027,(R u111 (R u109 Z2317 109) 111),Z3848,Z1027⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),Z4167,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),Z2788,(R u65 Z29 65)⟩,⟨Z497,(R Z1548 u96 96),(R (R Z3122 u123 123) u128 128),Z497⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2021 39),Z3620,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),Z2499,Z3896,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,(R (R Z1392 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),Z194⟩,⟨(R Z617 u80 80),(R u39 Z1763 39),(R u63 Z3268 63),(R Z617 u80 80)⟩,⟨Z948,(R u34 Z2128 34),Z3724,Z948⟩,⟨(R (R Z1155 u31 31) u55 55),Z2624,(R Z4025 u112 112),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z288,Z1436,(R (R Z2961 u123 123) u125 125),Z288⟩,⟨(R Z720 u80 80),(R u98 Z1841 98),Z3337,(R Z720 u80 80)⟩,⟨(R u18 Z974 18),Z2228,Z3806,(R u18 Z974 18)⟩,⟨Z1212,Z2682,(R Z4078 u96 96),Z1212⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1496 u95 95) u125 125),Z3007,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u98 Z1937 98),Z3543,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1039,Z2343,Z3860,Z1039⟩,⟨Z1268,(R (R Z2747 u119 119) u125 125),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1341,Z2795,(R u65 Z117 65)⟩,⟨(R u15 Z525 15),(R u16 Z1620 16),(R Z3199 u61 61),(R u15 Z525 15)⟩,⟨(R u82 Z906 82),(R (R Z2058 u103 103) u112 112),Z3639,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R (R Z2538 u97 97) u114 114),(R Z3925 u96 96),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1397,Z2912,(R u65 Z225 65)⟩,⟨(R u15 Z632 15),(R u34 Z1800 34),(R u63 Z3272 63),(R u15 Z632 15)⟩,⟨Z952,(R u98 Z2154 98),Z3762,Z952⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z4054 u107 107),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1446 u96 96),Z2969,(R u39 Z310 39)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u109 Z1886 109),Z3462,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u82 Z999 82),Z2265,Z3817,(R u82 Z999 82)⟩,⟨Z1224,(R Z2696 u114 114),(R Z4135 u112 112),Z1224⟩⟩,⟨⟨(R u1 Z424 1),Z1504,(R Z3017 u114 114),(R u1 Z424 1)⟩,⟨(R u16 Z791 16),(R u98 Z1949 98),Z3574,(R u16 Z791 16)⟩,⟨Z1057,(R u109 Z2363 109),Z3868,Z1057⟩,⟨Z1280,(R (R Z2752 u119 119) u125 125),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1364 u31 31) u59 59),(R Z2805 u114 114),(R u65 Z127 65)⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),(R (R Z3224 u125 125) u128 128),Z546⟩,⟨Z917,Z2080,Z3684,Z917⟩,⟨(R u82 Z1121 82),(R u34 (R u18 Z2560 18) 34),Z3957,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1403,(R (R Z2933 u59 59) u61 61),(R u65 Z233 65)⟩,⟨Z652,(R u34 Z1813 34),Z3318,Z652⟩,⟨Z962,Z2179,Z3787,Z962⟩,⟨Z1187,Z2664,(R (R Z4068 u96 96) u107 107),Z1187⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1464,Z2992,(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1905,Z3489,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R u111 (R u109 Z2304 109) 111),Z3830,(R u82 Z1011 82)⟩,⟨Z1236,Z2710,(R Z4139 u112 112),Z1236⟩⟩,⟨⟨(R u65 Z443 65),Z1515,(R Z3093 u59 59),(R u65 Z443 65)⟩,⟨(R u16 Z797 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3579,(R u16 Z797 16)⟩,⟨Z1065,Z2375,Z3880,Z1065⟩,⟨Z1288,Z2768,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1322 82),Z2782,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),Z1536,(R (R Z3118 u123 123) u128 128),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2016 39),Z3613,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1076,(R u16 Z2455 16),Z3885,Z1076⟩⟩,⟨⟨Z172,Z1381,(R Z2884 u55 55),Z172⟩,⟨(R Z612 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3265 63),(R Z612 u80 80)⟩,⟨Z936,Z2117,Z3719,Z936⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2616 u55 55) u59 59),Z4005,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1428,Z2958,Z275⟩,⟨Z671,(R u98 Z1836 98),Z3328,Z671⟩,⟨Z970,Z2223,Z3801,Z970⟩,⟨Z1205,Z2679,(R Z4075 u96 96),Z1205⟩⟩,⟨⟨Z382,Z1478,Z3001,Z382⟩,⟨(R u16 (R u15 Z782 15) 16),(R u34 Z1922 34),Z3536,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1032,(R (R u109 Z2327 109) u125 125),Z3849,Z1032⟩,⟨Z1264,Z2732,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),Z2789,(R u65 Z31 65)⟩,⟨Z498,(R Z1552 u96 96),Z3177,Z498⟩,⟨(R u82 Z901 82),Z2037,Z3632,(R u82 Z901 82)⟩,⟨(R u82 Z1107 82),Z2511,(R Z3903 u96 96),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),(R (R Z2909 u119 119) u128 128),(R u1 Z211 1)⟩,⟨Z618,(R u39 Z1764 39),(R u63 Z3269 63),Z618⟩,⟨Z949,(R u34 Z2134 34),Z3745,Z949⟩,⟨Z1161,(R (R Z2641 u119 119) u123 123),(R Z4035 u96 96),Z1161⟩⟩,⟨⟨(R Z296 u66 66),Z1440,(R (R Z2964 u123 123) u125 125),(R Z296 u66 66)⟩,⟨(R Z721 u80 80),Z1852,Z3339,(R Z721 u80 80)⟩,⟨(R u18 Z983 18),Z2229,Z3808,(R u18 Z983 18)⟩,⟨Z1214,Z2690,(R Z4085 u112 112),Z1214⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1497 u95 95) u125 125),(R Z3012 u114 114),(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),(R u98 Z1942 98),Z3545,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1051,(R Z2351 u45 45),Z3861,Z1051⟩,⟨Z1273,(R (R Z2748 u119 119) u125 125),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1343,Z2799,(R u65 Z118 65)⟩,⟨(R u15 Z530 15),(R u16 Z1623 16),(R Z3200 u61 61),(R u15 Z530 15)⟩,⟨(R u82 Z907 82),(R (R Z2059 u103 103) u112 112),Z3641,(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R (R Z2539 u97 97) u114 114),(R Z3931 u112 112),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1399,Z2921,(R u65 Z226 65)⟩,⟨(R Z643 u45 45),(R u34 Z1802 34),(R u63 Z3273 63),(R Z643 u45 45)⟩,⟨Z953,(R u98 Z2157 98),Z3763,Z953⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,(R Z4056 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),Z1447,Z2978,(R u15 Z314 15)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u109 Z1887 109),Z3465,(R u16 (R u15 Z726 15) 16)⟩,⟨(R u82 Z1000 82),Z2269,Z3823,(R u82 Z1000 82)⟩,⟨Z1227,(R Z2697 u114 114),(R Z4136 u112 112),Z1227⟩⟩,⟨⟨(R u65 Z434 65),Z1507,Z3071,(R u65 Z434 65)⟩,⟨(R u16 Z794 16),(R u98 Z1950 98),Z3575,(R u16 Z794 16)⟩,⟨Z1058,(R u109 Z2364 109),Z3873,Z1058⟩,⟨Z1282,Z2753,Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1366 u31 31) u59 59),Z2859,(R u65 Z128 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1669 1) 34),(R (R Z3225 u125 125) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨Z922,(R Z2089 u45 45),Z3686,Z922⟩,⟨Z1126,(R u34 (R u18 Z2561 18) 34),(R Z3987 u96 96),Z1126⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R (R Z2934 u59 59) u61 61),(R u65 Z237 65)⟩,⟨(R u109 Z653 109),(R u98 Z1826 98),Z3319,(R u109 Z653 109)⟩,⟨Z963,(R (R Z2191 u47 47) u59 59),Z3789,Z963⟩,⟨Z1189,Z2670,(R (R Z4070 u96 96) u112 112),Z1189⟩⟩,⟨⟨Z329,(R (R Z1469 u31 31) u61 61),Z2994,Z329⟩,⟨(R u16 (R u15 Z778 15) 16),(R u34 Z1906 34),Z3495,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u82 Z1012 82),(R u111 (R u109 Z2306 109) 111),Z3835,(R u82 Z1012 82)⟩,⟨Z1247,Z2719,(R Z4140 u112 112),Z1247⟩⟩,⟨⟨(R u65 Z446 65),Z1532,(R Z3094 u59 59),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3582,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1069,(R u16 Z2448 16),Z3881,Z1069⟩,⟨(R u18 Z1299 18),Z2773,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1323 82),Z2783,(R u65 Z26 65)⟩,⟨Z455,Z1545,(R (R Z3119 u123 123) u128 128),Z455⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2019 39),Z3614,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1087 18),(R Z2456 u47 47),Z3886,(R u18 Z1087 18)⟩⟩,⟨⟨Z184,(R (R Z1389 u95 95) u123 123),Z2897,Z184⟩,⟨(R Z614 u80 80),Z1746,(R u63 Z3266 63),(R Z614 u80 80)⟩,⟨Z937,(R u34 Z2119 34),Z3721,Z937⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2619 u55 55) u59 59),Z4006,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z282,Z1429,(R (R Z2959 u123 123) u125 125),Z282⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),Z3333,(R Z718 u80 80)⟩,⟨(R u18 Z971 18),Z2224,Z3803,(R u18 Z971 18)⟩,⟨Z1208,Z2680,(R Z4076 u96 96),Z1208⟩⟩,⟨⟨Z385,Z1490,Z3003,Z385⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z1932 98),Z3540,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1037,Z2329,Z3854,Z1037⟩,⟨Z1265,Z2736,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1334 82),Z2793,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z510 u66 66),Z1617,Z3197,(R Z510 u66 66)⟩,⟨(R u82 Z902 82),Z2053,Z3635,(R u82 Z902 82)⟩,⟨(R u82 Z1108 82),Z2525,(R Z3909 u112 112),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1394,(R (R Z2910 u119 119) u128 128),(R u1 Z212 1)⟩,⟨(R u15 Z621 15),(R (R (R Z1793 u97 97) u103 103) u107 107),(R u63 Z3270 63),(R u15 Z621 15)⟩,⟨Z950,(R u98 Z2145 98),Z3756,Z950⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R Z4041 u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R Z1441 u96 96),Z2965,Z300⟩,⟨Z722,(R u39 Z1855 39),Z3341,Z722⟩,⟨(R u82 Z997 82),Z2231,Z3809,(R u82 Z997 82)⟩,⟨Z1215,Z2691,(R (R Z4115 u107 107) u112 112),Z1215⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1499 u95 95) u125 125),(R Z3015 u114 114),(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z787 15) 16),(R u98 Z1943 98),Z3546,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1052,(R u109 Z2361 109),Z3864,Z1052⟩,⟨Z1274,(R (R Z2750 u119 119) u125 125),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1355,(R Z2802 u114 114),(R u65 Z125 65)⟩,⟨(R u15 Z531 15),(R Z1628 u31 31),(R Z3201 u61 61),(R u15 Z531 15)⟩,⟨(R u82 Z910 82),Z2064,Z3680,(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2551 18) 34),(R Z3946 u96 96),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1401,Z2922,(R u65 Z231 65)⟩,⟨Z650,(R u34 Z1810 34),(R u63 Z3274 63),Z650⟩,⟨Z960,(R u98 Z2158 98),Z3765,Z960⟩,⟨Z1182,Z2652,Z4063,Z1182⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1453,Z2989,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u109 Z1898 109),Z3467,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u82 Z1007 82),(R (R Z2271 u107 107) u112 112),Z3826,(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),(R Z2699 u114 114),(R Z4137 u112 112),(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z437 65),Z1509,Z3085,(R u65 Z437 65)⟩,⟨(R u16 Z795 16),(R u39 Z1959 39),Z3577,(R u16 Z795 16)⟩,⟨Z1063,(R u109 Z2365 109),Z3874,Z1063⟩,⟨Z1285,Z2755,Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),(R Z2880 u55 55),(R u65 Z129 65)⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R (R Z3226 u125 125) u128 128),Z565⟩,⟨Z924,(R u109 Z2096 109),Z3691,Z924⟩,⟨Z1129,Z2594,(R Z3988 u96 96),Z1129⟩⟩,⟨⟨(R u65 Z238 65),Z1420,(R (R Z2938 u59 59) u61 61),(R u65 Z238 65)⟩,⟨(R u109 Z654 109),(R u98 Z1827 98),Z3321,(R u109 Z654 109)⟩,⟨Z964,(R (R Z2193 u47 47) u59 59),Z3791,Z964⟩,⟨Z1191,Z2671,(R Z4071 u96 96),Z1191⟩⟩,⟨⟨Z332,(R (R Z1470 u31 31) u61 61),Z2995,Z332⟩,⟨(R u16 (R u15 Z779 15) 16),(R u34 Z1911 34),Z3496,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1023,(R u111 (R u109 Z2313 109) 111),Z3837,Z1023⟩,⟨Z1248,(R (R Z2721 u55 55) u61 61),Z4158,Z1248⟩⟩,⟨⟨(R u65 Z447 65),Z1533,(R Z3096 u59 59),(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3585,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1070,(R u16 Z2450 16),Z3882,Z1070⟩,⟨(R u18 Z1303 18),Z2776,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
