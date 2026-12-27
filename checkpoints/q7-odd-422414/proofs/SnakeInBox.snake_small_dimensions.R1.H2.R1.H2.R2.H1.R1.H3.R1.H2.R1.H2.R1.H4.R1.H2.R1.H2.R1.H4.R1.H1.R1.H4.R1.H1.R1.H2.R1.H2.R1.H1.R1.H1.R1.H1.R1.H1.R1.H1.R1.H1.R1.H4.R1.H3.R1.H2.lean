import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16644874360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 5973385299) (lf 3309863)) (node (lf 25840603750407) (lf 12416622771) (lf 14832853195) (lf 3309923)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 13282128667113555558440) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 1663051) (lf 16712114389) (lf 11677491246))) (node (node (lf 9597689991) (lf 1360112928808026126) (lf 1761367) (lf 3391803)) (node (lf 5570224147) (lf 101717107957911) (lf 14832853197) (lf 3285391)) (node (lf 50029859659787) (lf 11658630518499183001628) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 136904768684216) (lf 126456051843126))) (node (node (lf 1138699) (lf 12953395345) (lf 1777753) (lf 3342661)) (node (lf 1237015) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 51131384569883) (lf 1745101) (lf 15906726061) (lf 14362001438)) (node (lf 3825541159) (lf 183623811153934) (lf 3293443) (lf 119859653066816))) (node (node (lf 1155085) (lf 133602945179827) (lf 136903762043033) (lf 3211609)) (node (lf 118207768879251) (lf 106115288703129) (lf 57731273482311) (lf 100065222246416)) (node (lf 106113677893777) (lf 5973286983) (lf 134706483585203) (lf 14362001443)) (node (lf 32438747488267) (lf 63228026216531) (lf 3522833) (lf 128657222615126)))) (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 7852466261) (lf 3440943)) (node (lf 96216999387271) (lf 16443187381) (lf 14698569931) (lf 3506535)) (node (lf 7969822190145161560200) (lf 12550815914) (lf 15638257833) (lf 117657945423896)) (node (lf 1482921) (lf 7181393995) (lf 9150688575524852891828) (lf 15369355310))) (node (node (lf 11208417415) (lf 12953444525) (lf 1540279456911474758) (lf 3277117)) (node (lf 10403111059) (lf 101167352135830) (lf 995415378645057692) (lf 3473779)) (node (lf 102814874558611) (lf 1441222253865304120) (lf 130307900137643) (lf 10469810204)) (node (lf 96218610196615) (lf 7315529805) (lf 1999084) (lf 105565599039546))) (node (node (lf 2885902347) (lf 864786797510852752) (lf 5973401625) (lf 3457359)) (node (lf 47830836387863) (lf 66524816023593) (lf 1053968771944571042) (lf 3383707)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1941737) (lf 15435874334)) (node (lf 1384615) (lf 663629) (lf 3482023) (lf 128655746220096))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 1117012018962530456) (lf 3391835)) (node (lf 118209782145171) (lf 136902151184553) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 105563922038928) (lf 7047159881) (lf 134156727763122) (lf 827427)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 3359007) (lf 15369715802)))) (node (node (node (lf 2617319431) (lf 1941677) (lf 16443416787) (lf 3277107)) (node (lf 1187857) (lf 31339772796967) (lf 1810525) (lf 3391851)) (node (lf 32437673631771) (lf 35738222026805) (lf 16712016073) (lf 126454038577176)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 13872528070710125199416) (lf 136351119769646))) (node (node (lf 9740205152083657170950) (lf 11745435793) (lf 14564384979) (lf 3506497)) (node (lf 14161240211) (lf 35737953558581) (lf 8657772625) (lf 3277173)) (node (lf 120409073885339) (lf 12953518240) (lf 129758144315562) (lf 136349911810076)) (node (lf 100617059360903) (lf 15906480331) (lf 3129472) (lf 12483076154))) (node (node (lf 10403029131) (lf 63225878454323) (lf 8120901705) (lf 3277139)) (node (lf 47832446984211) (lf 101717107974297) (lf 860261) (lf 3506559)) (node (lf 990879889489035404) (lf 6912794631) (lf 64329148555347) (lf 11677319203)) (node (lf 1515689) (lf 5436416017) (lf 3211529) (lf 14630469699))) (node (node (lf 17043571204103) (lf 8929061901273753084066) (lf 51133398278219) (lf 3244381)) (node (lf 1253401) (lf 9150418326558640242840) (lf 127008828350631) (lf 126453501706256)) (node (lf 811043) (lf 15638012103) (lf 66528306159701) (lf 15704809578)) (node (lf 129205167038635) (lf 133605361361107) (lf 3490079) (lf 136354072559706)))) (node (node (node (lf 4764852231) (lf 1360112928808026126) (lf 14564368533) (lf 3506487)) (node (lf 14027071633) (lf 1396146674501828630) (lf 6241820701) (lf 3539307)) (node (lf 50031738724379) (lf 33539064438813) (lf 9150634525732254580904) (lf 10469228572)) (node (lf 56628540153895) (lf 119860459298954) (lf 136905641238713) (lf 117659958689846))) (node (node (lf 110511187435657) (lf 1433745) (lf 14430134471) (lf 3195205)) (node (lf 99516339658901) (lf 35737953558553) (lf 193522637176912) (lf 3375481)) (node (lf 981870491076804746) (lf 811075) (lf 1941739) (lf 12214255646)) (node (lf 6715398561535624495238) (lf 5436432455) (lf 3162371) (lf 133053390143546))) (node (node (lf 11476885643) (lf 63225878437907) (lf 136903762043093) (lf 3424599)) (node (lf 47832446984199) (lf 136902151184567) (lf 1908965) (lf 9663922192)) (node (lf 157232243326990) (lf 117661167575174) (lf 1666395641519685682) (lf 12482723875)) (node (lf 15637749897) (lf 1728595) (lf 3293453) (lf 119861129461846))) (node (node (lf 3154255887) (lf 1482805) (lf 1558296054712647706) (lf 3490145)) (node (lf 101715631349911) (lf 33539064487963) (lf 127008761233574) (lf 85772107743256)) (node (lf 1859747) (lf 14027399305) (lf 16712114419) (lf 16644333688)) (node (lf 129205167022219) (lf 981902380739747986) (lf 3260709) (lf 15705350250))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 6241820755) (lf 3309867)) (node (lf 2080497671) (lf 12148170901) (lf 14832853147) (lf 3342691)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 13282196222757233557544) (lf 100065759117336)) (node (lf 1384611) (lf 6107537483) (lf 16712114357) (lf 117659421818926))) (node (node (lf 11208302727) (lf 11745452199) (lf 48934106587159) (lf 3473723)) (node (lf 5570256915) (lf 101717107859607) (lf 14832853149) (lf 3482023)) (node (lf 50031738740763) (lf 1581121) (lf 1630362445917274154) (lf 105563585773596)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 1121530463204868280) (lf 128655075131446))) (node (node (lf 1812062219) (lf 1581225) (lf 5973401685) (lf 3211591)) (node (lf 17044108140563) (lf 35737953542169) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 51131384569869) (lf 1876173) (lf 1941709) (lf 14630469662)) (node (lf 2751782921) (lf 183623811121166) (lf 3326211) (lf 12885729344))) (node (node (lf 9887797121271134789642) (lf 102816485367955) (lf 136903762026649) (lf 3277145)) (node (lf 100615582834823) (lf 136902151184565) (lf 57731273482279) (lf 102264245534736)) (node (lf 106113677861009) (lf 5973352521) (lf 133605898215603) (lf 14362632278)) (node (lf 58827831894059) (lf 50033618214931) (lf 3211543) (lf 133055269191766)))) (node (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 1417387) (lf 7852499029) (lf 3457327)) (node (lf 79174434898054) (lf 16443154581) (lf 14698569883) (lf 3539303)) (node (lf 1269787) (lf 12550815898) (lf 136904835915977) (lf 119856968712216)) (node (lf 1876137) (lf 6107521035) (lf 2039929) (lf 126455514972206))) (node (node (lf 13355901063) (lf 11745468561) (lf 1540279456911474710) (lf 3350935)) (node (lf 12013723795) (lf 101167352037526) (lf 1794263) (lf 3506547)) (node (lf 120407060603027) (lf 175930450911292) (lf 129207851638955) (lf 15369207836)) (node (lf 100616656707719) (lf 6241755149) (lf 1999068) (lf 12482797626))) (node (node (lf 5033385995) (lf 1466419) (lf 66526426882073) (lf 3490127)) (node (lf 47832447000599) (lf 66524816023577) (lf 1089997568963535010) (lf 3408255)) (node (lf 990879889489084564) (lf 5839069255) (lf 1941713) (lf 15704342558)) (node (lf 12416524455) (lf 663625) (lf 3514795) (lf 133053792796736))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 1117012018962432152) (lf 3473755)) (node (lf 118209782145159) (lf 136902151184537) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 319523) (lf 5973286921) (lf 1099011914909499570) (lf 15435874339)) (node (lf 96218878664843) (lf 102158438002440724053245970) (lf 3408159) (lf 126458467762266)))) (node (node (node (lf 4764803079) (lf 15906218125) (lf 14295916693) (lf 3408183)) (node (lf 1225023080250851340) (lf 31339772698647) (lf 6241869909) (lf 3441003)) (node (lf 50029859676187) (lf 35738222026797) (lf 16712016041) (lf 128653061865496)) (node (lf 1368103) (lf 120410282221707) (lf 13872528070710125068344) (lf 102266795671606))) (node (node (lf 84122371432583) (lf 1433769) (lf 119311441748119) (lf 3522881)) (node (lf 14161436819) (lf 31339772813337) (lf 1585337443753328720) (lf 3309941)) (node (lf 120409073868947) (lf 581699) (lf 129207784521898) (lf 286750)) (node (lf 127005875364007) (lf 14832771277) (lf 1056889) (lf 15369453626))) (node (node (lf 10403045515) (lf 32439284424723) (lf 5973286937) (lf 3293523)) (node (lf 30238650327047) (lf 136901614297269) (lf 893029) (lf 3539327)) (node (lf 17044242358287) (lf 98531217821732469624815622) (lf 64329148424243) (lf 11678277678)) (node (lf 1384585) (lf 14027432081) (lf 3227913) (lf 15704342595))) (node (node (lf 1140973575) (lf 8929043885775664726162) (lf 51133398278171) (lf 3318163)) (node (lf 48932092846103) (lf 9150449853405299277976) (lf 127558852821190) (lf 128652524994576)) (node (lf 1368227) (lf 13490512009) (lf 66528306159669) (lf 16241279011)) (node (lf 102816082649227) (lf 133605361377491) (lf 3522847) (lf 15435874405)))) (node (node (node (lf 2617434119) (lf 166029410254886) (lf 16443482325) (lf 3522871)) (node (lf 1204243) (lf 1396146674501730326) (lf 6241755165) (lf 3178861)) (node (lf 32437673615379) (lf 35738221977629) (lf 1925227) (lf 10940022812)) (node (lf 30239724199943) (lf 128656552321162) (lf 136905574121688) (lf 119858981978166))) (node (node (lf 110512261177481) (lf 12953428113) (lf 14430134423) (lf 3227973)) (node (lf 117108525703317) (lf 66524816023607) (lf 193522637144144) (lf 3424633)) (node (lf 981886983751221386) (lf 11953940565911115726914) (lf 15906726093) (lf 12482723870)) (node (lf 8486285992611741450374) (lf 5436432399) (lf 3187075) (lf 136351925076026))) (node (node (lf 13624369291) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3473751)) (node (lf 84023517438318590189256710) (lf 101717107875993) (lf 1941733) (lf 9663963152)) (node (lf 1288046537603203086) (lf 126457260597382) (lf 1666395090623021106) (lf 12483584058)) (node (lf 1400875) (lf 50033618231379) (lf 3375377) (lf 14362124374))) (node (node (lf 25840603750411) (lf 7852171315) (lf 1558296054712582170) (lf 3514795)) (node (lf 119307817394327) (lf 33539064422427) (lf 1908841) (lf 10200793112)) (node (lf 434211) (lf 15638143177) (lf 136905641320629) (lf 100067235512366)) (node (lf 6862972516324592599178) (lf 1089988771796639890) (lf 3309861) (lf 16241279077))))) (node (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 7852433491) (lf 3359023)) (node (lf 3154239495) (lf 16443154611) (lf 121510733439131) (lf 3424615)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 16712016103) (lf 102264782405656)) (node (lf 1417379) (lf 7181279307) (lf 136905641074869) (lf 119858445107246))) (node (node (lf 10134610055) (lf 11745452175) (lf 48934106488855) (lf 3506491)) (node (lf 10403094675) (lf 100617327796375) (lf 14832803997) (lf 3391859)) (node (lf 50031738707987) (lf 175926223011896) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 88859811120682653817520134) (lf 5167996941) (lf 16443613405) (lf 133053121708086))) (node (node (lf 2885804043) (lf 1384593) (lf 5973401673) (lf 3359055)) (node (lf 17044108140551) (lf 66524816023605) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 121506840682651) (lf 1876181) (lf 1941677) (lf 827422)) (node (lf 7046766631) (lf 183623408467982) (lf 3350935) (lf 15369502784))) (node (node (lf 112710479093899) (lf 133603213615283) (lf 136903761928345) (lf 3293529)) (node (lf 118207768879239) (lf 136901614280857) (lf 1612345848116297798) (lf 105562780467216)) (node (lf 88521156264080) (lf 7047094345) (lf 134156727894226) (lf 14630469667)) (node (lf 58827026554891) (lf 63227757748243) (lf 3293463) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 136355683172466) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 14564368595) (lf 3506479)) (node (lf 95667176464522) (lf 1098979476296319124) (lf 14698504347) (lf 3211625)) (node (lf 17044376608787) (lf 12550750362) (lf 136904835915945) (lf 10201374744)) (node (lf 1482925) (lf 7181262859) (lf 66528305946681) (lf 128654538260526))) (node (node (lf 13356032135) (lf 1433773) (lf 1540279456911376406) (lf 3375425)) (node (lf 14161207443) (lf 100617260679318) (lf 1786070) (lf 3539315)) (node (lf 102814874558603) (lf 175930450911288) (lf 129758144512202) (lf 128653330300956)) (node (lf 127005875314855) (lf 14027432139) (lf 1933532) (lf 117660227125306))) (node (node (lf 5033517067) (lf 32439284441139) (lf 8120901717) (lf 3539279)) (node (lf 30238650327059) (lf 94300641405253634983526424) (lf 1089999767986790562) (lf 3441023)) (node (lf 990879889489084556) (lf 6912925767) (lf 15839592656) (lf 16241279006)) (node (lf 11342766217) (lf 663569) (lf 3547567) (lf 136352327729216))) (node (node (lf 1171471) (lf 133603213598867) (lf 1117012018828214424) (lf 3490139)) (node (lf 963853893275631750) (lf 136901614182553) (lf 128108608643271) (lf 9664503824)) (node (lf 352291) (lf 14027399367) (lf 133605831098546) (lf 15436374118)) (node (lf 129204361732267) (lf 102158438020455122562727954) (lf 3440927) (lf 128657491050586)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 14832836821) (lf 3424567)) (node (lf 1225023080250851336) (lf 30239992635415) (lf 6241869901) (lf 3457387)) (node (lf 32437539397651) (lf 35738222026781) (lf 15638012073) (lf 133051108442136)) (node (lf 30239724216359) (lf 129206375243915) (lf 13872528070709319761976) (lf 105565330604086))) (node (node (lf 92919001325703) (lf 12953444497) (lf 14564384967) (lf 3547567)) (node (lf 86321931657363) (lf 66524279136309) (lf 193520221225040) (lf 3342709)) (node (lf 120409073868939) (lf 614467) (lf 1941613) (lf 1335326)) (node (lf 127005338427527) (lf 15906611405) (lf 8658034753) (lf 126456320278586))) (node (node (lf 11476787339) (lf 63225878470707) (lf 8120901657) (lf 3342675)) (node (lf 47830836371463) (lf 106115288719529) (lf 958565) (lf 83572547584016)) (node (lf 157232243359766) (lf 127008023060679) (lf 1666395641519816786) (lf 12214255651)) (node (lf 1908905) (lf 14027399313) (lf 3293449) (lf 16241279043))) (node (node (lf 25840603766799) (lf 8929061900174174208146) (lf 51133398212635) (lf 3375457)) (node (lf 10330573028832560988168) (lf 1531963) (lf 127558852821158) (lf 133050571571216)) (node (lf 1400995) (lf 14564335817) (lf 13724904574675183108148) (lf 16241680498)) (node (lf 129205167055019) (lf 133605092909203) (lf 3178789) (lf 15436914790)))) (node (node (node (lf 4764917767) (lf 166029410254862) (lf 16443416725) (lf 3211577)) (node (lf 1812127763) (lf 1396146124410372118) (lf 12839352759550854397980) (lf 3244397)) (node (lf 50029859659795) (lf 35738221912093) (lf 59930565173323) (lf 95667980976156)) (node (lf 56628540203047) (lf 1679437) (lf 136905574121656) (lf 12214640694))) (node (node (lf 110512261243017) (lf 1581229) (lf 14430036119) (lf 3260741)) (node (lf 954862087250813074) (lf 31339772715033) (lf 1859683) (lf 3449251)) (node (lf 1286173) (lf 1679561) (lf 15906726061) (lf 12885426206)) (node (lf 8486322021408760414342) (lf 5436399631) (lf 3195139) (lf 12885450816))) (node (node (lf 13624500363) (lf 102816619602099) (lf 136903762043081) (lf 3490135)) (node (lf 84023517546404981246148614) (lf 136901614297257) (lf 2007269) (lf 10939924496)) (node (lf 88521223381137) (lf 1646665) (lf 134706483716307) (lf 12885426211)) (node (lf 32438747504683) (lf 63227757764691) (lf 3457297) (lf 15369683030))) (node (node (lf 2080497675) (lf 4094107701) (lf 1558295504352788506) (lf 3539297)) (node (lf 119309428072601) (lf 32439015923739) (lf 66527500755017) (lf 10200834072)) (node (lf 434217) (lf 15638012041) (lf 16443662549) (lf 102266258800686)) (node (lf 8633859947400709554314) (lf 1089990970819895442) (lf 3326245) (lf 16242221170))))) (node (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 6241853525) (lf 3408175)) (node (lf 3154370575) (lf 12416622741) (lf 121510733373595) (lf 3457383)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 15638257865) (lf 105563317338136)) (node (lf 1417385) (lf 58829979623499) (lf 16443416757) (lf 11677769774))) (node (node (lf 13355835527) (lf 96218677297294) (lf 47834326425623) (lf 3522875)) (node (lf 12013707411) (lf 101167352135846) (lf 14832738461) (lf 3424627)) (node (lf 50031738707979) (lf 1441222253865304120) (lf 130307900334251) (lf 119857237147676)) (node (lf 100617059377319) (lf 6241787981) (lf 16376496348) (lf 136351656640566))) (node (node (lf 5033287691) (lf 1581201) (lf 8120901719) (lf 3440975)) (node (lf 30238650343447) (lf 35737953443865) (lf 133606435250403) (lf 3359103)) (node (lf 121506840682645) (lf 125358554317000) (lf 15906480301) (lf 1875998)) (node (lf 7046897705) (lf 1712209) (lf 3449251) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 977398781112287384) (lf 3359067)) (node (lf 118209782161559) (lf 106115288604825) (lf 1612345848116297766) (lf 9664225296)) (node (lf 105563922071696) (lf 5436416009) (lf 134156727894194) (lf 14631067738)) (node (lf 90067113590792198824411146) (lf 63228026183699) (lf 3424537) (lf 14630559834)))) (node (node (node (lf 89070240874630) (lf 1417357) (lf 14832804051) (lf 3522863)) (node (lf 95667176464518) (lf 1499191) (lf 990912328639266970) (lf 3342697)) (node (lf 17044376608779) (lf 102816283967642) (lf 128108608430249) (lf 15369175064)) (node (lf 1876149) (lf 58829979607051) (lf 13872528070710125199448) (lf 133052584837166))) (node (node (lf 7305658333200028598407) (lf 12953444521) (lf 1540278906820018198) (lf 3440961)) (node (lf 12013756563) (lf 1515577) (lf 6241853521) (lf 3195253)) (node (lf 120407060603019) (lf 12953526433) (lf 129758144512170) (lf 133051376877596)) (node (lf 127004935774343) (lf 14832738507) (lf 16376496348) (lf 119859250413626))) (node (node (lf 9597722763) (lf 63225610018867) (lf 5973385241) (lf 3162451)) (node (lf 47830836371475) (lf 106115288719541) (lf 827491) (lf 3473791)) (node (lf 990878240020267148) (lf 5839052807) (lf 1990771) (lf 16643981342)) (node (lf 15637749927) (lf 5436448785) (lf 3383707) (lf 14362001475))) (node (node (lf 1140973579) (lf 6863008549520194945170) (lf 1794139) (lf 3539291)) (node (lf 963870385950048390) (lf 7084382990303170461848) (lf 128108608413863) (lf 15369109520)) (node (lf 417827) (lf 14564270279) (lf 2007157) (lf 15704342563)) (node (lf 102815948431499) (lf 133605092925651) (lf 3473695) (lf 133055537627226)))) (node (node (node (lf 2617368583) (lf 25841409253391) (lf 16443449557) (lf 3473719)) (node (lf 10805715081) (lf 1396146674501828646) (lf 6241869853) (lf 3506539)) (node (lf 32437539397643) (lf 33539064504349) (lf 136904835670185) (lf 136349643374616)) (node (lf 56628003282983) (lf 129207314768011) (lf 136905641238745) (lf 12214362166))) (node (node (lf 92919001391241) (lf 1581231) (lf 14564384919) (lf 3178821)) (node (lf 99516339626131) (lf 35737953558569) (lf 193522637176920) (lf 3252619)) (node (lf 837755303000948874) (lf 680003) (lf 1639370194458083372) (lf 11677319198)) (node (lf 127005875298439) (lf 15906480269) (lf 1056833) (lf 128655343566906))) (node (node (lf 13624270987) (lf 63225610002451) (lf 103972048106303450790821912) (lf 3359063)) (node (lf 47832447049751) (lf 106115288719513) (lf 1876195) (lf 85771570872336)) (node (lf 157232243359758) (lf 127008023044231) (lf 1666395641519816754) (lf 12215148598)) (node (lf 15637881001) (lf 114912656949392) (lf 3244301) (lf 16643981379))) (node (node (lf 2080514063) (lf 8929061901273685835922) (lf 1558296054712647754) (lf 3440993)) (node (lf 119307280507029) (lf 33539064487979) (lf 127558852591782) (lf 136349106503696)) (node (lf 1466531) (lf 15638077641) (lf 13724918087123332661300) (lf 16643981347)) (node (lf 129204361715851) (lf 133605361344659) (lf 3195173) (lf 15704342629)))) (node (node (node (lf 4765048839) (lf 166029410222094) (lf 9003002018649834406036) (lf 3359035)) (node (lf 3422740499) (lf 101717107957927) (lf 14832853205) (lf 3342701)) (node (lf 32437673615371) (lf 11658617006051033448476) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 56628003266567) (lf 5436448843) (lf 136905573990584) (lf 15369420854))) (node (node (lf 900812294115631238) (lf 1417361) (lf 972895731106496662) (lf 3293509)) (node (lf 954862087519248530) (lf 66524279136297) (lf 63229100089443) (lf 3473785)) (node (lf 51129237069837) (lf 1745097) (lf 15906726093) (lf 548894)) (node (lf 1384489) (lf 183623811153990) (lf 3260675) (lf 117660629778496))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 119311441666201) (lf 3539287)) (node (lf 100615582834835) (lf 136901614297241) (lf 1892455) (lf 95667175669776)) (node (lf 106113677893785) (lf 5436416071) (lf 134706483716275) (lf 12886237248)) (node (lf 58827026571307) (lf 63228026200147) (lf 3490065) (lf 126458199326806))) (node (node (lf 3154239499) (lf 7852204085) (lf 14832853203) (lf 3162467)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 66527500754985) (lf 10939990040)) (node (lf 827445) (lf 8560262142083443769480) (lf 16443662517) (lf 105564793733166)) (node (lf 8633913990596238000266) (lf 1744981) (lf 3162407) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a2407c375068d 0x204e31688118d92 0x18b240ac6bd0c11 0x48c0aa48178d92) (w 0x1fc43a787bb1033 0x2076054830a9037 0xcb4319c5cd0c65 0xcb42e58630903f)) (q (w 0x42c18548218be2 0x209635e86ba9047 0xcb42c888278c5e 0x20ae26384f29053) (w 0x1812416c45f068d 0x1af433b482f8d92 0x19d235dc6bb0cef 0x20ce0ac88319022))) (q (q (w 0x20d62e786c70b61 0x19d441bc6c90d8d 0x20ee25d88398b62 0x1a1a30fc6c90c3d) (w 0x20f627586878b92 0x1ae241fc1cb0551 0x21062d88837906e 0xaa2421c8170c09)) (q (w 0x17342f94845855e 0x1b4c0918157108f 0x19ec2ef48498b62 0x212e0fa82268bbf) (w 0xc32426c19d0435 0x874085884f83b6 0x17a4302885182ae 0x6c415545cf8b9e)))) (q (q (q (w 0x42c18645e981c6 0x214e13483088c0b 0x1b4a42ac6d10b61 0x17cc42bc5b10b9a) (w 0x182c35185ee8be7 0x216e06082a890b3 0x87242ec12302ad 0x1cdc39d885f83c6)) (q (w 0x5dc136800e90c3 0x219615d829690c7 0x219e01683550375 0x9ba434c0c702b1) (w 0x8342d4486b8502 0x21be30f862c90db 0x13d2438c5390a99 0x11842d048738366))) (q (q (w 0x21de2bc856890eb 0x56243cc5390a59 0x642409c32b1026 0x14442cd487b85c2) (w 0x21fe3b1800e90fb 0x18c4440c67b0cf1 0x192635186489107 0x19ec32548858d9e)) (q (w 0x1852443c60d0c97 0x20c425c45c78b8e 0x199e36486669113 0x172c312488b8cea) (w 0x18863628620911b 0x1ea2446c88d0cd9 0x16dc3e0488f8b6e 0x1d9e3b3800e9123))))) (q (q (q (q (w 0x3a3afc75f001d 0x1b342d8475b8eb6 0x215e42b861a8d9b 0x21ea449c2110b59) (w 0x116c416487b85ce 0x17262e4860a88b7 0x136c416c4dd0b51 0xa6c2e58618912b)) (q (w 0x13742d348978be2 0x1af432c489989b6 0x10b444ec5ed1137 0x22863648656913f) (w 0x171c2f648a38d72 0x1d5e3ab800e914b 0x16c430586a30d9d 0x183a453c21f0c17))) (q (q (w 0x226c323460f8b9a 0x1f92323c3c3085a 0x22a63df87990576 0xd1a455c1b30559) (w 0x111c3a748ad8942 0x1e6422387a6915f 0x228645086749163 0x167a2e5c5cb0be1)) (q (w 0x1b0c2fb48b388c2 0xaa230ec1810c3a 0x1d8c0c848b585be 0x18dc19d47638fba) (w 0x5d40bb8308916f 0x22e444a887a9173 0x6042e285fc90f7 0x17f602982268b8b)))) (q (q (q (w 0xc24057829f001e 0x167a14fc1e9061a 0x4d418648b98af2 0x22f610583089177) (w 0x22fe18580590611 0x159a460c1f50a61 0x131c29748c38af2 0x231e3648644918b)) (q (w 0x232e1e188c98cea 0x166a466c6c50cd1 0x19242f748cf8af2 0x1f7a469c3c311a3) (w 0x16cc3a748d58a0a 0x16dc2d987cc91af 0x236e2d987a691b3 0x56230ac8150c29))) (q (q (w 0x227c0ac481591a6 0x2376323874091a7 0x89a46fc1b309ed 0x205c36348e18366) (w 0x562363c5b10656 0x205446e48179042 0xb3630e82cc902b 0x17f60f985fd0619)) (q (w 0x1efa30ec753001d 0x12fc3a546478c8e 0xa0c05f47538e9a 0x23762d988069043) (w 0x238e26b84dd0ac9 0x239610f885902b1 0x1b420ddc1730375 0x17c62f886d18cf6)))))) (q (q (q (q (q (w 0x1672473c5f302b1 0xaa2474c4d909ba 0x1332475c0df04ce 0x1e42476c05b0a62) (w 0xbc2477c783088e 0x1a9a478c187031a 0x4c40b248f38d7a 0x23de140830a91eb)) (q (w 0x882437c86f0601 0x1b042dc48f98c2a 0x60400085f511f7 0x23fe0ef81e511fb) (w 0x164a480c4fb0b21 0x11542c949038ae2 0x241e36286a4920b 0xcaa484c1e30441))) (q (q (w 0x2421c21d1086 0x7fa2dcc5bb0b72 0x1b1430345bb8416 0xae415d87169217) (w 0x1eec0f18790921b 0x1dec15d877e921f 0x17362e686269223 0x13aa313c2c11209)) (q (w 0x135c2654905833a 0x16c29944cb82f2 0x15c299491380b2 0xaec196491580aa) (w 0x246629c852e922f 0x169a48dc56f0b55 0xaec39e491d8a72 0x127e24f88ac923f)))) (q (q (q (w 0x16aa456c4170b11 0x242c3524921850a 0x248e248891a8d4b 0xc02492c6a30d29) (w 0x78c291492784aa 0x24ae36286909253 0x15bc2d446138c26 0x24be20883fa925b)) (q (w 0x1a4a498c5350b59 0xbfa349c6a70d7a 0x141c2a646a78b9a 0x1a4648586909267) (w 0x16b2485c19d052d 0x1b0432749358836 0x13ec272464f8c6e 0x24e616087cc926f))) (q (q (w 0xd1a342c6bd0d09 0x75428c493b882a 0x185410d45198a9a 0x24f60c382f28c2b) (w 0x1f2249fc30b0f51 0x16824a0c7c7097e 0x2494291494389f6 0xaa40e581ba928b)) (q (w 0x3a4a4c2ad128f 0x23ec31b46ff8dfe 0x23f231bc33b0002 0x3a47dc24d04a6) (w 0x74417841838306 0x9a415642f18662 0x2536134830e9297 0x1c924a7c4170b4d))))) (q (q (q (q (w 0xa724a8c7d90232 0x135c26446158c2a 0x62c01d83468993 0x254e1b783588077) (w 0x15924aac2690615 0x11742cd49578836 0x75c2cf49598a2e 0x3240aa495b8b36)) (q (w 0x257e134856c92bb 0x17aa4b0c25f0551 0x20dc2c946c58d8a 0x20e425b48378b62) (w 0x259646686ca92c7 0x18da4b3c5b108ee 0x13da1c1c3830716 0x15921c5c37706da))) (q (q (w 0x22940ac4969898e 0x15842c4496b8532 0x228425d496d850a 0x57c198496f885a) (w 0x19a6362866892e3 0x1b16091847b1032 0x25ce1f183db0c6d 0x11ea4bac2cb0659)) (q (w 0x19aa4bbc3890226 0xc22335c6950d46 0x20c425d4695850a 0x20c603b83cd02ae) (w 0x227a4bcc11102a9 0x25ee4ae80c90892 0x222e23c888b096d 0x17c62d885f102ad)))) (q (q (q (w 0x19ec355497d810e 0x159a4bfc66d0aaa 0x215c14c498184d2 0x26162f981549307) (w 0xa624c3c07711cd 0x19dc25b48a5914a 0x22740ac46598cb2 0x1df24c4c42b0cef)) (q (w 0x227c0aa498b861e 0x142427a489f81ae 0x15f42b2498d835a 0x12ea4c8c4c7131f) (w 0x1b4432e49938796 0xd34368c42d0b62 0x265e2f98818932b 0xaaa365c6cb0b61))) (q (q (w 0x266e0d5899985b6 0xcea4cec4910b55 0x40c38046418c82 0x268625e8532933f) (w 0x19724d1c0e70e01 0x35c368465d8cf6 0x269e2e686d2934b 0x186a4d4c5b1060a)) (q (w 0x25d43bf461b8c6a 0x26b622084b69357 0xa9c15480290375 0x26c609189a8935f) (w 0x5524d9c2df0e01 0x74415549b581ae 0x26e605682a8936f 0x143427a81cb0b41))))))) (q (q (q (q (q (q (w 0x14340d684f49377 0x15ec1308566937b 0x26ce4d9877a937f 0xd6231dc63b0675) (w 0x270627984f5005a 0x15924e1c5050b35 0x15e42d349c58af2 0x76c1c08530938f)) (q (w 0x272e09183049393 0x12444e6c44112c5 0x2746091847a939f 0x228621688a10965) (w 0x14e44e9c5790b51 0x18fe31f833a93ab 0x169a4ebc4bd0ac9 0x232425c49d98922))) (q (q (w 0xe0a464c0770782 0x13f400d83e307b6 0x139427583bf0852 0x1b2434486450cae) (w 0x228433c86750cf6 0xf8e1a685b30966 0x275428c83b30b59 0x13f63c483470a72)) (q (w 0x19b2322c64f0675 0x269c2d8464f8cf6 0x2ee05d841e8caf 0x14bc296805d0731) (w 0x195e32b8300883f 0x1dfc48882cb1345 0x1e044ec83e28cdb 0x258a1f1c7870ea2)))) (q (q (q (w 0x20e425c46798922 0x13f42be85a88cf7 0x192c1e144fd8a72 0x16c44b284788d13) (w 0x23bc27d858e8d93 0x13f2450c7911382 0xebc2d649119322 0x1e24488834712cb)) (q (w 0x13f429c84c70a5a 0x2446282854c89fb 0x55a442c8850b61 0xa4153499180ee) (w 0xb642cf49a38552 0x20860538820934f 0x9d2264c1790991 0x5cc0dc427582ee))) (q (q (w 0x162626e85888373 0x9ca266c1790999 0x5d40fd427382ee 0x7fe0ba81fe83f7) (w 0x6f20fec17503f9 0x5dc13b41bd82e6 0x9c60bb827084ef 0x21aa137c17704dd)) (q (w 0x1374456486b82ee 0x16ee0ba85ba915b 0x219a4b6c4dd12d9 0x1344280486782e6) (w 0x15d626a85748a03 0xd4a4edc5b70975 0x134428143538666 0x15de26a85768a07))))) (q (q (q (q (w 0x68212dc16f04b5 0x134c29b41a182d6 0xfb619b83ec8a6f 0xfaa1f4c33707d1) (w 0x5b40f343eb866e 0x6960b581a483cf 0x130a0d1c16b0345 0x5c426044c382e2)) (q (w 0x13160b884c48983 0x266a313c5b30c4d 0x5e4476499b81c6 0x23fe0b688fe91db) (w 0x25ca1c1c3350705 0x61414f4973866e 0x17062e08000853f 0x22e1c5c30001))) (q (q (w 0x16fc00045bd8b7a 0x16fe2fa81808003 0x6022fac5f70301 0x17ec0c045f78bf2) (w 0x17e631c833a8303 0x16c219dc63d0675 0x1b3c2d845fb8da6 0x179e35e85e68b63)) (q (w 0x17822eec6a30bb9 0x1b0433f45e18c6a 0x17fe36085fe8c6b 0x16f231cc6c30d5d) (w 0x1b0c2fa45bd8d86 0x17e636185f88beb 0x18ea2e9c6b70ba5 0x1a84000463b8d6e)))) (q (q (q (w 0x17de35085f68003 0x175219dc6a10675 0x19cc2ec45d58ce6 0x179633985e48bb3) (w 0x199231ec6730ca5 0x19cc2e046538ce6 0x18fe339863e8b83 0x3a2e1c62b0b85)) (q (w 0x5e4007417382e6 0x5d60ba800e82f3 0x3a0bbc177001d 0x1cd40074185830a) (w 0x19963b6800e8c57 0x3a339c775001d 0x1de4007467f8e36 0x1a8e3b8800e8d43))) (q (q (w 0x642007c6dd001d 0x2c0c84007800e 0x3600681908017 0x13020c8c3390985) (w 0xce426244c18672 0x64626781908673 0xce2260c4cf0981 0x135c2664339899e)) (q (w 0x1316208896c8987 0xc02266c05911d9 0xa8443546af8c42 0x2c00381768d6f) (w 0x1b0602c81fc8d7b 0xaaa361c8350c59 0x228c21546cf8326 0x1abc2f546d38b26)))))) (q (q (q (q (q (w 0x1b762a185188d5f 0x15b238dc40f12ad 0x170a39ac5670822 0x1db60ac80d5019e) (w 0x275a3b8c8cd0d95 0x12f428f477587b2 0x228e05683f88ef3 0x1a0a476c0b307f1)) (q (w 0xcb24abc1910b86 0x209c2ca496d8d86 0x275e2a684fb065a 0x18724eec5c30ca9) (w 0x277e005800d000e 0x21124f0c1db0d29 0x72415348458496 0x11ec1f3838293c7))) (q (q (w 0x32c369438388f2 0xb8c17489de8da7 0x1b0c19449e58f12 0x1c7420e814a93cf) (w 0x27a608581130b56 0xabc33682cb133d 0xb04369499f8efe 0x1a3e2e1868e8da7)) (q (w 0x1cda4f5c539083d 0x26d44d949ed930a 0x25fe4bf84769367 0x16b24f7c3af0a59) (w 0x27ce2a189f18922 0x137c28049f592c6 0x17e42b2868d0992 0x11dc1b283c907b2)))) (q (q (q (w 0xffc2be899d0966 0x163c0e389f5068e 0x20dc41288cd1102 0xe2436686cb10aa) (w 0x1e043c387890f1a 0x259a1b2c78f0f0a 0xf1c1f149f58702 0x131c2ae878b0a32)) (q (w 0x14e43c88789097a 0x27c44fa43e389fa 0x13f41ec83e30a5a 0x1e143c883650a72) (w 0x14da1b2c7830f1e 0x14944fbc51f040e 0x18ec25e869d13f3 0xf6c1e583c90aca))) (q (q (w 0x248c23b84b307b2 0x2154466892b1102 0x1e043c383890d96 0x27bc20f43db8ade) (w 0x14e41f1891d13df 0xd942b783db0f1a 0xd963c787850f06 0x1de21f1c5430b59)) (q (w 0xfbc4ec85650a6a 0x1e244f983470afa 0xd1c25e898e93f7 0x153429a85430a3e) (w 0x11dc25983d9078e 0x22042c784fb13f6 0x215441288cd1256 0xe243c486cd0d96))))) (q (q (q (q (w 0x277e3c489de931f 0x27ee1a3857d0b55 0x27f63c4849113e6 0xfaa4ffc5430b51) (w 0xf2c1e486458c8a 0x11dc23d84b30146 0x147c34b864f1102 0x263c3c74a018a6a)) (q (w 0x14641d9891c931f 0x14b2501c4c70aba 0xd1c4f88a0313ea 0x14e427e83d907de) (w 0x1e443c4898f0f1a 0xe2423b498f8f1e 0xe2450085a893eb 0x13f42b2878d097a))) (q (q (w 0x27fc1a383ff07de 0x10844c7856f13fa 0x1e043c3878906ca 0x170a1b2c78f0f0a) (w 0x148c23e8049013a 0xe244b3498f8712 0xd4e00c835292cf 0x114500c0830c6d)) (q (w 0xd241df83c50796 0x15442c784fb09e6 0x1cdc4f4847d07ce 0x148c1a384bf0f16) (w 0x1e2429a85430a3e 0xe243a887810f0e 0x1e342a7851b0986 0x192c4f885518a72)))) (q (q (q (w 0x215441288cd1256 0x12443c886cd0d96 0x280e4b18493092a 0x1e341c484bf0a3d) (w 0xd92502c5350a72 0xd4a1b2c7851406 0x147c1e083bf097e 0x14d429c878d0712)) (q (w 0x2154495864b13e2 0x12bc2fc86430d96 0x11443c08787092a 0x280e3c8844d088e) (w 0x281e25284a7068d 0x129438e4a098b5a 0x1cdc4f4c97713d2 0xd1c3c6838908f6))) (q (q (w 0x282e3c485430a72 0xcb44cf828b0b51 0x91c11f89df0efe 0x12e41e686df048a) (w 0x17ec3198a0b133f 0x215444086cb119a 0x44c504871c9417 0x283623d87370f12)) (q (w 0x23bc3c28a031415 0xe0423b4a0b8f22 0x13f426383d90a5a 0x193c4f4847a88ef) (w 0x12f439b851f0d2e 0xe242be83ef0aca 0x14e42a1878d068e 0x267a27ec7890a6a)))))))) (q (q (q (q (q (q (q (w 0x17ec42a86331102 0x1e44477878509fa 0x2ea27eca0b0f1e 0xd1a05dc57d07de) (w 0x125c38e80bb13e6 0x282c3c784fd0922 0xd9447784550e02 0x2ee3c287910f12)) (q (w 0x26621b2c5c50d3d 0x10544a744fd835a 0x1e2423b8518929f 0x26664e680ba88ef) (w 0x193c412892b0aa1 0x215436686cb0c96 0x154622087910b5a 0x1e3c3c4854313f5))) (q (q (w 0x125424985510b5a 0x1e1405d89990922 0xefc32183528177 0x114425785f90782) (w 0x18cc29c899e86a7 0x1e4447784410bf6 0x541c145518f1a 0x1cdc089898502ae)) (q (w 0xf3436f815d0e3a 0xe0e3a887870972 0x190e1aa850709e5 0x190c3c584bf13f1) (w 0x130c365892b0176 0x170a4ccc54f0a36 0x11bc4cc49e98106 0xf2431d869d0712)))) (q (q (q (w 0x1c041c185510cf6 0x23bc228844d08aa 0x193c2e587810f0e 0x258c3c888551102) (w 0x1546142830a8707 0x1c0234eca030705 0x1b7c0ae81611356 0x190c05d84bb079a)) (q (w 0x14e450284c30f16 0x2154440854f08de 0x1e3205dc5ad0f22 0x1e0429a8539131e) (w 0xd2c32085ad0ea2 0xf842158429069e 0x18cc49580bb0f06 0x17ec365865d0c9e))) (q (q (w 0x12443c0878710aa 0x125c38e8493092a 0x13ca05dc69d0706 0x19441f5438386aa) (w 0x11ec19d8737023a 0x1b2c33d88cd0792 0x1e043c3838912ce 0x194429c878c8ca3)) (q (w 0x1a762288447089a 0x263e1b8836d0a99 0x277c254857f0b4d 0xcfc0ea823f02ba) (w 0x11dc2a686df067a 0x12e44cf83c7079a 0x215431988cd1102 0x1e3c23785fb0d96))))) (q (q (q (q (w 0x115438086510f1a 0x11042288447089a 0x1e4405d88ef0d3a 0x91c196877e88ef) (w 0x11de23b89628ca3 0xd3c21680150789 0x11cc05089ec869f 0x11f408e87368d3b)) (q (w 0xd4402285c30d3a 0x148c1a983bf0782 0x2154466892b0c96 0x14e43c683890d96) (w 0x12bc22387510a6a 0x1e043c384510c82 0x14b21a9c493092a 0xd4c2d6469d898e))) (q (q (w 0xd4e23b87910922 0x9fe2ca827f0ae9 0x27f24ccc3ef0ac9 0xe2428f84bd0c86) (w 0x16b429a85390f1a 0x1e3c24886cb1256 0x26624cfc4770176 0x9fc2c749998afa)) (q (w 0x26ae48d883684ff 0x117c0ae8039020d 0x1dfc33682cb0e02 0x1b7c4d58247055e) (w 0x9fc27083bf079a 0xd1c1ae833b0d62 0x13241c4851f1332 0x14d429c85430f1a)))) (q (q (q (w 0x1e3c3c087870f12 0x1c7424984950922 0x24ac3668825092e 0x1e2c42a864b0d96) (w 0x12443c8899f0b5a 0x13861a980bb08ee 0x18fc1ae83db1141 0x147c25e81910d02)) (q (w 0x14d429c878d0712 0x124c24a87810f0e 0x13843c1878b0f1e 0x209405d847706a6) (w 0x16b4365892b0d9a 0x1e3205dc4770922 0x16b429a85390a46 0xf141e58973008a))) (q (q (w 0x10a4238834f077e 0x215444d892b0c96 0x2ec1a686cd0d96 0x1d443c384e10f06) (w 0xd4c23b84950922 0xd4e2bf85668177 0x1f41e243db84c2 0xf2432085c3071a)) (q (w 0x1cdc06a84bb0796 0x1e043c385390f1a 0x2154440864b0ea2 0x10a421680a10806) (w 0x11de1a686cd1136 0x13861d383a1077d 0xefc02380150b85 0x11dc2d6466d8786)))))) (q (q (q (q (q (w 0x11de47787830922 0x5f40e38575106d 0x1a34359827f0a02 0x1b3441285f90c7e) (w 0xee43bc84f282fb 0xd1c21485070692 0x1e240be83ff0806 0x226c3c587810f0e)) (q (w 0x5f6365892b0d9a 0xc740e3c2c90301 0x277c195832d04f2 0x1e1c12382450efe) (w 0x18fc338849d0ea2 0x1b7c3c087870c76 0x141c1a484f284ff 0xffc20183470852))) (q (q (w 0x5f42a784c304fe 0x151429c85430f1a 0x17ec319878b0f12 0xf3429a86cd1136) (w 0x2ec3c883cb0792 0x20ec23b88ef0f06 0xec41cd417d91de 0x5f60be89f084ff)) (q (w 0xffe31d86710939 0x14b223bc3d90ac9 0x16b224ec53b0722 0x12ac0be45018a72) (w 0x14020bec0bb0f0a 0x5f44b1463b8922 0x1e1425588ee82fb 0xf0205dc17d0176)))) (q (q (q (w 0xdc427a417d8702 0x24dc438467189f2 0x1ac603e86368d1b 0x131c34e83af083d) (w 0x1c762af85a88e03 0x1de61ba837b10e1 0x22862bf82650acd 0xc32477c55d0b51)) (q (w 0x267e0fc8937825a 0x10a2477c8ef083d 0x7c418649ed869a 0x27e62b7883693e7) (w 0x21c420f85070995 0x9a415349fd8a72 0x13cc01681b89407 0xa0413a4a0589ea))) (q (q (w 0x1942505c2ad0556 0xcb2328c5a1055e 0x14443284a0f855e 0x258c1e684410dbe) (w 0x220405d84910972 0x19462fd863310aa 0x1b7e1f280cf085d 0xf741e583c90d61)) (q (w 0x1b7c21483bf078a 0xd1a1a7c34d069e 0xe0a358c45d08b2 0xdbc4e043838a16) (w 0x118c1a34a1189e6 0x1f45004a1388ca 0x1b7c1a783c50886 0xd3e1e483cb069a))))) (q (q (q (q (w 0x203e20a83b3101d 0x1dfa500c5410b59 0x74419689df047a 0x194424f4a15855e) (w 0x1e143c485010ca3 0x16842c18a14942f 0xefa50cc5051386 0xd3432e864b069e)) (q (w 0x42c4ae89b2869f 0xf641a78381091e 0x16842cd856f0aaa 0x1e1c1a684e509f6) (w 0x26ce2e587510f02 0x26cc50dc4ab0f05 0x23cc34288550176 0x28643c584bf0d9a))) (q (q (w 0x26ce41a862d0176 0x1e322a3c5470b59 0x1e1439b8a171366 0x12ac50849b38f1e) (w 0xb4c2ce4a198a0a 0x286405d4a1d8b06 0x6842e086009433 0x10b41c681c50036)) (q (w 0x139427586df134a 0x1e043c3834d069e 0x286c32e84bf0ea2 0x1e2c42a86cd0d0a) (w 0x1e3c4d984411432 0x1e3426187370f0a 0x1e143c48651142e 0xd3e2c185aa8343)))) (q (q (q (w 0x9ca328c53f0b59 0xc243c3c30d015e 0x1b3447985549367 0x286613382ac942f) (w 0xaac20884ef087d 0xb7c07385a10b3e 0x287e1ec843e9437 0x277a510c25d0615)) (q (w 0x220c50a4a239376 0x16842c183c70972 0x14144e1854d0922 0x285605d85390a02) (w 0x1682512c2dd0b41 0x28a62898a2783a2 0x82c515c58313bd 0x107c29783af123a))) (q (q (w 0x132c29c8a290a5a 0x68423780bb142a 0x285628280ba923b 0x28b628f853513e1) (w 0x180c39b812303cd 0x11ec1f380490b82 0xd441038a2d12ce 0x12fc27285250a3e)) (q (w 0x1a144958a150f16 0x215436686cb0c9e 0xe243c787510f02 0x13ec0d0891d0f1a) (w 0x81e2a28a2283cf 0x180e2cd858313e2 0x180c3c584bf1459 0x130c3c786cb1256))))))) (q (q (q (q (q (q (w 0x68448e878d0712 0x2832301c1e70176 0xf843c18383040e 0x1e3c42a89670c9e) (w 0x24743c683890986 0x166c2c186030342 0x262a103c0bb03ce 0x15bc2ab824b05fa)) (q (w 0x149408581db0b36 0x193c479892b08f6 0x12fc42a86cd0d96 0x79c30182070f16) (w 0x1e341c4878f0176 0x14020f3c1a1123a 0x79c3c48871101e 0x254a1c1ca15040f))) (q (q (w 0x10d427946038056 0x28541c184c31422 0x276425b438383ce 0x11043c486b10a7e) (w 0x79c2cb88350cea 0xf844f644358176 0x12fc51684b68ea3 0x19d421a878d0712)) (q (w 0x1e0c365892b106a 0x1e2c42a865d0ea2 0x1e3c0d084410706 0x79a103c20703ce) (w 0xe2425f8a2d139a 0x1b2c49582070f1a 0x1e3c0d083830f16 0x79e47986cc8343)))) (q (q (q (w 0x15b2103c9bb1409 0x127c4e3438387ee 0x1e2e0638154886b 0x167a48ec3b3068d) (w 0x9942b4495385be 0x26744e6498b8af6 0x26ee05d81a10af2 0x259a4ecc5450b51)) (q (w 0x1e3423bc4c908ee 0x26ec2bc859b0a0a 0x16a23c6c0bb0342 0x150c4e34a0d8a72) (w 0xfc424f89c7868e 0xfc43c6878487e3 0x144450684c90aca 0x15e42cd87890a0a))) (q (q (w 0x267405d81a11376 0x2ee05d81a10af2 0x6862b288ed0acd 0x7ea3c2c09d0b81) (w 0x14140dd478d841a 0x9ec2bb48ed8a26 0xd1a13dc5550ab6 0x15042d449bb8b02)) (q (w 0x168416f8206942b 0x55c087876c840f 0x1aee35d84b69447 0x139a516c33f0951) (w 0x562517c4ff0332 0xb641984a3181ae 0x24ee1d7893a9467 0x28d642a864f08f5))))) (q (q (q (q (w 0x14e43bc894f068d 0x207e40f867c929f 0x165251bc66902b5 0x184412d48419082) (w 0x81e282820684b7 0x12ea308c50b0b35 0x10341fe4a39888e 0x28f62b785589477)) (q (w 0xbb42d04a3f933a 0x15e42d54a418a1a 0x29161f0842a9487 0xc2a523c3e10851) (w 0xf844c44a4990c6 0x223418149898192 0x29362c1859e9497 0x277a527c5970b55))) (q (q (w 0x15342a28243069e 0xed42d44a4f949e 0x1e241bd8597068e 0x27942ce4a51882a) (w 0x29442a685a50a8a 0x1e442db877f149e 0x150c4dd4a4f8b66 0x1e2428885ad0b56)) (q (w 0x277c2c185a294a3 0x15342a2824313ca 0x16a411e8a2a94a7 0x294c28985491457) (w 0x16dc3bf8a4f14a7 0x1672527c5b30f22 0x15141a389e5082e 0x203c52885ad0a86)))) (q (q (q (w 0x16dc3bf878906ea 0x1e2652785b30f22 0x28aa527c5830b51 0x1672515c54b0486) (w 0x90c4f289df0b06 0x203c2cd49e5847a 0x15fc2d54a518b4e 0x295e2bf85a894ab)) (q (w 0x1e4252cc64b0d2d 0x165c2a647918b66 0x2ea2cbc5430b4e 0x28ac52947898f12) (w 0x28ac2db877e9457 0x2ec3c887890176 0x1e2608c84788177 0x8723c8c1f30619))) (q (q (w 0xb2c3d34a2b83b6 0x296e33e84b894a7 0x1e9a52ec4c70a65 0xea429b4a5f88aa) (w 0x3400587568753 0xf343704a618f3e 0x299616485c494c7 0x2982533c1310619)) (q (w 0x10342b24a61800e 0x7d41864417882e 0x16ee2dd822694d3 0x228a469c0c911a5) (w 0xec41cc440d881a 0x11aa451c5330a5e 0x2982234c469067e 0xb84198446b8f3e)))))) (q (q (q (q (q (w 0x29ae136830a94c3 0x159a536c5b710a9 0xc22537c2650af6 0x11aa538c30d015e) (w 0x55a539c2e105ce 0x64c10f4a758226 0x87253cc60f14ef 0xeb41eb4a7b8c1e)) (q (w 0x29f6055817687af 0x15b42b2828504dd 0xfce1f9856c94ff 0xaaa47ec20311f9) (w 0x5cc1134a818366 0x78c10d4a8382ea 0x2a1e18a832a950b 0x1e36299878d0a59))) (q (q (w 0x16a4544c3b50951 0x183c10d4a8b8b56 0x2a3e12a8296951b 0x13d2548c2850b51) (w 0x13bc0dd4a938a0a 0x26062bc8980952b 0x16a254bc5110a99 0x11fc2d54a998a7e)) (q (w 0x159454c86b10342 0x274a20bc4170af2 0x1af220bc41709b6 0x166c14084d9142a) (w 0x2cc20b859f12b6 0x105e2bc85670aca 0xec629783b10a65 0x2a6603c80870db1)))) (q (q (q (w 0x239a54dc34d0785 0x7442ce4a9d810e 0x2a8629e852e953f 0x17ea551c0d712d5) (w 0x21c39e46a78d4e 0x2c0038672954b 0x1c3ad4aa78ffa 0x2a554c7b30016)) (q (w 0x1d1c0034aab8e8e 0x2ab4555862a955b 0x2aa60068aa89557 0x2ab6242840f07f9) (w 0x2aae3a3800d1555 0x2abe2d4841b0b11 0x343af4ab18b5a 0x2ace3e280070016))) (q (q (w 0x2ad60d880e30559 0x164a55bc3cd0971 0x19c41ac46bb8d76 0x1f1c1a687be86b3) (w 0x2aee26384f49573 0x280255ec0b10ad1 0x13e2557c541155e 0x103c1fc4abf8692)) (q (w 0x162649a85889583 0x24d611381ed0b75 0xd1426d84a90b4d 0x2a821a2c4dd0686) (w 0x7a41864ac383da 0x2b1e1408308958b 0x1be2564c1730559 0x1c2a565c73108aa))))) (q (q (q (q (w 0xab2566c7f108aa 0x125c3904acf8502 0x2b4e341819095a3 0xf0256ac389077d) (w 0x6c41564ad78712 0xb8c174800695b3 0x2b760f7830c95b7 0x291256fc3cd0ded)) (q (w 0x7d445146598cb2 0x2b8e0fa853295c3 0x2b02535cabd14d5 0x106c48e4abd890a) (w 0xdac0088030923b 0x442ea81808023 0x17560498095040a 0xc2a560c5b712d9))) (q (q (w 0x2b96142869500b2 0x2b9e11f82451555 0xf0c1b580130061 0x4e1e680950976) (w 0xc62d4891d0b59 0x8f439e85b70cf5 0xf1c2a285ad0922 0x215432583c086d7)) (q (w 0x258a574c389123b 0x207c25b4aeb8b6e 0xb8c39e85b715db 0x166c2ce8441055e) (w 0x293c2a484910b06 0x16dc41d4aef869e 0x90c36c873d079a 0x2bc6514844115ce)))) (q (q (q (w 0x155a579c2b912d9 0x2bc45554af583ce 0x1d4c3a44af195de 0x2be61c4847a95ef) (w 0x148257dc3d5068d 0x112c3694afd83c6 0x111c2d0874e8da7 0x7545554aff8882)) (q (w 0x16dc5794b018476 0x12fc41e85b095e7 0x28d608c8a34907b 0x2c0e3d3844b0e05) (w 0x2c1622384490e2d 0x1bea583c4550e11 0x2cc13a4b0988aa 0x15b2585c2850ac2))) (q (q (w 0x2c1c3f24b0d87b2 0xa141534b05960a 0xa9c0558274960f 0x111c3a04b0f8556) (w 0xad412689829623 0xede1db806a9627 0x52c0a885ad00a2 0xf044e4874a962b)) (q (w 0x2a641e68861043a 0x2aaa58bc7370db2 0x1a8a58cc243047a 0x1fe456d800b001a) (w 0x2c1256dc2e905c6 0x11aa58dc4410b42 0xd1a58ec243047a 0x2e40844b1f8b0a))))))))) (q (q (q (q (q (q (q (q (w 0x190403d85c29643 0x2c962c383469647 0x2c8650982e51641 0x2ab2206c4330819) (w 0xb5c53944338162 0x2ab60af8a6094e7 0x1af2008c1c30021 0x3ac56c46bd801a)) (q (w 0x133626b84cc95b3 0xca2557c18d155d 0xcdc3224b278b6e 0x2c860c78b208c8b) (w 0x275a50dc4591435 0x16d44ba49d78b6a 0x234001808e92eb 0x23e1368a6a811b))) (q (q (w 0x27f2535c4a10ca1 0x8dc4f249fd867a 0x2ca618a86c693cb 0xd341e680790785) (w 0x2aa63d98aa89657 0x1df639d897d0ef9 0x4da596c1b11415 0x12da09bc003000a)) (q (w 0xf3436b4b2f9102 0x2cce34183389663 0xd0c59ac4db083d 0x277a59bc4d70687) (w 0x6ea59cc2d5059e 0x167259dc275000a 0x1740fd4b3d8af2 0x7ea59fc52f0a5a)))) (q (q (q (w 0x1a745a0c05d0416 0x8444f8469d918a 0x2d0e0e48b0e93e3 0x2d162ce82850551) (w 0x1a825a3c00d1505 0x2004003800b001a 0xd661ac84f89693 0x14925a5c38908f9)) (q (w 0x2a409c4b4d8712 0x2d46360830a969f 0x14925a9c0e70551 0x15bc4ec466b8cd6) (w 0x15142c489d896ab 0x2d5e10683088b13 0x1c005800d02f1 0x97435e4b5989ae))) (q (q (w 0x2d76006817296b7 0x170a5afc5f70c51 0x170a5b0c10f021a 0x19742174b63818a) (w 0x8ec1208b5a96cb 0x280c01482a896cf 0x2d6c1544a0384d2 0x16a25b4c0290356)) (q (w 0xd5c27b4b6b8a92 0x2bdc2ab4b6d8992 0xddc1ba85a095ef 0x2dbe0d8822686eb) (w 0xaa25b8c9070aad 0x6cc1534b7381d2 0xaac0d68b5a96eb 0x10dc0764b778552))))) (q (q (q (q (w 0x26b64d685a096f3 0xbba5bdc2550531 0x72c1518b59047a 0x270c27984f70512) (w 0x141421b843d0b42 0xb4c16e8b5896fb 0x215432583c496ff 0x2e0e177859e9703)) (q (w 0x1c3c005800d0dfd 0x156237fc70f000e 0x1c35141e783ce 0x1a8e3fc800d0016) (w 0x1c3e16d81a70555 0x5d23fcc0771091 0x1c9a5c2c00d000e 0x55c42e8b878222))) (q (q (w 0x147c348821e9713 0x16a42a4859c9717 0x2bf43498556971b 0xa9c58e4693897e) (w 0x1a4e12a8692963b 0x86a5c7c5051409 0x674352c5570d4a 0x9545c78665097e)) (q (w 0x5cc5ac8b1d051e 0x1d6c11e89df03c6 0x5d448c86a30612 0x340058007154e) (w 0x15e42c18b590d7a 0x8dc5c6856f09ba 0x168a3adc23d0486 0x48c5c345a39426)))) (q (q (q (w 0x2bf43098296963b 0xe243624613833a 0x27962a489e48d8b 0x184e12a84bf0c25) (w 0x199430983091551 0x15244f28215140a 0x1a8c461867302ea 0x2c35e800d000e)) (q (w 0x14e42a2846b16b2 0xb8c15784db0a6a 0x184e3ad82e905b2 0xa5c30b85c91509) (w 0x2b6a30bc19d04aa 0xc2455486171232 0x5d433288c3154e 0xb6423582af02ee))) (q (q (w 0x1d6c17182e916b2 0x2794416800693cb 0x184c3ad82e905c6 0x2794416800a93cb) (w 0x1d6c17182e90c26 0x2794416800c93cb 0x1d6c17482e30c26 0x2d6416c8215171e)) (q (w 0x184e3ad82e305d2 0xb8c309823713bd 0xba611e875b05d2 0x184e06b80c70e11) (w 0x258a3adc5b30cf5 0x277e2d9882d88aa 0x125c3b349e58e0a 0x2c00680070cfe)))))) (q (q (q (q (q (w 0x52c028806a95b7 0x16cc41d405182a2 0x4640918718970f 0x1cec06487ac971b) (w 0x3243cc4b918e0a 0x1c42309c6130e06 0x1e8a5c9c19d018e 0x23344bb4ad795ae)) (q (w 0x2e5e3ad87f0972b 0x2e6610e885910b9 0x1992007c00b001d 0x1fd4005800d000e) (w 0x2e6e0ce8a8e8feb 0xf02553c00d154d 0x2e625cec21d110e 0x2a342fd4b9f80ea))) (q (q (w 0x201a5d0c19d151b 0x2e7a5d1c7a7033a 0x21c1e24ba583c6 0xa6a5d4c34d174f) (w 0x4443c54bab81ae 0x2ebe0e48226975b 0x214a550c1f11541 0x94c14e4bb183e2)) (q (w 0x3940ba4bb3813a 0x160c46c40e581c2 0x2b9440e8172976b 0xa2415382a90052) (w 0x21c4724bb7850a 0x2eee04381589773 0x1f6439284a30b55 0x137426c859a977b)))) (q (q (q (w 0x1e8c0ce8802977f 0x25b25e0c21f10be 0x9a42b44bc38576 0x24f60c6893c978b) (w 0x55a525ca4b08f5 0x2f260918bc780ea 0x14ca5e5c0750e81 0x11444c94bcd872e)) (q (w 0x6dc07182aa9327 0x2f462a78b0e979f 0x86c10e80170349 0xafc15a85c4802f) (w 0x2f4e1cb887e834b 0x5e2df85ff002d 0x16e22ffc1f91175 0x14142ce4bd5823e))) (q (q (w 0x2f66088872497af 0x2f6e119822d0ec5 0x2f763f28b05170d 0x1f925efc0d30b71) (w 0x2e414682e51786 0x8b411987630afe 0xa363df85b70f32 0x279a480c56f1201)) (q (w 0x11343204be19152 0x2f962db8b2897c7 0x1efa334c66912ed 0x1eb4146872517ca) (w 0x15e431387e4851b 0x1f6425185ab0ade 0x18bc40888251032 0xae42db832d0c5a))))) (q (q (q (q (w 0x20443c54be78f32 0xc5408883250c5a 0xae43a08be70e4a 0xbe44c143258f32) (w 0x1c24309832485f3 0x1d043df87ad051a 0x284c29f84c8851b 0x1e2e2db86c6864b)) (q (w 0x10142bb4be78f7e 0x34c02285b8880b 0x206442e89a9019a 0x8cc3b14be98246) (w 0x2ef42c185ad0422 0xcb415b85bf17d2 0x2f0c2e586330fca 0x1f3c2db8a6d0bf6))) (q (q (w 0x1f8c12a87610fb6 0xc44189813d0f32 0x1eb45f387410f7e 0x2fa650985a097cf) (w 0x2fae17685430a26 0x195a5f6c28d17cd 0x9543a08bef8222 0x1efc18a87990fc6)) (q (w 0x1efc5f687250b6e 0x1efa5f6c7ad051a 0x2f865f38a4317c2 0x1d045f08bef0e49) (w 0x16dc3d68bed0496 0x5741db4be18f7e 0xa140a5814f0b5e 0x2405780a7031a)))) (q (q (q (w 0xeda138c27704e2 0x52c0a7815d0426 0x29fc00480af014e 0x16ac2d6855f1616) (w 0xc5439280af84e2 0x1efc3d68bed17c2 0x95414687e28427 0x9c63cc87ad0496)) (q (w 0x184c15c85b71305 0x1efc3cc82130e12 0x18da109c2710e82 0x11c13bc401073e) (w 0x12dc25c80cd01a6 0x206442e89d108f2 0x18942e5864f1102 0xd7409185b70602))) (q (q (w 0x1f3c2518a070fb2 0x1d043b087dd0fb6 0x444437428d8922 0x16dc19587be876f) (w 0x1e641468725076e 0x9da146c7410f7e 0x12e406680d3008a 0xc144e88479096e)) (q (w 0x199c440815502ae 0x18b431888110c3e 0x22344e842778246 0x16e40228047060a) (w 0x5540ab80cd01a6 0xf7c22b40458246 0x233433a8479096e 0x1f8c02285eb1022))))))) (q (q (q (q (q (q (w 0x16fc0c086531172 0x22a415d82b708ca 0x1d843ed87cf055e 0x48c1ae80f10f32) (w 0x9dc19687bf0b6e 0x281c3ec835d0b6e 0xc5418887250946 0x1f6c3e7828d0626)) (q (w 0x1efc3cc87610fba 0xcb2022c4910e82 0x1f641ae85b704ee 0x1f6c3e784a3140e) (w 0xae424887610fba 0x4443578bac84ef 0x1c2413b8725062a 0x1eb41388213008a))) (q (q (w 0x1163a087bf0f32 0x26a2109c0b50295 0x12443ad4271824e 0x11611b804484ef) (w 0x19ea146c34f0ec5 0x2ecc32b435d892e 0xede2fd861b04a6 0xa5a1efc29302b1)) (q (w 0x56a15fc2bf032a 0x2f522d7c221052a 0x1abe2df86538236 0x23ea437c0cd17bd) (w 0x7740f0819b032a 0x12ce22884b2911b 0x28ba353c1e30d4d 0x94c47d85c31666)))) (q (q (q (w 0x2cce2db89e6945f 0x1a9a5d6c7bf1152 0x105c46187e10496 0x13ec27384bd1767) (w 0x1a140ce85790b3a 0x87a5eac7990d9a 0x6042e08bdf802a 0xa740f081dd17c3)) (q (w 0x2f543f1825505fe 0x2c9c15782b70562 0x1884319860f0c36 0x1f3c36585fb076e) (w 0x6742db87610fb6 0x14fc21a4b278f32 0x2eb25eac4651426 0x1143c187ad164e))) (q (q (w 0x2a143f04b278f7e 0x17ec3078bb3098e 0x14fc4624bb38fbe 0x1a9c0ed8a130fc2) (w 0xa4417f88b90e12 0x2ccc31082af0572 0x2ecc3cc87dd0d96 0x1143c185b70fbe)) (q (w 0x10142ad4bb38f5a 0x1ad426084058aae 0xac42df85c50c6a 0x7741938be7856e) (w 0x1884483863305fe 0x95435386cb0bf6 0x1d843ed8bb30fc6 0x1143c187990f5a))))) (q (q (q (q (w 0x105a193c58b0b6e 0xc9c5d64bb3898e 0x86a193c7bf164e 0x21964328b2785ee) (w 0x6742fd860f0c36 0x240427a4bad8b6e 0x14da480c4c70ace 0x14942908bed8746)) (q (w 0x92c17b89010fc2 0xc4c3ed85c50d3e 0x2c125f7c3110ec2 0x13ec5038595015e) (w 0x131c48084f50ce2 0xc5439285b70fba 0x1f943df87ad064e 0x12c3c240af9152))) (q (q (w 0x1f840f185251352 0x6445f78983015e 0x6540c085bf0c6a 0x209443281930336) (w 0x1b34495860f0c36 0x16dc2a786cb0bf6 0x2eb43ef83110626 0x1efc19387e51152)) (q (w 0x1eb43cc80450f06 0x2be3e787db0ec2 0xfa42e081e104e1 0x155c2ad85710142) (w 0x9c631e86cb120e 0x12c5ee83a90a45 0x27406d85c101e2 0x13040f189a90ca6)))) (q (q (q (w 0x179431a869f04e2 0x66c0c085bf0b8a 0x24ac30d8a8f057e 0x95436585fb1306) (w 0x1f3c5d680af0fc6 0x1e0c3cc87610fb6 0xc4418985b7008a 0x1f943df87ad064e)) (q (w 0x14e426440af9152 0x290c25284a30342 0x36e26f857913a6 0x2ef4204840b1115) (w 0x2842ac856f0aee 0x78417d80150b82 0x171410d821f0d6a 0x2a3c14e82b70302))) (q (q (w 0x186c06d87e304aa 0x1b2c2fd89070c1e 0x1d843ed87cf033a 0x1c9418883130b6e) (w 0x1a5a06dc58b062a 0x11043f08afd165e 0x6842cd84bd098e 0x129450384a30a16)) (q (w 0x274c52185350922 0x1f7c2db87dd0af2 0xa5c5428be68817 0x24c23c2c2550626) (w 0x12c3ec85230946 0x28f45de4127824e 0x49c2e081250146 0x101426081e31352)))))) (q (q (q (q (q (w 0x16fc2e286350d6a 0x1e140cd81950302 0x24ac483860f0c36 0x1f8c12a86cb0bf6) (w 0x1f6c3e780db0816 0xc4418985b70ec2 0x2bc2c583150e4a 0x1e643d687bf064e)) (q (w 0x1d02057c0450f06 0x4443a040db82a6 0x6410f41258e4a 0x694341833909d6) (w 0x7745178bdf0536 0x1f6c3e7884d03c2 0x2f82193c19d0ec2 0xa740f081dd056a))) (q (q (w 0x1f3c17f82bf052e 0xce60ce87610fb6 0x2a1419c8255064d 0x1884307861b0d0a) (w 0x1b2c2fd86cd076e 0xfdc5e94327833a 0x11f433887d9035e 0x15041c083470ec6)) (q (w 0xbf44628a5d0762 0x1cd41ec821b03b6 0x1f7412583530ada 0x1f8426388550c9e) (w 0x1f7c2fd860f150a 0x87a0d7c5b3064e 0x195c17ec29d01b6 0x17ec30d860f035e)))) (q (q (q (w 0xe2c49941af8b66 0x2bf429a85ad140e 0x49c2e086810322 0x240418187e1024a) (w 0x92c1298291111a 0x1d843ee87db0f9e 0x66c0c987df0a9e 0xce62638918824b)) (q (w 0x1a9c17f87e103b6 0xc9c3ef81af024a 0x2094365892b0c42 0xbf2092c5b30d9a) (w 0x15cc2ab41af84aa 0xbf634081810982 0xbf42e0811b0e81 0x7840ee81af0336))) (q (q (w 0x249c35382ff057e 0x186c09287e304aa 0x17ec31089070c1e 0x1f6c3e783270d96) (w 0x1e0c3cc87ad0ec2 0x4963f285b3008a 0x90c3b1853914ad 0xba409241af847a)) (q (w 0x77410d4125815e 0xc9e0ce8b2685ff 0xede4d480db0441 0xa740d787e103c6) (w 0x17ec307861b064e 0x6be0ce87e50b66 0x6ba193c0b304dd 0x49405787ad05d2))))) (q (q (q (q (w 0x6be02287830f32 0xede2fd860f076d 0xedc0f0886f0e81 0xa7415f82b50b7e) (w 0x186c17f8a8f057f 0x1f942d985fb0c1e 0x9543b087db0f9e 0x6740d787e305d2)) (q (w 0x1143c187990f5a 0x183c59341af815e 0x4943f285b30bf6 0xede3d680450f06) (w 0xbfc1db82bf052d 0x1e643b087db0f9e 0x186c30780450f06 0x1eb43f285b30bf6))) (q (q (w 0x2bf40238956857f 0x826104885f0a46 0x64457e8bed0a49 0x16fc2e286350d3e) (w 0xa4448087e10412 0x92c126825305ee 0x1f7c3b087db0f9e 0x153c0ca819b0326)) (q (w 0x127424f89fa8323 0x19c43a081230fb2 0x14da126c7dd098e 0xe8c02585c30d3e) (w 0x1c92129cafd0a4a 0x94a08bc117024e 0x27410485c315a6 0x45c3b087cf0532)))) (q (q (q (w 0xc644b88724824f 0x18a408a83208413 0x8242df85f70b72 0xabc16082b50e12) (w 0x1f8408b812704a7 0x1f6c3e789a9049a 0x24ac3ef83230ec2 0x17ec30d860f0d96)) (q (w 0xce43f041278a9e 0x64409381db03c6 0x183c365892b0fbe 0x64c36688250bf6) (w 0x872093c1950336 0x26a42fd860f01b6 0xfa20c8c5b304aa 0x156c08c81150ae2))) (q (q (w 0x18a426083210aae 0x6942fb863d0d06 0xb04384820905fa 0x64417c8b13055e) (w 0xc8c3b087db0a36 0x9544d486cb120e 0x36c42f41198b66 0x17ec30d860f16f6)) (q (w 0x1f8408b82530b66 0x1f6c3e789a90232 0x1b2c49583230ec2 0x36e3f182550b66) (w 0x156434185730b89 0xbf413880a10982 0x1d0208bc6cb120e 0xbf42e0811702b6)))))))) (q (q (q (q (q (q (q (w 0x7840ee82fb042e 0x1f8c12a80db03c6 0xafc0cd8195024e 0x215436585cb120e) (w 0x1f6c3e787e50b66 0x1e0c3cc87ad0ec2 0x6bc09280af008a 0x1d02022c0af05d2)) (q (w 0x216410e40af8c26 0xb4c16e876281b7 0x17e43308456822f 0x82c10885308233) (w 0x49e1e98afa824b 0x56e122823f0ec5 0x6463ec80c11031 0x66e3188881156d))) (q (q (w 0x16a20d2c5b70656 0x25d438441af8512 0x16dc41a862d0fca 0x16dc157896c8413) (w 0x18fc0e3832c842f 0xf4422683130c5a 0x258c0d28835079e 0x9e428084910eb6)) (q (w 0x8cc11c87630dd2 0x1d843ed87cf045a 0x6963f285b70f5a 0x9841a98b750991) (w 0x64415441c797b6 0x16a42d682850946 0x3720c8c0450f5a 0x26140ab80a100e2)))) (q (q (q (w 0x148417b82fb0ab6 0x152443987df097e 0x211c022828f0a6a 0x1b2c483892b0bf6) (w 0x64411c86e90f5a 0xc4c16481810bca 0x1b1c19682790e4a 0x1d843ed8bdb1652)) (q (w 0x17ec42388350c5a 0x130c10480f10f5a 0x6943f081c70fc6 0x1f9402285b7042e) (w 0x293a038c7bf0e82 0x1145ed8a1d0a92 0x37c43f407180e2 0x6962a089d28323))) (q (q (w 0x2cf4521837b140d 0x1c43c141c79172 0x8262c4876280e3 0x6240228261135d) (w 0x9342658b3e849b 0x1efc10b8215031a 0x16b2126c0710a72 0x75443883c704ee)) (q (w 0x26ba129c5390ec6 0x82c48c89d90abe 0x1c410a8253030e 0x1efc10b87e5008a) (w 0x16240fd4253849a 0x132c48c852d00ba 0x1c410a824d04a6 0x131c1ed424d8a72))))) (q (q (q (q (w 0xc0c4e4847a84a7 0xcac316861f0cce 0x1f644a88725062a 0x12443ee849f140e) (w 0x9de1ea893284e3 0x14e43df824904e2 0x1eb40c4818d0a02 0x1c410a87bf0b6e)) (q (w 0xa4629c869c84e3 0xa4402282171685 0x8541488209042a 0x1efc038824d04e2) (w 0x9360c984e88413 0x2f2c138c2450dd1 0x16dc2fd860f10be 0x10242ba42918f5a))) (q (q (w 0x1d8a15ac5910b2a 0x2f2c37442918522 0x183c11f885f057f 0xa4217bc7ad0bf6) (w 0x14da148c04507b6 0xc4416482f986ca 0x18b4363832d0626 0x2bf429283a3106a)) (q (w 0xbdc14887e3097e 0x78c3f287610fb6 0x1eb4365892b0fbe 0xa463f084c90b6e) (w 0xc4419682c9002d 0x1b1c316860f0626 0x1d843ed88350bf6 0x1f942db8045051e)))) (q (q (q (w 0x5e26f87ad03c6 0x1f8217bc0b90295 0x1efc1048291002e 0x2d04296401780e2) (w 0x14e44ea84cb1232 0x276408b4209842a 0xa463ee8579038e 0x86c1d1819705f1)) (q (w 0x24ac2e48afd0a4a 0x1f8c25f86cb0b62 0xc5418887250522 0x1d843ed86c70626) (w 0x1f843d681e3008a 0x65e2db87df0412 0xdd425c82af103d 0xf1c2d680310922))) (q (q (w 0x16dc3ee853910e2 0x2702104c1970a0a 0x13cc3b18545131e 0x1c9420584c3137a) (w 0x287410486c7062a 0x1eb40cb84df0a0a 0x1c400b80450b6e 0x11942d040178f7e)) (q (w 0x14c2038c2df0a16 0x21c42e417d82fa 0x8261358382832f 0x2c3a148c3891251) (w 0xaec19442fd834e 0xc6603b8a3085ff 0x862190c84f0439 0xc3415581db0326)))))) (q (q (q (q (q (w 0x55c0ac810b0182 0x24da19cc60f108e 0x2c564436583e6 0xe0e5ad800d000e) (w 0x8821d1c0871461 0xc321dbc15910b2 0xf2c46543cf841a 0x202a1e8c34b1326)) (q (w 0x10ba1e9c34d107a 0x123a1fbc333066e 0x29ec2fd43fb87f6 0x102e15b832c8813) (w 0x14de06b88a51369 0x204a18fcb5f063d 0xd34482457180ea 0x15d615885be8ae7))) (q (q (w 0x164604380db1461 0xd2c22283cb12dd 0x2ec55288e68697 0xce42fd45958e7a) (w 0x12dc22386f68bcb 0x2cc451c45f7956e 0xdf401f45f98e62 0x18a6572800a8c3f)) (q (w 0x192c31ac4250785 0x18f642a883b11ce 0x13ac1c081db1341 0x6741a68ba90442) (w 0x1a060a2830a8ccf 0x167420a837b08cd 0x294c38144678b3e 0x24e4383469d921a)))) (q (q (q (w 0x32c37d469f921a 0x2eea353c4210c26 0x2c5c247358192 0xd3c52182728f0b) (w 0x167a40fc129028a 0x1aa42cc58305ca 0x2d40fe814f0a7e 0x16b4139820d0012)) (q (w 0x2ac082406b9486 0x22e42c082731042 0x216401b82ed12b6 0x21ce20183fe90cb) (w 0x1af233cc6790b59 0x21fe5df885910ca 0x412445c517068d 0x11e2446c03705da))) (q (q (w 0x2d62211c64f0846 0x2c09c48a592b6 0xf840f348cb801a 0x167c2b787430e9a) (w 0xc2445f81749203 0x14fc50949059346 0x24a61f18346921b 0x16842c08511140e)) (q (w 0x67445349378b3e 0x1ec43788b69273 0x11ec53a8401073e 0x23341b1884708f2) (w 0x1b2c33d85fb12c6 0x1ee0898497130a 0x10041cf80811645 0x11e423d8a7507ce))))) (q (q (q (q (w 0x258c4668363108e 0x125c365867b0bf6 0x248c25b40818226 0x18c441288810b26) (w 0x91435e49518c5e 0xce24b7c23f12af 0x202a4d0c633141e 0x14e437949bd8a72)) (q (w 0x1f4c3b780809383 0x1f4e404872d0fee 0xe0a4fdc349148d 0x261250ec2db05a2) (w 0x108e4b188550846 0xaa2517cbb70b51 0x124435d4a1d943a 0x1aee2d485ad0ade))) (q (q (w 0xc2251eca3f08f1 0x1ac1854a2b9456 0x128c098834f00d7 0xc3251fc16714ce) (w 0x294e10685ab0906 0x1e1a52ec0d71539 0x29c23c3c18d041a 0x21fa538c00903fa)) (q (w 0x5742a185451426 0x82c1864a8589b6 0x123c1c88a70956f 0x3f44748a13093e) (w 0x2cc55b887f08ca 0x293c4e982730266 0x12b451f815d150a 0x2d4418440fd8842)))) (q (q (q (w 0x1682538cb570723 0x284c542c2ed03aa 0x120c1a787851593 0x108425683090616) (w 0x29c429f8b5709b6 0xc2a57dc0fd15a7 0x2a9a589c5ad0906 0x35c4734aa78ffa)) (q (w 0x2d643c2852e9647 0x3f457d8b12964f 0x1e5207ec421095a 0x2d5c5784afb94ba) (w 0x143419281a0965f 0xbb44ad8b3d08c6 0x136c2bc82650d7a 0x2d0621084ac864b))) (q (q (w 0x2adc5a1c4831125 0x2164232849e96a3 0xaec3704b5f869e 0xf3441d4b858dee) (w 0x7f25dec447175b 0xf3c247805d0a52 0x16ac18585ad098a 0x2f2e53384a30262)) (q (w 0xe8e3d383a30e9d 0x1d3a5e9c2bb13cd 0x2f7605d87a714ba 0x2f7e41b892312c5) (w 0x14dc2d5869515cd 0x92c0858483060e 0x16ac262848e97c3 0x2f9c2488aec97cf))))))) (q (q (q (q (q (q (w 0x2f8418681fd00ba 0x2bb61c884470576 0x1d5c34a8245000d 0x4d409983070b56) (w 0x29ec33e43078906 0x1745f38491096e 0xc1c18681db03fa 0xe445768739010e)) (q (w 0x29b2183c4470176 0x2bb60ab87578b96 0x288c3204be18216 0x258c42383c90932) (w 0x2f725f3c5fb1076 0x136c2a28539060e 0xa7413b8ba2860f 0x2c4c2d6824b093e))) (q (q (w 0x17b42e387a71002 0x1e9c3a783a301ae 0x111c15d86ba84ef 0x19f40ed8a7a8d77) (w 0x124424184b7061a 0x1ce40438bdd8b5a 0xc1c13b84470d76 0x2bec39e4bed8176)) (q (w 0x2f2c0b380bb17da 0x3f607e88d91682 0x123c02e852904fd 0x16ac52185ad125e) (w 0x9fe53384a30262 0x15141c8825d12ad 0x14a616f88e90a72 0x2d6c07181ef14f9)))) (q (q (q (w 0x168401c8517020a 0xb7c4748a13068e 0x128420d830d017e 0x16b42d48b130906) (w 0x108416f88eb04fe 0x5cc1534957949e 0x29f6003800b14cf 0x9fc0b3852912ad)) (q (w 0x12b407e82df11d6 0x1e437245298842 0x9a41e78ab092af 0xf3e44a830b0d7a) (w 0x60a57dc2db05a2 0xaac12e86bd16d2 0x26143154bed8552 0x224c5f680c101c6))) (q (q (w 0x23ac0858483026a 0x9141e74bed912a 0x2fb65f6830b04ba 0xf4e40683d3100d) (w 0x2f2c0b388d917d9 0x2fb607e8b410a52 0xe0a5f7c0c11539 0xb4444a83cf1686)) (q (w 0x2d045f680f905b6 0x208207cc0fd0a52 0xf7c10f40fd883a 0x18cc3078847065a) (w 0xf7e1b08118879f 0x12b220ec35b087d 0xf3c52d4529947e 0x183c4284a3f879a))))) (q (q (q (q (w 0x214653685fb0b96 0x9f410181c1063d 0xcb4195821d043e 0x12e433e86330c1e) (w 0x1e743aa86e1079a 0x2d0642880ba94b7 0xac418fc203063d 0xcb4205832b043a)) (q (w 0x12e433e86330c1e 0x1ccc3a286d9079a 0x2a6417a8a5b1682 0x28a45594b418176) (w 0x211c0ab810b156e 0x1b941e684b90cfa 0x2ec54c8b410e7a 0x1f9c238827a9683))) (q (q (w 0xcec31c84cf0ff6 0xd8422b86630cc2 0x12ec19a83a1080e 0x19f435683c10786) (w 0xcee1e683cf0c9a 0x21d2035c06b0619 0x1e1429f82ed1116 0x207c5ab83090722)) (q (w 0x16ac2d6858100d6 0x59c09e8b410922 0x14a42308859177e 0x28fc5e186f688af) (w 0x14a609e82f514b6 0x1f3437283cd0eb5 0x245a294c0bb0a52 0x1ce43a786d90336)))) (q (q (q (w 0x2ec54c85290e7a 0x14a63f383fe8337 0x14a41c48bc31379 0xcd41d0840706c2) (w 0x19f41e083c30976 0x18e61e683cf0c9a 0x2f7c32584af0781 0xaec4e0838910aa)) (q (w 0x16b431c86f70dd6 0x14e456b46398922 0xb1418f46618c9a 0xcb4195821d0592) (w 0x198418fc6330c1e 0x1b843cd87a7079a 0x16b431c879d0eaa 0x11d448e46398922))) (q (q (w 0xf342fd884702ae 0x18e631c87c10dca 0x1ce4331cbc30e9d 0x66c31c873d103f) (w 0x59c54c813d1796 0x66e22b80bb05ea 0x28a429881f11565 0xe041c487c90a72)) (q (w 0xbb401e810488af 0x1ac5598147140e 0x56408580c1156e 0xf04326884702ae) (w 0x59c39e889108ae 0x12ac1e6807910b2 0x1f143df86e508c2 0x3e40cd88d90b6e)))))) (q (q (q (q (w 0x173c316403d8176 0x51e5a8876280d7 0x12b43ee8b5f048a 0x384052888c8337) (w 0xc2418581390f0a 0x2164255887f117e 0x19a453a40a588c2 0x29222bc49701c3)) (q (w 0x2962558345047e 0x173e3c288cb061d 0x2960ae80a50335 0x2f8a035c06b0659) (w 0x12dc5b086398792 0x22040ab89930972 0x19a631686311022 0x21fe05d808700d5))) (q (q (w 0x222e24d84990c81 0x18e625c8639096d 0x1efc454887f0e81 0xaec035487f91b2) (w 0x2ec0438731111b 0x8744f08b489123 0x25dc4de85a9048a 0x17ac2f788cd0b92)) (q (w 0x21c3f8849714ea 0x21c448888d047e 0x11aa446c4ab0176 0x14e42d482450afe) (w 0x1e9446689770f46 0x125c53a80810bd6 0x1d543cb879b0e3e 0x21c11f888d0f3a)))) (q (q (q (w 0x207e40f80bb0956 0x1c8c39e807b0f81 0x1f0c3ae87bd0f2a 0x2ec25588d9103e) (w 0x1ce45e9874e80f7 0x29403d887e903f 0xf607c803d02ba 0x23ac0b3827f0959)) (q (w 0x24dc0b3407b85be 0xb7c474807b08c2 0x3e40cd407b807a 0xff421f40a580f6) (w 0xcc0dd8a1b09de 0xaac0e780fd020a 0x39c43a82690b3e 0x2942558b5308c2))) (q (q (w 0xb7c475807b02ba 0x2f2c256407b807a 0x223653c82aa814b 0x29603d80a502cd) (w 0x171433e89930c71 0x1ac15782c90672 0xce6043831b063a 0x19a4417801b043d)) (q (w 0xce419588130c5a 0x1d843ed87cf010e 0x2ec3a0815d0e4a 0x19d44c9888a8673) (w 0x55c16488110b8a 0xc6c18e814100d6 0x639810e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,564555065922452710034360025104),(8,1188999232510689289),(9,7140235206648326814401511737663502),(11,117660630597718),(24,129757674610888),(29,954875282531164297),(30,7084391997502022492313),(34,117660227911766),(40,66498447125093785481150608),(53,56522004726231548821757966),(56,1121523314298642585),(61,9187343342651827298457),(64,2596433185702952546779035680890909),(70,11678122127),(71,134156727574675),(82,64684615741375763950280848),(87,963870386016665623),(93,1425454),(109,157783073046542),(112,3948017612969421807630),(114,968367938397724810),(124,7084391993103103500375),(126,134702188167317),(139,9187442420744721891414),(140,2434136767347830231678982132613144),(146,15772237997),(147,125358554357905),(155,102265051635847),(163,8080637777421459062870),(173,117659824955478),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(190,12323488019954065342478),(192,14905419600110310195234),(193,92918531571846),(194,95117554827398),(200,64684283546847403920375894),(203,1288079525166833695),(205,9187442421842220032086),(208,9003105606939157643476),(209,10847144907794660253702),(210,136905507037357),(215,15839207605),(220,819750800968704134),(221,1035923583082487942),(222,1035927981128999046),(227,1121529913180356765),(243,576524531696025650),(253,837765199746654346),(254,1053937981860438154),(255,1053944578930204810),(259,9187519004480590168217),(260,1094498968963309715),(265,8117288054694580789395),(267,1515585),(294,1612380482799722566),(297,1094503917570941109),(301,14757656497436332810258),(311,837769598330101906),(312,117659086274576),(313,1089971177462849682),(314,1089973376486105234),(315,5030621955599745490548040221253679),(317,112443752355270242096283730),(319,9187464954686045659282),(326,9187469458284666486870),(328,13355929156955450859567),(335,6899915550115495256198),(346,931043344366741608341088698420),(351,963849490866233359),(358,2434136757675242939008448914014232),(372,2040001),(376,9150454355355659141272),(379,8117382631936224346265),(380,32946918275615548856664098),(382,73146875104243433854066857),(383,11806492734451232505911),(387,41210875342682718710370587575602307137),(396,1288077325875011601),(399,71947061719899554085623178842228359182),(400,1360189902138236942),(402,5050921701805257186832519118815385),(403,950361788171845811),(412,2386434297862853479628917855333103707550826561),(413,22107643220101058645687465992903212561105347026958),(417,129207986045146),(418,15369715868),(421,70374583246870),(423,16711909557),(425,133605830860978),(428,1040455773099180166),(430,70374851739677),(434,102816082534539),(437,14027169822),(442,136903225057464),(449,68915671624575129729958038),(453,127007620407462),(456,1053945129088696492),(465,10552654602933063311407),(468,200118431785004),(472,129207784546474),(475,1734183115005848895502),(487,130870942632530693310373902),(488,576527278595973134),(489,614091408131747426202198663206),(491,114912589840528),(493,133605830877365),(495,2434136767347830231678982065504280),(497,1802445),(500,12470404365078758055954),(501,12470512451469814947858),(502,12470512453668838203410),(504,9187573048775831871688),(505,1094498968963571890),(507,188022327369750),(509,599229478014840648822615654546),(511,247616118703174372530829410332),(514,112443752355270242096021554),(516,70371898638350),(517,1441222253865263145),(518,119861331779735),(523,136905507037410),(526,69521204589670402100478086),(527,1062978719844090060),(529,4722780864068981088282),(537,133055739748507),(538,9187573053174482428104),(555,481935189988319246),(557,1026940026482163865),(563,9187577548526832779416),(564,136354006220952),(565,819754099772031030),(571,604188190048919287659426971739),(590,129207784661197),(591,125359158419656),(601,12987084355170455912521),(608,194620672491619),(609,16242262243),(610,136355885244595),(612,15705358563),(613,16242229475),(614,1090000867430719627),(624,183624683593798),(638,1040432130579177622),(640,1925340),(641,1621361843598065704),(652,9150648036531136757960),(660,539769967974524117407022727196),(667,3209985700644520189978),(675,14765629613),(680,134702725243034),(696,38688024574639534078345233),(697,13208332681419566800943),(698,960671696029278924051612762146),(699,1675405039931916340),(708,136355683664045),(712,391843407305457695),(714,864786794557210646),(715,1121517268058636493),(721,75264635327079107953885337),(727,6125995818629887504838256025092110),(728,3473536),(732,14351864145614343323654),(733,8633913992245169733770),(734,14499438098204019736582),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(739,3449143),(740,3481903),(741,3514655),(742,3547451),(743,564566551271195432012400099484),(745,3252489),(746,3033037474736217297268485768767510026496647182),(748,3318029),(750,3481873),(751,3514641),(752,3547409),(754,56524071293032142739857422),(755,3449113),(756,828762948495417479),(760,70370824765454),(761,2351232),(762,14499591230488700059682),(763,12987624799772540108887),(764,106394622413788642609389596),(765,3539072),(766,102816082608267),(767,129207314636939),(769,119311374540951),(770,12550750235),(773,2482304),(775,3547439),(776,1121530463137759433),(777,963870386016215063),(778,2029367053930761338902),(779,34760565381055563587575855),(781,3547447),(782,783706608773414958),(783,1049431081818857606),(784,3416379),(787,1693419988129865753),(788,9039931519648602062987),(789,80273610948638),(793,3547457),(794,12322825909438941159438),(795,2028448957264014187361744988487686),(796,2085293920741078691710897632459950890938523677),(797,1925213),(798,576508586428194830),(799,14942313105852063088706),(800,15052993570294320398402),(801,127008761372873),(802,282280555275775397087943393298),(803,529896368500471543287483908110),(804,3481935),(805,3514703),(807,3514715),(808,15772385485),(809,117570471193471488694116358),(811,576493741612089370),(812,38689869393186286190911510),(814,3514711),(816,130572733094776054525378574),(817,1116963080694587422),(818,1035908187906162790),(819,59489727883969416891060132424032968718),(821,1562807901146923050),(822,1012735900393173226457181380626),(824,127008761258150),(825,1089951383434608754),(827,188568324718606),(828,15838740568),(829,8590688336),(831,702641815480746012),(832,995398333932773533),(834,3449191),(835,3481959),(836,235850613440526),(838,13208927217044593328198),(839,13318846477486608433158),(840,2973999),(841,287236849716500806075570118703),(842,134702725243050),(846,1116992773347090489),(847,1116998270905163831),(848,1116972981198831736),(849,1053941280395296874),(850,35063091961341453690814502),(851,819738700904062999),(855,16616688732437931716369072554770653190),(856,1121521666105204940),(859,837771247530205330),(861,8707439730069504270391),(862,1026919683100868776),(864,1053937981860438171),(865,2629760),(866,3948017612971300872214),(867,8590467132),(868,576511335945879578),(869,3408000),(870,3440768),(871,101167351906343),(872,576509136654090262),(873,38690090862199362336251929),(878,9150621013832518705352),(879,12618090908207934595091),(895,810742502202212376),(896,8966180598543021744346),(903,824254950418882710),(909,133605831188693),(910,133606502326451),(922,1288077325338140697),(936,12618090917005437370455),(937,1089999759597133854),(939,2351169),(941,8120926288),(943,864771402066083904),(945,963869287847886934),(947,981864992377716826),(950,1012721393541574235948121702410),(952,2842752),(954,134156726853715),(956,15772360905),(958,837765196792938522),(962,1026919682631098536),(963,8929291587603662266541),(964,12765561280206010277917),(965,532540),(966,8670987639222433071242),(968,102816082509963),(1001,599233706930532178887803527199),(1018,1035926881885814886),(1020,576510784042164241),(1031,125359158403281),(1032,3383583),(1033,4722659249832853684238),(1034,7895602824300059607054),(1035,4722659247633830428686),(1036,1288079525166702614),(1037,10552654622728702066710),(1038,102816283811987),(1039,9150404786065225777182),(1040,116560246309013),(1041,12550815771),(1042,3449209),(1043,3088705),(1044,4722911482203211309112),(1045,1094503917638443206),(1046,70376865103897),(1047,3383599),(1048,576509132895633425),(1049,194065882857486),(1050,3383424),(1051,576527280542253112),(1052,2891904),(1053,8590655568),(1054,4722884455657577693222),(1055,824256599686439062),(1056,576527279736946744),(1057,4722659249833927589902),(1058,100615380738099),(1059,3547423),(1060,576510784042164238),(1061,1058448728514674830),(1062,1360143716006092842),(1063,12550619179),(1064,6899658780056958001166),(1065,133603213631658),(1066,3506304),(1067,2547840),(1068,136903694655641),(1069,101167352135703),(1070,1288079525166702606),(1071,1360145915297783822),(1072,11142671185715952599054),(1073,1094477525801844870),(1074,616559428273799646957976887441),(1075,7933005284633293947047),(1076,1288059732078305294),(1077,837771247731761298),(1078,16375980203),(1079,117570471175457090184601610),(1080,15772483792),(1081,247616118703169868931202039836),(1082,1121523864993988761),(1083,136905506832562),(1084,15772434634),(1085,869297544836251801),(1086,136905573990601),(1087,74961296887364501527445590),(1088,3514721),(1089,2892097),(1090,2744448),(1091,2744623),(1092,157788509274192),(1093,15052993575241854238749),(1094,15975709130779288526862),(1095,105565599572026),(1097,1802413),(1098,229),(1099,1292563883072208918),(1100,1876188),(1101,3449175),(1102,2810143),(1103,3247018808627060531226),(1104,133605830910133),(1105,1058470171877130378),(1106,9187577551825501847724),(1107,70371898605582),(1108,9150548936445525671993),(1109,1040432131183337622),(1110,1117027414004408500),(1111,136345415245854),(1112,1117010367546597430),(1113,1121530462063755417),(1114,1121496924475826326),(1115,14315123807345938333762),(1116,136905506881720),(1117,120409073991819),(1118,12550815917),(1119,12550815883),(1120,1062978718233223343),(1121,136905506963634),(1122,1094504467595583658),(1123,3383631),(1124,4722780858020794720273),(1126,3416411),(1127,136905507012824),(1128,2744607),(1129,3247018808625449869326),(1130,1121524414682021974),(1131,16644055070),(1132,16644571265),(1133,136351656714294),(1134,136354877939814),(1135,1044962120432017583),(1136,1040432130981970062),(1137,16309330130),(1138,211690075287896078),(1139,70370824732686),(1140,16711983288),(1141,842274297670213779),(1142,1121524411998199942),(1143,8966180598542149247180),(1144,1116994424628682904),(1145,3449203),(1146,8080516165936191045776),(1147,102816753819802),(1148,1400645325454360590),(1149,16616688732438838669006218255830958086),(1150,16616688737389691836617105506075492358),(1151,2170465435547780508135207559380998),(1152,5050919220182707050785755313356830),(1153,113643749955256794804297784),(1154,842274297670418578),(1155,3416435),(1156,11142315338119445266446),(1157,11437445227251558137903),(1158,9187546031026962374809),(1159,9150422825756194070571),(1160,136905037242576),(1161,129207784136843),(1162,129207784038539),(1163,1441222257623441463),(1164,15772434602),(1165,1802357),(1167,864757652734271518),(1168,14765433011),(1169,958557),(1170,3481963),(1171,11585073225236054728730),(1172,125359091253448),(1173,3416427),(1174,1933429),(1175,1103514963975757970),(1176,1802349),(1177,129757875929289),(1178,6862977020473640075402),(1180,576517380843626510),(1181,1026942225639629000),(1182,1116998273120706712),(1183,864788995325296698),(1184,8634112159971199967296),(1185,136903694680169),(1186,1914089222441615402),(1187,69519986937908557633470598),(1188,8486326530506415587462),(1189,1094477526070509718),(1190,1094477526070542490),(1191,129207918862540),(1192,1445725857251000376),(1193,1121530462130856089),(1194,133603213631642),(1195,864770297587687439),(1196,1121530462063894697),(1197,136905573990569),(1198,1288077324264357913),(1199,1094498968359362743),(1200,828762948898046099),(1201,8590688344),(1202,15839371467),(1203,576519582350270546),(1204,1099011915513651410),(1205,2066283061724846407694),(1206,8590467128),(1207,125356406628497),(1208,106115221397657),(1209,2028466291749516060052333485178886),(1210,175929981149209),(1211,12765628834750780399645),(1212,1288061931101593622),(1213,391851652568793113),(1214,70371898548250),(1215,35063091961364546388115530),(1216,1121529913046163639),(1217,576491542320398358),(1218,70370824765462),(1219,70370824732689),(1220,34759975017706601956188174),(1221,1121529911972421813),(1222,127008761110697),(1223,15839338695),(1224,157232243359761),(1225,193522637414473),(1226,576517383058546710),(1227,576510784042164246),(1228,133605831139541),(1229,100616656593031),(1230,1998941),(1231,129205166907531),(1232,1072112598055291129443840679950),(1233,101167352135815),(1234,4722762847470307696671),(1235,1121530462130938039),(1236,576493191252230170),(1237,990862294886580280),(1238,12987629351754437492828),(1239,8486331036855090659496),(1240,4722776342874684735519),(1241,1089973926376145066),(1242,1288077325875011610),(1243,100616656699542),(1244,950360688727310483),(1245,1121531012692148424),(1247,1121529913046130869),(1248,130301792436240),(1249,136905574113496),(1250,136905506963666),(1251,9187573048775898988744),(1252,129758143275051),(1253,11584965138294637936671),(1254,14563672156),(1255,14832836736),(1256,12765561280205473407007),(1257,16712098028),(1258,16712098027),(1259,8707800018039761018936),(1260,1999021),(1261,193519952724033),(1262,12507189738243388162054),(1263,8120926233),(1265,101167352135849),(1266,837753101695549498),(1267,70373106745400),(1268,123615100178952993743429642),(1269,129207784653004),(1270,1540287703315832914),(1271,1062978719844114650),(1272,1417309),(1273,129205167038618),(1274,1558304301117038674),(1275,110025605509579661912916011),(1276,1103452285570842680),(1277,12618469225971206258775),(1278,1090000317071360201),(1279,1999053),(1280,15772385453),(1281,1094477526137757831),(1282,8560329705972183711912),(1283,125359158263965),(1284,129757674537117),(1285,8929061901822569136274),(1286,1999083),(1287,175934276632641),(1288,1044962122311344342),(1289,1121521666105114777),(1290,16376488109),(1291,576524531696156754),(1292,842273746773524627),(1293,9187518998433074962585),(1294,68915671624574030218207382),(1295,972895730300797011),(1296,102816619602074),(1297,1012721393541574235948121825294),(1298,1121523865061089449),(1299,136904768684201),(1300,16711876777),(1301,1360189903748849678),(1302,995415378108162204),(1303,129754922934453),(1304,1288077325875011598),(1305,136902151168160),(1306,4722780864068108902429),(1307,1562766114872803342),(1308,1585337445699477584),(1309,1089990971155439762),(1310,111838403979216196100046874),(1311,316940457749232940247544897550),(1312,1121523315305160857),(1313,16712098012),(1314,12618090910408166268950),(1315,12618090910408166268998),(1316,1094477524124123270),(1317,27808651491857247890653210),(1318,136903694680245),(1319,16712040629),(1320,9187577556774378307793),(1321,1099008615904665773),(1322,16309256373),(1323,16309387445),(1324,2974031),(1326,576508584750604319),(1327,1116992769119141913),(1328,106115020095641),(1329,100065222467638),(1330,1012671525831125987457279295522),(1331,6789226075723257692294),(1332,129205167055002),(1333,15772377293),(1334,3506241),(1335,1121529913046163637),(1336,1067481767098073262),(1337,869296444452053046),(1338,1288079523287638030),(1339,166037463359502),(1341,238047421874190),(1342,564556275254154755074738684050),(1343,8966135548799832473746),(1344,1040432681274695830),(1345,788210208669253766),(1346,136903694557337),(1347,1441222253865295901),(1348,1067474622353146012),(1349,134155050057884),(1350,70371898638374),(1351,11437499272096421175334),(1352,15839174835),(1353,136904701657254),(1354,8597079050343285055622),(1355,136905037054153),(1356,9664061455),(1357,1504258906229702670),(1358,70371898548246),(1359,136905574121641),(1360,129207784399021),(1361,3209985700644520189966),(1362,105557411618831),(1363,1089970077414260850),(1364,837768498281513018),(1365,98967590600734),(1366,106115020071065),(1367,136355684114605),(1368,136355684122804),(1369,864790096045736000),(1370,824256600088977543),(1371,12550774938),(1372,1035945574924869696),(1373,1094503917638443174),(1374,995413179554291858),(1375,127008760971335),(1376,532536),(1377,129207784300717),(1378,102816082665626),(1379,102816753819818),(1380,1121521665232412825),(1381,1116978479696125980),(1382,1117012564556595289),(1383,833266548525547670),(1384,837755298839748666),(1385,75264376869972602984276055),(1386,1504261105521393734),(1388,968374537145409671),(1389,68916815309192502525001821),(1390,102815948292235),(1391,136349106503761),(1392,8670987648018593210506),(1393,1058470170803527855),(1394,134702725243019),(1395,12080783390),(1396,576519582283071502),(1397,6174736449),(1398,35736208490510),(1399,16711589918),(1400,16711516190),(1401,4362526745),(1402,576524531696156722),(1403,916148777717380206680179359774),(1404,1558304301117038618),(1405,9150427335407363637401),(1406,13355929156955920621615),(1407,1044936274593112094),(1408,1049444828130189342),(1409,9150404799260976144438),(1410,136353804386393),(1411,1103483076057931942),(1412,83571004612638),(1413,134704335896755),(1414,133605830836307),(1415,8929061902373466046630),(1416,117655865073694),(1417,129757070450866),(1418,8117342099539577962640),(1419,100956448834193834976083998),(1420,12953485342),(1421,1044952773643403353),(1422,981870484633411611),(1423,9187582055974079889589),(1424,75263159357832243644145800),(1425,576508584750473230),(1426,1103507266723184821),(1427,8707921674059747000488),(1428,70373106737181),(1429,1504258906229432337),(1430,73146875099735434166681735),(1431,1121526611893960734),(1432,85771571306524),(1433,4362567736),(1434,1058471821681836236),(1435,15772459226),(1436,7121276478999942758446),(1437,599232499111751435999570624679),(1438,136905507012792),(1439,8707921672960638042284),(1442,9187523484988258820246),(1443,564555066033151200969620537478),(1444,1116991675178483832),(1445,1558304301049856026),(1446,1630361895557619754),(1447,981870491076845706),(1448,14698373293),(1449,968375087236792473),(1450,1417333),(1451,130304678707373),(1452,124806650757288),(1453,8412557571359201657000),(1454,68915413320611904489603206),(1455,1121521666239144089),(1457,1012654900665982928595003260938),(1458,1932092074401251350),(1459,8412584595156257628305),(1460,68915671629080378624761991),(1461,1999081),(1462,8634121186418619629703),(1463,824254950485901447),(1464,1878064824006230066),(1465,968375087236792467),(1466,1040432681274720431),(1467,69823878640316744065187990),(1468,977364692157743238),(1469,11437499272096421175318),(1470,1121523315237912727),(1471,1121521114201645228),(1472,70373710807054),(1473,616567892008974100318041473176),(1474,9150404794861318774800),(1475,8120893520),(1476,10552519480646496935950),(1477,32644945174220210128076814),(1478,85768014356507),(1479,9187519004478308466856),(1480,963872585039691799),(1481,69518842685763405895426071),(1482,15385066493217536729117),(1483,1117012560530063440),(1484,3357573159634495332366),(1485,93695994235173915207327791),(1486,360328655274328078),(1487,3357573159634495332369),(1488,576517380843626538),(1489,9150620988537844391975),(1490,3948013091778682150929),(1491,1504242962169978911),(1492,12322888959833321889823),(1493,11437373169657520111647),(1494,8590655505),(1495,96218677321870),(1496,1094503914618151085),(1497,136905507037415),(1498,134703060787329),(1499,134702725259445),(1500,25841073643542),(1501,157233317142550),(1502,70376865062929),(1503,16711983320),(1504,91282533493058972573622286),(1505,70376864882743),(1506,1099011913835569335),(1507,1288055334031802385),(1508,10551947470166701629457),(1509,1117013116661907613),(1510,1058470171944239243),(1511,1040432681274515591),(1512,6863017558368784269427),(1513,576527277119471671),(1514,75264598447101760423796889),(1515,136905574113464),(1516,7895909072372517560347),(1517,117659825201238),(1518,71334703873410911059697678),(1519,70376865071160),(1520,85216513482766),(1522,4362559517),(1523,21269676391422762840935257139770007566),(1524,9187523509178923942041),(1525,1121526614645350553),(1527,83021718216735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c00d85c31115 0x55c10f8993013a 0x18c4408882f1102 0x18e419588130c5a) (w 0x2fbc0824639810e 0x3f401b82db115a 0x2edc1c8876304d2 0x2ec2d685ab0a72)) (q (w 0x1d0419c8491047e 0x1efc3f280a502ba 0x1ec46c80f9007a 0xe842498118814b) (w 0xf0425c84bb06c2 0x2684326867d0786 0x1bdc3a787f1079a 0x179208cc7d70ffe))) (q (q (w 0x2ec54c806b055e 0xce618f85fa80d7 0xbd403587330e8a 0x46405d813d1532) (w 0x1ec46c803d01e2 0x29454c81670956 0x2872035c0f90176 0xd2434440f996ae)) (q (w 0x131421f88550233 0x11042d685ab01f2 0x20e425c84bb0922 0x1ac3e286e5079a) (w 0x1ec46c80bb1532 0x1ae01e80a501ce 0x39c134823f1439 0x2872262c4ab068a)))) (q (q (q (w 0x6342c445e596b6 0x131412285e50cd3 0x39c255807b068a 0x1ac0ae803d014a) (w 0x1ae06b8570807b 0x239a03dc1230845 0x2c8a052c0d700ea 0x298c31e44239532)) (q (w 0x108e2db8a990846 0x175410f44c5802e 0x183c188840b043a 0x1b1c41d85df0c66) (w 0xf34205c8550bf6 0x1ce439987450db2 0x131439d80f11532 0x13162db803d0176))) (q (q (w 0x1ed444585051359 0x6540ce82af0b8a 0x1eac3ac88e5102e 0xc6c18e81958f62) (w 0x204433a80d70696 0x35c40980871462 0x1e4c39d8721010e 0x175659487188ae3)) (q (w 0x444576468994ba 0x1a2439c871f010e 0x16dc0ae80bb0ae2 0x1d8601e8017098a) (w 0x222a409c8d914b9 0x18b419548178b8a 0xc5408881571022 0x204c3c9871f010e))))) (q (q (q (q (w 0x2f4a409c8d9002e 0x1d3c39c873b062a 0x13140ae88130e32 0xf405d876111b2) (w 0x1e54052873c898b 0x64c5dc40a58176 0xd243b0c50509ee 0x192459583c30f8e)) (q (w 0xf3406b8a310bde 0x2164559481380f2 0x27641da8beb1426 0x20e63e285ab0b52) (w 0x29446c88130e79 0x1e5400b80bb0dca 0x1652052c03d098a 0x1cf43ca881381ae))) (q (q (w 0x216411f8ab29123 0x247612284411197 0x227c1a487611571 0x35c44888d9123a) (w 0x574391873d0222 0x13143ca87a9014a 0x29601e80170176 0x239c2fd80c11119)) (q (w 0x2f9c2218640898b 0xf2c1e485cb0eda 0x1df431e8855021e 0x21c3d887ab0eb2) (w 0x222a087c0bb0e76 0x288c4ed84b70796 0xb323b0c5cb1102 0x87c18d831d0382)))) (q (q (q (w 0x1834318832b065a 0x71e47481c6859b 0x13123b6c24b0cad 0x21c262477d9532) (w 0x294446c0bb05be 0x24760ae85d49123 0x59c251889315e1 0x2bc249bc891095a)) (q (w 0x224449b89a1847e 0x17c608885f09123 0x19f249bc2af0989 0xf3409e89db063e) (w 0x1ec43ac86e302ce 0x20cc25b431f810e 0x1714155888b0182 0xc7415782c90326))) (q (q (w 0xcac196821f0636 0x1c843b086310c1a 0x21c1e8831f02ba 0x1d643d587b1088e) (w 0x18f218fc0170f76 0xbec20443d1879a 0x21c204c75702ae 0x13442c7463d8d8e)) (q (w 0x18f418f49ad89aa 0x2244052803d0176 0x13143168a0e863f 0x2ef436c49bd906a) (w 0x5c448831f0e9e 0xc7c39d891d007a 0x23b42d0431f807a 0xaa415389a301f6)))))) (q (q (q (q (q (w 0x16dc18f40fb85be 0xf461e886e4863f 0x1c8a448cbd51171 0x2a941e8815d0be2) (w 0xc7c3d480170176 0xf4618f873d007a 0x2acc59f82610995 0x247629c8911047e)) (q (w 0x42c2d58b0b091d 0x181c1c08621060a 0x78c125885f173a 0xf3425185010f92) (w 0x3ec3d486e502ce 0x2a9405283d111b2 0x12b401e80bb063e 0x1f2404c891c93c3))) (q (q (w 0x17ac310830503c6 0x914391811102ae 0x2ec55289e102ba 0x3ec125803d0f52) (w 0x2941e888d9063e 0xcea04cc31f0e7a 0x29651f84911486 0x3ee2c585b701e2)) (q (w 0x87c21f81190c19 0xaa42cf81931616 0x1e4c07382df0556 0x12ac210846101f6) (w 0xce43dd40fb879a 0x1d643d886e301f6 0x16dc0b3813d1532 0x162c2db80a48233)))) (q (q (q (w 0x1924330817c814b 0x17bc42387a303b6 0x1e6c0cb8ba51732 0x29607883cd014a) (w 0x1bac0bec757032d 0x12ac21080a5063f 0xb454a40a59532 0xaac58581cf087e)) (q (w 0xb7c5a988750b3e 0x2ec23080a501ce 0x2962268528805b 0xf044c989db0742) (w 0x28fc1e7864d0cfa 0x16dc3f8879b0fa2 0x174c2eb4339879a 0x12e41d580630022))) (q (q (w 0x19d404a8093043e 0x7840ee85dd0b92 0x2e6441885ef1022 0xf3419c8123032e) (w 0x2a64255831f0b6e 0x64c15782aa8023 0x18b40eec21f065a 0x7862f788110b92)) (q (w 0x12e44ed83ab0149 0x19d4052c0931326 0x16dc2f788110bba 0x29219cc7d1079a) (w 0xf342db85df1102 0xbec10e40a58fa2 0x294318860d0656 0x16dc3f8833902ae))))) (q (q (q (q (w 0x2940f08196814b 0x44073831f0b6e 0x12ac0788119005a 0x4f401e80bb1532) (w 0x652008c09902ce 0xcac101827d0526 0x16dc10e821f065a 0x19d431685ef0b92)) (q (w 0x162c1668a751022 0x172c3d8875901e2 0x2992016c5b714ea 0xcb4195820304fa) (w 0x1eec2268641043a 0x12dc1e483cb005a 0x172431686750972 0x2b4453a85ef1022))) (q (q (w 0x1ec43d78721010e 0xb62db87590f56 0x29604387571711 0xb208cc4ef06b5) (w 0x12ac01e80bb014a 0x46008815d0132 0x1d1439980f10815 0x462016c3cd0b6e)) (q (w 0x9d421f800510ce 0x2d4c45c81cf1616 0xb7c15588750b3e 0x2164016873901ce) (w 0xb639d80bb08c2 0x192c44085d10025 0xc4c30685f50bbe 0xcac0ee827d0592)))) (q (q (q (w 0x39c36185b7065a 0xb43a78bc30e72 0x1ccc07886d91532 0x1cec05d85b70e8a) (w 0x4e04c803d0022 0xb6230885915cd 0x279c157876d16a5 0x2e3418a802d103e)) (q (w 0x16dc009815d0e32 0xf4008873b0e86 0x2aca008c0990956 0x118442c8a29024a) (w 0xe243e4885511b2 0x1b941e683c10702 0x232a009c4ab0f82 0x215446c824508c2))) (q (q (w 0x17bc2e586490026 0x1cf455287c110ba 0x26425580110f52 0x1682008c03d0176) (w 0x35c3cd40138a0a 0x18ec25b402d8fb2 0x2f7a01ec8b10f46 0x2d5c3c24099855e)) (q (w 0x1e1c35e40a58612 0x2c9a052c895014a 0x26ca08cc539047e 0x2ecc0528b2703e2) (w 0x16b452180a4832b 0x15442cf41dd869e 0x290442c819485f7 0x9941c8431f912a))))))) (q (q (q (q (q (q (w 0x23341cf847a8673 0xcee24a86cb0cf6 0x4c4251821304fd 0x19e033814c8263) (w 0x84e00180050271 0x41c07f84191041 0xf465ad830a873f 0x276a205c6bd0b9d)) (q (w 0x1bda1efc3c307be 0x1ae2db87a700d6 0xc8220cc2bb1545 0x13be51885ef0b92) (w 0x12b400881311795 0x77624181dc8263 0x298c04981430971 0x177c440871f0dc2))) (q (q (w 0x874421860d0b22 0xc340ed80870b6e 0x3a2e7c0bb0aa3 0x173a007c007001a) (w 0x14e453845d183ba 0x4cc52185ad04e6 0x17442a881890906 0x12641ef45518176)) (q (w 0x28fc326867d0936 0x1e6439283cd079e 0x15443e787db0dd2 0x2ec04385b701e2) (w 0xf3e2c58131095a 0x290c2d6827315a5 0x7740c481330906 0x76c2c843df895a)))) (q (q (q (w 0x82c2354499861a 0x12645af8551861a 0x1d84166449991d2 0x1e5c38f88650882) (w 0x3c4277879d0eaa 0xc2c2c580870b6e 0x12b405d83df0932 0x1542166c3cf0262)) (q (w 0x21c185824b1546 0xabc17282ed03ba 0x66c25680bb059a 0xa1435e419b879e) (w 0x14e4449839103bb 0xb3644c85ad0b56 0x1ae2db82ff00d5 0x10643ff8777102d))) (q (q (w 0x61c0df83910496 0xc742d682cd0a72 0xd2c1fb806b0636 0x17b444d848301ae) (w 0x16dc2fc85f70c5a 0x42c0ab88110cea 0x20c2035c0bb010e 0x16dc03586e11162)) (q (w 0x9da035c10b095a 0x16dc05d83070d76 0x1e9c31c84b6837f 0x1d543cb871f1162) (w 0x19d403581bf0f3a 0x16dc08581571022 0x4c425680bb010e 0xc1c5ee406b8336))))) (q (q (q (q (w 0x1ac2e781bf1162 0x12b405d80870b6e 0x66c43f819b0262 0xaac011839e80d7) (w 0x26f2098c0e31346 0x2ec0cdc0870b6e 0x2e3c332406b80d6 0x1c0068b590016)) (q (w 0xe458f859e837f 0x16aa13bcb211426 0xb942c18277094e 0x41c00380ee84ef) (w 0x16041a380390a2e 0xe650985a10b3e 0xd1c166c5110b41 0x21c5f042ff9426))) (q (q (w 0x1a40a643078176 0x19c44c82770072 0x42201cc4ad0946 0x52401b80691426) (w 0x9dc01c80b5001a 0x12b425180671132 0xe612a8672806f 0x1c06b896b1186)) (q (w 0x2d6400686bd0016 0xabc1768aa908d6 0x9dc1838067006e 0x12b425188990846) (w 0x5c05d8011010e 0x1af44d7403780d6 0xb7c47480710a2e 0x1a605c80fe80cf)))) (q (q (q (w 0xdf44d782a5020d 0x167c2c0834700e2 0xb7c4748a130b42 0x53625385468213) (w 0x5340e38109161d 0x71e16f818d030e 0x16842cf80671375 0xb7c4748a1310b2)) (q (w 0x22e40e78b0e80cf 0x2e458a43078b42 0x2c00381728637 0x23a445c8307161e) (w 0xd2e35e8a7c860f 0xaac13a81cf1679 0x1940a480f70552 0xc1c1a5899b0306))) (q (q (w 0x19625382df11d2 0x3415581cd01fd 0x19603280b501be 0xaac003802300d1) (w 0x299a034c0e31336 0x4bc09580b582ee 0xb7c474806481ef 0x19413b831a80cb)) (q (w 0x71c033806901ee 0x19625182df11d2 0x4401b8069895a 0x17c438f403780d6) (w 0x2ec04385710d12 0xdc03580170b6e 0xdc2db888c806f 0x16dc52e8792806f)))))) (q (q (q (q (q (w 0x35c2db8a9c81ff 0x183c42f803c8257 0x16dc53685fb1102 0x2ec07f812b010e) (w 0x2544196403d802e 0x7742d540ff8b6e 0x526487880a8257 0x21c2db893701fd)) (q (w 0x18f20e3c7bb088e 0x2ec0e380bb0b6e 0x9de2db8408838f 0x5c01b81c70079) (w 0x16dc428403780d6 0xf0201ec0bb010e 0x372035c67b08ea 0x9a450e40dd8bc6))) (q (q (w 0x9de0438276838f 0x1b1c25587af0176 0x2a5421f43078b6e 0x41c58581cf0046) (w 0x21d45a9859f0556 0x28a408c431b85be 0x10044b387b710b2 0x21bc45b849312c6)) (q (w 0x4841e483cb0dc6 0x1eac3d8879301f6 0x65c0ab806b0eb2 0x29b454e85cb0c96) (w 0x11845df80870b6e 0x2ec01b803d060e 0x1ac13b87ba80d7 0x1ae3c580bb007a)))) (q (q (q (w 0x3ee07384610635 0x466168826116a5 0x1eec0cb808703c1 0xc1c03580e701f6) (w 0xdc2db80bb0022 0x9dc4f3406b807a 0x16dc3d7879b0576 0x2f0c3c941e18956)) (q (w 0x2ec0f0817d0b6e 0xf403580bb0336 0x17245154037806e 0x28c44b585ef0496) (w 0xb444d7403d81ae 0xa72035c18904ba 0xf8451e417d91f2 0xaac01188ec8337))) (q (q (w 0xe6429841e1820e 0x12ac0a681f10a82 0xac406888fe84ef 0x284410340d1856e) (w 0xa5c06c80d0860f 0x76c184824b053a 0x3462fd861b151a 0x290c2d68273165d)) (q (w 0x7f206cc4830266 0x274c5298beb0016 0xc6e44a8b5f0af2 0x130c139800506b1) (w 0x364185830d0636 0x64c3a1889516be 0x344331819d0e92 0x1d1439f87410b6e))))) (q (q (q (q (w 0xaec07f431b8e96 0xe7e3a7837d888e 0x2d7c06c89f315e1 0x1d043a1831b073e) (w 0xc2206cc739112a 0x105c2a08527064a 0x243442c431b93a6 0x36439b4325949e)) (q (w 0x130c54940d9806e 0x284c4e143cf8326 0x15e44e98a43076a 0x3440ce8749079e) (w 0x1d1439f88950e96 0x11044fd84f681a3 0x6743a4831f0a1a 0x7c454687850326))) (q (q (w 0x215432e89b303b6 0x34418d83250e9a 0xe7c3a0846f112a 0x2ac2068c5b70e82) (w 0x34439b431b9522 0xdc39c80d9006e 0x147c3ba896681a3 0x274c52185350922)) (q (w 0x229206cc3890af2 0x150429f8a1310b2 0xe7e2bc89d3082e 0x34601b80d10e75) (w 0x284c2ac856f13fd 0x22543a1890107c2 0x2414134874d0496 0x2bc21e7c2df11d6)))) (q (q (q (w 0x1b3447983cf16a2 0x19e21efc7410b6e 0x16dc134839116ae 0x124407c85ac87ef) (w 0x22540cd84790496 0x64c546419b87c2 0x2bec0ed82ab0813 0x3040cd810b061a)) (q (w 0x2154327865d148a 0x205a0cdc6cd11e6 0x264c16282c9063a 0x1c645ef86c712c6) (w 0x19d40cd87431796 0x111c1fb874d106a 0x1d042db83df0e9e 0x66e3a2873f0e66))) (q (q (w 0xb1636688f3079d 0x9fc09885ff0c55 0x1d0416f88eb058a 0x38c06f862a858b) (w 0x2ec413481f9143a 0x28bc55842c990a6 0xb241e7c539063b 0x22542db819b058a)) (q (w 0x71e5d881c68337 0x4401b819b0e6d 0x34601b80d10e76 0x1d24520820b1555) (w 0x26cc0ed8a8d033a 0x1ce423080d910b2 0x1d0c3a585b1124a 0x1cec2db86630956)))))))) (q (q (q (q (q (q (q (w 0x76c5d040d98e72 0xc9418f89b30e92 0x1ce43a38461073e 0xb161e584b28337) (w 0x1d3c18fc5b71785 0x1ce406c819b07bf 0x2aaa06cc73b0b6e 0x3f40e68109029a)) (q (w 0x40c5a981070556 0x118416f88590b3e 0x76c204410981ce 0xe0a0cdc8531296) (w 0x1d4c2c48749131a 0x14d407c851f04ba 0x24940cd84c3063a 0x1d2c3a385b70b62))) (q (q (w 0x1cec3a583890212 0x3e607384ab0e86 0x3e41648109079d 0x34439d874701b2) (w 0x34600880370e6e 0x366172857b0b3d 0x19fa07cc34d09d5 0x4260058007001a)) (q (w 0x284c2cf858105fd 0x2bc40a682170e8e 0x5a0cdc5b70baa 0x1d3c39c82f506fa) (w 0x66e06880370336 0x1c620e6c1e31699 0x1a617a806917ca 0x218429183bb170d)))) (q (q (q (w 0x14d429c874b03c6 0xbd425684a30b5a 0x183c034874f088e 0x16dc2d889250bf6) (w 0xdc39b8be50e32 0x34417a80170022 0x2cc43540698336 0x159a0cdc5650ace)) (q (w 0x163a164c565064e 0x274c1f5874f089a 0x1d4c25f84e30caa 0x19c405187490b86) (w 0x1244503896708f6 0x16a42d684bd0ade 0x21429a85250326 0xa441c48a8d00fe))) (q (q (w 0xbd43a581e310c2 0x193c3a3873f0e66 0x1ae42fd860f10aa 0x1fe2d88925106a) (w 0xf54573857f13f9 0x16a42d68b17140e 0x1c6403f87470a72 0x192c21082f517ca)) (q (w 0x1d0c2fd860f10aa 0x1cdc03485b70956 0x14b201bc0d1006e 0xc1a034c41f12ca) (w 0xdd4018407f8a0a 0x14d438e8308810b 0x130c292851f03b6 0x15e441c40d1897a))))) (q (q (q (q (w 0x14e4528887085ff 0xe2c1eb43078a0a 0x6fc0c9823f024a 0x21415782ed151e) (w 0x21629c891109be 0x6fe3bf8aa51271 0xa741ec8b650c31 0x230c2bc824b0aca)) (q (w 0x6fe0df87c6863b 0x1a1c39e8aa50ccd 0x197c32d860f0c92 0xdc0df8794864f) (w 0xf3411f86e4837f 0xe0e307821e86fb 0x2acc1be83c10c9a 0x11841c48859150a))) (q (q (w 0xf3e55284ad0f82 0x15cc34588471461 0x35c18e87cb097e 0xf3c25587bf1572) (w 0x1f1c0ce873d154a 0x1e5426487c911b2 0x1a41cf84ca863b 0xe7e29c87c508de)) (q (w 0x12c454d88d11461 0x2ae406b8327085a 0xe7c3e084ab0f7e 0x1e543e3873d154a) (w 0x1dfc0df831d11b2 0x204c3df41bf806e 0xc7625587950e7a 0x562193ca7709f1)))) (q (q (q (w 0x7941d4869b10de 0x12f4292851f03be 0xf041e28349064e 0x172c325860f124a) (w 0xe2442a85fb0b62 0x1f243ca87bd0eba 0xd2419341df8efe 0x77c18e87c083cb)) (q (w 0x1dfc55281bf0e7a 0x7941e241df806e 0x118410341e58efe 0x6fc23784ad040f) (w 0xc9e5508ab2863b 0xc743e084ab00fd 0x1ea218ec037037e 0x1e543e28195010a))) (q (q (w 0x12b42308a4110b2 0x1f2c2fd861b08de 0x77c0df831d098e 0xf64247431d806e) (w 0x12ac51887be873f 0x21542e5831d0f82 0x1e543bf8aa50e7a 0xd2440a431d806e)) (q (w 0x7241e3844109ee 0x14140ca88711482 0xe0443c4325864a 0x215432581e50753) (w 0x155a0f2c5fb0c1e 0x155a1ebc255125a 0x15bc08581db0b5e 0xc6c2d4830b0612)))))) (q (q (q (q (q (w 0x172c39e83d70f52 0x23cc2fd860f10aa 0x2a9429c87cb0d9a 0x79425e84c70efe) (w 0xc743bf8aa50f2a 0x77e0ef81bf006e 0x13d203fc20700fd 0x14145c781e58392)) (q (w 0x1ab430d8084840f 0x81c25e82550aae 0xc92042c3070ade 0x290423087bf01ae) (w 0x2a9404287a9032a 0x81c2618307176a 0x77c46c82ff0f96 0x1f143ca873d037e))) (q (q (w 0x140a042c0370efe 0xf2c0cf81c50d1e 0x1b7c41e84e5071a 0x12fc1a68ba91536) (w 0x226c2d886870c92 0x1b3c1e741958d9a 0x1efc0dfc4ab01ce 0x162c3de875d032a)) (q (w 0x21416f8aa50e7a 0x1dfa0cac0370efe 0x172442f41c5954a 0x1ea2103c5b103bf) (w 0x13243e482071302 0x118445c43078efe 0x1f2c0e283068637 0x1f243e38085032a)))) (q (q (q (w 0xf7431b4195806e 0xe141e5819f060f 0x1b7c41e8429071a 0xd342238ba91536) (w 0x1b3444d85b10c92 0xdf412285e4833f 0xf340f186e50f52 0x1f041c48ae90a4a)) (q (w 0x67c3df84ab01ce 0x1cf455285b1124a 0x1d743e187c5097e 0x1ea218ec77f0f7a) (w 0x10a41ec895f040e 0x111c1a686cd1136 0x132418e87cb038a 0x1f240ca87cd010a))) (q (q (w 0x81e01b87c70efe 0x1b94122837d1565 0x16c432483c1079a 0x12ac08c87c10712) (w 0x1f2c0e282070f7e 0x1f240ca87cd063a 0x65601b80850f8e 0x1cf444283a91751)) (q (w 0xd2a0e2c0370efe 0x1ac47581d91542 0x39c07d8875020e 0xb7c0e287bf08c2) (w 0x1f1c04287c50022 0x1ae2658037032a 0x170c2f280410f19 0x14b4320853d048a))))) (q (q (q (q (w 0xf2c06080d507ba 0x10a41c086e50792 0x2cac1e186df085a 0x1b34324889b1752) (w 0x1d743e187c50b62 0x1cf41a6877f0f7a 0x1f1c3bf8447154a 0x1063e684cb0f96)) (q (w 0x1af40f889b10f51 0xaac12582db05a2 0x76c1108193055a 0x1f042fd860f1232) (w 0x12ac073873d154a 0x132c03580410f7e 0x6543bf80850f8a 0x22442564041806e))) (q (q (w 0x1ae16f87c50842 0xb7c035831b0f7d 0x21e2035c085006e 0x38c06f875f072e) (w 0x8840ed8918838b 0xde408342078b92 0xd1c27d877910e2 0x15942b7857d0b1e)) (q (w 0x1afc32d842907b2 0x7141558193040e 0x1f1c1a687c5093a 0x1a1c34641c5888e) (w 0x10b4323865b078e 0x81e3e3834d0842 0x64c27583830d15 0x12f410380c10556)))) (q (q (q (w 0x111c3e3834d038a 0x81e24085ac838b 0xdf454d431b8a5a 0x1204298431d8c92) (w 0x164c2b7886d0b4e 0x1f1c2a0831d0d7e 0x2ec43d4431d888e 0xb4418e8ab2864b)) (q (w 0x12b40e282af05b6 0x2a943e680110842 0x2140ca804100d6 0xaaa035c0370efe) (w 0x1efc07381c594ee 0x1dfa18ec5b10b92 0x12ac3e0873d032e 0xc943df88550b96))) (q (q (w 0x1dfc18e82db1566 0x2a9403587bf0232 0xdc042877f0082 0x77c2f74041832a) (w 0x466088815700d7 0x1dfc17a80650e46 0xe4c09a83fa80cb 0x19c3af83410942)) (q (w 0x23ac13f8b510262 0x2a9425680650f52 0xb7c3bf80110e7a 0xdc020808511b2) (w 0x15941f881a080cb 0x22e42bc846508c6 0x236416f87c500ca 0xdc3e48041010a))))))) (q (q (q (q (q (q (w 0x1dfc3e481bf0992 0x10404288d905be 0x132c18d4065806e 0x4c629c82df1122) (w 0x118407381e110e9 0x4c4256419585be 0xdc0ca87c500ca 0x44042804111b2)) (q (w 0x1960f189ca8083 0x2ddc475814d017d 0x3ec1a388590206 0xb7c50d846101ce) (w 0x1f1400884ad00e2 0x460428041006e 0x10417f84c300fd 0x125c391407f806e))) (q (q (w 0x2804328806681f7 0x443e28071093e 0x214020803700fe 0x23ac45d875e8023) (w 0x8840ed81e30f52 0x12b455285fb0c1e 0x236426183590326 0xdc008877f0f92)) (q (w 0x19e0428041179e 0xdf4038c447170d 0xaac13081ad1566 0x3042ca407f8552) (w 0x214033807f0263 0x1f343df88d90082 0x20da033c0370022 0xb6c1688ab316aa)))) (q (q (q (w 0x111c033807f855e 0x1f3446c80850f7e 0x229a033c0370022 0xaac0c9877f154a) (w 0x214073801111b2 0x125c4bb414d806e 0x2acc1be8ae8832b 0x1f040a682db05a2)) (q (w 0x21403384ab154a 0x1dfc3e4801111b2 0x19ac4e84067806e 0x4c40e2414d83c6) (w 0x183c042877f154a 0x4401b88d90bf6 0x2143df844700fe 0x4401b87cd11b2))) (q (q (w 0x16b449d853080ff 0x10fc22d845f0a7e 0x12f4278855b07b2 0x64c11081db1232) (w 0x1f145a982ab0496 0x23cc2fd860f01ce 0x2aca098c7cb0d9a 0x4c416d82d1155e)) (q (w 0x2143bf807f154a 0x19c00888d90082 0xc6c0344011806e 0x94c559854100d3) (w 0x1fc07384fd098e 0x19c02080850022 0xe40324011806e 0x2c351800d1556))))) (q (q (q (q (w 0xde2358aa9000e 0x75401cc20b0f09 0x19e5d183d28083 0x1eac3d880810e41) (w 0x87c5e0816b0e76 0x2ab419881631532 0x20612a806480ff 0x2aa423586a31556)) (q (w 0x674484408580fe 0x1e944028809010e 0x212098c7b90e9a 0x4c403f82430b12) (w 0x17ec30786cb0c42 0x124457c874a80ff 0x1a5408585ab02ae 0x8740ed830d1366))) (q (q (w 0x1fc19881631532 0x211c30786cb119a 0x2ec00882e90bf6 0x216174801080ff) (w 0x298c51883cd0db1 0x211c03384471076 0x1d0a033ca990bf6 0x11425587af1712)) (q (w 0x57c0b18a9900ce 0x19e2fd88470662 0x55c2d584830e85 0xc244d9810b050a) (w 0x2a6410e81db061a 0x211c033833102c6 0x4404285fb0c1e 0x192033c07f0176)))) (q (q (q (w 0x21c0be407f8b9a 0x1fc3a7408581ae 0x16cc1c485250d32 0x1fe46d8255097e) (w 0x12ac02280850e9d 0x243c12a807f0fe2 0x1fe2d988db0f76 0x12440ca84ab172d)) (q (w 0x35c2d588cd0fca 0x23941e682850c0e 0xe445a4874f043e 0x90c3988a990dee) (w 0x1fc4b88247047a 0x23745d1880b101a 0x442d982e911b6 0x200a033c0670176))) (q (q (w 0x1fe3db87a31736 0x13fc1c488ff0a49 0x93c3d887bb003a 0xa6c273833304ae) (w 0x67441e8297151e 0x24ac36686850b8e 0x1e4a00ec4bf0d96 0x24ac25f801d039a)) (q (w 0x2043d0401d8d96 0x1fc00e87b50e92 0x188436685c70262 0x762fd860f0d96) (w 0x21606b84ab0089 0x2a3c14d87af0e76 0x67c02241bf833a 0x1e5c3d380870956)))))) (q (q (q (q (q (w 0x1ce43cd879d0eaa 0x2145bd419f837e 0x1ed43a487a10fd6 0x74098807f033e) (w 0x1b342fd85c70c1e 0x1fe0528ab0803b 0x202c40686170f75 0x7446d88dd0b66)) (q (w 0xbac17382e100fe 0x2ec0088067055e 0x1edc0cb874a803b 0x1d2a033c5fb108e) (w 0x1fb4255804514ba 0xda033c7a300ce 0xb9c50284d90b12 0x130c556897105d6))) (q (q (w 0x1cec24b8a34806f 0x204390407f8e32 0xe2401b807f032a 0x233431080bb0022) (w 0x2ec033801d0d96 0xdc0ca871e8103 0x188446680810e72 0x2ec033801d0d96)) (q (w 0x21c58040818022 0x128c44940859532 0x217c55487af014b 0xcc41738a05010a) (w 0x217a042caad02be 0x4c619881631532 0x1ebc255810f0089 0x444084410f8e42)))) (q (q (q (w 0x281426c85891556 0x26a417582e705c2 0x43c0f182550262 0x19c00e84c3010a) (w 0x17ec30780810022 0x4440ab410f8176 0x21c042871f0263 0x130c08787930e72)) (q (w 0x2040088067003a 0x2ec2fd88470c1e 0xb842c4887a80cf 0x1d2a040c33105d6) (w 0x65436c40858fa6 0xe241e083cd1662 0x16c44668649010a 0x2e1a042ca990d96))) (q (q (w 0x1d3c25583cd1622 0x55c087c7430db2 0x211c17483210216 0x21454c85fb0c1e) (w 0x44040815f02c6 0xe2033c0670176 0xb8450289b309b2 0x2160af833105ce)) (q (w 0x1d3401b81950e5d 0x2ec46686210022 0x1d320cfc6cb1012 0x12ac02281bf94ba) (w 0x1e9400e819f0fde 0x1d320cfc0bb00ce 0x202436588cd032a 0x71626180850e5e))))) (q (q (q (q (w 0x1fbc25581bf0fc5 0x67c3d280bb038a 0x19e00e801100ce 0x217a0cfc2e91015) (w 0xbac46b87bb010e 0xdc31183310b92 0xde2d9819f02be 0x95433785cd0609)) (q (w 0x1cc44878123032a 0xba446b87a70f76 0x16cc0cf80bb006e 0xde00e80670022) (w 0x6565568589000d 0x4dc247892f0b55 0x141f1839b032a 0xd64284849f0006))) (q (q (w 0x5f40c984f50ce2 0x954255804501ae 0x1fc4400890f010e 0xba446b87a70f76) (w 0xdc2d9819f0176 0x44261801d00ce 0x4de174880c806f 0x19c00885b3006e)) (q (w 0x16b42a484f2806f 0xc841e184830692 0xe8c2f785c90c92 0x115c3f884ab0fca) (w 0x1cc437b88d7079a 0x2040b18a9905d2 0x19c05d85b3033e 0x130c00e8037010a)))) (q (q (q (w 0x111c41b401d8022 0x2aa454c8bc0806f 0x25c4173823d048e 0x2a6422b4067955a) (w 0x91c58c86a30212 0xcc417382e1047a 0x1d2c5e486f28103 0x115c59840858f6e)) (q (w 0x2a641c4807f0782 0x2040b1807f810a 0x211c3248067068a 0x11bc2fd85b10c1e) (w 0x19e3058066810b 0x5f63a180871711 0x2e8c3d38bab0e9d 0x65636685c7006e))) (q (q (w 0x12ac0bec17d0f5d 0x66c2b78195008a 0x17ec4238331055e 0x65617480670992) (w 0x2e1c5318a31021d 0x12ac02283a3088e 0x2a642fd884702fa 0x19c0ca8163021f)) (q (w 0x2ec00e82e9010a 0x8f45a440678022 0x2ab44b882e7010b 0x6540988730832b) (w 0x21c110860d0b96 0x1eec405890f11ae 0x23742d988db033a 0x2ec00882e900ce))))))))) (q (q (q (q (q (q (q (q (w 0x141c2a48a0880cf 0xb2417384dd140a 0x224a0cacaad12e2 0x141c01b8b49093e) (w 0x66c502856f09ba 0xcc415782e705c2 0x441748045095a 0x5f41a28080806f)) (q (w 0x17ec42380370956 0x7403381950176 0x192403f40378022 0x17ec2d8810f108e) (w 0x65401b807f82c6 0xba4033801d0176 0x8f45ac40378022 0x20619882e705c2))) (q (q (w 0xdc040815f00fd 0xde05d801105d2 0x1fe24b888914e9 0x212087c1d503c9) (w 0x43c174833105c2 0x36c0ab410f8102 0x1cc448788d70222 0xba405d8a990f76)) (q (w 0x67c087815f02c6 0x4403380370b66 0x19e11e887a806f 0x90c11e86bd0721) (w 0x225411e8339021f 0x66e52985a8832b 0x4401b81950039 0xde53a817c803b)))) (q (q (q (w 0x65620584ab0ec5 0x20c20dfc2d70661 0x1f8439684470222 0x1edc405874b0de6) (w 0x71425587ec838b 0x1cb42d983cd00fe 0x716405874b0de6 0x21820e6c00d0695)) (q (w 0x2ec2d884c50b92 0x1eec08c873083bf 0x7140ef85b311ae 0x2a6416b897105d2) (w 0x2ec00e81bf02c6 0x9741c841198022 0x7444a823d021e 0x1a200ec1190022))) (q (q (w 0x42040c5390102 0x6e41c5410f8662 0x132c0fd89330006 0x120424f857f0a62) (w 0x8f42d685a916b2 0x14e403484d70486 0xf3453a86d88233 0x6fe54c84b91662)) (q (w 0x235c3dd8bc90ded 0x22040be81bf0b66 0x76c10e860d0b96 0x161c25483af0a62) (w 0x16b42d48b590922 0x1a408c8243047a 0x2ec54c82e90a72 0x43c0b1815f003a))))) (q (q (q (q (w 0xdc390410f8022 0xcbc04040379712 0x206008810f003a 0x12dc25a85b315bd) (w 0x4142208a7b0cfa 0x4e419e881d007e 0xc2c58982130952 0x161c145828503b6)) (q (w 0x2c9c248869515ca 0x14e42d685a9112a 0x91c121823d1532 0x2ec04082e912e2) (w 0x102a087c011003a 0x1e1208ccb590686 0x6fe5ac88a30686 0xf6255803d0ec5))) (q (q (w 0x4620e2c99f037e 0x29cc55581c5007a 0x2a6408782af05c2 0x741238243047a) (w 0xf604080110176 0x14e41a281dd0b51 0x742568b53047a 0x4401e82d712e2)) (q (w 0x56446b84b88103 0xf1c30685cb1102 0x24cc06081930432 0x132c15482a703b6) (w 0x127c2bf82850a62 0x135c5ac84910902 0x14e403485ad0b52 0x1a611e80bb05d2)))) (q (q (q (w 0x1a2087cbd90f59 0xb5c19881631532 0x2ec008801d007a 0x81c092401d8102) (w 0x22545ad403d8422 0x44121801c80d3 0x7625f8afc8023 0x20618588bf0271)) (q (w 0x1d9a08cc4670b55 0x716006800b000e 0x6b42868b3d161d 0x786064871683bf) (w 0xcc40f2c24702c9 0x81e44a81cc83f7 0x85410cc01103f5 0x239c5ef81e0849f))) (q (q (w 0xabc10a8011010e 0xb6410a8011160a 0x27e40cd41e1849e 0x12da0cdc7630fca) (w 0x55c408867513e2 0x1d8c043819b021e 0xb6416a8b0503c2 0x12b412782af059e)) (q (w 0x102a087c2150022 0x43c2558345047a 0x2b6a0cdc2d5059e 0x19d425b84911126) (w 0xd1404380371022 0x91c36a40378956 0x1fc1e6808508aa 0xdc5658087159a)))))) (q (q (q (q (q (w 0x12ac10a80110336 0x93c16a82cf021e 0x16a422c8a88806f 0x7342c189a70b56) (w 0xcc40b2823b0482 0xdc16c84ab068a 0xde10a8011021e 0xb643a784550131)) (q (w 0x4401b82190df6 0x1e141844037842a 0x71204cc6bd00ff 0x2f7c5a4410f8fd2) (w 0x11543dd419b847a 0x1bfc22a8b48838b 0xb6416a819b047a 0x85400882af059e))) (q (q (w 0xcc40b0877c8337 0x6020f0c0370336 0x70c1d280630bb2 0x24c1e0804d040a) (w 0x231c10f821d012a 0x19f433a860f0bc2 0xba43a784550976 0x1b641e68b1904f2)) (q (w 0x66c19881611532 0x4437d8037027a 0x7843a28733042a 0x1ea44f987c8806f) (w 0x12ac3e0885d0712 0x55c1e087bf0216 0x19d442388c70e6a 0x2ba43e0404d8cfa)))) (q (q (q (w 0x28043df87c90956 0x12e425d84910892 0x1c1c559837d009a 0x20b2026c2150022) (w 0xb4c2d587cd0922 0x1c1c0e8804d0512 0x4401b873d154a 0x213c3d4404d842a)) (q (w 0x1f040c9885d0442 0x30408584ab0556 0x1cd40ac81570f7e 0x1342fd860f108e) (w 0xdc39e8aa50e0e 0x2932026c2150022 0x2d6c03f406385a6 0x1bbc0074095912a))) (q (q (w 0x66e0e28704801f 0x70e58284ab1599 0x2a720e2c6bd1185 0x1d44c441e18192) (w 0x86644e8818840b 0x93e07480eb02f1 0x1af2129c3cd0de9 0x1c4a4427f912a)) (q (w 0x2e7c37b429b8d7a 0x2c0038b5c85b3 0xbfe142827485c3 0x2d6a182cad10f5d) (w 0x225415482ab0392 0xa6e16a829a8637 0x1eba18ec895140d 0xc9639081138226))))) (q (q (q (q (w 0x2c3a197c0df12c1 0x4221a0c9af1676 0x11243d641098e56 0xa4439643438e0a) (w 0xa3c353434b8e4e 0x4b60968adc86f3 0x19a21bec4dd0c51 0xb4c5a2438385d2)) (q (w 0xe36055881c870b 0x9da162c5b30589 0x1f442944277825a 0x77e16e81de8727) (w 0x23ea17cc4d305f1 0x146c068439782de 0xe6e2d9899281a3 0x77a1d1c5b5122d))) (q (q (w 0xf341e041df8312 0xea61e68a9a874b 0x1e121e7c177061d 0xf8c592420d841a) (w 0x63c24f83d38b56 0xfae10581fc87af 0xc6a1f8c2cf0661 0x1d2214dc8950536)) (q (w 0x3244bc431b869a 0xfee3248a9a87ef 0xfc4429820b0129 0x5de1338176812b) (w 0x96a204c4470f59 0x62417e40018002 0xbf601b80ba84b7 0x19220bc9e3135d)))) (q (q (q (w 0x111c5a440658496 0x1ac0cb44198ec6 0x99c5b9406b810e 0xa9c1118308832f) (w 0x108e0f487848447 0x2dca111cb5b0445 0x251c4a5445984d6 0x2cc505445f84d2)) (q (w 0x7bc1e84463855a 0x39c0c843d1861a 0x66c40c8acc8323 0x119e06080e70df6) (w 0x15a2240c1f71799 0x99c18743ef87de 0x3ec3e0449983ea 0x195c060884481f7))) (q (q (w 0xf3a250c9851666 0x1f221e7c49903ea 0x12663e387cb107a 0x12c63d489970e79) (w 0xd1a259c9670e95 0x8e437a44c58dba 0x2ce05989b889bf 0xdbe1b783730209)) (q (w 0xee28a803b06fd 0x21ca028c16900a1 0x743e54373866e 0x763e487c70f52) (w 0x2d32271c05910a5 0x1f2c3e087c9097e 0xc1e1f2830689cf 0xc021f2c24b1619))))))) (q (q (q (q (q (q (w 0x18c43128329108a 0x13be01285ba89d7 0x108e11381d10845 0xfba27fc1f3061d) (w 0xfd42b643ef8afa 0x1532135c26b0a07 0xd6a28ac4d909b6 0x183c110437186e2)) (q (w 0x2be1bc80ae8a2f 0x28421bcc23d0f09 0x1a7c3ca451b8a0a 0x12ce25987428a4b) (w 0x21a2294c12308f1 0x135c59a453d80ee 0x91411f810e8a83 0xecc1da85188a8f))) (q (q (w 0x15661d781248aa3 0x12ca2b8c5131449 0xfd413744b38a52 0x15ce05586b684df) (w 0x15f62cd84ed0ac9 0x12f42e680650acd 0xe2457c814d0cde 0xb8c13740658246)) (q (w 0x269c2cf85650ace 0x9be4fa874a829b 0x2ab4114822f16b1 0x1f045668aea8acf) (w 0x9be294826e8b13 0x2e243a5458f8ee2 0x11ec25c8af90776 0x215446685cb1102)))) (q (q (q (w 0x12441ddcb8d0d96 0x225c0aa459191b2 0xc7c13087388b2b 0x15a425889971036) (w 0x169406081d316b2 0x24cc21f837f0a8a 0x281c1aa85070c86 0xf1c25983d90a2a)) (q (w 0x215433d88cd0b96 0x23642c882f50d96 0x8fc36c437f8922 0x30435e89970963) (w 0x263c2a6843f03aa 0x15b450385a50afe 0x12cc1ec85150aca 0x19ec46683c7079a))) (q (q (w 0x12441bf84c90d96 0x13ca1bfc59111b2 0x135c26c88e30872 0x135e11c80108967) (w 0x258c1e68acd0dd6 0xdfc2c8c7f10eb6 0x12a21bfc49111b2 0x1c0426383b51332)) (q (w 0x173e19e8a2c8b5f 0x146629c80310a31 0x17461a285af0b9e 0x1ce423388ef087d) (w 0x258c18f85cb08aa 0xbd439e874f10aa 0x287c294446791b2 0x21544cb864f0182))))) (q (q (q (q (w 0x236429c898f08ce 0x174e2bf8b5888cf 0x12941a3849108cd 0xdfc2e884a70a82) (w 0xf3411c86ea86ff 0x23642c4867b0022 0x2a2a1bfc49106fe 0x26645454467881e)) (q (w 0x144450344a58992 0x10ec2b988768b13 0x119c2be843e8ae7 0xbd445c85730af2) (w 0x2efc2c48579094a 0x27541bf85790b36 0x16cc2f9437f86fe 0xeec17a87f102fa))) (q (q (w 0x235c032819e82fb 0x1962d987f10b66 0x8f41ddc5b31691 0x1a8a252c24308cf) (w 0x2a64084810f08ae 0x90c123823d1632 0x15f62d981488213 0x16cc3f8458985ea)) (q (w 0x9bc0918a368bab 0x4262bf81088baf 0x2ec084806502f9 0x4261bf8491046e) (w 0xd1408485af0a31 0x8dc1bf41098b9e 0xa412181b882fb 0x141c1aa843f09ee)))) (q (q (q (w 0x2ac4c7843e8373 0x159453f856d0b4a 0x238c50381b90992 0x2ac1ec858e8157) (w 0x4241bf849102fa 0x2e4c28b417d85ea 0x175c50386430cde 0xf6426e855d04de)) (q (w 0x2ac2c48065010e 0x235c11b80bb0022 0xdfc248817d11b6 0x1642055c2f50212) (w 0x124405587f10b66 0x90c11e85d28157 0x129c29c841f0b52 0xdfc08480ab02fb))) (q (q (w 0x6e62d980368157 0x8dc17e426f8fe2 0x15761bf80ab0a2f 0x235c2c480871731) (w 0xdfc11b80bb0aba 0x8dc05d817d04de 0x2ae08480ab06fe 0xd1c2078573087d)) (q (w 0x13241da850b09da 0xb8c5ac8a1513a6 0x2efc2cd895b029a 0xdfc05585791172) (w 0x23644e640ab85ea 0x1542084c4910156 0x253a0a6c5cf0b5e 0x1a74196426f8a82)))))) (q (q (q (q (q (w 0x253c253814c85c7 0x13b64e780aa86ff 0x2a2c2bf82430109 0x105408484ed0b66) (w 0x1944b140858156 0x153411b85a50176 0xdec40784410922 0x2140848895140e)) (q (w 0x129c13740658156 0x1960558065010a 0x15e4042c4151515 0x117418e80ab00ca) (w 0x1b2a032c0ab00ca 0x1c8c39e80ab972a 0xf3446441098f92 0xdee1b28a4884df))) (q (q (w 0x252a22ec44d0c89 0x5d20dbc1b701d6 0x214c4aa80590252 0xd5c0da84f889db) (w 0x4a40ba830886af 0x4a61b2837b10c6 0x2a1b2c1b709d9 0x31c5dd412d825a)) (q (w 0x15460f9817486f7 0x23022aec8690e09 0x1d222b9c3b5075e 0x260c14b819d1726) (w 0x2baa2c4c6cd0b8e 0x1a742c4870314be 0x1e54292890a8b13 0x1b342e385890f8e)))) (q (q (q (w 0x163e54c821c8b13 0x1646207841b1789 0x106c4c5895b1705 0x25dc39d45a5881e) (w 0x11722e3c8550c9e 0x28c25c84b70792 0x19d432782c515f2 0x1eec4b3883510aa)) (q (w 0x1edc3d884910842 0x11dc3db42c5911e 0x15e404289c288bb 0x281c3588610810b) (w 0x15e422e8085094e 0x153c248888f058a 0x21603287af0f66 0x1cec13782470dc5))) (q (q (w 0xe2424887bb0b66 0x21403287af0f6e 0x532162c08505d2 0x28320a6c0650f66) (w 0xb140a684a90836 0x66c26b86e2829b 0x220425c84b7079a 0x1eec2d9832d0c62)) (q (w 0x12443d482bb0337 0x117603287bb0f26 0x16bc2e787b30a31 0x5360be814c88ef) (w 0x21f222ec2c508ba 0x117228cca070d62 0x2eea162c2c513aa 0x3843e4445d912e))))) (q (q (q (q (w 0x2ac3a745d38e46 0x124418f87311016 0x2ae24888d90212 0xf34084c5470dd5) (w 0xad425c82790a8f 0x18c435988251102 0x1134196863f0c5e 0x15344eb84fb08a2)) (q (w 0x12441ce83b3076a 0x12e213cc7e70fa2 0x99431888810a8e 0x9e425483ef065a) (w 0x2ac3f887c10576 0x2364162854f0922 0x1b8411c877a8157 0x1ce422b826f010e))) (q (q (w 0x1e6c1c4871f0922 0x2ae46c80ab0f46 0x2aa13cc0c708b9 0x141c5b640ab8ba2) (w 0x6d609481b506ae 0x6d4008869d12d9 0x8cc00342b591b2 0x4a426488a1045a)) (q (w 0x2ac44a8a07056a 0x67413c42bb858a 0x1d2c401871306af 0x259c1f2858887df) (w 0xd5c38543e591b2 0xfbc1f287eb0e86 0xf943d143578992 0x4434e83570f36)))) (q (q (q (w 0xad426482bb0176 0xb1444a8a070922 0x8c400342b58156 0x6d4264822b1142) (w 0x23020dac8950252 0x143c0df42bb8a72 0xd54263882b1142 0x914417858e86af)) (q (w 0x76c17181bf0c5a 0x14e42d485310afe 0xe6415d80bb0022 0x129c15a899f04ee) (w 0xad605582c511b2 0x2ec008864307c9 0x1b9449281b501a2 0x1f241c4826f0b62))) (q (q (w 0x1c1a068c73d11b2 0x440ce852504f2 0xd5c3e382bb0176 0x3444cf82770732) (w 0xad43e087950e7a 0x129c2488895140e 0x202055c2c50156 0xce2068c3f50ac2)) (q (w 0x23c40f282f1046e 0x6d616280ab03f6 0x2ac0da82370021 0x79611b80aa836b) (w 0x7ee178823d0671 0xc34132824306f1 0x7940fd81450d02 0xb140558895036a)))))))) (q (q (q (q (q (q (w 0x794033897083cb 0x19e05582c5036a 0x12a41d783b50a59 0x174403341b59332) (w 0x228429381ae83cb 0x19c0be81e483f7 0x10542d240678156 0x2d640e240ab9516)) (q (w 0x2ae2bc80aa82fb 0x256c205821113a5 0xd14055846110b2 0x2ae0338579058a) (w 0x2aa0e2c5130a99 0x1462055c06705d2 0x15e405584a7112a 0x16d42e3406780ce))) (q (q (w 0x1ea439087b70f76 0x2ae03287af0922 0x14d40c980871715 0x24cc27b84bd0176) (w 0xd5432185070472 0x8b455441e587aa 0x27941ed82450022 0x9bc37181e50992)) (q (w 0x1eec3d485b50e76 0x281c3db83890f6e 0x12443d987af0156 0x2552055c06700ca) (w 0x6bc0ca41e589c6 0x61213bc22d16ea 0x65445f82f308b2 0x142413b8011145e)))) (q (q (q (w 0x1084262854d036e 0xed41d9859104d2 0x16441a285cf0952 0x24f20c2c0670156) (w 0x2b6450181fd0022 0x614276885303ca 0x2ae03380ab04d2 0x10fa0c2c06508ee)) (q (w 0x1c140738b530ac6 0x263c20f82af0596 0x124429c819b06fe 0x1943dd87b300ce) (w 0x1ea40c284a7140e 0x61605580650f66 0x93c4a581ab08bd 0x14c451781f9032a))) (q (q (w 0x12a41da83af0ae6 0x10841a281b50b5e 0x6560338bb10b22 0x71c0d581fb05e5) (w 0x214c0758a031296 0x654253854109da 0x2ae03380ab030a 0x9bc05d82350dc5)) (q (w 0xe2439d85b3009a 0x6163dd83230922 0x1ebc0c2814d0f6d 0x53603380ab00ca) (w 0x1324278846d087d 0x3a41358a1905ae 0x173c04080d1032e 0x3462c882691516))))) (q (q (q (q (w 0x34434082430129 0x19c0a682690156 0xfc4075829a812b 0x654340836509da) (w 0xc2404a8bb103ea 0x19c055814d04d2 0x21604289d5012b 0x26040db81e502f1)) (q (w 0x2ae2bc8bc507ea 0x2dfc45c840d0551 0x2f1405584c91762 0x2ae2bc898104d2) (w 0x269c35883b513a5 0x15e405587b3010a 0x1960328067012a 0xab456c80e902e9))) (q (q (w 0x2160128b6e80cf 0x1ce204ac899138d 0x1c82055c613015e 0x2be3d787b701c2) (w 0x1902068c07702b1 0x167a070c44f08a6 0x2dca0a6c2d3160e 0x125425c418584be)) (q (w 0x74412d41958792 0x36e06d8158832f 0x24076419b80ea 0x28c31b40ed8006) (w 0x70447e41b58806 0x87404e80490036 0x183c0ac8157043e 0x244200dc27d108e)))) (q (q (q (w 0x6c19540498422 0x12da00dc633065a 0x16cc09b409d88aa 0x6de52287c0826f) (w 0xaa20e0c3e10d91 0x4cc25641c785a2 0x2acc116834083cb 0x24442a685130b32)) (q (w 0x255c42f41fb8b06 0x15c4559822d0176 0x1f140fd8127101e 0x16a42c085830b5a) (w 0x42127c7a911b2 0x74455982ef045a 0x160c3e2803106ea 0xaf417c425b8b52))) (q (q (w 0x74137c7070566 0x1f2405d80110c2e 0xe742ac8201045a 0x1f1c28983471566) (w 0x96c488854d152e 0x1f2c3ae87c50f2a 0x16a42c085830b5a 0x1efa00ec7a911b2)) (q (w 0x139c32584ab1656 0x93c0f187c70c1a 0x1ea426187c909e6 0xddc09386e506da) (w 0x2acc11680bb0b02 0x160c2d6880f0ae2 0x16a400e81fb0062 0x1efa13bc7c511b2)))))) (q (q (w 0xa8c1ec83e1087e 0x1f041c084f712fe 0xf409284bd0996 0x2acc10582771232) (w 0x203c1bb83750ae2 0x740fd803106da 0x160c2b787cb0f8a 0x16b424888d90b52)) (q (w 0xe044ab83c0803b 0x1f2411681250176 0x192c2b8824f1566 0xf1c093880f0c1e) (w 0x740fd86990d2e 0x160c2d689d30f8a 0x7646c85a90b02 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(8,1425561),(9,136904701575352),(11,117660630597718),(13,8782600301256811104262809595404302),(14,8707727996186226860096),(22,8043744286519219970071),(24,129757674610888),(27,106115154051119),(28,125356406562984),(29,534854177714488233604045676689),(30,15772377261),(32,128108406931627),(34,117660227911766),(36,136904701509805),(38,100613904400431),(40,544755279586692096805764759696),(49,136903694672053),(50,133605495619799),(51,64986515114354248252702858),(52,842273747646120104),(53,481935191867514911),(56,8120885328),(61,4722780864068981317663),(63,8412557569709867106472),(64,981887535050621074),(66,824254950485975175),(70,11678122127),(71,134156727574675),(74,1121529912643715272),(76,1026923531458674856),(78,1585337445699518489),(82,14698258589),(85,117659959230487),(87,579421831705618373486062067726),(89,116010826260627),(90,828762946549137542),(93,1425454),(104,157232243326993),(108,1121529912375025817),(109,211692274311151630),(110,118477903405421912725274630),(112,15052993573043099418649),(114,968367938397724810),(118,117657945956491),(123,8080502667232071082118),(124,1612345298024849446),(125,981890282352779328),(126,134702188167317),(127,66526359593016),(132,119858847760400),(135,981883686357368922),(137,8043618117555973234715),(139,9187442420744721891414),(140,1121530461996646552),(146,15772237997),(147,125358554357905),(148,1094477525533565062),(149,1026941673333424296),(150,8412557569709195894923),(152,1288061931101593614),(155,133053860028530),(163,8080637777421459062870),(164,9150639005139001606187),(166,1121515066753458342),(173,117659824955478),(185,91819019944070),(186,94018043199622),(187,842273747645841542),(188,124804368777350),(190,9187573048773214306472),(192,14905419600110310195234),(193,92918531571846),(194,968375087236817043),(200,6752197464743073595478),(202,193522637168717),(203,1089973376687399081),(205,211692274311151633),(207,128655813443690),(208,9003105606939157643476),(209,10847144907794660253702),(210,136905507037357),(215,15839207605),(218,16617236416925606785221221818539524102),(219,846816880412436791966988501014),(220,106115153993775),(221,1035923583082487942),(222,1035927981128999046),(223,8670951598329846628490),(224,4722884447410435317786),(225,136349643128921),(226,136905037054121),(227,824258249557745814),(230,8412544060560386654376),(238,1103507265045233832),(239,1121523313292009641),(240,576508584213602329),(242,117660294799507),(243,576524531696025650),(254,1053937981860438154),(255,1053944578930204810),(258,284753715345052492021589286929),(259,828762948831117480),(260,1094498968963309715),(262,1067478468093370536),(265,119857237680263),(267,1515585),(268,1544784703926820886),(273,68915671629080378826129576),(294,1612380482799722566),(297,133050571571281),(301,9187541513131267637312),(309,1094498968694874259),(311,3894599010619096254861006367719458),(312,117659086274576),(313,1089971177462849682),(314,1089973376486105234),(317,112443752355270242096283730),(319,98968060395688),(326,9187469458284666486870),(328,13355929156955450859567),(335,6899915550115495256198),(351,963849490866233359),(356,9003105606937009897652),(358,136903694819512),(364,614061785242683180695385620511),(368,1026919682631073959),(369,11807033199947460640833),(372,2040001),(376,9150454355355659141272),(379,8117382631936224346265),(381,9187451429043555442842),(382,106115154428032),(383,1103514962096447634),(386,981886983817895994),(387,19109680895795185690677187267669344262),(396,1288077325875011601),(397,126449676247070),(398,14832697501),(399,8120705079),(400,1360189902138236942),(402,8043618171433854951451),(403,71032730695474725604622400),(407,828762948898070675),(413,70374851715098),(417,963872585039945786),(421,896339318646545811890508259356),(423,16711909557),(425,133605830860978),(428,1040455773099180166),(430,70374851739677),(437,14027169822),(439,7416487435122425118868),(440,128108541304966),(441,30226576990133040641015836),(442,136903225057464),(445,1288059733152096281),(446,1103484724587069579),(449,16241926317),(450,1121523862846480534),(453,127007620407462),(454,12550594707),(456,1053945129088696492),(457,65889888668765151050661916),(459,2028404386284037923462673126735878),(461,23623311433),(463,990912328102002771),(465,175929981149239),(466,183623408033806),(468,1504258906229186574),(472,129207784546474),(475,1734183115005848895502),(477,1116991675178483841),(487,71031291808897980798419078),(488,8412557571358463312011),(489,125359091155125),(491,14698479797),(495,136343804370974),(497,1802445),(500,12470404365078758055954),(501,128654538793098),(502,12470512453668838203410),(504,106115154485408),(505,1094498968963571890),(507,10551929455767118389273),(509,1914086472320417806),(511,247616118703174372530829410332),(514,112443752355270242096021554),(516,963872582959571002),(517,68916815340722098231640220),(523,1035929081647349934),(524,9150548929847785488473),(526,69521204589670402100478086),(527,1062978719844090060),(529,68915671633582329186009230),(537,133055739748507),(538,9187573053174482428104),(557,1026940026482163865),(561,8929174493463661822102),(563,1116998822540935297),(564,136354006220952),(565,819754099772031030),(576,1058470171944280203),(588,599233709660938544266187636774),(590,129207784661197),(591,125359158419656),(592,55313078906619119475613722),(594,136352395329665),(600,11610079248),(601,133606166798551),(608,194620672491619),(609,16242262243),(612,15705358563),(613,16242229475),(614,1090000867430719627),(619,1253521),(623,133052651946000),(624,183624683593798),(629,1059731987519132603201716969498),(631,70729023424472431063023751),(638,1040432130579177622),(639,842270998598467723),(640,1925340),(641,1094498968694833299),(650,1876176),(651,12953510016),(653,1121523315976642774),(658,9150449851754151936057),(660,12765561280206010277919),(667,3209985700644520189978),(670,1288059732078305297),(680,842269349062525062),(684,129207449002157),(686,86445058975820438833455118),(691,1022423230030520473),(696,136903694672041),(698,960671696029278924051612762146),(699,1675405039931916340),(702,9150639005139001679915),(714,2066283055127776673814),(715,1121517268058636493),(721,75264635327079107953885337),(728,3473536),(732,14351864145614343323654),(733,8633913992245169733770),(734,14499438098204019736582),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,15089887040847405711394),(740,3481903),(741,3514655),(742,3547451),(745,579413972580698003048348508174),(746,136354072633434),(752,3547409),(754,68915671624570731414888598),(755,3449113),(756,828762948495417479),(761,2351232),(765,3539072),(766,102816082608267),(769,119311374540951),(770,12550750235),(775,3547439),(778,2029367053930761338902),(779,34760565381055563587575855),(781,3547447),(782,783706608773414958),(783,1049431081818857606),(784,3416379),(787,1693419988129865753),(789,80273610948638),(793,3547457),(794,12322825909438941159438),(795,2028448957264014187361744988487686),(799,14942313105852063088706),(800,15052993570294320398402),(801,127008761372873),(804,3481935),(805,3514703),(807,3514715),(809,117570471193471488694116358),(812,38689869393186286190911510),(814,3514711),(822,1012735900393173226457181380626),(827,188568324718606),(829,8590688336),(834,3449191),(840,2973999),(841,287236849716500806075570118703),(842,134702725243050),(846,1116992773347090489),(848,1116972981198831736),(849,1053941280395296874),(850,35063091961341453690814502),(855,16616688732437931716369072554770653190),(856,1121521666105204940),(862,1026919683100868776),(864,1053937981860438171),(866,3948017612971300872214),(867,8590467132),(869,3408000),(870,3440768),(872,576509136654090262),(873,38690090862199362336251929),(895,810742502202212376),(903,824254950418882710),(909,133605831188693),(936,12618090917005437370455),(937,1089999759597133854),(941,8120926288),(943,864771402066083904),(945,963869287847886934),(950,806214706070511642),(956,15772360905),(962,1026919682631098536),(964,12765561280206010277917),(968,102816082509963),(1018,1035926881885814886),(1020,576510784042164241),(1031,125359158403281),(1032,3383583),(1040,116560246309013),(1041,12550815771),(1042,3449209),(1043,3088705),(1044,4722911482203211309112),(1049,194065882857486),(1050,3383424),(1051,576527280542253112),(1053,8590655568),(1054,4722884455657577693222),(1055,824256599686439062),(1056,576527279736946744),(1059,3547423),(1060,576510784042164238),(1061,1058448728514674830),(1062,1360143716006092842),(1066,3506304),(1067,2547840),(1068,136903694655641),(1069,101167352135703),(1076,1288059732078305294),(1079,117570471175457090184601610),(1080,15772483792),(1082,1121523864993988761),(1083,136905506832562),(1084,15772434634),(1088,3514721),(1089,2892097),(1090,2744448),(1091,2744623),(1093,15052993575241854238749),(1097,1802413),(1098,229),(1100,1876188),(1101,3449175),(1103,3247018808627060531226),(1108,9150548936445525671993),(1109,1040432131183337622),(1110,1117027414004408500),(1111,136345415245854),(1112,1117010367546597430),(1113,1121530462063755417),(1114,1121496924475826326),(1115,14315123807345938333762),(1116,136905506881720),(1117,120409073991819),(1118,12550815917),(1119,12550815883),(1121,136905506963634),(1122,1094504467595583658),(1123,3383631),(1126,3416411),(1127,136905507012824),(1129,3247018808625449869326),(1130,1121524414682021974),(1131,16644055070),(1132,16644571265),(1133,136351656714294),(1134,136354877939814),(1135,1044962120432017583),(1136,1040432130981970062),(1138,211690075287896078),(1139,70370824732686),(1140,16711983288),(1145,3449203),(1146,8080516165936191045776),(1147,102816753819802),(1153,113643749955256794804297784),(1155,3416435),(1160,136905037242576),(1161,129207784136843),(1162,129207784038539),(1163,1441222257623441463),(1164,15772434602),(1165,1802357),(1167,864757652734271518),(1168,14765433011),(1169,958557),(1170,3481963),(1171,11585073225236054728730),(1172,125359091253448),(1173,3416427),(1176,1802349),(1177,129757875929289),(1178,6862977020473640075402),(1180,576517380843626510),(1183,864788995325296698),(1184,8634112159971199967296),(1185,136903694680169),(1186,1914089222441615402),(1189,1094477526070509718),(1190,1094477526070542490),(1191,129207918862540),(1193,1121530462130856089),(1194,133603213631642),(1196,1121530462063894697),(1197,136905573990569),(1198,1288077324264357913),(1199,1094498968359362743),(1201,8590688344),(1203,576519582350270546),(1204,1099011915513651410),(1206,8590467128),(1207,125356406628497),(1208,106115221397657),(1209,2028466291749516060052333485178886),(1210,175929981149209),(1212,1288061931101593622),(1213,391851652568793113),(1214,70371898548250),(1217,576491542320398358),(1218,70370824765462),(1219,70370824732689),(1221,1121529911972421813),(1222,127008761110697),(1223,15839338695),(1224,157232243359761),(1226,576517383058546710),(1227,576510784042164246),(1228,133605831139541),(1230,1998941),(1231,129205166907531),(1232,16711295006),(1233,101167352135815),(1234,4722762847470307696671),(1237,990862294886580280),(1238,1693423836756484184),(1241,1089973926376145066),(1242,1288077325875011610),(1243,100616656699542),(1247,1121529913046130869),(1248,130301792436240),(1249,136905574113496),(1250,136905506963666),(1252,129758143275051),(1256,12765561280205473407007),(1257,16712098028),(1259,8707800018039761018936),(1260,1999021),(1262,12507189738243388162054),(1263,8120926233),(1268,123615100178952993743429642),(1269,129207784653004),(1270,1540287703315832914),(1271,1062978719844114650),(1272,1417309),(1273,129205167038618),(1275,110025605509579661912916011),(1280,15772385453),(1282,8560329705972183711912),(1283,125359158263965),(1285,8929061901822569136274),(1286,1999083),(1287,175934276632641),(1289,1121521666105114777),(1291,576524531696156754),(1292,842273746773524627),(1296,102816619602074),(1297,1012721393541574235948121825294),(1298,1121523865061089449),(1299,136904768684201),(1300,16711876777),(1304,1288077325875011598),(1305,136902151168160),(1308,1585337445699477584),(1309,1089990971155439762),(1312,1121523315305160857),(1313,16712098012),(1314,12618090910408166268950),(1315,12618090910408166268998),(1317,27808651491857247890653210),(1318,136903694680245),(1319,16712040629),(1322,16309256373),(1323,16309387445),(1324,2974031),(1328,106115020095641),(1329,100065222467638),(1332,129205167055002),(1333,15772377293),(1334,3506241),(1335,1121529913046163637),(1341,238047421874190),(1343,8966135548799832473746),(1344,1040432681274695830),(1345,788210208669253766),(1346,136903694557337),(1347,1441222253865295901),(1353,136904701657254),(1355,136905037054153),(1356,9664061455),(1357,1504258906229702670),(1358,70371898548246),(1359,136905574121641),(1360,129207784399021),(1363,1089970077414260850),(1364,837768498281513018),(1365,98967590600734),(1366,106115020071065),(1368,136355684122804),(1369,864790096045736000),(1370,824256600088977543),(1371,12550774938),(1372,1035945574924869696),(1373,1094503917638443174),(1374,995413179554291858),(1375,127008760971335),(1376,532536),(1377,129207784300717),(1378,102816082665626),(1379,102816753819818),(1380,1121521665232412825),(1383,833266548525547670),(1386,1504261105521393734),(1388,968374537145409671),(1392,8670987648018593210506),(1393,1058470170803527855),(1399,16711589918),(1400,16711516190),(1401,4362526745),(1402,576524531696156722),(1403,916148777717380206680179359774),(1404,1558304301117038618),(1407,1044936274593112094),(1409,9150404799260976144438),(1410,136353804386393),(1412,83571004612638),(1418,8117342099539577962640),(1420,12953485342),(1421,1044952773643403353),(1422,981870484633411611),(1430,73146875099735434166681735),(1432,85771571306524),(1433,4362567736),(1435,15772459226),(1436,7121276478999942758446),(1438,136905507012792),(1439,8707921672960638042284),(1443,564555066033151200969620537478),(1444,1116991675178483832),(1445,1558304301049856026),(1446,1630361895557619754),(1447,981870491076845706),(1448,14698373293),(1449,968375087236792473),(1452,124806650757288),(1453,8412557571359201657000),(1457,1012654900665982928595003260938),(1458,1932092074401251350),(1459,8412584595156257628305),(1460,68915671629080378624761991),(1461,1999081),(1464,1878064824006230066),(1466,1040432681274720431),(1468,977364692157743238),(1470,1121523315237912727),(1471,1121521114201645228),(1472,70373710807054),(1474,9150404794861318774800),(1475,8120893520),(1476,10552519480646496935950),(1478,85768014356507),(1480,963872585039691799),(1486,360328655274328078),(1491,1504242962169978911),(1494,8590655505),(1495,96218677321870),(1498,134703060787329),(1501,157233317142550),(1505,70376864882743),(1507,1288055334031802385),(1509,1117013116661907613),(1511,1040432681274515591),(1512,6863017558368784269427),(1515,136905574113464),(1517,117659825201238),(1522,4362559517),(1524,9187523509178923942041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf409284cd0731 0x15c455989f31542 0x274c3e283b3101e 0x4962d485830b5a) (w 0x24440e284cb064d 0x16a42c189d3024a 0x1aac3278af8824b 0xc24085824b0aae)) (q (w 0x2acc3e0820b156e 0x1f1c289849f097e 0x1f14488854d152e 0x160c2b789d30f96) (w 0x1f242d684910b52 0x49646c801d024a 0x120c150843f0959 0x82c55b83090866))) (q (q (w 0x203c1ba85711566 0x74092803106da 0x160c2d689d30f8a 0x1a4a00ec8d90b52) (w 0x1f243d4861704de 0x15644d980bb0022 0xe74100820b045a 0x1f1c28983471566)) (q (w 0x96c488854d152e 0x160c2c0801d0f2a 0x16a42d687cb0ade 0x1d743e288d913a6) (w 0x144c54f401d8b6e 0x9540888536824b 0xe3c1b38972838b 0x11e407a84b5070e)))) (q (q (q (w 0x23342f3867508f6 0x17ac2f68811003e 0x31c4ae859512f6 0x48c49f401f8892) (w 0x1d743e1801f0216 0x16dc00e85390f92 0x1ea40e287ca803f 0x11fc391830b0ad2)) (q (w 0x7c3e084a30906 0x7e2d584910b6e 0x103c1098b4f0839 0xd1c503830b117e) (w 0x166c36285110f52 0x12ac35887c11386 0x136c063801f0f7e 0x7429c87c90a86))) (q (q (w 0xb943838281055e 0x16dc46c82d30f2a 0x1cf45da85ab0922 0x284c08c401f8b6e) (w 0x2ed400f859f0d62 0x742a184db11b2 0xd242798ab8803f 0x1dc12286e481eb)) (q (w 0x14e426180f511a6 0x151400f8ab30a26 0x1cf422488d9003a 0x2cf207ac5b70f7e) (w 0x144c07a811983a2 0x742a2801f1566 0x289a07ac5b711b2 0x2b2438380f50d62))))) (q (q (q (q (w 0x150c00f8ab30a26 0x7426d85b70a8a 0xf8423e401d91b2 0x3d6578874e803f) (w 0x7160058007168d 0xb943c241fb845a 0xc54525421385da 0x96e56389b2849f)) (q (w 0x9be0ce82550d49 0x1bda13bc8870441 0x149213cc6e5063e 0x95414e427d8d3a) (w 0xa7600e88e68537 0x107a151c8830971 0x88a159c52d075a 0x88e0c78229045e))) (q (q (w 0xad637c80c901a1 0xaee15586030b41 0xaf63a082bf02ad 0xe92162c9450b61) (w 0xb9c4b842d78712 0x2be18280ae85cf 0x1e62177c6950b51 0x7d448c42f9863e)) (q (w 0xc9e0d78ab0860b 0xbe617c82370f7d 0x150c2a485a30e11 0x160c52782af0572) (w 0x20d43168bdb065a 0x1efc00e87dd0f32 0xbe617c87e505d2 0x14e402282ef1365)))) (q (q (q (w 0x49c12443398986 0x153427d8828824f 0x1f9445481270493 0x743ee87630b06) (w 0x16b420d856f0f7e 0x28a2093c5390b52 0x14e42d68ab1101e 0x132c28488710312)) (q (w 0xbe409387dd0986 0x130c022833903e2 0x514008816483e3 0xa14123830b0673) (w 0x16a419383311562 0x14e40f882e90b5a 0x7c626182f9008a 0x87215ec10b0579))) (q (q (w 0xc3215fc247057e 0x91c15f81db057a 0x17ec423860f008a 0x168a15ec2f90f06) (w 0x160c52783b50a92 0x235427a42bf869e 0x87c49c81930fbe 0xafc0ad86e900f2)) (q (w 0x1f9415782b90e12 0x183c3ee831f12da 0x1e0c0f887990bf6 0x56e15e87bf05f2) (w 0x2b1c47b85390d81 0x16cc3f241af835e 0x56e0ad801d05d2 0x2af20f8c2430ec5)))))) (q (q (q (q (q (w 0xc2c2d58569011e 0x7c4047c2650afe 0x7c6022815b047a 0xe8a15ec3890589) (w 0x92424883c70546 0x22a44b642498b5a 0x1efc00e815b0af2 0x4943f242a383e2)) (q (w 0x1efc3cc801d1786 0x4963b182a303e2 0x62413281270721 0x7c4022815b024a) (w 0x215c14b404585f2 0x1f944548248824b 0x15144ec89d30ade 0x740ad8799008a))) (q (q (w 0xfe2022c1f10f7e 0x2c620784850162 0x18da08cc5130231 0x27440508401008e) (w 0x54327833b0f12 0x261442a85cb02ae 0x19ec4b183630222 0x110c2228640802b)) (q (w 0x56e3168974824f 0x62619881d10071 0x13920f8c01d1309 0x265434284411286) (w 0x9261a684bf0d9a 0x1d0a132c01d0d95 0xb6523842d005a 0x88a151c3830039)))) (q (q (q (w 0x1abc0ab4223859e 0x34c15882b70626 0x239c4b686c7108e 0xac6191801d0bf6) (w 0x21bc18083110b7d 0x194c2ba42bf82a6 0xe5c15f89851306 0xc8c00e85fb0b9a)) (q (w 0xc4c15b807d0106 0x18b4195832d0562 0xac6191801d106a 0x2a9a15bc3eb0619) (w 0x2e7215fc23d0486 0x72442542c583b6 0x646071819085f3 0xc46119822d0d79))) (q (q (w 0x12fc57a432784ba 0x21411980388677 0xa84474817704ba 0x26140fe86048683) (w 0x162c00e80f50ef2 0x2a5a0fec18705d2 0x241c57b43458422 0xd5600e8265130a)) (q (w 0x3040fe8345000d 0xa841ba834111d2 0xa84166825d02ee 0x1d24124874a83fb) (w 0x2a7400e874d0e82 0x2d9c47a4249803a 0x30412482b71466 0xd0415088e901c6))))) (q (q (q (q (w 0x5dc07584ad04d2 0x72124c3410176 0x11244ca82b785d2 0x75435e42cd8df6) (w 0x226c2168aa11636 0xd341668bbb0bda 0x38c47480c104ba 0x9a407584cb0542)) (q (w 0xd1615b8a9c859b 0xd143a043578e92 0x3ac0608357059a 0x5dc1a080bb0492) (w 0x127c50381388493 0x130c5ac8a0113e6 0x92427c84f70a1a 0x99c13488e903fa))) (q (q (w 0xac15282a104ba 0x112436a41fd82ee 0x99e2e181268493 0x6de3e581b70f7d) (w 0x16c2b7853106a9 0xf4448885a90216 0x61c2a2836b03de 0x92c3a682e915e2)) (q (w 0x23a40fe80c104d2 0xba40f8405b8542 0x23a40c383d10216 0x1bd419d86f083df) (w 0x91414e80750de6 0x8cc05d82e9003a 0x1af4289859d0ade 0x974134824b03de)))) (q (q (q (w 0xa8447481fd0182 0x9a42618a9300b6 0x253c009405b854a 0x14e429884cb072a) (w 0x9a402d81f91232 0x16e15088e903fa 0x28ec2cf841107f9 0x1d4c5b8826483df)) (q (w 0x1320f8c74d0e92 0xa8c17e404d803a 0x1af20fcc2690452 0x7e412e88950486) (w 0x88c0d381cc83f3 0x18740dc86a083fb 0xaa417488bf071a 0x22f40fe81f91346))) (q (q (w 0x7f644a81f9054e 0xb54167822900fd 0x2d240dc8b3880ff 0x22f40dcc2d5059e) (w 0x7f40fc889500fe 0x12ac032407f85d2 0x159423f81a083f3 0x9840e341a18e36)) (q (w 0x88e46b803683fb 0x996060876d0551 0x8f40dc82430399 0xba401b85b31002) (w 0xb620dcc2370176 0x16cc3dd87f10292 0x91c11180bb006e 0x1fc11b80bb05d2))))))) (q (q (q (q (q (q (w 0x88c54c88e4806f 0xa9c15481930182 0xba45068247050a 0x8dc0dc82cf0176) (w 0x6e201bc0370293 0x216c06d429d87e2 0x594251857d1242 0x21c1748149048e)) (q (w 0xdc03f82cf0176 0xa7411b80110372 0xba411140378a2e 0xde11b80bb006e) (w 0x1fe169857b17ad 0x261206dc5b30ded 0x16c155414984ca 0x88e22384b68373))) (q (q (w 0x20c1de83070851 0x9964458a2300fa 0xb740dcc1b9054d 0x136c10641ab8356) (w 0x4de09b801c841b 0x68214ec0370039 0xb4419741a183f2 0x62e0c58ac88543)) (q (w 0x6ba018c8950061 0xcfc01d41af831a 0x6d619b81b48077 0xc1a016c4210059) (w 0x16d44d542a3866e 0xb3600e8498854b 0x2ea01dc3d50075 0x4d427f42cf810e)))) (q (q (q (w 0x236046802e826b 0x62216ac91f0e71 0x8820afcaad02be 0x169a0c4c5230d22) (w 0x137426d87fd00ca 0x26644a809880cb 0x6fe0df8b370015 0x6e2089cb1d0225)) (q (w 0xb2c38942d98326 0x78c15788b91016 0x13ac1818329086e 0xa7601b804d053a) (w 0x93a17ec5350695 0x2e340f18389092e 0x1d0c3a587190e76 0xc5417e85ac83c7))) (q (q (w 0x1884495862d053a 0x2e242f588110b96 0x1340f180af163a 0xdc0fc84ab0176) (w 0x1f0407d85d2815f 0x235c04e874e81f7 0x78e01b8738813b 0x93e570891505f1)) (q (w 0x14ec15980410a99 0x1e6a020c9eb0762 0x260a14ec70b018e 0xb0441b42b3818e) (w 0xb04521874e85f3 0xbf62fd861b052e 0x24a2091c1231695 0x12cc4cc81f90c86))))) (q (q (q (q (w 0x3f428180be8607 0xfd4136856c817f 0x9b60e489b681fb 0x5a454c8151015d) (w 0x8b4107823f0176 0x4405e803703f2 0x14c09d4151845a 0x14004808a8277)) (q (w 0x2f40538502860f 0x1b2c4668122817b 0x2d2453f85b307b2 0x340878aab1552) (w 0x90c00e410f8d46 0xa4649882908247 0x1c143c986270f75 0x8cc00880bb0522))) (q (q (w 0x1b2c366892b104a 0x8cc00842918246 0x209431387130653 0x1e8c40585b30d9a) (w 0xca438542918522 0x16cc36688250c4e 0x7e4148879b0fe2 0x153c032810f0956)) (q (w 0x224c16485790956 0x26640a8410f83f2 0xbcc0e6415184d6 0x2c5405741cd806e) (w 0x2ec0b48a99017a 0x9b4119824501ce 0x54401b899903f2 0x7340c882ac815f)))) (q (q (q (w 0x2bc17086bd0016 0x12ac2a780650842 0x1af2057c10f02a2 0x230c2bc809512b2) (w 0x7e40878151015e 0x12ac2a780651332 0x16aa04ac1f91236 0x39c38740af83f2)) (q (w 0xb543a7410f8022 0x194020809482a3 0x290a020c4ab0a9e 0x14c5d7409583f2) (w 0x59a09cc30f0272 0xd401781010112 0x4e40f981830352 0x3f44cc84ab017e))) (q (q (w 0x158421c843b0082 0x1d2a044c011015e 0x1b40ab8743057a 0xd408581db005e) (w 0xc2c18485350352 0x172c04485ad0252 0x10ec0fc801d10aa 0x104008824f0872)) (q (w 0xbe05785610956 0x12ac01782e70101 0x2bc2b0804101fa 0x3f42558080805f) (w 0xec02840358082 0x16b40c38543068e 0x7240e9808c8077 0xec1788161045e)))))) (q (q (q (q (q (w 0x2f401a88bf0306 0x1944cc81f9005e 0x10407e84ab0a9e 0x158421c843b012a) (w 0x20fc4a5402f815e 0x10ec0578561005e 0x674092402f8082 0x20da01ac7110e06)) (q (w 0xbf201dc7a708aa 0xec1598749033a 0x90c00e827d006a 0x7e411980358176) (w 0x15942b7856d0496 0xc0c04a804112be 0xd2017c329005e 0x92c2b782330022))) (q (q (w 0x10c42b6856512be 0x10418181f9005e 0xe4184402f812a 0xd444986bc806b) (w 0x153c0328041005e 0x16aa017c1f90956 0x15743c940358abe 0xee42a88490b96)) (q (w 0x7e4017889316b1 0x14652c83c08083 0x2ec032c0c71539 0x20401d870a8103) (w 0xa9201dc0bb010e 0x1cf437d874f08aa 0x1fe43d4408184fa 0x22600e87c10dca)))) (q (q (q (w 0xab2046c1f90a01 0x13240d681f9006a 0x256020802f011a 0x13dc0eb8035054d) (w 0x7e40d68095087a 0xbc04684c90082 0x1e8c0358792806b 0xe42035c7390f36)) (q (w 0x61c0fc85ab0abe 0x104046802f0466 0x7401d8080805f 0xbc03581f90232) (w 0x10411980bb0022 0xbe255808d006a 0xbe01782430081 0xbe01781f914a9))) (q (q (w 0xd6027813b029d 0xee296820d0a65 0xb4415085e90169 0x1e8406b87488083) (w 0x5c01b8044809f 0x1e840658710802f 0x932035c9ed0856 0xd34027408189f6)) (q (w 0x1d3a046c42b0852 0x1b4a04ac6fb0596 0x245c40540af87c2 0xc9205ec7c90f46) (w 0x15e44ad40bf963a 0x172c4c886e081fb 0x4064c2885501ae 0x46638582b90f81))))) (q (q (q (q (w 0x6e207ec0fd02f9 0x742504125835a 0x1f3418a80370f9a 0x1cc43dd8111006e) (w 0x5411a801c8253 0x1fc44c884970dee 0x1e9c4da80170956 0x1ffc3bb87d70252)) (q (w 0xb3c39887bb0222 0x5639887bb0262 0x17ba094c70f0bc9 0x3441e6807707f6) (w 0x4ee29c89ee8273 0x201a0b3c1d90c3d 0x4a20bec7df1472 0x19742154129912a))) (q (q (w 0x160028b2c830f 0x67e00e85b3033d 0x2a4a0d4c0e30009 0x1dba0e6c2e116b2) (w 0x5b60b68171169a 0xafa0e9c0c70335 0x1943a641d984c6 0x4dc01b87a50f1e)) (q (w 0x17ec307832080cb 0x1d3437a8075026e 0x19438a833102c6 0x76413982810f1e) (w 0x17cc5e34065806e 0x1e3c09b82470dea 0x196032810b0e9a 0x31c09b88231309)))) (q (q (q (w 0x19401b87a50e9a 0x239a032c0110e2a 0x4dc01b87a5018e 0x2ab415f41d9810e) (w 0x21542e581310e5e 0x1d3404381d90e2a 0x1e3c03287b9026e 0xb2c00e896c80cb)) (q (w 0x1f8a0ecc7150f96 0x1e3c255874d03c2 0x78638a8065003a 0x1943e58af30e29) (w 0x18b450787ca849b 0x93e032801d106a 0x80c3dc82d90435 0x1943e5878f0626))) (q (q (w 0x124c1e586408407 0x65407089631076 0x1b1a070c8551102 0x16c42e487cb0406) (w 0xcb2101c065003a 0x18b43b985c50586 0x1f543fd80e1106a 0x1fbc00e824f0406)) (q (w 0x9343d281d9101a 0x1943e5871503c2 0x764163896c83b3 0x1943e58715003a) (w 0x2614050847c80cb 0x28642a864f023a 0xeda032c01100c9 0x111c21641d981ae)))))))) (q (q (q (q (q (q (q (w 0xcac3e541e1869a 0x86e11c82528407 0x80a126c2e517d1 0x16aa101c065046e) (w 0x264426f424f8b0e 0x4dc03288550b96 0x18403b809284c7 0x2a9c39780b9029e)) (q (w 0x80c11986f50282 0x19433d84910472 0x176c31682630216 0x192030c137106a) (w 0x167a030c0610436 0xa2c15489a316f2 0x52c40680b70506 0x5a415782cb0f4a))) (q (q (w 0x4dc191896d15e6 0x14f43d240b78e2a 0x172c38a87cb006e 0x19ea0a5c13710aa) (w 0x65a0a7c13704a6 0x2dc55381c90372 0x53c24881410e5e 0xabc16587a5101a)) (q (w 0x52c363896d15e6 0x42c09b80650122 0x137c030871504c6 0x1244152406180ca) (w 0x19411680608123 0x19614088aa80c3 0x2aca030c0610e99 0x8cc1168b75158e)))) (q (q (q (w 0x7d401b87c5064e 0x1b4473873c816f 0x30401b801d11c2 0x88a0a0c8ab026f) (w 0x1f3424784911066 0x741ac8b7f0a56 0x1efc0f680c116ea 0x2a405681b300ce)) (q (w 0x5040fb873d0ebe 0x6da054c0371156 0x112c39e87c10432 0x1b920a5c7bf0e0e) (w 0x52c05480770472 0xb4c14487cd12d2 0x37c39e81d10f0a 0x7dc033875f015a))) (q (q (w 0x6cc3e2814103da 0x30401b80b70f52 0x2102033cb751156 0x13ec5bf87cd0896) (w 0x13dc27c87070f7e 0x940718ad9126a 0xabc03380030056 0xdc00e88ab16ea)) (q (w 0x2832015c0b70366 0x97c188406785fe 0xdc3bf802b0f8a 0x1dfc05b802b00ce) (w 0x8444624067806e 0x9840ea80391566 0x6cc01b87c51576 0xdc3bf80670056))))) (q (q (q (q (w 0xdc112877e8057 0x211c068873c80cf 0x2a611c86e50bf6 0x16ec0048a0b0182) (w 0xac0d9801d00ce 0x2d6a033c0370efe 0x1f1403381e9131a 0xdc3bf802b0986)) (q (w 0x30400e80a880cf 0xdc3bf80671156 0x19e01b877f026e 0x2a645582810621) (w 0x1dfc3e280671502 0xbc0764067806e 0x22c116800b05a2 0x2a401b80250f8a))) (q (q (w 0x1dfc03387c503ae 0xd407d4025806e 0x22ac07681f90956 0x2c130828705a2) (w 0x154029822d129a 0x237c013808b0466 0x1cf401587c5004a 0xdc3bf8067060e)) (q (w 0x2dd41308310804b 0x1dfc3e280250057 0x1cf2012c03700ce 0x12ec33e884702b2) (w 0xdc00e83cd08aa 0x1c1c03f87cd0dca 0x3043e2802b05a2 0x8cc55982611156)))) (q (q (q (w 0x19c01288e10416 0x1cf2012c0370efe 0x94372803700ee 0x8e43bf4025806e) (w 0x2b52012c025006e 0x125445b402b910a 0xba438b40358926 0x1dc37040538b66)) (q (w 0x19e03b86f680ab 0x12ea03fcb870e9d 0x19d41d283b90b66 0x234c2f788110c92) (w 0x2c0c055873901a2 0x1c0c17487a7008a 0x8dc01b877b00f2 0x1e612380370dc2))) (q (q (w 0x1d0c05789230cb1 0x2a637d88d701ea 0x2b637b82050fe1 0x1b5452280750ced) (w 0x16cc05640758e16 0x2f2c0548075153a 0x8dc02281650176 0x91c03c8037047a)) (q (w 0x23c03082e9160a 0x1d4121809880eb 0x1d601b80ab047a 0xdc1788237035d) (w 0x4403a833105d2 0xba42be4075846e 0x16cc17486f680f3 0x23e05d80790336)))))) (q (q (q (q (q (w 0x1e610a80790039 0xcc456381d10131 0x76c03c801d047a 0x91c19c812a8133) (w 0xc34184823d0486 0x76c04c801d112a 0x7203cc079042a 0x31c029c01100a6)) (q (w 0xba446d821511ae 0x281204cc01d006e 0x2a601784c316d6 0xdc46d80d711ad) (w 0x23c46b40ad803a 0x1d400e82e9042a 0x23e04c801d048e 0xeec14280370151))) (q (q (w 0x74121823d05d2 0x18540ce88dd011e 0xdc17488db0132 0x741258079042a) (w 0x26626e81dc811f 0x1eea054c08711ad 0x15b403040af8b66 0xeec1278346816f)) (q (w 0x7417485450a86 0x3d62d680ed9132 0x148a07dc54f1561 0x1a44290405180a2) (w 0x4ae0ce84bf0442 0x2254018849f01d9 0x64c0ec88d681db 0x12ac02288db0716)))) (q (q (q (w 0x2a6a09bc01d006e 0x4dc46e819d04ee 0xdc46d84ab008a 0x1441c485d501da) (w 0xba40cf8079078e 0x10ba028c123003a 0x15fc2b583d9015a 0x1141a6823d0776)) (q (w 0xe2444d85d507e6 0x8840c480610c12 0x132446e819d0256 0x236c0cf808f00f2) (w 0x741748123006e 0x148425e8a04815b 0x141c10e86071256 0xdc0cf8079042a))) (q (q (w 0x3b6056801d0246 0x64c3258abf0789 0xe2429181890d2e 0x175424f80f48257) (w 0x1e42a784c30256 0x48c00e82e9033e 0x144056851501da 0xba41a9846680a3)) (q (w 0x29ec34c40ad803a 0x18405684bd0a42 0x67c047807900a2 0xb5c2ea40518246) (w 0x36c0cf893307ae 0xba411e83bb048e 0x9bc05740ad803a 0x12fc2d4856f0722))))) (q (q (q (q (w 0x23c10a80ad11ba 0x192c01b88db033e 0x18403c821d0c1a 0x14d411e83bb14ae) (w 0xba409180a900a2 0xe4405740ad803a 0x16a42b7855704aa 0x2b41e38b9d0a3a)) (q (w 0x181c4838a5700c2 0x85411e821d0776 0x236c0cf808f00f2 0x2a40288535006e) (w 0x14600e82e90246 0x1e618b82510601 0xb12047c3d9030d 0x2b6296852f0702))) (q (q (w 0x11b2076c87700c1 0x106c10a87790022 0x14429c85ad141a 0x74c02940f5856e) (w 0xdc46d821511ae 0x14c40ed824701b6 0x283420d8347075e 0x14e400e85ad112a)) (q (w 0xf02029c051056e 0x183c324821d1392 0x24cc1e386ad0d52 0x14429c80530152) (w 0x5145a740db856e 0xdf4198843f0956 0xf6405780750616 0x236c2ab855504aa)))) (q (q (q (w 0x2642b785ad006e 0x295c0308a0d0512 0x74121823d0776 0x14e4029898f01ea) (w 0x2be06d82b700a2 0x2a405784bd0159 0x14e40298933078e 0x1752029c2b700a2)) (q (w 0x2334085848708f6 0x26459f86070616 0x124411e8243109a 0x236c10a85ad141a) (w 0x237429c801d006e 0xe0448c81db00a6 0x2a602882b710f2 0x2a42658a570949))) (q (q (w 0x14415b853900a6 0x8dc05d4051803a 0x293200ec01d00a2 0x742f940518d62) (w 0x2a64898a6880a7 0x25f2056c01d0bf5 0x27645ac40af803a 0x8c411581c481b7)) (q (w 0x48e584874e81eb 0x182095c54f04e9 0x153c26141378ad2 0x51600e832c8283) (w 0x12ea0a5c54f07f9 0x7425b414f803a 0x5a62bc806082cb 0x12e20c4c01d0b25))))))) (q (q (q (q (q (q (w 0x9a4030419b803a 0x67e00e88e6833b 0x22b20d7c54f0995 0x7448141b78a9e) (w 0x75e00e896283a7 0x260a0ecc95f00c1 0x744d241db803a 0x7a600e883483bb)) (q (w 0x1b320f6c01d106d 0x7442a41f9803a 0x81600e85b08407 0x2612105c01d12cd) (w 0x153c5054219803a 0x87600e883a8437 0x2a1a110ca6f00c1 0x7441e4223803a))) (q (q (w 0x8f600e8a16844b 0x182121c01d0cf5 0x10d4030424f9316 0x94e00e8b8084a3) (w 0x18212fca4300c1 0x26fc03042619172 0x9a600e835c84c7 0x26b203dc01d00f5)) (q (w 0x7454e426b803a 0x9ce00e898684df 0x18213ac54f0599 0x744cb42098412) (w 0x9f62a7846284ef 0x182142c01d05c5 0x740ca41a5834a 0x6e00e801a832b)))) (q (q (q (w 0x1820e0c01d0381 0x153c0cb4287929a 0x96e2a7825a832f 0x182148c9c500c1) (w 0x744ca42a1919e 0xab600e86d0854b 0x7ba0d0c1a100c1 0x740a441ef8a9e)) (q (w 0xace4aa80608293 0x79a0f8c54f03e1 0x7408041e7803a 0x3f607e80608203) (w 0xbe215bca5500c1 0xbc03042bd803a 0x2f600e80bc805f 0x3820bec01d02f9))) (q (q (w 0x153c00240e1803a 0x6a62a781a8800b 0x28215fc01d1759 0x7401540a1803a) (w 0xae06c8060803b 0x1b92030c1fd00c1 0x136427a40d9970a 0x2a0fec6bd16b2)) (q (w 0xf4a162c2310456 0x11040eb418f831e 0x1e6c24b81d68593 0xb3638f84410956) (w 0x1e7439c839b04c9 0x53c24d87970eaa 0x2b410188470cba 0x1c7c16680450f4e))))) (q (q (q (q (w 0x165c4a742658882 0x1e8405582a4859f 0x5042cb851b1426 0x1143cf8265059e) (w 0x53c1e38491059a 0x7a433a42658882 0x9961648265059b 0xb26522889b03f1)) (q (w 0x4840ab8047003d 0x75c1af80350b72 0xb2406780d5170e 0x7e101864f0b96) (w 0xcc4157891b03d9 0x19d40a740478882 0x8ec530840a8593 0x92c09b423b8482))) (q (q (w 0xb3e15781448483 0x41216ac4910485 0x694264416782ce 0xb5e1178aaa834b) (w 0x90216cc6490409 0xf1c10e42418ade 0x1d441ee83fe85c7 0x1e5c3ce87a100d6)) (q (w 0xf2c4a781410a36 0xe9c132813d0882 0x1e7c35880451426 0x75c10e81f91136) (w 0x584531406b8882 0x124410e8265008e 0x110403587a703ae 0x7e00f802c808f)))) (q (q (q (w 0x7c022845b0509 0x1e9c39c80470f2a 0x7a4035889b0c5a 0x1e74220879b03f2) (w 0x12ac3cf87970eaa 0xb611c86e0803f 0x8740088047879a 0x1ac00f84690882)) (q (w 0x99425383e2803f 0x7540e2401f803e 0xd640fb814080d7 0xcc08341619506) (w 0x13602680248067 0x4c4e182890399 0x522083c233045a 0x220c0a24149855e))) (q (q (w 0x9965b2820283ef 0x127a142c895068d 0x225400642e7912a 0x2e44a800a801b) (w 0x253a003c895000d 0x225450942e9912a 0xbce44a8b6885e3 0x1792128c89504a1)) (q (w 0x225421142f9912a 0x4b644a812c85fb 0x7ea17fc89512dd 0x225410941fb912a) (w 0x71644a81c48427 0xb8201cc8950071 0x22540af42e1912a 0x3f644a80fc82bf)))))) (q (q (q (q (q (w 0x732180c8950621 0x225412641cd912a 0x3d644a80f4849b 0xb12028c89500a1) (w 0x225411d42c5912a 0x1ae44a806a8477 0xfb2083c895020d 0x99420080a313ba)) (q (w 0x10c041834d054a 0xb5a051c19f0432 0x6e2132c229155a 0x6360c682d305e6) (w 0x6fa149c2931581 0x8e437341bf8466 0xccc16c8ba685af 0x6bc18242f3866a))) (q (q (w 0xbce179873e8607 0xb5a183c6330289 0xcd419983bf079a 0xb5e179878105b2) (w 0x12041e7813302e5 0x4840ab41338362 0x30c5b1412180fa 0x4744f442d985ae)) (q (w 0x48416c8155033e 0x1d743e1870701c2 0xb5c05688470e7a 0x6ae0d5800685e7) (w 0xa12184c02f0959 0x27437d42858b0a 0x5a44ce81d6813b 0x6b415d84f682d3)))) (q (q (q (w 0x6a0d6c50d05ba 0x87c0b582930f3a 0x1724056826f010e 0x140210fc2d7040a) (w 0x6340d5413b8276 0x5c407c876a831b 0x11fc14840f982d6 0xc2401e84c904be)) (q (w 0x6ac01580fc8357 0x14c00a40fd8882 0x5c03880158e9e 0x8440fe41ab8956) (w 0x22ac15782d113ae 0x6cc01284fd1502 0x85406080d70dc2 0x12ac00b80110432))) (q (q (w 0x52459940258db2 0x1b8401b86e5062a 0x94378834d113e 0xf3437186d90222) (w 0x111c0d583c71662 0x562558017002a 0x2164007c22d001d 0xeac0494025950a)) (q (w 0x1ca436b83ff00ee 0x2b42f0846f0e32 0x53c22184450336 0x52616b84ab002e) (w 0x1f436d86ed04cd 0x4c44c880d5019e 0x44616b811112f2 0x1d6409380771445))))) (q (q (q (q (w 0xb5c08887b10dc6 0x4fe09f80928223 0x50c39e892703c5 0x97c09f80930446) (w 0x79a049c73b0922 0x45412c80790aee 0x1bc03985c30546 0x49c31f86b30126)) (q (w 0x1cec39987450db2 0x97c0a4849b0222 0x66c22284430922 0x162c2558017029e) (w 0x17844238633002a 0x1be16b80ad0b9a 0x119417882e70b2d 0x1bc1e383cd004a))) (q (q (w 0x5616680150022 0x2e42037c2b50e31 0x1ce03b80d10262 0x1bec1e684490439) (w 0x12ac00b806f00e6 0x11240a7406f802a 0x1be029806e80e7 0x1b6436b805307ed)) (q (w 0x5403786d50dc6 0x732029c4ab002e 0x1be0248245069e 0xf2c090886f0069) (w 0x80c10e81d70b96 0x2a4570407985ae 0xd41b0801c8127 0x22da00ec2d7095e)))) (q (q (q (w 0x66c10583cb0802 0x654090886f003a 0x80c03c86750b96 0x6bc049880303d2) (w 0x12ac01780110fd6 0x1e843a4804f008a 0x1e616b87f30ed6 0xb7451281cf0371)) (q (w 0x25c40af825a8127 0x872017c037005e 0x90a054c2ad077a 0x68c1e4834d09c2) (w 0x17042e18601024e 0x67c08f80830152 0x80c325826f0432 0x27dc5a6411185ae))) (q (q (w 0xb5c2e041158712 0x4c616b85c2823f 0x18fa09fc2d707fd 0xb5c45b414385ae) (w 0x57e16b86408293 0x16f20d1c2d70b71 0xb5c33641ab85ae 0x78e16b886e839f)) (q (w 0x6a0fec2d70ca5 0xb5c158401b85ae 0x49e16b81268417 0x2070c2d701c1) (w 0xb5c01a400185ae 0x28e16b80a2806b 0x7b60f6824103b5 0x132089c13d0225))))))))) (q (q (q (q (q (q (q (q (w 0x83c02f404d806e 0x35c152405f83d6 0x7ae04c830a827b 0x61a107c0d70271) (w 0xaf40ed82030aa6 0x6d20c3c2c10196 0x10c00c835f074e 0x21a44da807303ae)) (q (w 0x10ac2e581e90cea 0x10e101865d0196 0x892039cb590075 0xd3412940cb8326) (w 0xdc10b873c836b 0x85e1e684b0842b 0x105a111caf30e71 0x854009859f0132))) (q (q (w 0x1cf437d809d0446 0x8e412382450022 0x66c22083cd0db2 0x90a009c2cd02ca) (w 0x7c2009c013042e 0x60c27b824b133e 0x3ac21e82a717a2 0x9b40e481d501d2)) (q (w 0xdc25583091556 0x51441381888133 0x2d4c04a81230e9e 0x1cf404c8921069e) (w 0x27c42d5856f006e 0x12443a184970e32 0x2aaa04ac4ab0026 0x25404cc1d10512)))) (q (q (q (w 0x4c4f884910b56 0x54443a86fa812b 0x2c6439e81450446 0x16ac04c8aab03aa) (w 0x7a431689f10922 0x1cf204ec0950026 0x189c18f86fb12e2 0x1ae404e834f0e9e)) (q (w 0x16ac2b7809903d2 0x1d0c24b87190922 0x25439c801313e2 0x129c02840138956) (w 0x1945404051869e 0x14e417781be80cb 0x63a04ac22d03ea 0x28840964099863a))) (q (q (w 0xb2c04889de813b 0x3a609880e08123 0x31406187550f3a 0x172c090826f06f6) (w 0x47409840c38406 0xb640cf82190106 0x4843aa879d01c2 0x3a2062c2030b96)) (q (w 0x8d4074c6ed0db6 0x86404182f3023a 0x31c29e88690572 0x48406180bb018a) (w 0x3ae10185cb01e2 0x46405d82350dd5 0xa743cd826f01a2 0x80c2e580f101d6))))) (q (q (q (q (w 0x3a411a82f281d7 0x76c0418257060e 0x2ec063853d10d2 0x3c409080c3018a) (w 0x30e05682030b96 0x1bac18382350f81 0xa7413780d10176 0x172c07880eb0186)) (q (w 0x1f02061c0ad0406 0x1c9a062c037028a 0x44a063c4ab00a2 0x6140b980c70f22) (w 0x47c0c08201040e 0x8c408587650fce 0xb0c15780d10dd6 0x31416587f1058e))) (q (q (w 0x8640cf807d0106 0x7a431682030b96 0x2ec0d880370f82 0xc2400980c304de) (w 0x2743d740c78956 0x43408d81730e4e 0x42c0d880c70136 0x34437582310432)) (q (w 0x9bc05d82030b96 0x12ac18480130186 0x2f4421b814c813b 0x2740dc82ab018f) (w 0x31415782cb0fe2 0xdc3e081e90c5a 0x12ac18480130186 0x31656782aa813b)))) (q (q (q (w 0xe6c0e983c90725 0x70c08989df170e 0xabc16988f70fe2 0x7a435c867501e2) (w 0xf2409f40e98216 0x277c5c3839b03a6 0x3c43f881c30596 0x1f9c0f486b90cea)) (q (w 0x97405f811300a2 0xdc3e080e90552 0x30425583090186 0x90a028c013013a) (w 0x192c1e483c10742 0x3cc0a240bf8406 0x3ae01b87c101d3 0x14407582bf0211))) (q (q (w 0xc2406181e90c5a 0x146009809d0956 0x2bc37582390175 0x80c2e580511322) (w 0x68a028c4ab0026 0x67c10c8083023a 0x80c2e5812105b2 0x5c40bd8404813b)) (q (w 0x524359809d02de 0x7e447980e10286 0x11540f48675032a 0x2075c453089e) (w 0x4840cf82770106 0xf9c07482030b96 0x5fc3b48557047a 0x18b407584d5099e)))))) (q (q (q (q (q (w 0xa3c0fc88f303d2 0x55c1de84e48003 0x1ffc03784730fe6 0x133c13586ed047a) (w 0x7a435c84d509a2 0x7e434282030b96 0x5b2037c3c70922 0x3840a4809d0a02)) (q (w 0x124424983cb00de 0x40eb814f057e 0xdc028819505e6 0x81433a89250186) (w 0x4c255830903d2 0x504321400181e2 0x12ac18485010132 0x77c16e812480a3))) (q (q (w 0xe1413681cc80df 0x276282804916fa 0x6cc54081b9018d 0x4416f84ab0612) (w 0xdd42a580308187 0x66a018c0c3013a 0xf1c2d6849103ee 0xabc026809d0a8a)) (q (w 0xc416e82d30dfe 0xf12018c0c30002 0x1a6c0d1808306a2 0xe2425f81150142) (w 0x192c37e813b0e26 0x172c0908205124a 0x19d40ca870b0406 0x6bc385871103d2)))) (q (q (q (w 0x10fc05981ee813b 0x17a443a846106e2 0x27400880e705be 0x4c25583090062) (w 0x25c01f40318002 0xcfc2098103020a 0xfe2f480b30296 0xa0c05a812d0255)) (q (w 0xcfc1b780a71042 0x17a401f843f06b6 0x44255830916a6 0x22201fc10f01ce) (w 0xb84044c22b1582 0x28601b821b012f 0x284053c29f05f1 0x9d2050c2d1055e))) (q (q (w 0xdc50c81450326 0x18b401b80890692 0x341cc803b03d2 0xd6c19e80a10012) (w 0xb4415781af0022 0x6c401382fc801b 0xb44008800d000a 0x5144a0855a801b)) (q (w 0x14003824b1542 0x39c008803715b2 0x12ac18481af021e 0x7e447981e90c5a) (w 0x29c04b827c800b 0x3421f83d9000a 0xc2401f82af05a2 0x4401b80130956))))) (q (q (q (q (w 0xc22002c10f01ce 0x9fc10884ab01f6 0x39c032810f1156 0x1601880050022) (w 0x71a006c1b71339 0x75c248800d1242 0xc2407380050882 0x1bfa002c0310956)) (q (w 0x1be444980510466 0x2743ad82690922 0x4c018870b0e2e 0x1400084ab0612) (w 0xf3411c86d4801b 0x360008005001a 0x3405d80870035 0x1c1c38686fd015a))) (q (q (w 0x40098037000a 0x8e410f80ba800b 0xf3436a82470e0e 0x1c5c1a780f4801b) (w 0x1b436a81490736 0x55c4c881e30176 0x1bf43868219015e 0x4840f48675032a)) (q (w 0x101c24882030b96 0xd840d180348037 0x11d41df83c10032 0x87400d8019823a) (w 0x192c090800d0486 0x1c3437e82030b96 0x62006c7030e16 0xbdc07a40198242)))) (q (q (q (w 0x52424d872702ba 0xca00dc4070922 0x1544157815d01ca 0xc3414c87270f22) (w 0x26c12b810d0f5e 0x1bac00d81a303fa 0x1dc03e808302a6 0x14006801100da)) (q (w 0x186c18480130002 0x12ac0858441015a 0x57c02581308037 0x2fc1e080d3019a) (w 0x64203801b033e 0x87410185cb0c96 0x7aa00dc0130486 0x84c43a88b303aa))) (q (q (w 0x82c3d78ac5061a 0x1dc37582350f82 0xe6c1b087f10786 0x4408580190036) (w 0x4c0008005001a 0x19d410e82430956 0x80c32585cb03d2 0x21d442c806a8037)) (q (w 0x4411582cf0022 0x9c1d187f0804f 0x4c0008005001a 0x87422081e90c5a) (w 0x58c11d40278956 0x3401387c1005e 0x12ac0098001000a 0xbe48d81e6804f))))))) (q (q (q (q (q (q (w 0xfa401387af04aa 0x12ac18484210dd6 0x87412184070922 0x1b410c80cd1322) (w 0x4c10185cb02ae 0x27042d440278caa 0xa540f382390ade 0x11c413d84c109d2)) (q (w 0xe6c1b08369077e 0x1ad40138035003a 0x1f409881a30d06 0x55c4c880d3019a) (w 0x34008801b0432 0xc240098001000a 0x172c0f486750956 0x23cc34282030c96))) (q (q (w 0x874121840703f2 0x760d580dc8037 0x7404f83e7005d 0x6410c81570106) (w 0x1400d879b0242 0x12ac18480130002 0x192c2e5821d0842 0x6612184910406)) (q (w 0x16342b788b30eed 0x1d5414b8557055e 0xc240b7816b02e2 0x2543fb401b8956) (w 0x11c412a851f0f62 0x1e743f385550aae 0x6426a84cf09a6 0x186c47989250036)))) (q (q (q (w 0x7e41028243043a 0x140068011015a 0x12ac18480130002 0x3401680108033) (w 0x12ac0098001000a 0x9e200dc019079a 0x340088239046e 0xf340098001000a)) (q (w 0x6e255801b0032 0xf3400882390049 0x3400d84610032 0x12ac0098001000a) (w 0xa2414081368003 0x89c0e88038800b 0x4e02181dc801b 0x660678425039d))) (q (q (w 0x8fc12483cd05a9 0x15142d680010e12 0x2c6c0e5800c8037 0x67c0ea80bb00da) (w 0x1bec055800104de 0x160c00d86ff0ae2 0x360008b050882 0x1c241f085290df5)) (q (w 0x834186401b8002 0x6c1a188f70b52 0x704101810b0c9e 0x2c14006895b0b3e) (w 0x4384870b0882 0x6c28882e68037 0x342d584910b36 0x6e2208001160a))))) (q (q (q (q (w 0x16ac248807b0df5 0x43848705001a 0x23dc058824e803b 0x960d0800101b6) (w 0x6c012801d0e15 0x11042cf895b0b56 0x760008b05001a 0x1428581a504fd)) (q (w 0x7423f82e701da 0x256c2d5801b0342 0x1104006859b0b3e 0xbea002c001160a) (w 0x18c022400d91ee 0x4256401b8002 0x7400d8146803b 0x112402280170126))) (q (q (w 0x11040008b05000a 0x293424188f6800b 0x142c173401b869e 0x2ea012c25f0542) (w 0x864137810b158a 0x1f9404887be804f 0x67a016c0370002 0xc63a7802f8152)) (q (w 0x7a43a7815b0e79 0x2440268ab88067 0xcc06482ad0062 0x1401680370002) (w 0xce0178738805b 0x1140558031030e 0xc60008005005a 0x7b201ac0a3100d)))) (q (q (q (w 0xca01cc203011e 0x40558045000a 0xb0401c4033805a 0x1ddc009874e8073) (w 0x1401980390ffe 0x405580450062 0x248417f4013805a 0xf3424882a90daa)) (q (w 0x75c06080ab055e 0x1401780ff043a 0x1bec00087090e2e 0xb600987070026) (w 0x1bec3848005005d 0xdc00080130156 0x12441464013805a 0x1403781d7004e))) (q (q (w 0x400b80450026 0xba404981ba804f 0x892016ca6b060a 0x1f8410e819f077a) (w 0x6340dc8193005a 0x4c0028b51022e 0x1f7c00e8017008a 0x9e01381af0002)) (q (w 0xaa403482bf04e1 0x4c0028b51022e 0x30400e8017008a 0xba013c0270002) (w 0x9e00280270192 0xb6009800502d1 0x69c1034027804e 0x268436c40318372)))))) (q (q (q (q (q (w 0x4c0028033857e 0x2041c24027804e 0xbc18d82ac8073 0x3041c280aa8077) (w 0x141401780130002 0x43848013000a 0x12201fc0270df6 0x140d686ff05c6)) (q (w 0x4e00080270026 0x1400980ab005d 0x9c37d80010e12 0x12c0da4013807e) (w 0x27b4151807d02ae 0x226c32484e10796 0x75c10e80d5108e 0xa9405681f9040a))) (q (q (w 0x4c388803f869a 0x1bf438680050df6 0xb401380010e12 0xa9c2fe8176800b) (w 0x6cc56082af179e 0x402280170f7e 0x37c0b04013800a 0xabc4708bcf1502)) (q (w 0x40ac830700da 0x22aa013c1b3000a 0x9c06080650602 0x9e0028011009a) (w 0x28c4223823900cd 0x172c05680271162 0x4400080130406 0x4400988af000a)))) (q (q (q (w 0x9c056402d800a 0x11a013c2030b96 0x44017821d01ae 0x4c0168027000a) (w 0x1b62009c0050022 0x1fc021c3cd0472 0xb400280110026 0x3456281c48027)) (q (w 0x442208106801b 0x112016c0050026 0xb40008027005e 0x35c00f8106808f) (w 0x4c0028011008e 0x4e0008027008a 0x44021802d029d 0x4c0f48675000a))) (q (q (w 0x5c0c881288027 0x2aa200fc0050002 0x9e0028bd105b6 0x7e000801f0089) (w 0x9e55481a7004d 0x4a4042808b1095 0x10401381f50266 0x1b8a013c481000a)) (q (w 0xb63da8793041e 0xb4571848d14d1 0x120400f8027035e 0x37c3874027835e) (w 0x140208a8303f6 0x120400281a90116 0x22c43ce803e805b 0x172c0cf8a31009e))))) (q (q (q (q (w 0x7e434280f90406 0x19c223802e8083 0x106080804102a6 0x7c01382f5005a) (w 0x42568481045a 0x140088013035e 0x11e06b829a804f 0x9a024c4d70009)) (q (w 0x9e00280110472 0x10243d88759007d 0x1444142404b8f76 0x2aa4172824d0b3e) (w 0x136002818b05e2 0x1bc2016c2390059 0xea2027c7a10632 0x442028c6e100aa))) (q (q (w 0x11c09c81990dda 0x3e4027805101ae 0x172c325861b0d0a 0x80c05681f90236) (w 0x13602680478202 0x1f1c3f9820b0f41 0x13e0fc868501f2 0xc0c01682390099)) (q (w 0x9c561849d003e 0x12b400280110902 0x9e00981af0002 0xb400981af0275) (w 0x4c0d780050022 0x1ce41ef873c805b 0x2bc4013802d009b 0x4c0d78ac3004e)))) (q (q (q (w 0x4418280050022 0x9e00981af000a 0x5f41e682390de1 0xb600280110002) (w 0x12e00b804b0e75 0x8e403383a90ded 0x18e00080170e9e 0x1d2c55580cb0189)) (q (w 0x9ac0f0803f0182 0x3e41a68063088e 0x7a435c8197002e 0x1a14101865d0c96) (w 0x44016800103f2 0x9c0f48675000a 0x18d410e402d8026 0x1bc41e6807704e6))) (q (q (w 0x400b87490472 0x532031c2030c96 0x1416f85a10102 0x30401c80c480cb) (w 0x1a1403284410076 0x81c031834d03f2 0x65c00b802d05be 0x4c00080050022)) (q (w 0xb60028011045a 0x8cc03481350959 0x140088001003e 0x7e0028011045a) (w 0xe635081f31175 0xc409a81750d29 0xe416f805b12a6 0xec2568441088e)))))))) (q (q (q (q (q (q (w 0x4a406080df01c6 0x8b400080050022 0xb40028011003e 0x13c3da401f8026) (w 0xb600080450e92 0x12c3a78049008d 0x7c0168001008a 0xa2c0b340318026)) (q (w 0x2c2cf85a10472 0x111c0188a850426 0x11400280110882 0xc00f800901de) (w 0x12441cf40398002 0x17401c81d7011a 0x197400f804500b2 0x7400080130406))) (q (q (w 0x2e40b385a08073 0xc4542800b05ca 0x3bc0228441088e 0x4001801f0012) (w 0x14008823900a6 0x8cc0de4009803a 0xf642478057044e 0x240eb808d0922)) (q (w 0xe411c8053025e 0x11400280110006 0x4c101865d003e 0x16ea001c01d0002) (w 0x13ba004c1bd0116 0x8c113400b8052 0x2c010c1050042 0x2400382e50172)))) (q (q (q (w 0xc4542823900a6 0x140088441088e 0x400f80450026 0x9c00181ff003a) (w 0x2611c80088017 0x89439e82930e71 0x18b402280bd0082 0x119404c402383d2)) (q (w 0x8c1728021000a 0x8e400380530172 0x30421382330012 0x7fc005803b011a) (w 0x4400e802d0006 0x197400f8045000a 0x9c00080130406 0xe0028011045a))) (q (q (w 0x443a782390081 0x260008045000a 0x67c085806d0019 0x2e10185cb02aa) (w 0x2c06b801b08d5 0x362208001008a 0x3400dcaef1555 0x11042238009150a)) (q (w 0x12b402280050022 0x1d5401f400d8002 0xc7c39c402181ae 0x2413580210e7a) (w 0xec03c81e90d72 0x4c0028001008a 0x82004c003003e 0x8cc00d80d70f3a))))) (q (q (q (q (w 0x3401d80790012 0x11400980050022 0x8b40008003003e 0x2a001c0050022) (w 0x2600280d7150a 0x14005c2350029 0xb841ac400d8006 0x159c1178007800e)) (q (w 0x140008aad0452 0x4c03a800c8027 0x1e00080068037 0xc000801b0039) (w 0x11a00dc0050022 0x8a41178aa9046a 0x11400e800d155a 0x6c0008003006e))) (q (q (w 0xc03a80050022 0x994005400d8002 0x440068003003a 0xc0008075000a) (w 0x1426b80148007 0x2d64003400b803a 0xc25182b6800f 0x72006c01d0016)) (q (w 0x2c0068007014a 0x361948004800f 0x122405b4007800e 0xc5ac827f00e6) (w 0x1d3c06886f6802b 0x6e10180710b96 0x7e0cf844700cd 0x10943a780670785)))) (q (q (q (w 0x6c10e80710c96 0x3400a401b8406 0x14c25182b71402 0x72006c01d0006) (w 0x1240064021807a 0xbc429f8250801b 0xc002826108ca 0xbb417280148047)) (q (w 0x7400280210046 0x7e00f802e802b 0x1400883cd001d 0x18400080170036) (w 0xc00f80c10e1e 0x400b80050022 0x111c3bb8034801f 0x124007401b805e))) (q (q (w 0xf3402486d8801f 0x3c3a7844700fe 0xdca007c001002e 0x75c046839b0792) (w 0x22c43d38be5043a 0x35c3ca879d0f26 0x80c00d865d1102 0x7400b846f0006)) (q (w 0x13400780070002 0x1c031400f801e 0x9fa00dc0050022 0x30438788b5045a) (w 0x4407c801b0146 0x14000801708de 0x1a1400184c904c6 0x1c00e800d03f2)))))) (q (q (q (q (w 0x17c035401b801e 0xefc57f806d0702 0x3dc1e6821d1536 0xb1432580530db2) (w 0x1d2418d862b0406 0x98c00080170036 0x1c00684c90412 0xb7c2f4801d0006)) (q (w 0x6e0028011001e 0x3f404683d90521 0x132400b8003000a 0x400d82030cba) (w 0x1e0078007001a 0x5d40ec848b050d 0xaca006c00302f2 0x4d455a800d03ca))) (q (q (w 0x440018001033a 0x1bda006c01d000a 0xbc13984470472 0x402280050022) (w 0x362007c007001a 0x87456083cd0472 0x3c06b87951162 0x402280050022)) (q (w 0x340268007001a 0x1540cf400f800e 0x140048010802f 0x26000800d008a) (w 0x260048441005d 0x40068045002e 0x4200bc00f000e 0x11aa00dc0050456)))) (q (q (w 0xc002802b1482 0x11400d802f0882 0x5c0048001001a 0x1c000800d008a) (w 0x640934009801e 0x29b405f821d0c96 0x1e743708055079a 0x1e5411c80d70eaa)) (q (w 0x14008800901ae 0x1c000800d008a 0x87422080248013 0x1400880090086) (w 0x260078003003a 0x1b8446383cd0591 0x1780a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,215),(1,115),(2,152),(3,1573050),(4,1892544),(5,1523868),(6,1532087),(7,2031808),(8,1425561),(9,127006546452637),(10,2040043),(11,55011437918678001769693215),(13,1417361),(14,218),(23,48384350347286),(25,16710828062),(27,1581239),(34,14362787926),(41,120409006768272),(58,14362878139),(126,1121522761321037913),(158,463919145969704991),(272,1121520564580032626),(306,869290945887281182),(524,9150548929847785488473),(565,819754099772031030),(612,15705358563),(1018,1035926881885814886),(1208,106115221397657),(1366,106115020071065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x1324110824508d5 0x3f400b80150036 0x11400180050f42 0x1c00680010012) (w 0x3f40174015801e 0xc002801501ae 0x340008009008a 0xca003c00f000e)) (q (w 0xc002800701fa 0x2a001c00f0012 0x14008801300ea 0x4f2003c0030002) (w 0x8bc3fa846b0832 0x44556822904ca 0x40038045000a 0x1e0058003006e))) (w 0xbac11a897100a5 0x740028011000e 0x400180750006 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h88 h94 h95 h97 h112 h119 h120 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4150,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,(R u34 Z2119 34),Z3505⟩,⟨Z317,(R u82 Z1316 82),(R u111 Z2304 111),Z3773⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),(R Z2670 u56 56),Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u126 Z3003 126),Z4020⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1155 u31 31) u55 55),Z2170,Z3591⟩,⟨(R u1 Z421 1),Z1370,(R u126 Z2363 126),Z3823⟩,⟨Z633,(R Z1526 u62 62),(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨Z938,(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨Z194,(R u88 Z1225 88),Z2223,Z3641⟩,⟨Z512,Z1404,Z2511,Z3866⟩,⟨Z681,(R u98 Z1739 98),(R u126 Z2788 126),(R Z3970 u79 79)⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3325,Z4069⟩⟩,⟨⟨Z247,Z1265,Z2259,Z3726⟩,⟨Z542,Z1432,Z2597,Z3901⟩,⟨Z817,(R u34 Z1801 34),Z2948,Z3995⟩,⟨Z1037,Z2076,Z3399,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3539⟩,⟨Z332,(R u82 Z1329 82),(R u111 Z2313 111),Z3791⟩,⟨Z617,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u120 Z2680 120),Z3929⟩,⟨(R u82 Z907 82),(R u39 Z1866 39),Z3015,Z4027⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1210 88),(R (R Z2191 u47 47) u59 59),Z3602⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),(R Z2377 u112 112),Z3839⟩,⟨Z650,(R (R Z1629 u16 16) u31 31),Z2736,Z3953⟩,⟨Z949,(R u34 Z1917 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4050⟩⟩,⟨⟨(R u1 Z211 1),(R u88 Z1229 88),(R u48 Z2230 48),Z3684⟩,⟨Z519,Z1412,(R Z2537 u97 97),Z3881⟩,⟨Z719,Z1746,(R u120 (R u88 Z2898 88) 120),(R Z3975 u79 79)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u48 (R u39 Z2013 39) 48),Z3335,Z4074⟩⟩,⟨⟨Z288,Z1274,(R Z2272 u112 112),Z3735⟩,⟨Z554,Z1438,(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4001⟩,⟨Z1051,Z2086,Z3460,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u88 (R u82 Z1115 82) 88),(R u98 Z2151 98),Z3559⟩,⟨Z353,Z1343,Z2329,Z3803⟩,⟨Z621,Z1501,(R u120 Z2690 120),Z3934⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,(R Z3093 u59 59),Z4032⟩⟩,⟨⟨(R Z165 u2 2),(R u88 Z1214 88),(R u111 Z2197 111),Z3618⟩,⟨(R u65 Z450 65),Z1395,(R u48 Z2452 48),Z3847⟩,⟨Z654,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z960,(R u98 Z1937 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4057⟩⟩,⟨⟨(R u65 Z225 65),Z1242,(R u48 Z2240 48),Z3703⟩,⟨Z528,Z1423,(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R Z723 u94 94),(R u39 Z1765 39),Z2920,Z3981⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u48 Z2029 48),Z3352,Z4083⟩⟩,⟨⟨Z305,Z1283,Z2281,Z3745⟩,⟨Z565,Z1444,Z2636,Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2968,Z4008⟩,⟨Z1058,Z2096,Z3465,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1150 u24 24) u31 31),(R u98 Z2158 98),Z3578⟩,⟨(R u88 Z399 88),(R (R Z1364 u31 31) u59 59),(R u48 Z2342 48),Z3809⟩,⟨Z628,Z1508,Z2697,(R Z3940 u79 79)⟩,⟨Z926,(R (R Z1900 u97 97) u103 103),Z3112,Z4039⟩⟩,⟨⟨Z185,(R u120 (R u88 Z1218 88) 120),(R u111 Z2207 111),Z3633⟩,⟨Z497,Z1400,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3858⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1669 1) 34),(R u126 (R u120 Z2781 120) 126),(R Z3964 u79 79)⟩,⟨Z964,(R u39 Z1959 39),Z3317,Z4062⟩⟩,⟨⟨(R u65 Z237 65),Z1254,Z2252,Z3719⟩,⟨Z532,Z1427,(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u82 Z1012 82),Z2064,Z3378,Z4114⟩⟩,⟨⟨(R u39 Z310 39),Z1288,(R (R Z2299 u47 47) u61 61),Z3762⟩,⟨Z597,Z1453,(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R u126 Z2992 126),Z4014⟩,⟨Z1069,(R Z2112 u97 97),Z3493,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u34 Z2122 34),Z3524⟩,⟨(R u39 Z318 39),(R u82 Z1322 82),(R u111 Z2306 111),Z3774⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),(R Z2673 u56 56),Z3923⟩,⟨(R u82 Z901 82),(R u39 Z1854 39),(R u126 Z3004 126),Z4023⟩⟩,⟨⟨(R u65 Z117 65),(R u88 Z1156 88),Z2174,Z3594⟩,⟨(R u1 Z424 1),Z1375,(R u126 Z2365 126),Z3830⟩,⟨Z634,Z1606,(R (R Z2724 u55 55) u61 61),Z3946⟩,⟨Z940,(R u34 Z1911 34),(R Z3123 u128 128),Z4045⟩⟩,⟨⟨(R u1 Z205 1),(R u120 (R u88 Z1226 88) 120),(R u48 Z2224 48),Z3644⟩,⟨Z513,Z1406,Z2512,Z3868⟩,⟨Z691,(R u98 Z1740 98),(R u126 (R u120 Z2793 120) 126),(R Z3971 u79 79)⟩,⟨(R u18 Z973 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3327,Z4071⟩⟩,⟨⟨(R Z272 u2 2),Z1267,Z2265,Z3729⟩,⟨Z546,Z1433,Z2598,Z3902⟩,⟨Z820,(R u34 Z1810 34),Z2958,Z3996⟩,⟨Z1038,Z2077,Z3424,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 (R u82 Z1103 82) 88),(R u34 Z2134 34),Z3540⟩,⟨(R (R Z348 u79 79) u103 103),(R u82 Z1334 82),(R u111 Z2315 111),Z3792⟩,⟨Z618,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2681,Z3930⟩,⟨(R u82 Z909 82),(R u39 Z1867 39),Z3071,Z4028⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1211 88),(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),(R u127 (R u111 Z2420 111) 127),Z3840⟩,⟨Z651,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2745,Z3954⟩,⟨Z951,(R u34 Z1923 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4051⟩⟩,⟨⟨(R u1 Z212 1),Z1235,Z2233,Z3686⟩,⟨Z522,Z1413,(R Z2538 u97 97),Z3882⟩,⟨(R Z720 u94 94),(R u39 Z1751 39),(R u120 (R u88 Z2901 88) 120),(R Z3976 u79 79)⟩,⟨(R u82 Z998 82),(R u48 (R u39 Z2016 39) 48),Z3337,Z4076⟩⟩,⟨⟨(R Z296 u66 66),Z1277,(R Z2274 u112 112),Z3738⟩,⟨Z558,Z1439,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),(R Z2963 u125 125),Z4005⟩,⟨Z1052,Z2088,Z3462,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1121 82),(R u98 Z2152 98),Z3574⟩,⟨(R (R Z377 u16 16) u24 24),Z1349,(R u48 Z2330 48),Z3805⟩,⟨Z622,Z1502,(R u120 Z2691 120),Z3935⟩,⟨Z917,Z1887,(R Z3094 u59 59),Z4034⟩⟩,⟨⟨Z172,(R u120 (R u88 Z1215 88) 120),Z2200,Z3619⟩,⟨(R u65 Z452 65),Z1397,(R u48 (R Z2456 u47 47) 48),Z3848⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3961 u79 79)⟩,⟨Z961,(R u98 Z1942 98),(R u63 (R u48 Z3270 48) 63),Z4058⟩⟩,⟨⟨(R u65 Z231 65),Z1247,(R u48 Z2241 48),Z3704⟩,⟨Z529,Z1424,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z735,Z1770,Z2922,Z3982⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u120 Z2053 120),Z3353,Z4093⟩⟩,⟨⟨(R u39 Z307 39),Z1285,Z2283,Z3756⟩,⟨Z575,Z1446,(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z2969,Z4011⟩,⟨Z1063,Z2102,Z3467,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2160 98),Z3579⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),(R u48 Z2344 48),Z3810⟩,⟨Z630,Z1512,Z2700,Z3942⟩,⟨Z934,(R (R Z1901 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),Z4040⟩⟩,⟨⟨Z186,(R u88 Z1222 88),(R u111 Z2209 111),Z3635⟩,⟨Z498,Z1401,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3860⟩,⟨(R Z670 u79 79),(R u34 (R Z1729 u2 2) 34),(R u120 Z2782 120),(R Z3965 u79 79)⟩,⟨Z966,(R u39 Z1962 39),Z3318,Z4063⟩⟩,⟨⟨(R u65 Z238 65),Z1256,Z2253,Z3721⟩,⟨Z534,Z1428,(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1795 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨Z1023,Z2065,Z3392,Z4116⟩⟩,⟨⟨Z314,(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3763⟩,⟨Z598,Z1455,Z2647,(R Z3919 u79 79)⟩,⟨(R u18 Z887 18),(R u98 Z1839 98),Z2995,Z4017⟩,⟨Z1070,(R Z2114 u97 97),Z3495,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1082 18),(R u34 Z2125 34),Z3536⟩,⟨(R u39 Z319 39),(R u82 Z1323 82),Z2309,Z3787⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),(R u120 Z2678 120),Z3924⟩,⟨(R u82 Z902 82),(R u39 Z1855 39),Z3007,Z4024⟩⟩,⟨⟨(R u65 Z125 65),(R u88 Z1158 88),Z2179,Z3595⟩,⟨(R u65 Z437 65),Z1381,(R u126 Z2374 126),Z3835⟩,⟨Z637,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨Z941,(R u34 Z1912 34),(R u126 Z3220 126),Z4047⟩⟩,⟨⟨(R u1 Z206 1),(R u120 (R u88 Z1227 88) 120),(R u48 Z2228 48),Z3680⟩,⟨Z517,Z1407,Z2513,Z3875⟩,⟨Z701,(R u98 Z1742 98),(R u126 (R u120 Z2794 120) 126),(R Z3973 u79 79)⟩,⟨(R u18 Z974 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3328,Z4072⟩⟩,⟨⟨Z282,Z1268,Z2269,Z3730⟩,⟨Z547,Z1436,(R (R Z2615 u55 55) u59 59),Z3903⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨Z1039,Z2080,Z3428,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3542⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1337 u94 94),(R u111 Z2317 111),Z3794⟩,⟨Z619,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2682,Z3932⟩,⟨(R u82 Z910 82),(R u39 Z1868 39),Z3087,Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u120 (R u88 Z1212 88) 120),(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3841⟩,⟨Z652,(R (R (R Z1631 u16 16) u24 24) u31 31),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z952,(R u98 Z1932 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z213 1),Z1236,(R u48 Z2235 48),Z3688⟩,⟨Z524,Z1418,(R Z2539 u97 97),Z3883⟩,⟨(R Z721 u94 94),(R u39 Z1763 39),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3978 u79 79)⟩,⟨(R u82 Z999 82),(R u48 (R u39 Z2020 39) 48),Z3339,Z4077⟩⟩,⟨⟨Z300,Z1280,(R Z2275 u112 112),Z3739⟩,⟨(R Z560 u79 79),Z1440,Z2623,Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨Z1053,Z2089,Z3463,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R u98 Z2154 98),Z3575⟩,⟨(R (R Z378 u16 16) u24 24),Z1355,(R u48 Z2331 48),Z3806⟩,⟨Z624,Z1503,(R u120 Z2692 120),Z3937⟩,⟨Z922,Z1888,(R Z3096 u59 59),Z4035⟩⟩,⟨⟨Z175,(R u88 Z1216 88),(R u111 Z2201 111),Z3620⟩,⟨Z486,Z1398,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3849⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z3962 u79 79)⟩,⟨Z962,(R u98 Z1948 98),(R u63 Z3271 63),Z4059⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R u48 Z2242 48),Z3706⟩,⟨Z530,Z1425,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1780,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u120 Z2056 120),Z3357,Z4097⟩⟩,⟨⟨Z308,Z1286,Z2285,Z3758⟩,⟨(R Z590 u16 16),Z1447,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R Z2990 u62 62),Z4012⟩,⟨Z1064,Z2106,Z3488,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2163 98),Z3582⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),(R Z2354 u62 62),Z3813⟩,⟨Z631,Z1514,Z2706,Z3943⟩,⟨Z935,Z1905,(R (R Z3119 u123 123) u128 128),Z4042⟩⟩,⟨⟨Z187,(R u120 (R u88 Z1223 88) 120),(R u111 Z2214 111),Z3637⟩,⟨(R Z509 u66 66),Z1402,Z2488,Z3861⟩,⟨Z671,(R u98 Z1735 98),(R u120 Z2783 120),(R Z3966 u79 79)⟩,⟨Z967,(R u39 Z1965 39),Z3319,Z4065⟩⟩,⟨⟨(R u65 Z239 65),Z1262,Z2257,Z3722⟩,⟨Z536,Z1429,(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨Z814,Z1799,Z2946,Z3987⟩,⟨Z1025,Z2067,Z3395,Z4117⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3764⟩,⟨Z610,Z1464,Z2655,Z3920⟩,⟨(R u18 Z891 18),(R u98 Z1841 98),(R u126 Z2997 126),Z4018⟩,⟨Z1072,(R Z2115 u97 97),Z3496,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R u34 Z2128 34),Z3538⟩,⟨(R u39 Z320 39),(R u82 Z1328 82),Z2311,Z3789⟩,⟨Z616,Z1490,(R u120 Z2679 120),Z3925⟩,⟨(R u82 Z906 82),Z1860,(R u126 Z3010 126),Z4026⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),Z2185,Z3596⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),(R u126 Z2375 126),Z3837⟩,⟨Z638,(R (R Z1628 u24 24) u31 31),Z2733,Z3951⟩,⟨Z948,(R u34 Z1916 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z207 1),(R u120 (R u88 Z1228 88) 120),(R u48 Z2229 48),Z3683⟩,⟨Z518,Z1411,Z2525,Z3880⟩,⟨Z710,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2799 126),(R Z3974 u79 79)⟩,⟨(R u18 Z985 18),Z2011,Z3333,Z4073⟩⟩,⟨⟨Z287,Z1273,(R Z2271 u112 112),Z3733⟩,⟨Z548,Z1437,(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1812 34),(R (R Z2960 u123 123) u125 125),Z3998⟩,⟨Z1044,Z2083,Z3434,Z4125⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u88 (R u82 Z1114 82) 88),(R u98 Z2148 98),Z3543⟩,⟨(R (R Z351 u79 79) u103 103),Z1341,(R Z2327 u125 125),Z3800⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),Z2683,Z3933⟩,⟨(R u82 Z914 82),Z1872,(R Z3092 u59 59),Z4031⟩⟩,⟨⟨Z139,(R u88 Z1213 88),(R (R Z2196 u47 47) u59 59),Z3616⟩,⟨(R u65 Z449 65),Z1394,(R u48 Z2446 48),Z3843⟩,⟨Z653,(R u88 Z1649 88),(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨Z953,(R u98 Z1936 98),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z221 65),Z1239,(R u48 Z2236 48),Z3697⟩,⟨Z525,Z1421,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R Z722 u94 94),(R u39 Z1764 39),Z2912,(R Z3979 u79 79)⟩,⟨(R u82 Z1000 82),(R u48 Z2026 48),Z3341,Z4081⟩⟩,⟨⟨(R u39 Z304 39),Z1282,Z2276,Z3741⟩,⟨(R Z564 u79 79),Z1441,Z2630,Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2965,Z4007⟩,⟨Z1057,Z2093,Z3464,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1141,(R u98 Z2157 98),Z3577⟩,⟨(R u88 Z396 88),(R (R Z1363 u31 31) u59 59),(R u48 Z2333 48),Z3808⟩,⟨Z626,Z1506,Z2693,Z3938⟩,⟨Z924,Z1898,Z3111,Z4036⟩⟩,⟨⟨Z184,(R u120 (R u88 Z1217 88) 120),(R u111 Z2203 111),Z3632⟩,⟨Z491,Z1399,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3854⟩,⟨(R Z665 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2779 u56 56) u62 62),(R Z3963 u79 79)⟩,⟨Z963,(R u98 Z1950 98),(R u63 (R u48 Z3274 48) 63),Z4060⟩⟩,⟨⟨(R u65 Z233 65),Z1251,Z2247,Z3716⟩,⟨Z531,Z1426,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1792,(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u82 Z1011 82),(R (R Z2059 u103 103) u112 112),Z3375,Z4099⟩⟩,⟨⟨(R u39 Z309 39),Z1287,(R (R Z2297 u47 47) u61 61),Z3760⟩,⟨Z595,Z1452,(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R Z2991 u62 62),Z4013⟩,⟨Z1065,Z2109,Z3489,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1154 u24 24) u31 31) u55 55),Z2166,Z3589⟩,⟨(R u1 Z420 1),Z1369,(R u126 Z2361 126),Z3817⟩,⟨Z632,(R Z1525 u62 62),(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z936,(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),Z4043⟩⟩,⟨⟨(R Z190 u66 66),(R u120 (R u88 Z1224 88) 120),(R Z2220 u123 123),Z3639⟩,⟨(R Z510 u66 66),Z1403,Z2499,Z3862⟩,⟨Z680,(R u98 Z1736 98),(R u126 Z2787 126),(R Z3967 u79 79)⟩,⟨Z970,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3323,Z4068⟩⟩,⟨⟨Z244,Z1264,Z2258,Z3724⟩,⟨Z541,Z1430,Z2594,Z3900⟩,⟨Z815,(R u34 Z1800 34),Z2947,Z3988⟩,⟨Z1027,Z2070,Z3397,Z4118⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1303 18),(R u111 Z2303 111),Z3765⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),Z2656,Z3921⟩,⟨(R u18 Z898 18),Z1850,(R u126 Z2998 126),Z4019⟩,⟨Z1074,Z2117,Z3498,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
