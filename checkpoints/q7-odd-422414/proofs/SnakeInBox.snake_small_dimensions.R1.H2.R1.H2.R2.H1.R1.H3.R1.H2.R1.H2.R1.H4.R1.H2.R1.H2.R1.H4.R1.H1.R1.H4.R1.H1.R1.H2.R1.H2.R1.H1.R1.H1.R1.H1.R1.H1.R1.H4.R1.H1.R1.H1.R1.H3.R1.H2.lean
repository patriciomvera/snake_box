import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899417102) (lf 5839151127) (lf 3408193)) (node (lf 114908697059469) (lf 16443154581) (lf 1053968771944571042) (lf 3342709)) (node (lf 121506840682651) (lf 12685107381) (lf 16175177901) (lf 133051376877596)) (node (lf 100617059360903) (lf 6241755211) (lf 16376496316) (lf 15435874371))) (node (node (lf 4765048839) (lf 7583703081) (lf 991305) (lf 3244363)) (node (lf 12013756563) (lf 3825655849) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 1261710) (lf 680003) (lf 1657386792259289136) (lf 15436374118)) (node (lf 12416524425) (lf 12322848423588720590862) (lf 3514795) (lf 15369683030))) (node (node (lf 1812062219) (lf 63225610002451) (lf 120960977617050) (lf 3473761)) (node (lf 10256777027746147745798) (lf 136901614182553) (lf 66528037642313) (lf 136349106503696)) (node (lf 417827) (lf 98530627489893313900199942) (lf 134156727894194) (lf 15369355310)) (node (lf 102815948431499) (lf 63227623530515) (lf 3195173) (lf 15705350250))) (node (node (lf 1171471) (lf 1482805) (lf 778331) (lf 3244397)) (node (lf 14698127515) (lf 103916399583387) (lf 1630362445917470762) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 13490512009) (lf 8121131113) (lf 133053121708086)) (node (lf 7315267629) (lf 981902380739747986) (lf 3277107) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 11879702699) (lf 14430126278) (lf 3522881)) (node (lf 7674638256168252833928) (lf 1396146674501828630) (lf 860261) (lf 3449251)) (node (lf 121508719730837) (lf 12684992669) (lf 1974447) (lf 12214255651)) (node (lf 1384489) (lf 5436448781) (lf 134156258083004) (lf 16643981379))) (node (node (lf 11208351879) (lf 132503030849705) (lf 1794139) (lf 3490127)) (node (lf 10182981059645284720658) (lf 3825639449) (lf 128108608643271) (lf 100065222246416)) (node (lf 270365) (lf 11953940565911115726914) (lf 132507057856721) (lf 16107462768)) (node (lf 1400875) (lf 7583965263) (lf 3162383) (lf 133055269191766))) (node (node (lf 5033385995) (lf 102816619602099) (lf 6241869909) (lf 3162467)) (node (lf 88520954912905) (lf 1116994424628641944) (lf 136905372803303) (lf 95667712540696)) (node (lf 1466531) (lf 127008023044231) (lf 66528306159701) (lf 133052584837166)) (node (lf 129205167022219) (lf 63228026183699) (lf 3326245) (lf 16242221170))) (node (node (lf 43433863536647) (lf 4094107701) (lf 6376087631) (lf 3441009)) (node (lf 12550627475) (lf 103366643761306) (lf 15906726059) (lf 95667980976156)) (node (lf 56628540153895) (lf 58829174317131) (lf 136905641238713) (lf 117660227125306)) (node (lf 15906218155) (lf 7852433491) (lf 3473719) (lf 15906218155)))) (node (node (node (lf 89070240874630) (lf 1450033) (lf 1761478) (lf 3227973)) (node (lf 3422740499) (lf 101167352135846) (lf 1908965) (lf 3359103)) (node (lf 8117414157133615939724) (lf 4094042145) (lf 131957100691630) (lf 1335363)) (node (lf 7046832169) (lf 15906480331) (lf 3195139) (lf 1876046))) (node (node (lf 84122371432583) (lf 1080961229026328744) (lf 12765570287955625001034) (lf 3490135)) (node (lf 954862087250813074) (lf 8120639513) (lf 15503777959) (lf 117657408552976)) (node (lf 10805813401) (lf 1876181) (lf 63228563054643) (lf 16644333688)) (node (lf 32438747488267) (lf 7583965257) (lf 3522833) (lf 126458467762266))) (node (node (lf 11476787339) (lf 133603213615283) (lf 6241755165) (lf 3408231)) (node (lf 101165808427144) (lf 33539064422427) (lf 136905372803241) (lf 10201186328)) (node (lf 1417379) (lf 598087) (lf 16712114419) (lf 12214452278)) (node (lf 8633913991695749628042) (lf 133605092925651) (lf 3309867) (lf 131956831289446))) (node (node (lf 96216999387271) (lf 12416622771) (lf 663585) (lf 3539313)) (node (lf 14698373275) (lf 4094124085) (lf 62129722712141) (lf 10469621788)) (node (lf 56628540137479) (lf 99739700883462732043010058) (lf 136905574121656) (lf 126456320278586)) (node (lf 12684992653) (lf 14832804051) (lf 3359035) (lf 12684992653)))) (node (node (node (lf 2617368583) (lf 7583703087) (lf 991319) (lf 3211591)) (node (lf 5570453523) (lf 12349530278) (lf 57731273482311) (lf 3473791)) (node (lf 10738679950) (lf 175925887369248) (lf 62129454063665) (lf 14362632278)) (node (lf 11342766217) (lf 44535523139655) (lf 3326211) (lf 16241279054))) (node (node (lf 110511187435657) (lf 63225878454323) (lf 121510733439179) (lf 3490139)) (node (lf 30238247673863) (lf 101717107875993) (lf 62129454243913) (lf 126453501706256)) (node (lf 88521156264080) (lf 56630687948871) (lf 13651113095330339110962) (lf 11677581358)) (node (lf 90067113590792198824411146) (lf 1728595) (lf 3375389) (lf 136354072559706))) (node (node (lf 13624500363) (lf 133603213598867) (lf 14832853149) (lf 3342697)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 9150634525732254580904) (lf 15369175064)) (node (lf 1876137) (lf 860233) (lf 16712114389) (lf 15369420854)) (node (lf 3020251149) (lf 120410953375891) (lf 3457327) (lf 133056611369066))) (node (node (lf 783705509597364358) (lf 12685090997) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 1286173) (lf 33539064438813) (lf 16175177963) (lf 15369207836)) (node (lf 100617059377319) (lf 119860459298954) (lf 16443613373) (lf 136351925076026)) (node (lf 26941189349415) (lf 14832803989) (lf 3522875) (lf 26941189349415))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899384334) (lf 5839052823) (lf 3440961)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1089997568963535010) (lf 3252619)) (node (lf 86322065875085) (lf 12685107373) (lf 8855504637150434525356) (lf 136349911810076)) (node (lf 127005875364007) (lf 7315497035) (lf 16376365244) (lf 15704342595))) (node (node (lf 9597689991) (lf 7583703057) (lf 598041) (lf 3359055)) (node (lf 14161240211) (lf 3825655833) (lf 1612345848116068390) (lf 9663963152)) (node (lf 1318945) (lf 811075) (lf 16175177961) (lf 15704342563)) (node (lf 15637881001) (lf 12322848423038629232654) (lf 3547567) (lf 126458199326806))) (node (node (lf 2885804043) (lf 63225878437907) (lf 120960977551514) (lf 3490145)) (node (lf 1253401) (lf 833265998702641304) (lf 66528037642281) (lf 85772107743256)) (node (lf 811043) (lf 98531217821732469624815622) (lf 134156727763122) (lf 126455514972206)) (node (lf 129205167038635) (lf 63228026216531) (lf 3227941) (lf 16107044965))) (node (node (lf 43431850270727) (lf 3825639475) (lf 778327) (lf 3342701)) (node (lf 102814874558611) (lf 102816351084699) (lf 1630362445917274154) (lf 136349643374616)) (node (lf 1368103) (lf 15638012041) (lf 8121131065) (lf 136351656640566)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3359031) (lf 7315365933)))) (node (node (node (lf 1204363) (lf 96218744414351) (lf 14430126278) (lf 3547567)) (node (lf 1204243) (lf 1396146674501730326) (lf 893029) (lf 3187075)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1925351) (lf 12215148598)) (node (lf 3288670247) (lf 7315628109) (lf 3129438) (lf 14362001486))) (node (node (lf 13355835527) (lf 132503030833297) (lf 51133398278219) (lf 3539279)) (node (lf 86321931657363) (lf 8120639541) (lf 15638257863) (lf 102264245534736)) (node (lf 2214797329) (lf 1679561) (lf 1085497268139327664) (lf 16241279011)) (node (lf 32438747504683) (lf 5436465169) (lf 3211535) (lf 136353804124246))) (node (node (lf 10403029131) (lf 100617462112403) (lf 6241869901) (lf 3309923)) (node (lf 87971199090824) (lf 1116994424494424216) (lf 136904835915977) (lf 100065759117336)) (node (lf 1859747) (lf 126457260597382) (lf 66528306159669) (lf 136351119769646)) (node (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 3162407) (lf 16643981413))) (node (node (lf 9961593089371192508422) (lf 3825639445) (lf 6376054863) (lf 3457393)) (node (lf 14698111123) (lf 846779546229620890) (lf 130307900334251) (lf 100066027552796)) (node (lf 30239724199943) (lf 58829979639883) (lf 16712106216) (lf 119859250413626)) (node (lf 12685025453) (lf 761941) (lf 3522871) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 3288719405) (lf 14430126278) (lf 3260741)) (node (lf 5570224147) (lf 101167352135846) (lf 1941733) (lf 3383707)) (node (lf 8117414155484147122316) (lf 3825606689) (lf 1974385) (lf 639011)) (node (lf 7046897705) (lf 14832771277) (lf 3227907) (lf 15435874382))) (node (node (lf 92918464454791) (lf 1466419) (lf 12765570287955625000986) (lf 3211609)) (node (lf 954862087519248530) (lf 94300641405253634983526424) (lf 1044962122311188646) (lf 119856431841296)) (node (lf 10805813393) (lf 125358554317000) (lf 1666395641519816786) (lf 100067235512366)) (node (lf 58827831894059) (lf 7583965201) (lf 3277077) (lf 128657491050586))) (node (node (lf 13624270987) (lf 102816619585683) (lf 12839352759550854397980) (lf 3424615)) (node (lf 1269787) (lf 32439015923739) (lf 136904835670185) (lf 117657945423896)) (node (lf 1482915) (lf 7047028807) (lf 136905641320629) (lf 117659958689846)) (node (lf 1417261) (lf 118211795902611) (lf 3359023) (lf 133056342933606))) (node (node (lf 11745239183) (lf 12685058227) (lf 1585318752055590944) (lf 3359091)) (node (lf 120409073868947) (lf 4094124077) (lf 62129722712109) (lf 117658213859356)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 16712007864) (lf 128655343566906)) (node (lf 15906349229) (lf 16443416787) (lf 3391803) (lf 15906349229)))) (node (node (node (lf 4764852231) (lf 3288702993) (lf 712729) (lf 3293511)) (node (lf 10403094675) (lf 12282380454) (lf 57731273482279) (lf 3506559)) (node (lf 1310874) (lf 175925618933792) (lf 1657386792527921232) (lf 14630469667)) (node (lf 15637749927) (lf 44535523139599) (lf 3350935) (lf 16643981390))) (node (node (lf 900812294115631238) (lf 63225475784723) (lf 121510733439131) (lf 3244381)) (node (lf 47832447000599) (lf 136901614297257) (lf 62129454243881) (lf 128652524994576)) (node (lf 1335331) (lf 47834057990151) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 90068884478223274941366282) (lf 50033618231379) (lf 3490077) (lf 15435874405))) (node (node (lf 86321394720907) (lf 6863008549520194945170) (lf 14832803997) (lf 3391851)) (node (lf 10537361555) (lf 1414162721943142426) (lf 1925227) (lf 126454038577176)) (node (lf 1482925) (lf 598025) (lf 16712114357) (lf 126456051843126)) (node (lf 7315234859) (lf 133605092909203) (lf 3506479) (lf 136355146301546))) (node (node (lf 44533509398541) (lf 16443187381) (lf 106994141352965631956762658) (lf 3228021)) (node (lf 51131384569869) (lf 4094074909) (lf 15906726093) (lf 126454307012636)) (node (lf 96218610196615) (lf 128656552321162) (lf 16443482301) (lf 639043)) (node (lf 26941189349391) (lf 16443416725) (lf 3277117) (lf 26941189349391))))) (node (node (node (node (lf 1138823) (lf 1360112928808026126) (lf 47834326425623) (lf 3473729)) (node (lf 7674638247921714299016) (lf 31339772796967) (lf 1089999767986790562) (lf 3375481)) (node (lf 121506572230805) (lf 12685107357) (lf 1974507) (lf 11677319203)) (node (lf 127005875298439) (lf 6241787981) (lf 15839494332) (lf 16107044931))) (node (node (lf 11208302727) (lf 97318524526737) (lf 991257) (lf 3408207)) (node (lf 14161436819) (lf 8120639543) (lf 1612345298024710182) (lf 10939924496)) (node (lf 2214830105) (lf 630851) (lf 16175177937) (lf 15704809578)) (node (lf 15637749897) (lf 1712209) (lf 3383707) (lf 128657222615126))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 120410617757850) (lf 3514795)) (node (lf 3825410069) (lf 1116994424628740264) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 1368227) (lf 127008023060679) (lf 133605831098546) (lf 128654538260526)) (node (lf 102816082649227) (lf 50033618214931) (lf 3260709) (lf 16108003440))) (node (node (lf 43433863553039) (lf 4094074931) (lf 778319) (lf 3285391)) (node (lf 102814874558603) (lf 103366643826858) (lf 1630361895557480490) (lf 10469269532)) (node (lf 30239724216359) (lf 1663051) (lf 8121032761) (lf 12482797626)) (node (lf 11879686315) (lf 1089990970819895442) (lf 3408183) (lf 11879686315)))) (node (node (node (lf 1335435) (lf 11745452175) (lf 1761490) (lf 3178821)) (node (lf 5570207763) (lf 1396146124410372118) (lf 958565) (lf 3219847)) (node (lf 8117288054694580748428) (lf 4094107697) (lf 1925295) (lf 12482723875)) (node (lf 3825541159) (lf 14027432139) (lf 3162371) (lf 14630469710))) (node (node (lf 13356032135) (lf 132503030800529) (lf 51133398278171) (lf 3162451)) (node (lf 99516339658901) (lf 3825541145) (lf 15638257831) (lf 9664225296)) (node (lf 270361) (lf 1745097) (lf 1990771) (lf 16241680498)) (node (lf 58827026571307) (lf 62127843434513) (lf 3375377) (lf 14630559834))) (node (node (lf 13624254603) (lf 133602945179827) (lf 6241869853) (lf 3342691)) (node (lf 101165808427156) (lf 1531963) (lf 136904835915945) (lf 102264782405656)) (node (lf 10773348927599370633250) (lf 1646665) (lf 13724904574675183108148) (lf 102266795671606)) (node (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 3162411) (lf 16644874360))) (node (node (lf 9731956875) (lf 7852204085) (lf 761937) (lf 3482023)) (node (lf 12550627467) (lf 102816283967642) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 56628540203047) (lf 50033081278475) (lf 136905574121656) (lf 12483076154)) (node (lf 11879686285) (lf 958549) (lf 3211577) (lf 11879686285)))) (node (node (node (lf 2617319431) (lf 3288719401) (lf 712789) (lf 3293509)) (node (lf 3422773267) (lf 12349530290) (lf 2007269) (lf 3408255)) (node (lf 10805797007) (lf 175925887434800) (lf 62129722695729) (lf 1335374)) (node (lf 11879653543) (lf 15906611405) (lf 3285391) (lf 15704342606))) (node (node (lf 92919001325703) (lf 32439284441139) (lf 12765570287955624935450) (lf 3359067)) (node (lf 954862087519273109) (lf 101717107974297) (lf 1908841) (lf 9664503824)) (node (lf 10805780625) (lf 1630279) (lf 1666395641519816754) (lf 102266258800686)) (node (lf 58827026554891) (lf 132505178579089) (lf 3162391) (lf 131956025983066))) (node (node (lf 11476885643) (lf 133603213631667) (lf 14832853205) (lf 3457383)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 9150666052579048063176) (lf 119856968712216)) (node (lf 1417385) (lf 663625) (lf 16443662549) (lf 119858981978166)) (node (lf 3288703019) (lf 133605361361107) (lf 3408175) (lf 136354877866086))) (node (node (lf 11745222795) (lf 12148170901) (lf 1859683) (lf 3391859)) (node (lf 120409073868939) (lf 4094124061) (lf 13429720636300764741676) (lf 119857237147676)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 136905574121656) (lf 131953878499386)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3440955) (lf 8707709976289488486540)))) (node (node (node (lf 2617434119) (lf 7583703085) (lf 991317) (lf 3342663)) (node (lf 12013707411) (lf 1515577) (lf 56631493189671) (lf 3539327)) (node (lf 10738679950) (lf 581699) (lf 1657386792527921200) (lf 14631067738)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 3449251) (lf 119861129461846))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 120410684874907) (lf 3318163)) (node (lf 47832446984211) (lf 136901614297241) (lf 66527500755017) (lf 131951059927056)) (node (lf 319523) (lf 56630151012359) (lf 134706483585203) (lf 119858445107246)) (node (lf 90068884532266470469812234) (lf 63227757764691) (lf 3522845) (lf 15436914790))) (node (node (lf 95118293082253) (lf 8929043885775664726162) (lf 14832738461) (lf 3457387)) (node (lf 10537361547) (lf 103916399648939) (lf 59930564976683) (lf 128653061865496)) (node (lf 1876141) (lf 14027399367) (lf 9150688575524852891828) (lf 128655075131446)) (node (lf 4094042157) (lf 133605361344659) (lf 3522863) (lf 133057014022256))) (node (node (lf 82209907429036952849072140) (lf 12685058197) (lf 106994141370980030466244642) (lf 3277173)) (node (lf 85837127663781805736280084) (lf 4094009373) (lf 15906726061) (lf 128653330300956)) (node (lf 100616656707719) (lf 1679437) (lf 15906611389) (lf 14362001475)) (node (lf 25841409253391) (lf 1098999269653364884) (lf 3350935) (lf 25841409253391))))) (node (node (node (node (lf 1204359) (lf 97318524510351) (lf 12617996332616565440534) (lf 3506497)) (node (lf 7674638256168252850316) (lf 1396146674501828646) (lf 827491) (lf 3424633)) (node (lf 121506572181645) (lf 12685058205) (lf 1974503) (lf 11678277678)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 134156258083004) (lf 16241279043))) (node (node (lf 13355786375) (lf 97318524493969) (lf 12691900401952093700120) (lf 3457359)) (node (lf 945853788618653843) (lf 66524279136297) (lf 15638257891) (lf 95667175669776)) (node (lf 2214830097) (lf 696387) (lf 16175177905) (lf 16107044899)) (node (lf 8560118009301034123400) (lf 5436465229) (lf 3293449) (lf 131955757547606))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 1810525) (lf 3539297)) (node (lf 3825410057) (lf 1116994424628740248) (lf 108807751488355205353373736) (lf 10939990040)) (node (lf 1400995) (lf 118210990497927) (lf 2007157) (lf 131953073193006)) (node (lf 129205167055019) (lf 63227757748243) (lf 3309861) (lf 16241279077))) (node (node (lf 43433863536651) (lf 7852171315) (lf 6376087639) (lf 3375473)) (node (lf 120409073885339) (lf 103366643826842) (lf 15906726115) (lf 10940022812)) (node (lf 56628003282983) (lf 50033081294923) (lf 1693419988130267192) (lf 12482887738)) (node (lf 12684992683) (lf 696403) (lf 3424567) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 792729753094504590) (lf 14430126278) (lf 3195205)) (node (lf 1812127763) (lf 101717107957927) (lf 1876195) (lf 3416479)) (node (lf 8117414157133615939732) (lf 4094107681) (lf 1892527) (lf 12483584058)) (node (lf 3825606697) (lf 14832738507) (lf 3187075) (lf 827470))) (node (node (lf 9740205152083657170950) (lf 797232803100295312) (lf 51133398212635) (lf 3293523)) (node (lf 117108525703317) (lf 8120639529) (lf 128108608413863) (lf 9664315408)) (node (lf 270353) (lf 1745101) (lf 64329148555315) (lf 16643981347)) (node (lf 58827831877675) (lf 7583965261) (lf 3490065) (lf 15369715802))) (node (node (lf 10403045515) (lf 102816485367955) (lf 6241820701) (lf 3359079)) (node (lf 101165338624136) (lf 33539064487979) (lf 136905372803273) (lf 10201096216)) (node (lf 1384611) (lf 5436416071) (lf 13724918087123332661300) (lf 12214362166)) (node (lf 8633913990596238000266) (lf 120410953392339) (lf 3195179) (lf 128658296356966))) (node (node (lf 9731956871) (lf 7852236853) (lf 761889) (lf 3506545)) (node (lf 14698111115) (lf 1548349) (lf 1941613) (lf 10469531676)) (node (lf 56628003266567) (lf 58829174300683) (lf 16712106168) (lf 15369453626)) (node (lf 15906250925) (lf 696341) (lf 3326265) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 3288719377) (lf 712777) (lf 3342661)) (node (lf 5570256915) (lf 101167352135846) (lf 1892455) (lf 3441023)) (node (lf 10738679950) (lf 175925887434784) (lf 62129722499121) (lf 14362001443)) (node (lf 12416524455) (lf 14832738445) (lf 3293443) (lf 16107044942))) (node (node (lf 92919001391241) (lf 63225610018867) (lf 12765570287405265141786) (lf 3391835)) (node (lf 30238247673875) (lf 136901614297269) (lf 66528037642343) (lf 15369109520)) (node (lf 88521223381137) (lf 56630151028807) (lf 1666395641519685682) (lf 11677491246)) (node (lf 58827831861259) (lf 132505178546321) (lf 3293463) (lf 133055537627226))) (node (node (lf 13624369291) (lf 133602945163411) (lf 14832853197) (lf 3309929)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 8855486620552901755048) (lf 10201374744)) (node (lf 1482921) (lf 7047094345) (lf 16443662517) (lf 12214640694)) (node (lf 4094009387) (lf 133605361377491) (lf 3440943) (lf 131957099724906))) (node (node (lf 11745222791) (lf 16443154611) (lf 63229100089443) (lf 3424627)) (node (lf 8043618171440365453450) (lf 33539064504349) (lf 13429734148748914294828) (lf 10469810204)) (node (lf 88859811120682653817520134) (lf 129207314768011) (lf 16443613405) (lf 133053390143546)) (node (lf 1433647) (lf 16443482325) (lf 3506491) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 3288670225) (lf 696345) (lf 3162443)) (node (lf 14161191059) (lf 3825655861) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 1310862) (lf 614467) (lf 1657386792527724592) (lf 15435874339)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 3482023) (lf 14362124374))) (node (node (lf 1138699) (lf 63225878470707) (lf 120960977617098) (lf 3375457)) (node (lf 47832446984199) (lf 136901614280857) (lf 66527500754985) (lf 133050571571216)) (node (lf 352291) (lf 56630687883271) (lf 134156727894226) (lf 11677769774)) (node (lf 102816082665643) (lf 63228026200147) (lf 3178789) (lf 15704342629))) (node (node (lf 112710479126669) (lf 8929061900174174208146) (lf 995415378645057692) (lf 3178861)) (node (lf 12550643867) (lf 103916399648923) (lf 1630362445917470794) (lf 131951596797976)) (node (lf 1876149) (lf 15638012103) (lf 2039929) (lf 131953610063926)) (node (lf 3288702989) (lf 1089990970954121427) (lf 3162419) (lf 136355548954736))) (node (node (lf 82209907429036952849072136) (lf 16443220149) (lf 133606435250403) (lf 3309941)) (node (lf 85837127663781805736280076) (lf 11658617006051033448476) (lf 16175177933) (lf 131951865233436)) (node (lf 127005875314855) (lf 5436448843) (lf 16376496348) (lf 14630469699)) (node (lf 1360113478899417126) (lf 1761367) (lf 3375425) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a3f1c48b09e9 0xe723f2c2230432 0x1fa61d487e788ca 0x1fae18e8323093d) (w 0x1fb614a853d0819 0x1fbe09e81430941 0x175a327c6930c9d 0x109436d45d78d12)) (q (w 0x1fce34985fe8fe3 0x1fd63ef84250dbd 0x1f52304c5a30c11 0x1a2434347f18fe2) (w 0x1fde34985d28d0f 0x16962d286910b15 0x162c31f86930d21 0x17c634985f08ff3))) (q (q (w 0x1fee3e883b30d71 0x53430a863d0b8d 0x19523ffc3290ffb 0x200e25288018b3e) (w 0xa522e9c7f30ba5 0x1a4c3334805853a 0x1982404c691100f 0xca427a86110d06)) (q (w 0x16be32285ae89eb 0xb92405c16d03fd 0x86418d480d84aa 0x1ed422686fe901f) (w 0x1a6e34d858a9023 0x204e2c585a30d39 0x80240ac2f50dfd 0x159429048178366)))) (q (q (q (w 0x17fc333831b1033 0x52412c80109037 0x16fc34585de903b 0xa1a2efc14d048a) (w 0x9401e481f854a 0xd761ae8410804b 0x1602410c27104b5 0x17fa411c1e703d2)) (q (w 0xc5c16a88258be2 0x20a62a88542904f 0xb9a415c4cf0ad5 0x1c64008482d860a) (w 0x20c63228642905f 0x19b431348338c0e 0x18a632286288c4f 0x16742f345db8bb6))) (q (q (w 0x18d63498634906b 0x17ca2d0c5a10bed 0x168431c45f38d1e 0x1c7638e80108b43) (w 0x374387c70f0021 0x19942e2483781b6 0x2a6054814d0b66 0x17aa2d9c6970b15)) (q (w 0x167c2ec46979026 0x20e630282031027 0x15fa2f1c6930bc5 0x19c241dc493092a) (w 0x4241ec5210b46 0x19b434c483f8e16 0x17662c585d91083 0x168c2ee48438406))))) (q (q (q (q (w 0x1d4c15287aa908b 0x21260c1829a908f 0x1d8a425c4570665 0x213e3a9884d8832) (w 0x5342f6868d0b81 0x17b615e82948b83 0x171412385950bc1 0x1e8438c8160848f)) (q (w 0x1c6630683288b2b 0x214624984950b01 0x166e0a6859b0b91 0x1726194826b0ff9) (w 0x46a3fec0750239 0x15442b7485381d2 0x215e24a854090ab 0x4242cc05105d9))) (q (q (w 0x1c2e3a6870b10a6 0x103242dc0f10241 0x52414d485d87b2 0x3a438e485f828a) (w 0x482430c0f101da 0x2196076886380ea 0xc62433c5510a81 0x3ac08d48399072)) (q (w 0x21ae349862290d3 0x1a3c31b486d8c7e 0x21be2a8856a8c6f 0x2ca2ebc5d70bcd) (w 0x21c613e83f90212 0x1f4c439c3c30f61 0xc643f9869090eb 0xbd437d46918b16)))) (q (q (q (w 0xbd43bb47f38ee2 0x12dc25148778e02 0x1f2c2e082b290f3 0x21ee38380108b83) (w 0x4242fc85f0021 0x9d405947158e2a 0x61e0a2818690fb 0x21fe24884950ad9)) (q (w 0x19aa440c2530529 0x10643a548838b3e 0x55c16348858e76 0x85c18d42c78592) (w 0xd941dc84448593 0x19de3448676910f 0x46a339c6930ce5 0x56c16246938262))) (q (q (w 0xe3c1bd488982aa 0x8ba445c441088a 0x5b43d8422f833a 0x9e4173488d8eaa) (w 0x209416b488f84e2 0x175c1434891862e 0x175e11f81b3040a 0x16fc449c68b0b19)) (q (w 0x6d444ac14d0006 0x1bc3594897835a 0x19d244cc0f110c2 0x6cc10246758d1e) (w 0x227615287da9137 0x174e10085d30631 0x16362c7858d0005 0x1b8a2c7c5f30ca1)))))) (q (q (q (q (q (w 0xb62328c2a3054a 0x6cc3a54825904a 0xa94399489f8ef2 0x228e23287989143) (w 0x1e6a452c4650ea1 0x3c422048a788ca 0x1184232878c9153 0x22b611f82da9157)) (q (w 0x17e2457c16d0409 0x5b425245a38b46 0x52c24784828bf3 0x22c624d82868907) (w 0xc6a459c4630f15 0x201c31148b5854a 0x167e2cf86048c47 0x2242403c5470afd))) (q (q (w 0x167c335489185ea 0x151c17785828b3f 0x115622a884a8cd7 0x1194459484b887e) (w 0x175e0b685d69167 0x201a45bc2770b05 0x160a403c53309de 0x110245cc4470a8e)) (q (w 0x19b432e48bb81e6 0x15fc13f855c8cbb 0x163c456466d8b0a 0x11dc0b681b3094a) (w 0x22f611f82d68b1f 0x196a45fc1b309c5 0x119438a465b8d1e 0x230627785848d1f)))) (q (q (q (w 0x168c16a48c385de 0x16742f38286918b 0x179e23287668b3b 0xa1a463c0f105d9) (w 0xfdc2c248c982da 0x233623287929197 0x18b2467c2a5114d 0x2346306862d8d16)) (q (w 0x1af230fc68b0c3d 0x864469c747042e 0x1f9446948d583ee 0x235e1eb844491a7) (w 0x104a329c6890ca5 0x3ac0904689805a 0x236e119829a91b3 0xc2a46ec1550595))) (q (q (w 0x201c26f48df84e6 0x23862a3856a900f 0xa74471c4b50ae5 0x239e13882c291cb) (w 0x15ac2b781a309ad 0x23ae32e84e291d3 0x61a2eec83d0bb9 0x23b614a883d832e)) (q (w 0x46c05088ef8536 0x1b1e363801091e3 0xca400188930c19 0x143c28684808c1b) (w 0x8d411e88949127 0x53e0a7801091e7 0x150247ac06d0239 0x95414d48f788ea))))) (q (q (q (q (w 0x23ee12a82ec91f3 0x1bca47ec2110a55 0x1ce247fc79d01aa 0x1202480c6af042e) (w 0x11943ca4481891e 0x241623287389207 0x1032337c6450cdd 0xdd4221490787ae)) (q (w 0xfdc29f437588ae 0x134e269856a9213 0x68e2b581a30add 0x212123c2470299) (w 0x1512485c393072e 0x18dc34a490d84aa 0x24462c58431121f 0x244e1b3836d0c19))) (q (q (w 0x110421f805706f5 0x9e40f9816080af 0x24562b781a30afe 0x245e13b853d0ab9) (w 0x246627282d30a75 0xeee1e283bb0c19 0xf1613b827f05c9 0x246e19983cf06f1)) (q (w 0x22404380230079 0xf609a811e8047 0x1502043c66f0c85 0xec428d464384aa) (w 0x38408e466f8972 0x1a5e34b8288923b 0x247e0368135022d 0x146a490c2ed0e69)))) (q (q (q (w 0x72447d49238752 0x1a5634a858a924b 0x249e22683050dd1 0x33436449298b06) (w 0x24a622389289257 0x195230bc6170651 0x12dc24f858b1082 0x48c08d46558e8e)) (q (w 0x18c632286309083 0x1a72496c1c91039 0x162c16d892f8b46 0x17ae30585ea85b7) (w 0x139e2aa84e70a7d 0xcca498c3a90a3d 0x1d04273893389f6 0x24d61e8888489cf))) (q (q (w 0x127a404c8090b15 0x67414c4937896e 0x154c12685409273 0xfc448a85829277) (w 0x139c27d85510666 0xca248ac7070e82 0x1d0449946118c22 0x139e48a84e7126a)) (q (w 0x15fa48ac5510a7d 0x66c26b49338aa2 0x185630a83288337 0x13d249ac4470afd) (w 0x1bc008493d83c2 0x1a9c06e811f01b6 0x4a4097811b0dd2 0xca2383c7070246))))))) (q (q (q (q (q (q (w 0x191431c48d191a2 0x24fe07a84448c73 0x1d0a497c92f0b15 0x2bc1fe46558caa) (w 0x24be49782d687fb 0x10ca3fcc7f908e5 0xe72487c58b121e 0xce43f449418672)) (q (w 0x46c027811e9287 0x251e19a83a0928b 0x924a4c2a30635 0x27443e40258332) (w 0x12060a5848090fb 0x157212fc14904bd 0x52c242455d892a 0x9760a4825c890b))) (q (q (w 0x73a0e5c1470395 0x51c0e641cf828e 0x96e0a4825a839b 0x140a0e8c14703a1) (w 0x124426a45038926 0x135e24884d689ab 0x208226cc49109b1 0x52c44948218292)) (q (w 0x245e24a89169127 0x15320ddc13f0375 0xc741a1454d891a 0xdce18f83728687) (w 0x6f21b8c31f06e1 0x122426241bd827e 0x131e24484c6898b 0x9122a7c48d0a9d)))) (q (q (q (w 0x4f40b942458282 0x13de24584f682e7 0xf321e5c3210795 0x4fc0dc43cd8642) (w 0x5de09e81768373 0xd020bac13d02e9 0x50c23d4341863a 0x11e60a1847888f7)) (q (w 0x177a23ec14308f9 0x1cbc2e045df8282 0x225e09f88968b83 0xeea489c31f1225) (w 0x165c00143bb8642 0x16662cc80028b2f 0xa2c8c5910005 0x16fc0a640038b26))) (q (q (w 0x16fe2e1814c8b27 0x5322e1c5c50299 0x183c194414d8b8e 0xca630983288b8b) (w 0x162a2e3c69d0b15 0x19142dd458b8d32 0x16c630585b08b77 0x19222dec60b0b79)) (q (w 0x1a2c2d4460b8d16 0x16d634585b48b53 0x17322e5c68b0b95 0x1a342e745cd8d16) (w 0x164634685908b9f 0x19ea2e2c68d0b89 0x1a0c001460f8d06 0x16fe34185be8007))))) (q (q (q (q (w 0x170a308c6830c21 0x199419445c38cca 0x169e31e85a68653 0x186a2dbc63d0b6d) (w 0x18f431746138c7a 0x165e31e85968c37 0x17ba30ac63d0c29 0x17f42cc45ef8bfa)) (q (w 0x5160a280108b33 0x420a9c1530021 0x4ec008414b8296 0x51e0a380108277) (w 0x420a4c1490021 0x1c44008415182a2 0x18be39080108bfb 0x4231ec72d0021))) (q (q (w 0x1b9c00846458e52 0x199639880108c93 0x4233dc7250021 0x240b040118d4a) (w 0x3600681608013 0x11ea007c00f02c1 0xc8c23c41618646 0x11ee191847c88f3)) (q (w 0x11e20b0c48702c1 0x121c23d4479890e 0x11f6247848488f7 0x245a242c48f1125) (w 0xdac4a0468387e6 0x3400481488d17 0x1a6617a83168d1b 0x1a7625e84bf0ffd)))) (q (q (q (w 0xa6a352c0550399 0x1c47746e7907a 0xb9c0f381cc8e23 0x2c051872185da) (w 0x1ca62d285fe8e4b 0x1512396c3f11211 0x140a398c54107e6 0xf8241ec58303e6)) (q (w 0x1440e64893814a 0x245e394831a9213 0x34007800910f5 0x252e00380f69283) (w 0xa5247bc23311ed 0x8cc402494d84ae 0x18c19e83a0929f 0x25461e4891280c7))) (q (q (w 0x24ae14e82b11255 0x14ca4a9c2330529 0x185432b49558a8e 0x2566037811e92af) (w 0x10324adc0f10885 0x3ac43d495d879e 0x20f42bf495f81de 0x15fa4b0c559107b)) (q (w 0xee420649638ab2 0xc6c2cf852092cb 0x1c46052871092cf 0xb9a4b4c27f0ab9) (w 0x104a4b5c0d30466 0x25a42c2496d8056 0xee420449698afe 0x24d43f688a092df)))))) (q (q (q (q (q (w 0x25023f6c29d09fe 0x23441e648a18e82 0xee41b58430879b 0x141431b840d0e8a) (w 0x249c2c248d18d2a 0xdac4884927888e 0x250600d83429223 0x25c61d4839f0fd2)) (q (w 0x1cd417781d505b1 0x152c4948583029a 0x111c382873f0a8e 0x24a421585329253) (w 0x25c41b5842f08f2 0x171430a86190c96 0x147c25b84c30982 0x112c39b873f0a36))) (q (q (w 0x171c2d183a90892 0x1a6c31485b30cee 0x137a260c5a50cce 0x13e43a2836b08ee) (w 0x24ac18b492989de 0x25a42c283fb05de 0x24ae223874b126a 0xe7c1ce84771281)) (q (w 0x13e43a2836b09be 0x24ac27784c10e8e 0x1a6c304865b0c52 0x1d2c29685c70d2a) (w 0x11bc23685c50c32 0x108439b873f0896 0x13063a5841d0832 0x187600d85990c39)))) (q (q (q (w 0xe7c4b883c9008e 0x244427184350fd2 0x1a5432d863706d6 0x25ce1d4869b0c52) (w 0x25c41e480410c39 0x10c421a87e9073e 0x2594299461d8752 0xd9c30a864b08f2)) (q (w 0x158425b89730c3a 0x1c1439b873f0a36 0x19dc20e84190842 0x18a434a86370b66) (w 0xea42d286670d36 0x116c22e833292e7 0x25de030811892eb 0xcd421983a101a6))) (q (q (w 0x25e620684110772 0x18a434a86370752 0x2594488497b8d36 0x25e6238897892fb) (w 0x25ec4bfc8d10e8d 0x1c1c23949818e72 0x13044c047078752 0x2606442873d0e72)) (q (w 0x18a4418897908e5 0x25e634a869b0c6e 0x10324bdc97b0e79 0x234439c498387a2) (w 0x1cf439c897b0e8e 0x126428d497b910a 0x199c26f89710fd2 0x1a6c2d2865b0c52))))) (q (q (q (q (w 0x1d141b589718d2a 0x106421084ef09ce 0x261619a841089cf 0x136c23d850b0caa) (w 0xc5c155814c8cab 0x171c4b8860909e6 0x62432a874506d6 0x155c17783091142)) (q (w 0x1d1c27389350b0a 0x111c3a484190e0a 0x1134374846d08de 0x185432585c50c32) (w 0x107439b873f0896 0xf441fe44e78842 0x1fb418b43fd8aaa 0x111c27f858505de))) (q (q (w 0x139c1fe83330e52 0x111c237844d0dd2 0x1b244c0874912f6 0x1d2c3a08885084a) (w 0x198a1fec73d0e72 0x246421b44e78b36 0xe7430c89408cab 0x108423685c5073e)) (q (w 0x246609683168fdb 0x206a1fec42907f9 0x1ba436481370fca 0x48c239844d084a) (w 0xd144b785328fcb 0x12dc2b0874308f2 0x192c3f181e10a42 0x1cfc30886150cc2)))) (q (q (q (w 0x25ba325c34d0e6e 0x24d63f48431066a 0x10741d4864b06ce 0x18a44be874b110a) (w 0xff42d986770c72 0x1a6c41885a50fca 0x220c44289730752 0x13021fec74b0b16)) (q (w 0x169434d88310fca 0xff61fe874b0752 0x1042260c18b0299 0x14143a3464b868a) (w 0xff44bf88848fcb 0x1d141b587ec92e3 0x1cdc39f84f91252 0x24a620c84490896))) (q (q (w 0x113437481311255 0x1d2c21286c908de 0x18a4304865b1252 0x14b434d85c70d2a) (w 0xff43a389710e96 0x1a6c418870687fb 0x221446887470e0f 0x24a6108831a91a3)) (q (w 0x24ae1cf89410739 0x1fb41b5850b0e89 0x220c28d84b70e86 0x106434d858b0c52) (w 0x112c39b873f08da 0x4624a0c4ef0892 0x10dc06989718262 0x18a41cf806112ca)))))))) (q (q (q (q (q (q (q (w 0xdac34a869b0c6e 0x25043a384f90e8a 0x1b24236844d0dd2 0x8443484941884a) (w 0xb5406b824492e7 0xa940a681d505b2 0x168c18b83190556 0x22840c485c70c12)) (q (w 0xbbc18483070e6a 0x1c144a08585124e 0x11bc22686e9088e 0x178430a83fd110a) (w 0x1cfc3a584210652 0x2344224844b0e6e 0x15541e8853e848b 0x17861d288fc87fb))) (q (q (w 0xe72468c5570a81 0x16621c2c3850702 0xe841ce8045002e 0x25ee18388a09283) (w 0x114e308863b08a5 0xf2a31dc3b90a7d 0x26629a85330132 0xe841ce804506e5)) (q (w 0x25fe07086e892fb 0xdcc4be80010685 0x18443f686190c42 0x11b420e84210b8a) (w 0x44c283848003 0xffc39b873f09b6 0x10441a4895e8003 0x1cfc3f683650886)))) (q (q (q (w 0x10741ff84470e6e 0xd0e3a1869b0c52 0x173c0a682390371 0x184c02181d50a6e) (w 0xee42b084c30c32 0x147c1cf892b09c6 0xe2c1c080570a36 0x43a2834306fa)) (q (w 0x1cfc3a185070e8e 0x11b421083ff0e0a 0x1a5432d85b30cee 0x162c441869b0c52) (w 0x1cf422388850e96 0xe2c49e4001848a 0x12dc0dcc51b0a42 0x1cfc26d87e503ab))) (q (q (w 0x127a1a1c74b0e6e 0xee42998561130a 0x25a427f805706e7 0x11dc296874b12ba) (w 0xe0426f44c38e8a 0x130c39e45cf8716 0x130e2d986770ca6 0x146c29084f30981)) (q (w 0x158425084c30e8e 0x1c6431680990a96 0x1d1423b85cf0c2a 0x196c44180010686) (w 0x1a542c586530cee 0x1c1439b873f0b66 0x91444283ff088e 0x1d2c236841d0842))))) (q (q (q (q (w 0x1cf444289070e92 0x166c32c4001848a 0x1306094897e8687 0x72a261c64b08a9) (w 0xdcc20641cb83ce 0x19dc283874308ee 0x14143a285b30ca6 0x241c3a588850e92)) (q (w 0x916122873d110a 0x9143a380010e0d 0x9161bb84428003 0xb9a1b9c87d019d) (w 0x1042309c5830a7a 0x9cc12e47ed8692 0x2216176887d85d2 0x24ae2ab82510a81))) (q (q (w 0xf8a072c0e505d1 0xa5249ec4430146 0x294392495d8142 0x25fe10e814c8e4b) (w 0x110a4c0c3b90a6d 0x166c340498786f6 0xd944bb839e9313 0x4a437480e10886)) (q (w 0xc5a4c6c1231317 0xd1c208498f853a 0xddc48d887b1323 0x25f430f871890f7) (w 0x105c19c83810c3f 0x1c661f583a91286 0x110c1ba83d910f5 0x14da43dc7410882)))) (q (q (q (w 0x18842a380030486 0xe844be88e9008a 0xee419a83470fd2 0x103422887350822) (w 0x38400986e901e2 0x1c6439d887b12be 0x14143a383a908e6 0x1a6c33b86271062)) (q (w 0x142c3a185b30b16 0x1c1439b873f0e82 0x426d873d0e92 0x1d1c1d4898c8007) (w 0xc2c586270a0a 0xea43fc40038e7a 0x1f961d487e48e33 0x20c43f2812908e5))) (q (q (w 0x111c22c86e90d36 0x1312001c73d0006 0x4cc08d487b92ae 0x15fa4abc0e11237) (w 0xee42a3805709fe 0x201a4bec53b0a6a 0x110422183b906ca 0xa5414e8698900f)) (q (w 0x3c439a823f0e66 0x8cc4ab86e9100e 0x19dc32d860912fa 0x11dc2d986950b8e) (w 0x1d1c35385070e86 0x25f63a283a90756 0xd941cf80610241 0x97a4c6c73d0886)))))) (q (q (q (q (q (w 0x264e14d829904e2 0xd643ff4995830a 0x13bc28d851f0322 0xbbc17c82f70b0a) (w 0x2654399823f05ae 0x38439a86e908a2 0x34c078895f01d6 0xfac2838747131a)) (q (w 0x189c441883108e6 0x1a542c5869b0be6 0x1d2438287370e7e 0xce439d42f78e7a) (w 0x58c01684a50822 0x8cc11f87330536 0xb5c335853485f3 0x3c44af873505f2))) (q (q (w 0x17cc32d880701a6 0x16cc34a86530cee 0x25f417b874308ee 0xbde39e87450e92) (w 0x141c3a383a91315 0xbe6091858b0c4e 0x19dc32d84c1100d 0x1d0c23b85b30d2a)) (q (w 0x1cf43a482f705f2 0x14aa001c0030e8a 0x15cc2bb829d1252 0xea43a384cf0ad6) (w 0x42238473074a 0x171c304869b1062 0x115422c86e90252 0xe39e87410006)))) (q (q (q (w 0x4842088061128d 0xbe649e843e85ef 0x21ea260c2791141 0xadc2b6487b8322) (w 0xc0c2c249298ab6 0xc042c1493d89fa 0x28412e49478ab6 0x120a4afc2e505d2)) (q (w 0xd9417c497d8a16 0x16cc33b85329317 0x265e129829a931b 0x16124ccc2b70add) (w 0x25ea4cdc4fd0612 0x22824bdc5830346 0x12d42b989290576 0x24a627784fd0a36))) (q (q (w 0x13344cec2bb0ae5 0x9944588534933f 0x4b410e8317029a 0x15cc14e82c10d92) (w 0x146c3998615096a 0x13bc494866f0a3e 0x62438287370e7e 0xb62458c5050e8e)) (q (w 0xdb421785cd0376 0xcdc3f187e90cbe 0x15cc25a81b90a36 0xc5c18c829d043a) (w 0x112422587370e7e 0xdc06841b98752 0x4bc36486a70582 0xbbc0dc8123025a))))) (q (q (q (q (w 0x22c449385850e6a 0x228428287470752 0x266c4bd85470ab6 0x112c224844d0dd2) (w 0x17fc00084db088e 0x1a6c31485a50cce 0x17cc2d98677106a 0x1d0c3a480030d2a)) (q (w 0x1f944a041b98a16 0x105404783670c2e 0x10cc2188407082e 0x1cdc39f83c30672) (w 0x18e431886290e0a 0x6ee3a480030d36 0xea4239812312f1 0x1d1c00185a50c7e))) (q (q (w 0x6e40dd873b0a0a 0x13b20dcc50b0e86 0xc2445041bb86ca 0x11343748585060e) (w 0xd4430e46a7888e 0x13bc35389110786 0x1d1c1d487e90a36 0x1cdc24b84c9099a)) (q (w 0x12d41b580010e0a 0x18e431485a50cce 0xc0dc87450d36 0xf242cc461d8e92) (w 0x185c39a8655036e 0x1cfc2258449124e 0x13bc27287050e6e 0x25bc488465589be)))) (q (q (q (w 0xcf419b873b0caa 0x11dc24f83350672 0x19dc32d861d0e86 0x16cc34a86390ca6) (w 0x1d141b587490d36 0x187625a80030372 0x147c28d835310f5 0x141c3a383a90fd2)) (q (w 0x157c39b873f09de 0x65c2594655892e 0x1d1c3f483350d4e 0x112c2b986550a0e) (w 0x246436446558892 0xb3c11f8733057a 0x15cc2a3829d0a6a 0x13bc49387350ad6))) (q (q (w 0x1d0c23b84df09ca 0x18a433b865b0caa 0x16cc34a85ff0cce 0x11f43a485a50d36) (w 0xc0dc874506d6 0x1d1a32ac61d0002 0xf0c39d89350a0e 0x1a6c48886290c72)) (q (w 0x6e43a2836b0e92 0x2482353c6550006 0x151c29a823305a6 0x139406981a90ad6) (w 0x18e433b865b086a 0x11dc34d85b30d2a 0x187432a86a70e86 0x1d141b587490002))))))) (q (q (q (q (q (q (w 0x2542001c0030372 0x34c08d41b9877e 0x19562a989988c3b 0x14aa353c4551265) (w 0x7cc2c146c98456 0xe541c8843e8dd3 0x1c161c983328723 0x150a399c25505cd)) (q (w 0xba239ac55304a2 0x14042c0473f81e2 0x120431d89108e87 0x1c1c3a384c90e8a) (w 0x400185510ad6 0xccc27f89328c77 0x1cf21eac3d508aa 0x120429f83d50c76))) (q (q (w 0x1d1c26484cf0a0a 0x15442b587410e0e 0x130231dc0010006 0x111c499858303e6) (w 0x15440d1856f0c76 0x1502000c0010006 0x165a001c53f1126 0x156447444c1811e)) (q (w 0xfcc199463b865a 0x14ec133854e8e0f 0x17408547418a66 0x2584199410b826e) (w 0x15de2bb856a8e8b 0x1d1e22a89630665 0x117a30cc5c50c31 0x8842cd47e5865a)))) (q (q (q (w 0x5a4250487b843a 0x98c2ef44bf897e 0x2286091811e9127 0xbb2458c3db0819) (w 0x132c2b5492184b2 0x6de0db84e4924f 0x25a2494c5470a6d 0x15ca49ac32f09fe)) (q (w 0x15b24a8c4cd0582 0x140a4b0c4cd0576 0x21c2904963865e 0x6000873892f3) (w 0xb624bdc81d05cd 0x156c2b745a18b42 0x266e2d182d89333 0x10ca4d0c1a909c1))) (q (q (w 0x17340de49a381aa 0x71417445cd8b26 0x9ac04680a8934b 0x63c0ef80c507de) (w 0xc6407f80fd0866 0x18242de8635062e 0x23617a86470c7e 0x77c1c483ef0b91)) (q (w 0x2a607f80fd031e 0x1d8a062c0db107d 0x71c17641df8562 0x31606e80c48713) (w 0x164a1f7c1c905d9 0xc5a2dec213042a 0x5322e4c2f10552 0xbb231ac213042a))))) (q (q (q (q (w 0x20fa4d3c2e904e6 0x26a63ac800f001a 0x26a24d5c2af0b35 0xc1417449a98012) (w 0x26be0e382e8935b 0x10fa4d8c5470b11 0x160a4d9c4430146 0x111c2c149b5860e)) (q (w 0x26a63ac89a8936f 0x8a4dcc25905cd 0x8e04481a506c6 0x26ee0f581ef0b09) (w 0x26f612885530a81 0x26fe17480a105c9 0x201a4e0c4550881 0x15c2403c65b0cea))) (q (q (w 0x9dc12e45718a8e 0x27162bd82e89387 0x802310c5bf0c41 0x177410149c7908a) (w 0x209641283188bbb 0x151429f827704b5 0x1dc434868e9393 0x272e455811f00ea)) (q (w 0x1d403b885d0d1d 0x15124e6c8b31156 0x273e1eb853f04ee 0x11524e8c1d71129) (w 0x151c2098583068e 0x11dc29d85350772 0x273c12d854493a7 0x241c12f49cf87ae)))) (q (q (q (w 0x19dc4e949d58536 0x79c11f88ad0bea 0x233448181cf1146 0x1214287850d139e) (w 0x1c00282830f22 0x484078876701a6 0x22ac03b84630f16 0xb5a4e9c1a908ca)) (q (w 0x14ec33c85a305ea 0x19e611f86890772 0x1bc407882f50ecd 0x22ac03b812101c2) (w 0x17fc18c468988ca 0x84434482d70be2 0x11dc11f8679041e 0x273c46689031146))) (q (q (w 0x1214287850d13a6 0x3c407087670de2 0x1c03b812101a6 0x22ac23184650f16) (w 0x19e614189cb0246 0x236438a80ef0241 0x11944558679139a 0x1a260e288848cf3)) (q (w 0x22ac07780eb0d1d 0xa6413889d49397 0x3c44e581810536 0x22ac4e688d90242) (w 0x11943c58679114a 0x60c14c467988c6 0x274e09686d4939b 0x3324eac1b303fd)))))) (q (q (q (q (q (w 0xa6c45249d78156 0x17c416b8233047e 0xc641eb88a30bfe 0x4a417a89010826) (w 0x1bc403780290056 0x3c407089cb0ece 0x19e43c5811b01a6 0x47c23284631156)) (q (w 0x276e077811c93b3 0x55c0cb825f0529 0x22424eec993030e 0xa6c14c8233053a) (w 0x59c44a48918246 0xe5422f416f82de 0xb7c44ac5830b02 0x8fc29b49df8a82))) (q (q (w 0xc7430c834093c3 0x186633a85368683 0xa1a4f1c84503fd 0x8644a449e5847e) (w 0x279e23287909293 0x228a4f4c35f0821 0x141448149cf939e 0x224644889d893d7)) (q (w 0x144245bc273116d 0xb420849ed8cf2 0x11943b3889113df 0x1bc407889cb01a6) (w 0x22ac09080e108ca 0x11dc28388cc9123 0x22b42fa86770a76 0x8fc33c89050366)))) (q (q (q (w 0xee41eb88a313d6 0x163c4e745f59156 0x233428289030902 0x17d420983350692) (w 0x1d9c33c89051156 0x13b22c7c8a508ca 0xccc27d85850396 0x10ec4f38411068e)) (q (w 0x27b41eb8483079e 0x10f406989cb0b1e 0x3c40778891081a 0x125c33c88ab0242) (w 0x72c3f688cc8397 0x22ac46c81211396 0x10f623287968397 0x19d427288870a75))) (q (q (w 0x11dc45785d50cb6 0x2774014899289f7 0x12dc4c284a28b1f 0x17a44008505087a) (w 0x233c2eb82871206 0x23340b68061114e 0x163c452823f120a 0xf5c451867907b2)) (q (w 0x179c45581cb081a 0x14dc4f488e08bab 0x17941ba86750666 0x1842eb82871206) (w 0xf3c1dc89e7022a 0x8fc48288cd02da 0x19e41ec858f114a 0x276420683d71146))))) (q (q (q (q (w 0x17542f388ab0396 0xccc4f485728baf 0x240c0d984fa8bcb 0x175c14e85e506ea) (w 0x163c452823f0baa 0x241408a80610bce 0xf3c46689e70cf2 0x10341eb88a307b2)) (q (w 0x13ee45581cb13b2 0x1bc18c84651201 0x14c30082ef0d1e 0x13fc22188070b0a) (w 0x19e408a812308ae 0x110a2eac9d91156 0x1a3c0298051138a 0x27a4208856b0056))) (q (q (w 0xf3c4f381150666 0x72c4ec840d07b2 0x17522ebc4fb1156 0xdd4481851108ee) (w 0x233408a86790bae 0x10341eb88a307b2 0x175645581cb13b2 0xdd422b89350a21)) (q (w 0x10341eb8679022a 0x175445581cb13b2 0x175e015841086eb 0x1a0c2c045e58396) (w 0x13a617482e709d2 0xe1c2a4854b0ffd 0x14dc0b3848b03b6 0x80c3f5851d0a42)))) (q (q (q (w 0x193c33988830466 0x17fc30282ed0fee 0x174c18c813f0352 0x27b427482ef0432) (w 0x184091843d096e 0x233433c8905022a 0x13ec1eb88a30772 0xccc1a685d5114e)) (q (w 0x10341e789e706ea 0x10f64ec81cb1156 0x34117819f019d 0x9cc18181390a56) (w 0xba422c88710afa 0x14c028844305da 0x19e42f2868f00da 0x10f427d83d9022a))) (q (q (w 0xdd419989e906ba 0x22ac20683cf13ce 0x130a0cfc9d90396 0x14c0cf844313ce) (w 0x27640e588ab022a 0xf643f6868e8397 0x22ac0cf81cb081a 0x72e4f484d4833f)) (q (w 0x8be07084590885 0x24fc1f183f10885 0x10f646084e286eb 0x22ca261c3f107c5) (w 0x58c0ff419f833e 0x13ee0b188da89ab 0x14d22eac4770f65 0x154432145e588ee))))))))) (q (q (q (q (q (q (q (q (w 0x13f418185808bcf 0x208413884910d1a 0x2942b781a30ad6 0x17a62a885410a7e) (w 0x22fac3390741 0x86428e46019192 0x19ce46285c68c9f 0x1f2400680090c79)) (q (w 0x34004870e8cf3 0x1dc08f468f8ede 0x1a3e007868e900f 0xba2438c4470b09) (w 0xfc41f2488781da 0xfdc2ae48918876 0xa6a451c5850b02 0x3a409048a58302))) (q (q (w 0x22ae13c82e4914f 0x2562456c0a30a85 0xc0c4af48af826a 0x23161f883e09167) (w 0x140a464c8cb0ab9 0x16040e683950a12 0x732411c8230b06 0x16140f485030a12)) (q (w 0x7a6411832f07ee 0x15fa411c077041d 0x28414d46e98dd2 0x12cc285847c9197) (w 0x12ce13888aa88fb 0x22ae0ce8197041d 0x23361d583b30f2d 0xb8c0a389ef0535)))) (q (q (q (w 0x3da467c05501d2 0x97c098840d07ae 0xad400388a5100e 0x2386242854091b7) (w 0x240638184250d85 0x240e3dc84250da9 0x21c2482c44d0dd9 0xdac1ce487189de)) (q (w 0x271606d811a927f 0x1dc03980750021 0x273e03b81209397 0x217a4ecc0a505d9) (w 0x4824f3c06d00de 0x1e409049eb8056 0x1414283848093db 0x27ce2a8858093e3))) (q (q (w 0xeea4fac4770eb5 0x12ca1b6c36d06ce 0xe5428143bb8412 0x27de18082e48a07) (w 0x26e24fcc6270fd1 0x140c2c148ad915a 0x1c410745038b02 0x1c12038c22702f6)) (q (w 0x54017417b87ee 0x169c0a6401586b6 0x1f403f81d9002a 0xbe2a883e4802b) (w 0x14720ecc3a908e5 0x32a113c219096e 0x5ec2c2435b8072 0x18a41cf417b8b02))))) (q (q (q (q (w 0x169e234836b0d36 0x1c16295850709b1 0x15fa4fdc19f0e51 0xdac21a45298a52) (w 0x27fe1db833293fb 0xf9420880070695 0x280e0d984e09403 0x1622502c5db0405)) (q (w 0x245a2c4c9750612 0x162a503c12d0546 0xa62401c4771006 0x106c3714a09828a) (w 0x10943694a0b8832 0x232e465811a941b 0x283e07580ef0289 0x282e5058a0d0f55))) (q (q (w 0x2836368841b0f15 0x1b82508c41b0db9 0x3a442f4a138836 0x48450bc0ed142b) (w 0x10241af85729433 0x111c460851e9437 0x1d4250fc667143b 0x2242510c75f0752)) (q (w 0x12440cd48918146 0x1a36007868c8337 0xf32345c4690d15 0xcc431d43cd8642) (w 0x265600389948c77 0x5ba2c4c15d0b11 0x122434e416f827a 0x76623281d88d3b)))) (q (q (q (w 0x1a22232c2591159 0x11a448846898016 0x236e00288da915b 0x1a42046c0d50119) (w 0x1941d0491185ea 0x118e23183390756 0x264a347c76f0d1d 0x78c3ff4a238302)) (q (w 0x289e23b84a0944b 0x5ca4a5c0051295 0xce425141738042 0x97c00381869453) (w 0x28b61a584109457 0x1912517c5510ad9 0x47c4a28a3180ee 0x28d64ae811a9467))) (q (q (w 0x48251bc3430989 0x6040a24a398b1e 0x9fc2b64a3b8532 0x1f4c25b87e0947b) (w 0x1f3c25b87da947f 0x3400786649483 0x1392521c7cd0012 0x1a941734a4586d6)) (q (w 0x291e28085848d4b 0x1d0a524c3c30a65 0xb92464c5011192 0x52a525c20f051e) (w 0x123c004800d001e 0x293e124868c949b 0x159a2fdc5c30bf5 0x39c2214a51896e)))))) (q (q (q (q (q (w 0x25f64be84ec94a7 0xa5252ac2550529 0x185a52bc17d149e 0x22442c14a5990f6) (w 0x10ec1f04a5b8d06 0x228c4b1855c94bb 0xa414c49638a06 0x258c0f788a294bf)) (q (w 0x2986124896283df 0x2932531c23f0511 0xb9a532c2b70576 0x16446b4a678602) (w 0xb0c2b748d780aa 0x29ae392854294d3 0x26fa536c1790531 0x240a349bf837e))) (q (q (w 0x2438a4a6f801e 0x29c63c8800f001a 0x29ce3c9816d0ea1 0x1e6253ac5690e85) (w 0x6cc3ae4a7780ca 0x10943704a798e9a 0x1924226871c94f7 0x29fe006801094fb)) (q (w 0x3400780090c5d 0x3c33c47bd8f7a 0x8042ed839e8cf3 0x278e4f185c68bb7) (w 0x2a063b1816d0fa9 0x80c0ff804313a1 0x12842a388f693a3 0x20d43298567103e)))) (q (q (q (w 0x70c40648f78d0e 0x2a1610c83189507 0x23c543c23d0519 0x2a2e0cf869a9513) (w 0x2782546c459021d 0x126c4f249e18786 0x171c34285eb0ace 0x11642c14a8f8b4a)) (q (w 0x15aa548c79d0de6 0x1f3a549c4950922 0xe841cf833906d6 0x6760ce8230952b) (w 0x29c2118c2a5122d 0x150a48bc2bf0582 0x56c46e4a9784aa 0x16862d0843491bb))) (q (q (w 0x20ba54cc2b11231 0x169254dc11d01ba 0x37c08d4a9d833e 0x10742108614953f) (w 0x153443d86809543 0xc5c2b3841d04de 0x146c2788aa09547 0xa6228dc58b1106)) (q (w 0x211c18b4aa1830a 0x80400c8176954b 0x740ba417783fe 0xbcc17889aa954f) (w 0x26ae10c8319101e 0x5da1e6c0970799 0x185a0bbc5930b96 0xf7445d4aa9883a))))) (q (q (q (q (w 0x2ab6039811c9557 0x12dc49b81730941 0x164c2e5817482e7 0x2794178801d02eb) (w 0x1a5c30485eb062e 0x13d2557c23f0b8e 0x197427044f58716 0x2ace06e88f49563)) (q (w 0x171a55ac077105d 0x36c08b499b9336 0x151439883e0956f 0x2ae61d586b08e63) (w 0x2aee18383090b29 0x20c428f887108e5 0x2af630286071106 0x296255fc3b30a3d))) (q (q (w 0x15445524ac1875e 0x67c2e385830c12 0x2b0e22689a2954b 0x164a562c3e90a9d) (w 0x112c23945cb8b96 0x740c58174958f 0xbcc11f881f14c6 0x13442ba417585e2)) (q (w 0x2a3c0ba4ac98582 0x1e7c3d588470462 0x14d42e385eb0e2e 0x1ea411f86950cea) (w 0x143c3d141758ea6 0x13442b94a8f88ee 0x1652566c2c11597 0x1a52567cacd0a02)))) (q (q (q (w 0x7cc46f4ad1833e 0x26062a3898091bf 0x68c55d4ad38882 0x20ba56ac5510b06) (w 0x21a448e880700a6 0x171a56bc131045e 0x2b544234ad9833e 0x1ea456c8609062e)) (q (w 0x2b6e3b48753047e 0xc5a56ec55111c1 0x2b861518adf93f6 0x67c4b94ae38da6) (w 0x67c30e892e92e7 0x2b6c3b4813115cb 0x2a6a56dc75315c6 0x48c54dcab7100e))) (q (q (w 0x2ade09786b100e6 0x36c4174adb95b6 0x201c54d811b00ea 0xe9c5634a9b8262) (w 0x159c0c8859b0c2e 0x20c43438421083a 0x211c34d85b30462 0x1e7c3be8ad50f56)) (q (w 0xbc417987530e2e 0x2b5c3ce819f0ed2 0x2b6c17785830a8e 0xc345574ac78f16) (w 0xe7428f81910932 0x7641d489230856 0x2b3c29a85370f4e 0x19d431488311106))))))) (q (q (q (q (q (q (w 0x1a5434d858b0ab6 0x2b1c3d48175047e 0x160c2c2854709de 0x2b5c3ce819f0f16) (w 0x7dc3a987170f3e 0x1da456d82f305de 0xe764fd831a82eb 0x154450544998422)) (q (w 0x14243d349fb8b06 0x1ac45038223155f 0x2ad2563c133033e 0x2ad608d811f01b6) (w 0x2ad2567c0d905b5 0x62c2c9858d007e 0x17ac05b80b913ca 0x67c2e38697140e))) (q (q (w 0xa8c38b879f0efa 0x27ec3d48ac7047e 0xbbc3a981750da6 0x1da456d82f105e6) (w 0x88c488403f956e 0x1da401f86f3155e 0x2de09a86b1033e 0x2e656e88df1265)) (q (w 0xbd43a980b715c5 0x2de3b4803f0de6 0xbd405c884715bd 0x5d63b4803f0de6) (w 0x2b9246fc19f125d 0x2dc0ba87a9047e 0xfc37982f50ea6 0xbd455240b78ed2)))) (q (q (q (w 0x2dc3b4803f0de6 0x19dc569858282eb 0x24bc2d980d311fe 0x5d43d4823f033e) (w 0x1bcc17a8753016e 0x160a05bc769007e 0x4a405b41758aa2 0x24ba01fc03f0de6)) (q (w 0x1c643c540b7847e 0x27ee0cf812911ff 0x4b428488ff0f4d 0x111c54d819f0da6) (w 0x27ec55748ff807e 0x23fc379803f088e 0x23fe22687f8807f 0x81425281b308f5))) (q (q (w 0x16d40608017003e 0x8d411e85bd0c16 0x5b4143828b13ca 0x12941a984c693f7) (w 0x2a244974a9b8942 0x2a262e385eb047a 0xa9e1538165050d 0xc52339c1b30ce5)) (q (w 0x17ac3298a9913f6 0x171c2d98609108a 0x86428287a6954b 0x2a9255bc315156b) (w 0x1c5c3cf87ab108e 0x27ea552c753033e 0x19ca563c3151232 0x17a443387a50466))))) (q (q (q (q (w 0x12d4250847515a7 0x194c0b685510ada 0x80a56ac7530b66 0x5342cb8017156a) (w 0xa343d281b10356 0x1ea411f867305aa 0xa74150829f15aa 0x21142f58653158e)) (q (w 0x16cc54485f30c12 0x1e7c3be86950b8e 0x1d4c0b6819f0e2e 0x12d414e8a2e956b) (w 0x1da455a8aa4958f 0x1e92552c03f0e76 0x5c10281b30a16 0x8d40a685b70182))) (q (q (w 0x207c14582150426 0x21142f58a99062a 0x1e7c2e38a890c12 0x1cec3a987690e2e) (w 0x1e92544c19f007e 0x182c0b08ab709ca 0x8d447985bd0092 0x84c0fc82d505b2)) (q (w 0x17cc32d8609062a 0x1df429686950b8e 0x67c3b487170f3e 0x1cec3a9816502d6) (w 0x7e418a4ab5807e 0x17cc30482d5156f 0x1ea411f86950b8e 0x1d4c3b48a89156a)))) (q (q (q (w 0x1e8c0cf803f0e76 0x2a2655287ab108e 0x7fc10c85070f4d 0x2b4c23f87a50366) (w 0x2b4e3d185c7108a 0x2b4c55a829d10a9 0x1da401f873b033e 0x14d4562853a956b)) (q (w 0x182c3408479158b 0xa7c569c5930b36 0x2adc1434ad58542 0x17ac16a81ab15aa) (w 0x171c2f986750c12 0x1ea411f86730d2a 0x1da438b879f156a 0x67c01f873b0ea6))) (q (q (w 0x11fc2f44ab58abe 0x2a9455a8a88956f 0x7fc21289fa9513 0x17ac329881f059e) (w 0x5b42e385b3108a 0x23cc033878a93f7 0x8140ff8017042a 0x1df440f828b059e)) (q (w 0x2a9617987170f3e 0x11427b8219102d 0x1e9427284e10706 0x1df416788f30a16) (w 0xbcc3cf859b0cc6 0x130255ac2f10e2e 0x6cc27282db0092 0x2ad434b850b0f4a)))))) (q (q (q (q (q (w 0x5342c9860b02c2 0x17ac552816b02ca 0x1a542e3865b108a 0x1e8c17882f30a5a) (w 0x2a243d5884713f6 0x1d4c01f873b033e 0x1df43cf87170ed2 0x165c0d88ace8983)) (q (w 0x14ec2a480930796 0x186c34a86750a6a 0x3040618a0a8797 0x11e40d982db011e) (w 0x164c2db860b0796 0x2794153816b029a 0x8fc2e386970bd6 0x1df44fd84c10f52))) (q (q (w 0x1cec3a987170f3e 0xbc4179819f007e 0x211c3d587691512 0x128425a856a854f) (w 0x116c22c800308ea 0xf2e0b6855102ea 0x24c29b83ed0a9d 0x1a040d880170b2e)) (q (w 0x5342cd81ff0406 0x279414682a1061a 0x194c1e587a9047e 0x16cc33a88450bd6) (w 0x1df40b686950b8e 0xbbc0cf87170f3e 0xbd437982f105e6 0x249c4ba43cb8abe)))) (q (q (q (w 0x1e8c3d0855102ea 0xc344ea8ad48983 0x152611f82f3050e 0x138c2dbc4591181) (w 0x230606c80490f3a 0x35c04b89291521 0x6cc16d88c10b2e 0x182c3408ac508f2)) (q (w 0x5940a685930b36 0x21142f5854902d6 0x1a542e3865b0cea 0xf2c26087a9047e) (w 0x67c38b879f0efa 0x1bcc17882f305de 0x2a24153855f05ea 0xfc39d87530ed2))) (q (q (w 0xcbc3968744807f 0x11542c142a7865a 0x13060d581fe8797 0x160a2a4c0a504b5) (w 0x1bc417460b8aaa 0x16523a2c117123e 0x109a460c2b70576 0x27fa213c5c50c66)) (q (w 0x6cc16a45c5876a 0x8b411585948c67 0xb5404a8892845b 0x9e42c0489385b2) (w 0x11dc29d492784f6 0x275617786909253 0x1a144fdcaa30635 0x169440d49ff8bfe))))) (q (q (q (q (w 0xbc42e581729513 0xc5c23b8221043a 0x17fc4ff86530636 0x1e8c25b85a50b66) (w 0xfc14187170f3e 0x12820b9c7690f56 0xfc14c816311c6 0x238e3d185b30ca6)) (q (w 0x56c2ad82730a05 0x2a460cf89d493ff 0x2aa214bc163052d 0x206c4d583af0762) (w 0x26ae10c85a50bfe 0x1532551c893062d 0x13da1f6c56707da 0xe0c27b44e789ce))) (q (q (w 0x2a9610c86908a9b 0x154442a87431181 0xe0c0b384e69183 0x204c50184e503fe) (w 0x11dc34a858b0cb6 0xbcc17888c10f52 0x1c5c3cf869105de 0x1da40d98513007e)) (q (w 0x8cc14e88269553 0x13da413c86710aa 0x166c55ac3830cc6 0x2a42567ca0309ca) (w 0x1a045624ad58432 0x1140b7859b0486 0x139440b81ff031a 0x196c33a88130636)))) (q (q (q (w 0x169434a858b0bfe 0x1e7c3be87a908ee 0xa56bc1b30e2e 0x1544153817508b2) (w 0xbc43798ad7054f 0x120434882f305ea 0x8642af87a10f46 0x140a56bc7a50f4e)) (q (w 0xa742b94adb8ab6 0x12dc404852095bb 0x22bc027882e9013 0x2b8e4e2811b023e) (w 0x11dc34a865b09c9 0x169450f87f895cb 0x8641d4869105de 0x141439d87a70f16))) (q (q (w 0x146c4bf4a1f8a1a 0x12dc34882af0556 0x1e8c3c581730752 0x1cec284850f0f4e) (w 0x1eac38b879f0efa 0x166c55a8a028a37 0x2a8c11c847715ca 0x84c2ff85f30cb6)) (q (w 0x1a442d28695042a 0x1df43d189ab0ce6 0xfc14187170f3e 0x25fe3b481b30f56) (w 0x25fc2838aa50f4d 0xc3440d451b8a36 0x1e2c0b983a90b4a 0x1cec284850f0f4e)))))))) (q (q (q (q (q (q (q (w 0x2b8a0b9c51b0f56 0x19436986b1026e 0x1da418d88170562 0x4cc5718a0a92ff) (w 0x1e2c4bf82170d62 0x16942c585ff1026 0xbd437987ab033e 0x1e9428d81730ed2)) (q (w 0x238a0b9c19f143e 0x215428dc7a9151e 0x275455e831b053a 0xaec53648e38752) (w 0x26ae01f8abb12ff 0x2e428dc29d0a35 0x1fe42ff8447062e 0xea428787a50b4a))) (q (q (w 0x1e2c4d582ef0f4e 0x67c50f81730a12 0xc5c0ba851a8173 0x16943fc85ff088e) (w 0xa9e3d082a68a37 0x21ec277866f0c2d 0xfac17885cf0b0a 0x146c333865b088e)) (q (w 0x169454786950ff2 0x1c5c3cf877d0f52 0x248a28dc7a30ed2 0x18244418317158e) (w 0x76417a86470c82 0xa9c27784470de6 0x2e428d89f302ea 0x1e9c3c583a911c6)))) (q (q (q (w 0x1da428484850a1e 0x5cc0cf8a1f0f4a 0xa9e268899c8173 0x2a6a28dc2ef104d) (w 0x5bc320c59b0cb2 0xdbc12182390ca6 0x11dc57286730b66 0x84c3c5851b0f52)) (q (w 0x12043488219042a 0x1c5c3cf877d0f46 0x1cec0d981730abe 0x287c3d287690172) (w 0x18320b7c2ef033e 0x2541ac84f107d6 0xb64290851f03b2 0x17c4441883105aa))) (q (q (w 0x1814303806700d2 0xea418c85d30bfe 0x141c3d3878b0432 0x1e7c3be82ef02de) (w 0x2e439d81b30e2e 0x67c50f87a50ed2 0x1e742db8a02812b 0x2b9434a836b0cb6)) (q (w 0xfc46087a908ee 0x280a0b7c7690366 0xda432d823909ce 0x11dc57286950ce6) (w 0x1bcc17a88c10f52 0x1e2c10a821302de 0x1e8c56b85131552 0x6cc01f87170f3e))))) (q (q (q (q (w 0xa620b7c7a50ed2 0x8642ec824389aa 0xea455e880f053a 0x141c3d3878b0432) (w 0x1cec0d9809502de 0x287c3d281730172 0x2560cf803f0ed2 0x1bcc3698ae30d61)) (q (w 0x48c094812d025e 0x22fa04ac0950173 0x58c14c416f86d6 0x135615286ea82e7) (w 0x392278c2171169 0x165c31a40e5838a 0x87e10f831a8a37 0x17ec17f45b78542))) (q (q (w 0x174e19c85f885ff 0xea2fdc4190d81 0xea435e460586c6 0x1b2a337c8cd0d5e) (w 0x29ba0efc65103be 0xafc2b74827801a 0x154400148bf8ab6 0x23360d18a4c9183)) (q (w 0x25d419984ff0b09 0x210e0b6884291c7 0x1aea4cec59f0a39 0x1ee24d5c6bd09f2) (w 0xce440149d58832 0x1a941724a1f82da 0x19e63e486788d4b 0x105c20a84510ffd)))) (q (q (q (w 0x29be1818a4694db 0x2a8e36082a50d51 0x2aa618c8317042e 0x762498c2191261) (w 0x248a55ac931010e 0x2ca043c1d9010e 0x76204dc09b07f6 0x203a059c3a912f2)) (q (w 0x185a419c1d91066 0x1e0a4bcc451089e 0x2aee190877f115a 0x17d255ec2fb0b35) (w 0xb6a502c16d140a 0xbbc4384ac78366 0x291e1848a4690e3 0x2b5e3c680d50de1))) (q (q (w 0xa62571c4190f35 0x80c18d8163053a 0x1326264857295cf 0x10d2574c4f90b09) (w 0x1a543fc863706fe 0x1740884aeb8896 0x345278a668223 0x240078a7e95db)) (q (w 0x2bbe13b868c94ff 0x442578c2ef03e9 0xc1c08741118612 0x112c3ff40ad815a) (w 0x227e44f87da95e7 0x207a57ac0050695 0x2a0a57bc2ff04ca 0x17641024a838606)))))) (q (q (q (q (q (w 0x13f418489f28bb3 0x2bee10c823095f3 0x1a8257ec2b50529 0x1f6a57fc129025e) (w 0x1f52580c7a50832 0xf0c4874b0388c6 0x1eac38187e1089a 0x2c1e20c86f2960b)) (q (w 0x52a584c4190ef1 0x10ca585c481030a 0x15ba0dcc4350372 0x28a2586c2bf0aa6) (w 0x10643d34a2982da 0x2c2404a4b0f8fbe 0x2c4619c84a49613 0x1a42589c06f022d))) (q (q (w 0x13543814b15825e 0x1d44152879a89ab 0x26a41528a42962f 0xb04266856c9487) (w 0x234c48f8644899b 0xc24183868e9633 0x2c7606e891e9637 0x161258fc1291221)) (q (w 0x3c3224b2188b2 0x1bc2591c00d0012 0x1dfc3ff4b258252 0x1ffa593c7ad0e36) (w 0x2ca639387c30f0a 0x2082595c28505a9 0x208629f8541014a 0x28ba06cc0d90b2d)))) (q (q (q (w 0x35c06c4b2d89a2 0x366181868c81af 0x209a1dec3bd0c19 0x5b45134b2f83ca) (w 0x1f5c52887da9663 0x6cc3ed4b338f9e 0x9fc2a04b358ef2 0x1dd40d987d684ff)) (q (w 0xdce1b98294966f 0x1c7259cc12d0dbd 0x36007800d0012 0x1f42591c7c51645) (w 0x10943cd4b3b8672 0x1ebc0064b3d8da2 0x2cfe2128778801b 0xeac36084250d3d))) (q (q (w 0x26625a0c473167a 0x1adc53f4b43856e 0x29fe59f86cc8d6f 0x11cc59e83a90fe9) (w 0x2d1620d86da967f 0x2c0e3608b030f55 0x1afa5a3c68d10cd 0x185a5a4c7990756)) (q (w 0x2d2e1d783b1083e 0x61a482c9050ed5 0x28ac14c4187805a 0x106c3d34a2b852a) (w 0x28443d24b4d8dbe 0x1b3420d8768969f 0x1b0c20d86f296a3 0x297e52f8a0896a7))))) (q (q (q (q (w 0x253408d811f01ba 0x276e03689da96ab 0x47a5abcaa11411 0x1943cd4b5993ce) (w 0x29dc35f4b5b8d82 0x26e140809a94ef 0x17d2140c3051635 0x11a449f45f588d6)) (q (w 0x11862308ac2927f 0x28ca561c1331565 0x122451b4a338a12 0x23260ad88c8946f) (w 0x13d212cc25914d5 0x122c27344f58916 0x119e2338a9489cf 0x1d12479c14111e5))) (q (q (w 0x11ac50f4745826a 0x5609f801488d7 0x6e24fec46913f9 0x2c0c3cd41b988d2) (w 0x287e1d5839e88d3 0xdd2535c3ab0be9 0xcbc4c34a9580a6 0x261e44583e307e2)) (q (w 0x2862581c0f10235 0x1a8258dc11513de 0x1e5a5aec6b3089a 0x1bf25afc7d108c6) (w 0x28d452f4b6181aa 0x297e08d811f009e 0x14aa54ac00b1529 0x188c2fa4b63896a)))) (q (q (q (w 0x14c427246238a42 0x2d9651a8b568a63 0x1ec25b3c3390f61 0x5225b4c6fb01aa) (w 0x10643b44b6b84a6 0x128401083408ed3 0xd0622687b88043 0x2db619a816310f1)) (q (w 0xcd429d84fb0949 0x13ee20684110772 0x17d25b7c36b0bb5 0x4bc4e54b718752) (w 0x1b3609686cc9397 0x23b612a88ed11f1 0x47a5b9c25311dd 0x214a5bac1231396))) (q (q (w 0x214c5ba4b77826a 0x1cc01e4b798246 0x2dd64e28b7496f7 0x2df614d80a51325) (w 0x1ae44788ac30c5d 0x2b0c3224b7f8df6 0x2e0e5bd866e9703 0x4a4097880916fd)) (q (w 0x2dfe10c812308e2 0x190c398857b0885 0xb9c176848100b2 0xc0c5764925924a) (w 0x1cc09c4b8585d2 0x249612a8924970f 0x2bb25c4c06d0241 0x2492576cb850382))))))) (q (q (q (q (q (q (w 0x26b409c49258016 0x48408d806d00a2 0x7240e08a60935b 0xbbc0e0c2e905ce) (w 0x23b400082190d22 0x2e165b582e694c3 0x29845c5cb7310bd 0x29864208a17942e)) (q (w 0x2e3607480df0c91 0x4a45308b8f81da 0xbbc58a4a17942e 0x247c58c86bd0382) (w 0x26b44768a170016 0x7045b986448383 0x3a432241c1942e 0x285c0e0891f81da))) (q (q (w 0xaac2458a248383 0xebc3f587ef055e 0x206c329880f044e 0x16cc55285ff0cce) (w 0x108425b82190b4a 0x8645444227883a 0x3a50bc3a90fd7 0x25d4088810f060e)) (q (w 0xc1e05580370072 0x289620c840d0129 0x1e4a530c04f1141 0x411387eb0752) (w 0x1fae075885e844f 0x89e1138b7f0001 0x2c640988b1f0dfd 0x2c3ba87f50236)))) (q (q (q (w 0x18d23fac2270382 0x3f430a831704d6 0x107421082f5163e 0x1c9c06e86ff1022) (w 0x16e42ff87c30f0a 0x34c3da8aeb0b4a 0x1fd407787750002 0xb2207ec1c1044e)) (q (w 0x4c435e86df0562 0x1b7a135c11b1236 0x2c7c54c88d5026a 0x46c13586ff05ea) (w 0x9ae3ba85a50bfe 0x1fd607580db1021 0x191413580a31449 0x89c0e0800101fa))) (q (q (w 0x1af44e28b8081fb 0x48c094812f0dfe 0x218c07ec22701fa 0x89e22681d88383) (w 0x9ae3c5879d0de6 0xa64296829d13f5 0x24dc0b184871326 0x194c25b87ef10f2)) (q (w 0x16942d985ff0d0a 0x1fec04684728fdf 0x1bec3d88135089a 0x1c7c3dd87710fe2) (w 0x47c20883350fde 0x3740778419012a 0x704027800b01da 0xa744408a08811b))))) (q (q (q (q (w 0x17fc5c282ef062e 0x2db45be41c18b4a 0x217c4588a250822 0x16cc3298419012a) (w 0xbbc08586b88fdf 0xc5c3de86fb0446 0xa7415a84610636 0xa543d885ff0c72)) (q (w 0xf642d2869b02f2 0x2df41dc809f014a 0x1fc404a88b1144a 0x1fbc31787710832) (w 0x42e04680fd0382 0x7060a4814705d9 0x2894085808d1429 0x42c046885f0146))) (q (q (w 0x42e22c8440811b 0x103215ac8410119 0x25442f87ef8146 0xad45308b790832) (w 0x2c3a046c0fd011a 0x19bc34d862905ee 0x3f409080730f2e 0x1ec07f42b5811a)) (q (w 0x169458f88ff0b72 0x1b7c5bd86bd05ea 0x1bfc3da8811084a 0x3b406e80ef0eea) (w 0x3a4512407b81a6 0xad403d86450146 0x263a03dc08d01fa 0x2dd437f40ff85de)))) (q (q (q (w 0x23403d81230252 0x13cc4c4407b81fa 0x1f6c23b84e1158a 0x9540d481c90fc2) (w 0xb9c17482690466 0x196c33a82ef101e 0x169434a8aa50bfe 0x2bb40c487cb0e5e)) (q (w 0x1f7c3a587d50f9a 0x2a941778b84811b 0x2363ef874b011a 0xfac25d84b915e5) (w 0xecc29087f901fb 0x23d20c4c5a50cce 0x1ee40c486c10266 0xbcc3e587890e5e))) (q (q (w 0x2c7c3818aa505e2 0x1d2c3ef82190ef2 0x139424e89e2856b 0x1e6c3ed889f0fd2) (w 0x1164221836506ee 0x18a432d8703056a 0x86434d8695163e 0x1f543bc87df0e96)) (q (w 0x1b0215ac07b011a 0x1e2439781891236 0x2a9417882f30f96 0x8643bc8b1f0e06) (w 0x250c3cd41898e96 0x11041b283d90f56 0x6243dc84591366 0x1a6c58f86290e06)))))) (q (q (q (q (q (w 0x19943bc874b0432 0x1f543ef808d056a 0x2202046c86500f6 0x2e141778317053a) (w 0x62633285a50bfe 0x2962046c07b011a 0x24bc1d883e704c6 0x23fc230831715d6)) (q (w 0x17fc17a8b1f01aa 0x98e34d86390b4a 0xea40ec80fd0a41 0x1a4417982f10f36) (w 0x18fc3e587890e5e 0x1f7c3ea85a50cce 0x1ec3dc808d0ef2 0x88c56186c081fb))) (q (q (w 0x1ee4131870301fa 0x1de43e587890e5e 0x23603d87df011a 0x111c22180530241) (w 0x18fc046879b03b2 0x23603d87df0b4a 0x10ac4898017080d 0x17d44a181d9082a)) (q (w 0x1e6c1d484170672 0x22c3e5872f0f72 0x18fc3d5808d0cca 0x1a6c31886290b4a) (w 0x3f603d87df0faa 0xea42fa806111b1 0x1a6c31480fd0f36 0x19943ef87d50f56)))) (q (q (q (w 0x10ca046c07b011a 0x3f634d863912ca 0x18a43cd83a905ed 0x1ec3ef808d0d36) (w 0x1c0a15ac0ed011b 0x1cbc3dc826301ba 0x3bc3bc87cb0f12 0x1ec3ef808d056a)) (q (w 0xad40748664856b 0x1c0a1f3c08d00f6 0x1e24397826301b6 0x1f7c3dc87790f96) (w 0xf9c04682b50cca 0xad433280eb00f6 0x1992046c08d00f6 0x199215ac0e901da))) (q (q (w 0x1c0c36089c51586 0x2340918129025e 0x1d1455c407b80f6 0x1fe420c8a0b0f16) (w 0x1134583408d8016 0x10ae20c879c87cf 0x282a046c08d07ce 0xb22046c08d0d26)) (q (w 0xcb451643e78e52 0x23b424ec40d07ca 0x23425cc00b10c6 0x5040a1853a811b) (w 0x1ca601b80848b73 0x24a23a2c2530e41 0x2345c547cd8786 0x1b42046c07b0a12))))) (q (w 0x1ea3f8c6f10d26 0x1a4c36e47fb8a0a 0x87e157821e90f3 0x10f2157c4190129) (w 0x19cc16d82ef085e 0x24fa21ec4470366 0x1dcc3b388ad08da 0x47ac69b0c52)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,9003105606939157643476),(4,1026919682631073927),(6,981883686357368922),(7,1026919682631073939),(8,657604719695413264),(10,3033037473240267884638032850695813261940629518),(16,487301631484064890391735115939970007236679),(17,70427603630808318149271692),(18,109962371203209),(23,9187582050477058711698),(30,10268844174),(31,117660227911766),(43,1053963273782313164),(49,100949106390483070995275783),(56,788223404620783751),(61,9150666050926625734750),(67,4169450606598893985824),(70,41210733363339613106910269502133092384),(74,14362820694),(76,916177787583101432530488442964),(77,134700644655253),(84,25942769225120824250132077078459047057749014978586),(86,8117382631936224346265),(89,4169432585602442068000),(91,4243174508307478405146),(92,14362001441),(98,819741454247182390),(107,122407096840672632358789126),(108,8412566580757546819752),(114,846779546028187787),(126,968325603105923098),(127,175934545535008),(133,120410617389210),(136,8117346603139205382289),(157,80273610948643),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(176,194621209362531),(183,109411771653779054783848495),(185,12349530151),(186,136905506914492),(187,411078048925814595148352666896638757109794),(189,1062974870412394684),(195,1035937327380496551),(196,5030500626594345463476141786120224),(205,1080992019110232231),(206,1080965627274182828),(207,95),(209,16712106153),(219,13355924648406880313355),(220,57491443542417847953778846112267059206),(221,1062978719843696715),(222,10994736881380184383498),(224,842257802512646278),(229,1117024664621465815),(230,1053937981860438154),(231,1053944578930204810),(232,1053944579064422538),(234,500915750973232424705161973518060919259202),(236,1585329197416046624),(239,136351656902713),(244,1053959423410921610),(247,74962330121231250302075057),(271,1441218403963764753),(275,12987016784682498129949),(278,8892294512816187121750),(279,14698496157),(280,544987235649716256),(289,11142662183460540899370),(290,1058466873409224843),(291,2312442300355490579888528234397714),(300,9003105611335123452051),(301,837769598330101906),(302,1089971177462849682),(303,1089973376486105234),(305,2292159901633610199596233245589533),(309,106393515870359594486906912),(319,1094498966950027442),(320,103915124400186),(331,101167352135719),(339,136905372393641),(343,14362820729),(346,1116995522328051832),(355,136351858475160),(356,1441182670238515217),(365,423370803921633306),(379,12323393399826569363535),(380,8929215044004330766538),(383,247606446115881701997610811420),(387,564549020739889268130908872841),(404,14794739153262386675778),(416,1117012562409136157),(417,13318999609771288756258),(429,905311496300560529),(430,14430118089),(438,2028466291749516073564784185065478),(440,12175256455500821782538),(441,7822248250200070234248),(442,599229175598864247485581377675),(450,12322848430735546228806),(452,1058448728716075162),(456,130306826453197),(462,3758489632),(477,842274847292006575),(478,156546505898354161178027518096747805097990),(482,134702725243050),(485,1099003668102447292),(486,282280555275775397087943393307),(490,75264598474123358187970760),(499,423369154452783121),(502,113652751966364216383176756),(503,1058448728715903115),(510,133605831139541),(531,297135835747199956538173702168),(533,119861129715802),(542,896300930676696781011869384751),(553,247616118703174372530829410332),(554,125359158419656),(560,1558295504352665629),(561,12322888959833657434129),(562,1099011912359174291),(563,827014676888993628745944915982),(564,100954456558827667729612847),(565,34760565381070958293868591),(572,194620672491619),(573,194621209395299),(574,1089998668676251814),(576,15705358563),(577,16242229475),(578,1859759),(588,11878727712),(590,8929260079450915225734),(601,102816753819818),(604,569518312461386149184693952646),(607,13208413748962376736809),(608,11142099159290017587238),(609,1089992620221554834),(610,13282196222757367775272),(611,13282196226605859799080),(612,136905372786872),(614,1121530463137374361),(617,136905573867689),(618,1116992773615460380),(619,1080992019110232232),(620,1117020816129196200),(627,33853944681719847509622818),(628,9150643522483464396954),(632,11806461172968749006865),(634,32947139713123221101887532),(635,1639371844329504812),(637,111838847151484507616239714),(641,1099010266178748588),(653,2028404384168196360188290012364806),(660,1099010815867715793),(664,109412029908191688335450154),(676,950361788171845811),(678,1639371844329496620),(679,1675405039931916340),(686,1117027414004367540),(696,136904768422005),(699,136905104359645),(708,1099008064873668765),(709,3473502),(710,14351864145614343323654),(711,73148498426729119146459279),(712,14499438098204019736582),(713,14315123789751604543522),(714,963869287847886934),(715,14942159955973048975366),(716,15089733908562725388294),(717,15089887040847405711394),(718,1896046233139953702),(719,3023169),(720,232760536037143348928926007322),(721,3547451),(722,3383390),(723,481935193277063182),(724,3186959),(727,3514641),(728,3547409),(729,3440734),(730,3186967),(731,1441182120080048145),(732,203417369329699),(733,3514653),(734,14315123789751940145186),(735,14647165183078376472610),(736,614054529363309102598229131288),(737,14794739135668052885538),(738,1085492868750647441),(739,3539038),(740,1441184319908610073),(741,10884029392041627942946),(742,2150183023526277184971203076702218),(743,1630361895557636173),(745,108202661326189092844003375),(746,8634058074443668545626),(747,14429577351),(748,423364206314962958),(749,232756908816962640674497576974),(750,34155991687194967395319822),(751,282280554095039643588122443794),(752,1085497268138287153),(753,3383607),(754,13651113095330943262770),(755,1121529913046163639),(756,1121529913650462902),(757,3547447),(758,136901480038553),(759,3350841),(760,3383611),(761,3416379),(762,12322888959833724805134),(764,13208332681418425950255),(765,136349106233360),(766,80273610948675),(768,93698170950993854387904562),(770,1049431081818857606),(772,3547457),(773,133605428469948),(774,2028448957264014187361744988487686),(775,3252597),(776,14647165200672710262850),(777,8966108527751958323354),(778,14942313105852063088706),(779,15052993570294320398402),(780,1878064824006098994),(781,3318099),(782,1310747),(783,3724368744495445259213762556098501381221564482),(784,12212194965348715659298),(785,279805884750227058823260405774),(787,3481935),(788,3514703),(790,3187027),(791,1035908187906162790),(792,3514711),(793,11585037196439035723823),(794,14905419600110645796898),(795,3416411),(796,3514715),(797,136905305669845),(798,1089951383434608754),(800,487304290122605574901487157182466651111458),(801,1099011914909311159),(802,1080944184179867760),(804,702641815480746012),(805,15503909065),(807,1657386792527921199),(808,136349642858551),(809,3449191),(810,136905506611381),(813,3416427),(814,3481963),(818,1116972981198831736),(821,14764908605),(822,9150675061427435962580),(823,16107307089),(825,3948026603128125538351),(826,3416435),(827,3449203),(828,1089970077414260850),(829,1053922586415644778),(833,136355885244595),(835,3449209),(836,8929066404873044705419),(837,100949254004974105169363023),(838,1026919683100868776),(839,837768498281513018),(840,51681073430560),(841,10537353369),(842,3407966),(843,423369154989801494),(844,1441184320109936669),(845,3506270),(846,2454431560583041301546289728946210),(850,8633923006042299809964),(851,9187573053174482428104),(859,810742502202146832),(867,684627416971264024),(868,8892393620597372199057),(870,102264782405665),(883,8486335540454718029958),(884,16376365229),(898,74962293209714411527602344),(899,1103507267192979656),(901,6715335494645951447094),(903,837749804301860922),(904,1035943925054292115),(906,80273610948686),(908,508958441114034208),(910,981864992377716826),(912,8633918497494601515146),(914,1053958323832209555),(916,62870636635067122243977356),(918,133605831188693),(920,8966135553199758000274),(921,1094478076094898330),(922,1121529911972421813),(927,120409141239978),(928,112443752355270242096283730),(929,134156593365165),(930,70729060353993773749002378),(931,9187541523578440220872),(948,117660227412026),(990,1035926881885814886),(998,111829881547431942942285874),(1009,1639370194860736556),(1010,995415378108162204),(1011,1504246261309063238),(1012,1504264403250921542),(1013,986388934111084678),(1014,15503908999),(1015,14429675667),(1016,84667630059544),(1017,1035930179346415677),(1018,1080949132585992285),(1019,3383599),(1020,51683221176352),(1021,9150643532928488882270),(1022,96218006110347),(1023,2028448957264014187371642338213922),(1024,3481959),(1025,4243233078744483151910),(1026,12282380345),(1027,11745362055),(1028,4464621029226762076208),(1029,11142297321521979711530),(1030,1094478076094898346),(1031,1441214006924009504),(1032,1080983767806247005),(1033,3481903),(1034,1080949679992578107),(1035,11142315338119512449038),(1036,13577348635932917964848),(1037,15200662114419358433312),(1038,1094477525801844870),(1039,1396182408629731366),(1040,9003105606937009922230),(1041,792729753094504583),(1042,2213875027614258954266),(1043,1026919682631098536),(1044,136905506832562),(1045,136905574195401),(1046,102816283861146),(1047,963850593868234838),(1048,3514721),(1049,4169378535258544529440),(1050,3449143),(1051,837755852756664378),(1052,2213825487468333629454),(1053,1876188),(1054,1099010266179010764),(1055,819735405792378934),(1056,1261601),(1057,3800452647788931833870),(1058,3547439),(1059,1117010367546572857),(1060,127005875388591),(1061,1026941125658230984),(1062,136351656370230),(1063,136353804632118),(1064,1876156),(1065,12550668435),(1066,16712097976),(1067,133606032556210),(1068,842270997189091467),(1069,14698373262),(1070,14698602643),(1071,100615112966278),(1072,102814740168794),(1073,11745312907),(1074,12550791307),(1075,136905506963634),(1076,14698152083),(1077,3383631),(1078,2892111),(1079,16712098024),(1080,7315628093),(1081,8486484121853924925523),(1082,8929260079443331440723),(1083,1089973374874959933),(1084,1053928634803109912),(1085,15089945614031377539106),(1086,73146911988722182323912850),(1087,16711983288),(1088,102816686727315),(1089,3481969),(1090,8929066404872709161106),(1091,103366643761291),(1092,136351858475181),(1093,1053962723422060682),(1094,8486484158686758821927),(1095,102816753819802),(1096,133055739748507),(1097,52174511276858908223245567086349860904),(1098,1098998170074448028),(1099,2170465435547780508135207559380998),(1100,842258352066740240),(1101,11142315338119445266446),(1102,1117021357562339383),(1103,9150639005139001606187),(1104,1163297),(1105,1117025764334076084),(1106,100617260753031),(1107,12550561934),(1108,120960977617083),(1109,833262149740863630),(1110,481935743771099215),(1111,10268844167),(1112,16309215379),(1113,8929066404873380405418),(1114,1441218404903419936),(1115,14765433011),(1116,12617424989),(1117,990912328639144083),(1118,11585073225236054728730),(1119,16711590041),(1120,9187573047676253159636),(1121,14764843069),(1122,995415378779332754),(1123,120409074057386),(1124,1117025764669620397),(1125,100616455323795),(1126,1121530462869029036),(1127,968376736504176795),(1128,133605830860978),(1129,131953073455153),(1130,131951059410991),(1131,1094495120404078731),(1132,14698045582),(1133,532370438769445160685260710023),(1134,136351858401432),(1135,32989308665882),(1136,134156727500975),(1137,8892357580804700209309),(1138,16710967353),(1139,833265998635532440),(1140,9187577558973267345608),(1141,1914089222441615402),(1142,8966153550553756844166),(1143,1035928531555958918),(1144,8486326528306452783238),(1145,2028404386284037923462673126735878),(1146,70729023059639624928903226),(1147,1042418959786412277014991396902),(1148,133603213631654),(1149,1094477526070542490),(1150,1085497268139327537),(1151,423388398120861725),(1152,136349912072220),(1153,136354072821850),(1154,981886983817895994),(1155,16309248215),(1156,1053937981860438159),(1157,8154384215269987958920),(1158,1094498968359362743),(1159,423388948615282714),(1160,423370803787333661),(1161,2028466290842674116885172300431366),(1162,136905506963666),(1163,1121498023584800846),(1164,175925887434777),(1165,10537353361),(1166,120407261945998),(1167,1080966725309087856),(1168,1094477525197996179),(1169,1657386792527921231),(1170,73450730007735765633810571),(1171,15839207605),(1173,133605830910133),(1174,8966176068551625236614),(1175,423371354281492506),(1176,1657386792527716399),(1177,136905507045596),(1178,1117025764669882573),(1180,100617193595046),(1181,1121529913046130869),(1182,129207381745837),(1183,12322906976431257542726),(1184,67963555842068352477073370509482319890),(1185,12322934004626561294410),(1186,1310859),(1187,136903963140277),(1188,11806425144171730042905),(1189,981886983818403975),(1190,133603012305043),(1191,12281389107),(1192,136904701190297),(1193,12349530163),(1194,1666466560019808338),(1195,14698127505),(1196,10738606215),(1197,120960977551547),(1198,101167351947411),(1199,8929070911221921120426),(1200,1121530463137489065),(1201,74962330121231250302075052),(1202,1761363),(1203,4169432579003828797472),(1204,1117025764334338260),(1205,103366642786331),(1206,118211594018951),(1207,14430027859),(1208,86321998798990),(1209,11878760480),(1210,125359158263965),(1211,10738679823),(1212,15052993575241854238749),(1213,8965964399367460831366),(1214,1090000867967975594),(1215,136901480013993),(1216,1666466566462398514),(1217,16309215445),(1218,1761351),(1219,73148646149317537614151818),(1221,8929215044004330766411),(1222,522480785271013458),(1224,14430052487),(1225,1089973376687325330),(1226,1089998115900416135),(1227,102816619479187),(1228,16711614645),(1229,423371354281426970),(1230,1445717610041507888),(1231,136904701305001),(1232,1630397080600928354),(1233,104575551798932480008347677),(1234,846779546028163211),(1235,102816485294234),(1236,819754099772031030),(1237,1067432284041068560),(1238,102814673207435),(1239,1058449279075868826),(1240,129757137567861),(1241,120960977551507),(1242,134155184021661),(1243,16376103005),(1244,1094478076094660755),(1245,14765400237),(1246,1121529913046163637),(1247,846779546028318867),(1248,1026941125658214554),(1249,1103514961828012178),(1250,10738704531),(1251,1950085030084952078),(1252,8966135548799832473746),(1253,96217066496033),(1254,127005942538415),(1255,11745312903),(1256,3367548648892260790728930442054176270729756678),(1257,119856968712225),(1258,136354072313943),(1259,828750302903738515),(1260,950362337122140307),(1261,120407261847691),(1262,73148498426729119146459270),(1263,604188189753717385469403299995),(1264,111829918476942290041921591),(1265,423364756406353958),(1266,11437499272096421175334),(1267,100615113023631),(1268,15638126793),(1269,13355925639),(1270,783711007222612102),(1271,14429773959),(1272,1974499),(1273,136905507045564),(1274,8486321992267675230262),(1275,102816485359786),(1276,1914091969341636678),(1278,12765628834750780792858),(1279,1121528264315543731),(1280,73148498570861901959028936),(1281,13355929156955920621615),(1282,2089320948200596116642836349575182),(1283,51680737886233),(1284,828762946549137542),(1285,16644751512),(1286,14362542158),(1287,120407731691654),(1288,128653061865559),(1289,133051108442199),(1291,4464621024277952847904),(1292,102816619282566),(1293,1121514518809747640),(1294,13577650377108824391728),(1295,12322848423038628798478),(1296,131953609809974),(1297,8929061901823173083271),(1298,14094385273),(1299,13208386729564038815782),(1300,108202698242195238399959087),(1301,599232499111769452597506064552),(1303,136905507012792),(1304,8855225365589321138288),(1305,96218006044784),(1306,101167351988371),(1307,297137347494716228791800496162),(1308,73148498426729119146524818),(1309,828762948495360138),(1310,1121523863249158325),(1311,9150675058121249792105),(1312,9150639029324163661929),(1313,9150404814659709632569),(1314,13355924648408021327914),(1315,132505916514461),(1316,13651113095330339184727),(1317,465521978879489530049099808910),(1318,124806650757288),(1319,8412557571359201657000),(1320,13872496542763753201720),(1321,990912328102273181),(1322,133603213639863),(1323,68915671629080378624761991),(1325,9150675047680855924891),(1326,8154424767462272884882),(1327,12349530272),(1328,10403012641),(1329,11437499272096421175318),(1330,1121521114201645228),(1331,102816485359770),(1332,9187577527084074205336),(1333,12322888959833657188366),(1334,2028471243509045904173143140089885),(1335,132505916629165),(1336,98967590600782),(1337,1035927975088218151),(1338,9187564044323275612333),(1339,1089950282311655439),(1340,8633913996085943459883),(1341,133051108499570),(1342,8043483057952845250653),(1343,136351925338170),(1344,9150620988537844391975),(1345,1094503914618151085),(1346,1441214007192444960),(1347,11437247068317056942099),(1349,428),(1350,8080520668986196836500),(1351,7895994656711577985110),(1352,12683968544),(1353,2040037),(1354,73148092724462484783751307),(1355,1099011913835569335),(1356,175929981108249),(1357,891425031574052344718489354278),(1358,413),(1359,12550668445),(1360,127005942538375),(1361,1116992772810154000),(1362,508958438966288416),(1363,10847144907794660253719),(1364,96723215973965194959642656),(1365,1094495670428459155),(1366,96218006110353),(1367,117659489140822),(1368,1914089222441812010),(1369,87971467501707),(1370,4169450600000951541792),(1371,1121529913650503862),(1373,1053962165746786371),(1374,123616354679154344234074141),(1375,1657386792527462417),(1376,2292159898610926742703633380810786),(1377,10537279627),(1378,112443752355270242096021554),(1379,3948026602577765720090),(1380,1121530463808463001),(1381,136905372401833),(1382,136905372278937),(1383,4036587345214876296287292840751223722029154338),(1384,416),(1385,503637843795665278203456558679590902759458),(1386,103911432511520),(1387,981870485908709403),(1388,432),(1389,9187559541273404022956),(1390,16712007737),(1391,4026990624),(1392,32989040082969),(1393,16643711054),(1394,4243233078744483184682),(1395,96725208226775977787916302),(1396,132506923532476),(1397,423388397919535130),(1398,8412557571358463312011),(1399,1103507265045233832),(1400,8707655931444491026493),(1402,126457260597387),(1403,421970241583791948128575766526049615364124),(1404,1121529913650028701),(1405,4464621024276342235168),(1406,100617462104217),(1407,10470162465),(1408,136355147071594),(1409,14698373280),(1410,614091407393544392481599873050),(1412,136353804664890),(1413,8634098644228005576842),(1414,136905506594969),(1415,136355549724784),(1416,13208332681419566997542),(1417,87971266175111),(1419,136351656296505),(1421,7932942225441947918491),(1422,86321931624587),(1423,51681006321693),(1424,129757070459037),(1425,1080962878159519856),(1426,10469621793),(1427,539769061058762446553242501160),(1428,594245071879327059109264850984),(1429,94902890714780953148211239),(1430,1121529914052772009),(1431,1026919682966642856),(1432,108203104088588605979025455),(1433,931005871798913197877985361976),(1434,9150639005135377129515),(1435,8855491099955487432747),(1436,131951596797985),(1437,8855473044873370263623),(1438,16644243534),(1439,106394622792095407073361952),(1440,106394622395774241818247200),(1441,16711606453),(1442,126454038577239),(1443,75264598415575460902961320),(1444,133050571571281),(1445,15053052125885904732185),(1446,131955757875312),(1447,128657222991978),(1448,117660227665978),(1449,117658214400028),(1450,1094475876803018909),(1451,1040432681274458250),(1452,100616052555921),(1453,1116971880478531599),(1454,981870490338172944),(1455,100954161410866409457967121),(1456,8633778846318163615771),(1457,1085497266528452713),(1458,1040432681274572938),(1459,8486484108109022879815),(1460,8486484144393913065499),(1461,842273747645841542),(1463,2170450587824128617949406171578382),(1464,12322934004626561294350),(1465,8486344547653704114310),(1467,102814606057617),(1469,11745304721),(1470,1089987120784138406),(1472,8855144300796162654320),(1473,131953140637777),(1474,6936818045460759527558),(1475,788218455946100879),(1476,10335953035),(1477,8486344547653704040582),(1478,842258351731556380),(1479,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b443cc8790df9 0x1a6c31c84610fe2 0x1fc421e88788fe3 0x8cc19a88f508c2) (w 0x289447784110772 0x1a6c31c82af084a 0x23400086950cb6 0x10f63fd807b0a12)) (q (w 0x15123f8c7110819 0x21e642f82570e22 0x13ea47ac08d055d 0x19dc28287b308ee) (w 0x23d43d885b30ca6 0x13ee21e807b0f6e 0x58c339830d13c5 0x6cc14a82990466))) (q (q (w 0x2b0c35948f5853a 0x23d417783e7112a 0x8cc34187b30ce6 0x1ec1e888ef0a0a) (w 0x4458871d144a 0x14241e8c2af0ed6 0x1ec046843d09f6 0x1640058374811b)) (q (w 0x2e121bac73f170a 0x524390443d934a 0x1afc39486e089f7 0x11dc28287a48d07) (w 0xaac2de862d0132 0x17fc33b83170ac6 0xbbc34885a50b66 0x1e8c38b87a90f3e)))) (q (q (q (w 0x107420c842906ea 0x18b6028812086eb 0x254c29b472985d2 0xbbc18b829d0ac6) (w 0x19dc2d285ff0e52 0xe41b947298b66 0x2d2457684550572 0x1ca422c87c914f6)) (q (w 0xee41f884470ff2 0x1a0a1b9c4450886 0x2bb429b866d0a4a 0x110441d83b9079e) (w 0x149421c840c8a4b 0xc5c10882170ac6 0xbb417782330d22 0x14c02c804d05d2))) (q (q (w 0x16cc2ff867706e6 0x41ba8b8b0b4a 0x142403d808d084a 0x21744ee404d80f6) (w 0x2340268419012a 0x33a026c07b0a12 0xbd416c405986c2 0x1c8446b892486e7)) (q (w 0xdd612a88fb0a0a 0xdd420c89070129 0x1424046804d00f6 0x3b442f404d80f6) (w 0x134074804d011b 0x106424e809486eb 0x1b9c4ae443986ea 0x10e4292c0a10a12))))) (q (q (q (q (w 0xa4221cc04d00f6 0xc5c119829d141e 0x169417a85ff125e 0x3bc070870f0c92) (w 0xdd421c804d01a6 0xa4621c804d01d6 0x2321bac0ef0fd5 0xa44026890d0146)) (q (w 0x2b1c37e408d8902 0x10e611980dd120a 0x23ba341c08d055d 0x120406988790872) (w 0x34c07e844d0002 0xa441e88683009a 0x23603d8509011a 0xa4605080a30a89))) (q (q (w 0x1fec02683750119 0x4bc096869e809b 0xf46420804c811b 0x10e607681291719) (w 0x48c53088f110bd 0x1922026c04d07a2 0x192607083d18252 0x132341c4771489)) (q (w 0x28e2026c07b0a12 0x162c31384690972 0x11a6026874b0cca 0x2dba25cc4b91249) (w 0x227c3cd8b5b0756 0x11a425c85050fb6 0x1ee403d86c1042e 0x2e24026874b0cca)))) (q (q (q (w 0x1ec284804d0cca 0xa5e14e829688d3 0xbbc0d48317040a 0x2c1298b8505da) (w 0x804282889e8973 0x2c12394c74b042e 0x1c0c22680d501fa 0x1de439486c10266)) (q (w 0x171c2ff88450972 0x1ee4420807b0b4a 0x11a409080610236 0x253207ec04d0e96) (w 0x11a407e82570dce 0xe841a8891281fb 0x18a42248a1f00c6 0x1f2c397869b0ff2))) (q (q (w 0xeac02687d50116 0x3f4039879b0d82 0x1ee4234812100c2 0x1cfa031c841009a) (w 0x2e2436040fd8c5a 0x3f41778691042e 0x1ca2234c74b0cca 0x2e243a586c116b6)) (q (w 0x1ec23485c7108a 0x13433280631082 0xef61e383bc88d3 0xf1e03d850908d1) (w 0x171c2ff88450971 0x1d2c09080610b4a 0x4d442e8a0a88d3 0x171c42287290d82)))))) (q (q (q (q (q (w 0x21a4420807b08d2 0xf1c090806100c6 0x21040c44469809a 0x217404a41898016) (w 0x62434d86290bea 0xeac3ea806100c6 0x1e6c09080730d82 0x18e02683c708d2)) (q (w 0x17dc18b894f05ad 0x1c4c941898c0e 0x11a645582ca878f 0x217a16cc1b305b1) (w 0x48422183d900a6 0x22ea25cc375081a 0x3b442c45f787b2 0x1ffa373ca1904aa))) (q (q (w 0x5b440f44f389e6 0x1fae11b881e8e53 0x1502122c0ef0489 0x1fee2b781a311ce) (w 0x57c0ac82c310fd 0x10442eb834a90b3 0x4bc35748798242 0x239e09786b29177)) (q (w 0x27f2478c12f0d75 0x4b436e48f581a6 0x24962eb8078920b 0x24a608d811f01ba) (w 0x4c4494492f8246 0x67c0b685d89253 0x24de2eb811e8bb3 0x19ea080c34b0202)))) (q (q (q (w 0x404208494d80da 0x2a4c474410190f2 0x15ac254853e91d3 0x268c37e44a98812) (w 0x1a5431b819f115a 0x2bd42084953833e 0xcac43cc87901ee 0x141c24083fd08be)) (q (w 0x1b724c4c2cd1162 0x263e45687db084a 0x10cc06986931679 0x111c3c686950c6e) (w 0x111c4c749a3833e 0x253435d498f9206 0x34c1d583470232 0x1f04219847312ea))) (q (q (w 0x1a6c45686371062 0x26960cf84470d2a 0x24a60988b591251 0x128c10982f10d39) (w 0x8c420e83a7062e 0x1d5423982a502da 0x269438d87b90f62 0x20c42238abb066a)) (q (w 0x194c2e386090d36 0x25324fdc19f0b66 0x25d44788119068e 0x22b421987c101a6) (w 0x23ca4a6c19f088e 0x1a403382150426 0x5b42ec89e3050e 0x1ec43aa81b3054a))))) (q (q (q (q (w 0x25343d687b90f66 0x171c31b85eb13f6 0x10444948abb0d2a 0xee44d1898f0262) (w 0x44c48507081a 0x67c45884470a12 0x1e5c09482629253 0x1dec389878d0de2)) (q (w 0x2cfa4c4c19f0f1e 0x254a4d1c69b1062 0x26244a9c40d0772 0x27ec38c87b493f7) (w 0x1bd24fdc19f1312 0x27ec4a98a0f8252 0x254e49484471312 0x26260cf8693167d))) (q (q (w 0x4641a3806d0e29 0x262409188bb0822 0x18dc418843301a6 0x1e444ba86950d36) (w 0x25324c4c19f088e 0x67c34a89a50c6e 0x26244c781310822 0xee44a989291162)) (q (w 0x1b4041494d881a 0x32c38e88e7020e 0xd741b083470ff2 0x25d420883a90262) (w 0x1ebc3c687b51206 0x22c44948953129a 0x32a3d7c19f088e 0xcac3f249038156)))) (q (q (q (w 0xb3445888788fcb 0x24a63d7850b0fca 0x41c444819d0111 0x2d64065850d01a2) (w 0x2cfc33781310072 0x1a6c1d288310a0a 0x67c45884470ff2 0x24a43d7850b0202)) (q (w 0x4062858100820f 0x1b1a34dc2190629 0xd841a381050196 0x24bc56184110236) (w 0x404458812d0246 0x1ebc28681071252 0x15ac25584108203 0x1f9445888790aa2))) (q (q (w 0x12ae08082cd020f 0x2a4c25589e912e9 0x40608085510ad6 0x1bfa255c9651159) (w 0x77c18d47af8252 0x23e44f788ec90f3 0x23b6373885e9113 0x24a635c816d0d51)) (q (w 0x24be12881bf0d19 0xb9a4a6c0e512f5 0x1c82497c2e9125e 0x61447c4953903a) (w 0x262606f869292f7 0xb924c7c1a905d5 0x253440e80e3028e 0x5fc14940e381ca))))))) (q (q (q (q (q (q (w 0x2ca0bfc25514ca 0x37c09042938432 0x269606f89ce929b 0x23da4fdc1c5028d) (w 0xfc420648f7854a 0x1f440b6875e942b 0x1cd40d18a689433 0x12aa516c3f107ee)) (q (w 0x1d9c3b98a39888e 0x19a252cc1010ed6 0x12dc10c852111ee 0x5b428287750752) (w 0x1de43b3850d0002 0x67c080850b0ee2 0x19a60808a590e9a 0x15443f2850511d1))) (q (q (w 0x1b34043877494c3 0xafc25a84cf09de 0x293442a856b124e 0x29844ba8af909a6) (w 0x17a42a8876f088e 0x1d9c52c8669156e 0x67c2d940878202 0x1fe45c1873889a7)) (q (w 0x1e5c59e8b2515f6 0x1f5a334c19f0f36 0x249e15284ab1066 0x111c493850f0001) (w 0x18744fe4a61833e 0x67c22386950c6e 0x1a5409486fc8d2b 0x298653086958246)))) (q (q (q (w 0x29a61d481290ff1 0x2a260cf87030fbe 0x4a4419850f0e79 0xa9453086f50f6a) (w 0x111c33484471512 0x1c643af473d8a0e 0x1d4437581290a0e 0x1cf60cf84470e7a)) (q (w 0x16cc1088b6311ed 0x1e4c5398b250462 0x16ce0cf879b0ea2 0x19c048841d0c19) (w 0x207c14584bd00d2 0x1fdc2f188f70406 0x5b418d85ff0c06 0x248433d44bd854a))) (q (q (w 0x242408a806f00da 0x6940aa890b0112 0x85c29587050d76 0xe4c1be84bd0422) (w 0x1c8c0008397072a 0x1f3c3ed819f0f7e 0x45634a84470956 0x1bc036892109f5)) (q (w 0x55448588991212 0x14ac38286b3034a 0x4a425e8211042e 0x1c6c37a87b90f62) (w 0xdf404381150f5a 0x142400085b31576 0x117c1c983950fca 0x1cf4223848107fa))))) (q (q (q (q (w 0x12ac3ae4115833e 0x16cc08a87550e37 0xe4c22385090002 0x12041fe845f072a) (w 0x1d4208ac19f0e7a 0x2dec35d45b38cd2 0x421282230dba 0x1f5c25b89270166)) (q (w 0x67c25587db0f9e 0x108420e8b268cd3 0x884304831705f6 0x7640598647043a) (w 0x1ec43da84b7054a 0x2ce33486f50f72 0xdf40598695141d 0x16cc24083fd08be))) (q (q (w 0x2ce223873d022a 0x2cc3758a690ebd 0x67c22381150b66 0x203c47b86028167) (w 0x1e4c25b875114e6 0x4563cd8b170f2e 0xd2c01385d71215 0x12f410888d50822)) (q (w 0x1f0c39387850fa2 0x12f608a837d0fbe 0x2d6a2d9c2a51065 0x21141018061007a) (w 0x20cc0ec86510c8e 0x12f410c85b31502 0x12f608a87e5088e 0x1d7c149c4b70525)))) (q (q (q (w 0x45425e87630eb6 0x143422f80010a0a 0x2cc2858447142a 0x5b437544bd833e) (w 0xf425b80610bba 0xea438186fb0d86 0x864094812d15fe 0x14140008b250f5e)) (q (w 0x2cc28584bd0a1a 0x141c3cb403d833e 0x2ce0cf879b15f6 0x1ed43eb896f1159) (w 0x1f7a25ec2a51066 0x141c25e85dd8e32 0x25d41a284470166 0x401e830510a2))) (q (q (w 0x2ce0cf80870a1e 0x1d8c2838a170ebd 0x143c00080b30ea2 0x2bdc18b40b3833e) (w 0x85410985ff0bd6 0x29cc11885a50b8e 0x1e3c389879b162e 0x180435c44bd833e)) (q (w 0x191c30485eb09e2 0xb9c09982331682 0x111c06f89890236 0x67c1528001060a) (w 0x12ac3ed45a58a12 0x425e85a50f72 0x3e408084470a12 0x67c04380b3007a)))))) (q (q (q (q (q (w 0x1ce44c880e28957 0x28e43eb4115822a 0x177422385b30f6a 0x4544c880e30002) (w 0x21444ba84470956 0x2cc01e8087060a 0x1c6c3a840b3833e 0x2ce22380b30eaa)) (q (w 0x24b4274896d1299 0xc1406f82e905ce 0x2ce01e80870166 0x21c0598123153d) (w 0x67c4d1403d807a 0x4560cf890e8167 0x12ae08d8b870241 0x1544284850f11d1))) (q (q (w 0x4e225ec03d0fca 0x46c346814f00de 0x22541818121135a 0x285443389bd13be) (w 0x21c42c855113e2 0x1bc0a744e9807a 0x684042806d0b4b 0x129c5268a2f033a)) (q (w 0x4844d685a4833b 0x67443389df0d1a 0xc0c18088590272 0x15aa0cec551112a) (w 0x6862888551094e 0x6740d089df0235 0x12f412c84e90a22 0x117c1cb83930aa2)))) (q (q (q (w 0x67601e8087145a 0x285443380d91129 0xf42a880870902 0x6865268b4681b3) (w 0x12a41f888950606 0x21540d182bf01b2 0x1544043819d1526 0xc0c46640d9807a)) (q (w 0x21c50a88950602 0xf42a880d90bd2 0x6764f4856a81b3 0xc1442889750aa2) (w 0xf6043803d01b2 0x15ec39988cf1019 0x2032043c9f10c86 0x23b202ac73300aa))) (q (q (w 0x36601e8a5912f6 0x22942bd805510bd 0x36424085110c86 0xf452c808704aa) (w 0xa4c3ba40879162 0x142c09487710a0a 0x21c223850d0002 0x40437687790ece)) (q (w 0x264402640d9833e 0xf406c89750a16 0x4043bc876f010e 0x143444440d9833e) (w 0xf406c80870a16 0x25d206cc107010f 0x21c2a880d9033a 0x293206cc1010ede))))) (q (q (q (q (w 0x154180830302fe 0xf6c2f3897b0296 0xa5202ac551152e 0x1542408a8314ca) (w 0x21c06c85e704aa 0x2854500403d807a 0x10d202ac03d081a 0x67c2194087833e)) (q (w 0x4060cf843081b3 0x101a083c19f08e5 0x67c21b417f833e 0xa4e0cf839e833b) (w 0xe8a1cbc19f0741 0x67c34b439f833e 0xe8e0cf858a8743 0xb6a203c19f1281))) (q (q (w 0x67c1c242db833e 0xbde0cf82f6870b 0x2218c19f0c3d 0x67c4014001833e) (w 0x10d60cf898c8867 0x244221bc19f140d 0x67c3fc4473833e 0x12f60cf85da8953)) (q (w 0x8c2274c19f0b41 0x67c3394231833e 0x16860cf86908b17 0x2b922d2c19f11fd) (w 0x67c4f145b3833e 0x176e0cf88428b8f 0x2baa2eec19f1409 0x67c4cd4601833e)))) (q (q (q (w 0x187e0cf8b1e8c07 0x2a92321c19f15f5 0x67c05b4669833e 0x19ce0cf8a1e816f) (w 0xf9a026c19f0099 0x67c03d43e7833e 0x1a460cf880880f7 0x18a131c19f04c5)) (q (w 0x18e45454063833e 0x1a560168298833f 0x1e92274c0d509d1 0x2a6a233c36b08ce) (w 0x78c51b469782c6 0x185a37ac5210a3e 0xe5a38cc41f0846 0x6cc25e471b866a))) (q (q (w 0xe2c28f44bd86d6 0xebc31f8667020e 0x15bc26787068e7b 0x74c33c47078ae6) (w 0xe9c22581068ff3 0x202622385869007 0x7fa26bc9e909ad 0x21b4083418d831a)) (q (w 0x210e06f891a901b 0x5da444c193146d 0x21145734177831a 0x66c14c418d8c12) (w 0xaf4208857306be 0x46c06d863c9133 0x233e58e88af119b 0x53414f82f10629)))))))) (q (q (q (q (q (q (q (w 0x5ac0d581b10b2e 0x2114101820102ca 0x1b431e48ed8c12 0x233c35f48ff80de) (w 0x1b840948701025e 0xfba467c123025a 0xea43cc43ef81da 0x242e0d982da9213)) (q (w 0xa62131c12904c5 0x21b4339490f9636 0x452339c3ab020e 0x26844af486d8786) (w 0x15bc13c85829223 0x7c404449218ab6 0x251c2ca408983d6 0xe3c1bc4927812a))) (q (q (w 0xb0415f8826871f 0x12ce259895e857f 0x2d82496c23f0ee9 0x1d8a4a0c7b30c66) (w 0xf7a4a3c6e30176 0x166a4a6c5591402 0x15dc295496d8436 0x25be4b285368aef)) (q (w 0x482294c5290ae9 0x1c03c88ef0142 0x3b457648ef8016 0x26361e180d892f7) (w 0xf9a4cdc3c302fd 0x35416c412b8256 0x26861778ade85b3 0x1b4437881250e86)))) (q (q (q (w 0x133c14e82bd0b12 0x29c4280856b0ade 0x171a4d1c2a71686 0xe0c273821502ce) (w 0x196c0d98a0309ca 0x142439c416795a2 0x14d411c8167135b 0x19dc282879508ee)) (q (w 0x74c389851309a6 0x8cc2b4829482cf 0x8ac2e285350aee 0x4ac26986af0cee) (w 0x1e44282879508ee 0x142439c85010b0a 0x1e640b387670606 0x268c2a385590aa2))) (q (q (w 0xa9c5a18a710f26 0x194c34b82988257 0x14143ca847709a6 0xab4154859b0cb2) (w 0x144c2af812b053a 0x74c3c987130f1e 0x29c44d185510f32 0x4ae28382a71686)) (q (w 0x134c32981730941 0x14143ca879908ee 0x1b4415e8573096a 0x268c2a887930256) (w 0x103c3c5412b8a0e 0x127c1d08335080a 0x15ac2b784b5053a 0x151c1dc84d30ca6))))) (q (q (q (q (w 0x1e4c11f85350a76 0x4ac3a884d30cee 0x15e448841678a0e 0x23f42d0440f89de) (w 0x15c59284d1071a 0xc0c1828a71087e 0x196c207858505de 0x59c3b384db15a2)) (q (w 0x151c21a83b90ab6 0x10ca1c6c7990256 0x104439c833514e6 0x1e2c3cc87930a12) (w 0x10d41c6878d0786 0x4ac3cc85070a8e 0x6c022851a871b 0x176427281ff0866))) (q (q (w 0x257c39c81a914e6 0x8dc1c6857b0a12 0x151c2ad85350482 0x1e4c389877b0f1e) (w 0x2b4432d84d30cee 0x4ac3a883a31026 0x1e640b387670a0e 0x128453989ac82cf)) (q (w 0x1e4c0b3856b096a 0x141c09584d30ca6 0x1d0c181825a82cf 0x150445f8917014a) (w 0x21542a887fb0a7e 0x11dc0b3412b8256 0x136c240812b0f32 0x1e52095c5070f26)))) (q (q (q (w 0x259a095c12b0a0a 0x220c1d141678432 0xe36111851e84b7 0xe8c1ce88831031) (w 0x146e0cd8572881f 0xe722b4c63102fd 0x119c14945778432 0x15e630c8ad088cf)) (q (w 0x22bc5618b77105d 0x186647583a28af7 0xfa086c0ab0219 0x9e451e457b8af6) (w 0x13bc18189f28d2f 0x1ce44ce831a8e73 0x15bc2ca84b5053a 0x1ce605c81a30ad6))) (q (q (w 0x140a3fdc65d0745 0x11fc2a9815b0a26 0xfc180803f137a 0x8642a8873888ff) (w 0x143c23f803f0e76 0x143c321873a88ff 0x11fc3d587530172 0x154e10c843688ff)) (q (w 0x9aa39ccb4b020d 0x2a7431f8a9f1606 0x1f2135c03f0172 0x1e2c2d880fb00ca) (w 0xecc56c86690952 0x4c409a86f30d62 0x86405c85530da6 0x1f63a9826b0e76)))))) (q (q (q (q (q (w 0x41a07dc0a504b9 0x111c254426b8766 0x99404882468aa7 0x17ac18b82870516) (w 0x2b64110821d0c12 0x1e7c14e8247873a 0xb343a980b90e2e 0xb341234819807e)) (q (w 0x91e3cf87170172 0x20641238855108d 0x91e01f87530f52 0x249c21989510f45) (w 0x161433183030fc6 0x148427781e110f6 0x109c1ac83511246 0x113c228878b0752))) (q (q (w 0x1c5c3cf803f088e 0x199c14f82a50efa 0xa8c3698247153a 0x1e2a227c8470ea6) (w 0x18fc05c844f03b2 0x2afa227c6f3153a 0x88c18c82ff03c6 0x113c07c857b0d62)) (q (w 0x1b4c54e85ff0cce 0x1e7c15182a1053e 0xb343a980b90e2e 0x9942ce444f807e) (w 0x77411082ff09a6 0x2a742ff83170636 0x2e438b879f01f2 0xefc30a459d859a)))) (q (q (q (w 0x180408380d90762 0x1e745688637089a 0x8cc17380d301e2 0x5342698835050e) (w 0xbbc0ee82fb0442 0x17fc31f83170636 0x2e43be87170f3e 0x91c227859d0de6)) (q (w 0x91e54e803f0ea6 0x1ea43d184771589 0xc042ca885512a2 0x21ec36986810606) (w 0xa8c152829f050a 0xc5c18c829d108e 0x1c5c3cf803f05de 0x17fc12387530172))) (q (q (w 0x1792227c4d30cee 0x254428187a30a8e 0x1ea22cec4db02aa 0x145c0834601951e) (w 0x16141428447073a 0x13842ca84ef0b3a 0x2e44af81a9037e 0x91c03e85130ea6)) (q (w 0x134c33b83a30cba 0x2b6a123c7a9007e 0x1804123451782b6 0x144c26d851700fa) (w 0xf8421d892e848f 0x14fc31d82c108ca 0x21540ba85510902 0x144c3d0824708fe))))) (q (q (q (q (w 0x91e01f84db00fa 0x18544bc83af0951 0x108417d814d0b36 0xc5c110821d083a) (w 0x1e7c3d588470462 0x1d4c05c877d0e2e 0x1ce421189788583 0x88410e82fb0b36)) (q (w 0x1b4c1518437062e 0x1c5c3cf82c1048e 0x17fc3a980b90efa 0x2ab2123c44f0c7e) (w 0x1bcc06f82c18266 0x91e01f807d048e 0x88c1d98a1d04d5 0x18fc05c82470d62))) (q (q (w 0x91e54e844f0cce 0x1f4123850d0f49 0xc041e2858080fb 0xebe1428a9a848f) (w 0x2aba1e2c6291515 0x3fc294444f80fa 0x25e207fc5590b06 0xc5c2bd86f3157a)) (q (w 0x1eac4238a0b0842 0x1e7c10a821301fe 0x1cec05c877d0e2e 0x1f43d387a10b8a) (w 0x3fc3d54465888e 0x17fc3a984650462 0x111c3d085c5153a 0x2e403e87a70952)))) (q (q (q (w 0x134a07fc44f074a 0x1e9459884658ca6 0x91c116447f8f52 0x7fc03281a90d62) (w 0x1e2c10885270bb6 0x8b628387a302da 0xe643ce855312b5 0x13bc26f836506d6)) (q (w 0x2e401f822d0a56 0x1e9421984770f16 0x11fc25a87a902da 0x1d4c39d85070f46) (w 0xe8c32e8ad9108a 0x113c03e87a70a0a 0x19410b8202845b 0x211411680ff0d62))) (q (q (w 0x1e8c3c5816d15b2 0x1f43d387530a0e 0x186207fc44f0e76 0x2cb4423422d86d6) (w 0x3fc03e87a7053a 0xa1c2f58ad8848f 0xfc3a986a50466 0x5b42ca82471342)) (q (w 0x14144f887a31256 0x2e4227873b0a0e 0x3fc03e87a70ea6 0xa4452e4247807e) (w 0x14aa1ccc2e70a8a 0x1ac425a844f8b8a 0xc6c16485670422 0xa1c2f185ff0d0a))))))) (q (q (q (q (q (q (w 0x1e8c0b683990466 0x1eac423850713e2 0x16142a385550e76 0x14043a1850913e6) (w 0x1d4c05c82470606 0x3fc03e87a70f42 0x28c1f0403f807e 0x1a9203ec3f10876)) (q (w 0x56c28289f104fe 0xdac0ce40ff84a2 0x1d443ae82478786 0x204c1d1427f8eaa) (w 0x105420b86168733 0xfc61e2868a87c3 0x46a23fc12708e5 0x143c03d4527818a))) (q (q (w 0x60448f843c8a53 0xc041818b22887b 0xa640bcc179087a 0x22ac4cb8a30887b) (w 0x258c16e886502f2 0x10f412487c5149e 0xb760bc88f90a1a 0x6fc18181ef1045)) (q (w 0x5e447c850d05ba 0x219412986450492 0xe74108882283df 0xb740918a3285bb) (w 0xaec59181bf053a 0x1914124843d03de 0xa6c0bc886504a6 0x1fec272417982f2)))) (q (q (q (w 0x926152877883df 0xb761f781c910f9 0xb6a21ec52d1191 0x8640ff453f847e) (w 0xc8c26f878283ff 0x167c4984553863e 0x3cc392888a8af7 0x15ec54245958016)) (q (w 0x4de09b835a8af7 0xd6e18280df05d1 0x221a114c2290fb9 0x1f343c5459d8392) (w 0x1e343cc87950f26 0x178e20d869e8b3f 0x1eca300c3391335 0x1bf230cc7b70bca))) (q (q (w 0xf0c30c45e58bca 0xfcc1f246198a6e 0x1b4e1268afc8d17 0x209a1abc3571111) (w 0x66a38bc197111e 0xb447c419b895e 0x1c5c5268856895f 0x65c12a88fb03ce)) (q (w 0xa5414d873304f2 0x56c45941e784aa 0x1cce22b89348e2f 0xf2a079c0f30e89) (w 0x1aea1e5c32d0ab2 0x86410b87d7089e 0x3ce00580f2889f 0xa6239cc0f1139d))))) (q (q (q (q (w 0x3fa39dc17d0576 0x1c5b940ff8a12 0x1d4e06d891a8e87 0x1b9a1e5c3310795) (w 0x1c29246e7800a 0x1d1600587448a4b 0x5ea294c5090a51 0x3b407e417b90a2)) (q (w 0xef619083bc81fb 0x113a16ec00b05b9 0x157c026444f8422 0x14962838524809b) (w 0x2a523d0c90f14bd 0x1f0422747fb81ea 0x20662a8894c889f 0x2932411c0e10d25))) (q (q (w 0x1282423c3030602 0xf42bf48578912 0x21f624a84930f92 0x119c1cb8b670f39) (w 0x66e1af819a88cf 0x21d21afc0650d79 0x18662bc86750c32 0x24e2071c30501c5)) (q (w 0x7cc3464195832a 0x21d643381751266 0x1d32443c223081d 0xa943ef42498492) (w 0x7cc499488f8ebe 0x155c4da48b382ea 0x232609989588aaf 0x53443d82ad0635)))) (q (q (q (w 0x23ae21386150c2e 0x130e22184c30889 0x1dd247dcb3b0f2d 0xd8c06748fd8752) (w 0xc409a80ca86c7 0xe0418f8430921f 0x28441444318fce 0x234c2d048298146)) (q (w 0x2a61aa80a89223 0x1f6a311c4b70c45 0xe7a45ac75d116a 0xa4a48bc3a30c4e) (w 0x15440d1491b86d6 0x249e17a86f08347 0x180a497c1b30f29 0x19ac4f049358366))) (q (q (w 0x17ce33a85f3117a 0x682335c2a30da9 0xeb41c649398346 0x253610c851e871b) (w 0xf0c436896b0af1 0x86010849e92c7 0x1b0224fc2bd1541 0x4cc3604967825e)) (q (w 0x13042c9496b8e06 0x130614f82a10b7a 0x266e0d880670bb1 0x137a4cec0bd150d) (w 0x13d226fc37f070e 0x9e40d044f586b2 0x5d442a81a31526 0x116e22d860a84f3)))))) (q (q (q (q (q (w 0x1b0a305c8210add 0x268e09688218252 0x26b63b984770ee1 0x202a4dac9f50eb9) (w 0x22cc13c49bd8366 0x11c19e860c84f3 0xd3c1e483bf148a 0x11dc4fe839f09be)) (q (w 0x189c1b5891b115a 0x2a2c31c83a30cba 0x6960d28604867b 0xdc212dc25b0a41) (w 0x122c1c181e30c42 0x1f1c524879e869f 0xdc624684870f5a 0xa621dfc61915a1))) (q (q (w 0x1c51143c9856e 0xc5c1088af08c0b 0x1ba4185460d8636 0x28c0f346198b06) (w 0x188612a890d0e62 0x14aa0c3c1870821 0x103a1cac393072a 0x36c332440f8432)) (q (w 0x88c35d473181ba 0x243623086fc8f3f 0x14a20d2c1a50ae9 0x15d6039820f0302) (w 0x137409189770525 0xeb4111838d0b42 0x277e1d186271106 0x48c09a865115bd)))) (q (q (q (w 0x1e6c4ef86c1155a 0x15d43b185090fbe 0x48c2d045758352 0x1cc2ba8211022e) (w 0xb4406987db0d82 0x168208bc89f0ef2 0x14243ef4575825e 0x227c08b85750446)) (q (w 0x18f208bc77905a2 0xe6410042d181da 0x22bc168811c8aeb 0x14aa168c85311fe) (w 0x8e0f981f10046 0x12a20f8c8690c79 0x7ce370812d1212 0x26642cd84d10ff1))) (q (q (w 0xa7415682a90ae6 0x44a3fcc7c70e56 0xcac058837b00b6 0x116447185f714a6) (w 0x98417d870101ce 0xe7417786350796 0x1c6430a87f915be 0x107c21183a70a0a)) (q (w 0x1e1c39587990952 0x4b43a487c90f8e 0x7cc3ee87e10dc2 0x106c3d4405b94f6) (w 0xc6a02dc6e100b6 0x1c6430a86350ff2 0x1d243e387870e56 0x108c20f87e1025a))))) (q (q (q (q (w 0xdfc1c384e28163 0x14143ec81b30162 0x12a432e85ff0b92 0x16c3bb83a3153a) (w 0x4b43a481f30fba 0x1dda02dca7b0dc2 0x138c0d481b306b6 0xe04228838b0e02)) (q (w 0xa4c1b2895a8163 0x216a073ca8b0c52 0x39e3cc80e700c2 0x172431a847308a5) (w 0x2c430a80e70eee 0x1cac20f842308da 0x1b8409687c70f0e 0x182402d84470852))) (q (q (w 0x1f641d1865d15b2 0x1e62058c5050e92 0xe8c44188711262 0x2c43ee86690e92) (w 0x16c370812d0e92 0x1e640fc822c80b7 0x85417f8265050e 0x17ac21b8adf0426)) (q (w 0x13bc27c87d915b2 0x1cac16683050b0a 0x113438084470f8e 0x1d2415185770fba) (w 0x166c38c40b1825a 0x84c10a82f101cf 0xa8c096843715be 0x1cac22580b10eee)))) (q (q (q (w 0x2c63a487c70f0e 0x166c0b68265050d 0x85428386170fa6 0x108c41a83a70426) (w 0x12a421b8adf083e 0x1f1c3c3872b09a6 0x1d2415185770fba 0x1f82089c6e1025a)) (q (w 0x15dc3ee8a7b0256 0x44c09687490546 0x16c37087b70162 0x75c0b981fe8163) (w 0x204c2ff873d11d6 0xe8c54e829d0552 0x1cac10c85770cd2 0x4b43a487c70f0e))) (q (q (w 0x44e2128423083e 0x4ae2808a750a55 0x17142548559136d 0x844177812b074a) (w 0xaec18d89190cf2 0x4b43e4829d056e 0xf320b9ca9d0bfe 0x27f420f8a130846)) (q (w 0x141422387d9115a 0x1f1c33c85010b0a 0x2a2c41888030c72 0x16c3db8799025a) (w 0xa9c3f041f38dc2 0x9845a181f284c3 0x1d8453d87e105de 0xaa407341f38162))))))))) (q (q (q (q (q (q (q (q (w 0x84c10a81f3062e 0x17fc3e387870e56 0x2a2c4188803153a 0x1edc370812d0e92) (w 0x90a073c79900b6 0x1c620f9c74903ae 0x90e54588311006 0x1d2410981f30b41)) (q (w 0xc6a0f9c3a31026 0x1cac2cd82a901ce 0x1f1c1218a9d0bfe 0x1edc0b981f30f0e) (w 0x1d843cc8a7b0fc2 0x1b84096805b0162 0x854156839c80b7 0x1f74509811281cf))) (q (q (w 0x2c43b080e700b6 0x16e370812d0e92 0x2a2c06385af00fd 0xeac10b812d07ce) (w 0x1e6435f874900ca 0xa4a02dc6e100b6 0x11041b28447101a 0x64c27940b1888a)) (q (w 0x220c12d894d06b2 0x2b0c46641138746 0x5ce02d88af026a 0x4d445789db03e1) (w 0x85c23f41f180b6 0x1c0416c877683e7 0x4d40b985a305a2 0x141435f87d915b2)))) (q (q (q (w 0x1f743db805b042e 0x16843a488cf0cd2 0x85c2d04261919e 0x9840f886bf0553) (w 0x13d2130c8cf0e92 0x253429083eb03c6 0x85c323867104d6 0x15cc3f042ad8766)) (q (w 0x1824164829d0aca 0x136c28287dd055a 0x1d24467878704c2 0xab625a81f10d7e) (w 0xb6622388c304c1 0x1f741d982ad04b5 0x7c435f82170a0a 0xfac08942ad8e92))) (q (q (w 0x85c1d9873d04d6 0x44e54e863f07ce 0x161427f870700ad 0x9ae34a841080af) (w 0x1d843d48507009a 0x15c3f082310832 0xbbc3e484a9088e 0x44c3ee829d042e)) (q (w 0x1f6413083e704d2 0x233c0f886bf055a 0x1cac3c387c70e92 0x21da02bc1f11692) (w 0x16c09a817305a2 0x29dc48d405b84c2 0x16c3db87991692 0x15c3a48a8b0c52))))) (q (q (q (q (w 0xb644a640578fb2 0xecc54e84a90cce 0x1afc02b85050fba 0x15e3a488cf00b6) (w 0x3743fe405b8a1a 0x4c440388cd0227 0x142402b417380ae 0x247412187b683e3)) (q (w 0x21ec35f813300e6 0x1cac151839d0446 0x21dc02b87c70f0e 0x5cc3704261859a) (w 0x7c43ee887704c2 0x2d62130c2cd0f32 0x1afc2ef81330116 0x9943e382230442))) (q (q (w 0x20141ce408b8ec2 0x1d8417988770116 0xb343ee826504c2 0xb6c30181f10466) (w 0x98614e839c8117 0x24fa156c1290b49 0x284c3d48799130a 0x1c0402d87d902e6)) (q (w 0x12a41d18627089a 0x6a4107405b919e 0x1ddc31e808b005a 0x233c02b895b01de) (w 0x1844d9844301a6 0xcd43f4839706ca 0x12a422383a30c4e 0x104402d87b7119e)))) (q (q (q (w 0x250a045c7990f52 0x1e6404583ff1316 0x15c28787d30c76 0x12a422383a30c4e) (w 0x16c3db8513119e 0x10fc1e7866c8117 0x5ce27787c906ca 0x248c0b989850fd1)) (q (w 0x189c54e8667147e 0x1edc25484470746 0x1f8420c87a900b6 0x22c02b850f119e) (w 0x7c43ee405b8f32 0xb4026405b80b6 0xa7420889cd0532 0x15c118839d0ec2))) (q (q (w 0x10643d4805b0422 0x19e2045c7e1119e 0x13bc2ad851f0452 0x15c2c289bb0b06) (w 0x16841778211088e 0x12a402d82110116 0x16e54e8667119e 0x15c28489090fb9)) (q (w 0x9bc3ff405780b6 0x159c0ee8355083a 0x17fc2698687062e 0xf0429d405b953a) (w 0x19842c686110476 0x145427b84e70cbe 0x11400d81e10322 0x289c10285c706a6)))))) (q (q (q (q (q (w 0xe8c4008ad9108a 0x7bc1c18ad10cea 0xf1449f408b88ee 0x5be277816e82e7) (w 0x105c238836d0fcd 0x18c4314833902fe 0x100406c41f19516 0xcec1cb40d988de)) (q (w 0x11bc080891300d2 0x8a620b8471082a 0x8a40bf808f01b1 0x1a40f840d98672) (w 0x36423884010bea 0x2a2c31486310c72 0x5fe039811e81b3 0x36c363812312b1))) (q (q (w 0x234410884101ba 0x8a62f4805683e3 0xea11dc62b072d 0x102c0678059004e) (w 0x16624a8aee8077 0x365388a450019 0x228a137c54500ad 0xf0c08042d18a5a)) (q (w 0xb6e47982d485b3 0x24ca19dc4470be5 0x19bc2fa436d807a 0xf0627789b086ff) (w 0xf363ed85a70f71 0xbb443289cf1039 0x1f3420687aa879f 0x1f544e78665014a)))) (q (q (q (w 0x134c33b83cf00ae 0x222c3dc440b8466 0x199405287db0816 0x1a22205c50d139e) (w 0xf3c20589cf0a52 0x71c28783cf85da 0xad603b82b4838f 0x29446341c7838e)) (q (w 0xeac1e6440b9116 0xad4030820d0816 0x1dc33281c70f36 0x71e03986c100ea) (w 0x15a15ac44711e9 0x2ec0f843cd9162 0x102e52087d68177 0x1146494806514e5))) (q (q (w 0x15a1afc35f0f2d 0x14b412f43d787ae 0x936126805684bf 0x15a128c25100ad) (w 0x150c02b44538a82 0x11fe296855c88e3 0x972279c81d00ad 0x14b41f2425d8a5a)) (q (w 0x13d62a8805687cb 0xf7a27fc55500ad 0x14b41f143df8a5a 0xf761ee805687c7) (w 0x15a1edc3db00ad 0x95402b45158a7a 0x95e12b805684ab 0x15a241c52d0905))))) (q (q (q (q (w 0x23e402b45299266 0x150629689688a7b 0x15a1fec3fd00ad 0x14b44ca45438e5a) (w 0xbe629682f88a8b 0x15a1eac3d500ad 0x195402b40038006 0x155630980568aa3)) (q (w 0x264a2adc52d13b9 0x179c02b455d8a5a 0x169629686888acb 0x22422c7c52d0b1d) (w 0x26e402b45a78a5a 0x179e43380568bbf 0x15a2f4c8e100ad 0x295402b45f3920e))) (q (q (w 0x17de4f980568beb 0x296a308c8d100ad 0x28bc02b46138a5a 0x191e39a80568c7b) (w 0x15a32ac9c900ad 0x1a9c02b465f91ae 0x19c649580568cdb 0x25f212cc25900ad)) (q (w 0x5d402b46798a5a 0x1a1e42a805682eb 0x15a344c93b00ad 0x14b44af46959556) (w 0x1afe2968a2a8d4f 0x1fea363cb5500ad 0x14b439946e18a5a 0x1c1e2968b7c8e03)))) (q (q (q (w 0x15a24ec52d0939 0xa4402b46e78dce 0xf601e80568523 0x15a38ccaf900ad) (w 0x23dc02b472b9506 0x1cce4a980568e5b 0x11f21e3c52d078d 0x14b44c3447d8a5a)) (q (w 0x12ce29684b28e6b 0x15a3a4c8c100ad 0x21bc02b4761922a 0x1e1e29689c28eef) (w 0xb7207fc0ff00ad 0x14b42cf42dd8a5a 0x79e0f380568b3f 0x1a2a3ccc52d1109))) (q (q (w 0x12bc02b468b8a5a 0x1c5e2968716895f 0x15a261c52d0985 0x20a402b47a99166) (w 0x38e07180568f6f 0x15a0d0c1a100ad 0x155c02b47c79272 0x1f2643a80568aaf)) (q (w 0x15a0d1c1a300ad 0x14b41df445b88b6 0xdc62968370877f 0x15a302c52d0c09) (w 0x260c02b427984f2 0x3ee29680fa8fa7 0x15a296c60b00ad 0xdb402b460b8c42))))))) (q (q (q (q (q (q (w 0x1886586805686db 0x202a02bc6d300ad 0x195c0a684c503b6 0x14841c583590c2a) (w 0x1cbc4418813129a 0xe2e10c87cb0f12 0x146a262c8150ee9 0x146e14781830a12)) (q (w 0xa3c256c4ad0ae5 0x33c0cc851b0d7e 0xa3c1258257013a 0x2741b1419984a6) (w 0x2d0c2b9825f0332 0xbd456f409d857a 0x24fc11186b28333 0x18ec01788e88497))) (q (q (w 0x273c07880071322 0xbe206850f0a12 0xa74599824b0739 0x20442088027019e) (w 0x1a1433785470136 0x9e5458629153a 0xb7c19783e50bd1 0x14342848583107a)) (q (w 0x2c5c528879a8497 0x104419a80270f26 0x1c12585471022 0x143c54e86850a12) (w 0x12a420684470a1a 0x92a013c5090cde 0x14f420685a70d16 0x1c0178139004e)))) (q (q (q (w 0x1dc08f8123134a 0x9e4f789cf01e2 0x229413882e308d1 0x1264107402f8532) (w 0x10341f286708497 0x1442881e90012 0xcc0d341e9800e 0x8240df82e103d2)) (q (w 0xbc16381df0496 0x142424281230396 0x273c078850d0a1e 0x47c0138b7b13de) (w 0x2064206402f80ee 0x179c345840c8067 0x6fc17080070a06 0x72e2868509090a))) (q (q (w 0x89426b86970011 0x72c10782e500e2 0x143c28489cf01e2 0xbc03b885913de) (w 0x15b20e5c02716f6 0x135c02c80090776 0xb8c1078071044a 0x14244e788590396)) (q (w 0x9c5bd89ef0a1e 0x92a013c02f00ee 0xa64452829d05c6 0x48c4e789ef004e) (w 0x1c0a013c077023e 0x27ec174402f8682 0x67c0ce40598bbe 0xdac069826f0772))))) (q (q (q (q (w 0x143433d88610e2a 0x3b401381490296 0x3c424e407181d2 0x143c01380e900e2) (w 0x72e1eb888a80e3 0x9e01380710381 0x48410689d90819 0x20fa013c071004e)) (q (w 0x2194013407190be 0x7061d28106804f 0x5164e788630289 0x7a61d184771561) (w 0x8263ae822d0ea1 0x83e37e84330df5 0x8963b984330ee1 0x1472116c4610e05))) (q (q (w 0x1d32125c51f06ae 0x95e3b987711662 0x7c2147c3b11581 0x19f456242c7825a) (w 0xd0611f890a85c7 0x2a2c31c84210371 0xd8e286800086af 0x1d021d8c12915bd)) (q (w 0x4b436543bb8772 0x4dc055883e88d3 0x12663ac89751566 0x12645898105026d) (w 0x4bc354875912ea 0x48c23481290dd6 0x314086883e820b 0x474040806d00de)))) (q (q (q (w 0x20445780c48103 0x314081890e8103 0x20604080830232 0x206040806f0a4d) (w 0x31408880ad1351 0x48c0408031006e 0x4a43754031820a 0x1aa2018c4690062)) (q (w 0x332018c031025e 0x45c16a408187f2 0xc642db8abc8107 0x1cbc38186c107c2) (w 0x17fc20c87890f96 0x1de2056caff153a 0x106438184730e7e 0x8ac59781eb15fe))) (q (q (w 0x5740aa815b0422 0x85c2ee410388b2 0x1e6c3608b5b0756 0x12d42328a28820b) (w 0x1e6c08283b70a56 0xa0c01f874b0faa 0x106428085070a12 0x1154141803f0206)) (q (w 0x1102081c5f302ba 0xfa082c6550522 0x47614181178832 0xc5c26080690b19) (w 0x226c4cd899d0252 0x1e6c3ea8a810ef2 0x1f2c39787030fb6 0x211430482830f12)))))) (q (q (q (q (q (w 0xfc08e8ad90bd6 0xf5c14185090002 0x291c28289f1020a 0x16141418a6f05de) (w 0x40e28385010206 0x13d422b882b0e8d 0x14040ae81030f52 0x15cc14e860c8207)) (q (w 0xe942958b2f03da 0x5740aa815b0952 0x41656c8609099e 0x14040ae844708aa) (w 0x7b61db86c8826f 0x133c0f68aff026d 0x1164280815d08aa 0x34c1dc89c0826f))) (q (q (w 0x95c11f80b70a6e 0x12d426785090002 0x194c2a3815d0506 0x141c28284d30cee) (w 0x14042c282ef0dd2 0xa46081813714de 0x8fc18c858b089d 0xedc15486aa876f)) (q (w 0x17142848aff0002 0x2b6430482910a56 0xbbc0f585590a0a 0x16145238a6f0dd2) (w 0x40c280815d026e 0x1bb412483b0826f 0x227c39487ce8523 0xa4411f82d50b16)))) (q (q (q (w 0x456c85eb0b46 0xbbc14185090a0a 0x4dc21e83090606 0x2c22081c5070206) (w 0x33209bc3a1047e 0x554141815b058a 0x1f92148c1231416 0x140421e85410612)) (q (w 0xcb608182a9865a 0x2bfc1da822b0e09 0x56c23f83330b12 0xec6280815d02aa) (w 0x15e21dbc1290e05 0x4dc3b48401047e 0xec41fd8589076e 0xfc2808291065a))) (q (q (w 0x10641db41378506 0xa0c01f85010b12 0x40c15481370a8e 0xa46184843c826f) (w 0xaa60ad830305a1 0x259a09bc501026e 0x2a7c0e8411d823a 0xb4602e81f51586)) (q (w 0x117c3f283b50e09 0x140428482d0865b 0x8ac196822b0a0a 0x40c2c2858109fe) (w 0x4dc08e81550a02 0xe4382411d8246 0x7ac0aa80230112 0x15fc04089a28047))))) (q (q (q (q (w 0x2bfc01185c509fe 0x4dc08e8309058a 0x5740aa815b0506 0x103201cc1230a02) (w 0x171409180cd07ea 0x57457f80231346 0xb1418481230a02 0x8e141815502b6)) (q (w 0x140421e803d0b09 0x40c01c80230103 0xe609189448047 0x542044c0dd0235) (w 0xa941db40398072 0x7440fa805d023b 0x14041158b7b0a0a 0x8c32888530016))) (q (q (w 0x275c57f405d8246 0x8c328829d00ba 0x10644b3405d8246 0xa0c0818081007e) (w 0x194402e8039115e 0xc2408e40398046 0x1bb2011c0390046 0x36437d40398252)) (q (w 0x283c09486e50dee 0xa0c1b6803f00bb 0x162c4a04081964a 0x20411f80b70a0a) (w 0x456c85a30072 0xbbc08185010a12 0x8c18183090a0e 0x161415a811a8103)))) (q (q (q (w 0x18dc09189d3120a 0x15401f40d995a2 0x2c9414187e500ba 0x3645bd80010b0a) (w 0x2bfc2828b250a0e 0x15628081030102 0x291a02ec4cf03d9 0x14040ae805d12ea)) (q (w 0x366206803e80bb 0x151c2bc83b90786 0x4bc355823f0b02 0x2a7c28085f70506) (w 0x20402e88e70246 0x8e011810300aa 0x5744ba85010209 0x15652384470046))) (q (q (w 0x1763bc89bd0fa9 0xfa040c0550521 0x2042c28419007a 0xa0c08183090a02) (w 0x12d4514803e820b 0xa0c0f6879b007a 0xa7c4de82fe823b 0x1b0416482170b6e)) (q (w 0x2114329811d1552 0x238c56c84d30c12 0x1f2c39787db0faa 0xa0c2848001020a) (w 0x8c08181d302ba 0x161422d805501f2 0x141c18485010102 0x8b43dc40558a0a)))))))) (q (q (q (q (q (q (w 0x12a420c802e8103 0x1bc40cc8766805f 0x19641d78ac4820b 0xa842e1859b0cfa) (w 0x7ec19e411d853e 0x14243b38001148a 0x2b7c1778585088e 0x1dcc3b5811d073a)) (q (w 0x144c3b687650e1a 0x194c011850103a6 0xe8c32e84d30cee 0x85432041378206) (w 0x5b442b816d02a3 0x144c1ce85090002 0x666269865303a6 0x66408e828510ad))) (q (q (w 0x151c29a8141046e 0x144c09b83030b02 0x194c011850103a6 0xca09bc4d30cee) (w 0xfc2e3844f099e 0x5b438b89630352 0x111c2a385590002 0xc0c2c285810a12)) (q (w 0x4dc23b89ad0f66 0x14142af85010506 0x9244d040338206 0x4de280843d0552) (w 0x22b41dc887301b1 0x161422387930f62 0xcc3b887cf0606 0x140414181370a0a)))) (q (q (q (w 0x2da019c1030046 0x3665b486fb05ea 0x1eb428285d50239 0xb5415280d5027e) (w 0x144c17a8699117a 0x182411f802303a6 0x19dc3298ad90b46 0x15401980d909a6)) (q (w 0x11dc37e41378206 0x151c28285e48333 0x4720e8c5010b02 0x2b7c28282a50332) (w 0x1b9437b81d105de 0x194c33b80d9026e 0x144c019823f09a6 0x40c02a802303a6))) (q (q (w 0x36606a87b88067 0x1c0a019c5070065 0x27c429640d981b2 0x2b7a0ccc4f5026f) (w 0xa0c0cc80d9054a 0xcc02a80230206 0x227456f40d9859a 0x14240008505126a)) (q (w 0x4da06cc0d90046 0xa0c06c84f5059a 0x25cc1ca40d98066 0x1f942a184d908be) (w 0x29bc1248ade826f 0xa0c28389f1026e 0x154011810302aa 0xfa011c0d90066))))) (q (q (q (q (w 0x662056c03d015a 0xa0c01185f70606 0x2b2011c0330a02 0xa0c108837d03a6) (w 0x117c1c987050456 0x1f940aa858107ee 0x17dc02a85850206 0xcc280802305de)) (q (w 0xa2455382868047 0x15626587768067 0x20aa056c1290df5 0x13e433680d989ea) (w 0x4de09786aa8207 0x1af20aac67709a5 0x17fc18a4199825e 0x2b8c04a41d1953a))) (q (q (w 0x7ae07685a483a7 0x2b4a008c12f0021 0x151c2bc41ed85e6 0x8b6287800083eb) (w 0x1c3a124c2a5062d 0x217a144c0eb01de 0xa7434d42918a8a 0x435f87c50bfe)) (q (w 0x1434282850b153a 0x32154c15f02b2 0x11dc22c8ad10cb6 0x214441d87bd0616) (w 0x5740ac815f0a0e 0x4b434986d8801b 0x24d42d086f901a6 0x3215ac0010c3e)))) (q (q (q (w 0x428287c10366 0xa006c509059a 0x2144185845910fa 0xb3400680038afe) (w 0x57424a848f02be 0x12a2006c4930662 0x124c24885a10bc2 0x4a441d844705de)) (q (w 0x1dbc42883050df2 0x57c001400d801a 0xcc40ae8495091e 0xa3c25440038926) (w 0xb1c5bd86b6851f 0x5740af8159025e 0xc2622381d885a3 0x5640af8a711076))) (q (q (w 0x18fc00687c502ba 0x290a185c2d1153a 0x1f0414e82a910fe 0x410c82b503a2) (w 0x1f140ae815f02b2 0xbbc001876f001a 0xb44254400390a2 0x111c00187910752)) (q (w 0xe00687c51076 0x4a436c89890df1 0x15ca001c003025a 0x7643c84159857a) (w 0x1f1454e863f0006 0x19a41778809001a 0x1254001830b0002 0xe00687c50926)))))) (q (q (q (q (q (w 0xc62006c5691515 0x13d4474415d91a6 0xaa6223827882bf 0x44a040c0810ef1) (w 0x29cc10142b58262 0x2b643148845072e 0x11444e342d19516 0xcca185c5c715b2)) (q (w 0xc22a432d8006 0x3e001800e8663 0xf52004c0030011 0xc4ba43338006) (w 0xdb6001868c867b 0x27021bec0031095 0xc52743938006 0xebe0018a56872b))) (q (q (w 0x2bb21d8c003104d 0xc15f43b58006 0xf56001897a857f 0x1f1a0d0c0030341) (w 0xc3e443f78006 0x10f600188e287f7 0x40a183c003060d 0xebc14c40038006)) (q (w 0x7ba081c15b056e 0xc8c18f80010366 0x14143c142b78eca 0x113e23284a4875f) (w 0x1e04284873702da 0x1146191831d0a0e 0x173222ac2ef05c9 0x27e41d1445783ae)))) (q (q (q (w 0x1e143bd831f063a 0x14ea228c45108b7 0x117e119815582aa 0x106436785ed0f11) (w 0x11443a782550836 0x14142848783056e 0x116e2f9877d08b6 0xade28482b7075d)) (q (w 0x1bbc15b82551059 0x4040ce844d01a6 0xc8418f8a8b0c72 0x11443a7845b0efe) (w 0xebe01e8278856f 0x18dc0ce80d30241 0xc7c18e87e90c4a 0x1dec22d877f0642))) (q (q (w 0x245a15bc2b70f0a 0xc743bd82b700c2 0x31c18d42b7863e 0x16c4304822300fe) (w 0xc7c18e839f0c56 0x183c2a7853880ff 0x1d9433085c905a6 0x6a40ed835b09ee)) (q (w 0x1dfc0ce855309ca 0xc841928323063e 0x12e43c182b7064e 0x1d3c03f87850a0a) (w 0x18dc315860908a2 0xe7c31286750cb6 0x111c2eb831f063a 0x4cc35683ab0ce6))))) (q (q (q (q (w 0x46c03086cf0246 0x1fe18f81210d26 0x36c2ae89ef0bf9 0x1d3c15b80df01ba) (w 0x109403f40c788a2 0x1fe06386930d9e 0x1dea063c18d15b1 0x117c2f6407f80fe)) (q (w 0x106420d87890d9e 0x11443a783210646 0x1fe15b807f0efa 0xadc190832302a9) (w 0x141c3c241558466 0xc8c18e844e83b7 0x1cdc2bb81da856f 0x58c15b87811092))) (q (q (w 0x55414a829b053a 0x1d3c03f86ef0252 0x1cec1d8407f88a2 0x1cec00441558206) (w 0xade1d3810683b7 0x3c418ec06f0241 0xc8645b825c863f 0xc8e09989c516b1)) (q (w 0xa3e03f8311051d 0x78410c821509cd 0x1c3a989ec864b 0x1a62193c0db0016) (w 0x223c56f4125824a 0xe7e54e85ff150a 0x113e3cb8b170aed 0x1d8c3ad83a90d21)))) (q (q (q (w 0xfac1c544518432 0x190c15083a903b2 0xe8c2bb826908a2 0x113c1cf8a8b1062) (w 0x1a4033858c8717 0x11543ba445180fe 0x114410281a9059e 0x8cc04882650b7a)) (q (w 0x223c14582870462 0x1c9c3af8a190fbe 0x20d4227838b0f86 0xe7c1d1881309a6) (w 0x27604e82988717 0xba2081c10303b5 0x11b43f341db8606 0x2c4438f41018202))) (q (q (w 0xfda22ac13d0286 0x2d143d1445b8c42 0xdfe1bf879688bf 0xe56004839513ed) (w 0x67418280d30aa9 0x2a2c45686391022 0xdac1a484130772 0xf428587d70f6a)) (q (w 0x131456f419d8f2e 0xc5c0c78892860b 0x63e30485a30632 0x4d4030866f0161) (w 0x3ac43481210246 0x2d34058c797014a 0x18bc0a5081a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,1121528814138777714),(4,98967590600839),(6,47834259308566),(7,98967590600851),(8,657604719695413281),(10,3033037473240267884638032850695813261940629518),(16,59485062437019639940397353020015870024),(17,16174653495),(18,109962371203209),(19,14429937839),(23,9150566931046450462752),(24,12214255649),(25,767611684168065468537604784168),(28,102265050841121),(29,64987511265551976833908880),(30,121510666362994),(31,14362787926),(38,126456119214201),(42,136904701452402),(43,100617461899378),(44,6936818041062712983666),(45,164713947582120949846178128612222078042144),(46,6125901788082387373775800200724527),(49,1117019163707261062),(56,80273610948662),(61,1117024664419754118),(62,121510397894811),(63,67),(64,104581233963612967367802962),(65,6369290704535133238451958136061979),(67,1558296054712582170),(68,10738704523),(69,156548001685547136136507382776407676731426),(70,10201727009),(74,14362820694),(76,916177787583101432530488442964),(77,134700644655253),(78,75262495288569034842513523),(84,3166841946425881851614106844371096164492353562),(86,126454307012641),(88,8855423542115538460784),(89,1117024659184517152),(91,517946946456313882),(92,14362001441),(93,684594975807381527),(98,819741454247182390),(99,824185123242246158),(107,122407096840672632358789126),(108,136905372541042),(113,842269348122902642),(114,846779546028187787),(115,25841274978329),(121,8634062617631083839635),(125,950359589014364275),(126,120409141239947),(127,132503701987442),(128,104584406231579312962224198),(129,1121499123834781831),(130,837755297832828960),(131,193520221159456),(133,120410617389210),(134,66496823744058005826723980),(136,8117346603139205382289),(137,96218006134923),(138,50583642456090),(139,14362787961),(142,4126125166018348756271647798104106132606124066),(146,1441184320109912089),(149,75264524538506283131994285),(155,102264245534753),(157,80273610948643),(162,96218475872402),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,3991996744684384869592982791661288652735299618),(169,99515601338502),(170,9187320822454533054599),(172,136904768413849),(174,11806997166751857737760),(175,1121528264047263858),(176,194621209362531),(179,4169432579003828789280),(183,109416530913750071848165423),(185,481935193277063238),(186,136903963148402),(187,411078048925822023393198867443441444667426),(188,1080966727188471920),(189,129756399468732),(191,11745362065),(195,1035946123473518759),(196,15791237118816493502490),(198,15975704552955713945614),(199,8782565638935489725668479102959648),(202,12282372265),(204,131951059927073),(205,131957033328807),(206,594281042366814069657065898096),(207,347),(208,1121495274805854322),(209,16711491698),(210,9187577528181169660038),(219,13355924648406880313355),(220,57491443542417847953778846112267059206),(221,1062978719843696715),(222,10994736881380184383498),(224,193528072994848),(227,1116995523670302840),(229,8634062633022300176498),(230,1053937981860438154),(231,1053944578930204810),(232,4026990640),(233,136353804664910),(234,500915750973232424705161973518060919259202),(236,1585329197416046624),(237,102815948423322),(239,136351656902713),(243,102816619380850),(244,517973337956999210),(245,842273197621600371),(246,4125801216374089959042716460785138797541392418),(247,58830449360938),(248,10200817688),(249,32438747373585),(250,134697892593714),(255,1360149213027319846),(260,8633895941007986835498),(263,70730646652354481600380956),(271,1441218403963764753),(274,70730646787462470421659686),(275,12987016784682498129949),(276,1121525514999611506),(278,1892398),(279,14698496157),(280,66524144861216),(285,1945599024791339022),(289,123314123359377918959812633),(290,129207382007947),(291,104576326629737570555781146),(292,1441218405239021600),(293,61146921975065661993044060364001869858),(294,100617462112370),(296,102816485367922),(298,102816619585650),(299,7261682063565781206096727329161263),(300,9003065053099081228402),(301,62129386946608),(302,819754100241612915),(303,837768498751094899),(304,12415533088),(305,34155844162791870029905949),(309,118209849516167),(311,124258908258418),(316,16711909490),(319,856725237389530740534217719834),(320,103915124400186),(324,986390583378493498),(327,279804675418565553326421057570),(328,8523233532199616725107),(329,1504246261309063182),(331,100617259786279),(339,136905372393641),(340,16711041117),(342,6107562013),(343,14362820729),(346,96217804775563),(347,1585317651671523360),(351,1121498023584948377),(352,96217804783761),(355,1245217),(356,1441182670238515217),(360,69519949603010464140615694),(364,12765664863547799822410),(365,427411269541433626037819477481425268195334),(366,8670811987839701573747),(369,120906233092572646318964786),(379,1504320483377152079),(380,8117553798412569755763),(383,247606446115881701997610811420),(386,8855274910680699306016),(387,48362825755862776908226697),(388,1585388572453232672),(389,8486322008206633984042),(395,1080984319105851504),(398,10335953031),(399,120409073787015),(400,990891985593319539),(401,12282208401),(402,4021732510230953451554),(403,11678228627),(404,14794739153262386675778),(406,14228750536),(408,14832853192),(409,9187564036628237844594),(413,1032476752812825342963425402906),(414,14832697501),(416,4243233054552609906714),(417,13318999609771288756258),(423,2211005499581924213504224828604426),(427,2454456318477427859907135211257862),(429,12550750365),(430,14430118089),(431,1080943082922696719),(433,1925166),(438,98968060395688),(440,1666451723256750181),(441,1414162721406165018),(442,120408805433478),(446,120410617757896),(447,100954161023556842578173966),(450,1504253408134668358),(452,1058448728716075162),(453,9150666050926557913120),(454,1657386792527716369),(455,121510666264714),(456,130306826453197),(457,120410617741466),(458,6899906536868590977159),(459,1504246261309030414),(460,303),(462,3758489632),(463,9150666024530091565088),(464,30790016974870),(465,424),(471,136903829151858),(472,98967590625448),(474,842273746907775115),(475,136349911810081),(477,112443752765100558107033684),(478,2332724718724998253256490438705158),(479,70730646931578211273465906),(480,120958896480365),(482,335),(483,837770147146031219),(484,136901480063142),(485,136903896244412),(486,14429610098),(487,74961887160650264221007992),(488,702641815480746017),(490,102816619495563),(491,120410953375858),(493,118211661160562),(494,120410684416114),(495,981902380739747955),(496,1837523629387644994),(497,963886882650996851),(498,981901281160478835),(499,30789479956497),(502,113652751966364216383176756),(503,129205167079563),(504,3948067152569081397327),(507,136901278662770),(509,9187496483181502464114),(510,124259244089458),(515,8296332496021207130562548075782162),(517,9150666053128802877545),(519,544997682687893536),(531,297135835747199956538173702168),(533,119861129715802),(536,55497419007054343473973257905663180870),(537,517972787932479526),(538,63779392733266),(539,3691380761),(540,102814740168737),(542,1085484071852146845),(551,9150666024531299524640),(552,14351922699557398528015),(553,134155586650226),(554,1612415116274950179),(555,2150183024433192946639856491315210),(557,136900741636210),(559,126458199736422),(560,1558295504352665629),(561,12322888959833657434129),(562,359),(563,827014676889565655717609332750),(565,34760565381070958293868591),(568,134154512908402),(572,194620672491619),(573,194621209395299),(574,1044962120431878259),(576,15705358563),(577,15436898419),(578,1859759),(590,8486484176832459489395),(591,1121523313090437255),(596,6174670880),(597,96217737674904),(598,136904701313191),(599,896319142465953906),(601,6936818046562150465651),(604,990912328974655622),(606,264946674421302480245042307086),(607,13208413748962376736809),(608,7870322672225898957079418149060642),(609,8080637785666051260531),(610,1080966175620202557),(611,13282196226605859799080),(612,136905372786872),(614,1121530463137374361),(617,420),(618,1116992773615460380),(619,1080992019110355112),(623,1630361895557537869),(628,27808651491857247890653213),(632,11806461172968749006865),(633,842271545871089778),(634,16712114290),(637,70729060313450381449445510),(641,1099010266178748588),(650,134704335839346),(651,1121528264315601077),(658,132503433339027),(660,136905037152370),(662,9187577551273732784242),(664,109412029908191688335450154),(670,102816619479154),(671,517946396431958042),(673,124259646742642),(674,1040433780785995891),(676,950361788171845811),(678,1639371844329496620),(680,136901480063090),(683,120958427046002),(685,69520097640890996618215539),(686,837770147146121331),(690,1121520564580049010),(696,136904768422005),(698,26391433527310),(699,62126165450784),(700,63779392602162),(701,4169450592852850892832),(709,481918149437308975),(710,14351864145614343323654),(711,69520097640890996618289267),(712,14499438098204019736582),(713,14315123789751604543522),(714,1053962721878720659),(715,14942159955973048975366),(716,15089733908562725388294),(717,15089887040847405711394),(718,129205234262155),(719,916146359718113035512695078962),(720,4026925088),(721,3547451),(722,6899902034917157068915),(724,3186959),(727,3514641),(729,517972787932512298),(730,3186967),(731,1441182120080048145),(732,203417369329699),(733,3514653),(734,14315123789751940145186),(735,14647165183078376472610),(736,614054529363309102598229131288),(737,14794739135668052885538),(739,26391433527334),(740,1441184319908610073),(741,10884029392041627942946),(743,1630361895557636173),(745,108202661326189092844003375),(747,14429577351),(748,463901001343385614),(749,463901001410535438),(750,255041945181199821217651351566),(753,83572548100112),(755,136904365719666),(757,3547447),(758,136901480038553),(759,3350841),(760,3383611),(761,14698602610),(762,102816686727282),(763,136905036890226),(764,13208332681418425950255),(765,136349106233360),(768,103367400792108542871592982),(769,32989308600346),(770,837770147750010995),(772,3547457),(773,8338910223695779127410),(776,124256962101362),(777,9150535423447419543667),(778,14942313105852063088706),(779,15052993570294320398402),(780,1098999267841179804),(781,3318099),(782,1310747),(783,3959816221),(784,136901345615986),(785,299615645461887276137289482254),(787,3481935),(788,3514703),(790,11476877451),(791,1035908187906162790),(792,3514711),(793,11585037196439035723823),(794,14905419600110645796898),(795,3416411),(796,3514715),(797,136905305669845),(798,136904768422002),(801,544997681010171936),(802,1080944184179867760),(803,1121511768487010418),(804,8080372042500636983329),(805,15503909065),(807,1657386792527921199),(809,3449191),(813,3416427),(814,3481963),(815,986406527370879090),(818,1116972981198831736),(820,62126433886240),(821,981868287690743863),(823,16107307089),(826,3416435),(827,3449203),(828,1062978718233084019),(829,1053922586415644778),(833,109412029908202684592807978),(835,16711614578),(836,1121520564311597170),(839,837768498281513018),(841,10537353369),(842,990912327095312498),(844,1441184320109936669),(845,1441214007192518703),(846,2454431560583041301546289728946210),(850,8633923006042299809964),(851,6936818044912748806259),(863,569508639911113083534869594227),(867,828762947488817266),(870,102264782405665),(880,8080637777418975797363),(883,102816619257970),(890,500915584819723041118006952914951292125218),(896,1117025213437550707),(899,950361788238839923),(901,6715335494645951447094),(903,837749804301860922),(904,1035943925054292115),(906,80273610948686),(907,842273197487636595),(908,1121525511442636914),(909,1504311682318065678),(910,981864992377716826),(912,8633918497494601515146),(914,1053958323832209555),(917,1058448729051603058),(918,127243907139973097386860582),(920,1116979029653635192),(921,70729060313450380912541810),(922,70730241085215083955568755),(924,120409074032775),(926,1855545174051389472),(927,120409141239978),(928,112443752355270242096283730),(929,1035930730914758803),(930,8633918500243380584595),(932,9187496482084272898162),(937,10537296017),(944,136904365981810),(955,16712007794),(963,1103481976277581939),(972,6899902032168378056819),(975,1053921485226065969),(976,968376736571383963),(980,136903963025522),(983,131951865233441),(987,136899600736370),(998,111829881547431942942285874),(1001,14430150770),(1009,1639370194860736556),(1013,11437526324480443850790),(1014,15503908999),(1015,14429675667),(1016,1035946124077547667),(1017,1035930179346415677),(1018,1080949132585992285),(1019,3383599),(1024,3481959),(1025,1585317101915709472),(1026,12282380345),(1027,11745362055),(1029,11142297321521979711530),(1031,1441214006924009504),(1032,1080983767806247005),(1033,3481903),(1034,1080949679992578107),(1035,11142315338119512449038),(1037,15200662114419358433312),(1039,1396182408629731366),(1041,14698127513),(1042,2213875027614258954266),(1047,963850593868234838),(1048,3514721),(1049,4169378535258544529440),(1050,3449143),(1051,837755852756664378),(1052,2213825487468333629454),(1054,1099010266179010764),(1055,819735405792378934),(1056,1261601),(1057,12550643857),(1058,3547439),(1059,124807254859944),(1060,127005875388591),(1062,136351656370230),(1063,136353804632118),(1065,12550668435),(1069,14698373262),(1070,14698602643),(1071,100615112966278),(1072,102814740168794),(1074,12550791307),(1076,14698152083),(1077,3383631),(1078,517964540790104090),(1084,11807033199947459985440),(1085,15089945614031377539106),(1088,102816686727315),(1089,3481969),(1091,544997682687770641),(1092,297137347494716231541116469282),(1093,1053962723422060682),(1094,8486484158686758821927),(1095,1117024661197946937),(1098,1098998170074448028),(1099,2170465435547780508135207559380998),(1100,9187559539076192723097),(1101,11142315338119445266446),(1102,1117021357562339383),(1104,1163297),(1106,100617260753031),(1107,12550561934),(1108,120960977617083),(1109,833262149740863630),(1110,481935743771099215),(1111,10268844167),(1114,96723216208173269390852128),(1116,12617424989),(1117,9664315425),(1119,16711590041),(1122,995415378779332754),(1123,120409074057386),(1124,10537279623),(1125,100616455323795),(1130,131951059410991),(1132,14698045582),(1133,532370438769445160685260710023),(1134,136351858401432),(1135,32989308665882),(1138,16710967353),(1140,1121530463741853896),(1142,71946493676244855658828510660783128590),(1143,1035928531287302288),(1144,128652524994593),(1145,2028404386284037923462673126735878),(1149,1080990361923018823),(1150,1080966170586767418),(1152,136349912072220),(1153,720662262310920328),(1154,128653061865505),(1157,481917599077490714),(1158,104580717175511741775888443),(1160,1080959577744703520),(1167,1080966725309087856),(1168,16711909557),(1169,1657386792527921231),(1170,968369587061121162),(1171,85767141957691),(1172,8486322008206566809616),(1174,8855274888140710928435),(1175,1053885197717987371),(1176,1657386792527716399),(1178,481918149437284378),(1179,14429716615),(1182,129207381745837),(1185,12322934004626561294410),(1187,9150404799263056519191),(1188,11806425144171730042905),(1189,981886983818403975),(1191,12281389107),(1192,136904701190297),(1194,1666466560019808338),(1195,14698127505),(1196,10738606215),(1198,101167351947411),(1200,1121530463137489065),(1202,1761363),(1203,136349106503713),(1205,1116981226327212048),(1206,123616354638624696366809105),(1207,1666450067412639794),(1208,86321998798990),(1211,10738679823),(1212,15052993575241854238749),(1215,136901480013993),(1216,1666466566462398514),(1220,12550643865),(1222,12765664863547799822362),(1223,846779546229489707),(1227,102816619479187),(1228,16711614645),(1229,3800385095994014294027),(1230,11437373171306787553299),(1231,136904701305001),(1235,102816485294234),(1237,1067432284041068560),(1238,8634112156672665083962),(1239,1058449279075868826),(1242,8634112154473641828406),(1246,91277847448039477437923375),(1247,846779546028318867),(1250,10738704531),(1253,96217066496033),(1255,11745312903),(1256,3367548648892260790728930442054176270729756678),(1258,136354072313943),(1261,120407261847691),(1266,11437499272096421175334),(1267,100615113023631),(1268,15638126793),(1269,13355925639),(1270,783711007222612102),(1271,14429773959),(1272,1974499),(1277,842269349062525062),(1278,12765628834750780792858),(1279,1121528264315543731),(1281,13355929156955920621615),(1284,828762946549137542),(1285,16644751512),(1286,14362542158),(1288,128653061865559),(1290,14832820437),(1292,8855473083357954695207),(1293,1121514518809747640),(1296,131953609809974),(1298,14094385273),(1299,13208386729564038815782),(1300,108202698242195238399959087),(1306,101167351988371),(1309,828762948495360138),(1314,13355924648408021327914),(1315,132505916514461),(1317,465521978879489530049099808910),(1329,11437499272096421175318),(1330,1121521114201645228),(1331,102816485359770),(1333,12322888959833657188366),(1334,2028471243509045904173143140089885),(1335,132505916629165),(1337,1035927975088218151),(1340,8633913996085943459883),(1342,8043483057952845250653),(1343,136351925338170),(1344,9150620988537844391975),(1346,1441214007192444960),(1349,428),(1350,8080520668986196836500),(1352,12683968544),(1356,175929981108249),(1358,413),(1359,12550668445),(1361,1116992772810154000),(1364,96723215973965194959642656),(1370,4169450600000951541792),(1377,10537279627),(1378,112443752355270242096021554),(1380,1121530463808463001),(1381,136905372401833),(1382,136905372278937),(1383,4036587345214876296287292840751223722029154338),(1384,416),(1385,503637843795665278203456558679590902759458),(1386,103911432511520),(1387,981870485908709403),(1388,432),(1390,16712007737),(1391,4026990624),(1392,32989040082969),(1393,16643711054),(1396,132506923532476),(1407,10470162465),(1408,136355147071594),(1412,136353804664890),(1413,8634098644228005576842),(1415,136355549724784),(1419,136351656296505),(1424,129757070459037),(1428,594245071879327059109264850984),(1429,94902890714780953148211239),(1432,108203104088588605979025455),(1434,9150639005135377129515),(1435,8855491099955487432747),(1436,131951596797985),(1441,16711606453),(1446,131955757875312),(1447,128657222991978),(1448,117660227665978),(1449,117658214400028),(1451,1040432681274458250),(1453,1116971880478531599),(1454,981870490338172944),(1455,100954161410866409457967121),(1458,1040432681274572938),(1461,842273747645841542),(1464,12322934004626561294350),(1467,102814606057617),(1469,11745304721),(1472,8855144300796162654320),(1473,131953140637777),(1476,10335953035),(1479,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d32209c38b06c5 0x27b408d8469826a 0x11ce075800b000e 0xe663eb8399102d) (w 0x217423989af1115 0xb9c075800b014a 0x2ddc05a447381d6 0x9f41fc810900f2)) (q (w 0x2c00380a710b6 0x7dc07584731152 0x41c4888a816b 0x2d6075800b016a) (w 0x7dc116837f0fa1 0x1e9c005800700f2 0x184545862907b2 0x2d32084c0b511b2))) (q (q (w 0x2d41ec810916ee 0x17b403d40b5862e 0x4c454641099092 0x2b7c18282ef0156) (w 0x41a13ec0eb016a 0x19bc30f821b14da 0x1fc35e87c30e4e 0x46c09881350dfe)) (q (w 0x1e9a10dc29f0542 0x210413e821b10ba 0x2d43ba8a9d0c7e 0x2c408440b581d6) (w 0x21a409a88d900f2 0x2c00380b50ebe 0x1312058c85d169a 0x4c40ae8079114e)))) (q (q (q (w 0x2c0038123026a 0x2d654e85ff0236 0x4c433788110951 0x2d45bd811b0246) (w 0x28943ef40b58162 0x247c05180a10bda 0x2d2050c0b5000e 0x2dc1e640eb8fea)) (q (w 0x13143d3875f0eea 0x36c003891f01a6 0x2c3a050c0a1016a 0x2841ff886d0f6e) (w 0x2d405880d30f6a 0x48c4e240a181d6 0x17244b68242816b 0x4cc35e84370b6e))) (q (q (w 0x2a742ff89c50246 0x28436f87c30e4e 0x1fc3cb80b10f6a 0x4260508b4c81d7) (w 0x5762f386110595 0x424191866f05ed 0x3ac3af8a8b0c52 0x1182075c79701b6)) (q (w 0x1bfc3da8b4d12ca 0x2c40758a8b0c72 0xbf459440eb8142 0x107c21183a705f6) (w 0x204425480e715c2 0x1e5c03c88430dfe 0x28436f800b000e 0x407481210162))))) (q (q (q (q (w 0x1dd44298123004e 0x263c10240b181d6 0x2b6456f884505de 0x22044cb829d02c6) (w 0x184058875f04a6 0x214c09080010246 0x3ac3ba80e9004e 0x225a058c0a1169a)) (q (w 0x1fc2cb40eb80fe 0x81603f85988213 0xca20eac07f03a9 0x1fc30a421b80fe) (w 0x9f603f861684a7 0x164217bc07f0b19 0x1fc20342fd80fe 0xca603f869c862f))) (q (q (w 0x23ca1bfc07f13a1 0x1fc4bc438980fe 0x35e03f80d687f3 0x23b2131c07f04c5) (w 0x1fc213440780fe 0xf8603f83e0883f 0x90a054c07f0151 0x1fc02d424380fe)) (q (w 0x22e03f808a80b7 0x1bfa03fc07f05b5 0x262459c4127824e 0x210c33742db8f5e) (w 0x1f5c45681731022 0x17cc3da834b0a16 0x10441dc8797066a 0x20444564427881a)))) (q (q (q (w 0x417787d701ca 0xe2c30482490826 0x1f7c03d8ad90ebe 0xd1413c87970f6a) (w 0xf416d8645084e 0x104420683b907b6 0xdac08040e58be6 0x18e40af84130fae)) (q (w 0x12bc1a38a8b0c52 0xee43cb80e5033a 0x1ed4208840d066a 0x2072c2db0be6) (w 0x9c46d4101804e 0x57e1eb8440804f 0x67610b80650401 0xf8216dc465144d))) (q (q (w 0x2f42018317070a 0x64c17886f4868b 0x96c1ce85a10cce 0xdbc0db43d7953a) (w 0xb5402382d6836f 0x200433b811c87b7 0x134c1ce847705e6 0x1f5c11885a10746)) (q (w 0x164a201c7270f86 0xc3c16a442785ee 0x2b6441a85a314c6 0x7a2220c23f09a6) (w 0x24b43af408b8116 0x9a41ac888888c3 0xd662ff83190636 0xe9c14983810951)))))) (q (q (q (q (q (w 0xd621c0ca8b0c52 0x1196290851f03c6 0x11c613d827108e1 0x180c0d581b10711) (w 0x6c656c85a305ae 0x52c08a83b904dd 0x9be09786b8822b 0x7c216bc123126d)) (q (w 0xf421c4c12d1046 0xe2457f811900da 0xf46091886905ae 0x21a41e880ef0c91) (w 0x3da1e8c2d70246 0x48c08d83d10fde 0x11ce036811e81ef 0x3de0918aff01ee))) (q (q (w 0x19ec00083410fa5 0x271406988371396 0xb5c091811b023e 0x11fe07b83230062) (w 0x12d432286670c9d 0x12742b58507153a 0x54c27682c509de 0xf4c1f9814b028e)) (q (w 0x334000840d006e 0x2dec3e980af0196 0xde419182d70246 0xf4423f82c7065e) (w 0xde07b8ac301ee 0x452057c0db0219 0x52438e82d708de 0x2b0c091805f015e)))) (q (q (q (w 0xf9420640cb85ae 0x2bc1e880cb019b 0x48c30e812300be 0x3dc01b82c708ba) (w 0x2be1e880cc80bf 0xd8406883fb0589 0x10441968153029e 0x2d40a582c7015e)) (q (w 0x2b0c19182d70246 0x17e02f80f7006e 0x2bc06d83071205 0x48c02f803d058e) (w 0xde01b80f707a2 0x22416b80b50021 0xde07b80370246 0x46a02fc0a307c9))) (q (q (w 0xdc16b81230872 0x1914282867a806f 0x176c2ec82190366 0x18408f40898c5e) (w 0x2264e2870f0112 0xe5a057c133023d 0x8641d483d706a2 0x2d654586290c86)) (q (w 0x18405a85070c89 0x40448497015e 0x4ec387883f006e 0x25644e28ac30e2a) (w 0x4cc0bf83230266 0x36c33d40899086 0x2be457811b01ba 0x164c26081ab1655))))) (q (q (q (q (w 0xa7c187840708a2 0x2d642283130542 0x23c409480af0df9 0x752057c123120a) (w 0x126c23c40cb8842 0x112c17f809913ca 0x186c129864d07f2 0x25ba04cc14d0b36)) (q (w 0x159c0c88099046e 0x1a143df87231172 0x17ac5688675153a 0x1e9420e842115b2) (w 0x2660ee82ef0832 0x1f3c0b687eb0651 0x142428383a70002 0x159c28c87d70f2a))) (q (q (w 0x141c3e740cd8e46 0x17ac40f852f0942 0x1584269865315b2 0x16c1d3879481a3) (w 0xa3c3eb80d10316 0x12a406685610a96 0x22d456f81dd0132 0xa0c3df8723083a)) (q (w 0x17ac54e86850bfe 0x10ca02dc55f15b2 0x7ba00cc0190036 0x200dc0470092) (w 0x3d41da4047837e 0x1ddc26583308093 0xbcc0bb409984f2 0x3461798318819b)))) (q (q (q (w 0x19940e280f5079d 0x1f6c1b5894281b7 0x106458789d50f36 0xaf404e85ec81ef) (w 0x4361de800c813b 0xfc202ac0550679 0x1f7c3ea87db0752 0x1d7208ac79b0f72)) (q (w 0x4ee0f7839d113a 0xca0a4c1d915c5 0x84c0c740338b96 0x11ec102864c8297) (w 0x12a41cd8086829f 0x4961588124810f 0x40c187071449 0x1ee43da83a9081e))) (q (q (w 0xecc40d41538f1a 0xd64290417f8446 0x122c28e418f8752 0x6cc0bb41bf8912) (w 0x71608485d082ef 0xca0c7c667031d 0x75617982f10442 0x3462ff80d1031d)) (q (w 0x52620c81490fbd 0x63e244848b1245 0x242a0eac1d50491 0xdf406983650a62) (w 0x8161dc81b30726 0x1c9a147c47508a5 0x1eca158c13d03fe 0x91c3cd42c5921a))))))) (q (q (q (q (q (q (w 0x18c02680d30f72 0x94c1fc82b6848f 0xade17d814d0b36 0xb5e22682f509d1) (w 0x32a183c60500f5 0xc4e33380cb883a 0x63c1d480cb03b1 0x1eec38f81768197)) (q (w 0x190c0ea41778f9e 0x1d6c11f8231054a 0x17fc3e887bb0e3e 0x7562698835153a) (w 0xb3c270854d03dd 0x166c3318681158a 0x134c33b82f105e6 0x6bc0f084e08653))) (q (q (w 0x6440c582da835f 0x11dc56f839d0652 0x11dc0d98ace83c3 0x1bf437d86e50dee) (w 0xcb61a8827c85b7 0x21a197c5090001 0x21e5458639089a 0xcf62cd868107d9)) (q (w 0xc4e54e83130951 0xd463ea86010f71 0x1d9a18dc2210635 0xa8418d435991fa) (w 0xd864bf83fa8637 0x10f2154c2a90951 0xde617787f30796 0xdf63b0850d0901)))) (q (q (q (w 0xe6e2bb829d0d0d 0x11dc0f081af0239 0x199c23285a0874f 0xee44aa43b3953a) (w 0x12821dac40d11d2 0x50c38f89e511ca 0x134c3298835027a 0xe9e1d38402877b)) (q (w 0xee441e83910afd 0xe4629a853b0a8e 0x11f21e8c817015d 0x50c0a743d3866a) (w 0x22c19f80ea829f 0x89425d8241046e 0x1db40b68257051a 0x1dcc3a687710e1a))) (q (q (w 0xf5e2698653106a 0xbf603582fd0b55 0x10bc2bc83c109c5 0x2b4432d8447085a) (w 0x2cc5c184a88783 0xce40c784308167 0x105c20a83a903b2 0x3bc1bb84c2831f)) (q (w 0x108401043e58016 0x11dc25b844b0892 0x1e3c3c687970f36 0x8626986530f26) (w 0x19f42af83bb0819 0x173c1da834d0436 0x1dd44d681d907d6 0x19dc54588310eda))))) (q (q (q (q (w 0xeee568865b09a6 0xe141b780190219 0x2dc40ec8417068a 0x1dd41ac83391286) (w 0x20c4314876d0ee2 0x134c32984551516 0x179c2a48760821b 0xfb647d85f886df)) (q (w 0xe4219dc33b10d9 0x13bc0dd4391847e 0x6060c080008377 0x1e203bc0770001) (w 0x7dc0e6407983ee 0x60e0c18000839b 0x203ac0750001 0x834000407380e6))) (q (q (w 0x82e1058000841b 0x1442103c2070001 0x121400043f983ee 0x10be0fb8724885b) (w 0x156a218c1f70e21 0x1694000443d83ee 0x11960fb872088bb 0x2237c1f70b1d)) (q (w 0x9c0004479900e 0x11ee4558000804f 0x223ec8a50001 0x26fc000447f9476) (w 0x9660fb8258890b 0x2247c1f70d7d 0x7dc3a144919496 0x12560fb84fa8927)))) (q (q (q (w 0x224cc8650001 0x7dc399449b8956 0x12960fb87f08943 0x1d12255c1f711dd) (w 0x7dc35244c583ee 0x5e60bc80008997 0x226cc1f70b29 0x1ce400044e196f6)) (q (w 0x139e4e7800089c7 0x2442079c1f701e5 0x7dc0c344e983ee 0x44e0898000830f) (w 0x21e7c3cf0001 0x38c00041c7838e 0x13b60fb892481c7 0x227bc9fb0001))) (q (q (w 0x51400042b5856a 0x16602c8000828b 0x20f5c1eb0001 0x7dc19344f99396) (w 0xb06160800083ef 0x206dc0db0001 0x2cc0004307860e 0xc9e4bf80008167)) (q (w 0x21b0c3610001 0x1814000437d86fa 0x2e601b80b88003 0x276c43488af0c5d) (w 0x106405c831289f7 0x1db43b8877506b2 0x104e14184128627 0x11e427088690021)))))) (q (q (q (q (q (w 0xe2405640118246 0x2ec1f2801102da 0xe8420980370172 0x2b642f5881f054a) (w 0x34c19d4011847e 0x2e41b18841111a 0x17ac40f80110826 0xc4c11f8ad915a2)) (q (w 0xc5a008c4db0506 0xd441b383e1017a 0xce41b2822f0f72 0x104c05c83b71286) (w 0xea454586290c62 0x1f2c3cd87df0faa 0x4628280110e5e 0x190c05dc4e10d55))) (q (q (w 0x2a7405c817f14fe 0xc4e3bc87750832 0x88410e82f10679 0x2a741188adf0d0a) (w 0x106405c4221854a 0xcee141838a862f 0x174a19ec3170825 0x17ac329899d029e)) (q (w 0x1a40338ad909a6 0x86419d80b90bba 0x1f7c3ea8a810752 0xd8c19e87790f36) (w 0x141400884db0506 0x19e4ce80b48023 0x176205ac0891611 0x34c169811900c2)))) (q (q (q (w 0x207c14580bf0362 0x85456c85eb02da 0x2bfa0a7c2a503a2 0x11e432241b1938a) (w 0x15bc4c0840c83a3 0xcee38c845a85a7 0xcf613c85f30079 0x267409f80bf06fd)) (q (w 0xd460b6880b051a 0x10c22b42cf859e 0x1c343b885db1016 0xd4438f8ad286cf) (w 0x9a41b3823f05e6 0x864334831b0aee 0x17ac4228a9d0bfe 0xd46269867715b2))) (q (q (w 0xdfe24684870a69 0xd9c33083bd0b7d 0x122c0f183870fc6 0x2b7425a825b0a3a) (w 0x2b644228a9d0cce 0xc6c2bb82690432 0x78e54e85ff0cd2 0x26741b3c0bf05ed)) (q (w 0x266c14e82d3007e 0x11844f2828d0982 0x1f443ba8a190f2e 0xa0c0f187270f86) (w 0x19dc56c85eb108a 0xfb43e841e389a6 0xcf401f839b070f 0xa0c0f1822908ea))))) (q (q (q (q (w 0xd8c269865309b6 0x2440e241e38022 0x5c09f81d7037a 0x2794143828b0086) (w 0x6f60b685db1016 0x2794178816515a5 0x1dc438f823f05e6 0x71610c869b037a)) (q (w 0x75e16a81ab15a5 0x6f610c81bd0d35 0x1d9c49881bb1285 0xa341b385928377) (w 0x8fc4ce81ab06fe 0x6f4150829f0376 0x202c021813f0352 0x120c26d816d0bb6))) (q (q (w 0xa7c0eb41bb8432 0x8fc0e2830f0542 0x6ec3b8871f0f76 0x2e4008855f09b6) (w 0x1e5c03389e48377 0x1c9c3e187751432 0x199c2ff82830376 0x168c2f58845153a)) (q (w 0x19dc545862915b2 0x78c05c836309a6 0x267409782fc80cf 0x1d9c389833f0086) (w 0x174c2fc85db1016 0x2b642f5884502da 0x10e05c84d30ca6 0x2b4096833b03e1)))) (q (q (q (w 0x8a423a82190086 0x11d41c380110506 0x78c05c80670452 0xa0c1b184d30ca6) (w 0x5c17b40118022 0x5b42ed899d051a 0x4fc0d58ad30b26 0xa8414f83db05aa)) (q (w 0x2e410c81c5061e 0x15c200bc23f06fe 0xee42518579096a 0x194c208840d066a) (w 0x19e01f804389a6 0xb02056c3b9087d 0x4bc23c86ab106e 0xb3a096c1230072))) (q (q (w 0xe7440582690542 0x2b642f588450b42 0xbcc0b4859a8357 0xa8c57085c913ca) (w 0x17ac54e85ff0486 0x134c33b837f15b2 0x174c3b34169847e 0x141400841bb8ee2)) (q (w 0x4f401940118a16 0x279417982f10316 0x2b642f58adf073a 0x8fc269867706fe) (w 0x62e27082c68067 0x14fc18881fd080d 0x4f442080d311be 0x19dc05e89e506fe)))))))) (q (q (q (q (q (q (q (w 0x2b6426983a10bd6 0xa320ebc23f0172 0x2c3a0f1c0bf02d6 0x1af20f8c2a50aee) (w 0xeca0fec3050112 0x1c343ba83590432 0xc6c14f81ec8487 0xf4a0f6c5770cd2)) (q (w 0xeec01f42a182c6 0x1dcc1418767021a 0x1f3a086c3130022 0x1f5c3ed87950196) (w 0x32e54e86670c7e 0xb0626986770721 0x2ca167c1d50fa9 0xb3c23b82c1088e))) (q (q (w 0x4408682830196 0x1e7c4ab86fc85fb 0xb4c14e839d0d32 0x1e543e7818f007e) (w 0x199c31f85ff0fae 0x19dc5458629153a 0x298a0c7c42909a6 0xfc562840104da)) (q (w 0xd54129840d0cfe 0xfa422384a909be 0x14ec29a82c10772 0x196c56c85eb0506) (w 0x19dc11f837f15a2 0x13ea136c55f09a6 0x88c36d86b9026a 0xcc3c980d10546)))) (q (q (q (w 0x9b40a184770fa2 0xbf40c7855f153a 0x434008823f0506 0x87417884268287) (w 0x2b7c09e81710126 0x17ac4f28a63073a 0x19dc11f837f15b2 0x2a742ff831b09a6)) (q (w 0x107c19b81728127 0x24c2b182a30f72 0xdfc01083a9036e 0x19dc29a853b07d2) (w 0x196c2e7823f09a6 0xa0c167847715a2 0x5c620c81148043 0x6bc59440218042))) (q (q (w 0x100c25f854b0842 0x2cc2e780210fbe 0xfa4568865b0ca6 0xb3c23b85350a76) (w 0x8fc26986770506 0x271433d40218196 0x1bf415a813108f2 0x1ecc0b482630dba)) (q (w 0x1c8c3eb87950f9e 0x134c33b823f06fe 0x19dc206859e8197 0x94c33f416989a6) (w 0xa7c01f8ac5082e 0x6dc2e78093081a 0xee41f4816903b2 0xa0c23b853b0a6a))))) (q (q (q (q (w 0x2b4432d8a9d0c7e 0x134c33b823f06fe 0x112419640938abe 0x76443d880302e6) (w 0x3443d8829f0752 0x24c38f80330f26 0x8fc1bf8a9d0c7e 0x32c2af84d30cee)) (q (w 0x1c9c1d387d08067 0xdfc568865b0ca6 0xcc2698677047e 0x50c010855f0196) (w 0x47a010c10d0022 0xce091886909f2 0x184039866f08cd 0x2a2c314859f1142))) (q (q (w 0x8fc01b84d30cee 0x44010812d0066 0x92404180b68043 0x2b642d18a9d0bfe) (w 0xb8a019c23f0022 0x20e07585c30482 0xd440b6829d00cd 0xa0c3eb87cf038a)) (q (w 0xdfc2f58a9d0bfe 0x840868677047e 0x4456c884509a6 0x1f5c32187db0abe) (w 0x2792033c0110042 0x162c0b689bd061a 0x2c844464093847e 0x5340b584ef01ae)))) (q (q (q (w 0x15dc18d81ff0496 0x1f440ea87f30432 0xbbc17882f30126 0x6cc1a0858b0562) (w 0x43411f837f00ce 0x2a7433385ff0506 0x19dc56c85eb108a 0x10d2033c02109a6)) (q (w 0x1014075853b04ce 0x12ec05f80bd03fe 0x1dd41eb816d0bf2 0x1dc44d682570ee6) (w 0x2b6442282830eda 0x4426986770ca6 0xa940de40b78042 0x17fc3eb87cf002e))) (q (q (w 0x168c2f58845153a 0x44269867715b2 0x19c05c80b70042 0xd040698840802f) (w 0x2e405b80170197 0x8b400bc02100ce 0x48c0d884f88043 0x2de450806780e6)) (q (w 0x90a075c13f0561 0x5c3ba8643092e 0x86445a410d8042 0x1844b8413f8fae) (w 0x205c43c84d50287 0x2a742ff8219101e 0xe7c17a8ad9108a 0x22446a41698506)))))) (q (q (q (q (q (w 0x1bfc3ef823103e2 0x4fc1a080d302d2 0x17fc141839f05ea 0x7b43eb4169953a) (w 0x8fc1bf8a9d0bfe 0x211407584d30cee 0x7d42c0418f95b2 0x10427782f7012e)) (q (w 0x205c2c9824b02d6 0x86418d880f03fe 0xdfc54e86670bfe 0x211407584d30cee) (w 0xbbc1a081b315b2 0x8fc2c582f305e2 0xf2c1f1810a812f 0xdac1e082d8835f))) (q (q (w 0x22401f81af0f6a 0x2c43cb819d0d7a 0xbbc17a80970dfe 0x6cc1a0858b01a6) (w 0xa0c0b4855f031e 0x18e456c8845092e 0x8400b823f1516 0xf8a04bc10d0022)) (q (w 0x42c08783f50156 0x22bc41b40ab88b2 0xf0c45687668217 0x2ac088876b088e) (w 0x22fc4a882810d1e 0x4bc3558b090216 0xdc09186cd0072 0x5c00887730172)))) (q (q (q (w 0x5942134017812e 0x7fc17882f3017a 0xd042c580410882 0x211405783d10366) (w 0x78c269867706fe 0x4456c85eb047e 0x1f5a020c2190172 0x3ac00b80410196)) (q (w 0x440108ad9108a 0x2ec53f4017812e 0x8654e877902fe 0xa0c2f389ff06dd) (w 0x10b4020c0170022 0x863ba8021012f 0x8410c82310ef1 0xc2429440ab8eea))) (q (q (w 0x15ec30384ef1062 0x13bc55a40bb950a 0xbbc0ba85f7088e 0xe6c05540bb8176) (w 0x860108775002e 0x4424080410625 0xa0402a81748157 0x2ac18984f5099a)) (q (w 0x8400b86cd0072 0xeb426e82928043 0x1560ce838d00ca 0x1f6a055c4b70441) (w 0x1efc391840b0442 0x1ad435180aa817b 0x2ae11882230d72 0x2ac27080891201))))) (q (q (q (q (w 0x2a742ff82a50d32 0x107c11184368157 0x5cc04483370d82 0xea440184490e06) (w 0x1ee43cd80b304c6 0x2ac3e587d50e5e 0x2a7431f803f0be6 0x5c0108283017a)) (q (w 0x2b400640ab8022 0x250c223834506ca 0x3dc05983a90672 0x1f2c3ea872f0f36) (w 0x18a405583ff0832 0x2ca2006c0111516 0x112435e8421043e 0x2cc04487b50896))) (q (q (w 0x223c18280170be6 0xbc411881dd0506 0x2a742ff87df0492 0x34587800d0042) (w 0x2dc006c2830716 0x2c408981d08157 0x86420c805c815b 0x2ac05c8ad9108a)) (q (w 0x2ce008800d015e 0x1f7c0a783111379 0x2ac05987c30fa2 0x3409180b9015e) (w 0x440108ad9108a 0xd3a055c22d001b 0x242c09d801b01ae 0x19340b5828502c2)))) (q (q (q (w 0x3440ff824b029a 0x2cd414f82f30b36 0x19a409f831b0f96 0x3ac10c86430aee) (w 0x2b642ff8667108a 0x4414180ab153a 0x3424b8021002e 0xf9c0fe81f08037)) (q (w 0x6c3ef888f045a 0x1ee200dc00d0506 0x114117806b148a 0x16a40b084e506ca) (w 0xbcc2cd85930c9a 0x11639787cb05e2 0x11434d82850c65 0x4bc40b816502d6))) (q (q (w 0xc5c1db821903fe 0x168c32d80ab0366 0x2b6456885ff108a 0x3424b8021153a) (w 0x4400d80af002e 0x3600d8037161e 0x2643da401b812e 0x1f5c59b8797148a)) (q (w 0x5c568865b0736 0x34020848108ea 0x171a022c0110036 0x8d41928315050a) (w 0x17dc17786330282 0x196c50184ef0706 0x2b440f785ff0b46 0x2bc0d98a9d15b2))))))) (q (q (q (q (q (q (w 0x10423a801b008a 0x8400b8011001a 0x1af40568126801b 0x106406040178246) (w 0xcc17985930b6a 0x2b642f5881f003a 0x3200dc23f0742 0x5b43f5401d865e)) (q (w 0x1c343b6877105fe 0x14fc099861c8043 0x844f281f91252 0xa9456f83e70506) (w 0x8541098ad90bd6 0x8607c801d0462 0x82019c0b50d55 0x1bb2010c00d0a0e))) (q (q (w 0x106386876d056e 0x1bdc372808f0035 0xbd41788a630682 0x107421081050082) (w 0x44010805b084a 0x2a2c41882a515be 0x8541098ad90bd6 0x161200dc01d0462)) (q (w 0x1aec35786b302de 0x4404485f3007a 0x196c1418117003a 0x6c01982ef15a2) (w 0xa9456f801d07ce 0x16f4228889a8043 0xb14048814104ca 0xa2c40f84890082)))) (q (q (q (w 0x5b439681050772 0x443f985f3081a 0x20c431c8adf09a6 0x2b642f588451516) (w 0x7411882150426 0x106401f8421083a 0x6c14182a50042 0x3200dc00d0a0e)) (q (w 0xbc403f40218a0e 0x11444cd80690b7a 0x22401f899d0f36 0xa0c540872f0f96) (w 0x1b0410a82130faa 0x114458b4033842e 0x1a642c584c1047a 0x226c019870305ea))) (q (q (w 0x1de4141805d1502 0x2cd439787db0f96 0x211454e85ff003a 0x6c56c85a30bd6) (w 0x6ea00dc0210022 0x4405c81d7135a 0x10618b801a8043 0x162c5018233051d)) (q (w 0x160c2bf82ef09de 0x2a04019889a808b 0x17ac422828300ba 0x2cd43bc8ad90b46) (w 0x1041db85070022 0x34008801b015e 0x8dc17f401b803a 0x1061a184c68067))))) (q (q (q (q (w 0xa1c0ee82150065 0x2b642f58adf073a 0x6b4109880a8067 0xcc17d815080b7) (w 0x26b408e8adf073a 0x1c342af800d0a26 0x19dc329816d0eda 0x2b64422805b09a6)) (q (w 0x443b987710036 0x17627a852c8067 0x4414184810066 0x3400e85070036) (w 0x8bc195837a8067 0x35c3d88ac306f2 0xbc40fc86350a7e 0x5b40b586b90df6))) (q (q (w 0x1a6456f839d027a 0x2a742ff89e507ce 0x8fc1bf8ad90bd6 0x3400e84d30cee) (w 0x1ae008801b0066 0x6ac17b830d07b5 0x10c01f80bf133a 0x24c14687230982)) (q (w 0x17ac422828302da 0x8fc1bf8ad90b46 0x10e14e84d30cee 0xc343f98143102d) (w 0x1b6c485858b01a6 0x1ac15180430f9e 0x2b644228011047e 0x7600e801b0066)))) (q (q (q (w 0x9c42fb85230c79 0x742f3836f04e6 0x3400882830902 0x7600685070036) (w 0x1dc4010805b0239 0x1c343b6812d135a 0x2bc2af800d0a26 0x194c56c88450022)) (q (w 0x7400d84d30cee 0x194c01080b68067 0x2da010c01d09a6 0x8fc010830f0b16) (w 0x7400880af0066 0x44141848100ba 0x3600685070036 0x4618e88c91295))) (q (q (w 0x6e2bb829703fd 0x113406a80a90559 0x16ec17a861f0d32 0x7654e85ff1516) (w 0x1cbc3dc87310e06 0x8602680630f96 0x2cd436082170401 0x19943a987028067)) (q (w 0x10e026812912ce 0x15dc42282f10199 0x16e10c8ad90cd2 0x9e202ec7310d25) (w 0x85c0c6406b918a 0x80c150839680ff 0x1aa427086ca811f 0x1d8c54e817f084a)))))) (q (q (q (q (q (w 0x1032048c00d0ebe 0xc1a049c1830e0e 0x286a048c091045a 0x1d041ce83b9053a) (w 0x86c2e4867d10f6 0xed41a6841f04fa 0x1c242af89b50b9e 0xffc3ae875f0eae)) (q (w 0x1d3454e85ff07d6 0x2b4432d84d30cee 0x244254822d001a 0x25e0068a2106c6) (w 0x1d54054c36505f1 0x1d6c31d83f11286 0x18a4223822d0ebe 0x25c04a8a8b0952))) (q (q (w 0x1d4451083630eba 0x1aba04bc091001a 0x83c13e8323070a 0x8e417a822310f6) (w 0xe74112834d090e 0xd2c21a857915be 0x10442a3829d066a 0xfac2dc856b0ae6)) (q (w 0x134c25486290cee 0x2ae20683b91516 0x2b642e83750289 0x484039866f0155) (w 0x58c056849d0146 0xc9c20684d70e0e 0x25c00083630122 0x2832049c0970126)))) (q (q (q (w 0x2440498097013a 0x250c05486d48147 0x2745a7845f07e2 0x2a2c314822d0c76) (w 0x106c22383a9012a 0x2a7431f80a303b2 0x2441b18093012a 0x2b424e4091812e)) (q (w 0x6000855d0306 0x1f5c21981630ab9 0x2543e888fb06c6 0x25c04880b10002) (w 0x239412d4001845a 0x1d8c048c2190aee 0x1d7c0008a21081e 0x61c14c4093801a))) (q (q (w 0x2762bb829d012f 0x55c04e84b10821 0x184090895d04be 0xa74402818d0532) (w 0x864049857715b2 0x14c038409d8002 0xcc41c9844307b2 0x341ba812100a7)) (q (w 0x2a649787668147 0x2b5c05489271049 0x63411d40ab8ece 0x2ce04e81d2815b) (w 0x2c2420d82f30b81 0x103c12d819304d2 0x2cc1d485770cd2 0x86404e8095001a))))) (q (q (q (q (w 0x1cbc1d940b38002 0x2d61d48219081e 0x2d0c0fb825f0529 0x15dc14e8767124e) (w 0xaca05ec0010cd2 0xecc1f084bb0bde 0x1cf41d4825b0836 0x6fc2bb866904d2)) (q (w 0x2f410c8a9d0cce 0x157c56c884501d6 0x3404e80950166 0x1ea04ec0930002) (w 0x274058855d13de 0x23540c640b38126 0x1bfa05ec06113ce 0xdd406e8153003a))) (q (q (w 0x151432280bd0242 0x1f0c39380930166 0x27456c80b10eea 0x2a6436f40b38002) (w 0x2fe46488af102a 0x2743ef80b3055d 0x44f7843c8167 0x24c04e80b10aba)) (q (w 0x21441881c08183 0x2044069804b0312 0x279c1918121102a 0x12e058821111aa) (w 0x1e5c337835f0159 0x18e421181b8810b 0x34c41c818900d2 0xc8c09088151022)))) (q (q (q (w 0x94025808513ce 0xcd40cd81590dbe 0x191405187b50822 0x58c06085450c96) (w 0x1f0c39380010aba 0x2743cb80b10eea 0x2d32012c0930166 0x1af421e804b915e)) (q (w 0x2a2c31480b116be 0x2e2435e4069812a 0xf940778b37033a 0x191456c88450f2e) (w 0x401280690a8a 0x21604e80b10126 0x1bfc06e86931699 0x191404287b5003a))) (q (q (w 0x2c401280690a8a 0x27439387c30eea 0x1aa2000c0010126 0xab444386eb0112) (w 0x42f987551442 0xcf40068763001a 0x73c23d40258002 0x93401388dd0596)) (q (w 0x139c1b1847d08fe 0xf3403d800500ee 0x42f94027845a 0x2d0c240836080d3) (w 0x1a4042c03d06c6 0x1a60008025004e 0x1a2042c5f30109 0xaa43b14069845a))))))))) (q (q (q (q (q (q (q (q (w 0x40068a210832 0x2760348093812a 0x45417a80e10e05 0xd8c20c8adf0ef2) (w 0x1dc23f8121053a 0x25403d8005000e 0x28e116809d00d2 0xfec22c843b0935)) (q (w 0x13d42b782bd0576 0x120422980a500d6 0xd8c27a8b4306fa 0x27403480010167) (w 0xe2a034c22d0146 0x27600687510176 0x1a42bb829d04d5 0x1a4000809d00f6))) (q (q (w 0x24c04ec001067a 0x282c4578b5a8127 0x86419c80ad0832 0x1ec57180b50752) (w 0x24c04e809500d2 0x276000839a8127 0x1d8a049c0690126 0x28e0068a21081e)) (q (w 0x19bc19185f30155 0x142c10c879b081e 0x24c00080690146 0x24c24b8069016a) (w 0x155c4b081a08147 0x86405584f50f52 0x17cc285803d0176 0x24c03480a3004a)))) (q (q (q (w 0x2a402d40258002 0x1e3c3898767001a 0x2c2202dc4970a16 0x34c1b940a3804a) (w 0x18408f812112d6 0x1fdc2f88817033a 0x1cbc59a87db01a2 0x125c28582190832)) (q (w 0x24c012805b012a 0x1a404e80a300d2 0x1f7c01382ae804b 0x34012875f0002) (w 0x1d7c04280b2804f 0x940138001001a 0xd7c0c64027845a 0x1dd430480bf11aa))) (q (q (w 0x1ec56c800d0ebe 0x1f7c013800d0ebe 0xd7c25e405b804a 0x1bfc191866f11aa) (w 0x1f5c59b836b05ae 0x1d7c2f9850b0f6a 0x2c3c3cb8775001a 0x94000802700b6)) (q (w 0x1a6000833d00b7 0x1af2042c0ef1711 0xe8c3138b5f0096 0x940348095004e) (w 0x1b4234811e8097 0x2d7c35e804b0c8a 0x1a404a83a30c4e 0x12e01380250162))))) (q (q (q (q (w 0x1d7c46a835f018d 0x1a60128027001a 0x12c02d80010131 0x1bfc4648b808003) (w 0x1f5c59b836b05ae 0x1a400087b50a16 0x943cb80b10eea 0x1572000c04b004e)) (q (w 0x1294208849d005a 0x1aac02a8772804b 0x256403d40278ece 0x3400080310246) (w 0x19c10c86228097 0x9bc337811f00c2 0x2e409188bb12ce 0x80a02dc04b0002))) (q (q (w 0x217c46581630432 0x46c08f8061009e 0x204c00680310246 0x217a033c0010746) (w 0x62a034c7531586 0x4091895900ce 0x189c1e8802680cf 0xe8c28588831026)) (q (w 0x47c116806111aa 0x19c02d80010246 0x40258198804f 0x256423986448097) (w 0xe6202dc0b10246 0x5c1af88d50a16 0x9c3ba804b00b6 0x13c50440178002)))) (q (q (q (w 0xaf408d811f146a 0x48c4ac82c7004f 0x1b1c5b2846e8097 0x37415e811f08fe) (w 0x2bfc04689c50d26 0x3401881230096 0x6000801700b7 0xcbc00040178a0e)) (q (w 0xaf4565809680cf 0x25e02686648127 0x1a6430f82ab0649 0xd943aa822f0dd6) (w 0x280c27286830706 0x14144da875d14f2 0x2a741d185ff0cba 0x1c243a8875b0ec6))) (q (q (w 0x276000800d0e9a 0x22bc0428869012d 0x141400040a3826a 0x1bf409286dc8157) (w 0x39c16d40ad8ee6 0x8e417982f50d86 0x2b453f890b126a 0x134464831d01a6)) (q (w 0x2a742ff80010a26 0xc62056c3a30cba 0x13941948369064a 0x11dc0f480e70b92) (w 0x1f5437187db166a 0x1de43e5872f0f36 0x17fc0008513015a 0x28c1d1865d153a)))))) (q (q (q (q (q (w 0x80c1558014815b 0xeac1f3821f033a 0x1d9c3558065042e 0x17fc54585af0eda) (w 0x2ce56c8845153a 0x2ee35d81f30df9 0x2fe35781f30de1 0xbd434c894f05a9)) (q (w 0x6cc05f819d0d42 0x211454e85ff0176 0x2ca05dcad90b46 0x8bc05d8a7f0186) (w 0x2b4026800506f6 0x2ce0008701013a 0x2cc019cb5b0065 0x2ac56c8845015a))) (q (q (w 0x1f6a056c067013a 0x4282804d048e 0x2a2c31c8025012a 0xca059c09d0022) (w 0x211405980ab0832 0x2b4012809515b2 0x42838067013a 0x214434885e813b)) (q (w 0x19403f4085826a 0x2b63b386ab00ff 0x3404e82910061 0x17403789668167) (w 0xb1c18b8123023e 0x1414057405d813a 0x2cc46581631136 0x47c02780610002)))) (q (q (q (w 0x3401881230236 0xe40338ad9108a 0x13c021805d013a 0x2bfc4ac811b023e) (w 0x27400680310246 0x29ac36d403980ba 0x1c6a021c6d10d3e 0x1aa420880650756)) (q (w 0x343a880950112 0x34062869280bb 0xe0c19285a080df 0x29e4501832909ca) (w 0x172428289b50eba 0x197403786cb01ce 0x144c54e83a30bfe 0x1c243a6805b0abe))) (q (q (w 0x3400080390eae 0x1be000850700ce 0x5da02ec3c500b9 0x111c23184c915d2) (w 0xa7413482ef05e6 0x168425488450c4e 0x17456c83a307ce 0x22bc35482170756)) (q (w 0x401c874d00b6 0x1bc033800d0ea2 0x85c1d582d080bb 0x1044354833500ca) (w 0x1d4404a80890fda 0x174365841b001a 0x176033800d00de 0x7dc00085070879))))) (q (q (q (q (w 0x178a037c06700ba 0x2b6404a8a0d00fe 0x48409880e1004a 0x1514464846f023e) (w 0x19c02e81f700de 0x1bf202ec03900b6 0x814299406f83c2 0x133c28289b50eba)) (q (w 0x1d542b785730a8e 0x1d5c3848001003a 0x134c33b83a30cba 0x1bac17a8adf053a) (w 0xc401c874d00ba 0x1e3203fc00d00ce 0x1d9c38986f1003a 0xa5413b848e813b))) (q (q (w 0x2ce00082a70ade 0x2ee22284310985 0x129421e89ef0ab9 0xc9205fc06700fe) (w 0x162c2d983830472 0x2a430f84771406 0x1e4c37889270f2a 0xe8c32e87670e26)) (q (w 0xe740fc85b28153 0xa6405d829d06ca 0x8940b183c70512 0x2543b887730672) (w 0x1bdc03786fa8177 0x197454e85ff0d32 0xa74059406f8746 0x2a422a80bb00de)))) (q (q (q (w 0xe8c400855f0a26 0x2fc04a80010156 0xe402e806700fe 0xaf40378b508153) (w 0x157c0008513053a 0x19dc1b8809d08aa 0x2541d1880109a6 0x2ac05480250166)) (q (w 0x1fc01c806700ba 0x5e00b803900b6 0xbc410184250029 0x85c10f83ab033a) (w 0x1d5c3548aa900ca 0x2a742d685ff0ec6 0x213a00acad9108a 0x1d443a680150112))) (q (q (w 0x213a00ac067001a 0x9600b800d0be6 0x1c243a6801d0ea9 0x9400ec00d0eae) (w 0x5600680150dd6 0x5c22c815f1415 0x17ca012c0e10d26 0x28c0194039802e)) (q (w 0x211404a84191416 0x4197850515b2 0x21201cc0150072 0xb244d5405d915e) (w 0x145414e857f008a 0x5f420682990536 0xcc056804d0012 0x14142ab832f148e))))))) (q (q (q (q (q (q (w 0x2a742ff80010a26 0xe8c32e8ad9108a 0x5400b8039007a 0x252c4f5406f8112) (w 0x10441dc8081009a 0x1bc5458639081a 0x13615780150072 0x1de401980110041)) (q (w 0x4282832f009a 0x5456c88450072 0x860088068802b 0x5600085070029) (w 0x9457f805d058d 0x9600680150062 0x2ac057890b026d 0x217c014829b0466))) (q (q (w 0x1a4c08f80d301ba 0x48c01081f7011a 0x19c0068031004a 0x149442f4021802a) (w 0x4408d811f009e 0x48c000802115fe 0x3400a8031004a 0x400b80030023)) (q (w 0x13d422c80448007 0xc3ae83a30cba 0x5c0088001065e 0xcf200ac00d0e9a) (w 0xdba010c011002e 0x11d42f385f704e6 0x4410481ef09de 0x1d443ae836b002e)))) (q (q (q (w 0x19c0558a79001a 0x5600680150eaa 0xbd456c814b0c3d 0x4001832f14f2) (w 0xc43ab874d002e 0xe00680150dd6 0x1bac00180310039 0x1a1a001c00d002a)) (q (w 0x1a2422c83fb0576 0x44001800113e2 0xaf45a8400d802e 0x4400185f30d0e) (w 0x1a645a94015802e 0x16c343829d057a 0xc54e85ff0be6 0x540068011002e))) (q (q (w 0x560358760801b 0x3428284810042 0x7dc00b80010022 0x76000850700ce) (w 0x18644f885430e91 0x5c2a8833d09ea 0x7400180010022 0xe1668001801a)) (q (w 0xbb422e80fb1115 0x2006c001134e 0x9440004011849e 0x761808000802f) (w 0x2010c1c30001 0x13cc00040258392 0xe607a80008067 0x2022c0f10001))))) (q (q (q (q (w 0xb7c000404d81da 0x16e06f8000809f 0x202ec0e90001 0xba4000406785ca) (w 0x1ae175800080d3 0x2037c2e70001 0x954000407f85da 0x11e02380008103)) (q (w 0x2042c3030001 0x214c000408985c2 0x2764308000812b 0x2001c0030e15) (w 0x10bc00040a38a7a 0x2ae49e80008153 0x2056c5650001 0x1cfc00040af88ca))) (q (q (w 0x2ee45380008167 0x205fc9970001 0x299c00040c18c8e 0x31624280008187) (w 0x2063c2590001 0x124400040cb8d2a 0x3463708000819b 0x206ac4930001)) (q (w 0x2ddc00040d7892a 0x37e24c800081bb 0x2070c8810001 0x247c00040e7971e) (w 0x3b6250800081d3 0x2077c4b30001 0xfbc00040f18d4e 0x3de3d0800081eb)))) (q (q (q (w 0x207cc4c50001 0xd6c000410587aa 0x43626580008217 0x2087c1790001) (w 0x3fc000411189b2 0x44e16e800081ff 0x208ac59d0001 0x138c0004117908e)) (q (w 0x4960f38000823b 0x2093c7990001 0x12bc00040f381e6 0x4b638b80008253) (w 0x2097c5f50001 0x182c000413794de 0x4f637380008277 0x20a0c3cf0001))) (q (q (w 0x71c0004143934e 0x52e3958000828b 0x20a6ca9f0001 0x3f4000414f918e) (w 0x54621c800081fb 0x2071c0e30001 0x164000415389ee 0x406080800080b3)) (q (w 0x20acc1eb0001 0x554000415f96d6 0x40e081800082ab 0x20b0c31f0001) (w 0x76c000416590b6 0x5ae1ca800082d3 0x2072c0e50001 0x12400040db81b6)))))) (q (q (q (q (q (w 0x126042816a8003 0x1d6c3aa86830ea1 0x103431d805e82df 0x82c1e483b080bf) (w 0x54a0b9c327008e 0x3120aac04702aa 0x512007c00f010a 0xfc39a88d90832)) (q (w 0x4041b18159008a 0x516226886c818b 0xd8c01f832f02e1 0x36a062c0c50202) (w 0x32c022841909ce 0xfc1978149088e 0x31454e863f0202 0x46443484f88197))) (q (q (w 0x32e02280cb0246 0x2b8c1d4832f0161 0x139c0a980e3005e 0x32c0628101007e) (w 0x38e080884e81b7 0x1640a082ef0491 0x17fc06284e701b6 0x27f202cc0e3153a)) (q (w 0x1e6c38180c5889a 0x16c20c87b90fb6 0x2a2c31c805901a6 0xd8c0658101007e) (w 0xcbc03d4059816e 0x18a065c059023a 0x31437940db89ce 0x38e3d2879d0f16)))) (q (q (q (w 0x5063c681450de1 0x5041d4832f021d 0x2a2c31c80e3005e 0x25c0c080a306c6) (w 0x34c02d804d00ba 0x164065810101b6 0x83446c4059816e 0xd8c022800d02a6)) (q (w 0xf740a9814e801b 0x59403a888b0066 0x4741b18045001a 0xfcc0d280ce801b) (w 0x2d7203ac09f07be 0x19bc29081070446 0x69c25a84d10162 0x30c1d880a70192))) (q (q (w 0x25e15f811b0262 0x119c2a38ac90cdd 0x167c1df83b1013f 0x1d404b82330022) (w 0x54c1058207057e 0x18402c8101008e 0xefa008c12100e6 0x8cc1b6859f013e)) (q (w 0x4403f8143025a 0x199c31f803f00b2 0x19dc5458629153a 0x404006836309a6) (w 0x46090807300c2 0x4403080730085 0x106c54586290242 0x179a008c101007e))))) (q (q (q (q (w 0x16400880df0066 0x4627383630902 0x34c04e8a7d1319 0xce02e804d00b6) (w 0xd615f8035019d 0x2d3436182270da9 0x2404d80350087 0x18fc02d85170a06)) (q (w 0x11c1978089153a 0x106c02d80d30282 0xfc54586390066 0x2a4407840358202) (w 0x2d7440889210446 0x11e33784a9088e 0x18fc02381350085 0x16401a832f153a))) (q (q (w 0x106c02d80d30282 0x2a2c31c803308f2 0xfc006801106c6 0x22bc35940358202) (w 0x52021c3ab0daa 0x1641b18481006a 0x4402e800d0202 0x5cc0b2400d816e)) (q (w 0x53c06f815e8023 0x57a008c11d0022 0x554034807f0092 0xc9c0828b43001e) (w 0x11fa007c059001a 0xcc417403581c2 0x84406680770093 0x2b7c1ce863905de)))) (q (q (q (w 0x17402681011516 0x10b409d4073853a 0x17401a815500e6 0x44080800f009a) (w 0x232007c059001a 0x48c0258479004e 0x3602c800d001e 0x1ba007c16f0eb9)) (q (w 0x8b4006401185de 0x4b40a1836c801b 0xa7c143402780fe 0x6b40204035846e) (w 0x1062ed85d90322 0x10ca025c0610ae9 0x64c04140598116 0x640fd8231073a))) (q (q (w 0x134c3298b310cee 0x5b401a8059035a 0x42200ccad90bd6 0x207c1458241003e) (w 0x86431a8041054a 0x211401a80190406 0x1640da8ad90bd6 0x134c3298b3106a6)) (q (w 0x23a00cc16d0866 0x17fc25a87f710d6 0x7e10c880f02ce 0xd61bb80250cf1) (w 0x2ac27e838f0cf1 0x1a2020c1030042 0x91401c80350afa 0x840b44035804a)))))))) (q (q (q (q (q (q (w 0xa7425682988043 0x102200fc3a9003e 0xe605480bf0962 0x1f0a00ec01d0a2d) (w 0x166244848b0c9e 0xbbc03381a90035 0x6e0af800d0cd2 0x2174039c147024d)) (q (w 0x1d6022803f02c2 0x3408c806d01ad 0xab41d480e880db 0x1de04e80e70e2a) (w 0x2544ac806d009a 0x2bc07d840c80ff 0x2b540374083801a 0x34041800b04ba))) (q (q (w 0x2b82041c50b003a 0x1b7c3af825d0022 0x142c00e80830162 0x10441a480768023) (w 0xfc008804d00ba 0x3cc0b080d680ef 0x217a041c00d008a 0x2d5a01cc0390fda)) (q (w 0x18414e812112ba 0x1bcc226801f1066 0xe43c587a70f3a 0x344cf81050106) (w 0x4d403f40898a16 0x1de285808900ee 0x1d203fc1330299 0x19a40584035806a)))) (q (q (q (w 0x1034052806f05de 0x22618e807280eb 0x17c006811300ea 0x3401f83f9006a) (w 0x17a01ac07f00ee 0x3544f3812102ca 0x1e9c1d480908117 0x1dc01a808b0f16)) (q (w 0x9a01ac00d00fe 0x4844a8807900a2 0xfc01a800d0022 0x1c12e80ae8023) (w 0x340088027800a 0x39a008c50b003a 0x443f6809d055a 0x4601a866f007e))) (q (q (w 0x46c06b849f0271 0x414285800d01f2 0x19400f4051933e 0xe43c587a70d62) (w 0x142c008899f020a 0x49a008c035001a 0x11402f401f80ea 0xfc18581a9003e)) (q (w 0x175c0a3401f91aa 0x46c09c810b004a 0xfe425588990242 0x2443d34025801a) (w 0x217c09c89368073 0x2264012804d00b6 0x4400f84ab0072 0x4600680350cde))))) (q (q (q (q (w 0x7e0068b8901ad 0x15d417781a901e1 0x48403082190cd2 0x9c006801f0162) (w 0x3143614025801a 0x25243358a0d1422 0xcc4578b4d0aee 0x94069804504fe)) (q (w 0x18e41ff800d00fe 0x9656c86091516 0x1bc013c2ef09d1 0x1e4090403584ba) (w 0xd40058007001a 0xecc1af4035801a 0xbbc07881a90aea 0x9446a866f09d2))) (q (q (w 0x3456c884501d6 0x3e418e80d68073 0x203c5a6405f801a 0xcc5ab849f053a) (w 0x34041805f00ba 0x267c082850b07fe 0x6a4025812080bf 0x34028810b0097)) (q (w 0x1741308b5680a3 0x41402f88d500a2 0x18e43048039133e 0x142c00e8a8b15b2) (w 0x442af800d092e 0xbbc02580688073 0x2240588219150a 0x340898ad90c12)))) (q (q (q (w 0x4400e80248097 0x106c04386c2804b 0x7fc2ba8a73111a 0x14610c8ad9108a) (w 0x1440d4899901e1 0x2a142bb82ef053a 0x182401988af169a 0x1145458ad90c72)) (q (w 0x1fc012804b01a6 0xe400883ff001a 0x1e405d8072804b 0x6a4185404b801a) (w 0x44c0258007024e 0x7401a404b801a 0x9446a80390096 0x6a40234035801a))) (q (q (w 0xd4022805b0616 0xe4006802511aa 0x2c400d8644804b 0x6e56c88450036) (w 0xd60128b89063a 0x2a2c31c80410065 0x452020c04d008a 0x341fc801b004e)) (q (w 0x6c01081028037 0x941fc8041006a 0x4600680110072 0x49c12e815b0399) (w 0x864058401b815e 0x484030818d017a 0x18e4019402195b2 0x2bfc1638a8b115e)))))) (q (q (w 0x46c05c804500b6 0x4600880258246 0x9e039862d024d 0xe2c24b80b5089d) (w 0x37403c80ba8067 0xcc05840358016 0xe6008800d004e 0x1d7c278831d0d79)) (q (w 0x2b6401986090fbe 0xe6008800d0072 0x1ed4408801306ad 0x113c02c87df0c8a) (w 0x3ac54e86670066 0x16c02e8ad9108a 0xe4069804d008a 0x1cc011001a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,120408805539979),(1,819743102373773366),(4,98967590600839),(6,46),(7,896339319089546933522122850346),(8,16712073331),(10,9187496482084272357490),(11,12148170866),(12,2332742054721878815407208675950624),(13,70728875755933253222948911),(14,136905305702581),(15,1053926984999116934),(16,1080964526218010656),(17,16174653495),(18,942113),(19,819739804375761011),(23,9150566931046450462752),(24,12214255649),(25,9150666024533648334880),(26,84122505625647),(27,1761313),(28,131953610088480),(29,64987511265551976833908880),(30,121510666362994),(31,14362787926),(33,8043388451570519236632),(34,1794203),(36,856720401538556749283756916851),(38,1269899),(39,12685041819),(41,66196621624657239889461302),(42,911224825362320089969479507985),(43,100617461899378),(45,1286299),(46,1269907),(49,1117019163707261062),(51,12617924778),(52,12617859226),(53,103366039781530),(54,8633796887108643856518),(56,80273610948662),(61,1117024664419754118),(62,121510397894811),(64,12282388594),(66,1548461),(73,75264524637600318206713903),(74,1310867),(76,136904701599858),(78,10402971738),(80,131951664193648),(81,12282282098),(86,136904365760626),(87,1053940179675463727),(89,14698381482),(92,704545),(96,136903292002418),(98,12765628834200219263002),(99,1099006961804787759),(104,986405975736017011),(106,126456119320623),(107,8633769861112296161327),(108,136905372541042),(110,10268860561),(113,104580717454794296662867994),(114,131955824672880),(116,131951798304880),(118,8633769856713981050927),(119,846778446986428531),(120,846776797584769139),(122,15772041355),(123,118209849516187),(124,1053942928454606895),(126,14698381451),(127,16174719090),(129,136901479989383),(130,12282298507),(131,193520221159456),(134,1053945678844493871),(136,128657558495279),(139,15235260584),(146,12282183794),(148,109413688991858),(149,75264524538506283131994285),(151,12349530226),(155,16175038637),(157,1017933376915955826),(158,12282060914),(159,792356587398950580700332810272),(160,8043483040906992009242),(165,129204898603122),(166,1310877),(168,10402971681),(174,8338761585115591278706),(180,11611226266),(181,824253301218672775),(189,129756399468732),(202,12282372265),(206,1360130521329647633),(207,347),(209,16711491698),(229,8634062633022300176498),(230,1053936882281431087),(239,136351656902713),(255,1360149213027319846),(276,1121525514999611506),(297,1824012830304206920),(304,12415533088),(311,126453501706273),(316,16711909490),(319,856725237389530740534217719834),(339,136905372393641),(355,1245217),(389,8486322008206633984042),(398,10335953031),(400,990891985593319539),(409,9187564036628237844594),(414,16711868530),(427,2454456318477427859907135211257862),(430,14430118089),(440,1666451723256750181),(448,43435876941838),(453,9150666050926557913120),(462,3758489632),(464,30790016974870),(465,424),(471,136903829151858),(507,136901278662770),(508,131957100691503),(510,124259244089458),(519,544997682687893536),(533,119861129715802),(551,9150666024531299524640),(554,1612415116274950179),(563,827014676889565655717609332750),(565,34760565381070958293868591),(568,115461137539186),(576,15705358563),(594,1035946124077326383),(604,990912328974655622),(617,420),(630,968353094319554607),(634,16712114290),(650,134704335839346),(719,916146359718113035512695078962),(747,14429577351),(750,255041945181199821217651351566),(757,3547447),(763,136905036890226),(765,136349106233360),(772,3547457),(777,9150535423447419543667),(784,136901345615986),(788,3514703),(791,1035908187906162790),(794,14905419600110645796898),(795,3416411),(796,3514715),(802,1080944184179867760),(809,3449191),(813,3416427),(815,986406527370879090),(823,16107307089),(827,3449203),(829,1053922586415644778),(835,16711614578),(906,80273610948686),(922,70730241085215083955568755),(944,136904365981810),(955,16712007794),(963,1103481976277581939),(998,111829881547431942942285874),(1019,3383599),(1026,12282380345),(1031,1441214006924009504),(1032,1080983767806247005),(1033,3481903),(1048,3514721),(1050,3449143),(1056,1261601),(1058,3547439),(1062,136351656370230),(1071,100615112966278),(1078,517964540790104090),(1095,1117024661197946937),(1098,1098998170074448028),(1110,481935743771099215),(1111,10268844167),(1117,9664315425),(1119,16711590041),(1122,995415378779332754),(1130,131951059410991),(1187,9150404799263056519191),(1211,10738679823),(1258,136354072313943),(1261,120407261847691),(1268,15638126793),(1278,12765628834750780792858),(1285,16644751512),(1290,14832820437),(1300,108202698242195238399959087),(1330,1121521114201645228),(1342,8043483057952845250653),(1344,9150620988537844391975),(1349,428),(1358,413),(1361,1116992772810154000),(1364,96723215973965194959642656),(1382,136905372278937),(1384,416),(1388,432),(1391,4026990624),(1392,32989040082969),(1393,16643711054),(1407,10470162465),(1408,136355147071594),(1413,8634098644228005576842),(1476,10335953035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x8601c80210019 0x1eaa020c26101ed 0x22bc337840f005e 0x3410c80411416) (w 0xe4026805d10be 0x44010804500b6 0x1ed440883568083 0x1e5c3e187270fbe)) (q (w 0x16c02280d30082 0x13402e885f0026 0x9400880390042 0x1ae423586ba8023) (w 0x3c18582170d5e 0x29428280ae801f 0x442009c00b081a 0x9c008800d0a0a))) (q (q (w 0x1b6c23586dc8043 0x167c20d80398d96 0x10601f84d30cee 0x141c0208233015d) (w 0xd400980210a0a 0x4400680270016 0x4e28380108017 0x6c010c5050021)) (q (w 0x2c0038005001a 0xd744f4852a800f 0x12e402981950afa 0x482005c2830242) (w 0x3f4000800b01a2 0x6006811101ae 0xc7439a84ed0241 0x1c0088001000a)))) (q (q (q (w 0x600680210222 0x35c03182a70209 0x2e283800d01f2 0x2140b481e50255) (w 0x1ac200dc1030532 0xeac35c86b30f9a 0x134c33b859f1602 0x167c23383a50036)) (q (w 0x2a2c26986290cee 0x18401580290822 0xc7405781210466 0x34283800b000a) (w 0x4400380210002 0x14144fe867a8003 0x1c5453e8a8b0c72 0x16c02680d3013a))) (q (q (w 0x1ee2002c04500ba 0xc84223886d0856 0x22bc55482ef021a 0x2b6430480231416) (w 0x2a2c31c803f04fe 0x1b1423b8018800f 0x2e36b86dd0db6 0x1e1c1908a151129)) (q (w 0x2c57082ef021a 0x3143ae40198046 0x6e3a886eb0eaa 0x6456688bf0011) (w 0x2a0414340198046 0xbbc08684250466 0x17ac0ef800b15be 0x9d401d400b95b2))))) (q (q (q (q (w 0x3c4077861302ae 0x22bc55482ef021a 0x73456c86090016 0x17400c8023009a) (w 0x2a2c31c801b000a 0x2e069804500b6 0x18d40fd838104a5 0x182456f8319053e)) (q (w 0x21b43d8401995b2 0xc8425a84471452 0xbbc08680ef0ae6 0x3c20b84150032) (w 0x106c22a8039115e 0x196c26986530282 0x6c003802315a2 0x6a4269867706e2))) (q (q (w 0x106c01c88af001e 0x2b4432d803f0282 0x4c0058a8b0c72 0x4400680050042) (w 0x11402e805b01a6 0x5ec09540058002 0x1032003c1030a02 0xb414d804f0c26)) (q (w 0xa0c02680710822 0x8ac09c400b80ba 0x2c0818093000e 0x3dc02d8011001a) (w 0x13c2eb811f068e 0x1c4208802d0536 0x402e8283009a 0x122003c013000a)))) (q (q (q (w 0x2e022805d009a 0x21b40a0841b0085 0x20c431c810701c6 0x11b4017400f9516) (w 0x4e545863901c6 0x3c22381370206 0x1c54586390016 0x34c00880050042)) (q (w 0x94000804500b6 0x2a8c02a888e8003 0x235409f844f073a 0x21143048a8b0c52) (w 0x1654e866715b2 0x304275807d00d5 0x45c1618581002e 0x13d434381a304f2))) (q (q (w 0x404c40078452 0x3e000833c8017 0x4ba008c05b1081 0x40a580ad14ca) (w 0x40228124802f 0x400780068033 0x3e1c5800c800f 0x1e003850b058e)) (q (w 0x8634381a30585 0x1e0038001003a 0x3410c80370739 0x4072800703be) (w 0x82003c0071416 0x76003800101fe 0x114059865f0395 0x43428a840c8043)))))) (q (q (q (q (q (w 0x340118583004b 0xbbc010803d0002 0x9e000803715be 0x9c36584250ec5) (w 0x740ef80070a0a 0xa62828006804f 0x8cc1d08419128d 0x8c56f82ef021a)) (q (w 0xa4163884d001a 0x740ef8027007e 0x6600c8007800e 0x5ac3fb81a903fd) (w 0x203c0b1817d0bfe 0x1294072885f0146 0x20407a800d100a 0x7628580010296))) (q (q (w 0x11c427588c50b0d 0xb2c0b5811704f6 0x28c14a80d502fa 0x142c00e813b00f6) (w 0x204006814b002e 0x5e00c8001000e 0x174585819702b9 0x4f405780a3052a)) (q (w 0x40038081001a 0x5e1638017000f 0x1e00b8505000d 0xfdc08b84fd0bed) (w 0x1c00086210346 0xcca00bc0010452 0x66000876101b2 0xe8414682a51501)))) (q (q (q (w 0x1dda00ec4d3106a 0x31c1d78015094e 0x4006800b09ea 0x3a45c486448017) (w 0x2a011c0a1115e 0x8c002400b8a16 0x142c003800d0066 0x7a002c5070016)) (q (w 0x53457f88af02a2 0x1c0028123012a 0x5c1fc40058a16 0x1772005c005001a) (w 0x1c5400180610752 0x345c481190c5e 0x1c06e88af026a 0x4c40a64003807e))) (q (q (w 0x140074017800e 0x8c003400b8016 0x8640a88002801f 0x1400688af001e) (w 0xe003800b006e 0x19bc2ee805b12ed 0x9bc46a8aff1176 0x48c05c80310006)) (q (w 0xe002800d0016 0x2e00080190029 0x3402289db01d9 0x1c45781350002) (w 0x29f40cf89fc801f 0x13404e867b0e2a 0x4d400b806d01a6 0x3c00380dd115e))))) (q (q (q (w 0xa007c0030a0a 0x31c00540158a0a 0x4006833d09ea 0x1400a84810006) (w 0xf409b80248017 0x2aa41778021112a 0x41fe8ad90c12 0x54240800d001e)) (q (w 0x5c00180050016 0x204c0ce85fa8007 0x22b200cc00d0746 0x2c044ea80130802) (w 0x34c119801b003a 0x6a4059806900ce 0x182455482ef0032 0x2b8c5688ad90c6e))) (q (q (w 0x3c00b8003007e 0x140058015001a 0xc0088afe8007 0x52c2404003801e) (w 0x4a40c284110276 0x17415c885f0012 0xa5402b804d008a 0xc04080a3024a)) (w 0x70002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h44 h48 h55 h59 h61 h75 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1153 u31 31) u55 55),(R u44 Z2174 44),Z3615⟩,⟨Z383,(R u82 Z1334 82),(R Z2537 u97 97),Z3849⟩,⟨Z701,(R u126 Z1533 126),(R u126 Z2794 126),Z3958⟩,⟨Z960,(R u34 Z1910 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4091⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1200 32),(R u48 (R u44 Z2240 44) 48),Z3665⟩,⟨(R u65 Z449 65),(R u32 Z1399 32),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2884 u55 55) u64 64),Z4006⟩,⟨(R u82 Z1010 82),(R Z1983 u55 55),Z3337,Z4117⟩⟩,⟨⟨(R u1 Z205 1),Z1251,(R (R Z2325 u111 111) u125 125),Z3761⟩,⟨(R Z534 u15 15),Z1440,Z2664,Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2960 u123 123) u125 125),Z4027⟩,⟨Z1057,Z2074,Z3489,Z4144⟩⟩,⟨⟨Z300,Z1288,(R u63 (R u48 Z2385 48) 63),Z3813⟩,⟨(R u79 Z648 79),Z1481,(R (R Z2722 u55 55) u61 61),Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R u44 Z3085 44),Z4047⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3559,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u119 Z1159 119),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3619⟩,⟨Z405,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z716,(R u126 Z1546 126),(R u127 (R u119 Z2841 119) 127),Z3983⟩,⟨Z970,(R u34 Z1918 34),(R (R u126 Z3229 126) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z126 65),Z1215,Z2276,Z3686⟩,⟨(R Z483 u2 2),(R u32 Z1406 32),Z2623,Z3901⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 (R Z1729 u2 2) 34),Z2897,Z4010⟩,⟨Z1023,(R u48 Z2019 48),Z3382,Z4121⟩⟩,⟨⟨(R u1 Z212 1),Z1262,(R u48 Z2330 48),Z3765⟩,⟨Z602,(R Z1445 u96 96),Z2678,Z3922⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,Z2968,Z4031⟩,⟨Z1069,Z2083,Z3496,Z4148⟩⟩,⟨⟨Z319,(R u18 Z1299 18),(R u63 Z2396 63),Z3828⟩,⟨(R u79 Z656 79),(R (R Z1497 u95 95) u125 125),(R u119 Z2730 119),Z3943⟩,⟨Z926,Z1855,Z3112,Z4054⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3577,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1182,(R (R (R (R Z2221 u75 75) u108 108) u111 111) u123 123),Z3635⟩,⟨(R u1 Z420 1),(R (R Z1388 u75 75) u95 95),(R u98 (R u82 Z2583 82) 98),Z3880⟩,⟨Z721,(R u32 Z1620 32),(R u119 (R Z2855 u103 103) 119),Z3991⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3319,(R Z4107 u103 103)⟩⟩,⟨⟨Z172,(R Z1230 u96 96),(R Z2297 u61 61),Z3722⟩,⟨(R Z509 u66 66),(R u32 Z1413 32),(R u119 Z2639 119),Z3907⟩,⟨(R u79 Z804 79),(R u98 Z1742 98),Z2932,Z4014⟩,⟨Z1037,(R u48 Z2028 48),Z3399,Z4127⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R u48 Z2344 48),Z3786⟩,⟨(R (R Z616 u75 75) u108 108),Z1455,Z2691,(R Z3928 u103 103)⟩,⟨(R u82 Z902 82),(R u44 (R u34 Z1801 34) 44),(R u126 Z2992 126),(R Z4038 u103 103)⟩,⟨Z1075,Z2093,Z3524,Z4154⟩⟩,⟨⟨Z332,(R u82 Z1316 82),(R u48 (R u44 Z2453 44) 48),Z3832⟩,⟨(R u79 Z660 79),(R u32 Z1501 32),Z2756,(R Z3949 u103 103)⟩,⟨Z937,Z1874,(R (R Z3121 u108 108) u123 123),Z4059⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3589,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1191 32),(R u48 (R u44 Z2229 44) 48),Z3644⟩,⟨(R u1 Z426 1),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2597,Z3884⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2878,Z3996⟩,⟨(R u82 Z999 82),Z1959,Z3327,(R Z4111 u103 103)⟩⟩,⟨⟨Z185,Z1242,Z2307,Z3739⟩,⟨Z520,Z1428,Z2653,Z3912⟩,⟨(R (R Z829 u96 96) u112 112),Z1763,(R Z2937 u61 61),(R Z4022 u103 103)⟩,⟨Z1044,Z2064,Z3451,Z4131⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u126 Z2365 126),Z3800⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),Z2697,Z3933⟩,⟨(R u82 Z909 82),(R u44 (R u34 Z1813 34) 44),(R u126 Z3003 126),Z4043⟩,⟨(R u18 Z1082 18),Z2103,Z3540,Z4159⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1325 82),Z2511,Z3841⟩,⟨Z671,Z1508,(R u126 Z2781 126),Z3954⟩,⟨Z948,(R (R Z1900 u97 97) u103 103),(R u126 Z3221 126),Z4063⟩,⟨Z1130,(R u98 Z2161 98),Z3596,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u31 31) u55 55),(R u44 Z2179 44),Z3616⟩,⟨Z401,Z1341,(R Z2538 u97 97),Z3854⟩,⟨Z702,(R u126 Z1535 126),Z2802,Z3959⟩,⟨Z961,(R u34 Z1911 34),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1202 32),(R u48 (R u44 Z2241 44) 48),Z3680⟩,⟨(R u65 Z450 65),(R u32 Z1400 32),(R (R Z2619 u55 55) u59 59),Z3898⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R u119 Z2886 119),Z4007⟩,⟨(R u82 Z1011 82),(R Z1984 u55 55),Z3339,Z4118⟩⟩,⟨⟨(R u1 Z206 1),Z1254,(R (R Z2326 u111 111) u125 125),Z3762⟩,⟨Z565,(R Z1441 u96 96),Z2665,Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),Z1770,(R (R Z2961 u123 123) u125 125),Z4028⟩,⟨Z1058,Z2076,Z3491,Z4145⟩⟩,⟨⟨Z307,(R u18 Z1290 18),(R u63 (R u48 Z2388 48) 63),Z3817⟩,⟨Z650,Z1490,(R (R Z2724 u55 55) u61 61),Z3938⟩,⟨Z917,(R u98 Z1841 98),(R u44 Z3087 44),Z4048⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3572,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1167,(R (R (R Z2218 u75 75) u108 108) u111 111),Z3620⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z718,(R Z1547 u96 96),(R u127 (R u119 Z2843 119) 127),Z3984⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1224,Z2281,Z3688⟩,⟨Z486,(R u32 Z1407 32),(R u119 Z2626 119),Z3902⟩,⟨(R u32 Z794 32),(R u98 Z1735 98),(R Z2911 u128 128),Z4011⟩,⟨Z1025,(R u48 Z2020 48),Z3384,Z4122⟩⟩,⟨⟨(R u65 Z225 65),Z1264,(R u48 Z2331 48),Z3773⟩,⟨(R (R Z613 u75 75) u108 108),(R Z1446 u96 96),Z2681,Z3923⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1795 u97 97) u103 103),Z2969,Z4032⟩,⟨Z1070,Z2086,Z3498,Z4149⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1302 18),(R u63 Z2399 63),Z3829⟩,⟨(R u79 Z657 79),(R Z1498 u125 125),Z2733,Z3944⟩,⟨Z934,Z1866,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4055⟩,⟨(R u82 Z1113 82),(R u44 (R u34 Z2128 34) 44),Z3579,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1184 32),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3637⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨Z722,(R u32 Z1623 32),Z2859,(R Z3993 u103 103)⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z3321,(R Z4108 u103 103)⟩⟩,⟨⟨Z173,Z1235,(R Z2299 u61 61),Z3726⟩,⟨(R Z510 u66 66),Z1418,(R Z2644 u123 123),Z3908⟩,⟨(R u79 Z805 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2933 u59 59) u61 61),Z4017⟩,⟨Z1038,(R u48 Z2031 48),Z3417,Z4128⟩⟩,⟨⟨(R u65 Z233 65),Z1273,(R Z2354 u62 62),Z3787⟩,⟨Z618,Z1464,Z2693,Z3929⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z2995,Z4039⟩,⟨Z1076,Z2094,Z3536,Z4155⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1319 82),(R (R u48 Z2459 48) u64 64),Z3833⟩,⟨Z663,(R u32 Z1502 32),Z2757,Z3950⟩,⟨Z938,Z1877,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4060⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3591,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1196 32),(R u48 (R u44 Z2230 44) 48),Z3649⟩,⟨(R u65 Z437 65),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2598,Z3885⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2880 u55 55) u64 64),Z3997⟩,⟨(R u82 Z1000 82),Z1962,Z3328,(R Z4112 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),Z1245,Z2309,Z3745⟩,⟨Z522,Z1429,Z2654,Z3913⟩,⟨Z830,Z1764,(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨Z1046,Z2065,Z3456,Z4141⟩⟩,⟨⟨Z275,Z1282,(R u126 Z2374 126),Z3803⟩,⟨(R u79 Z645 79),(R (R Z1473 u31 31) u61 61),Z2700,Z3934⟩,⟨(R u82 Z910 82),(R u44 (R u34 Z1814 34) 44),(R u126 Z3004 126),Z4044⟩,⟨(R u18 Z1083 18),Z2106,Z3542,Z4160⟩⟩,⟨⟨Z369,(R u82 Z1329 82),Z2512,Z3845⟩,⟨Z691,(R u32 Z1512 32),(R u126 Z2787 126),Z3955⟩,⟨Z949,(R (R Z1901 u97 97) u103 103),(R u126 Z3222 126),(R Z4079 u103 103)⟩,⟨Z1132,(R u98 Z2163 98),Z3602,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u55 55),Z2185,Z3617⟩,⟨Z402,Z1343,(R Z2539 u97 97),Z3858⟩,⟨Z704,(R u126 Z1536 126),(R u127 (R u119 Z2834 119) 127),Z3981⟩,⟨Z963,(R u34 Z1916 34),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4095⟩⟩,⟨⟨(R u65 Z117 65),Z1211,(R u48 (R u44 Z2242 44) 48),Z3682⟩,⟨(R u65 Z452 65),(R u32 Z1401 32),(R (R Z2620 u55 55) u59 59),Z3899⟩,⟨(R u32 Z789 32),(R u34 Z1715 34),(R u119 Z2888 119),Z4008⟩,⟨(R u82 Z1012 82),Z2011,Z3341,Z4119⟩⟩,⟨⟨(R u1 Z207 1),Z1259,(R (R Z2328 u111 111) u125 125),Z3763⟩,⟨(R u44 Z581 44),(R Z1442 u96 96),Z2671,Z3920⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R (R Z2964 u123 123) u125 125),Z4029⟩,⟨Z1063,Z2077,Z3493,Z4146⟩⟩,⟨⟨Z310,(R u18 Z1293 18),(R u63 (R u48 Z2390 48) 63),Z3823⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨Z922,Z1852,(R u44 Z3091 44),Z4051⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z3574,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u119 Z1171 119),(R (R (R (R Z2219 u75 75) u108 108) u111 111) u123 123),Z3632⟩,⟨(R u1 Z415 1),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z719,(R u32 Z1617 32),(R u127 (R u119 Z2847 119) 127),Z3985⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z3317,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2283,Z3697⟩,⟨Z497,(R u32 Z1411 32),(R u119 Z2627 119),Z3904⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1736 98),Z2912,Z4012⟩,⟨Z1027,Z2021,Z3392,Z4125⟩⟩,⟨⟨(R u65 Z227 65),Z1265,(R u48 Z2333 48),Z3774⟩,⟨(R (R Z614 u75 75) u108 108),Z1447,Z2682,Z3924⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R Z2990 u62 62),Z4034⟩,⟨Z1072,Z2088,Z3517,Z4150⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1303 18),(R u48 (R u44 Z2446 44) 48),Z3830⟩,⟨(R u79 Z658 79),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z3945⟩,⟨Z935,Z1867,(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨(R u82 Z1114 82),(R u44 (R u34 Z2131 34) 44),Z3582,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z1187 32),(R u48 (R u44 Z2224 44) 48),Z3639⟩,⟨(R u1 Z423 1),(R (R (R Z1390 u75 75) u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3882⟩,⟨(R u79 Z752 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2872,(R Z3994 u103 103)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3324,(R Z4109 u103 103)⟩⟩,⟨⟨Z175,Z1236,(R Z2300 u61 61),Z3733⟩,⟨(R Z511 u66 66),Z1423,Z2647,Z3910⟩,⟨(R u79 Z808 79),Z1746,(R (R Z2934 u59 59) u61 61),Z4018⟩,⟨Z1039,Z2053,Z3422,Z4129⟩⟩,⟨⟨(R u65 Z237 65),Z1274,(R u126 Z2361 126),Z3789⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2694,Z3930⟩,⟨(R u82 Z906 82),(R u44 (R u34 Z1810 34) 44),(R u126 Z2997 126),Z4040⟩,⟨(R u18 Z1077 18),Z2096,Z3538,Z4156⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1322 82),Z2488,Z3835⟩,⟨Z664,(R u32 Z1503 32),(R Z2778 u62 62),Z3951⟩,⟨Z940,Z1886,(R (R Z3123 u108 108) u128 128),Z4061⟩,⟨Z1126,(R u98 Z2152 98),Z3593,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1197 32),(R u48 (R u44 Z2235 44) 48),Z3651⟩,⟨(R u65 Z440 65),Z1394,Z2610,Z3886⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),Z3998⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),Z3333,Z4114⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2320,Z3756⟩,⟨Z528,Z1430,Z2655,Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2948,Z4024⟩,⟨Z1048,Z2067,Z3458,Z4142⟩⟩,⟨⟨Z287,Z1285,(R u126 Z2375 126),Z3806⟩,⟨(R u79 Z646 79),Z1478,Z2710,Z3935⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z3015,Z4045⟩,⟨(R u18 Z1087 18),Z2109,Z3543,Z4162⟩⟩,⟨⟨Z377,(R u82 Z1331 82),Z2513,Z3847⟩,⟨Z694,(R u32 Z1514 32),(R u126 Z2788 126),Z3956⟩,⟨Z951,Z1905,(R u126 Z3223 126),Z4081⟩,⟨Z1141,(R Z2166 u108 108),Z3613,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1158,(R Z2196 u59 59),Z3618⟩,⟨Z403,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z715,(R u126 Z1545 126),(R u127 (R u119 Z2837 119) 127),Z3982⟩,⟨Z966,(R u34 Z1917 34),(R u126 (R Z3228 u125 125) 126),Z4097⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R u44 Z2247 44),Z3684⟩,⟨(R Z455 u75 75),Z1403,(R u119 Z2621 119),Z3900⟩,⟨(R u32 Z791 32),(R u34 Z1716 34),(R u119 Z2889 119),Z4009⟩,⟨Z1021,(R u48 Z2013 48),Z3357,Z4120⟩⟩,⟨⟨(R u1 Z211 1),Z1260,Z2329,Z3764⟩,⟨(R u44 Z585 44),(R Z1443 u96 96),Z2673,Z3921⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2965,Z4030⟩,⟨Z1064,Z2080,Z3495,Z4147⟩⟩,⟨⟨Z316,(R u18 Z1297 18),(R u63 Z2394 63),Z3826⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),(R u119 Z2727 119),Z3942⟩,⟨Z924,Z1854,(R (R Z3093 u59 59) u64 64),(R Z4053 u103 103)⟩,⟨(R u82 Z1107 82),(R u44 (R u34 Z2119 34) 44),Z3575,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1176 u95 95),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3633⟩,⟨(R u1 Z417 1),Z1369,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z720,(R u32 Z1618 32),(R u127 (R u119 Z2850 119) 127),Z3986⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3318,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1229 u96 96),Z2285,Z3704⟩,⟨Z498,(R u32 Z1412 32),Z2630,(R Z3906 u103 103)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1739 98),Z2921,Z4013⟩,⟨Z1032,(R u48 Z2025 48),Z3397,Z4126⟩⟩,⟨⟨(R u65 Z231 65),Z1267,(R u48 Z2342 48),Z3784⟩,⟨(R (R Z615 u75 75) u108 108),Z1452,Z2690,Z3926⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R Z2991 u62 62),Z4036⟩,⟨Z1074,Z2091,Z3519,Z4153⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1306 18),(R u48 (R u44 Z2448 44) 48),Z3831⟩,⟨(R u79 Z659 79),Z1500,Z2753,Z3947⟩,⟨Z936,Z1868,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4058⟩,⟨(R u82 Z1115 82),(R u44 (R u34 Z2132 34) 44),Z3587,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1190 32),(R u48 (R u44 Z2228 44) 48),Z3641⟩,⟨(R u1 Z424 1),(R (R Z1391 u75 75) u123 123),Z2594,Z3883⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2875,Z3995⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z3325,(R Z4110 u103 103)⟩⟩,⟨⟨Z184,Z1239,(R Z2302 u61 61),Z3735⟩,⟨Z515,Z1424,Z2652,Z3911⟩,⟨Z814,Z1752,(R (R Z2935 u59 59) u61 61),Z4020⟩,⟨Z1043,Z2056,Z3428,Z4130⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u126 Z2363 126),Z3799⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),Z2696,Z3932⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R u126 Z2998 126),Z4042⟩,⟨(R u18 Z1081 18),Z2102,Z3539,Z4158⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1323 82),Z2499,Z3837⟩,⟨Z669,Z1506,(R Z2779 u62 62),Z3953⟩,⟨Z941,Z1898,(R u126 Z3220 126),Z4062⟩,⟨Z1129,(R u98 Z2160 98),Z3595,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1199 32),(R u48 (R u44 Z2236 44) 48),Z3661⟩,⟨(R u65 Z441 65),(R u32 Z1395 32),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2883 u55 55) u64 64),Z4005⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),Z3335,Z4116⟩⟩,⟨⟨Z194,Z1248,(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨Z532,Z1436,Z2656,Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z1051,Z2070,Z3488,Z4143⟩⟩,⟨⟨Z288,Z1286,(R Z2377 u112 112),Z3810⟩,⟨(R u79 Z647 79),Z1479,(R (R Z2721 u55 55) u61 61),Z3936⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z3071,Z4046⟩,⟨(R u18 Z1088 18),(R Z2111 u97 97),Z3553,Z4163⟩⟩,⟨⟨Z378,(R u82 Z1332 82),Z2525,Z3848⟩,⟨Z695,(R Z1525 u62 62),(R u126 Z2793 126),Z3957⟩,⟨Z952,(R u34 Z1906 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4083⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3614,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
