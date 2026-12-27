import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 136354006204616) (lf 3211577)) (node (lf 936828446616682632) (lf 136902151184553) (lf 1117020816129196200) (lf 3416479)) (node (lf 12550627475) (lf 106115557171361) (lf 134706483585203) (lf 1966192)) (node (lf 11342766217) (lf 1504246261309030414) (lf 139104664527037) (lf 11342766217))) (node (node (lf 11208417415) (lf 1499191) (lf 68725718556701) (lf 3227973)) (node (lf 14161207443) (lf 103916399583387) (lf 129758144315562) (lf 102264782405656)) (node (lf 2214813719) (lf 6912794631) (lf 13724936101522781667380) (lf 138555109113976)) (node (lf 1417261) (lf 132505178595533) (lf 8658034753) (lf 1417261))) (node (node (lf 13624254603) (lf 1107986675685277846) (lf 16242262243) (lf 3539287)) (node (lf 3691175955) (lf 68723839311925) (lf 130307900154029) (lf 138548935098396)) (node (lf 88521223381137) (lf 14564335817) (lf 16712130803) (lf 88521223381137)) (node (lf 1392782) (lf 133055135768722) (lf 3211529) (lf 1392782))) (node (node (lf 5301739535) (lf 66524816023593) (lf 1908841) (lf 3482023)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 16175169768) (lf 138550948364346)) (node (lf 11342766215) (lf 5436448843) (lf 136905775456441) (lf 11342766215)) (node (lf 63225878437907) (lf 9003002018649834406036) (lf 3326245) (lf 63225878437907)))) (node (node (node (lf 9799024774) (lf 7852204085) (lf 14967087259) (lf 3473723)) (node (lf 1204243) (lf 9150449853405433594024) (lf 58830516477995) (lf 3441023)) (node (lf 103914654638235) (lf 12953551008) (lf 1108019665061036242) (lf 128658296356966)) (node (lf 1400875) (lf 122609573945487) (lf 139104597409980) (lf 1400875))) (node (node (lf 84122371432583) (lf 1396146674501828630) (lf 16980353229) (lf 3342667)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 68727060930667) (lf 131951596797976)) (node (lf 157232310468630) (lf 113263121064070) (lf 136905641320629) (lf 157232310468630)) (node (lf 7315267629) (lf 132505178595473) (lf 3195139) (lf 7315267629))) (node (node (lf 11476885643) (lf 35737953558581) (lf 1612345848116068390) (lf 3309923)) (node (lf 450583) (lf 106115557187765) (lf 139104127393965) (lf 1490998)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 16577880247) (lf 88521156264080)) (node (lf 62126769446957) (lf 6241853525) (lf 3244315) (lf 62126769446957))) (node (node (lf 9731956875) (lf 101717107974297) (lf 66528037642313) (lf 3539315)) (node (lf 7969822190145161576584) (lf 7084401006900703232156) (lf 64329148555347) (lf 128655746220096)) (node (lf 12282290311) (lf 7315628109) (lf 1121531563521933528) (lf 12282290311)) (node (lf 100617462112403) (lf 188022394601542) (lf 3244331) (lf 100617462112403)))) (node (node (node (lf 2617368583) (lf 12416622771) (lf 14967005339) (lf 3375425)) (node (lf 5570224147) (lf 33539064487979) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 103914386186381) (lf 1745097) (lf 1108019114164240562) (lf 138553901154406)) (node (lf 12550774955) (lf 999912930287337614) (lf 1139544861982818492) (lf 12550774955))) (node (node (lf 900803498022609030) (lf 101717107957911) (lf 139103053652125) (lf 3490127)) (node (lf 99516339658901) (lf 35738222026805) (lf 68727060930605) (lf 102265050841116)) (node (lf 1318945) (lf 7047028807) (lf 139104933028053) (lf 1318945)) (node (lf 12684992653) (lf 1080978823225868432) (lf 3293443) (lf 12684992653))) (node (node (lf 86321394720907) (lf 66524816023607) (lf 128108608413863) (lf 3391851)) (node (lf 83573018345606) (lf 103916399665309) (lf 1135039063399170220) (lf 136351656640566)) (node (lf 1482925) (lf 13893214411) (lf 70926621122617) (lf 1482925)) (node (lf 11216124826914660876304) (lf 14832804051) (lf 3473695) (lf 11216124826914660876304))) (node (node (lf 13892722831) (lf 136902151184567) (lf 132506789404873) (lf 3252619)) (node (lf 3959644179) (lf 1581121) (lf 1666395641519816754) (lf 138551351017536)) (node (lf 1384489) (lf 13758980237) (lf 1121530463204868280) (lf 1384489)) (node (lf 102816619585683) (lf 1777753) (lf 3309875) (lf 102816619585683)))) (node (node (node (lf 13355786375) (lf 12685090997) (lf 122060556288154) (lf 3522881)) (node (lf 10403094675) (lf 1414163272303001626) (lf 129207851638955) (lf 1179664)) (node (lf 8117414157133615939732) (lf 5302198343) (lf 68727597867093) (lf 133057014022256)) (node (lf 12550758539) (lf 44535523123217) (lf 8658067577) (lf 12550758539))) (node (node (lf 2885902347) (lf 135801968418983) (lf 194621209395299) (lf 3342675)) (node (lf 1677910035) (lf 68723570860085) (lf 132507057873101) (lf 126454307012636)) (node (lf 2214797329) (lf 14027399367) (lf 1135043461982863540) (lf 2214797329)) (node (lf 11476983951) (lf 1522279351851835410) (lf 3482023) (lf 11476983951))) (node (node (lf 918828892453707914) (lf 35737953542169) (lf 1108013067185963174) (lf 3342701)) (node (lf 84628054144109948558278664) (lf 139100906021021) (lf 13577380161132188794928) (lf 1523770)) (node (lf 56628540137479) (lf 13893197963) (lf 13872528070710125068344) (lf 56628540137479)) (node (lf 32439150206995) (lf 16443449557) (lf 3195173) (lf 32439150206995))) (node (node (lf 88520417992845) (lf 106115288703129) (lf 136905372803273) (lf 3187075)) (node (lf 10537361555) (lf 11806492703664571351088) (lf 135806129692883) (lf 136353267253326)) (node (lf 3288670217) (lf 15906480269) (lf 14020102025498824900668) (lf 3288670217)) (node (lf 837769598330101906) (lf 5973286937) (lf 3424567) (lf 837769598330101906))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 119311240331416) (lf 3359035)) (node (lf 936836693155233932) (lf 136902151184537) (lf 1117024664621220008) (lf 3359103)) (node (lf 12550627467) (lf 106115490054304) (lf 135805995344051) (lf 1982578)) (node (lf 15637749927) (lf 1504245711217672206) (lf 139104664395965) (lf 15637749927))) (node (node (lf 13355901063) (lf 31339772796967) (lf 1567303803253391388) (lf 3293509)) (node (lf 12013756563) (lf 102816351084699) (lf 1062978719843958954) (lf 113259898847256)) (node (lf 2214813711) (lf 127007486189767) (lf 13724936103172250435636) (lf 2214813711)) (node (lf 3288703019) (lf 114912858316945) (lf 8657969217) (lf 3288703019))) (node (node (lf 10403045515) (lf 1107986675685179542) (lf 1892455) (lf 3244381)) (node (lf 188435) (lf 68723839311917) (lf 139104396091597) (lf 102266795671606)) (node (lf 106113677893785) (lf 15638077641) (lf 16712130791) (lf 106113677893785)) (node (lf 1360014) (lf 5973385299) (lf 3244303) (lf 1360014))) (node (node (lf 5301723147) (lf 66524816023577) (lf 66528037642343) (lf 3391859)) (node (lf 7969714099905612644488) (lf 139101174472861) (lf 16175169744) (lf 113262583201856)) (node (lf 15503532199) (lf 6241755211) (lf 136905641238745) (lf 15503532199)) (node (lf 11289668611578937106450) (lf 5973368855) (lf 3162407) (lf 11289668611578937106450)))) (node (node (node (lf 1105927) (lf 4094074901) (lf 14832787611) (lf 3506491)) (node (lf 1812111379) (lf 9150418326558640242840) (lf 1630362445917470794) (lf 3473791)) (node (lf 121506840682651) (lf 12953518240) (lf 1108019665061036210) (lf 131956831289446)) (node (lf 58827831877675) (lf 999913480378728646) (lf 139104597278908) (lf 58827831877675))) (node (node (lf 110511187370119) (lf 1396146674501730326) (lf 14832738461) (lf 3359055)) (node (lf 46732801122323) (lf 103366643761306) (lf 62129722712141) (lf 136349643374616)) (node (lf 157232310468622) (lf 126457260597382) (lf 139104664576213) (lf 157232310468622)) (node (lf 7315365933) (lf 132505178579089) (lf 3227907) (lf 7315365933))) (node (node (lf 13624369291) (lf 66524279136309) (lf 1612345298024710182) (lf 3424615)) (node (lf 3691175943) (lf 106115557187757) (lf 1135039063399416012) (lf 126456051843126)) (node (lf 160532187676712) (lf 1663051) (lf 16577781943) (lf 160532187676712)) (node (lf 35737416572945) (lf 7852466261) (lf 3359007) (lf 35737416572945))) (node (node (lf 113809185431691) (lf 136901614297269) (lf 66528037642281) (lf 3277173)) (node (lf 7969822190145161560200) (lf 9298023808194401697964) (lf 64329148555315) (lf 131954281152576)) (node (lf 15503646887) (lf 14027432139) (lf 1121531563521933496) (lf 15503646887)) (node (lf 133602945179827) (lf 188022394601494) (lf 3309867) (lf 133602945179827)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 14966939803) (lf 3408193)) (node (lf 3422773267) (lf 33539064487963) (lf 130307900334283) (lf 100065222246416)) (node (lf 121506840682637) (lf 1745101) (lf 2007157) (lf 131957099724906)) (node (lf 11611234443) (lf 1712209) (lf 3129472) (lf 11611234443))) (node (node (lf 900812294652502150) (lf 135802102669491) (lf 1827023) (lf 3211601)) (node (lf 117108525703317) (lf 35738222026797) (lf 13429734148749316948012) (lf 105563585773596)) (node (lf 2214830105) (lf 5973352521) (lf 139104933028021) (lf 2214830105)) (node (lf 15906349229) (lf 1728595) (lf 3326211) (lf 15906349229))) (node (node (lf 95118293082253) (lf 31339772715033) (lf 135805190037671) (lf 3457387)) (node (lf 100065692762246) (lf 139100906021045) (lf 1974385) (lf 138550679928886)) (node (lf 12081004712) (lf 15772262603) (lf 70926621024313) (lf 12081004712)) (node (lf 1466419) (lf 16443416787) (lf 3490079) (lf 1466419))) (node (node (lf 13892706443) (lf 101717107875993) (lf 132506789404841) (lf 3375481)) (node (lf 3959644171) (lf 35738222010417) (lf 1666395641519685682) (lf 1687630)) (node (lf 3288670247) (lf 14832771277) (lf 2072701) (lf 3288670247)) (node (lf 133603213631667) (lf 8120901717) (lf 3391797) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 16443187381) (lf 120960373571738) (lf 3547567)) (node (lf 12013707411) (lf 1414163272302936090) (lf 129758144512202) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 6912811079) (lf 68727597867061) (lf 136355548954736)) (node (lf 15772115115) (lf 62127843434513) (lf 8658067569) (lf 15772115115))) (node (node (lf 5033385995) (lf 135801968320663) (lf 133606435250403) (lf 3424599)) (node (lf 3691192343) (lf 68723570860077) (lf 132507057873069) (lf 128653330300956)) (node (lf 4362346521) (lf 14564270279) (lf 1117027414004367540) (lf 4362346521)) (node (lf 11409866894) (lf 16309199059) (lf 3514795) (lf 11409866894))) (node (node (lf 1171471) (lf 66524816023605) (lf 1044962122311188646) (lf 3285391)) (node (lf 84628054252200188107210772) (lf 106115557138589) (lf 13577380161131920359472) (lf 126456320278586)) (node (lf 1324087979945549830) (lf 15772246155) (lf 13872528070709319761976) (lf 1324087979945549830)) (node (lf 63225878454323) (lf 16443482325) (lf 3227941) (lf 63225878454323))) (node (node (lf 114909770817679) (lf 136902151184565) (lf 136905372803241) (lf 3219847)) (node (lf 102814874558603) (lf 11806492703664571351072) (lf 135806129692851) (lf 138552290541646)) (node (lf 7046832169) (lf 1695823) (lf 14020102025498824769596) (lf 7046832169)) (node (lf 1089973376620331187) (lf 8120901657) (lf 3473719) (lf 1089973376620331187))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 14967087315) (lf 3391803)) (node (lf 936836693155233928) (lf 136901614182553) (lf 1925227) (lf 3383707)) (node (lf 837755303000948874) (lf 12953551032) (lf 135805995212979) (lf 2031736)) (node (lf 15637881001) (lf 114912858300559) (lf 139104127525053) (lf 15637881001))) (node (node (lf 13356032135) (lf 31339772796951) (lf 16980353237) (lf 3342661)) (node (lf 14161240211) (lf 846779546229620890) (lf 129207784521898) (lf 1245208)) (node (lf 2214780943) (lf 113812943986823) (lf 139104933028083) (lf 2214780943)) (node (lf 4094009387) (lf 132505178595529) (lf 3162371) (lf 4094009387))) (node (node (lf 11476787339) (lf 1107986125593821334) (lf 1612345848116297798) (lf 3318163)) (node (lf 3691175943) (lf 68723839311901) (lf 139104396091565) (lf 105565330604086)) (node (lf 106113677893777) (lf 15638143177) (lf 16712130743) (lf 106113677893777)) (node (lf 11409866894) (lf 6241820755) (lf 3277077) (lf 11409866894))) (node (node (lf 5301723143) (lf 94300641436780481642561560) (lf 66527500755017) (lf 3424627)) (node (lf 7969822190145161576596) (lf 139100905971869) (lf 16175136976) (lf 1572928)) (node (lf 100616656707719) (lf 7315497035) (lf 136905641238713) (lf 100616656707719)) (node (lf 11289920815357093109778) (lf 5973270551) (lf 3211559) (lf 11289920815357093109778)))) (node (node (node (lf 1006706695) (lf 7852236853) (lf 14832722075) (lf 3522875)) (node (lf 1812127763) (lf 9150449853405299277976) (lf 1630362445917470762) (lf 3506559)) (node (lf 86322065875085) (lf 178126521466952) (lf 1108019665060905138) (lf 133056342933606)) (node (lf 58827831861259) (lf 999913480378728590) (lf 139104060407996) (lf 58827831861259))) (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 16980353181) (lf 3440975)) (node (lf 10182981059645553156114) (lf 102816283967642) (lf 68726792478765) (lf 138548666662936)) (node (lf 157232310435854) (lf 1646665) (lf 139104664576181) (lf 157232310435854)) (node (lf 12684992683) (lf 132505178546321) (lf 3260675) (lf 12684992683))) (node (node (lf 13624500363) (lf 35737953558569) (lf 128108608643239) (lf 3457383)) (node (lf 100615582834835) (lf 106115557187741) (lf 1080994218401956012) (lf 128655075131446)) (node (lf 1417385) (lf 58829174300683) (lf 1117028513516142774) (lf 1417385)) (node (lf 62126769446953) (lf 7852499029) (lf 3408159) (lf 62126769446953))) (node (node (lf 9731956871) (lf 106115288719529) (lf 13282196226605859799080) (lf 3309941)) (node (lf 1269787) (lf 9298010295745849426076) (lf 64329148424243) (lf 133053792796736)) (node (lf 15503515783) (lf 14832738507) (lf 1121531563521802424) (lf 15503515783)) (node (lf 102816485367955) (lf 188022394503190) (lf 3211569) (lf 102816485367955)))) (node (node (node (lf 4764917767) (lf 12148170901) (lf 122060556353738) (lf 3440961)) (node (lf 5570256915) (lf 32439015923739) (lf 130307900334251) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 68727597867123) (lf 136355146301546)) (node (lf 15772000427) (lf 62127843434573) (lf 2023647) (lf 15772000427))) (node (node (lf 1812062219) (lf 101717107859607) (lf 1859683) (lf 3244369)) (node (lf 954862087519248530) (lf 35738222026781) (lf 13429788193594314162220) (lf 113260167282716)) (node (lf 2214830097) (lf 7047094345) (lf 136905641074869) (lf 2214830097)) (node (lf 15906218125) (lf 7718215763) (lf 3350935) (lf 15906218125))) (node (node (lf 112710479126669) (lf 66524279136297) (lf 135805189808295) (lf 3539307)) (node (lf 1253401) (lf 103916399599773) (lf 13577380161132188991568) (lf 105565599039546)) (node (lf 1368103) (lf 13758980235) (lf 13872528070710125199448) (lf 1368103)) (node (lf 32439284441139) (lf 14295916693) (lf 3522847) (lf 32439284441139))) (node (node (lf 13892706439) (lf 136901614297257) (lf 136904835915977) (lf 3424633)) (node (lf 10404224881745549475850) (lf 35738222010401) (lf 1666395090623021106) (lf 126457662455886)) (node (lf 3825541159) (lf 15906513101) (lf 68727329366109) (lf 3825541159)) (node (lf 133602945163411) (lf 5973385241) (lf 3359031) (lf 133602945163411)))) (node (node (node (lf 11208351879) (lf 12685058197) (lf 122059885199514) (lf 3178821)) (node (lf 10403111059) (lf 1414162721943142426) (lf 129758144512170) (lf 131951059927056)) (node (lf 8117414155484147122316) (lf 6912860231) (lf 66528305913909) (lf 138554572243056)) (node (lf 15771984011) (lf 12396576851988690042896) (lf 8658067521) (lf 15771984011))) (node (node (lf 5033517067) (lf 828762948696850582) (lf 15705358563) (lf 3473751)) (node (lf 204823) (lf 68723570860061) (lf 139104127639757) (lf 131951865233436)) (node (lf 4362346513) (lf 15638012103) (lf 1135041812513849524) (lf 4362346513)) (node (lf 1392806) (lf 14295916691) (lf 3547567) (lf 1392806))) (node (node (lf 1140973579) (lf 66524279119897) (lf 1108013067185733798) (lf 3375473)) (node (lf 84628054252200188107210760) (lf 139101174472885) (lf 132507057856721) (lf 128655343566906)) (node (lf 1324114368224616454) (lf 1053955576194228362) (lf 136905775554745) (lf 1324114368224616454)) (node (lf 32439284424723) (lf 14832803989) (lf 3260709) (lf 32439284424723))) (node (node (lf 720655664502898824) (lf 136901614280857) (lf 136904835670185) (lf 3375485)) (node (lf 10537361547) (lf 11806492703664571285536) (lf 134706483716307) (lf 1884262)) (node (lf 7046897705) (lf 1504246261309063238) (lf 14020102025498287898684) (lf 7046897705)) (node (lf 1089971177462849682) (lf 136903762026649) (lf 3506487) (lf 1089971177462849682))))) (node (node (node (node (lf 1204363) (lf 4094107701) (lf 14967087307) (lf 3440955)) (node (lf 936836693155217544) (lf 7084382990303170461848) (lf 59930564976683) (lf 3408255)) (node (lf 1286173) (lf 106115490054304) (lf 133605898215603) (lf 2064508)) (node (lf 1044936279962468488) (lf 114912858267791) (lf 139104597410012) (lf 1044936279962468488))) (node (node (lf 9740205152083120300038) (lf 1396146674501828646) (lf 14832803997) (lf 3244363)) (node (lf 14161436819) (lf 103366643826858) (lf 1941613) (lf 126454038577176)) (node (lf 1812127759) (lf 127007486173319) (lf 136905641320661) (lf 1812127759)) (node (lf 4094042157) (lf 114912858284177) (lf 3187075) (lf 4094042157))) (node (node (lf 13624270987) (lf 1515577) (lf 1612345848116297766) (lf 3514795)) (node (lf 188423) (lf 68723570745373) (lf 132507057627309) (lf 113261912113206)) (node (lf 106113677861009) (lf 14564270217) (lf 16577880295) (lf 106113677861009)) (node (lf 35737416605713) (lf 7852433491) (lf 3490073) (lf 35737416605713))) (node (node (lf 9961593089371192508422) (lf 106115288719541) (lf 66527500754985) (lf 3473779)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 1990771) (lf 126456722931776)) (node (lf 127005875314855) (lf 6241787981) (lf 136904835801273) (lf 127005875314855)) (node (lf 102816619602099) (lf 5570617367) (lf 3309863) (lf 102816619602099)))) (node (node (node (lf 1543626759) (lf 93091568025198314593337364) (lf 14967005387) (lf 3350935)) (node (lf 3422740499) (lf 1531963) (lf 1630362445917274154) (lf 3539327)) (node (lf 103914386186389) (lf 1679561) (lf 1099011914909499570) (lf 136354877866086)) (node (lf 1342130966025822218) (lf 999913480378695822) (lf 1139544861982818492) (lf 1342130966025822218))) (node (node (lf 110511187435657) (lf 101717107957927) (lf 139103053717661) (lf 3457359)) (node (lf 86321931657363) (lf 1548349) (lf 68727060930637) (lf 100066027552796)) (node (lf 157231907782670) (lf 5973286983) (lf 134706483601589) (lf 157231907782670)) (node (lf 15906218155) (lf 941365585509941392) (lf 3285391) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 35737953558553) (lf 135805324288167) (lf 3342697)) (node (lf 100615582834823) (lf 139101174472891) (lf 1135037413930401964) (lf 131953610063926)) (node (lf 1482921) (lf 1486246156249423882) (lf 2039929) (lf 1482921)) (node (lf 62126769446929) (lf 14564368595) (lf 3440927) (lf 62126769446929))) (node (node (lf 113809185431687) (lf 106115288719513) (lf 136905372803303) (lf 3342709)) (node (lf 3959660571) (lf 9298023808193998979228) (lf 1666395641519816786) (lf 136352327729216)) (node (lf 1035927981128999046) (lf 15906480331) (lf 1121531562716496056) (lf 1035927981128999046)) (node (lf 133603213615283) (lf 188021991850006) (lf 3277107) (lf 133603213615283)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 122060556353690) (lf 3506497)) (node (lf 5570453523) (lf 1414163272303001642) (lf 130307900137643) (lf 113259361976336)) (node (lf 8117288054694580748428) (lf 1630279) (lf 68727329415221) (lf 138554169589866)) (node (lf 129205167038635) (lf 62127843434569) (lf 2015454) (lf 129205167038635))) (node (node (lf 2885804043) (lf 100617327796375) (lf 63229100089443) (lf 3342673)) (node (lf 1237015) (lf 68723839311931) (lf 139104396091627) (lf 1277980)) (node (lf 4362346525) (lf 7047159881) (lf 139104664330421) (lf 4362346525)) (node (lf 1062952877763674252) (lf 7718199315) (lf 3449251) (lf 1062952877763674252))) (node (node (lf 918820095555379338) (lf 66524279136281) (lf 1108013067185963206) (lf 3244397)) (node (lf 48932092911641) (lf 139100906021037) (lf 13577380161132188991536) (lf 113262180548666)) (node (lf 56628540153895) (lf 15772278987) (lf 13872528070710125199416) (lf 56628540153895)) (node (lf 63225610018867) (lf 14832836821) (lf 3178789) (lf 63225610018867))) (node (node (lf 927820697673220230) (lf 136901614297241) (lf 136904835915945) (lf 3449251)) (node (lf 102814874558611) (lf 35737953509409) (lf 135806129692899) (lf 131955220676686)) (node (lf 3825606697) (lf 15906611405) (lf 14020102025498824900700) (lf 3825606697)) (node (lf 133603213598867) (lf 8120901705) (lf 3408183) (lf 133603213598867)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 1810525) (lf 3195205)) (node (lf 12013723795) (lf 103916399648939) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 5302181895) (lf 13724918087124272185396) (lf 136355683172466)) (node (lf 1053944578930204810) (lf 12396716465226405969936) (lf 8658034801) (lf 1053944578930204810))) (node (node (lf 11476770955) (lf 1107986675685277862) (lf 16242229475) (lf 3490135)) (node (lf 3691192343) (lf 35738221977629) (lf 139104127639725) (lf 136349911810076)) (node (lf 35736342700049) (lf 13490512009) (lf 1135043461982617780) (lf 35736342700049)) (node (lf 11409866894) (lf 16309182611) (lf 3383707) (lf 11409866894))) (node (node (lf 1140973575) (lf 35737953443865) (lf 1108012517094375590) (lf 3457393)) (node (lf 119307817394327) (lf 106115557073053) (lf 132506990739664) (lf 136351925076026)) (node (lf 12282306727) (lf 1679437) (lf 136905775456473) (lf 12282306727)) (node (lf 63225878470707) (lf 16443416725) (lf 3309861) (lf 63225878470707))) (node (node (lf 7674566190327676371080) (lf 106115288604825) (lf 1080992019110232232) (lf 3391869)) (node (lf 12550643867) (lf 11806492703664302850080) (lf 134706483716275) (lf 1917034)) (node (lf 12416524455) (lf 1504246261309063182) (lf 139104664527069) (lf 12416524455)) (node (lf 1089973376486105234) (lf 136903761928345) (lf 3522871) (lf 1089973376486105234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe32391c3410629 0x172a392c3910672 0x1c9e30885cb8d0a 0x1ca637e84630e09) (w 0x1862395c6850c21 0x16ec30b46198b7a 0xaa230bc5d305fe 0x19dc33a472d81da)) (q (w 0x115a30ac6150ceb 0x118c2aa472f8876 0x16fc34185928e63 0x1cce34286728b7f) (w 0x180a39ac6850d05 0x19142ef46038d0a 0x1cde186814b0c46 0x112c39cc5b90c99))) (q (q (w 0x1cd639a86728e77 0x155a39ec7310b26 0x1ccc2fa473f8ce6 0x1d061ab84148e67) (w 0xc523a1c6850cb9 0x17521d1c3a3074e 0x66c0e247458b7a 0x33c0b482428e8f)) (q (w 0x13f627e849a8e93 0x1a3a3a5c68d0b25 0x17543a6c5930b7a 0x1d3e05b82408bab) (w 0x223a8c13d0d31 0x944113475383ee 0x1d5e15b82f88eab 0x1d660e080470941)))) (q (q (q (w 0x1cb23adc1950976 0x8440fc472d855e 0x6b40d785888ebb 0x180e30186108ebf) (w 0x137a3b0c1430dc9 0x11bc2704763896e 0x188633886208ecb 0x108e211830d0c86)) (q (w 0x126a321c5250a19 0x9e40a94767896e 0x1dae23c85688ed3 0x18ba3b6c2d90551) (w 0xe04345876f8cc2 0xa5411647718b26 0x18c632386308ee7 0x184a2dbc5b70bf1))) (q (q (w 0x18122fcc67f0d02 0x1dd62e686058d02 0x1dde36c82d90e0d 0x1c1a3bcc59d0e0d) (w 0x1a242c9477b885a 0x1d363a685fe8d13 0x1da23bec2e10611 0xd4420c476984fe)) (q (w 0x5ac0de477f8852 0x17d634285f48f03 0x15623c1c7330455 0x17d430847858c2a) (w 0x8ac2dd85fc8beb 0x19dc31d47878ba6 0xfb43c4c5cf0c77 0x1e362db85ce8f17))))) (q (q (q (q (w 0x9120c9c1930381 0x10a418a478f82d6 0x1e4e340867e8f23 0x1c122ddc5bb0ba5) (w 0x1b2437285d384a2 0x180433d85d88f2b 0x16bc2f746018296 0x17822d7c5dd03ca)) (q (w 0x165a2dac14b0b6a 0x14942b645e18a92 0x1e5e16583048bdf 0xa9a3ccc2cf0551) (w 0x66c0de479b8092 0x1e7e0cd84a08f3b 0xa642fbc6050bed 0x149428547a1845a))) (q (q (w 0x1a16342862a8f47 0x1e962a085250ad1 0x1e9e1c0876f0ba1 0x1c123d4c5990e09) (w 0x168438247ab8b3e 0x1e2c09647ad8dca 0xadc15a86c08f5f 0xbf439586828d83)) (q (w 0x6bc0de46838b26 0x1ec623184488e57 0x1bfa30bc6170259 0x6640e047b3886e) (w 0x12023dbc0730f6b 0x1ee627184e10686 0x1ae23ddc15f0385 0x1a323dec6db01de)))) (q (q (q (w 0x1754096468d8c8e 0x1eae3d587008f7f 0x1f0606681f10481 0x1f0e1a0834509c9) (w 0xe441a0836b0761 0x16e432f47c5871e 0x6b40d984a08b73 0x5340a8828a8f8f)) (q (w 0x199633b86648f93 0xfe01f804500f9 0x13843e5c375099d 0x1f3e0c287cd89ca) (w 0x105c20e836d06b9 0x15ec2fc82fa8fa3 0x84410c82a88bf3 0x1f5630882fa8fa7))) (q (q (w 0x175c3ebc6790b49 0x198a3ecc14b0002 0x94437446638d02 0x169400047db8e2a) (w 0xce419545a58b4e 0x1f7628a84f28b4f 0x77c14b85f70459 0x8ac399855a8fbf)) (q (w 0xe442d3838c8e67 0x1f8617683048b4f 0xc523f1c14d029e 0x16f430647e5874a) (w 0x183628a857a8b7b 0x74c0ef82ad0db1 0x1fa61ab83908fcf 0x13842718343075d)))))) (q (q (q (q (q (w 0x11402384a48fd7 0x1fbe25b849c8fdb 0x70a315c7430c55 0x66c0e04743804a) (w 0x17de2fb82268fe3 0x1c123f9c4b70b0d 0x10fa3fac6c90a8a 0x10fa3fbc5430a82)) (q (w 0x1e423fcc5490a96 0x1fee20a8791884a 0x105a3fec5130b15 0x198432947ff8202) (w 0x163410f85868ca7 0x200e0d781c09003 0x1634402c1ad0381 0x1240e248079006))) (q (q (w 0x202e0ef82989013 0xf02328c6810ca1 0x9b4182480d87a6 0x20461d2838e901f) (w 0x137a409c5bd052d 0xf6c2c6481588e2 0x2066167858a902f 0xcfe19f833d030d)) (q (w 0x192a40dc4a90af9 0xaf4359464b8cee 0x1e0e3c185568cef 0x14f2146c14d0519) (w 0x20762b4856f0436 0x1ba240fc3fb0ab1 0x15ba410c6e7086e 0x61423f482388c2)))) (q (q (q (w 0xc22412c5690ada 0x1872413c30b0432 0x187618680010fae 0x1f5e0ea81dd0fb1) (w 0x160e2c1821f0a7d 0x161a414c1f30559 0xcfc195482b87b2 0x20b619d8328867f)) (q (w 0x20be0f985490489 0xeec20b83db0a11 0x17be2a085ee9063 0x20ce2b481850ad9) (w 0x4a22d7c5af0295 0x7cc2884835817a 0x20e60f48240906f 0x20ee2c987350ab1))) (q (q (w 0x1dd414d483d8a2a 0x21060778835107f 0x105c20a804b06b9 0x8a43c6812c8097) (w 0x85c280853a9087 0x16843c282fa908b 0x211e1bb84ce8f0b 0xa56248829509e9)) (q (w 0x1392424c4a90915 0x50c183484b88de 0xc343108634909b 0x1a2c2c9439d873a) (w 0x193431ac6610c43 0x1a2e2a1856a8c9b 0xa9a427c46109c9 0x4a2428c217043e))))) (q (q (q (q (w 0x12f424d485381de 0x215e1ad84a490ab 0x18ba3a6c74d0451 0x4a242cc3830c6a) (w 0x1e34114485b8baa 0x1843df478d8252 0xfac3c4812c90bb 0x1e2e3c5812890bf)) (q (w 0x1a04430c6870b25 0x21962bc88638cfe 0x18fa433c05b0f7d 0x1a361f685930d1a) (w 0x218c2bb4869863a 0x21b6139824290d7 0x2132437c26f0615 0x1a04343484d859a))) (q (q (w 0x1894186467f8cfe 0x1a1e064868c8c4b 0x15a2438c5410b2d 0x18d432f487389ba) (w 0x18fa32fc4d50c6b 0x194097463f8c8e 0x164c33f857c90eb 0xc601881868cff)) (q (w 0xa7443bc5bd0d1d 0x186c2ff48798b26 0x2fc12b874c8bff 0xe3400f838a8c37) (w 0x21f61c5832b10f7 0x165a43fc0c90251 0x118c22248818866 0x11640bf856e9107)))) (q (q (q (w 0x59c22c488588ee 0x14a40f5850a910f 0x222e06482289113 0x115c22c80250651) (w 0x223e193845e911b 0x15a2448c21f0551 0x3241f5489388de 0x225e1388242912b)) (q (w 0x11fa44cc5250b0d 0x22762b7889b8306 0x227e29481eb0a19 0xc32450c7911131) (w 0x1cd42ad46238c46 0x85c29f47358b26 0x138a451c5090a22 0x174409548a58756))) (q (q (w 0x1841c0862f0cc2 0x19861fe856c8c5f 0x164a453c1030839 0x10942c3487790ee) (w 0x21de43b82989153 0xc12455c14d0f71 0xb3415448ad855e 0x22c62a38596915f)) (q (w 0x4aa459c46f09bd 0x8411f48b580c2 0x9c42b648b78482 0x1dfe219877e9173) (w 0x160a41bc549106d 0x150c449458387b6 0x1cc62cf87309127 0x22123a0c4330e81))))))) (q (q (q (q (q (q (w 0x16c400048858a86 0x16ce2d980008b63 0x22d4c5a90001 0x16b400045ab8b56) (w 0x16b62eb814a8003 0x52a2ebc5d90295 0x17740a545d98bb6 0x52e2ef814a8bb7)) (q (w 0xc32107c5f3041d 0x1a3c2c9430d8c3e 0x83e340820e8b27 0x178a2e3c6470b8d) (w 0x19ec2d445dd8cf2 0x175e33d85d68b53 0x16aa186c67b0619 0x19c42ec45ab8ce2))) (q (q (w 0x632d80008bb3 0x16c22edc65b0bb5 0x191431145b18c8a 0x16ce30785b28bbf) (w 0x1d5a2f1c3d31089 0x4cc42045f38b3a 0xfdc1f985de8c1f 0x15e417985568c3f)) (q (w 0x16e43c9867309ae 0x188e31088610b7e 0x1cda322c2b505f5 0x16fc30843338666) (w 0x136631a84d88c8f 0x21f22f8c5b10be1 0xf4c288463586a2 0x6cc266465b8a16)))) (q (q (q (w 0x149c44946718b16 0x19ee16f83088cf3 0x18e2340c64705fd 0x95c41d468f8b66) (w 0x21060c587368eaf 0x22b23d7c0bd0f5d 0x12a426c4845848e 0x3b41d9841689b3)) (q (w 0x22ee2a18596915b 0xe3a323c64705f5 0xcae02380030656 0x162a166c2cd0611) (w 0x6bc26848bd87a6 0x126c460c4a5117f 0x231600e80089187 0xfaa3a7c1d30e9d))) (q (q (w 0x2f41f548c78c7e 0x2f409c885e9193 0x152c2cb485f87f6 0x2336030812c9197) (w 0x1cda467c5d51169 0xc22258c4b1095e 0xc743b848d18596 0x234e05e87be8ee3)) (q (w 0x14c4338c6710b0d 0x235e298858691ab 0x23661d9834b0829 0x230a46dc3ef06fa) (w 0x144c2b648c386ae 0x1a0a46ec57b048e 0x87c2c648df856e 0x163410f853a91c3))))) (q (q (q (q (w 0x10c418a48e38b0e 0x16d432c442f885e 0x21b60b3886c91cb 0x1004415c3d71055) (w 0x239e25485768803 0xaa2259c6570965 0xd0c2704657842e 0x10ec45148e989c6)) (q (w 0x10ec24d48a38a8e 0xd9c1b1837c91d7 0x23be1b7835c91db 0x126a0f1c22503c5) (w 0x54a478c4b906a6 0xdc403f48f385b6 0xda41b1848a80ff 0x239e28a88e686e3))) (q (q (w 0x106a47ac02d030d 0x116247bc10306b6 0xaaa19ec45f067a 0x140415448f9859e) (w 0x3fc15448fb8b16 0x12dc27e87f291fb 0xaac10981fc89fb 0xd143b148ff855a)) (q (w 0x74c11449018682 0x3ee07d82aa9207 0xf02482c0af0151 0xfa2483c419014a) (w 0x151c39743e9863a 0x9840e682f88e5f 0x15ec28d85190962 0x65c26842f98afa)))) (q (q (q (w 0x1352484c4a50936 0x1052257c395095e 0x242e1b78907920e 0x1062486c4c311c5) (w 0x1c052890f86ba 0x8fa488c04b0782 0x19ba489c54903e6 0x109c18a49158b6a)) (q (w 0xddc45f442b8856 0x63a45fc49b094a 0xc122f4c5d90bd2 0x130c2c3491784e2) (w 0x90c10881fe9233 0x11e4272491b848a 0x247e23c8314923b 0x2232490c1310615))) (q (q (w 0xc52446c4570676 0x1c8a491c3ff07fa 0xc52391c3d706e6 0xa0c2b749258f86) (w 0x24a615b82fa924f 0x2152495c0f9082d 0xb4c2c5485586a6 0x28c0fe492d8a66)) (q (w 0x13ba497c2a70556 0x912277c6890cca 0x9ac2b6493183e2 0x24d6173858c9267) (w 0x11ec2704937897e 0x20b249dc4b71273 0x14a4499482d8046 0xefc28849338a82)))))) (q (q (q (q (q (w 0x24fe0d9858a927b 0x150428488b10879 0x250e05d81289283 0x25161bb836f0829) (w 0xaa21b9c3730629 0x7bc286494783e6 0x14c03e49498a52 0x253626285889297)) (q (w 0x253e18a84c31131 0x241a4a8c3bb0f22 0x230e46188bf0626 0x241a4a9c4b90629) (w 0x175c2f6495586a2 0x14c441241d183a2 0x12fc2c445ed8622 0xf6c1e98740904b))) (q (q (w 0x235646a831492af 0xc524aac31312a9 0x230a46bc79111ae 0x85c44848c386ae) (w 0x256621584189123 0x100625b89010801 0x16d22c7c5e30b1d 0xa9a0e4c1c9039a)) (q (w 0x32409645e3859e 0x1e444ab87f292b7 0x177c336851e92af 0x257629385088cdb) (w 0x257e1df81010839 0x8a411380cb02b9 0x1f961d087e48197 0xc544b0c3a51239)))) (q (q (q (w 0x2404415831492c7 0x84c0fc4901896e 0x259e23984e092cb 0xe424b4c1f70559) (w 0x634248496b864e 0x24ae1df892a92db 0x15ba486c3131219 0x25be2a18477050a)) (q (w 0x1e124b8c3130999 0x1d4c15447858a2a 0x25d602d88d292e7 0x210a4bbc5330ad9) (w 0x16f414d49798176 0x137c2b1858692f7 0xf3c025497d8986 0xf024c0c31512ff))) (q (q (w 0xa042b74983814e 0x157e2af8596930b 0x15ac4c3c3d90a79 0x262e2a285969313) (w 0x15ba4c6c1890919 0x1e542ab498f8a8a 0x8405080089323 0x26560cc82aa9327)) (q (w 0x12c24cbc19b0559 0x16ca4ccc46908d6 0xbea4cdc0f101e6 0x15ea4cec25b0582) (w 0x267e16082fb0412 0x966158825905f5 0x268615582130559 0x6f24d1c0ff0555))))) (q (q (q (q (w 0xf3c28449a5889e 0x1b40e149a787b2 0x13e0ce804e9353 0x11024d5c43b134d) (w 0x11bc2a184571282 0x26b622781c29283 0xe42401c80309c1 0x151c4d549af80e6)) (q (w 0x106405284149357 0x26ce0cf81bc9363 0x11624dac2e50b15 0xf3c20b49b782c6) (w 0x15324dcc59507ae 0xa9a4ddc43d0a1e 0x23ec20b49bd83de 0x10b42ca80ff05b2))) (q (q (w 0x26fe13f830a91f7 0xb6c4e0c279060d 0x27160fb82a89387 0x23ca4e3c0710385) (w 0x26408f48f385be 0x60c0b740998236 0x23ac21d88c09393 0x7bc294850a9183)) (q (w 0x27360b181bc9397 0x273e15580a3054d 0x105a4e8c1550389 0xdac1d749d38f22) (w 0xbbe10982ee93ab 0xdca4ebc09f0011 0xdce20e841907a2 0x1444284821703f1)))) (q (q (q (w 0x276e256857893b3 0x90a4eec19911fd 0x17dc14c49df82d6 0x27861bb84d08bef) (w 0xe441c6833906e5 0x279633184f293c7 0x117a4f3c1df044d 0x117a4f4c01d003e)) (q (w 0xc9440849eb8046 0x109445e89d29023 0xe4c42748bd8622 0x75415c8296909f) (w 0x1326264858c8573 0x15e24a9c7c312a5 0x84c0ff49ed8952 0x27c621b84f093df))) (q (q (w 0x7e226fc47909bd 0xdb410984a3053e 0x27ce25e85870b12 0x162a4fac40f0b2d) (w 0x129414f8597080a 0xd142b5875d13ea 0x142405389f3062a 0x15044d385250a16)) (q (w 0x12fc16b858893e7 0x20cc3ae821102a6 0x142405389f30ada 0x27ce2a085250a16) (w 0x27de24e836f0949 0x7e24fcc39b09b5 0xd1423f814f0336 0x15042858509014e)))))))) (q (q (q (q (q (q (q (w 0x27f616286b693f7 0xd1418a89fb13ed 0x128a4fdc541134e 0xa140a984c1032e) (w 0x84418783530806 0x128c4fa89088947 0x15ac3ae89a713e6 0x142c28480a713f6)) (q (w 0x3bc35a44a38a82 0x3bc35b49098dae 0x21fa4ffc6d913f7 0x1b244ff88950f12) (w 0x8c00c80e10262 0x674004816d08be 0x84c0f78215023a 0x159c23b840302a6))) (q (q (w 0x22341bc84c1061e 0x10cc47588c1094a 0x22c42078411080a 0x142405383b313e6) (w 0x15044d383f10a16 0x23c449240238946 0x8e2a089a70046 0x1b92251c4bb0939)) (q (w 0x4c404384c18ea2 0x210e06488428ea3 0x65c25289f50a11 0x15b410881530eba) (w 0x142405380231066 0x164a011c5410a16 0x2312409c2b71026 0x22560e081bd0086)))) (q (q (q (w 0xaac0c889cf0322 0x66400448c18322 0xaac4e78894918b 0x16241ed853a91d7) (w 0x6440a943db8b1a 0x5a40678244924b 0xab40d682a893eb 0x844117828893ff)) (q (w 0x29c20e428982fe 0x280e2a5845e9403 0xa9a502c33d0651 0x5fc0de4a078432) (w 0x282e16b892e9413 0x6bc40bc8170a75 0x24fc2c34a0d8ebe 0x283e26288aa927f))) (q (q (w 0x28460ca84bf0939 0x284e0c888050555 0x14e2503c211140d 0x5a40e24539902e) (w 0x285625b84e0902f 0xaa250bc17f0385 0x162250cc7d303fa 0x10dc3654a1b8a4a)) (q (w 0x287e1648306943b 0x1292510c3770999 0x151c4dd4a238336 0xb2450481529377) (w 0x66c5044a258596 0x28a6140830a944f 0x14340cd85470879 0x271405289cf0a1e))))) (q (q (q (q (w 0x1624510858a938b 0x143a515c21b1443 0x5b40e14a2d8816 0x5844d44a2f93d2) (w 0x28ce03681ba9463 0x840e14a3582c2 0x28e64eb8a378036 0x28ee2ca8243047e)) (q (w 0x128a51ec7910b19 0xd1444d4a3f832a 0x227244dc56b0ada 0x226c29e83d90622) (w 0x81c1b383328a7b 0x15dc26a81a702ee 0x81e2cd84d70af2 0xcce1ad80fd0831))) (q (q (w 0xaa22bbc2b70af1 0x85c10f88510092 0x70c022819e8093 0x22760bf814d1412) (w 0x268a520c46309ad 0x23c0f149a385b2 0xb3c182408f8406 0x12dc47087f283c7)) (q (w 0x128c22681bc91c3 0x702251c4e1035a 0xb4c2c44a4380b6 0x11ec2724a458a66) (w 0x292613a898e948f 0x105a525c3ad0629 0x12a432f4a4d81fe 0xcec397465f8b36)))) (q (q (q (w 0x11dc22c472f868a 0x1ea63d48706949f 0x8fa3bcc7790dc9 0x1cec3104a5184e2) (w 0x9c44c7473b886e 0x294e1fd86a4931f 0x9b41854a558e0a 0x2966170830494af)) (q (w 0x7fa022c0450379 0x7fe121823f013e 0x6cc0de816b0f71 0x1d6252dc14d035a) (w 0x1140e14759833a 0x15ac1ec8952808b 0x70a4a9c56f0f9a 0x15042884a5d8306))) (q (q (w 0x298623d87cc94bf 0x29524a1c1331285 0x54a531c3f10ade 0x299e21e8a6582c6) (w 0xaa4155819913ad 0x29ae0cd885094d3 0x100a29bc5370629 0x270a536c30f0626)) (q (w 0x51c4df49c38286 0x1e8e2a087a294df 0x22a244fc545113d 0xe9426f452b8a56) (w 0x18362cc860c89bf 0x22e240dc59b1035 0x6540e048a98a8a 0x26762cc899c9173)))))) (q (q (q (q (q (w 0x1cf2530c14d14c1 0x166441e473d8b3e 0x18d61878634907b 0x267a2fcc59d0bf1) (w 0x10cc4f1499f8b3a 0x188e2cc862293c7 0x12ba4e5c5411395 0x7dc4e244af8b36)) (q (w 0x239e2cf88e6938b 0x18d24eec00713b9 0x10cc46146358866 0x237e2ce88de9187) (w 0x1332409c59d1025 0x170c0334a71835e 0x14fc28540678b56 0x5a448d45c38cb6))) (q (q (w 0xc00281048cb7 0x159e2b384e0820b 0x278a48dc437088d 0x11444e44a7386ae) (w 0xb741824025804a 0x54c53ac26708a3 0x1140d7819e94ef 0x99c1824a79837a)) (q (w 0x54a53ec15314f7 0x133a53fc26d04ce 0x5540e1430f861e 0x1382541c05b1503) (w 0x5542308a8594f2 0x5ac0af87b8950f 0x8f42a489ee9513 0x27be002801b0486)))) (q (q (q (w 0x226a187c30f0901 0x169a240c54502d6 0x12041214a8b809a 0xcf42414a8d8a8a) (w 0x118c390445988b2 0x87c2b544838e22 0x1a641cd86f2951f 0x277e2a589de9523)) (q (w 0x2a4e24e89f709a1 0x1c7e38684630e3d 0x23aa502ca0508bd 0x6540de4a958336) (w 0x2a661d48148952f 0x20202cc37900b1 0xb240a94a9b80e2 0xe1424d4a9d8596))) (q (q (w 0x151444b4a9f89c6 0x2a8604e82a8912f 0x2532551c4c50b19 0x29fa552c4c50a72) (w 0xc22553c3011182 0x1272553caa7153a 0x5ac22c4aa98336 0x79c0a944598a96)) (q (w 0x1c7428a87189557 0x2abe1648304955b 0x155a558c2810609 0x28041544ab388c6) (w 0x1d44b54a018202 0x2ad6219841c92d7 0x2aaa55bc0ff0831 0x2ae615682ab05aa))))) (q (q (q (q (w 0x7cc48980210481 0x59455582409577 0x6440de4abd8042 0x28ae0a88a2a957f) (w 0x28841ed89710a75 0xd0c1a0856e8a77 0x2b0604e82ac92e3 0x1072187c30f0f99)) (q (w 0x218c3064ac38696 0x2a6427248638b32 0x11ec4c4898e9533 0x1fb41c280769313) (w 0x40444a47ed894a 0x1a2c4c3856e931f 0x261e140854308ee 0x1552562c19b1399))) (q (q (w 0x1664258899907ee 0xfec05f87328963 0xa04345473384ae 0x2b260ef8228958f) (w 0x54a565c07b00ed 0x1a2c5638acd84f6 0x9ac13a8152958f 0x2b4616982a8959f)) (q (w 0x90a517c595145d 0x2b4e2ca827302be 0xeba56ac191139d 0x2b5e27084e50986) (w 0x54a0f4c1e9047d 0xc1456cc2e105ba 0x2b762c084e095b7 0x2b742b883ff15ad)))) (q (q (q (w 0xc1451482e30292 0x15c256bcadb08f6 0xe8427085811246 0xb8c0a48ad709ca) (w 0x2b6c23d83051452 0x2b7e1d5831495af 0x2b6c23d8add0609 0x16144bf840295bb)) (q (w 0x13843e18a990986 0xb8c2b585710b2a 0x28a456b8147142a 0x2b741828adb08f6) (w 0x2a66262815292ff 0x2b5e4bf828104f6 0x2b3256dc2cf0b11 0x2b764bf8acd8502))) (q (q (w 0x2b860aa81890379 0x25fc27085651299 0x253656b8add05c2 0x744bfc19f0381) (w 0x2b760b78ad78006 0x2b8e06480bd0d3d 0xc1a572c1390d31 0x3243614ae785ba)) (q (w 0x2bae2cd862095d3 0x250a576c0c90455 0x4ec17d494381de 0xde42684aef849e) (w 0x5d4104814a86f3 0x1de429987ac89a3 0x124550800895e3 0x8fc1208021043e))))))) (q (q (q (q (q (q (w 0x12610b85950436 0x6f2550c42d0b15 0x54a579c2a7045e 0xe0257ac27d050a) (w 0x5441464af7863a 0x2be625b84e2851b 0x70a57dc16b0e55 0x66c4d14afd82c2)) (q (w 0x2c060d988ea95ff 0x82428f81c90cdd 0x2c1627381fe9607 0xaa2447c16d111d) (w 0x92c2da4b0783da 0x6740e0424b84aa 0x1a4028804e9613 0x1ed2027c0fd06b6))) (q (q (w 0x194c2464b0b80d2 0x2c3e1ab89b0961b 0x1892588c9e91409 0x1d40e1424b8496) (w 0x1d40b481c29627 0x21ee1ab887a962b 0x1ae03583590719 0x1a2a58bc0f30b49)) (q (w 0x58c5274b1988de 0x12ce2ec84b2949f 0x17663b281af0f99 0x2c6e2548b0d15d5) (w 0x138a4bdc97b0b25 0xd4c2504b1d86d6 0x73c4fc4b1f8972 0x2c8e0aa822c9643)))) (q (q (q (w 0x6f2592c05b0385 0x1dd40974b2782aa 0x14a413d856c9653 0x2cb606285a49657) (w 0x2cbe10982110609 0x10ba598c4731429 0x2cce262858d11d2 0x1e4259ac0af01a5)) (q (w 0x744e44b3791d2 0x2cee1e385229673 0x15ba2eec5dd0b59 0x5541134b3d9246) (w 0x2cfe0d7858c844f 0x162a5a0c0ef0531 0x162a5a1c213042e 0x15fc2b44b458a4a))) (q (q (w 0x61450a889c968f 0x2ace2cf8ab29693 0x111c225833108d9 0x1f0c1bb83148663) (w 0x3c458b446d89c6 0x2cb25a5c5ad162f 0x9ec1834b2d8182 0x13c459d84f4860f)) (q (w 0x27ce21d89f29677 0x11b25a6c0a703f1 0x654250446d87ae 0x22262a28888969f) (w 0x138c27284c7123d 0x292e1d58a4a898f 0x11451c44c7898e 0x28e60b589df047e))))) (q (q (q (q (w 0x2d4644d82170a79 0x57c51dc0451475 0x26ce02289b296a7 0x23a451e4b5582be) (w 0x2d660aa8a7896af 0x54429982131441 0x152c0c2888696b7 0x20561d68814910f)) (q (w 0x155c2ad83cb0a41 0x148647284b48797 0x139225ac3650969 0x1242238c471075a) (w 0x10dc2adc8610ca2 0x2d760af81fe91cb 0x1aba4a9c95309c1 0x17c40f24b5f84a2))) (q (q (w 0x2d860c887cc83cb 0x3ea5b1c1691475 0x16543a440fb8332 0x16ac2e480f496cb) (w 0x6cc0d782aa81eb 0x79604981e48b93 0xbfa5b3c19b14c1 0x2dae1268b698396)) (q (w 0x16b23c6c0c90f19 0xbbc1564b6d8492 0x28ca177c19b0556 0x11f42b74a338336) (w 0x2dc60d9876496df 0x2c8e2e785b71645 0x54a5b9c05b12b5 0x11dc22e4b758f76)))) (q (q (q (w 0x2de62cd870096ef 0x15ac1eb83450805 0xea452343d78ada 0x2df60c881c096f7) (w 0x22da5bfc0690381 0x9f42b648b78b2a 0x9a40a94b818a66 0x9045c2c2731707)) (q (w 0xb5c5514b878b2a 0x13424b88ee9547 0x195e1688656809b 0x7fa477caab170d) (w 0x11bc2b74b8782ce 0x195e32b856c9713 0x190a5c5c0530235 0xb5c0a946438b2a))) (q (q (w 0x85c0a942d385a6 0x2e3e15781b6971b 0x15ba5c5c2e71715 0x2cc08b4b9188f6) (w 0x10c426440b3884e 0xb9408c44c985ce 0xb9c50d4b938162 0xcd43364b95897e)) (q (w 0x2e5e13981528cdb 0x2c425ccc1df10ed 0xa145c84b118b2a 0x14a42b64b918b2a) (w 0x12e44524b9b84fa 0x22960f782a88973 0x1f325afcb5f0d7d 0x45a5cec4e10366)))))) (q (q (q (q (q (w 0x1d7208bc2eb0362 0xbae284850b014e 0x16542848b4d0a15 0x2d360d9849c8ebb) (w 0x106a132c60104c9 0x106a300c34b083e 0xed430e4b9f8766 0x21b62ca886c9743)) (q (w 0x4aa5d1c2e11549 0x87c2854ba581de 0x27025d3c5950426 0x4d435b49c185ba) (w 0x22dc06680089753 0x1dc245bc5950482 0x1c1c37e8a910b36 0x28823b8c6f30e02))) (q (q (w 0x240a5d5c1510a5a 0x50c18549038192 0x9ac4bb4bad84de 0x1a8c4848834975f) (w 0x2ec60a28a289213 0x2e8a013c02701b1 0x141c45f40d982a2 0x260a5d1c419083a)) (q (w 0x10b452682a9117a 0xb7c18248bd81fe 0x29360a2867a9307 0x2ece38e883d0e31) (w 0x2e1e0a7854b170d 0x1c6a5dac5150af1 0x53c4c44bb39766 0xb84412498984da)))) (q (q (q (w 0x226e292889a904b 0x20925dbc4630e69 0x209617084bf0a72 0x2ee60a684730f99) (w 0x7fa41cc0cd1071 0x27c20ffc5450a7a 0x14f638c8713155a 0x1c34384851513d9)) (q (w 0x1f82384c70b0e22 0x6d402c470d829a 0xde60da837880b3 0x1fa23f0c54514a1) (w 0x86451547e98866 0x27c62d18b2093db 0x209206cc94d01b1 0x744f7482582a2))) (q (q (w 0x261e0a7898693df 0x2622515c59f1481 0x5445524989929a 0x226e2a0889a9483) (w 0xbe245ec2d91179 0x151c28442f98b46 0x152455d4a518876 0x25262a08948954b)) (q (w 0x262251cc54b1471 0x99c55749898a8a 0x13662cd84d8955f 0x1c2a55dc2e71665) (w 0x243a590c71b0a7a 0x1f441e083d10626 0x1c6c556881e87a3 0x6bc0a9481f8d52))))) (q (q (q (q (w 0x2cce26284e2921f 0x1e442c5890d0a6d 0x2b9e1338ae69777 0x15e25dec4a90dfd) (w 0x1e4c21085551332 0x2184431825d0cea 0x145415e883d0d12 0x1a943b086b684bb)) (q (w 0x1efc09580bd01de 0x1d863a585bb0262 0x214a317c0ef0c5d 0x8cc1534999817a) (w 0x1cd441e8482977f 0x2f0613681528907 0x1cd25e1c39b15ed 0x2a4a529ca530e52))) (q (q (w 0x2dc3df4bc58366 0x67c5e3c29f047a 0x1eec02281bd00b6 0xc140a6813102be) (w 0x16c5e34bc984da 0x2f1e0af87bb037a 0x27bc0a288c300ed 0x6f4022819b05da)) (q (w 0x5340a7815f0386 0x2f2421f826d060a 0x7c40044bc99196 0x1c1c41e87029797) (w 0x9bc52a8247179b 0x1c7a5e7c3050e0a 0x1b62241c7350906 0x1c0435286b704ba)))) (q (q (q (w 0x155a12ec7070e06 0x12a4210873d040e 0x1bfc39488630a2a 0x1c1c38187010d6e) (w 0x1974339867d0e12 0x1c1415788f30b7e 0xb2c0cd8a92840f 0x97652a825c8843)) (q (w 0x1dc434c80610de5 0x10fc12e81471186 0x81c210870511e6 0x2f3c5e488cb087e) (w 0x9765df8596840f 0x1aaa210c26f0609 0x70402d8bcd11a6 0x99c3dc8153035e))) (q (q (w 0x203c0988305048e 0x232c103842114aa 0x4c45e38a9c8843 0x1ee2355c4210602) (w 0x2ed4381430f861e 0x1c262df867d0e0e 0x1a9435b860f0db1 0x1b62307c1c10312)) (q (w 0xbc4307805b0ec2 0x183e21086ab055e 0xe2c26e83a50061 0x67c19f8a9f092e) (w 0x6f402289ef00ee 0xb7c0a9815f0f76 0x10fc307814505b6 0x108418086ab1196))))))))) (q (q (q (q (q (q (q (q (w 0x1c243824031840e 0x232c3dc84a7055e 0x1aac01881430fc6 0xc610384210602) (w 0xc2c103c2cb1781 0xcfe01888270612 0x1c12210cba90d31 0x1e0452a8bb30906)) (q (w 0xbb4123826f035a 0xbb641383090616 0xc2418582df1781 0xc419f82ed104e) (w 0x295c413815285db 0xcfc52d8308867f 0xc62f0803105da 0x1b6c35389990d71))) (q (q (w 0x60e0c189b285db 0x111a241c1330d6d 0x53c5ae4497964e 0xaf615e8b408c1f) (w 0x1c32353c86f0d49 0x972355c14f04da 0x29ec13683db121e 0x97601882cf03c6)) (q (w 0xf6e4078a0f14f9 0xa5a12ec5e104b9 0xc12384c2af0312 0x11440a9470d85c6) (w 0x9740188a5916aa 0x1c14529870088a3 0x1146228824704de 0x4c4484831d0f5d)))) (q (q (q (w 0x271c02d82ed0d4a 0x1d2c0af87bb0b76 0x52452a813102a6 0x1144412830505ba) (w 0xc4386803104ba 0xc4228882514fe 0x16c16e8b7485db 0x9bc1788761060a)) (q (w 0xc422888250db2 0xbb62f0825d05da 0x2b9c3be8a5702a5 0xbb601882ed08a3) (w 0x12dc57c8a9f1595 0x1eec5aa804513de 0xf6c21f826d02be 0x29d42f08153067e))) (q (q (w 0xc412e82ed141e 0x29a212ec8cb0063 0x11204ec0d1013a 0x1a458442ed82be) (w 0xf6e5e582a8867f 0x1c36057814101c1 0x2e2c08c82e502a5 0x2bc016802f085e)) (q (w 0x1d860ce88568e3f 0x1dc60cd81f10559 0x1c323d7c42d082d 0x7d449e470d805a) (w 0x40400447e38a92 0x1dc63b8800890af 0x6f2437c26116d1 0x12ec45548d382be))))) (q (q (q (q (w 0xf6e4ca83da9157 0x13ba479c585166d 0x29428843e787ce 0x1c40e040a58146) (w 0x20c0178ade9213 0x144034803f0166 0xedc5d0402f96fe 0x1461d4806a807f)) (q (w 0x242a035c1550089 0x40c20c40838626 0x221c5c340b386aa 0x242e254848e910f) (w 0x15c249ec9bb0a19 0x166438e4995848e 0x166c38d49998b3e 0x4dc34849bb8b32))) (q (q (w 0x2b943524691827a 0x1b9409d86a493df 0xc1e16d830694af 0x4fe352813f0d31) (w 0x2922183c30702a5 0x5643d84a4988f6 0x9540ab822a94b7 0x26664cc872094d3)) (q (w 0x54a53fcbbd0e01 0x50c4e1867b137e 0x2b2e09b86b69387 0x1e1c0944adf8dca) (w 0x2c2625b88e895cf 0x27043be8a6f02a5 0x2c9e09883089383 0x2662563c477158d)))) (q (q (q (w 0x7bc49249999376 0x25ce07d8972924b 0x249615589250551 0x2dda4ddc16d1351) (w 0x3dc0044b3782c6 0x1c1a07dc0fb12e6 0x9fc426497394fe 0xbec15788ea909b)) (q (w 0x2d7609e88b494ff 0x185a5b4cb790e0d 0x28f230bc061039e 0x6c40b4b77896e) (w 0x1e2e05e878a902f 0x253a4c2c47b1309 0x1dae2a085250ed6 0x2caa34fc8430d3d))) (q (q (w 0x740b748438a82 0x70a4a7c1bd0382 0x5be0b7804500ee 0x2cae1c9805b15ed) (w 0x2ce60de8b390381 0x78c167827b125d 0x64456681e296f3 0x6440db4b7996f2)) (q (w 0xbec1238a3896ff 0x28140ca8440970f 0x2dfa5d0c9bb037a 0x206a5bfc2d500a6) (w 0x6d408e4ba9883e 0x2ae607f8ab8823b 0x59c239827311e9 0x2ed6298889291eb)))))) (q (q (q (q (q (w 0x2e406d808b0251 0x2e62ea812e8117 0x16fc30c867d05f1 0xbe62ce82b70b26) (w 0x2df2019c3470065 0x7c4560434780d2 0x40405087d09583 0x2efe11b81bc977b)) (q (w 0x2f2a5d4c2af1751 0x2f1e121824102d2 0x2f262ca82690481 0x86440087230ad9) (w 0x1c025e6c595043e 0x2f3e37285a309c6 0xc7435b862f0db1 0x28f437e8abb05ae))) (q (q (w 0x1de43d6847908de 0x2f3c1c985a30e02 0x1b9434c84330de6 0x168c38084e10982) (w 0xeac46b462f8dca 0x2f342c44a3d875a 0x2f3c3bc87ad15e2 0x168c49c87009577)) (q (w 0x14c4525862e9273 0x24e40a985a30e02 0x2aec3d68779179e 0x23cc2c3462f8dca) (w 0x168c380862f0b12 0x1bf2317c7790dca 0x165418b831d08ba 0x8ac54183809273)))) (q (q (q (w 0x190431e85ff0ede 0xfc41c9893907da 0x1b2405f817f048e 0x162c10c815304ea) (w 0x13742b584c50e46 0x165443989230d4a 0x1b942d187010986 0x18f63d6862f0ef2)) (q (w 0x18f437983890385 0x162c10c815302fe 0x1654439856b0e46 0x13743bc84c50f5a) (w 0x1b942d187010c5e 0x19444c6892e8c7b 0x4b40ef85cd0db2 0x1c0c03080bb12f2))) (q (q (w 0x1a9409f84370d92 0x29245c882470dfa 0x1f0c4b8833908ae 0x1c0c22086990de6) (w 0x54c52587e5062a 0x160429985310a4a 0x1eb42ca84dd0c7a 0x1bfc26184c5094e)) (q (w 0x1b942d18701096e 0x54a09fc7790c5e 0x16544918b911702 0x19063c8858a8c7b) (w 0x15b42b4821908f2 0x3bc3c648738b2a 0x1c0c49cc1df0f1b 0x1adc154850d0db2))))) (q (q (q (q (w 0x1b242168409080a 0x864108826b0b16 0x1a9409d8595048e 0x1c0426284c30c7a) (w 0x1eb43bc862f0b46 0x1e2a4b8caf10dca 0xc7417286d913f6 0xf5c37e858b125a)) (q (w 0x21cc1f889711632 0x1a9409d859515e2 0x1c0426284c30c7a 0x1eb43bc862f0b46) (w 0x291c0a9463d8dca 0x1c04262813f0c7a 0x1de431786e50b46 0x10cc379413f8f5a))) (q (q (w 0x2e4209fc13f0c5f 0x8642c5463d9246 0x1654299856d10e7 0xfbc3c488cc92e3) (w 0x26362dd887e8f13 0x18fc46d4abb8c16 0x236e2fd85fd0ede 0x1e225c0c8b902a5)) (q (w 0x1e9c46647898192 0x10402c47a780c2 0x54a020c38d0102 0x11e4262856915e2) (w 0x1b92040c77909be 0x54a1c6c7010b46 0x1cc5454bcd835a 0x125a545c19f0006)))) (q (q (q (w 0x281c49744978c96 0x2f3e10c8152940f 0x54a5e8c7791666 0x2f4e3bc88011666) (w 0x2f3a55dcabb1015 0x162c419856d127e 0x2f3e3bc8531084a 0x1e4426f8479168d)) (q (w 0xc545238080968f 0x2d1c3b5890706a2 0x2f3c3bc813f0fca 0xa844c74081871a) (w 0x2d1e09f83730ed7 0x22745a383850385 0x15c410c815302fe 0x235c49f858b09ba))) (q (q (w 0x14c43f983130622 0x2d1e3bc838d0f5a 0x15c44968a8b1671 0x2d1c5238bd102a6) (w 0x14c42c5893f0fe6 0x2042a18545027e 0x2d1e3bc838d0f5a 0xc525e7c4370e05)) (q (w 0x241c3f28351123a 0x2042a0813f168e 0x1e42040c38d0f5a 0x1eb41c6808112c2) (w 0x1f0c1c640818ef2 0x4fc4c549618102 0x1eb45238bd0968f 0x1304571812897a3))))))) (q (q (q (q (q (q (w 0x248c4e980ed0a8a 0xc543bc83cf027e 0x165c040896106a2 0x15044d34bd5827e) (w 0x194424584370e06 0x10f437e8bd50b9a 0xd2c09f89410dfe 0x129c1e783d906ae)) (q (w 0x25841a883151056 0x20ae3d687790102 0x248c260878b0d49 0x3b441583170f5a) (w 0x4fc18a83cf13a6 0x1de44b0808107e2 0xf02415c38d06a2 0x1fec4d883cf12a2))) (q (q (w 0x2584040813f0f22 0x1eb41c6882b0ef2 0xf062a085088103 0x14602880591535) (w 0xcc00b8071037d 0x4fc4918a8b00a2 0x12dc172892d0986 0x2bc42c58bd11632)) (q (w 0x1de45e984c502a6 0x1eb4040838d16f6 0x10400c838e802f 0xcac1de800900de) (w 0x11e418a887d07c2 0x87458c80170ae2 0x2bc42c58bd105ca 0x2f4c26284c302a6)))) (q (q (q (w 0x4fc3d6838d16f6 0xe3200bc7790102 0x1e4200cc0810752 0x643bc8033923a) (w 0x6400b838d0f5a 0x260200cc6f3002f 0x4fc3e1879112fa 0xe343d680170ef2)) (q (w 0x1042af87628083 0xe343d68779027e 0x14942bf89108083 0xeac480804a80a3) (w 0xf3c09f80170e46 0x1de41c680411496 0x13842b1891880b3 0xd0402c83af06ea))) (q (q (w 0x1eb41c680410e46 0x24f2020c0170ef2 0x166287850d0ff2 0x12a040c0c90f4d) (w 0x2bb20dfc4c3096e 0x236c26e8531132a 0x3241c98a3d1496 0x54c4968ad68657)) (q (w 0x139457c847b1392 0x1bf40aa831d0656 0x150c40381c30d92 0x18434c805b0a8a) (w 0x4fc3bc80410f5a 0xcae09f8597071a 0x10943c88a4b1239 0x1de403086990656))))) (q (q (q (q (w 0xe32195c7ad071a 0xce3bc87ad0066 0x1bf4040c31d0101 0x1eb42a285430d92) (w 0xe3423c84e08683 0xd042b4857f0f5a 0xcc1c983ad0d32 0x109456f831508f2)) (q (w 0xe340208429085a 0x1eb2019c7790f5a 0x14944064341968e 0x1bf44d884151126) (w 0x1dbc1bf8af70696 0xd04364895b0ba2 0xe34020813f0726 0xcc3bc832b0f5a))) (q (q (w 0x1d8c2618050875b 0x224c5da846f1166 0xfbc46c838280a3 0x173c2e8863b0ede) (w 0x1b22212c95b0192 0x1bf418e84250682 0x10400b83ad00a2 0x4fc19587ad071a)) (q (w 0x24d200bc7790066 0x8459a4051898a 0xb40c380eb01d2 0x4fe23d8a49050a) (w 0x4fc0a98af11369 0x130456f805114ae 0xe3402080170262 0x5e01987790f5a)))) (q (q (q (w 0x1e94442893b0881 0x5c00c403388f6 0x54c2628764802f 0x6644985330066) (w 0x138c272847b1531 0x15b410c86408067 0x139423c80330a66 0x10626f88d68067)) (q (w 0x8640cf8b390ae1 0x162c25b8153125a 0x4fe2628531148e 0x87400483bd07c1) (w 0x1e441ac813e8657 0x15142ca887d062a 0x247401986350082 0x2a6446b40198032))) (q (q (w 0xce00c83a1074a 0x130400b88670385 0xa14571817f0752 0x1f94298847b0ae2) (w 0x1f5437240419492 0xca09fc0170b7e 0x235a019c0190082 0xe9410c857109ba)) (q (w 0x14cc32085330742 0x6600c83a50066 0x1a22019c545175d 0x29fa020c4f10cca) (w 0xc6c22243418336 0xe361fd88c88637 0x20d21d0cb110385 0xbec39683ad8276)))))) (q (q (q (q (q (w 0xf8609d86190e8a 0x15ba212c63f07dd 0x165423a833d045e 0x137e4f2886089bb) (w 0x157e10f82130a19 0x15ba2b1c1951699 0xc2a2b8c243105a 0x15fe0cd88eb144a)) (q (w 0xd0617880170681 0x212396c3571569 0x2a72042c06d0052 0x11cc2724763937e) (w 0x1541d580868ef3 0xabc20f8118810f 0x2d61ee80b48757 0x23aa1eec219151d))) (q (q (w 0xca23d3c1910596 0x166c432401f803e 0x6cc54a43298952 0x1f5644d81bc8f5b) (w 0x17ba326c64d088d 0x29c0fe47fb9246 0x20365068a06900f 0x1e7a415c2050b5d)) (q (w 0x25523cfc4bd06a6 0x14cc510482d8866 0xe1c22d486582a2 0x1fba433c1c309ca) (w 0x11541c8487d8336 0x116c19c801e8723 0x11cc0b187790386 0x138458087cc803f)))) (q (q (q (w 0x1cfe2df873e8673 0xce2198c2230661 0x9e4182433996c2 0x1de6168815284f3) (w 0xe54312489b85aa 0x73c34148b3872e 0x69c10587d89193 0x22c06d8179001a)) (q (w 0x3609680dd05fe 0x21aa045c2b70cfd 0x152c3c740db8a2a 0x5e609b864481bb) (w 0xf6c475819910ad 0x69e0af82d302d2 0x10dc05483b309dd 0x265c0cc87130012))) (q (q (w 0x216a054c70b055a 0x1c4c21b873b07ce 0x2a407682a11526 0x1c6c38c8aad026e) (w 0x1bac2a285490ff2 0x87412086bd002e 0x54c10c82d10592 0x5a40af81551556)) (q (w 0x2a60b5870b034e 0x82e05481ad131d 0x9040e98b511641 0x199430c82fb048e) (w 0x87615786890b26 0xab21f3c1370d79 0xf9c10e82398472 0x82c414843f093a))))) (q (q (q (q (w 0x6b416a80170dd6 0x5ac05482cb0366 0x5a41ed40a9834e 0x40c00441a78152) (w 0x28e0b481a70146 0x82e00b82711331 0x2a40c880a3054d 0x2aac3cd88568147)) (q (w 0x69c054815f0146 0x2a60de80a382d2 0xb3c10541a78332 0x864103420b802e) (w 0x28ec3d38bc0840f 0x78c1198596843b 0x79c10e825d1332 0x87605188970146))) (q (q (w 0x1a2429d86651641 0x74c3ce81bd053e 0x2afc0a94645829a 0x277c5e385450c8a) (w 0x69c0f380a3105e 0x1482322c21d002e 0x15cc278820d06ca 0x10dc17d848d0922)) (q (w 0x186432981c70a7a 0x1884340870b0cca 0x27a40b886890b26 0x64438984411556) (w 0x4f405481890336 0x1c640e1806d0d3a 0x69c0f8800903a6 0x91c10e86eb002e)))) (q (q (q (w 0x20bc38d86450466 0x64405441a78146 0x19140d3827502a6 0xb641f341a783ce) (w 0x19cc13982fb103e 0x16fc37581530c22 0xabc10582070432 0x151411e8247105e)) (q (w 0x2a40c880a3048a 0x27b429d41c7834e 0x1aa41fd8bb3040f 0x66c0c881c7170a) (w 0x91c2a2871b0152 0x20bc0d3823d048a 0x3417d40a38146 0x171c2dd8611001b))) (q (q (w 0x1d2c2df885b006a 0x1bac00b813b0f7e 0x2dc0d3c3fb0153 0x1aa413680a3048e) (w 0x71e5c281530e36 0x69a09dc13b0f7d 0x2dc38d81c704ce 0x2e1435480a3048e)) (q (w 0x28c11a8abf159e 0x2b0444a82ac834f 0xb3c4cc41c78146 0x2efc0e340318062) (w 0x8ec0e141c78146 0x19cc40f420b8b2e 0x57c13185bf05a6 0x165445b823f0d52)))))))) (q (q (q (q (q (q (q (w 0x5c14f871b034e 0x82c0e381990dd6 0x10f441b420b8146 0x66c489816b1326) (w 0xb245ba420d8332 0x69c10681910416 0x1baa105c1c70146 0xc435480170276)) (q (w 0x2451d8a39019a 0x82c02d81b90036 0x28c0d38199016e 0x33404e4031838e) (w 0x28c0cc801b0012 0x1bac13180a8813b 0x70a054c6a907f6 0x2760e38031013a))) (q (q (w 0x2406683050151 0x2dc018809d02d2 0x28c0d381990e36 0x208c2224031838e) (w 0x1a24434864b07e2 0x2204ec31d086e 0x28c552820d1582 0x27ac50240a9834e)) (q (w 0x1bdc04e870b02d6 0x15140d380a3016e 0xc42a288810062 0x1c4c05487190882) (w 0x2b0440b8008813b 0x272054c0a30336 0x54a04ec0a9002e 0x57c2408305043e)))) (q (q (q (w 0x151405189d7047e 0x2a60d380310f2e 0x2aac558829f0375 0x2a4010801b047e) (w 0x15140d380a30f2e 0x2182010c09d0062 0x114010409d802e 0x1a74348885c8153)) (q (w 0x1a4152889b0dee 0x66405b804300e6 0x57c05182370042 0x10e37580170152) (w 0x10e02187b50041 0x1e5c240885102a5 0x664054815f0086 0x860d380310042))) (q (q (w 0x2e22018c3690965 0x23ec45e40438a86 0x240c15440a38b2a 0xaa42c184168153) (w 0x15042ca84fb09f2 0x6cc2c288468277 0xfcc1fb824a834f 0x1624289873d0aae)) (q (w 0x194c24789730956 0x1ca42df86210ce6 0x6bc3dc87010f56 0x6840a68189035a) (w 0x152436485410e0a 0x6e637f85470dfa 0x6ee12383050f29 0x1ea43d584c50f71))))) (q (q (q (q (w 0x151c2a081c7829a 0x8362a2894e8417 0x16fc3088adf05f5 0x5c2a1854b0f2a) (w 0x125c34442198dca 0x1ee438087ab0e52 0x83637e8437041a 0x6f40aa80c90459)) (q (w 0x8760ef85930bfe 0x5c3d480d90f55 0x8d6331809c8467 0x20f43a683e30fb9) (w 0x92e28a84f08477 0x152c2a48bcf0df9 0x6ec11d8706854b 0x77c38285390b12))) (q (q (w 0x24bc37e86d90a86 0x1b240a884e7086e 0x8ee4308663054a 0x1c1c28a82b70651) (w 0x1c0c38285390b12 0x13c4182823485a7 0xc1211ac5130aba 0x1c0437284e10ac2)) (q (w 0x253c0c48b1b1026 0x77c2a285890e0e 0x1bf421b854f0fea 0x6bc4a743658a86) (w 0x10dc11a836507c7 0x150c3fa86fd03be 0x8d60a6854f0a8a 0x1454383875f0379)))) (q (q (q (w 0xd9633184f10a26 0x1d540aa828f14f1 0x164c2ff870503be 0x204a1f3c4e70466) (w 0x162411d87070312 0x5541b283e70a72 0x1c140a881df0eaa 0x8cc2c985ff10c2)) (q (w 0x1b9427386ff046a 0x290423187008477 0x14540aa8707088e 0x198c38284f106ca) (w 0x8cc310873910c2 0x634246436589ce 0x16b43dc85a5094e 0xc8423184670e02))) (q (q (w 0x6840a6873b088e 0x1ce443086510e0a 0x15da1f3c6fd0c42 0x1ee438384a70a2a) (w 0x8cc382814d1482 0x29e416943fb89ce 0xf9c0aa83fb0e02 0x1bf41b281db03c2)) (q (w 0x8ec364854b054a 0x19f414781510dca 0x1bfc11a82330b7e 0x32456441db89ce) (w 0x97412386c903c3 0x164c2ff81db060a 0x1bfc11a82330b2a 0x87436441db89ce)))))) (q (q (q (q (q (w 0x534119820d0a96 0x6b40d984e70dfe 0x150c4a7420d83b6 0x76c0d6820d0a8a) (w 0x263c11c41db829a 0x1b640a681bd129e 0xb5410c420d83b6 0x152c49782af0596)) (q (w 0x1b642738151041a 0x76c36c819103b6 0x29a41f287b083b7 0x187c15c814b02ae) (w 0x1ce45db86050bfe 0x21842c9865f06c2 0x1b640dc8aeb0376 0x6840c481ad0322))) (q (q (w 0x152436487050416 0x150439486ff0dfa 0x253c0ed87030a8e 0x1c0c2a38549029a) (w 0x6ec39f41b983b6 0x253c0d6875f0a26 0x53439481b90e0e 0x15242a087050416)) (q (w 0x6e60ed87030a8e 0x6e438083e30f71 0x1c0c2a085470a92 0x21e20dcc14d03b6) (w 0x166c3a541bb83be 0x6441658af283b7 0x265c02c420b8f2e 0x4ee08083bf0276)))) (q (q (q (w 0x10f456d84950bc5 0x8362a384f70a06 0x86615e80ef1651 0x87656485f51251) (w 0xfb41f783c30771 0x15e41e6851e8467 0x16fc33e82b70116 0xacc5a5812a846b)) (q (w 0x1d140628249049a 0x164c3df86810d06 0x16b211dc2f1002e 0x49c59682990562) (w 0x1d3458b8b6c854b 0x16f43eb82a510b6 0xa9617880170b26 0xa92018c1a90061))) (q (q (w 0xacc126806300ca 0x184417e82ff0476 0x8ee17880170b7e 0xa961d289570fc9) (w 0x1fa0c7c5eb031d 0x1c8c236407f86d6 0x10621b804085a7 0x8c61188b631795)) (q (w 0x262a17fc7b30df9 0x6640de42318462 0x1b92118c2370462 0x234c0a9423793fa) (w 0x82c182829f03ce 0x79e10581e71782 0x1e5c557815f02a5 0x9c40f387e10417))))) (q (q (q (q (w 0x1654105823e86cb 0x40c15641e783ce 0x9b4553420b8332 0x101428441e783ce) (w 0x9b451d43a58b2a 0x7ac5e443e382be 0x4c409986a687cf 0x71e0e3874a87f7)) (q (w 0x138c05b87ab10b5 0xc240e9807b048a 0x6f40c481ad053a 0x18140e38afb02d6) (w 0xfec09585cd0b76 0x165436c86b701de 0x71e526805b03ce 0x70c0e081af1511))) (q (q (w 0xe2457b86f288cf 0x1c021c4c05b0726 0x1dbc1c484e303b6 0x16c5d285d10b76) (w 0x1c1c35b81310dfa 0xc2c51c81b3100a 0x9c448b8a591306 0x2e921c4c1e70db2)) (q (w 0x4c4402805b0baa 0x260c18583050d6e 0xe243d581e70db2 0x16ec1fd8ba488db) (w 0x1c1c35b805b03b6 0x1b6417082df100a 0x1c120edc70103ce 0x25d40e142df94a6)))) (q (q (q (w 0xc2409882df02d6 0x91c13786a503b6 0xe243d5870108da 0x1adc5d686a483b7) (w 0x16ec3df8ba5017a 0x9be0f386d90e96 0xb7e098867b0841 0x1ea417084c516ad)) (q (w 0x16c0e382df04de 0x71e1c481db08ce 0x1ea20edc8cd0c5d 0x52406f874b1152) (w 0xc1453a82db043e 0x1a640ed85bb04ce 0x2dc0e383e302a6 0xfc445440df8262))) (q (q (w 0x216c18e87a90f16 0x6240e080710de6 0x214c2e686050536 0xabc10f86fd01de) (w 0xc1451c86b70d4a 0x37c0a2814714ea 0x99c0f386d90262 0x2dc0e383e302a6)) (q (w 0x54c133830a81bf 0x29ea0edc1c707c6 0x76c06f82410426 0x16541f1815304ce) (w 0xff414340df838e 0x131c29386791632 0xe020e3c14d02a2 0x1f4c0a941db8736))))))) (q (q (q (q (q (q (w 0x27a40e1426f82fe 0x100a143c16b140a 0x2c6402183d90f86 0xb7e56683048087) (w 0xe060e08a9d0322 0xe262ca854504b9 0x2d540a9439b8b2e 0xe6c4c587aa87b3)) (q (w 0x15143d483888737 0xfee3d4825c87c7 0xff642d874f10ed 0x11040e183871405) (w 0x283c4128b3302d6 0x9740a987a90bc2 0x99e133827104da 0x165a138ca5914ed))) (q (q (w 0x9c6133827107c6 0x9743d484b7153d 0xf642f08989087e 0x9c40a7814d0f76) (w 0xf62133c2671472 0x9c60a786ab096e 0x37c1cd82670de5 0x15143d5838884cf)) (q (w 0xe1c0f38596870f 0x8c4121438784ce 0x99c0f385e08463 0xd961b282668713) (w 0xb3c06c880f14f9 0xd941c3826707f6 0xd940f3826686cb 0x6b413741e78712)))) (q (q (q (w 0x90412289471052 0x1bb2122c1f30a92 0x5c37486e70082 0x99e214882c8083) (w 0x13341b2c1511415 0x5b419e438794e2 0xc442988640867b 0x1514118823e8713)) (q (w 0xe6e2a18a4e8463 0x5960b282750461 0x2b7a1f1c06f1021 0x37c12e44678f5e) (w 0x120616c88fc88db 0x1a4435981350d29 0x125e2a18b36826b 0x20e21e0c5250781))) (q (q (w 0x10a448644b384d2 0x13de2ce8928899b 0x20a228c451002d 0x1c5de408386ee) (w 0x13e62d0886e86ef 0x185a27dc7ad1551 0x167410e451f8b46 0x14862ca8a04843b)) (q (w 0x9c2143c54b050d 0xe1c2654271829a 0x132e2d18b86870f 0xba195c21f0655) (w 0xb5c406402f8282 0x14f62a285708a73 0x147a2aec59f176d 0x166406d451f827a))))) (q (q (q (q (w 0x22e2ce808a81b7 0xba09dc1f70275 0x54429c402f81fa 0x158623789528a73) (w 0x1d9442581c70f95 0x15c618e8788838f 0x1bca2bbc07515f9 0x83428645839102)) (q (w 0xaa440c8a2d0816 0x440f2420d859e 0x2bb444582bf006a 0x17fc17d895b10fe) (w 0x2bb215fc6190e8a 0xaec4ed440b9506 0x126c03d89d48b13 0x67c1388af91612))) (q (q (w 0xbb446981e305c6 0x54c136880f0f76 0x165c50787f914ea 0x114446581e706f6) (w 0x79e06f83fb04ba 0x79e0f387ab08d9 0x79a12ec8050611 0x158206fc0df1316)) (q (w 0xbfc32641e796e2 0x1a92136c6fd0e06 0x186c38242718906 0x462176c6c90d4a) (w 0x50c33d4117822e 0x114616c80fa87f7 0x1da236c195129d 0x216a003c005000e)))) (q (q (q (w 0x120e36486a50176 0x2b7a101c20303c9 0x26422b0c1310236 0x1eac38087050e52) (w 0x1bac128871a8b33 0x4c433d459b8d9e 0x2d140d988988b3b 0x167e12884f68367)) (q (w 0x1a621bfca9106fd 0x168e57285a1919a 0x1b0435882c50dc1 0x175629689b48ba3) (w 0x178e24d890f0949 0x9a42598b650011 0x32436545eb8b2a 0x185e49189268beb))) (q (q (w 0x178a30dc1d30f19 0x1302322c43b110a 0x8a326c131137e 0x2e6a33cc5291112) (w 0x6a42d6467f8a82 0xbec0bb857d133e 0x68c2f441a985fa 0x68e14c82970072)) (q (w 0x108a14cc64d13dd 0xa44a542fd86d2 0x10dc441457d80da 0x149441945e9863a) (w 0x1b1c45a86928c9b 0x216c3a580c90b76 0x1a760b183a08d23 0x181456488451015)))))) (q (q (q (q (q (w 0x1a9e2e785b70b9a 0x54a354c05b14b9 0x1aa43df464d8c9a 0x1aae10d88728d53) (w 0x287a358cad311dd 0x5d422346b384f6 0xdd4425417d82fa 0x10ec05243758eca)) (q (w 0x1504175856c888f 0x1b7421b86da85d7 0x1b0650e86cc8d7b 0x265a365c4cd1201) (w 0xb2445246ed8ea6 0x1c8e16489bc8e33 0x14942a087fb07ad 0x26ac39783148e7f))) (q (q (w 0x1d3e54481c28e5f 0x38a291c66f0a45 0x1432d475f879e 0x1dbe5c782fa8cb7) (w 0xd221eac3d50ebd 0x21ea015c3250056 0x272402243258866 0x6b40cf89530006)) (q (w 0xd261828a61129e 0x7923afc169157d 0x33c32d47898076 0x1e2e5e2849c8cb7) (w 0x1e3e0cd84fb1525 0x2ce2315c62b13f1 0x54a3cdc1ad16e2 0xc223d6ca9d04f2)))) (q (q (q (w 0x6140a947638ec6 0x1ece185882711a2 0x1b2435287330e09 0x8d633782348e67) (w 0x123440981c909d6 0x2bac32984a90572 0xadc19485930b7a 0x7260e482348f6b)) (q (w 0x1ed4275866d09ad 0x16e415c848d1026 0x164c2de8aeb0ca6 0xd9c15b8329079a) (w 0x210211ac4a90116 0x9341b38235066a 0x16e42f984d909ae 0xf342c9861915d6))) (q (q (w 0x12a404582b70652 0x136607f88ae846b 0x8a2275c42d156d 0x17fc05d885b0526) (w 0x275c4cb45b98b26 0x11cc0b188668cdb 0x1ed612b822a88e7 0x1f2e2ca827d1679)) (q (w 0xaf615e87751749 0x2dda3bac8f30fe5 0x5340c147e19612 0x1fd60aa89b28307) (w 0x90613b85450481 0x17623fcc21101b9 0xf7c08e45d988de 0x70c012838e87bf))))) (q (q (q (q (w 0xe461c881c2804b 0x2bb2012c02509c9 0x113424e47fb82aa 0xa4c3a6480d89c2) (w 0xbc400b885b0c8e 0x207e31c8232901f 0x2332411c0df0dc9 0x33414641398272)) (q (w 0xa3606f819f0012 0x217a0edc62b03b5 0x5ac592462b8766 0x10641a58294904b) (w 0xa563d7842d0766 0x62420c8ba90555 0x12a4424848d0696 0x20be28a8328905b))) (q (q (w 0x20ce0e7813d11bd 0x20e62ab82f709b5 0x210615b88dd09ed 0x16f44f38ae1052d) (w 0x137a422c1df0bfe 0x211e0ef81bb115a 0xa2c29d8473003d 0x52229cc4410a72)) (q (w 0x614272807b01fe 0x37c106821b0516 0xc143d38acd0612 0xa2e16788eb0546) (w 0x3b402d87ab0171 0xc143d38acd0516 0xa2e06f8ae3059e 0x25e429dc0df0d91)))) (q (q (q (w 0xc2409881d30d3e 0x37c1678305048e 0xa2e02d828b0f32 0xa8c0a9852d0419) (w 0x70a106c26f02fe 0x1e9c475820d0516 0x1da4106c2cf060a 0x9be16783050f4e)) (q (w 0x42c1c880710291 0x1f4c10d8819081a 0x10cc2cb854d0a72 0x281c0cd87690612) (w 0x9bc18280df16f2 0x11c45dd428b859e 0x86c40c810b0292 0x1da418485390fa6))) (q (q (w 0x2de4503819b040e 0xb3c137830501be 0x1f4c20486aa8217 0x1c07f8a188723) (w 0x13940e1807b0292 0xe440a9818502fe 0xa2c085854d0b2e 0x281c3b4819b040e)) (q (w 0x37c182830916f2 0xd92085c26f059e 0x37c137810b0322 0x9be00b8b690217) (w 0x5a145c8b10e05 0x14ec00b4391953a 0x10f456381528a73 0x29c29283c10d3f)))))))))) (q (q (q (q (q (w 0xb3c170896503f6 0x5c06f87ab16d2 0x144438141fb8426 0x1aae35381288a23) (w 0x5a3cccad9002d 0x297c38148198216 0x214616e88649097 0x28a418482e102a5)) (q (w 0x1a7a42fcb69002e 0x231a34fc7a30a4a 0x2b3400b48658766 0x21ae5ab87aa90cf) (w 0x1e44238842d0291 0x13140a982790612 0x162c3d5801710d6 0x13140a983050436))) (q (q (w 0x11c63d5801710d6 0x5c06f8add14f1 0x5c3f084710216 0x11c63d5886b098a) (w 0xc1423888191691 0x286a238c0170f56 0x2b9c381815514f2 0x1b644a180ef0d4e)) (q (w 0x2ec123877d0262 0x54c52c82830d4a 0x25343648ab110a2 0x1a9e00b80df08e2) (w 0x6bc0ef8a4312f1 0x10b40d9858d0e06 0x9bc36c86a70d6e 0x4c412382830d4a)))) (q (q (q (w 0x21440a9877d14b2 0x253455880df0d92 0x11c2137c01708e2 0x5c1828017159a) (w 0x1e41b6805688e3 0x1d64250858d0226 0x65425f81c1036e 0x5c13784710efa)) (q (w 0x1eac52e8a1480af 0x15c16e82e102a6 0x2043794079802e 0x5c06f86c9054a) (w 0x1a6409883930f56 0x2cc418586fd00f6 0x1e43d58af91692 0xb741708153059e))) (q (q (w 0x2f0a03cc01700ae 0x4c44c6408180c2 0x3bc06f86c91452 0xb3c36c82e30d6e) (w 0x1f52089c01700ae 0xa6c381818913e6 0x3bc089860b1016 0x2b3436486d90d6e)) (q (w 0x37c0a98079129a 0xb7417182e1055e 0x1e600b8057059e 0x62c04882090fb1) (w 0x13d42788015031a 0x194c332844b091a 0x1e8430486070e72 0x5c4157880b0bee))))) (q (q (q (q (w 0x10dc0ef8155094e 0x29e40b186fd0dfe 0xb3c3d5818309c2 0x15c3cc8079002e) (w 0x154c07786be802b 0x15c17187391236 0x16d42914091802e 0x62c1e385510412)) (q (w 0x199c14b84f509e2 0xabc2b980910c12 0x2e7a048c43700ae 0x19a424584f50696) (w 0x3b404888450caa 0xabc0ef8437002a 0x69c25381710dfe 0x29e40b186fd02aa))) (q (q (w 0xb3c3d5818309c2 0x15c3cc8079002e 0x15c17189fa802b 0xc843eb4091802e) (w 0xecc0c6818b07de 0x181431d850f0536 0x1e842e685cf03a6 0x1c0c04880c910fe)) (q (w 0x299c0b186fd002a 0x4c42c08a7902aa 0x5c40c1830b09c2 0xabc3d587991692) (w 0x15c16782dd05c2 0x5603c86ff002e 0x217c09882af1575 0x7ec170869f0e06)))) (q (q (w 0x15c16e8015129a 0x1adc077801700f2 0x14e400b805705c6 0x5c02b82cf0db2) (w 0x15e3c3812c802b 0x2e7203cc1550192 0x1ea2048c3090f66 0x21c43814113802a)) (q (w 0x60e5b8894e82e3 0x1ec4a987f70fd9 0x13940a68a610502 0x5406f8b39129e) (w 0x7040de801d0226 0x1d802e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(3,113259563843727),(6,435608955239042172246866945141269950808074),(10,2072705),(11,1572993),(12,9335174030109896728768),(14,1085493965443309697),(15,1085494518957588649),(16,131953946189936),(17,9187577560622870315190),(18,8892330557008382443662),(19,381160117260342301880228378392609048100870),(21,70125667467950870095929479),(23,1085453832127914123),(24,33853944816850376856051752),(25,1139547609419407541),(31,4243124977508542398470),(32,73148646198845036336513074),(33,1121528813870055576),(34,1360011),(36,1103504516803125429),(37,8634076146573720010956),(38,130305953980587),(39,129203153543307),(40,1139543211641249949),(43,2066283055127843749902),(44,9150684072475383972018),(51,2877773149089082458118),(53,1138727),(60,752131927787700238),(63,7564079388915934544008),(64,1504264404861575185),(65,133056813580493),(66,936836693692129415),(67,8892253969423082332296),(69,563009333223759931),(71,1378133375638200343),(72,9298244509315624296608),(76,8117414157133615882380),(78,3408064),(81,139104798335133),(82,1108019114163789971),(84,11437828105244540076087),(89,999920077314154635),(90,995394484165582994),(92,70370489188366),(101,93702598165047054264844328),(108,1139543762806513837),(109,563016481593196636),(110,127005875388566),(111,1581239),(122,2139948428184489377798),(125,1094478076094685318),(130,102265051635847),(133,16980123835),(137,2031745),(139,5111711971772808855189187672096916),(142,71636972226331059042861204),(154,105563586428961),(156,1288072925815160849),(157,1117028513582899347),(159,105557143257120),(165,222104838832168),(178,1121499123834757255),(183,8486430115496465662086),(184,16711925874),(188,11806492703664504242205),(190,1612345298024603689),(193,75264524452934590871716008),(199,1819512526527094794),(201,11610996875),(209,777458383419313630123598946344),(212,7870515857365493512154195773849632),(217,1139547611231649965),(220,16577806509),(221,4722884429266077171738),(223,76473450488743995547205838),(227,5111783787710920992413176739315857),(228,21270183530899178409064774434367635505),(232,4132304886632550826000),(237,316946806048740053836638593038),(240,1396179110363332663),(241,139101174456504),(242,34456525915544701768908806),(243,76171514222288360351178936),(244,9076626847213997572243),(255,5111783787408652625982233968566452),(257,34456525938062699905761286),(259,626472622208523650349258973356),(261,12550815883),(262,1139544309341053080),(263,126034796609696959604080660),(268,4611951758295139794958),(270,309519768837001462063827255318),(275,1396207697464320050),(280,1121499123901980838),(281,12619095225768245116946),(282,21270183530898875956055283809779089456),(283,105563586273341),(284,9113533846159560597658),(285,2914878330061172637728),(288,1121496924475826326),(290,1094477526070411414),(293,13651153631026661310514),(300,96718788228419618550841369),(302,106114483224718),(306,36270136028414079079350296),(307,139104462954701),(310,8929278100440655659046),(312,10470228001),(316,106115490029721),(323,127008761299127),(324,1116998273120755879),(325,15503966322),(326,5030616993865876554747850454548614),(330,503678055741797515926379177390889671024667),(332,11342577697),(348,11585118260682304167978),(350,4611951758295341178894),(351,8782600305488014547905616107798557),(358,106115422748829),(361,16175046873),(367,136902151209132),(373,75264635376617605148655798),(374,1116992773347606578),(375,76170997470230225832083610),(380,37783396483980339681173563),(382,490943492311810076),(383,128658296430691),(387,9187347838004714799261),(390,216059672625224),(391,76171477306278366437277864),(397,1612345848116297801),(402,129206576603271),(404,563013732679901244),(405,66498890031615083761713286),(408,59822521210098784730594229708680224808),(409,1058467972987986059),(412,1135039612953886907),(414,1108012517094400135),(415,15771771019),(416,11806974655895244832800),(419,102815948218507),(420,41875732796355505005556522448267444406),(434,9335142475223409205418),(440,1630361895557636173),(441,999914029798981786),(442,136905372786893),(443,8634076138875594662035),(444,138554573168781),(447,100952906644960378473758734),(448,1121502422638067854),(451,73148867591322213893497014),(452,139104932765884),(454,188024609194009),(456,103916399558785),(461,136904701657257),(462,3099417838839076028432),(464,1040455773703487654),(465,116562259992721),(466,1099011914909606109),(469,5903665253400881897533),(470,157234525061145),(480,1139547611231699154),(485,7627107077052457967525339045756980),(488,73148646162823938449752202),(490,7859263322892843270280),(491,9187586568370941001880),(492,1053944579668476076),(493,846779546565034118),(494,1121531562716274869),(495,606662256222175263997708968090),(496,130873119857278282312908825),(497,8892330556458223673479),(499,8966122023157207605398),(500,1540287703315791951),(509,106114483200153),(510,609122116668194192911713435674),(512,1139547061341741273),(517,170428060852239),(528,10470162465),(529,418880949934686236),(530,235850747658262),(533,14832697501),(535,139103053611165),(547,9076892588182670106771),(552,1139544308938154118),(556,9150666051479267631272),(563,9335052415875916447777),(566,1058472368484491432),(569,1085494518957596841),(576,139100771729565),(577,819738703655338010),(587,136904701427881),(593,8892393622248183275693),(599,13577366650333038239821),(600,7626495532557135621407211329585192),(601,1107986125795041427),(602,13429788193594314154028),(604,132506923409553),(608,12886081569),(611,1121528812594897041),(612,139101979648157),(613,96722588789153246367678496),(614,1139547061408899277),(616,1819518574713471015),(620,106115422896285),(622,616563963369134864528970277043),(623,576524531696025650),(629,1139532765072941213),(631,576524531696156754),(635,11806479192865622130720),(636,11806461178465904492561),(637,129207784399021),(638,76473524293741835720483018),(648,1108009767241400434),(655,4169319980766807113745),(656,8523413698178970861702),(661,139104530301141),(667,1139545409590984885),(668,1056822),(669,1581110),(670,75264192488111804352225446),(685,576519582752784426),(686,544997684231733304),(687,1108019113090326709),(688,8117432186925086769185),(689,129207784415405),(691,1121528814205870265),(696,3800398617788012560401),(699,13892919431),(702,6383294111765815763079),(703,129205569806496),(705,2015310),(708,114852675792886373519155245),(711,76473708738656327737770163),(713,3539072),(716,113648177709826069652488308),(717,9150666030035837517881),(718,106114483200033),(719,96718677800160054364004384),(720,1288108663567024150),(721,1288108663566966806),(722,213856219643910),(723,8486502186836680622214),(724,216055242899462),(725,218254266155014),(726,213308745809960),(727,34456525915544702910005266),(728,222652312666118),(729,224851335921670),(730,224853617901608),(731,3449143),(732,38687876996188294187581465),(733,3514655),(734,3547451),(735,3383424),(737,76171477328801312108085426),(739,3514649),(740,130304678666394),(741,3383583),(744,1135009371148263485),(745,136343804387383),(746,1139544311152943261),(747,216057524879400),(748,9298280541963685781675),(749,220455571390504),(750,162181455118376),(751,222656742391880),(752,16309272759),(753,1058470170803470504),(756,108203325485551235583762511),(757,1004403334365520010),(758,76473745677191467822153941),(759,1139547611231617208),(760,168776242905094),(761,11806479192865622130736),(762,126456051843095),(764,37783211921949166198521888),(767,3547447),(768,115459056443467),(769,2629947),(770,3416379),(774,14020088512500852293692),(775,9076888057641853968553),(778,3088705),(779,9187586561772730458265),(780,3547457),(781,6604200121556051165213),(782,3099395317538511470598),(783,222659225526348),(784,3473536),(785,37783396497502685851615297),(786,224306009833544),(789,950326043506515982),(791,1826894),(792,3514703),(794,126457797533901),(797,3449175),(798,9187564038826791084185),(799,3514711),(800,139104597115068),(801,9335174031209878143154),(802,75264598447103409489789108),(803,576496490458316832),(805,3449191),(806,76473745677193116149776556),(808,3416427),(809,3481963),(811,616568496471861390734070620314),(813,9076888057641786613895),(815,563012083009781840),(816,9187586568370404130969),(817,3416435),(818,3449203),(822,8670811972446337450118),(824,9335151511563212128460),(826,3449209),(827,7084252354570109820987),(828,1121529913650462901),(829,106114483224733),(831,1121529912375025817),(832,576496490189815840),(833,576496490458251296),(834,3383631),(835,70374650331191),(836,3440768),(837,1121530463204991160),(838,70374650331158),(839,186368428949510),(840,7600878292673944092698),(846,1040455773703487657),(852,1049431630500069398),(853,58334913813285427608764438),(856,8228090130621636223126),(857,1121502422638174368),(862,8634112156672665083962),(864,8634112154473641828406),(869,9335169527061703123161),(886,8966176068549947244678),(900,1414234198319259698),(902,55616823408919120069157009),(908,1094480824873951386),(911,626446022704158281875865084041),(913,1094480824873951402),(914,999912930287362190),(915,2629919),(916,136354877808745),(917,15906218150),(918,129206710821018),(919,1094503917571219660),(920,13872496542763753201752),(921,9150404799263593529382),(922,576527279736946744),(923,3099395317540793450536),(924,3481959),(925,4722884455657577693222),(926,544999334170386520),(927,9335174031209743876280),(928,129207381934287),(929,13355827335),(930,3547423),(931,129205166981262),(932,1107986675685073031),(933,3506304),(934,576491542320398358),(935,1117025214578221198),(936,936854285005684769),(937,1094477525801844870),(938,11437526296992653131814),(939,4722911482202137485337),(940,15839617163),(941,132506923147403),(942,73753441132048326315131060),(943,102816619536519),(944,15772434571),(945,106115422748825),(946,136905372827879),(947,1139543212648317130),(948,106115288629401),(949,12685107355),(950,1139513522008596634),(951,6490955433159391457044966790332448),(952,8670811988389457379462),(953,93693927983656080322551830),(954,1139544862318485693),(955,103914385932346),(956,851283145454321821),(957,14832345212),(958,139101174341792),(959,139102114128026),(960,15503646890),(961,316949224343213723158590046230),(962,309521584070535900715876286496),(964,34457153131865357024452614),(965,9298240006267967348906),(966,2176968032516785307677),(967,1135039063265132731),(968,16980353224),(969,3416445),(970,136352328237113),(971,106115422945453),(973,9187564044323342696621),(974,15772115110),(975,139103993176251),(977,1139547611231699122),(978,1139547611231748312),(979,12953542829),(982,869297543963803801),(983,1139532765609566362),(984,13208413754460270542886),(986,11437526291493953937430),(987,13893066891),(988,1117025214578606248),(989,12282306702),(990,1035930179346415643),(991,70370891841550),(992,9076640358562769608851),(993,16175014089),(994,72543740508641409404895374),(995,129206173802669),(996,1116994424628682904),(997,9187523506430144848025),(998,1135039612953886892),(999,9298244509315087302825),(1000,8634076141075893010570),(1001,102816753819802),(1003,17833685210871661313736710),(1004,1918659564040838266886),(1005,9150639008432972570679),(1006,13651153631026661179442),(1007,34758831188952051322503190),(1008,139104396075196),(1009,133605830877331),(1010,132505379938511),(1011,765696606766293043),(1012,129206509420686),(1013,1085497266394464400),(1015,1139543212648317098),(1016,15772115086),(1017,1139544862318485724),(1018,128655344107559),(1019,16712130787),(1020,1040433231030558870),(1021,170435509944375),(1022,139102986403957),(1023,999920077649698963),(1024,139104060407989),(1025,132506721820814),(1026,12684992654),(1027,1089987120515678387),(1028,91269868142731),(1029,11585073225236054728730),(1030,8892393622248183120039),(1031,2398342472750273396758),(1032,8892330556458223648903),(1033,562985691509047338),(1034,1085497268072161425),(1035,100616723685511),(1037,14020088508102268911676),(1038,76171514222288910174322900),(1039,15054083457896415412242),(1040,8634112159971199967296),(1041,1499200),(1042,15503646735),(1043,12953493664),(1044,1094477526070542490),(1045,34456636623030742931537938),(1046,7708211985078360140937538699092066),(1047,4612231017211802509372),(1048,9076892583234264277146),(1049,563012080190840849),(1050,157232310468633),(1051,1094498968359362743),(1052,62481180045574414184449226366842839073),(1053,576527280542253112),(1054,563016481593032760),(1055,1292566082363932698),(1056,517282371890586984194557086910195232628768),(1057,1121529912375124149),(1059,549711873085676610312118657066),(1060,13356005721448725102666),(1061,1121520566123511922),(1062,869297543762387097),(1063,16174096465),(1065,1288061931168702486),(1066,139103993348301),(1067,102814740201606),(1068,576504187979350030),(1069,70370891874326),(1070,576504185160384529),(1072,3408000),(1073,563016481593065532),(1074,235859404849174),(1075,136901614207105),(1076,576517383058481174),(1078,8523400165387373060246),(1082,1288072925882269703),(1083,576493741612089370),(1086,1139543212648317115),(1087,157233854021658),(1088,2015439),(1089,13208413754460270772294),(1090,1121523315976634537),(1091,8929264587446643253417),(1092,1121529913046130869),(1093,170428060852274),(1094,9076843046387410739406),(1095,1108012517094449287),(1096,134702725243034),(1097,1121530463808970968),(1098,11409776786),(1100,1139547611231781084),(1101,103916399558813),(1102,128655344214185),(1103,1121529911972389045),(1104,1139547611231781064),(1105,76171477315286115515269330),(1107,999914579554689163),(1109,1117025214511497389),(1113,1837530776011939919),(1115,8228076619823156764810),(1116,15772000398),(1117,16711999710),(1119,9298240006267967611082),(1120,12617998509),(1121,9298249016216605442255),(1122,102815814008966),(1123,235851150409750),(1124,4722875425365692776465),(1125,15503966391),(1126,1288072926284922897),(1127,576504185160417297),(1130,76473745650166570851860680),(1131,1139547610761756872),(1135,562985691509030944),(1136,1139543212648267957),(1137,9335169527061367455956),(1138,4722884455657577725994),(1139,114852565094406983399596124),(1140,16175169737),(1141,12617998506),(1142,1504253408134668358),(1144,132506923581645),(1145,139104395960509),(1146,8892371075658583056529),(1147,1058466872805515403),(1148,1139516821147566234),(1151,8929066404872709161106),(1154,63475173277808086433841299),(1155,1089993170380030154),(1156,13892927633),(1157,13356005721448724906026),(1159,130304208887976),(1160,73148646162831638923952332),(1162,205062408601640),(1165,13208386729564038815782),(1166,136905372598473),(1167,1121528814004502732),(1168,12953518113),(1169,136903761952921),(1170,1094478076094775450),(1173,1094496770006950035),(1174,1139547609687875765),(1175,8929070911221921120426),(1176,9076640358011872919699),(1177,1121529912375042229),(1178,1139540462862180509),(1179,1139539913106366621),(1180,4243016880121228558365),(1183,139104597278893),(1186,130307027779789),(1188,1121529911972421813),(1190,139104932995265),(1191,126456052400296),(1193,76171514222288360418246828),(1196,999910181373714586),(1197,157233854021646),(1198,9187586567821520969938),(1199,1094496768799236243),(1201,1121528812595175628),(1203,132506990731433),(1204,1094477525197996179),(1205,1040453573606457479),(1206,13355924648406880313355),(1207,1121523315305160857),(1208,9335174020214560587957),(1209,138554573144173),(1211,9335174032858675609781),(1212,2066283061724913541134),(1213,576493741612023834),(1215,1053944578929967242),(1217,106115221528733),(1218,9187586566721338089641),(1219,9298280542513239957673),(1221,16711925943),(1222,235848935407642),(1223,12550750363),(1227,129205167079578),(1229,224854087524358),(1230,11806479223652350337056),(1232,102816485294234),(1233,139100771664029),(1234,135805324288170),(1236,11141259399),(1238,135805324288142),(1239,999912930287337611),(1240,122060556288147),(1241,128655344107686),(1243,1108013067185963177),(1244,135804250398874),(1245,15503335559),(1247,106114214789273),(1248,1139516819335487633),(1249,12953297049),(1250,1099011912359174291),(1251,13892894865),(1253,1121529913046163637),(1254,15503540393),(1255,103366643761299),(1256,11409670183),(1257,1139532765609918618),(1258,941365585442832528),(1260,74357904041848494076903570),(1262,1089973926375932043),(1263,127005942538390),(1264,1135039063399309484),(1265,113813010727054),(1267,11437499272096421175334),(1271,10201727009),(1272,13577312602188029632529),(1273,9335174031210683621558),(1274,1107986125593714823),(1275,129207784546474),(1279,102816283992218),(1280,999910180568653971),(1282,9076838540037661704326),(1283,8929070911222122463402),(1284,12416532649),(1287,1139547061341700269),(1288,139103993348269),(1289,102815948292238),(1290,139104396075240),(1291,12416524430),(1293,1139547611231781052),(1296,9335151511563211866284),(1297,129207784521915),(1299,129205167136937),(1300,136902151053472),(1301,13577348635934797389872),(1303,127008761438343),(1304,11342585991),(1305,1058448727910523015),(1306,93469830946951),(1307,1237127),(1308,15503655095),(1309,122607896027302),(1310,9335174030111238922385),(1311,132506923581613),(1312,9335169527061702738093),(1313,1392655),(1314,1139547610761617589),(1317,132505379938449),(1320,1099011915513651410),(1322,16644243545),(1323,12886147105),(1325,108203325476538536287461383),(1326,15637749902),(1328,1135044011470176425),(1329,1108013064031240281),(1330,127005674012839),(1332,11437526317883373985814),(1333,134705946517685),(1334,14564303000),(1335,106114214731921),(1336,1080994218401956011),(1337,129206509060238),(1340,130307832889510),(1344,1163303),(1345,319503),(1346,1085496168627519654),(1347,1085496165539848231),(1349,70730646949642642327437483),(1350,9187577558970179969174),(1353,9298240006267967209642),(1354,15772123323),(1355,15772000422),(1358,106115557187752),(1360,139104597016733),(1361,1139543211641364653),(1364,129758144512187),(1369,13872496542763753201720),(1372,842273747042107549),(1373,4243021385370123370522),(1374,74355837817346209910939783),(1377,122059884806219),(1378,129208119943337),(1380,11437499272096421175318),(1381,10469515297),(1382,136902151184556),(1384,1139513522210095258),(1385,1004403333560213654),(1386,103366643785875),(1388,139101174472872),(1391,12886179873),(1393,12215058455),(1394,9663946777),(1395,2066283055127843782678),(1396,102266795671575),(1398,170428060852262),(1399,11806492703664571342873),(1402,136901614207129),(1403,1504258905759932430),(1404,139104396075216),(1405,130307631538349),(1406,11342561415),(1407,139103993028765),(1409,297140974715081595626671513649),(1410,74355800923858063028699251),(1411,846779546430816403),(1412,139104396075209),(1413,12550545547),(1414,1914089222441812010),(1415,1058467972988395667),(1416,8523413698178970861711),(1417,13892894855),(1418,13893034119),(1419,213858971246598),(1420,1121530463808970936),(1421,563012083009732650),(1422,132506990518475),(1423,132506923409578),(1425,1292624905967648790),(1426,1359887),(1427,12953550881),(1429,1504317184104259663),(1431,12953493683),(1432,1139543212648358057),(1433,139104395853997),(1436,128108541165738),(1437,921139219441970303187357696050),(1439,1139531664621674667),(1440,1414163272303001629),(1441,139102986346675),(1444,1139543209359646889),(1445,2176950012070290743302),(1447,129758144315565),(1449,122607896027305),(1451,139104396083388),(1452,130307832889383),(1453,9335174029561348661427),(1454,1288072928499548177),(1455,9150404801458388541468),(1458,1004403884255551623),(1459,9298280541960531173545),(1460,16913399937),(1461,96718788228417418722279441),(1463,9187586552976436035753),(1464,1121528813870096557),(1465,157239759790112),(1466,100617394946190),(1470,12550774926),(1471,1062952328007753873),(1472,129204697235598),(1473,833266547921584281),(1477,76472675437228434505547921),(1478,134702188298408),(1480,9187564038827596390553),(1481,76472675473257231524511897),(1482,9335174031210683146397),(1483,833266548458487961),(1484,4722884429816101527578),(1486,1135039612953886909),(1487,120959836307539),(1488,74357867170876144898850961),(1489,623995230898868870623886991514),(1490,1288061931168702478),(1491,1094498969231794357),(1493,9335147007963584495797),(1496,1121502421430018193),(1500,1135039612953878697),(1509,842273747645841542),(1510,103915929821352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac12381e70609 0x2ec09685cf0b6e 0x11bc1ba86170d4a 0x44c098801d0a86) (w 0x70402d81bd02aa 0x7600a8539002e 0xc24514818310cd 0x44c06f801d0616)) (q (w 0x7600a8b69002e 0x60e0ab81590fad 0x2b320c6c01516d1 0x44c1858309035a) (w 0x1c0a0d3c017003a 0x37c17541b785d6 0xc1427085650322 0x6bc3b2843d035a))) (q (q (w 0x654089818d002e 0x2a0448d41e7803a 0x17ec4bc873900b6 0x1b640988ac903be) (w 0x91c0ca86ff0322 0x1d9437e84e108c2 0xa0c35280bb035e 0x5c00e81ad060a)) (q (w 0x7ee08981a70a72 0x6340fd81e70e05 0x210c4c2815283cf 0x44c0c680170a82) (w 0x256c54187de83f7 0x77c14b860b0b76 0x324098801d0312 0xe42137c1a70a72)))) (q (q (q (w 0x9bc36c829b96ce 0xc1415781fb0e06 0x7400a81e710ce 0x79e089818d002e) (w 0x44c00e80150535 0x6bc2b3830483f7 0x740898017035a 0x157c0a9429b83ce)) (q (w 0x219c4a9830508f6 0x1f0c20183cf0536 0x15040f38015002e 0x20fc42941e78226) (w 0xabc0fd86d901de 0x50c06483050d6e 0x79c098853910ce 0x44c0c681a70536))) (q (q (w 0x7600b801d0312 0xabc0fd826f0db1 0x5c14d8867060a 0x2da400e87030226) (w 0x1d40044015802a 0x206c3008848802f 0x44e4b48702803b 0x1bc4374882f0dd5)) (q (w 0x136c17b8734831b 0x16fc32e8469072e 0x29742b741a7802a 0x2c8c4ad41e7850a) (w 0x7ee064805b1622 0x4c4372867b04e1 0x974514815284df 0x5543b9812e8537))))) (q (q (q (q (w 0x6240e081bd00b6 0x1a242db8aec854b 0x543a542eb802a 0xdb600a87be8643) (w 0x233a1bac01510b9 0x14bc5284391802a 0x9240d143979146 0x2d4a0d1c17703be)) (q (w 0x10ec33c43c784e6 0x100e2a48702879f 0x1c0a234c5410e05 0x7bc38141eb83d6) (w 0x11c6294870283df 0x1c0a245c52d0e05 0x142438144db8a16 0x142e28687028a13))) (q (q (w 0x1c0a286c50f0e05 0x1d4c381443b8876 0x110627384408a1f 0x1c0a27fc4ff0e05) (w 0x140c38145078a0e 0x7f627381fc8a07 0x1562291c5250e05 0x542aa4525802a)) (q (w 0x14b600a85568a53 0x1c0a1ddc3bb0e05 0x141438143bf877e 0x140628087028a0b) (w 0x135a26ac01509a9 0x542bc44d7802a 0x14e600a857a8a5f 0x15322a0c5470e05)))) (q (q (q (w 0x7cc381454789ce 0x149e293870283e7 0x1c0a0fbc1f70e05 0x5417d41f583ea) (w 0x10fe273843e85f7 0x1c0a2a4c4e71039 0x20c4381454d906e 0x154e2f087028aa3)) (q (w 0x1c0a2aac0150e99 0x227c38145579132 0x157e00a86868ab3 0x16fa2b2c4e711c5) (w 0x5441d4567802a 0x15ee00a85928af3 0x21822c9c0150d11 0x5431045bf802a))) (q (q (w 0x14ae29587028b9b 0x24422e7c01510b5 0x139c48345e189ce 0x13f627e87028bef) (w 0x1c0a2fdc9330e05 0x139c461460192be 0x96600a82588c0f 0x1c0a304c92b0e05)) (q (w 0x272c38140238046 0x188627389dc8c2f 0x13ba32ac0150e75 0x271438144ef802a) (w 0x19a63d187028ccf 0x29022e1c5c30e05 0x286c381467989ce 0x1a1e27389868cf7)))))) (q (q (q (q (q (w 0x1c0a344c9490e05 0x2284381469f93b2 0x1cd600a88768d4f 0x216239dc01515dd) (w 0x54341474b802a 0x17be2f787028d07 0x1c0a3a6c8890e05 0x541e5475393e6)) (q (w 0x1d9600a88e48797 0x25ea321c6430e05 0x545b54773802a 0x1e66273892e8f0f) (w 0x1c0a3aec75d0e05 0x545cc47a1974e 0x1ea65d587028f47 0x1c0a0ffc4e703fd))) (q (q (w 0x2e8c38147ab94a2 0x36627380d88f67 0x1c0a307c4e70c1d 0x139c04147bf8fc6) (w 0x133627384cc8107 0x1c0a3e1c4e7110d 0x3ec38140a5814a 0x1f56492870281f7)) (q (w 0x1c0a3ebcb950e05 0x139c1e847df9052 0x1f8e2738a0687a3 0x1c0a340c0150d01) (w 0x16438143c18782 0x1e963d2870280b3 0x2e823f6c8430e05 0x540bc481989ce)))) (q (q (q (w 0x6ee00a81ba82f3 0x21a2006c0150019 0x541f0481d802a 0x1e0e00a878287c3) (w 0x1c0a2adc0150ab5 0x139c1c3413b8276 0x2e600a80b8870f 0x1c0a346c0150d19)) (q (w 0xe9438141c7838e 0xafe00a82be874b 0x1021fec01507f9 0x914381404189ce) (w 0x99e2738266848b 0x9b2414c4e711fd 0x137a136c01509ce 0x542c444df802a))) (q (q (w 0xd9627383648b13 0x1c0a418c95d0e05 0x5434841b38366 0x114622887028d23) (w 0x1c0a326c64d0e05 0x175438146458c8a 0x20de00a88c88bab 0x1aa2323c0150c8d)) (q (w 0x543ab46a9802a 0xbb600a82ec8eaf 0x6a2241c0150905 0x1cfc38141a9802a) (w 0x1c6638c87028e7f 0x1c0a391c7230e05 0x1cbc3814447888e 0x1cce00a87328e5f))))) (q (q (q (q (w 0x196a11ac0150469 0x1bb4381465b89ce 0x1dbe00a876e8ddb 0x722403c4e7100d) (w 0x139c36541c9802a 0x16e600a85b88d97 0x20e20edc01503b5 0x544204839802a)) (q (w 0x5600a88469077 0x1c0a103c4e7040d 0x19fc381420d841a 0xf9e1f3870289cf) (w 0x1c0a1cbc3970e05 0x1ca44f843cf879e 0x1c0e0a687ce8cff 0x1bb23e7c5670cf9))) (q (q (w 0x191a41fc19b1052 0x130c29b4841849e 0x2c32261c58d0b16 0x246a29bc5cd086e) (w 0x77c2aa484388c6 0x211e41786ce908b 0x145430682fd0a5d 0x21262b3861085fb)) (q (w 0xe92428c1d30a15 0xecc28448598876 0x217615b864690b7 0x19ea26bc65d09ad) (w 0x23a233dc1b311e6 0xbea42fc791098a 0x15ec30c86e50ba6 0x2ccc5258135055e)))) (q (q (q (w 0x163417080510a56 0x131433d84c510be 0x191c11184f085c3 0x1b5436e86bd1236) (w 0x164c332864b0db6 0x13cc0768b9e8447 0x88a2e9c1df0f46 0x131c1b585d3026a)) (q (w 0x199428980511666 0x235c23080d90b26 0x6b421f87ef08f2 0x13142c682af16e2) (w 0x24fc29882e11546 0x4d626284e110be 0x3b455d4223941e 0x7ec402436b93a6))) (q (q (w 0xf4c56f836b0866 0x3643c8893f0aca 0x131447482e7055e 0x110409a86790446) (w 0xb5c36c82e103be 0x36617081350cf2 0x36411184c50945 0x36617081350cf2)) (q (w 0x2cea09acac90db1 0x16d4335864f0662 0x7ee124824d0bb6 0x88e0a68191129d) (w 0x944296861505f5 0x9c43b4830a85c3 0x2b7c06f86c901b2 0x2c9a198c42d0262))))))) (q (q (q (q (q (q (w 0x11d43d2436b85c6 0x9c41b58a568947 0x2b7c09889c086d7 0x21421b5c42106d6) (w 0xcd418d45318a26 0xcd60c485368637 0x7f22e9ca5d02a5 0xaa408c82150136)) (q (w 0x1b6405f8ac8842b 0x65422046158d92 0x54c0e181bd1622 0x19e6139864f82d6) (w 0x70c0cd84411621 0x94417d467b837a 0x109621283208d7b 0x1bc236ec18d0ddd))) (q (q (w 0x206a33bc5d10cee 0x3bc3d146ef8f9e 0x1f3e25485368f4b 0x222a1fec24707f9) (w 0x2c540684851848e 0x33c00440d18142 0x26ba067c0a101a2 0x33e067843306b2)) (q (w 0x2dc068c3b30849 0x34a067c0cf062e 0x28606780a1146e 0x33e33b85d10da9) (w 0x2c6a2e8c0bf0f69 0x60c1154677886a 0x1ed63d286d88307 0x1fec0de81ad0611)))) (q (q (q (w 0x54c2c985b7048e 0x1fee06f86c9104e 0x2c941b682cd04e1 0x37c36486a50176) (w 0x22743fd817f04fe 0x2420bfc30b0ff6 0x60a048c309059e 0x15542e785b701e6)) (q (w 0x1bf411186d90b26 0x15a0c1c1a10d92 0x7040de805b02aa 0x1a9405d81830bb2) (w 0x1b241238acd0506 0x25340bf813101be 0x11a43d286b680af 0x1b640a9834905b6))) (q (q (w 0x2e7454e879b08de 0x298402b8305055e 0x15e06f86c9129a 0xc8452e85bb16e5) (w 0x4c43648b9d061e 0x60e02b80df02fe 0x1adc19080ef1319 0x1b240f182e30db2)) (q (w 0x6b459c42cd81be 0x4c41668b9d0306 0x60e18280df02fe 0x11340e981df0b85) (w 0x1adc0de805b057a 0x20143838b9d0db2 0x3643cb8983035a 0x37c36481510372))))) (q (q (q (q (w 0xc1402b817f0262 0x77c26d42cd8306 0x704226805b057a 0x1dca1a4c1bd134a) (w 0x1adc07783490312 0x1b6410982db043e 0x2e745dc8a9d02a6 0x5fc09886c90e0e)) (q (w 0x60c18282af01be 0x58c53c4213859a 0xb740f1815312ce 0xc140c182cd0426) (w 0x3bc55086b68307 0x2ec4d9815515ce 0x54c13c821b0d4a 0x91c09886d9113a))) (q (q (w 0x3640bf81830602 0x42c109c0df0d92 0x5244dd88c48437 0x8443e984d90202) (w 0x230447581530f5a 0x86c381817f0602 0x55439941498306 0x54c4d9846104f2)) (q (w 0xc0402b80df0f9a 0x60c10d870302fe 0xdd42c141498292 0x51c34c86c90192) (w 0x4c40a481b90f92 0x60c06f805702fe 0x253c0d7830e8293 0x37c44e82130f72)))) (q (q (q (w 0x6be0a4818300ae 0xcd20dcc703061d 0x8345ab88eb094e 0x6bc11181b90ed2) (w 0x60c18081490dfa 0x5fc06f86ff00ae 0x1da4103820c80af 0x1e242414149959a)) (q (w 0x123c005876905da 0x199c4758189118a 0x2acc289851b0a2a 0x164c2df86750ca2) (w 0x1c140a4870712e6 0x15c3808131159a 0x37c37e828f0dfe 0x88c0bf8301048e))) (q (q (w 0x256c364414981be 0x1f3c1df850c8307 0x2bf40c4829f118a 0x16ec0c1805b0382) (w 0x1c1c19483210a26 0xc140f182af153a 0x15c380817f0262 0x37c37e843d0dfe)) (q (w 0xb1c21141498292 0x179c06581d70296 0x16dc22183630bbe 0x52e06f86c90b26) (w 0x52c24781890fc5 0x14b419b83c908d6 0x145406d882f107a 0x16fc32885930cea)))))) (q (q (q (q (q (w 0xc14123870101be 0x16c05d836c81b7 0xa0c14083810d4a 0x1b2418280db0e0a) (w 0x1c1206dc13101be 0xabc54e882f0736 0x5fc37f844101b6 0x25cc38381490e02)) (q (w 0x29940e140db80ae 0x256c076805b0e32 0x4c406d87a710fe 0xc842dd814902fe) (w 0xdfa06dc0df0d92 0x526379869900c2 0x1bca06dc10b01b5 0x1adc21981450b42))) (q (q (w 0xc842e785bb01de 0x4c406f86c90192 0x110c545414b8db2 0x5540ae8983038a) (w 0x2b24116824704a6 0x164c2db814b03be 0x1a942d186f300b6 0x179419085bb0286)) (q (w 0x51434c805f0b52 0x3c41b680ef0d6e 0x4c406485cf01e6 0x1b6406f86c902fe) (w 0x11a42b741af81b6 0x2bb42e882470e0a 0x70c1d881550686 0xc5c1a887c5071e)))) (q (q (q (w 0x18e40d7823313c6 0x168c02f86f31336 0x50c0a286a50d32 0x3bc078805b0d6e) (w 0x16ec31f85b701da 0xc842c985cf06da 0x4c406f86c90192 0x15c06d814b0db2)) (q (w 0x1a3c1dc405782fe 0x207421283c3012a 0x173c01a8065063a 0xbd4054409586da) (w 0x1e5444540a9855e 0x50e214873e81b7 0x191c34183cd1605 0x214a0a5c3290dde))) (q (q (w 0x4dc06481790e4e 0x9ac55e823082ff 0x222a0d7c1510a8a 0x93c39d83ad0526) (w 0x1af415787e0838b 0x78e54e8a9483af 0x164a103c13d0d01 0x12ec5a7420d8c96)) (q (w 0x86e15a8b408427 0x87e3a28b250259 0x5a43b088570ee1 0x1c1c08586e484a7) (w 0x1b9456f8646858f 0x16c12e42cd819e 0x2b8c5d28769028e 0x15ec2e786910e8a))))) (q (q (q (q (w 0x37c36186af01de 0xb4458342db8866 0xbb63bc87d485bb 0x173a180ca4b09c5) (w 0x54a19ac6a50176 0x73c103416582ca 0xd0e29a8314840f 0x11b20fecb4303f9)) (q (w 0xd41014349829a 0x21fc4ad822d15da 0x1b62101c7450bfe 0x1a6438387011066) (w 0x14f422e43638dca 0x11dc2ca827502ce 0xdfe127885c82cf 0x14a21c0c43b1109))) (q (q (w 0xcbe2328445065e 0x5920e7c1cf03b5 0x122c3d54165835e 0x47416641af872e) (w 0x158c123809b093a 0x15bc2878009032a 0x212c23a833d171a 0x103c2098527062a)) (q (w 0x8c3b08353080e 0x16543a9843b0c8a 0xc54293850a8047 0x1ee4474843f03ea) (w 0x103c0b581690012 0x84c51f8a9706a6 0x12ec0a685950eb6 0x1b6407783908137)))) (q (q (q (w 0x10cc37986990d6e 0x19e4307411d8842 0x76e0a784330b2a 0x3bc2ca83fd0c8d) (w 0x290c5d24213856a 0xc843b985bb0312 0x2dd2166c2b501de 0x2c1219ec05b16fa)) (q (w 0x16c3f841e983d2 0x65c3cc438f92b6 0x1504223419785aa 0x126424887128723) (w 0x14e420f841b0696 0x159c2e6867d0ca6 0x15521cbc189086a 0x9dc546439b8192))) (q (q (w 0x13440ac85b0875b 0xec6064888b045a 0x16c1e1c1630385 0x6f43848302879b) (w 0x1af4393895a87fb 0x15e429885548843 0x4ee234813a8853 0x1932223c4691061)) (q (w 0x5440cb444d88d2 0x11960778772832f 0x26bc22a880913c5 0xd6400180730b4e) (w 0xdb2001c8810866 0x2c3c00440738192 0x28e21acc0030866 0x32440e445584ee)))))))) (q (q (q (q (q (q (q (w 0x836106891a88d7 0x155419084ed118d 0x11b612b80bf0eae 0x94429284ed0451) (w 0xc743de812a8907 0x2e9435a44918706 0x216a248c4910dae 0x126639883e90a26)) (q (w 0x83a268c34d12d9 0x96c28e80ab03b2 0x16a418685d70562 0x173a055c15b0bca) (w 0xd620adc735044a 0xb9c08f41d9864a 0xbd414b411f80a6 0x15ec2db85bd1592))) (q (q (w 0xe7a107c1df0b26 0x1952112c30d0c66 0xc743a5430d82aa 0x13663fc89de864b) (w 0x1af226dc16b0a41 0x89a276c80b0c06 0x62418281bd048e 0x182c405829d055e)) (q (w 0x130a113c1df0bfa 0x27fa14ec2e5085e 0x8b2261c5cf01da 0x17fc0ef850d9506) (w 0x47c0a9451b8af6 0x1ed435b411f815e 0x256228ec0df0d92 0xbd4422435586aa)))) (q (q (q (w 0xb4408a42f58f46 0x12f42ab40b18162 0x63e2d8818e822b 0xb462d58627069d) (w 0x15ec1b685ff0a19 0x1e9c54e82de8a1b 0xe401d855a85bf 0x15a429a85488073)) (q (w 0x77c11645218b2a 0x1b2440786d88a4b 0x285c53145298dca 0x16541b686a900b6) (w 0x289c5b783148a5b 0x195a298c5950f3e 0x15b229ac5950fa6 0x1262ca826b0092))) (q (q (w 0x11c420887d30ad9 0x290a29ec5950d12 0x10b40a982e7167e 0xc7437e40338066) (w 0x20ec12388ed1472 0x1894019870709ee 0x3cc07880650b66 0x18c4308867d0d6e)) (q (w 0x159c16685cf06da 0xfc42ca86d90642 0x1b941fa83f914aa 0x2f421986f301be) (w 0xcf41b640338d4a 0xcc02486a5017a 0xf82024c3f114aa 0xcf636482c7049e))))) (q (q (q (q (w 0x1b641f0c51b06d9 0x74c19e43f5817e 0x93c05f857b0aaa 0x1f4a163c6c9058e) (w 0x16544b889770812 0x14d411b8840867b 0x284c02b81530dca 0x16ec076805b071e)) (q (w 0xb1c190833506da 0x12436480bf07ea 0x1263528a5507e2 0x1a9402480bd0a59) (w 0x185435981528093 0x9c406f859d1452 0x29542bd85ff14ae 0x12435280d70262))) (q (q (w 0x2fe12386468093 0x35e076805b1425 0x1b943f681450535 0x17fc35b8699038a) (w 0x16c03085bb0c22 0xc842b3857b01de 0x1b6405e833506da 0x1b242968032838b)) (q (w 0x12452a83f1038a 0x1a9405e84330de6 0x173c06b836c8067 0x1a9405e815301af) (w 0x295402480330a7a 0x1a9405e852d07e2 0x28a42ce81528067 0x4c452b82710fda)))) (q (q (q (w 0x29541f880490066 0x1f4c448856c8067 0x98c00640498b2a 0x184419085bb0b8e) (w 0x1c1401a88230ace 0x16ec05e883506da 0x1b220e2c0330642 0x71411bc70508da)) (q (w 0x37c11b42638066 0x8de019826314ae 0x1ada131c43b0741 0x295c0e2429b885a) (w 0x219421441c581be 0x95c163c5950642 0xbb416a87d484af 0x1b2412b870485db))) (q (q (w 0x71411b803315c6 0x18ec24183ea838b 0x4aa11bc6750b6e 0x71435240398072) (w 0x97c0568026838b 0xb3412c85c50b82 0x16a400681390632 0x1b9437986d90002)) (q (w 0xd41f583b7076a 0x16ec31f86110026 0x1a342e7836d0b8e 0x2f421983210ace) (w 0x110426d40018066 0x35c3f886fd02ca 0xdb402d86f3103a 0x71401984330002)))))) (q (q (q (q (q (w 0x93c0064001817a 0x184401a86e50d92 0x173c1b685c70b76 0x2f400083210ace) (w 0xd1418a40018066 0x9ac536856b0776 0x54c2fd84710ab2 0xc52006c1c50b2a)) (q (w 0x10c0e2402789ba 0x4b402d88028087 0x91c27b86110b96 0x2f40e2846f0086) (w 0x172c412812c8087 0x10c38084cb0c22 0x1c1c05e86d9056e 0x2b61dd84468087))) (q (q (w 0x1bf409cc81d0de5 0xcc006816702cb 0x405e8433038a 0xf5c11781c2801b) (w 0xecc29181b30c86 0x16c41183eb0086 0xc841b681650c7e 0x10cc0e280330b2a)) (q (w 0x10e0068001017a 0x3402181f30985 0x14a2006c0bd0002 0x2f437286c9049e) (w 0xecc34481528087 0x59e190863f07d6 0x80a117c1c50066 0x4c22e86c902aa)))) (q (q (q (w 0x18fc23b83ed062e 0xc842bd836d02ca 0x4e0e280330b2a 0x11dc21d888d0701) (w 0x4c11742038b2a 0x10c14780bd0002 0x35a000c00d0866 0x340218001017a)) (q (w 0x144401380228003 0xd4c207872f088e 0x1654101843b0bc6 0x295c000400d8866) (w 0x2b643c887fc8003 0x10d423b847509e2 0x8b40aa845f08ba 0xc5c33185ff03be))) (q (q (w 0x16fc2bd86d90d92 0xcc2ca810b0d1a 0xfd2009c0df038a 0x4c34386c905be) (w 0x406f8ae3038a 0x22e41e781528027 0xc5c02d8057092e 0xcc364855f06da)) (q (w 0x406f8ae3038a 0xcc0b240138026 0x4c21980df15c6 0x2ec418340138002) (w 0x71413889ef0b3a 0x600981310002 0x1a92009c0df0691 0x5ac10f40018002))))) (q (q (q (q (w 0x21b426c864e8047 0x8e0008023016e 0x15ec2ff87950815 0x1b2419085bb12b6) (w 0x10cc2bd8023004f 0x10e3ca83408067 0x2f61c785cb0c22 0x8e21980230af5)) (q (w 0x440ae85b10bcd 0x1245098152838b 0x12602481528407 0x146c07682030db1) (w 0x3244ad887f00b6 0x8c19085bb0d92 0x401983f112de 0xd7c4918202845f))) (q (q (w 0x146c24b803f0db2 0x1b2418b831f0632 0x3b402d80350de6 0x173c1b6868d07d6) (w 0xc8431f80330002 0x1b22019c22f0046 0x8c019822f8192 0xbcc0d140238866)) (q (w 0x2e20d1cac90067 0x17942d4806301e6 0x2b24116825502ba 0x5762bd85ff03be) (w 0x28142f5804f0881 0x20640ed865b02a6 0x19ec2ca800102d6 0x2a417e404f82d6)))) (q (q (q (w 0xfcc24080ff0e0e 0x8dc0e986d907ee 0x1e5406485551592 0x1304372804f0d92) (w 0x19f42c98adf020e 0x1c142bd85ff0ace 0xa9410741db8046 0x15ec2ff83210b76)) (q (w 0x17245bf420f8192 0x44b78048846f 0x2c424b81528093 0x248c2af8055062e) (w 0x3fc11b804907e2 0x1b24372820f0db2 0x2b7c0988001009e 0x10cc0ed80230982))) (q (q (w 0x16545cb8b048047 0x1f0c22c40498002 0x15607b82dc809f 0x1260a9815f0091) (w 0x1ac440b80770e8d 0x17ac024819b04a6 0x20a2024c7610002 0x288c20987f1000e)) (q (w 0x33456940b18336 0x42f580091702 0x42ca865b00ee 0x12405840f78ec2) (w 0x3dc01340498db2 0x10fc4558049051e 0x1ca40e740498046 0xc7403080490e02))))))) (q (q (q (q (q (q (w 0x1b9437986fd0d32 0xa2438640498046 0xbbc41f894f013e 0x263c0368253132e) (w 0x66c43e87f10f3a 0x27e45587610002 0x42f583c702a5 0x14920e7c76101ef)) (q (w 0x73c01341db8192 0x73e011843f1156 0x1ac42098a330cd9 0x427d8a2304a6) (w 0x10fc36c82578ec2 0x2f605e86c884b3 0x8c12c86e50db2 0x65424e40498092))) (q (q (w 0x2b4c0aa81530e56 0x17ac18e80cd0f62 0x1c1437986fd0012 0x1d842ca865b0e02) (w 0x164c3258001087e 0x73c024828f004e 0x11e41a140498046 0x54c57a87cb0ada)) (q (w 0x42ca863d1246 0x12451f88f1039f 0x54a12cc023087e 0x17ac30781ff1422) (w 0x10fc000859504ee 0x97e518800883ff 0x1b2406481a30475 0x181437286f30db2)))) (q (q (q (w 0x68e2bd85ff0b7e 0x1d84024848503fe 0x7fe0118259087e 0x248c2f6853102a5) (w 0x1e3c4fb8407125a 0x7fc0cd84fb1446 0x42ca804904b2 0x183a024c023087e)) (q (w 0x7fe000859504e6 0x1692024c4330091 0x213c2244259818e 0x200a135c31d15ee) (w 0x9ac224805b08c2 0x2a1c32a426b863a 0x1bf417f831d088a 0x164c32586f30dfe))) (q (q (w 0x9c621980490046 0x2210fc0b7043d 0x1ac4498875f008a 0x87e0008595043e) (w 0x55432a831d0c5d 0x1bfc37e857b043e 0x87e024802304e2 0x1b24144c0c907c1)) (q (w 0x16c10142dd8db2 0x16ec094836d01da 0x118429041298642 0x1b040a98445067a) (w 0x192c09483e50192 0xfc45c883f10b26 0x88c024802708d6 0x1bcc36482710002))))) (q (q (q (q (w 0x10cc01186fd043e 0x15ac10b8b048407 0x5542308277047e 0x17a432a84450e0a) (w 0x85e0008595063a 0x87e2c9864b0c5e 0x1c140aa82770461 0x9c618e85e90caa)) (q (w 0x1c0417f821f0c5e 0x192c00086ff0dfa 0x12401182030b26 0x79a16ec2dd043f) (w 0x3244ad812900b6 0xc842dd80010b2a 0x79e2af83f10253 0x192c2f4831d0e0a))) (q (q (w 0x12437f82dd0b26 0x80c38080230dfa 0x126317821f0d92 0x101c2b180530131) (w 0x7fc2f181530012 0x1d8412b85eb0cb6 0x8c21f80010b2a 0x1242608adf0262)) (q (w 0x85c542870080a7 0xbc07b40998dfe 0x9c407f8701046e 0x11140aa84610132) (w 0x4379831d0caa 0x2b7c26084330dfe 0x14c17f86fd0092 0x14e01185930c96)))) (q (q (q (w 0x2660e18b2b09c9 0x73c04f87950269 0x130421f8a3f11e2 0x8c02986c90192) (w 0x83c372409f8092 0x3de02480530d92 0x10fc04f8aff0f1d 0x27e0248adf0046)) (q (w 0x1c1c3bb842d0429 0x118404c8701003a 0xbfc32a844502aa 0x3fc04f80a90dfe) (w 0x10941d980f70db2 0x1b9409886f3063a 0x18c42b3867d0dfa 0x17fc2df86510642))) (q (q (w 0x8c2c9864b0af6 0x14c36480c915be 0x13da00ec4330092 0x159c30888df0066) (w 0x1b62011c5bf0c0a 0x91c35b86c91272 0x408e81470616 0x2019c01d01be)) (q (w 0x2b140f140499386 0x14e00e80490066 0x104c36c87e70431 0x1f1c38386b700b6) (w 0xfec3be81951172 0xc243b1882702a6 0x4c436489bf0192 0x7406f800100a6)))))) (q (q (q (q (q (w 0xb2c0c887e280a7 0x26600e80df0f2e 0x7400082c904f1 0x27c34e8152813f) (w 0x10cc02480330132 0x14e029801d0882 0xabc3b180490a39 0x40298131164e)) (q (w 0xa0c1824053803a 0x54c48781ad0f72 0x209c00080df129e 0x2660008a6f028e) (w 0x400e89c30065 0x209c5e6894e8067 0x37c09889bf0612 0x2c402b409f8002))) (q (q (w 0x10cc21f80df0132 0x74029809f0066 0x2643c780568133 0x7404f80330216) (w 0x8fa00ec053087e 0x16540b5826903d6 0x2c62019c01d0002 0x74000827d08e2)) (q (w 0x1e540bf86b680a7 0xf1c00040998d92 0x2a657d8934813f 0xb9424588590f51) (w 0x128a058c01d0baa 0x6cc264842f1246 0x52a07bc01d0002 0x1c0438386ff056e)))) (q (q (q (w 0xe942c541358dca 0x52e00e87a10916 0x5fe00e814f05d9 0x1d841df8a2f0011) (w 0x6be00e843b035e 0x2414681f501b9 0x28e44d480450f02 0xc02022c16b003a)) (q (w 0x7426280dd8a56 0x422a801d038e 0x1b9456f82cc8367 0x17520e3c6b70db2) (w 0x1fd457641cf885a 0x1e540d7857b0bfe 0xce01986c902a2 0x118438381c909ad))) (q (q (w 0x2c438089730ace 0x11c4029827d0d16 0x1b64019854f079e 0x400e82010dca) (w 0xf7c29f4033838e 0x284424e8413080e 0x654143875d0ac6 0x54c00e843b0bc6)) (q (w 0x10b405440538866 0x16c03986c88153 0x47c44a811a80e7 0x163448780010282) (w 0x2c426080728163 0x163448781b50382 0x16b2039c42d05ce 0x233426880f104b2))))) (q (q (q (q (w 0x237c4ce8b5d0396 0x130434c84350e0e 0x68402282870152 0x1b6437286ff02a6) (w 0xc842dd87050de6 0x16fc328857b0c32 0x71c01980530866 0x281433b81d0808b)) (q (w 0x5540b981d50afa 0x4c4260813d054a 0x324576888b0be6 0x1b243ca80270e0e) (w 0x18642ff804500e6 0x1b64190857b0b76 0x165402986ff0dca 0x54c0d081c70002))) (q (q (w 0x2022c4330066 0x6cc34c405388aa 0x153c00e8135119a 0xc842dd80c90de6) (w 0x8d2039c4330d92 0x25cc15c80a98392 0x13040d982a50e02 0x16ec2ff85bd00e6)) (q (w 0x1b2406483210af6 0x1c1c37286d90dfe 0x153c006805301ee 0x740198153008a) (w 0x10b42c3400d838e 0x10cc00e82628067 0x58c0a689b302c6 0xcfc004400d801a)))) (q (q (q (w 0x165413484b316ca 0x1a1424840458002 0x91c3b786110b96 0x7d42c688b70362) (w 0x1b4004834b080e 0x22e419f84a100b6 0x1140a98195097e 0x7408e8adf0dca)) (q (w 0x14e00684330002 0x10b42ea893702a5 0x1bca029c01d00a6 0x14a039c6fd012a) (w 0x2fc45b4053813e 0xcfc036800903ea 0x33c02281531172 0x408e8adf0dca))) (q (q (w 0x1ca058c01d00a6 0x10cc00083e7016e 0x1ce260801d001a 0x1cc0a988ab06c5) (w 0x2412029c053001a 0xefc0fa80cd01f2 0x54c19f857d0012 0x2c40298141008a)) (q (w 0x11604f801d0002 0x6c084810f01c9 0x174c27e80770836 0x28543f0875913aa) (w 0x2d2425b8af91612 0x54c21980010802 0x47421685d5126e 0x8bc28f401b803a))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc3ca86990e02 0x114219801b0dca 0x7425b80dc8037 0x200424a894e80a7) (w 0x1ce1a481530296 0x1adc36487950c35 0x1cc202850b0db2 0xd240a9848b15be)) (q (w 0x340228595003a 0xd2400e8153039e 0x1b62039c00d008a 0x26602286e50132) (w 0x742c084930eb9 0x1a1454183828163 0x19cc117831d0f06 0x1c1436487950e52))) (q (q (w 0x144c2cc86fd0de6 0x106c1a580b10066 0x50407c80af0232 0x241df8099085a) (w 0x53c518833f0e02 0x400d805300e6 0x74022800d0866 0x1dcc0ac899a8037)) (q (w 0xee4152822b0c72 0x7742dd85ff07e6 0xc842bd82c7084a 0xadc117831d0aaa) (w 0x1bcc38286c90f2a 0x1c1c37286d90dfa 0x10cc00e80450036 0x12f4353401b801a)))) (q (q (q (w 0x42f783ff1246 0x25434d4033803a 0x2e02022c01d06ea 0x1bdc02d84e71722) (w 0x4e4419836d07e2 0x1a5c2198001003a 0x10cc02286f50dae 0x413b80330e0e)) (q (w 0x1b8c1ba86948067 0x6c00684330066 0x15ac58f847e8067 0x11c41ff8923033a) (w 0x16540a785fb0bd6 0x1160008277003a 0xcfc00481f5116d 0x9dc0008b65003a))) (q (q (w 0x13fc3b040538002 0x7d404d8009075a 0x74569824102a6 0x1ce000827716ca) (w 0x130403980b70065 0x6c006804500a6 0x15ac25c847e8067 0x11c413e83ff1246)) (q (w 0x42ca814f09ce 0x2bc0754045803a 0xb4142833f0012 0x1141a481531462) (w 0x4c456f84c107e2 0x1bcc1178095103a 0x7400d80330dfa 0x6e00684330002))))) (q (q (q (q (w 0xf643dc8b5904d5 0xd841cc80aa8067 0xc9457b80f304d6 0x1845ae84f90e02) (w 0x31c2df87050cfe 0x10cc37986fd012a 0xc8431885bb003a 0x159c32e857b0c32)) (q (w 0x1160d085930c96 0x1c04004806b0f61 0x1a640a080330afa 0x2b4c1f38153008a) (w 0x1adc05b86310c96 0xc7404a83210b26 0x1bf437987050426 0x10cc00086e50db2))) (q (q (w 0x6c21e87bf0442 0xca022c01d001a 0x91c51d4033813e 0x1c043d88ab302aa) (w 0x14240f585130066 0x7421e85950a22 0xd8430e4033863a 0xfdc1928af7069a)) (q (w 0x49406180c707e6 0xcc1d9842507d2 0x18c431f86730c96 0xc7419085670b26) (w 0x1c1437986fd0dfe 0x34219801b008a 0x74c1d985108067 0x1e540648555084a)))) (q (q (q (w 0x1b2437986fd063a 0x10f400e85950066 0xce00684330036 0x1a43dd819302a5) (w 0x5541358700808b 0x2b4c121808102a6 0x2dc34c86310c96 0x25402283210b26)) (q (w 0x2d9437e86f30012 0x165413b874d0f7e 0x6c21e8001003a 0x14e019800d0866) (w 0x1b24034c0c90129 0x14c035c6fd0de6 0x14e0068433003a 0x1efc5b280450011))) (q (q (w 0x400e82770e9a 0x148c0a5875c808b 0x107c08b4073803a 0x144c05280af0a72) (w 0xecc27381b70d3e 0xadc2af842507e2 0x1cc38386e50192 0x159c33e80450d92)) (q (w 0x1b6437986fd063a 0x14c0988adf0982 0x3400d843d0066 0x10cc00e80010b2a) (w 0x3340808244801b 0x7cc10589f50012 0x6e000801d0b2a 0x9a019c5dd0195)))))) (q (q (q (q (q (w 0x27fa013c00d0036 0x2df4036898f0a1e 0x11600e8191068e 0xfc418b849702cd) (w 0x32409481e701ae 0x6c00e80270d92 0x10442854027801a 0x16540f78a6b1342)) (q (w 0x1aa029c19b003a 0x6c219801d004e 0xca41cb401b801a 0x1c1c5dc82af0a26) (w 0x3ec37f83bf0a16 0x24502850f08a2 0x28c4585879d139a 0x10cc2ca815302c6))) (q (q (w 0x3fc0bf84c1008a 0x3400e801b15be 0x1bb421e85c2804f 0x28c4585850f08a2) (w 0x1304022859502a6 0x6c56f80ff02fe 0x1ae013800d003a 0x1bb41df843d1095)) (q (w 0x28c458580090a1e 0x5fc013806b02a6 0x2b7c26080ff008a 0x3600e800d0036) (w 0x16c0de807905b5 0x54c123825d035a 0x51c18488270616 0x34000811d14de)))) (q (q (q (w 0x40a387628037 0x1240064027801a 0xb4c073401b8036 0x141c47b80b513c2) (w 0x1dc06987610eb2 0x263c0b08181132e 0x282442680070f3a 0x14c0cd81530fe2)) (q (w 0x42c06f8433003a 0x9c000800d0f4e 0x6e00680570036 0x6b40de815505d5) (w 0xc2c4138153048e 0x4c436489bf0612 0x400680df0036 0x4aa006c5530003))) (q (q (w 0x6e19085bb104a 0xa2a00ec0011195 0x5cc01940278002 0x12615b84ec808b) (w 0x23d451c88191705 0x165a029c54b02d6 0x8140f2406b8002 0x173c2aa805d00be)) (q (w 0x274a02fc64706da 0x2c2418a877507a6 0x1ce00084cd0fc2 0x1de26684b70fd5) (w 0xf2419b879305f9 0x17e417080798c26 0x77c2cf82bd0f0a 0x1e5403082b70a2a))))) (q (q (q (q (w 0x1bcc34c87070d92 0x7436c80770e0a 0x364598815280c3 0x13b436440778da2) (w 0xabc20b80ed00ee 0x1fcc470858d07a6 0x12dc40a8791062a 0x1e203bc001099a)) (q (w 0x1e1417085f901de 0xadc28a80490b3e 0x1c1438386c90f2a 0x7403086d900ee) (w 0x13d421a804e8093 0x1c1c35b87af0766 0xadc15a80ed0526 0x159c30884cb0036))) (q (q (w 0xca00dc0010e02 0x8ec15982b1039a 0x1b243ca81df0d7a 0x18442ff86630036) (w 0x1bcc2b3857b013a 0x12436c87010e0a 0x25aa00dc0270886 0x1dec35b40338002)) (q (w 0xd64064878d043a 0x1b243ca81df0066 0x6c1ab801d0db2 0xefc1c8872c8067) (w 0x150421d888f0012 0x6e00d80030066 0x1b92019c4b70ac9 0x324407401b8036)))) (q (q (q (w 0x3c4032815c8093 0x13e06485cf06da 0xcc438382b70c19 0x14c52b4061883e) (w 0x1c1a029c01b0982 0x10ac216832d05f2 0x2e5a03bcadf083e 0x2440c81e90966)) (q (w 0xccc2a5816b0cb6 0x295c029870100ee 0x130456f87050db2 0x2112029c0010036) (w 0x1b243ca80798192 0x14e36c80530103 0x419183a70715 0x26e01483d48133))) (q (q (w 0x1d041ac85f70142 0x14c1ab80990856 0x130456f8a570262 0x414580010036) (w 0x77c10d401b8dca 0x14e36f86d10d7e 0x279c15982b10089 0x20604086d8808b)) (q (w 0x20204cc18b052d 0x27e000828b003a 0x3bc15a815b02f1 0x4b2052c5670c22) (w 0x16c3a740ab818a 0xc842dd86310922 0x12dc24d834b013e 0x97a058c09f087e))))))) (q (q (q (q (q (q (w 0x138c3d783af01f2 0x238418883d302a6 0x2c421680330fe6 0x12dc3ac8a3f099a) (w 0x2c6000809f087e 0x1dca05ac2b508c9 0xf4c15787af01da 0x10b401987f30b1a)) (q (w 0x1b6405880b50d5e 0x10fc25b87ef0312 0x112a019c001013e 0x1adc18e8ba51506) (w 0x16ec17f86fd0de6 0x1b642c9864b0642 0xf62058c09f0066 0x1442f08311053a))) (q (q (w 0xcc0588001085a 0xba2019c6c9099a 0x292c20681050656 0x2be403987e10fd6) (w 0x75a039c6cb096e 0x2c601986df1092 0xcc06c885500e5 0x10fc25b849b0eb2)) (q (w 0x144c00a4073813e 0x2c4039842d0fe6 0x27c21f87ef0312 0x1f6200ac0010066) (w 0x55c0ac84d10182 0x10dc40782b10566 0x1aec5af86bd0eaa 0x184411080530d72)))) (q (q (q (w 0x16f42c985b70ace 0x14e05281df0af6 0x1af43ed84370e1d 0x144c2c582af0c8e) (w 0x12c1d984f509e6 0x164c33285670c22 0x14c35a40738002 0x77c0528073085a)) (q (w 0x27432884cd0db2 0x5604f8033002a 0x27c21f83570ecd 0xa5435b4033802a) (w 0x14e00080ed01de 0x16c0018a0f12fd 0x27c19085bb0256 0x2960cf89d080e7))) (q (q (w 0x1994328805300e5 0xbfc37f8593013a 0x27c00a80330db2 0x10940938324802b) (w 0x1ebc20c83b30696 0x3b407786b7085a 0x4aa019c001063a 0x1ec401980739506)) (q (w 0x16ec36c86fd063a 0x1bcc2c9864b0642 0x27c00a87010e0a 0x1adc21681d88163) (w 0x62426a80b50726 0xd5c24d84a5094e 0x159c231865d0162 0x1c1436c86fd0e02))))) (q (q (q (q (w 0x2c600a809f087e 0x1c0402980731085 0x1bfc36c87050dfa 0x192c332865105fe) (w 0xc842c9809d0b76 0x5604f80150162 0x14e429782610061 0xadc27b88df133a)) (q (w 0x1b6438287070a2a 0x542b386110cfa 0x12c2018c4d3090a 0x19cc0e683c904b6) (w 0x159c46f88630c8e 0x1cf423182b70c46 0x1bf438087070a2a 0x27c01886d90e0a))) (q (q (w 0x12b42464031802a 0xf1439b40538316 0xcbc2c4817706e2 0x19443238863133a) (w 0x1844339867d0c96 0x27415b88df09de 0x1c1c28a85670b26 0x1bfc36c87050dfa)) (q (w 0x27c00a803105fe 0x123425a855a802b 0x19643378b3b0522 0x199415882b30b6a) (w 0x5cc10640318b26 0x191c340803102f6 0x543724073886e 0x276592812a802b)))) (q (q (q (w 0xa4c43183c505f9 0x1ebc35b40b181de 0x12436440b58002 0x1b6400a800d0f2a) (w 0xc940938094802b 0x16ec43f86c8817f 0xb140d440c58642 0x10642d280f5083e)) (q (w 0xd2c01d808d018e 0x19f430880bf012a 0x23600080ed0ace 0xe0c1b0803b05a1) (w 0x29a4415403b95ee 0x15542db82c30126 0x29ca049c5930c8e 0x21fc4ad80ed00b6))) (q (q (w 0x5600a86e4817f 0x32e255836709a9 0x15742ba82f71455 0xfdc0d340cf8e62) (w 0x108c1e480ce81af 0x197406b84af05f2 0x33e23185670ce6 0xe8c18a802b0011)) (q (w 0x3a41ea80af030a 0xc05083f101c6 0x1bcc1a883eb005a 0xcc20c83b302a6) (w 0xa6c2338b931716 0x295c190863f0262 0x48407684c115be 0xd84112402b8002)))))) (q (q (q (q (q (w 0x2bdc19283f707e6 0xc8431880cf103a 0x13c419780b08067 0x1840ec82ff09de) (w 0x159c33e86730a2a 0xea42c986650c96 0x1c1c01986f30982 0x1bf409081230056)) (q (w 0x1422030c13d026e 0xc52058c72d087a 0xefc1dd800907c6 0x37600080030982) (w 0x100c25683b10d91 0x144c02c80b103a6 0x159c33e808b0a72 0x1bfc15b85930b6e))) (q (q (w 0x37420b841f0e5a 0x13041d4863500c2 0x1bcc07880f301da 0x48c01587070066) (w 0x4dc37e87050242 0x1bfa02cc001027a 0x1c1c21f882f0c0e 0x206c065862480c3)) (q (w 0x1bfc4cd83f707e6 0xecc1ab800b07d6 0x182420b84190012 0x1c0403b846300c2) (w 0xcc379800300b2 0x48c0158707056e 0x4dc09e80ed0242 0x18fc2b3867d0cba)))) (q (q (q (w 0x2b7c38286fd0642 0x6fc3a7400b8002 0x4bc1f7805b0766 0xce000863f0b76) (w 0xf5407e80290011 0x17dc20c89b1082a 0x2dc09283250696 0xc8409880810066)) (q (w 0x2c2608adf14ae 0xc7409b829b0db2 0x5404f86fd0de6 0x4443f040338002) (w 0xecc03e804b08ce 0x16ec09783ef00b6 0x409880870c7e 0x106408680e080b3))) (q (q (w 0xe4c1a582730ea2 0x32457b83250d92 0xb402c80b7024a 0x14401985d502a6) (w 0x295c19086310262 0x1b6400584c115be 0x1bcc18e81370536 0x400a809f0dfa)) (q (w 0x13a41ca88388067 0x21d41f78063007e 0x159c339865d025e 0x35c190863f0b76) (w 0x105404d800880b3 0xc941a585f71362 0xccc02c80b7024a 0x2b7c52b813105fe))))) (q (q (q (q (w 0x118c09b829b0982 0xc742c9864b1106 0x10e202cc0010dfa 0x187c0258649090a) (w 0xdf4014839500fe 0x105407e834b0012 0xfbc02d83b308ce 0x16ec098812f103a)) (q (w 0x295c190863f0c62 0x164c32588830982 0x456f8609063a 0x16cc1a684388053) (w 0xfcc30f88b30c92 0x1b241ca84030932 0x31c0618af7064a 0x16401481250192))) (q (q (w 0xcc3808883086a 0x159c33986f3063a 0x192c190863f0c62 0x2c38286fd0b26) (w 0x4dc14d809f0db2 0x9cc08f4029802a 0x1c7c0668b9301c2 0x2c5400480f9015e)) (q (w 0x130456f8a570262 0x76405240338006 0x2403783a900a2 0x13040018adf0c12) (w 0xacc48a404b8002 0xdc23187730796 0x77402580670e02 0x8a4097815903aa)))) (q (q (q (w 0x1e540648a6915da 0xdec01980810d92 0x4f4383829b0052 0x16ec2b38673026e) (w 0x1bf42c985b70642 0x5436c800b0e0a 0xfdc01f4029813e 0x207443a83ef00c6)) (q (w 0x1bfa019c31d025e 0xc941a58487093e 0xda42538033024a 0x10fc28a88630a5e) (w 0x18fc2dd85670cfa 0xce0c486fd0642 0x18c04b85b3103d 0x16ec097887507de))) (q (q (w 0x122418d403f8c7e 0x18a431b834f073e 0xc941b0803d0b66 0x49406380c315ee) (w 0xc740678033007e 0xc843188137027a 0x1cd437e85930c96 0x1302019c2b70ee6)) (q (w 0xadc3b981891212 0x2c01480330de6 0x5404f86d90e0a 0x18b431d82328017) (w 0x3c44cd803b0c72 0x5618e81210246 0x22ea005c00b0dc9 0x19405540298002)))))))) (q (q (q (q (q (q (w 0xee000898a8067 0xd5201ec8bf0831 0x2be2025c00101fa 0x1c5a028c4b7147a) (w 0x25142c340598046 0x13d428983b30ce2 0x40b8406189e2 0x1c1402786d880c7)) (q (w 0x9540e2404f8886 0x1554116803501e2 0x16dc064836d0b9e 0x1be436b81df0b26) (w 0xa40138443009e 0x15a01ac0df0d92 0x173c02d80ed14e6 0x14ec064803506da))) (q (q (w 0x13e2938660806b 0x19652a89c30d6d 0x77c2aa82471241 0x19e06f86c90192) (w 0x10b41b54035806a 0x1de28984de80df 0x414580350db1 0xf6000803c806b)) (q (w 0x8b4123815507f9 0x16f42c985b70aaa 0xefc0fc407d8af6 0x54a03fc3c10cd2) (w 0xa0c140827b04de 0x1da040c92105e2 0x1bf203bc58b0766 0x55c4f34087806a)))) (q (q (q (w 0xc0c58b85ad048e 0x51401982af0576 0x52437982b9052e 0x2a4c1a583570312) (w 0x1c040768707007a 0x1b240ef80ef0d6e 0xb8c03b403381be 0x77c019829b016a)) (q (w 0x1b240768013087e 0x18c42dd80ef0d6e 0x16f42c985b70642 0x1bca019c0df0af6) (w 0x256c04a805b14e6 0xc842dd80330192 0x15c01a80df0d92 0x63a019c08701da))) (q (q (w 0x6ec0608037034a 0x312007c00f0f46 0xce019803781be 0x1d401ec3bf0011) (w 0x1de0018a730e5a 0xfe18e803f00f9 0x5600a831d14b5 0x3b400a80770de5)) (q (w 0x32401f4015890a 0x1d0c2d3403f8642 0xfc37983570fd2 0x1c1400a80b900b6) (w 0x1b24064813102e2 0x37c2c9864b0dfa 0x15c38080670002 0x9200ac033006a))))) (q (q (q (q (w 0x9600083a900e2 0x89c2dd800f0255 0x2ec286400f8d56 0x37c36489c30d4a) (w 0x1b240ef80ef0d6e 0x3c364403381be 0xcc02b848501be 0x1a6402d862a801f)) (q (w 0x1bcc0128a730e5a 0x1a943828a55103a 0xd437e89c302e2 0x406f86c90192) (w 0x3b407786b700ae 0x3e01b800f002a 0x9452a881d0d45 0x54c37e829904fe))) (q (q (w 0x24840408013104e 0x37c36480c90262 0x19401281388067 0x4c5668ae50266) (w 0x1b2406489210066 0x3c02b86fd01be 0x3e36c8015006a 0x156a009c00100c1)) (q (w 0x199427a83b31586 0x106200ac0010b26 0x420e40338002 0xde0008416806b) (w 0x178201fc0010aa1 0x430040618002 0x19e000894480cb 0x26c203bc0010ffd)))) (q (q (q (w 0x4408407d8002 0x21e00083728103 0x229a04ac0010e49 0x43e840978002) (w 0x2960008a008137 0x1eca055c00112b1 0x404140b18002 0x2d600087ae8107)) (q (w 0xf42059c0010165 0x41bb40b78002 0x2ee000882c8173 0x2a000c00109d5) (w 0x139c22640c3801e 0x3c37240cb8fae 0x15ec3a280be819b 0x88400781a2817f))) (q (q (w 0x14a2067c0bf090a 0x5941f885ef048e 0x33c110800f0192 0xbd2067c0c3017e) (w 0x33400780c90056 0x1bf456f81070db2 0x452015c00f019e 0xac06589230862)) (q (w 0x3c0678a5715be 0x445a5402b8186 0x464ad81db10fe 0x121406680230e0d) (w 0x1582011c6d90056 0x129c1bc808b083e 0x624076849d0f16 0x1b9415b88130f46)))))) (q (q (q (q (w 0x3c36c81df0e0e 0x18c011843f0056 0x247c2b7402b8186 0x22e4918469009e) (w 0x3c05f80250981 0xc9205fc02b0442 0x624252834b0246 0x1b9415b88130f46)) (q (w 0x1bcc0ef80510e0e 0x8c37e86d90982 0x2fc01580c3001e 0x8e0618063087e) (w 0x1cea015c0690e21 0x1844356824f0b72 0x6c01140518ace 0x114340401b801e))) (q (q (w 0x77c2bd85ff0c8e 0x6c0148022808b 0x8e14486d88037 0xec413280f305e9) (w 0x3240ed888b02ea 0x1a60ef857b0bfe 0x194428a80530a2e 0x13d41db84f10b7e)) (q (w 0x77c2c98665086e 0x1c1c0378012817f 0x10dc0ef80d5017e 0x1bfc37e86d914ae) (w 0x164c332800f0046 0x3c04f40138036 0x1e4446a40238026 0xa4011406f84ce)))) (q (q (w 0x2d6c03f40138026 0x4c00d82210cd2 0x8c013843c8047 0x8e009801b0186) (w 0x222a015c02b0df5 0x1c1c054824903aa 0x15ec2ff870112e6 0x30c2a780cd0dfe)) (w 0x1b64009801b0046 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139101778436253),(1,1695883),(3,113259563843727),(5,16644571322),(6,1499250),(7,1581242),(8,6288255113593283346388746458431520),(9,16107651127),(10,5682115147490138669098),(11,113809252540554),(12,9335174030109896728768),(13,15772106807),(14,1892535),(15,1085494518957588649),(16,131953946189936),(18,132505044172945),(19,1892466),(20,2040039),(21,76170813065805245010337824),(23,1085453832127914123),(24,492749472769627473792103522737424108576808),(25,14765605018),(26,14094516378),(27,14765670554),(28,10552019549200209526795),(29,2039991),(30,116007738851442),(31,1108009767442530418),(32,70730646814484620961644594),(33,792356587214293991532767223840),(34,34760380742478040651980832),(36,292766415130648608),(37,112713364906123),(38,130305953980587),(39,9187586551326027489394),(40,76167935004402137591898144),(41,13356005718149585920045),(42,102816485187731),(43,1917121),(44,623992506203507668607664840736),(47,282269976141709984769247461393),(48,8634067134976150306931),(49,2039922),(50,111063224967282),(51,15906521293),(52,163354978414220954758781132211328930480146),(53,246),(55,76473745650166569979412595),(57,492749472769627473792103545255422111186976),(59,120960373448851),(60,63225878478903),(62,14765605011),(63,76473745587089785239273586),(64,1085481323139809415),(65,15906480243),(66,936836693692129415),(67,114912522731674),(69,9187564028380088311922),(70,309519468007589184949010563099),(71,1378133375638200343),(72,1085496166010282144),(73,170161290346355208695832833746378959314966),(74,113813011112078),(75,115462278439051),(76,11585037196439035723821),(77,1053957775351300234),(78,157241303105562),(80,14161666199),(81,139104798335133),(82,111063292403859),(85,111064097464474),(86,136904366006386),(88,76171182131333993711485042),(89,120960037904523),(90,139102315061402),(91,8634004052691502841971),(92,1053955575052951699),(93,940943844543340039500693594210),(94,74962071650615597327720480),(97,2031802),(98,12214075418),(102,1523776),(104,14160543766),(108,139104395567159),(109,11438098323972840415282),(111,1581239),(133,16980123835),(137,842266599142613106),(157,135802236592242),(159,105557143257120),(161,1139547609754959986),(173,2213875032562933694490),(178,126457662341142),(183,8486430115496465662086),(190,1612345298024603689),(193,157242376847374),(198,623994323982949520452337795132),(203,8670811987840976789619),(220,76171477306278366437384364),(232,4132304886632550826000),(240,1396179110363332663),(247,102816485367922),(249,102816619585650),(251,102816350888050),(253,4126125166683064173642484422395012804478689324),(254,9335043393282626437235),(259,62126769504273),(273,126456388042925),(280,1121499123901980838),(284,9113533846159560597658),(293,13651153631026661310514),(297,1058470169796862119),(307,139102114127987),(310,1053968764360261670),(351,1072090530805336304144766730269),(375,76170997470230225832083610),(381,1441187618913452064),(383,128658296430691),(384,132506990575761),(390,752164366870962246),(391,76171477306278366437277864),(400,428),(402,56630151036942),(412,1135039612953886907),(434,9334894774494520754291),(438,2147663886),(447,4611978784842451255321),(451,72544293987523164351414387),(452,139104932765884),(454,188024609194009),(461,3758546994),(462,3099417838839076028432),(469,5903665253400881897533),(481,15503532174),(486,15503532047),(493,846779546565034118),(494,1121531562716274869),(513,16577388658),(528,4464404832802530656270),(543,15436898419),(544,15705333875),(564,16712130674),(569,1085494518957596841),(576,139100771729565),(608,12886081569),(611,1121528812594897041),(614,1139547061341495411),(635,11806479192865622130720),(640,134704335839346),(641,135804921208946),(642,135803847467122),(647,842271545871089778),(657,139104933027954),(667,517973337956999210),(675,1117028512710443123),(678,1017928977057505394),(682,30790016974870),(685,58830449360938),(686,544997684231733304),(691,413),(696,3800398617788012560401),(699,13892919431),(701,432),(703,129205569806496),(711,76473708738656327737770163),(713,420),(716,113648177709826069652488308),(717,9150666030035837517881),(727,34456525915544702910005266),(733,3514655),(734,3547451),(735,416),(742,424),(743,2147696662),(749,220455571390504),(756,108203325485551235583762511),(760,168776242905094),(762,126456051843095),(767,3547447),(779,1121520564580032626),(780,3547457),(784,842273196212314227),(794,126457797533901),(799,3514711),(800,139104597115068),(803,35738154893344),(805,3449191),(808,3416427),(809,3481963),(815,563012083009781840),(818,3449203),(820,1139547610090455154),(832,35737886392352),(840,927841588460388378),(862,11806461178467179749408),(878,623996742056138868812214173756),(886,8670811972445465002098),(887,563012083009683516),(913,869297544567799922),(916,136354877808745),(924,3481959),(930,3547423),(932,1107986675685073031),(946,517972787932512298),(949,12685107355),(950,1139513522008596634),(959,139102114128026),(963,11806208971389213605905),(967,1135039063265132731),(970,136352328237113),(972,6936818044912748806259),(979,12953542829),(987,13893066891),(989,12282306702),(991,124257096065138),(992,9076640358562769608851),(999,4612203994514123972650),(1002,846779545558401138),(1006,13651153631026661179442),(1007,842273747041992818),(1009,6936818046562150465651),(1010,132505379938511),(1016,15772115086),(1019,16712130787),(1027,950359589014364275),(1030,8892393622248183120039),(1033,562985691509047338),(1040,8634112159971199967296),(1041,1499200),(1044,6899902032168378056819),(1047,4612231017211802509372),(1051,508942496047562769),(1053,63144820787425168969048615455581233184),(1059,594266229594006014790428229686),(1064,170436717895730),(1086,1139543212648317115),(1087,157233854021658),(1095,1108012517094449287),(1097,1121530463808970968),(1098,11409776786),(1101,103916399558813),(1122,102815814008966),(1139,114852565094406983399596124),(1145,139104395960509),(1148,1139516821147566234),(1157,13356005721448724906026),(1166,136905372598473),(1169,136903761952921),(1190,139104932995265),(1191,126456052400296),(1197,157233854021646),(1201,1121528812595175628),(1209,138554573144173),(1223,12550750363),(1227,129205167079578),(1232,102816485294234),(1233,139100771664029),(1234,135805324288170),(1236,11141259399),(1238,135805324288142),(1243,1108013067185963177),(1244,135804250398874),(1245,15503335559),(1251,13892894865),(1254,15503540393),(1255,103366643761299),(1256,11409670183),(1265,113813010727054),(1274,1107986125593714823),(1296,9335151511563211866284),(1297,129207784521915),(1300,136902151053472),(1304,11342585991),(1306,93469830946951),(1313,1392655),(1314,1139547610761617589),(1317,132505379938449),(1323,12886147105),(1328,1135044011470176425),(1336,1080994218401956011),(1355,15772000422),(1358,106115557187752),(1364,129758144512187),(1372,842273747042107549),(1381,10469515297),(1384,1139513522210095258),(1386,103366643785875),(1391,12886179873),(1396,102266795671575),(1398,170428060852262),(1402,136901614207129),(1407,139103993028765),(1417,13892894855),(1418,13893034119),(1422,132506990518475),(1426,1359887),(1431,12953493683),(1436,128108541165738),(1437,921139219441970303187357696050),(1441,139102986346675),(1486,1135039612953886909),(1500,1135039612953878697),(1509,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x194402280730dfd 0x2640fd40238b7e 0x15ec2de84370062 0x77c2df86510c96) (w 0xc612685930cca 0xf74449833b0c81 0x115c4db81530a66 0x150c06c801b0882)) (q (w 0x11600980c308de 0x62c29b81ab052d 0x2cec0be866b0bb6 0x10437388210412) (w 0x192c2bd85bd0dd2 0x1b62039c5930cca 0xc437e407980f2 0x1b640ef807900e6))) (q (q (w 0x15cc00984d3001e 0x6c37f80c30a9e 0x8440a18b4280e7 0x10f4039866900fe) (w 0x1ce061801b0442 0x1160398027008a 0x15ec3a2805d0071 0x7840be80108073)) (q (w 0x2084378851700a6 0x1d1437480410dce 0x1944325857b0bfe 0x462c981df0b7e) (w 0x159c30884f70045 0xc601887108047 0x204c0c48a61129d 0x4402c80230062)))) (q (q (q (w 0x77c2a784d30442 0x4c02280c30db2 0x1a2008c00f0036 0x13d428a8517076e) (w 0x10dc06a805309e2 0x3c38386fd14ae 0x164c33280110dfe 0x6c02285bf0ca2)) (q (w 0x16ba008c6d903be 0x18443c3805f0182 0x2ba411540238ace 0xe6c01181d102ae) (w 0xbec34082c10586 0x184400884d30442 0x1b542bd85ff0ace 0x3c02286e10db6))) (q (q (w 0x1f9431a40238026 0xc60458469009e 0x91c36a824f0d42 0x2c00980110046) (w 0x2342e7400b801e 0x8840058ae90dae 0x1b6c00786d50022 0x124005c0450dc2)) (q (w 0x4401880128047 0x14401182470056 0x3340618011008a 0xc435240238016) (w 0xdbc58e402b848e 0x107c23c8033062a 0x5941f8883b0ade 0x10f4015803f0192))))) (q (q (q (q (w 0x4423480130cfa 0x56c076824706fe 0x159c30884f7056e 0x30c011800b0036) (w 0x18d44b1400b819a 0x12c01e40238fca 0x247404284cf00ce 0x2b45258301098e)) (q (w 0x130452b8adf0262 0x44009800f087a 0x30c005801b008a 0x2e36480c30052) (w 0x2e005803b0185 0x263c47c400f851e 0x12941ab878f0dc6 0xc92008c00b0336))) (q (q (w 0x12941a587f100b6 0x44005819b087e 0x1f8c1824011887e 0x1e3c00886e7059e) (w 0x46005819b087e 0x2a009c40d03f9 0xae372801b8216 0x1bb44cb835b0161)) (q (w 0x54c0de898f02c2 0x2c0cd87a70e46 0x208c008802b0dca 0x2c17880bc8023) (w 0x10fc3c789a315be 0x2c00882f10336 0x268c56f80428057 0x159c30882f10336)))) (q (q (q (w 0x1dac15640318016 0x2c0cd803d854e 0x460188010807f 0x443c7850300d5) (w 0x46005802b007e 0xd5c0e08065002d 0x5e005819b0f6e 0x66c21f82530379)) (q (w 0x44006800b0022 0x288c21f80168023 0x20a200bc00b06ae 0x1da009c00b0026) (w 0x4c4e780a70b0a 0x1e3c252803d0016 0x2c0cd843f1552 0x4401d801100c6))) (q (q (w 0x4e2a3806a8023 0x10b405a804d0b1d 0x3fc16c80010902 0x1c44e8402b8016) (w 0x1bf44b985368063 0xfe521895a807b 0xab431088070135 0x15a020c00b1342)) (q (w 0x16c0c140438022 0x1bfc3b2834b012a 0x28c0378adf0dfa 0x442bd874500d6) (w 0x2c0c480430026 0x11401e86fe808b 0x2a01ec1890022 0x7bc005404583da)))))) (q (q (q (q (q (w 0x12e164800a8093 0x2a026c19b0015 0x40c005404f8a1e 0x14e080800a80a3) (w 0x2a02cc0ff0015 0xa9c005405d8546 0x19e155800a80bf 0x2a034c2a90015)) (q (w 0xab4005406f85b2 0x1e60f9800a80e7 0x2a03fc1910015 0x7dc00540858332) (w 0x2560f8800a8117 0x2a04cc29f0015 0xb54005409f85ae 0x2a6150800a8147))) (q (q (w 0x2a056c7c10015 0x19400540b18a9a 0x1de03b800a80cb 0x2a05ec1130015) (w 0x185c0054097812e 0x306310800a817f 0x2a047c00f011d 0x268c00540c3948a)) (q (w 0x33654e800a8197 0x2a052c0a50015 0x2b4400540cf95fe 0x35e56a800a81ab) (w 0x2a06cc98f0015 0x2cc00540dd87b6 0x3863ea800a8167 0x2a071c7df0015)))) (q (q (q (w 0x265c00540e58f32 0x2e605c800a81cf 0x2a075cab90015 0x15fc00540ef9136) (w 0x86010800a81e3 0x2a079c87d0015 0x4ec00540f58672 0x3e63d3800a81ef)) (q (w 0x2a07dc2390015 0x120400540fd870e 0x4063b5800a81ff 0x2a081c00f057d) (w 0x20a400541058462 0x4261b2800a820f 0x2a085c6ed0015 0xbbc005410d8f1e))) (q (q (w 0x2ee05d800a821f 0x2a088c9a10015 0x88c0054113918a 0x246048800a822b) (w 0x2a08bc2530015 0x15400541199796 0x6000800a80ab 0x2a08dc7f10015)) (q (w 0x1db4005411d832e 0x236007808c8017 0x26a007c00f0125 0xc7407683ef0766) (w 0x1bf4379887f0192 0x18fc2bd87450d92 0xf404280110642 0xd2c0008706807b))))) (q (q (q (q (w 0x2b7c37e87650f9e 0x62401e87010dfe 0x1a4a000c0430022 0xf636286cf106e) (w 0x70402d807112b6 0x3f406180e5055e 0x24e2bd874504ce 0x104061c0ed0189)) (q (w 0x1060658adf0126 0x15ec3a2803f0d91 0x2ea049c001007f 0x1bf43838059086e) (w 0x24c38086ff15be 0x4c02180010082 0x159c2e6867d0ca6 0x14042c840018022))) (q (q (w 0x10b43bf80b514e2 0x10602c806f01fe 0x1b943ca81030d6d 0x10400d806f8d92) (w 0x24e00880010af6 0x2d638a890b0e41 0x3e43f80c9001d 0x1c2c38d871d0b36)) (q (w 0x15ec3a286cf0dd6 0x1e5400787068177 0x2d436486fd0dca 0x1734329857b0e8a) (w 0x278c02c806e801f 0x1d405d800f0696 0x15c03580f70012 0x62400080110af6)))) (q (q (q (w 0x40318093010a 0x6c037857a801f 0xae000800f0056 0x1bcc383808d10fd) (w 0x1d1402b86fd0dca 0x3c015857b0d92 0x2882007c0110002 0xae29186690132)) (q (w 0xfc0008063001d 0x2b7c02080ca801f 0x2a4184403f8036 0xfdc1b0839c8083) (w 0x157432f848f0a32 0x25cc2cc86e5040e 0x1bf43ca87070e52 0x194c02b87010e0a))) (q (q (w 0x1bfc2b385cd0ce6 0x4007803f06f6 0x2bb201fc1890022 0x15c3ca84c10062) (w 0x3c364857b0bfe 0x342018c03f0022 0x16418e809b0192 0x10c56f86fd0de6)) (q (w 0x3c00886c9010a 0x9442aa40318062 0x1cc06481d30dca 0x15c3828adf00b2) (w 0x3c00886c90062 0x11f40b081868063 0xd2c03280ab0012 0x12a42e68653091e))))))) (q (q (q (q (q (q (w 0x1c0402c8af5005a 0x1c1c56f8a570982 0x2140a9802b1452 0x1bfc098818900fe) (w 0x248c074402b817e 0x107c02780d30166 0x1bbc142802d146a 0x2f415780a302a6)) (q (w 0x32c383806700e6 0x295c260870100b2 0x2fc015805715be 0x3c09886ff0062) (w 0x6008843d0002 0xd412380a10479 0x554157834b0c8e 0xbfc13680690ab6))) (q (q (w 0x46402986ff0e52 0x343728b150226 0x2140c4802101be 0xae04280b6801f) (w 0x1ce437f85e90df9 0xe34352402d8b9a 0x2c400489f50766 0xb420180790f7e)) (q (w 0x1c1437983210c7e 0x84008843d001e 0x1ca007c0850002 0x2c5408c800900a6) (w 0x17a437f402d8006 0x1ce438286fd0de6 0xb400680210b9a 0x3e0088001001e)))) (q (q (q (w 0xc613a815f0209 0x3e000803b001d 0x1c1c157882f0019 0x16401080ff00d2) (w 0xd606f870515be 0x5437981890059 0x74c03c84370bd2 0x1bfc0108705006a)) (q (w 0x173439c8adf00b2 0x406f800f0dfa 0x1d2408940118022 0xc413b80eb015a) (w 0x295c56f80110a8a 0x600080df001e 0x3e02b8795027d 0x13341ae88f30065))) (q (q (w 0xc52008c085009a 0x1d43f280810c6a 0x1a4157800e8043 0x52007c0c3009a) (w 0x1a6200ac6ff05fe 0x1b2437e86f30ae2 0x28c42bb809b0766 0x264009804f01c2)) (q (w 0x134042800f00ba 0x109c078810e801f 0x1dc2728a4b00f6 0x46c0838007014e) (w 0x17c0808072800f 0x25c282806a8063 0x7040b08009008e 0x1240458153037a))))) (q (q (q (q (w 0x45400780130062 0x2ce4003810a801f 0xbc0e0806d01ce 0x2b7c2608059019e) (w 0x13400b80f114ae 0x4e0988001022a 0x1bcc04d831d01a1 0x16401780c9004a)) (q (w 0x295c56f84c10dfa 0x4c436480130122 0x39a007c001001e 0x2ce406c804d000e) (w 0x454026801701e6 0x403584690fee 0x26e44b14007801e 0x1ac4a6877f0032))) (q (q (w 0x5e0aa826c8027 0x21c23083850386 0x1ac23484e309c2 0x8c1888313099e) (w 0x3c00381150026 0x118400b40138002 0x133c23484e11626 0x2401083130712)) (q (w 0x1ac00381150152 0x14c001800f0002 0x4e00980d90026 0x138403e836f00c1) (w 0x3540a9847b11e6 0x5e034806b08d2 0x11e418080830629 0x1453080f502de)))) (q (q (q (w 0x26c05383bd002e 0x1ac23480c1016e 0x3c0008005822a 0x26a200bc0070026) (w 0x1b1c004831d061a 0x173c43f85f50d9a 0x14c2bd87450d22 0x11a400b80ed00a2)) (q (w 0x1c009800f00d6 0x2b7c02c8004802f 0x1c009801700ae 0x45a002c001001e) (w 0x13407181bd087e 0x1bfa003c04d01b2 0x1f41a586fd0eca 0x374006800711e6))) (q (q (w 0x2c5401680090312 0x31c2f8400f8006 0xdb4323808f0072 0x1b9417f80150d32) (w 0x271c0e1805b0dfe 0xc3a009c00d01be 0xabc0c4801302be 0x24007808901ba)) (q (w 0x2c54016807f0006 0x14000803b000e 0x3bc03887ba8007 0x37c0018adf0982) (w 0xe0028b1501ba 0x441ae80a5016d 0x6f2004c4cd010a 0xec035800901f6)))))) (q (q (q (q (q (w 0x57c11e400f800e 0x25405c830f0372 0x1c03f8085016e 0x1c1a009c00f0076) (w 0x1cc0e982ff0496 0x199400780130e0a 0x34003803b0b26 0x600280010006)) (q (w 0x225408981690139 0x37c02c8adf01da 0x4029857b0e8a 0x32401e4001800a) (w 0xe02d807106da 0x160a9809f01ad 0x1b4436688470da5 0x360988040800f))) (q (q (w 0x1c0a983cd12b5 0xabc03f801b0096 0x1b7435e80b4801f 0xf0c0a980d5000e) (w 0x3c00189e30696 0x17342dd86190ca6 0x1fc0c483210af6 0x1a415780e70002)) (q (w 0x3fc41787068007 0x1bfc02b8adf0e0a 0x1c0403482af0006 0x39c02b400381ce) (w 0x40018026801f 0x16ec592895a8007 0xc01540138642 0x4c364400381ce)))) (q (q (q (w 0x406a815302c6 0x1e54323401380fe 0x39c15780130dba 0x239a009c069001e) (w 0x1c1c380882f0756 0x2b7c38280af0016 0x4c407386ff14ae 0x19f4001800f0026)) (q (w 0x1cc00080270ace 0x74c42883048007 0x15ec2ff80030132 0x107c1d980368017) (w 0x1b3436988e70fba 0x19f433286d10d9e 0x74c2b385930016 0x9c026801b0006))) (q (q (w 0x36c364400b8002 0x74c005857b0bfe 0x13401540038006 0x44407c81528017) (w 0x3e0018001139a 0x44400089cd0009 0x1aa002c003020e 0x1408681bd08a6)) (q (w 0x54a002c0010006 0x1a009c1090222 0xabc382818d0d7a 0xc007801300ce) (w 0x2734002857b0c32 0x2b7a002c0030002 0x1e0888153023a 0x1c140c680a31595))))) (q (q (q (q (w 0x19c08882af02a6 0x3c0018013000e 0xc00089cd000a 0x1a2001c001004e) (w 0x2ee40a980cd165e 0x1fc00180010036 0x26b422d4005809a 0x5b41938075111e)) (q (w 0x1c1421086e4800f 0x2e7422781c300b6 0x1b2402682af00d6 0x40018005001f) (w 0x11cc0a980d500d2 0xc02684410002 0x1c089804500fe 0xc000847302a6))) (q (q (w 0x1e026844100fe 0xc0008011001d 0x160348005000e 0x1c02680090005) (w 0x54c022800a8013 0x1c00280091772 0x13403f80030002 0x44c02a8152800b)) (q (w 0x130401289bb003e 0x14098809115be 0x4026807f0882 0x12ec40640058006) (w 0x27340888153152e 0x1e00280010006 0x19c03589a51739 0x400189cd0026)))) (q (w 0x40138007000a 0x2b7a002c0c30007 0xc0028059001a 0x1406c8002800b) (w 0x40148001003a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h48 h55 h59 h61 h79 h88 h95 h97 h107 h109 h112 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,(R (R Z2270 u107 107) u112 112),Z3582⟩,⟨(R Z402 u88 88),Z1438,(R Z2697 u114 114),Z3875⟩,⟨(R u109 Z663 109),Z1644,Z2948,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u82 Z999 82),(R (R Z1983 u47 47) u55 55),Z3221,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2348,Z3635⟩,⟨(R u65 Z447 65),Z1481,(R (R Z2750 u119 119) u125 125),Z3924⟩,⟨(R u15 Z725 15),(R u43 Z1766 43),(R Z2990 u50 50),Z4167⟩,⟨Z1076,Z2040,(R u63 Z3271 63),Z1076⟩⟩,⟨⟨(R u65 Z227 65),(R Z1390 u95 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3724⟩,⟨(R u15 Z524 15),Z1513,Z2789,Z3960⟩,⟨Z814,(R u98 Z1836 98),(R u127 Z3045 127),Z814⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R Z2114 u97 97) u107 107),Z3352,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z309 15),Z1412,Z2647,Z3830⟩,⟨Z612,Z1541,(R (R (R Z2907 u88 88) u119 119) u128 128),Z4064⟩,⟨(R u87 Z949 87),(R u34 Z1906 34),Z3106,(R u87 Z949 87)⟩,⟨Z1254,Z2166,Z3496,Z1254⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1303 18),(R u109 Z2306 109),Z3594⟩,⟨Z406,Z1442,Z2719,Z3883⟩,⟨Z700,(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z2959 u125 125),Z4153⟩,⟨Z1023,Z1993,(R (R Z3225 u125 125) u128 128),Z1023⟩⟩,⟨⟨Z172,(R (R Z1364 u31 31) u59 59),(R u109 Z2363 109),Z3670⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2755,Z3936⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1794 u97 97) u107 107),Z2995,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),Z2047,Z3319,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1395,(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R u43 (R u15 Z531 15) 43),Z1527,Z2799,(R (R Z4041 u48 48) u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),Z1850,(R u127 Z3057 127),(R (R Z825 u79 79) u112 112)⟩,⟨Z1197,(R u34 Z2128 34),Z3445,Z1197⟩⟩,⟨⟨(R u87 Z329 87),Z1423,Z2664,Z3841⟩,⟨Z616,Z1547,Z2920,Z4074⟩,⟨(R u87 Z960 87),(R u34 Z1922 34),(R Z3118 u128 128),(R u87 Z960 87)⟩,⟨Z1264,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3521,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),(R u109 Z2315 109),Z3614⟩,⟨(R u1 Z421 1),Z1452,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨Z705,(R u98 Z1736 98),(R Z2964 u125 125),Z4157⟩,⟨(R u87 Z1051 87),(R Z2010 u119 119),(R Z3229 u128 128),(R u87 Z1051 87)⟩⟩,⟨⟨(R Z189 u66 66),Z1370,Z2375,Z3686⟩,⟨Z497,Z1501,Z2768,Z3945⟩,⟨Z777,(R u34 Z1802 34),Z3003,Z777⟩,⟨(R u82 Z1119 82),(R Z2063 u112 112),Z3325,(R u82 Z1119 82)⟩⟩,⟨⟨Z275,Z1401,Z2630,Z3803⟩,⟨(R (R Z560 u79 79) u107 107),Z1532,(R Z2805 u114 114),Z4048⟩,⟨(R u82 Z910 82),(R u109 Z1880 109),Z3084,(R u82 Z910 82)⟩,⟨(R Z1205 u23 23),(R u98 Z2148 98),Z3464,(R Z1205 u23 23)⟩⟩,⟨⟨(R u87 Z336 87),Z1427,Z2679,Z3854⟩,⟨(R u15 Z630 15),Z1606,(R (R Z2934 u59 59) u61 61),Z4078⟩,⟨Z970,(R u98 Z1938 98),(R Z3123 u128 128),Z970⟩,⟨Z1273,Z2223,Z3560,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1325 82),(R (R u109 Z2326 109) u125 125),Z3619⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),Z2745,(R (R Z3909 u48 48) u112 112)⟩,⟨Z720,(R u43 Z1751 43),Z2977,Z4162⟩,⟨(R u87 Z1063 87),Z2018,(R u63 Z3265 63),(R u87 Z1063 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1382,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3706⟩,⟨(R u15 Z513 15),Z1507,Z2782,Z3955⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),(R Z3013 u114 114),(R u15 Z782 15)⟩,⟨(R u87 Z1167 87),(R (R Z2089 u33 33) u45 45),Z3335,(R u87 Z1167 87)⟩⟩,⟨⟨(R Z298 u66 66),Z1406,(R Z2642 u119 119),Z3817⟩,⟨Z587,Z1536,(R Z2883 u55 55),(R (R Z4056 u48 48) u112 112)⟩,⟨Z937,(R u109 Z1893 109),(R Z3094 u59 59),Z937⟩,⟨Z1241,(R u98 Z2157 98),Z3489,Z1241⟩⟩,⟨⟨Z381,Z1432,Z2690,Z3866⟩,⟨(R u109 Z651 109),(R Z1628 u31 31),Z2941,Z4112⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R Z3199 u61 61),(R u18 Z982 18)⟩,⟨(R Z1282 u81 81),(R u43 Z2232 43),Z3575,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R (R Z2271 u107 107) u112 112),Z3589⟩,⟨(R Z403 u88 88),Z1439,(R Z2699 u114 114),Z3880⟩,⟨(R u109 Z664 109),(R (R Z1653 u88 88) u95 95),Z2953,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),Z3222,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1343,(R (R Z2351 u45 45) u48 48),Z3639⟩,⟨(R u65 Z449 65),Z1490,(R Z2751 u125 125),Z3928⟩,⟨(R u15 Z726 15),Z1778,(R Z2991 u50 50),(R u15 Z726 15)⟩,⟨(R u18 Z1077 18),Z2041,(R u63 Z3273 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1392 u95 95),Z2594,Z3745⟩,⟨(R u43 (R u15 Z525 15) 43),Z1515,Z2793,Z4034⟩,⟨Z815,(R u98 Z1837 98),(R u127 Z3049 127),Z815⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u34 Z2119 34),Z3385,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z315 15),Z1413,Z2652,Z3835⟩,⟨Z613,Z1542,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4067⟩,⟨(R u87 Z950 87),(R u34 Z1910 34),Z3111,(R u87 Z950 87)⟩,⟨(R Z1256 u17 17),(R u43 Z2174 43),Z3498,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1305 18),(R u109 Z2309 109),Z3595⟩,⟨(R u1 Z411 1),Z1444,(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z701,(R (R (R Z1657 u88 88) u95 95) u128 128),(R Z2960 u125 125),Z4154⟩,⟨Z1032,(R Z2005 u119 119),(R (R Z3226 u125 125) u128 128),Z1032⟩⟩,⟨⟨Z176,(R (R Z1366 u31 31) u59 59),(R u109 Z2364 109),Z3680⟩,⟨Z469,(R (R Z1497 u95 95) u125 125),Z2756,Z3938⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1796 u97 97) u107 107),Z2997,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),Z2053,Z3321,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1398,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u43 Z532 43),Z1528,(R Z2800 u114 114),Z4044⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,(R u127 Z3062 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1199,(R u34 Z2131 34),Z3460,Z1199⟩⟩,⟨⟨Z330,Z1424,Z2665,Z3847⟩,⟨Z617,Z1548,Z2921,Z4075⟩,⟨(R u87 Z961 87),(R u98 Z1932 98),(R Z3119 u128 128),(R u87 Z961 87)⟩,⟨Z1265,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3524,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),(R u109 Z2317 109),Z3615⟩,⟨(R u1 Z423 1),Z1453,Z2732,Z3901⟩,⟨Z712,(R u98 Z1739 98),Z2965,Z4158⟩,⟨(R u87 Z1052 87),Z2011,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u87 Z1052 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1371,(R u127 (R u109 Z2422 109) 127),Z3690⟩,⟨Z498,Z1502,(R Z2776 u50 50),Z3946⟩,⟨(R u15 Z778 15),(R u34 Z1810 34),Z3004,(R u15 Z778 15)⟩,⟨(R u82 Z1120 82),Z2064,Z3327,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1402,Z2635,Z3806⟩,⟨(R (R Z564 u79 79) u107 107),Z1533,Z2859,Z4049⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u109 Z1886 109),Z3089,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R u98 Z2151 98),Z3465,Z1235⟩⟩,⟨⟨(R u87 Z342 87),Z1428,Z2680,Z3858⟩,⟨(R u15 Z632 15),Z1617,(R (R Z2935 u59 59) u61 61),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3177,(R u18 Z971 18)⟩,⟨Z1274,(R u43 Z2226 43),Z3564,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1329 82),(R (R u109 Z2327 109) u125 125),Z3620⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨Z721,(R u43 Z1754 43),Z2978,Z4163⟩,⟨(R u87 Z1064 87),Z2021,(R u63 Z3266 63),(R u87 Z1064 87)⟩⟩,⟨⟨(R u1 Z212 1),Z1387,Z2525,Z3719⟩,⟨(R u15 Z518 15),Z1509,Z2783,Z3956⟩,⟨(R u15 Z783 15),(R u98 Z1827 98),(R Z3015 u114 114),(R u15 Z783 15)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R u109 Z2096 109),Z3337,(R (R (R u87 Z1176 87) u88 88) u95 95)⟩⟩,⟨⟨Z300,Z1407,(R Z2643 u119 119),Z3823⟩,⟨Z588,Z1538,(R Z2884 u55 55),Z4059⟩,⟨(R (R Z938 u17 17) u23 23),(R u109 Z1898 109),(R Z3096 u59 59),(R (R Z938 u17 17) u23 23)⟩,⟨Z1242,(R u98 Z2160 98),Z3491,Z1242⟩⟩,⟨⟨Z388,Z1433,Z2691,Z3868⟩,⟨Z652,(R Z1629 u31 31),Z2942,Z4113⟩,⟨(R u18 Z983 18),Z1958,(R Z3200 u61 61),(R u18 Z983 18)⟩,⟨(R Z1283 u81 81),(R u43 Z2233 43),Z3577,(R Z1283 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R u109 Z2303 109),Z3591⟩,⟨(R Z404 u88 88),Z1440,Z2700,Z3881⟩,⟨(R Z665 u79 79),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2954,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u82 Z1011 82),Z1988,Z3223,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1344,(R u109 Z2361 109),Z3641⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),(R (R Z2752 u119 119) u125 125),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u15 Z729 15),Z1779,Z2992,(R u15 Z729 15)⟩,⟨(R u18 Z1081 18),Z2043,Z3317,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1393 u95 95),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u15 Z529 15),Z1516,Z2794,Z4035⟩,⟨Z817,(R u98 Z1839 98),(R u127 Z3051 127),Z817⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2122 34),Z3417,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z318 15),Z1420,Z2655,Z3837⟩,⟨Z614,Z1545,(R (R (R Z2910 u88 88) u119 119) u128 128),(R (R Z4070 u48 48) u112 112)⟩,⟨Z951,(R u34 Z1911 34),Z3112,Z951⟩,⟨(R Z1260 u17 17),(R u43 Z2179 43),Z3500,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1306 18),(R u109 Z2311 109),Z3596⟩,⟨(R u1 Z417 1),Z1446,(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z702,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2961 u125 125),Z4155⟩,⟨Z1043,(R Z2008 u119 119),(R (R Z3227 u125 125) u128 128),Z1043⟩⟩,⟨⟨Z184,(R (R Z1367 u31 31) u59 59),(R u109 Z2365 109),Z3683⟩,⟨(R Z484 u2 2),(R (R Z1499 u95 95) u125 125),Z2762,Z3939⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1799,Z2998,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2056,Z3323,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1399,Z2624,Z3789⟩,⟨Z541,Z1529,(R Z2802 u114 114),Z4045⟩,⟨(R u82 Z906 82),Z1868,(R Z3068 u107 107),(R u82 Z906 82)⟩,⟨Z1200,(R u34 Z2134 34),Z3462,Z1200⟩⟩,⟨⟨(R u87 Z332 87),Z1425,(R Z2673 u50 50),Z3848⟩,⟨Z618,Z1551,Z2922,Z4076⟩,⟨(R u87 Z962 87),(R u98 Z1936 98),(R Z3120 u128 128),(R u87 Z962 87)⟩,⟨Z1267,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3546,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1322 82),(R (R u109 Z2323 109) u125 125),Z3616⟩,⟨(R u1 Z424 1),Z1464,Z2733,Z3903⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2966,Z4160⟩,⟨(R u87 Z1053 87),Z2014,(R u127 Z3258 127),(R u87 Z1053 87)⟩⟩,⟨⟨(R u1 Z205 1),Z1375,Z2488,Z3691⟩,⟨(R Z510 u66 66),Z1503,(R Z2779 u50 50),Z3949⟩,⟨(R u15 Z779 15),(R u34 Z1811 34),Z3007,(R u15 Z779 15)⟩,⟨(R u82 Z1121 82),(R u43 Z2067 43),Z3328,(R u82 Z1121 82)⟩⟩,⟨⟨Z288,Z1403,Z2640,Z3809⟩,⟨Z565,Z1534,(R Z2880 u55 55),Z4050⟩,⟨Z917,(R u109 Z1887 109),(R Z3092 u59 59),Z917⟩,⟨Z1236,(R u98 Z2152 98),Z3467,Z1236⟩⟩,⟨⟨(R u87 Z345 87),Z1429,Z2681,Z3860⟩,⟨(R Z643 u45 45),Z1618,(R (R Z2938 u59 59) u61 61),Z4108⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3194,(R u18 Z972 18)⟩,⟨Z1277,(R u43 Z2227 43),Z3572,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1331 82),(R (R u109 Z2328 109) u125 125),Z3632⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨Z722,(R u43 Z1763 43),Z2981,Z4164⟩,⟨(R u87 Z1065 87),(R Z2033 u48 48),(R u63 Z3268 63),(R u87 Z1065 87)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1388 u95 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3721⟩,⟨(R u43 (R u15 Z519 15) 43),Z1510,Z2787,Z3957⟩,⟨(R u15 Z785 15),(R u98 Z1828 98),(R Z3016 u114 114),(R u15 Z785 15)⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u109 Z2097 109),Z3339,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z302 15),Z1410,(R Z2645 u119 119),Z3826⟩,⟨Z590,Z1539,Z2897,Z4060⟩,⟨(R (R Z940 u17 17) u23 23),(R Z1901 u97 97),Z3101,(R (R Z940 u17 17) u23 23)⟩,⟨Z1247,(R u98 Z2161 98),Z3493,Z1247⟩⟩,⟨⟨(R Z400 u88 88),Z1436,Z2693,Z3873⟩,⟨(R u109 Z653 109),(R Z1630 u31 31),Z2946,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),(R Z3201 u61 61),(R u18 Z985 18)⟩,⟨(R Z1285 u81 81),Z2265,Z3578,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1299 18),(R u109 Z2304 109),Z3593⟩,⟨(R Z405 u88 88),Z1441,Z2710,Z3882⟩,⟨Z671,(R (R Z1655 u95 95) u128 128),Z2958,(R (R Z4140 u48 48) u112 112)⟩,⟨(R Z1021 u88 88),Z1991,(R (R Z3224 u125 125) u128 128),(R Z1021 u88 88)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1363 u31 31) u59 59),(R u109 Z2362 109),Z3665⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2753,Z3934⟩,⟨(R u15 Z735 15),Z1791,Z2994,(R u15 Z735 15)⟩,⟨(R u18 Z1087 18),Z2044,Z3318,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u43 (R u15 Z530 15) 43),Z1520,Z2795,Z4038⟩,⟨Z820,(R u98 Z1840 98),(R u127 Z3055 127),Z820⟩,⟨Z1196,(R u34 Z2125 34),Z3437,Z1196⟩⟩,⟨⟨(R Z323 u23 23),Z1421,Z2656,Z3839⟩,⟨Z615,Z1546,Z2912,Z4073⟩,⟨Z952,(R u34 Z1916 34),Z3117,Z952⟩,⟨Z1262,(R u43 Z2185 43),Z3505,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1311,(R u109 Z2313 109),Z3613⟩,⟨(R u1 Z420 1),Z1447,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z703,(R u98 Z1735 98),(R Z2963 u125 125),Z4156⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z2009 u119 119),(R Z3228 u125 125),(R (R Z1046 u17 17) u23 23)⟩⟩,⟨⟨Z185,Z1369,Z2374,Z3684⟩,⟨Z486,Z1500,Z2767,Z3944⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1801 34),Z3001,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R Z2059 u112 112),Z3324,(R u82 Z1109 82)⟩⟩,⟨⟨Z244,Z1400,Z2629,Z3800⟩,⟨Z546,Z1530,(R Z2804 u114 114),Z4046⟩,⟨(R u82 Z907 82),(R (R Z1877 u33 33) u45 45),Z3071,(R u82 Z907 82)⟩,⟨Z1202,(R u98 Z2145 98),Z3463,Z1202⟩⟩,⟨⟨Z333,Z1426,Z2678,Z3849⟩,⟨(R u15 Z621 15),Z1552,(R (R Z2933 u59 59) u61 61),Z4077⟩,⟨(R Z967 u81 81),(R u98 Z1937 98),(R Z3122 u128 128),(R Z967 u81 81)⟩,⟨Z1268,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3559,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),(R (R u109 Z2325 109) u125 125),Z3618⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),Z2736,Z3906⟩,⟨Z719,Z1746,Z2972,Z4161⟩,⟨Z1058,Z2017,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z1058⟩⟩,⟨⟨(R u1 Z206 1),Z1381,Z2499,Z3696⟩,⟨Z512,Z1504,Z2781,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u15 Z780 15),(R u34 Z1813 34),Z3010,(R u15 Z780 15)⟩,⟨(R Z1126 u88 88),(R u43 Z2080 43),Z3333,(R Z1126 u88 88)⟩⟩,⟨⟨(R Z295 u66 66),Z1404,(R Z2641 u119 119),Z3813⟩,⟨Z584,Z1535,(R Z2881 u55 55),Z4053⟩,⟨Z926,(R u109 Z1892 109),(R Z3093 u59 59),Z926⟩,⟨Z1239,(R u98 Z2154 98),Z3488,Z1239⟩⟩,⟨⟨(R Z348 u79 79),Z1430,Z2682,Z3861⟩,⟨Z650,Z1623,Z2940,Z4110⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R Z3198 u61 61),(R u18 Z981 18)⟩,⟨Z1280,(R u43 Z2231 43),Z3574,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2329,Z3633⟩,⟨(R u65 Z446 65),Z1478,(R Z2749 u119 119),Z3923⟩,⟨Z723,(R u43 Z1764 43),(R Z2989 u50 50),Z4165⟩,⟨(R Z1074 u81 81),(R Z2037 u48 48),(R u63 Z3269 63),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1389 u95 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩,⟨(R u43 Z522 43),Z1512,Z2788,Z3959⟩,⟨Z794,(R u98 Z1829 98),(R Z3017 u114 114),Z794⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),(R u109 Z2109 109),Z3341,(R (R (R u87 Z1178 87) u88 88) u119 119)⟩⟩,⟨⟨(R u15 Z305 15),Z1411,(R Z2646 u119 119),Z3829⟩,⟨Z598,Z1540,(R (R Z2906 u119 119) u128 128),Z4063⟩,⟨(R u87 Z948 87),Z1905,Z3105,(R u87 Z948 87)⟩,⟨Z1248,(R u98 Z2163 98),Z3495,Z1248⟩⟩,⟨⟨Z401,Z1437,(R Z2696 u114 114),Z3874⟩,⟨(R u109 Z654 109),(R Z1631 u31 31),Z2947,(R (R Z4136 u48 48) u112 112)⟩,⟨(R u82 Z998 82),(R (R Z1982 u47 47) u55 55),Z3220,(R u82 Z998 82)⟩,⟨(R Z1286 u81 81),Z2269,Z3579,(R Z1286 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
