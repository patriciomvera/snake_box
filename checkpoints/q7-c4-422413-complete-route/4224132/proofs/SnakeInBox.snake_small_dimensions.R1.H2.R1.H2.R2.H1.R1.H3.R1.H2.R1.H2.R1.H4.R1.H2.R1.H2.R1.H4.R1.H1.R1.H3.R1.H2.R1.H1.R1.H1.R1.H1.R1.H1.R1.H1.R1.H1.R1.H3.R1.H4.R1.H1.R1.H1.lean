import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 155659) (lf 101167352135830) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 7674566190327676371080) (lf 175926222979120) (lf 7852679219) (lf 12483584058)) (node (lf 1286173) (lf 15906480269) (lf 3293443) (lf 1876035)) (node (lf 3288702989) (lf 53332287332377) (lf 3440975) (lf 3288702989))) (node (node (lf 4764852231) (lf 66524816023577) (lf 136904835915977) (lf 100065759117336)) (node (lf 14161436819) (lf 1745101) (lf 68727597867061) (lf 16241680498)) (node (lf 106113677861009) (lf 132505178579089) (lf 3440927) (lf 15435874400)) (node (lf 26941189365777) (lf 14832787659) (lf 3473761) (lf 26941189365777))) (node (node (lf 1006739467) (lf 11584825526706189451290) (lf 130857051963562) (lf 102265050841116)) (node (lf 100615582834823) (lf 5436416071) (lf 136905574121688) (lf 117659958689846)) (node (lf 1368103) (lf 6241820755) (lf 3522863) (lf 133056342933606)) (node (lf 131954281685166) (lf 53332555702301) (lf 3244397) (lf 131954281685166))) (node (node (lf 25840603766799) (lf 35738221912093) (lf 16040911023) (lf 12482723870)) (node (lf 6789122479188201341064) (lf 1663115) (lf 14020088509751603462204) (lf 131953878499386)) (node (lf 3825606697) (lf 1540279456911474758) (lf 3440961) (lf 3825606697)) (node (lf 4094107701) (lf 1859683) (lf 3506553) (lf 4094107701)))) (node (node (node (lf 1204359) (lf 35737953558581) (lf 1071984270166999238) (lf 9664462864)) (node (lf 3422724115) (lf 106115490054304) (lf 7718199347) (lf 14362001443)) (node (lf 10478164998020038606860) (lf 183623811121166) (lf 3482023) (lf 16643981379)) (node (lf 11142049619144025096206) (lf 136903762043093) (lf 3162451) (lf 11142049619144025096206))) (node (node (lf 13355786375) (lf 136902151184567) (lf 16040960203) (lf 117657945423896)) (node (lf 30238650343447) (lf 1630279) (lf 139104664576213) (lf 16912769148)) (node (lf 319523) (lf 1728595) (lf 3178789) (lf 16912449632)) (node (lf 35737416622097) (lf 14967005339) (lf 3162467) (lf 35737416622097))) (node (node (lf 2885902347) (lf 102816351084699) (lf 13429734148748914294828) (lf 10469769244)) (node (lf 118209782145159) (lf 7047159881) (lf 1024115) (lf 126456051843126)) (node (lf 56628540203047) (lf 7852499029) (lf 3326259) (lf 136355548954736)) (node (lf 32439284424723) (lf 14832803997) (lf 3441009) (lf 32439284424723))) (node (node (lf 2080497675) (lf 106115557187741) (lf 1657386792527921232) (lf 786462)) (node (lf 17044376608779) (lf 6241787981) (lf 139104597410012) (lf 12885450816)) (node (lf 7046897705) (lf 999917878962176198) (lf 3547567) (lf 7046897705)) (node (lf 7852236853) (lf 1876069) (lf 3244411) (lf 7852236853)))) (node (node (node (lf 1335443) (lf 35737953558553) (lf 1908841) (lf 131951059927056)) (node (lf 5570256915) (lf 614467) (lf 133605898215603) (lf 1876003)) (node (lf 17044242358287) (lf 6510223433) (lf 3457297) (lf 15369683030)) (node (lf 1360112928808026126) (lf 136903762043033) (lf 3473751) (lf 1360112928808026126))) (node (node (lf 11208417415) (lf 136352328261784) (lf 16040878283) (lf 131951596797976)) (node (lf 47830836371475) (lf 98531217821732469624815622) (lf 1135043461982748884) (lf 117659421818926)) (node (lf 1368227) (lf 16309199059) (lf 3326245) (lf 16108003440)) (node (lf 35737416572945) (lf 122060556353690) (lf 3359079) (lf 35737416572945))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 16980484301) (lf 131951865233436)) (node (lf 963870385950048390) (lf 15638012103) (lf 2072701) (lf 138550679928886)) (node (lf 127005875364007) (lf 14832804051) (lf 3506487) (lf 138555109113976)) (node (lf 133603213631667) (lf 139103053717661) (lf 3539313) (lf 133603213631667))) (node (node (lf 3154370575) (lf 105565801365660) (lf 1657386792259289136) (lf 16107044894)) (node (lf 10404224881745549475850) (lf 6241755149) (lf 1139544861982818492) (lf 15369502784)) (node (lf 12550791339) (lf 999917328870719638) (lf 3260741) (lf 12550791339)) (node (lf 1396146674501828630) (lf 958565) (lf 3416479) (lf 1396146674501828630)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 108807751456828358694338600) (lf 85772107743256)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 133605831098546) (lf 15436374118)) (node (lf 157232243326990) (lf 62128917192781) (lf 3326235) (lf 136353804124246)) (node (lf 1071953480082833550) (lf 1117012018828214424) (lf 3293533) (lf 1071953480082833550))) (node (node (lf 84122371432583) (lf 4094124059) (lf 130857723248842) (lf 10469228572)) (node (lf 47832447049751) (lf 127008023044231) (lf 1693419988130267192) (lf 136351119769646)) (node (lf 434217) (lf 16309182611) (lf 3359023) (lf 16644874360)) (node (lf 132504104607919) (lf 1810525) (lf 3539303) (lf 132504104607919))) (node (node (lf 13624500363) (lf 35738222026781) (lf 16175194343) (lf 286750)) (node (lf 101715631349911) (lf 14564270217) (lf 8389501021) (lf 12483035194)) (node (lf 1035927981531652258) (lf 14564368533) (lf 3277117) (lf 1035927981531652258)) (node (lf 1089971177395601554) (lf 1585320401323098192) (lf 3252619) (lf 1089971177395601554))) (node (node (lf 44533509398543) (lf 35738222010417) (lf 1085498367919390896) (lf 11678277678)) (node (lf 12550643867) (lf 14832771277) (lf 3187075) (lf 136352327729216)) (node (lf 3288703019) (lf 66526963769431) (lf 3162443) (lf 3288703019)) (node (lf 101717107957911) (lf 2007269) (lf 9663922192) (lf 101717107957911))))) (node (node (node (node (lf 286739) (lf 101167352037526) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 7674638247921714299016) (lf 106115557171377) (lf 64329148424243) (lf 12885426211)) (node (lf 33537051025429) (lf 5436399631) (lf 3326211) (lf 15435874371)) (node (lf 7315267629) (lf 66526963769417) (lf 3457359) (lf 7315267629))) (node (node (lf 2617434119) (lf 94298575369917379513745432) (lf 1080992019110461640) (lf 102264782405656)) (node (lf 116558702747794) (lf 1876173) (lf 112434528969722038816768052) (lf 16643981347)) (node (lf 105563922071704) (lf 132505178546321) (lf 3473695) (lf 16107044960)) (node (lf 62125695688749) (lf 14832787611) (lf 3490145) (lf 62125695688749))) (node (node (lf 1812062219) (lf 103916399648939) (lf 1941613) (lf 105563585773596)) (node (lf 118207768879239) (lf 5973352521) (lf 136905574121656) (lf 12214599734)) (node (lf 30239724216359) (lf 7852433491) (lf 3162419) (lf 136354877866086)) (node (lf 131953275027600) (lf 68725987057693) (lf 3309933) (lf 131953275027600))) (node (node (lf 2080514063) (lf 68723839311917) (lf 1974385) (lf 12885426206)) (node (lf 7969822190145161576584) (lf 1679437) (lf 139104664527037) (lf 133053390143546)) (node (lf 3288670217) (lf 1540279456911474710) (lf 3473729) (lf 3288670217)) (node (lf 3825639445) (lf 13060808269526108487714) (lf 3539321) (lf 3825639445)))) (node (node (node (lf 1335431) (lf 31339772813337) (lf 1071984270166999206) (lf 9664503824)) (node (lf 1812127763) (lf 106115489988768) (lf 63228563054643) (lf 14362632278)) (node (lf 121506840682651) (lf 183623408467982) (lf 3514795) (lf 16912449603)) (node (lf 1360113478899417126) (lf 119311441764505) (lf 3342675) (lf 1360113478899417126))) (node (node (lf 10134610055) (lf 136901614297241) (lf 16040960171) (lf 10201333784)) (node (lf 47830836387863) (lf 5839069255) (lf 139104933028053) (lf 100067235512366)) (node (lf 352291) (lf 47834460741651) (lf 3195173) (lf 15435874405)) (node (lf 62126769446959) (lf 14966939803) (lf 3260771) (lf 62126769446959))) (node (node (lf 5033385995) (lf 103366643826858) (lf 13429788191944442740780) (lf 10469810204)) (node (lf 819738705199775878) (lf 5973286921) (lf 1024059) (lf 131953610063926)) (node (lf 56628003266567) (lf 6241820693) (lf 3359031) (lf 138554572243056)) (node (lf 63225878470707) (lf 16980353229) (lf 3457393) (lf 63225878470707))) (node (node (lf 3154239499) (lf 139101174472891) (lf 1657386792527921200) (lf 827422)) (node (lf 32437673631771) (lf 7315529805) (lf 139104597409980) (lf 117660629778496)) (node (lf 1400875) (lf 8191327264458147414166) (lf 3178821) (lf 1400875)) (node (lf 1499191) (lf 827491) (lf 3277179) (lf 1499191)))) (node (node (node (lf 89070240874630) (lf 66524816023607) (lf 66528037642343) (lf 133050571571216)) (node (lf 5570453523) (lf 680003) (lf 134156727894226) (lf 1335397)) (node (lf 1288046537603203086) (lf 7584096337) (lf 3490073) (lf 126458199326806)) (node (lf 96218744414351) (lf 136903762026649) (lf 3490135) (lf 96218744414351))) (node (node (lf 13355901063) (lf 1531963) (lf 16040878251) (lf 133051108442136)) (node (lf 47832446984211) (lf 127008023060679) (lf 2039929) (lf 11677728814)) (node (lf 1400995) (lf 16309215443) (lf 3309863) (lf 16241279077)) (node (lf 62126769446953) (lf 122060556288154) (lf 3424615) (lf 62126769446953))) (node (node (lf 11476787339) (lf 102816283967642) (lf 139104396091597) (lf 133051376877596)) (node (lf 1253401) (lf 14564335817) (lf 8389566573) (lf 105565599039546)) (node (lf 127005338427527) (lf 16443416787) (lf 3522871) (lf 127005338427527)) (node (lf 133602945163411) (lf 139103053652125) (lf 3277173) (lf 133602945163411))) (node (node (lf 96216999387275) (lf 138551150198940) (lf 132507057856689) (lf 16241279006)) (node (lf 10537361555) (lf 14027432139) (lf 1958111) (lf 126456722931776)) (node (lf 11745452171) (lf 1777753) (lf 3293509) (lf 11745452171)) (node (lf 1396146674501730326) (lf 1876195) (lf 3383707) (lf 1396146674501730326)))) (node (node (node (lf 4764803079) (lf 35737953542169) (lf 108807751488355205353373736) (lf 10200793112)) (node (lf 14161207443) (lf 1679561) (lf 2007157) (lf 16107044899)) (node (lf 1288046537603203086) (lf 53331750395921) (lf 3391773) (lf 138552827412566)) (node (lf 1071952929991475342) (lf 14967087315) (lf 3318163) (lf 1071952929991475342))) (node (node (lf 110510650499207) (lf 3959840811) (lf 130857723248810) (lf 10469269532)) (node (lf 47832446984199) (lf 117661167575174) (lf 1693419988130136120) (lf 102266795671606)) (node (lf 827437) (lf 1089988771796639890) (lf 3440943) (lf 16912449637)) (node (lf 132503030849681) (lf 68725987057749) (lf 3211625) (lf 132503030849681))) (node (node (lf 112159850864778) (lf 68723839311931) (lf 16175194287) (lf 1335326)) (node (lf 119307817394327) (lf 1663051) (lf 8389500989) (lf 12483076154)) (node (lf 1035923583015338118) (lf 16443482325) (lf 3350935) (lf 1035923583015338118)) (node (lf 1089973376418857106) (lf 193520556802136) (lf 3375481) (lf 1089973376418857106))) (node (node (lf 10035389090457605750796) (lf 1441187618913452080) (lf 1085498367650955440) (lf 12214255651)) (node (lf 12550627475) (lf 15906513101) (lf 3227907) (lf 138551351017536)) (node (lf 4094009387) (lf 53332287348761) (lf 3244363) (lf 4094009387)) (node (lf 100617327796375) (lf 1892455) (lf 9663963152) (lf 100617327796375))))) (node (node (node (node (lf 9518817198302440800262) (lf 100617260679318) (lf 1612345298024710182) (lf 105562780467216)) (node (lf 1204243) (lf 106115557105825) (lf 7718330451) (lf 12886237248)) (node (lf 51131384569883) (lf 183623811153990) (lf 3350935) (lf 16107044931)) (node (lf 4094009357) (lf 53332287234073) (lf 3490127) (lf 4094009357))) (node (node (lf 10134560903) (lf 94300641405253634983526424) (lf 1117020816129425608) (lf 105563317338136)) (node (lf 1237015) (lf 1876181) (lf 112434676543674628493180980) (lf 16644333688)) (node (lf 105563922071696) (lf 131955422757064) (lf 3490079) (lf 16241279072)) (node (lf 35737416622121) (lf 14832722075) (lf 3514795) (lf 35737416622121))) (node (node (lf 2885804043) (lf 103916399648923) (lf 68727060930637) (lf 10469531676)) (node (lf 118209782161559) (lf 7047094345) (lf 136905573990584) (lf 12214640694)) (node (lf 56628003282983) (lf 6241853525) (lf 3277107) (lf 138553901154406)) (node (lf 131954281685136) (lf 12839492372788570325020) (lf 3285391) (lf 131954281685136))) (node (node (lf 3154255887) (lf 68723839311901) (lf 62129722499121) (lf 548894)) (node (lf 1269787) (lf 5436448843) (lf 139104664395965) (lf 136351925076026)) (node (lf 7046832169) (lf 1540279456911376406) (lf 3506497) (lf 7046832169)) (node (lf 7852204085) (lf 16309346531) (lf 3187075) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 66524279136309) (lf 1071984270166769830) (lf 15369109520)) (node (lf 5570224147) (lf 106115221553312) (lf 134706483716307) (lf 786467)) (node (lf 121508719763613) (lf 1712209) (lf 3547567) (lf 14362083414)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3359063) (lf 1360113478899417102))) (node (node (lf 11208351879) (lf 136902151184537) (lf 15906660555) (lf 15369175064)) (node (lf 47832447000599) (lf 6912811079) (lf 1117027414004498644) (lf 105564793733166)) (node (lf 417827) (lf 12470512450370236071954) (lf 3260709) (lf 15436914790)) (node (lf 62125695688721) (lf 14161633435) (lf 3309923) (lf 62125695688721))) (node (node (lf 5033517067) (lf 103366643826842) (lf 16980517101) (lf 15369207836)) (node (lf 963853893275631750) (lf 14027399367) (lf 942139) (lf 133053121708086)) (node (lf 88858040197222780681601030) (lf 7852433429) (lf 3424567) (lf 136355683172466)) (node (lf 92487031319405306755432466) (lf 14832738461) (lf 3482023) (lf 92487031319405306755432466))) (node (node (lf 25840603750407) (lf 139100906021021) (lf 13577312604388730732592) (lf 1875998)) (node (lf 32437673615379) (lf 5436448781) (lf 139104597278908) (lf 12885688384)) (node (lf 10994520700901422022666) (lf 999917878962176150) (lf 3195205) (lf 10994520700901422022666)) (node (lf 31339772698647) (lf 860261) (lf 3342715) (lf 31339772698647)))) (node (node (node (lf 1105927) (lf 31339772715033) (lf 62129454243881) (lf 136349106503696)) (node (lf 12013707411) (lf 811075) (lf 134156727894194) (lf 1876131)) (node (lf 157232243359766) (lf 6510223377) (lf 3522841) (lf 131955757547606)) (node (lf 1071953480082866342) (lf 136903761928345) (lf 3539287) (lf 1071953480082866342))) (node (node (lf 13356032135) (lf 4094124083) (lf 16040681643) (lf 136349643374616)) (node (lf 30238650327047) (lf 118210990497927) (lf 66527500640313) (lf 15369355310)) (node (lf 1466531) (lf 14430134419) (lf 3162411) (lf 16242221170)) (node (lf 62126769446929) (lf 120960373571738) (lf 3457383) (lf 62126769446929))) (node (node (lf 11476885643) (lf 1548349) (lf 1135039063399366860) (lf 136349911810076)) (node (lf 10330573028832560988180) (lf 15638077641) (lf 8389566557) (lf 12482797626)) (node (lf 127005875298439) (lf 14832836821) (lf 3211577) (lf 127005875298439)) (node (lf 133603213598867) (lf 1135028616360984732) (lf 3309941) (lf 133603213598867))) (node (node (lf 96216999387271) (lf 138551351550108) (lf 1085498367919587536) (lf 16643981342)) (node (lf 102814874558603) (lf 14832738507) (lf 1949918) (lf 131954281152576)) (node (lf 12550758539) (lf 53332287348821) (lf 3342661) (lf 12550758539)) (node (lf 1396146124410372118) (lf 1908965) (lf 83572547584016) (lf 1396146124410372118)))) (node (node (node (lf 1543626759) (lf 66524816023605) (lf 136905372803303) (lf 10200834072)) (node (lf 12013756563) (lf 1745097) (lf 68727597867123) (lf 16107462768)) (node (lf 88521223381137) (lf 62128917192777) (lf 3359007) (lf 827488)) (node (lf 1450033) (lf 14967087307) (lf 3375457) (lf 1450033))) (node (node (lf 110511187435657) (lf 3959840795) (lf 130857723052202) (lf 10940022812)) (node (lf 100615582834835) (lf 126457260597382) (lf 1693419987324829752) (lf 105565330604086)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3457327) (lf 16913309820)) (node (lf 132504104607889) (lf 53332555767837) (lf 3309929) (lf 132504104607889))) (node (node (lf 112160656171146) (lf 35738221977629) (lf 1958119) (lf 11677319198)) (node (lf 101715631349909) (lf 1486229663507824650) (lf 8389369917) (lf 15369453626)) (node (lf 1035927981061849222) (lf 1761367) (lf 3375425) (lf 1035927981061849222)) (node (lf 3825639475) (lf 193520556802128) (lf 3424633) (lf 3825639475))) (node (node (lf 10035389090457605750792) (lf 175926223011896) (lf 1990771) (lf 12215148598)) (node (lf 12550627467) (lf 15906611405) (lf 3260675) (lf 14362001475)) (node (lf 7315234859) (lf 66526426882073) (lf 3342667) (lf 7315234859)) (node (lf 828762948696850582) (lf 57731273252903) (lf 10939924496) (lf 828762948696850582))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 128108608643271) (lf 9664225296)) (node (lf 1812111379) (lf 106115490054320) (lf 7718330419) (lf 1335363)) (node (lf 10478164998020038606868) (lf 183623811153934) (lf 3449251) (lf 16241279043)) (node (lf 1433647) (lf 66526963769369) (lf 3539279) (lf 1433647))) (node (node (lf 11208302727) (lf 106115288719513) (lf 1117024664621449416) (lf 10201096216)) (node (lf 17044108140563) (lf 125358554317000) (lf 139104933028083) (lf 16912449571)) (node (lf 1335331) (lf 114912656949392) (lf 3522847) (lf 16643981408)) (node (lf 62125695688745) (lf 14967005387) (lf 3539297) (lf 62125695688745))) (node (node (lf 5033287691) (lf 103916399583387) (lf 68727060930605) (lf 117658213859356)) (node (lf 118209782145171) (lf 5436416009) (lf 136904768684216) (lf 15369420854)) (node (lf 30239724199943) (lf 5973385237) (lf 3309875) (lf 133057014022256)) (node (lf 1466419) (lf 16980353237) (lf 3375473) (lf 1466419))) (node (node (lf 25840603750411) (lf 95509714816837451367415836) (lf 62129454063665) (lf 14362001438)) (node (lf 17044376608787) (lf 6241755211) (lf 139104127525053) (lf 138550948364346)) (node (lf 3825541129) (lf 1540278906820018198) (lf 3522881) (lf 3825541129)) (node (lf 4094074901) (lf 1089997568963535010) (lf 3219847) (lf 4094074901)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 1071983720075411622) (lf 126453501706256)) (node (lf 3422773267) (lf 581699) (lf 134706483585203) (lf 1335392)) (node (lf 8117414155484147122316) (lf 6510223437) (lf 3383707) (lf 14362124374)) (node (lf 1360113478899384334) (lf 119311441666201) (lf 3424599) (lf 1360113478899384334))) (node (node (lf 13355835527) (lf 136352328261814) (lf 15906463915) (lf 126454038577176)) (node (lf 30238650327059) (lf 6912925767) (lf 1135041812513980628) (lf 11677491246)) (node (lf 811043) (lf 14430150867) (lf 3309861) (lf 16107044965)) (node (lf 35737416605713) (lf 122060556353738) (lf 3342691) (lf 35737416605713))) (node (node (lf 11476770955) (lf 103366643761306) (lf 16175177933) (lf 126454307012636)) (node (lf 963870386017198226) (lf 14564270279) (lf 207816020082746) (lf 136351656640566)) (node (lf 100617059360903) (lf 14564368595) (lf 3473719) (lf 138554706460786)) (node (lf 102816619585683) (lf 16980353181) (lf 3506545) (lf 102816619585683))) (node (node (lf 2080497671) (lf 139101174472861) (lf 1657386792527724592) (lf 15435874334)) (node (lf 32437673615371) (lf 7315628109) (lf 139104060407996) (lf 12885729344)) (node (lf 102816082649227) (lf 999917878962077846) (lf 3227973) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 893029) (lf 3391869) (lf 1396146674501828646)))) (node (node (node (lf 1006706695) (lf 66524279136297) (lf 108807456308923179341512744) (lf 138548129792016)) (node (lf 10403111059) (lf 696397) (lf 134156727763122) (lf 15435874339)) (node (lf 157232243359758) (lf 7583965201) (lf 3244315) (lf 133055269191766)) (node (lf 1071953480082866318) (lf 977398781112287384) (lf 3244381) (lf 1071953480082866318))) (node (node (lf 7305658333200028598407) (lf 4094124075) (lf 15235375275) (lf 138548666662936)) (node (lf 47830836371463) (lf 127007083520135) (lf 1693419988130267224) (lf 131953073193006)) (node (lf 1859747) (lf 133605092909203) (lf 3326251) (lf 16643981413)) (node (lf 106114751783057) (lf 122059885199514) (lf 3506535) (lf 106114751783057))) (node (node (lf 13624369291) (lf 35738222026805) (lf 1974511) (lf 138548935098396)) (node (lf 10330573028832560988168) (lf 15638143177) (lf 8389566525) (lf 117660227125306)) (node (lf 819750800901554310) (lf 16443449557) (lf 3391803) (lf 819750800901554310)) (node (lf 837769598262853778) (lf 1827031) (lf 3342709) (lf 837769598262853778))) (node (node (lf 79174434898054) (lf 1581121) (lf 1085498367919587504) (lf 16912449566)) (node (lf 10537361547) (lf 15906480331) (lf 3162371) (lf 133053792796736)) (node (lf 837765199679471754) (lf 53332287348809) (lf 3211591) (lf 837765199679471754)) (node (lf 101717107957927) (lf 1941733) (lf 85771570872336) (lf 101717107957927)))) (node (node (node (lf 2617368583) (lf 66524816023593) (lf 132506789404873) (lf 10939990040)) (node (lf 14161240211) (lf 1876169) (lf 66528306159701) (lf 16241279011)) (node (lf 106113677893785) (lf 62128917192721) (lf 3408159) (lf 1876064)) (node (lf 35737416622125) (lf 14967087259) (lf 3440993) (lf 35737416622125))) (node (node (lf 1138699) (lf 3959775259) (lf 129757540335786) (lf 100066027552796)) (node (lf 118207768879251) (lf 1646665) (lf 136905641238745) (lf 12214362166)) (node (lf 1867938) (lf 5973385299) (lf 3506479) (lf 131956831289446)) (node (lf 105564995960976) (lf 68725987057741) (lf 3342697) (lf 105564995960976))) (node (node (lf 1171471) (lf 68723839311925) (lf 1958063) (lf 12214255646)) (node (lf 119309428072601) (lf 1679563) (lf 68727329235005) (lf 126456320278586)) (node (lf 3825541159) (lf 48934106488855) (lf 3408193) (lf 3825541159)) (node (lf 7852171315) (lf 193520556769360) (lf 3449251) (lf 7852171315))) (node (node (lf 6493974569610265067656) (lf 175926223011888) (lf 7852679251) (lf 12482723875)) (node (lf 837755303000948874) (lf 14832738445) (lf 3285391) (lf 786499)) (node (lf 4094042157) (lf 66526963769429) (lf 3359055) (lf 4094042157)) (node (lf 101167352135846) (lf 1612345848116297798) (lf 95667175669776) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4e30481ad0d65 0x1ab60d681b50d59 0x1ab42ff81ab0c09 0x1ab618983048bff) (w 0x16c23aac2d3054d 0x1d5e2ae85b18be6 0x17cc28e4759880a 0x14ea3aec55d0eb7)) (q (w 0x104c393453b8bbe 0x17cc2ae475f8e42 0x1c8c1c386308ec3 0x14342b347638e92) (w 0x16cc2ef85208acf 0xa0428585648ecb 0x39412647678a4a 0x1dae2ef85dc8ed3))) (q (q (w 0x1dbe25c876d8ac2 0x17262ee85df0b91 0x149c25d850d0bc5 0x1dce1f284088ee3) (w 0x14e23bac38f054d 0x177c2cf47778be6 0x1de61ef85dd8bba 0x104c25b477b8976)) (q (w 0x1dfe3ad859c8efb 0x17cc2ed47818232 0x1e162f9859c8f07 0x14e22dac5090b69) (w 0x1e0c2a547618ec2 0x1e1e10382008f07 0x12ea3c4c5f30b8d 0x1434293478b8bba)))) (q (q (q (w 0x15bc2ec85c08a4f 0x66a225c2990896 0x5ac12745c182e2 0x45c0c680e50f1b) (w 0x14e6287851d0a72 0x1e3e060814f0405 0x148a3c8c1ab0501 0xdba3c9c53d0b9a)) (q (w 0x12d423847958186 0x16742e3828107be 0x75400947978aba 0x17942a14799826a) (w 0xb34169836e8a87 0x1e763c981168f37 0x4623b4c2550ed1 0x113423a479f8152))) (q (q (w 0x10740a8840a8f43 0x129c24b47a388b2 0x1e9e22684388f4b 0x1ea613f875d0231) (w 0x168a3d5c68b0025 0x1ebe2b287ad8b4a 0x17342c147b187ba 0x16162d285848f67)) (q (w 0x141c2a647b58a7e 0x1ee63bf83dc8f6f 0x9fa2abc5f10aad 0x1aa400947bb8f62) (w 0x1a1634280128f7b 0x4a347c68f0025 0x14142ba46818d02 0x1dd23dfc5310532))))) (q (q (q (q (w 0xccc1b4438b8716 0x1f063d7827e8eeb 0x63c29ec5090a79 0x1a5400947c38ac6) (w 0x1f162f9854a8d2b 0x15723e3c76d0975 0x1f2e0f987c98f8a 0x7cc3e6c50b0aa1)) (q (w 0xfe427447cf8a4a 0x177c2c747d187ee 0xd943e9c5210b1f 0x16362f9858c8fab) (w 0x1e2428e47d78bb6 0x1f663db85208a3b 0x1f6e238850d0ba1 0x1f7629287cd03e9))) (q (q (w 0x150233ec67d0025 0x163c2c0450d8a1a 0x1f8618483650fbf 0x1bac36082130e31) (w 0x1f961e582a68fc7 0x1b0c36083790d9d 0x1fa62c6859c8fcf 0x14922f7c5f10bdd)) (q (w 0x84c393450b8a16 0x14aa292c6c30dda 0x1fae09e85550bce 0x1aa639e86a9027d) (w 0x1f5408947ed84d6 0x73427f85448227 0x1a2c09f44ff8a5a 0x15ac14c468b8e22)))) (q (q (q (w 0x4cc09a824a8fdf 0xfdc1fc84ea8fe3 0x1fc63f8813f0fe7 0x141429847f58d52) (w 0x78c2ba8505827a 0x129c26241e38532 0x13141fc813e8a63 0xfe424a47f78262)) (q (w 0x9ac12647f987e6 0x93402a824a8ff7 0x1ffe19a836c8ffb 0x200609881350409) (w 0x1252401c1710329 0xf9421d4805894e 0x20263e1827e900f 0x16742f9c5f30afd))) (q (q (w 0x1d2a406c3091017 0x100a407c745083a 0x1ecc29148118b66 0x204240ac3091027) (w 0x14ec2a645078a0e 0x15363ea81188a77 0x1602408c66d0e22 0x1f8433348178bbe)) (q (w 0x544230840c8fc3 0x19cc0e886609033 0x206e33b84c90996 0x207612d82590cad) (w 0x207e36f82590c9d 0x208632982590dc5 0x462411c4130805 0x205408c48258ece)))))) (q (q (q (q (q (w 0x1fac11247e18fc2 0x4a3f5c737044b 0x200400948158cf2 0xfcc1fc84929003) (w 0x63c3c98118904f 0x56e098815a9053 0x11e423b82d50849 0x19bc075864e9057)) (q (w 0xfe4261482d8dbe 0x73c100482f87ea 0x14242e54831817a 0x20d60d482809067) (w 0x64241bc55d04f9 0x179427b453b8a76 0x4f400285291073 0x12e620884b89077))) (q (q (w 0x12ea24fc49f0975 0x1d8413f483d870e 0x13dc002483f831a 0x152c0f844f789f2) (w 0x1e0c25e44f98a1e 0x95413e450f83e6 0x18d23c1c24d0aba 0x1e32420c2110426)) (q (w 0x86425d478d84aa 0x20f610c883c9087 0xf9a422c1490809 0xa021f3c13707e6) (w 0x104c25e48478426 0x212e226843a9093 0x158a2bfc7890afd 0x5c40cb45098a12)))) (q (q (q (w 0x142628485ca8f13 0x172e24d825509d9 0x198a426c44d09d1 0xf1c3f2484f8426) (w 0xeda428c3af0fcb 0x12b2429c0fb066a 0x1f240f8485586ae 0xe8c12747c984fa)) (q (w 0x216607d83b090af 0x13ba42dc3530675 0x11d242ec2550886 0x5240f7485f883e) (w 0x16262f2858890c3 0x13b22bcc5e50af1 0x6a4308486384d6 0x61c0d586b78d6e))) (q (q (w 0x1ade2ff86b690cb 0xeda433c2190df1 0x177c2d948698666 0xc401a83708bbf) (w 0x21b61aa82a690d7 0x1af2212c42508e9 0x21be10382190406 0x12ea257c4af0981)) (q (w 0x108c260487186fa 0x21d617083b690e7 0x150243bc53d0319 0x56c10245418fb6) (w 0x187e30f80128fb7 0x15aa43cc7b703e1 0x15ae14c80051072 0x81241cc4e50961))))) (q (q (q (q (w 0x744129487b83a2 0x1efe3df813c90fb 0xf6a43fc35709d1 0xc7c1ef47c18f82) (w 0x220e2d285ce9103 0xeca442c33306d9 0x1e52443c3cb05be 0xd6c24947958716)) (q (w 0x222e1bd83da9113 0x22361b882cf06d9 0x223e35580610c01 0x120427fc4ff0279) (w 0xccc3a3489183be 0x11744034893899a 0x4543e98362900f 0x225e3bf83da912b))) (q (q (w 0x22661db82f50761 0x126244dc0ab0229 0xb34206489d83a2 0xf94249489f85aa) (w 0x7c43ec81189143 0x2296132827c9147 0x9f2453c48f0959 0x107423d47c78f8e)) (q (w 0xf7a455c4f31153 0x22be1b288ad8fd2 0x11ea458c11f0511 0x12f40ce88b38822) (w 0xf7a45ac2210502 0x22e608b88b78efe 0x45245dc063062a 0x1de425e48bd81d6)))) (q (q (q (w 0x1f523bcc413070e 0x22fe44d80ab06f6 0x168a460c4510871 0x74424a45a39106) (w 0x230e17084409107 0x23161ef880b0609 0x1f360f887cd0b25 0x7c2463c255049d)) (q (w 0x19e409f48c98fb2 0x1f4c08c46798d6a 0x22dc08a46b586c6 0x233618984689197) (w 0x2e43eac7d50229 0x23460ba887c919f 0x22c2469c31107bd 0x168c23448d584d2))) (q (q (w 0x15d414c48d787b6 0x45246cc30f0aeb 0xf8422048db81ca 0x152e3c2854a91bb) (w 0xda22c9c5a50b25 0x159c4524785857a 0x15a42a948df8b4e 0xda4019836c8aa7)) (q (w 0x238e11584c491c3 0x1e1246fc8df07b5 0xcc101478591c2 0xc4c23748e5806a) (w 0x23a61b983da91cf 0x56a475c31307b9 0x23b60ff82010062 0xffa477c0b90229))))))) (q (q (q (q (q (q (w 0x163c1b148f18826 0x15bc14c48f38b3e 0x23d622e84f48adf 0x23de20580350575) (w 0x109c20448f98812 0x23f620e84c091f7 0x10f247fc4a709d1 0x23fa480c16b05b6)) (q (w 0x1fa41ec49038fca 0x15cc14c490586ca 0x241e16f83ae8ae7 0x112a484c4b10925) (w 0x177425b444b8306 0x243622b84f49217 0x243e183880b07b9 0x45a488c31500c6))) (q (q (w 0x160e2c185cd0a46 0xf7a489c0630612 0xd541d74915901a 0x246607e83b6922f) (w 0x7c248dc0ab115d 0x115c212491d8172 0x247e18688c4884b 0x13a2490c431075d)) (q (w 0x205c2d94923878e 0x205e134824c8b67 0xa9a492c2af0d59 0x1f5c1b0492785be) (w 0x24ae07282529253 0x45a496c2210f8d 0xc40ff492f80c6 0x25405149318402)))) (q (q (q (w 0x28e09a81da812b 0x12b20abc13102ad 0x4d40ec41db87f2 0x5de099817683b3) (w 0x75a0aec13102b9 0xfe425841d7826a 0x108e1fa8422895b 0x1152213c3f5084d)) (q (w 0xf5c434445587ee 0x1ade13b86b68963 0x21520acc13102b1 0xfe4453485587f2) (w 0x20e61ad883890d3 0x129220bc3ed082d 0xa3c15844a587e2 0xb7614882dc8563))) (q (q (w 0x10620b6c12b02d9 0xfb420d441987da 0x128e1f884a28837 0x5320e6c12d0399) (w 0xfbc224414d8252 0xcb6149832c8893 0x1fd21f1c12f07c5 0x1a8c3f548a78fda)) (q (w 0x21be110886e8fd7 0x4fa448c3f11121 0x1404002400b8016 0x140e28180048a03) (w 0x1227dc4fb0009 0x14a409e400589fa 0x14a6295813c89fb 0x4f2295c52d0279))))) (q (q (q (q (w 0x15b414c413d8a5e 0xa662b882988a5b 0x133a297c5e9099d 0x17b4267456d8bd6) (w 0x146e2f8851a899f 0x144a288c5cd0a21 0x15a428a45138b4a 0x15a62f285a88a2b)) (q (w 0x14a229ac5e50a69 0x179c29645298bce 0x13ee2ec84fa8a5b 0x16aa2b7c5d90add) (w 0x171400245718b8a 0x14ae2e2852a800b 0x166214cc5c50531 0x166c28045998b36))) (q (q (w 0x15ce2cd85728a03 0x14da28cc55b0a31 0x156c2a445378ab6 0x140e2ad85028a93) (w 0x4a098c1310025 0x49c0094137826e 0x4ce0998012824f 0x4a09ac1350025)) (q (w 0x1a4c009455b8d0e 0x169632d80128b37 0x4a2d4c6990025 0x1a7400945ab8d42) (w 0x173631e80128b8b 0x4a2ecc6a50025 0x3c09f40138bfa 0x46008813e801f)))) (q (q (q (w 0x4fe1f5829507c5 0x20e21f1c35310d1 0x9ac3f843eb87f2 0x179e09688908bcb) (w 0x4d22f4c9290ef9 0x9f22f5c00f0016 0x26c3ed45ed84b2 0x159c13f45f18012)) (q (w 0x1426284846e8bfb 0xd8a31ec5010a8d 0x12f232dc4bb0fae 0x7c2343c5210ed6) (w 0xd4444446938aa6 0x12541a984988d33 0x1a862c1830a8d3b 0x140a352c45909e9))) (q (q (w 0x20e608c80b70162 0x11ba434c2630a09 0x1db425e48899066 0x674208876d8502) (w 0xc1a448c47908ea 0x18c18b85838b06 0x24ce13584ee9253 0xdc249ac0ab1129)) (q (w 0x159c13e49378572 0x196e056865a9273 0xd8a49dc0a506dd 0xb4098493d815a) (w 0x196e10c865a927f 0x12ea4a0c5730b79 0x176c4a1c27d0b96 0x25162ca858d0ace)))))) (q (q (q (q (q (w 0x112622485730b85 0x170e29485bb082d 0x44e15780630225 0x13a24a3c2071149) (w 0xb6c1d749498956 0x2842f8494b8652 0x3940e3824c8be3 0x22c611388b0929b)) (q (w 0xdc24a7c19d0515 0x1eb41ef4951805e 0x25560b4841692a7 0xf4e1e883d3054d) (w 0x21fa4abc7ad11d5 0x107c204487f86aa 0xf94159845912b3 0xb44166847492b7))) (q (q (w 0x11e416a847692bb 0x1dce22e877292bf 0x10e24b0c1bd08f5 0x12924b1c45d07ca) (w 0x259625b84bd03ca 0x259e17482e70609 0xc14023801d0a05 0x23419649698612)) (q (w 0x162a4b5c36106ca 0xd94046832d12d2 0x255425d408d86c2 0x165c1e24955896e) (w 0xb7c21c45978ade 0x6f4146496d889e 0xc1402382dc92df 0xc4c1ef49718612)))) (q (q (q (w 0x1e8622b87a092e7 0x32449b49758822 0x11c4177844a926f 0x16fa177c41308d2) (w 0x126c426444b8a0a 0x25de1eb890c8b7f 0x9f44bcc7af07b5 0x24e649c85a692f7)) (q (w 0x21d24bec0c51109 0xb841d9487581fa 0xb841da497f81fa 0x25a42be498181fa) (w 0x11fc1b1498392e2 0x55415b840e930b 0x103c168840a856f 0x23ce47983da930f))) (q (q (w 0xf6a4c4c44d09dd 0x2941b8498b8786 0x11a44a985ce931b 0x263e15c836e88d3) (w 0xdba4c8c1d904a5 0x25741b44993856a 0x1ee63dc8114932b 0x265e16982d70f41)) (q (w 0x265622b844d132a 0x9f24ccc2e10961 0x3d4127476f8ede 0xd824cec1751337) (w 0x115421c499f855e 0x268e0e881fe9343 0xf722e5c5cb04f9 0x81c13e49a58786))))) (q (q (q (q (w 0xf341e482a6934f 0x26a617e84548793 0x15e64b885790fdd 0x11e24b8c9410831) (w 0xd40ab49ab837a 0x8124d6c40b0812 0x139c12749af8146 0xe341c482a69363)) (q (w 0x26ce064898e8713 0x26d61dd837507b1 0xe4e1ca8393054d 0x12ba4dbc57d05b9) (w 0x12be20e88fd06b6 0x1d561aa82f90ea9 0x9f247ec22d098d 0x3cc1d849b984b6))) (q (q (w 0x26f613784ee9377 0x23d2460c2df1181 0x91c21f49bf87ae 0xb7c443845109de) (w 0x270e1eb84f49383 0x92c127809d03b1 0x27024e2c42b09c6 0xf9a4e0c8c109e6)) (q (w 0x270427a89c788ba 0x272e281857c9393 0x22aa4e6c1cf0409 0xce424c48ab861a) (w 0x27460548114939f 0x274e17e82f7075d 0xe224eac3cb11fd 0x274e19983d713a6)))) (q (q (q (w 0x27524ebc1d10499 0xb724e9c38913a6 0x7414b832b1396 0xc240468361008e) (w 0x16742f9858d0d5a 0x7618983d9120a 0x21ca023c1d111d9 0xa9a439c29d0956)) (q (w 0xdec49e49058956 0x1f944a482a6927b 0x45c07488389293 0x272e2d1846e9073) (w 0xf6a4eac3c90765 0x120c0f845dd8bba 0x276605c81188907 0x128e2b985d50945))) (q (q (w 0x10324edc2f510d9 0x3f446849dd8822 0xcdc063836c93bf 0xce407d83b693c3) (w 0x265c43f82a693c7 0x754129487f889a 0x27962b985d4932f 0x26ea4f3c37907bd)) (q (w 0x242c1ef49bb8672 0x168e2d184709217 0x11d24f4c49d0f8d 0x27ae22984e9097e) (w 0xc7e18f89cb1101 0x23ea440c5a307bd 0x26c09848fb87ca 0x5d412749cb8062)))))))) (q (q (q (q (q (q (q (w 0xbb41a381e293db 0x42408381610302 0x6060b5818c820f 0x1f020f1c3c311bd) (w 0x1b3a1a3c2650786 0x5c412948df8442 0x27c626586ba93df 0x27ce0398173032d)) (q (w 0x27d61c3822112f5 0x140a4fbc7610319 0x13f24fcc0ed01de 0x66a4fdc19f034a) (w 0x69409e49fd886e 0x3c33e49ff833e 0x93a500c6c70022 0x2c5004a0381f2))) (q (q (w 0xd5c1a784929403 0x28160b8824e869f 0xd3a503c3e70881 0x27c1d74a0987ca) (w 0x2ac2a64a0b8766 0x283640583068a9b 0x28024b2c9e512c9 0x75412649e58d8e)) (q (w 0x6ac209876c9403 0x134c3b5877c8edb 0x104c1ec88d70b3e 0x93c04e824a89a7) (w 0x73426584a491af 0x151e0ef85470baa 0x84429283910c55 0x283e3f283b08bab)))) (q (q (q (w 0xdba508c141031d 0x143a509c3691396 0x102420784110282 0x15062a0818e8813) (w 0xec250ac2f3064d 0xa0250bc2a706aa 0x26409a47cb8f96 0x286e0eb84989433)) (q (w 0xdc41b682cf0579 0x126250ec335057b 0x5ec41d4a1f8666 0x286e1998a1a9443) (w 0x80a50bc899142d 0x4c40cd4a2382a2 0x8443e54a258266 0x289e0ab840e8f97))) (q (q (w 0x63a2eac5d50d85 0xb5c2064a298292 0x28b615982a69457 0x1ce2517c15b135d) (w 0x14d427e4a31905e 0x1d863b0818a9467 0x28d62ae87c503dd 0x10fa48bc431122d)) (q (w 0x28de16f83b305fa 0xdc41b682b3142d 0xcec1a883b29473 0xd4419d4a3b9232) (w 0x28fe0a48720947b 0xcc61538331141d 0x1efa459c30d1165 0x90c21f4a4184c6))))) (q (q (q (q (w 0x290e27484eb0742 0xeca42bc4e710ad 0x13d2522c44109e6 0x2912523c429074e) (w 0x215e42b84ed048a 0x90c27a839b09d9 0x290c52388570856 0x125424980a103ae)) (q (w 0xbdc220442b894e 0xc5c48942f78876 0x17e242bc6030cc2 0xc22521c06500e2) (w 0xc5c2384a45855e 0x11a61898468948f 0xf7a51fca3f0d85 0xd8a506c313141a))) (q (q (w 0xb5c2114a498172 0x292e15185ea8847 0xecc15783b90039 0x10e421f84f30492) (w 0x2936380869107ee 0xc4c03880b90fc1 0x117c33c866d055e 0x1c7c52683a709ea)) (q (w 0x1b1c398872d0e22 0x75c5258373054e 0x33c01b47e18142 0x16443d9830b00be) (w 0xde1b982af06c2 0x1ecc18380710ccd 0x52418981ef0a9e 0x1b0435887150e1a)))) (q (q (q (w 0x24f201bc207006e 0x1b2431780ad0f9a 0xdc067c7130e42 0x13d409a845f02b2) (w 0x71c16d83a705c2 0xde05082070652 0x15e20acc8610cf1 0xc4c00e89b5077e)) (q (w 0x1b1436586c30da2 0x16740ac867b0d7e 0x16442c685530f66 0xdcc15783610b2a) (w 0xc4c4a9855083df 0x1b0438a870d02b2 0x268422f80cf03de 0xb3c1ca82d9006e))) (q (q (w 0xccc52587e1057e 0xca40e3842b08fa 0x130c103834f06e6 0x125424980a10846) (w 0x19c40758650806f 0x132c39440cf8dc2 0x17aa0f7c6d902b3 0xe9c4b182bf87ee)) (q (w 0x125424980a111ea 0xafc21c4037806e 0xdc4868457074e 0xde24a84930142) (w 0x17aa15fc0b91145 0x28401b84c107ea 0x124a01bc4950926 0xc4c18342d98666)))))) (q (q (q (q (q (w 0x1cfc157830a8847 0xbdc22a843a8a9f 0x2494283858085ef 0x1c43314507855e) (w 0xd8424283fe8d63 0x1216157858d0b62 0x3c3f0c00b0b55 0x2c34048618e6a)) (q (w 0x65249ec6dd001e 0x3c00581330262 0x2686336800e92a7 0x1692525c66d0015) (w 0x24fa4d0ca4b1342 0x24fe0cb819500a2 0x24fa49ec0111279 0x444a948d791ae))) (q (q (w 0x235e46b824e92a7 0x268633680111341 0x2c00780110d09 0x1a742564a4b8de2) (w 0xc541ee469d892a 0x17762ee84ba949b 0x103a15dc9870575 0xabc3754a4f87ca)) (q (w 0xf942054a518de6 0x2956154840e94a7 0x11da52bc80b07bd 0xcdc15e4a59889a) (w 0x297618a83de94b7 0x184a52fc45d0819 0x13aa530c617093a 0x117c2e04a63894e)))) (q (q (q (w 0x29960b884408b83 0x299e14f83f511f1 0x3400487990d39 0xc7e1c3831e94d3) (w 0x29ae1b688e10195 0x662536c275049d 0x2864279802b0062 0x13ba537c20303fe)) (q (w 0x3dc1d94a718fca 0x104c2354a7385c2 0xd843ef830494eb 0x29e61368a0294ef) (w 0x11ba53dc26b050d 0x159c419827f10ba 0x21761ef85a70b42 0x11da42fc45910bd))) (q (q (w 0x11e253ec41d08b2 0x115c4af4a7f88ae 0x2a0e02b80fe9503 0xa9a542c44d09d5) (w 0x3e41d84a878646 0xb5c16787729513 0x28e61eb8a389517 0x19da3dac7b5031d)) (q (w 0xdf432d4a8d8996 0x2a3e1dc84ee8cb7 0x28c2548ca8d0cc1 0x18aa549c71f06f2) (w 0x1c9a54ac37906fa 0x2a5e54a863506f6 0x2a6638683870c51 0x1c6254dc3870c35))))) (q (q (q (q (w 0x1e1254eca971532 0x13d254fc36905a2 0x14c0ca4aa188be 0x240418340538332) (w 0x17e45218315031a 0xe5c260465d8cba 0xa7c1fc82a507ea 0x24061dc83b0872f)) (q (w 0x171c1ec84d908dd 0xf62551c5f30b3a 0x14dc2be4aa589b2 0x132c02682dd02da) (w 0x2a942d3850d031a 0x11162378445088e 0x15bc29b813b02d9 0xefc16e857b0afa))) (q (q (w 0x132c4da83d9009a 0x173c28687ad031a 0xa4415584450ba2 0xc4c55183070612) (w 0xa3c15589708277 0xc4c36543d987da 0x111e12c87ba888b 0x25b229bc3d70ee9)) (q (w 0x89c4f2457d88ae 0x1dd654a8a988b9f 0x17aa3ddc4a91245 0x12042a345eb8022) (w 0x248e22b8a588a8f 0x24222eac2770ba9 0xa944394909904e 0x128e1f884a290e7)))) (q (q (q (w 0xf6248dc37b1235 0xf2c4e043d9855e 0x23ee22e88fa92db 0xc224b8c3cb1391) (w 0x26d6157831500ca 0x254249ec6dd1279 0x2407f49518056 0xf9447b49c1800e)) (q (w 0x254c33c48f78ee6 0x185a4e4c47b07ea 0xc542fb4a59862a 0x2a661578402952b) (w 0x2a8e1fa83f708ed 0x19a2552c2af0e89 0x5444154aa787be 0x261c213482b88b6))) (q (q (w 0x104c3a8440b8816 0x1640bb44278e8a 0x2aae21d84391553 0x258e4038aa912c5) (w 0x1062554c28309d5 0xc5c30444198896 0x3c0088a248897 0x442ec4aad8016)) (q (w 0x2abe39c800b001e 0x235a15dc2bb081d 0xd4c1b64ab182e2 0x2ace04b80ca86a7) (w 0x1a7255ac0970499 0x127439e4ab783a2 0x218255cc7390e6a 0x442ec87bd093a))))))) (q (q (q (q (q (q (w 0x2ae655c800b001e 0x2c0078011026d 0x440984abb87e6 0x15662958558957b) (w 0x140a55fc33311c1 0xeca560c0e901ce 0x1e3c2d24ac381f2 0x6ec0cb4ac59062)) (q (w 0x17ac1294ac788b6 0x2b2e03a819a9593 0x271e21e89c7087d 0x94a566c1d10495) (w 0x802567c201012e 0x2b460e889a30062 0xc4569c5eb0401 0xdc4167886c95ab))) (q (q (w 0xb3c1cc486d86da 0x2b660a7819a95af 0x1102567c1cf159d 0x6b42fc4adb88be) (w 0x2b7e0ba85a495bb 0x7fa570c0c70401 0xca44804ae382a2 0x2b9621b83b49203)) (q (w 0x24fa573c30d0611 0xabc046493f81f6 0x23a647484c6811b 0x8641be80ad0a1d) (w 0x2ba60e581f08a1f 0x16602a80590961 0x187a13dc7c304f5 0x2c316800f0022)))) (q (q (q (w 0x59c3df462d8c5a 0xa041ee82f1030a 0x167403d807d04fe 0xddc1ba85110aba) (w 0x24bc45d85230eb6 0x1efa575c063062a 0x6140b382cb06ea 0xa041ef83dd05e2)) (q (w 0x167403d807d04fe 0x148c3ad85110aba 0x44005813280f7 0x59e55d869c80fb) (w 0x115c42541858452 0xbc655d81330597 0x28c4008800f0016 0x6f419345118966))) (q (q (w 0xfd41fb8aa308ea 0x130a23ac29f0546 0x250420d44c3894e 0x1efe19082a68837) (w 0x92a425c4591359 0x5dc165494184d6 0x5de0c38abb0466 0x1b74576c26b09d5)) (q (w 0xbc400583f902ee 0x2aa44914177889a 0x5dc00783f907ea 0x248a0bbc511089a) (w 0x5dc00883f50506 0x441fc84eb0a22 0x254a0bbc44d02ee 0x19e40dc845b1546))))) (q (q (q (q (w 0x2a4314417782ee 0x2c34742f18172 0x1b5a288c00f0022 0x1b7631186610156) (w 0xbc431080ab0d81 0x524054862e85e3 0x2bbe00780129553 0x16a2288c71f0a21)) (q (w 0x1cb400780110016 0x2bce008886095e3 0x1d0a57ac1491051 0xec257bc6cf0292) (w 0xf5c199889910da 0xb4416b853695f3 0xb34169853685a3 0x14dc2038a9e85a7))) (q (q (w 0xb4415389db0d32 0xf5c1d888990962 0x1c43c042d18666 0x1c4185440791d6) (w 0x7ca57dc2af0d33 0x1145104afd8172 0x19a257fc18f0316 0x1c408b4b0180e2)) (q (w 0x2c160d5827e9607 0x20a2583c2df0879 0x1c408c4b0980e2 0x2c3626687249617) (w 0x2c3e0d480611049 0x13022a4c5490bad 0x1bd22ebc3f907ea 0x125a2ffc8650bfe)))) (q (q (q (w 0x11344d5486583a2 0xeec2b949ab88ae 0x2c4e110827c9623 0x5b2434c25f10d1) (w 0xeec2ba4045808a 0x1140c74b15877e 0xe0c46940458316 0x2c461df8b1091a7)) (q (w 0x2c5e0aa80c10405 0x13da58cc33910b1 0x3ac32344f781de 0x113e2278b069637) (w 0x7d2523c1b5148d 0x116c27a4b078282 0xf742218a8e963b 0x159441987ad08de))) (q (q (w 0xbf41c94a8f8ac6 0x129c2628a6309da 0x12e624d84b894c7 0x1f9258fc37f0ae9) (w 0xb40ae4b2192be 0x5763ad8116805b 0x2c8e3ad823d0229 0x454290823510f1)) (q (w 0x1572592c23910f3 0x133438b4b279646 0x2cae2268a7c9653 0x13b2596cb290dad) (w 0x129c2764b2f84e2 0x2cce075892e9663 0x29c259ac3130ef1 0x149c4974b3792be)))))) (q (q (q (q (q (w 0x1c6a59cc3dd0b4e 0x212a59dc6d70996 0x11ce1f2896308e6 0x240a27bc0ed09ed) (w 0x212e1ca839308a2 0x12924b1c3e50855 0x227c42f4b3d8692 0x1eec3df489f88b2)) (q (w 0x115c3dfc47912be 0x19c2804b3f889a 0x2840eb4b4180da 0x2d162268a7e9687) (w 0x6325a3c2f10ccd 0xf9415d4b498f26 0x2a1e1908a869697 0x2943bb8a110405))) (q (q (w 0x284613f87a90aba 0x14c5374b4d80e2 0x1eae05e87aa80a7 0x130c59882d707a5) (w 0x1f9427642d78a62 0x29be1dc884c8987 0x11ea42fc32310bd 0x131a191c41f0646)) (q (w 0x107e1158421072a 0x2d3e0a080a50405 0x1bec0d480650319 0x2d4e109827c96a3) (w 0x18fa5aac6fb0da2 0x18f40e64b578426 0x2d6603189d88c7b 0xafc3ad81c70f05)))) (q (q (q (w 0x954558478393b2 0x2764331821304fa 0x169c2b3852713ca 0x1a1e20886869563) (w 0x2ac602f8ab114b9 0x2d6e3ad859d14b9 0x1b3c33a8b5d93b2 0x2ac602f8ab116bf)) (q (w 0x82410781af0279 0x1ea0d7c27d04fe 0x98c12f85050362 0xf7458a8b11035e) (w 0x27643ad859d0aba 0x1d4433a8315035f 0x1c2439b86a30df2 0x2ac41bc83770fce))) (q (q (w 0x6c61ae878900be 0x63212fc1a9108d 0x159c286827f0f1a 0x98e18a83df0b4e) (w 0x1af432f81a900c2 0x15943d68a5c8f13 0x97c5ae86628f1b 0x1e22423ca430f1a)) (q (w 0x2d7a3c4c84701f2 0x1e263c4867500c2 0xc6c104820f1481 0x2e40d788250f52) (w 0x19d40d480610637 0x1cdc35186f90ea2 0xddc1ba87e70e12 0x6c433c878906f2))))) (q (q (q (q (w 0x17f20d8c12506ba 0xf7c12785a704aa 0x3e40ce831502e2 0x1e341404a418d7a) (w 0xf7a5aec2131563 0xc540318b618f02 0x29045ae86630172 0x3e41314a41833a)) (q (w 0x211c35e865f00c2 0x98e0ce8a410cf2 0x98c33a806316bd 0x19d4031831a84c7) (w 0x1cdc35186f90ea2 0xddc1ba87e70e12 0x6c40ce826306f2 0x4d20d8c12506ba))) (q (q (w 0x2941008203029e 0x622131c8310232 0x93c101816b0282 0x46412a80e5014a) (w 0x1434293827f022e 0x1c0427d41898ace 0x3c456485170d22 0x2dc058803f02de)) (q (w 0x8cc08b811904c6 0xfe5ad80f90202 0x6a40c485a714b9 0xfe4d0803f0cf2) (w 0x65c0b780631589 0xfc02f8a430cf2 0x4640528ad2807f 0xf7c18dc5a70a4e)))) (q (q (q (w 0x1bc4331831500c6 0x53c029403f807e 0x5bc07a8ac880a7 0x211e0b7899a81eb) (w 0x211c562806304c5 0x95413f8a4a84c7 0x169c2b3852704c6 0xfc0df819d14ba)) (q (w 0x98e26486f6807f 0x14c07ac0f50bb1 0xd7c26e87a880a7 0x169c18a83dd0612) (w 0x6a403081890b0e 0x19d454980530cf2 0x1e3c07a405386f2 0x1d4402981bf1062))) (q (q (w 0xfc1bc8a930df2 0x14e09281b11062 0x12ec13e84df07b5 0x1dac2ae859d01eb) (w 0x3d20d8c5210eb6 0x1f143d6855d0bb6 0x12840e640f58aa2 0x9542a289e90f8e)) (q (w 0x71c047824d000a 0x7c40728043003e 0x2e44ec88ef15fa 0x84c0d880f50bf2) (w 0x17ec30382330c02 0x161bc86050c2e 0x6fe4d184c90c25 0x18340df8ad515dd))))))))) (q (q (q (q (q (q (q (q (w 0x185400281bf9062 0x8bc029c0530c2e 0x1600286148943 0x2aec5128a690e69) (w 0x1dea26fc07d13d2 0x151643d8ab9062a 0x9540c9816f09bd 0x7dc0a7824d04a6)) (q (w 0x64e07c82070a8a 0x64c33c81a91561 0x8120c9c125040e 0x44005800f0262) (w 0x64c39e81f78bd6 0x3e4564419386f2 0x292c0c98aae89bf 0x151602984a101b2))) (q (q (w 0x12842a2860d03ed 0x9f2029c05301b2 0x157447783db020a 0x15443e2850b0f5a) (w 0x23bc4a681f08943 0x2e410981b101ea 0xde413a89a113ca 0x25360a085c08a8b)) (q (w 0x1d2a4cdc2750499 0x1044233819d08f6 0x1dac2ae84bd0502 0x232c290875b061a) (w 0xc0c1ef49e9822a 0x16343d689d906ca 0x2d542ae85650eb6 0x27a4072824d04aa)))) (q (q (q (w 0x2e425081f1038e 0x1b4432b86770426 0x15161bc85451483 0x29a6029811d155e) (w 0x2422558c8eb0e91 0xcb437b83e5067a 0x2b042c58a510992 0xd9407383290042)) (q (w 0x16344ec88ef1492 0xf6c2d3859d0a4e 0x1af41bc83c30172 0x198c37d86f90c86) (w 0x861ae86830dd2 0x2dc05880e90a01 0x1c419ec119022e 0x8742d3813d0a4e))) (q (q (w 0x78c1ed81a5033e 0x1afc31f83c3068e 0x2b261bc86c50cf6 0x145e27d851701e1) (w 0x51c0338b5b811e 0x46408a86450c76 0x3d40f18afd03e2 0x2b2410980b90362)) (q (w 0x84c0f140f586f2 0xde407a865f0c72 0x51e038882481eb 0x7c407281c71335) (w 0x128605c84a113d2 0x8cc1bc80f51481 0x27a603889d881eb 0x14c08e8a690041))))) (q (q (q (q (w 0x17ac07e82529483 0x19342e68a6982de 0x266c0e888609593 0x804124819696bb) (w 0x45408b80a500be 0x3f45624b5f81ca 0x149c2648b5d16be 0xd1c1ed819d0b4e)) (q (w 0x1e3c4188ac90786 0x1cf453487bc958b 0x1e3c4188379158a 0x236e05288da94d3) (w 0x157410082530eb6 0x65c0ce827f0bd6 0x1764132816f00e6 0x1ce43a886550cea))) (q (q (w 0x1ce418878f14d2 0x2b4412981750265 0x1e4c0c84a6983a2 0x5ac564c119158b) (w 0x94c0a080a516bb 0x194a5afc1ff0402 0x2d7c0e88b638992 0x2d8a5b2c67900e2)) (q (w 0x2d9407e85cd15a2 0x2d8e03988310c72 0x2d960e887350bd5 0x14044ff4b679336) (w 0x74434f87330e0e 0x1b405280b10402 0x2da608b811500ce 0x19cc07e8ad10b49)))) (q (q (q (w 0x13245b380e516d2 0xf6c10e85a70a4e 0x2d8c1e1834703c6 0xde403986791062) (w 0x2d8e0ba8a6c80e7 0x1cf45b3c5eb1335 0x234c188880c96d3 0x1cc5b4480d8556)) (q (w 0x9240aa8a0696d3 0x2b4406082010406 0x2da407e83ab0f7a 0x1d32039c83100e6) (w 0x20c45348a078992 0x29a608e80730ea2 0x268c56880fd0261 0x1cc3a88a69140e))) (q (q (w 0x98a534c831023a 0x236c4cd426383a2 0x169c29382630402 0x190c1e1837907b6) (w 0x198c46dc6f90df6 0x14c08e8a4114d2 0x19340fb822e9483 0x2da61bc820703c6)) (q (w 0x127437b83a910c9 0x167c3b584bb0936 0xf0c13183db1336 0x81c5b486430042) (w 0x81c250426386f2 0x128632b86fb06f2 0x19dc25081f70da1 0x15aa131c2630e7a)))))) (q (q (q (q (q (w 0x10605882ed0082 0x45408b8109016e 0x281c0e8899b01ca 0x146c3d683dd045e) (w 0x15941bb83750eb6 0x9940f1855d0abe 0x195433a88a50786 0x1cdc35186f90ea2)) (q (w 0x81c06c82630e12 0x1444029811d1482 0x3c428c858a80a7 0x1802048c091065a) (w 0xa4c1b340f1862a 0x4a40fa422f851e 0x5c433c42ed825a 0x4b4047863c8943))) (q (q (w 0x223c0d4883e811f 0x5ac30081710cf2 0x18f652184a08a33 0x19e2447c51913b2) (w 0x290630581710352 0xcb400189ff0941 0xb0458887ef0b12 0xd941ef83bf0776)) (q (w 0x2e411783db1492 0x9fc520827d0412 0x119417584488007 0x60e27083dd0306) (w 0x1412175c19f0941 0x60c58a82eb05da 0xddc1ba84c50936 0x824520800306e6)))) (q (q (q (w 0x8bc13f827d02c2 0x1edc2c7855d0b3a 0x147c290875b0bde 0x132428c80b9111e) (w 0xe129824d04aa 0xc175c82f0bd5 0x268407c8053023a 0x157405c84f88007)) (q (w 0xbb612a827d13ca 0x13c2f582a300b5 0x71c176824f021e 0x23bc0218b5a809f) (w 0x276457e822f003e 0x2e43ad87c50b1a 0x9f44f2812d0aba 0x13c126825505da))) (q (q (w 0x2684080823301f2 0x474001820701ba 0x13e2ac82668007 0xbaa001c0030d51) (w 0x3c099405b8456 0x16c12982010182 0x8ac418882f01f2 0x1ea2001c00300a6)) (q (w 0xbac02940dd80c2 0x99e13a824a821f 0xa8e27083ef0305 0x2112176c82f0015) (w 0xbb409b432d855e 0x132443043bb8932 0xea407d83bb0893 0x43c133c26700aa))))) (q (q (q (q (w 0x43e354800300a6 0x45c084804107b9 0x1d6c28d87ad022a 0xdd42ae855f0aca) (w 0x78c452801506ee 0x18fc33e83c304ca 0x106362867b0d7e 0x2294326800b0b99)) (q (w 0x104477875b0aba 0x1aa407280fd01f6 0xc08782070083 0x9e443b41099342) (w 0x128c0c1410f8a46 0xf6c188830f06ea 0x15742ce827f07ba 0x60e28f875b0bde))) (q (q (w 0xdd4262849b0545 0x9fc1ed837306ee 0x163c2ae859d045e 0x147c290875b0bde) (w 0xeee175899a8547 0xeea232c1711595 0xeee02980030212 0x123e2478491006d)) (q (w 0x1574452864d0bd5 0x71c05c81f10f8a 0x81c4cd89e50923 0x42608480030776) (w 0x26821ddc3930989 0x43c4ec41098212 0x43e05c80711146 0xaac1bb8311115d)))) (q (q (q (w 0x42608486a88557 0x128e0a080490321 0x13863298ad10b99 0x20c441781d10fc1) (w 0xf0c15144f98456 0x29406085a5022a 0x138413284f90402 0x8ac41880e501fa)) (q (w 0x8ac4178b670992 0x30407e87bc89c3 0x138411588310402 0x1ef458b83e689f3) (w 0x92407e83ab0882 0x8ac41884f903a2 0x8ac4178b6709c2 0xe02980030212))) (q (q (w 0x18c1ee877f13b1 0x3944f74053862a 0xe0018a4a8213 0x144206ec1a901b9) (w 0xa140cb40038006 0x17c4ec4285849e 0x13e61bc83da89c3 0x29341ed83790c29)) (q (w 0x195454a89e68a33 0x1d4452c89e68ab3 0x156628c85590786 0x157e18a83130c21) (w 0x157c20e83150c1d 0xf741ed837311fa 0x1f861f28a548bdf 0xbaa3f7ca310bd5))))))) (q (q (q (q (q (q (w 0x104454c4877845a 0x17bc1b9814911fa 0x1d6c2ef859d07b6 0x290c4f289d90a42) (w 0x157c0dc89c88bdf 0x24aa447c3dd061a 0x23f64ec88ef0c7a 0x23f43008109125d)) (q (w 0x19e444785a70a4e 0x1fdc20741098bde 0x193c154837307ca 0x1674522830907be) (w 0x18c291875b0f66 0x17dc54a865311fa 0x1aa426483c30c7e 0x48408f88770212))) (q (q (w 0x19e2207c9a1045a 0x290c31e80e5050a 0xa164ec88ef00be 0xa142f7c6c70bd5) (w 0x1b445ac86168c7b 0x1b241f2869c90ef 0x3c43668063148a 0x132431e82850c02)) (q (w 0x167429385f310ee 0x103c4d085590b4e 0xbaa142c121023e 0xc142840f844e) (w 0x223e26485aa8c7b 0x36c3fb48fd8f7a 0x89c31e820103fe 0x19e231ec003050a)))) (q (q (q (w 0x24ae02f8061155a 0x1cd42ac80630635 0x27260e884c90c26 0x185c495831b0ab1) (w 0x4c218dc9c90e7a 0x39433c825302de 0x149c08c81151486 0x2940ff85590b4e)) (q (w 0x804060816f8402 0x48408f863d0636 0xc14282271062 0x5ac46e40039342) (w 0x2bec0c8840505b6 0x144231ec149055e 0x1e2425040038006 0xee402944a18fce))) (q (q (w 0x93c1ae84a10006 0xc092810d0216 0x152c0f844a185d6 0xbac25080048a97) (w 0x2abc2a28020800b 0x2684002811d05d6 0x434085824c800b 0x42c1cf899a8217)) (q (w 0x1600180050217 0xa0403c860d0bd5 0x1f143d6855d07ba 0x2e415f81f10aa2) (w 0xee452589e5038e 0x1e600282070006 0x1aa44f284911495 0x141038079023a))))) (q (q (q (q (w 0x164d080030216 0xde401f407980b6 0x211c00985d90923 0x169c28c40138f1e) (w 0x185403081a90312 0xfc0df406186f2 0x1be201fc11d000a 0xee401f837900c2)) (q (w 0x43408e80130cf2 0x1d42009c003000a 0x1400986170922 0x29843c54013823a) (w 0x2abc1bc819307b6 0x81c001811d0772 0x1e40e8801301b2 0x4e5258005039e))) (q (q (w 0x4940028a6911b5 0x1d4201fc0790026 0x4361318061940e 0x140e8803f01b2) (w 0xc08580790026 0x4c40d80048027 0x206a001c0030216 0x47c090840f0636)) (q (w 0x160018285044e 0x3044d087f702dd 0x1410081ff01b6 0x48414282271062) (w 0xe2888003023e 0xafa002c0710cbd 0x237c310401380e2 0x219c312403f9082)))) (q (q (q (w 0x2b430d40799082 0x18ca085c35d05e2 0x2ac585416f8992 0x6fe0b786368327) (w 0x17aa18dc00f00f9 0x98409e440f8bae 0x1e4413f821f043a 0x11343a444918356)) (q (w 0x146641387348943 0x13bc24d83b90bb9 0x604125454589d6 0x11441c9840e8303) (w 0x1cf6279800307ee 0xf2c20788270725 0xed23c4c8ff0736 0xe4c3f2878b85be))) (q (q (w 0x103c1ca80df105e 0x1e240ec80fb0142 0x37e27980030e7a 0x9fc2b1883311cd) (w 0xc6c125440f8356 0xeea39ec3f70ac7 0x1d6c2ae827d040e 0x103c365807113b2)) (q (w 0x114439e825509c6 0x19e41fb8443089a 0x37e06f84f30006 0x1cf6277839f0499) (w 0x10ea3c4c73515e5 0x1fde2798abb0636 0x1fdc21c839d0fa1 0x13cc00180df1576)))))) (q (q (q (q (q (w 0x217206fc5111496 0x268240dc1ab0626 0x19441f40df81be 0xc345a248418352) (w 0xf8c21783b4908f 0x3e4276824d09de 0x9b653c83cf04da 0xed636789e90ce9)) (q (w 0xc4c1f1c8890a45 0xed63a483b50356 0x1b2c47782130ee1 0x10be1bc881b0ce2) (w 0x1d6c477881b0ce1 0xde4109827d0aba 0x222640d86ca90cf 0x126c276825510ce))) (q (q (w 0xde4072839f085e 0xc4c5478790885f 0x4c33848678356 0x632009c21310ce) (w 0x6ac18987970eee 0x4c32f86cb00e2 0x93c126816b038e 0x206c4f486708027)) (q (w 0x84c13e855d0eb6 0x139c44488db86f2 0xde4217801304aa 0x2682009c443076a) (w 0x9f42ae875b13d2 0x113400943b58426 0xee44bc40138cf2 0x84c46d888984fa)))) (q (q (q (w 0x9541da48db86f2 0xed61bc82130a8a 0x19e40098aaf13ca 0x259409c841691bb) (w 0x16ec4aa847f094a 0xc3c14c852d0ba6 0xf6c1a082af0626 0x1674524836507be)) (q (w 0x14843ad876b0b1e 0x2e44ec880d06f2 0x198c35886f90d7a 0x134446e86ef0dd2) (w 0x113439e41398cf2 0x1c8c2ae827d04aa 0x27640e381ab0eb6 0x1c405c88a3104a))) (q (q (w 0x19a437686c30a4a 0x13cc00180df0272 0x6ac47340df8cf2 0x4e40c485d08273) (w 0x93209cc0710356 0x36c0fb42998bd6 0x1cf609881fe8ba3 0x23762f5800b001e)) (q (w 0x8ac41888df905e 0x1fcc14c48e781be 0x4e422685c49257 0x110c56980c10b4a) (w 0x20c41cf80fd09de 0x4e633c892b0fe6 0x91449881370881 0x13cc07e83ab048e))))) (q (q (q (q (w 0x25e60388b5e848b 0x7dc55d83f70875 0x1cb24e4c24309e6 0x2a4c40882bb055e) (w 0x26842f58abb00e2 0x1cb60fd835d09e6 0x20464e480a50182 0x24c4129897915bd)) (q (w 0x19e409c82451022 0x292c41884f30006 0x7da408c51101be 0xde444449e98fe6) (w 0x7dc5578a4b0fa2 0x3644f482550a22 0x37c4738811040e 0x1ac206fc4f30006))) (q (q (w 0x168c47548118356 0x9943a545a38626 0x1ebc3c848898ca2 0xc6c12948e791d6) (w 0x1a2a520c5eb140f 0x37e06f8a4d87ae 0x15aa52ac57313fd 0x39c07480b5061e)) (q (w 0x1eb408b811907ba 0x15941bf83830eb6 0x22941e181e30aba 0x1c643f1864700e2) (w 0x1bac360871b0cce 0x298637e870f0d12 0x87c10e817b009d 0x143441a827f031a)))) (q (q (q (w 0x14e42ae4a698ace 0x7b42868afe8a73 0x101c2d380af016a 0xf8a057c31307ba) (w 0x41427781170886 0x83c13f80af0772 0x1c44338a8f0412 0xa02057c1ab0626)) (q (w 0xc3c58f41ed8a72 0x11342798b3687c7 0x2bc38a81ed033a 0x1a24388870f0dfa) (w 0x14e633c80710d82 0x219e1e083bd0ae9 0x219c1ee83e307b5 0x45c46980b51582))) (q (q (w 0x15943ad87ad0232 0x14e412a827d0aba 0x1f8c333864700e2 0x1c3437586c10e32) (w 0x19e437e870f0d12 0x14e61dc83dc87c7 0x219a02dc05b12f1 0x1d6c282859d11a6)) (q (w 0x4140f68117043e 0x1c412a825d04c2 0x8c281886683db 0x63c469808b01d2) (w 0x1d6c3bb87ad022e 0x9fc3d4855d0aca 0x234a0f6c07103da 0x45c2b9875b0b3a)))))))) (q (q (q (q (q (q (q (w 0x1c412e810513fe 0x29a2323c3bd0782 0x2e406e46898352 0x1b0c30486d904b6) (w 0x82403d46c18e52 0xc5415581ae80f7 0x1b6c30186e70172 0x6be35d867f0daa)) (q (w 0x185c5a8823701b9 0x276429184cb0a7a 0x1b423f1ca430172 0x6bc3f18a698996) (w 0x6be34586c11486 0x1ec58746c19522 0x2e44ec83150352 0x19fc36a86db0c06))) (q (q (w 0x1ee52186bb0db2 0x3743f1c2370319 0x258c3074a798352 0x1ecc53c86130c7a) (w 0x148c26685df0a7a 0x13cc05c89d90a42 0x103c3654a8f9486 0x23fc42682550886)) (q (w 0x133436684a71662 0x1b0a207c3cf151e 0x103e03d840f151e 0x2684360868b024a) (w 0x2912360c0df0cf2 0x251a3dac1490f6a 0x4643ad82a30aba 0x2e403883c304ca)))) (q (q (q (w 0x1aec33086e70c82 0x1d1419188f68547 0x1ecc3a5863d101e 0x6ac3a785df0a7a) (w 0x13342908523033a 0x1c44ec87a90996 0x2a34191c4f30172 0xa8e1518a69103a)) (q (w 0x1b7c433841d11d1 0x50c0a482070a0a 0x1b5433f8829104a 0x22ac36f48e98db6) (w 0x2bf4433814907ba 0x6740d282790a0a 0x98405786e111d2 0x1b5433f825504ba))) (q (q (w 0x1edc05c82ab0db6 0x27643ad859d0a42 0xdd446c40af80e2 0x141443383db07ba) (w 0x9f40cf81a50412 0x15742ce80af0f52 0x2e44ec82ab0eb6 0x1b5436d864100e2)) (q (w 0x2be35d86610cfe 0x43e11b8235021d 0x14842ef84f30c79 0x276429187b30a7a) (w 0xc841c9423580e2 0x1d04190cb450a62 0x2cac3a348ab8e7e 0x8d4455c8ab12c6))))) (q (q (q (q (w 0x6740d58207105e 0x157408787a904fa 0x1c44ec84cd0eb6 0x291211ac9a10172) (w 0x13344558b45061a 0x6ac10386cb0d8e 0x9fc455c27d033a 0x148c3ad87b30aba)) (q (w 0x1c412c80eb022e 0x2bc11a865f0c7e 0x236608e86790546 0x192411a82590645) (w 0x236436186690db2 0x1a2c360811d0cf2 0x43c5a946c181be 0x14f42ae8a790c2a))) (q (q (w 0x2e44ec85230eb6 0x8e442048d99486 0x18043f388bb047e 0x1a2c03d88d90d86) (w 0xde43c6825e80f7 0x197c33a85f90cd2 0x37c345867900f6 0x24c2f3407b8d82)) (q (w 0x1dac2c784bb1492 0xafc290819f034a 0xde410989d9104a 0x97e05c86e500e2) (w 0x1d6c3a8855d16a9 0x207403889d90996 0x1efc3a645e784be 0x28c43c6c7490942)))) (q (q (q (w 0x6ac13e82070426 0x1d6c3d4855d033a 0x1c44ec84cd021e 0x2e4279825f0bce) (w 0x2c9459188368bcf 0x149436c8071057e 0x219a2f3c0b90bce 0x8740cf88378a0a)) (q (w 0x9f413f83db043e 0x45c3ad855d0b3a 0x1c412c80eb101a 0x1aec36787e70c7e) (w 0x1b1433d86bf0d86 0xf6a2f3c68b0bce 0x126c46d87ad14de 0x9f43e386770aca))) (q (q (w 0x9641bc821303c6 0x19d4334865f0cc2 0x1ec08e85e70c72 0x37c34586790d82) (w 0x258c31e86f280f7 0x177c29e87b30c7b 0x148429186fb0dee 0x13cc4ec84cb099a)) (q (w 0x1b0603286630d7a 0x169c29389d90cc5 0xde418a806507be 0x1af433c86c10df2) (w 0x1bb434586050da6 0x1bda360c0df00f6 0x132c26686fb0c7a 0x14842ef84f30d62)))))) (q (q (q (q (q (w 0x23bc29187b30a7a 0x18f633186bd01d6 0xc4c4aa85bf0de9 0xef42b985bd055e) (w 0xf6c17482c10772 0x841bc88cf1196 0x1ba4377863d0df2 0x1674290876b0172)) (q (w 0x190c07588ef0eb6 0x1b0408e86630d7a 0x19e403d86ed0da6 0x24f2010c0df0d16) (w 0xc44433407b81be 0x1eb441c83df07b6 0x57c11242c18a16 0xa040c7825d04c2))) (q (q (w 0x89629f856504fe 0x107431ec5eb11d9 0x1076115882f098e 0x185c360c23915d5) (w 0x95c385873b0d4e 0x132c30b483984b6 0x236e26586a89083 0x1a7c38387330d81)) (q (w 0x95412b8b310c26 0x184e5218a11099a 0x1adc20e80db15a5 0x20bc09283cf0c26) (w 0x1ec46d86790456 0x208206dc68b0042 0x2844266825514c6 0x1076115882f00e2)))) (q (q (q (w 0x14c422683951205 0x1d1c2e885308c27 0xeea2e8c22b105e 0xf6c18683b913d6) (w 0x14c4253837307be 0xeee115882f09e6 0x29f41868a450e81 0x16741dd844d168a)) (q (w 0xeee291875b0f66 0x45c07586130ca5 0x1c426685d10776 0x47420e819d0356) (w 0x1a2c33c88db01b6 0x84115882f01be 0x1c9203dc9a100f6 0x2844266825505ae))) (q (q (w 0x20bc30481250352 0x1334190872481b7 0x28440ce81ab0e46 0x36c08e864904b2) (w 0x19e403884cb0e52 0x1b64010822b105e 0x1ec33480df00f6 0x157411f815c80f7)) (q (w 0x2d3a06dc27f107e 0x20d40c78119040e 0x169c2b3850d0a4e 0x474301831507be) (w 0x57603883470c82 0x27fc16bc5270679 0x78c1ed821d0b4e 0x180c08e86410786))))) (q (q (q (q (w 0x1b5433f815d0352 0x57603883790db6 0x4041ef86890b4d 0x19fc3018125062a) (w 0xf6a190c0710db6 0x80c43380a50f02 0x81c10f81410a0a 0xa040c7825d04c2)) (q (w 0x17cc573426184fe 0x105c2ce847b055e 0x12f41ed85bb0822 0x97413c86470a52) (w 0xb042f0880d09e6 0x6ac0ce837900e2 0x169a19ec1a5033e 0x141443383db05ae))) (q (q (w 0xcf413e821d13fe 0x6ac0cf81a50dc2 0xb042b2853f04c2 0x574190811d0c82) (w 0x1b6c1bc8071101a 0x1a2c372867f0daa 0x290c41c80da82bb 0x148c29e87e284c3)) (q (w 0xb5c11c811685af 0x812190ca4305af 0x36413d81410bd6 0x1f441908a11040e) (w 0x3665218261079e 0x126c208830d1215 0xf3c4268923168a 0x18541bc84cb0c2e)))) (q (q (q (w 0x3640ce81a90d6e 0x1ec0ae868b024a 0x36606f86790042 0x36a130c07105ad) (w 0x248a130c26100e2 0x1c411c81170d0e 0x9e432a865106f2 0x6ac0ce881d04b2)) (q (w 0xb5e22687be84f7 0x10f44af87bb124d 0x13340b5874d0942 0x77426582410ea2) (w 0x155c2ae827d0fd6 0x3ac08b851f0eb6 0x13cc39c86550e92 0x87441b83da8643))) (q (q (w 0x15943ad827d0b3a 0x203407582c1022e 0x1c2c39d86a70cae 0x2d14328433d86f2) (w 0x15cc147896a868f 0xeee4fd89ff0b12 0x105e1f883ed096d 0x4ac09680eb0481)) (q (w 0xd1c1de84170776 0x87418682e9101a 0x167413e83db07be 0x155c3b5858f0aba) (w 0x67428f85210eb6 0x24e2120c3790356 0xc344fd83df043a 0x192c31d834709ee))))))) (q (q (q (q (q (q (w 0x45c05b80eb0c8a 0x133419e82410232 0x1c419083790996 0x6ac0cf81a504f6) (w 0x36408e8261033a 0x1a2c33c80d302ba 0x1ec01081eb01be 0x6343c9892e81b3)) (q (w 0x47430482370472 0x36c03882590c92 0xb5c39240db80e2 0x182426584cd0e52) (w 0x6740d581a90e46 0x36438f86d901b6 0x36606f867909e6 0x14342f9844d0cb9))) (q (q (w 0x21742d3859d0ce2 0xde418a83cf07be 0x13cc33a85f9151a 0x1ec06c8661024a) (w 0x25d206dc0df0d16 0xf7c3388965061a 0x1dac3d6881b11a6 0x15941dc83c1077a)) (q (w 0x1f0433b84cd0ac2 0x9641bc84cb04fe 0x18e433a86650cd6 0x36433080db023a) (w 0x37c33c868b00f6 0x133459f867280f7 0x19b433884cb0cee 0x6740d581a90bf2)))) (q (q (q (w 0x37c33c866100f6 0x1ee06c866901b2 0x1bec37b884b0a61 0x8411584cb099a) (w 0x37c03d86d30de2 0x5043f086f28043 0x17cc0c889b50612 0x169c2ce86f70a1a)) (q (w 0x22ec1ef823f099a 0x3661bc84f3062a 0xc4c4b289750de9 0xf7c1e083bd061a) (w 0x1bec3b5859d07b6 0x132c26685210eb6 0x47432180eb022e 0x1ac440680d90c0a))) (q (q (w 0x19e401086f906f2 0x1bb437486ef0d16 0x198c06f807b0da6 0x81c101402180f6) (w 0x63c140807b8282 0x861eb802081b3 0x1f1a06dc44d0fed 0x222206fc4dd09aa)) (q (w 0x25208ec27d0f22 0x25607180e106b2 0x3864ec82130361 0x49641780f91481) (w 0x1a2c038878313c9 0x3e433c8125040e 0x1aa41bc80e0824b 0x60a070caaf13ca))))) (q (q (q (q (w 0x1d444ff84c91622 0x84c10487370d46 0x163c2ae822f04fa 0xaac3d485210eb6) (w 0x57603880b913b2 0x9b433c807101c1 0x16a070c68b024a 0x16e33c80f90456)) (q (w 0x132426e84f90e99 0x1c40c48b4d0b4e 0x17ac5518730824b 0x13cc092819d0356) (w 0x496354897903a2 0x7440e784490d51 0x60e07c826d049a 0xde455b8ab90f8d))) (q (q (w 0x60c12a8aaf1576 0x3e433c8125040e 0x38402d868b04da 0x38605c89e480b7) (w 0x496005801115dd 0x99a0c1c3c30f61 0x11020c4c4d105d6 0x91c27982419576)) (q (w 0x16c0c483ab0fea 0x1020c4c82f1482 0x157413e82550fe2 0x10607281170eb6) (w 0x9340e382bf13c9 0x1b1c520426780e2 0x15743ad89d904db 0x104133825504fa)))) (q (q (q (w 0x19e40388189040e 0x1d42020ca4d00b6 0x3d40ae865504ca 0xed4557415d89e6) (w 0x57633c815d0026 0xc34009819d08f1 0xf7c07a842f03da 0x18fc3f386cf07b6)) (q (w 0x574362867b0d7e 0x39408b875b0b3a 0x16c33c807109e6 0x57413640138082) (w 0x4e020805b0026 0x10400983e314c1 0x252009c05b0cf2 0x3044988203004e))) (q (q (w 0x13243d387bc804f 0x22740d585ab0b8a 0x166c09b850b044a 0xeac08b85cd024e) (w 0x13cc07283a901fa 0x10641881eb01a6 0x290204acb630269 0x8ac41780270082)) (q (w 0x19e403880210966 0x10207ac01300b6 0x1062798073004e 0x1ce32a88a50ea1) (w 0x98c0d880c10f79 0x104103807306f2 0x3ec07e84f30ab2 0x45c3ad859d0aba)))))) (q (q (q (q (q (w 0x91409c404181ca 0x7e42b1407381f6 0x81c13e825513d2 0x157402087d100e6) (w 0x3941cf81170eb6 0x10633c80710042 0x20c4013809512f1 0x3d402086790042)) (q (w 0x432039c05b0026 0x1cc4cd81d103f2 0x4c07a804109e6 0x294396407380b6) (w 0x9c4bc81391392 0xb042b240278cf2 0x1a44380864d06f2 0x2904557827d07d2))) (q (q (w 0x9c103892b04aa 0x8407a804100e6 0x4c02d867900e2 0x132c37040138d16) (w 0x2c06840278e96 0x12ac153803d01c6 0xc8a01ec393098a 0x1aa449e89e504b6)) (q (w 0x4c3458679035e 0x24f426688608083 0x3cc1d481d70f4a 0x1ce55d880480b7) (w 0xa84039833b0f15 0xf3c3e881d7007a 0xf61e787d10022 0x228c40281cb0b55)))) (q (q (q (w 0x17ac007800b0172 0x24f44f28abb0022 0x103c02d803d040e 0x1c402083cf0fa2) (w 0x4c34586790042 0x20bc20f863c8043 0xe4c26289050456 0x237a01ec22b105e)) (q (w 0x180a020c0110456 0x4d439e405b9082 0x8ac417804080e7 0xa8c0d740218042) (w 0x244a020c68b0cf2 0x3ac06e88bb06be 0x18fc30080f104b2 0x22ac1124095951e))) (q (q (w 0x1d6c28587b30aba 0x96407581170a46 0x8d4362867b0c7e 0x10403880af012a) (w 0x4c345867901a6 0x1b8a020c0210966 0x236c49e40958992 0x114c13884ee815f)) (q (w 0x2cba01ec03d0796 0xdcc2ce83db0772 0x45c25385310eb6 0xf40d580cf0e8e) (w 0x24f420e8071099a 0x84020822b015e 0x1aea010c0130cf2 0x43c5aa403d84be))))) (q (q (w 0x1d6c265855d0ea2 0xf4534807113b2 0x1f22020c68b0cf2 0x43c3d440d1964e) (w 0x1e3206ec0b900e2 0x34413e40e389e6 0x13340718213164a 0x2e406e819d0356)) (q (w 0xf3c3e889e511b2 0x1043458679007a 0x23640d486008083 0x1042f3803d04c2) (w 0x140201ec68b0cf2 0x2dc05882030946 0x149c08b8119014a 0x418a1a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(2,100059182391311),(5,1867911),(7,1867915),(8,1867923),(9,4523507237986475854794115932233759),(14,2312474498585014647201034555375650),(16,5050872177251402897982890206306335),(19,138554572750960),(22,126456052375695),(27,1121530463943147702),(30,41210591376570378499015365179094867999),(31,1116992773347090489),(32,71952680103365296570738298463738650638),(34,91284893901607603404111910),(35,8966153550553824026798),(39,2515266397298923014271456770277404),(41,3579082729297818148881),(44,133605092581515),(45,138550948528144),(48,138555110080632),(57,828762946549137542),(60,1116998270905163831),(61,100615380738087),(62,15302221962),(70,56831271426894235268499945912483201058),(71,282270278373146871828672757766),(72,34457485285851971472023562),(74,133053390233658),(81,133053390676114),(87,2064570),(103,1080966175620202523),(108,792372905794208187097280798734),(109,139104396017887),(111,4612231005115496538168),(112,100061396852759),(113,5132063716900357924478999023468656),(131,25942769225122153660684405521167855167062856146970),(132,2776766758101789974109369497948148811594129439),(133,819738700904062999),(137,31133086873863885886242833),(142,96723363809133160428929071),(146,15302000656),(147,80273610948643),(152,91819019944070),(153,94018043199622),(154,98416089710726),(155,124804368777350),(157,309519165554813896897805541390),(158,14905419600110310195234),(159,23757471843),(163,2398328957552807895062),(166,10846928735012546469894),(171,100067236438150),(172,16912220219),(173,126455515504774),(179,138555110088882),(182,1342104577746755594),(183,133051108532248),(187,139104932995265),(192,91280836198947207556489230),(193,1445724206372880413),(194,9298253493974353764530),(201,1288077325338140697),(223,138554706690072),(230,11289920815357093109778),(235,102266796662930),(236,133053122240658),(237,136355885498580),(241,4612122915974116999197),(247,16912957536),(251,15302320278),(274,582583352616985332079934690775999503859726),(279,188022327369750),(288,15973564586),(304,292766414593712159),(317,41209232165417225876896027753264308255),(322,5111756537916491486278637495001175),(332,125356943564954),(341,53332153016342),(344,12027736550504451858438),(347,8781690634857973473415),(349,8781690634858845749382),(350,8486502191235264069766),(351,3209985700644520189966),(352,71281879755113446050935068599582433294),(357,139104396001450),(360,1094502817858248858),(361,133605092892873),(363,76473524293743485524508817),(364,134156727894231),(366,181424519471114),(374,16711614599),(375,500916249596007452038377671161135122415682),(376,963870386016215063),(379,1135039063466459306),(397,1867947),(399,36574175493945280184918033),(406,13208332681419566800943),(408,76473524235187892665254042),(423,133605831155925),(425,9039904513996642492566),(452,1121521666105204940),(453,1026940026482163865),(457,1121521666105114777),(459,136904567341208),(484,125359158263965),(489,1139536064882999453),(492,36271648796553706417479720),(499,16242229475),(501,136355885326525),(515,4169401060402902851606),(516,4827785482278861670450123736801302),(517,9150666055327894225062),(523,206716307021912),(524,2434149150677748454006948261855266),(525,2434166482744992868098160277864488),(529,1504264404458881038),(530,74962293209726508034818248),(531,9298276032309361516649),(533,1139547611231699126),(546,1080963972637270070),(547,29319845686888028321480733),(548,16241541245),(549,79172421288017),(551,132507124736170),(554,138554573168844),(562,8781492448434473541767),(564,508966138500882520),(569,73451135912666031086510254),(570,132507124932801),(577,93696068076206599713513494),(578,15237528576022754820183),(583,1121529912039489715),(584,8194885798074592952549515871928349),(591,13872496542212319518776),(592,1139547061072363632),(594,13724936101522781667380),(598,138555110105300),(599,623997044361412295409798979800),(600,133605092835482),(604,1693488165703065656),(609,1139544861445783740),(615,224308694499386),(617,309521583996816496009782427728),(623,125356876316829),(624,1288108114348269599),(636,1585333595798208599),(637,14647012050793696149510),(638,14315123789751604543522),(639,2312442300355490579888528234397714),(640,14942159955973048975366),(641,15089733908562725388294),(642,15089887040847405711394),(643,34155991790804699544371238),(644,1445717610041311280),(645,3514655),(646,3547439),(647,4464580488031405129753),(648,96),(649,3514649),(650,3547417),(651,163425615864559321056148537350),(652,15369650290),(653,3416349),(654,3023135),(658,1116998272918749241),(659,3547423),(660,14499591230488700059682),(661,14794739135668052885538),(662,14499591248083033849922),(663,217711624732730),(664,1139547611231617208),(666,3186987),(667,133605160050886),(668,193528878342224),(669,1400645325454360590),(670,3481903),(672,34155991687194967395319822),(673,3186995),(674,76473265800571343117942840),(675,1819518576525467666),(676,3055923),(677,1589801458478759958),(678,3247018808625449869326),(679,100954161410866409458188302),(681,3547447),(684,106394770402078996147478615),(685,80273610948675),(687,131951059804241),(691,3547457),(692,3187043),(693,2028448957264014187361744988487686),(694,219910647988282),(695,14647165200672710262850),(696,3285347),(697,14942313105852063088706),(698,15052993570294320398402),(700,826974172487537723501651214402),(702,16175087821),(703,3023183),(705,360328654200455182),(706,3514703),(710,3383639),(711,3449175),(713,3514711),(715,307039356319737415769300418588),(716,3318109),(717,80273610948709),(721,508963939007823920),(722,80273610948638),(724,1035908187906162790),(725,1089951383434608754),(728,3383655),(729,2941263),(730,3481959),(735,139104395952245),(736,102816082608270),(737,2271889873848535090615370251567138),(738,1080944184179867760),(740,3088753),(741,11807055738833969094712),(742,702641815480746012),(743,106115288473654),(746,8006855301971831169081),(747,16711983320),(748,1116972981198831736),(750,4464634536726975152184),(751,3449191),(754,16980123835),(756,299616552525258930575983132742),(757,1867955),(758,1441187618846343197),(759,12215279670),(760,1035943925054292115),(761,3383631),(766,238048629981232),(767,8855301942176215605295),(783,684627416971264024),(790,1245208),(813,4464634531228745654297),(828,1425454),(830,819735405792378934),(832,837749804301860922),(834,864771402066083904),(837,1753174),(839,80273610948704),(841,1950089428668399638),(842,125903880405126),(844,1504242962169978911),(846,1135043461848514738),(848,333304857412976654),(850,16175128798),(852,2064508),(854,1504264404458881094),(856,105557411618831),(858,3247018815222519611406),(878,963872585039691799),(937,783705507583754289),(938,125359158403281),(939,2941249),(940,1445712111812001830),(941,3383583),(942,2629919),(943,1117019159009239136),(944,1445681871819456550),(945,1117024659184681049),(946,2941215),(947,157784281120816),(948,102816283074587),(949,3449209),(950,36574175471422335386845231),(951,4464634540573453680696),(952,1292599621294161976),(953,133606233923782),(954,117657945710681),(955,3383599),(956,36574175471427284195803161),(957,4464634536726706651192),(958,13872496542763753201752),(959,2892063),(962,8486502191785355919560),(963,100617260548153),(964,1982578),(967,828762948495417479),(968,1441214007528063023),(970,68916963040788673358667911),(971,124523824041332732282282032),(972,1094477525801844870),(973,999917328803635350),(974,166578092195854),(975,1288059732078305294),(976,139104396050640),(977,9187564043226314105007),(979,1139543212849643722),(980,2398346971950243561486),(981,64684283546847403920375894),(982,3514721),(983,2892097),(985,3481935),(986,31133049948863736691679246),(987,3449143),(988,3579082725447916797974),(989,139104530301141),(990,1134987379708313724),(992,3579082729848245289008),(993,1445681871819423758),(994,3383607),(995,4464634531777360658488),(996,2398346976349900914710),(997,2398324453952576495638),(998,1544765462205054998),(999,1292563883072208918),(1000,16980418780),(1001,2810143),(1002,3247018808625449877526),(1003,3088727),(1004,2547999),(1005,8486326530506415587462),(1006,1292563332980850710),(1007,2810191),(1010,139103523545288),(1011,1117010367546597430),(1012,2892119),(1014,106115557187708),(1015,12349497464),(1016,16980082875),(1017,16980418748),(1019,15839559903),(1020,16309330098),(1021,1139516821147631770),(1022,103366643826827),(1023,999917878961684627),(1024,824241204979908742),(1025,1071959527463968934),(1026,1139547611231699122),(1027,133606502359210),(1028,2398346971951317434382),(1029,2892111),(1030,544988887064846350),(1031,9298280537558256320614),(1032,864753254150823951),(1033,2744607),(1034,783706608773414958),(1035,869297544366366874),(1036,1044962120432017583),(1038,1134992872366907451),(1039,8486340029205837258813),(1041,13208413754460270542886),(1042,2398328957551734079502),(1043,16309330130),(1044,1771099121151404851214),(1045,614091105974070521880817033383),(1046,1035930179346415643),(1047,16711983288),(1048,842274297670213779),(1049,3481969),(1053,2028404384168011861222355525255174),(1054,13872496542762679066649),(1055,2398346971951317467150),(1056,138548129259536),(1057,13872496542762075086873),(1058,13208332681418425950255),(1059,139104395591761),(1060,13872496541113814548536),(1062,139104597450972),(1063,864757652734271518),(1064,9335079444071958790344),(1065,999917328333758611),(1066,136355885498585),(1067,6862837375893399617562),(1068,999920077649698963),(1069,1103514963975757970),(1071,1085497268072161425),(1073,1139544860908855483),(1074,1099011913835569335),(1075,123314123386407213708361757),(1076,123617277192009961460531234),(1077,999917328870465671),(1078,68916963067816319242567830),(1079,7084297404314104045593),(1080,13872496542762007986201),(1081,9335174029561080512725),(1082,122059885076619),(1083,86447494081193440946348063),(1084,18438295717155610424459286),(1085,1094477526070509718),(1086,1094477526070542490),(1087,1139543212178481356),(1088,4169432588351825379376),(1089,1099011914909311159),(1090,1094496769738989718),(1091,139103120760986),(1092,9298239962829606625341),(1093,1585320401323089945),(1094,999917328870744214),(1095,1089951383434608765),(1096,596759038729620380977033912376),(1097,1080982122229792827),(1098,3247018815222519644182),(1099,157786428899416),(1100,122059885224090),(1101,1288077324264357913),(1102,1094498968359362743),(1103,1085497268072161446),(1104,134156727935186),(1105,2066283061724846407694),(1106,1441220604597829661),(1107,12953542780),(1108,9187564047074940551344),(1110,188572754444368),(1111,3579064714900986707990),(1112,869298094457725081),(1113,1085498363892015185),(1114,7626978365444732941555844298317849),(1115,157786428866640),(1116,3579064711049407315982),(1117,436897544447148049),(1118,1288061931101593622),(1119,3579060201952221806617),(1120,139104194674893),(1121,130857051701387),(1122,436897547735875654),(1123,102815746965565),(1124,1292563883072307222),(1125,3579064711049407315990),(1126,1657386792527921249),(1127,3247018808627060531226),(1128,1094477526070411403),(1129,193522167455817),(1130,869297544769020057),(1131,8781496958631842013354),(1134,125356675096722),(1136,999917878962176135),(1137,1121530462130856089),(1138,109413756493959),(1139,4169401060404111015983),(1141,193521630584924),(1142,1035929081647349934),(1143,1288077325875011610),(1144,13208413754460270772294),(1145,3579082729849721864214),(1146,1892574),(1147,8966189604093008986312),(1148,8781695141208057888968),(1149,74962367014717751138255046),(1150,1135040156803350662),(1152,122056126210131),(1153,9335174031210750705864),(1155,122060556353741),(1156,9298276039463033012434),(1157,4464634540575601393744),(1158,1974494),(1159,436899746759131150),(1160,436899746356125713),(1161,360326455177199633),(1162,436897547735842830),(1163,8818566106408933826770),(1164,999914579554689163),(1165,3579060207452397232153),(1166,11437373169657520209951),(1167,941305654340567110),(1168,1076485120411271378),(1169,139104396050608),(1170,12322934004627232448586),(1171,125358554308808),(1172,508947441903681553),(1174,4464634531777360658457),(1175,157232243359761),(1176,101167352135815),(1177,1139540462862344379),(1178,3247018815222519644185),(1179,8523395679382683443335),(1181,999917878962077719),(1182,1523770),(1183,8781492448984833540251),(1184,1139516821147631786),(1185,931027632943218496799532130360),(1186,103674724075314193145274424),(1188,9335174027361922941128),(1189,122060555313227),(1190,102816082411559),(1191,106115489857585),(1192,999917328870269063),(1193,130857185968303),(1194,931039717331005828323848421448),(1195,235852828254300),(1196,8892402627248079315142),(1197,1094507216106086601),(1198,1085498367919333575),(1200,8892402627796627103889),(1203,183624683593798),(1204,1012735900393173226457181380626),(1205,103375628089503363965288518),(1206,139103389196475),(1207,1085473625417711761),(1208,1139543761531543739),(1209,193521630584920),(1211,1974487),(1213,3579082729848245289016),(1214,8966117537701804040345),(1215,122060556165259),(1216,120960373448843),(1217,826968127563246703680042491922),(1218,12618099930801560543254),(1219,1071983720075436198),(1220,139104395952316),(1221,1585335794821431325),(1222,999917328870719511),(1223,8523395679932774531207),(1224,8929066404872709161106),(1225,8191327264457543041159),(1226,9335137990867450216649),(1227,1094477525197996179),(1228,133605092442251),(1230,103366643654795),(1231,1540287703315832914),(1232,30),(1233,1094477526137757862),(1234,1585335794821365789),(1235,175934276116540),(1236,138554573168861),(1237,1139543210836107409),(1238,8781695141208057626798),(1239,8929061901822569136274),(1240,9335119975917305544858),(1241,8523395679932774801543),(1243,224305472954378),(1244,1441220604597854264),(1245,1094496770006950035),(1246,1139540462862344349),(1247,1892567),(1248,102265051635847),(1249,1949911),(1250,76473598085223930349969590),(1251,133056746307754),(1253,116009685147786),(1254,842273746773524627),(1255,133605830836371),(1256,1288059732078313497),(1257,9335174031210213744855),(1258,8412715207792929251482),(1259,1094478076094898330),(1260,1288077325875011598),(1261,1026942225639629000),(1262,1071983718196101225),(1263,133603213631627),(1264,8966117537701804040339),(1265,1094496768799236243),(1266,1490998),(1267,1585333595798167632),(1270,103366643630219),(1271,102816284008602),(1272,102266796220470),(1273,1071953480082661515),(1274,4464548965583463874585),(1275,1445681871819456526),(1276,123615100291544634567647238),(1277,117269494144196338226946082),(1278,8781672607813335302286),(1279,122105197422654854925770786),(1280,1094478076094660755),(1281,103366643761309),(1282,103366643802266),(1283,125356876382362),(1284,133606166700245),(1285,122060556288147),(1286,508960090112999438),(1287,9335079444071958773914),(1289,8191327264457341853834),(1290,114912589840528),(1291,8412715216039937900698),(1292,98416425255046),(1293,8966135551548611543186),(1294,8486502191231237513350),(1295,133605831139506),(1296,16616688737389691836617105506075492358),(1297,1040432681274695830),(1298,8781438389294415822982),(1299,71939609680754869359984774),(1300,11142297321521979711502),(1301,8781690629910171271334),(1302,8523422700980582056135),(1303,599232499111764944048062873734),(1304,15369437304),(1305,11031603344631304355874),(1306,1445686270402904102),(1307,1017935575335125146),(1308,8523422700980447428758),(1309,599230082293228958457462407307),(1310,1089992620221554834),(1311,1035927976296177703),(1313,9664061455),(1314,1504258906229702670),(1315,1657386792259166225),(1317,1572928),(1318,1826902),(1319,1094505566838505638),(1320,1035945574924869696),(1321,1094505566905884838),(1322,16617053857906804223007045228454862882),(1323,184174707933264),(1324,1134986279256858705),(1325,73450730043779953600913542),(1326,193520556769297),(1327,127558852591782),(1330,1071980969685639343),(1331,1071983720276967638),(1333,67103352950441142543122578),(1334,9298023807093816131738),(1336,1139540463399272636),(1337,122060555919499),(1338,13577348635934797389872),(1339,3247018815225808371782),(1341,1139516821147680944),(1343,132506990543024),(1344,132506990485680),(1345,914332989407846546),(1346,139104597450940),(1347,1085492868750647441),(1348,999920077649698973),(1349,133606166700233),(1352,16912957470),(1354,702640713217220636),(1355,136349643120727),(1356,1612345848116207654),(1357,684613670324084766),(1358,136353804386393),(1359,8597218688323234226386),(1360,1818799),(1361,132507124932784),(1362,1135033558256771143),(1363,193519952723998),(1364,69518842685763405895426071),(1365,1071986468854382766),(1366,130857185960078),(1367,2031736),(1368,12987624852548561412188),(1369,819740354534367366),(1370,846779546229465235),(1371,9298276039463032807607),(1373,227),(1374,125355533877382),(1375,1094496769738989703),(1376,123615100178952994481725446),(1377,999920077112828061),(1378,1292558934397468686),(1379,1085463728873414798),(1380,1734183115005848895502),(1382,1094478076094898346),(1383,842274297670353043),(1384,1094477526137757831),(1385,125356675096726),(1386,1026921882392518791),(1387,1117012018828206232),(1388,8781474434036232470663),(1389,124258371362986),(1390,648580472037040158),(1392,968375087236792467),(1393,1040432681274720431),(1394,1022438075786420378),(1396,11437499272096421175318),(1398,1139544861982597307),(1400,1884262),(1402,31131869213123432016953358),(1403,9150620988537844391975),(1404,1094500068206264470),(1405,12322888959833321889823),(1406,11437373169657520111647),(1408,6442835983),(1409,157233317142554),(1410,1441214007528095791),(1411,1396207697397170198),(1412,216198623187427350),(1413,157233317142550),(1414,16241131579),(1415,2398328957001978265617),(1416,122408351372412926619615298),(1417,1441218405574606873),(1418,123315045737123898500644930),(1420,1094496770007195795),(1421,7895909072372517560347),(1422,16175055023),(1424,76473450493255292292931760),(1425,1860019085119840278),(1428,133055268962363),(1430,133055269781590),(1433,1288061931101593617),(1434,4464621029226963206169),(1436,3579082725447916797969),(1437,138552827920470),(1438,13724936101522781741108),(1440,122406174417886809864421391),(1441,116010960470195),(1442,139104395854000),(1443,963870386016665623),(1444,1292559484488859662),(1445,8966189603542111928454),(1449,1441218405574606903),(1451,6715317470896962609180),(1454,6308998163283954548750),(1456,3579064711049407283214),(1458,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc2088349096d 0xf7c186830f08f6 0x1042d385e307b6 0x13cc103821d13fe) (w 0x674038880d06f2 0x12f445983de81a3 0x15842b2876b0f5a 0x19e2068c0d104fa)) (q (w 0x133407140dd84c2 0x67426587510e72 0x19e40d486150356 0x165a071c93d01ba) (w 0xf6a078c30f0692 0x1dac2ce84bb167a 0x8e408b85210eb6 0x1cec29585d3099a))) (q (q (w 0x45a07ac3790d4e 0x13b411c849b0ee2 0x96c13c80f5079e 0xde412a827b04ae) (w 0x3d603881a5033e 0x1cec38580d10e95 0x6741bc84f30d4e 0xabc4aa40d18356)) (q (w 0xf141a0834906c2 0xf7c1ed830f10ce 0x16ec2ca85a70bc6 0x14a428285990082) (w 0xde4103821d13fe 0x20340d2819f0356 0x3c41ed404180e2 0x15943d682c107be)))) (q (q (q (w 0xde4020827d0f8e 0x1a7a020c071101a 0x1a442fd869b05ae 0x211c46240f189e6) (w 0x43614782910e0a 0xfb439788471215 0x3c4086804107e2 0x3d426684cb01a2)) (q (w 0x3740ce81ab0352 0xf449e80e306f2 0x19e4009868b0042 0x4ac09481908027) (w 0x4e1eb80128043 0x148c0e3853d0301 0xf605c89d91146 0x7d2009c0130a21))) (q (q (w 0x4c4d040418a76 0x34617f80808027 0x2362f9858d0119 0x12f206ec1491531) (w 0x27ea071c21306f2 0xb5453840f18ad2 0x3d64918b45089a 0x1952086c5fd0b71)) (q (w 0x442e6410f96ae 0x19ca09cc00f0016 0x442e2415d899a 0xd820c0c00f0016) (w 0x171c2c6808d0682 0xc4c209801d08e2 0x2aaa00ec2af06f2 0x2d0c24a418989e6))))) (q (q (q (q (w 0x4c52541a98926 0x6be1d582528027 0x1b4a0d8c4cb0da5 0x291433741ed899a) (w 0x9160758116846b 0x13cc205800b02ad 0x45c11a866682af 0x169c2ce85270be6)) (q (w 0x45c56e8670846b 0x95e2868527031e 0x23720b3c5eb02cd 0x4844b7425b8022) (w 0x98e038866084bf 0x19a2133c3c3080d 0x9b608f86491666 0x9e62268abb0311))) (q (q (w 0x1d3c3da84730e89 0xc5426584cd0da2 0x9ee0ce86791082 0x2ba150c3c300a5) (w 0x13342d542a384f2 0x4400781a90583 0x6241fb84e30016 0xa240d4cabb127a)) (q (w 0xfdc18d42d58026 0x2aec0c482f705af 0x2e413342eb89e6 0xb5415182ea84cf) (w 0xbae08f827285ab 0x190437382a10cc1 0x9ec150c6bb0c06 0x48433c8a430d16)))) (q (q (q (w 0xa1c1eb8013023e 0x4c16a827905d6 0x4c0d4828684f7 0x70e09081c28353) (w 0xb5413d81a90026 0xde41ec84708353 0x232c48988330286 0xef41e085231612)) (q (w 0x21dc05c805301d6 0x2104368874b0cae 0x2684150855f0996 0xa1c0ce83d70d16) (w 0x47c13d81a904e6 0x4c33c82d50242 0x1b6413c815880a7 0x297c208846c82b3))) (q (q (w 0xaa421e87210886 0xb6c0b581410292 0x24a40c6818f1226 0x56439187530896) (w 0x3ac29188330a7a 0x1924304866904da 0x290c02986c30db2 0x13cc16a811f0242)) (q (w 0x1d3a029c0130cf2 0x1b9a08fc4cd0996 0x24f204ac11f012a 0x1474238411f899a) (w 0xf5c283868a82b3 0x171416d81490826 0x3c0ab84410b52 0xfdc18d800b0022)))))) (q (q (q (q (q (w 0x2aec55785111556 0x8b415184f313ca 0x14e009867900a6 0x17ac22083ab140d) (w 0x6f45518abb0636 0xc526415789e6 0x6a62f284f3051a 0x1fb40b380110891)) (q (w 0xc3454167845a 0x59c1eb84f30516 0x13cc55185e50352 0x1aa41e1810882cf) (w 0x17ac288868b0272 0x23540ab84f31342 0x4261eb8177105e 0x9ac22687f30fed))) (q (q (w 0x156209cc01300a6 0xf5c34589d90efe 0x4e44d089e50a22 0x55c52188d50212) (w 0x426009867900a6 0x26841eb803d0d15 0x42410382830b9e 0x55c0b3819d1486)) (q (w 0xf602980130cf2 0x1a2c39882670c99 0x1aa417b83d70636 0x26844f28abb0a22) (w 0xa1a084c4f304d6 0x235408482890386 0xf402980130cf2 0x42613481088273)))) (q (q (q (w 0x1a2c39883790275 0xbdc03883d70636 0x2abc55d85111342 0x8b427985e5114e) (w 0x4ec142894e8277 0x179428883d70d16 0x19e409c810909e6 0xf601e80530026)) (q (w 0x2aec0c483f704b5 0x4c01e822700a7 0x4e658d86d68213 0x23e421d824311d9) (w 0xa7c1fa83f71386 0x4ee279825b1576 0x50440a8b090b49 0x7fc49887fd014a))) (q (q (w 0x1fcc00141578402 0x55c27985eb0d16 0xa24143819d1386 0x13cc08488310276) (w 0xe009803d044e 0x602009c7f304b5 0x11342a2403d8e62 0xc4c45b4109955e)) (q (w 0x3ac45c413b8326 0x18c431180710626 0x9ac02941578c32 0x1cfa0b3c013030e) (w 0x4ec2a68177855e 0x8d41ef418180e2 0xf20c4c0710626 0x1a2c316813b04f2))))) (q (q (q (q (w 0x61c0018a9d04d6 0x1cfc24d88a08353 0xca415788710e8e 0x24d445f876b099a) (w 0x1d2437080cf0a42 0xc0ab813b0326 0x81c3f88109030e 0x6a40c38003153a)) (q (w 0xf5c34581670452 0x55e0ae86608213 0xf2084c1091341 0x2a74345862d0276) (w 0x13bc22681870006 0x1b9209dc26f079e 0xf5c09d415d870e 0x4a09dc1090452))) (q (q (w 0x2684084813b04de 0x183409240139496 0x49620986f28213 0x4ee31b83870ea1) (w 0x19da0aec15d0c45 0x188a0b3c6370326 0x59c26586610326 0x19520d4c5a70a4e)) (q (w 0xdec52e41c38786 0x188c26686328487 0x6f60de803c84cf 0x14a0e1c1c30ea1) (w 0x132439a4053830e 0x1aa455d83f91106 0x1e22029c05304b6 0x2aec55b826d8992)))) (q (q (q (w 0x14c11480af0d52 0x9ce11f819080a7 0x1d8a0b3c1670e35 0x9e61ed83dd0626) (w 0x292a13dc1b10df5 0x2d82009c01300a6 0x2012029ca430abe 0x2272142cabb0bd6)) (q (w 0x17c404b89970866 0x4c47a4287819a 0xabc2a6428984ee 0xa2448681808517) (w 0xa8613b801306f6 0x2aaa0c0c37b0301 0xf9c151c457089a 0x1c414542d58d4a))) (q (q (w 0x9dc009890c8517 0xccc41385ea85d7 0xdc401a82bc85ff 0x1dfc13c43218406) (w 0xebc07283b9022a 0xd3c4844279876e 0x12b41ad83ae8647 0xcee34e84970862)) (q (w 0xe641e48921069d 0xdb415e89c1056a 0xcec0fc8af906e2 0xccc41384f511ea) (w 0x23b417f8b3a8677 0x9dc00982a111ea 0x8a419d42ff830e 0x9dc00982ff1676))))))) (q (q (q (q (q (q (w 0x11a17fc2a101a6 0x6160e8818511ea 0x9dc009818705fe 0x574265813a85ff) (w 0x9b613686a882bb 0xcee3a584c90e8d 0x28ba19ec0711419 0xd1e2f889af006a)) (q (w 0x1c41acc31316c1 0x1aa21ccc71506bf 0xbfc13643a98992 0xed6189833a85ff) (w 0xeee2f5800b0fb5 0x2af21e0c3330641 0x28621e2c00f0016 0x23b413c83b100ae))) (q (q (w 0x32405282850666 0xf6c1ecc3b90fa2 0xe64585875b0b3a 0x29413b8013030e) (w 0x287c218827887c7 0x29406983990666 0x34c1f1822903f2 0x4c27a82eb0542)) (q (w 0xe6614482ff04ee 0x9dc00983c10d15 0xfc644986e087c7 0xe6414482a107c5) (w 0xdb456b837087c7 0x1c5459a8718881f 0x209c1dd441d8e26 0xe640c383bb8666)))) (q (q (q (w 0xf8c1038229083a 0xa8615082eb0512 0x1d8c54e83d9080d 0x9dc00981870a62) (w 0x2aba1ccc0a506e6 0x2a721ccc3990452 0xf661b985310782 0xf6411483bb1539)) (q (w 0xe1c1448399030e 0x34c13b80130542 0x23b2069c2eb05fe 0xa860c380c70146) (w 0x80419085f10145 0x61c13b80130542 0xa8608f87888147 0xd4c0ed40d381a6))) (q (q (w 0xee44bf41db90aa 0xbfc2f280d28643 0x12142ce40d39342 0x18da17fc31307be) (w 0x1d121a9c6230996 0x1c2c3a58751003a 0x18b200ec4cb0d4e 0x2bc069826f1162)) (q (w 0xe66069862c84df 0xaa438c83730a6d 0x16741848a4507be 0x45c291875b0f66) (w 0x23d43a180710626 0x1b9432a80eb0e92 0x9bc518890d050a 0x9dc0098399044e))))) (q (q (q (q (w 0xde452b43bb815e 0xf7c18981bc87b3 0x1d6c090859d051a 0x9ca029cb0b00a6) (w 0xf7c2d382350a1a 0xc4c39885ea837b 0x8041018141037a 0x89c0388053014a)) (q (w 0x14e14482eb0732 0x23ac291883305dd 0xc4c0388235022e 0x1c5437e870f0e26) (w 0xdfc1c183790272 0xeec13784d100a6 0x14e057828905d6 0x4e611380c50781))) (q (q (w 0x1b5c18983d91489 0x14c37082630dbe 0xe6413b80130272 0x14e14482eb0776) (w 0x9dc009818705a9 0x6f61898a448273 0x9ce3a3874100e2 0x1b8436f82630379)) (q (w 0x802139c273099a 0x149c58580a50fde 0x9cc596428d844e 0x4e4144828d0b0e) (w 0x28c057839900a6 0xa241cc8053044e 0xe6411380a28273 0x622051c0530512)))) (q (q (q (w 0x194c38b80eb06f2 0x9ca0c4c4cd0e8e 0x1b5c189837914ae 0x9bc05181890dc2) (w 0x4e405782d50512 0x61c13b801300a6 0x6140b740539342 0x9dc00981870c6e)) (q (w 0x11a009c05301a6 0x4c1138289030e 0x28f443a401380a6 0x4c136404792fe) (w 0x28e51b84548027 0x1e740c64139887e 0x626264871a830b 0x5ac07280710309))) (q (q (w 0x6742f58941049a 0x14c13587f314f6 0x89c31640138026 0x4e4d080d30026) (w 0x14e52c83c31529 0x2afc2078917069d 0xf5c55f40d38666 0x9b60c385fe84d7)) (q (w 0x42a137c3f505a1 0x117447b410b83d6 0x9de04c8ab484e7 0x1062023c00d008d) (w 0x117c232428987da 0x11e0238094851b 0xaf2168c3151489 0x2912069c33301a6)))))) (q (q (q (q (q (w 0x205a16ac4710afe 0xabc33742eb81f2 0xd3e15786de85df 0x180a1bfc4cd0db1) (w 0x13343114383899a 0xeee05588bc8733 0x280a1e0c7b31489 0x8bc37e43d984d2)) (q (w 0x4409882ba845f 0x1442008c00b001e 0x17243be42bb8026 0x73c09a43e394ea) (w 0x1b5c1bc86d88833 0x107e5508678883b 0x117c21d442f8576 0x1eb408c8aa68867))) (q (q (w 0x10ee2f185e10a4e 0x1d42224c4c90e95 0xaa449d44538992 0x11b609d872888cb) (w 0x19e2239c333075d 0x2c3436c42bb8576 0x2abc1bc8510890b 0x133436f44a38d16)) (q (w 0x1c541bc8722895b 0x133437244b78e92 0x107226ec74d098b 0x121426e83791652) (w 0x138e20e86e4890b 0x9e2276c1cf15c1 0x266227bc33305c2 0xd5c207450781ee)))) (q (q (q (w 0x27840e980c7092e 0x31c3ff440f866e 0x14ae110876c8a3b 0x16a434285c50c3e) (w 0x1a14110861e8a63 0x1516023888e8a77 0x2a7433c80470a61 0x101c3394047885e)) (q (w 0x169c29381670992 0x26c42c83b907b6 0x64204dc33b014a 0x25ca0b3c18b1022) (w 0x158e29f85578f5a 0x26c0fe814102ce 0xcec07d825302d6 0x11c33c81cf085e))) (q (q (w 0x49425e4047953a 0x167c2b3876b0f22 0xed404dc3df0b4e 0x11c10386790676) (w 0x11e54e842f012a 0x1ef2092c2e11475 0xcee09281fd8a8a 0x7f619d80fd03f9)) (q (w 0xcee0e780fb13dd 0x11e04a804703fa 0xa1c0fec15b10f5 0x11e02384f508be) (w 0x19e401381a912e5 0x2a8454e80470d16 0x5d405189c6808f 0x28e1f380fd05c2))))) (q (q (q (q (w 0x6a60e780c70fb5 0xa1e33c80a30a61 0xa1c1c3816f0275 0x2a84023842f0352) (w 0x5be4ef85308277 0x5bc1c389df0c3d 0x13d422f840f0cf2 0x4ee023842f0276)) (q (w 0x186c331881d13e9 0x9e407b83b90cc2 0xb8405284b1075e 0xccc207853101a6) (w 0x11c04a842f1386 0x574550813b0cf2 0x56c4e640478276 0x28c47e40d3817a))) (q (q (w 0x28e550804701a6 0x4ee26b84d50f81 0x34c4ef8137156d 0x11c05184f508be) (w 0xaf20adc0950147 0x13643e0415d8666 0x4ec36f83e309b6 0x74345413b8996)) (q (w 0x5be37380c5003b 0x5bc0ae847d0039 0x6ac23e813b0dce 0x56c217867904f6) (w 0x9c55080a3008e 0x25f4345401d8146 0x56c00e837306f2 0xc84203401d808e)))) (q (q (q (w 0x1a1405286630cf2 0x31c0c086ea804f 0x19e43128663004e 0xb844d889c6804f) (w 0x1a140fe817512fe 0x11e34280fd004e 0x11c0d482ff0dd5 0x104c01381fd0dee)) (q (w 0x9e31283870de6 0x1bc4069800f0d09 0x9e00e842f004e 0x1c43cb875b0231) (w 0x186c023c1ab0626 0x2943b682210147 0x4ec023866e8277 0x6ac19087c08277))) (q (q (w 0x56c12a89ec82b7 0x15920adc0270cf2 0x95413f815d8aae 0x14c40e7824d02df) (w 0x9c0d5842f02b6 0x3ec29841818cf2 0x19e4217818101fa 0x2941c380a28303)) (q (w 0xc242f987968147 0x6ac30d831300e2 0x2a741b782a9070e 0x19e40c080a306e6) (w 0x95441f4181804e 0x9e6129824d02d6 0x496468800d0249 0x93c12681cf0265)))))))) (q (q (q (q (q (q (q (w 0x6ac0ad816f049b 0x3f40adc679004e 0xf6c1a4857282df 0x15742ce877d0922) (w 0x1d6c18c831d0ed6 0x9ee08a88cb0a42 0x173413d80a51001 0x166c093855b0b4a)) (q (w 0x5bc07d80f90b52 0x19e4013815b01ca 0x3140238666824f 0xb844e34047814a) (w 0x7f40ba800f07ee 0x6040138679008e 0x1eaa013c12706f2 0x1c4418d4047818a))) (q (q (w 0x20040e781a904a6 0xde40c08027008e 0x3ec4004027824e 0xde401380fd008e) (w 0x3a013c181024e 0xec2093c0270e62 0x56e4fa83b90be2 0x18c20b7c76104fd)) (q (w 0x93412a815b01a6 0x10bc37a81270b8a 0x3ec2e240d3804e 0x9e01380d301fa) (w 0x198c1c386b106b1 0x4ea069c0a50c4a 0x19e421780d30146 0xee447940a3814a)))) (q (q (q (w 0x34e1db83b30652 0x314345837905c2 0x2202051c0a50146 0x49e20981ab0626) (w 0x190c18980eb0469 0xee41e786b107b6 0x1bdc1708af90766 0x4ee33186f1099a)) (q (w 0x1a2c57c84cd0ded 0x1bc4369813b06f2 0xecc1dc85a28277 0x19e40d5841305c2) (w 0xf3c40f87c082b7 0xb6c19e41818772 0x6ac0c083b3046b 0xccc266874084f7))) (q (q (w 0xdcc1bc868b06da 0x56c36f866f04f6 0x7421780a30276 0x1ffa051c0270cf2) (w 0xe1c3458625018a 0x1bda09dc37306f2 0xb6c26683b70672 0x19e409d86b1141a)) (q (w 0x9c21786850da6 0x49c33c413b8146 0x11c57c82a082b7 0x1a2c28e861f0d2a) (w 0x56c1b98379070e 0xde44f0868a82b7 0xce41d8818106e6 0x1b7c2d484cd0e82))))) (q (q (q (q (w 0x28c013801d02b6 0x28e33c813b0356 0x2d042aa80a70445 0x149c09e8529022e) (w 0x169c0f281a70346 0x242c04d88811196 0x1bbc374831307be 0x26e37984130d06)) (q (w 0xe1c345897d0c49 0x198c04d837306f2 0x19e40f584cd0dee 0x1a2a04dc6d301ca) (w 0x4ee1b9837906da 0x19e401381270135 0x2c0a09ec0a3085e 0x56e13f855d0eb6))) (q (q (w 0x39409e866f103e 0x9c04d80f70356 0x4f6051842f0cf2 0x31430d84f704cd) (w 0xccc1a341e5814a 0x1a2c0f2836d06de 0x4f41b98379070e 0x8d4337413d804e)) (q (w 0x49c2d481811416 0x187a093c6790356 0x1a02023c097008e 0x4ec04f83330582) (w 0xde41c3868b008e 0x28c04d813d024e 0x11e217801d004e 0x26e2ce858d133d)))) (q (q (q (w 0x12dc19483b907b6 0x12c41db83b30d16 0x1b84266874705c2 0x28e023873f004e) (w 0xf6c18783bd14a9 0x1c1434d815b07be 0x1d6c2ce82590e5e 0xaf2093c071022e)) (q (w 0x49c25b81e507e2 0x9f458988d3043a 0x45c3ad855d0b3a 0x19c4328825900e2) (w 0x19e405180e501ee 0x11c370842f0dea 0x2be434540a3804e 0x18c435080bd055e))) (q (q (w 0x19c406789f500e2 0xee41e7865104b2 0xce41db83b105b6 0x10bc37a84cd0e8e) (w 0x2f62e286e10e62 0x126c12c87870f8d 0x1d1c07984970ca2 0x25c04f813b099a)) (q (w 0x28c2e280bd013a 0x10bc37a8679003a 0x11c39f80270dc2 0x117c0b988c2803b) (w 0x76550801c804f 0x11e0b881cf04a5 0x1d62051c3cf0761 0xf3c32a40bd855e)))))) (q (q (q (q (q (w 0x4ee0e989ce824f 0x185435c845f13e5 0x111c0ce81b50356 0xee41e786550626) (w 0x132c17087510766 0x49637c81250dca 0x24942818967136d 0x1eb403582af11d6)) (q (w 0x52c2ae85650be6 0x6ac13c816f04fe 0x1d0c38486a30d72 0x5ac2ec80850e32) (w 0x73c12a804704a6 0x1be409285d9049a 0x4f600e8749085e 0xb6c475880b1249))) (q (q (w 0xce41d883b70772 0x4942ec813d09ba 0x743a187490e32 0x2a8435c4125885e) (w 0x169c2b3827f0356 0x9544bf83b911d6 0x266426e413d93da 0x11c0d4413d827a)) (q (w 0x52c57c84dc8297 0x49409e85d9018e 0x7437c87490e72 0x3f42ec4125885e) (w 0x4f6092801d01f6 0x1c452285850449 0x434202414b8356 0x65c1f08141033a)))) (q (q (q (w 0x1ae422f8adb0336 0xc4c157891b0296 0x1cdc35181eb0e32 0x31427b410d8e86) (w 0xebc14d886d014a 0x964086833310a2 0x15407b86750caa 0x1d2439c805700a2)) (q (w 0x9f207bc42f0df2 0x8141038141017a 0x10bc37c87190402 0xf8412c82bd0e86) (w 0x27c07984990caa 0x3dc2ec809d012e 0x1b9426e84cb0ea2 0x7437c8125027a))) (q (q (w 0x2f6486801d885e 0x11c0b8813504a5 0x3ce2738b20808f 0x3de55284cb069d) (w 0x43637d83c30c85 0x49619483b9075d 0x27e04e809f0931 0x1e1209ec0711521)) (q (w 0x14ac30d414b86aa 0x31c50e415b8ce2 0x1e440d587c282e7 0x6a619a88588303) (w 0x202085c10b168d 0x20cc523408180ba 0x816516853683cb 0x1af210ec2cd06d1))))) (q (q (q (q (w 0x2bd435e407980f2 0x88e33186b10de6 0xbe017802b06dd 0x2ce2112c2190811) (w 0x2a42034235862a 0x99e15a8794849b 0x2a0213dc1bb0331 0xc4c3384287889a)) (q (w 0xb3606489928583 0x167417fcb230d25 0x84436543198b4e 0x204c3cf431d8c62) (w 0x67412a88d68643 0xd440a5433d84fa 0x1b2c47586c28297 0x1cfc0a486ca868f))) (q (q (w 0xd3e4ab853e8693 0x2a41a8c7cf1615 0xcf619e828086b3 0x20a1b4c14906b1) (w 0x1545664325864a 0x1d74582405593ae 0xf8e12a87a8876b 0x7ec09a802b0335)) (q (w 0xac56c41cf839e 0xbc4085865e87e3 0xbc60a480408217 0xd9a207c7d306cd) (w 0xafc3644447855e 0x46215fc7130cde 0x1194184449180c6 0xe041c2857488cb)))) (q (q (q (w 0x136e038830889b3 0x5ca26ec8130845 0x2d2408c417387ae 0x1c00680cc89ef) (w 0xd2c043856a8a53 0x8c0af8a208697 0x63c0c6808b0092 0x149c2868119022e)) (q (w 0x1164454415f83c2 0x8c024850288b3 0x45c0c7818d0116 0x1c43ad87771616) (w 0x242f882bc8047 0x6360b482888093 0x159c140815f04fd 0x354043811482bf))) (q (q (w 0x1ec0c74087814e 0x159c28680d880f7 0x36617d89c6814f 0x1dac2ae85cb10e1) (w 0xa2611085210eb6 0x1d6c3b5855d1285 0x5743c842fb8a42 0x14ae189891482bb)) (q (w 0x129625285490399 0x2bf2298c2651609 0x17022a2c5210f6e 0x15fc183402b8056) (w 0xa60148082860f 0x130203cc03f00f1 0x3942c14083953e 0x13061d78a0f05b6))))))) (q (q (q (q (q (q (w 0x1ecc1b3894b0615 0x2e429085230b1e 0x394350454993b2 0x1b642f686488aab) (w 0x2ac1b145698dda 0x13cc205456b86fa 0x9f43b4889a8aeb 0x12422bfc5670a4e)) (q (w 0x45a2c4c6190156 0x119c1ef45978ece 0x15742ce84bd0502 0x119e290875b0ed6) (w 0x239a2ccc07102bd 0x1c44fb459b840e 0x6522d1c1ab0f22 0x762016c197005a))) (q (q (w 0x117c19e40a18142 0x1044523419782e2 0x16ae0b882ca867b 0x9f20b2c1650b85) (w 0xb7c56145bb90d2 0x1b3c42486c88b87 0x15742ed88b48b93 0xd0c23f896a8b97)) (q (w 0x7622c5c58b06c2 0x260a2e6c3350666 0x2341b082970656 0xf7c2ce85f30b1a) (w 0x79c41d4297855e 0x3540b1801702fe 0x46406b8281010e 0xebc54183b082c7)))) (q (q (q (w 0x58e0b1827c82ff 0x7ec0cd8051039d 0x1b9410986d2839f 0x62e0d5818a83cf) (w 0x20fa0fdc4f312a5 0x982195c1850472 0x8dc1da42618356 0x17460d5832b022e)) (q (w 0x932183c30708dd 0x1c420f45d38772 0x99e14d82668bcf 0x6ac475815f0b4d) (w 0x5ac0c2415f80e2 0x9e412580e5030b 0x9541da81168bfb 0x6ac13c85fd01ca))) (q (q (w 0xed624d85dc84f3 0x17f624084890cb5 0x27622ffcb0b0cf1 0x2992302c0b9081e) (w 0x7e4176460d88be 0xdec2fa42ed8832 0x36617980d88c27 0xbb40fc882f001d)) (q (w 0x1bd4444827e83f3 0x1d2c0d586fa85db 0x2c2c409869885e7 0x157c22587228c67) (w 0x157e07288c68897 0x18ee417822b072d 0x19e4219c1710865 0x2aec28883f70026))))) (q (q (q (q (w 0x96a31ec5eb0027 0xa0c12546438026 0x4c15d81fb0636 0x270a009c6430c7a) (w 0x81c1da41fb89e6 0x89c0fd8a9d04b6 0x13ac27783b904b6 0xe6c24941fb8fe6)) (q (w 0x96a125c4e51576 0xa0e27989530506 0xa0c3e8824b0541 0x18b20fdc01303f6) (w 0x89c01e8109063e 0x96c0ce81b9036e 0x110c1fb84f312a6 0x14aa0dbcaaf03f6))) (q (q (w 0xde44c541fb855e 0x8a431d825a844f 0x4c0db80ae8453 0xaec1eb82290a22) (w 0x6de18b83088027 0xd920c6c2c50319 0x92e1bd8229815a 0xce01a803310f5)) (q (w 0x74443e87f90635 0x2b3413b813283a3 0x9de1bc877c84b7 0x1e42141c07104f1) (w 0x12ac26142bb946a 0x16344c242c5853a 0xe6e1578548863f 0xed615383890599)))) (q (q (q (w 0x12ae19c83330199 0x40c33f86d50a2d 0x35411c8043002e 0x9f408c808701ae) (w 0x16542b385270a2a 0x40e055889506c6 0x11ca261c3d70a39 0x1174529447387ae)) (q (w 0x6a61eb81a889cb 0x5ca030c4a100c1 0x115c22741738012 0x15602a825a889f) (w 0x29c212dc2a50589 0xa740a542a58fe6 0x5961f681648297 0x2ab20e7c249039d))) (q (q (w 0x1f94260424988ae 0xb1625980bc853b 0x122133c29f04cd 0xe441354049818e) (w 0x145c02189d88983 0xabc03186048a3b 0xd3404484a48a93 0x210c06a81f103be)) (q (w 0x14541be80ad0432 0x16342ed85950aa6 0x77e4a283628113 0x40a1a6c3790bb9) (w 0x137408c410386fa 0x1376427865e894b 0x19a413e87af09f1 0x2e4223463b8cc6)))))) (q (q (q (q (q (w 0x18f61578604888f 0x23a321c9730cd1 0x247412e8043003e 0x9f44ec88ef15fa) (w 0x9762b385270aa6 0x2682009c013085d 0x19da084c10900c6 0x75424c442f80e2)) (q (w 0x3403b4337866e 0x77404746478012 0x137626e86748c9b 0x1de20f3c1e70d75) (w 0x2cd437a46538442 0x1bb437986f90c4a 0x19bc0ad86748cb7 0x1976038867082b7))) (q (q (w 0x1822339c2191669 0x99437346878922 0x1f22132c81d0c82 0xb5c22046898426) (w 0x16cc41142d78872 0x2e433744398612 0x133436644418d92 0x81c26345b38d76)) (q (w 0x1a564f886d08d27 0x1a7e3f283f305b1 0x1fcc518822d04e1 0xf3c3f2869f072e) (w 0x8b615084a70966 0x8b414f82850541 0x1cec26586da845b 0x8b611680ae872f)))) (q (q (q (w 0x1b8234fc3130de9 0x4dc24c46b78626 0xdb41d88a19012e 0x11cc19988e105c2) (w 0x132c32b46b987ae 0xa442bc46578c82 0xa12360c30505ce 0xa8411680af0fa2)) (q (w 0xd841578440845b 0x26c4b942a186c6 0xf7c1888b148137 0x88433a46cd87b6) (w 0xb0c08346d78c36 0xb0e56881fc820f 0xdcc1bc826b0d15 0xb5620982d48dc7))) (q (q (w 0x1bc603281ad0f69 0x233a2e5c37d0b95 0x41c1ed46f782ee 0x167413f827d07ba) (w 0x147c3ad851b0aba 0xf5c52d410784b2 0x175c14242598012 0x2a2c5098986850b)) (q (w 0x11741f283d70566 0x18c1e085228567 0x1b4a1e0c491062a 0x145a28dc05f129a) (w 0x7cc574801f0086 0x154c3cf8115010e 0x12ec2f185270a2a 0x1e8437d849d1316))))) (q (q (q (q (w 0x1a0c37483df061a 0x146a28fc0a9070e 0x154c3cf81f315d2 0x1a7a28dc0a90a4e) (w 0xf7c25e84110a3e 0xe1c28d85a70bc6 0x189403c86bd0df2 0x1bec3d0869e8a37)) (q (w 0x20f425e849d0822 0x127618683870bc6 0x19c163c2c70695 0x35c06a81f3003e) (w 0x14542a9879f022a 0xf6c174849d0a4e 0x1a0c37486ef07be 0x151a00fc0a9070e))) (q (q (w 0x7c441e849f1682 0x154c3b5879f010e 0x169c2cf85270a2a 0x2a428d8679003e) (w 0x18941c386830dd2 0x7e03c86bd0df2 0x25421a5c45d149d 0x27ba24ec3d70666)) (q (w 0x181435e449f8f32 0x282454582a68a37 0x285417c83ae8a3f 0xb4e1698333064e) (w 0xd82193c7d10bd5 0x1dd4496454786f2 0x1c1e154824a8baf 0x99612a824f04c9)))) (q (q (q (w 0x102a191c32311c1 0x554205470f82a6 0x75c1f584968e23 0x87610e878483af) (w 0x1c9a389c45f1559 0x143e361862b0a1e 0xbde0b8845f05ed 0x2a44e882191191)) (q (w 0x1c5e1e78ac28e2b 0x1c66157837906c9 0xec416d83b9121d 0x14e41d74725876e) (w 0x160c3ad82db0b3a 0x14e639280e5022e 0x5a416484b50835 0xb2650c89ee82d3))) (q (q (w 0x7ca015c0310055 0xdf4114441b8432 0x3ce079884c8453 0x8021bec3a509dd) (w 0x10c04844b58456 0x13be0098a4a8123 0x2d2a396c5eb15c5 0x31c342473388ba)) (q (w 0x45239ac0130192 0xd2c3c4451d8a3a 0x10ae21587888697 0x1ae239eca1f0f11) (w 0x18c30047418a3e 0x1d3603186148e8f 0x1b0c30486f10e45 0x1ace22586b30e42))))))))) (q (q (q (q (q (q (q (q (w 0x4c43189c51265 0x1c8c209850e8e9f 0x143e3938a3f0e42 0x22ba3a9c35f02ed) (w 0x63a3acc2af062a 0x1edc0a18afd02c2 0x50e291853d0a42 0x1e220b0c3f90bd5)) (q (w 0xf8424584998932 0xc5c378448b8652 0x1d863ee84908de3 0x219a12cc2590f11) (w 0x1bc0888ac10556 0x66429384e08ec7 0xd7c4b986790b4e 0x2ab2270c0b909e6))) (q (q (w 0x4a4020476789e6 0x1b7a020c12b025a 0x1e22096c6e111e2 0x2a6c33a4769900e) (w 0xcce19987888edb 0x1e2224ac4950f11 0x125c3c444938926 0xf961f28788892f)) (q (w 0x762246c48d0f11 0x129c3c441d988fa 0x12a62548788894f 0x1e2219cc3390f11) (w 0x74c3c441d583aa 0x12c6258878883a7 0xf9a3b8c47d10b5 0x22743c443e788fa)))) (q (q (q (w 0x1de643d87888eeb 0x1e223bfc95b0f11 0x1eec3c447738ee6 0x12be23e84ae8f03) (w 0x1e2229bc5370f11 0x11f44b8478393a6 0x1e1e4f187888f0b 0x1e223c5c8fb0f11)) (q (w 0x286c3c4478d9376 0xde01b87888f27 0x2642198c3310f11 0x28043c4479588fa) (w 0x1a7634e87888f33 0x1e22139c2730f11 0xb643c4426b84d6 0x1e76568878885b3))) (q (q (w 0x1e223d2c8830f11 0x21943c447ab9346 0x16602c87888f63 0x1e223ddc9030f11) (w 0x2be43c4426f84de 0x1f0623e89c68f7f 0x1823e1cb190f11 0x11f40ed406188fa)) (q (w 0x1f1e450878883b7 0x1e2204ac47d0129 0x4ec3c441fd83fa 0x55e23e81568277) (w 0x1e22242c47d0909 0x11cc3c4409f813e 0x816102878888e7 0x1e22247c48f0f11))))) (q (q (q (q (w 0x13943c447cf90fa 0x1f6e4eb878889cb 0x1e220e8c1d10f11 0x11f406c405580aa) (w 0x1306260878881b3 0x1e220dfc47d037d 0x1fe43c444ab8956 0xce01987888fc3)) (q (w 0x16ca35cc6b90f11 0x1b8c3c445b388fa 0x141e28387888dc7 0x1e2219bc3370f11) (w 0xacc3c442c38586 0x147e28f87888567 0x1e220ebc1d70f11 0x127c3c44285850a))) (q (q (w 0x1f8e4ef8788893f 0x1e223f5c8850f11 0x11f405042d385a6 0xc8e19187888143) (w 0x1e2224ec49d0f11 0x1d043c447338e66 0x11f623e874e8e83 0x11aa3a7c7dd0235)) (q (w 0x23120c6c46f031a 0xf5c3c2446b8626 0x64c1bd88b68f13 0x1af403c81628fbb) (w 0x1af403c89b88fdb 0x1fc616f84728fdf 0x69c20a81450a81 0x69e1348298828b)))) (q (q (q (w 0x1dba134c95d12b1 0x2aec15142998426 0x1506061868e882b 0xb623b7c2cf1455) (w 0x23c43be83e10936 0x14dc10282a90d92 0x2640eb42058d8e 0x110c24b8aed09d6)) (q (w 0x104c3be84690936 0xe2c36485c900f2 0x265436582050a3e 0xf1c1e5833310da) (w 0x16742d886c70fca 0xee41ed859f0ed6 0xd0c4cf41d78d9e 0x2362c68313011a))) (q (q (w 0x1cf404f80990f7d 0x17bc39e409f8f26 0x21fc4c586d0840b 0xd7c3ad86cb0b3a) (w 0x29401586ab1616 0xf5c544863f06e6 0x1fc436183330cbe 0x1a821a1c26b0d8e)) (q (w 0xaa42e086ab000a 0xb6c32f834306e2 0x12741d880e508e6 0xd0e1eb833310d6) (w 0xc3418984250d95 0x10b43618389118a 0xaa415a82b905be 0xccc1eb86c706e2)))))) (q (q (q (q (q (w 0xdcc23982db040a 0x21fc34a43c784d6 0x1b1c16f89730d96 0x1b0c135837308e6) (w 0x197c08a875b0b3a 0x3941e380a50686 0xd0e1eb83330762 0x125c1678357124d)) (q (w 0x25c04e83710fd6 0xec402b83430cfa 0xccc1eb86c708e6 0x1d1c14686aa80af) (w 0x197c154852b000a 0x197c43587b9131a 0x1a543c380fd026e 0x1f944ed84b101ca))) (q (q (w 0xee4102833307ae 0x1b1c02b86c30626 0x75c1ea409d86e6 0xdcc36183550202) (w 0x15c04e829b071a 0x134c36441d787ae 0x18fc1e786d10a3e 0x1b0c18983b903ae)) (q (w 0x1b1c02b829b06e6 0x1b2c04e838d0d9e 0x21b41e58694813b 0x39432f8115014a) (w 0x169c293833307ae 0xdcc36386c307b6 0x1b420ebc0570772 0x18041e789610fde)))) (q (q (q (w 0xee445e89110c7e 0xb6c1c4838b0cbe 0x1efc2588899014a 0xf5c35d81d704de) (w 0x149c2b387550666 0x1b1c36183db0b4e 0x115c02b83b906e6 0x25843f641d7813a)) (q (w 0x244408c80430c02 0xe2c0528621022a 0xbd413787bf0712 0x19ec36282db074a) (w 0x149c2b387550d7e 0x1b0c1ed85a70a2a 0x15c1dc83730d8e 0x9be04e84570cbe))) (q (q (w 0x1804002827b0d55 0x8d408b849d10d6 0x1e1c48c80e5026e 0x75c32f826f0962) (w 0xccc1eb809d08ae 0xf6c2d38527040a 0x15c1dc83730d86 0x1b443d08346813b)) (q (w 0x22f43ad859d0996 0x141c35d865f0c7e 0xee404b867d10ea 0x1fac052826b00ae) (w 0x8141f2821d153e 0x75e19983d7013a 0x1bc034850309b1 0xc1418583db061e))))) (q (q (q (q (w 0x148c3ad87b30b3a 0x18fc1e78694843b 0x1aac24f86bb117a 0x19ec362821d1616) (w 0xaa402b83b90d7e 0x21416d8537014a 0x4dc32f80bf0c42 0x75c25882e1040a)) (q (w 0x27413583d70fd6 0x8b43f340578d86 0xabc03886c30a56 0x117c36486cb0d56) (w 0x276345845d08ae 0x11343c08269054d 0x1a540ebc3e50afa 0x1a2c36382af0d92))) (q (q (w 0x299a04ec057013a 0x184c304420587e6 0x9a62798802843b 0x461028abb0021) (w 0x19b2102c17d02d9 0x2bc40d587b500e2 0x1a2c36386790626 0xb643d2843304e6)) (q (w 0xa7c1f983a9015e 0x292c1fb83f507f2 0x26b2137c7310e3e 0xa6e1fa83f308ba) (w 0x1f441dc815f0cd9 0x19e4380869107d2 0x292c1fb83f30866 0x9be13787310e3e)))) (q (q (q (w 0xca4139809b15e1 0xb6428c868b0946 0xfcc137822d023e 0x1c7c1fa83f9053e) (w 0xe74486426f8e62 0xea422b82d7109a 0x2432139c3f907e6 0x146422b82d7074e)) (q (w 0x9be1f9826f04e6 0x47c3f08b430a31 0x9ce13780130bca 0xc4c2f484d509a5) (w 0x128c14d8af1055e 0x173421987390d16 0x1f8428c8329091e 0x4c1fb83f30752))) (q (q (w 0x1cc413986a904de 0x11d4139c273015e 0x1c7c139845704de 0xd8c3eb84bc84df) (w 0xa6e456836284e7 0x1a72007c26f001d 0x9bc153429f87ca 0xb3e137838a854f)) (q (w 0x2a17ac26f0fc9 0x9bc257400b84de 0xd1e13789488687 0x21fa1aac26f0711) (w 0x9bc3c1438984de 0xe9613787548717 0xe4a1d4c26f0791 0x9bc3c5439384de))))))) (q (q (q (q (q (q (w 0xf2613783d2878f 0xcc21e5c26f0bd5 0x9bc50b433184de 0xf56137885087a7) (w 0x28e21f4c26f141d 0x9bc4a943f384de 0xfde137882a87eb 0x21b21fcc26f15a9)) (q (w 0x9bc03e446984de 0x11d61378ad280fb 0x1efa247c26f0f75 0x9bc0fb449f84de) (w 0x128e13787f683ef 0xc6a06dc26f01b5 0x9bc4ea431b84de 0x10961378424895f))) (q (q (w 0x2a1a124c26f0491 0x9bc14e44d384de 0x135613784de853b 0xed21e2c26f0789) (w 0x9bc38943b584de 0x3ce13780f289bf 0x1d9a275c26f0e81 0x9bc07a451984de)) (q (w 0x147e137872c81eb 0x27a0d3c26f034d 0x9bc0eb409f84de 0x9be056841a83af) (w 0x125a20dc1c70ff5 0x8441ac45378936 0x35416380d68b93 0xf5c55040d585d2)))) (q (q (q (w 0x1bf405c822e858f 0x125e1f5849685d3 0x9222e6c3d7045d 0xf5c37e860500be) (w 0x189a124c293051e 0xc03886990642 0xa4414782490d5e 0x67412a80f48493)) (q (w 0xc86109828116a6 0x9541e485bf0531 0x11dc07a82870822 0xd6c2754299889a) (w 0x1dfc2be82d9054e 0x92448642d987ca 0xa0437442498cca 0x104423d819d0372))) (q (q (w 0x176c1ef84bd061a 0x16542c685670b3a 0xa4c147837906c2 0x1b54265870a86b7) (w 0xc3420885c10f42 0x10141ff814100be 0x1ecc2da830b060a 0xa54148828f0b22)) (q (w 0xffe11687088793 0x16dc2c286990cc9 0xa54147884488ef 0xa3c22e870308ee) (w 0x42c31944778522 0xa4414780030cca 0x11dc27a447b8d5e 0x11ee0f586af08f6))))) (q (q (q (q (w 0x1abc23d84771385 0x11ee174866488ef 0x13ae149828f0a8d 0x1ecc2a3c6ad0dfd) (w 0x151e2c285468bd3 0x8b438488f10b6e 0x1c0c14a8291051e 0x11da2f5c2490e0a)) (q (w 0x151a2f7c3d71542 0x9243828291051e 0x16042c7847a8a8f 0xa442e0805f0616) (w 0x5042f785eb08ee 0xa542a385b7080a 0x164214ac703051e 0xa3c33282e90bd2))) (q (q (w 0x26fc12487050522 0x29425a4249852a 0xde411786270e12 0x160453b858f06f6) (w 0xa4414786ad0626 0x1bf412486bf0526 0x1bfc12486bf16ca 0x29dc1bc83fe852b)) (q (w 0xa4c148828f0626 0x1c1437e82950dfe 0x156c17082d6852b 0x24dc22e83e50276) (w 0x92435f833307ae 0x1b5445e864485d3 0x2943f185070cca 0xccc1eb82bd0ab6)))) (q (q (q (w 0xffe12486bf02e6 0xa3c135837308d5 0x1c1414a86ff0522 0x149c1ff829488d7) (w 0xa4437f86ad0b0e 0xba4235828f0e0a 0x2b1c3574295852a 0x8d430386a100e2)) (q (w 0xa4414780e500a2 0x14637f8665052a 0x16402882e10961 0x29cc4c0817e80a3) (w 0xf5c00680510772 0x10b444840518666 0xc8c313830d0442 0xb3c2ad88c50e12))) (q (q (w 0x5cc1b983550712 0x115c16c86b905be 0xccc1eb8291051e 0x4c374829500a2) (w 0x11cc37f82490d7e 0x11a41e680fe80b3 0x21ac064849f0ef2 0xf5c12486bf0ab6)) (q (w 0x14602c80510666 0x14409d83e502e5 0xa52028c2490d7e 0xc6c1204059921a) (w 0x18ca120c4f301ff 0x1abc00186270156 0x1e8a16cc291051e 0x74c2ad42e987ca)))))) (q (q (q (q (q (w 0x189c11584b50f1e 0xd84117837b014a 0x90438182e10792 0xb64149828f05d2) (w 0x1bfc12486bf00b2 0x14437e8665052a 0x90622d835a80b3 0x81c28f83c90e05)) (q (w 0x1bf427582950482 0x92435f86ff00a2 0x90434c86ae8483 0xa3c27585910f66) (w 0x199402886fd0522 0x16438440518dfe 0xf24117405180a2 0x173202cc70307ae))) (q (q (w 0x1c1435685810b1e 0x1bfc148828f00b2 0x9240fb86be80b3 0x1bf202cc059014a) (w 0x8be33283d705b2 0xcec2ad405980b2 0x18cc35780270056 0xa3c05284cd0daa)) (q (w 0x92435f86650522 0x1c12120c05107ce 0x2434149c0a70356 0x1abc03886990b0e) (w 0x1994148828f1542 0x92435f80130dd2 0x181a02cc24100b2 0xc5402f870504f6)))) (q (q (q (w 0xa3c182830b0d5a 0x157c13f42418522 0x17c0ce85670d42 0x9042e081950b0e) (w 0xa44147815102e2 0x1bfc00986e90cca 0x133436a805908ba 0x14612486bf00a2)) (q (w 0x1a942c380a50525 0x8bc34c863300e2 0x199402c80510d5e 0x4c3748291051e) (w 0x4c2028c2490d7e 0x53c013804701f6 0x1c644b4858a80b3 0xdfc242831304ee))) (q (q (w 0x16c42c285930bb6 0x104c15784030b6e 0x2140b984c50d16 0x16433f8681045a) (w 0x9c2668141029e 0x21602883fb07ce 0x104c04d847f1215 0xdfc24281738626)) (q (w 0xb1c345822d098a 0x11c2aa8668845f 0x112c3868075055e 0x17c0ce83070626) (w 0x17040ca844305b6 0x5c4219860d1386 0x117c0138085045e 0x1d61fd83e708c6))))) (q (q (q (q (w 0x11e2042c05f0a31 0xf44278422f89a6 0x1d7413e424186ae 0x7140ca4249822a) (w 0x231a0e2c45f02e2 0x7fc101827f039e 0x165c3ad82070aba 0x65402f819d022e)) (q (w 0x54427781710b82 0x10440f241cf88be 0xaa4497840d0a46 0x5440e788570706) (w 0x79622f84cd09de 0xc5c3ad879706fd 0x13141c181b5125e 0x6d6009822d03da))) (q (q (w 0xf9c0da80590389 0x6d6009803d03ca 0x13240da85ab0d51 0x3ec211868e836b) (w 0xa340dd8047007a 0x45c29187b3036a 0x18340ca805f05b6 0x117c02c81710b82)) (q (w 0x1d401e4047804e 0xc342c14075895a 0xfdc0cc847900be 0xe0c03186a08333) (w 0x66434581bb055e 0x1e9c22682db058e 0x8b404a84ad00ea 0x11e22f83e7008e)))) (q (q (q (w 0x66622684a30d49 0x138c18980851171 0xf416388f506fe 0x8b404a8199099a) (w 0xa92023c047039e 0x9fc0a08255113e 0x172c0304085831e 0x1f74186845914fe)) (q (w 0x36c38d81bf0e52 0x61c001845d0992 0xfcc05f846c80c3 0x11b20dac0fb066a) (w 0xac42bc41c58992 0x14b429185770f66 0xc4c1c283810f3e 0xb8c0e2880f0e52))) (q (q (w 0x19dc1fd873b06ba 0x71602881bf0992 0x714153842108d9 0x30c206867900e2) (w 0x272c33b86d10056 0xae44d9898f065e 0xf5c3de801511c2 0x13241b9845d012a)) (q (w 0x24344d4843c838b 0x7140ba82e112fe 0x71622e809507ae 0x27bc33c824d0e51) (w 0x286422481bf0cee 0xee43688343017e 0xcd426181b507e6 0x2400680fb0352)))))))) (q (q (q (q (q (q (q (w 0xdcc2648095038a 0x19dc2e981be836b 0x2d743ca41c58e52 0x132404a867700e2) (w 0x2fc0e241cf814a 0x52422481cf0352 0x2541f382f70cf2 0x132436881b50e8a)) (q (w 0xdcc1eb836c838b 0xee41a78190839f 0x28dc1d9816b0e52 0xdbc15a82a705be) (w 0xdcc1eb867700e2 0x5240e7832f0892 0x2541f382f70cf2 0x132436881b50e8a))) (q (q (w 0x7140e783350f7a 0xbc01441c58992 0x36430b830106de 0x5ac0ce81ad087e) (w 0x148c29e8191031e 0xf9c1b983d7022e 0x13240da87450292 0xcbc15a82a68053)) (q (w 0xf5c014836d06de 0x19e4038844906e6 0x2540da83e705ee 0xdac15486a08053) (w 0xf5c01482db075a 0x19e403880e506e6 0x19dc0da83e705ee 0x109a014c4c9012a)))) (q (q (q (w 0x10041a884110d26 0x1d3c29084870bbe 0x1c401480a50236 0x39407d87bd0cee) (w 0xbdc33c8149038a 0xf9c1b980950892 0x132436881b50e8a 0x3f43ca402992ee)) (q (w 0x254014800d02ea 0xb844868138801b 0x2c3de402982ea 0xf9c26483d70052) (w 0x342618095036a 0xbcc2cb402986e6 0xa9c03882070afa 0xdbc197867911ca))) (q (q (w 0x32416688e1008e 0x39407e87bd0cee 0x4c26186fb0052 0xdcc0da83e7001a) (w 0x36264809507ae 0x1bec179807b0239 0x14f42ae890d0026 0x1c408b85230eb6)) (q (w 0x19dc06480470cf2 0x3e407d80fd0f7a 0x132404a83d701ca 0x94c0fc84528053) (w 0x1ef40df81750442 0x4c37d80c9018a 0x81c27680290992 0xfe40994047812a))))) (q (q (q (q (w 0x2434179407b82ea 0x1bec1eb82651012 0x80c03d81410026 0x132410384ed008e) (w 0x1ec26a80950052 0x81c27680470406 0x25ec3944047812a 0x25fc4ce83b904aa)) (q (w 0xfca062c0130df6 0x3660248335018e 0xcbc25782df054d 0x26cc49b81550ede) (w 0x99c118411d88ba 0x4c16f83b5054e 0x3140c380d90f7a 0x13241eb800d008e))) (q (q (w 0x1772099c029012a 0x694027845303d2 0x29c0cf83b504fa 0x1ca41ed85a70ace) (w 0x1a9c26683b9079a 0x40400986fb0e76 0x61c06c87bd0192 0x3402380c50052)) (q (w 0xcbc26483d7012a 0x80c03d84d4809f 0xcbc0a583b080f7 0xedc02783b2814f) (w 0x47403d80a70266 0x31406c87bd0192 0x25400684c907ae 0x11e02381870052)))) (q (q (q (w 0x4c18d8a6d0129 0x19dc0148071008e 0xf2c4f740478992 0xa40238679009f) (w 0x11a40d44029812a 0x94c3ca80990142 0xb7c014809507ae 0x28344868448808f)) (q (w 0x170433c872900e2 0x2541eb886b12a2 0x132433b82db001a 0x11c07d83ad0f7a) (w 0x11e26482e1012a 0x11c3e0890d08a9 0x117c49f407b87ae 0x1c42378679033a))) (q (q (w 0xc4c2d088b91066 0x19dc072872912e6 0x113c17e84490766 0x1f0422184c9001a) (w 0x1ec1eb8095008e 0xf6c240854a808f 0x1ee10c80a90bba 0x158c0a4842f0321)) (q (w 0x11244e1845d0e8a 0x1b440068729121a 0x5c433c816b0052 0x11c04a84c907ae) (w 0xa61d08468801b 0xb1c26682630cf1 0x28603885a4808f 0xd541a3836f056a)))))) (q (q (q (q (q (w 0x10a40d484e903b6 0x2a8427a80290cf2 0xb7c023800d07ae 0x2042f281228053) (w 0x56a040c05f1486 0x54c1f340a780e2 0x117c2e08a250c1a 0xa9c19783d4818b)) (q (w 0x99c01d808081b3 0x1e1406c8a430f36 0x17c42980c50cf2 0x3402380290e2e) (w 0x31433c80a107ae 0xf5c023802910a6 0xe1c03d402980be 0xe641dc837f0077))) (q (q (w 0x2fc1d885b30cc2 0x1a0419a8097018e 0xf5c266822d098a 0x26421a825280f7) (w 0x1c42d280fb10a6 0x1ec4e1845f0cf2 0x59a03dc02907ae 0x19bc0a481f50836)) (q (w 0x14342a980710ce2 0x20418683dd0b4e 0x1c5c1d983b91602 0x2943ca816b086a) (w 0x1406180250012 0x1ec064802b0cf2 0x1e1422e84570052 0x29aa04cc00d07ae)))) (q (q (q (w 0x3e41d18081074a 0x48c0e0807e8103 0x11f402e8a4300be 0x1e1404c80f90102) (w 0x2400683d708ae 0x19e406180250192 0x270c014807b0056 0x26c43e04009823e)) (q (w 0x11c0ba80fd12fe 0x341eb800905c2 0x2bf4021864c8013 0x154c47789d903ea) (w 0x42a012c0510a4e 0x1252014c0a50406 0x5041f284e50972 0x1dac0f881f3038e))) (q (q (w 0x1a941e340478f6e 0x1ec25f803680f7 0xacc3b9834b02aa 0xf5c003898f0572) (w 0x5d4165403787ca 0x124c0b0849880f7 0x9c20581310672 0x1fe27983e50e1e)) (q (w 0x1d0c41683791171 0x16744f38aae8103 0x291404040998be6 0x3ac14b87d48103) (w 0x17ec2fb8379055e 0x18c3a6860f0c06 0x264050c0510102 0x31622583d70d16))))) (q (q (q (q (w 0x17e41bc82970eb1 0x31433786750cb2 0x14422583d70d16 0x1fe288800300fe) (w 0x55c04080630705 0x33c45d8610818b 0x206419e84ee818f 0x6dc4ec82a90b66)) (q (w 0x20cc063838300c6 0xf7c2d385a10a4e 0x112c0628157090a 0xf5c34580990d16) (w 0x1fc22585110006 0x26625084a280ff 0x3ac11a81c308c6 0x1b9433a86550c2a))) (q (q (w 0xd2a062c07f0a22 0x276154809d02a2 0xc2404e81990129 0x169c29389d90102) (w 0xde41ef859d0be6 0x16c0eb80a08103 0x17cc04080630706 0x26841bc83df0b3a)) (q (w 0x144403f800309e6 0x2061eb868b018a 0x20418a80db00b5 0x16e116807f0a22) (w 0x1b7203fc5890c71 0x2060318491048a 0x186a04ec37b07bd 0x15a2050c6690486)))) (q (q (q (w 0x21c2062c6ed0442 0x8640e381cb0a6e 0x31400986c30e2a 0x1ad421d855d0652) (w 0x1c9c03180eb0eb6 0x27436c86490d0e 0x284055822d153a 0x18e1eb868b00b6)) (q (w 0x1c840f7837f03ad 0x1b6432480eb0226 0xc54225868b0156 0x1a2c27980a100c6) (w 0xf5c02d822d153a 0x1fc04089a080c7 0x16c34585a70a4e 0x2974315407f87ae))) (q (q (w 0x8b454e807f00c6 0x2552031c05b07ae 0x1a2c30a87190b7e 0x8b446583110626) (w 0x14c1de85730b7a 0x163c2ce83db0772 0x112c188830f0ed6 0xeec46585210eb6)) (q (w 0x182c2fb80eb0156 0x8742fa86030bf2 0x1a2c02d80630c12 0x1ffa029c05107ae) (w 0x16e05f839107ae 0x18e4ec805f09bd 0x1fe1dc84f90e45 0xd2a040c2db0d41))))))) (q (q (q (q (w 0xc601b80310572 0xde0cf81e902c9 0x962050c177117d 0xfac57240c5812e) (w 0x2d4c3ae89d8818f 0x40602884fa81b3 0x140a089c0510a01 0x1442b7411d80a2)) (q (w 0x4c602889f88247 0x2c42099c0511581 0x14428b413980a2 0x23e028808e8297) (w 0x8a0a9c05109b1 0x1440b1402380a2 0x57e028815e82b7 0x9720b0c051052d))) (q (q (w 0x1442cc416380a2 0x59e02886cc82cb 0x5a2083c051020d 0x14428e416980a2) (w 0x6d602887628353 0x352046c0510119 0x3e43e7405180a2 0x34617c80d081ab)) (q (w 0x27920dbc2df07a9 0xf5c3f541c18026 0x5a61f681688387 0x1c3a0e2c37b0515) (w 0xf5c16941cb88c2 0x2e420788ee839f 0x137431d867483b7 0x19dc298863883cb)))) (q (w 0x277423841e98cc6 0x246c0ce88330552 0x25cc18984e10b42 0x13cc1fa41ed89e6) (w 0xccc1d841f18372 0x87610c805083ff 0x80211ac337013d 0x1565b2879d00aa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,100059182391311),(4,14429347855),(5,135),(6,16913195123),(7,139),(8,15973802198),(9,1581239),(14,74962256289212361784475745),(15,614076294640189571752417296415),(16,166029410197518),(17,15238852603523117629471),(18,8782565635006407006921443971874822),(19,15168037003),(20,963871486468358167),(21,102816082485383),(22,8781686107067412504746),(23,999917878961627271),(24,127008022519922),(25,896319142465953906),(27,19442231328228242143259605249863049250),(29,36574249231379230812790809),(30,1966192),(31,1116992773347090489),(32,247723820377620494),(34,91284893901607603404111910),(35,127247965455200005283831830),(36,8486502191233452327059),(39,12550791322),(40,3122240456195116118808366857724225041658363910),(41,122608030023824),(42,846779546632380530),(43,118209714733110),(44,1017916332405285031),(45,136903627317395),(48,560825388364868412763394849041805784506399),(49,1288125706534314015),(57,828762946549137542),(58,8855473085561743728755),(60,1116998272919207993),(61,1139543212044017803),(62,1400970),(63,12987588813306249216087),(64,914269209343770638),(65,75264635318068610969821394),(66,53175245745567444087558085030015524878),(67,86448526675474818955157523),(68,849264348114804446113095409689),(70,8376924878735887951176224853385250),(71,34456525915544701768908806),(72,34457485285851971472023567),(74,16912957555),(76,1139547060132839536),(77,4169428084752198066258),(78,1585320400987488281),(79,1017931725769457778),(80,594280736224117942634756128793),(81,1139532765609566362),(83,614090803520912363533076127759),(87,2064570),(94,9150621010532305518689),(98,1035946122198278258),(99,74962440743135703331070106),(103,1080966175620202523),(104,8154384206473894936712),(105,67102836166825372690341910),(106,842273747042017394),(108,36573216069578322816000014),(109,16980517087),(110,13208337187767973240879),(111,4612231005115496538168),(112,100061396852759),(113,113643491624268673533354039),(120,107295856132375647535620130),(121,9335151512113236123824),(122,139104395690160),(123,1135033562417520711),(127,1949898),(128,1787947744971800582),(129,460550267830307604527801688089),(131,5821299173575732107058574642094106),(132,1179663),(133,117659959230487),(134,9298023790046486437952),(135,9150404801458388541468),(137,1823976541990764550),(142,1841990940500246534),(143,1523827),(145,1787984033285242952),(146,122059347435603),(147,1139547059998621724),(150,886437612163849164542370693178),(152,15089702383366206349318),(153,15089589791726120427526),(154,98416089710726),(155,124804368777350),(156,14942425704640249831496),(157,124257096065138),(158,138550947733519),(159,23757471843),(161,86743637538542289527496718),(162,4169428075403597389838),(163,2398328957552807895062),(165,17530678889124769464139782),(166,10846928735012546469894),(169,15052993577442018426905),(171,12483190814),(172,1292595222442278960),(173,3568508561317665567577431767834423411974782986),(174,4169401058205087760431),(175,279804675603069025059223126047),(176,282281462375986494279235420183),(177,8782565635006665274859172003045405),(178,130869909614858717284810783),(179,15054128499942016950360),(180,4132543599405718667321),(182,1342104577746755594),(183,2398346971951317467174),(185,36574249303442874983710807),(187,1080990361923018823),(191,8191345276106266869906),(192,4169256925423617753102),(193,1445724206372880413),(194,6309002671831384277006),(196,138552827338838),(197,11142342363015744405542),(198,61146921975065661993044060364001869858),(201,1288077325338140697),(203,1441254696840339512),(204,16980517095),(211,106115422724250),(212,47521665562563928693280022850672148486),(215,1004414329884655786),(216,105565599539264),(218,2028481148843523598816441039806479),(219,1139532765609959624),(222,12322934004627232448526),(223,138548666589208),(224,1581110),(225,118761685434482),(226,3800466176179932749849),(229,9150666051479267565703),(230,11289920815357093109778),(231,118211526918258),(232,102816619380850),(233,100617327632498),(234,102816350888050),(235,1139543212849684594),(236,100067571810419),(237,3210102802481504575514),(239,5131994359914411246737367526473750),(241,4612122915974116999197),(242,74960485185537028854874142),(243,9150449853955188408377),(244,96723363592960381536296990),(246,38385981766661308928817048542635089945),(247,16912957536),(248,132506118004911),(251,1499286),(252,1121499123834839191),(253,4169428084752198066190),(254,69520134534379144305754226),(255,999920077984972914),(258,1342132616232787978),(270,25577627984503713000143540547558546620623458746374),(273,69520318997255801788555286),(274,4827785482278861670450123669446678),(275,12987070844371909402653),(276,12618117929805699014681),(278,2039994),(279,8892402629995918655633),(282,1017931725500735602),(288,9335115470120399896733),(292,2398346976348290105366),(293,12618009843414642122777),(294,34155733486824979280683033),(299,130875075058983176161673230),(300,1035946121862733938),(301,139104932765884),(303,1085473625417654417),(304,508942495980576799),(305,102258474082319),(307,999917328266371207),(308,1004405533053411494),(309,118761685311602),(310,1080969473349263407),(311,11437526309087280939033),(313,36573843362474465589395478),(316,56523849616816649693028366),(321,6899883986427813683231),(322,139104932790386),(323,139104395796656),(324,86749762600709384632279065),(326,842269348726972551),(332,626470506440477099446680166455),(333,3579064714901121007638),(334,76472749390859900620627982),(335,1135043461042815090),(336,12618608874393092939858),(337,1139543212044009646),(339,14228750536),(341,53332153016342),(347,8781690634857973473415),(349,34154552733074675485499430),(350,8486502191235264069766),(351,69521130654015936266649614),(352,131947905556510),(353,69520134538887693346193522),(354,8486502173637977514081),(355,1761455),(356,6899870498174692049030),(357,139104396001450),(359,119311441690777),(360,12322888965331752198158),(362,36574175471421786637598734),(363,15973761226),(366,181424519471114),(373,106115422896285),(374,96723363809152957745594416),(375,126449676247070),(376,31131869222130632009891854),(377,9298239982621621100591),(378,16980353224),(379,1135039062660833455),(381,86749762600709384699387960),(383,130881457249631660283256854),(396,13023667059206975119382),(397,171),(398,8855256894083166642233),(399,15237537589268316872726),(400,11807055750379109621815),(401,623996741539576004203577925746),(402,594272881453273220781851115656),(403,16980345011),(405,19647221500737045271928846),(406,13208332681419566800943),(408,9335052412577918435442),(409,14430134386),(411,1017931725836279922),(412,14161174642),(420,8855473083357954695207),(422,4464634536726975143992),(424,2066283060076048801814),(425,138550948593688),(426,136903762043084),(428,2066283060076048801817),(431,4169401058203879596054),(436,3800281511003024515097),(446,1139540461721452699),(447,12483190880),(453,1139547609486778482),(457,136903761952921),(459,16912957541),(460,102264782872600),(461,67103500019922945465114638),(468,14832697501),(474,75263823593769874975285383),(480,3800466176178858934289),(482,167),(485,179),(489,999918428382363802),(490,1139532765609935048),(492,106115422830749),(497,6973162020228349214734),(498,15504007282),(499,15436898419),(500,1139532765609918618),(504,8781474434036232544391),(508,101167352045703),(515,4169401060402902851606),(516,4827785482278861670450123736801302),(522,139104395673774),(523,206716307021912),(524,842273747645841542),(526,963872582959571002),(527,1818670),(529,1504264404458881038),(530,9150670557827942711496),(533,1139547610090487922),(540,36574175471417937675730958),(544,1035927976699158551),(546,1080963972637270070),(547,12618036865013211652127),(549,16107307089),(551,16174915754),(562,100953497265085985509793806),(563,86744892178375571109584952),(569,120960709116018),(570,12349530262),(577,93696068076206599713513494),(581,97863179329587),(582,134705409843314),(583,1139547610761724018),(587,9150580471538992431218),(588,124258908258418),(590,118207097659506),(591,118207835979890),(592,1139547061072363632),(594,4169401050506224386062),(595,139104933027954),(596,139104664330354),(597,950343094393421938),(600,118211057238130),(602,1121496924475826326),(603,1117024663345430617),(608,1121514514984001650),(615,224308694499386),(617,132505379938449),(621,1504246260704862239),(622,1116998272918429726),(623,1433742),(625,1117010367815032890),(631,1499200),(635,1771099123350428106766),(636,1585333595798208599),(638,14315123789751604543522),(639,2312442300355490579888528234397714),(642,15089887040847405711394),(644,1445717610041311280),(645,3514655),(647,614090803521047506708350033967),(648,96),(649,3514649),(650,3547417),(653,475423984420481293670821388302),(658,1116998272918749241),(659,3547423),(660,117657945956491),(661,508960090112966670),(663,217711624732730),(666,3186987),(668,8191300177980471631886),(669,58034047809302028981575737),(670,3481903),(672,7932789085461021802592),(673,3186995),(674,10588822942266880737311),(676,3800421137435416846353),(678,3247018808625449869326),(679,100954161410866409458188302),(681,3547447),(683,235852828254296),(684,106394770402078996147478615),(691,3547457),(693,12618117929806504124441),(694,219910647988282),(696,3285347),(698,9150666051479267958950),(703,1072112597870639041122626953241),(706,3514703),(710,3383639),(711,3449175),(713,3514711),(715,2398328957551734112270),(717,6825804267362915459119),(721,4169256925423617785887),(722,80273610948638),(724,1035908187906162790),(728,3383655),(729,102266796138550),(730,3481959),(733,1012731670813146649329471389730),(736,102816082608270),(737,999920077314154653),(738,1080944184179867760),(740,2398324453402820730905),(743,106115288473654),(744,34154552746581075045859342),(746,8006855301971831169081),(747,64683139704580399499280409),(748,1116972981198831736),(750,4464634536726975152184),(751,3449191),(754,16980123835),(755,14898421775),(758,1441187618846343197),(760,1035943925054292115),(761,3383631),(766,4464630027627306311705),(767,157241839968278),(770,3210102802481504575502),(774,124258371461295),(783,684627416971264024),(790,1245208),(798,3800421137435416846350),(801,193521630511134),(803,9866182799),(809,36574175471427284195876889),(811,138550948626460),(813,74962256289195867029110840),(814,131948911910927),(825,4464621029226963197977),(828,1425454),(830,819735405792378934),(834,864771402066083904),(836,4464404832802530803734),(837,1753174),(839,80273610948704),(842,138550948839478),(844,1504242962169978911),(846,1135043460707270770),(847,1080969470195408960),(848,333304857412976654),(850,16175128798),(852,2064508),(856,105557411618831),(857,72544035498902456233623639),(859,1080966171660525626),(860,120960776331378),(864,100948995705517228201410630),(875,1116976274834137118),(881,608052477799702617),(888,4169428079252425007121),(891,594280736224077410239720448026),(899,12618469216075332902937),(904,74962256325246109491847303),(906,4464359791307088150553),(908,12618117938603604238358),(914,8191300209317694275598),(921,1040449172807925874),(922,968374535333167168),(926,124259243802738),(934,1116971880478400527),(935,16624574865262352122691598),(937,4868347786614170321137727671885846),(939,2941249),(940,3800466176732372844561),(941,3383583),(943,1117019159009239136),(944,2029367048982220685329),(946,2941215),(948,129757875617906),(949,3449209),(950,1116976276981882910),(952,1103499570611110003),(954,1017928977057505394),(955,3383599),(957,4464634536726706651192),(960,139104060350578),(964,1139528916983570547),(966,999920074092601458),(968,1441214007528063023),(970,6899902032168378056819),(972,846779544618819698),(974,842274297670066290),(975,1288059732078305294),(979,1139543212849643722),(980,2398346971950243561486),(981,842274297670320242),(982,3514721),(983,2892097),(984,1098993770350174322),(985,3481935),(986,31133049948863736691679246),(987,3449143),(992,129755929460851),(993,999920076105867378),(994,3383607),(995,134155922456690),(996,2398346976349900914710),(997,2398324453952576495638),(998,1544765462205054998),(999,842273747041992818),(1001,2810143),(1002,3247018808625449877526),(1004,2547999),(1005,846779546565034098),(1006,3579060207450853728281),(1007,2810191),(1009,102816619257970),(1011,1117010367546597430),(1012,2892119),(1024,824241204979908742),(1028,2398346971951317434382),(1042,2398328957551734079502),(1044,1771099121151404851214),(1046,1035930179346415643),(1049,3481969),(1055,2398346971951317467150),(1057,13872496542762075086873),(1058,13208332681418425950255),(1062,139104597450972),(1071,1085497268072161425),(1079,7084297404314104045593),(1080,13872496542762007986201),(1081,9335174029561080512725),(1082,122059885076619),(1084,18438295717155610424459286),(1091,139103120760986),(1093,1585320401323089945),(1094,999917328870744214),(1096,596759038729620380977033912376),(1099,157786428899416),(1100,122059885224090),(1101,1288077324264357913),(1105,2066283061724846407694),(1106,1441220604597829661),(1111,3579064714900986707990),(1120,139104194674893),(1125,3579064711049407315990),(1126,1657386792527921249),(1127,3247018808627060531226),(1137,1121530462130856089),(1141,193521630584924),(1143,1288077325875011610),(1146,1892574),(1152,122056126210131),(1155,122060556353741),(1158,1974494),(1165,3579060207452397232153),(1166,11437373169657520209951),(1167,941305654340567110),(1170,12322934004627232448586),(1182,1523770),(1186,103674724075314193145274424),(1206,139103389196475),(1209,193521630584920),(1211,1974487),(1215,122060556165259),(1218,12618099930801560543254),(1220,139104395952316),(1226,9335137990867450216649),(1231,1540287703315832914),(1232,30),(1234,1585335794821365789),(1235,175934276116540),(1237,1139543210836107409),(1246,1139540462862344349),(1247,1892567),(1248,102265051635847),(1260,1288077325875011598),(1266,1490998),(1267,1585333595798167632),(1271,102816284008602),(1274,4464548965583463874585),(1278,8781672607813335302286),(1282,103366643802266),(1286,508960090112999438),(1290,114912589840528),(1292,98416425255046),(1297,1040432681274695830),(1299,71939609680754869359984774),(1300,11142297321521979711502),(1305,11031603344631304355874),(1311,1035927976296177703),(1313,9664061455),(1314,1504258906229702670),(1317,1572928),(1318,1826902),(1320,1035945574924869696),(1333,67103352950441142543122578),(1346,139104597450940),(1352,16912957470),(1355,136349643120727),(1358,136353804386393),(1360,1818799),(1362,1135033558256771143),(1364,69518842685763405895426071),(1365,1071986468854382766),(1367,2031736),(1368,12987624852548561412188),(1369,819740354534367366),(1373,227),(1377,999920077112828061),(1378,1292558934397468686),(1380,1734183115005848895502),(1383,842274297670353043),(1393,1040432681274720431),(1400,1884262),(1403,9150620988537844391975),(1405,12322888959833321889823),(1408,6442835983),(1410,1441214007528095791),(1411,1396207697397170198),(1412,216198623187427350),(1413,157233317142550),(1415,2398328957001978265617),(1422,16175055023),(1425,1860019085119840278),(1434,4464621029226963206169),(1442,139104395854000),(1449,1441218405574606903),(1458,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea121c0b90781 0x288a122c2130906 0x24041ed402b8056 0x15942c687ad06c6) (w 0x6c0d4425d8aba 0x164c06b808706ca 0x24742a885130a16 0x5c0a5401b8152)) (q (w 0x5e02180d7010e 0x1532043c3130a71 0x8a20a5c2af06f6 0xf8a0d4c63102ee) (w 0x2fc2a04265814a 0x69e07c81a684ef 0x1a7213dc2cf0385 0x66a145c137026a))) (q (q (w 0x2234153419b8636 0xf5c1b8428f87ae 0x2fe05f82588523 0xb7212cc1bb0cf1) (w 0x272149c1010af6 0x1a2a14ac30d0f5a 0x14441eb862d06f6 0x7d40e3848a852f)) (q (w 0x17fa152c149065a 0x9542d38a050a4e 0xee41cf89f507b6 0x1ec03e82ca8563) (w 0x11fc181877a80f7 0x25140ef811906ca 0x132435482b10512 0xc7c2ce407d8442)))) (q (q (q (w 0xb02144c88b069a 0x175c3bd82551312 0xa241dc81df08fe 0x1aa414b83d700fa) (w 0x21c203ec2210992 0x77e3b5858f130a 0x19a40cb81930cf1 0x77c290856100fa)) (q (w 0x47c03ec2970442 0x11d20efc4ef155e 0x77c05280130462 0x6d445141df949a) (w 0xec10c801b0e2a 0x55c33f86db0bfa 0xee266837f0b66 0x1f4376801f0cc5))) (q (q (w 0x1aa4557803b0bca 0x77c345810b0992 0x56a00fc3d7052e 0x3bc2b385270a2a) (w 0xee04e88cb0b4e 0xf6a03ec30d1121 0xa542b2405180a2 0x13cc22683211122)) (q (w 0x6e0e3801a813b 0x1c1eb83c50e65 0x126c19487b0800f 0x16542f1856b10e2) (w 0x56e1108b650afe 0x6d61af81cb0cf1 0x46411c81050121 0x178c1a085271136))))) (q (q (q (q (w 0x126c25d85d70bba 0x88408183290f8e 0x13bc4d080918156 0x2132082c29707ae) (w 0x1dec029849b079e 0x1e04448830d09a6 0xea029c4f3089a 0xc4c36f872b0d2e)) (q (w 0x72e0558221166a 0x33c1b283cf1289 0x2ac11081770142 0x14c08280a18396) (w 0x7c5578a4d0442 0x194c33740cf852e 0x14c06786710582 0x293408282970442))) (q (q (w 0x4c525801f155e 0x41626b834c819f 0x72e11080df13ea 0xa5c06786a90362) (w 0x33e5268aaf0026 0x33c525815b1341 0x29345578013003e 0x1a3c15b82a6819f)) (q (w 0x1f1c09d88c10952 0x6c627983e5000e 0x3ac0efc3cf0c91 0x1c341b287d5128a) (w 0x1c82144c66907ae 0xca414482af0362 0x56c36c81ef0206 0x7c14b86690156)))) (q (q (q (w 0x1c9c11083d70e1a 0x2ae00980cf0dda 0x23bc125823d0f99 0x11c11285210552) (w 0x86405684f307ca 0x178c17f85da819f 0x56e0dc84148207 0x8720d8c3e50811)) (q (w 0x35c0f983db0032 0x3bc28a85530b3a 0x233c48d85950b1a 0x13cc0d840198496) (w 0x71c3e6824a81af 0xf9406b869d0552 0x2792056c219015a 0x26435441b18156))) (q (q (w 0x19d401d84cb0626 0xee39b86a30dca 0x2741eb80910141 0x24614b81cb0d52) (w 0x26617782c1115d 0xfc01d80911341 0x42c345801f052e 0xee0d880ab07ae)) (q (w 0x5042a98b2303e9 0x25cc0f685a70b3a 0x1aa427981d70e92 0x1d22048c6750996) (w 0x185418683131356 0x1d0c15787591236 0x19d426586a90122 0x1c1a048c6f90dca)))))) (q (q (q (q (q (w 0x86406780d70112 0x1b4c52880188143 0x33e10c86830dde 0x7b604487190dbd) (w 0x3ce542815b01e5 0x8640bb869b0031 0x6418c89728033 0x210c20b849b01e6)) (q (w 0x28406781ed0206 0x134410c83d709e6 0x145400b40199342 0x233c2a682270b2a) (w 0xaa4290859f0496 0x132c10c80d7008e 0x14542ce8050802f 0x16542c6806900de))) (q (q (w 0x92c467854d1236 0x132c33f801701ee 0x643548a91072e 0xa5c01d80910432) (w 0x7c1eb810b0d16 0x2aba00bc1b10156 0x6a00cc4d10142 0x2b414f81e30d46)) (q (w 0x6e11980190d52 0x18c4ec80a70cf1 0x22404e81a908ce 0x6c55781cb0d52) (w 0x1a2c00f8297007e 0x8cc05583d70216 0x6200dc1b1002e 0x42c345801f052e)))) (q (q (q (w 0x660d880ab07ae 0xa5c00c80ad155d 0x6c41eb868b003e 0x224528824a8033) (w 0xee11984d10bca 0x14840a087b704dd 0x5c40dc8063032a 0x89c327403f89e6)) (q (w 0x1d6c0e3859d05d6 0x1c40c981c5057e 0x25cc0bb40518d16 0x17c3ad854d0b3a) (w 0x19e426f8063007e 0x1aa410c8a4b00a2 0x2abc1eb868b0076 0x7c14b801b0032))) (q (q (w 0x26840d880170156 0x6603185fe802f 0x9bc11483fd0e41 0x1edc2c78047097a) (w 0x19a200dc2190ed6 0x1c9c00d85210032 0xa5c08580170d86 0xf5c055868b003e)) (q (w 0x2b8c0158a18802f 0x11340ce80848037 0x18c429e855d00c2 0xd7c03885230eb6) (w 0x14a400d86791616 0x186c14b83d708ea 0x18c200dc3990c56 0x18bc0b9801f81b6))))) (q (q (q (q (w 0xf5c3148635052e 0x2aec2ba402b802e 0xbd201dc19902a2 0xbec2fa844d10be) (w 0x5745858b0f0c62 0x6c103803b0cf2 0x186c31a82970056 0xd8a00dc0170c56)) (q (w 0x1dac3db858f048a 0x6fa015c0190a42 0xa5c01586210036 0x186c31a83d70c52) (w 0x9645a2401b802e 0xc4c29386311616 0x22bc2ca85f5061a 0xae15787190eb2))) (q (q (w 0x4ec31881b50c3d 0x18bc1f281d7000e 0x18a414b84f30056 0x5c315863507ae) (w 0x25c0638ace807f 0x12ac30f87750f62 0x5c3ce80550402 0x1c62028c7e316ca)) (q (w 0x37c31783db0fd2 0x2d940288207053e 0xa5c01f86a906a6 0x186c1eb86290c6a) (w 0xfe00d80170c56 0x75c2cf89730c61 0x11e015862f008e 0x1aa406f88970031)))) (q (q (q (w 0xfc3108079008e 0x18d414b84f30036 0x18ac30d83d70c52 0x11d200dc0170c4a) (w 0xfe1eb810b014a 0xec33c815d003d 0x42c312862b052e 0x6c01f820707ae)) (q (w 0x1ec318403b802e 0xec31783e702e6 0x18d431482970732 0xee1eb80170c56) (w 0xfe00381550a75 0x18bc0b08313003d 0xa410081d3007e 0x18a430e8297040e))) (q (q (w 0x29400b862b0c6a 0xec1eb801b0216 0x4ec388861e803f 0x13cc1f281d7000e) (w 0x8c40284007802e 0x18ac31a829700a6 0x6c08580170c4a 0xa600f803b07ae)) (q (w 0xc4c2ce808d0ef5 0x18bc014863112e6 0xa5c01d801f000e 0x18ac31486350c3a) (w 0xf5c00d810b002e 0x7e00b81be800f 0x7c103805106a5 0xa600b83d70216))))))) (q (q (q (q (q (q (w 0x18641a980f903a1 0x1aa400f802903c6 0x18ac00d810b000e 0x5c31283d7052e) (w 0x2c8c5838574800f 0x25cc2d3859d0aa6 0xe641f281d70c62 0x186c085802b0c5e)) (q (w 0x18a431a829709e6 0x188c31580130c42 0x5c1eb80070bca 0x89c0d386188037) (w 0xd4c00c875b0b3a 0x18dc00986210c6a 0x18a4315810b0c36 0x6c003801307ae))) (q (q (w 0x13cc0084007802e 0x6bc16b401187ae 0x13cc55d83cb0636 0x65a003c007045a) (w 0x18c3ad855d0a4a 0xfc403b85c0802f 0x24f40b8805903ee 0x180a00dc02709e6)) (q (w 0x7e36f86bb0486 0xeac26f86470f29 0x7c014c1710c1a 0xf9c526801b07ce) (w 0x4426680070006 0x6e00d8028803f 0x133400380030db2 0x7e008801f07ce)))) (q (q (q (w 0x1e9c5a282db123d 0x1b9420e82af012a 0xf5c52684f30dbe 0x164016402987ce) (w 0x6ec279817104d2 0x133401486d88057 0x441f381bb0056 0xa600f80070006)) (q (w 0x7dc1d5828d0591 0x1d4013860d00b2 0x9e1f380070006 0x1b9420e81730dc1) (w 0x283401e402d8dbe 0x2abc26f837900be 0xc016860d05b6 0xa434583e7000e))) (q (q (w 0x1b0a016c3d70022 0xb437686d9002e 0xc1eb80270d16 0xa400f8011000e) (w 0x13a00bc22d099a 0xc00b860d0756 0x55c00883e7000e 0xac119801a802f)) (q (w 0xf9c0038003002e 0xc9c4f7401b8022 0x183417b83ab073a 0x1c001801b002e) (w 0xa00bc01107ce 0xbdc00b800703e2 0x1c001811f0bca 0xe00883e7002e))))) (q (q (q (q (w 0x1262003c1bb045d 0x2aec1e580ff074e 0xa82001c00309e6 0x114424740118b1a) (w 0x74200bc3950726 0x15144ec401b81f6 0x4fc08e85ae803f 0xa600186a4804f)) (q (w 0x2432015c0031541 0xc47a402d8006 0xfe0018b1c8077 0x11e18783bf07b9) (w 0x1414027c15302cd 0x19e2028c0470436 0xc27a40538056 0x18627c8ab080b3))) (q (q (w 0x18e1f683ef1199 0x1d609a81370e79 0x1a2a03bc0b50231 0x62c34d407b893e) (w 0x2a8415140858252 0x3ac09383b28113 0x15a046c00301ca 0x28c32440918642)) (q (w 0x98420f40978006 0xc06482c4813b 0x40403784a48143 0x39c4ca852f0dc2) (w 0xb6c36c864101d2 0x12c405183e9014a 0x19fc0728333093e 0x133a053c0030dce)))) (q (q (q (w 0x5433f86410266 0x1a62055c003058a 0xca416d899f0fbe 0x2ac1e780a30766) (w 0x1a2c15780e506f2 0xfc33c86df014e 0x1b9436c80030dce 0x22ba055c03b023e)) (q (w 0xde4189852b0222 0x2ac37086d9015b 0x29c34586df055e 0x2ae01d811f0dca) (w 0x2e41bc825d0641 0x1a2c37286d90006 0x28c32040b58d76 0x9cc2f1832902c6))) (q (q (w 0xc05c837901c6 0x2d437084130db2 0x1a2c05586bb03ce 0x1b9437386df014e) (w 0x29e072811f0076 0x28c274848d1555 0x19542508457079e 0x127a055c00308c6)) (q (w 0x44412e40b58142 0xc072827f107e 0x221c1438330818f 0x31c0ce80c98006) (w 0xb1437180b50d16 0x19e411f823901ca 0xa8a063c003007e 0x77c067c84d091a)))))) (q (q (q (q (q (w 0xfc05580c7012e 0x25e35480eb01ca 0x3042b389a70405 0x26c4928a970b0e) (w 0x1a2c2ec814f0e4e 0x7fc3c683290cf2 0xb841e780a304c2 0x23432a874905b6)) (q (w 0x8e407580e50e86 0xabc056408d8006 0xa6a04dc82d0ca2 0x2ae50683130222) (w 0x2bec202821f0299 0x159c3d985b504fa 0x14cc2ca8591027e 0x4c4089899f0b5e))) (q (q (w 0x2ac34d873f02ee 0xca416d80ed01de 0x26c1e780a30766 0x2d437180150d16) (w 0x7ac07580e5058a 0x98439140158006 0x23400a802b0cf2 0x2743a540158472)) (q (w 0xec04b8015011b 0x5600180a7023e 0x1ee05280b900f5 0x43c31f80978f92) (w 0x6ec08487a88137 0x32406780e1033a 0xf3c05181ff0d16 0x84c04b409d8006)))) (q (q (q (w 0x249204bc7510d2a 0xd9c2c887270f66 0x1d2436780b9055e 0x279a055c2db0e86) (w 0x159c2ce8b53088a 0xde415085950b1a 0x38434486c2815b 0xca434580ab015a)) (q (w 0x28c04e83b303fe 0x5404d8097079e 0x29c075823d0472 0xc08f803b01ca) (w 0x25e58e8678802b 0x26e22f814f0335 0xf413082c70cf1 0x3d414c8270813b))) (q (q (w 0x922051c45f0376 0x265421240a790f2 0xa72055c003089a 0xc4ca80ab061a) (w 0xa3a063c071015b 0x5fc16f842d0482 0x2d4c17a83d504aa 0x127c0e1888d018a)) (q (w 0xc1998057013e 0xfc0638678818b 0xc04340c78666 0x1b62064c6d9010f) (w 0x19e4001809b003a 0x1b84064805f04c6 0x61200ec333018e 0x115c5a2843d033a))))) (q (q (q (q (w 0x1ecc26d830d089a 0x45c350852305b6 0xabc01f867900e2 0x26e36f801d0d16) (w 0x4b409f85710ad9 0x31e08b85210bbe 0x40427180b10fa9 0x1bc345867f0a5e)) (q (w 0xabc04d80c700d2 0x1b9436f801d0d16 0x285406783ae803b 0xa1c5a2822f05ea) (w 0xc226878108ae 0xcac11b827e80d3 0x26c0ce80688137 0x19e408b875b0aba))) (q (q (w 0x19e4038811f007e 0x47c00a801d007e 0x174420f40698076 0xd8204dc0030e92) (w 0xb6c1d78329096e 0x98403f81770a9e 0x1a2c04d802b0cf2 0x1ecc290858f013a)) (q (w 0x45c3ad859d0a46 0xc2f3407f8006 0xec034801d00fe 0x11ca00ec11f002a) (w 0xdc41d482a90102 0x2d405089c1111a 0x1ca40018333058a 0x13e4092899e80d3)))) (q (q (q (w 0x1ca400182c50dc6 0x1a2c15786a105b6 0x1d6c2c7859d00d2 0x1a63a281170a42) (w 0xc034813d012d 0x743738751011a 0xc00a811f0076 0x1a619980ac803b)) (q (w 0xf3c29281070ca9 0x2e41cd80a70772 0x5408b80690d16 0x1d0c3518737023e) (w 0x7436786e50076 0x1c33c40698006 0x1e0403480710e9a 0x1e08f844d08ae))) (q (q (w 0x38436487190d85 0x1a2c290858f0642 0x47c3ad855d0122 0x73c05540698076) (w 0x279434580a30666 0x19e408f803b01c2 0x1a408a811700e2 0x1e00e8015000e)) (q (w 0x1a63a480870e4d 0x29c36c80870dc1 0x1a410980c5014a 0xccc08b875b0aba) (w 0xee435c406980ae 0x1fe4b988eb06e6 0x223431a81b7059d 0x45405280a90386)))))))) (q (q (q (q (q (q (q (w 0x1c9c03f85a70a4e 0x20600183330e92 0x29c36c807f0dc1 0x15742ce80c5014a) (w 0x27f2046c0570426 0xdc415e83d5006a 0x1d6c08a80a5111a 0x19e422f8081011a)) (q (w 0x27c034805f00e2 0xd6001833300ae 0x18415583130d81 0x76c467833f0e4e) (w 0x1d0c3a486cf055e 0x1c00e803b0e6e 0x1d6c2ce85230f66 0x1cfa02fc015022a))) (q (q (w 0x1861bc871912e6 0x1b643618525014d 0x163c2ce805f00c2 0x38408a85210eb6) (w 0x5401d80350d16 0x1e003811f003a 0x195c2d385670bd9 0x11cc1dc83cd07b6)) (q (w 0xdcc167872905be 0x2a434586370386 0x84c05380a50172 0x1c37387510da2) (w 0x1e08f8015003a 0xa4a00ac4d1015d 0x291418582e50096 0x1e00a8006803b)))) (q (q (q (w 0x292a00ac0b70039 0x6cc1404007800e 0x1bc03b401d841e 0x149c2328118806b) (w 0xc2ce85f30b4e 0xc2415681228097 0x148c16e87b30af6 0x20a02fc119094a)) (q (w 0xc19984a70716 0x1be001890680d3 0x1d3c08d823b1589 0x2061e789bc80ef) (w 0x1ea013c12f004d 0x167403f408381ca 0xbc43ad873f011b 0x182048c0710232))) (q (q (w 0x1d6c3a1858f0b3a 0x1c44ec82f10a42 0x8f411680910d16 0x246266823f0106) (w 0x2443908b0105e1 0x133411e823f0106 0xb3c04086368107 0xea4239806f085a)) (q (w 0x270415e40818666 0xccc0e1888d0102 0xec009807b013e 0x2e434580a50152) (w 0x1ee26584cd0006 0x1da040c07f0691 0x1334040809180e2 0x20608a875b0b3a))))) (q (q (q (q (w 0x163c048806115ed 0x4543ad859d0a42 0x8b433c80810d16 0x19c0e4802680c3) (w 0x1dc0fa840100da 0x1c843918a3f0ebe 0x1edc2ef8061099a 0x20c03d81150a42)) (q (w 0xec01586790026 0x3841af4061845a 0x1b2c02b868b0fce 0x133411680610d86) (w 0x2434009802b0cf2 0x39424f40618006 0x7cc0ee808e80cf 0x10c0a4806d03ea))) (q (q (w 0xaa419983708087 0x47c35b82630872 0x1b6405280b90d16 0x524370822d0dca) (w 0x4c35d802b0cf2 0xc01d80610dbe 0x454021811880db 0x17a021c5270aa6)) (q (w 0x12941a282e7009a 0x98c203835f1592 0x1b6436d806d0d6e 0xac33c81490dc2) (w 0x18436f80130d76 0x22404a402b8076 0x9ea026c00307ce 0x14f40c8816b089e)))) (q (q (q (w 0x52413181170a46 0x1340338b1d0cf2 0x2e4054868b0c46 0x1aec01d86df014a) (w 0xc030802b0026 0xfe01f802a80bf 0x7d40b680010399 0x13f43db85350a86)) (q (w 0x5e410682170a42 0x2c241a88b0b1592 0xfc33c814904c6 0x19fc36d805f009a) (w 0x4c35d803b0dbe 0xac030822d0dca 0xabc03186c08003 0xddc1ba831311d6))) (q (q (w 0x600089a08057 0x193c03281ad1451 0x141201fc6510bee 0xc44c404d8416) (w 0x186001897e80bf 0xf52031c00307a5 0xc53540658006 0x1b600182bc80cf)) (q (w 0x1f0a03bc00310e9 0xc162407b8006 0x20e00180d28103 0x99a017c003005d) (w 0xc56140898006 0x24600180bc811f 0xe6a024c0030091 0xc1da40958006)))))) (q (q (q (q (q (w 0x26e0018724812f 0x14e204ec0030645 0xc2e1409f8006 0xe00181fe8147) (w 0x289a053c1870be1 0x61c0fe40ab830e 0x1260c38048815b 0x1aca057c1870585)) (q (w 0x155c2f040b1830e 0x268205ac413097a 0x279a000c001000e 0x2003c37900fa) (w 0xdd40b44001845a 0xc843d7800680fb 0x2de221818c800f 0x13a05ec7ad00fd))) (q (q (w 0x2043474047808e 0x3161198000809f 0x2063c3d90001 0x3f400040c982ea) (w 0x34e07d8000819f 0x206bc0f90001 0x94400040db849e 0x39e129800081c3)) (q (w 0x2074cb650001 0x91c00040eb83aa 0x186030800081db 0x2077c0c5099d) (w 0x1e6400040f392da 0x1de03b800081eb 0x11207bc7ab0001 0x1ec0004045818a)))) (q (q (q (w 0x2b6056800080f7 0x2047c08f0001 0x1f6c00040f98f9e 0x3f60fc800081f7) (w 0x13fa07fc1d10001 0x9e40004101818a 0x41e14180008207 0x2084c5e50001)) (q (w 0xcdc00040338066 0x2be0578000821f 0x2088c7e30001 0x31410241138f3a) (w 0x46e3c48000822b 0x2051c0a30001 0x354000411d8832 0x96062802481ab))) (q (q (w 0x200dc01b0001 0x314021400180aa 0x1b44113863e8087 0x442ce40558d9e) (w 0x18f2008c9e706f2 0x112c00887430e9a 0x8d404e828a8023 0xde405a409d8666)) (q (w 0x19c4337867509ba 0x19d42238742816b 0x1a2c15087e706f2 0x13e02785d8818b) (w 0x92015c02b12e5 0x16a2012c0b9006a 0x39a01ac0d3019e 0x125c03d40e78796))))) (q (q (q (q (w 0x11c4176407b8672 0x148c3ad88330aba 0x39e18d80e6823f 0x1ac4528851b0cc5) (w 0x28cc02241238d16 0x16c4422404582f6 0x1e4415d855d090e 0x28cc08a41258292)) (q (w 0x12243a7411582fa 0x52405c80710c0a 0xd9a093c6d1154a 0x49c33b412d854a) (w 0x132400681890e8a 0x49e07380e500a6 0x11343d380ed06f9 0xf9c076c4570596))) (q (q (w 0x1bcc0ec8106825f 0x42406980530e7e 0xf9c073812701da 0x1d3c243832c8263) (w 0x2e402981310292 0x39447785210bbe 0x4ce029807101ce 0xe4044802f0649)) (q (w 0x17142e48631059e 0x14c136819d0dea 0x6ac0058684805f 0x5240c7805d005e) (w 0x45c291853d0262 0x3cc099868b0012 0x34c067810901da 0x3941f3805301ae)))) (q (q (q (w 0x49a017c12701ce 0x114582405d8212 0x760d5801d0316 0x1a2a022c1bd0cd1) (w 0x3cc15380450112 0x9542c2825b0c36 0x202429f84dd0422 0x6ac0a4818f0302)) (q (w 0x1422022c0530cc6 0x6ac0c5801d022a 0x1eb42e3802a803b 0x14fc3bb802b8b0a) (w 0x82433482c1003a 0x1a2c1778125041e 0x19c4022800900d6 0x34c06780ed0b4a))) (q (q (w 0x19bc0a4805d0cc6 0x14c01786590cd6 0x7609380e707ce 0x14c36581d90205) (w 0x34c08486bd000a 0x49c00e865f025e 0x1a0a00ec0e700a6 0x72017c12b010a)) (q (w 0xdcc321401d8076 0xb8406487c0808b 0x1294173815280bb 0x18fa042c24d06be) (w 0xf0c16d83b9011e 0x169c2c3842311d6 0x1a141dc8060811f 0xcbc025809711d6))))))) (q (q (q (q (q (q (w 0x1a7c08d809f06aa 0x4c37a86b10dda 0x74029803b0092 0x25c00788008097) (w 0x40c1aa80fd10e6 0x124004803d0236 0x7401d804b00a6 0xfe4437404b801a)) (q (w 0x22432d8625040e 0x284043832f054e 0x4c37c86ed0102 0x17427380da8103) (w 0x1760648061019e 0x46c04083cb0205 0x7402580530012 0x26006803d0076))) (q (q (w 0x1dc4312837311c5 0x21c0a5852b014e 0x1ac437686eb14a2 0x3600986f30dea) (w 0x2c08e810700a5 0x174006803d003a 0xec00e800900a6 0x5942c381bc801b)) (q (w 0xbcc394871b00e2 0x1a9c39d874b0df6 0x14c264800d0e8a 0x2401d801d0026) (w 0x1bac1bc8172801b 0x1bcc37a86f90dda 0x14c1e581068097 0x7401e80130096)))) (q (q (q (w 0x268400680090076 0x69402885ba8013 0x1674006c047033e 0xb4004401d8aba) (w 0x2c2c3e987188013 0x22c15780148097 0x4c04886ec802b 0x17618d80c680a3)) (q (w 0x22ba030c43701c1 0xabc096408186f6 0x2455d842a8113 0x2c06680ac8117) (w 0x14c01d801b00d2 0x182034c08b0012 0x32c50c810f00f6 0xccc258849f00ee))) (q (q (w 0x112030c0690012 0x2413580ef0046 0x1eb401780530356 0x1e442ae85650eee) (w 0x184011c0310cb6 0x1a403c84d100a6 0x1b2017c009007a 0x244df8ab30666)) (q (w 0x2401e8023005e 0x14c034807909a2 0x9400281188047 0xaa41b285950a4e) (w 0x268439980ab0282 0x24029845d07ca 0xd2400f40258d16 0x574338865d0d96))))) (q (q (q (q (w 0xbe03c865b0a1e 0xbc012c00b0049 0x8c345810b153a 0x8e016806900a6) (w 0x198c35e83690de5 0x6ac0a3402f8c4a 0x196c10381128063 0x1db40ae404580a2)) (q (w 0x39407c40518cd2 0x1c42d1859702d6 0x14c0d5800900a2 0x4038826480a3) (w 0x14410386d7015e 0xf400480530356 0x3fa022c009008a 0x1c4004811701ca))) (q (q (w 0xec022405180a6 0x8e0348023005a 0x1bb4312869f0fb9 0x1860858030808b) (w 0x2764412875b0039 0x1cbc34d874b0d96 0x18432e87230c62 0x1da2030c10b0d16)) (q (w 0x5ec0f08833016e 0x1ea4291812902d6 0x1c45858b0909ee 0x14c0d583fb0012) (w 0x14c0228061063a 0x42c34589a10046 0xa62598029137e 0x42c0148a9d0049)))) (q (q (q (w 0x23c3684025937e 0x1c40c08aa9147e 0xa601887910ace 0x1eb4014807f0cd1) (w 0x8c01787910aca 0x2401e8053004a 0x43406b80028053 0x1af4312824d0772)) (q (w 0xf402986630dda 0x23451f40038012 0x14c5858b090eb6 0x21c2ea40318012) (w 0xc405283330386 0x14c03881ab0012 0x84432f4045807a 0xc02280618c36))) (q (q (w 0xe01280230052 0x16740bc8505008d 0x5243ad82231592 0x1e7c10a820b0152) (w 0x1bec35886f3005e 0x1bbc37686bd0c4a 0x1d12014c6630d06 0x524317872b001a)) (q (w 0x1c44128351147e 0x2c2c3ad859d0aba 0x188400686d0805f 0x8401786c50d86) (w 0x1d6c29e855d0b3a 0x1c44128b0b0a46 0x7cc3e2801c801b 0xb4001402f8f96)))))) (q (q (q (q (q (w 0x3600680528007 0x19bc33b8149005d 0x19ac30d86690cbe 0x36029800d0cb2) (w 0x14c10880890c5d 0xbe2ef858f0f6e 0x1b0c31081c50d91 0x2c2c290802f008b)) (q (w 0x42c006806100a6 0x14c01480030d16 0xa42001c0250046 0xccc39a86850066) (w 0x52c37580490222 0x1ac437980530012 0x14c33186ed0c4a 0x72006c0030076))) (q (q (w 0x35c32486190c96 0x9f4140825501f6 0x843ad855d114a 0x1c402885230a7a) (w 0x35200ec0530012 0x50413a819102d6 0x14c00480f70002 0x84103801c8043)) (q (w 0x1c402885230a7a 0x159200ec0530d52 0x240298791017a 0x9601686708043) (w 0x92010c6690042 0x96029837b02ba 0x186c01280210ccd 0x5ac0b740218cd2)))) (q (q (q (w 0x19c413a81ab01aa 0x4016814104aa 0x74010820701ee 0xc0298009001a) (w 0x1ac01340018046 0x19a400386748007 0x21a003c44d0cbe 0x19bc390800d80e2)) (q (w 0x424000401d80a6 0x12c4218810e8043 0x70c13580671566 0x2419980010026) (w 0xf6c005868e8047 0x2405480430b4e 0x34315402580a6 0xee44d08025001b))) (q (q (w 0xd54031806f01a6 0x740118373071a 0x14c01d833300ee 0x2402c802d007a) (w 0x5140d1804c8047 0xc41ac80850082 0x2a4029831300e2 0x4c0118056804b)) (q (w 0x1d7a011c0090002 0x16e420083ed004a 0x52400480a90086 0x2741f0800d00a6) (w 0x4c1998077003a 0xf4029803b0042 0x8c0048001005a 0x19d43398668801b))))) (q (q (q (q (w 0xec006861b0cde 0x15c011802d007a 0x3600080130012 0x163c1bd87530495) (w 0x1c82010c1930a42 0x163c2ef80210112 0x14c0c985210f6e 0xee404a40218d16)) (q (w 0x18bc3158071080e 0x1a2c02980210c62 0x19a416080808043 0x112011c61b05de) (w 0x14c01680230042 0x4c006810b0d16 0x14a000c03b0002 0x24142400d8112))) (q (q (w 0x5e0008009002e 0x9dc1dc84070b49 0x1ae403b8021814a 0xccc0e1805b007a) (w 0x402984c10722 0x1d5c42240238012 0x1104177867103d2 0x6ac41440258172)) (q (w 0x1bb451f8b010e46 0x43420340298cd2 0x27643b28844805f 0x19c432e81770e7e) (w 0x6ac189811e8063 0x81c26384111616 0xbe01781ab028e 0x18e40f482c10305)))) (q (q (q (w 0x3c2017c02f0cee 0x7c414813f0412 0xd2439780310067 0x19c437a865d0d36) (w 0x14c0048029005e 0x6ac03587b4805f 0x19a433882c1004e 0x2cc05d80250cc6)) (q (w 0x2402980b90882 0x2641af86f6804b 0xe4c16f808301ca 0x94014802f06e6) (w 0x8c345800100a6 0x57a012c03b002e 0x1b0c36886cb0786 0x19ec36286bd0c7e))) (q (q (w 0x5c02980250cbe 0x48c1948086804b 0x562013c0530d62 0x131c20880190626) (w 0x9c0d58147040e 0x6601d868b00a6 0xae2db85b10055 0x16b426381390b35)) (q (w 0xcb406e813f0822 0x19dc33782ab0056 0xa400c866b0cc6 0x8c34580530012) (w 0xcb200cc03b002e 0x6ac01587b50006 0x2ec33186690582 0x6405c84410166))))))))) (q (q (q (q (q (q (w 0x1a2c01d80530012 0x2e401940038046 0x1a6c1a4872f0062 0x2433886f50cba) (w 0xf34051401980a6 0x1a2c0018018805f 0xbc1c9803b0046 0x592001c001004a)) (q (w 0x1b2c002808f0356 0x1b1435e86c30da2 0x14c001865f0cf6 0x3040394003802e) (w 0x12d411581110036 0x5e004800101d2 0xccc02d807700e9 0x8e00480010982))) (q (q (w 0xe00b802d0005 0x70c13580210d71 0xccc03b800100a6 0xf6c58040178012) (w 0x149c3d681e9022e 0x21142dc85b70ace 0xf8406182910552 0xee4072809d0516)) (q (w 0xbc037805f00ca 0xdcc167838f05be 0x2fc03b801d002e 0x40048333007a) (w 0x8601d80530006 0x51c1098af71611 0x2e401480270356 0x19a2012c68b00a6)))) (q (q (q (w 0x1a2c00c8025016a 0x66001803b0042 0x6ac22282d50d15 0x1b3c36586c9000a) (w 0x6435e86c300ae 0xc01d800900a6 0x1be402586f2800b 0x51c01b84ba8033)) (q (w 0x84c1bc80d901c6 0x1c402082ab0e86 0x2e458585210ed6 0xd4403e83648043) (w 0x840a482af01ba 0x314194809f061e 0x2c2c290858f0bbe 0x1a2c05c805300e2))) (q (q (w 0x2e423180530032 0xc00289770d16 0x28fc1a840198076 0x14c05c80190a4a) (w 0xc00289770d16 0x4140f240198076 0x1c1bc867701be 0x198c26e86690cea)) (q (w 0x25dc34584570032 0x45a002c003000a 0x167429385f3002a 0x144f240078b4e) (w 0x6c005804e800b 0xec00180050222 0x1f6400640038012 0x10c2dc85951616))))) (q (q (q (q (w 0x1600480530172 0x8340d080930201 0xa006c7610286 0x3c14540158212) (w 0x14578400f8012 0x8c4d0868b0382 0x1ba002c0030076 0x127401c82cf01a2)) (q (w 0x1dc01e828b002e 0x2419980bf005a 0xc090803b002a 0x3d200cc0050002) (w 0x3c00480eb00f6 0x2e4025400f8016 0x19f434785d90037 0x1a2c029800b006a))) (q (q (w 0x33c06980030026 0xec0028019001e 0xac201400b802a 0x19c417781490826) (w 0x197c334866f0cea 0xc009803b00a6 0x1a2c002800b001f 0x6c288400b8032)) (q (w 0x173c4d08aaf15e2 0xec029800b04be 0x6434580050002 0x269401f400b8006) (w 0x148c3ad853d0b3a 0x19bc37886708033 0x290c00c89d90bf2 0x95c2dc88448033)))) (q (q (q (w 0x17c14880e50552 0x52416783e10186 0x7400b809d0516 0xccc05f803d00ee) (w 0x54000800900ae 0x14029800b1486 0x600180130076 0x4406b83290135)) (q (w 0x2c42258a430032 0xc00980530016 0x1f9c0fd40118076 0x3c00886cb0d92) (w 0x1452180150d52 0x2c000868b0162 0xec001801300a6 0x17e4168866e8003))) (q (q (w 0x167429385f313b2 0x174001400f8b4e 0x3e00785588023 0x1524584800d003d) (w 0x1c9c51f80b913b2 0x1c7434686090e42 0x54004800f0cd2 0x1a2c029800b1486)) (q (w 0x4c002803b12ee 0x2600180010022 0x1b2402a80070095 0x197c33d86c30d9e) (w 0x2c52180150012 0xec4bb868b00a6 0x40088013000a 0x6)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h64 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨Z401,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2919 61),Z3986⟩,⟨Z671,(R u98 Z1950 98),Z3325,Z4088⟩,⟨(R u18 Z1088 18),Z2236,Z3683,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z101 1),Z1413,Z2681,Z3923⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2978,Z4012⟩,⟨Z820,Z2053,Z3463,(R Z4135 u112 112)⟩,⟨Z1185,(R u109 Z2307 109),Z3761,Z1185⟩⟩,⟨⟨(R u1 Z195 1),(R Z1468 u31 31),(R (R u117 Z2752 117) u125 125),Z3945⟩,⟨Z546,(R u34 Z1800 34),(R (R Z3118 u123 123) u128 128),Z4039⟩,⟨Z917,(R u34 Z2122 34),Z3543,Z4155⟩,⟨(R (R Z1230 u84 84) u86 86),Z2344,Z3813,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨Z308,Z1514,(R u127 Z2850 127),(R Z3965 u79 79)⟩,⟨Z612,(R u117 (R u109 Z1898 109) 117),(R Z3203 u64 64),Z4061⟩,⟨(R u18 Z981 18),(R (R Z2191 u47 47) u59 59),Z3616,(R u18 Z981 18)⟩,⟨(R u18 Z1299 18),Z2488,Z3863,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1395,(R Z2641 u123 123),(R Z3909 u112 112)⟩,⟨(R u1 Z414 1),(R (R Z1655 u95 95) u128 128),(R u61 Z2931 61),Z3995⟩,⟨(R Z695 u16 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3335,Z4099⟩,⟨(R Z1150 u31 31),Z2252,Z3697,(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z118 65),Z1427,(R u117 Z2729 117),Z3929⟩,⟨Z518,Z1746,Z2997,Z4016⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3488,(R Z4140 u112 112)⟩,⟨Z1190,(R u109 Z2315 109),Z3765,Z1190⟩⟩,⟨⟨(R u1 Z211 1),Z1490,(R Z2776 u53 53),(R Z3952 u112 112)⟩,⟨Z558,(R u34 Z1813 34),(R u63 (R u61 Z3125 61) 63),Z4044⟩,⟨Z935,(R u34 Z2134 34),Z3561,Z4163⟩,⟨Z1247,(R u109 Z2362 109),Z3828,Z1247⟩⟩,⟨⟨(R u39 Z315 39),Z1529,(R (R Z2880 u55 55) u64 64),(R (R Z3972 u79 79) u112 112)⟩,⟨Z620,(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),Z4065⟩,⟨(R u18 Z985 18),(R Z2217 u123 123),Z3620,(R u18 Z985 18)⟩,⟨(R u18 Z1306 18),Z2541,Z3869,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1400,Z2647,Z3914⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),Z2958,Z4002⟩,⟨Z735,(R u39 Z2016 39),Z3395,Z4117⟩,⟨(R (R Z1155 u31 31) u55 55),Z2259,Z3721,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1446 u84 84) u90 90),(R u117 Z2738 117),Z3936⟩,⟨Z525,Z1770,(R Z3017 u90 90),Z4023⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2096 109),Z3496,Z4146⟩,⟨Z1199,(R (R u109 Z2325 109) u125 125),Z3784,Z1199⟩⟩,⟨⟨(R u65 Z231 65),(R Z1498 u125 125),(R u117 Z2787 117),Z3957⟩,⟨(R Z564 u79 79),(R u98 Z1828 98),Z3177,Z4049⟩,⟨Z961,(R u98 Z2148 98),Z3578,Z4167⟩,⟨Z1274,Z2374,Z3832,Z1274⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1547 u86 86) u90 90),(R (R Z2884 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨(R Z643 u45 45),(R u34 Z1923 34),(R Z3228 u125 125),Z4072⟩,⟨(R u117 Z1064 117),(R Z2222 u123 123),Z3637,(R u117 Z1064 117)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3875,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,Z2671,Z3918⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z4006⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2025,Z3449,Z4122⟩,⟨(R Z1180 u95 95),(R Z2275 u112 112),Z3747,(R Z1180 u95 95)⟩⟩,⟨⟨Z172,(R u61 Z1457 61),(R (R u117 Z2747 117) u125 125),(R Z3940 u79 79)⟩,⟨Z531,Z1792,(R (R Z3093 u59 59) u64 64),Z4032⟩,⟨(R u18 Z891 18),(R u109 Z2109 109),Z3536,Z4150⟩,⟨Z1217,Z2329,Z3792,Z1217⟩⟩,⟨⟨(R u65 Z239 65),Z1503,(R u127 Z2837 127),(R Z3961 u79 79)⟩,⟨Z597,(R u98 Z1840 98),(R u61 Z3185 61),(R Z4056 u112 112)⟩,⟨(R Z965 u84 84),(R u98 Z2158 98),Z3602,(R Z965 u84 84)⟩,⟨(R Z1285 u90 90),(R (R Z2456 u47 47) u64 64),Z3854,(R Z1285 u90 90)⟩⟩,⟨⟨Z363,Z1617,(R Z2909 u128 128),Z3982⟩,⟨(R u109 Z654 109),(R u98 Z1942 98),Z3318,Z4077⟩,⟨(R u18 Z1077 18),Z2229,Z3661,(R u18 Z1077 18)⟩,⟨Z1370,(R u98 (R u82 Z2587 82) 98),(R Z3897 u79 79),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨Z402,Z1643,Z2922,Z3987⟩,⟨Z677,(R u39 Z1965 39),Z3327,Z4091⟩,⟨(R u18 Z1089 18),Z2240,Z3684,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1415,(R Z2696 u84 84),Z3924⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1740 98),Z2989,Z4013⟩,⟨(R (R Z826 u79 79) u112 112),Z2056,Z3464,(R Z4137 u112 112)⟩,⟨Z1186,(R u109 Z2309 109),Z3762,Z1186⟩⟩,⟨⟨(R u1 Z205 1),Z1478,Z2753,Z3946⟩,⟨Z547,(R u34 Z1810 34),(R (R Z3119 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨Z922,(R u34 Z2125 34),Z3553,Z4156⟩,⟨(R (R Z1231 u84 84) u86 86),Z2345,Z3816,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u39 Z309 39),Z1515,Z2859,(R Z3966 u79 79)⟩,⟨Z616,Z1905,Z3221,Z4062⟩,⟨(R u18 Z982 18),(R (R Z2193 u47 47) u59 59),Z3617,(R u18 Z982 18)⟩,⟨(R u18 Z1302 18),(R Z2513 u53 53),Z3864,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1397,(R Z2642 u123 123),Z3910⟩,⟨(R u1 Z417 1),(R (R Z1656 u95 95) u128 128),Z2932,Z3996⟩,⟨Z701,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3337,Z4101⟩,⟨(R (R Z1151 u31 31) u55 55),Z2253,Z3706,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z125 65),Z1430,(R u117 Z2730 117),(R Z3931 u112 112)⟩,⟨Z519,(R u39 Z1751 39),Z3003,Z4017⟩,⟨(R u18 (R u1 Z836 1) 18),Z2068,Z3489,Z4141⟩,⟨Z1191,(R u109 Z2317 109),Z3771,Z1191⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),(R Z2778 u53 53),Z3953⟩,⟨(R Z559 u79 79),(R u34 Z1814 34),(R u63 (R u61 Z3128 61) 63),Z4046⟩,⟨Z936,(R u34 Z2135 34),Z3572,Z4164⟩,⟨Z1248,(R u109 Z2363 109),Z3829,Z1248⟩⟩,⟨⟨(R u39 Z316 39),Z1530,(R (R Z2881 u55 55) u64 64),(R Z3973 u79 79)⟩,⟨Z621,(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),Z4068⟩,⟨Z1023,Z2218,Z3632,Z1023⟩,⟨Z1341,(R u34 (R u18 Z2551 18) 34),Z3870,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1401,Z2652,Z3915⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4003⟩,⟨(R (R Z746 u16 16) u47 47),(R u39 Z2019 39),Z3437,Z4118⟩,⟨Z1167,Z2265,Z3722,Z1167⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R u117 Z2739 117),Z3937⟩,⟨Z528,Z1780,Z3071,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2102 109),Z3505,Z4147⟩,⟨Z1200,(R (R u109 Z2326 109) u125 125),Z3787,Z1200⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2793,Z3958⟩,⟨Z565,(R u98 Z1836 98),(R u61 Z3182 61),Z4050⟩,⟨Z962,(R u98 Z2151 98),Z3579,Z962⟩,⟨Z1277,Z2375,Z3847,Z1277⟩⟩,⟨⟨Z329,(R (R Z1551 u86 86) u90 90),Z2898,(R Z3978 u79 79)⟩,⟨(R u109 Z651 109),(R u98 Z1932 98),(R u127 Z3260 127),Z4073⟩,⟨(R u117 Z1065 117),Z2223,Z3639,(R u117 Z1065 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3881,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1406,Z2673,(R Z3919 u79 79)⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z2965,Z4009⟩,⟨(R (R Z750 u31 31) u47 47),Z2026,Z3452,Z4123⟩,⟨(R Z1181 u95 95),(R u109 Z2303 109),Z3756,(R Z1181 u95 95)⟩⟩,⟨⟨Z174,(R u61 Z1465 61),(R (R u117 Z2748 117) u125 125),Z3941⟩,⟨Z532,(R (R Z1794 u97 97) u103 103),(R (R Z3094 u59 59) u64 64),Z4034⟩,⟨(R u18 Z896 18),(R Z2114 u97 97),Z3539,Z4151⟩,⟨Z1218,Z2341,Z3794,Z1218⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1504,(R u127 Z2841 127),(R Z3962 u79 79)⟩,⟨Z598,Z1852,(R u61 Z3186 61),Z4057⟩,⟨(R Z966 u84 84),(R u98 Z2160 98),Z3613,(R Z966 u84 84)⟩,⟨(R Z1286 u90 90),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3858,(R Z1286 u90 90)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z1628 u31 31) u64 64),(R Z2910 u128 128),Z3983⟩,⟨(R u109 Z663 109),(R u98 Z1943 98),Z3321,Z4078⟩,⟨(R u18 Z1081 18),Z2230,Z3665,(R u18 Z1081 18)⟩,⟨Z1381,Z2594,Z3898,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3903⟩,⟨Z406,Z1646,(R u61 Z2929 61),Z3988⟩,⟨Z681,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3328,Z4095⟩,⟨(R u18 Z1093 18),Z2241,Z3686,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z116 65),Z1418,(R Z2697 u84 84),Z3925⟩,⟨Z512,(R u98 Z1742 98),Z2990,Z4014⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2058 u103 103) u112 112),Z3465,(R Z4138 u112 112)⟩,⟨Z1187,(R u109 Z2311 109),Z3763,Z1187⟩⟩,⟨⟨(R u1 Z206 1),Z1479,Z2767,Z3947⟩,⟨Z548,(R u34 Z1811 34),(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨Z924,(R u34 Z2128 34),Z3559,Z4157⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z2354 u45 45),Z3823,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u39 Z310 39),Z1516,Z2875,(R Z3967 u79 79)⟩,⟨Z618,(R u34 Z1906 34),Z3222,Z4063⟩,⟨(R u18 Z983 18),(R (R Z2195 u47 47) u59 59),Z3618,(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),(R u117 Z2525 117),Z3866,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1398,(R Z2645 u123 123),Z3911⟩,⟨(R u1 Z421 1),(R (R Z1657 u95 95) u128 128),Z2946,(R Z3999 u112 112)⟩,⟨Z713,Z2011,Z3339,(R Z4115 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3716,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),Z1439,(R u117 Z2732 117),Z3933⟩,⟨Z522,(R u39 Z1752 39),(R Z3015 u90 90),Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2089 u45 45),Z3493,Z4142⟩,⟨Z1192,(R u109 Z2320 109),Z3773,Z1192⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1496 u95 95) u125 125),(R u117 Z2781 117),Z3954⟩,⟨(R Z560 u79 79),(R u98 Z1826 98),(R u63 (R u61 Z3137 61) 63),Z4047⟩,⟨Z938,(R u34 Z2137 34),Z3575,Z4165⟩,⟨Z1260,(R u109 Z2364 109),Z3830,Z1260⟩⟩,⟨⟨Z317,Z1536,(R Z2882 u55 55),(R Z3974 u79 79)⟩,⟨Z630,(R u34 Z1918 34),(R (R Z3226 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨(R Z1048 u53 53),(R Z2219 u123 123),Z3633,(R Z1048 u53 53)⟩,⟨Z1349,(R u34 (R u18 Z2557 18) 34),Z3872,Z1349⟩⟩⟩,⟨⟨⟨Z88,Z1402,Z2654,Z3916⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4004⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z2020 39),Z3439,Z4120⟩,⟨(R Z1177 u95 95),Z2269,Z3724,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1454 61),(R u117 Z2742 117),Z3938⟩,⟨Z529,Z1781,Z3091,Z4027⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2103 109),Z3517,Z4148⟩,⟨Z1202,(R (R u109 Z2327 109) u125 125),Z3789,Z1202⟩⟩,⟨⟨(R u65 Z237 65),Z1500,(R Z2805 u86 86),Z3959⟩,⟨(R Z588 u16 16),(R u98 Z1837 98),(R u61 Z3183 61),Z4051⟩,⟨Z963,(R u98 Z2154 98),Z3582,Z963⟩,⟨Z1280,(R Z2381 u112 112),Z3848,Z1280⟩⟩,⟨⟨Z332,(R (R Z1552 u86 86) u90 90),(R Z2906 u128 128),(R Z3979 u79 79)⟩,⟨Z652,(R u98 Z1936 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4075⟩,⟨(R u117 Z1069 117),Z2224,Z3641,(R u117 Z1069 117)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3895,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1407,Z2678,Z3920⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2966,Z4010⟩,⟨Z814,Z2028,Z3460,(R Z4133 u112 112)⟩,⟨Z1182,(R u109 Z2304 109),Z3758,Z1182⟩⟩,⟨⟨Z185,(R u61 Z1466 61),(R (R u117 Z2750 117) u125 125),Z3942⟩,⟨Z541,(R (R Z1795 u97 97) u103 103),(R (R Z3096 u59 59) u64 64),Z4035⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3540,Z4152⟩,⟨Z1228,Z2342,Z3799,Z1228⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1512,(R u127 (R u117 Z2843 117) 127),(R Z3963 u79 79)⟩,⟨Z603,(R (R Z1877 u45 45) u53 53),(R u61 Z3187 61),Z4058⟩,⟨(R Z967 u84 84),Z2170,Z3614,(R Z967 u84 84)⟩,⟨(R u18 Z1290 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3860,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2912,Z3984⟩,⟨(R u109 Z664 109),(R u98 Z1948 98),Z3323,Z4081⟩,⟨(R u18 Z1083 18),Z2233,Z3670,(R u18 Z1083 18)⟩,⟨(R Z1388 u95 95),Z2604,Z3899,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,Z2623,Z3904⟩,⟨(R u1 Z411 1),(R (R Z1654 u95 95) u128 128),(R u61 Z2930 61),Z3991⟩,⟨(R Z694 u16 16),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3333,Z4097⟩,⟨Z1129,Z2242,Z3688,Z1129⟩⟩,⟨⟨(R u65 Z117 65),Z1426,(R Z2699 u84 84),Z3926⟩,⟨Z513,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2992,Z4015⟩,⟨Z830,(R (R Z2059 u103 103) u112 112),Z3467,(R Z4139 u112 112)⟩,⟨Z1189,(R u109 Z2313 109),Z3764,Z1189⟩⟩,⟨⟨(R u1 Z207 1),Z1481,Z2768,Z3950⟩,⟨Z554,(R u34 Z1812 34),(R (R Z3122 u123 123) u128 128),Z4043⟩,⟨Z934,(R u34 Z2132 34),Z3560,Z4162⟩,⟨Z1235,(R u109 Z2361 109),Z3826,Z1235⟩⟩,⟨⟨Z314,Z1525,Z2878,(R Z3970 u79 79)⟩,⟨Z619,(R u34 Z1910 34),Z3223,Z4064⟩,⟨(R u18 Z984 18),(R (R Z2196 u47 47) u59 59),Z3619,(R u18 Z984 18)⟩,⟨(R u18 Z1305 18),(R Z2538 u97 97),Z3868,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,(R Z2646 u123 123),Z3912⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),Z2948,(R Z4000 u112 112)⟩,⟨Z722,(R u39 Z2013 39),Z3341,Z4116⟩,⟨(R (R Z1154 u31 31) u55 55),Z2258,Z3719,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1442 u84 84) u90 90),(R u117 Z2736 117),Z3934⟩,⟨Z524,(R u39 Z1763 39),(R Z3016 u90 90),Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2091 109),Z3495,Z4145⟩,⟨Z1196,(R (R u109 Z2323 109) u125 125),Z3774,Z1196⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1497 u95 95) u125 125),(R u117 Z2782 117),Z3955⟩,⟨(R Z561 u79 79),(R u98 Z1827 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4048⟩,⟨Z960,(R u98 Z2145 98),Z3577,Z4166⟩,⟨Z1273,(R u109 Z2365 109),Z3831,Z1273⟩⟩,⟨⟨(R u39 Z318 39),Z1542,(R (R Z2883 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨Z632,(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),Z4071⟩,⟨Z1063,(R Z2221 u123 123),Z3635,Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3874,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1403,Z2670,Z3917⟩,⟨(R u65 Z443 65),(R u34 Z1723 34),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u39 Z2021 39),Z3445,Z4121⟩,⟨(R Z1179 u95 95),(R Z2271 u112 112),Z3745,(R Z1179 u95 95)⟩⟩,⟨⟨Z139,(R u61 Z1456 61),(R u117 Z2745 117),Z3939⟩,⟨Z530,Z1782,(R (R Z3092 u59 59) u64 64),Z4030⟩,⟨(R u82 (R u65 Z866 65) 82),Z2106,Z3525,Z4149⟩,⟨Z1216,(R (R u109 Z2328 109) u125 125),Z3791,Z1216⟩⟩,⟨⟨(R u65 Z238 65),Z1501,(R u127 (R u117 Z2834 117) 127),Z3960⟩,⟨(R Z590 u16 16),(R u98 Z1839 98),(R u61 Z3184 61),Z4054⟩,⟨(R Z964 u84 84),(R u98 Z2157 98),Z3591,(R Z964 u84 84)⟩,⟨(R Z1282 u90 90),(R u127 (R u109 Z2420 109) 127),Z3849,(R Z1282 u90 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1606,(R Z2907 u128 128),(R Z3980 u79 79)⟩,⟨(R u109 Z653 109),(R u98 Z1937 98),Z3317,Z4076⟩,⟨(R Z1070 u86 86),Z2228,Z3644,(R Z1070 u86 86)⟩,⟨Z1369,(R u98 (R u82 Z2586 82) 98),Z3896,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1412,Z2679,Z3921⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z2968,Z4011⟩,⟨Z815,Z2031,Z3462,(R Z4134 u112 112)⟩,⟨Z1184,(R u109 Z2306 109),Z3760,Z1184⟩⟩,⟨⟨Z194,(R u61 Z1467 61),(R (R u117 Z2751 117) u125 125),Z3944⟩,⟨Z542,Z1799,Z3111,Z4036⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u34 Z2119 34),Z3542,Z4154⟩,⟨(R (R Z1229 u84 84) u86 86),Z2343,Z3800,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z300,Z1513,(R u127 (R u117 Z2847 117) 127),(R Z3964 u79 79)⟩,⟨Z610,(R u117 (R u109 Z1886 109) 117),Z3196,Z4059⟩,⟨(R u18 Z972 18),Z2179,Z3615,(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3861,(R u18 Z1297 18)⟩⟩,⟨⟨Z400,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z2918 61),Z3985⟩,⟨(R Z665 u79 79),(R u98 Z1949 98),Z3324,(R Z4085 u112 112)⟩,⟨(R u18 Z1087 18),Z2235,Z3680,(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3900,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
