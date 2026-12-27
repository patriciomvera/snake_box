import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2484400 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 133053792796736) (lf 286731) (lf 286731)) (lf 15637815465) (lf 5436416009) (lf 134706483716275)) (node (lf 1171471) (lf 1071953480082866318) (lf 12470512450370236071954) (lf 1958111)) (node (lf 47832447000599) (lf 16443154581) (lf 68725987057749) (lf 3178861)) (node (lf 213006) (lf 68723839311917) (lf 108807751456828358694338600) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 16241279062) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 13758980235) (lf 112434528969722038816768052)) (node (lf 95667176464518) (lf 106114751783085) (lf 16443449557) (lf 3326235)) (node (lf 396330512580509704) (lf 100617260679318) (lf 53332488683600) (lf 100065222246416)) (node (lf 1859747) (lf 106115557073053) (lf 131407546245291) (lf 16241680498))) (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 13758980237) (lf 2039929)) (node (lf 7674638256168252850312) (lf 63225878437907) (lf 48934106603545) (lf 3162419)) (node (lf 3959660571) (lf 94298575369917379513745432) (lf 860261) (lf 95667712540696)) (node (lf 30239724199943) (lf 106115489988768) (lf 68726792478765) (lf 136351119769646))) (node (node (lf 13624254603) (lf 25841409253391) (lf 663625) (lf 68727329366077)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 119311240331416) (lf 3162443)) (node (lf 414364153013288980) (lf 103366643826858) (lf 128108608643239) (lf 95667980976156)) (node (lf 127005875298439) (lf 125358554317000) (lf 7315726417) (lf 12482953274)))) (node (node (node (node (lf 1204359) (lf 786499) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 15638012103) (lf 134156727894194)) (node (lf 139279) (lf 35737416622125) (lf 1744981) (lf 3195139)) (node (lf 3691175943) (lf 31339772796951) (lf 68725987057693) (lf 3285391)) (node (lf 106113677893785) (lf 95509714830349899516968988) (lf 1049465172316979368) (lf 12885426211))) (node (node (node (lf 13355786375) (lf 1876064) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 1679437) (lf 136905641320661)) (node (lf 216182128902242312) (lf 106114751783057) (lf 16443416725) (lf 3260709)) (node (lf 119307280507029) (lf 35737953558553) (lf 6510280784) (lf 9664380944)) (node (lf 1482915) (lf 139100905906333) (lf 131407411962059) (lf 16912769148))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 8707854109071898132620) (lf 66527500640313)) (node (lf 1812127763) (lf 102816619602099) (lf 66526426882121) (lf 3211577)) (node (lf 3959644171) (lf 33539064487979) (lf 1908965) (lf 10201096216)) (node (lf 88858040197222780681601030) (lf 12953452704) (lf 110016824868412175078228012) (lf 12214362166))) (node (node (lf 11476885643) (lf 26391433494542) (lf 6510223437) (lf 68727262249020)) (node (lf 1220629) (lf 4094074931) (lf 14832787659) (lf 3277139)) (node (lf 103914386186389) (lf 1548349) (lf 1071984270166999206) (lf 10469531676)) (node (lf 8486322024707295297670) (lf 56629748359175) (lf 7248609360) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 14564270217) (lf 2007157)) (node (lf 3154239499) (lf 35737416622097) (lf 6241853525) (lf 3293443)) (node (lf 100615582834835) (lf 30790016974870) (lf 16980353237) (lf 3252619)) (node (lf 105563922071696) (lf 139101174472891) (lf 59930564976683) (lf 786467))) (node (node (node (lf 11208417415) (lf 16643981408) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 6241787981) (lf 134706483601589)) (node (lf 360314359609655304) (lf 864788446778294416) (lf 47834326425623) (lf 3211559)) (node (lf 720660063086346376) (lf 66524279136281) (lf 106994141352965631956762658) (lf 126453501706256)) (node (lf 1482925) (lf 9298023808193998979228) (lf 1071986469458690218) (lf 11677491246))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 5369315398) (lf 66527433523256)) (node (lf 5570256915) (lf 133603213615283) (lf 53332287332377) (lf 3326269)) (node (lf 102814874558603) (lf 32989308665898) (lf 57731273482279) (lf 15369175064)) (node (lf 96218610196615) (lf 811075) (lf 139104127393965) (lf 15369420854))) (node (node (lf 86321394720907) (lf 131403519221931) (lf 6510223377) (lf 139104664395965)) (node (lf 117108525703317) (lf 7852204085) (lf 14967005339) (lf 3244381)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 1908841) (lf 15369207836)) (node (lf 3825606697) (lf 15436677319) (lf 1990771) (lf 138550948364346)))) (node (node (node (node (lf 4764803079) (lf 827478) (lf 4764803079) (lf 4764803079)) (lf 90068884478223274941366282) (lf 7181279307) (lf 68727329415253)) (node (lf 96216999387275) (lf 35737416572945) (lf 14564368595) (lf 3293449)) (node (lf 100065759912070) (lf 100617260679318) (lf 16980353181) (lf 85771570872336)) (node (lf 811043) (lf 139100906021037) (lf 59380809154602) (lf 15436374118))) (node (node (node (lf 9740205152083120300038) (lf 15704342629) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417261) (lf 6241755149) (lf 9298276040563618513076)) (node (lf 114910844559497) (lf 63225878454323) (lf 47834259308566) (lf 3309867)) (node (lf 972865490711117960) (lf 35737953443865) (lf 1089997568963535010) (lf 138548129792016)) (node (lf 1368103) (lf 4362567736) (lf 1941613) (lf 15369355310))) (node (node (node (lf 5033517067) (lf 138554706460786) (lf 5033517067) (lf 5033517067)) (lf 1433647) (lf 1712209) (lf 16712106200)) (node (lf 12013707411) (lf 133603213598867) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 12550627467) (lf 103916399648939) (lf 57181517660198) (lf 136349643374616)) (node (lf 127004935774343) (lf 1745097) (lf 16040943847) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 131403384971431) (lf 1728595) (lf 139104597278908)) (node (lf 30238247673875) (lf 12148170901) (lf 122060556288154) (lf 3309923)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 66527500755017) (lf 136349911810076)) (node (lf 11879653543) (lf 5973286983) (lf 63779392733266) (lf 12885729344))))) (node (node (node (node (node (lf 286739) (lf 136352327729216) (lf 286739) (lf 286739)) (lf 15637749897) (lf 7047159881) (lf 134706483585203)) (node (lf 1140973579) (lf 1071953480082833550) (lf 16309199059) (lf 1949918)) (node (lf 3691175955) (lf 1098981675319574676) (lf 53332555767837) (lf 3244397)) (node (lf 180238) (lf 68723839311901) (lf 136904835915977) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 16643981398) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 129206375243915) (lf 112434676543674628493180980)) (node (lf 95667109314694) (lf 97318524526737) (lf 14564368533) (lf 3178789)) (node (lf 396347555212083220) (lf 35737953558581) (lf 53332488683600) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 139101174472877) (lf 130307900334283) (lf 16643981347))) (node (node (node (lf 110512261177481) (lf 16644874360) (lf 110512261177481) (lf 110512261177481)) (lf 3288702989) (lf 15906513101) (lf 66528306077785)) (node (lf 7674638256168252833928) (lf 92484965266054652776169490) (lf 53332287348809) (lf 3277107)) (node (lf 32437539397651) (lf 94300641405253634983526424) (lf 893029) (lf 100065759117336)) (node (lf 56628540203047) (lf 12953551024) (lf 8389501005) (lf 138550143057966))) (node (node (lf 10403045515) (lf 216198623455920142) (lf 794705) (lf 68727329235005)) (node (lf 14161240211) (lf 8929061901273685835922) (lf 14967087315) (lf 3244363)) (node (lf 414364153013288972) (lf 103366643826842) (lf 131407277777063) (lf 100066027552796)) (node (lf 6715398561535624495238) (lf 1630279) (lf 7315726385) (lf 12483035194)))) (node (node (node (node (lf 1335431) (lf 1876035) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 14564335817) (lf 134156727763122)) (node (lf 3154255887) (lf 3288719405) (lf 5973385299) (lf 3227907)) (node (lf 5838659591) (lf 31339772698647) (lf 68725718556701) (lf 3178869)) (node (lf 106113677893777) (lf 106115557187765) (lf 1117020815994978472) (lf 12886237248))) (node (node (node (lf 10134610055) (lf 15435874400) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 5436448843) (lf 136905641320629)) (node (lf 360297316978098184) (lf 106114751766673) (lf 48934106587207) (lf 3309861)) (node (lf 119307817394327) (lf 66524816023607) (lf 1859683) (lf 9664462864)) (node (lf 1417385) (lf 7084401006900703232156) (lf 131407411962027) (lf 100067235512366))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 5436432399) (lf 66528238960728)) (node (lf 3422740499) (lf 100617462112403) (lf 48934106505241) (lf 3277113)) (node (lf 10404224881745549475850) (lf 33539064487963) (lf 1941733) (lf 10201251864)) (node (lf 88859811084653856798556166) (lf 581699) (lf 139104127639757) (lf 12214517814))) (node (node (lf 13624369291) (lf 25841342136334) (lf 5436448785) (lf 68727262117948)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 14832787611) (lf 3293523)) (node (lf 121508719763613) (lf 35738222026805) (lf 1044962122311188646) (lf 10469687324)) (node (lf 1384489) (lf 6912925767) (lf 7248609328) (lf 128655343566906)))) (node (node (node (node (lf 89070240874630) (lf 16643981379) (lf 89070240874630) (lf 89070240874630)) (lf 58827026554891) (lf 15638012041) (lf 68727597867123)) (node (lf 3154239495) (lf 4362477615) (lf 7852466261) (lf 3326211)) (node (lf 100615582834823) (lf 30790016876566) (lf 14832803997) (lf 3187075)) (node (lf 319523) (lf 103916399665309) (lf 58830516477995) (lf 1335392))) (node (node (node (lf 13355901063) (lf 16912449632) (lf 13355901063) (lf 13355901063)) (lf 8633913991695816810658) (lf 7315529805) (lf 139104933028053)) (node (lf 79724190736521) (lf 1466419) (lf 48384350765126) (lf 3309863)) (node (lf 972865490711134356) (lf 35737953542169) (lf 106994141370980030466244642) (lf 128652524994576)) (node (lf 1876141) (lf 1581121) (lf 1071986469458493610) (lf 11677646894))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 5369315342) (lf 136905641238745)) (node (lf 5570453523) (lf 102816619585683) (lf 66526963769417) (lf 3350935)) (node (lf 10537361547) (lf 32989308665882) (lf 57731273252903) (lf 126454038577176)) (node (lf 127005338443943) (lf 630857) (lf 1135037413930598572) (lf 126456051843126))) (node (node (lf 95117487743115) (lf 97318524477583) (lf 14027423944) (lf 139104127525053)) (node (lf 954862087519248530) (lf 4094074901) (lf 14966939803) (lf 3342685)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 8121032807) (lf 126454307012636)) (node (lf 3288670217) (lf 13423403142) (lf 64329148555315) (lf 12885450816)))) (node (node (node (node (lf 1543626759) (lf 1876054) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 7181262859) (lf 68727329415221)) (node (lf 96216999387271) (lf 4362477609) (lf 14832804051) (lf 3326217)) (node (lf 100065692762246) (lf 12282380454) (lf 139103053717661) (lf 9663963152)) (node (lf 1368227) (lf 139100906021021) (lf 58830449360938) (lf 15704342563))) (node (node (node (lf 9740205152083657170950) (lf 15705350250) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288703019) (lf 14027432139) (lf 9150688575524852891828)) (node (lf 6493974569610265067656) (lf 32439284424723) (lf 1777753) (lf 3326251)) (node (lf 1269787) (lf 66524816023593) (lf 1089999767986790562) (lf 85772107743256)) (node (lf 30239724216359) (lf 4362567728) (lf 8389501035) (lf 126455514972206))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 6510223437) (lf 16712007896)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 136903762026649) (lf 3260741)) (node (lf 837755303000948874) (lf 103916399648923) (lf 57181517430822) (lf 138548666662936)) (node (lf 100617059360903) (lf 1876169) (lf 16040943791) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 131403384971407) (lf 63227757764691) (lf 139104060407996)) (node (lf 1677910023) (lf 16443154611) (lf 120960373571738) (lf 3342691)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 66527500754985) (lf 138548935098396)) (node (lf 11342766217) (lf 7047028807) (lf 63779392733234) (lf 15369502784))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138551351017536) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1044931881915957384) (lf 5973286921) (lf 133605898215603)) (node (lf 1140973575) (lf 1071952929991475342) (lf 16309182611) (lf 3162371)) (node (lf 5838659603) (lf 1499191) (lf 68725987057741) (lf 3309933)) (node (lf 1745010702) (lf 95507501207548606221221916) (lf 136904835915945) (lf 12482723875))) (node (node (node (lf 4765048839) (lf 16912449622) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 15772246155) (lf 112434676557187076642734132)) (node (lf 1187857) (lf 106114751783081) (lf 16443482325) (lf 3195173)) (node (lf 396347555212083208) (lf 66524279136309) (lf 6510313560) (lf 105562780467216)) (node (lf 1384611) (lf 139101174472861) (lf 130307900334251) (lf 16644333688))) (node (node (node (lf 900812294115631238) (lf 16912449637) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 15906611405) (lf 66528306077753)) (node (lf 1204243) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3309875)) (node (lf 32437539397643) (lf 94300641436780481642561560) (lf 958565) (lf 102264782405656)) (node (lf 56628003266567) (lf 12953551008) (lf 8389500973) (lf 102266795671606))) (node (node (lf 11476787339) (lf 26391433527334) (lf 6510223377) (lf 68726792364093)) (node (lf 14161436819) (lf 1482805) (lf 14967087307) (lf 3342667)) (node (lf 103914654638235) (lf 103366643761306) (lf 131407143526567) (lf 102265050841116)) (node (lf 8486285992611741450374) (lf 5839069255) (lf 7315529777) (lf 12483076154)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 15638077641) (lf 1099011914909499570)) (node (lf 3154239499) (lf 35737416622121) (lf 6241820755) (lf 3260675)) (node (lf 5838921751) (lf 30239992635415) (lf 12839366271999003951132) (lf 3309941)) (node (lf 106113677861009) (lf 106115557187757) (lf 1925227) (lf 704547))) (node (node (node (lf 11208351879) (lf 15704342624) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 6241755211) (lf 139104664576213)) (node (lf 360314359609671692) (lf 106114751733905) (lf 48934106587159) (lf 3326245)) (node (lf 119307817394325) (lf 31339772715033) (lf 63229100089443) (lf 9664503824)) (node (lf 1482921) (lf 9298023808194401697964) (lf 129207851638955) (lf 102266258800686))) (node (node (node (lf 1812045835) (lf 136354877866086) (lf 1812045835) (lf 1812045835)) (lf 11611234445) (lf 5436399631) (lf 66528238960696)) (node (lf 5570224147) (lf 133602945179827) (lf 66526426882073) (lf 3326265)) (node (lf 102814874558611) (lf 33539064422427) (lf 2007269) (lf 10201333784)) (node (lf 88859811120682653817520134) (lf 614467) (lf 139104127639725) (lf 12214599734))) (node (node (lf 13624500363) (lf 97318524510375) (lf 6510223433) (lf 68726725247036)) (node (lf 86321931657363) (lf 4094107701) (lf 14832722075) (lf 3342675)) (node (lf 103914386137229) (lf 35738222026797) (lf 1071984270166769830) (lf 10469769244)) (node (lf 3288670247) (lf 5839052807) (lf 7248412720) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 8560262142083443769480) (lf 66528306159701)) (node (lf 122887) (lf 3288719377) (lf 5973385237) (lf 3350935)) (node (lf 83573018345606) (lf 30239925518358) (lf 16980353229) (lf 3219847)) (node (lf 352291) (lf 139100906021045) (lf 59380809351242) (lf 1876003))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 8633859947400709554314) (lf 5436448781) (lf 139104933028021)) (node (lf 88520417992841) (lf 32439284441139) (lf 48384350765078) (lf 3162411)) (node (lf 972861642219094152) (lf 66524816023605) (lf 133606435250403) (lf 133050571571216)) (node (lf 1876149) (lf 35738222010417) (lf 1062978719843958954) (lf 11677728814))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 5369282574) (lf 136905574121688)) (node (lf 10134659219) (lf 133603213631667) (lf 53332287234073) (lf 3178821)) (node (lf 12550643867) (lf 32989308600346) (lf 56631493189671) (lf 128653061865496)) (node (lf 100616656707719) (lf 11953940565911115726914) (lf 1067481769849749676) (lf 128655075131446))) (node (node (lf 112709673787531) (lf 131403519221927) (lf 14027423888) (lf 139104597410012)) (node (lf 1237015) (lf 7852236853) (lf 122060556353738) (lf 3318163)) (node (lf 8117414157133615939732) (lf 33539064438813) (lf 7047274569) (lf 128653330300956)) (node (lf 7046832169) (lf 15436669062) (lf 64329148424243) (lf 12885606464)))) (node (node (node (node (lf 2617368583) (lf 15435874390) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 12175328511995280900106) (lf 68727597867093)) (node (lf 79174434898054) (lf 4362477585) (lf 16443416787) (lf 3277077)) (node (lf 1253401) (lf 12282380438) (lf 139103053652125) (lf 10939924496)) (node (lf 1400995) (lf 106115557138589) (lf 131407546245347) (lf 15704809578))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 14832738507) (lf 9298262528114529304756)) (node (lf 7674566190327676371080) (lf 63225878470707) (lf 53332287348821) (lf 3178801)) (node (lf 1946378259) (lf 66524816023577) (lf 1876069) (lf 10200834072)) (node (lf 56628003282983) (lf 4362534960) (lf 7315742797) (lf 128654538260526))) (node (node (lf 10403029131) (lf 26941189349391) (lf 663629) (lf 2072701)) (node (lf 12013723795) (lf 8929061901273753084066) (lf 136903761928345) (lf 3293509)) (node (lf 1286173) (lf 103916399583387) (lf 56631426072614) (lf 10469269532)) (node (lf 127005875364007) (lf 1745101) (lf 16040911023) (lf 105565599039546))) (node (node (lf 918828891648401546) (lf 792729753094504590) (lf 63227757748243) (lf 1139544861982818492)) (node (lf 3691192343) (lf 12685058197) (lf 122059885199514) (lf 3309929)) (node (lf 1812127759) (lf 68723839311925) (lf 8121032777) (lf 11677319203)) (node (lf 15637749927) (lf 5973352521) (lf 63779392602162) (lf 126456722931776))))) (node (node (node (node (node (lf 1138823) (lf 704579) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 14564270279) (lf 134156727894226)) (node (lf 3154255887) (lf 1450033) (lf 133055135768722) (lf 3187075)) (node (lf 47832446984211) (lf 31339772796967) (lf 53332555702301) (lf 3342701)) (node (lf 88521223381137) (lf 95509714816837451367415836) (lf 136904835670185) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 827488) (lf 11208302727) (lf 11208302727)) (lf 129204227498123) (lf 128656552321162) (lf 139104933028083)) (node (lf 44533509398543) (lf 97318524493969) (lf 14832803989) (lf 3227941)) (node (lf 88520954929301) (lf 35737953558569) (lf 6510313552) (lf 9664225296)) (node (lf 1417379) (lf 139100905971869) (lf 130307900137643) (lf 16912449571))) (node (node (node (lf 900812294652502150) (lf 16913309820) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 15906480269) (lf 66528305946681)) (node (lf 1812111379) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3326259)) (node (lf 3959644179) (lf 1531963) (lf 1876195) (lf 105563317338136)) (node (lf 56628540137479) (lf 106115489988768) (lf 68726792233005) (lf 105565330604086))) (node (node (lf 13624270987) (lf 26391433527310) (lf 663569) (lf 68727262249052)) (node (lf 7748434236364146507923) (lf 3825639475) (lf 14967087259) (lf 3162451)) (node (lf 121506840682651) (lf 102816283967642) (lf 1071984270166999238) (lf 105563585773596)) (node (lf 8486322021408760414342) (lf 6912811079) (lf 7047094321) (lf 15369453626)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 15638143177) (lf 133605831098546)) (node (lf 122891) (lf 3288719401) (lf 7852433491) (lf 3285391)) (node (lf 47832446984199) (lf 30790016974886) (lf 12839492372788570325020) (lf 3342709)) (node (lf 88521156264080) (lf 106115557187741) (lf 59930565173291) (lf 1335382))) (node (node (node (lf 13355835527) (lf 16241279072) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 7315497035) (lf 139104664576181)) (node (lf 360314359609671688) (lf 797232803100295312) (lf 48934106488855) (lf 3162407)) (node (lf 119307817394313) (lf 66524279136297) (lf 106993846205060452603936802) (lf 15369109520)) (node (lf 1876137) (lf 9298010295745849426076) (lf 1071986469458690250) (lf 105564793733166))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 5033746447) (lf 66528238829624)) (node (lf 3422773267) (lf 102816485367955) (lf 66526963769429) (lf 3277117)) (node (lf 10537361555) (lf 32439015923739) (lf 1892455) (lf 10201374744)) (node (lf 100617059377319) (lf 680003) (lf 130307900154029) (lf 12214640694))) (node (node (lf 7453250302387237781643) (lf 97318524510351) (lf 5436416017) (lf 139104664527037)) (node (lf 99516339658901) (lf 3825639445) (lf 14967005387) (lf 3211609)) (node (lf 121508719730837) (lf 35738222026781) (lf 1071983720075411622) (lf 10469810204)) (node (lf 3825541159) (lf 127007083520135) (lf 6979977264) (lf 136351925076026)))) (node (node (node (node (lf 1006706695) (lf 786518) (lf 1006706695) (lf 1006706695)) (lf 90067113590792198824411146) (lf 1663051) (lf 66528306159669)) (node (lf 385039) (lf 4362477613) (lf 7852499029) (lf 3211529)) (node (lf 100065759912082) (lf 100617327796375) (lf 14832738461) (lf 83572547584016)) (node (lf 417827) (lf 103916399599773) (lf 59380809351210) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 15436914790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633913990596238000266) (lf 7315628109) (lf 136905641074869)) (node (lf 97316510998665) (lf 63225610018867) (lf 48384350666774) (lf 3244331)) (node (lf 972865490711134344) (lf 66524279119897) (lf 1053968771944571042) (lf 136349106503696)) (node (lf 1026919682631073954) (lf 35738154893360) (lf 1071985919098699946) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 136355683172466) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 4966629390) (lf 16712106216)) (node (lf 10403094675) (lf 133602945163411) (lf 66526963769369) (lf 3195205)) (node (lf 12550627475) (lf 32438948806682) (lf 57181517660230) (lf 133051108442136)) (node (lf 127005875314855) (lf 1679561) (lf 1135037413527748780) (lf 133053121708086))) (node (node (lf 112710479093899) (lf 96218744414351) (lf 14027391120) (lf 139104597409980)) (node (lf 1677910035) (lf 12685058227) (lf 122060556353690) (lf 3162467)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 7047274537) (lf 133051376877596)) (node (lf 7046897705) (lf 5436416071) (lf 63228563054643) (lf 12885688384)))) (node (node (node (node (lf 4764852231) (lf 15704342614) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 15772262603) (lf 68727597867061)) (node (lf 95667176464522) (lf 91880723694654925561987088) (lf 14832836821) (lf 3244315)) (node (lf 48929945346057) (lf 12282282134) (lf 53332555800657) (lf 95667175669776)) (node (lf 1466531) (lf 139101174472885) (lf 131407546245323) (lf 16241279011))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 15906480331) (lf 9298276040562678857908)) (node (lf 7674638247921714299016) (lf 63225610002451) (lf 66526426882133) (lf 3244337)) (node (lf 1946378251) (lf 66524279021593) (lf 827491) (lf 10939990040)) (node (lf 56628540153895) (lf 106115557105825) (lf 7315742765) (lf 133052584837166))) (node (node (lf 11476770955) (lf 26941189316623) (lf 6510223433) (lf 68727329366109)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 136354006204616) (lf 3342661)) (node (lf 51131384569883) (lf 102816351084699) (lf 131407277777123) (lf 10940022812)) (node (lf 127005338427527) (lf 1876181) (lf 131407344877742) (lf 12482797626))) (node (node (lf 918828892453707914) (lf 1071953480082866342) (lf 12470386349580669698066) (lf 1139544861982818492)) (node (lf 5838675991) (lf 16443220149) (lf 1810525) (lf 3342697)) (node (lf 213014) (lf 35738221912093) (lf 8121032745) (lf 11678277678)) (node (lf 11879653513) (lf 7047094345) (lf 63228495937586) (lf 128655746220096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217639582950f69 0x1eba42fc5430b91 0x1c92430c295053a 0x2186430871f0526) (w 0x155a431c46308a1 0x1562432c3cb07a2 0xf82433c1930332 0xa7439b48698816)) (q (w 0x21b6043826690d7 0x21be41585731061 0x159a438c13b06c5 0x15cc32548738a6a) (w 0x21de238873090eb 0x21a243cc1fd0b15 0x1c44381443b8876 0x21a62e486a70e07))) (q (q (w 0xf542e487030db1 0x1c0e11582848b93 0xc7a43dc1c304c9 0xd8243ec11303b6) (w 0xa4c1de487f85aa 0x220e07a831c9103 0x22162ae81b90641 0x14a2443c21104cd)) (q (w 0x1f8c3f78889898a 0x19242f7488b8fc2 0x223e1de8529111b 0x22460cf82d90025) (w 0xb1435187130d81 0xcac18746c18346 0x22561b883b69127 0x225e30f83730cd1)))) (q (q (q (w 0x226614080670b65 0x60a438c36910e1 0x6243fb489b81fa 0x1bc438886d8913b) (w 0x15a244fc50d07aa 0x189c30548a183ba 0x20141c787f09147 0xe941cd87dc914b)) (q (w 0x1e3c00948a5914a 0x22a61a78314914f 0x22ae0a781530025 0x4a456c7a90025) (w 0x1e4c009478b8f16 0x1e1e3c380128f27 0x1ab41ea86950dbd 0x152c2a68674915f))) (q (q (w 0x22ce06d811a9163 0xa023c1c7830025 0xa841e348b5843e 0x208a45cc3a3116f) (w 0x22ee3fa87cb0656 0x1f6245ec51507c1 0x22fe3e687cb098a 0x20c2460c1fd036d)) (q (w 0x230e3e687f70656 0x68c36487150d49 0xe2c15281b68d93 0x1f8440d878f0f66) (w 0xa840db48c584a2 0x211c3d487c3118f 0xb1c34786c29193 0xa943e1468f8d52))))) (q (q (q (q (w 0x1e3c0db48c99192 0x1b541ea478f9036 0x152c2a686769197 0x211c3d481b6919b) (w 0x68c34a86ac8f53 0xf5417786df0d2b 0x1ab6031828485df 0xd92467c6270cb1)) (q (w 0xa9446348d182b2 0xf0c1248360918f 0x18ac46048d3871a 0x66c32c865b0a9a) (w 0x151c2a686089183 0x235e1c8836291ab 0x23661b1806906c1 0x236e3da82290f25))) (q (q (w 0x23760cd819f0641 0x16ca46fc22b04fd 0x21a40d148e18456 0x238e313860890d3) (w 0x1952472c5350b61 0x67c18d48e78c4e 0x5bc07948e98336 0xc6a0b7c2fd094e)) (q (w 0x231c13a84a785ee 0x3540b748eb91d2 0x77425388c681ab 0x17742b648c791d2) (w 0x77414248e983ba 0xdc41b7877a91db 0x23c61c183ba91df 0x156a479c2290509)))) (q (q (q (w 0x1b241a148f58ae6 0x1ab41b248f79082 0x4a356c6810452 0x237400948f98efe) (w 0x23ee296882c91bb 0x5ca47ec2f901e5 0x153430348ff8a2e 0x8a414049018a8e)) (q (w 0x7960cd81e49207 0x24160e782a50505 0x241e3f481410ee5 0x24261c582c906c1) (w 0x242e2a4854d0cad 0x243608882d30639 0x243e3d984c50f81 0x244612582550b65))) (q (q (w 0x244e1bc821106a9 0x2ea48ac2910779 0xec248bc05f00ca 0x1c4c342491982aa) (w 0x68c00286a31237 0x82e1058213123b 0x193a109c5710c99 0x844135491f89ae)) (q (w 0x248e0dc855c9243 0x1ffa022c4110089 0xc62492c8530656 0x1a1400249278566) (w 0x184433446858d0e 0x24a630985fc8d0f 0x1f02495c249046d 0x247a496c7ef0422)))))) (q (q (q (q (q (w 0x70c2ae491f8662 0x6842a38538925f 0x24c628486668a73 0x24ce034806b0b6d) (w 0x16da49ac5b90b61 0xef249bc06500ce 0x81c14249398656 0x24f61b783b89277)) (q (w 0x24fe30883690cf1 0x15cc4a0c4710bdd 0x22f628888bc9287 0x68c37387130d45) (w 0x251e3088678928b 0xa024a4c15709ed 0xd4a4a5c24b04a2 0x1274243494d857a))) (q (q (w 0x25462dc867a929f 0x1b9a4a9c4a50cf5 0x255636a86e78e26 0x19e24abc7130dc1) (w 0x18cc33c49598722 0x257614385ec92b7 0x17b24afc5bb0cd9 0xde43b349618b76)) (q (w 0x259621f842692c7 0xeaa035c06b084d 0x14b43ff496785ee 0x15c432d49698ffa) (w 0x25b6100865a92d7 0x1b5239fc73f0025 0x246e1ea80051236 0x14da4b7c2f70789)))) (q (q (q (w 0x24724b8c5dd0bb6 0x4a4b9c2b50576 0x10341f041a5834a 0x25de16a832092eb) (w 0xd9a4bcc5710cad 0xe341b2497b85aa 0x22be45781a292fb 0x25fe1e482510789)) (q (w 0xf8229bc5470a6d 0xfca021c1af0086 0x11c42944981880e 0x13dc25286069307) (w 0x21c39049858906 0x1a3c0d149878f56 0x23962ec88e48d1f 0x262627e843d09ed))) (q (q (w 0x262e070835b02b5 0x183a4c6c0ff02fd 0xb2c18e498f85aa 0x264e309864e9323) (w 0x26324cac5350c0d 0x1ac27a49978282 0xe0c1dc406b89ee 0xbec301863a9333)) (q (w 0x166c1a785fe9337 0x267e2dd8594933b 0xd824d0c1890789 0x6024d1c2fb05fe) (w 0x5040bf49a58112 0x26a604b8180934f 0x18224d5c5cb0b5d 0x11b42f449ad85aa))))) (q (q (q (q (w 0x18a42c549af8aea 0x26ce21285b69363 0x12da4dac5350d02 0xfac48789b7821a) (w 0x26ee1b387ac9373 0x12da4dec4630bd1 0x4340bf49bf8202 0x1ba4e1c13b1383)) (q (w 0x8bc4bd49c580e2 0x89c31685d6938f 0x1ee429a89b50c0e 0x117c294422787ba) (w 0x272615683c8936b 0x13ea4e5c4630a51 0x18a44e6c659093e 0x274627f8524939f))) (q (q (w 0x1ed448789d389f6 0x275e0fc81e493ab 0x1d024e7c9cf13a9 0x18a432c84db131a) (w 0x120425949d98276 0x1434986d30dda 0x1df43d8810b020a 0xfac09d804902fe)) (q (w 0x17c43da890f0f66 0x276411387bb0912 0x89e21287b3139e 0x18a430580e11399) (w 0x27363bf82270026 0x1d844e7c5090a49 0x1ed43bf890f1156 0x384305862d0f86)))) (q (q (q (w 0x1dfc113801313aa 0x26e43d94761939a 0x4c16b87ab0f76 0x183c31487b50efe) (w 0x89c3b085a30c0e 0x15bc0fe89b0844f 0x181c11383f30ace 0x1a043dc87610b46)) (q (w 0x13ec09d898c844f 0x136c24f87410f66 0xc7a3b0c6290cb2 0xe3c4d048ab83aa) (w 0x18c448881b69373 0x169430581d506c2 0x16964c782d512ee 0x116c36fc6df07a9))) (q (q (w 0x2756018831a939b 0x21d22d2c2d50b4a 0x95c0bd49d98c22 0x3c40c381b71222) (w 0x1d0438f81131156 0x56c273898d134a 0x1ee43bf89d30276 0xb3400480070d02)) (q (w 0x1eac2d289d90c16 0x1ecc34087b90efe 0x16961d289a082b7 0x1f0448789b702b5) (w 0x1d843da87b307d6 0x1f020adc7bb044e 0x243c303862913b2 0x168c30386290f6a))))))) (q (q (q (q (q (q (w 0x15a20adc7bb02b6 0x6ac4d88567006a 0x14d4303862d0bae 0x1a04113815b07ba) (w 0x15cc4de415b8f72 0x1d861178890844f 0x26c616d800d0461 0x1a0a4e9c90f0f69)) (q (w 0x13d425286070b3a 0x167c34149db82b6 0x8c20adc15b13b6 0x12ec32d49db86be) (w 0x277e23185ec93bb 0xc6c18e803103c9 0x278e491831a93c3 0x183c2db806913b5))) (q (q (w 0x195c2b8855693b7 0x279629587bb0c02 0x196c4f3c5710bd1 0x1eac4db89e98976) (w 0x89c3e089e513c6 0xfac23189db0a56 0x13ec34087b30f6a 0x10fc2dc877f09ea)) (q (w 0xf843dd85cf088a 0x26c24edc7b902b6 0x15a401a81d70ec2 0x6dc31f85850ace) (w 0x181c30785b705f6 0x173c4ed85350bb2 0x56c1f0843f0b96 0x12ca0adc7b90efe)))) (q (q (q (w 0x16e423183eb13d2 0x1ecc3dd815b08f2 0x89c3e047618f6a 0x1eec2dc87b50ec2) (w 0x26c62b985568ec3 0x196a4edc0df0639 0x173c0db49e38b0a 0x196424e862b07c2)) (q (w 0x75c2b449e993c6 0xb3430449eb8b0a 0x1b641ea49ed8c56 0xf8c4f385668db3) (w 0x14d423c85b90966 0x118c0ad87610bb2 0x279c25d89e893cf 0x1ee43bf87b30f6a))) (q (q (w 0xfca3bfc76102b6 0x279e2b38569006a 0x21e62b388790add 0x11e43d9890f0965) (w 0x1dfc43c83e302b6 0x1ee43b085350bb2 0x189c33a415b8f6a 0x118c25d85208ec3)) (q (w 0x27a623185268eff 0x107c27a89ef89fe 0x27c63da87b907c2 0x16224f9c8bd0ec1) (w 0x184433549f583fa 0x18ac166860a93ef 0x1b84029841c93f3 0x1b54389886308aa))))) (q (q (q (q (w 0x26dc26184bd07aa 0x16343db87b108c6 0xc6a36ac7bb07d6 0x1eac2ae89e50372) (w 0x16bc29583eb0daa 0xf84214841f0f6a 0x1eec0ad87b30f72 0xf5236ac9f10d02)) (q (w 0x118c29046dd8dba 0x183c17d863e8dc3 0x243c37049e58c0e 0x107c27a84ff0f6a) (w 0x27c636a87b907c2 0x155a2e4c2450b91 0x16bc29589fb87d6 0x27c434087b3083e))) (q (q (w 0x56c36a87c10ae6 0x1b563dc83e10f76 0xf524f8c08908a9 0x56427e495592aa) (w 0x1d0407f84b693fb 0xfac32c84bb09b6 0x43418849ff8f76 0x18a44ff87b29403)) (q (w 0xfac43149ff8daa 0x28162e185e89407 0x1eec3d9857313f5 0x181c29589ff0f82) (w 0x281e288867493f7 0x21d2504c4631409 0x1eec37082270cbe 0x18b43e187b5121e)))) (q (q (q (w 0x27fc36a87c113f6 0x1b561c78362844f 0x21e41f1841710c5 0x181c3da86290f72) (w 0x17640ad85350b5e 0x107c1f046e1844e 0x17642d787b90dc2 0x89e0ad82270a6a)) (q (w 0xc72370c3290779 0x36447e487993aa 0x14de0d0853691fb 0x78a170c19f05c1) (w 0x66c0f441e38336 0x18ee2a6863a83d3 0x14ea31ec54d0c79 0x67c16f453b8342))) (q (q (w 0x8c60ce823085bf 0x8da119c19d0465 0x67411a4237833a 0x79e0cd81e6846b) (w 0x18e2171c19f05c5 0x67c16e46398a9a 0xb6e0cf82da85bb 0x175231fc54d0c7d)) (q (w 0x15242c445d58a96 0x162e2a4858a8b13 0x174a2ebc54b0bad 0xecc43045d38a96) (w 0x24ae0ce892a93ab 0x266a4b8c1a112e1 0x65410c499b8a9a 0x188e2a286228433)))))) (q (q (q (q (q (w 0x86a20ec3cd0839 0x15042c0421b832a 0x18962a286248b03 0xb1a310c5450c41) (w 0x65c16242c7832e 0xb0e0cb82c2858b 0x12020e4c1930391 0xf3c23f4481879e)) (q (w 0x85e0ca821688ff 0x72a0e6c1930399 0x66429841cb8326 0x14be0cc852e8a63) (w 0x22aa299c1990a65 0x65c36048ab8226 0x23de3d188f68d83 0x26fa105c1950415))) (q (q (w 0x1a4400249bf898e 0x1a4e34980048d23 0x12344c6890009 0x1a34002468b8d16) (w 0x1a3635181a2800b 0x68a351c6a50345 0x1aa40d146a58d4e 0x68e35581a28d4f)) (q (w 0xf52354c6d707a9 0x1c4c37b43d58db6 0x1abe38986ae8d57 0x1a2235ac7130d69) (w 0x1c5435146898e2a 0x1aa638a86a88d47 0x1a92345c7110d15 0x1c4436c46a58e22)))) (q (q (q (w 0x1638480048daf 0xf52353c7090d4d 0x1bd434c43d58e12 0x1b6637a86ea8d33) (w 0x1b72348c6f50d21 0x1b4c34d46db8dea 0x1a8636986a08d37 0x1b1a35dc6d30d75)) (q (w 0x1b4c36646c78da6 0x1b4636986d08d9b 0x4a349c6d30d25 0x6a4009419b8336) (w 0x6860d080128353 0x4a0cec19d0025 0x69c009419f833e 0x1b4e3cc8012834f))) (q (q (w 0x4a36ec7a10025 0x1e9400946eb8ebe 0x1bde3ce80128deb 0x6da009c71d0025) (w 0x3c0db400b8016 0x4600881b6801f 0x14ba0dbc3d10a61 0xf44299452f87a2)) (q (w 0x6de29f81b68a63 0x14c2297c53f0a5d 0x151c29d45318a7e 0x14ee2a389708a67) (w 0x1b6a384c49d1335 0x1932388c4c9097e 0x1c4e2f58669076a 0x1c56007800b033d))))) (q (q (q (q (w 0x22ba38ec3fd115d 0x8d23afc5790af6 0x92c11a479980d2 0x1a44362479d86c6) (w 0x1e8621084f88d8b 0x183a3d2c7110345 0x1ef24b8c609093a 0x9542ea499b933e)) (q (w 0x41434949fb8cf2 0x1a524ffc1830216 0xf9448d4a0b8702 0x1a4c37d4a0d87da) (w 0x1a4c3764a0f836e 0x4400588f89423 0x8344574a13801e 0x195c2b0831a942b))) (q (q (w 0x28661c8867a942f 0x13da50dc1f90635 0x287e09d8a1d88f2 0x1e744bd4a21896a) (w 0x16e44ae479d85aa 0x16dc12785d692bb 0x19d42dc85e89447 0x289e016819a944b)) (q (w 0x1bf2441c2b31105 0x170c4574a298db6 0xa1c2f74a2b8b8a 0xaba322c6450792) (w 0x28b61e483c504a2 0x191632586450ca1 0x1152517c3690789 0x16ec2f44a3187d6)))) (q (q (q (w 0x28d631986589467 0x18cc4fdc9fb0ce9 0x28e63088658946f 0xf1a51dc0e513b5) (w 0x1ee45094a3d850e 0x146c28e83e09427 0x17bc0f8864c8a37 0x16ec3334a3f8afe)) (q (w 0x290e17d83629483 0x21ca522c52f0bf5 0x14d44f248738bb2 0x292629a85ae948f) (w 0xbc43114a4b8bb2 0x1822526c64b0ca2 0x3fc3a04a4f8c5e 0x10c421684508e83))) (q (q (w 0x14c00d869294a3 0x1202529c45508a2 0x295625984b7019a 0x3342408a530dd9) (w 0xf9452bc4b3096e 0x255452a4a5988be 0xf84241822692ab 0x168c27d4a5b8f72)) (q (w 0x297e44b821694bb 0x1bc636b86f10a1d 0x11fa487c90f1395 0x29862fd85f901a6) (w 0x1072531c39d001d 0x299622a845100a6 0x1722533c0f502fd 0x17262f485ef086e)))))))) (q (q (q (q (q (q (q (w 0x10b42ca4a698ae6 0x1a5437f4a6b886e 0x29be20f8a5a94db 0x1a4a538c6131481) (w 0x17643414a73811e 0x56421284f894eb 0x56421284fa94ef 0x29ee20b845294f3)) (q (w 0x93c53ec3d70bad 0x14d452485b702b6 0x18443044a7f8bb2 0x15bc20485689503) (w 0x2a0e1c883648813 0xb7a542c15506c5 0xd9c1b28a8785ee 0x2a2e0a883649513))) (q (q (w 0x3b40734a8d845e 0x13e4071848681cf 0x15c42b387ba951f 0x178c3264a9187d6) (w 0x14ac1f18a909527 0x11745358a510bd2 0x2a561b883ba9523 0x19aa54bc4790965)) (q (w 0xa5c0d146478c8e 0x4dc06a81389533 0x8941b240d5878a 0x11745024a9b871a) (w 0x2a7620b84f8940b 0x38c54fc42709f1 0x1ae0358487001a 0x2a02550c2d50635)))) (q (q (q (w 0x24fc1dc4a818a56 0x1a54387493f8c9e 0x243e48787b49547 0x1602552c5090a4d) (w 0xf82553c5ed03ea 0x195a554c5170a26 0x1adc10c4aab8c22 0x255c4654aad8d4a)) (q (w 0xfac216895794ca 0x12442318a030986 0x28a65148580955f 0x7d420185010a0a) (w 0x17a42f685270a52 0x159c01a81e29563 0x12ec32c40358ad2 0x1eaa55ac5251567))) (q (q (w 0x23e42ff81e1057e 0x1a1429780c508fa 0x12e23d5c8cb0d56 0x149a55bc47d020a) (w 0x118c2c68529155e 0xf8424487aa9573 0x15bc2b88583140a 0x1ec43db87b90ace)) (q (w 0x26ea244c54f0efa 0x11f42ff82b30582 0x170c5538a048f57 0x140425e85209377) (w 0x1bf44dd88ca954f 0x16b43d586910d0a 0xf8c1f284890a56 0x114c431808f012a))))) (q (q (q (q (w 0x105c279841f084a 0x19043be87b10f6e 0x1ecc2ec854f0b1a 0x16e4558448988c6) (w 0x19043d887b70b5e 0x197c25685f88f57 0x17a4294852702fe 0x28e42fc44ad92d6)) (q (w 0x12b409d84fb08f2 0x2a9c24487ab0a56 0x153c3e187b508c6 0x29d43d985d9121e) (w 0x101c4f344898f7e 0x136c1f044ad8ace 0x12ec4e5465f89ba 0x12263da84890f57))) (q (q (w 0x1ecc3d887b71571 0x122624487bb0f6a 0xd524ddc5050a4d 0x18f432c4a398282) (w 0x13fc4f487b49573 0x2a3c27a44898912 0x2aee2c1865a951f 0x2af62e689110cf5)) (q (w 0x1244261896b0b91 0x1ec43db85270a52 0x118c2c687b30cba 0x12243da87ab121e) (w 0x2bc08f81828913 0x17261b883b8823f 0x2ac2514c1f51451 0x1edc2a784630b76)))) (q (q (q (w 0x1ef448786410f62 0xae42fd4ab18f86 0x1aec34a82170c36 0x199a55fc77d0f6e) (w 0x2afc36f85010c32 0x17a42f6823b0aee 0x106c20c89af0b2e 0x1edc4cd84630b76)) (q (w 0x1eec3de852d0f62 0x1ed43df87c31562 0x25ac2ab499b8912 0x14b448787b307d6) (w 0x12bc4d34ab18f76 0x105c1cc88630f5a 0x18cc31a8a8f1426 0x16f433a867b0de2))) (q (q (w 0x15c42c285e90b72 0x118c32e87b10f6e 0x196c3d984c30922 0x2afe3da890f0f7a) (w 0x2b06257810514a5 0x284c1cc87ad134e 0x19ec37886df0c6a 0x1edc2dc85bd0cea)) (q (w 0x124432e877d0f62 0x17b45488a289427 0x1a044f18a130bd2 0x1edc3d984c3157e) (w 0x243c2a786410f62 0x118c29485270922 0x1ed424487bd1336 0x12243de87bf1562)))))) (q (q (q (q (q (w 0x266e1d2867a8913 0x284e2b886531449 0x1b7a512c6350cad 0x1eac2444a91891a) (w 0x12263da89ef0f6a 0x19ea4d5c41f1355 0x19e2558c5cd0732 0xb7a55fc635072a)) (q (w 0xd84561c36501c2 0x2b1e2ec8538958b 0x19b2564c417151d 0x1a4c3724acb8bca) (w 0x29940478095159b 0x2b3e1f58ab708aa 0x2b4634686b5042d 0x18f2569c5710acd))) (q (q (w 0x4ec0bf4ad585fe 0x2b661d4867a95af 0xcc4c04adb8b9a 0x14d42ec84ac95bb) (w 0x2b86315865895bf 0x29be2c18a6f14fd 0x19da53fc2550cf1 0x3f40bf4ae38b72)) (q (w 0x111421f84f495cb 0x44c0f0831e95cf 0x284e2318a1295d3 0x15c4575c4631465) (w 0x2bbe1f584b295db 0x11e420f8a4b0f76 0x296e113815b14b6 0x1ef2578ca970c0d)))) (q (q (q (w 0x103c52d8af395d6 0x122425d87b50ae2 0x140452b4a5b8f66 0x295e23183eb0a4a) (w 0x11e411384dd0e81 0x89e25d84b3096e 0x1d0631582d10c15 0x2b7c3dd83eb044d)) (q (w 0x296c3d98489121e 0x141452c8a28844f 0x295c2928aa70bda 0x28a623185bb15d6) (w 0x1ef252cc5250f69 0x1f0c3d982271452 0x19043be87b10f6e 0x1ed448784890be2))) (q (q (w 0x12ec52c42278976 0x13fc50986569453 0x89c31387b51452 0x1eea113c90f0912) (w 0x1b8c53283eb14de 0x281455384c30dae 0x1edc2c684630a4a 0x1f0c3da890f0f62)) (q (w 0x1b5e2b887b30912 0x2bca509c37d0771 0x1f0c3da85710dae 0x1b5e113890f0cb6) (w 0x29bc3dd8aaf14ad 0x1ec43db8aeb0f7a 0x1f0c3da85f10efa 0x122448786d70f66))))) (q (q (q (q (w 0x196c48746d78ae2 0x107236bc6d7044e 0x1e405d477d959a 0x89c46786d68f63) (w 0x1a42113c90f0912 0xe341e144898192 0x1ede16a89e08daf 0x18923ddc2010b11)) (q (w 0x1ef62fc85ff05d6 0x19da487c63307c1 0x28dc1f04a298b9a 0x60409f89fe946f) (w 0x296617f836294af 0x1c2433e4a5b85f6 0x29be309866a94cb 0x2a9e14b829b0d29))) (q (q (w 0x15ee2bd81bf0ab1 0x17aa557c10d0305 0x2b361e18571050e 0x188256fc18b0789) (w 0xf12579c6db0e1a 0x2a8c3104af58722 0xbd42498af295ef 0x2be6336866708d2)) (q (w 0x181a57dc159138d 0xf7426f4afd8c52 0xb641b344df87ae 0x2c0636d870c95ff) (w 0x195a581c2150b35 0xcd434a4b058b0a 0x2c261ee85d4960f 0x14a432885e70779)))) (q (q (q (w 0x2c362b985ee9617 0xc6a587c89106c5 0x18d432c4b118566 0x2c5631a86789627) (w 0xc424f8c3eb13e1 0x18bc33c4b1781fa 0x2c6e12986769633 0x18f258ec2870785)) (q (w 0x2c8632b8b1f8942 0x1f2591c2070b2d 0x230c32644418882 0xc406f819a964b) (w 0x1a3435a821a81bf 0x2ca611685b2964f 0xbba595c22906c9 0x7c41218435092a))) (q (q (w 0xd9a121c16302c2 0x14d42db42ef8456 0x2cbe1038280965b 0x2cc62be857f1455) (w 0x2cce0a381490d25 0x19aa509c3351425 0xdf41dc8b3585e2 0xa24146868c966f)) (q (w 0xdac19983b89673 0xa2414681a28667 0xd9417b83669677 0x440078782967b) (w 0xcec34a47838fa2 0x2d060aa8364967f 0x181a3c1c00b0f05 0xa0a5a1c4a10932))))))) (q (q (q (q (q (q (w 0x8ac1b24b458136 0x2d2629a8b42968f 0xa125a5c2f70cf1 0x13d2495c2831256) (w 0x60a071c4f901c6 0x74c2b44b4d81fe 0x2d461688360969f 0x1e0a526cb011499)) (q (w 0xe741e247838fa2 0x5dc06b817a9603 0x292429a8a2281af 0x292620783e09447) (w 0x2d4e168862b0c11 0xd825aac1d304fd 0x13da5abc36501c2 0x6e41344b59917a))) (q (q (w 0x2d7615e85fa96b7 0x20ca5afc5b90bd9 0xbdc1d84b61933e 0x3740cf4b6384a2) (w 0x181c17d82da96cb 0x17043344b678c1e 0x2dae11e891c96d3 0x2a525b6c2291511)) (q (w 0x77418f4b6f853a 0xdc41b187e096e3 0x66c1424b7386d2 0x7f40f14b75833a) (w 0x9920f1c5670ade 0x11142eb4b778422 0x2dee238872896f3 0x2df61b785190ed5)))) (q (q (q (w 0x24725bfc2e10639 0x1c8a0dec1c5037a 0x242c4214b81852a 0x2e1625d86549707) (w 0xaf41874b878c22 0xf4429f891c9713 0x2e3604582689717 0x16d2338c67115a9)) (q (w 0x2e3e20f84f9088a 0x15ba5c8c2550bad 0x19325c9c02d005e 0x15c42f54b958c26) (w 0x2e661498266972f 0x27f4243849b09f1 0x165c2f9866893fb 0x2e7612985d49737))) (q (q (w 0xd44588c1b91621 0x70c4154b9f84ca 0xf842418b589743 0xad41b9835096b3) (w 0x2e962dd86689747 0x2e9e34486b10399 0x26b25d4c52d0bf5 0x292432b4bab8c4e)) (q (w 0x16d41ac82da9493 0x19d433b843d05ee 0xd642da4bad8b96 0x13a633a867709d2) (w 0x181c0728bad1491 0x29265a186270c12 0x6d42a584e905b5 0x182430380e51492))))) (q (q (q (q (w 0x13a631386590c4e 0x29262d8843f0b6d 0x25c5cc89bd0fed 0x15c42d785b902b6) (w 0x2e643fb4bad881e 0x12ec27c84ff0a4a 0x119c2f74b99812e 0x1a045cc8226975f)) (q (w 0xd641e1841f175a 0xf84103822b06be 0xb6c10085491686 0x3942078589035a) (w 0x60a5ccc6090c0e 0x2e843e64bad812e 0x29243408b8e9743 0x15245a1840f07c2))) (q (q (w 0x2ec614983ba971f 0x20cc3b687f70706 0x43425a4bb3937a 0x16e45d9815a976b) (w 0x13a420f81550b6a 0xd6c1e18a490bb6 0x182407281ad05b6 0x16241008b99171e)) (q (w 0x15243038b4307c2 0x1db20adc571081e 0x56c32b4b8f8706 0x1c4c081e282b7) (w 0x5043b64b998462 0x205a5d9c9bd0fc6 0x2ede2b889bd136e 0x2edc5dcc9bd0f99)))) (q (q (q (w 0x67c0ef856f07c6 0x1c541688b99045a 0x16e42e785710b0a 0x288c2db84ad0a96) (w 0x29d42ec84ef1496 0x182430380e509d2 0x56e32c815b0976 0xd922e7c46308a5)) (q (w 0x288e52485b11722 0xa12525c37106a1 0x1ae25c8c5db045a 0x20025ccc2170d22) (w 0x1b725dbc7350552 0x2eee41f800f0016 0x2ef615282a10015 0x2efe15282a10e29))) (q (q (w 0x9fc5e0c24b046d 0x3c00587869787 0x66c13f47878fce 0x2f16007800b033a) (w 0xa0413f8063144d 0x1e1e0088786944f 0x2f125e3cb57144d 0x2f1c1b24bc58022)) (q (w 0x289a5e4c21d178f 0x129431d4bcb82ae 0x1e2a5e6c67b0cee 0x1fec005800f0022) (w 0x76c0898320979f 0x2f4623285268643 0x2f4e1b3824b06c5 0x15ba5eac40907e5)))))) (q (q (q (q (q (w 0xfac3fa4bd78a6a 0x14d42b44bd98ffa 0x2f761cc8ac497b7 0x17524a9c9530c75) (w 0x19e433b8bdf888a 0x29fe53f867497c3 0x2f8e14282211255 0x8845f2c5cd0b61)) (q (w 0x252c1b24be78bb6 0x254c31c4be9843a 0x254e29d86088c73 0x1a545f5c6fb036d) (w 0x13f44c4842697db 0x2fc62ec856c97df 0x1cd25f9c61310a1 0x19da5fac7390c26))) (q (q (w 0x14b43e94bf78c4e 0x2fee1c583c497f3 0x19e433b822b17bd 0x2ff61ca836097bf) (w 0x16da381c5db0e05 0x7445a24bff8456 0x300e04d827c9803 0x11ca602c2a703a2)) (q (w 0xa0a221c443081a 0x1a04239c02b0062 0x301e18f831b16ca 0x195c32c840f13e9) (w 0xf644fa865a9813 0x302e604863d0942 0x7c417684310e39 0x19a433385e90482)))) (q (q (q (w 0xf5c23b471d8bd6 0x1a41b1447588ea 0x1a617d82ff1346 0x1a04127825304fd) (w 0xa0c032823688ef 0x303e2b985ea981b 0xf0a608c39b1681 0x6401d4c138722)) (q (w 0x2bc2948455080a 0xe5433b401988ca 0x116429340af8c6a 0x305622c8528880b) (w 0x19e260bc8bd0cf1 0x8442cb4c19874e 0x103c20388729837 0x30762c2856890e7))) (q (q (w 0x307e30482cd02b5 0x1572610c58307c1 0x13145c14c238a5a 0x13343a64c259052) (w 0x131c4184c27898a 0x1d2a614cc270eb2 0xf22615c81709ae 0x3941704c2d854a)) (q (w 0x1622617c2fb0c06 0x30ac4114c31881a 0xbec18d4c339852 0x30de20980be986b) (w 0x30e641684c70ea9 0x30ee3ab84c7105d 0x30f615083a30785 0xb8261fc06504fd))))) (q (q (q (q (w 0x310618f831b01ba 0xc42621c5db0d05 0x2262622c325056a 0x30fc1414899845a) (w 0x311e223807c987f 0x5d40bd867b00ba 0x8040fe828280bb 0x312e14e85ec9893)) (q (w 0x313625d865b1865 0xf7c2a484e10ca9 0x2d921efc3db0a9a 0x313e1b183650452) (w 0x13da628c5dd0d05 0xe3c1e24c5389fe 0x23f41c782da98ab 0x8ac4d14c5781b2))) (q (q (w 0x13fc4a885ec98b3 0x3176231852518b7 0x4e231bc63707c1 0x18441814c5f81de) (w 0xd4c33580e90566 0xeea074c37902c2 0x197c62f430386de 0xf5c1ee84e098c3)) (q (w 0x19c6252867098c7 0x27d2030c0610881 0x176c47044418a92 0x27d60c48b0091c3) (w 0x30aa632c18d1391 0x18b45034c27984e 0x1c560088714940f 0x315a5aac5dd16a9)))) (q (q (q (w 0x6645c54c2b85f2 0x22662ed88989717 0x2bca4f2c90113c9 0x6545cc4af38a8a) (w 0x30264858c089733 0x28aa62bc1b518c1 0x15045984a2b8a86 0x6f60c981bc9663)) (q (w 0x2823afc5410ebd 0x46204fc09f000e 0x2db2050c1170012 0x93c2ea4117801a) (w 0x2860c680a08233 0x18223c3c7e70f0d 0x1eb25b6c9710c7e 0x177447647ad9352))) (q (q (w 0x2f065e0827c91db 0x1562457c247115d 0x940e44c618a5a 0x31a6232873898cf) (w 0x8da635c4650e31 0x31b613f8c3f049e 0xa0a637c3eb0ab5 0x14c2638c0810372)) (q (w 0x2a944124c738df6 0x79263ac76b102e 0x213a63bc2e10012 0xbdc18e4c7987d6) (w 0x31f6015831e98f7 0x66a63fc1dd1811 0x31fc18f4c81801e 0x15a4204858a9907))))))))) (q (q (q (q (q (q (q (q (w 0x2d6445e87a08b17 0x16bc03682308f43 0x1ac40e442318b62 0x29b6536858096b3) (w 0x195a642c1f91881 0x119c3954c8785fe 0x195c17d831c9913 0x18ac63f831a9917)) (q (w 0x29242eb4c7f859a 0x15cc42b4c8d8b62 0x15cc4294c8f9096 0x445ba4c919092) (w 0xa945de800f1927 0x443694c958542 0xa941508bbd001e 0x3c00886f4992f))) (q (q (w 0x15ba64cc8430016 0x184c4124bd597aa 0x146433c4c9b9042 0x327e2098046993b) (w 0x2f12650c44700fd 0xc62651c38d0716 0x36c1b14ca5839e 0x1e663cc8362994f)) (q (w 0x32a61c581b11212 0x32ae5b681d70a6d 0x28aa656c24f06c1 0x7e45504caf88de) (w 0x184c4234cb18f6e 0x2eea659c843107e 0x4437a88ad0c26 0x32d6659800b001e)))) (q (q (q (w 0x2c00780110341 0xb2438a4cb78a8e 0x32ee008819a9973 0x18f265ec2a10dad) (w 0x9b41e14cbf893a 0x1b3a660c38b1212 0xa941e14cc38d4e 0x331e2b9864c998b)) (q (w 0x332611585db178d 0x1a4a5a0c38f1681 0x1a4a665c13f027a 0x55427c40fb81f6) (w 0x333e0eb8538999b 0x1962668c15906cd 0xe5c1b249f793ee 0xa12669c3671972))) (q (q (w 0x2b1c2da4cd58136 0xab465c45b58b66 0x36c1b34ac78556 0xc418e4cd7863a) (w 0xc7266cc2d51542 0xc40ea8cdb9972 0x337e55386de99bb 0x13ae38484eb0cf1)) (q (w 0x18ea670c46712c1 0x18ee5f08bcd1612 0x31f2584c1130269 0x102c32d4c7d805a) (w 0xb2431e440d881a 0x76c1424ce385aa 0x339e1288c3e99cb 0x335a674ccb919a1))))) (q (q (q (q (w 0x176c49b4cd785a6 0x94c5e64ceb8e06 0x33be6098ced8c76 0x33c664682530b61) (w 0x162a351c6a316b1 0x105c27e4b598402 0x33d60ee831a99e7 0x32e2629c47918a5)) (q (w 0x33de18e831f03ae 0x45267cc1d717a9 0x7e432d831f0256 0xf0c1e28cb90402) (w 0x15cc2ac4cfb86c6 0x2c86590865a99fb 0x27a267fc2a516a9 0x16145904d018a12))) (q (q (w 0x33fe1158cfe9a07 0x28ac59884c90c95 0x341e15e83109a0b 0x26b2684c39506c5) (w 0x4439f4d0b94b2 0x1d440058751001e 0x3c00586f69a1b 0xc7a37bc83b0022)) (q (w 0x8745ab4d0f839e 0x44005819c9a23 0x3456165831a9a27 0x345e18f8113031d) (w 0xd8268cc6270cad 0xe4433b4d1b8722 0x43407e874a9a3b 0x1f1410887d49a3f)))) (q (q (q (w 0x4400587929a43 0x8dc1404d23801e 0x1f8211bc007005a 0x1f2a692c74501fe) (w 0x347e68f874301fe 0x348a693c00f0025 0x2c3694d239052 0x34a641b800f0022)) (q (w 0x2eea695c39f0789 0x105c2cc4bbb8022 0x70c4264d2d8b72 0x25c22b4d2f8fb2) (w 0x4341894d3187d6 0x9940288b6a9a67 0xd340c04d3584d2 0x34e60a08ae49a6f))) (q (q (w 0x2f9269dc2d1149d 0x25c1344be5844a 0x34fe19483b89a7b 0x3246a0c2bb0629) (w 0xd4c02a82189a87 0x111c2eb4d4586a2 0x7bc17881a29a8f 0x329c0cd4d498a8a)) (q (w 0xc7401882ff00d2 0x2eb26a5c2fb0636 0x353e18e8d4d81ea 0x1a426a8c2bd1495) (w 0x43440b4d53811a 0x19342a88b889aab 0x1884363870e8aa3 0x1daa175c2eb058a)))))) (q (q (q (q (q (w 0x2aca6abc825193a 0x19ac2928d598c22 0xd4a6aec5091ab7 0x152432a4d5f8282) (w 0x70c42446558a9a 0x358613488870faa 0xf1a6b1c5bb1835 0xaac1e34d658552)) (q (w 0x35a60ee84769acf 0x6026b5c1d10505 0x118c40b4d6d810e 0x35c628086da9adf) (w 0x22ba505c37d1415 0x22be2f785eb08d2 0x11a46b9ca690a4d 0x35d626784d30dbe))) (q (q (w 0x35de26784d30db5 0x188c6bccaa70e1d 0x194432684cf05ea 0x16f46bb4d7b8772) (w 0x118c6bbc5e90a52 0x2b2c2934d7d8346 0xa8c153878e9597 0x14041788af29aff)) (q (w 0x257c33483b90a0a 0x140436f4d818b76 0x35e43104d838a0a 0x81c6464d7985e2) (w 0x361e26989b49b0b 0x31026b8c5051ae1 0x22ec1dc4d898be2 0x36361ff864a9b17)))) (q (q (q (w 0x2d6645081dd16b1 0x994133801d0399 0x363e1678362839b 0x17ac234823f10bd) (w 0x118c4474d918bde 0xdb41b58b3e9b27 0x2cfe14983bb1102 0x36562b48c490b15)) (q (w 0x365e19783250d29 0x229a6ccc09704cd 0x105c2e74d9b884a 0x2f526cfc0811b3b) (w 0x229a6d0c56f0066 0x1c40b84da3829a 0x369e2dc89de9b4b 0x21d26d4c40907c1))) (q (q (w 0x1abc29281cd092e 0xdb436f868d099e 0xcd41dd8211167e 0x2d720e6c8810676) (w 0x23425aec8211936 0x12144a44dab845e 0x17b433285269293 0x26c463385589b5b)) (q (w 0x1abc0e54c678ae6 0x8b41404daf8d1a 0x15bc5c983f29b63 0x276c3074db38812) (w 0x26448149db85ae 0x133c2698a2a9207 0x25164a2847e9b6b 0x257c6dbc5090ed5))))) (q (q (q (q (w 0x14926dcc369071e 0x1a546c186478c8e 0x36ee50983b91b0e 0x1a126dec6470771) (w 0x1eac32c4dbf8292 0x1fd42e488bb1b83 0x1fd41b88d8a9b87 0x30760e98c1c9b8b)) (q (w 0x24726e3c5db0a6a 0x60c1228149012a 0xaec184866906aa 0x20644038a4b152a) (w 0x372619183710f1a 0x1e3c0f582070b92 0x370c3088dc50c56 0x207c11087f50f96))) (q (q (w 0x370c6a888209b87 0x354610387f50f96 0x1e3a6e1c0f50305 0x354440b4dcb9b8e) (w 0x37360a0876a9aa3 0x81c6e7c5bb0b2d 0x1f846a886090a56 0xee41938dc89aa3)) (q (w 0x81c3fa87cb06e2 0x35466a887e10c22 0x208415e82071495 0x1f843fa87cb1aa2) (w 0x37264e588169aa3 0xfe42ab4dd18976 0x1bec6c185290a62 0x19a43358aa70bca)))) (q (q (q (w 0x20644038817152a 0x18442b883710f1a 0xc8c6e886590cb6 0x374e2f8881d0b92) (w 0x14d42dc868702b5 0x37146e9868791ca 0x207c3fa83710f96 0x374e2e487f49b8b)) (q (w 0x8ec35286b71a89 0x1e3440c8a4b152a 0xc9c1918dd586e2 0x208415e87f51ba6) (w 0x371612c8dc50f96 0x19a42b88b870a51 0xdc42dd8aeb08c6 0x172445d8b87902e))) (q (q (w 0x11fa6e2cdc50fea 0x17fc35386190dd2 0xd4c10681470bf6 0x371230cc3711496) (w 0x5fa6a8c7e11aa2 0x2eba6e2c3530612 0x18445d24dd3853a 0x37662848bd09baf)) (q (w 0x6e418a4ddb8ed6 0x377e1d0878e9bbb 0x176c4a98dd7103d 0x250e4a187289bc3) (w 0x6041aa8081165d 0x378e0c483c8965f 0x1a0a6f2c0810505 0x347c0c14de19bc2))))))) (q (q (q (q (q (q (w 0x1e3c04489f51bcf 0xa9415482a10e52 0x37ae0c583c89bd3 0x37be0448ded8e52) (w 0x37a46f18d1f0306 0x35443f081410ed6 0x37ce4d287289be3 0x1a046f88b2f0552)) (q (w 0x37863f08d511bc2 0x15dc6facd710345 0x37de2dd8aeb135e 0x37c46f48def0301) (w 0x1f841bc876b1aa2 0xa843c74de19bc2 0x37be6f189f5054a 0x171436f86bb0431))) (q (q (w 0xd4424885050806 0x149c4b085ef0bda 0xd4c23881490a52 0x1ca440c8807102e) (w 0xaf412c82870552 0x8663f088210f96 0x2046f8c1b904f9 0x347c44d8df9862a)) (q (w 0xd446f782070e96 0xaf41a981410ed6 0x1f8410c87cb1042 0x205c2388dac8433) (w 0xf0c14382a90e52 0x377a10cc21906d2 0x378410c4dad873a 0x376440b42199aa2)))) (q (q (q (w 0x376608486849aa3 0xc9c1918b871ba9 0x9643e583b91176 0x2aa25c3c7f506e2) (w 0xacc5c34dd58082 0x357a5c3c7e10432 0x37a413e4ddf86f2 0xd4418a82070372)) (q (w 0x347c3e581830102 0x2e1c6ef876b1bde 0x37863f082190566 0x24726f4c2a91bd5) (w 0xcb40278085028e 0xdcc188818302fe 0x37a43948de106ee 0x37bc68f874b0f96))) (q (q (w 0x8641598ddf0ed6 0x201c40c878d0fc2 0xea43c74219970e 0xa741dd432d874e) (w 0x197a6f0c7f5170f 0x19645fb8679088a 0x37a61de88bb0c4e 0x3782109c6110425)) (q (w 0xa746f44dfb86d2 0x206c0c387291bf6 0x37a610c88250fea 0x1ca26fdc471102d) (w 0xda419682a71bc2 0x37ee6fd85ec9bc3 0x189c6fec8bb0779 0x14643fa82870cf2))))) (q (q (q (q (w 0x378610c88251bc2 0x86441287611b15 0x362c3fa4dff8fea 0x7f42e58c6c9c03) (w 0x380e32c8d190cbe 0x37fc33789531c02 0x209419683691036 0x209428c8de10432)) (q (w 0x3b408d4dff8432 0x2072702c1370272 0x289c703c5dd198e 0x93c12b817701ae) (w 0x74c29a840881af 0x172c1f08cc7103a 0x22cc09b4e099036 0x137c11b81fb02ee))) (q (q (w 0x38242ea8c6d088e 0x208c06b878f0c5a 0x18bc33d86110c4e 0x381c10c88250cf2) (w 0x184431388231176 0x35e10c88250cf2 0x35a26fc46919bd 0x37a46f08dff0a32)) (q (w 0x11206bc219104a 0xbf40998131004e 0x1fd41438302808b 0x37863f080d70ed6) (w 0x162429a856118d9 0x34647018659081e 0x254c33a8e0111c6 0xdbc10c88251036)))) (q (q (q (w 0x31b63fa87e10ed6 0x86441286271b15 0x1fd43f0876b06de 0x37a62e6878e9b17) (w 0x31b26ffc4e30c15 0x35c40b8d8b13de 0xda41dc40d79bc2 0x193a6c5c7f518db)) (q (w 0x184431388231866 0x8644128d8b193a 0x1f2c3fa874b0652 0x362e1a58310993b) (w 0x1daa64ec0d71939 0x35c3a58c9d1a72 0x14da06bc7cb0fc2 0x7d43264c9d8b96))) (q (q (w 0x380e04487289bc3 0x381e14383bb0fe9 0x1a32704c48f0c49 0x12ec4c146af8d5e) (w 0xa9c32d8e0b8e52 0x312a706c8170402 0x1e3c153872908e2 0x18d433d85b904a6)) (q (w 0x205c49c88231aae 0xa1c0ae87cb104a 0x312e70387f506d2 0x17f2703c6350f1d) (w 0x7b46d74a1f943e 0xaf44498d070042 0xc526d7c36b06da 0x207434281c70212)))))) (q (q (q (q (q (w 0x81c11d8b550d1a 0xc8c0a3814906a2 0x201c1dd83b906a6 0x208415e878d1032) (w 0xcb433c4e0f83d6 0x4246ee4e119c1e 0x1e3c5c584f708ee 0x18d433d823b08f2)) (q (w 0xcb41a885fb0bfa 0xc8c09d81470292 0xd4c70788bb064e 0xaf43fa83bb0772) (w 0x384430887cb1042 0x86441287f51896 0xd4a625c7e10f96 0x15446d74e0f943e))) (q (q (w 0x206441188bb1272 0xaf42fd87f50f1a 0x20726d7c7cb1042 0x384629686830bba) (w 0x27762b889dd0a51 0x205c2dc89bd08c6 0x184433d82591b5e 0x86441283690cf2)) (q (w 0x36be06b8c4b0fc2 0x357a709c24f0cf5 0x1f2c4108e15857a 0x1dac70bc7f506de) (w 0x36be3f080d71b5e 0x197c30385851939 0xb6c32c80e51a32 0x1d8433c83a7065a)))) (q (q (q (w 0x206c6258e010c4e 0x312e10c8daf104a 0x32763fa88bb1279 0x19e44b3c25512cd) (w 0x385c64e86270ec2 0x36bc4128c4b0ed6 0x311a625c7e10432 0x5d40bc867f030e)) (q (w 0x38406c81b105f6 0xb7617182dd001a 0x5e40c38257188d 0x3407080d902ea) (w 0x19ec3008c2f16ce 0x1dac070c2dd0cf2 0x36bc625836906de 0x1fd410c88250fc2))) (q (q (w 0xaf406b882085bb 0x35e3e587e10566 0x1d2c68f83290621 0x35c3fa87cb05ba) (w 0x424025868485bb 0x5044d381810206 0x14646af876a8097 0x35c16e87f516fa)) (q (w 0x35e10c88250fc2 0xb7631389530d05 0xb7616e89670ec1 0x260a171c6270cf1) (w 0x1ca46f789539866 0x26924b3c8170552 0x13fc2934c478282 0x20941d283c29897))))) (q (q (q (q (w 0x1daa64ec0d70432 0xaa43948967188e 0xf240c68df292cf 0x36be3f08d5f8282) (w 0x36bc69ccd390e95 0x259c3e58c9d0ed6 0x312a4b3c7e101ae 0xaa4394881708e2)) (q (w 0x1e3c1cf8b14993b 0x1daa58ac2a50542 0x34e43f083a51abe 0x1dac4b38b150f96) (w 0x35c10c8825074a 0x259c58a83c30fc2 0x259e06b8219104a 0x232a58ac3a30f1d))) (q (q (w 0x1254025843507fa 0x5840b185250a4e 0xda41d2876b0282 0x1f2c3c68819100e) (w 0x35c4b3881709fe 0xf0c3f08219104a 0x12e4b380d7193a 0x24c06bc1090305)) (q (w 0x2ce40a381490d0a 0x5861dc83bb1b8a 0x5860b083230771 0x5820b1c2931529) (w 0x5863c68819100e 0x1fd41b887b30f96 0x86602587e1104a 0x10d615d8d4306a5)))) (q (q (q (w 0x1a3437c85310af5 0x17ea24ac6850d22 0x1bec0d1852f0c36 0x6ec06486930d22) (w 0xaf45c48d070382 0x62451c876a92cf 0xc2e18581829473 0xf0264ec32f1239)) (q (w 0x14d43048b6d05fe 0xacc14381c3103a 0xd44133826b1472 0x61408484949473) (w 0x327224ac2b5069e 0xc541878109064a 0x83c0e18435092a 0x5459944958412))) (q (q (w 0xf8c6c181e30302 0x114c22b866d07ee 0x2cb447284170b72 0x125440e85d90a6a) (w 0x226c3a58a39040e 0x1e3440c8807012e 0x205c41187b30f96 0x12562c685f1104a)) (q (w 0x99c51cc2871bc5 0x327610c804b0f66 0x34e619781bb061d 0x40c08486850d1a) (w 0x83c1a68349030a 0x25c44d874b193a 0xde41bb83730ed6 0x1e3440c8807092a)))))))) (q (q (q (q (q (q (q (w 0x86402587b30f96 0x12563f088251046 0x9ac14380871bd9 0x327640e81c304ca) (w 0x1a340db82451835 0x6ec59986850df6 0x25c443826b0382 0x5243b58c9d0a9e)) (q (w 0x201c1aa81470282 0x2e8c2f8878d1032 0x3276412881f0422 0xda41088a3d04c9) (w 0x51c15d83569a87 0xa1c6f1874a9abf 0xde43b588871136 0x62c0dd8d429b5f))) (q (q (w 0x21c34287290d1a 0x357c6d7808d0126 0x32741bc83770ed6 0x125440f82111746) (w 0x1f2c3c68819100e 0x209410c804b0f66 0x5f418a44958fc2 0x6ec5c54c9d84d6)) (q (w 0x5241bb8c9d0382 0x2e8c6af835706a2 0x383c34085b09a87 0x29bc33484ff0b72) (w 0x40c0848b8a9b5f 0x70c2a88315065e 0x6ec5c44551857a 0x14bc37d8d970d2a)))) (q (q (q (w 0x16346d783730aa2 0x81c295878d1032 0xaf46a18209041e 0xdcc108881e86e7) (w 0x326c5ae82bd1a86 0x1f2c41184951042 0x20943f0804b0f66 0x1a14145868c86e7)) (q (w 0x99c13581c10376 0x20644038149012e 0xc340c244958f1a 0x12541ab809704d6) (w 0x2e8c6af804b0f66 0x12563f088250f96 0x154660d8a810cd1 0x17aa540c1471b7d))) (q (q (w 0xd3c0c04b5d8b76 0x19a42f185589a87 0x1a3437c82f10a62 0x4240f886850d22) (w 0x9a46a18315061e 0x8443c68819100e 0x70c21a8209041e 0x1f2c343881d012e)) (q (w 0x84440f82070be2 0x350e1a689a88d0f 0x1f8424a88250d0e 0x1a3224ac04b0f66) (w 0x7040dd86879502 0xd445d18c9d06ee 0x28e41344d5f86ae 0x28e64a681410ed6))))) (q (q (q (q (w 0x1a4437d8d491489 0x70c0e089671666 0x25c44d874b1472 0x824107894d028e) (w 0x1e3415e8d5f0422 0x357c6a188071032 0xdcc24a8821057a 0x1f2c3c68819100e)) (q (w 0x1f84412804b0f66 0x40c6ec42198432 0x7040dd897286e7 0xd4224ac209041e) (w 0x31cc2bd489b8422 0x259e15d89730d26 0x5863e581610fe9 0x207c51cc2b31135))) (q (q (w 0x14ac27488e3148b 0x189c32b85710ab2 0x3462639c7cb0386 0x5843f04d438ae2) (w 0x17fa0b0c04b0f66 0x14bc6d7c5fb1c12 0x1a543558dbf8e1e 0xc9c1918dd98d1a)) (q (w 0x37ce29a84e89bc7 0xa34704c08d12e5 0xd2413582650036 0x70c449c8930626) (w 0x201c4494e0f86da 0x224e1b6878d1032 0x14d430482130ad1 0xa4c44342138bb2)))) (q (q (q (w 0x207c2cd80531c2f 0xacc1a489730426 0x1e341b68819100e 0x19440708c329c33) (w 0x15a420485710a36 0x206c2ec85350426 0x5841b7876b06d2 0x22ec41187f50fc2)) (q (w 0x15c24440e18432 0x207c108859b06ae 0x6dc70c831101c2 0x6ec0d1868d0d56) (w 0x17c444981b90382 0x383c40e836b06da 0x1fd40b088231176 0x1f843e5804b0f66))) (q (q (w 0x38640388190f1a 0x1854244c0cd08fd 0x224e36c85fb0bfe 0x14bc1088a8106ad) (w 0x68c34686ab1126 0xc445c48d390382 0x383c0708821057a 0x1f2c3c68819100e)) (q (w 0xdac1b6804b0f66 0x208c3fa87e102c2 0x146417140e19176 0x17f43088d569c1f) (w 0x6c34880cd1aaf 0x68c1328269041e 0x2e2418a8327076a 0x70c7078821057a)))))) (q (q (q (q (q (w 0x19743c68819100e 0x1dac1b5836d06d2 0x2ddc6f14e1986de 0xaf41b6830f076a) (w 0x166428c895096ef 0x3446ab4de380ae 0x8441ab8de30d22 0x1aac3878daf0a5e)) (q (w 0x6ec0d1868d0d2a 0x208415e8b770382 0x20644038e191c1e 0xdb41b4865d0f1a) (w 0x19041b7876b06d6 0x1f843fa816101c2 0x86402587b30f96 0x5861d28dcc81c3))) (q (q (w 0x5841e081891b99 0xc4c198874b02c3 0x994135828702fa 0x355e0e18b7786aa) (w 0x33f270cc02311e9 0x365c37d8cfd8a62 0x8244b38e190626 0x20644038d57041e)) (q (w 0x2dda4b3c1c30f1a 0x386448e4b778422 0xc541078209064a 0x201c1a88d39061e) (w 0x355e0e1878d1032 0x2ddc6ab82bd12cd 0x2c524b3c1c3086a 0xa1c0b04b15873e)))) (q (q (q (w 0x366a0b0c35504ca 0x1e3c20481d9090a 0x2cb452485cd07c2 0x1d2c0b0820711ca) (w 0x18244b88611123e 0x206c1598a4f0c1e 0x2ddc40f85350bb2 0x1a320b0c967103a)) (q (w 0x8240ecc32506e6 0x34e41878315041e 0x2064403816106a2 0x16fc60d41618f1a) (w 0x1a444b986f9036e 0x207c6e683a51bc6 0xc1c24a821306aa 0x206440382b30576))) (q (q (w 0x6e440e85f10f1a 0x2e5a24ac1bb0382 0x239448fc5690b72 0x96c4b8c5d90a6a) (w 0x226c1a8881f040e 0x20740b081b9092a 0x76418a416192ce 0x1e3440c88071712)) (q (w 0x17ea0ecc2bd1a72 0x1be40d1852f0c2e 0x12540a38690892b 0x83c10481d90382) (w 0x253444d83511a72 0x259c0b08821057a 0x1f843c68819100e 0x86402587b30f96))))) (q (q (q (q (w 0x58640b882301c2 0xc4c048801b12e5 0x7663c68819100e 0x1eca4b3c18d0181) (w 0x9941458e090126 0x1e3440c880704d6 0x12c3d987cb0fc2 0x13e433983c296ef)) (q (w 0x36742da85b70d02 0x207c1038269050e 0xd4418a813b02fa 0x14e415e894d1136) (w 0x153c0e18c731042 0x2c1458a4c738f96 0x306c2dc8bf6960b 0x2c16313852b160a))) (q (q (w 0xe7c58ac583182d 0x8646f98a44982f 0x291602587b30fc2 0x207c5228b0511c5) (w 0x384639881d1be6 0x12c3d98219102e 0x2512522c1610fc2 0x17ec2ff82f1091e)) (q (w 0xa3c6ce85b70a56 0x10d418a817d04d2 0xd4c3c688191712 0x824103889b103e) (w 0x364221ac2bd06a2 0x344348870512f2 0x14ac2fd85ff0c22 0x1c1632e878d100e)))) (q (q (q (w 0x96c382891f0b61 0x83c21a81b90382 0x207c1a885d9040e 0x208415e889b06a6) (w 0x1f84639881d148a 0x58402587b30f96 0x58640b80e10432 0x68c21ac0931aa5)) (q (w 0x90410482648e0b 0x201c1978704923f 0x188a197c78d1032 0x1934328870d099e) (w 0x76404881f50d22 0x99419783130036 0xad415d834904d6 0x17c432e878d100e))) (q (q (w 0x70c48f88171046 0x17c42c68cfc83b3 0xd5c0be826a8c47 0x188c40f82110e0b) (w 0xc3c18a8d970df6 0x2064411891f03b2 0x15620ecc1c30f1a 0x188e274852b1a86)) (q (w 0x6c4386c0e505b5 0x25162ea88e30c0e 0xb8c22286230a6e 0x1f840ec862717ee) (w 0x153c0b083690432 0x12c3d987cb0386 0x1c14107837283b3 0xc5469c83250d1a))))))) (q (q (q (q (q (q (w 0x208c48f8b890c47 0xaf43c68819100e 0x291623185ee92f3 0x34d436580f90689) (w 0x6c52285770d4e 0x3e617681c304d2 0x1c1407c825d1a6d 0x190448f8b89062a)) (q (w 0x76441082bd12f2 0x1e3440c88070386 0x12c3d987cb0fc2 0x58407083b3102e) (w 0x19340fa8b7681f3 0xacc29a86090c22 0x76602587b304ca 0x19dc4b986111bc1))) (q (q (w 0x306c2cd85b900a6 0x6dc21a86f884bb 0x76440f825d16ef 0x99419783130036) (w 0xad415d834904d6 0xda43c68819100e 0x25e44108823123e 0x1ecc0b080f9103a)) (q (w 0x8643f087cb0096 0x764311830e83b3 0x1e3440c8807123e 0x58402587b30f96) (w 0x283a0ecc7e11046 0x221c2cc8c1b00a6 0x2a4a12ec241048e 0x19dc443832f8c22)))) (q (q (q (w 0x306c2cd85b900a6 0x25cc34686ab036e 0xc1c109881f04ba 0xacc15a82bb0692) (w 0xda43c68819100e 0x6ec0e081b9103a 0x18b433c42138be2 0x10244d588bd07c2)) (q (w 0x188e40d85d90a6a 0x306c2dc832f0ced 0x5146f1876a865f 0x1a4c5f5832e828b) (w 0xc440be80c9110e 0xda40a2878d100e 0x201c0a3825c865f 0x50c1c4425d8f1a))) (q (q (w 0x1a9c34289798d9e 0xc9412e89ab8d1a 0x188c40f8145065e 0x1e3440c880706ae) (w 0x20741b483b30cba 0x25c440f425d8be2 0x974103821104b6 0x7040dc881d0426)) (q (w 0x52434842138376 0x3241338241092a 0x1e3440c880702fa 0x366212dc2bd06ae) (w 0x185423f425d8482 0xe242fd85ff0286 0x1b6437d86cf0a5e 0x97424a8d970d4e))))) (q (q (q (q (w 0x163412d8d8b188a 0xecc32e878d1032 0x11fa12dc2bd06ae 0xbd432785fd099e) (w 0x1a1412086ed0d1a 0x5f406488870d26 0x1e3440c88071a0e 0x26843b5425d857a)) (q (w 0x1d2c4d5836906ea 0x51412e8331064a 0x201c1ab825b103e 0xecc32e878d1032) (w 0x96e41082bd06d2 0x17f437d86170d29 0x125444980cd0a5e 0x98424a8691030a))) (q (q (w 0x8441078209069a 0x84c41082bd04b6 0x208c0ec81c10376 0x1f843c68819100e) (w 0x86402587b30f96 0x3e40b080e1102e 0x238c582881e83b3 0xacc15e88211be6)) (q (w 0x2c144a242138f96 0x2fdc171881f088a 0x1ecc3f08df30c4e 0x8640b083690096) (w 0x3e440e81d901c2 0x97637d8dbe84b7 0x1a540f881f71489 0xbb4382821104ba)))) (q (q (q (w 0x206448f830f062a 0x6341e042618f1a 0xa1c14a87291a3e 0x2cca197c17d04ce) (w 0x16021bac78d100e 0x17b42f5838987fe 0x2e2a311c241048e 0x51431186a712f2)) (q (w 0x1bfc387825d1b5e 0xcbc6c582ed06ea 0x1f2c3c6881906ae 0x19041b483b30cba) (w 0x341a0a2c81d0426 0x1bec34982ed019a 0xbd42fd85fd0a5e 0x84410782091bb2))) (q (q (w 0x9840e081bb028a 0x201c109825b1042 0x1f2c3f0878d1032 0x190440e81610cba) (w 0x76402587b301f2 0x12e40b80e10432 0x176429a862d1b51 0x2fc4299856a819b)) (q (w 0x20942e487e081c3 0x207c14b8df681f3 0x3144341881d0bb6 0x20644038a950c8e) (w 0xcd41b888170f1a 0x2f520a2c8230fc2 0x1b1c16241618a6a 0x2cbc5258d83028e)))))) (q (q (q (q (q (w 0x36ec143823b1b0e 0x1a041b88dbd152a 0x1e3440c8807028a 0xcd419d87e1060a) (w 0x205c02585f11046 0x2a541448dba828b 0x201c0a287b306e2 0x209440b878d1032)) (q (w 0x208c07c833b0fc2 0x134c6c68528828b 0x19a412286951b06 0x201c1b88a6f152a) (w 0x1f8440b878d1032 0x51464d88211046 0x208c07c833b066a 0x15d46c040f9904a))) (q (q (w 0x207c23185bb0bd2 0x1a0c62885db103a 0x1f844128371100e 0x205c2f880f90c82) (w 0xa046cf85b2828b 0x8844608c068377 0x6ee34088990376 0x76635486ef09b1)) (q (w 0x15c42f485b90375 0x12c29484bb0cb6 0x3e40a28a95050e 0x205c23187e1104a) (w 0x16ec4ee85e8828b 0x118c0a2881f0377 0x51640b80f9104a 0x84e12482530b65)))) (q (q (q (w 0x51412dcbb10f65 0x5163f0882506e2 0xeea130c2cd13c1 0x117c228432f850e) (w 0x1b9436f841d07ce 0x1f8454a882486eb 0x2a9c15c8d4487cf 0x141428083750d76)) (q (w 0x201c5978acb0292 0xdc440b878d1032 0xa1c2c687b31042 0x11cc45344d9852e) (w 0x2dc46208c3f1a2a 0xa1c26c881d03ba 0x5143f0882507ce 0x2d9226cc04b0f66))) (q (q (w 0x2dc418d8c3f08e6 0x186c30c456b83ba 0x373c597834f0cd2 0x20642b5881d0a5a) (w 0x20843f083710f1a 0x16ec0a2804b0f66 0xa1c41284d9103e 0xf9a26cc3e70536)) (q (w 0xf9e3fa84d90526 0x19a226cc3711ab5 0x2a5414b8df70c36 0x207440f85bb09b2) (w 0x206440385dd0bb6 0x20841b888170f1a 0x13640b187b289b3 0x3e441287e107ce))))) (q (q (q (q (w 0x302a07cc7f5028a 0x301a0a2cc0905f6 0xda41dd43e7987e 0x18666bd83bc89b3) (w 0xa5c1b586951ae9 0x229a311c6510536 0x1abc633462d8222 0x14b414d829706d6)) (q (w 0x15cc30c83bd0772 0xc143c68819103a 0x18663f088230096 0x303c234833b10d1) (w 0x223c1b6836b077a 0x1e3440c86478776 0xee2354c58d0fc2 0x272a311c5730c46))) (q (q (w 0x188c19a8aa71aea 0x16343c68819100e 0x2074354881d1046 0x205a311c8230fc2) (w 0x188c2b582871b26 0x208c02587b3102e 0x133c4ec46238cba 0x11b42dc88af0cee)) (q (w 0xeec4478c0f06d2 0xa5c6be46a98ae6 0x15cc3c68819100e 0x1aa440b83350676) (w 0x207430c833b066a 0x205c3c68819100e 0x2e72354c8230cba 0xda433c86770a3a)))) (q (w 0xa1c18183bb0ed6 0xc6c5ac85330c02 0x12c0ee87e10ad6 0x1fd4311881f0d52) (w 0x311c7b301f2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,79792682979110599140712462),(26,71939646596776408078729384),(33,954875282531164297),(34,467996044942069503757403734160),(37,12483739734),(46,626464157735231702525732356240),(48,111611974123661),(52,134702725243019),(53,8929278096048784048332),(79,11678122127),(80,869294794446397585),(87,1139547610761617589),(102,626471715551029907880077263014),(106,8154433764212744593544),(107,3691102215),(111,116009685147786),(112,1089998668676251814),(113,122060556288147),(115,63475173277808086433841299),(116,56826191806242788984725530),(124,138551351525462),(125,123615100178949695544115210),(139,8929066404873044705419),(140,130307833036971),(143,3283880759480446754830),(162,76171514204267914326335655),(173,9187577560622870315190),(176,8966189605742276034694),(177,68723839295535),(183,121508719665298),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(221,1121465033873432656),(222,2089335797133173826439968242941962),(228,10846928735012546469894),(229,10847144907794660253702),(230,11053799358312139906719129391511691749409989976098),(236,2434136767347830231678982132613144),(241,71939609680754869359984774),(242,1035923583082487942),(243,1035927981128999046),(244,1035927981531652230),(261,2170465435547780508135207559380998),(265,1071985917487882413),(267,10994520702001000833034),(268,138550948839510),(269,10994736881380184383498),(275,1425454),(280,71939794188743396533059756),(281,1053944579064430763),(282,1053937981860438154),(283,589330187723269991831885373575),(289,1115162498626862568999740453831568170053509146),(301,95663283511356),(302,1010196553185014907750503055410),(304,8966153548354599370920),(353,11289668611578937106450),(354,11289920813158069854226),(355,11289920815357093109778),(365,837769598330101906),(366,42041886288395236339634074144097034396),(367,1089971177462849682),(368,1089973376486105234),(369,1139547611231649980),(373,36272091640008663909163026),(375,1058448728716075162),(385,35738087718941),(389,31339772698638),(400,824256600088977543),(406,1139514620849135702),(407,11878801468),(409,35738087759897),(441,14351864157160289263626),(442,8275485592711739674375548742156298),(452,13282196222757367849000),(490,14794739153262386675778),(495,16711983256),(499,8781654582419776725158),(514,14026547292),(516,1071983720075436198),(518,16711819465),(526,1486246156249423882),(538,14942159963120948363279),(541,1026940026280878283),(544,128108541313191),(545,15906709713),(569,1071953480082710663),(570,1712272),(571,1067475718978773158),(575,1522263958689046546),(576,1522279351851835410),(580,1522263958689046551),(586,67128468243458542767206983551720685602),(595,103916131229862),(598,1071984270166999257),(620,12684107824),(623,16617317549041412627748213487919570978),(628,9335174031210683580598),(629,9335169510015715664027),(653,1139536064882999453),(663,194620672491619),(664,194621209395299),(665,16242262243),(667,15705358563),(668,16242229475),(669,16040878255),(680,601692660903840130614291816495),(693,1071983717189550255),(701,544992186337779753),(704,13282196222757367775272),(708,128108541313192),(709,9150657044280012767398),(722,139101174210713),(730,1090000867967975594),(740,68723839295544),(743,6510166030),(745,138554371817644),(746,130307833036972),(747,138554371571884),(780,41210733284092407206825170724438081582),(784,13724918087124272185396),(785,9150657022836850999342),(786,13724936103172250435636),(790,6752197464743073595478),(795,9187582055974079889589),(796,9150688575525389566132),(797,76473708765685620539818156),(798,1135041812513849524),(799,1135043461982617780),(802,7121163854919699726416),(803,20605488368702659740271701675466948642),(810,16711983320),(815,1121521666105114777),(824,134706416558269),(834,14351864145614343323654),(835,2028404386283927211470834052063238),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,2312442300355490579888528234397714),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(844,3318025),(845,3350793),(848,3350811),(849,2028374673607142817089751238328326),(850,14647165183078376472610),(851,14794739135668052885538),(853,3187043),(854,8228094636420488282251),(858,3186987),(861,3350827),(864,282280554095039643588122443794),(866,11326598117525976858630),(867,3350835),(868,11548112178695171801122),(870,3350841),(872,3350845),(873,1035908187906162790),(874,869297544366366874),(875,106115422879917),(877,14942313105852063088706),(878,1089951383434608754),(879,15052993570294320398402),(880,35737819283481),(883,3187027),(885,702641815480746012),(888,307039356319737415769300418588),(890,1116972981198831736),(891,1053941280395296874),(897,1058448728514674830),(900,136355885244595),(902,950361788171845811),(904,122408203798455938494070850),(905,4612231017761222754369),(906,1026919683100868776),(910,20771540461079818354592964227447070754),(927,684627416971264024),(928,1121529911972421813),(943,2454431560583041301546289728946210),(944,1139547611231781084),(958,262466260686382163557678661638),(959,14563418204),(961,819754099772031030),(963,837768498281513018),(965,864771402066083904),(967,98967590600790),(969,80273610948704),(972,70729097265498520043225259),(974,73450877460088965743984778),(976,76473524235187892396441739),(978,20106601897586841678289148997976522786),(980,1135006073687965820),(981,1777761),(982,102266258800666),(984,53199119357155448965939336),(987,8966153550553756844200),(989,128108541313201),(990,112434676557185976996888658),(1070,95667176079409),(1071,13429788191944845393964),(1072,105564794388529),(1073,6510166086),(1074,6980165699),(1075,6980165667),(1077,1116971880478679089),(1078,26391433527313),(1079,136354877743200),(1080,102816283074587),(1081,1094503917571219657),(1082,66528238952536),(1083,1035907085978312785),(1084,12282380423),(1085,463901001410535466),(1086,100617059246215),(1087,1094478076094898346),(1088,4362534959),(1089,12281339927),(1090,6752310054181652938822),(1091,481917598943272974),(1092,66526963753040),(1093,136351924748346),(1094,544984488548442160),(1095,544988886595018800),(1096,1094477525801844870),(1098,562985691509096496),(1099,563016481123033141),(1101,481918149437308975),(1102,725165861937872960),(1103,247617025508219547944967749660),(1104,8781695141208057634991),(1105,1139547611231568050),(1106,851266649557827642),(1107,80273610948694),(1108,2176963522319282823190),(1109,100616656593031),(1110,1134987379708313724),(1112,16980418780),(1113,100065961238662),(1114,8781442908839042203787),(1115,869298093920985248),(1116,1139516820342284448),(1117,1116998272918667321),(1118,139103523545288),(1119,136351656386614),(1120,1121529912374952103),(1121,1116998272918749241),(1122,7121294490094010843182),(1123,69823878667341090608521391),(1124,9298028306845622304814),(1125,14315123807345938333762),(1126,16980418748),(1127,139104933011672),(1128,103366643761291),(1129,106115422896301),(1130,16309330098),(1131,1139516821147631770),(1132,103366643826827),(1133,6899852479376994861102),(1134,824241204979908742),(1135,8781708627814328426662),(1136,1062978718233223343),(1137,1139547611231699122),(1138,1094504467595583658),(1139,1139547611231748312),(1140,1044962120432017583),(1141,72241730306570348957933743),(1142,1040432130981970062),(1143,1134992872366907451),(1144,68723839205405),(1145,8781492448434473517195),(1146,66527366266918),(1147,614054529363309102598229131288),(1148,783706608773414958),(1149,1053905541636317280),(1150,116560246309013),(1151,7563885732483294199948),(1152,16309330130),(1153,8781492448984833335435),(1154,8781519474430888452238),(1155,1035930179346415643),(1156,869297544702107818),(1157,2040037),(1158,102816619372691),(1159,9335174032309725266120),(1160,1071985917487980717),(1161,4612167936026263920666),(1162,35737886384145),(1163,6494024117452704669832),(1164,76169411036729088465535131),(1165,2028448957264014187361744988487686),(1166,2028404384168011861222355525255174),(1168,481917598876090382),(1169,91816133935174),(1170,9150639008432972570679),(1171,100616455241779),(1172,563016481592983602),(1173,71939720181062681064751242),(1174,9150422825756194070571),(1175,463924642386993199),(1176,563013732344274973),(1177,1071985919098314891),(1178,1071985919098437741),(1179,1071985919098216587),(1180,66524816007216),(1181,1071952929722843179),(1182,35738087784477),(1183,9335043359741414219832),(1184,57181114597393),(1185,5313207285414621790256),(1187,139102986403957),(1188,1094496770007195795),(1189,1071960626908471438),(1190,517946946456313882),(1191,134706416476306),(1192,139102986403949),(1193,136349643186193),(1194,2312442309423725647719788750356546),(1195,262473514573404318147650568258),(1196,1139544860908855483),(1197,1139547609688088764),(1198,15906250832),(1199,68726658138172),(1200,68726658039856),(1201,7084252354570109820987),(1202,130307833028746),(1203,62871263855890825760325768),(1204,8634112159971199967296),(1205,16711876713),(1206,136903694622889),(1207,106115020251296),(1209,16616688732438838669006218255830958086),(1210,1049464071731683532),(1211,1094477526070509718),(1213,1094477526070542490),(1214,869297544030929050),(1215,12953428128),(1216,14564253830),(1217,6510280721),(1218,1094498969164882074),(1219,819750799357165583),(1220,122059885224090),(1221,851278746333962378),(1222,5838684185),(1223,1094498968359362743),(1224,100617461874835),(1225,563016481593032760),(1226,1099011915513651410),(1227,47832715468825),(1228,68723839270941),(1229,1139540462862344349),(1230,34760565358550211042435099),(1231,68726658187338),(1232,106115489833113),(1233,134702725243050),(1234,213009),(1235,3959660566),(1236,385050),(1238,1099011914909311159),(1239,59380540907593),(1240,66527366496326),(1241,1071985919098437771),(1242,6510280777),(1243,48384350666807),(1244,106115422724249),(1245,68725986951245),(1246,7248609377),(1247,436896997308817433),(1248,5838921754),(1249,10402586679),(1250,61057026490673648194666635),(1251,8966176068551893532811),(1252,106114214789265),(1253,794712),(1254,123314123386402266510065730),(1255,68725987016733),(1256,14831853656),(1257,136351119515694),(1258,95667175825457),(1259,1035925232752582790),(1260,134698295418968),(1261,133605830877331),(1263,7248551984),(1264,1035928531555958952),(1265,136904701575337),(1266,9298276039463033012434),(1267,1071984270166999240),(1268,794716),(1269,9187550532427431993513),(1270,1121529913046130869),(1271,1810529),(1272,56630687957009),(1273,9335174031210750705864),(1274,106115020071065),(1275,1121515062860415036),(1276,1121529911972389045),(1277,1139544861848600780),(1278,73148203350883731512639627),(1279,15089828501748159987722),(1280,47832514355250),(1281,56631359103050),(1282,8389460045),(1283,139104530301141),(1284,68726456852557),(1285,123617277192009961460531234),(1286,2028456387322249135360833805762570),(1288,12507189738243388162054),(1289,68727597441077),(1290,145657470096019569166547312004427082432546),(1291,9187577554025263325362),(1292,1139540462862344379),(1293,100617260769449),(1294,122060555894867),(1295,8191345224424454766619),(1296,8191345209029412741142),(1297,76171108344370893549813914),(1298,139104932921525),(1299,8781442908838840983698),(1300,1139544861915447469),(1301,309517956149306867213540851746),(1302,869290396869722256),(1303,12953321533),(1304,56630687957006),(1305,68726658236496),(1306,139104932790485),(1307,76473745623141674552754376),(1308,806203161198420015),(1309,14161469587),(1310,106115489857585),(1311,66528238764073),(1312,68727262240860),(1313,1103485275349622938),(1314,6980116528),(1315,623996742166823858302160109778),(1316,1071985919098724522),(1317,562985691509047338),(1318,20605488388510002600252167781001789506),(1319,1139544311555596466),(1320,6241755206),(1321,123615616849935886723506194),(1322,12470512452569527910470),(1323,15089828501748160110606),(1324,1103484725191131290),(1325,134702725243034),(1326,8744815161660094955674),(1327,6044467583472009910183531433517066),(1328,12470521474612927840340),(1329,68915893012521213693763723),(1330,76473708738656327737770163),(1331,1237018),(1332,20605488368702659740253697723727413314),(1333,58830449516621),(1334,2434149150677748454006948261855266),(1335,563016481593065532),(1336,563016481593188444),(1337,15089733908562725429254),(1338,15772475614),(1339,1058467972988231819),(1340,1058466872805515403),(1341,13623754766),(1342,138554371547308),(1343,139104597278893),(1344,14351864159359312551942),(1345,1139516821147566234),(1346,103366643826845),(1347,1089975025887764626),(1348,8929066404872709161106),(1349,846779545692643467),(1350,1058449279075721355),(1351,1089993170380030154),(1352,123314123368387317909225538),(1354,68723839295536),(1355,116004383023174),(1356,122105197422654854925713442),(1357,1058452027854921882),(1358,122060555894859),(1359,8634076146573316931722),(1360,133603213631654),(1361,13761721467540317995042),(1362,68725986951197),(1363,15089887047994768236578),(1364,125359158263965),(1365,16712007797),(1366,2150183021712667094620374800023562),(1367,5838921742),(1368,1139539913106481325),(1369,16712106073),(1370,136905573015644),(1371,63227757641747),(1372,9298280542512233480372),(1373,136904701575369),(1374,9335124487215729164461),(1375,1139547609687875765),(1376,123615948967898105889701911),(1377,73146948904729977818603690),(1378,8929070911221921120426),(1379,68915893003520062491336849),(1380,1089993170380030027),(1382,128106058186860),(1383,284758249370278387237243076642),(1384,2028384577127457100133599765872650),(1385,1071983720075411561),(1386,1135041812513849533),(1387,1269782),(1388,1139540462862180509),(1389,1139539913106366621),(1390,14564253847),(1391,106115489833105),(1392,136905506881717),(1393,139104597016685),(1394,3691200537),(1395,130307027779789),(1396,127005875183751),(1397,68726658236513),(1398,128101494120545),(1399,56630755123282),(1400,9003105606930432450630),(1401,297140974714950986839901093940),(1402,139101174456480),(1403,2434178864865468816020628893401122),(1404,170161124192868125561281504387281610932290),(1405,1094503914618151051),(1406,1121529913046376658),(1407,1094477525197996179),(1408,106115020095645),(1409,481939041164943371),(1411,1012671525831125987456742391842),(1412,7969817682696907849863),(1413,544988887131889720),(1414,66527366348848),(1415,8965964399367460831366),(1416,12281339943),(1417,139104932790453),(1418,76473745668180420343922876),(1419,30790016974873),(1420,1139544311153000629),(1421,1139544858761240749),(1422,12953550897),(1423,1135041812513890484),(1424,1135044011537268916),(1425,94015492808802),(1426,74960485185552973719994464),(1427,2150183023526277184971203076702218),(1428,8781713157803979694219),(1429,846779546028163211),(1430,8966189605742276329642),(1432,309521583849251543470790049826),(1433,15089733922307694616582),(1434,563000534983188533),(1435,68725651284021),(1436,117269494144196338226946082),(1437,122105197422654854925770786),(1438,102816485294234),(1439,123617129618057371649957922),(1440,106115422830749),(1441,133605831155925),(1442,8781442908838572466311),(1443,1058449279075868826),(1444,1094503917571219669),(1445,1139544860908757171),(1446,5838675982),(1447,8781695141208057569449),(1448,1094478076094881962),(1449,1121529913046163637),(1450,1040428282691272873),(1451,103366643761299),(1453,91812442529806),(1454,68726658236464),(1455,15905456176),(1456,1134965936546906186),(1457,9298023808193931911324),(1458,98416425255046),(1459,8966135548799832473746),(1460,563013732276863021),(1461,16616688737389691836617105506075492358),(1462,9298276039463032750258),(1463,68723839295505),(1464,127005875363990),(1465,6567734513308464062525),(1466,8781438389294415822982),(1467,282281160218219465731658104847),(1468,138554371711148),(1469,79171347464273),(1470,9335047844098044567611),(1471,8929061901823508660370),(1472,837748699420827695),(1473,1876088),(1474,136905574121561),(1475,4362567697),(1476,517946396499173414),(1477,29922832695026112912244742),(1478,26391433494545),(1479,702630267789516861),(1480,1058442130840731787),(1481,1071983720074961031),(1482,563016481593163832),(1483,15637250096),(1484,163425616307353245215308726278),(1485,37783175100541702561488938),(1487,6751778579394152751146),(1488,1035927976296177703),(1489,562982392705753130),(1490,68727262240828),(1491,2068969203979630533421375311396870),(1492,522480785875066930),(1493,9335174031210079281335),(1494,385046),(1495,6979715089),(1496,4362567727),(1497,837755299846488091),(1498,48384350765111),(1499,8929021365024385925136),(1500,100062806736950),(1501,8929251051358054056050),(1502,8412584591307564245127),(1503,68915892971992665942253714),(1504,579413066993516285054074077322),(1505,589330187833995492820373520522),(1506,71939498793112749145948328),(1507,8781496958631842013354),(1508,8781496958631842013357),(1509,8781492448984833540251),(1510,9335169527061367193780),(1511,864790096045736000),(1512,6510313489),(1513,102816283992218),(1514,1071983720075149446),(1515,8966189605742276296870),(1516,126456722677824),(1517,8966189605742343676070),(1518,76473487157030168680571050),(1519,76473560948512811589664939),(1520,1139544861848338604),(1521,71937949244090909535092874),(1522,9335124487216131694765),(1523,1139539913509036205),(1524,8781492448434943377550),(1526,282281160255261575416230772770),(1527,1053964372689502346),(1529,8929278042715825545322),(1530,9298248963432396005392),(1531,1139547611231781052),(1532,8486321992267675230262),(1533,106115422920864),(1534,1139513522210095274),(1535,8781708649256550097071),(1536,8781442908838773792903),(1537,6494042137350181625991),(1538,788223404620783751),(1539,8228072112375037477002),(1540,136905574105255),(1541,76171514204267914326343847),(1542,589330187723269991831885406374),(1543,66527702081584),(1544,139100771664029),(1545,139101174456496),(1546,14026547288),(1547,626472924513734003457416241333),(1548,1139544860908757149),(1550,9187550532427431927977),(1551,9187577560622870315189),(1552,9187528014429429596364),(1553,517972787932479526),(1554,15368659031),(1555,10201538649),(1556,136349643120727),(1557,7822288785896996495509),(1558,106114617516192),(1559,134704335896755),(1560,128108541386920),(1561,16644243545),(1562,134702456807590),(1563,70427603743407104456769676),(1564,1053925882802675799),(1565,1089954680358510679),(1566,139101174358189),(1567,1071953480082833547),(1568,1089973376687440038),(1569,15772401839),(1571,3959660561),(1572,1071984816164249742),(1573,14831853648),(1574,15570501721),(1575,6936818041062713122950),(1576,15503966383),(1577,122056126210131),(1578,106115422748829),(1579,75263159357832243644145800),(1580,1103511113872875695),(1581,1139514066059526192),(1582,1139514066328027184),(1583,7969808679346547925128),(1584,517972787999858726),(1585,14564303000),(1586,106114214731921),(1588,1134986279256858705),(1589,702640713217220636),(1590,12684107832),(1591,57181517570086),(1592,1071953480081793039),(1594,138548934787152),(1595,599232499111751435999570624679),(1596,1135033558256771143),(1597,103916131229846),(1598,12282093703),(1599,1121529910160433327),(1600,68915413320611904489668742),(1601,1121530459916198038),(1602,8929061901823508881577),(1603,136904768463029),(1604,9664462929),(1605,1121523862846480534),(1606,9298230999068712468650),(1607,1117025763930816617),(1608,1117021365884239977),(1609,4827778040735130712100415426609286),(1610,71939498851661743459262606),(1611,69521647212432485109850214),(1612,1116991675178483832),(1613,1135040155125456982),(1614,2029367053930761338907),(1615,1049431082355728518),(1616,1067447680156934282),(1617,589328374592853540312551121064),(1618,824256600089108630),(1619,846779546229465235),(1620,70729281732942006387622062),(1621,5111781311830583937523975525310631),(1622,1067456478330634413),(1623,2535571096775453897606653429432337),(1624,8966153550553756868782),(1625,1135043461781430389),(1626,76171477310752275358351477),(1627,124806650757288),(1628,8412557571359201657000),(1629,68915413320611904489603206),(1630,106115422871725),(1631,1135041812513841332),(1632,7121285486199667286183),(1633,11695686131284848214050),(1634,106115489980585),(1635,66528238952504),(1636,1058449279075877039),(1637,15089733908563463725062),(1638,999920077112828061),(1639,1089995916675719335),(1640,102816283967627),(1641,68915671624569631903293594),(1642,8781438402490166026375),(1643,102816619511955),(1644,133603213631623),(1645,8412557571358731862166),(1646,8412557571358731853959),(1647,2028448957264014187378789700739106),(1648,68726657777681),(1649,9298262511619103187123),(1650,8781474434036232470663),(1651,8781501455634198216843),(1652,68915671624570731549229195),(1653,8670987630975357599883),(1654,76473708765685620539818161),(1655,626472622208496606211506397364),(1656,9298230999068712509610),(1657,122059884806219),(1658,127005875388591),(1659,8523422685585472848022),(1660,8781690634856765399174),(1661,41376846236096820702572865274309132422),(1663,8671010152272834715817),(1664,8389402653),(1665,9298280542513239851177),(1666,20771641892936387919147812837428363298),(1667,517946396499173398),(1668,1139513522210095258),(1669,73450582312183786861117594),(1670,810742502202212376),(1671,100617059377302),(1672,846779546028318867),(1673,8412526040113959207050),(1674,100617462005907),(1675,6752256017036995592327),(1676,139104933011688),(1677,1139516821147631786),(1678,1139544861982597307),(1679,12215058455),(1680,8633913996085943459883),(1681,98967590600800),(1682,102264782405655),(1683,564555065922452710034360025104),(1684,1035926881885814886),(1685,139101174407328),(1686,130305751867434),(1687,9150620988537844391975),(1688,56630687907887),(1689,47832514355238),(1690,136123914136696357036982884273683326713862),(1693,1139544311555645621),(1694,3221610534),(1695,35738154885145),(1696,265742617134940179),(1698,90068884541281916531621932),(1699,138554371309709),(1700,14905496164052754554914),(1701,134702725259445),(1702,1237039),(1703,12282380335),(1704,68725248335889),(1706,6442901527),(1708,16711065689),(1709,1121465033202303036),(1710,1121465033202040861),(1711,2535548808413768866215935795871778),(1712,70730646769417284110114830),(1713,563008783870550063),(1714,869298093920878737),(1715,869298093786661009),(1716,8744797145060078903469),(1717,8781442908838773768327),(1718,3154329617),(1719,704593),(1720,122408351372412926619615298),(1721,20605488368702659740271712122236895298),(1723,1002768005775273026318007664706),(1724,2434178864865468816027776591470626),(1727,810745251450986582),(1729,123315045737123898500644930),(1730,9298230999068712468523),(1731,8120967241),(1732,837770148085809267),(1733,2250768520160596942870),(1735,846779546430816403),(1737,66526963572784),(1738,74962182506741865060286606),(1739,123617129618052973334986786),(1740,3221610538),(1742,13623894030),(1744,1071983720075149463),(1745,6899789433930282745942),(1746,56825417187140972093513867),(1747,15905595440),(1749,129205234262155),(1750,869298643206905942),(1751,112434676557185976996626482),(1752,8781708621766947094667),(1753,1071983720075149455),(1754,2535600814892773518725530872250402),(1755,702630267856855126),(1756,58337644507907576866545750),(1757,20771641853318679109707977365339308066),(1760,16712106081),(1761,1237006),(1762,270248417060904986),(1763,9187573052624927580329),(1764,720982),(1765,616567590478671110747331067990),(1766,85767678812187),(1767,68726658187306),(1768,1777750),(1769,6979854353),(1770,8412710679451136041097),(1771,134698563887164),(1772,168799994745461830155495944966730982686754),(1773,702630267856797713),(1774,91812912316438),(1775,68723436568605),(1778,1071953480082833423),(1779,12215058446),(1780,9335119983613417160790),(1781,106114684526737),(1782,869291495642546192),(1783,869290945887281238),(1784,792729753094307879),(1785,9335174031210683621558),(1786,20771215915288153484462606280588328994),(1788,53199193189111658608508943),(1789,59379399655441),(1790,9150449851749722759216),(1791,1099011914708263090),(1792,1116998272918667324),(1793,9664380943),(1794,65288709594695068021751942),(1795,9335174032305966874710),(1797,119306676084822),(1798,1121493625739747414),(1799,1139547611231387805),(1800,8191142561890930810966),(1801,1139531664621674667),(1802,517946946456313885),(1803,481920898216353806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2484400,get4 s2484400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2484400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8842d984e50ec1 0x316c29346a98b9a 0x1abe1dd836908c6 0x103c3dd46cf850e) (w 0x146a36cc8cf1a32 0x233c68c82e3081e 0x30241108e068dcb 0x1bbe1418281039e)) (q (w 0x9dc31a8de90b61 0x24dc60381cf1812 0xf9a13bc6ef0d06 0x14e431386ef9812) (w 0x12c34186cf04ee 0x31fc3548dca84ef 0xbdc58a46a98d06 0x1aa46208a250c6a))) (q (q (w 0x206c13b81dd19ea 0x196213bc04b102e 0x289431a8589081e 0x156425d896a8d53) (w 0x310439481b91306 0x14b470686a91afe 0x12c40b86d91042 0x1bbc34146cf903a)) (q (w 0x11a454846ef8c4e 0x12ec34a85290a4a 0x17ec2fc865b0572 0x15c42ba85770472) (w 0x30242ac878f0c22 0x201c62081b9039e 0x2084025878d1032 0x1aa2382c7e1103a)))) (q (q (q (w 0x14b438287bb835a 0x207436786ef1042 0x382a367c8170096 0x1bbe63f88cf1afe) (w 0x15ac37785331b41 0x207c36781dd16e2 0x12c3d9862304ee 0x9de07c87f5102e)) (q (w 0x14d4311c2cd149d 0x1bbe40d88bc8d9f 0x191a434c1411351 0x1e3432e858d0526) (w 0x208c40e87e11032 0x9dc3fa881701f2 0x224e0dc855a8c8f 0x19ec33c85cb0199))) (q (q (w 0xda41b7876b0a36 0x1e3c0eb84090776 0x14d414987e11036 0x992066c04b0d9e) (w 0x162c47281b9040e 0x14d406681ab0b9a 0x123429240cd8526 0x185426785f90d9f)) (q (w 0x11b437d86df0a5e 0x20844478b3f08d2 0xa4c323854f019a 0x1e3440c88070b1a) (w 0x3e43fa88170fc2 0x1ca2066c82304ee 0x11b40e64647810e 0x736149888f08d2))))) (q (q (q (q (w 0x201c41180cd103e 0xc143f0878d1032 0x9dc40b87f50096 0x226612588e4819b) (w 0x9dc457c29309b1 0x369c118491f8fea 0xdbc3b586e50a72 0x205c3f0881b0776)) (q (w 0x20461b865a928b 0x11c425d82670e52 0x81c124824d08b2 0x1bbc2d885270a4a) (w 0x2fdc33d853909fe 0x96440b89450b9a 0x101c2b649458526 0x160c0eb89e3080f))) (q (q (w 0x19ec31a86ef0f1e 0x1382377c04b0cee 0x18cc32f81d7080e 0x289432b865b0f1e) (w 0x146c4ad44079036 0x172c203858307c2 0xeec1b7876b0dde 0x101e02587e11036)) (q (w 0x173433d8b7d1761 0x1f8448f8945080e 0x1fd407c80cd0526 0x1c3c6d7440784ee) (w 0x14c0de86950582 0x166c443826503de 0x201c410852d077a 0x383c108878d1032)))) (q (q (q (w 0xdb41b7836b0ed6 0x190432e881d0776 0x26f20dec81f0526 0x160c28d867f0b72) (w 0x1e3c51286350ae2 0x1dac707853313d6 0x6f440d8bb106de 0x1f8440b804b115e)) (q (w 0x9940dc8c40837b 0xdbc3b58e0f0cff 0x22bc0de81b11762 0xa4c203881f0422) (w 0x12c3f08277019a 0x196a066c0f90fea 0x166a0dec58309ba 0xa4c35742778a5a))) (q (q (w 0x1abe2ed87b3080f 0xcec19a8d771531 0x186423185730776 0x201c3d985dd103a) (w 0x1bbe411878d1032 0x1e3440c88070399 0x1f84411804b060a 0xed444741cd8dde)) (q (w 0x1ecc2ee861908c6 0x221a30cc1cd1046 0x223e3f086ef812e 0x6040c180211501) (w 0x223c59c809704d6 0xdac3c68819100e 0x73430c87e10422 0x205c357881f0cba)))))) (q (q (q (q (q (w 0x26f42dc89f2839b 0x233c68c8571081e 0xcb41d381cf1882 0x1c12196c04b1036) (w 0x196430cce110c6a 0x13fc25d82dd1042 0x207c34085270a52 0x73419684630bba)) (q (w 0x3e406687f50d5e 0x186441042dd902e 0x149c27f82e30cf2 0x1a042ee846305ba) (w 0x73440b86af103e 0xb763fa80f9019a 0x96e1b487f504b6 0x12ec196c96b0bdd))) (q (q (w 0x19fa30cc46318ba 0x27bc14986790c6a 0xeec1b7876b0dca 0x1ecc108825b0526) (w 0x1abc40f81cd05ba 0x205c02587e11036 0x33606680f90fea 0x310207cc1cf1881)) (q (w 0x3d418f41cd8c6a 0x9ac0c181b904b7 0x19fe07783ac85bb 0xbdc0d680450631) (w 0xf241568dac808b 0x1dea357c0cd078a 0xee2382c7770c26 0x247e3ed888f8656)))) (q (q (q (w 0xcac3b14945900a 0xb1e36282c692b7 0xef2362c089155d 0x25c557496b853a) (w 0x260c36288be92e3 0x81c0dc826292f3 0x4ec07a8365063e 0xeec0c0818306d2)) (q (w 0x26ae0ed83e684c7 0x13644eec2291515 0x8a40a88cd293d7 0x26ac1f386f5039e) (w 0x293e0438262941f 0x283c1138a8b8522 0x1bd2507c4c5184a 0xa1c486887d13d6))) (q (q (w 0x27ac527822693d7 0x13144018a0f050e 0x6444bc890d1306 0x2abc6388d3292f3) (w 0x283e26289ca93d7 0x334a4bcc9790e6e 0x9340bc4a4f82aa 0x1d8a548c39719a6)) (q (w 0x13141958a93939e 0xacc26c83629533 0x27ac08682870622 0x1d8c4e184c51526) (w 0x27ae2628a99139e 0xd8c1b3824b0761 0xd8c1b489449533 0xc44159817f0276))))) (q (q (q (q (w 0x27ac3ed832b021a 0x27ae4e7885a928b 0x149a565c0810305 0x270404a8ccb139a) (w 0x1e8c4208813155e 0x216c0c387790a12 0x27ac25e84c30fb2 0x25e40c389450ef2)) (q (w 0x1d9c26289ce928b 0x2a4a4e6c8051006 0x1a7c0a549eb898a 0x234067869f8d16) (w 0x5fc3b4875d0382 0x273c69983110306 0x13144f5832b021a 0x2a4e4b887da93d7))) (q (q (w 0x1f624f5c34713d6 0x89c4f58b0592e2 0x25e40c389cd128a 0x73c1518ce8928b) (w 0x8a404c82850502 0x273c3b886eb13d7 0x22b258ac87d121a 0x131458a884713d6)) (q (w 0xa024f5c87d121a 0xe0c1148099065e 0x27ac42d87790dea 0x2fa4f5c90d10fa) (w 0xd9402f8065182a 0xfc45583b10dd6 0xc72032c1ad0356 0xcec6dd4b159b86)))) (q (q (q (w 0xed41314b2f8772 0x1ddc11c8b2f1326 0x25c58a82d51972 0x1da4113890d00ca) (w 0x1963b8875d0ede 0x98a597c13b1351 0x1941438b3f812e 0x13144f58227165e)) (q (w 0xd92032c4c5139e 0x295c36f4b59849e 0x141c04b8d8716fb 0x27ac11385250a06) (w 0x1e9c4228815098a 0x23da032c0650ef6 0xee41468289166e 0x89c182811d11e2))) (q (q (w 0x1de41c1850913d6 0x1960c3806510b6 0x27ae1f58c2310a5 0x61c4a280651399) (w 0x31b41b1406592f2 0x230c0aa8a010566 0x2e324a2c7f70f9a 0xc6c46d81b90522)) (q (w 0xe5c69188ab121a 0x25e61b383630726 0x2a405684010075 0x42c0828691009a) (w 0x13634c81810306 0x89c054c87d11b5 0xd940d1804d010e 0x10061b48381076a))))))) (q (q (q (q (q (q (w 0x1e44413811d14de 0xb5441782d31012 0x273619d833512f2 0x1fdc33485e30775) (w 0x1e44413811d0802 0x20bc30982d31012 0xcd4395897905aa 0x192c41887f70676)) (q (w 0xb5441786130c9e 0x20c43fb872b12f2 0x10dc12287a48803 0x1e9650986690776) (w 0x10e4042803b0161 0x1a64388804d0862 0x1e941c083b50346 0x209c08e833b139a))) (q (q (w 0x284c26488090f22 0x25e416a882f0c26 0x89c0548364809b 0x1341dc891506d2) (w 0x20c4200897905a6 0x554026c7f70e56 0x6440328833128a 0x1db446189988153)) (q (w 0x236a058c8330fee 0xd9c18e81131a9e 0x142c6824401921a 0x284c33586690676) (w 0xb5441786131332 0x20243c884010d33 0x20cc3fb876d0706 0x44c0ac87928e23)))) (q (q (q (w 0x1a64486831d0f4b 0x1db41c188090f22 0x61c05887111066 0x1943fb88310152) (w 0x52c35086ec80cb 0x1c82054c0d10902 0x2a45da469988ca 0x1a6455789c1009e)) (q (w 0xa7439049cd8a52 0xe001814a973b 0x35c436f81a30d42 0x13c05484b90796) (w 0x4341918aaf1382 0x19a42a18245173a 0x12ec26186590c22 0x356c2828501139a))) (q (q (w 0xa054c3bb03e2 0x1b7c0d186a10002 0x628085051ae2 0x1a64557844d136d) (w 0xf3c2fc40038a52 0xc8c4e0800107a2 0x7c45ce8543048a 0x196430883bb0cd2)) (q (w 0x356c00184bb0986 0x89a000c3b90152 0x2040dc825f0506 0x33c1634003850e) (w 0xda400040a9832e 0x52e0ae834706c6 0x136c12fc48709f5 0xb3c0bc865900c2))))) (q (q (q (q (w 0xb1e07782d105f6 0x61c0ae83470001 0x18427d400180ca 0x2c7c096860302f2) (w 0x89c62486570cb6 0x61c5578081012e 0xb1c032890b0e2a 0xb1e1b4818700ca)) (q (w 0x8741e8cbad044d 0x52c08682c70c07 0xda41b28065030e 0xd0c4b542c78002) (w 0x4740f586a70d96 0xd0e3c087cf0c82 0x12ec350c6990a51 0x261c14882668d4f))) (q (q (w 0xbec38a821d044e 0x1c841a186a70cb2 0xdf41b28207058e 0x52c00083690702) (w 0x554032890b030e 0x52e66183868003 0x1f6c0c386c50e71 0x2a4465c40018002)) (q (w 0x4ac096831f03fa 0x4b648586590cae 0xb1e4558a910015 0x17e1b2805f02f1) (w 0x80413f89d50775 0xe5c1ac8cb903fa 0xb1c0cf805f06d2 0x338c58f80f10cb6)))) (q (q (q (w 0x61c16a82c9025a 0x67202fc90d1216 0x44c32d81fd001e 0xc6c1c983970256) (w 0x17c1b38363063a 0x194486890b02aa 0x14d452440018002 0x1424086876280bf)) (q (w 0x26a4113434382fe 0x1a9e25d8134870f 0x1d8c4b5c3831ab5 0x24ba1a1c3431382) (w 0x4ec1a1492f87d6 0x4d21a1c00100ca 0xa4c1134987807e 0x4ec4e087da939b))) (q (q (w 0x8a437543438686 0x2e763158ab493ab 0xc525f5c3230d19 0xbec55a4bf18006) (w 0x1bac1538d6a980f 0x89c5f482290e2a 0xd945578081012e 0x25ac6ad890b06d2)) (q (w 0xd9411583d09837 0xb6460d4c2586d2 0x1a7a5cecb9d1532 0x60c60dc08f012a) (w 0xd1c54c82df018a 0x3163ae8769021a 0x301c1b182ff1569 0x25ac4e080c5156b)))))) (q (q (q (q (q (w 0x35ac37540c5973a 0x1c541b282a70452 0x25c1138be90762 0x2a6416c8aaf0102) (w 0x11e425d84b485b3 0xb6431587410cb2 0x1dca16cc10d1216 0xfac29581b90ade)) (q (w 0x2adc2ff831507c6 0x60c60d80d1057e 0xd1c16c877702fe 0xb663ae8769021a) (w 0xb624b5c22b19a9 0x6441a180c50a12 0x3572062c0650002 0x3143b182d98706))) (q (q (w 0x1962062c00100ca 0x161c32d4b9d8cbe 0x21545c5859a980f 0x4f42258095064e) (w 0x149c1888c25027e 0xdec1bf817f0306 0xd8c1598365040e 0xeea225c10d06d2)) (q (w 0xacc5c5c18317e2 0x4342258ab51532 0x57c0bf444b8ef6 0xf9426189b6956b) (w 0x25434986df184b 0x5fc0c1813f027a 0x112c2818507021a 0x1dec3d38845102a)))) (q (q (q (w 0xf9426184b68897 0x31422587da988b 0x31603280010686 0xd0e48581dd0289) (w 0x2434375887d070d 0xe1e09d815905b2 0x112e486887d13a9 0x2a6418e812b15c1)) (q (w 0xf458449d585aa 0x196467184a9033e 0x4ac32c4b09921a 0xd8c18e82ff18cf) (w 0x25c16e4a999532 0xd94103844b044e 0x32e2225c3690706 0xa12638cbe91a1e))) (q (q (w 0xd0e04c82290686 0x31ce486887d0dd6 0x1a7c0dc805504d5 0x3d40858105063e) (w 0x89c04b81830302 0x14243b4875d18e6 0xd1c22581911ab6 0xe1e1c38a9913aa)) (q (w 0xc7c32b81e10881 0x2c2408984dd163e 0xb541648159115a 0x564456444b921a) (w 0xe1c486831d0226 0x112e1c381910896 0x20404b8c710f85 0x57c55a818101ea))))) (q (q (q (q (w 0x22b443e89cc8f87 0x130c4da49cd921a 0x25c4ff86df136b 0x27340248343044e) (w 0x140c28387c30776 0x2054485819113d2 0x2a643bd87a7108a 0x3141c3844b13aa)) (q (w 0x60a000c0650002 0x1b143e340c58112 0x246a1c3c1870e4a 0x254225c45b097a) (w 0x149c292813f027a 0x1fe4622817f0306 0x1d9c28487f30f12 0x1f1c1c3810d100a))) (q (q (w 0x2a445e743878002 0x1e2c0fe815100d2 0x49c089865b0cb2 0x1fec18e831b0256) (w 0x28cc3ff4069921a 0xb1c2b8878b14f2 0x253c23280f10cb6 0x5540968ce3163e)) (q (w 0xb2448688050ff6 0x1940c8806905aa 0x1a60008725070e 0x112a093c77f1611) (w 0x1494085810508be 0x1241a183d10a4e 0x1e243fc82d5024e 0x61c3b385090fe6)))) (q (q (q (w 0x3d456b4049900a 0x61c024831d1532 0x194000838700d2 0x12601789808003) (w 0x1f32034c2910775 0xb1e39581278d8a 0x4345c543878002 0x112e419876d0706)) (q (w 0x2a441685c11735 0xc8c103822b0346 0x26641408691064e 0x20404a808f027a) (w 0xeec0c1817f050e 0xd1c4b882270896 0xe0c4048791104e 0x112e08688330eda))) (q (q (w 0x1fdc3e68387030e 0x44c3c943878002 0x24344bc831d02a2 0x2c7c4b683e68b83) (w 0x544669812d039e 0x89c43e879311b6 0x170416a82c91516 0x243400088290fee)) (q (w 0x1cac0c8838700ca 0x163c2fd412d8002 0x2cec10d82f10cd2 0x4fc13586910d72) (w 0xc7c4cc81810372 0x3d408581050512 0xd1c04b8bad0776 0xe0c4048791104e)))))))) (q (q (q (q (q (q (q (w 0x86e16a882f0566 0x89c43e83430f25 0x243441982d50436 0xc743d28a988437) (w 0x61c3b6890d0436 0x4096821b8fee 0x2a92000c38700ca 0x60c08687630d32)) (q (w 0x9fa032c0971526 0x131439b412d86b2 0x22221a1cbd10a4a 0x22221c3c77918d6) (w 0xe1c284885b18d2 0x11c44b043438686 0x1b5c124897c870f 0x360c56081828b1f))) (q (q (w 0x1d743b787690986 0x31ac04485290a12 0x6244f485090e32 0x12bc22a45c1831a) (w 0x1e9629481830d73 0x1ce463487c38112 0x1706000818d0b82 0x32f44828c951789)) (q (w 0x20560408087044e 0x73c66282a50259 0x4b665e890b1972 0x40c685c1058d) (w 0x25e614a826892db 0x2eb407a831f0372 0x1ed41648829102a 0x4ec4d2412d825a)))) (q (q (q (w 0x20b24e6c58f0f6b 0xd646118669126a 0x14e41e183eb06d2 0x32e467b81f91056) (w 0x3d418f81b9139a 0x4b441886130306 0x20cc1648829102a 0x2c52096c2d5105e)) (q (w 0x23641c58829102a 0x243418e81130f26 0x1704395896d025a 0x15b2000c001031a) (w 0x59c1b145c18b0a 0x1294671481582d6 0x25b64f78000926b 0x61c4eac0c50e55))) (q (q (w 0x1fda548c96d021a 0x2a46548896d0896 0xd9411381db11b5 0x5ac0b38a8b063e) (w 0x19640c8872b0256 0x1f3416989350436 0x44b687f71522 0x25b44a280b08437)) (q (w 0x61c0b3804c8163 0x1342738710809b 0x20cc10d88310162 0x1f32026c00112da) (w 0x205427384010896 0x44b687f7009a 0x1cac09682c68003 0x13458a8126809b))))) (q (q (q (q (w 0x40c6872b0112 0x131c3a3400192da 0x49e20784e08163 0x4b632c8657093e) (w 0xa0210dc58707c1 0x112e10e84018546 0xc7a388c40d186d 0x3fc5d64815822a)) (q (w 0xa9c0e7828291b7 0x25b60078d12928b 0x8d40bc85cb00f9 0xb7c127800d01da) (w 0x4d203ec2e30cf6 0x18cc16f88fd01ba 0x2c4c01f8659119e 0x2a4e24686f09523))) (q (q (w 0x19545898a910e29 0x2a660e182689523 0x20fa55ac3991959 0x1f41b14ac19202) (w 0x14641cd8155157e 0x195a03ec1911822 0x64631385b9172e 0x93c53f84e706c9)) (q (w 0xa4c0c84b098732 0x6c41278ac28323 0x3411a8b569587 0x2b0c5f0863505be) (w 0x10fc07284fa9587 0xd6c33985d505be 0x10fe5618399072a 0x19ce0e183eb1845)))) (q (q (q (w 0x10fa561c65f1521 0x1a0400082270322 0x17342e58ac28323 0x40c3854b0322) (w 0x240432f41918d02 0xe6427185151522 0x2fa21fcbf70ec2 0x9241268041080a)) (q (w 0x19ec1b284ff117a 0x812126c1b30732 0x78c1b481e9065e 0x1a04299823516ae) (w 0x194c20f800d0012 0x197c45e867509f6 0x4bc4c0890b0e2a 0x28c1268a9109ba))) (q (q (w 0x24006815701ca 0x644057843f05be 0x1a04000807d030e 0x6463cc8360825f) (w 0x78e55a8227115e 0xac2218201017d 0xfc4c3865b1166 0x25b431980f30cbe)) (q (w 0x55c6508abf0cf2 0xd841b188d909ce 0x3ce2e58ab50a96 0x172c079866f1739) (w 0x1f40c3854b03c6 0x1f609786810002 0x3ce33d84e706c5 0x78e3138dff0ec1)))))) (q (q (q (q (q (w 0x3ca0f4c83f1775 0x89c097807d115e 0x1f1a03ec6810002 0x1f6113807d12e2) (w 0x3ce3e68d551759 0x2d6203ec22700fa 0xcac390412f8732 0x169c11a424d8e6e)) (q (w 0x1c2409784fb00da 0x55433c83630cf6 0x4be60885190736 0x60211aca0f1609) (w 0x140c5be44058276 0x10fe294852508b6 0x1f3211ac235044d 0x1f411a844392e2))) (q (q (w 0x169c4b2407d844e 0x10942d9406d80da 0xc6a384c6810b4f 0x2c00787998336) (w 0x240623187a49167 0x26061138965812e 0x98e04b829304c5 0x89c03e89810fee)) (q (w 0x215c4f5884c80fb 0xd94117863a930f 0x2a4630085b693d7 0x290a55ac4a911f9) (w 0xc2c1344a438726 0x1f2c3948291122a 0x89c04b807d0fea 0x245636d8b3a8523)))) (q (q (q (w 0x27a40afc15f0301 0x1dac14980970776 0x205c0c38ac38fea 0x141c28186de960b) (w 0x89c582829096b3 0x2a2c394429180fa 0x89c148807d0fea 0x1fd416c88249517)) (q (w 0x1fd420381870ed6 0x2a2c03e8227102e 0x101e5ad831e85b3 0x133c269845b0db5) (w 0xdec59d85250a4e 0x89c3c68819100e 0x116c19a8914960b 0x149c1dc84cf09a6))) (q (q (w 0x1e3440c88070a4a 0x353418f4915844e 0x2cfc58289149677 0x245611381870ed6) (w 0xa4c1dd809702bd 0x2a2c0c3876b122a 0xa4440b87f51046 0x1f616c807d044e)) (q (w 0x1f12034c37100d1 0x1a43ed415f955e 0x25c0af89710e42 0x1a643d24069819a) (w 0x57e221809712e2 0xa4603e8227019a 0x2ec216cc9710f89 0x5040c0491586de))))) (q (q (q (q (w 0x25c443487629517 0x61c16cc22705b2 0xa4603e80cd0522 0x101a582c10d07a1) (w 0x1b7a59fc18301ea 0x116c4ff843f097a 0x1eb43d2813f08be 0x25c3f287df0f0a)) (q (w 0x25c59f443f844e 0x89c5bec2930f5b 0x75c62042918522 0x1e9623287a49717) (w 0x2e5e2a285410c95 0x2c1e5ac8b070771 0x1e963fb87a50e49 0x1e940c38a8b0ecd))) (q (q (w 0x1f740668227012e 0x310203ec07d0522 0xdac1dc4291999e 0x147c19647a5866a) (w 0x290c32c4b9b8976 0x2e7611183649487 0x5446d14bbb8732 0x30de03c817682a3)) (q (w 0x31c60078cb91a11 0x1c82639c4590185 0x31fe2628983155e 0xd94650c20704cd) (w 0x32b604b88af0526 0x3662661c0570b9d 0x32b41134ccf840e 0x282c6c14cad82aa)))) (q (q (q (w 0x2c0088d2699ab 0x89c4c08ac299d3 0xbec38a4981995a 0x2cbe59782269587) (w 0x1962131c263044d 0x315c32f80410c6e 0x18dc28e86788c6f 0x46a62bc635074e)) (q (w 0x32b609b80bd0056 0x161c09b800b0235 0x196431983e10082 0x30da67ec65f0cb6) (w 0x25c43e84c378752 0x22be45781769a27 0x10346564d2780f2 0x145c554865f0082))) (q (q (w 0x196a656c0791a4e 0x197c1288aa90e22 0x28c47f817102e6 0x32b4004800d01da) (w 0x1c461138d1300f2 0x19fe0bb867f02e5 0x118c656c2930bdd 0x1ec32f865b0ae2)) (q (w 0x2cbc38889ef0cfe 0x89c03e80691a26 0x22ba034c981019a 0x22c462b8cfd00f6) (w 0x4e2388c519186e 0x5cc01f807b0cbe 0x315c38880ed0022 0x2cbc28c8c371162))))))) (q (q (q (q (q (q (w 0x89c03e806902be 0x2782034c981019a 0x242c0de85870e2a 0x3c4252817482bf) (w 0x196c32c815f07c2 0x242c31b865f075a 0x144c0788172875b 0x144e0778130894b)) (q (w 0x104c4f08317026d 0x196431983e1037a 0x18de485865f0cb6 0xea428e85d10cf5) (w 0x19640af890e8e23 0x242c32f8b130cb6 0x233c0fe8c4082bf 0xe9c02e490f8cb6))) (q (q (w 0x2c0cd405d81de 0x233c4878c41001e 0x1c544594cfd9216 0xb840fe8d189167) (w 0x5cc094831d063e 0x22cc45581a500ee 0x1de28e890b19fa 0x4418f81fb0261)) (q (w 0x1de03b80ed0222 0x1c4431b86e51881 0x242c0d881ab0752 0x25c4308b3e8253) (w 0x27bc0bb41fb844e 0x103406182510a3b 0x1e448583e10082 0x103428b88ae881b)))) (q (q (q (w 0x89c04b8405094a 0x144a206c1fb00f2 0x22ac18f800b004e 0x67c3cc44a58226) (w 0x18de0a9814f0a27 0xeb403d85170cfd 0x1034252863703f6 0x242c03b41fb9216)) (q (w 0x1dc62b805c80ef 0x4a40af84a50c6e 0x7ec02ec5191216 0x1a64c0807d00d2) (w 0x33203bca8b0ec5 0x2df4034898105b2 0x8d40664069844e 0x57e49688528253))) (q (q (w 0x26040348b7d0251 0xb9c47b4069844e 0x205c22182268253 0x2bca0fdc26300d2) (w 0xa4c49c423587fe 0x236443c819c84c7 0xbc433442d986c2 0x10360b18832875b)) (q (w 0x60454087a50d19 0x2eb4144828d0216 0x1e4441388310f5a 0x1db2144c0971012) (w 0x1034144805d122a 0x205c0fd87e30886 0x17603e822700d2 0x84444d8b1104d5))))) (q (q (q (q (w 0x1f6671865880d3 0x36ca0fdc46312c1 0x6e413242898d02 0x110e0e18c6e851b) (w 0xd8a252c3eb0ab9 0xe4c3c7451785a2 0x1e964ad87788cff 0x3c00580110dd5)) (q (w 0x16c4125823090c3 0x1c3430448af8d02 0x9542d849158c0e 0xf8c56989bc925b) (w 0x26063408be492b7 0x13ea364c6c90689 0x195a569c41709fe 0x11e427d4b118c56))) (q (q (w 0x338e23d891a98af 0x106c20c845f038a 0x28c455b8c230966 0x7161f584c51a62) (w 0x22bc67ec4e50cf5 0x1fd2689c6810b5e 0x1ebc04b8d279202 0x1fda02ec05d0fee)) (q (w 0x9244b64d31941e 0x261e69789869a6f 0x214404b81c31241 0x34be3f687d71096) (w 0x80469cc7ab0cb5 0x89c4b2804a9a87 0x13fc55f8ac49aa7 0x118c1338527040e)))) (q (q (q (w 0xe446098287012e 0x356e0e18c609aaf 0x89c02e8d571aa5 0x1f7c3f281c49aaf) (w 0x261c0c987eb0fd2 0x25c02582691ac2 0x71669783c9050e 0x12c04b8c7f130d)) (q (w 0x19e20e2c1c5031a 0x346c56282fb09ce 0x25c13382071506 0x7141c88c13050e) (w 0x716113805d1aae 0x20bc4158673102d 0x7143efc82d0f9a 0x43410c41c5844e))) (q (q (w 0x261e3f582bd062a 0x261c296892f0431 0x14b46b149878386 0x261c3e287d50fb6) (w 0x26843b949879a5e 0xaf444d836906f2 0x1f4c424884b109e 0x207a4c3c9870fd2)) (q (w 0xbec0c84c7f92e2 0x136c58f8ad50362 0x31fa26dc65b0cae 0x1f2a56ac1c318c2) (w 0x1f54296855707d6 0x25c440e4ad595aa 0x208256acad50fa6 0x2b543eb884b0886)))))) (q (q (q (q (q (w 0x2c7e11384db0ae2 0x208a63fcc7f0fa9 0x642339c6730ae6 0x19ac159836911a6) (w 0x1d8c30985090bf6 0x14b433987d90fb6 0x26e463f8ad5163e 0x89c02e81c5130e)) (q (w 0xf14000881c8ce7 0x184c284866b06d2 0x19cc426884f0ee6 0x261c4dc8b1f0d02) (w 0x19ae02e8227038a 0x1314339c3eb136d 0x1f5c42b884b1042 0x1744c38b1f0cd6))) (q (q (w 0x89c3ef81c5044e 0x1f544b8804a838b 0xf0c14386ee8cd7 0xaf444d83690ddf) (w 0x1d9421f804a8fbf 0x17433585a50fbe 0x169403b466b844e 0x17433587c5012e)) (q (w 0x25c410c4077844e 0x1e1a335c7d50433 0x26841e48251055a 0x89a3efc18913ea) (w 0x1a6210cc0770432 0xa422a845912ce 0x15bc5ea828907c6 0x99c13582870372)))) (q (q (q (w 0x8643e28211012e 0x89c02e86810cd6 0xa603b81c50a66 0x2a0c1038b1d04cd) (w 0x17404b84050722 0x2a03bc029044e 0x15a45ea85490402 0x1a0414382690372)) (q (w 0x25c1c6838b0792 0x86602e8227078a 0x11663948ddb1049 0x1a660c6866b8002) (w 0x1744dc86810432 0x714299802900ee 0x1de4b888208053 0x3cc01487d7044e))) (q (q (w 0x21a43ba4029844e 0xe7c65b40f38fd6 0x7e42b441c58746 0xe7c64c42198402) (w 0x2d7c50c49678746 0xa1c293898789fe 0x1746a984631826 0x94c2738a1895ab)) (q (w 0x180410c458f8b1e 0x1a040c88be1055e 0x2db451c87868323 0xbdc17f86089473) (w 0x2c7c51c86f6963f 0x5044894a3986d2 0x216c63fc77916bf 0x7ec3d44d2f8fde))))) (q (q (q (q (w 0xa1c6a18d578dee 0xf141e489f504a2 0x11226a1c05d15aa 0x12d205bc0b9016e) (w 0x138c05b813101ea 0x12ec23c865f09de 0x28b432c860b0096 0x6b431582f705fa)) (q (w 0x242c0148d43075e 0xf141e482510ba6 0x28e205bcad500ba 0x4e205cc3a1196e) (w 0xbf631f84a90942 0x128609c8add0261 0x1bc1f083ef0349 0x30ac30584ef0892))) (q (q (w 0x3b40b4816f02da 0x14dc2b684a101e2 0xf144fa8681122a 0x11d404f82fd035e) (w 0xab40ff820103f2 0xe8411985d30172 0x1741e489f5078a 0x3cc5078d2e8173)) (q (w 0x89c02580b9044e 0x2de56a80b70052 0x15c42a9856d1091 0xf8c2f685ef0b22) (w 0x99c0dc845308aa 0x12a05cc68104d2 0x2dc0c4818d00ca 0x2de56a822700ba)))) (q (q (q (w 0x355c156806508b1 0xf241438bfb1372 0x1741138ad5016e 0x25c202836480cb) (w 0xf24032838d0492 0x19605b822700ba 0x2dc03281890d31 0x19602e868115aa)) (q (w 0x2de0c488690ed9 0x1cac644808b0171 0xf2414382ad02df 0x5ba119c7e3016e) (w 0x34ac1198d230556 0x1f8c05b83c9050e 0x2c7c2958dce82df 0x2582119c05d078a))) (q (q (w 0xaac69142fd9912 0xa1c11982fd1392 0x2dc0b788330792 0x89c02e87e30422) (w 0x2de032882d0052 0x2724395885d19c1 0x5be02e8af51066 0xf1c14382ab05f9)) (q (w 0x20cc0b78d23071a 0x20b402e8bfb15ea 0x6420b7c0b700ca 0x28c44158c13139a) (w 0xa41c88c89102e 0x25c032872b016e 0x89c02e816f031a 0x64600088168053))))))))) (q (q (q (q (q (q (q (q (w 0x19405b816f0052 0x8445cf40298d02 0x2de04b80b880cb 0x1f8205cc0111165) (w 0x89c0348765087e 0x5be59f822680d3 0x25c1b4806901e5 0xa402e85a5044e)) (q (w 0x6b40d882ae80d3 0xf0c143816e8467 0xa402e809700d2 0x19437b4069844e) (w 0xda44e489f50fbe 0xf2414383c504a2 0x6e469e4065831a 0xebc1f7c4a702df))) (q (q (w 0xf24128828700ca 0xa4113818d078a 0x2da034c06900ba 0x89c0c483c9050e) (w 0x24845c040b788c6 0x25c6e1831f0372 0x2dc0798097167e 0x89c034805d0052)) (q (w 0x5645dd8cfa80d3 0xb64466811316ca 0x33b205bc90d0722 0x243416c80b705aa) (w 0x101c05bcc130722 0xa1c0c68233012e 0x89c1c88c13078a 0x3ce034805d0052)))) (q (q (q (w 0x1bdc3b8850912bd 0xda41c680b90f52 0x6344e48bfb078a 0x34043b542d99372) (w 0x19ac1e44405904a 0x101e4dc82d90d02 0x136c21fc3430809 0xabc10081f91542)) (q (w 0x101c4dc82d9071a 0x174014806901e6 0xf14000840485b3 0x1a44dc80f305b2) (w 0x1db2034c05d0d02 0x3ce3958189188e 0x2e7a16cc3c9031a 0x8440c683c506d2))) (q (q (w 0x20b43f182d9050e 0x1cac0458886880f 0x1f8c16c8287080e 0x89c014882d00ba) (w 0x6441e442d980d2 0x64602e86811826 0x27241558bfb1a45 0x13418d4407831a)) (q (w 0xf14516839103f2 0x13602e84070d02 0xc7c0fc858f1a45 0x205c0268001016e) (w 0xb640c884070466 0x174340802900d2 0x1cac0458a8a8053 0x1f8c691876d1392))))) (q (q (q (q (w 0x9442d2839f1aa6 0x17411383c9078a 0x32342a5896c809b 0x1a63408cb7115e) (w 0x14ac29a85fb105d 0x1a441888c8d1a92 0xd3c10382090382 0x99c1348149028e)) (q (w 0x1e443408d55030a 0x25c54c882b1012 0x1346a987e30f9a 0xf141e48251050e) (w 0x13602e82270052 0x14a2045ca7b1221 0x1f8a05bc5271736 0x1340c68d5301e6))) (q (q (w 0x152c118404d80ba 0x25b4680877081e7 0x32dc69187a9191a 0x1a041c8838b071a) (w 0x2a6c27982128323 0xf0c0c682af0383 0x1a044dc8191078a 0x646026805d0052)) (q (w 0x4c409b84a31855 0x60c09d80f506ce 0xf241438ca10302 0x1a0433583c903fe) (w 0xe4463280971372 0xb64163881685b3 0x644632804d044e 0x2a4433c42c780ba)))) (q (q (q (w 0x2b141b084e709e6 0x25c65086811506 0xb661e18287044e 0x2094203cd510e51) (w 0xb6400084598ed6 0xf144dc81ad0d02 0x1340c88c65058e 0x2e2026c05d0052)) (q (w 0xe7c0e28d130a96 0x6441f780688323 0x89c02e8029009a 0x642163c251050e) (w 0xbdc58a41918746 0x66a16cc227012e 0xc7418d88790222 0xc7c68b8b6487df))) (q (q (w 0x1c8c0a087188943 0x22c03444a3852a 0x25c340846305b2 0xa40268191044e) (w 0x217459f406980ba 0xf240c6809700d2 0x89c02e804d058e 0x22e6e687e080d3)) (q (w 0x12820c8c1810686 0x94c38483ef16b6 0xa1c04b82af0492 0xf144d083c3031a) (w 0x134014822700d2 0xd644f0406980ba 0x15242a589e70b62 0xe3405c8cb707b6)))))) (q (q (q (q (q (w 0x23e2163c6810716 0x21e446c81b91a7a 0x233400042d98636 0xb243408cb90f1e) (w 0xf0c14382d90382 0x1a448682c7078a 0x17402680290d02 0x7e46e1831e80d3)) (q (w 0x70604b81890792 0x26f2163c4250349 0x128c0c042d98a86 0x2cec0dc8269012e) (w 0x89c0e08c65012e 0x706034805d009a 0x205c4158c8913e1 0x351c03743db8e56))) (q (q (w 0x6940ac822f0e12 0x243416381ab0722 0x274c4c144a19156 0x27aa251cbad0e3e) (w 0x128e251879302b2 0x128c0008405102d 0xc7c07a812b0cb6 0xf0c10081f91542)) (q (w 0x24344dc84a1078a 0x22ac632809f0382 0x13403481ad0356 0x602e86810052) (w 0xa60d8862f17c1 0x1361d1839f0171 0x17631a812d0cf1 0x75c2c28d191881)))) (q (q (q (w 0xaac02e80b880d3 0xf0c1e2818f055a 0x1cec434874480bb 0x96400081c191b6) (w 0x128e04589a88943 0x3172250c3910942 0x30cc25083c3050e 0x243a250c2590002)) (q (w 0xe441cf804d0f56 0x96400084a107be 0x425083df00ba 0x62c6b3404d84b2) (w 0x15fc0c98ba680bb 0xf7e14a85ef04d2 0x1eb2250c4d70fdd 0x154e1e184db850e))) (q (q (w 0x1fd2026c04d074a 0x1342c7c74711b6 0x346a026c2590002 0x1cbc674459192da) (w 0x128625087448b4b 0x20922e9c8db0eb5 0x1a66292866b9b6e 0x174c28488db0e75)) (q (w 0x1de22e9c2590002 0x174c29247098a12 0x1c7e04381828ba7 0x1eb63ad84c71049) (w 0x1ca2384c70910b5 0x236c3c747df9ada 0x8c421348b39a1a 0x3406d85d709f6))))) (q (q (q (q (w 0x45409683dd0932 0x195c2b0858309c2 0xc744f088790cb2 0x6c417b82ff094e) (w 0x70434c42318d02 0x1cea0e0c2590002 0x131c20244279a02 0x424cc7ad084e)) (q (w 0x154c1d081c104b2 0x448582310172 0x1a620e0c55304b2 0x9640008c330ba6) (w 0x174e2a9839d0463 0x174c45983a10461 0x154c12c80010382 0x142426b85248383))) (q (q (w 0x1ea468687711706 0xe2c1c7838d0172 0x154c12c80010382 0x8c61568dea8383) (w 0x30bc2318a7b09f5 0xf2418d816b02ca 0x196432d820103fa 0x154c1c789cb0976)) (q (w 0x272a0b2c1c1012e 0x40b2816b9866 0x2a84590416584b2 0x7060d681f90402) (w 0x272a2a9c145063d 0x59412c80010932 0xe601c812082cb 0x3102090c4c70ea5)))) (q (q (q (w 0x5942c74499894e 0x13612c8001009a 0x1c52074c14101d1 0x28840bf41659706) (w 0x1784325458f81fe 0xe9456f45d38cce 0x22ce2c384e08d33 0x244668c88cf1686)) (q (w 0x2bfc4c785ab0f39 0x4540068a3b01b6 0xb5466c8683063a 0x149427f858e8b57) (w 0xecc026858f898e 0x273624b8a4c8f3b 0x13f24e9c02b12ed 0x45451d89eb81b6))) (q (q (w 0x27c618d831d03aa 0x452148c1ad0521 0xc7430781d5090a 0x36b41e14a218636) (w 0x118c4b08c75050e 0x183a51cc825103e 0x47a2b2c31b0aca 0x14a40c58729052a)) (q (w 0x25c231897f0ed6 0x20943f0878f1bbe 0x29d44f082b3059a 0xecc026879d1472) (w 0x16a44f8411f84b2 0x22cc32b49f19442 0x22ce2418c2f0cb2 0x3674510cc4b09e9))))))) (q (q (q (q (q (q (w 0x4741d9804d1166 0x27c40b58463012e 0x134341811d023e 0xa546f6411f8766) (w 0x207c4b08c75050e 0x1e744128463023e 0x11c414a8960823f 0x1abe0c586ae9167)) (q (w 0xf141e182ad031d 0x27c60d581ad075e 0x27c202ec3a100b9 0x1cda4f8c2ad1bd6) (w 0x320251cc8531166 0x1740c583c5073a 0x6b4655831a949b 0x2a4616a831c94f7))) (q (q (w 0x13412c85ab023d 0x29d208fc11d0766 0x298a56ac3b3009a 0x322c5904a638742) (w 0x2bd6232873495bf 0x2b7c0a285630d05 0x134485831d063e 0x377c3bc4adf8766)) (q (w 0x21d258ac7ef10b6 0x208c619881d1936 0xf0c1438d3c9703 0x245bf831d05ee) (w 0x2cec0dc8ad503ca 0x2dfe08f8d4d04b2 0x1ca428486af0ed5 0x207c61988b30a4a)))) (q (q (q (w 0x28e442d46af904a 0x1c1443a87729473 0x2b7c5bf86ae8e0b 0x47c3ce811d1a9a) (w 0x11b426886de8d5f 0x6b45c544d188d2 0x31040fe8c4c8f3b 0x47435789cb035a)) (q (w 0xb2465446af823e 0x32e456386d695bf 0x2b7c2b18b2096ff 0x2e2e18f8a750d06) (w 0xc6a4bec15912f9 0x27825bfc90b16fe 0x2ae22a9c90b0aa6 0x2c842c483d9081e))) (q (q (w 0x21d255cc9e10592 0x2e6e39b887717ea 0x2e7e42c89cf0eed 0x2e2a5d3c11d1865) (w 0x1345c5c2591a9a 0x47c08e8c330766 0x2e9a5ddc9cb0d5e 0x47c12c8bbb1572)) (q (w 0x33da5ddc9cb0d5e 0x2fd60d781ab1a9a 0x19c41ad849d09ed 0x302c1e1863d0636) (w 0xecc02681c10cb2 0x2e9c0d781ad0976 0x1abc4e58bbb17ea 0x2c65d411f823e))))) (q (q (q (q (w 0x2c6c5f0449d801e 0x1abe1d18a288c7b 0x1942514c6271811 0x233c6194b1b8ae6) (w 0x7e41e14ba78976 0x272a5ddc31b13c2 0x2e9e08f811d174e 0x196c32c85630399)) (q (w 0x18f631e83c2839b 0x73625d81cd0d05 0x12844b386ef10a5 0x29d408e879d039a) (w 0xecc02689cb09ae 0xb820e6cba7023e 0x18e435744a185f6 0xb8231cc3a30b9a))) (q (q (w 0x7f40f289e10012 0x196c32c86351882 0x9644e584bb1866 0x7345d3811f023a) (w 0x334c0b38a18839b 0x32e40c7824904a6 0x196c2b1831b16fe 0x23341e183c513c6)) (q (w 0x272c25d8cef0722 0x96453a868315be 0x1abe1c883b3009a 0x63c55881671535) (w 0x8044f08ac71972 0x23341e183c50cb6 0x7e465c46ef8722 0x2334609831d063e)))) (q (q (q (w 0x1bbc619479d8722 0x272c25d86830bbe 0xecc02682590d5e 0x2e9c08f81cd023a) (w 0x7362e98520823f 0x21d4234846d1399 0x14862b985290a4a 0x174e4fa83a10ded)) (q (w 0x2e2357c0110f31 0x1e1a377c9f50742 0x84414647999136 0x259e12982ae851b) (w 0x15424e6cc7f10a5 0xf041b4889b0566 0x2a6e1d783c08aa3 0x1c623efc08b0fbd))) (q (q (w 0xa1c1464b7f9bbe 0xf2462087870dee 0x6244fa89a10742 0x2fd65808d0c974f) (w 0x30ae39d805d0316 0x1d544598b5f0e2e 0x268262ec7450eb6 0x264263ac90b0dde)) (q (w 0x21c16e49918222 0x32401083de85bb 0x6040c18269041e 0x21c238829505ba) (w 0xf0a16ec54f060a 0x1cda1efc23305fe 0x32063848c7f97a2 0x1a0c5d6856304b5)))))) (q (q (q (q (q (w 0x1344e584bb0cb6 0x22cc412425b8766 0x1d5445987168ac7 0x158c3944c9b8eb6) (w 0x158e51c84c5103e 0x96c2b189f118b9 0x28e608f8ad51396 0x273642d89cd0fdd)) (q (w 0x1dac4128b5f0fc1 0x1944e684c5103e 0x2b544e585631472 0xa545d7406584b6) (w 0x260c25d865b0ae2 0xf2212dc11f0e2e 0x158e0c48c750402 0x2ad42098d4d0269))) (q (q (w 0x158c32c89e10b12 0x9644e584bb0cb6 0xf0a209c06504b6 0x6ac10089cd875e) (w 0x196c57085630826 0x158e12d89cb0976 0x28e64858c0b1881 0xf7c2a98c671459)) (q (w 0x96c2b18a39035a 0x30aa12dc06504b2 0x27c44f082b31bbe 0x27821efc7450eb6) (w 0xaac37783af05ee 0x6341e483c5055a 0x964485825b07be 0x17ba12dc065023e)))) (q (q (q (w 0xf7e2b98471052a 0x1d6438b85538ea6 0x16840374563823e 0x10541f084230892) (w 0x3c40b6816907ea 0xc6c06a813916ca 0x8040fc81ff063e 0x11d404f81af1156)) (q (w 0x1a0c4d08a2d0792 0x1344e584bb0312 0x96403285630766 0x25c0c8406f84b6) (w 0x1be037809f84b6 0x343206acc850791 0x269a0b4c9e1059a 0x5b639d8ddf1106))) (q (q (w 0x62c02e89f117e9 0x47c3a2875b02da 0x2c3441b419180de 0x278464c871508c6) (w 0x27d41e48287055a 0x7fe12c818d00ba 0x25fc1568261075d 0x2a6a130c3c50792)) (q (w 0xfd60d681ab055a 0x19412c81ff04c1 0x1bc0c8818d04b6 0x278463b8c4083ff) (w 0x6344fa89c904b7 0x27844b7825a84c3 0x7fc130842387ea 0x19412c8191031a))))) (q (q (q (q (w 0x47c64d806f80de 0x16ec15685508323 0x64402e818b02d2 0x1d543ad874504b2) (w 0x5a6032811f00de 0x1d5c0c8c52d1b9d 0x1d4c108816d02d2 0x47c3a2875b0eaa)) (q (w 0x1e620b4c06500de 0x26841b485d30742 0x22cc398416d8566 0x303a0ffc84f1092) (w 0x1ce439982618b76 0x2784166816c8aa3 0x226c399456384b2 0x3d4159871f0e46))) (q (q (w 0xda40fc831f0636 0x158c0c489a10792 0xab40b689e08ac7 0x62412c89f50792) (w 0xda451e8c0e82db 0x1ea441b85bb1136 0x59438a86f70f0e 0x9644f082b3059a)) (q (w 0x1940b685628ba7 0x1dca0b6c16900de 0x158e3f4884f1bbe 0xf7c39c8b7f0e45) (w 0xacc2b18413162a 0x1940b6825913c2 0x60c04385508827 0x4ac159865b162a)))) (q (q (q (w 0x7fc18f831b01ea 0xf0c143820103f2 0x6b40d583af078a 0x5a4032806f0826) (w 0x9442e941ff82da 0xfd40c683c50792 0x1940b681ff031a 0x2fca0b6c16900de)) (q (w 0x184c5d241ff8b76 0x213c425884907eb 0x2e9c0d680d48827 0x5b40b4806f0312) (w 0x108a04fc09f00df 0x5b4037809f031a 0x196032825902d2 0x1d643a482dd0aa5))) (q (q (w 0x1c5c3a287510dca 0x1941d289a10d32 0x2d6c620406f823e 0x1c5c119806f010e) (w 0x9641e18699050e 0x47c03283a51342 0x1bc434873a80df 0x128a04fc11f0e8a)) (q (w 0x218206ac06f141e 0x7e40b24169855a 0xf141e4897f073e 0x6344b287de82db) (w 0x3d418e831f02da 0x19404f806f175a 0xe1c38b406581aa 0xf141e1818b050e)))))))) (q (q (q (q (q (q (w 0x19453a8755071e 0x47c3ad83b3009a 0x14946ac866680df 0x16ec037873b0a12) (w 0xecc0268a750eaa 0x109a037c11f0eb6 0x2ae40e083c3071e 0x1d6c3ac806f0b56)) (q (w 0x47c1d9804d04b2 0x3c06f406f80ca 0x1a0c4698adf0aca 0xb5418e8a751706) (w 0x19204fcaa103ae 0x3561d9804d1716 0x32044af818d145d 0x216c42989b90e12))) (q (q (w 0x1bc04f8a7501aa 0x9641d9804d00ca 0x35638489e8813f 0x196c53d8afb0de9) (w 0xc740fe83c90256 0x33643db8cb1121a 0x27c12c82d51542 0x13da0b6c06500de)) (q (w 0x4ac32c894f126a 0xf2418d831f06b6 0x6b40e08c0b0786 0x964485890d1572) (w 0x35403283b3009a 0x1bc03289b902da 0x21c59f406f813e 0x62c1438717013f)))) (q (q (q (w 0x5b61c783c50786 0x2b7c4698a7b1a19 0x29c43ab42dd85aa 0x5b439d850905ba) (w 0x13412c8a750eaa 0x1bc32080650766 0x1c5a0b6c11f0eb6 0xe3c1e2818b07be)) (q (w 0x109c08f875300ca 0x1bc08f816d0eb6 0x272c262840482db 0x194037816d1372) (w 0x5b6100856880df 0x1dc443042dd83ae 0x14a42388b9a880b 0x108c26284588847))) (q (q (w 0x21dc4b044238c82 0xe2c1c68168884f 0x26e43b883c50792 0x28640b38a8282d3) (w 0x304c15789670492 0x59e1c883c5031e 0x13453a86190c75 0xe4460982870766)) (q (w 0x1d62157c06500de 0xabc3a98d3907be 0x6ac0fc82011542 0x96438b8167035a) (w 0x1940378c13023e 0x118c6258a18823f 0x1bc609825912ce 0x16d42ef416780ca))))) (q (q (q (q (w 0x13ac51042af89da 0x16842cf8a8308c6 0x4ac32d8bcd19da 0xf14341879d0636) (w 0x8040d581ad0722 0x13408f81f91542 0x19460981670766 0x333c68d411f80de)) (q (w 0x304c143811f158e 0x1bc0328391119a 0x1be2848c6a80cb 0x1f8208fcc39103d) (w 0x1daa0b3c745098e 0x14a21efc73b098e 0x14a2037c52500de 0x21d2037c06f18d2))) (q (q (w 0x80c64f44598c26 0x13ae0c98d488947 0x325a2a9c5d91659 0x17744504563906e) (w 0x167e34089aa8acb 0x329a2d0c1b10c71 0x6b468145ab81ba 0x174e1648d0a8b6b)) (q (w 0xf9a2b5c5dd0ad5 0x150453643e78d02 0x18e60ca8ad08c33 0x25ca0b4c18d02d1) (w 0x13b41b24699832e 0x1b964858c0a89db 0x25aa0a2c90b0289 0x6b448746ef8bb6)))) (q (q (q (w 0x1a60d680688e3f 0x27f23a4c4651461 0x152c38a479980ce 0x1ede48485b106c2) (w 0x32d420285bb1261 0x2a7a3efc6f70f52 0x2fbc243849b07ba 0x93e127896c890f)) (q (w 0xf0a24dc7150b21 0xfac4aa45918466 0x1ca43938731136a 0x1c9e29285290862) (w 0x19a2430c5bb1059 0xcdc285864b1662 0x184c1bc899314de 0x187419f8cae866f))) (q (q (w 0x19442f585ef0c3e 0x217404f461f8c96 0x27e0c682590e56 0x19404f88db0e99) (w 0x1db204fc065102e 0x3fc0a0874d113a 0x1b560aa86d4913b 0x60416a81410fc5)) (q (w 0x22860c180f5063a 0x22760c1889d0301 0x22ce1ce83a11931 0x243e1c6838b1931) (w 0x24c61c6838b03d1 0x326249ac39d1a45 0x3c3574955873a 0xe2c0e081650016)))))) (q (q (q (q (q (w 0x706128890b0c82 0x28c217ec2fd1059 0x226c3f146af88ce 0x21bc3284965905a) (w 0x136c1e4496b984e 0x954646409f813e 0x25be152822689b7 0x4540c687990139)) (q (w 0xd641ad827d18fa 0x310418d831f05a6 0xf0c0d68227039e 0x237a4b7c09f12de) (w 0x67a4b9c1cf0bb6 0x31fc41849ab85a6 0x20b4130882a93e3 0x30cc4e58a219066))) (q (q (w 0x108c5104a2d850e 0xaa41438a2d1342 0x288604f82270786 0x1c244c181891851) (w 0x20c4411873713e2 0x89c1e182a91442 0x17742c549f1813e 0x14cc4f88a2183ba)) (q (w 0x27c604f822712de 0x1ede2ed822b0f6d 0x20cc41784591055 0x1f8426287e2945b) (w 0x14a40c48c26945f 0x27c221fc463087e 0x27c604f82271886 0x116251ec2610ac5)))) (q (q (q (w 0x1fc43f687e9099a 0x11663f787450fc2 0x1ea428484c50399 0x348c202878f196a) (w 0x7361c7838b071a 0x1fc23f0cb9f105d 0x1f84309875b132e 0x30cc5c0870510ea)) (q (w 0x1c7432647e18826 0x16ec285887514db 0x20b44378a6f0c26 0x1e44419882f0eda) (w 0x63421188271012 0x348a209c4130fc2 0xe8461987e19396 0x7342098189073a))) (q (q (w 0x1c2433641cd86d2 0x16ec459885b1062 0xda40e6885b10a6 0xe341158c8c839b) (w 0xcdc3a644138bb6 0x273c4048791105e 0xcdc4cb875a866f 0x30cc5c084590e0a)) (q (w 0x63421f83da866f 0x10fc6914337866e 0x62c1ce83a1087f 0x22cc06a4337866e) (w 0x73420983371062 0x27c1138c510a72 0x348a0e6c9f112de 0xa941c584130fbe))))) (q (q (q (w 0x14e41e483c5197a 0x7346288c55044e 0x28b219bc09f044e 0x35441844138846) (w 0x30cc154841308b3 0x151c46383c48827 0x1f8a382c2a51442 0x1164211876d134e)) (q (w 0xf141d7804501ea 0xaa415087050826 0x104e2ed85b0808b 0x158a022c0450791) (w 0xe7464c8cb510ea 0xa940228c33078a 0x21d2211c7050542 0x326465a8563098a))) (w 0x108c6f789f51a46 0x11415282a10e0a 0x27c11383370792 0x45839a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(1,130845172359183),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,79792682979110599140712462),(20,1139544312092524725),(26,71939646596776408078729384),(28,5354774034573095824041765148688390),(33,954875282531164297),(34,9298276038913008607415),(36,14564253839),(37,12483739734),(38,1004403328727646255),(46,106114483200145),(47,8966189605742276354218),(48,111611974123661),(50,106115153797167),(52,9335174024610325127337),(53,8929278096048784048332),(54,15906463915),(55,1134992877668802648),(59,133048557821999),(62,76171514087164425658622131),(69,102265051070491),(79,12953509935),(80,869294794446397585),(84,282270278373146871828672757766),(87,1139547610761617589),(88,7084234324780115484736),(91,136895707873328),(92,1026921332435419304),(98,180241),(102,12886425686),(106,1135043456009175137),(107,3691102215),(111,116009685147786),(112,1089998668676251814),(113,122060556288147),(115,63475173277808086433841299),(116,6936790991972996702237),(121,71939757268233651349733548),(124,8929061901823508865193),(125,123615100178949695544115210),(139,8929066404873044705419),(140,130307833036971),(143,128653061865561),(144,8486186877131357364311),(147,128107668996248),(148,614054529363309102048473317400),(150,136905574031512),(151,1139547057717362845),(162,9298280542513172734119),(165,2515266397298923014271456770277404),(168,842259452384034902),(173,9187577560622870315190),(175,9150639005139001606187),(176,8966189605742276034694),(177,68723839295535),(178,810746350761476216),(179,837753100084912186),(180,869297542688546844),(181,16644243553),(182,8781690634856362746022),(183,11207573551),(200,563013182521401386),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(221,1121465033873432656),(222,136904701452441),(224,76171513983568989845381297),(226,1139535513248047272),(228,10846928735012546469894),(229,10847144907794660253702),(236,2434136767347830231678982132613144),(241,9335174031210750664882),(242,1035923583082487942),(243,1035927981128999046),(244,1089970077414260850),(253,68726658179120),(255,8929278042715825545325),(261,2170465435547780508135207559380998),(265,1071985917487882413),(267,10994520702001000833034),(268,1071983720075239593),(269,9187528012779088347305),(275,1425454),(280,106114214764689),(281,99517682008208),(282,2434178864865653283477311055216692),(283,589330187723269991831885373575),(289,1115162498626862568999740453831568170053509146),(294,9150404794861318774800),(295,1067478468093370536),(301,73148498426729119549341864),(302,1010196553185014907750503055410),(303,8929215040155234287762),(304,563016481056284720),(305,66524816007215),(315,517972787932512298),(324,1040455773703159951),(326,752159965602775087),(328,1089995916877160617),(343,599235221039745179357281599643),(353,11289668611578937106450),(354,11289920813158069854226),(355,1058457524204880006),(364,6980149345),(365,837769598330101906),(366,8781690634856765464745),(367,1089971177462849682),(368,1089973376486105234),(369,1139547611231649980),(373,36272091640008663909163026),(375,1058448728716075162),(382,1053921486031290416),(385,35738087718941),(389,31339772698638),(400,824256600088977543),(406,136903693828144),(407,11878801468),(409,35738087759897),(417,9298275991628773335127),(441,14351864157160289263626),(442,8275485592711739674375548742156298),(451,563008783803351057),(452,13282196222757367849000),(470,563009331076210741),(488,1425430),(490,14794739153262386675778),(493,15436218464),(495,702645111263797276),(499,1004403334030155942),(503,100617260572810),(506,563016481593188412),(512,8781438404139701903502),(514,810742502202245148),(515,79173226512413),(516,1071983720075436198),(518,1134959887018057775),(521,1062978719843737770),(526,1486246156249423882),(531,69518547853143190035767344),(538,14942159963120948363279),(541,1026940026280878283),(543,5111781296717018894434956098011257),(544,128108541313191),(545,468430991934283823),(549,8781492448434943303822),(569,1071953480082710663),(570,1712272),(571,1067475718978773158),(575,1522263958689046546),(576,1522279351851835410),(579,8929278096044354322570),(580,1522263958689046551),(586,67128468243458542767206983551720685602),(588,1089975026156232870),(589,76472970675220451356410024),(590,1026919682631073959),(592,1103514962096447634),(593,128103306305670),(594,56631426211878),(595,103916131229862),(598,1071984270166999257),(616,123314123386405015289085977),(620,12684107824),(621,76171108353383043224281258),(623,16617317549041412627748213487919570978),(628,9335174031210683580598),(629,1819518574713471015),(630,995407130697097386),(649,100615112966278),(651,1094478076094881946),(653,1139536064882999453),(654,6936696433977169379425),(656,307045703955139225257006268482),(663,194620672491619),(664,194621209395299),(665,16242262243),(667,15705358563),(668,16242229475),(669,16040878255),(680,76170960360533007784083472),(681,1094503917571096746),(689,8486371567602402451558),(690,1044962122311065775),(693,127005875372207),(701,544992186337779753),(704,13282196222757367775272),(708,128108541313192),(709,9150657044280012767398),(711,122052300955673),(712,869298094323646608),(719,1004403334030155911),(720,9335169527061300125869),(722,810742502202146832),(723,1071986469458231435),(725,103366643605651),(730,1135044011537260713),(736,9187550532425552830630),(740,68723839295544),(743,6510166030),(745,8966135536155247419546),(746,130307833036972),(747,138554371571884),(769,102815948431382),(780,297137347494716228791800496162),(783,2535600813381284099221229389684753),(784,13724918087124272185396),(785,1139544311555612853),(786,13724936103172250435636),(790,6752197464743073595478),(795,100615851303046),(796,247605539200129040543652315146),(797,76473708765685620539818156),(798,1139544861848379580),(799,1135043461982617780),(802,7121163854919699726416),(803,79170608947215),(810,16711983320),(815,1121521666105114777),(821,1134992874514653270),(824,134706416558269),(825,56630755123255),(831,6973711527561804357718),(834,14351864145614343323654),(835,2028404386283927211470834052063238),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,2312442300355490579888528234397714),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(844,2028404386284037923462673126735878),(845,3350793),(847,163425615864559321056148537350),(848,819734303528910902),(849,2028374673607142817089751238328326),(850,14647165183078376472610),(851,689133216292995161),(852,1139547610358915240),(853,3187043),(854,8228094636420488282251),(855,56630687440910),(858,3186987),(860,400868200960679950),(861,3350827),(864,282280554095039643588122443794),(866,5838921745),(867,3350835),(868,2434136759790973803798492227059736),(870,3350841),(871,53332220223571),(872,3350845),(873,1035908187906162790),(874,106115422896285),(875,106115422879917),(876,1139547611231731889),(877,14942313105852063088706),(878,1089951383434608754),(879,15052993570294320398402),(880,35737819283481),(882,9298280542513172742311),(883,3187027),(885,702641815480746012),(887,8670811983992216232071),(888,307039356319737415769300418588),(890,1116972981198831736),(891,1053941280395296874),(897,1058448728514674830),(898,74961924081164407920779424),(900,9298275991627162722397),(902,950361788171845811),(904,139101979648157),(905,4612231017761222754369),(906,1026919683100868776),(910,20771540461079818354592964227447070754),(911,9335174016363987919017),(915,569495943607089115204621598736),(927,684627416971264024),(928,1121529911972421813),(932,463924093771718670),(943,2454431560583041301546289728946210),(944,1139547611231781084),(958,262466260686382163557678661638),(959,14563418204),(961,819754099772031030),(963,837768498281513018),(965,864771402066083904),(967,98967590600790),(969,80273610948704),(972,73148203283311594623328395),(974,9334921798841735151766),(976,76473524235187892396441739),(978,9150404801458388541468),(980,1135006073687965820),(981,1777761),(982,1134990677303369817),(984,53199119357155448965939336),(986,1269777),(987,4766925864093507155963178305028264),(989,139104932905141),(990,112434676557185976996888658),(993,53332153073681),(1008,98967590600792),(1034,824250001475649670),(1070,95667176079409),(1071,13429788191944845393964),(1072,128651249950816),(1073,6510166086),(1074,6980165699),(1075,6980165667),(1076,3959808029),(1077,1116971880478679089),(1078,26391433527313),(1079,136354877743200),(1080,102816283074587),(1081,1094503917571219657),(1082,66528238952536),(1083,1035907085978312785),(1084,12282380423),(1085,463901001410535466),(1086,100617059246215),(1087,1094478076094898346),(1088,4362534959),(1089,12281339927),(1090,6752310054181652938822),(1091,481917598943272974),(1092,66526963753040),(1093,136351924748346),(1094,544984488548442160),(1095,66524816048183),(1096,1094477525801844870),(1097,91816201084998),(1098,562985691509096496),(1099,563016481123033141),(1100,8966180598543021482157),(1101,481918149437308975),(1102,5940283985131754446862),(1103,247617025508219547944967749660),(1104,1094475321207660558),(1105,1139547611231568050),(1106,851266649557827642),(1107,80273610948694),(1108,2176963522319282823190),(1109,100616656593031),(1110,1134987379708313724),(1111,71335294344913888814252206),(1112,16980418780),(1114,8781442908839042203787),(1115,869298093920985248),(1116,1139516820342284448),(1117,1116998272918667321),(1118,139103523545288),(1119,136351656386614),(1120,1121529912374952103),(1121,1116998272918749241),(1122,7121294490094010843182),(1123,69823878667341090608521391),(1124,9298028306845622304814),(1125,14315123807345938333762),(1126,16980418748),(1127,139104933011672),(1128,103366643761291),(1129,106115422896301),(1130,16309330098),(1131,1139516821147631770),(1132,103366643826827),(1133,5838856217),(1134,824241204979908742),(1135,8781708627814328426662),(1136,1062978718233223343),(1137,1139547611231699122),(1138,1094504467595583658),(1139,1139547611231748312),(1140,1044962120432017583),(1141,72241730306570348957933743),(1142,1040432130981970062),(1143,1134992872366907451),(1144,68723839205405),(1145,8781492448434473517195),(1146,66527366266918),(1147,614054529363309102598229131288),(1148,783706608773414958),(1149,1053905541636317280),(1150,116560246309013),(1151,7563885732483294199948),(1152,6510272526),(1153,8781492448984833335435),(1154,8781519474430888452238),(1155,1035930179346415643),(1156,869297544702107818),(1157,2040037),(1158,102816619372691),(1159,9150454359204419666040),(1160,9335174031210079133848),(1161,4612167936026263920666),(1162,9003105606937009897652),(1163,6494024117452704669832),(1164,76169411036729088465535131),(1165,2028448957264014187361744988487686),(1166,2028404384168011861222355525255174),(1167,9297978736459637071932),(1168,481917598876090382),(1169,91816133935174),(1170,9150639008432972570679),(1171,100616455241779),(1172,563016481592983602),(1173,71939720181062681064751242),(1174,8781708649255677567146),(1175,463924643527843887),(1176,8929093430319905046642),(1177,1071985919098314891),(1178,7121294487350735511648),(1179,1071985919098216587),(1180,66524816007216),(1181,1071952929722843179),(1182,35738087784477),(1183,9335043359741414219832),(1184,57181114597393),(1185,5313207285414621790256),(1186,8781474434036165386382),(1187,139102986403957),(1188,1094496770007195795),(1189,1071960626908471438),(1190,517946946456313882),(1191,134706416476306),(1192,139102986403949),(1193,136349643186193),(1194,74960522110594359567294584),(1195,262473514573404318147650568258),(1196,1139544860908855483),(1197,8781690634851731644487),(1198,15906250832),(1199,68726658138172),(1200,68726658039856),(1201,7084252354570109820987),(1202,8633913948807346143279),(1203,1067450430144184464),(1204,8634112159971199967296),(1205,9150620972045237485624),(1206,1026919682631098536),(1208,5838921775),(1209,8670811988390934077609),(1210,1049464071731683532),(1211,1094477526070509718),(1212,25841073528846),(1213,1094477526070542490),(1214,869297544030929035),(1215,12953428128),(1216,9335110971469245931693),(1217,6510280721),(1218,1094498969164882074),(1219,9334921798835694600240),(1220,122059885224090),(1221,851278746333962378),(1222,5838684185),(1223,1094498968359362743),(1224,100617461899411),(1225,563016481593032760),(1226,1099011915513651410),(1227,47832715468825),(1228,68723839270941),(1229,1139540462862344349),(1230,34760565358550211042435099),(1231,68726658187338),(1232,106115489833113),(1233,134702725243050),(1234,213009),(1235,3959660566),(1236,385050),(1237,842273747645841542),(1238,1099011914909311159),(1239,59380540907593),(1240,66527366496326),(1241,1071985919098437771),(1242,6510272585),(1243,48384350666807),(1244,106115422724249),(1245,68725986951245),(1246,7248609377),(1247,436896997308817433),(1248,5838921754),(1249,10402586679),(1250,61057026490673648194666635),(1251,8966176068551893532811),(1252,106114214789265),(1253,794712),(1254,76169447916702588443394204),(1255,68725987016733),(1256,14831853656),(1257,8965959893569615552647),(1258,9664462870),(1259,1035925232752582790),(1260,134698295418968),(1261,133605830877331),(1262,846779546028187787),(1263,7248551984),(1264,1035928531555958952),(1265,136904701575337),(1266,9298276039463033012434),(1267,1071984270166999240),(1268,794716),(1269,999914579554394259),(1270,1121529913046130869),(1271,1810529),(1273,9335174031210750705864),(1274,106115020071065),(1275,1121515062860415036),(1276,1121529911972389045),(1277,1139544861848600780),(1278,73148203350883731512639627),(1279,15089828501748159987722),(1280,47832514355250),(1281,56631359103050),(1282,8389460045),(1283,139104530301141),(1284,68726456852557),(1285,123617277192009961460531234),(1286,2028456387322249135360833805762570),(1287,8120967255),(1288,12507189738243388162054),(1289,68727597441077),(1290,145657470096019569166547312004427082432546),(1291,9187577554025263325362),(1292,1139540462862344379),(1293,100617260769449),(1294,122060555894867),(1295,8191345224424454766619),(1296,9150625516330956480680),(1297,76171108344370893549813914),(1298,139104932921525),(1299,8781442908838840983698),(1300,1139547611231731879),(1301,309517956149306867213540851746),(1303,102262702284858),(1304,56630687957006),(1305,68726658236496),(1306,139104932790485),(1307,76473745623141674552754376),(1308,76171514204267911507796148),(1309,14161469587),(1310,4665432108103241172553047288406064),(1311,66528238764073),(1312,68727262240860),(1313,9187451429043353919642),(1314,6980116528),(1315,623996742166823858302160109778),(1316,1071985919098724522),(1317,562985691509047338),(1318,564558994783788007437322297478),(1319,8412557571358597644445),(1320,6241755206),(1321,123615616849935886723506194),(1322,12470512452569527910470),(1323,15089828501748160110606),(1324,1103484725191131290),(1325,134702725243034),(1326,8744815161660094955674),(1327,6044467583472009910183531433517066),(1328,12470521474612927840340),(1329,8412584596254762442891),(1330,76473708738656327737770163),(1331,1237018),(1332,20605488368702659740253697723727413314),(1333,58830449516621),(1334,20771641892936086314954277926828785698),(1335,563016481593065532),(1336,563016481593188444),(1337,15089733908562725429254),(1338,15772475614),(1339,1058467972988231819),(1340,1058466872805515403),(1342,138554371547308),(1343,139104597278893),(1344,14351864159359312551942),(1345,1139516821147566234),(1346,103366643826845),(1347,1089975025887764626),(1348,8929066404872709161106),(1349,3959660558),(1350,1058449279075721355),(1351,1089993170380030154),(1352,133603213631638),(1353,307039356319732912169673048092),(1354,68723839295536),(1355,116004383023174),(1356,463901001410535438),(1358,122060555894859),(1360,133603213631654),(1361,13761721467540317995042),(1362,68725986951197),(1363,15089887047994768236578),(1364,125359158263965),(1365,16712007797),(1366,2150183021712667094620374800023562),(1367,5838921742),(1368,1139539913106481325),(1369,16712106073),(1371,63227757641747),(1373,136904701575369),(1374,9335124487215729164461),(1375,1139547609687875765),(1376,15369650290),(1377,1103507265045233832),(1378,8929070911221921120426),(1379,68915893003520062491336849),(1380,1089993170380030027),(1381,1171478),(1382,128106058186860),(1383,284758249370278387237243076642),(1385,115459056443467),(1387,1269782),(1388,1139540462862180509),(1389,1139539913106366621),(1390,14564253847),(1391,8633945524040772264110),(1392,136905506881717),(1393,139104597016685),(1394,3691200537),(1395,130307027779789),(1396,127005875183751),(1397,68726658236513),(1398,128101494120545),(1399,56630755123282),(1400,9003105606930432450630),(1401,297140974714950986839901093940),(1402,1089950282312065105),(1403,2434178864865468816020628893401122),(1404,170161124192868125561281504387281610932290),(1405,1094503914618151051),(1406,1121529913046376658),(1407,1094477525197996179),(1408,106115020095645),(1409,481939041164943371),(1410,11677655095),(1411,1349331213576646966716856201111656997346099229),(1412,9335151509913206218925),(1413,544988887131889720),(1414,66527366348848),(1415,8965964399367460831366),(1416,136905507012789),(1417,139104932790453),(1419,30790016974873),(1420,1139544311153000629),(1421,66527366414392),(1422,12953550897),(1423,133605830926517),(1424,1135044011537268916),(1425,94015492808802),(1426,74960485185552973719994464),(1427,2150183023526277184971203076702218),(1428,8781713157803979694219),(1429,846779546028163211),(1431,1425563),(1432,309521583849251543470790049826),(1433,15089733922307694616582),(1434,563000534983188533),(1435,68725651284021),(1436,117269494144196338226946082),(1437,12282282031),(1438,102816485294234),(1440,106115422830749),(1441,133605831155925),(1442,8781442908838572466311),(1443,1058449279075868826),(1444,1094503917571219669),(1445,1139544860908757171),(1446,5838675982),(1447,8781695141208057569449),(1448,1094478076094881962),(1449,1121529913046163637),(1450,1040428282691272873),(1451,103366643761299),(1452,123314123386407213708361757),(1454,68726658236464),(1456,1134965936546906186),(1457,9298023808193931911324),(1458,98416425255046),(1459,8966135548799832473746),(1460,563013732276863021),(1461,16616688737389691836617105506075492358),(1462,9298276039463032750258),(1463,68723839295505),(1464,127005875363990),(1465,6567734513308464062525),(1466,8781438389294415822982),(1467,282281160218219465731658104847),(1468,138554371711148),(1469,79171347464273),(1470,12281454639),(1473,1876088),(1474,136905574121561),(1475,4362567697),(1476,517946396499173414),(1478,26391433494545),(1479,702630267789516861),(1480,1058442130840731787),(1481,1071983720074961031),(1482,563016481593163832),(1483,8121000024),(1484,163425616307353245215308726278),(1486,846779545893945483),(1488,1035927976296177703),(1489,562982392705753130),(1490,68727262240828),(1492,522480785875066930),(1493,9335174031210079281335),(1494,385046),(1496,4362567727),(1497,837755299846488091),(1498,48384350765111),(1499,8929021365024385925136),(1500,100062806736950),(1501,8486371572000851640494),(1502,8412584591307564245127),(1503,68915892971992665942253714),(1504,579413066993516285054074077322),(1505,589330187833995492820373520522),(1506,71939498793112749145948328),(1507,8781496958631842013354),(1508,8781496958631842013357),(1509,8781492448984833540251),(1511,864790096045736000),(1512,6510313489),(1513,102816283992218),(1514,1071983720075149446),(1515,8966189605742276296870),(1516,126456722677824),(1517,8966189605742343676070),(1518,76473487157030168680571050),(1519,76473560948512811589664939),(1520,1139544861848338604),(1521,71937949244090909535092874),(1522,9335124487216131694765),(1523,1139539913509036205),(1524,8781492448434943377550),(1525,960671696029278924051612762146),(1526,282281160255261575416230772770),(1527,1053964372689502346),(1528,8780897904556331155471),(1531,1139547611231781052),(1532,8486321992267675230262),(1533,106115422920864),(1534,1139513522210095274),(1535,8781708649256550097071),(1536,8781442908838773792903),(1537,6494042137350181625991),(1538,788223404620783751),(1539,136903694819497),(1540,136905574105255),(1542,589330187723269991831885406374),(1543,66527702081584),(1544,139100771664029),(1545,139101174456496),(1546,14026547288),(1547,626472924513734003457416241333),(1548,1139544860908757149),(1549,19949415999091713996111887),(1550,9187550532427431927977),(1551,9187577560622870315189),(1552,9187528014429429596364),(1553,517972787932479526),(1554,53332153016375),(1556,136349643120727),(1558,106114617516192),(1559,134704335896755),(1560,128108541386920),(1561,16644243545),(1562,134702456807590),(1563,76472675437228434505547921),(1565,1089954680358510679),(1566,139101174358189),(1567,1071953480082833547),(1568,1089973376687440038),(1569,15772401839),(1570,53332153016342),(1571,3959660561),(1572,1071984816164249742),(1573,14831853648),(1574,15570501721),(1575,6936818041062713122950),(1576,15503966383),(1577,122056126210131),(1579,120959836307539),(1580,1103511113872875695),(1581,1139514066059526192),(1583,7969808679346547925128),(1584,517972787999858726),(1585,14564303000),(1586,106114214731921),(1588,1134986279256858705),(1589,702640713217220636),(1590,12684107832),(1591,57181517570086),(1592,626466575550026989830371754123),(1593,6493974569610130817105),(1596,1135033558256771143),(1597,103916131229846),(1598,12282093703),(1601,1121530459916198038),(1603,136904768463029),(1604,9664462929),(1605,1121523862846480534),(1606,9298230999068712468650),(1607,1117025763930816617),(1608,1117021365884239977),(1609,4827778040735130712100415426609286),(1610,71939498851661743459262606),(1612,1116991675178483832),(1614,2029367053930761338907),(1616,94011465785358),(1617,589328374592853540312551121064),(1618,824256600089108630),(1622,57179973885999),(1625,1135043461781430389),(1626,76171477310752275358351477),(1627,124806650757288),(1628,8412557571359201657000),(1630,106115422871725),(1631,1135041812513841332),(1632,7121285486199667286183),(1633,53328126001163),(1634,106115489980585),(1635,66528238952504),(1636,1058449279075877039),(1637,15089733908563463725062),(1638,999920077112828061),(1640,102816283967627),(1641,68915671624569631903293594),(1642,20771215915288153484462613428554760226),(1643,102816619511955),(1644,133603213631623),(1645,8412557571358731862166),(1646,8412557571358731853959),(1647,2028448957264014187378789700739106),(1648,68726657777681),(1649,156546505898354161178027518096747805097990),(1650,8781474434036232470663),(1651,8781501455634198216843),(1653,8670987630975357599883),(1654,76473708765685620539818161),(1656,9298230999068712509610),(1657,122059884806219),(1658,127005875388591),(1659,8523422685585472848022),(1660,8781690634856765399174),(1662,1139540463063752892),(1663,8671010152272834715817),(1664,8389402653),(1666,20771641892936387919147812837428363298),(1667,517946396499173398),(1668,1139513522210095258),(1670,810742502202212376),(1671,100617059377302),(1672,846779546028318867),(1674,100617462005907),(1676,139104933011688),(1677,1139516821147631786),(1678,1139544861982597307),(1679,12215058455),(1680,8633913996085943459883),(1681,98967590600800),(1682,102264782405655),(1683,105559626350606),(1684,1035926881885814886),(1685,139101174407328),(1686,130305751867434),(1688,105561237151808),(1689,47832514355238),(1690,136123914136696357036982884273683326713862),(1691,1026919682966642856),(1693,1139544311555645621),(1695,35738154885145),(1696,265742617134940179),(1698,90068884541281916531621932),(1701,134702725259445),(1702,1237039),(1703,12282380335),(1704,68725248335889),(1706,6442901527),(1709,4243233079294842822703),(1711,2535548808413768866215935795871778),(1713,563008783870550063),(1714,869298093920878737),(1716,8744797145060078903469),(1717,8781442908838773768327),(1719,704593),(1720,122408351372412926619615298),(1721,20605488368702659740271712122236895298),(1724,2434178864865468816027776591470626),(1727,810745251450986582),(1729,123315045737123898500644930),(1730,9298230999068712468523),(1731,8120967241),(1732,837770148085809267),(1733,2250768520160596942870),(1735,846779546430816403),(1737,66526963572784),(1738,74962182506741865060286606),(1739,123617129618052973334986786),(1746,56825417187140972093513867),(1749,129205234262155),(1751,112434676557185976996626482),(1752,8781708621766947094667),(1754,2535600814892773518725530872250402),(1756,58337644507907576866545750),(1760,16712106081),(1761,1237006),(1762,270248417060904986),(1763,9187573052624927580329),(1764,720982),(1767,68726658187306),(1768,1777750),(1769,6979854353),(1770,8412710679451136041097),(1771,134698563887164),(1772,168799994745461830155495944966730982686754),(1774,91812912316438),(1775,68723436568605),(1778,1071953480082833423),(1779,12215058446),(1783,869290945887281238),(1784,792729753094307879),(1785,9335174031210683621558),(1786,20771215915288153484462606280588328994),(1788,53199193189111658608508943),(1789,59379399655441),(1790,9150449851749722759216),(1792,1116998272918667324),(1793,9664380943),(1794,65288709594695068021751942),(1801,1139531664621674667),(1802,517946946456313885),(1803,481920898216353806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2484400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec5b68cc11541 0x73634182d5044e 0xc6c19bc2750d05 0xa9421f4423859a) (w 0x89c21182a90542 0x1cda211c09f008a 0x108c21fc8311306 0x27c11382a91866)) (q (w 0x1c24074877888b3 0x20c442d87ef1932 0xa9422c81890846 0x1140e682270542) (w 0x1dca074c3bf013e 0x14a44e788770316 0x1c240c587368847 0x1dca22cc5251306))) (q (q (w 0x20743f48753132e 0x1fbc4cb87788fbf 0xf0a459c8230eb2 0x273c3b240e981d2) (w 0x1d324b7c7f10fc6 0x28b64e789f1932e 0x28b651689cb0ed9 0x205c53dc9cf0ed5)) (q (w 0x14844194a2d945a 0x11be23786da9537 0x1c8a4b7ca2d12dd 0x1c9a516c7e31306) (w 0x29c51947279306 0x1d34416861f113a 0x28b439388170e56 0x2a6c30e896f0316)))) (q (q (q (w 0x15cc43a886510ce 0x18766198b970766 0x108e42784231055 0x108c30e84591061) (w 0x303a22cc5f11866 0x310c22c40a7814e 0x11404f81cd044e 0x22842dd80a688b3)) (q (w 0x1cac3b6882d1466 0x108c03785731066 0x101e203876a8847 0x22742dd80a71465) (w 0x101c262872b105a 0x15cc0c4818d0766 0x20cc2628824814f 0x29c262882a8c3b))) (q (q (w 0x108c517861d080e 0x257a053c189031a 0x20c442d88530e12 0xda422c8189014e) (w 0x7341138c4301d2 0x89c6288045013e 0x28f437b40a7813e 0xa1c15282a1073a)) (q (w 0x2552074c3c9078a 0xf241e282a50542 0x108e1d088b6880f 0x17741e38c3f1785) (w 0x1a0a22cc70503ba 0xf241e281b511d6 0x326407483ae8c3f 0xa94150861f1192))))) (q (q (q (q (w 0x29c22c83c9078a 0x27c0e682271886 0x9844164045808a 0x3a63098ba8814f) (w 0x31820e6cacb04f9 0x16431c42618ae6 0x68c235846e88b3 0x187e110828088df)) (q (w 0xf0a07cc1ad01f1 0x1c72382c3a10542 0xa54670471d9456 0x228617e88328e4f) (w 0x89a45bc2a50ad5 0x9c4484409f813e 0x25ca138c39119da 0xe442d087b7054a))) (q (q (w 0x1a0c1388c128f6f 0x11404f85390f6e 0x21fc13c831a84e3 0x27c138868305aa) (w 0x3182138c0450722 0x20bc415882d10de 0x232650d89e08f6f 0x303a475c39f0785)) (q (w 0x255614383bf15c6 0x11ba4b7cc0d04fd 0x17bc30a846f8b7e 0x21bc43a8c0f067e) (w 0x20b43a6896b0e56 0x20c441388090f22 0x30cc4e5882f1056 0x63c1d283c3050e)))) (q (q (q (w 0x3e461987e105ca 0x9c404f8045187a 0xe7c15483c292d7 0x3e461987e112d6) (w 0x9c404f8045187a 0x11b43668b5892d7 0x21942ac81ef0682 0x2c6c29485250c2e)) (q (w 0x14b45cb88750ae6 0x1bdc64c8d291a46 0x11ba1a0c40503d2 0x303c2f7861503de) (w 0x20ac43788751636 0x1e4440488271062 0x20bc41687b70e56 0xe7c1e182871396))) (q (q (w 0xecc182834105ca 0x27c0228c3d01f2 0x1314691434184e2 0x2072202c78f1932) (w 0x1a4a237c4c51286 0x42c0828b590106 0x5044d38bd10302 0x1fbc3bc87370986)) (q (w 0x208c3d188131082 0x155a237c46f0d9b 0x21bc29689a7095e 0x20bc415882d0eda) (w 0xa1c23787e3102e 0xd04202839f0786 0x25ac08e818d0312 0x27c0228c3d01f2)))))) (q (q (q (q (q (w 0x118c3a6434184e2 0x37245a68a3108df 0x1f8448280810fbe 0xaa41e1839f1866) (w 0xd042d085db031e 0x1ede0228271013e 0x20c443a861112a9 0xf0c61989cb1056)) (q (w 0x1ede02287b7074a 0x2041cf89051789 0x255440b889d0786 0x20c441588750c22) (w 0x176c1d989cb1052 0xd042d08a2d013e 0x9c43db818d008a 0x1ca42388d728b43))) (q (q (w 0x13144038819103a 0x1b3636684cf09a6 0x232c001846b0bdd 0x12bc082868511ea) (w 0x12fc4d3801b0106 0x1cac437889d0992 0x209c40487910eda 0x1f8c40b882b1062)) (q (w 0x6340c485a10d9a 0x9c432e83b30f6e 0xd042ed80450b1a 0x18445784083813e) (w 0x22cc3ef887507d6 0x2f844ec85628683 0xe9421f8c3d0786 0xd0629b83410316)))) (q (q (q (w 0x272c39580891139 0xecc1a0818d145a 0x207429088168683 0xd0440388191046) (w 0x14dc31185f10cba 0x10fe51787ee8683 0x10fc1a882070399 0xc7c159836901ea)) (q (w 0xa940e7831b0786 0x188c1a08c3d080a 0x1140418c430a6e 0x1912041c09f04e2) (w 0x3264694857308c6 0x27c45c8c2d1a46 0x101402280831a56 0x30b402288b91a56))) (q (q (w 0x1db2022c09f0106 0x3d40624083934e 0x9c64d38772839b 0x1160228c51013d) (w 0x27e18d826d06c1 0x25042a843419972 0x109c424446b8ae6 0x36c2213c46b109e)) (q (w 0x674646446b8132 0x15462318a308993 0x271c29b85d316d9 0x28aa2d0c15905aa) (w 0x364a2e9c79b101e 0x89c26287f50526 0x29b2322c9cb008a 0x1ffc2b986130b76))))) (q (q (q (q (w 0x1e243fe88051002 0x303a366c7f30ff2 0x1e7c408884b19be 0x190c30981ff1412) (w 0x7fe26984cf0a8a 0x207c2b985bb0e25 0x131450981ff103a 0x11462186cd0c3a)) (q (w 0x7fe4e58645099e 0x7fc48685a10a25 0x131406641ff82d6 0x1140ff85a19396) (w 0xd941cc8c7083ff 0x1ede1148cd08d9b 0x1b36366822318e1 0x1f7e4e584c50fe9))) (q (q (w 0x6723f0c09708a9 0x203e1b2836305a6 0x4c244ec0450b41 0x1cfa098c0ed030e) (w 0x17fa39fc0db0c5a 0x14b429384ff143a 0x33ac3ff890588c6 0x1ff45e78801039e)) (q (w 0xd9c16a85390566 0x2a9c5ac49418452 0x1e34403881913d2 0x272c26284d30ed6) (w 0x25041dd83b9066a 0xda41cd83950732 0x2506022822906ca 0x1a541dd8247181d)))) (q (q (q (w 0xcd424b86df154e 0x219c58d88750676 0x21965cb857310ca 0x22724a1c187186d) (w 0x8b44d949419282 0x7fa4b5c5db12ab 0x21924a0c6451282 0x14a4292846908da)) (q (w 0x25040ac889c90cb 0x25ce65280109283 0x203c3168d090732 0x229c3a5881b05a6) (w 0x1f7c43284c509ae 0x11b458347df808a 0xeec2948525052e 0x26cc262881c9367))) (q (q (w 0xe644b6877303d6 0xd9c68483690736 0x20dc36982d3101e 0x1e5c40688350ffa) (w 0x1142d080450fbe 0x7fe4a0864503fe 0x168611582d306cd 0x131426b873f11b9)) (q (w 0x55c3c586d310ca 0x22740ff80451282 0x135e28c84f683ff 0x1de454681fb10a5) (w 0x216c5d888f106d2 0x16fc55146458526 0x214c29685971b5e 0xb54103822f10ae))))))) (q (q (q (q (q (q (w 0xd8c1b282ed0566 0x1e8c5d883691102 0x197436681eb1082 0x1f0442688430c8a) (w 0x2ec41b4880e8c8b 0x216a322c7c10c8a 0x155413246d382c6 0x214c0af88630b36)) (q (w 0x146427c8417084a 0x1f0414983030ef2 0x1b4c3f780451006 0x19143f787c1109a) (w 0x57e0ff80451006 0x38c20b8a031045 0x58c3bc885b0a32 0x200c3e082930606))) (q (q (w 0x57c37a87ef008a 0x7fc401884d0c8a 0x334c38440e3808a 0x27a413e81cf0d9a) (w 0xa1c14e87370132 0x210c1b283690776 0x8a40ff80451006 0xb944b9415f81c6)) (q (w 0x163c3ac88f70222 0xee414b829b1046 0xd9c1b4821d0776 0x200c4218305101e) (w 0x57c37a82d3008a 0x332071c0e303fe 0x13fc27c84171406 0xeb61d683b882bf)))) (q (q (q (w 0x2134022815f13d1 0x1de2071c1ff01c6 0x176c235415f8a32 0x15560ac80e288d7) (w 0x4a614b829b0251 0x163e0bf888306a5 0x1fbc3bc864586de 0x15540a980451006)) (q (w 0x54e071813b03fe 0x7fc0a981570de9 0x474094455581c6 0x22cc18183b906a6) (w 0x53c3f7877906de 0xc140a986f50aaa 0x4ec02281ff1006 0x6642ff40e381c6))) (q (q (w 0x67c1b34129832e 0x9fa0a9c5a10456 0x2cac40741ff839e 0x155617d8b4a8607) (w 0x2a4a369c23b0d81 0x11f46714709879e 0x3ce0d980f28e7f 0x1f06006815913f9)) (q (w 0x13e23efc1b9187d 0x174a210c42102b2 0x69c26445d38b76 0xe0c4af44c98342) (w 0x1dac40f8825101b 0x21960448718901f 0x220e3e880fd0ea1 0x9aa44ec0890e71))))) (q (q (q (q (w 0x190c51948b38386 0x237623185251482 0x27d42118c2d196d 0x62c6b248f78312) (w 0xb4410e87149283 0x26ce4ee8b0e92e7 0x25ce1b2897306c5 0x2d124e3c9b31802)) (q (w 0x74c2e049d983be 0x6741b045c18bba 0x27744d98891029a 0x26ce2ee8c1c829b) (w 0x6724eec8611065 0xda45e349fd8452 0x28261de83b9050e 0x2f1c16882a50e29))) (q (q (w 0xe44466822b1a36 0x28766878cda9437 0xc5c0cf802b0509 0xac6724a2d85a6) (w 0x1a0467386ac947b 0x2a36140822694db 0xbdc0b2838d05b5 0xb340b24a938786)) (q (w 0x2a7e01681e69537 0x2a8e3e58a991039 0x17bc2f682470c31 0x2ae661a8658956b) (w 0x17b2568c5330add 0x2b562348527086e 0x5e2571c4ff12bd 0x15c3494af184ae)))) (q (q (q (w 0x2c1e29384531b06 0x2c3e003800d0229 0x246e24680d11235 0x15401081ef16d5) (w 0x60413482670192 0xeb2010c2ed0306 0xeb66c186951416 0xeea58ac1f70c31)) (q (w 0x5fa010c3bd0042 0x31e07b8123018e 0xd5a023c411008d 0xa5443644118422) (w 0x2c6e120869490db 0xef41dc81ed1415 0xc6c516831e9657 0x28b62ed822b039e))) (q (q (w 0x1734109825119f9 0x2c43fb45cd8d02 0x2cb604c844a8163 0x66a571c36915c5) (w 0xc7c18e81db05a6 0x2d163098804967f 0x1fda5a5c4c70fed 0x4270404d809a)) (q (w 0x2d7e0a089c096b7 0x2dae0668abf0f1d 0x2dfe007800b1925 0x1db25c0c2bd0629) (w 0x2e2e3fb87e3127a 0x12d25cdc1cf07cd 0xef2266c4cd01fe 0x31242b44b9f911a)))))) (q (q (q (q (q (w 0x2e9e340858b0512 0xa0a200c2210801 0x17a5d7c681192a 0x21c44c6405f8d02) (w 0xbdc30548718772 0x8844964bc385fe 0xd041e1492d8d02 0xe2c1a0ccbd198a)) (q (w 0x6642cd4bcd836a 0x3fc0624bf3832a 0xf8c0704bf58e76 0x30361c789409817) (w 0x307618f8add0cb5 0x54645381511b1d 0x37bc3d98065102d 0x554613c0cd0096))) (q (q (w 0x19fe1cb867e9857 0x30d60c3803f1c09 0x61c61a802b026d 0x20640104c35807e) (w 0x1fd461bc8070f1a 0x2c2a61cc04b1372 0x1ec32f88231176 0x26e43fa88171036)) (q (w 0x315661a84bb0096 0x61c62a8c150185 0x30d425d803f102e 0xa9c61c87b28187) (w 0x30e04080c3050e 0x22ea61ac0970041 0x30e63fa88810cb6 0x12ec01f81870271)))) (q (q (q (w 0x1ec4ba4c559b92 0x1eca05dc0bb040a 0x2ec15382011872 0x206c09b811b0062) (w 0xfc02589b9030e 0x3c46e484bb0186 0x105205dcc5501da 0x4dc0d283e10066)) (q (w 0x2f4100807100f6 0x3c407680bb0182 0x30c6e484bb18aa 0x2ee01f81871036) (w 0x2f662f84ff0efd 0x5c40768b9d114d 0x12c05d867f00f2 0x542061c1871856))) (q (q (w 0x1e3c077817100e2 0x2ec33f81871856 0x1e3a061c0c30096 0x5d40b88079017a) (w 0x12c05d867f102e 0x30c01e81871856 0x1e3c03c851c817b 0x19fc40b80bd01de)) (q (w 0x61c615804b0176 0x20941cc8bf68177 0x1e3a05ec5b90b76 0x16ec05e8825015e) (w 0xa845e340af8b72 0xfca05ec21d071a 0x1245d740c3805e 0x1e3c0e985c113c6))))) (q (q (q (q (w 0x206c62885dd017a 0xe2c1c6878e8093 0x4de25689e281e3 0xd820a8c6810b0a) (w 0x2bc29582d11646 0x6b45a98535103e 0x2c8c13f41718096 0x2ec41dd8227050e)) (q (w 0x321c3fa855f0ac2 0x2bc0b883690716 0x2d4c2958535103e 0x2bda0b8c04b035a) (w 0x203c33483230a16 0x20941dd829b1332 0x2bc11c83990ed6 0x1e3440c878f0cfe))) (q (q (w 0x207c1b486410be2 0x165c1038b54882b 0x12b62dd83bb050e 0x14ac2568d191049) (w 0x207c20a85851366 0x12602487f506d2 0x37cc115892d1919 0x177462880490a6a)) (q (w 0x1260b8804b0f96 0x5443c782551131 0x1fd228ec53514ea 0x10560d5838d082a) (w 0x20922afcbb10fe9 0xda41c886571bae 0x10543c785850abe 0x1243d9851d103e)))) (q (q (q (w 0x5c402587cb06d2 0x20943138be08093 0x14d40a88a74882b 0x16ec1c083ac82a3) (w 0x12ec294852508da 0x346432d8817104a 0x20640a8881f1762 0x16140f588070f1a)) (q (w 0x267c22c85968a3b 0x16ec256837d0702 0x14ac20a822703d6 0x89c6e389b3103e) (w 0x6ac1a388190a3a 0x1056024804b0fea 0xab440f8ce10e51 0xf0c0a88825050e))) (q (q (w 0x1242c284151a32 0x10566b7896082a3 0x189c31e4459963a 0x12440f8459104a) (w 0x2d5c6788a9288b3 0x17646f9822506c2 0x190402584590a6a 0x5c40a8878f0092)) (q (w 0x17c3148c2088b3 0x1764112815b006a 0xe2201ac53514ea 0xc9c34a85eb0dfe) (w 0x25845d883bd06fa 0x197c096405f8526 0x189c40d815b919e 0x20941718bf7088a)))))))) (q (q (q (q (q (q (q (w 0xd440f80af00be 0x12c3d984590fea 0x206c3e5878d1032 0x8e402486410a9e) (w 0xd60b881510f1e 0x2fdc40f8ce11049 0x94c39488e500bf 0x87451382870546)) (q (w 0xd42ee89731a22 0x5c402481510f1e 0x207a01ac04b1036 0x27640a64049882a) (w 0x89c394876b0bba 0x22ec149829d1332 0xa1c01a804b0fea 0x1dac6f78c32815f))) (q (q (w 0xa546a88983044e 0x30cc53d414d902e 0x534394818d0316 0xa1c01a80af078e) (w 0x36e470040af902e 0x12440b80af06d2 0x209440f80350096 0x1e3c1528c128093)) (q (w 0xe442ee80bd0052 0x328454140af8096 0x1ca414a81810276 0x12c04b8de7031a) (w 0xf1402480af0f66 0x2be024804b0722 0xa7445389d90e51 0x18041b183bd02ae)))) (q (q (q (w 0x314411481d3174e 0xa1c1de414d8bba 0x2f84014878f029a 0x5364408227043a) (w 0x1eca0a8c5dd1411 0x31b40a681511102 0x22ec3fa80490096 0x304a024c035015e)) (q (w 0x260469d878f0432 0x1d2a057c5d90a6a 0xacc58b814d8002 0x2be057853516da) (w 0x2c7c1b184f10c1d 0x29d4057815185a2 0x98c41140af8a6a 0x2bc3fa87cb0f66))) (q (q (w 0x12c02480350f96 0x2bc198814c815f 0x29d401a88230f96 0x94c66440358092) (w 0x5b45aa40af84aa 0x2394057878f03a6 0x17640a880350456 0x12c024853514ea)) (q (w 0x12645d8a08806b 0x32342748a1b0fea 0x536340804b0456 0x205a0b6cdfd0fe9) (w 0x5b432d84bb1306 0x35fc15282010e52 0x2be42934171850e 0x205c4d783ad0a4a))))) (q (q (q (q (w 0x20643208415052e 0x7ac2f888070f1a 0x1ca210cc7f50b76 0xa741ac876b138e) (w 0x24e4504899906be 0x86441188bb16da 0x12c40d87cb0fea 0xc4210cc8250d02)) (q (w 0x36e440b42259a3e 0x5c402583c304c7 0x5c440e8219104a 0x5440d5814d103e) (w 0x12a10cc0350096 0x184432643899826 0x22ec2b98c6d17c2 0x8641c487f51046))) (q (q (w 0x5440d5814d02e2 0xe2601a881d0096 0x2f841ac8a2904fd 0x10560d5862711c6) (w 0x5b63fa829d02d9 0x5c410c84150711 0x1a040d5814d02a2 0x2f820a6c04b006a)) (q (w 0x1220b8c3690c22 0x1e3c05e87f5043a 0x12c3408151029a 0xa0454f827e8093) (w 0x1ca42d8805e8433 0xa1c1288d7f04a6 0x1e3c10e80490432 0xd40258151029a)))) (q (q (q (w 0x13cc4b940498d02 0x1a0440d82510426 0x182a02fc04b0a6e 0xb444d182ef09e2) (w 0x1e3a0a6c04b0456 0x24641b0405f80be 0x346432b860105de 0x6ac152820102da)) (q (w 0x5346bf872900be 0xd402485370456 0x2f2c177405f8096 0x3024300822b0d02) (w 0x20742ac85731046 0x8ac13f81b90a56 0x12402f86810a6e 0xf12024c0350096))) (q (q (w 0x25c3d9405f81e2 0xf24156805e829b 0x5b6268852680bf 0x70c3fa829304d1) (w 0x2092134c7b30f96 0x2a8c1438c131a02 0x17c40b818b0ed6 0x1ecc2a7804b04d2)) (q (w 0x25e43944269829a 0x1ecc3e581c304d2 0x35443b5414d829a 0x12c0c18d1f1372) (w 0x9a63d986470e52 0xe441198ca11589 0xa5413488251826 0xd43d987290c8e)))))) (q (q (q (q (q (w 0xd60a6881d0096 0x6340a6cd1f1759 0x1ecc025803500be 0x17e07282de806b) (w 0xd43fa8293186d 0xd63d980970f66 0xc4c17480cb0d1d 0xa6c14b83b9061e)) (q (w 0xd1c3c68819077a 0x15c4575881684d3 0x3744467865b104a 0x22ec34185db103e) (w 0x1f2c410804904d2 0x9a63fa804b006a 0xa562e5841f11c1 0x278c32c89a30f1d))) (q (q (w 0x196a1c4cc8d0a72 0x9fc10c85b10ac2 0x6ac562825104aa 0x8ac2ed83890362) (w 0xe2645d804b006a 0x68c1ff8d71102d 0xed41c085ed0bd6 0x19643088a410cd2)) (q (w 0x20641c4881f0b76 0xc9c45d88070f1a 0x20943fa87cb0646 0xe266e882690be2) (w 0x2dac61189e31039 0x19ec383839910be 0x17bc2dc8245154e 0x76420183f9137a)))) (q (q (q (w 0x140c28384630a52 0x1e3440c804b09fe 0x1974191832b100e 0xca413483891ba2) (w 0x27a445d87f50f96 0x37ea134c76b102e 0xa741dd814b048e 0x9a40ae80bb0e52)) (q (w 0xc8c3a583890cba 0x1e3440c8329064e 0x1fd402583470f96 0x52c174830e84d3) (w 0xee41de82410536 0xd1c3c6881902ba 0x23c1b9415d8cba 0x4ec403878d0302))) (q (q (w 0xc3c18982b306c6 0x9041bd829b0d1a 0x20641dc83bd06d2 0x9a40ae876b0f1a) (w 0x57602587cb0fea 0x1ca418980bb1a3d 0xef44cc829d0ed6 0x1fd4134815d104a)) (q (w 0x37bc68f415d8f96 0x1ca40c68d6484d3 0xc3e40b8d511b72 0x1ca4238898717a1) (w 0x209460982870552 0x1dac68f8817061e 0x1f2c025831304d2 0x9a640f815d006a))))) (q (q (q (q (w 0x11c44c1888d1045 0xaa43c787290c6a 0x304c5f08287054a 0x2582187ccbd0722) (w 0xf0c14382a916f6 0x207c18788251b72 0x12c01a8269102e 0x124621426982ba)) (q (w 0x14e2024c03504d2 0xe440788c8d19fe 0x3c62ed80bd0456 0xaa439487b5168d) (w 0x176c1158bc7061f 0xd4134804901e2 0xc3a024c15d0096 0x8ac2ed827f118a))) (q (q (w 0x12c01a8259068e 0x380a078c0490372 0x347c0c083c5031a 0x25ca0aec13b02fe) (w 0xd40ae881b198a 0x33144b642698096 0xc3e10e8be105f6 0x20742ee8acd0ad1)) (q (w 0x20942dd85970a5a 0x9a44108533061e 0x5741b18365040e 0x6e402580351036) (w 0x576078881f0092 0x207c1c882631049 0x3c6025815d01e2 0x1dac4128509101d)))) (q (q (q (w 0x20742968dae82bb 0x1e3c46789e31042 0x19741cc83951ba2 0x1c3c05d881702ba) (w 0xa74553874b0e52 0xca41958323060e 0xda41dc83bb1176 0x1f2c3c688190096)) (q (w 0x3c42c687f50092 0x20743088ba884c7 0x16340d589e317c2 0x35fc061828284d3) (w 0x2c4c2ee84090ade 0x14cc410852d103a 0x179429340c38b1a 0x19ec18384ff077a))) (q (q (w 0x165c3c785b904d2 0x1f2c5628207043a 0x12c3fa8049006a 0x9a641080f11ba2) (w 0xc1e0d8863517c1 0x6e401a80c304d1 0x16341838dd10092 0x149a061cdd1119e)) (q (w 0x1b6c5ac826988d2 0x134c1bd81a30d2a 0xee414d8297099e 0x208c45d89391616) (w 0x1f2c403878d1032 0x1492187c0f10fea 0x1354294416d82da 0x30c187438988da))))))) (q (q (q (q (q (q (w 0xba411240c384c6 0xee414d82970296 0x2ec3a583290dc2 0x1e3440c80c30ed6) (w 0x1fd402583470f96 0x2f42061c65d01e2 0x52e14e847118b6 0x3c43fa80c30e52)) (q (w 0xa741c340c384c6 0x5b41c483ac844b 0x1b84595829b052e 0x1ca405d874b0652) (w 0x20940ae85bb044a 0x201c3c688190186 0x3c43fa80490f96 0xef205dc8170b1a))) (q (q (w 0x8ac13f82870616 0x6e438180810bb6 0x3c43fa80bb103e 0x1f2c02580350092) (w 0xe544d18676806b 0x12e198864e8093 0x6040c181091995 0xe5c1c98bc48177)) (q (w 0x3c64d887fc8187 0x57625e84c30dbd 0x5b6230845d0dbd 0x2472112c3eb096d) (w 0x7cc00b824105e6 0x4941de80c70246 0xdc433640178306 0x48e3098666818f)))) (q (q (q (w 0x49634085dd01c5 0x98e00381590605 0xbce2ee8b9311d9 0xac200bc0170771) (w 0xc2e61f82850132 0x77406f8537131d 0xc3e114822b1542 0xe1e3f7832b0fb9)) (q (w 0xf221c4c2bd06ad 0xf0a0e0c3c50382 0x2e6c34083959946 0x32f42d282a50e5e) (w 0x167c00943ad979a 0x1ab2204c681187e 0x1024143872509b2 0x10560e7831b05a6))) (q (q (w 0xcf42fd8aab0e6d 0x1ccc398852d077a 0xcc516871711d2 0x80420a801310fa) (w 0xb4c39a8409050e 0xc6c550831f0566 0x4e1d681cf0e4a 0x12021d6c40f0b11)) (q (w 0x102625b84b90916 0x31c33484970c41 0x102c05f441586e2 0x602021c3e10086) (w 0xc8c193836d0d0e 0x60c1de83bb0212 0xd4c1b5868c88b3 0x2faa230c17d06e6))))) (q (q (q (q (w 0x11840bf83111502 0x23c04a84618d32 0xef422c836d064e 0x146466644598776) (w 0x13466218226895b 0x176c14081f90e05 0x44c31644e98456 0x4d405a81328a3b)) (q (w 0x128c61880be816b 0x4d60408dc28267 0x1f2251c06709f5 0x2c842c483d9081e) (w 0x2ffa03ec2c905aa 0x31400945598bb6 0x167c51e8d37128a 0x26ac63e80f50592))) (q (q (w 0x89a009c90b0d02 0x20aa009c0131a9a 0x131c38b455f91f6 0x149462984b48b3f) (w 0x18f614989608c5b 0xb4c16a8ad7090d 0x89c381801301ea 0x26ac63e83171a9a)) (q (w 0x191e349815c8027 0x28da33fc65f0229 0x194c5ad812d07ba 0x1b862b88c4c8d1f) (w 0x4a37fc1591505 0x1f2131c22704c6 0x4d4476827d0402 0xc5c16482d51642)))) (q (q (q (w 0x262209ac0130452 0xd6c11482850d02 0x1122383c3170026 0x19bc383806700b6) (w 0x11d433f894f0ce2 0x804153865b0cae 0x1b3400382d305aa 0x98c009890b06b6)) (q (w 0x9f202dc227026a 0x1b3402d8b9b0f32 0xb4c16a826306b6 0x4c114890b062e) (w 0x177a02dc227026a 0x19ec32985cb01c2 0x2d6c34185150cf2 0x19fc56e83d707ba))) (q (q (w 0x408a4135800e 0x11d62ef868304c7 0xb4c2e8871513c6 0x242c00980070592) (w 0x23422e8c05b04b2 0x96409a85d10232 0xc5c009890b00b6 0x1c522e8c2d505a6)) (q (w 0x174455885cb0436 0x1964319865b0cf6 0x16c12c82c9026a 0xb4c18b80131216) (w 0x2344009421b85aa 0x1b342c388bc8ba3 0x196c10d85d106be 0xc5c16982d5026a)))))) (q (q (q (q (q (w 0x16c12c890b0026 0xb4c2c28474826b 0x16c12c8013000e 0xb5409a82c91642) (w 0x86e3408bd4826b 0x4d438a822311a1 0x36ac48580130592 0x2d6c3e041358026)) (q (w 0x19fc24f840f087a 0x1c33886590cae 0x1b3465f443d9216 0x177c33f89e30cb2) (w 0x1a0c2108a7709ee 0xb24485800704c6 0x96409a835b087a 0xb54169801300b6))) (q (q (w 0x16e5c787f68027 0x2d7209ac4631911 0x1d543ad82638526 0x2094131881e8843) (w 0x8bc4998a2284c7 0x774372443d8d02 0x242c50e447594da 0x4c16482d508ea)) (q (w 0x127e009831e88eb 0x127c4858cf70289 0x10822e8c01305aa 0x89c13188db0002) (w 0x2c841138571009a 0x10f44be82c905aa 0xb540f28b210ac2 0x88c0d580070592)))) (q (q (q (w 0x4c18f84750ba2 0x2b1c527818e8447 0xb2436b83c51a6e 0x41c681b30356) (w 0x4bc0c74263997a 0xf0c3ce8ac70026 0x1c546628001078a 0x98c1648391119a)) (q (w 0xc7c0438dc2825f 0x348c56381f90e56 0x98c16480651052 0x1014294438d8786) (w 0xa9441485a508e2 0xe3411383410552 0xd061e182630592 0x1d345d680ff102d))) (q (q (w 0x3a437b438d80ca 0x5945108c8d106e 0x1c543d481e9196e 0x7fa074c2b30d02) (w 0xb5434080e9054a 0xe3411340e98592 0xd6407481658002 0x3a609782630682)) (q (w 0x3a20ffc22b0825 0x3a6131812f0ba2 0x4be5e681cf0171 0x2b7c11785ab0351) (w 0x4bc05c89090716 0x10a117c6411706 0x63c1eb807f1596 0x18a41c784e1161e))))) (q (q (q (q (w 0x2c8432d86571776 0x6b40fe81d703f2 0x3d443c81c1045e 0x234c0978001063a) (w 0x3a418d86411706 0x1e4c03288f8845f 0xe4446c85ab04c7 0xc7443c812f045e)) (q (w 0x190418d8b8311a6 0x4bc1e8422f81d2 0xc7407a831b11a6 0x290437b412f81d2) (w 0x211c65a80db0b42 0x6d42a68547135a 0x1edc0cd40db835e 0xe3c3b8850901b6))) (q (q (w 0x234c43c831d0636 0x15342a58d1d108e 0xf0a06dc0650f72 0x1943dc80db013e) (w 0x8bc074812f1052 0x36e4f7867a813f 0x2e6a074c4e30c0d 0x2744458412f854a)) (q (w 0x10141d1839f0172 0x36c1d1839f025e 0xe7c09780b881b7 0x277a117c54b0746) (w 0x331405c88eb050e 0x36c117854b0b72 0x265c3ac40db987a 0x6341e4422f9046)))) (q (q (q (w 0x2f4439b82a9045e 0x254c39b422f8a12 0x1de4203818b0312 0x27c3f7885b045e) (w 0xb3418e422f81b6 0x1fc4545877a8683 0x252c0408d01071b 0x101e61e87050d02)) (q (w 0x2c1c39d818d18d5 0x22c4da80ff0216 0x1dbc0c08183028e 0x101c3b287690eba) (w 0x2041c682a10792 0x30f438286811296 0x101e150809f0786 0x252c3b680811515))) (q (q (w 0xa8434083c30e0a 0x101e04f84070fc6 0x14dc2778b2901bd 0x37e3408b1f1786) (w 0x1086415855f0ab9 0x10844aa83ef13e1 0xfac06f882f0a72 0x1db43f18681102e)) (q (w 0x20ac25381b9073a 0x348c17b831d19ea 0x37e203809f025e 0xb34210c1cd0639) (w 0x19dc17d8420887b 0x323405388308843 0xc7c18e826d028a 0x14e42108833039a))))))))) (q (q (q (q (q (q (q (q (w 0xa1c21e86811056 0x7360e68b70814f 0xf0c154872b014e 0x101c0978d2301be) (w 0xb342998a20814f 0x77467a8ab91722 0x108607a89d481bf 0x108421ec18b0105)) (q (w 0x11c607a809f0fc6 0x30244158c0f1061 0xa1c25382ff118e 0x16e441483c9078a) (w 0x101c0978d23014e 0x20c41438c0e88eb 0xbdc4158c830786 0x11c418e8b7105f6))) (q (q (w 0x16e40978d2308ea 0x109a053c407014e 0xa1c154826d191a 0xf0c29c80db045e) (w 0xbec17b82cd1906 0x1a0418f831d16e2 0x2912213c0a7080e 0x31439844718ae6)) (q (w 0xa1c053822f08e2 0x118c05b44718552 0x3d42388287014e 0x9c43f440b7884e) (w 0x13141124271813e 0x22e045817e88eb 0x29c04f822f08ea 0x2dc1e1839d04e2)))) (q (q (q (w 0x22a117c42701ea 0x8bc32c84bb044a 0x109c07a809f04e2 0x2dc1e182ff073a) (w 0xf74222825e8117 0x19c29985b30bae 0x18c06d8a2104de 0x4ac0d48ab901be)) (q (w 0x6b4053840710fa 0x1a042b58d15084e 0x22c67a82cd03ba 0x37040b580a680c7) (w 0x18c67a82fb014e 0x3d423840638116 0xbfc46384271812 0x18c1e483c5094e))) (q (q (w 0x242c05c4063836a 0x22e031840700cf 0x101c09784051395 0x22a031c063014e) (w 0x196a031c063025e 0x7f41eb83dd16b6 0x45406e831b0bae 0x1382045c0630002)) (q (w 0x195c590862914fa 0x22c18f81fd0cb6 0x2e0c05c80630002 0x21c490408b8c82) (w 0x19441687e30e56 0x195c5908601115e 0xc7418f81b903fa 0x21e04f8063044e))))) (q (q (q (q (w 0x21c053c0650841 0x2e411882270116 0x27c1d786411706 0xc7a043c3c300c6) (w 0x21c0ea808b814e 0x89c1e183af0462 0x2e0c05c8063013e 0xab404540878c82)) (q (w 0x18c113808703f2 0x21e3208b830172 0x22e0fc86d91881 0x29743b040a780d2) (w 0x161c347898b0c0a 0x34645878911025a 0xc6c18f8c410c4e 0xe9438f80630002))) (q (q (w 0x2e0c05c80a70786 0x2de043809f0c82 0x63c03f80a30085 0xf243208b83161e) (w 0x13841eb83c3074a 0x18c000809f0e3e 0x18c4b282268087 0xc741598065013e)) (q (w 0xda403182270086 0x19bc14888af0786 0x7546048a290c66 0x1a405383c3016e) (w 0x27c03180b9010e 0x2752021c6411706 0x43a6881701fe 0x377c419407f80c6)))) (q (q (q (w 0x1741e1876d0746 0x27c3f1807f0556 0x1cac42e8b8c80ff 0x21c02e8082810f) (w 0x18c04f87e3044e 0xc7407a831b0372 0x194021807f0566 0x592021c063044e)) (q (w 0x119c22a405d80c6 0x1c5c98be280ff 0x20e0ee85dd17aa 0x28e1e283910381) (w 0xe4468d84ed0aa9 0xbfc19b83c2814f 0x12641288a9a816f 0x19044e483c50792))) (q (q (w 0xaac1e140db8636 0x103c22040df8746 0xb345708b110636 0x2c040c58590825b) (w 0x29d4464412f873a 0x23ac164809f15be 0x5ae24f831a82cb 0x20020c7c02d13a5)) (q (w 0x6a63ff87fd1752 0x14920e0c1b117b9 0xfac54b422f898a 0x44c0ea831884bf) (w 0xa460ea816a84e3 0x89a155c1db044d 0x152c12742ad9792 0xcde1cf8028849f)))))) (q (q (q (q (q (w 0x2a12203ccf50001 0x189c30344218736 0x11062ec8bda884f 0x7fa222c5dd169d) (w 0x28c06d40af815e 0x36e0ca8aac8147 0x1cfa238c3cf1235 0x176c14043cf879e)) (q (w 0x190407144758456 0x1a7c0278aae8933 0x13b604b8226893f 0xdec027801d0151) (w 0x2abc4e08d331402 0xa1c6f245918772 0x16961bb8b688b43 0x89a022c05d0089))) (q (q (w 0x16ae04080970c3e 0x126a2d9c39f1631 0x5aa24dc391119a 0x22c02245d18372) (w 0x73c113408b835a 0x1a603480448baf 0x22a033c0670089 0x34ac033808b80d2)) (q (w 0x4ac093461f8792 0x233c68c8b43063e 0x1a407c81cf0a6e 0x11461e8c4300ce) (w 0x24442ce89f2824f 0x3464341840f0bbe 0x19045c18c41119e 0x2fda034c069008a)))) (q (q (q (w 0x37c62083c312ce 0x6c40d583a3187a 0x1a206fc04502d6 0x310403388cf0256) (w 0x5ac06f861f063e 0x17745684069808a 0x2c4c35482cd15ba 0x11418f831b035a)) (q (w 0xf0c1c5806681bf 0x30f412d412b8dae 0x1b6404586a900ce 0x21a43f1425b808a) (w 0xe9411380650eda 0x10c0938c130786 0x1141e488eb1826 0x310c06f8066824f))) (q (q (w 0x22c61e81dd00c6 0x2892045c12704b6 0x19045c18635182e 0x37e093825b008a) (w 0x29d4034828d1059 0x1943f180df0086 0x11412d808b044e 0x1bfa034c127050e)) (q (w 0x1a0c13a81651a6e 0x7e43208b83013e 0x1a4022812702d6 0x34dc5ab81e104c6) (w 0x27c341827502ca 0x5ac0fc86411706 0x1a41c88127008a 0x21fc1298a19055e))))) (q (q (q (q (w 0x59469b80671506 0x27c0fc868304ea 0x49c034816b0722 0x1a602286411706) (w 0x19044f08a9b0289 0x27aa045c069008a 0x1a0c18e85370b52 0x1e4c16b8a3b13b6)) (q (w 0x1740d681d50dca 0x1db206fc04500d2 0x25fc043818b1bbe 0xacc03e87e3024f) (w 0x6e406f89e10116 0x89c0328833008a 0x1f61138b3b00d2 0x1c9c395818b0145))) (q (q (w 0x4bc0218a75105a 0xacc3f18ddf0eda 0x20cc022831b02d6 0x1f4034822700ca) (w 0x1f8c09380108117 0x2e0c15982d30596 0x89c03288330c82 0x353c02281b900d2)) (q (w 0x22c0eb81e10f26 0x1f6113806500fa 0x22e03e80631885 0xbec55c83ad0cad) (w 0x31440348a3901f2 0x5ac18d807d00c6 0x2f041e140df808a 0x2e0c63e808b177a)))) (q (q (q (w 0x37c096816b0c82 0x11403e806318a2 0xc6c18f80dd0a26 0x22b468086ea8117) (w 0x19c38289db0f26 0x73c0348045025a 0x314429b808b03b6 0x302206fc07d00c6)) (q (w 0x314406f86e5016e 0x1a4045807d00c6 0x1f40318c43008a 0x1eb455283de80fb) (w 0x3fc3a9408b8a52 0x11451c89f50306 0x205205bc81d00d2 0x19c1e481cf0312))) (q (q (w 0x1c1405b812d0ac6 0x1144278aa50ee6 0x89c03e800d000e 0x1b9205bc06900ca) (w 0xc7418f82fb1182 0x1c1425d81150cb2 0x2a943b58529184e 0x11405b86af104a)) (q (w 0x118c03e800d000e 0x1a41ed8065044e 0x6ec02240b78112 0x1ce41ed84630e66) (w 0x1941138c4300d2 0x2de02e80b707b6 0x21a06fc0f51521 0x21e0dc822700ca))))))) (q (q (q (q (q (q (w 0x49e02280b702d6 0x32f40e78cc100cd 0x11405b816b024e 0x1a0c57d85de816f) (w 0x1a40f281ad0dca 0x27c0b5807d000e 0xaa4095409f808a 0x1140b5809f039e)) (q (w 0x102c270409f816e 0x4cc32d8047017e 0x28e4033862900e6 0x1a460481cf05fe) (w 0x1f404c809f000e 0xaa41e4818d0786 0xeba023c0b7008a 0x11c253827d043e))) (q (q (w 0x2641e183c90316 0x2dc03e80690552 0x3d421e4047813e 0x1f8c022831f0146) (w 0x6ac11889cc80cf 0x19c0f289d7035a 0x27c023822700ca 0x1f40038069016e)) (q (w 0x1140b58066808f 0x10e0218a7480cf 0x11c143823305fa 0x1944198067008a) (w 0x10a039c069044e 0x217417e83c3094e 0x194419806700e6 0x1140238069044e)))) (q (q (q (w 0x15bc62185328087 0x2efc54d8ab915ba 0x15ac2ee88b70542 0xc6c18f804300c6) (w 0x3402286411706 0x21a021c04700fa 0x18e023804303ba 0x176023805d14e9)) (q (w 0x50c28585f305d5 0x226c6b1895f0cd2 0x218441683791226 0x18c526876d00ba) (w 0x19045c183050fc6 0x1f40068007008a 0x89c032883303ae 0x1a4023804303ba))) (q (q (w 0x7740b78226808b 0x10c0eb812b050e 0xa02021c045008e 0x624211404599e2) (w 0x11141008b54808f 0x18e110821880bb 0x1a04495821f0509 0x24006809c80cb)) (q (w 0x19e572874c801b 0x2c92034c2e70151 0x1f12039c83110de 0x25741e1407d870e) (w 0x9543b040878cf6 0xc8c553409f85c6 0x2de19585c88147 0x300205fc2a308d5))))) (q (q (q (q (w 0x1fc2093c2a70d02 0x4ae47787650706 0x16da096c62f1831 0x144a097c5af049e) (w 0x1f4a099c99110fa 0x10c01a4143821a 0x14641d540cd819a 0x5be08680cc82cb)) (q (w 0x224a0eac62b183d 0xf344ab41e18ae2 0x86622881e5885a 0x12d425983eb0285) (w 0x8c6116830a843f 0x1494294845f1b05 0x2cdc122868c8467 0xeec1dc81f10cda))) (q (q (w 0x98e2018d8284b7 0xd4402a823b01b5 0xff4121427586a6 0xa3626280cc8487) (w 0xf604d803d0f61 0xabe3fe8b0d1005 0xbae1f5852d1361 0x1a0404080971519)) (q (w 0x4344d2872085fb 0x74c5d3430b82fe 0x204624822686f3 0xe1e3408183175a) (w 0x1d9a1d1c2930bd9 0xcc419e87630086 0xeb64e588308757 0x1a044a58c7b16fd)))) (q (q (q (w 0x10c3228802875f 0xff63bc87ef0282 0x1f64205c9c10199 0x1de43f7814107fa) (w 0x14a42618b5887fb 0xeac39d443d8a4e 0x83c04888b28757 0x83e0838d408123)) (q (w 0x111621584330b29 0x129e3f5852d0fd1 0x21ea270cbf90fa9 0x2f6422b450b8422) (w 0x16a62ec8bd68b3b 0x2bba2d7c0810301 0x116c51845b782ba 0x25dc3ee8b330b6e))) (q (q (w 0x1fcc3fc8aaf0f8e 0x105c22b45b78f12 0x1c9227ec47909fa 0x1d1c000809b0e92) (w 0x4ec2db84fd169a 0xac00a80810b5e 0x16a45ec87fd0fea 0xb63fb802d005e)) (q (w 0x1f1a017c9ff02b9 0x37e557818301be 0x28c402b842b0ef9 0x60c082810b0302) (w 0x1fcc2c680810b3a 0x377227ec54f0f12 0x1f1c5ea82b3021a 0x1e2c24289db0c1e)))))) (q (q (q (q (q (w 0x1ff42ec8535126e 0xb63fa802d09fa 0x2d4227ec38b0a2d 0x189c0ad45178716) (w 0x2d2443983e082b7 0x20b42af8b608b3b 0x213c1c187728b53 0x177e284880c8b6f)) (q (w 0x31a206c40d0fc5 0x187e54a85270bca 0x18a628084cf0a49 0x19165c981df1b29) (w 0xcd419d86490e39 0x148c2f081228677 0x5a41bb87648a47 0x282c17687670d2a))) (q (q (w 0x1dbc63585e10cd2 0x2c6a0b4c1f70eba 0x178633485ed05da 0x171459882e70929) (w 0x35c40b485e10b76 0x192c0fb857d1b06 0x1da43ae876f10ea 0x5a61d585010c26)) (q (w 0xeae0218d970ec5 0x28fc2f087670b8a 0x134c28f8d830676 0x1da43ae876f02d2) (w 0x1d9a0b4c5010c26 0x1d9409583770756 0xeae32e875d0ede 0xc422f0c9930ef1)))) (q (q (q (w 0xba43b189290912 0x9043b386950086 0x14bc5d289611416 0x1934663857f14c2) (w 0x35c446586f90dce 0x1314269851f1b06 0x140428281690bc2 0x184c3b4875d0ede)) (q (w 0x12520b4c76d0ef2 0x331c2bf8b3105d2 0xba62e286130c9a 0xbb41d583470709) (w 0x1b6c36882e90676 0x48c2e285c30dbe 0x1da43ae876f14de 0x133c26986131482))) (q (q (w 0xba60b4876d0ef2 0x5a417485230c95 0x5a63bc86130eda 0x2dda174c4db0b61) (w 0xcee108888710f6 0x1aac21a88b3036d 0xa2c147868d0346 0xcee1088d630676)) (q (w 0xe16399829d0ffd 0x328a090c1211055 0x302c22a43ab877e 0x14e2139c08104e6) (w 0x11d464a80450a2e 0x1052022c22b0bb6 0x2a9c2f983bf8e1e 0x16ec5d185971496))))) (q (q (q (q (w 0xefa20ac371174a 0xc8c2e443bf954e 0x11b46ef850c886b 0xefc37986df057a) (w 0x10d40638431154e 0x17cc11a85ea88eb 0x2e8c2cb8a4b082a 0x10c41b88ba5092e)) (q (w 0x285211ac5bb018e 0xc9c218823507fe 0x125c44a89610bd6 0x16ec0638371174a) (w 0x11462c98450846b 0x1a4422a801b096d 0x11442ff80d108fe 0x1e8c36f83fb0806))) (q (q (w 0x2e9424b88411026 0x8542dd80c706e2 0x18621fdc6ed0fde 0xfec1e98a6b0a5a) (w 0xefc55380c70bce 0xa5c0d187ef0b76 0xf4e420829b0f46 0x25341e984751465)) (q (w 0x8d420a83bf057a 0x125c42088130f46 0x16ec0638371174a 0x1fbc21a87ef10a6) (w 0x5fc0428a80818f 0x297c35243d38306 0x165c2ca819500b2 0x1afc35586b5036e)))) (q (q (q (w 0x15042b9829f0d7a 0x2584519824103ea 0x36d429440598b76 0xccc343429f8bca) (w 0xba46788cc887f7 0x2082174c22b0bb6 0x1dc3eb4415821a 0x2eb203bc7bf0086)) (q (w 0x3194498443581fa 0x173a228c18d078a 0x30d223ac4ff153a 0x20f4408879f0526) (w 0x1de03b88010f7e 0x273c55282430771 0x310c03b42438a12 0x15640538ac48913))) (q (q (w 0x19ea053c0430456 0x2d94177449580da 0xc4015870289b7 0xc62bf8bec8057) (w 0x1f5a0a5c14b105d 0x29440ae4415882a 0x5fc08284af14a6 0x1e7c23189cb13d2)) (q (w 0x20bc410883d1022 0x12ec4e881728a1b 0x3d409880b50166 0x61c417850d0276) (w 0x26c04c86dd01da 0x2040c180b380ee 0x4c634080770502 0xeec04a829708c1)))))))) (q (q (q (q (q (q (w 0x20443cf87ed0696 0x61c1e48801107a 0x1b92291c50d009e 0xe6c1c980c303a6) (w 0xacc42b852306c6 0xc4c18a83270656 0xa0c0dc813b107e 0x2b2c0c1868100ee)) (q (w 0x14340c383c91002 0x245c6ea81728187 0x7a4077813300e2 0x2b2c06187d7128a) (w 0x4ec3408077107e 0x1c609881870a1a 0x7a417c8da50265 0x20fc4a283af063a))) (q (q (w 0x10540c3868100ee 0x4ec03880f50166 0xc52038c7350a1a 0xc8c059c1b90152) (w 0xe1c2c88095040a 0x24343eb810d0306 0x2044093803f0dba 0x1a0403b8903027e)) (q (w 0x1fb422888011042 0xa0a061c50d0282 0x60c04080950166 0xb9409987d7021a) (w 0x240c41080c303d2 0x1ddc0a0813f0fda 0x1dc408873500e2 0x2082038c50d0d02)))) (q (q (q (w 0x2944178af50f86 0x22400c407180e2 0x215c5cf857f176e 0x100c36f869b0cb6) (w 0x204456a85ef0ae2 0xa1c08e8077107a 0x149c29484910976 0x20ba00cc071105e)) (q (w 0x12da00cc01908c6 0x1c62948183089a 0x208461d80a581fe 0x6600c8757105e) (w 0x212a059c4ff127d 0x4343eb81dd0aa2 0x20413f81831042 0x1dc4a582510496))) (q (q (w 0x30e00c882f0d02 0x5f44e584630d71 0x4c6417850d1042 0xfac22781b70b35) (w 0x2ccc37d86ed0812 0xbf404a8851040e 0x1e7c09881830b56 0x1fb441081471022)) (q (w 0x1dc34080191792 0x2162098c50d0186 0x1cd43f68a950296 0x924151880106ca) (w 0x30c09882870542 0x1dc286813b0032 0x20845648a028033 0x1a0c2ee884b146a))))) (q (q (q (q (w 0x13fc29484bb00ee 0x2082061c0190a4e 0x30c2948857098a 0x2e9417883b88187) (w 0x2162098caa71416 0x4fe42880c30376 0xf8c02c808900fd 0x190c2ee8567174a)) (q (w 0x4c409f8857191e 0x15c420181f51b06 0x30c42c8a3312c2 0x20443cf853310a2) (w 0x14a403b8259107a 0x6600c84890a4e 0x6202cc4a915e1 0x77424c401988c6))) (q (q (w 0x362c1dc407783b6 0x64417407f82fe 0x30e06287248033 0x31f407a85130132) (w 0x77438182d316e2 0x9ca09fccf50086 0x91c346414b8ae2 0xd5c54085eb06a2)) (q (w 0x81c2b88651067e 0xcc51e828701c2 0x1e2c172801508e6 0x1fcc3c482e1063e) (w 0x1f742ee81dd0ff2 0x10c09f8cf50566 0x7741658c4082e7 0x5ca0dbccf5027e)))) (q (q (q (w 0x7740db831f161e 0x52c2f74173823a 0x52e392828708ce 0x17ac1a886610bf5) (w 0x14ac1ab8b3304ba 0x3842b782070ae2 0x1e2c00a8033147a 0xb942b58231050e)) (q (w 0xb8418f81ad0362 0x1fcc3c48173036e 0x16342ee81dd0a9e 0x6467a82b30fba) (w 0x1fd45a58043027e 0xa8c0a540338086 0xb2c69b8bcf11da 0x4fc07c8cf50ff6))) (q (q (w 0x8c2070c0430f5e 0x384170819f0362 0x33d42ee81dd01f2 0x4fc019874710fa) (w 0x1ebc2b580430f5e 0x94c47240338086 0x15ac1008d37179e 0x10c3fd8441059a)) (q (w 0x1ebc0198cf503ba 0x15ac3d740338086 0x10c3d7826f0086 0x17740ee8bd481c3) (w 0x1ebc0198533027f 0x38449580070086 0x1ebc01985dd03ba 0xb7423940e18086)))))) (q (q (q (w 0xd7c65c831f189e 0x1fec070821d06b2 0xcc29985dd03ba 0x1ebc67a80430f5e) (w 0xbcc09f40e18086 0x1ebc07080330a66 0x7343d740338086 0x33d2070c0430e4a)) (q (w 0xa8c1538bcf059a 0x38401980430f5e 0xce02187af0ad6 0x2672070c5d902c1) (w 0x146423c84f9082e 0x2b8c1b2413f89ae 0x165c20b820709f2 0x9920a5c5bb133e))) (q (q (w 0x5fa0b0cc610bc6 0xdc44fb4173893e 0x6ee1088d5e836f 0xaf415a82bb0675) (w 0x287c1c441cd8376 0x22439041e9857a 0x8c60448736840b 0x126c28b862f17bd)) (q (w 0xe4460982a50542 0x29e1c880a68497 0x29c29c84e714e9 0xe444ac8be1168e) (w 0xa78496 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,130845172359183),(2,14794586003383372562438),(5,1026919682631073927),(6,9866182799),(7,1026919682631073931),(8,1026919682631073939),(9,1121499123834839191),(11,2028458857761755621914343507148810),(12,1982578),(16,30225580753343826241011726),(20,1139544312092524725),(21,1058448728514551943),(22,1094503914953367616),(23,2028481147634597968372238003585034),(24,2454453844108875539089739043143714),(25,127005874454574),(26,1491030),(28,5354774034573095824041765148688390),(30,435807790716356108556700885127),(33,1581239),(34,623992812678263218750029684878),(35,869290946961055897),(36,1139540460647653546),(37,544999332492271641),(38,1004408282301333551),(44,606662256222175263997708968090),(45,864776898751496253),(46,1040455770481967273),(47,1089987120515678387),(48,111611974123661),(49,589330491578065396123341004968),(50,70730388533078430749868174),(51,83569326612506),(52,282270278373169389826809610246),(53,8929278096048784048332),(54,15906463915),(55,1134992877668802648),(56,53332220239894),(57,9150620994039563845728),(59,8191178623677325320289),(62,9150449853955188408377),(63,292766415130648598),(65,8523413677836462317741),(67,1139531664957341776),(69,1134992878205673552),(72,463903200903553035),(79,1139547611231649965),(80,869294794446397585),(81,123616354697175890575892514),(82,53332220239897),(83,9335151485721534390444),(84,282270278373146871828672757766),(87,1058470169796796589),(88,864774697312247872),(89,9334597487985141751864),(90,7969682573058819367055),(91,563016478237351991),(92,1026921332435419304),(93,15089733920108671377422),(94,1071962826737049773),(95,1058442131310518411),(97,105562780467222),(98,180241),(99,74962034730071763123183671),(102,1523798),(106,1135043456009175137),(107,3691102215),(109,262473513392659557448776220682),(111,8965982413761473413134),(112,1094503917570801798),(113,9150621010532305518689),(115,63475173277808086433841299),(116,1099011914909606109),(120,8486367031561879601216),(121,8781708650907428143278),(124,1089973376687399081),(125,123615100178949695544115210),(139,8929066404873044705419),(140,130307833036971),(143,128653061865561),(144,1035911484024758359),(145,563016481593196636),(146,9150661521487938240609),(147,1004398935513636999),(148,7718191139),(149,1135009371148263485),(150,1139544311152943261),(151,8781708649256550039720),(152,1012672735015357649503190843426),(153,824258249356419210),(154,1179729),(155,9187550532977523703977),(159,5131999322557335861122395032477723),(161,1035927976699158551),(162,9298280542513172734119),(165,8191196626528144023650),(166,12215058479),(168,1094498969231777973),(169,71031291808897980798419078),(173,9335174031210213777612),(174,123314123386405015691821122),(175,1139547059998621724),(176,34760639186070445586989094),(177,68723839295535),(178,76472712416300919709663404),(179,837753100084912186),(180,1116978477884399644),(181,136901748514982),(182,1837523629186359362),(183,12482699287),(184,1139539360128868413),(185,1764733061134334676477710600126470),(199,1094477526070321287),(200,563013182521401386),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,73148646198845036336513074),(219,9187451394952520015931),(221,2535566149850446600698311792255010),(222,136904701452441),(224,9335142475223409205418),(226,1139535513248047272),(228,10846928735012546469894),(229,10847144907794660253702),(230,309517352276665844811805614114),(234,1121529913650462901),(236,2434136767347830231678982132613144),(240,128104312660038),(241,9335174031210750664882),(242,262473514905463728072156577862),(243,1035927981128999046),(244,67103500078485134052352042),(253,68726658179120),(255,1062978719843836079),(258,100065222246415),(261,2170465435547780508135207559380998),(263,391845606865551379),(265,1071985917487882413),(267,10994520702001000833034),(268,32040223987483365243158598),(269,1040455773703159942),(271,1035927975759634514),(273,76171514118675878886400139),(274,56630755123222),(275,1425454),(279,66526963794007),(280,136349106503695),(281,15053106169082507100226),(282,170161124050871441018041038352705722384418),(283,589330187723269991831885373575),(289,20771215915279992976898767254022496282),(293,1139544309341053103),(294,9150404794861318774800),(295,130304208887976),(301,117270416639048001968898082),(303,116005389664343),(304,544998784011919398),(305,1010196854862999930253693624386),(308,6510313549),(312,824256599686324359),(314,2150183024130998385228195511517224),(315,517972787932512298),(324,1040455773703159951),(326,102262702350425),(328,1121499123834757255),(330,1139539912099848367),(335,2535600814892773415135042660007970),(341,100616522227758),(342,8781496958631841996846),(343,9150620994032718315568),(353,11289668611578937106450),(354,11289920813158069854226),(355,1058457524204880006),(364,6980149345),(365,837769598330101906),(367,1089971177462849682),(369,1139547611231649980),(372,1135036313881764015),(373,544998784011919447),(375,1058448728716075162),(382,122607359049743),(385,6936818045462168944774),(387,1139547610627408053),(389,100065222516762),(391,8965959893570219761815),(400,824256600088977543),(406,136903693828144),(407,11878801468),(409,35738087759897),(411,1139544312092565685),(416,133602945179798),(417,9298275991628773335127),(441,14351864157160289263626),(442,8275485592711739674375548742156298),(444,9150625516333640835241),(450,1053947875585507377),(451,128108071297046),(452,517946396431958042),(454,1135009371148746766),(458,71939498851665591682850984),(465,59378997141551),(469,589328374592853540312483954849),(470,16643981400),(479,20771621605574722358410737808524582946),(487,2332724718724998253256490438705158),(488,1425430),(489,14351864159359312510993),(490,14794739153262386675778),(493,15436218464),(495,702645111263797276),(499,1004403334030155942),(503,100617260572810),(506,563016481593188412),(509,16616688747295327807977961454347427846),(510,136351925371000),(512,8781708621217057087630),(514,1116991675178483801),(515,1040454121751462041),(516,12470512452018630737938),(517,12482699290),(518,1135009367121731631),(520,481917599077490714),(521,1062978719843737770),(526,1486246156249423882),(528,139100771729565),(529,869290946961080477),(531,1139547611231699154),(538,3691372569),(541,1026940026280878283),(542,123314123386403915710349341),(543,136351924822074),(544,1094503917638443174),(545,468430991934283823),(546,58830449418317),(549,8781492448434943303822),(556,30225580753349874091950114),(560,136123914217843328727649065152279419633670),(565,1058442681200550027),(567,10201210904),(568,2028471242300489109506482273075206),(570,999883786181910542),(571,1067475718978773158),(575,1522263958689046546),(576,1522279351851835410),(579,8929278096044354322570),(586,1139531665628430507),(588,8486502173637977514081),(589,9334921798841533825192),(590,1026919682631073959),(592,1103514962096447634),(593,990907377078362251),(594,56631426211878),(595,8634112156672665083962),(598,1139532765072941213),(612,9298230999063343480966),(614,66526292623385),(616,15772401710),(619,1139532765609566362),(620,12684107824),(621,71031291772857638706036870),(623,16617317549041412627748213487919570978),(624,8634112154473641828406),(628,1058448728514699406),(629,1819518574713471015),(630,1425423),(638,1094480824873951386),(645,3948067134974747607087),(649,100615112966278),(651,1094480824873951402),(653,1139536064882999453),(654,824242854582894678),(656,307045703955139225257006268482),(663,194620672491619),(664,194621209395299),(665,16242262243),(667,15705358563),(668,16242229475),(669,16040878255),(681,1094503917571096746),(682,139102986346675),(684,1058470170803527855),(687,1053968764360220768),(689,8486371567602402451558),(690,1044962122311065775),(693,127005875372207),(701,544992186337779753),(704,13282196222757367775272),(708,128108541313192),(709,9150657044280012767398),(711,100609340956698),(712,282276625528906304456585830429),(718,8966176092744169758924),(719,5608458770086332391440),(720,1071952929722081295),(722,563013732276854829),(723,1071986469458231435),(724,9298212981913974210634),(725,1071985915743019023),(727,1171482),(729,1139544311153041589),(730,1135044011537260713),(731,9298194926832661831741),(736,1121523314097250473),(740,68723839295544),(742,1139539913307725997),(744,136901748514855),(745,70726772624412777812230184),(746,130307833036972),(747,100616656707630),(751,563008783803490333),(769,102815948431382),(782,138546787590233),(783,563003285909807163),(784,13724918087124272185396),(785,1139544311555612853),(786,13724936103172250435636),(788,68727597703253),(790,8191047976401876213782),(795,100615851303046),(796,247605539200129040543652315146),(797,76473708765685620539818156),(798,563008782662639663),(799,1135043461982617780),(802,9150657044280012824711),(803,16617317561422626556905373725637033990),(810,16711983320),(815,1121521666105114777),(821,1134992874514653270),(825,56630755123255),(834,14351864145614343323654),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(844,2028404386284037923462673126735878),(847,163425615864559321056148537350),(848,819734303528910902),(849,2028374673607142817089751238328326),(851,689133216292995161),(854,8228094636420488282251),(855,56630687440910),(861,3350827),(864,282280554095039643588122443794),(866,5838921745),(867,3350835),(868,2434136759790973803798492227059736),(870,76472970648196653763477643),(871,53332220223571),(873,2312442299146564760276648040136722),(874,106115422896285),(877,14942313105852063088706),(879,15052993570294320398402),(880,10201407577),(882,9298280542513172742311),(883,3187027),(887,8670811983992216232071),(888,307039356319737415769300418588),(890,1116972981198831736),(891,1053941280395296874),(897,1058448728514674830),(900,37480390175748646505087004),(902,950361788171845811),(904,139101979648157),(905,4612231017761222754369),(906,1026919683100868776),(911,9335174016363987919017),(928,1121529911972421813),(932,463924093771718670),(943,2454431560583041301546289728946210),(961,819754099772031030),(963,837768498281513018),(967,98967590600790),(969,80273610948704),(976,76473524235187892396441739),(978,9150404801458388541468),(980,1135006073687965820),(981,1777761),(982,1134990677303369817),(984,53199119357155448965939336),(987,102816284008587),(989,139104932905141),(990,112434676557185976996888658),(1007,1071953480082612263),(1008,5369282607),(1071,13429788191944845393964),(1073,6510166086),(1074,85771570872335),(1075,6980165667),(1077,1116971880478679089),(1078,3154460689),(1079,136354877743200),(1080,6899883972134162595865),(1082,66528238952536),(1083,1035907085978312785),(1085,463901001410535466),(1086,100617059246215),(1087,1094478076094898346),(1088,4362534959),(1089,125906296438807),(1090,6752310054181652938822),(1092,66526963753040),(1093,136351924748346),(1095,66524816048183),(1096,1094477525801844870),(1099,563016481123033141),(1101,481918149437308975),(1102,138548129792015),(1103,247617025508219547944967749660),(1104,1135035758622277680),(1105,1139547611231568050),(1106,851266649557827642),(1108,2176963522319282823190),(1109,100616656593031),(1112,16980418780),(1113,463901001343385614),(1114,8781442908839042203787),(1116,1139516820342284448),(1118,139103523545288),(1119,136351656386614),(1121,1116998272918749241),(1125,14315123807345938333762),(1126,16980418748),(1127,139104933011672),(1130,16309330098),(1131,1139516821147631770),(1133,5838856217),(1134,563016481056235612),(1135,8781708627814328426662),(1137,1139547611231699122),(1139,1139547611231748312),(1142,1040432130981970062),(1144,68723839205405),(1145,8781492448434473517195),(1146,66527366266918),(1147,1022423230030520473),(1150,116560246309013),(1151,7563885732483294199948),(1152,6510272526),(1153,8781492448984833335435),(1154,67101065103759409670791218),(1155,1035930179346415643),(1157,2040037),(1158,102816619372691),(1159,9150454359204419666040),(1162,9003105606937009897652),(1167,9297978736459637071932),(1169,91816133935174),(1170,9150639008432972570679),(1171,100616455241779),(1173,71939720181062681064751242),(1174,8670987650767506497709),(1175,463924643527843887),(1178,7121294487350735511648),(1180,66524816007216),(1181,1071952929722843179),(1182,35738087784477),(1184,869298093920854161),(1185,76472675437226785036771473),(1186,8781474434036165386382),(1187,139102986403957),(1188,1094496770007195795),(1189,1071960626908471438),(1192,139102986403949),(1195,262473514573404318147650568258),(1197,8781690634851731644487),(1199,68726658138172),(1200,68726658039856),(1201,7084252354570109820987),(1204,8634112159971199967296),(1205,129207784300683),(1206,1026919682631098536),(1207,71939720181063231424790694),(1208,5838921775),(1209,73450656103665879947215002),(1213,1094477526070542490),(1217,6510280721),(1218,1094498969164882074),(1222,5838684185),(1223,1094498968359362743),(1224,100617461899411),(1225,563016481593032760),(1226,1099011915513651410),(1227,47832715468825),(1229,1139540462862344349),(1231,68726658187338),(1232,106115489833113),(1233,134702725243050),(1234,213009),(1235,3959660566),(1236,385050),(1237,842273747645841542),(1239,59380540907593),(1240,66527366496326),(1241,1121523315976298665),(1243,48384350666807),(1244,106115422724249),(1245,68725986951245),(1246,7248609377),(1247,436896997308817433),(1248,5838921754),(1249,10402586679),(1250,61057026490673648194666635),(1253,794712),(1255,68725987016733),(1258,9664462870),(1261,133605830877331),(1262,138554169466976),(1265,136904701575337),(1266,9298276039463033012434),(1267,1071984270166999240),(1268,794716),(1270,1121529913046130869),(1271,1810529),(1273,9335174031210750705864),(1274,106115020071065),(1276,1121529911972389045),(1277,1139544861848600780),(1278,842269349062525062),(1279,15089828501748159987722),(1280,47832514355250),(1281,56631359103050),(1282,8389460045),(1283,139104530301141),(1285,123617277192009961460531234),(1286,2028456387322249135360833805762570),(1287,8120967255),(1288,12507189738243388162054),(1289,68727597441077),(1291,9187577554025263325362),(1294,8412557571358933221526),(1296,9150625516330956480680),(1300,1139547611231731879),(1301,309517956149306867213540851746),(1303,102262702284858),(1304,56630687957006),(1305,68726658236496),(1306,139104932790485),(1307,76473745623141674552754376),(1308,76171514204267911507796148),(1310,8781474434036232544391),(1311,66528238764073),(1312,68727262240860),(1313,9187451429043353919642),(1314,6980116528),(1315,623996742166823858302160109778),(1316,1071985919098724522),(1317,562985691509047338),(1319,8412557571358597644445),(1320,6241755206),(1321,123615616849935886723506194),(1322,12470512452569527910470),(1323,15089828501748160110606),(1324,1103484725191131290),(1325,134702725243034),(1329,8412584596254762442891),(1330,76473708738656327737770163),(1331,1237018),(1332,20605488368702659740253697723727413314),(1333,58830449516621),(1335,563016481593065532),(1336,563016481593188444),(1337,15089733908562725429254),(1340,1058466872805515403),(1343,139104597278893),(1344,14351864159359312551942),(1345,1139516821147566234),(1347,1089975025887764626),(1348,8929066404872709161106),(1349,3959660558),(1351,1089993170380030154),(1352,133603213631638),(1354,68723839295536),(1356,463901001410535438),(1362,68725986951197),(1363,15089887047994768236578),(1364,125359158263965),(1367,5838921742),(1369,16712106073),(1370,2434141716387387666637115038695458),(1371,63227757641747),(1372,1121515066753458342),(1373,136904701575369),(1374,9335124487215729164461),(1375,1139547609687875765),(1376,15369650290),(1377,1103507265045233832),(1378,8929070911221921120426),(1383,284758249370278387237243076642),(1385,115459056443467),(1386,6510190640),(1387,1269782),(1388,1139540462862180509),(1389,1139539913106366621),(1392,136905506881717),(1394,3691200537),(1395,130307027779789),(1396,127005875183751),(1397,68726658236513),(1398,128101494120545),(1399,56630755123282),(1401,297140974714950986839901093940),(1406,1121529913046376658),(1407,1094477525197996179),(1409,481939041164943371),(1410,11677655095),(1411,170157800778008366903696169689291595825158),(1412,9335151509913206218925),(1413,544988887131889720),(1416,136905507012789),(1417,139104932790453),(1418,297137347494716231541116469282),(1427,2150183023526277184971203076702218),(1430,8781492448434943303819),(1431,1425563),(1433,15089733922307694616582),(1434,563000534983188533),(1436,117269494144196338226946082),(1438,102816485294234),(1439,842273747377504394),(1440,106115422830749),(1442,9298023770806375309376),(1449,1121529913046163637),(1450,1040428282691272873),(1451,103366643761299),(1452,123314123386407213708361757),(1455,47832715681821),(1457,9298023808193931911324),(1458,98416425255046),(1459,8966135548799832473746),(1462,9298276039463032750258),(1463,68723839295505),(1464,127005875363990),(1465,6567734513308464062525),(1466,8781438389294415822982),(1468,138554371711148),(1470,12281454639),(1471,71939498793112199188775054),(1472,517946396431925270),(1473,1876088),(1474,136905574121561),(1475,4362567697),(1476,517946396499173414),(1477,864793393506287672),(1482,563016481593163832),(1483,8121000024),(1484,163425616307353245215308726278),(1485,1004403334030155945),(1488,1035927976296177703),(1490,68727262240828),(1491,9150625516333640835238),(1493,9335174031210079281335),(1494,385046),(1496,4362567727),(1497,837755299846488091),(1498,48384350765111),(1500,100062806736950),(1503,68915892971992665942253714),(1505,133604757184693),(1506,71939498793112749145948328),(1509,8781492448984833540251),(1511,864790096045736000),(1513,102816283992218),(1514,1071983720075149446),(1516,126456722677824),(1520,1139544861848338604),(1521,71937949244090909535092874),(1522,9335124487216131694765),(1523,1139539913509036205),(1524,8781492448434943377550),(1527,1053964372689502346),(1528,8780897904556331155471),(1529,7181254691),(1530,702645110592208913),(1531,1139547611231781052),(1533,106115422920864),(1534,1139513522210095274),(1537,6494042137350181625991),(1538,788223404620783751),(1539,136903694819497),(1540,136905574105255),(1542,869297544165040273),(1543,66527702081584),(1544,139100771664029),(1545,139101174456496),(1546,14026547288),(1549,19949415999091713996111887),(1550,1121523863920238758),(1553,517972787932479526),(1554,53332153016375),(1556,136349643120727),(1558,106114617516192),(1559,134704335896755),(1561,16644243545),(1566,139101174358189),(1567,1071953480082833547),(1569,15772401839),(1570,53332153016342),(1571,3959660561),(1572,1071984816164249742),(1573,14831853648),(1574,15570501721),(1576,15503966383),(1579,120959836307539),(1580,1103511113872875695),(1584,517972787999858726),(1585,14564303000),(1586,106114214731921),(1588,1134986279256858705),(1589,702640713217220636),(1591,57181517570086),(1593,6493974569610130817105),(1596,1135033558256771143),(1598,12282093703),(1601,1121530459916198038),(1605,1121523862846480534),(1606,9298230999068712468650),(1608,1117021365884239977),(1610,71939498851661743459262606),(1612,1116991675178483832),(1614,2029367053930761338907),(1622,57179973885999),(1625,1135043461781430389),(1627,124806650757288),(1628,8412557571359201657000),(1630,106115422871725),(1633,53328126001163),(1634,106115489980585),(1635,66528238952504),(1637,15089733908563463725062),(1638,999920077112828061),(1642,20771215915288153484462613428554760226),(1643,102816619511955),(1644,133603213631623),(1646,8412557571358731853959),(1654,76473708765685620539818161),(1657,122059884806219),(1658,127005875388591),(1660,8781690634856765399174),(1663,8671010152272834715817),(1664,8389402653),(1666,20771641892936387919147812837428363298),(1667,517946396499173398),(1670,810742502202212376),(1671,100617059377302),(1674,100617462005907),(1676,139104933011688),(1679,12215058455),(1680,8633913996085943459883),(1681,98967590600800),(1682,102264782405655),(1683,105559626350606),(1684,1035926881885814886),(1686,130305751867434),(1688,105561237151808),(1689,47832514355238),(1690,136123914136696357036982884273683326713862),(1691,1026919682966642856),(1693,1139544311555645621),(1695,35738154885145),(1698,90068884541281916531621932),(1701,134702725259445),(1706,6442901527),(1709,4243233079294842822703),(1716,8744797145060078903469),(1717,8781442908838773768327),(1724,2434178864865468816027776591470626),(1729,123315045737123898500644930),(1730,9298230999068712468523),(1731,8120967241),(1732,837770148085809267),(1735,846779546430816403),(1738,74962182506741865060286606),(1751,112434676557185976996626482),(1761,1237006),(1762,270248417060904986),(1767,68726658187306),(1769,6979854353),(1772,168799994745461830155495944966730982686754),(1775,68723436568605),(1784,792729753094307879),(1785,9335174031210683621558),(1786,20771215915288153484462606280588328994),(1788,53199193189111658608508943),(1801,1139531664621674667),(1802,517946946456313885),(1803,481920898216353806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2484400 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec021830b0069 0xe4417d83630552 0xf0c152849b014e 0x8740e040a78722) (w 0x29e021824b014e 0x10c053814d044d 0x92e0538b2e829b 0x10c43689710e41)) (q (w 0x92c5418207044e 0x29c0a683c5031a 0x53602180350722 0x62125c54d1585) (w 0x1a641a8425d8c1e 0x14ac2fb825c84cb 0x11e425a426f88f2 0xad6086803484e7))) (q (q (w 0x1aba165c8a30031 0x312432d42dd8112 0x2046e18b7085c3 0xcee086882285e7) (w 0x2efc39b8b871005 0x2bfc142827f0132 0x2cf41b2836906ce 0xcec062433f9086)) (q (w 0x7e448187370fb2 0xcfc4bd800703ce 0x279423c84b8867f 0x1d6402086a686af) (w 0x2e1c4df8737096e 0x1e8447e88031062 0x26141ab8c111506 0x208c08d810d07d6)))) (q (q (q (w 0xd9c57f884d1086 0xd941b4897b0fb2 0xcfc29d8681000e 0xcfe6fc81828237) (w 0xa1c13e809b10d5 0xa1c19d833e86af 0xacc3ec83690776 0x200c4bd836506ce)) (q (w 0x20c409a8aa48677 0x243c3bc885b180a 0xd9419d838f0722 0x46e1b3811b1122) (w 0x200c0ed835709b1 0x2408d8a870086 0x2d5c37a433b86ca 0x2d404e433f8676))) (q (q (w 0x6e425d8c33050a 0xfac0868c23096e 0x214c5f786811046 0x2d9408d8019109a) (w 0xb4c3ec80d901ca 0x208a05ac33b0dea 0x13a4040845707d6 0x7fc20b82551932)) (q (w 0x14e442680b50ab2 0xcec37a82cf0236 0xcbc61f40b5867e 0x1b340e78831024a) (w 0x200c1b283691086 0x2b4c4cf40e58086 0x11e4072885b12be 0x25ac429852d0bfe))))) (q (q (q (q (w 0x2d41b2811706d2 0x6442682b30676 0x2d61b3811b0a72 0x176c2748be91931) (w 0x208a072c22b167a 0x9fc0ee87d9155e 0x2d42ed8c9904a2 0x2041158b3d06ca)) (q (w 0x2dc4543411b81ca 0xd9c04e800d0056 0x80422080e506ca 0x2d45aa82a703a6) (w 0x45a015c22b0236 0x804220802b05e6 0x39408d8b5503a6 0x62015c22b016a))) (q (q (w 0xfd43ff40e595fe 0x29cc0c0411b900a 0x116c0ae810b020a 0x1e24293852502fe) (w 0x332a092c7f90fe6 0x116c0ae80df012a 0x5043ee85270a4a 0x1fe43f98789024a)) (q (w 0x332c6228b5881bf 0x2952092c09502fa 0xcc376815d17b2 0x270408287c70d26) (w 0x23c04a812502fe 0x1fe43f98789012e 0x95628385030fea 0x3d43ee8a910f8d)))) (q (q (q (w 0x9540c18a8b155e 0x1d9c06f87f50be2 0x23ca06fc7f70fea 0x1a0405e42558d02) (w 0x1a0464a83c8859f 0xcee15483c885a7 0x2040dc88a90309 0x1a04103828104fe)) (q (w 0xa9c1518b7e830b 0x18c44ca433f8d02 0xc8c13a4357948e 0x27121d7c1f1057a) (w 0x14d40ea44158132 0xb36166801883ab 0x62168c2d10031 0x18bc00c44518c56))) (q (q (w 0x11ce304801888cf 0x62244c6070031 0x183400c449b8c16 0x12a629a8018893f) (w 0x14ca273c8910031 0x180400c45038be2 0x148e30280188a1b 0x6216fc5f105bd)) (q (w 0x120c00c45338c4e 0x121624280188907 0x6216ac2d50031 0x17c429c42d785ae) (w 0x14e64c780188a6b 0x6229dc9850031 0x27e400c455193ca 0x15fe50380188acf)))))) (q (q (q (q (q (w 0x2a3a035c5f100d5 0x2b8400c45938be2 0x17165d580188b87 0x45a2e7cb530031) (w 0x17c437241178be2 0x179647180188bc3 0x32ca2f3cb6d0031 0x336400c45f38be2)) (q (w 0x180643f80188bef 0x18ea302cbf70031 0x17c467646078be2 0x16d62f885b48c13) (w 0x62305cd190031 0x2d9c00c460d8e82 0x18664f980188c1f 0x62313cd3b0031))) (q (q (w 0x233c00c42e385c6 0x188e31180188c57 0x62317c9ed0031 0x17c40a246319be6) (w 0x154e2a98018828b 0x6231dc9490031 0x17c456241e383c6 0x194e48a80188c87)) (q (w 0x28e2014c0290031 0x265400c46618be2 0x19de51480188ce3 0x6207cc5f101f1) (w 0x276c00c467f9522 0x1a3e4b980188d0f 0x121a34dc97b0031 0x109c00c44878be2)))) (q (q (q (w 0x1a964738018884f 0x620a8c1510031 0x110400c430f861e 0x1a9e58880188883) (w 0x62354cbc30031 0x17c40d440e981d2 0x1aae2f88a888353 0x620c7c18f0031)) (q (w 0x17c40e046af91aa 0x1ad657e80188383 0x6204fc09f0031 0x4b400c45b38b66) (w 0x56e0ad8018825b 0x6227ec4fd0031 0x167400c45178a2e 0xb601680188b3b))) (q (q (w 0x17a250c5f10941 0x38400c405f8be2 0xcde19b801881c3 0x621a0c3410031) (w 0xd5c00c40df81be 0x660ea801886af 0x1fda0eac24d0e49 0x61c47f424d881a)) (q (w 0x17c64378dd2881b 0x3e15382a3001d 0x165a35cc5dd1b29 0x356c3e246bd8a5a) (w 0x137a35fc7eb0fd2 0x272c3f144df88da 0x104615e84108da3 0x1f3236bc7ab0f99))))) (q (q (q (q (w 0xacc24d46d99396 0x1b9625480e88dbb 0xba2375c4790911 0x7dc66a46f98952) (w 0x4ec62b43ff87fe 0x1c164618b8a8dff 0x1c1e29384ff010d 0x1a922e3c5c70cd9)) (q (w 0xe7c691466d8b06 0x1a9630886dc873f 0x130c2938a5112ad 0x1f243e78529097a) (w 0x1f342c68463006a 0xd425786d88dbb 0x125c2fc46dd8dba 0x31245bf471d88f6))) (q (q (w 0xbe406c82de8e4f 0x140a06cc36302ea 0xbe65ba8bd5045a 0xd8e3f181670da1) (w 0xca370c6e11ba5 0x167c395404d809a 0x8ac28182888b3f 0xa26340827f0506)) (q (w 0x2c62cf86e10161 0x20122cfc11b1005 0x280a370c12b12c6 0x1cbe0978729882e) (w 0x2b0239ac4ff1161 0x1c360da86af0e1a 0x6d446681651161 0xeec5e741658366)))) (q (q (q (w 0x1ce60d981b5035e 0x1cfe19584c51615 0x16ec09889af1b05 0x20a440587950a7a) (w 0x6d40d78bcf0536 0x176c39747418366 0x2a5411387411076 0x2f3c2a3861f02c6)) (q (w 0x5943d487e71052 0x1cbe0da81b3035e 0x6cc0d78d290f1e 0xa4c39c4741836a) (w 0x17640794739844e 0x292a079c7410a8e 0x1ea43f38bcf1b0a 0x6d40d981af02ca))) (q (q (w 0x1f4415e85470bb2 0x15242a380f30aca 0x14a2079c7410fce 0x1f4411a84df170a) (w 0x14f42a685470aca 0x1d0440587950a92 0x186c28083f51086 0x3cc41d895f174a)) (q (w 0x20a43f38bcf06e2 0x6cc0d781650f52 0x1ea41b88739036a 0x6d40d78bcf02ca) (w 0x34a2079c7e70366 0x226c11385650e5e 0x1c34357878f0566 0x1ea41b885490a8e))))))) (q (q (q (q (q (q (w 0x6d40d78bcf02ca 0x8d607987e70366 0x32342ed8163044d 0x1abc1598a4b040e) (w 0x151c07982351076 0x6bc5e781650f52 0x3ce3f381b3036a 0x2bac14d813104c5)) (q (w 0x14f40fd89cb13d2 0x6bc5e7880b0f2a 0x59641481b3036a 0x1cd411ac9e91051) (w 0x98c0b287a884c7 0x152c2a381ff1076 0x3cc0d981b5035e 0xe8c1ff85ea81e7))) (q (q (w 0x202c3ca853d0cca 0x22045d882931052 0x6cc0da81af179e 0x59611a80f3044e) (w 0x13fc0b2867d108d 0x89c5d88369046a 0x2f3c2a5854d01e6 0x3ce0d981b5035e)) (q (w 0xcc45c141659372 0x5943a888830622 0x14243b886d50566 0x3cc02187d113d2) (w 0x6cc0d782630f52 0x16946fa4165836a 0x17cc46e88970afa 0x202c3ca853d1086)))) (q (q (q (w 0x1f9c4de81fb03ea 0x3cc02181650e1a 0x6bc13187a90b76 0x7fe48581b50366) (w 0x26f211ac7ab0ca9 0x1e5419286491456 0x1ea431487d11016 0x28fc0d781b50366)) (q (w 0x59438682630be6 0x134c23180f30086 0x6be11a88431396 0x20dc0dc85d90ad1) (w 0x17cc0d78cc71712 0x7fc41d82351086 0x151c0b287e70e1a 0x3cc02187d10a92))) (q (q (w 0x1f72079c82904c6 0x187442d41659102 0x1fdc4448802835f 0x1b8409587dc8367) (w 0x6d649d859a8257 0x298a0ffc55505b5 0x3cc1f0423581e6 0xc96079843a84c7)) (q (w 0x421f0c0f31179 0x3cc005401181e6 0xffe0798a368017 0x197a21dc0f31551) (w 0x3cc28d44df81e6 0x14f607987148a37 0x2f122a3c0f3177d 0x3cc65c454981e6))))) (q (q (q (q (w 0x15360798cdc8a97 0x25b22b2c0f30c31 0x3cc05c456981e6 0x15f607986cc8173) (w 0x2dfa2f9c0f30d1d 0x3cc527461981e6 0x18760798d368c37 0x12721cac0f30729)) (q (w 0x3cc50e449d81e6 0x56e079815a8c53 0xeaa2cec0f30b39 0x3cc02243ab81e6) (w 0xcfe079833e808b 0xd5a169c0f305a5 0x3cc007435781e6 0x3ce0798726801f))) (q (q (w 0xf241e282a5073d 0xa9449a439f987a 0x108e21183c9078a 0xe2c3538e150fc5) (w 0x1db42f58d230ae2 0xa1c15282a106d2 0x27741e483c50846 0x19261cf80430f9a)) (q (w 0x17aa32ac4230ed9 0xa1c6e78c0f0062 0x16945d283c10692 0x11cc2f3861105fe) (w 0x270401a4031912e 0x165c1a780430cbf 0x209c3c880310a56 0x27743e688331062)))) (q (q (q (w 0x10c324839f0fc6 0x4d44b04031905a 0x1a3e14382a90ccb 0x14da353c39f1066) (w 0x179c691820716aa 0xda41ce83a106a2 0x377c3b686a70782 0xe7c3f188330062)) (q (w 0xf02018c82d0c92 0x377c32a43518d1e 0x20cc3f180310566 0x14ac2c54031873e) (w 0x1774103826d0b2e 0x303c691882b0a2e 0x20c414382a50542 0xe7c4ee80310792))) (q (q (w 0xd42018c82d0c92 0x20cc01883f506d2 0x20b43248831073e 0x1f346aa81828063) (w 0x644242849e84db 0x35ac103835913fa 0x184413680810502 0xda41d58833174a)) (q (w 0x20b401883c31826 0x9b6021882b0a6e 0xa1c154814d1141 0x26cc418426d84da) (w 0xf0c1b483ab07ea 0x9b4018882d0a06 0x74c69142a19066 0x4ec04084fd0506)))))) (q (q (q (q (q (w 0x2f401a89c1155e 0x10c3e6826d0542 0x29c419882d0d1e 0x1db40c589d4814f) (w 0xd4086817f0282 0x9b63f180430f9a 0x235a053c031014e 0x11e441985ff0566)) (q (w 0x45c2af8bef0296 0x1774018826d0d02 0x12044168043014e 0x25409d80050dd2) (w 0x5fc24580d1011e 0xfac11284b90306 0x17744158035021a 0x1e4402187cd014e))) (q (q (w 0x284424040319012 0x89425c848b01a2 0x5fc027809507d6 0x125c6bc40a78306) (w 0x2e944af83b90776 0x9b625d862a81a3 0x6c4150c54d02d5 0x26341a58a0086a3)) (q (w 0x2c9a1cfc3291a7e 0x218c404423d847a 0x162a1d5c3cd0796 0x189c5f2805d093a) (w 0x177437c822b0c62 0x14441ff405d8952 0xef42d081828797 0x54c0ab819a879b)))) (q (q (q (w 0x1fda0a9c1db12d6 0x15a21ffc833029a 0x37a148c3510522 0x3ca1a8c12b0772) (w 0xa0c12484410032 0x3ea220c681050a 0xcfa07dc3ab01ee 0x127e04082fd167a)) (q (w 0x166a1c9c3931b1d 0x300a27ec58d12d2 0x2dd427645118546 0x77c29a44ed8102) (w 0x176c3818b750ab2 0xb7e2aa82de83bf 0x13a45f48b3d0c31 0x18a274c5db0456))) (q (q (w 0x13c03440638356 0x270455783151a66 0x1a0446f40698756 0x4de25481368a2f) (w 0x1f8a170c08105c1 0x1fdc395883316de 0x75c60e856c8a9b 0x192a0ebc5850d02)) (q (w 0x15e62bc855707f2 0x19c22c5c39906c9 0xcb21abc35708ce 0xa1c151832d826a) (w 0x1ec22cbc68100c6 0x241c0f38187004e 0x1cc45f4833f00ca 0x29c06280810276))))) (q (q (q (q (w 0x1a04086818302fe 0x12ec2e18001006a 0x1e5a013c3ab0356 0x12960c98199094a) (w 0x1f543ed8aed0cb5 0x12ec25280270b43 0x12ec0008597006a 0x196a013c4bb0c56)) (q (w 0x1a04557808101e6 0xd42d080f38b86 0x29a2cbc62b0002 0xd43c087d30dba) (w 0x3cc01a45a18756 0x401385970b42 0x2aec13140278976 0x486090881c81e7))) (q (q (w 0x1cac3b68c470fc5 0x227428488648b2f 0x3d418e82048b43 0x269c54582b31382) (w 0x31a43918ddf0282 0x14a2313cc6b08ca 0x1d740c08149005e 0x1424282876f0eca)) (q (w 0x189c29385a1071a 0xbe1d58597019a 0x1a240f986970075 0x52408580ad0156) (w 0x269406284390192 0x1d7438c86f10112 0x197408e876f0eca 0x12f42618527005e)))) (q (q (q (w 0xeac06685970a52 0x1c6c3968646805f 0x26940858105011e 0xeac0a089a71516) (w 0x5740448a568077 0xec3f287230f0a 0x149c01785070756 0x118c2cb80cd0a52)) (q (w 0x2a2c692402f8b2e 0x3345fa8089018a 0x265c38c403b805e 0xbc01d87170e46) (w 0x63419d403b819a 0xdbc0a0858e8157 0x81c17e8a8a815b 0x5041dd8355050e))) (q (q (w 0x50c01a41f386de 0x196c0fe816a8677 0x112c4a2856883fb 0x20404b8227093e) (w 0xeac506438d8d02 0x127e68a8d888873 0x2704040813b09d1 0x152c5fe4507955e)) (q (w 0x320c00045978016 0x12dc22685288b43 0xfac52885268c4f 0x1acc0ae81cb08b6) (w 0x25431386910d26 0x2eb40bf81830292 0x191e0f786318756 0x1a2a105c3ab0415)))))))) (q (q (q (q (q (q (q (w 0xeac00246498756 0x192e1d58690800b 0x27fa32ac3ab0d25 0xeac53446718756) (w 0x1a3e1d586f08d17 0x1b6a1eac3ab07a9 0xeac46546918756 0x1a9e1d586de8d27)) (q (w 0x1a22342c3ab0d09 0xeac52946898756 0x1b361d58af28d5f 0x227a36dc3ab159d) (w 0xeac59946df8756 0x1bc61d58b988dc3 0x332a37cc3ab0ebd 0xeac682470d8756))) (q (q (w 0x1c5e1d58d348e2b 0xdd238cc3ab1b05 0xeac1b943758756 0x1a661d5869886e7) (w 0x2d62393c3ab1501 0xeac34f472f8756 0x2a61d580a88d3f 0x306a39ac3ab14ad)) (q (w 0xeac29047398756 0x861d580208a43 0x11823a0c3ab160d 0xeac05d44618756) (w 0x5e1d580168177 0x76222cc3ab08b1 0xeac0ae41d98756 0x5b61d5816c82bb)))) (q (q (q (w 0x8ca2c8c3ab0b21 0xeac21e42338756 0xfee1d583fa887b 0x90a14fc3ab053d) (w 0xeac1e942438756 0x7361d581cc87a7 0x33520b9c3ab02e5 0xeac13247518756)) (q (w 0x4961d5812484cb 0x29a0ddc3ab0375 0x1a9418840a78756 0xd1c06643ab8c9e) (w 0x28602180a08d4b 0x1002026c0430099 0x176c03144018bb6 0x8de11b896e80c7))) (q (q (w 0x99a322c5dd0c89 0x1c82133c3bb069a 0x1f1c3e287db16de 0x1fac05b8852869b) (w 0x1d5642a87d50ffe 0x127c2b881b918c1 0x118c419449f8cb6 0x130c25e868e8eaf)) (q (w 0x1d7e293852914a2 0x1d7a3b0c0ff0449 0x201442281f30eae 0xd1c06688330086) (w 0x1d6c3d680a48eaf 0xb32052c347019a 0x101c088861d05f2 0x75c5748b710ad6))))) (q (q (q (q (w 0x434088ed03ba 0xbce00082f30c3b 0x1eda3abcc790ead 0x5ac486819b0446) (w 0x20923b4c00110fa 0x1da43f882f30eae 0x1d5e14b846085e7 0x201403f8459064e)) (q (w 0x1fc43d388450156 0x4340c18095011e 0x189a3b4c8250fb6 0x60c44e87690f5a) (w 0x20943ed810d1066 0x20943ed810d07a2 0x209458287da8c4f 0x1dc6112884e8ed3))) (q (q (w 0x6d23bbc7ad1395 0x2541e781b90832 0x14b46118081011e 0xba442a81830972) (w 0x31e433980270a6a 0x1a043d38845109e 0x6d63ed810d188a 0x1ea432c824b14b1)) (q (w 0x4ec040889d0896 0x278c340817f0306 0x1f6c3b48825021a 0x1da43bb81b50f56) (w 0x6d641988250c4e 0x3fc3b881dd02d5 0x3fc3f883d1104a 0xbcc3ad87ad014a)))) (q (q (q (w 0x2964198825036a 0x2940dac1af1395 0x8fc37840a59066 0xbce528815c847f) (w 0x41c25786278d5e 0x7dc1b58ab4820f 0x19ce2f783bd0776 0x16f42c086910df9)) (q (w 0x7de2f785ed03ee 0x12c18885f50969 0xd4a025c3310202 0x2adc39c4581924e) (w 0x14ac44245f587d6 0xa12348c68705ae 0x25ac116852b1246 0x176c040869109da))) (q (q (w 0x2bbc30886ea89db 0x106c58146eb90ea 0x84c20a82b08dfb 0x1a143464213845a) (w 0x1da665b812e882b 0xeea0b0c1610d79 0x308a121c3830486 0xfac22b47718372)) (q (w 0x8b611685a68eef 0x272c17684031629 0x86a2d3c3bb077a 0x10b4293421b83ba) (w 0x169a216c45b08a6 0x91e2f785ed048e 0x11622f6c1fd0e3d 0x1dea38fc2bd17e2)))))) (q (q (q (q (q (w 0x67c2f3416982d2 0x9f411345e78342 0x1dee34a86a68ef3 0x15b23bec2930041) (w 0x10720fcc1f90402 0x207a100c6490dc6 0x107602187d51382 0x19ec12b84470ba9)) (q (w 0x1dd40c483a502ee 0x1fac20e813b0282 0x14644d3877484af 0x1fac40f810d04ae) (w 0xf5212bc0430faa 0x1b2436583770b8e 0xbb459a4345868a 0x12f425a4345868a))) (q (q (w 0x309440f437788f6 0xc521eac0430faa 0x4741ea834503de 0x95c42a83770766) (w 0x207c08687eb057a 0x1e6c41c80430faa 0xaf4188881f045e 0x10c3ea810d0fd6)) (q (w 0x2ac113411d903e 0x24c1d9c733068b 0x57434986e107a6 0x43441c879b0986) (w 0xf4e02187d5103e 0x14a41fb801f08e1 0x1f541e989c087ab 0xddc1e9c81f0086)))) (q (q (q (w 0x10c3ea810d0fd6 0x215408e8505103e 0xf5425b437784ae 0xddc4e08149176a) (w 0x20e43cd881f021a 0x141402187d50fd6 0x47612b8855023a 0x57425b83f70a51)) (q (w 0x2aba12bc5050e32 0x10c3ea881f023a 0x24c04283b2823b 0x1dd43868aaf010b) (w 0x10c3ea879b1372 0xdde20e811d103e 0xddc292826902b9 0x3621bbc81f1072))) (q (q (w 0x14243ba8189071e 0x107409d837709fe 0x10c08e814d10aa 0x47615283c081b3) (w 0x62408e80470ded 0x4340ba80ef07a2 0x62402187d5103e 0x47627f85090eea)) (q (w 0x1bdc6168b05103d 0x1f5408e83a1073a 0x14243ba81890086 0x1f5440f810d15ae) (w 0x2c143ea411d8086 0x1bda1bbc81f0086 0x6241bb88b9185a 0x47442a80d90b66))))) (q (q (q (q (w 0x50420e437789fe 0x5343f583770eea 0xf4a08ec11d10aa 0x60c29386670866) (w 0x10c3ea810d0fd6 0x184442a84bd023a 0x207c26288530cb2 0x19540ae43778976)) (q (w 0x13c042813d08d2 0x1e6c0c1817f0a4e 0x10c3ea810d1072 0x26e43ba881f023a) (w 0x474292408586ee 0x214c3158084823b 0x12ec06c881f098a 0x1b82042c11f023a))) (q (q (w 0x2144e5411d812a 0x7400f8c22810b 0x15402b859a823f 0x1f3403f87e280ab) (w 0x312c3a6413d8fee 0x16ac229437788de 0x1a0455e85cd082e 0xa1c08c82fc873b)) (q (w 0x1c4456a842d0cf6 0x1d3c39d868f0752 0x41425786ae8233 0x1cd4092817e8743) (w 0xe7408c872f0742 0x1d3c23783770a4e 0x1eb426184bd0e7a 0x313208cc74b0e9a)))) (q (q (q (w 0x301c1314377870e 0x347c1bb4295852a 0x18d408c8d0d0bda 0x1d343d68c330976) (w 0x46625d8c330cb2 0x19c2111c2231355 0x163c38c8149023a 0x10c3a38371036e)) (q (w 0xe763a5873d0e9e 0x341c18a81470c8d 0x1d0c68f82bd1382 0x1d2c39e874f073a) (w 0xece6a58658873b 0xf060eb85e102d5 0x89a1e9c9e90e99 0x180c30d43d5843a))) (q (q (w 0x1c6428f873b0742 0xf0468683d30a12 0x197439e874f0766 0x130c08c839d02ce) (w 0x1d3425d8c330e96 0x1c3422d86a68783 0x343220ec3df0116 0x2fa420e8a4306ee)) (q (w 0x4ec0408095044e 0x347c4e08aaf175a 0xe740b383c10e86 0x1d3c61984bb0d02) (w 0x1d3426184bd0e7a 0x59e08c865d0e96 0x10e41d086e70811 0x141438c851f0d26))))))) (q (q (q (q (q (q (w 0x163c0a48147036e 0x12ec021874706e2 0x130c25e873d0e9e 0x59c08c874b0e9a) (w 0x1a9a1cec7451866 0x254370871904d2 0xe7468f817f0306 0x12f439e874f0e8a)) (q (w 0x4643a5874d0986 0x55412183de84d3 0xe7616a8bd30276 0x1d1c1ce81fd1a19) (w 0x1d3c25d80430b86 0x30cc08c874d0e7a 0xf421cec26902ce 0xe5e0aa83970be6))) (q (q (w 0xe5c1ef850907a5 0x347c25d85c31a1a 0x30cc0b38269073a 0x347c1bb874d0232) (w 0xecc01a4119873a 0x5642be4167819a 0x94c1d182ac84d3 0x149c27f867b0b72)) (q (w 0x1a043d6839908c6 0x59c3c780430fea 0x131c01a80cd03fa 0xab625d8c330232) (w 0x2f4c0ab8159034d 0x3dc3a042238446 0x89c5d680971352 0x19ac28f861b043a)))) (q (q (q (w 0x1974111801513d2 0x59c0fe878f055a 0xd4066878d1032 0x30cc25d84c709aa) (w 0x384c17e40f78232 0x1464691833f0752 0x4820b3c0811626 0xa1c528856b07d6)) (q (w 0x59c0528a95036e 0x89c4ea86550d4e 0x1db40a48147012a 0x7cc0bf8183175a) (w 0x1e4461984bb0fc6 0x1fdc26084cb104e 0x205c08c80ff0086 0x2c409d838c8243))) (q (q (w 0x3fc021817f0306 0x205c09083b30232 0x2c607b84bb1866 0x205c1ff832910e1) (w 0x62c21141678f9a 0x1c7c4ea876d0fee 0x10d40c18141044e 0x1e4434087e300ce)) (q (w 0x7f640b8101104e 0x40418882b302cd 0x1f341ff8329102e 0x290c02d8d3e82cf) (w 0x2fa40188d230fee 0x89c09d80810a0e 0x59c5d680670306 0x2c43e6810103fa))))) (q (q (q (q (w 0x46461984bb0d02 0xdda02dc0f7102e 0x3dc40b805b01fe 0x3dc090405b8232) (w 0x170c0c582d28163 0x1db4395839f0fee 0x5040408089044e 0x3fc0338183175a)) (q (w 0x2c2033c7e3102e 0x12ec03387cd06ee 0x46407f805b1866 0x89a033c0f7102e) (w 0x2eb409d808117d2 0x2c6340817f0306 0x205c08c80ff1a46 0x16c03385c301ee))) (q (q (w 0x3fc1bb84bb1866 0x16e07b88170232 0x9ba033ca5b0cb1 0x70c49783150566) (w 0x2ce059852481ef 0x1fd419e8993104a 0x4060218823102e 0x1e4208cc0711061)) (q (w 0x264c00b80a50166 0x2f62090cb97067a 0x4640278121009a 0x3fc4c68183096e) (w 0x40602d81010086 0x46402580710f99 0x16c08080351a3e 0x4061b683ba8097)))) (q (q (q (w 0x46619e82d510e1 0x2ca090c05b0759 0x2dcc1dc4167867a 0x2944e7876b02aa) (w 0x33416a805b02ce 0x10c3fa833d0096 0x198c1dc41678242 0x62e19e85250c9e)) (q (w 0x292137c7610ff9 0x16c19e818b0166 0x2cc026826e8167 0x10c02d812102ce) (w 0x90404a83fa8167 0xee40c1817f03ea 0x48619e8651077a 0x1f8a0b3c5190ed9))) (q (q (w 0x16c07f81190242 0x205c41387910096 0x10c05987f71062 0x46613983aa8167) (w 0x347c01a805b00e1 0xcc408c41218166 0x347c09087cd1062 0x2cc01a804b00b6)) (q (w 0x2ce02d89ca8097 0x12e02581218e9a 0x205a0c5c0031a65 0x3ac01c41f58166) (w 0xccc34e86970672 0x5c06283e503e6 0x1fdc3f180050d12 0x11ec0388791104e)))))) (q (q (q (q (q (w 0x7c02784b508fa 0x3fc25b817f0306 0x86a01cc05b03ea 0x13a441582a10a06) (w 0x25c11382250162 0x60c038813b0102 0x12c02d803902fe 0x5a01cc1f501fe)) (q (w 0x209c3fb87cd0652 0x60c038804f0f22 0x7d407f803902fe 0xa8408a401780b6) (w 0x78c2428b090cfe 0xb5402585330596 0xf4201cc035019a 0xc7408a8cd7061e))) (q (q (w 0x33416a804b0542 0x17dc11140eb806a 0x334025803901d6 0x3d433f4039806a) (w 0x5c01a80cd0072 0x18bc1668a168073 0x98a075c0b908a2 0x318c32b8483081e)) (q (w 0x34a42e184510ace 0x3ca075c04b01d6 0x107c277859d0d6a 0x4541248a3c81e7) (w 0x2dc42b58cf501ba 0x236c11340dd8d02 0x3aa06ec03901ba 0x3ae07f805b044a)))) (q (q (q (w 0x45611280711055 0x12c02d80eb03ae 0x3ae00b803901fe 0x3fc02d80dd0229) (w 0x4f206ec0eb0072 0x1c43fb87cd0652 0x183469140eb81fe 0x78e25a847900e2)) (q (w 0x1a20fac04b00b6 0x7c2b687cd0372 0x161425b83e300e2 0x16c3408183022a) (w 0x161409b401f8096 0x7c0fa41378d02 0x3ac1a380ff002e 0x5e02d803901ba))) (q (q (w 0x3ac00b80ff0161 0x5e02d803901ba 0x7e1e681b90625 0xe60b581cf0171) (w 0x4dc25480f3025d 0x78464540dd8d02 0x2954373869281d7 0x14a4528850108be)) (q (w 0xf844a340f38a4a 0x16142c185fb038a 0x6e42b7856d0a56 0x1b641f182bd062a) (w 0x1a040a684b706c6 0x10c01a804b00b6 0x27541548394826f 0x2eb43e6822703fa))))) (q (q (q (q (w 0x1a0409b85b50166 0x5c0218d1f0096 0x100400c849c826f 0x1cac01885c10882) (w 0xf8c0408089044e 0x1f344db8183175a 0xd4025805b0166 0x4dc00b80431a3e)) (q (w 0xd402d81148097 0x5c02580431a3e 0x12e042882c802f 0x1dda00bc0170241) (w 0xf3c047818100ae 0x42c528845f15de 0xfac11285250a52 0x954486851280b7))) (q (q (w 0x21600b81830102 0x2ba418d86ad1355 0xa2414383bb06d2 0xd406687f503ba) (w 0x44417c4089802e 0x2044768ae916e2 0x77400b86810306 0x2cc07a8b708167)) (q (w 0x1e92059c0170002 0x66c0928d330726 0x27a40dc81d3093a 0x45c28186b90c8a) (w 0x1c7c21f850717d2 0x131442087a31006 0x2abc040810d0d02 0x2cc45f89c10276)))) (q (q (q (w 0x48600b80010112 0x230c3fb818b0779 0x48409bcaaf0d02 0x404480b3117e) (w 0x43436c4121802e 0x71605980710317 0x71409bc1370f99 0x404481210166)) (q (w 0x17342d54089802e 0x2043408b130c32 0x1c9c50286928243 0x7163e787810f8a) (w 0x4ac0c3843b02e9 0x7d614382b10776 0xaf415f8d0102e5 0xa0c0dc8315032e))) (q (q (w 0xbfc18081c503ea 0x186432d85710cb2 0x5fc09d80170d02 0xd40c180950102) (w 0xa1c1964173814a 0x2aec0b984010b56 0x60c04086810242 0x192c35941f593c6)) (q (w 0x95c05241cb8396 0x27a404a81210dc2 0x7d43c487f90fba 0xd40c1817f13c6) (w 0x1d8c27f89428243 0x1f1410281f313d2 0x5fc09d8183002e 0xafc3f2841483eb))))))))) (q (q (q (q (q (q (q (q (w 0xc8c1938197057a 0x6e40fa8d33062a 0x2c4c30c823900ca 0x5fc02780810d02) (w 0x7d601a8183012a 0xc5415e8aeb0fd5 0x1942b881b9038a 0x29455d817313ce)) (q (w 0x5fc4f1868103ea 0x25409085030102 0x7b431840658306 0x51c683831503ee) (w 0x1ffc3e387dd057a 0x1943c487f908c6 0xd40bf86410a9e 0x2fa430c40658242))) (q (q (w 0x204032812180ce 0x1a040bf81830276 0x189c4f4406593c6 0x4143e7878108c6) (w 0x130c03284af021a 0x19625d8035097a 0x1f8c22580671a45 0x20438f813b0e56)) (q (w 0x43455789c1018a 0x1fdc3c888270f9a 0xd4000868100ca 0x22425d89e30166) (w 0x1a040904065802e 0x1f8c21484df00cf 0xf9438f85c1079e 0x209c3e683e307da)))) (q (q (q (w 0x20402787f70f22 0x1c425b84b50276 0x4340817f0306 0x2cc01a8089002e) (w 0x2cc01a818b00ca 0xed41d7406580ca 0x12d2059cd070113 0x18a2090c17f0dfe)) (q (w 0xd400b80cd0a3a 0x1e1c0e78d8882e7 0x28f404e87028317 0x62c11581530c52) (w 0x25ac00b86810266 0x1f1436287228317 0x13a400686aa838b 0x714115855909e6))) (q (q (w 0x25ac0b9818b0a6a 0x1f3c02d400d8a6a 0x60c5578143117e 0x131408a418b894a) (w 0xc2c0c5817d0462 0x34057888a8317 0x3629a80170002 0x222442682311461)) (q (w 0x19409a800d0d4a 0x71616e872a801b 0x36032800d07b5 0x28bc3f2878500b5) (w 0x2e020f6c7e90fde 0x7b406641f5821a 0x13cc37784da83ef 0x2bc2ac81530c52))))) (q (q (q (q (w 0x7dc3f1415392d6 0x14d400b800102a6 0x13cc507802a82a7 0x5c00081ed0ab2) (w 0x340a980350a6a 0x141c3e6402b80ca 0x54c01a802b0fc6 0x3403280170002)) (q (w 0xfac52886da801b 0x2134015c9e908c6 0x54e25289cb098a 0x4423b82210825) (w 0x44447a8d0f0372 0x20ac3c9813307d6 0x163443e81531062 0x5c000853512d6))) (q (q (w 0x440a981368023 0x1634032800d0d4a 0x1f4c3628730801b 0x1c8410287488023) (w 0x6fc396863083db 0x7b408681f5018a 0xc2c0a384a50022 0x50c38f8aae837f)) (q (w 0x1a043fe88350fa6 0x2f9c29e41f7894a 0x4cc1f780f90cc2 0x7920fec535002e) (w 0x27a423184bd0986 0x1f943688a0307d6 0x129401541e58fd2 0x79403280cd03ee)))) (q (q (q (w 0x340fe80cd0b1a 0x4032853512d6 0x2cc22c41e5802e 0x209c3f187cd021a) (w 0x7f40f287f70f22 0x342c68259019a 0x14d400b800112d6 0xa5429e40b380ca)) (q (w 0x2afc26f82ef146a 0xba452484f309ca 0x2cc11580af0ab2 0x5c0008681001a) (w 0xc7a006c0650a6a 0x42c34240b38ee2 0x196c0f08ab883cb 0x3d4075831e83fb))) (q (q (w 0x3ae0fe84bb022a 0x56405a41fd87d6 0x268a10dc6f50452 0x196401c87b7033a) (w 0x12ec262821b0026 0x3d40888113022a 0xe600b80010c52 0x44e01a81f70fd1)) (q (w 0x1a040f3809d1255 0x355438f818283cf 0x1e4441387e30f9a 0x20403341f78fee) (w 0x19e0bf81830276 0x1f3c086878100b5 0xc5c0424223821a 0x18a400387b701ea)))))) (q (q (q (q (q (w 0x2cfa042c0cd02e6 0x186c07a866b04d2 0x2140d5821d0162 0x292042c0cd13d2) (w 0xb943dd8aa70e32 0x21344f484630ce6 0x20d43cb87e91a52 0x29441e741738ffa)) (q (w 0x27a41f580950972 0x130c26287a31082 0x8960c1817f009e 0x60c040861903fa) (w 0x7f600b80010d02 0x2e2059c0b310a5 0x3d425780b301d6 0x1314261817303fa))) (q (q (w 0x3e4032800d010a 0x2ce4e580170002 0x15c41d489511379 0x196c27f87730cc2) (w 0x1fa442689e903e6 0x27a205cc1b10ffa 0x12bc075c3a105e6 0x8943d1884108c6)) (q (w 0x6e46374173898a 0x5cc32d8d890ae2 0x19425d84c50172 0x404289cb0362) (w 0x10f2059c0b3002e 0x1dcc23180b10742 0x2e641a87971396 0x5ac32d84af03c1)))) (q (q (q (w 0x425d817300ce 0x2cb459f41e1802e 0x45429480f5026a 0x87430d80b903c2) (w 0x21405980390356 0x19400b80010d02 0x195c17d8d888073 0x20c40dc85710636)) (q (w 0xfac1758c230aae 0x17444184085902e 0x2141f582eb1846 0x205c416882b0abe) (w 0xe600680650072 0x1a4a042c2230229 0x2542ab86850a82 0x2adc20d8a310a5a))) (q (q (w 0x280c231802b14a2 0x2ce25289e907d6 0x78625e80b98986 0xd40328113010a) (w 0xe434081f70072 0x19c1c3865a8227 0x130c059833b109a 0x425d84c5097a)) (q (w 0xe401a8113002e 0x19a0fbc9cb00ca 0x1a040868aaf05c2 0x7f64db84bb00cf) (w 0x417583eb1062 0x20b40898035002e 0x1f34032882b001a 0x1722006c03903ee))))) (q (q (q (q (w 0x9aa01cca950112 0x1b62032c1950326 0x2ac0174089917e 0x7de00680170227) (w 0x88e005849d17a9 0x11c0c488f7185a 0x89600b868113ea 0x13cc0ac85af03bd)) (q (w 0xe2c59e8b570276 0x8ac05e8cff196e 0x8940fb814d05d2 0x3205ec00d0d02) (w 0xa1c33241df997a 0xe2c5fd83c3031a 0x88a120c00d002e 0x16d41bc42238d02))) (q (q (w 0x77c05282410446 0x140c11281f7029a 0x3400b803101b2 0x2f600b8001017a) (w 0x15243c382a9037d 0x11c0c48c2d1a46 0xd434081f713ea 0x405e800d0086)) (q (w 0x19c20241bf802e 0x272c25d81df0f06 0x3641208043006a 0x429a82e90062) (w 0x6fc0a680a5002e 0x1d8a06cc00d017a 0x62c55280671372 0x12ec06c8c65026a)))) (q (q (q (w 0x29417480311396 0x5c00081bf029a 0x14d40068043006a 0xb3418d400d817a) (w 0x2b6205ec00d03ba 0x131429040d99ad2 0x119c37280288317 0x6fe006812d074e)) (q (w 0x1f6200fc681003d 0x77e3e987cf0a42 0x1c4428d84df0cd9 0x7de0068017013e) (w 0x20b4120c37101a1 0x1e4441382499066 0x14a212bc7f704ab 0x19140ce4263826a))) (q (q (w 0x25ac27784850aa6 0x400684a906ae 0x7cc3d24269802e 0x3406f83b900fa) (w 0x9aa137c12b04d7 0xa4137426b86d2 0x2f4006826904d6 0x2702014c0170002)) (q (w 0x9ae2b88bb91766 0x67c03a8c150891 0x11cc07484ef090a 0x25bc11b85610912) (w 0x159409583bb050e 0x137c32b826b0b72 0x170c22884bb09ba 0x6c405e80290032))))))) (q (q (q (q (q (q (w 0xbc06680010d02 0xa600680df002e 0x288465b82a307cd 0x32dc111407583ba) (w 0x22439f83fc81d3 0x776066800d01be 0x5c017800100ea 0x145426f42378052)) (q (w 0x3400b862b013e 0x9ae6808762813f 0x65c054876f08c1 0xc18a8d01012a) (w 0x43455789c1009e 0xeec066800d0d02 0xd441358323064e 0x15ac04f812b014a))) (q (q (w 0x3a411c82a3046e 0x5c01780010052 0x25ba014c00d01be 0x74c153812701c2) (w 0x400686810356 0x7cc06f404f802e 0xa43b687e3001a 0xa600b802f009e)) (q (w 0x1a8204fc5190259 0x13140384237917e 0x434557823104df 0x1b3211bc0cd046e) (w 0x2e9426284bd0a0a 0xd2c4e589e9188a 0x2704699831500fa 0xa1c4b781b9021a)))) (q (q (q (w 0x34340875503f6 0x22405280170002 0x6c413481bf019a 0x5c00080bd05ca) (w 0x13c435441b18052 0x61c03d840d02f6 0x137426f843b04c6 0x3bc0d885c30976)) (q (w 0x1ee00680170052 0x1f3408688c30279 0x5c00080bd00f6 0xefc2f540bd819a) (w 0x6fc4ee8571014a 0x190400c84510cae 0x1e4441387e3017a 0x34172807b0fee))) (q (q (w 0x16431f40198052 0x2f9c2d884f309ca 0x8840418653125a 0x3434084a9025e) (w 0x16607480170002 0x5c000851901b1 0x1fbc5b7873680f7 0x1ec05280bd9112)) (q (w 0x40268075026a 0x6407480cd002e 0x2abc04440d98052 0x94c1408081019a) (w 0x14641d4867b049e 0x3be00b80010d02 0x6ca063c73f018d 0x29404480c708c6))))) (q (q (q (q (w 0x3a406680d901de 0x31e014801900b2 0x1bf40a381e50d19 0x284c4d28299018a) (w 0x1cac29580a5152a 0x403a808300f6 0x3a411c80cd002e 0x209c3c887f7105a)) (q (w 0x6402c88310fc6 0x31c09b80c70052 0x18dc2514059819a 0x10ec16b819f0a46) (w 0x6f4041861d080e 0x5c000800d15d2 0x1b345d2838480eb 0x43400f83b50646))) (q (q (w 0x190400b8001065a 0x3409a85270a0a 0x1b14392407b814a 0x12ec25e84c300f6) (w 0x3740668263069a 0xa4006807503ee 0x1ee02c801901d2 0x1e043e282410fa9)) (q (w 0x31ca041c7c70f9e 0x13fc21d85270082 0x252c0bb4041830e 0x2704557813b0102) (w 0xa8c04180410d02 0x33403d818700f2 0x5c00080dd0c82 0x3403a81f7014a)))) (q (q (q (w 0x16400c80e90052 0x190400682568083 0x3740fb80410fc6 0x3400c80e900b2) (w 0x146433a40198052 0x2f454a87e28083 0xf5c2ea8041014a 0x143414381f907e6)) (q (w 0x101c2b580e1026a 0x1a0402688ab19f2 0x74c0d580cd001a 0x10602780170002) (w 0x74c00684a9174d 0x4da026c0170002 0xa40668041046e 0xd32014c019009e))) (q (q (w 0x182c1f184bb136e 0x75c2c285c113c6 0x3400c804f0052 0x6606680170002) (w 0x138c14384d90cf1 0x21f40d0849b08d6 0x2644166862308ce 0xa600b8001001a)) (q (w 0x14f43b484ef04b9 0x1060068681196e 0x684027c2d707dd 0x2f9c20080bf0136) (w 0xbc06f80290082 0xa600b8001001a 0x14640968adb0081 0x9fa014c00d0052)))))) (q (q (q (q (q (w 0x1a04153846b033a 0x1cda02cc0170002 0x1e64448075818a 0x1d609084c500e9) (w 0x1d43c880a71055 0xb1c02c803b0a32 0x22ac0e780f50222 0x400680291a1e)) (q (w 0xa600c80cd002e 0x4099832f08d5 0x13c2f3407b802e 0x10420080bf0136) (w 0xbc06f812b00f6 0x3401480170002 0x12bc118845480f7 0x4d403c85291112))) (q (q (w 0x1e601480cd0a9a 0x18dc212821308d5 0x4340813310fa 0x53c0734083802e) (w 0x179c24282d70222 0x10415180bf007a 0x1ec03c81870106 0x3401480170002)) (q (w 0x15345bc807480f3 0x13241638059045a 0x22ac0e780f50222 0xa403c81ab1a1e) (w 0x33400b80010d02 0x16608686dc8053 0xeec1dc829d03a9 0x3b40bc83690186)))) (q (q (q (w 0x1d427982c700c2 0xa4066801700b2 0xcbc01640618076 0x19ec142827f06d2) (w 0x13bc30785a30b5a 0x18403a800903a2 0x5c000868100b2 0x2b6c0208029019a)) (q (w 0x3401d8519025a 0x1cac02c80c4805b 0xb601480cd005a 0x5c00085cd00c5) (w 0x18e01481dc80c3 0x1f8c3b68b5f0f99 0x18e01480cd00c6 0x1840068041013e))) (q (q (w 0x4e2030c0190052 0x60c04080c1064a 0x4153800d0afe 0xfe00b8187007e) (w 0x3433785a30ca5 0x33402c803e80eb 0x5d424284fb00ea 0x6940a780ed030e)) (q (w 0x49c00682a708d6 0x146400b8001005a 0x18c0148061035a 0xfe053884c805b) (w 0x34030c26f0f46 0x33402c80cd00c7 0x1b8203ac0290032 0xc4c3768355038e))))) (q (q (q (q (w 0xa1c25f8481030a 0xedc08c84b90576 0xdc402c83eb0622 0x20ac41887cd1186) (w 0x1d43fb87910fc6 0x34014802d014a 0x6406680170002 0x1cc438d80a68053)) (q (w 0x64066800d018a 0x13742c48656805b 0x340d685c308a2 0x13c0d34075802e) (w 0x5c43e800d017e 0x1041538b9a809f 0x5c0008075009e 0x1684286896a809f))) (q (q (w 0xc7418f82d70336 0x5c000887d001a 0x1d407a802c80eb 0xb60148019009e) (w 0xa400b80270229 0x33401680590032 0x1640534029801a 0xb401487911056)) (q (w 0xa600c80cd001a 0x640668a0f1099 0x904056875e805b 0x2104401885308c6) (w 0xfac252843f098a 0xa4006802d019a 0x23d2016c9cb0032 0xa8c01e81a70fbe)))) (q (q (q (w 0x348c2f8872b030e 0x1db407a8d0f0682 0x20c405683eb014e 0x1fdc3c887e31056) (w 0x5c0008681005a 0xa429b8687019a 0x1c22016c00d0032 0x87c0798d8708b6)) (q (w 0xfac0f985290a4a 0x1f3c3e288bf0fb2 0x18408681430f8e 0xb400c80cd001a) (w 0xb601680cd026e 0x3c4a288b50c31 0x292007c6810132 0x272c25d82410c56))) (q (q (w 0x20d43fe87e91092 0x3400c80290c82 0x12ec079403d805a 0x19dc2b880a50cb6) (w 0x6e42ae855b0a7e 0xfac05380f5063e 0x3406684a5007a 0x71201ec02d0032)) (q (w 0xf44158793001e 0x34317868710fa 0x14dc06680170002 0x3e01680190052) (w 0x12c44db87cf01e5 0x11e421380a5022a 0x3400b8027043e 0xa40078537019a)))))))) (q (q (q (q (q (q (w 0x29a014c02d0032 0x1e4441587cd1aaa 0x340078029005b 0x1a6a007c019019a) (w 0x6840ce853909e2 0x44433f4019801a 0xb543db83210032 0x6600b8001001a)) (q (w 0xc9c19184631569 0x200c001801f0776 0x22fc26280690f46 0x60c0388c45012a) (w 0x5c000800d0d02 0x3c00c8035068e 0x7c0868088803f 0x3c00c80350a9e))) (q (q (w 0x2bc0a88222803f 0x400684a9009a 0x7c09b4029802e 0x7e0078019006a) (w 0x201ec2050305 0x6401a801700ce 0x13c25d8070809f 0x6401a803d00eb)) (q (w 0x2f4a01ec01f001e 0xa8c04d8bcb09ce 0x1a0410e8b2d0896 0x1e600b8001001a) (w 0x342e189e30f05 0x1e403884bb00f7 0xf403a8019006a 0x7c0078019006a)))) (q (q (q (w 0x1d61d0815c807b 0x814232842d0a52 0x4343c087cf0e42 0x1e436b807a8107) (w 0xd401e810d0106 0xf600f800f0032 0x12ec1f185c103c5 0x355402781fd0162)) (q (w 0x3400f803d0f9a 0x6401a80170002 0x13c424d401f801e 0x341688c59167a) (w 0xf600b80010456 0x1e600780190111 0x1e4086801f00c5 0x4dc0078019006a))) (q (q (w 0x18e0078019006a 0x3400b80271395 0x18c0078019003e 0xd4006801f005a) (w 0x2007c00f0032 0x6600780170226 0x3c00b80ab0001 0x640a68343003f)) (q (w 0xd400b8001044a 0x152200cc00f0086 0x63413483c7125a 0x134014802f0552) (w 0x1a0400c80310952 0x5c0008225001a 0x13c3b14019801e 0xc40378aa50976))))) (q (q (q (q (w 0x4d40a6805d014a 0x89400c80ab0076 0x10c00b8001001a 0x1040f34019801e) (w 0x268461682350016 0xec4fa80470312 0x10c00b80010156 0x29e2005c019001e)) (q (w 0x25ac116852316f2 0x2f2c0e882ef013a 0x10402282a50a2e 0x34340803d0456) (w 0x3c167814d0032 0x2c00f80170002 0xc44dc8342801b 0x40218035001a))) (q (q (w 0x2c0a6801f002e 0x7b40084027801e 0xc403784bb00ce 0x7c01389b9001a) (w 0x400c800b029a 0x3c0218035002e 0x14c432a86fa8003 0x365cb88408017)) (q (w 0x1fc2007c0011885 0x463f7807d1326 0x5e23185a70bdd 0x89a00cc45b1375) (w 0x4341401f801e 0x572014c5d9004f 0x5fc04a86e10032 0x1182017c18300e2)))) (q (q (q (w 0xa5c14d808f012a 0x5a01dc4590306 0x8bc3f140178202 0xa4c00b403d8fde) (w 0x89c3d187ef1062 0x11604b877c8083 0x2a9a023c791104e 0x2942026c72f06f6)) (q (w 0xb62027c43712b6 0xa344e5405d8a82 0x1a9c267823280c7 0x1e9a033c0191b0e) (w 0x102037c1971496 0x106000854f18a2 0x5041b78dc51279 0x1ee0008c5080f3))) (q (q (w 0x89a020c0630081 0x104023807d80f6 0x118c0d980cc8083 0x10602080838fee) (w 0x2660c1811d02fd 0x26408481030ca9 0x21043d180448137 0x1943938b38813b)) (q (w 0x9f204fc18104ce 0x57c27c40a5840e 0x2b6000813b0282 0x4ec0a0813f0ed9) (w 0x37c411340af8002 0x2f604781808163 0x21343d1802b0199 0x1a2a060c58d1062)))))) (q (q (q (q (w 0x332061c4cf09a6 0x30c4f440c782a6 0x30e02e84631396 0x31e020858d018d) (w 0x105c25c817d0eed 0x146426b84f908f2 0xfac09d81410eda 0x117442f40d98002)) (q (w 0x17bc607836d0e02 0x23c00185810d0a 0x5fc0c080f50216 0x2adc47a81b901b2) (w 0x19742ed80cd07d6 0x20ac2b987910b1a 0x5b42f440038fc6 0xda433e8aa70b72))) (q (q (w 0x146430886170c2a 0x1c140398939111e 0x11c11380030f9a 0x20ac2b988270f22) (w 0xe02080c70182 0x21341d681730199 0x292060c04100c6 0x89c2f7859b050e)) (q (w 0x204023844d089e 0x98443781810372 0x20c441580af1362 0x3042af882d0fc6) (w 0x332001c0410006 0xa6c24883350e2a 0x1c4c54a8a6f0772 0x184c43a857306e2)))) (q (q (q (w 0x1e44418882b1066 0xc02080c70fc6 0x2be3638066814b 0x133c37c84450a4d) (w 0x4432683810ea2 0xc14195888f0af6 0x17ec06980af0586 0x184c2fc8a130af2)) (q (w 0x1fac3f887e9094e 0x463f287850fde 0x16ec057c9af0e31 0x2134429895f0262) (w 0xa7a063c8410f46 0x284c33483f50f36 0x17240f880c70c26 0x440da8371152a))) (q (w 0x4605280030082 0x7c4535848d0ef5 0x29bc50985790b4a 0xdc454a85f90772) (w 0x20c441588330c26 0x20b43f18791104e 0xc05280110abe 0x38082)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,1116998273187340353),(2,1805962143481282566),(5,34458297014635613919461382),(6,16643825752),(7,1925295),(9,1121499123834839191),(11,36271538161114813932372002),(12,8389402701),(15,1925166),(16,3689641575109122867214),(19,238),(20,1925351),(21,4243228575145057247266),(22,1035927977504538711),(23,37782621648668900190339094),(24,128655813894240),(25,127005874454574),(26,1491030),(28,309519770349819128640803627054),(29,3689641581156973690902),(30,1116994968343994426),(31,74961886858875548511518742),(32,136354945564858),(33,1581239),(34,54979943850018),(35,6442983471),(36,1139540460647653546),(37,15705055338),(38,2028481148842970336122312218394653),(39,8781690634850993414221),(42,58830448975883),(44,129204830789655),(45,34760417793613067897724962),(46,827489),(47,950359589014364275),(48,9150620951152905871382),(49,12483240033),(50,3154403342),(51,1837537375564890209),(52,34457595853724774448676870),(53,8634076146573854212211),(54,15906463915),(55,1134942844185034787),(56,53332220239894),(57,9150620994039563845728),(58,247617327592114012010758553623),(59,8191178623677325320289),(60,35738087776285),(61,1892527),(62,1892398),(63,292766415130648598),(65,136352328269888),(66,69519949760654596329111639),(67,1139531664957341776),(68,16644489270),(69,1134992878205673552),(72,463903200903553035),(76,224854087581718),(77,1842004686878818314),(78,136347495440431),(79,30225543832836280080777222),(80,106113677844625),(81,123616354697175890575892514),(83,513466988207816726),(84,34456525915544701768908806),(85,106114617385105),(86,9335169505063348953115),(87,123315045773155994524459101),(88,792727002435403815),(89,69517477842902224514744392),(90,74961887160650264221007992),(91,563016478237351991),(92,69517477842902224648986708),(93,1842002486446235662),(94,213003),(95,1058442131310518411),(96,1116998273187340385),(97,558512881361805409),(98,180241),(102,1523798),(104,309521281802273096545872609314),(106,1135043456009175137),(107,3691102215),(108,9334516424841049366555),(109,262473513392659557448776220682),(113,9150621010532305518689),(114,842266599142613106),(117,247617327592114012010355900439),(120,8486367031561879601216),(121,37783138171019262444625990),(123,3800421137985172791318),(124,837770147750289523),(125,1841990940970115082),(131,2028481148843597624510455908417559),(138,126449743486998),(139,6899902034917157068915),(141,76170960576705790703304764),(143,517972787932028935),(145,563016481593196636),(146,247617327739687939308513353743),(148,7718191139),(154,1179729),(159,5131999322557335861122395032477723),(161,1035927976699158551),(162,9298280535912680317043),(165,8191196626528144023650),(166,16980123835),(173,1139547609755123826),(174,15052993577442018517068),(176,4243233078741328805926),(177,68723839295535),(178,864793386929291311),(179,139103052759068),(180,1135043456009134108),(181,136901748514982),(182,224307083640913),(183,12482699287),(184,1139539360128868413),(185,9150103031148444328023),(197,37481165033586331208130647),(199,842273745229897842),(200,563013182521401386),(205,91819019944070),(206,94018043199622),(209,14905419600110310195234),(211,95117554827398),(212,70730646814484620961644594),(215,138555109113945),(219,9187451394952520015931),(221,309517352276634317415055220770),(224,9334894774494520754291),(228,10846928735012546469894),(229,252553672137058329290067755014),(230,37782879916581337575055394),(236,297135835857889432578000748568),(239,614087779435349809390255013942),(240,8486020244494900469847),(244,67103500078485134052352042),(250,517961789863288870),(253,68726658179120),(255,9335043395481851289746),(256,32039338462675541940060166),(261,264949393471234821048244518918),(263,391845606865551379),(267,10994520702001000833034),(268,32040223987483365243158598),(269,74961887160650262610231416),(271,1035927975759634514),(275,1425454),(279,66526963794007),(286,2150183024433192946639856491315210),(287,32945368614000418885812230),(288,309521281802273096545872601122),(289,37782621648656803884671002),(291,297136440615920113027809411106),(292,5111746612330587401303784790908962),(293,134702188298408),(294,1135012671696666671),(298,76170960252442767966871611),(301,117270416639048001968898082),(302,124258908258418),(303,116005389664343),(304,544998784011919398),(305,9664471128),(306,2028389531003566467373077434023942),(309,819740902477799478),(310,139104931954777),(311,66526963752982),(312,824256599686324359),(314,2150183024130998385228195511517224),(315,517972787932512298),(328,9187320822454533054599),(336,1121499123834781831),(341,100616522227758),(343,9150620994032718315568),(346,12214263831),(354,11289920813158069854226),(358,100617462112370),(362,102816619585650),(365,837769598330101906),(366,6912925713),(367,9335043393282626437235),(369,1139547609687883890),(373,544998784011919447),(385,6936818045462168944774),(387,1139547610627408053),(389,100065222516762),(400,824256600088977543),(411,1139539361538678898),(418,106113140924462),(433,12483493946),(441,1751930493898776586),(442,1010191112391569784469671477258),(452,517946396431958042),(464,15089837520495373991959),(470,16643981400),(479,20771621605574722358410737808524582946),(485,9335174026261404680392),(487,2332724718724998253256490438705158),(488,1425430),(490,102815948431406),(506,563016481593188412),(517,12482699290),(520,4243233054552609906714),(528,139100771729565),(531,1139547610090717298),(534,6510190606),(542,15052993577441884241949),(543,136351924822074),(545,468430991934283823),(546,58830449418317),(556,3689641581156973805602),(560,16616668450029234759063359578326515718),(570,999883786181910542),(575,1522263958689046546),(578,14161174642),(579,8634076110285540769907),(586,1139531665628430507),(588,8486502173637977514081),(591,616559428421391601848783036519),(592,1103484175300837491),(594,15435751459),(595,8634112156672665083962),(598,1139532765072941213),(614,66526292623385),(616,15772401710),(619,1139532765609566362),(624,8634112154473641828406),(629,1819518574713471015),(630,4766819395808560233715385533775887),(638,69520318695538267999698986),(645,3948067134974747607087),(648,6457139642003507781767),(649,100615112966278),(656,37481165033586331208130648),(663,194620672491619),(665,139104933027954),(667,15705358563),(668,1017928977057505394),(669,1017935575871864946),(670,98968060395688),(675,7121253958802984001682),(677,842273747646120104),(680,9298276030116244635762),(682,139102986346675),(687,1053968764360220768),(689,8486371567602402451558),(692,98967590625448),(708,128108541313192),(709,1139513521673158810),(711,100609340956698),(712,34457595885251622315941917),(713,999920077784039539),(715,76471457997162163891142791),(719,76171477274730071583096892),(724,9298212981913974210634),(731,9298194926832661831741),(737,136903694655602),(738,9335174021861613166706),(740,68723839295544),(743,1121520564580032626),(745,70726772624412777812230184),(747,100616656707630),(751,563008783803490333),(754,1139547610090455154),(762,284757342085487236225473667087),(768,846779546565165170),(770,1139547610761625714),(771,76473708729631534216478835),(772,76473708729631534216519795),(781,842273747042107549),(783,563003285909807163),(784,13724918087124272185396),(786,13724936103172250435636),(789,139104932790386),(790,8191047976401876213782),(791,1121520564311597170),(792,2028481147029101878752365689094162),(796,247605539200129040543652315146),(797,999920076105867378),(798,563008782662639663),(801,6936818044912748806259),(804,1787947744971800582),(805,1823976541990764550),(810,1841990940500246534),(815,12214263834),(824,1842020078632157194),(827,1139547610358800498),(834,1751918947952836614),(835,124257096065138),(836,1769933346462318598),(838,14315123789751604543522),(839,37480390175749196260900892),(840,6752183951743557361734),(842,15089887040847405711394),(844,247605841542286926641138581510),(847,17530678889124769464139782),(849,2028374673607142817089751238328326),(851,1837523629186318408),(855,15089796978749791723538),(861,3350827),(862,517973337956999210),(863,579425458483194323611368767535),(864,282280554095039643588122443794),(871,53332220223571),(872,12482969658),(873,2312442299146564760276648040136722),(874,106115422896285),(875,14564114486),(876,12214534198),(879,30226687684108831536250908),(880,1842004685469474822),(885,8338473319550704877655),(888,17531121683048928624328710),(899,1139516821214077008),(902,1841990941238583302),(907,16616587303057544092882480982233595910),(908,15053106169082507141192),(910,517967839459205205),(916,111607343226967),(919,15052993577442286829597),(924,2139975450332613459983),(927,544988887064780855),(936,2535548817784198423395765091368994),(939,16616668450029234943530800315422031878),(943,37480390193765244306243612),(955,56630687907854),(956,792727004046802990),(958,450395700019347470),(961,819754099772031030),(963,837768498281513018),(969,80273610948704),(981,1777761),(987,102816284008587),(990,112434676557185976996888658),(1008,5369282607),(1073,6510166086),(1075,6980165667),(1079,136354877743200),(1083,1035907085978312785),(1085,463901001410535466),(1088,4362534959),(1092,66526963753040),(1095,66524816048183),(1101,481918149437308975),(1102,138548129792015),(1106,851266649557827642),(1109,100616656593031),(1113,463901001343385614),(1119,136351656386614),(1121,1116998272918749241),(1144,68723839205405),(1146,66527366266918),(1152,6510272526),(1154,67101065103759409670791218),(1155,1035930179346415643),(1167,9297978736459637071932),(1170,9150639008432972570679),(1175,463924643527843887),(1180,66524816007216),(1184,869298093920854161),(1185,76472675437226785036771473),(1199,68726658138172),(1204,8634112159971199967296),(1217,6510280721),(1229,1139540462862344349),(1234,213009),(1235,3959660566),(1236,385050),(1237,842273747645841542),(1239,59380540907593),(1240,66527366496326),(1246,7248609377),(1248,5838921754),(1249,10402586679),(1253,794712),(1262,138554169466976),(1265,136904701575337),(1268,794716),(1271,1810529),(1277,1139544861848600780),(1278,842269349062525062),(1280,47832514355250),(1281,56631359103050),(1285,123617277192009961460531234),(1304,56630687957006),(1305,68726658236496),(1306,139104932790485),(1312,68727262240860),(1314,6980116528),(1317,562985691509047338),(1320,6241755206),(1330,76473708738656327737770163),(1331,1237018),(1333,58830449516621),(1336,563016481593188444),(1343,139104597278893),(1349,3959660558),(1354,68723839295536),(1356,463901001410535438),(1362,68725986951197),(1367,5838921742),(1369,16712106073),(1371,63227757641747),(1394,3691200537),(1395,130307027779789),(1397,68726658236513),(1399,56630755123282),(1417,139104932790453),(1418,297137347494716231541116469282),(1438,102816485294234),(1439,842273747377504394),(1440,106115422830749),(1442,9298023770806375309376),(1457,9298023808193931911324),(1470,12281454639),(1476,517946396499173414),(1482,563016481593163832),(1488,1035927976296177703),(1494,385046),(1496,4362567727),(1520,1139544861848338604),(1521,71937949244090909535092874),(1527,1053964372689502346),(1529,7181254691),(1534,1139513522210095274),(1538,788223404620783751),(1540,136905574105255),(1542,869297544165040273),(1544,139100771664029),(1545,139101174456496),(1556,136349643120727),(1558,106114617516192),(1559,134704335896755),(1561,16644243545),(1576,15503966383),(1596,1135033558256771143),(1598,12282093703),(1608,1117021365884239977),(1612,1116991675178483832),(1614,2029367053930761338907),(1622,57179973885999),(1633,53328126001163),(1634,106115489980585),(1638,999920077112828061),(1657,122059884806219),(1664,8389402653),(1667,517946396499173398),(1674,100617462005907),(1679,12215058455),(1680,8633913996085943459883),(1683,105559626350606),(1686,130305751867434),(1688,105561237151808),(1689,47832514355238),(1698,90068884541281916531621932),(1731,8120967241),(1751,112434676557185976996626482),(1762,270248417060904986),(1767,68726658187306),(1772,168799994745461830155495944966730982686754),(1803,481920898216353806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2484400 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x166c00d80530c95 0xd2c1a4817f0302 0x68c3878daf0582 0x461b5836d0d2a) (w 0x29622285bd0bd1 0x4ec0a0813f0ecd 0x1fda063c0010fba 0x1482001c0030182)) (q (w 0x1f8c3f787e5087e 0x30600180410fd2 0x1f64069c10d014d 0x334394883081bb) (w 0x2b6426885b015a 0x37e27f825f09ed 0x230c3e6810d00fd 0x403b831e80ff))) (q (q (w 0x27c11381df00ef 0x1a3c24b864f066a 0x13dc23c84b307ee 0x3d40be810d0216) (w 0x3431684ff0862 0x3342628889045e 0x4ec06080ad0282 0x3600080410006)) (q (w 0x33402080d91055 0x1482006c0c1001a 0x27e422884f035e 0x3863bb817d014d) (w 0x2b4006809f1065 0x3600180410182 0x22ac5f182cd1931 0x27e00381db0642)))) (q (q (q (w 0x1164047829b0ead 0x23c00589b0815b 0x1dc415879107d6 0x3d42c689a9044e) (w 0x6040bf81050216 0x176c04f84ec8183 0x2743ac822707d6 0x20407a80c1109a)) (q (w 0x2760bf80ff0302 0xeb40ae84191405 0x214c04786551062 0x27e42087a3109a) (w 0x7240b6829b0bdd 0x1a2447a84bf0d62 0x23c1f586eb0caa 0x25c415886f0f22))) (q (q (w 0x27c0318305104e 0x60400d809d0a6e 0x1040bf80cd020a 0x1f12031c00d0006) (w 0x5bc3ec409d82de 0x1f3c0c587cc813f 0x27c06689c10286 0x104031817f0006)) (q (w 0x37141dc400d801a 0x5432a40638fb2 0x19e000849900ce 0x1fa421f80df0079) (w 0xf600080cd0276 0x1a7c27f838304b5 0x32408584f90d0a 0x384053841700ae))))) (q (q (q (q (w 0xf204fc0010276 0x23c033403d8082 0x4143f187850fca 0xf40bf8181019a) (w 0xf602087ef001a 0x115c21580570401 0xfac0be810b1462 0x20c442687a300c2)) (q (w 0x57202bc1470b1a 0x64577817d0ce2 0x21343d1884100c2 0x14ec2a884791062) (w 0x52409d80570a6e 0x15e000865d019a 0x129405380611055 0x8ec0b18d4480cf))) (q (q (w 0x1adc36182c51496 0x19c0858649000a 0xee419a8a95094a 0x209a060c30506e2) (w 0x8ec11381a300ee 0x1b0c1628a4b1136 0x3d408580050c96 0x7c418284a500ce)) (q (w 0xdc41dc8335152a 0x3340a381490182 0x150c334405780ae 0x10402b40678a8a) (w 0x15e006803d0006 0xb9c11d80670d81 0xd4c1aa81f1020a 0x33454a83b902fe)))) (q (q (q (w 0xc1401e837100ae 0x1ce201ec00d0006 0x15e1888183019e 0x4343f1843f00e1) (w 0x1de01e87c5019a 0x3343d180dd1099 0x3060018041007a 0x11e438c83f70965)) (q (w 0x13fc0be84f70ce2 0x22fc11788890c5a 0x30405b878100fe 0x334033813b0292) (w 0x3401e807706e2 0x32c369407f8002 0xd4c1aa817f066a 0x19c03f80631b8a))) (q (q (w 0xdc454a83b903e2 0xc006803d00ee 0xb340e7853c8007 0x20a006c31d063e) (w 0x19401040038006 0x1bcc216850e8043 0xc9c14d83bc807b 0x1de04a80d680c7)) (q (w 0x33203fc51f036d 0x11411340838172 0x150401040b798a2 0x25c2318293195a) (w 0x1eac3154021844e 0x8603d80208173 0xdc4017817d0b1d 0x3062528835109e)))))) (q (q (q (q (q (w 0x20a02dc15d00b5 0x118c29385290922 0xf5c2c440838fd2 0x3c51a865b00d6) (w 0x12ec27f89010182 0x1ae00089cb13d2 0x118c02e843d0ebd 0x19c02d40cb87d6)) (q (w 0x195406583710032 0x2adc4808095011e 0x3e403540cb87d6 0x32c41a8045044e) (w 0xc04180cd094a 0x574294406b8042 0x572041c0950dc2 0x33e52881050d5e))) (q (q (w 0xfac05380eb1395 0x12943f287e908c6 0xfac06780a681af 0x17425d862b0182) (w 0x240423189cb13d2 0x8406684a501ae 0x2da010c00300d6 0x401088270f22)) (q (w 0x155c2bb801080d7 0x364416855f0b1e 0xfac320865d001e 0x20ac4138045044e) (w 0x15d436f40118f22 0x257c2ab84190e3a 0x3c416855f0b52 0x20cc1b8858f0282)))) (q (q (q (w 0xfac02282270022 0xc035882b019a 0x8441387910fc6 0x89c04b8e168023) (w 0x1f8c014882d00f6 0x66c05f824880d7 0xc7c00681db0cee 0x89c16e872b0d22)) (q (w 0xfac053804501ea 0x44035882b019a 0x843f18791104e 0x5fa006c0030c82) (w 0x116c21e401180ae 0x23c2fa8655079e 0x1dc2618ab70972 0xfac0868aaf1382))) (q (q (w 0x1e143f487c5010a 0x14fc6d740218fca 0x7bc191870f0c62 0x7d45008099028e) (w 0x15e15e810d1382 0x15c1b88067005d 0x2f432a4057821a 0x57455b810b0dc2)) (q (w 0x2141f58019005e 0x15c3e987cf0fb6 0x1ae0668021094a 0x118203bc2470775) (w 0x2ec40a4809306da 0x21603184110efa 0x20c2fc852b009d 0x218c25784ab02fe))))) (q (q (q (q (w 0x18443198593082e 0x13fc3c185dd14fe 0x27a44f18b13044e 0x1b642318901008a) (w 0x1f3c3e287810dae 0x1d92022c001019a 0x13fc09287871286 0x27a44f18b130e46)) (q (w 0x1f943c28363018a 0xc03884bb0276 0x64c02b404f819a 0x2704027805783ea) (w 0x334022810d155e 0x11600680030c82 0x13e0ec80fb0131 0x19d201ec4910079))) (q (q (w 0x184423c89fb15ce 0x32a041c5fb0bfe 0x8402b87d30f02 0xc3208045019a) (w 0x373c3d34021801a 0x1160ca81990f36 0x118c017801900e9 0x1f143c087db0db2)) (q (w 0x28c0ae402f8f9e 0x340400c80770022 0x1f943c287f108c6 0x1c402b8075821a) (w 0x153c066802f021a 0x8400680030c82 0xc320802100d6 0x14540ad4057801a)))) (q (q (q (w 0x33405c802e80d7 0x2b40ca806e80ef 0x60c04a807500ba 0x1c425d862b021a) (w 0x153c0668077021a 0xc02b800d0c82 0x179424281fe80df 0xe82035c06b084e)) (q (w 0x3cc0ae84bb00fe 0x1f3c03587db0032 0x14dc06687810f8a 0x3341f580a700b2) (w 0x72a02cc7d30f02 0x89a035c1ef0326 0x2ac3a140758062 0x5bc03d83d080ef))) (q (q (w 0x51c035831480f7 0x1a9a035c2bd1a0e 0x130c25783a114a2 0x3342938529097a) (w 0x1f3423187810f9e 0x89a03fc07b0086 0x2eb4263872100ee 0x1fc0668071018a)) (q (w 0x1de021807b0f9a 0x1f546908dcf0fb5 0x6ec427407b89c2 0x32740c981c3106a) (w 0x84403d82bd0822 0x1fe28c899a80f7 0x1af454585b90ec6 0x84402187d3012e))))))) (q (q (q (q (q (q (w 0x27a404b803c812b 0x64c5d0809b1396 0x104464e81410292 0x19741088095057a) (w 0x10c03b804b00f6 0xbe01780cc807b 0xb6a03dc0430f9a 0x25621385e5090a)) (q (w 0xcdc051c18b0fb2 0x1f3c3e6807b0cba 0xf402180cd0fa6 0xf603b8537044e) (w 0x1ee41a81cd109d 0xd2c34c80671089 0x70c147828b062a 0x524022807b0a16))) (q (q (w 0x24c4e0810d0096 0x13e203dc227155e 0x428c807f1a5a 0xa3c145869880ff) (w 0x1dbc28581c3062a 0x24c03d807f0ee6 0x2abc4d3813b0292 0x84401e810d1382)) (q (w 0x1dc11380cd0096 0xf40178030807b 0x22fc4c1402f8086 0x30bc39085fd0bca) (w 0x250423c834f0c22 0xe9426b807f0cf2 0x4ec0a087630a32 0x149203dc0010086)))) (q (q (q (w 0x19ec32a84ff02ba 0x16e4217836900a6 0x14e35e835504ee 0x12c417a89b10c49) (w 0xd4c2ff85fb08f6 0x15dc052805a815b 0x1c2c05682b90d1a 0x85410686850caa)) (q (w 0x6c32e810500a6 0x1384066817f0302 0x1e043e780770fa6 0x28c06640538086) (w 0x197403d8053066e 0xc40258537005e 0x1f3c03b87d3007a 0x123c23f402f8086))) (q (q (w 0x1af2029c5ff0bf6 0x17ec27585bf041a 0x74325806b0a5a 0x5bc0c18d07062a) (w 0x51c0a48259008a 0x158c1e4405b857a 0x1d4c42681890b86 0x29a035c077120e)) (q (w 0x131c035810d008a 0x434137862d0976 0xc4025805b019a 0x409d802f007a) (w 0x195438c89e880b7 0xbc02d840a80d7 0x250443b808680b7 0x1dc48383a50a32))))) (q (q (q (q (w 0x415e890480f7 0x65403f875c810f 0x21c06980cc80ff 0x1ec09d814100fe) (w 0x14374805280f7 0xe242968195042a 0x42408189c1057a 0x1ec205400582fe)) (q (w 0xc4025802f00b6 0x2eb2007c00f007a 0x664005402f82de 0x3c01782268017) (w 0x25c23a89e88063 0x26a400082270276 0x10c01887cd044e 0x122c367400f801e))) (q (q (w 0x68c17885fd08fe 0x2a645c4820903e2 0x14fc29781c31166 0x192c37d86ed00a6) (w 0x4240be80650dc2 0x4340a38149057a 0xc6113858d07a2 0x1a7c22a83f90e5d)) (q (w 0x1f9423186d113d2 0x42432a817d0fc6 0x129c02a87c50206 0x8fa01ec7850fd6) (w 0x17fc2cd8595057e 0x13dc27c8479082e 0x1f8c3e289e909fe 0x10c0c1811f094e)))) (q (q (q (w 0x1dc00787e90fd6 0x129c02a803d0002 0x3c03b80430fd6 0x33201ec13b04b2) (w 0x1f8c01e805381ae 0x1c8a01ec00f00ee 0x3f43a289a50156 0x10c3e2803d02fe)) (q (w 0xadc105403d801e 0x60c18a8093057e 0x1afc2bb816102de 0x1f140e187eb0fca) (w 0x16e03b87e90086 0x19600780430139 0x24c04682e70151 0x5fc0c183150626))) (q (q (w 0x89c0e1805b00ca 0x10c3e287e9007a 0x602007c00f00ee 0x134201ec08f1986) (w 0x3c0328183012e 0x17410c400f8002 0x12f423189e907d6 0x3dc25c405b8986)) (q (w 0x244107800b021e 0x16340e183eb125e 0x17600080828017 0x17fc23c8cf30b35) (w 0x427c40658002 0x1ee00084f480ef 0x18ea03fc00117dd 0x407140838002)))))) (q (q (q (q (q (w 0x23600084d6810f 0x121a047c0011999 0x42c940918002 0x276000814a8127) (w 0x12b2051c00103d1 0xaa411340018002 0x29e1148226814b 0x89a054c27b044d)) (q (w 0x45c11340ab84f2 0x2de2a38226815b 0x89a05ecc05044d 0x331411340bf8642) (w 0x31618182268183 0x89a065cb3f044d 0x1edc11340cf981a 0x2d605a822681af))) (q (q (w 0x89a06cc9fd044d 0x86c11340dd8a22 0xc612c803081bf 0xa070cc2d044d) (w 0x16c01a40e3801e 0x654087871681cf 0x70c43d8315041e 0x21ec028823c81d3)) (q (w 0x3ae3c287e91532 0xdb407487971bb1 0x220417680eb057a 0x3a61498bb100c6) (w 0x2ec41b4815b05c5 0xc54083803481db 0xaf40e189cb13d2 0x1fe43fe87f708c6)))) (q (q (q (w 0xc1400787dd0f12 0x151429f85fa81df 0x1504221883481e7 0x1904182803501d2) (w 0x1ff2074c0ef0cba 0x2e00787dd0016 0x3b41b485cb0c09 0x3a401a800b1762)) (q (w 0x38c00f858d060a 0x18c19180ea8017 0x1f740b282931762 0x1f8a074c00f0fca) (w 0x3ae00787dd00ae 0xf4280809b06e9 0x1fdc402801913d2 0x3c3c480ed8ffa))) (q (q (w 0xaf4079800b0b1a 0x15c41940ef81d6 0x3c07980ef0072 0x3ac15e800b0b1a) (w 0x93401889a88073 0xe4074800b001e 0x14c3f140318b1a 0x1fe407640318062)) (q (w 0x2c2c6800f0f12 0x213c07389ca8073 0xea029c58d1066 0xc240cb837100ce) (w 0x2a540f8832304ea 0x14c1b880670b92 0xe4005858d060a 0x213a005c02f0062))))) (q (q (q (q (w 0x2a017c4a501a6 0x34c4401400b8052 0xc614985ea8053 0x1f8a01cc03d0135) (w 0x14e00787dd00de 0x1204dc3d90795 0x1ff43ff8969018e 0x172002c00b001e)) (q (w 0x15c03c81670abe 0x3ac15e800f000a 0x2bc4f440058016 0x20143ff85bb0072) (w 0x1763c487fd0fee 0x15c08687910075 0xd415e80f3001e 0xaf4079800500ba))) (q (q (w 0x2c182800f01d6 0x214c0618848800b 0x1f4002405d905a 0x19e430880a280f3) (w 0x20141b487670a32 0x844208889b0282 0x1fe43ff82bd039a 0x1e400787dd0f12)) (q (w 0x3c02040a38016 0x3c01080468083 0x2c52010c0790146 0xc4191838108da) (w 0x16ec4408bb10c7a 0x153c3c287eb0fe2 0x1402086410146 0x1e4010824d0016)))) (q (q (q (w 0x21442a4005801e 0xaf4079804502c6 0x2c03c8021000a 0xbdc18340058146) (w 0x2c18285e5012a 0x14c29b4021800a 0xc600580e30042 0x290429284930c41)) (q (w 0x14a42018a328083 0x1c3c020875108da 0x1904068837d1416 0x1f943c287e301c6) (w 0x14031800f0fba 0xc43f8800f0fba 0x1fda018c00b0fd6 0x38c002800f0172))) (q (q (w 0x11e007806e8083 0x38c00580210a6e 0xad401d40218082 0xc140108791104e) (w 0x1a9a010c0410062 0x6401c85010806 0xc44e589e915d6 0x20143ff87f90f12)) (q (w 0x3c00580210fee 0xc1401780348033 0x156a017c021000a 0x178c42481c707d2) (w 0x140406d82650ba6 0x187c14b83bf0482 0xdc40338a95008a 0x5242e483270646)))))))) (q (q (q (q (q (q (q (w 0xbc1b885c91b8a 0x38c3208031000a 0x11c00580210032 0xc400282550032) (w 0x38c320800b0042 0x142c42740058032 0xc4149816310aa 0x2c00280190042)) (q (w 0xc40228016805f 0x2c07186410042 0x64149802f0a9e 0x3c002824d000a) (w 0x2d140d440058042 0xf7404d400b9006 0x1f1c02b87cc802f 0x16200cc005001e))) (q (q (w 0x1f1c3e6800300de 0x332002c005001e 0x1fdc010c0971202 0x32017c01f001e) (w 0xc600c802f001e 0xc4002800d005d 0x127c250402f801e 0x5fc07a8659063a)) (q (w 0x1ff425d8003018e 0x1c62018c00f0066 0x16ec4d780b3009e 0x124401e8031100a) (w 0x25a4294852714d6 0x1fe43c480330ffa 0xc32084630ffe 0x3c3fb8021001e)))) (q (q (q (w 0x3401780eb0032 0x26200cc00f0032 0x100c38c80cd0742 0x1f744e585271466) (w 0x118c3ff87f90f12 0xbc00688050fee 0x2e400c8005001e 0x3c001800d0fee)) (q (w 0x24a001c019000a 0xd1c0014005882e 0x29409a8706801b 0xc1c880751826) (w 0x14642aa8606801f 0x66001839b0842 0x27a422780bb0e5d 0x1d9c0788d870043))) (q (q (w 0x1fe43fb896909fa 0xbe40187c70f12 0x223a018c04d13d1 0x1f34418807302e2) (w 0x1cfc0b9884c8067 0xcc01a80891396 0x1741038019005e 0x1b453240198cba)) (q (w 0x42108519011a 0xe600181550736 0x62018c0311271 0xc1ea801f001e) (w 0x91435d82168033 0x27a415785e90e5e 0x1d9c01e8d870ae6 0x1fdc3fe8463005e))))) (q (q (q (q (w 0xbe00688030ff2 0x223c14d83350d45 0x190c1b483bb0772 0x16e42a185bf0092) (w 0x219c01289bd0006 0x14b42b982611362 0xb7c5fe8c988077 0x37c39b84ff017a)) (q (w 0x4ec0ab89a513d2 0x10600181c1016a 0x20d43b98031111d 0x361c01d87d30f2e) (w 0xcc0018c110082 0x197402e802f0382 0x3c00c80031822 0x105c047400f803e))) (q (q (w 0x16ec091859909fe 0x194296884d109e 0xc0aa86d50566 0x21340c8885a8033) (w 0x32444928b948063 0xce3ea885310aa 0x150c3ed87a70041 0x1af40c8859b1362)) (q (w 0x213a010cd870a5a 0x106010803b9a02 0x1d400c81690062 0x19200cc2070096) (w 0x14b41308011061a 0x1f6c402884f0656 0x18c3a84011801a 0xfd43e987fd106a)))) (q (q (q (w 0x361c008819114e2 0x55403f84790252 0xcc018804102d2 0x277435e40118006) (w 0xcc00880319056 0xc10380a70032 0x665a080028023 0x60c06480550de1)) (q (w 0x8ec3bc80810302 0x29140dc8025050e 0x14b42b982611362 0x354020803b001a) (w 0x12c03a801902d2 0x9600f800f0022 0xee1fa891f0235 0x84031803d0c71))) (q (q (w 0xe0c2db87db1066 0x5a401780f306fe 0x190c0aa82b305ca 0xec1b4836506c2) (w 0xc00680330022 0x55468081688043 0x8405a883110b6 0x3c01280030022)) (q (w 0x534001400f803e 0x92c55985288023 0x1b5406780c1026a 0xc1ea8075071e) (w 0x22740c6875a8043 0xd740c08ae5078a 0x166c20b80770276 0x213c4f4852d09fe)))))) (q (q (q (q (q (w 0x9600182070fb6 0xbe0c88d010ee5 0x440108207004a 0x3c00f80750096) (w 0x1ef41b9870a8043 0x1ec09d847902fe 0x12442cd841700ee 0x27a401e852d09fe)) (q (w 0x1f6c3d3884f1396 0x1fa017c02f004b 0x2cf41b380ad00be 0xd143ad40338006) (w 0xee3ed80fd113a 0x1d8c3b7810300d5 0x1dca00dcd010036 0x6c4d7846d154a))) (q (q (w 0xbc0ca80510b76 0x4ec0c0817f0076 0x8400c80110066 0x190400f804b00ea) (w 0xc8c699401b801e 0x5743868695003a 0x16fc4e08aaf00e2 0x20d43b981430b7a)) (q (w 0x9dc2cc8bf30fa6 0x20b200ec03509fa 0xb2400140218062 0xee0ac80028063) (w 0xa020c1570005 0xd7c001404582aa 0x1261ad8002808f 0xa026c3610005)))) (q (q (q (w 0xe6c001404f86ca 0x14e1b3800280a3 0xa02ac2d50005 0x29c001405787aa) (w 0x1761ac800280b3 0x229202fc3990005 0x14e40014065801a 0x1ae072800280cf)) (q (w 0xa036c5c50005 0x3044001406f8b9e 0x1ce2a5800280e3 0xa03bc6010005) (w 0x3434f40798106 0x20e062800280f7 0xa042c08f0005 0x186c001408d8196))) (q (q (w 0x25606b8002811f 0xa04cc00d0b21 0x4c001409b82d6 0x28e0c780028027) (w 0xa04ec09d0005 0x36400140a5816a 0x2b64d58002814f 0xa057c2910005)) (q (w 0x400140b38542 0x1a600680688003 0xa05ac58b0005 0x3404f40038b2e) (w 0x2124015881e801b 0xae00f882d0f36 0x14400085190929 0x105c4f780928003))))) (q (q (q (q (w 0x146103852d0b36 0x27a427f80050039 0x1443e987fd00c6 0x5c01582070036) (w 0x60078001003e 0x4ec25c847900fd 0xd44e0810d07d6 0x7c00087cd1056)) (q (w 0x13fc042400180b2 0x16ec2cc89e9082e 0x4010802f004a 0x3c320801f0056) (w 0x7840a14001840e 0x4ec01a817f1396 0x197c3e640058066 0x16019813b000a))) (q (q (w 0x3e42a8d010ee9 0x600f80010009 0x230c3b680990069 0x43403087cd0fee) (w 0x44002c0350112 0xfa00bc0010072 0x434034826f0326 0x13fc03c819d002a)) (q (w 0x344e0401593d2 0x209c3fb87911066 0x5403a800d9056 0x5c02c80350112) (w 0x2f8200ac01f0002 0x5e29985e500ba 0x12e409a8a3318f1 0xfc401b80f50142)))) (q (q (q (w 0x196c2b885870406 0x121410f819d0976 0x2ac02e825d08f2 0x12c06080e10152) (w 0x1bc2b48035004e 0x14dc02c8057002e 0x7602d88488037 0x742dd844f0b31)) (q (w 0x1fc23c84b918f2 0x270455781150276 0x130c3a8401d821a 0x1f5436c80d113d2) (w 0x1f1c3c087cf0fb6 0x343e6401d803a 0xd4103801b003a 0x15a40f5864100b2))) (q (q (w 0x14dc02b801700de 0x36000801f002a 0x109c23c826d043d 0x14dc01a8011000a) (w 0x340388001003e 0x5604080b0800b 0x1d4262810d0229 0x13c1b4888f0052)) (q (w 0xd404489c3014a 0x2abc00a8314802f 0x9ac3ed4015821a 0xacc00c80b7002a) (w 0x1940fd87fe8033 0xda41438b630776 0x1f5406887c68037 0x543c087cf0fb6))))))) (q (q (q (q (q (w 0xda415980190036 0x1904027805300d6 0xc2c1a28d1e802b 0x1d8a00cc03502fe) (w 0x1f3c3ed87c70486 0x11400c89c10f02 0xb401a80150276 0x1400b806f006a)) (q (w 0x400f8537001a 0x2402c80908003 0x299c18c4005810e 0xaac002813b008e) (w 0x30cc2944005810e 0x154006c463017e 0x205a002c087000a 0x56416882b05d6))) (q (q (w 0x11e440b84cd0e99 0x1a1c033819d017e 0x14418801500aa 0x164000801f0a6e) (w 0x2f46198262800b 0xa00bc08704e2 0x177c0d7400380be 0x167c0b489cb001e)) (q (w 0xda402280170006 0x21c021804d00a6 0x5e3048778801f 0x272c00588f1035d) (w 0x1de400b828702d2 0x244022804918fa 0xaac00782b30062 0x10c04380070012)))) (q (q (q (w 0x1c00a8830800f 0x260068086800f 0x205c57780bf1851 0x11e4004882b0f26) (w 0x1543438067012a 0x429b8005000e 0x175c04d4005803e 0x345417f8c08800f)) (q (w 0x29c02080830ad2 0x140038057015e 0x4d404540098002 0xaac05f800301ba) (w 0x10400385130166 0x23c0268053012a 0x40028009000e 0x2d40a2809a8007))) (q (q (w 0x232005c00700e6 0x4c004800b0076 0xe00080050006 0x2cc005c2ab01b9) (w 0x1044d287930e56 0x3602980950276 0x3e05a809d1065 0x2694056800b0e55)) (q (w 0x1cc007813b0076 0xc416855f001a 0x140048007003e 0x28c3bc40038002) (w 0xec40d382510556 0x1a1c03b862f012a 0x23c001805500da 0x14dc00280070012))))) (q (q (w 0x1f40008043003e 0x60a001c0970003 0x1f1a001c003056a 0x1f3c3c0877d0022) (w 0x404b80030002 0x340401e807a800b 0x1c01187e0800f 0x118c5d681810192)) (q (w 0x1f6c3e680010f02 0x140018001012e 0x25c69387f68007 0xc000804316fa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h95 h97 h103 h107 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2484400 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4076,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u82 Z1009 82),(R u34 Z1812 34),Z2947⟩,⟨Z300,(R Z1179 u95 95),(R Z2089 u45 45),(R u127 Z3260 127)⟩,⟨Z522,(R u82 Z1334 82),Z2341,Z3810⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1515,Z2671,Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4121 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R u109 Z1887 109),Z2989⟩,⟨(R (R Z351 u79 79) u103 103),Z1210,(R u98 Z2157 98),Z3449⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z1393 u95 95) u123 123),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),Z1540,Z2730,Z4012⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,(R u18 Z1087 18),(R u98 Z1938 98),Z3071⟩,⟨Z404,Z1254,Z2227,Z3553⟩,⟨(R u15 Z621 15),Z1415,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z934,(R (R Z1653 u92 92) u95 95),Z2762,Z4032⟩⟩,⟨⟨(R u65 Z227 65),Z1141,(R u56 (R u39 Z2017 39) 56),Z3195⟩,⟨(R u65 Z449 65),Z1286,(R (R Z2271 u107 107) u112 112),Z3661⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z1495 u95 95) u125 125),Z2624,Z3943⟩,⟨Z963,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2871 56),(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4085 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1184,Z2117,Z3319⟩,⟨(R u15 Z529 15),Z1344,Z2345,Z3823⟩,⟨Z815,Z1526,(R Z2696 u120 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4134 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z1905,Z2994⟩,⟨(R (R Z374 u16 16) u136 136),Z1216,(R u98 Z2163 98),Z3493⟩,⟨Z595,Z1400,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z3907 u107 107)⟩,⟨(R u82 Z903 82),Z1546,Z2738,Z4016⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,(R u82 Z1103 82),Z1955,Z3091⟩,⟨(R u1 Z417 1),Z1262,Z2231,Z3582⟩,⟨(R u15 Z632 15),Z1452,(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨Z938,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2778,Z4036⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u56 Z2025 56),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z459,(R u18 Z1293 18),(R u109 Z2307 109),Z3703⟩,⟨Z703,Z1500,(R Z2642 u123 123),Z3947⟩,⟨Z969,Z1756,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u98 Z1840 98),Z2965⟩,⟨(R u39 Z316 39),Z1190,(R u34 Z2128 34),Z3325⟩,⟨Z541,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u109 Z2361 109),Z3854⟩,⟨(R (R Z827 u79 79) u112 112),Z1530,Z2710,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4139 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,(R u34 Z1916 34),Z3001⟩,⟨(R (R Z379 u16 16) u136 136),(R Z1234 u120 120),Z2185,Z3500⟩,⟨(R Z612 u92 92),Z1404,Z2512,Z3912⟩,⟨(R u82 Z910 82),Z1552,(R Z2748 u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z424 1),Z1268,Z2236,Z3604⟩,⟨Z652,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2598,Z3933⟩,⟨Z949,(R u34 (R u1 Z1669 1) 34),Z2799,Z4043⟩⟩,⟨⟨Z275,Z1159,(R u56 Z2031 56),Z3222⟩,⟨Z498,(R u18 Z1303 18),(R u109 Z2315 109),Z3745⟩,⟨Z718,Z1504,Z2647,Z3954⟩,⟨(R u18 Z981 18),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2912,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4116 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1046,(R u39 Z1855 39),Z2971⟩,⟨Z329,Z1199,(R u98 Z2145 98),Z3357⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1388 u92 92) u95 95),(R u109 Z2365 109),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z1535,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4006⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4143,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1076,(R u34 Z1923 34),Z3013⟩,⟨Z398,Z1242,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3524⟩,⟨(R Z617 u92 92),Z1411,(R Z2538 u97 97),Z3917⟩,⟨Z917,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2753,Z4027⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4166,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1129,Z2011,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1280,Z2247,Z3635⟩,⟨(R u109 Z664 109),Z1478,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3938⟩,⟨Z953,(R u98 Z1736 98),(R u127 Z2843 127),Z4048⟩⟩,⟨⟨Z287,Z1168,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨Z515,(R u82 Z1322 82),(R (R u109 Z2326 109) u125 125),Z3773⟩,⟨Z722,Z1510,Z2655,Z3959⟩,⟨(R u82 Z997 82),(R u34 Z1801 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4077,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z1012 82),(R u34 Z1813 34),Z2948⟩,⟨(R u15 Z302 15),(R Z1180 u95 95),(R u109 Z2096 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z524 15),(R Z1337 u92 92),Z2342,Z3813⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1516,Z2681,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4122 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,Z1888,Z2990⟩,⟨(R (R Z352 u79 79) u103 103),Z1211,(R u98 Z2158 98),Z3488⟩,⟨(R (R Z588 u16 16) u140 140),Z1395,(R (R (R Z2457 u16 16) u47 47) u176 176),Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),Z1541,Z2732,Z4013⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,(R u18 Z1088 18),(R u98 Z1943 98),Z3085⟩,⟨Z405,Z1256,Z2228,Z3559⟩,⟨Z624,Z1418,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z935,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u56 Z2767 56),Z4033⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1150 u31 31) u151 151),(R u56 (R u39 Z2019 39) 56),Z3196⟩,⟨(R u65 Z450 65),Z1287,(R u109 Z2303 109),Z3665⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1496 u95 95) u125 125),Z2627,Z3944⟩,⟨Z964,Z1746,(R u56 Z2872 56),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u39 Z310 39),(R u56 Z1186 56),(R u34 Z2119 34),Z3321⟩,⟨(R u15 Z530 15),Z1349,Z2348,Z3842⟩,⟨Z817,Z1527,(R Z2699 u120 120),Z3988⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4135 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R u34 Z1906 34),Z2995⟩,⟨(R (R Z375 u16 16) u136 136),Z1222,Z2172,Z3495⟩,⟨Z598,Z1401,Z2488,(R Z3909 u112 112)⟩,⟨(R u82 Z906 82),Z1547,Z2739,Z4017⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),(R u39 Z1962 39),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z420 1),Z1264,Z2232,Z3585⟩,⟨(R Z643 u45 45),Z1453,(R u98 (R u82 Z2586 82) 98),(R Z3929 u107 107)⟩,⟨Z940,(R u34 (R u1 Z1663 1) 34),Z2787,(R Z4039 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u56 Z2027 56),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),(R u109 Z2309 109),Z3704⟩,⟨Z713,Z1501,(R Z2644 u123 123),(R Z3950 u107 107)⟩,⟨Z970,(R u39 Z1763 39),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4099,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1039,(R u98 Z1841 98),Z2966⟩,⟨(R u15 Z317 15),(R u56 Z1191 56),(R u34 Z2131 34),Z3327⟩,⟨Z546,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u109 Z2362 109),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),Z1532,Z2719,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4140 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1071,(R u34 Z1917 34),Z3003⟩,⟨Z380,Z1235,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3505⟩,⟨(R Z614 u92 92),Z1406,Z2513,Z3913⟩,⟨(R u82 Z912 82),Z1606,(R Z2750 u125 125),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3111⟩,⟨(R u1 Z426 1),Z1273,Z2240,Z3613⟩,⟨(R u109 Z653 109),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2604,Z3934⟩,⟨Z950,(R u34 Z1719 34),(R Z2801 u120 120),Z4044⟩⟩,⟨⟨Z276,Z1161,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3223⟩,⟨(R Z510 u66 66),(R u18 Z1305 18),(R u109 Z2317 109),Z3749⟩,⟨Z719,Z1507,(R u56 Z2652 56),Z3955⟩,⟨(R u18 Z982 18),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2921,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4117 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,(R u39 Z1868 39),Z2972⟩,⟨Z332,(R u56 Z1200 56),(R u98 Z2148 98),Z3359⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2374,Z3898⟩,⟨(R u82 (R u65 Z859 65) 82),Z1536,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4007⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4144,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1077 18),(R u98 Z1932 98),Z3015⟩,⟨Z400,Z1247,Z2223,Z3525⟩,⟨Z618,Z1412,(R Z2539 u97 97),Z3918⟩,⟨Z922,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u56 Z2755 56),Z4028⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4167,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,(R u39 Z2013 39),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1282,Z2265,Z3637⟩,⟨(R Z665 u79 79),Z1479,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3939⟩,⟨Z960,(R u98 Z1737 98),(R u127 Z2847 127),Z4049⟩⟩,⟨⟨Z288,Z1171,Z2067,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z517 15),(R u82 Z1323 82),(R (R u109 Z2327 109) u125 125),Z3774⟩,⟨Z723,Z1512,Z2656,Z3960⟩,⟨(R u82 Z999 82),(R u34 Z1802 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4078,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1021 u92 92),(R u34 Z1814 34),Z2958⟩,⟨(R u15 Z305 15),(R Z1181 u95 95),(R u109 Z2109 109),Z3317⟩,⟨(R u15 Z525 15),Z1341,Z2343,Z3816⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1521,Z2682,Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4123 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R u109 Z1898 109),Z2991⟩,⟨Z353,Z1213,(R u98 Z2160 98),Z3489⟩,⟨(R (R Z590 u16 16) u140 140),Z1398,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3903⟩,⟨(R u82 Z901 82),Z1542,Z2733,Z4014⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),(R u98 Z1948 98),Z3086⟩,⟨Z406,Z1259,Z2229,Z3560⟩,⟨Z626,Z1420,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z936,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u56 Z2768 56),Z4034⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u39 Z2020 39),Z3197⟩,⟨(R u65 Z452 65),Z1288,(R u109 Z2304 109),Z3670⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),Z2633,Z3945⟩,⟨Z966,(R u39 Z1751 39),(R u56 Z2875 56),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,(R u98 Z1837 98),(R Z2963 u125 125)⟩,⟨(R u15 Z314 15),Z1187,(R u34 Z2122 34),Z3323⟩,⟨(R u15 Z531 15),Z1355,(R Z2351 u45 45),Z3848⟩,⟨Z820,Z1528,Z2700,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4136 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R u34 Z1910 34),Z2997⟩,⟨(R (R Z377 u16 16) u136 136),Z1225,Z2174,Z3496⟩,⟨Z604,Z1402,Z2499,Z3910⟩,⟨(R u82 Z907 82),Z1548,Z2745,Z4018⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4156,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1108 82),(R u39 Z1965 39),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z421 1),Z1265,Z2233,Z3587⟩,⟨Z650,Z1455,(R u98 (R u82 Z2587 82) 98),(R Z3931 u112 112)⟩,⟨Z941,(R u34 (R u1 Z1666 1) 34),Z2788,(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1156,(R u56 Z2028 56),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z486,(R u18 Z1299 18),(R u109 Z2311 109),Z3706⟩,⟨Z714,Z1502,(R Z2645 u123 123),(R Z3952 u112 112)⟩,⟨(R u18 Z971 18),(R u39 Z1764 39),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,Z1043,Z1850,Z2968⟩,⟨(R u39 (R u15 Z318 15) 39),(R u56 Z1192 56),(R u34 Z2132 34),Z3328⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u109 Z2363 109),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),Z1533,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1072,(R u34 Z1918 34),Z3004⟩,⟨Z384,Z1236,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3517⟩,⟨(R Z615 u92 92),Z1407,Z2525,Z3915⟩,⟨(R u82 Z914 82),Z1617,(R Z2751 u125 125),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1274,Z2241,Z3632⟩,⟨(R u109 Z654 109),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2610,Z3935⟩,⟨Z951,(R u34 (R Z1729 u2 2) 34),(R Z2802 u120 120),Z4045⟩⟩,⟨⟨Z277,Z1162,(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R Z3224 u125 125) u128 128)⟩,⟨Z512,(R u18 Z1306 18),(R (R u109 Z2323 109) u125 125),Z3756⟩,⟨Z720,Z1508,(R u56 Z2653 56),Z3956⟩,⟨(R u18 Z983 18),(R (R (R Z1798 u97 97) u103 103) u107 107),Z2922,(R Z4068 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4118 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R Z1877 u45 45),Z2977⟩,⟨(R (R Z348 u79 79) u103 103),(R u56 Z1202 56),(R u98 Z2151 98),Z3417⟩,⟨Z565,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2375,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),Z1538,Z2727,Z4008⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R u18 Z1081 18),(R u98 Z1936 98),Z3016⟩,⟨Z401,Z1248,Z2224,Z3545⟩,⟨(R u15 Z619 15),Z1413,Z2541,Z3920⟩,⟨Z924,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u56 Z2756 56),Z4029⟩⟩,⟨⟨(R u65 Z225 65),Z1132,(R u56 (R u39 Z2014 39) 56),Z3177⟩,⟨(R u65 Z446 65),Z1283,Z2269,Z3639⟩,⟨Z671,Z1481,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3941⟩,⟨Z961,(R u98 Z1739 98),(R u127 Z2850 127),Z4050⟩⟩,⟨⟨(R Z296 u66 66),(R Z1176 u95 95),Z2080,(R Z3228 u125 125)⟩,⟨(R u15 Z518 15),(R u82 Z1331 82),(R (R u109 Z2328 109) u125 125),Z3799⟩,⟨(R u15 Z735 15),Z1513,(R u56 Z2664 56),Z3981⟩,⟨(R u82 Z1000 82),(R u34 Z1810 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4081 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u15 Z308 15),Z1182,(R (R Z2114 u97 97) u107 107),Z3318⟩,⟨Z528,Z1343,Z2344,Z3817⟩,⟨Z814,Z1525,Z2693,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4133 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1059,(R (R Z1901 u97 97) u103 103),Z2992⟩,⟨Z363,Z1214,(R u98 Z2161 98),Z3491⟩,⟨Z592,Z1399,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3904⟩,⟨(R u82 Z902 82),Z1545,Z2736,Z4015⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4152,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z3087⟩,⟨(R u1 Z411 1),Z1260,Z2230,Z3561⟩,⟨(R u15 Z630 15),Z1447,(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨Z937,(R (R Z1656 u95 95) u128 128),Z2773,Z4035⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u56 (R u39 Z2021 39) 56),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z455,(R u18 Z1290 18),(R u109 Z2306 109),Z3697⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3946⟩,⟨Z967,(R u39 Z1752 39),(R u56 Z2878 56),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z315 15) 39),(R u56 Z1189 56),(R u34 Z2125 34),Z3324⟩,⟨Z532,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2354 u45 45),Z3849⟩,⟨(R (R Z825 u79 79) u112 112),Z1529,Z2707,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R u34 Z1911 34),Z2998⟩,⟨(R (R Z378 u16 16) u136 136),(R Z1231 u120 120),Z2179,Z3498⟩,⟨Z609,Z1403,Z2511,Z3911⟩,⟨(R u82 Z909 82),Z1551,(R Z2747 u125 125),Z4019⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u39 Z1971 39),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z423 1),Z1267,Z2235,Z3602⟩,⟨(R u109 Z651 109),Z1464,Z2594,Z3932⟩,⟨Z948,(R u34 (R u1 Z1668 1) 34),Z2789,Z4042⟩⟩,⟨⟨Z244,Z1158,(R u56 Z2030 56),Z3221⟩,⟨Z497,(R u18 Z1302 18),(R u109 Z2313 109),Z3726⟩,⟨Z716,Z1503,(R Z2646 u123 123),Z3953⟩,⟨(R u18 Z972 18),Z1782,(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4115 u107 107) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1044,Z1852,Z2969⟩,⟨(R u39 (R u15 Z320 15) 39),(R u56 Z1197 56),(R u34 Z2134 34),Z3352⟩,⟨(R (R Z561 u79 79) u107 107),Z1381,(R u109 Z2364 109),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),Z1534,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4005⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,Z1074,(R u34 Z1922 34),Z3007⟩,⟨Z391,Z1239,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3521⟩,⟨(R Z616 u92 92),Z1410,(R Z2537 u97 97),Z3916⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2752 u125 125),Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4165,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1277,Z2242,Z3633⟩,⟨(R u109 Z663 109),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3937⟩,⟨Z952,(R u98 Z1735 98),(R Z2805 u120 120),Z4047⟩⟩,⟨⟨Z282,Z1167,(R (R (R Z2062 u103 103) u112 112) u120 120),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z513 15),(R u82 Z1319 82),(R (R u109 Z2325 109) u125 125),Z3765⟩,⟨Z721,Z1509,(R u56 Z2654 56),Z3958⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),Z2932,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4119 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R u109 Z1886 109),Z2978⟩,⟨(R (R Z350 u79 79) u103 103),Z1203,(R u98 Z2154 98),Z3445⟩,⟨Z574,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2446,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),Z1539,Z2729,Z4011⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,(R u18 Z1083 18),(R u98 Z1937 98),Z3017⟩,⟨Z402,Z1251,Z2226,Z3547⟩,⟨(R u15 Z620 15),Z1414,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z926,Z1646,(R u56 Z2757 56),Z4031⟩⟩,⟨⟨(R u65 Z226 65),Z1135,(R u39 Z2016 39),Z3194⟩,⟨(R u65 Z447 65),Z1285,(R (R Z2270 u107 107) u112 112),Z3641⟩,⟨Z681,Z1490,Z2621,Z3942⟩,⟨Z962,(R u98 Z1742 98),(R (R Z2855 u103 103) u120 120),Z4051⟩⟩,⟨⟨(R Z298 u66 66),(R Z1177 u95 95),(R Z2086 u45 45),(R Z3229 u128 128)⟩,⟨(R u15 Z519 15),(R u82 Z1332 82),Z2329,Z3800⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1514,(R u56 Z2665 56),Z3982⟩,⟨(R u82 Z1008 82),(R u34 Z1811 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
