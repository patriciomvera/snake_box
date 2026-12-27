import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117657945423896) (lf 90119) (lf 90119)) (lf 129204361732267) (lf 62127843434513) (lf 13577380161132188991568)) (node (node (lf 1215980696489771014) (lf 1876142) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 133603213631667) (lf 118211661586583) (lf 2072811)) (node (node (lf 12282159251) (lf 15369715802) (lf 12282159251) (lf 12282159251)) (lf 1116994424628740264) (lf 53332555702301) (lf 3506487)) (node (lf 6509830173) (lf 98531217821732469624815622) (lf 1612345298024710182) (lf 3342697))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 114910844559501) (lf 128655075131446) (lf 114910844559501) (lf 114910844559501)) (lf 12685058227) (lf 66526426882073) (lf 139104664395965)) (node (node (lf 828746454143238280) (lf 15436914790) (lf 828746454143238280) (lf 828746454143238280)) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3195205)) (node (lf 1482915) (lf 14564335817) (lf 108807456308923179341512744) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688270) (lf 1089988771796639890) (lf 13724918087123332661300)) (node (node (lf 14161191059) (lf 16912957498) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 136903762043033) (lf 3350935)) (node (node (lf 14698127515) (lf 133056611369066) (lf 14698127515) (lf 14698127515)) (lf 1135011022027194524) (lf 106390194929471084095471648) (lf 3359063)) (node (lf 127005875314855) (lf 128656552321162) (lf 58830516477995) (lf 3359103))) (node (node (node (lf 7453250302387237781643) (lf 16107044899) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961229026328744) (lf 14564368533) (lf 66527500640313)) (node (node (lf 1237015) (lf 16107044942) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 51133398278171) (lf 3227941)) (node (lf 990878240020267148) (lf 1745097) (lf 1089999767986790562) (lf 3440993)) (node (lf 12416524455) (lf 14832738445) (lf 139104396091627) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 15369175064) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 53331750363153) (lf 132507057856721)) (node (node (lf 96216999387271) (lf 16241770610) (lf 96216999387271) (lf 96216999387271)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 1990875)) (node (node (lf 14429642887) (lf 133055537627226) (lf 14429642887) (lf 14429642887)) (lf 1531963) (lf 123709890977997) (lf 3391803)) (node (lf 6509830161) (lf 117661167575174) (lf 127558852821190) (lf 3506539))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 63228026216531) (lf 16443662547)) (node (node (lf 936845489248256136) (lf 16912924726) (lf 936845489248256136) (lf 936845489248256136)) (lf 16443187381) (lf 53332287234073) (lf 8658034801)) (node (node (lf 972878684850651272) (lf 16241279077) (lf 972878684850651272) (lf 972878684850651272)) (lf 4094124061) (lf 6510338127) (lf 3342661)) (node (lf 1482925) (lf 14564270217) (lf 132506789404873) (lf 3178869))) (node (node (node (lf 5033287691) (lf 1335374) (lf 5033287691) (lf 5033287691)) (lf 3288702993) (lf 6241820755) (lf 134706483601589)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 136904298930377) (lf 3547567)) (node (node (lf 14698111123) (lf 136355548954736) (lf 14698111123) (lf 14698111123)) (lf 3825606689) (lf 15101296856) (lf 3490135)) (node (lf 127005875298439) (lf 7315497035) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 95117487743115) (lf 16643981347) (lf 95117487743115) (lf 95117487743115)) (lf 32439150206995) (lf 9003002018649834406036) (lf 13872528070709319761976)) (node (node (lf 47830433718279) (lf 119861129461846) (lf 47830433718279) (lf 47830433718279)) (lf 3825541145) (lf 12765570287405265141786) (lf 3162407)) (node (lf 990895282651824268) (lf 1876181) (lf 958565) (lf 3162467)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 139104396091565) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 123709085556881) (lf 132506990739664)) (node (node (lf 783705509597364358) (lf 12214362166) (lf 783705509597364358) (lf 783705509597364358)) (lf 3557187605) (lf 53332287348821) (lf 1794235)) (node (node (lf 1253401) (lf 15369764960) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 139103322218709) (lf 3350935)) (node (lf 811043) (lf 5973286983) (lf 127558852591782) (lf 3309933))) (node (node (node (lf 11208417415) (lf 128653330300956) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 102157552558725185994768402) (lf 16309182643)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759956) (lf 123709622509781) (lf 1056881)) (node (node (lf 50031738724379) (lf 2064485) (lf 50031738724379) (lf 50031738724379)) (lf 11658617006051033448476) (lf 1843297) (lf 3162443)) (node (lf 1368103) (lf 50033081294923) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 9597722763) (lf 14631067738) (lf 9597722763) (lf 9597722763)) (lf 7583703057) (lf 5973385237) (lf 9298276040563618513108)) (node (node (lf 46732801122323) (lf 2064451) (lf 46732801122323) (lf 46732801122323)) (lf 101167352135846) (lf 9150593986187843240136) (lf 3522841)) (node (node (lf 8043618171440365453450) (lf 16913465464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1441222253529661472) (lf 1859683) (lf 3359067)) (node (lf 1384489) (lf 7315628109) (lf 130307900137643) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 12215238710) (lf 95118293082253) (lf 95118293082253)) (lf 63225878437907) (lf 48934106488855) (lf 136904835801273)) (node (node (lf 10256632912558071889926) (lf 126458199326806) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101717107974297) (lf 990912328639266970) (lf 3244331)) (node (lf 1261710) (lf 56630151028807) (lf 2007269) (lf 3408231)) (node (lf 15637749897) (lf 53331750412365) (lf 8855504637150434525356) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 44533509398543) (lf 123157516910646) (lf 44533509398543) (lf 44533509398543)) (lf 7852204085) (lf 66526963769431) (lf 16980549821)) (node (node (lf 48932092911641) (lf 133055940280416) (lf 48932092911641) (lf 48932092911641)) (lf 12685107379) (lf 139103322218653) (lf 3506497)) (node (lf 1859747) (lf 7047159881) (lf 62129454243913) (lf 3457393))) (node (node (node (lf 92919001391241) (lf 16912711708) (lf 92919001391241) (lf 92919001391241)) (lf 97318524477583) (lf 120410953375891) (lf 66528306159701)) (node (node (lf 5570453523) (lf 128655343566906) (lf 5570453523) (lf 5570453523)) (lf 31339772698647) (lf 136904298930391) (lf 3195139)) (node (node (lf 10404368996933625331722) (lf 133056342933606) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 139100905906333) (lf 53332555735073) (lf 3457359)) (node (lf 10847144904496058220550) (lf 58829979607051) (lf 9150634525732254580904) (lf 3449251))) (node (node (node (lf 13624270987) (lf 15435874339) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 16443416787) (lf 2039929)) (node (node (lf 117110136348821) (lf 827470) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 9150593986187843141784) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 680003) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 3825606697) (lf 14832771277) (lf 62129722712141) (lf 102264245534736))) (node (node (node (lf 918828892453707914) (lf 14362722390) (lf 918828892453707914) (lf 918828892453707914)) (lf 100617462112403) (lf 12617996333166656798742) (lf 1121530463204868280)) (node (node (lf 12282175639) (lf 136353804124246) (lf 12282175639) (lf 12282175639)) (lf 136901614297241) (lf 53332555816989) (lf 3326259)) (node (lf 2214830105) (lf 56630151012359) (lf 56631493189671) (lf 3539303)) (node (lf 10994520700901422022666) (lf 62127843434569) (lf 62129722695761) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 119856968712216) (lf 155655) (lf 155655)) (lf 102816082649227) (lf 62128917192781) (lf 13577380161132188991536)) (node (node (lf 9731956875) (lf 15436464230) (lf 9731956875) (lf 9731956875)) (lf 133602945163411) (lf 118761685926086) (lf 2072795)) (node (node (lf 14429642899) (lf 126458467762266) (lf 14429642899) (lf 14429642899)) (lf 1116994424628740248) (lf 12839352759550854397980) (lf 3522871)) (node (lf 2214797329) (lf 127008023060679) (lf 128108608643271) (lf 3391851))) (node (node (node (lf 9597689991) (lf 10469621788) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 50033618231379) (lf 1666395641519816754)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443154611) (lf 66526963769429) (lf 1139544861982818492)) (node (node (lf 972861642219094152) (lf 15705350250) (lf 972861642219094152) (lf 972861642219094152)) (lf 1548349) (lf 9298154428528259072156) (lf 3227973)) (node (lf 1417385) (lf 15638077641) (lf 108807751456828358694338600) (lf 3424627))) (node (node (node (lf 1138699) (lf 12482723875) (lf 1138699) (lf 1138699)) (lf 96768768655502) (lf 1089990970819895442) (lf 139104933028083)) (node (node (lf 10403111059) (lf 639043) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 136904298930389) (lf 3449251)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 4094107697) (lf 106390194929471083827036192) (lf 3408215)) (node (lf 100617059360903) (lf 1679437) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 15944059559947) (lf 16107462768) (lf 15944059559947) (lf 15944059559947)) (lf 1080961228892078224) (lf 16443482325) (lf 13872528070710125199448)) (node (node (lf 30238247673875) (lf 16241279054) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136281) (lf 12765570287955625001034) (lf 3260709)) (node (lf 990895282651873428) (lf 1876169) (lf 827491) (lf 3490145)) (node (lf 11342766217) (lf 15906480269) (lf 132507057873101) (lf 15369109520)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 8633913991695816810658) (lf 62127843385361) (lf 132507057856689)) (node (node (lf 11745239183) (lf 16644423800) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 118761685827734) (lf 1990843)) (node (node (lf 14429905047) (lf 136354072559706) (lf 14429905047) (lf 14429905047)) (lf 33539064487979) (lf 139103322218715) (lf 3506491)) (node (lf 319523) (lf 126457260597382) (lf 127558852821158) (lf 3539307))) (node (node (node (lf 10134610055) (lf 10469810204) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 50033618214931) (lf 134706483716307)) (node (node (lf 936845489248239752) (lf 12482887738) (lf 936845489248239752) (lf 936845489248239752)) (lf 12685058197) (lf 66526963769369) (lf 8658034785)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 6376087639) (lf 3162439)) (node (lf 1876141) (lf 15638012041) (lf 132506789404841) (lf 3228021))) (node (node (node (lf 2885902347) (lf 14362001443) (lf 2885902347) (lf 2885902347)) (lf 7583703085) (lf 7852433491) (lf 139104933028053)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 123709622395033) (lf 3383707)) (node (node (lf 12550627467) (lf 16913399920) (lf 12550627467) (lf 12550627467)) (lf 1441184869865881632) (lf 15101296848) (lf 3539287)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 15906726115) (lf 3506559))) (node (node (node (lf 112709673787531) (lf 16644333688) (lf 112709673787531) (lf 112709673787531)) (lf 63225878454323) (lf 1761367) (lf 136905641238745)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 8120639529) (lf 14832853203) (lf 3211559)) (node (lf 10335993998) (lf 125358554317000) (lf 1876195) (lf 3309923)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 132507057627309) (lf 133050571571216)))) (node (node (node (node (lf 89070240874630) (lf 136349643374616) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 132505178579089) (lf 132506990739632)) (node (node (lf 1187857) (lf 12214452278) (lf 1187857) (lf 1187857)) (lf 7852171315) (lf 66526426882133) (lf 1135040162709586106)) (node (node (lf 31337759301653) (lf 126458870415456) (lf 31337759301653) (lf 31337759301653)) (lf 1414163272303001626) (lf 123709890928797) (lf 3375425)) (node (lf 1368227) (lf 7047028807) (lf 127008761233574) (lf 3342701))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 133605092925651) (lf 133605898215603)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 136903762043093) (lf 1056865)) (node (node (lf 50031738707987) (lf 2064613) (lf 50031738707987) (lf 50031738707987)) (lf 103916399665309) (lf 53332555800657) (lf 3359055)) (node (lf 56628540153895) (lf 58829979639883) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 10403029131) (lf 15033172003) (lf 10403029131) (lf 10403029131)) (lf 11216124826914660876304) (lf 7852499029) (lf 9150688575524852891828)) (node (node (lf 86321931657363) (lf 14362001486) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135830) (lf 8265118743802991411352) (lf 3162395)) (node (lf 1286173) (lf 1441222253261226016) (lf 63229100089443) (lf 3391835)) (node (lf 3288670247) (lf 14027432139) (lf 15772442795) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 12483674170) (lf 112710479126669) (lf 112710479126669)) (lf 92484965266054652776169490) (lf 47834326425623) (lf 136905574121688)) (node (node (lf 10268893331) (lf 128657222615126) (lf 10268893331) (lf 10268893331)) (lf 136901614297269) (lf 1810525) (lf 3309867)) (node (lf 1228942) (lf 56630687899719) (lf 1892455) (lf 3424615)) (node (lf 1400875) (lf 62127843434573) (lf 9298226494919463764140) (lf 10200834072)))) (node (node (node (node (lf 4764852231) (lf 11678220316) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 132506252353681) (lf 1990771)) (node (node (lf 44533509398541) (lf 12214640694) (lf 44533509398541) (lf 44533509398541)) (lf 7852236853) (lf 53332287348761) (lf 16980484317)) (node (node (lf 84628054252200188107210760) (lf 136354475212896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685107371) (lf 139103053717661) (lf 3522881)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 62129454243881) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 1425443) (lf 110512261243017) (lf 110512261243017)) (lf 96218744414351) (lf 133605092909203) (lf 66528306159669)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 123709622509721) (lf 3227907)) (node (node (lf 10537361555) (lf 136354877866086) (lf 10537361555) (lf 10537361555)) (lf 851282596235411612) (lf 53332287299617) (lf 3490127)) (node (lf 100617059377319) (lf 99740291233316286277107722) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 11476885643) (lf 15436374118) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 14295916693) (lf 66528306077785)) (node (node (lf 954862087250813074) (lf 1876046) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655861) (lf 9150593986187708924056) (lf 3522845)) (node (lf 85837127663781805736280076) (lf 811075) (lf 133606435250403) (lf 3244381)) (node (lf 7046832169) (lf 15906513101) (lf 62129722712109) (lf 9664315408))) (node (node (node (lf 1171471) (lf 14631157850) (lf 1171471) (lf 1171471)) (lf 133602945179827) (lf 12617996332616565440534) (lf 136904768684216)) (node (node (lf 14429659287) (lf 16913186902) (lf 14429659287) (lf 14429659287)) (lf 136901614280857) (lf 51133398294557) (lf 3391797)) (node (lf 53328528777241) (lf 56630687883271) (lf 1612345848116297798) (lf 3211625)) (node (lf 10994736873683535806474) (lf 44535523123217) (lf 62129722695729) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155503644696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 53331750395921) (lf 13577380161132188794928)) (node (node (lf 96216999387275) (lf 15704899690) (lf 96216999387275) (lf 96216999387275)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 2072763)) (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628641944) (lf 12839366271999003951132) (lf 3277113)) (node (lf 53328528744465) (lf 118210990497927) (lf 128108608413863) (lf 3441003))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 63227757764691) (lf 1666395641519685682)) (node (node (lf 936828446616682632) (lf 133053121708086) (lf 936828446616682632) (lf 936828446616682632)) (lf 12685090997) (lf 53332287332377) (lf 1056863)) (node (node (lf 972878684850667668) (lf 16107044965) (lf 972878684850667668) (lf 972878684850667668)) (lf 4094124085) (lf 6510338139) (lf 3260741)) (node (lf 1482921) (lf 14027399305) (lf 108807751488355205353373736) (lf 3506547))) (node (node (node (lf 1812062219) (lf 12483584058) (lf 1812062219) (lf 1812062219)) (lf 96218677297294) (lf 1744981) (lf 136905641320661)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 123709622493337) (lf 3482023)) (node (node (lf 102814874558603) (lf 16913350762) (lf 102814874558603) (lf 102814874558603)) (lf 4094107681) (lf 123709890961617) (lf 3424599)) (node (lf 127005875364007) (lf 5436448843) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 16241279011) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 14832803989) (lf 13872528070710125199416)) (node (node (lf 47830433718291) (lf 16643981390) (lf 47830433718291) (lf 47830433718291)) (lf 3825639449) (lf 12765570287955625000986) (lf 3309861)) (node (lf 990895282651873420) (lf 1745101) (lf 860261) (lf 3514795)) (node (lf 15637749927) (lf 44535523139655) (lf 132507057873069) (lf 126453501706256)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 62128917192721) (lf 132507057660081)) (node (node (lf 11745222795) (lf 2064558) (lf 11745222795) (lf 11745222795)) (lf 3825639475) (lf 118211594469526) (lf 1925339)) (node (node (lf 118209782145159) (lf 16913219674) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 123709890977949) (lf 3522875)) (node (lf 352291) (lf 1646665) (lf 1044962122311188646) (lf 3178861))) (node (node (node (lf 11208351879) (lf 15369207836) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 63227757748243) (lf 134706483585203)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 103972048106303450790821912) (lf 1056889)) (node (node (lf 50029725442067) (lf 16643981413) (lf 50029725442067) (lf 50029725442067)) (lf 4094074909) (lf 6376087631) (lf 3211591)) (node (lf 1876149) (lf 8560262142083443769480) (lf 136904835915977) (lf 3277173))) (node (node (node (lf 5033385995) (lf 14362632278) (lf 5033385995) (lf 5033385995)) (lf 3288670225) (lf 6241853525) (lf 139104933028021)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 136904298930329) (lf 3326223)) (node (node (lf 14698111115) (lf 136355683172466) (lf 14698111115) (lf 14698111115)) (lf 1441222253529727024) (lf 15101264080) (lf 3178841)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 130307900334251) (lf 3539327))) (node (node (node (lf 95118293049483) (lf 2064419) (lf 95118293049483) (lf 95118293049483)) (lf 63225878470707) (lf 48934106587207) (lf 136905641238713)) (node (node (lf 47832446984211) (lf 14362124374) (lf 47832446984211) (lf 47832446984211)) (lf 8120639513) (lf 121510733439131) (lf 3326247)) (node (lf 10335993998) (lf 1630279) (lf 1908965) (lf 3342691)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 139104127393965) (lf 136349106503696)))) (node (node (node (node (lf 1105927) (lf 16912678936) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 132506252353737) (lf 132506990543024)) (node (node (lf 44531361898505) (lf 117659958689846) (lf 44531361898505) (lf 44531361898505)) (lf 4094107701) (lf 48934106603545) (lf 16980549869)) (node (node (lf 48930482233367) (lf 128657893703776) (lf 48930482233367) (lf 48930482233367)) (lf 1414163272302936090) (lf 139103322218701) (lf 3440961)) (node (lf 1400995) (lf 5973352521) (lf 1908841) (lf 3285391))) (node (node (node (lf 13356032135) (lf 133051376877596) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 118211795902611) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 31339772796967) (lf 119311441764505) (lf 3162371)) (node (node (lf 50031738707979) (lf 128658296356966) (lf 50031738707979) (lf 50031738707979)) (lf 103916399599773) (lf 53332555800609) (lf 3408207)) (node (lf 56628540137479) (lf 50033081278475) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 10403045515) (lf 15033720928) (lf 10403045515) (lf 10403045515)) (lf 97318524526737) (lf 14564368595) (lf 9298262528114529304756)) (node (node (lf 117108525670547) (lf 14630469710) (lf 117108525670547) (lf 117108525670547)) (lf 101167352037526) (lf 9150593986187843240088) (lf 3244315)) (node (lf 51129505521691) (lf 581699) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 3825541159) (lf 14832738507) (lf 1062978719843958954) (lf 11678122000))) (node (node (node (lf 112711552966797) (lf 1425475) (lf 112711552966797) (lf 112711552966797)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 136905574121656)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 53332555817045) (lf 3211569)) (node (lf 10335993998) (lf 56630687948871) (lf 57731273482311) (lf 3457383)) (node (lf 58827831877675) (lf 44535523155985) (lf 9298240007367613317292) (lf 10939990040)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 1008921229187940496) (lf 64329148555347)) (node (node (lf 114908697059469) (lf 15369420854) (lf 114908697059469) (lf 114908697059469)) (lf 93091568025198314593337364) (lf 66526426882121) (lf 16980484285)) (node (node (lf 119307280507029) (lf 16913268832) (lf 119307280507029) (lf 119307280507029)) (lf 12550824107) (lf 139103053652125) (lf 3547567)) (node (lf 1384611) (lf 14564270279) (lf 66527500755017) (lf 3506545))) (node (node (node (lf 756688309946753158) (lf 1425571) (lf 756688309946753158) (lf 756688309946753158)) (lf 792729753094504590) (lf 1089990970954121427) (lf 66528305913909)) (node (node (lf 10403094675) (lf 133053390143546) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 136903762043081) (lf 3293443)) (node (node (lf 10537361547) (lf 16913317990) (lf 10537361547) (lf 10537361547)) (lf 1135011022429913244) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 127005338443943) (lf 120410282221707) (lf 1925227) (lf 3219847))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 14832836821) (lf 66528306077753)) (node (node (lf 954862087519248530) (lf 15435874382) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655849) (lf 1794139) (lf 3178789)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 1053968771944571042) (lf 3318163)) (node (lf 7046897705) (lf 14027432077) (lf 13429720636300764741676) (lf 117657408552976))) (node (node (node (lf 43431850270731) (lf 15033811040) (lf 43431850270731) (lf 43431850270731)) (lf 102816485367955) (lf 119311441748119) (lf 1121530463204868280)) (node (node (lf 100615582834823) (lf 123159932829786) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 51133398229021) (lf 3359031)) (node (lf 2214830097) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3228009)) (node (lf 102816082665643) (lf 62128917192783) (lf 62129722499121) (lf 10201096216))))) (node (node (node (node (node (lf 1138823) (lf 10201374744) (lf 1138823) (lf 1138823)) (lf 129204361715851) (lf 62128917192777) (lf 13577380161131920359472)) (node (node (lf 9731956871) (lf 16107552880) (lf 9731956871) (lf 9731956871)) (lf 8929043885775664726162) (lf 118761685926038) (lf 1990891)) (node (node (lf 12282159239) (lf 131956025983066) (lf 12282159239) (lf 12282159239)) (lf 1116994424494424216) (lf 123709890978005) (lf 3359035)) (node (lf 6509830169) (lf 127008023044231) (lf 127008828350631) (lf 3457387))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 63228026200147) (lf 1666395090623021106)) (node (node (lf 936845489248256140) (lf 136351656640566) (lf 936845489248256140) (lf 936845489248256140)) (lf 12416622741) (lf 66526963769417) (lf 25636634718)) (node (node (lf 972878684850667656) (lf 16108003440) (lf 972878684850667656) (lf 972878684850667656)) (lf 4094124077) (lf 6510338135) (lf 3293509)) (node (lf 1876137) (lf 15638143177) (lf 136905372803303) (lf 3539315))) (node (node (node (lf 2885804043) (lf 639011) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 5973385299) (lf 136905641320629)) (node (node (lf 14161207443) (lf 14630469699) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 136903762026649) (lf 3514795)) (node (node (lf 12550627475) (lf 133057014022256) (lf 12550627475) (lf 12550627475)) (lf 4094042145) (lf 123709823844560) (lf 3473751)) (node (lf 127005338427527) (lf 6241755211) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 63225610018867) (lf 16443416725) (lf 13872528070710125068344)) (node (node (lf 30238247673863) (lf 2064462) (lf 30238247673863) (lf 30238247673863)) (lf 8120639541) (lf 12765570287955624935450) (lf 3326245)) (node (lf 8117414155484147122316) (lf 1876173) (lf 893029) (lf 3539297)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 139104396091597) (lf 128652524994576)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 11745222791) (lf 102266795671606) (lf 11745222791) (lf 11745222791)) (lf 4094074931) (lf 1777753) (lf 1925307)) (node (node (lf 7896026202252887867526) (lf 15033213024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 32439015923739) (lf 139103053766813) (lf 3277117)) (node (lf 417827) (lf 5436416071) (lf 1044962122311188646) (lf 3244397))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 63228026183699) (lf 16309313715)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 16443154581) (lf 103972048137830297449857048) (lf 8657969249)) (node (node (lf 50029725442059) (lf 16644874360) (lf 50029725442059) (lf 50029725442059)) (lf 4094009373) (lf 6376054863) (lf 3342663)) (node (lf 1026919682631073954) (lf 1663051) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 5033517067) (lf 14630469667) (lf 5033517067) (lf 5033517067)) (lf 7583703081) (lf 7852466261) (lf 136905641074869)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 136903761928345) (lf 3162391)) (node (node (lf 14698373275) (lf 16913416306) (lf 14698373275) (lf 14698373275)) (lf 1441222253529727008) (lf 123709823844560) (lf 3211609)) (node (lf 8486322021408760414342) (lf 5436448781) (lf 15906726059) (lf 83572547584016))) (node (node (node (lf 112710479093899) (lf 2064547) (lf 112710479093899) (lf 112710479093899)) (lf 63225610002451) (lf 48934106587159) (lf 136905641107641)) (node (node (lf 47832446984199) (lf 15369683030) (lf 47832446984199) (lf 47832446984199)) (lf 94300641405253634983526424) (lf 14698569883) (lf 3162411)) (node (lf 1261718) (lf 47834058006599) (lf 1941733) (lf 3359079)) (node (lf 15637881001) (lf 1712209) (lf 9298240007368016167084) (lf 16912613392)))) (node (node (node (node (lf 1543626759) (lf 10469269532) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 123709085524113) (lf 132506722107568)) (node (node (lf 44532435656719) (lf 119858981978166) (lf 44532435656719) (lf 44532435656719)) (lf 3825639445) (lf 53332287348809) (lf 16980549853)) (node (node (lf 48932092846103) (lf 131956428636256) (lf 48932092846103) (lf 48932092846103)) (lf 1414162721943142426) (lf 123709890863261) (lf 3473729)) (node (lf 1466531) (lf 7047094345) (lf 66528037642343) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 136349911810076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 133605361377491) (lf 2007157)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 31339772796951) (lf 123709622509769) (lf 3187075)) (node (node (lf 10404224881745549475850) (lf 131956831289446) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 139100905971869) (lf 70925010313297) (lf 3440975)) (node (lf 10846928731713944436742) (lf 58829174300683) (lf 8855486620552901755048) (lf 3424633))) (node (node (node (lf 11476787339) (lf 1876131) (lf 11476787339) (lf 11476787339)) (lf 132503030849709) (lf 14832804051) (lf 9298276040562678857908)) (node (node (lf 99516339658901) (lf 15033172046) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 9150562459341049888920) (lf 3375389)) (node (lf 85835946946058649289785356) (lf 614467) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 7046766631) (lf 15906480331) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 918828891648401546) (lf 1425486) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 12617996333166656897046) (lf 136905573990584)) (node (node (lf 10268893319) (lf 133055269191766) (lf 10268893319) (lf 10268893319)) (lf 136901614297257) (lf 53332555817037) (lf 3162419)) (node (lf 18143888220177) (lf 47834057990151) (lf 57731273482279) (lf 3506535)) (node (lf 58827831861259) (lf 53331750412361) (lf 1974385) (lf 11678187544)))) (node (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 1080978823225868432) (lf 64329148424243)) (node (node (lf 114908697059465) (lf 126456051843126) (lf 114908697059465) (lf 114908697059465)) (lf 12416622771) (lf 48934106505241) (lf 139104664527069)) (node (node (lf 119309428007061) (lf 15435874405) (lf 119309428007061) (lf 119309428007061)) (lf 12550758555) (lf 9298167940976811344028) (lf 3178821)) (node (lf 1417379) (lf 15638012103) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 981902380739747986) (lf 13724904574675183108148)) (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 119311441666201) (lf 3326211)) (node (node (lf 12550643867) (lf 131957099724906) (lf 12550643867) (lf 12550643867)) (lf 1135011022429847708) (lf 106390194929471084095537184) (lf 3277139)) (node (lf 100616656707719) (lf 119860459298954) (lf 59930565173291) (lf 3416479))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 16443449557) (lf 66528305946681)) (node (node (lf 954862087519273109) (lf 15704342606) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825655833) (lf 51133398278219) (lf 3195173)) (node (lf 846763051944411276) (lf 1679561) (lf 1089997568963535010) (lf 3375457)) (node (lf 11879653543) (lf 15906611405) (lf 13429734148748914294828) (lf 119856431841296))) (node (node (node (lf 43431850270727) (lf 1425509) (lf 43431850270727) (lf 43431850270727)) (lf 102816619585683) (lf 119311441649815) (lf 2072819)) (node (node (lf 118209782161559) (lf 14630559834) (lf 118209782161559) (lf 118209782161559)) (lf 833265998702641304) (lf 53332555767837) (lf 3424567)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3309929)) (node (lf 96218878664843) (lf 53331750412305) (lf 62129454063665) (lf 10201186328))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a4a9c2510fa9 0x15ea4aac3fd0a52 0x15f24abc35506b6 0xdaa4acc18b0322) (w 0x254c303495b8742 0x1dbe3e1876e92a7 0x257648985971235 0x1c4a4afc4ab1015)) (q (w 0x12ac40749618f86 0x1c6a4b1c949122e 0x257c489471b8d92 0x1ee43db495f9276) (w 0xd4c332871512cb 0x259e12883528e2b 0xdaa4b4c55b0b11 0x1ee43b0496b897e))) (q (q (w 0x1d8633385430f6e 0x1a9a3dbc5970cc5 0x1ed2365c6cb0f82 0x1f0c3af496d8f86) (w 0x25c63e187c092df 0x150c4b9c6a70ebe 0x1c1e3e1870692eb 0x66c393875d0dc9)) (q (w 0x1dd24bcc35d12ef 0x25ee2c087758d8a 0x1a9c4b8c9710f69 0x1bf24bfc7b712fb) (w 0xb64169496d92da 0x260e0f285ba9303 0x1e5a4c2c3d312b5 0x1ecc3c749878f86)))) (q (q (q (w 0x66c2ee86e11313 0x17744c487229317 0x81412245dd86ba 0x241c27c8832840b) (w 0x26363e586a69313 0x263e35386c90f99 0x254a4c8c3291065 0x198430349538b2e)) (q (w 0x1d7c3cb83530a86 0x1eec37b46618e26 0x9d60cd82750dba 0xafa37bc10b02e9) (w 0x16142dc499385c2 0xaa432b4995873e 0x185c1ed86128caf 0x26660138040932f))) (q (q (w 0x266e1cd83a10915 0xa124cec39b0715 0x1c1c3894285853e 0x26862f08610933f) (w 0x1c8a4d1c5a70c25 0x26961ae875b0f66 0x19ea4d3c1c50b15 0x132c2a649a98982)) (q (w 0x26b607d81729357 0x21e44d7c0fb02dd 0x26ce42680129363 0x23400949b5811a) (w 0x26e64388841136f 0x26de43789b71119 0x26ee07d84bf0245 0x1c644dec7650ec5))))) (q (q (q (q (w 0x1ce24e0c541137f 0x133433e49c38f36 0x271620a854c8cfb 0x1bfa39dc7650e75) (w 0x1f0c3a846c38d86 0x1c2a4e3c75f0dff 0x1efc384470b8d8e 0x1c2e38587588e13)) (q (w 0x23f24e4c6b31161 0x214400949cb8d66 0x27064e0835090a3 0x4a4e6c86f0025) (w 0x2114009485590aa 0x273e09d813d108b 0x1c0a3e3c7c70d4d 0x14441b5498f931e))) (q (q (w 0x12d44b549d18a2a 0x274e21b848292d7 0x2756296852f11d1 0x275e295852d11a5) (w 0x276646b852711a5 0x2764294852f11d5 0x215e42b801293b3 0x53400949db86d6)) (q (w 0x14bc42688e90292 0x1f0c37e49dd8a5a 0x1b1e36387008dfb 0x1d023a2c7b90e89) (w 0x277e3da87418f86 0x1cda420c8410025 0x7fc12049e18e8a 0x225417088f893c7)))) (q (q (q (w 0x279e0e282d693cb 0x226444a8499114d 0x27ae3a0875e93d3 0x246a4f6c4c10ced) (w 0x6ba4f7c89905c2 0xd72426c8ef109a 0x21bc0d749f18e3e 0x1b04373486f9266)) (q (w 0xa5c4bb46c18336 0x2340b8429786ba 0x25de079816e8dcf 0x190c33b49f3828e) (w 0x27de4df835093eb 0x121a4fcc14f02e9 0x65c16b49fb8872 0x51c42849fd8326))) (q (q (w 0x5d24ffc14f0296 0x280e0a58a01811a 0x1cca502c14902dd 0x28263af8a078f86) (w 0x1d4a505c41513a1 0x28363a187538f7e 0x103c2a34a0f89ca 0x192c2d889d106d6)) (q (w 0x23e2508c6770cf6 0x282c4514a138d5a 0x19ca505c89d1152 0x1ab448d4a158c86) (w 0x16ac2c84a178d66 0x1dd43a34a19837a 0x287616c86769437 0x164250fc7b90e6d)))))) (q (q (q (q (q (w 0x7141224a21838a 0x289621489029447 0xca441c4a279272 0xd444b087c09453) (w 0xca44174a2b8d4e 0xca445e4a2d916e 0x165c2bf4a2f906a 0x28ce41e80129463)) (q (w 0x3724fec9fd0025 0x57605e846502ba 0x2452424c8490025 0x267430b4a358aa6) (w 0x147419c8166933b 0x28e621a8486946f 0x16e20e6c1930399 0x28ee30a86130746))) (q (q (w 0x19d23e5c7650f95 0xb4a51ec56d0ae2 0xe9c30b4a3f84fe 0x1b143cc4a418742) (w 0x21e424c888a9487 0x15bc1ed85f4948b 0xc140d28302948f 0xc163dc87a28607)) (q (w 0xc023cfc7c30f3d 0x5c23e1c1a30352 0x149446a4a4980ae 0x40c0b74a4b8a52) (w 0x293e09d816e949b 0x294608481030025 0x2812529c56f0be5 0x1c4c1a74a058206)))) (q (q (q (w 0x295e070817294ab 0xd3c52cc99f0625 0x235c29688fc94b7 0x297e3dd86b494bb) (w 0x29860cd80050dba 0x199a531c6390ccd 0x1efc3d04a658956 0x1e843df877094cf)) (q (w 0x29a61d4803e8f43 0x250a535c02b02dd 0x1ad40024a6d85c2 0x5040b846b58d6e) (w 0x29be0a488548d6f 0x25b6161896d0cd1 0x9141218221041d 0x64c0ca824494e3))) (q (q (w 0x204a538ca7114e7 0xc5253ac2df05c2 0xb84438499f933e 0x292e5258a5c94ef) (w 0x5ca364c6c90e19 0x3840b7470d8212 0x29961718a6494bb 0x5d253cc0c702dd)) (q (w 0x15ac2af4a7b81c2 0xe8c20e455f8332 0xd4a53ec6130c2a 0x261c3994a7f85c2) (w 0x1b1636287168e67 0x261e352832914b5 0x261a362c6c50f31 0x16c524479984da))))) (q (q (q (q (w 0x292622f8652930f 0x90252dc79b0f0d 0x902540c2230452 0x16c1224a8383be) (w 0x29cc41e4a8594e2 0x9b41894a738026 0x1e0e3df8782950f 0x2a2642a85291091)) (q (w 0x1e12306c60d0be1 0x18842e187a30f72 0x2a2e12386168f47 0x1cc239ec7bb0e79) (w 0xea405547318f76 0x259e3528966951b 0xe2a547c7410f2d 0x12342438a91873a))) (q (q (w 0x1ee63dc87729527 0x152254ac50906d5 0x16c0b84a978962 0xc401a848c9533) (w 0x2a7622e836a9537 0x2a7e1ec899b090e 0x1522550c14902e9 0x7ac2dc4aa388ae)) (q (w 0xdaa552c6110c2a 0x12dc1b54aa788be 0x13241b54aa98962 0x2ab613282d69557) (w 0x1952557c1a3060d 0x2ac6339867b0552 0x199a559c5071529 0x5340b84ab58942)))) (q (q (q (w 0x2ae631b8672956f 0xb6455dc5950cf5 0x19dc0f785b6957b 0x2a641224abf8ce6) (w 0x2b0610382449533 0x732561ca5b0b8d 0xb5c562c2d303c2 0x1fd63fa8012958f)) (q (w 0x2b2646d852d1201 0x1c7a565c52d10f5 0x1c7e1ae800514be 0x242a52fcacb10ed) (w 0x121a565c8e50a5a 0x6740094aa39546 0x21442968848833b 0x2b3e20a836a959b))) (q (q (w 0x2b4633985711561 0x224a569c08302e1 0x200a56ac8970a5a 0x152256bc7ff0a5a) (w 0x135c56cc54d07b2 0x234a56dc35f06ca 0x27564ea88d50a56 0x2b7643b852f10f1)) (q (w 0x2b7e424852f1365 0x2b862a583a10a91 0x4c44124ae38a16 0x15ac2ae4ae591d2) (w 0x2b9e1ce83888abb 0x14824fbc9f70a7d 0x150a28fc51f06ca 0x1d943ce4521881a))))))) (q (q (q (q (q (q (w 0x2ba614082d68f3b 0x19da575c437090d 0x157a576c67303de 0x9e41694aef8b0e) (w 0x2bce208854a95e3 0x25c635389710ccd 0x1f1257ac9730a7d 0x1a9c2718af78ea6)) (q (w 0xec41da871e95f3 0xe8c1cd859095f7 0x17ce1ef85f295fb 0x2bfe2e4830f0c4d) (w 0x150a580c5a70c2d 0x1c7a581c47913d6 0xdaa215c42b0846 0x185a582c4cb098a))) (q (q (w 0x19a41238b078b2a 0x2aaa584c2ed06a6 0x103c5674aab8986 0x184411685f2959f) (w 0x1e6c3ab4b0b8c2e 0xecc2e484e30f0e 0x184c2f5836a8f0f 0x8c0204b0d9482)) (q (w 0x912055c0ab014e 0x271c29f4a839506 0x1d943d249c789ca 0xfa587c7590c42) (w 0x1e743b14b1183da 0x1e764c782c08ec7 0xf9a4c7c08302d5 0x1d22589c5431412)))) (q (q (q (w 0x2c5616086c78d8e 0x1e6c3e4c7c90d4d 0x206a39cc3ed0e72 0xff4300479b89f2) (w 0x7042d5858a962f 0x2c6e1fb85429633 0x1f2e35387cb0e91 0xd723e2c7c50d4d)) (q (w 0x4943fb47298e52 0x2c7e07f87f6963b 0x19ca590c3ef0a8d 0x25bc29e4b238c12) (w 0x1d943a447c18f82 0x25be1f783e68e93 0xc5c592c6c90f99 0x1c743814b278d4e))) (q (q (w 0x3ac171879c8e07 0x2cae4e885489653 0x2cb62418033090d 0x5ba597c18715e9) (w 0x123c2a44b3181ee 0x2cb41c584829667 0x2cde17b867a966b 0x151a59cc4b9157d)) (q (w 0x58c40d4b3b8972 0xf7c1ed8546967b 0x2d065918546967f 0xb4a5a1c5970af5) (w 0x78433d4b45818e 0x162a5a3c5af0b16 0x2d2e2d78b498382 0xe22391c72306b9))))) (q (q (q (q (w 0x16245a6c58b006a 0x16244c18592969f 0x2d462d386729307 0x1f525a9c67f1119) (w 0x7942db4b558312 0x2d661f7854a96af 0x1772393c72706b9 0x75c2d24b5b843a)) (q (w 0x2cd20ebc57b0b02 0x1f043534b5d8972 0x4ec04380128f83 0x1f5409e8a5102e6) (w 0x6040c489b11036 0x19da41ec46b107a 0x1d943ac4a51898e 0x2c9659286a68eb3))) (q (q (w 0xc4a3a8c9610ea1 0xbb458f4961964a 0x287c3b94a7794ee 0x25ce4b985408ee7) (w 0x287e3538af709c9 0x2bde2a5845d0a99 0x255258fc37507cd 0x169c3084b2586ea)) (q (w 0x2d8602a817296bf 0xdb41f54b6382de 0x78e0f1899896cb 0xa222aec1990ab9) (w 0x64c0e54289832e 0x19462b886508397 0x1952329c5710ca5 0x6642b046558ae2)))) (q (q (q (w 0xa1e0cb82868ac3 0x82a104c1950411 0x654107420b832a 0x8360ca820c841f) (w 0x26520e7c193039d 0x15c432b49958ada 0x17c62b785f08caf 0x16ea2dbc56d0b6d)) (q (w 0x15bc2fa45bb8ada 0x17be2b785ee8beb 0xa122dcc56d0b71 0x15c45244285832e) (w 0x7ee0c681fa9333 0x16823dbc6a90f6d 0x15a431f45a18aca 0xe061aa83808c7f))) (q (q (w 0x168a1ddc3570775 0x15942d245a38aca 0x19062b486408b4b 0x6da139c18f04e5) (w 0x159c2ef41b78316 0x10c61ac84308bbf 0x6e20fcc18d03f1 0xd541bf41b98316)) (q (w 0xdf61aa837c86ff 0x15522abc1910aad 0x6442ac45558322 0x28de03a8a368ab3) (w 0x1832524c6ab14c9 0x234560460d8ade 0x1486357852094cb 0x2c0a13ac18f04e9)))))) (q (q (q (q (q (w 0xd5c57d4ac18a4e 0x27de35989f695f7 0x10aa581c5291625 0x14944e3442b86b2) (w 0x284651e8a10938f 0x12330c6ad0cc1 0x1afc00246bd8d7a 0x1ae635c80048d7f)) (q (w 0x66a002c6bb0009 0x1b7c0cd46bb8dba 0x1b7e370819a8dbb 0x66a370c6e30335) (w 0x1bec14e419b8dca 0x1b8e390835c853b 0x1a9a1aec72506b9 0x1efc14e46a78f9a))) (q (q (w 0x1b663b286d8853b 0x1b6a368c71d0da1 0x1eec3b446db8e3a 0x1bee3dd872a8dcb) (w 0x1b4a367c7bb0d9d 0x1eec37446d38f76 0x1bbe3dd86ee8dd3 0x1b7235cc7bd0d71)) (q (w 0x1ef437146dd8f7a 0x1c763d9877c8dc7 0x12390c7b30f55 0x1ecc36f40058f66) (w 0x1c8e3d987228dbf 0xd72370c7950dc1 0x1d7435e435d8f2a 0x1c963ae87268d7b)))) (q (q (q (w 0x1bb2366c7110d99 0x1c4437c46ed8e22 0x1afe38886be8df3 0x4a0c9c1930025) (w 0x66400941a18342 0x6560ca80128333 0x4a0cbc1970025 0x216c009419f833e)) (q (w 0x1c9e43380128e23 0x4a395c8630025 0x21ac009475d9032 0x1da642f80128ecb) (w 0x6ba009c7d30025 0x3c0d7400b8016 0x4600881ae801f 0x15520d7c35b0aad))) (q (q (w 0xd6c2ac455586b6 0x6be2b181ae8aaf 0x155a2aac5630aa9 0x15ac2b045578ac6) (w 0x15860f289948ab3 0x254a306c3db0c19 0x286c2bd477d8d52 0xfbc208877c8f2b)) (q (w 0x1eae1d98b1e8efb 0x185a3d9c7530e69 0x294c11681a30b72 0xb2414247bb954a) (w 0x1efe065816e8f7b 0x1f36007800b032d 0x2be23e9c329069d 0xf7c30a48198766))))) (q (q (q (q (w 0x217e2f38aa490b7 0x16762ce859f12f1 0x11da431c6cb0e25 0xfb2433c66713be) (w 0x2834274486b93c2 0x2656095817092a7 0x8b452949df80f6 0x2d4250dc6110c2e)) (q (w 0xdbc38f4af98c8a 0x1440b04b1386ee 0x66258fc13d02e2 0x10fa5b3c1070202) (w 0xaac06d4b69818e 0x5bc0b081650176 0x1db635f876c96d7 0x1b025b6c51715e5))) (q (q (w 0x218c1a94b6f83b6 0x2dce389835096e3 0x9d25bac12b02c9 0x2c5194b7783b2) (w 0x29ea5bcc00f0022 0x42c2454a7b8256 0x2df6004815096f7 0xb4a5bfc07b02e5)) (q (w 0x2c2a5c0c2830202 0x9944c04b838b4e 0x2e163c185c29303 0x2be25c3c3870919) (w 0xde41f54b898986 0xdb41f34b8b80fe 0x219e0758866971b 0x15ec27187590eed)))) (q (q (q (w 0x22325c7c3b306ea 0x2e46440836b0a22 0x108426f8b8d0905 0x29dc1768b1c9727) (w 0x2e442a44b1d85b2 0x2e5e0758476972b 0x219a5ccc02d0325 0xdbc57d486785c6)) (q (w 0x18825cec3771737 0x1c943bf4b9f8c6e 0x1b743bd85a09743 0x1db63b685549747) (w 0x11d42e18a5b0e8d 0x10a41d983750aa6 0x2e9e0438172974b 0x2b725d4c10702e5))) (q (q (w 0x295a5d5c5490962 0x1d141f4847700f6 0x13a43ab87551386 0x39457d816f0256) (w 0x11dc1bb836f01c2 0x10a441d887f08ea 0x11143e5887710f2 0xfbc26287f7091e)) (q (w 0x2e542588b910a96 0x2d4c444888106d6 0x2e560958a5c94af 0xbb44b84bad88ee) (w 0x21ec341888c975f 0xdaa52bca571763 0x295c5c888811756 0x2e46095816294af)))))))) (q (q (q (q (q (q (q (w 0x184a5d5c5a7169d 0x1b143034bb38bca 0xc143aa46c586a6 0x2c3e58784e28eab) (w 0x4760b7811d02c1 0x5a40b280bd01b5 0x2ede017848c976b 0x16543084bb982e6)) (q (w 0x260c3be88829777 0x1cec3cb83e706da 0xecc443898d0d96 0x22142ac83ef081e) (w 0x222c44086810a96 0x223452b851516a6 0x120a3bec87b10ee 0x2efe1b68bbd8842))) (q (q (w 0x2d541a84bc189c6 0x184c30882470826 0x2f0e1f7861096ab 0x17242e182170bbd) (w 0x2de64408b78978b 0x12c058c0b10d7d 0x1ca41d985c709d2 0x138c1b7837709ee)) (q (w 0x1d4c3c1847508ee 0xecc3e387c50e8a 0x17841b58885088a 0x21fc44085d70bce) (w 0xe025e3c83b10ea 0xfa44aa8bc98036 0xff43e04bcb87fa 0x198c0ee85a08f83)))) (q (q (q (w 0x25942a9861d12e2 0x1dec3c78bc50f8e 0x206421386e30e46 0x16863e287830766) (w 0x61c24380fb0fed 0x154c2e1477b8a7e 0x175c2f088850766 0x6c35f872e978b)) (q (w 0xfa45e5842f008a 0xff427184e712aa 0x2f3607d84868e5f 0x2f3e28d851d06d5) (w 0x2f46095807b02d9 0x2f4e1fe883d0a81 0x2f2c4aa85750c01 0x1e0c39d87970b86))) (q (q (w 0x15d63e2898d0d96 0x2f1a5eac6c10f25 0x2bfc2744bc78852 0x109c217871e97af) (w 0x17242ec81f717ae 0x165c2a983710c02 0xdb400d89831106 0x221c1fe895507d2)) (q (w 0x20ec43a887f1102 0x28ca5ecc3b31116 0x2cb40b8816500a2 0x11a443c881b01aa) (w 0x1084214812b0262 0x1d4c1d9881909ce 0x1cb45e440d58f8a 0x14cc37183e907ce))))) (q (q (q (q (w 0x77c30b4bdb894e 0xf9c2d583ef0b16 0x120c06c836d16f2 0x2e4427440d988d2) (w 0x2f1a5c8c42108b6 0x2e4406c8879148a 0x220c06a84f91036 0x179c2f48bc506d6)) (q (w 0x220434a869d0d36 0x1f245218bd90766 0x1d4c3c1898d0e76 0x21cc3e383050f8a) (w 0x1a0444285590d0a 0x1fda06ac67f1112 0x21e44d8877b0956 0x139c21084290256))) (q (q (w 0x1f143a983b31032 0x2f5a06cc98d137a 0x14cc5ed8b930aa6 0x11ac27a84f70766) (w 0x165453b86688ef7 0xdb41f383ef0c22 0x1fda53bc4870906 0x26c45c9c34f030e)) (q (w 0x116c5c88323163a 0x1084274812b08d6 0x2c7453c8442963b 0x29dc21084e90256) (w 0xecc43a887f0ef6 0x259418286a70e36 0x1f143c187530f8e 0x206c279898d0e76)))) (q (q (q (w 0x21ec44480d909f2 0x29de5d684e881b3 0x29e643c8a450852 0x290c5ec80d501b1) (w 0x1e0c4c6873b0f92 0x1d4c53c8559060a 0x222c3e387450f8a 0x21cc34088850766)) (q (w 0x21ec33f88890d0a 0x4ac0988b3c81ab 0x13a430e8bae81b3 0x25ac23087f701b2) (w 0x1a6c2f385c306d6 0x221444085d70d3a 0x1d4c34288730d02 0x19fc44487c50f06))) (q (q (w 0xfc42d040d9891e 0xd3a2d0c53d07ee 0xc8c1768b1d830e 0x117c25a86a30fee) (w 0x16541ee8610896b 0x2664157866302d2 0xabe24786a30c6e 0x150c2d583ef1549)) (q (w 0xcdc5bc883d16aa 0x136c15783230672 0x13e440d84b506d6 0x123c06c85a109e6) (w 0x2f642fb8a7901aa 0x1e0c39d89bd1486 0x1d1418289650ea6 0x1f144c687c90e36)))))) (q (q (q (q (q (w 0x21cc1d986a70f8e 0x1a1444488850ab2 0x2204446867f0d02 0x222c43e887510fe) (w 0x14c406ac87b10ee 0x2f044aa40d989ba 0x26344de8bd2855f 0x1f0452284ab0fee)) (q (w 0x1a0444244b59116 0x2f5a59ec88d14f3 0x11c0fc86bf085e 0x176c1bc85530b92) (w 0x15d44aa83e917b6 0x20ec24c8b3d0766 0x1f1c18287590e76 0x1cb439487c50f06))) (q (q (w 0x13dc39186f10dc6 0x3641c6887510fe 0x13d444583fd131a 0x74c0cd4b55896a) (w 0x1edc2be86070c76 0x2f2c2ed85970aa6 0x25943dc83fd0aea 0x15d63e48a430f8e)) (q (w 0x11dc27480450161 0xfa400d85750852 0x2d5459e83b312aa 0x1b8c39287290e5a) (w 0xe3425a84f709ea 0x1cec3a4875901b2 0x21d443f83fd131a 0x110a058c88b1076)))) (q (q (q (w 0x3662458483018e 0x1a0444644b58706 0x1ede09589b08aeb 0xe0c4d8c5a90b11) (w 0xecc3db84e696ab 0x126425587f7167a 0x1ede445898d0eb2 0x1edc2ba85a11109)) (q (w 0x21d443f898d137a 0x21ca2d0c0b11116 0x1a0434288850ef6 0x1cec3ac83050f06) (w 0x21fc4c687c70f8a 0x1684446888b10ea 0x3522d0ca45091e 0x2f142ac888316aa))) (q (q (w 0x186c26e85310bc2 0xe7c06c477b911a 0x3541b084bf0c22 0x14c441e854307de) (w 0x150c1f78b08897f 0x1dec25f87f7030e 0x26344de861b09ba 0x15642c444bf9116)) (q (w 0x3542d4877b8d02 0x11d41ba836d1106 0x1e0c25f88790852 0x1f143a4871b12ca) (w 0x14c44c686a70f8e 0x221c446861b09ba 0x1622058c5a10162 0xe6c30840d58706))))) (q (q (q (q (w 0xe8c30944bf873e 0x2f241f345a18c2a 0x5c1f647b787d2 0x222241ec37708f2) (w 0x18fa058c0b116a6 0x2cf633186690532 0xf9a5c8c0ff0915 0x1afa5d6c3cb078e)) (q (w 0xfac1f38049002e 0x2f16341887a975f 0xf025e3c36d0b11 0x1d6c28143c187ae) (w 0x2e421845038e46 0xeea3adc6230c42 0x1261f583e70092 0x2d6a1ddc10d170d))) (q (q (w 0x165c300860707a2 0x2e1e1b6848a96b7 0xf1e1e883c70b85 0x1e0238ec71d0f1d) (w 0xbac3344bc98d82 0xd3c4df853e9797 0x22340588bc497a7 0x164c1cf858a8163)) (q (w 0x2eee5dd857a978b 0xdaa5ecc3870915 0x1c4c1a94385870a 0x2f7606482d297b7) (w 0x11d25efcacf0a95 0x2a5c5ef4be186ea 0xd841cd80d897c7 0x12d61b084b497cb)))) (q (q (q (w 0x2f9e1af85a91435 0x1df25f4c4210c49 0x2bea3becae10d06 0x11ec2498beb86ee) (w 0x4b40b780e108ee 0x1d4c27284e30256 0x10a43e387c50e8a 0xe34445883b10fe)) (q (w 0x2fbe5f2854c97db 0x21ec5f68879096e 0x274428c850b1036 0x2234440877d09e6) (w 0x19fc44480b110fa 0x2ec06e40b1911a 0x7ea3bec1270252 0x27c20fdc6df0de2))) (q (q (w 0x168a024c0490e62 0x1ec0b846df9742 0x162401a81ca8e63 0xa7c1444ba18b16) (w 0x7245f6c2d705aa 0x123c33b4bf1820e 0x1ec5b24bf385b2 0xdaa5b2c1750916)) (q (w 0x12cc1b54bf58b62 0x16b406a4bf7897a 0x16241ce8b4e81ab 0x133c263836a97f3) (w 0x2ff62318ab097f7 0x256a5ffc5a716a2 0x2ac24adc45d07b2 0x1842600c3610b62))))))) (q (q (q (q (q (q (w 0x76c36f45e38bc6 0x78416581ca8dbf 0x72e245858f0062 0x300e32682f30ce9) (w 0x2ac2602c4490e51 0x7e2558c3610746 0x1882377c6bb0dde 0x1622603c7c7060a)) (q (w 0x9fc16b4c098b2a 0x303617986769817 0x2de2607c2ad0ca9 0x16bc59b4c11968e) (w 0x184c0f3867a9827 0x295a60ac5e10b66 0x1afa52bc36106ca 0x13a439480450266))) (q (q (w 0x305e00d842906de 0x306619b833916f1 0x3064351864b01b1 0x1a144398c1710f2) (w 0x13cc27a84f91036 0x222441d887510fe 0x1cba60bc36d09ba 0x20643e084290722)) (q (w 0xfa42eb85d9182e 0x221c1fe89550c02 0x21d42b985a70b5e 0x21f41d980b11076) (w 0x1b2c3cb8595111a 0x22144c687590e76 0x1cbe4448bb10aea 0x2f5c0fb842f0d7d)))) (q (q (q (w 0x13d4342872910e6 0x20ec43a887f09ee 0x2ef440c483b8b92 0xde41b888791076) (w 0x154c2bd836d06ea 0xc143c1872f1106 0x1f1c3e287590f72 0x22141d98889131a)) (q (w 0x223443e8bb10aea 0x17a4608472f8b2a 0x18041c986de977b 0x221c1fe89550c0a) (w 0x21d443f85d7177a 0x2e3236fc5730cb2 0x21d6308858907de 0xdb460b81e10b1d))) (q (q (w 0x221c1fe895507d2 0x19ec32686df10ea 0x2e3627a84f70ce6 0x9b443882f91725) (w 0x18dc16c86230616 0x1a1443986730cf6 0x2e3444185530b92 0x1cec3ac83050f06)) (q (w 0x1f1c3e287130f2e 0x156444486cb131a 0x2ec42ba88850766 0x1cbc058888d10fa) (w 0x21d643a8886971b 0xdac1e186df055e 0x10a4213887901aa 0x20643cb873b0eb2))))) (q (q (q (q (w 0x222444086cb131a 0x15d444283b30ab2 0x192c5c6887d1762 0x2c439786730c9a) (w 0x1a1443942af911a 0x19cc31b8623061e 0xc143c184e70b92 0x26343e387c50eb2)) (q (w 0x2e3415788830aa6 0x2224058888d0e5e 0x2ec42ba88850766 0xdd406c8878855f) (w 0x2cac44646df86da 0x2c42d682af1102 0x2c845e383e68e5f 0x1cec214881909e6))) (q (q (w 0xabc3978889131a 0x15644428bb10766 0x25bc59d48738aea 0x3540e589d106da) (w 0x263439d887310f2 0x22141d985591102 0x19ec4468bb10aea 0x72e05882af0e5e)) (q (w 0x85c0eb871d0bbd 0x17241cb83cd0bf2 0x1e0c1f3857b0b86 0x1f1c3e2873b0f72) (w 0x220c2a986df131a 0xecc1578a570396 0x196443f8575110a 0x22245d884dd0162)))) (q (q (q (w 0x206c60c86a28397 0x180427984f90bae 0x221c3cb83fd0f82 0x19ac2d385af0d96) (w 0x72c2478bb10b2a 0x21d2157c0b1111a 0xdb45bc89550bda 0x2fdc60185891696)) (q (w 0x22340e580b11102 0x17e64c6873b055e 0x15641578bf90395 0xfbc30b46df8aea) (w 0x25541f388870e3b 0x162c5d0836d03be 0x1cec36f85f90b12 0xabc2ba8559131a))) (q (q (w 0xabc1d98a78855f 0x29ea157c88d1762 0x3b457d45f980f6 0xabe157887c8dbf) (w 0x2f82397c1870a7d 0x1cbc43e48738852 0x13043fb86cb0ebe 0x26343a4887310f2)) (q (w 0x2ec424782af1106 0x1cbe05881cb1112 0xecc1bc83711075 0x6441d48758aa6) (w 0xf9c1f6858107ee 0x154c446872f10ea 0x1e0c2ba88850766 0x1cec3ac87b9060a)))))) (q (q (q (q (q (w 0x220c4c687c70f8a 0x22245d8887d055e 0x178e56785e2855f 0x21ca397c12b02dd) (w 0x1d6453b483b8f96 0x22141d9898d0e92 0x12e443c84290aea 0x2ec40e5848f055e)) (q (w 0x3032058c0b11112 0x2d1c5d041cb8c8e 0x15d612f8618855f 0x2c243ac3a117cd) (w 0x156c06a40b196a6 0x21fe279854881ab 0x1bd24aac103149d 0x2afa129c2530dba))) (q (q (w 0xdaa37ac3610c96 0xa4c320496f88b2 0x57a149c6210c4e 0x97c30a4a7780e2) (w 0x2c8624d8b9694f3 0x11dc23a801f06fd 0x1cb6371872c86ff 0x2cee125824f0d81)) (q (w 0x2d2e2cf81b30af9 0x121a1eac3d51539 0x18425bcc43b020a 0x10ec24343d787ae) (w 0x2e4e0f38616971b 0x13461af836509a1 0x286a02ec05d02e1 0x25f433443d787ae)))) (q (q (q (w 0x2e5e39287ae92fb 0x15ea5d8c4990a85 0x4040b74bbd872e 0x2f5e0fb85c8978f) (w 0x1e925f0c4550885 0xbf433d4c0d8e92 0xb9c3604c118b5e 0x19a42ff8352982f)) (q (w 0x26f44b287130a86 0x30664c687c70d96 0x181a60dc3ef12e9 0x1d8e20685210ec6) (w 0x5b260ec42908ed 0x10a423a4c1f8276 0x138c506847a9843 0x1c2e3858314941b))) (q (q (w 0x308e26489d10a95 0x9ce13986f90e51 0x19da058c0b110ed 0x118c1b546f98c9a) (w 0x309e359887c984b 0x2204611cc230a99 0x1ac44434c29984e 0x1ab44454c2b8162)) (q (w 0x2c461480b1185b 0x2aac6164c29911a 0x1524440840f0162 0x30ac6148acf0a22) (w 0x2c46138881111a 0x220636483148163 0x22361b583df0c21 0x1ad2613c5a70b11))))) (q (q (q (q (w 0x1af43d74c2984e2 0x30b633586109857 0x19d4617c45f0ca9 0xb5408082889863) (w 0x3e40b94c3385a2 0xe9c0f585ba986b 0x30e609884e4986f 0x64a61dc49b10f1)) (q (w 0xa5a61ec031018e 0x76410d83cf08a2 0x210210dc15b02b2 0xbb445342978276) (w 0x114607d87f8879f 0x114261fc05b0329 0x14c445389e90956 0xa5e09e829688a3))) (q (q (w 0x2f4e25582ed17a5 0x310628b851306d5 0x310e19282e5069d 0x2dce365832916e5) (w 0x2274008800f1081 0x311e1ff87d6988b 0x90a622c00b1889 0x97420e40898112)) (q (w 0x312e12e82409893 0x5d2626c2570481 0x912627c14901e6 0x81c628ca83039e) (w 0x30842148a0e98a7 0x2e605c8274941f 0x8fa13ac45d1529 0x178c5554a95841e)))) (q (q (q (w 0x97412145e38986 0x315e0de858a98ab 0x2da262cc13f02e1 0xffc5814b6988aa) (w 0xdd443588729607 0x10a44a9887290d7 0x13541b084d892a7 0x13665cb8b3c89ab)) (q (w 0x5a259ec89d1889 0x73a5cbc165017a 0xbc2454c4583ca 0x6f411f4c5b82e6) (w 0x317e114861498bb 0x21c4449808b188d 0x31861fe8892988f 0x5840b1822f00ed))) (q (q (w 0x27bc260880498c7 0x6c41224c6585be 0x2eee3ba8bba98cf 0x31a63c287b90af9) (w 0x18825fecbfd0ce5 0x18dc33c47a18f42 0x120c61e848a8cf3 0x68c12b8a3a987b)) (q (w 0x31a60d88c6898d7 0x27645448a051495 0x2a82636c08d011e 0x1a345384aa18206) (w 0x534544814f1536 0x31b44ec8a4b1542 0x267e4cf835093b3 0x5c452584ef13b1))))))))) (q (q (q (q (q (q (q (q (w 0x2f8424549d998da 0x2a2606281969497 0xb52550c4391525 0x64c1224c6d838a) (w 0x40c4284c6f832a 0x61c4014c718212 0xca40be835098e7 0x3196632889898eb)) (q (w 0x29ba4b3c18312cd 0x276443e4a6f829a 0x200408187f498ef 0x14a44ec887698f3) (w 0xa2416949d998ee 0x2fb40e681a503c2 0x31de3838312839b 0x24ba63dc26d0c49))) (q (q (w 0x1cb41be4c7d947a 0x299c312472d86aa 0x320613682be98ff 0x184425f83a70915) (w 0xe9c1cf848a9907 0x1a863508c0e990b 0x1234243802f1521 0x7340168bec9523)) (q (w 0x2e1e2478b86839b 0x321e016802f0b25 0x121a644c40111ad 0x26ca645c43508ba) (w 0x43a646c1070202 0x5d2087c007001a 0x41c5444c8f991a 0x162a648c2d505a2)))) (q (q (q (w 0xfbc5834c938b4e 0x3cc07b8850960f 0x325e0d88aac992b 0x2982119c233001d) (w 0x188a031c06300ca 0x16c430840658aa6 0x32661ba83ea94c3 0x252a64dc4010c0d)) (q (w 0x1abc58b4c9d8d62 0x7e435e86f2962f 0x3c00587268de7 0x65411f4c9f9256) (w 0x2c0c9800f0016 0x2c4224ca1801e 0x5ca651c8b5001e 0x329e07b8ca5811e))) (q (q (w 0x902654c14912ed 0x2e62655c203011a 0x2e66120823f00aa 0x328a4e3c429138d) (w 0x1a2c1434ca38022 0x80c0ca42878642 0x32860088ca0995b 0x13b627684570885)) (q (w 0x294a657c2571731 0x184c30b8cb187b6 0x3cc0a381749967 0x23404781a0996b) (w 0x32e607c816e996f 0x90c0ff808f0329 0xe2265dc257047e 0x3245e34cbd978a))))) (q (q (q (q (w 0x156c2c94cbf85ae 0x79c0f0823e9983 0x9141008a709987 0x331e2f48c6a998b) (w 0x33261ff840d11c1 0x912665c4f91071 0x10dc0a84ccd8386 0x33460858172999f)) (q (w 0x334e54881c50121 0x335648584ab1005 0x185a66bcc850b71 0x13e440f4cd9959e) (w 0x17843094cdb9162 0x23c0f081ce99bb 0xf9a66fc241047e 0xecc1f44ce18766))) (q (q (w 0x152c1ee816899c7 0x10ec5494ce58a2e 0x29360a38a4c99cf 0x23c045808d0025) (w 0x424047817499d3 0x33b608589fc99d7 0x27f2677c1c305ad 0x33c60858083010e)) (q (w 0x24f2679cccb1219 0x159431d886d0b3a 0x152456c852299eb 0xc84062828699ef) (w 0x33ee2a9889e99f3 0x10aa67ec375113d 0x91267fc3b50762 0x52c0b84d01863e)))) (q (q (q (w 0x341604782449a07 0x15ac1b1856d169d 0xd7c1b085229a0f 0x3426679891c8a47) (w 0x2cca685c52315c1 0x71c1214b3389e6 0x15642c54d0d990e 0x1522687c68f0d16)) (q (w 0x105c1b54d11899a 0xc41214d138822 0x345e5448d158056 0x157a68cc2d505a2) (w 0x2d5a68dc5d50d0e 0x2d5e33a8677074e 0x150268ec3650839 0x15c1074d1f87fa))) (q (q (w 0x7840d18cc30486 0x165c3014cc383ce 0x11d44f083e69a43 0xd845678be693c3) (w 0x263439d83e897cf 0x2e4a691c52d0766 0x2b3c2a34b938b66 0x1a8c15286749a4b)) (q (w 0xecc2734d278c9a 0x34ae20c836a9a53 0x34b62a4846319ed 0xe2a3d0c7a10af5) (w 0x34be22180d90012 0x7bc698c3a70b75 0x16bc2c54d338ce2 0x219e25088669a6b)))))) (q (q (q (q (q (w 0xcfa69bc5ad06d5 0x247219ec33d0352 0xce4351433f8d66 0xb7c5b84d39979e) (w 0x1f2269dc1870d66 0x28324bdc55312f6 0x291443e4a0d8852 0x22fc25087fa948b)) (q (w 0x229c25087f89a7b 0x3506045841e9a7f 0x1d926a1c3a30b75 0x28ea6a2c7f50942) (w 0xda6a3c1ab0462 0xde04781070386 0x20126a4c1931921 0x246a6a5c4990942))) (q (q (w 0x35366a588130936 0x353e47584ab1001 0x32fa6a8cad906d5 0xe8c6124d538202) (w 0x30962a68ad90a92 0xa8c31680cd0511 0xd841b2841e8c5b 0x64a6abc5471aab)) (q (w 0x23e26acc149029a 0x25126adcd4d1a9e 0x126c4694d5d8766 0xa8c1684d5f8ffe) (w 0x14241de84f09ac3 0x120c1cf8b34877b 0x245424d880c9ac7 0x204424d89189acb)))) (q (q (q (w 0x35a602b823e9acf 0xd9428885f10d45 0x35a66b482429ad7 0x35b61af8b051389) (w 0x10a460e8c0d0c4d 0x7ac0f28242981b 0x35c60818c6e9adf 0x19ea6b9c5b31965)) (q (w 0x28fa6bac483073e 0x31844514a3f8202 0x35de554854c98c3 0x270619481811381) (w 0x21026bcc4b704e9 0x4a26bdc0f301ee 0x4a62dc83a70756 0x2da2306c22d0c19))) (q (q (w 0x118c3504b6988fa 0x13b606584ec8d43 0x32322f9c56f0be5 0x352c6a74c8d8216) (w 0x353e07c8d7a9a97 0x30723e6c0110f99 0x3dc5d34c1d8a56 0x331e0d58cc69af7)) (q (w 0x33ba6bec2011899 0x14b43d54cef821a 0x2f961d08be48f57 0x3002439c52d10e5) (w 0x1bdc6474c0186c6 0x347e3578d1e991f 0x35d258ec6b31639 0xda437a4d75897a))))) (q (q (q (q (w 0x2fc60048bf08deb 0x1bca41dc52d1075 0x15b461246f3831a 0x2d5e51e8b56984b) (w 0x35ca69cc1ab1a71 0x1aa44bf4d738346 0x1e1e296878692ff 0x20f2586c1ab1619)) (q (w 0x1abc3e0483d8a5e 0x254e29689528f83 0x16725e9c6ab17a5 0x14bc4f0459d8aca) (w 0x33d631c8cf493c3 0x334a597c6b3165d 0x14bc5c74cd3805a 0x2c263568b08971f))) (q (q (w 0x3082590c5271641 0x14a468f4c218a56 0x31ae0d58c6a9a3f 0x20623e0c5290f81) (w 0x61c5e948198a5a 0x283e2958a0e97a7 0x2832435c52f10d5 0x14bc5d24a0d8a56)) (q (w 0x2d6e3548b5a974b 0x2eda651c8b51945 0x70c5f64bb78056 0x25a42ad8b4c9aff) (w 0x2d3610f897892d3 0x2df26c0c5530af9 0x360e0ba8b7d800e 0x1fba6c2c021036d)))) (q (q (q (w 0x208a6c3c8e707fe 0x83a6c4c7d107fe 0x362e11f8d69044e 0x15fa6c6c35f14a5) (w 0x4045784d8f86ea 0x1ec0d8824295e3 0x2ece2ca8bb29b23 0x2f1a1dfc3d3077d)) (q (w 0x35640ba43d38292 0x364e06482889ab3 0x36562b6856f0c25 0x24f26cbc37513c1) (w 0x122a6ccc8e706ea 0x6ec51d4d9b8716 0x36342dc4d9d838a 0x363609d8bc68b73))) (q (q (w 0xb5a6cfc1c516ad 0x364a6d0c1010506 0x364e0ba82d30546 0x15626d1c05b1731) (w 0x2f142dd4da58ba6 0x4040ca4da78b16 0x34666b48d189b53 0x426d5c4f316b1)) (q (w 0x165c4a84af195e2 0x2f745e34dad927a 0x4f40b84bdd8202 0x64a6d8c08d1b5f) (w 0x36ce0b7817300aa 0x6da6dac08b02e5 0x2f242d14db78dd6 0x32440e181928b47))))))) (q (q (q (q (q (q (w 0x4040838c6e9923 0x36e6156867498df 0xb42644cc890fc1 0x35c0b44a899512) (w 0x191c6cf82d09b77 0x165c4a64d9f84f6 0x443b24dbd9272 0x36fe497800b001e)) (q (w 0x2ada65eccbd0b25 0x30744754dc1811a 0x371648c8dc391fa 0x17226e3c08d02e5) (w 0xfbc3dd4dc98766 0x192632486348f77 0x121a6e5c10102e5 0x80411f4dcd88b2))) (q (q (w 0x37461d580409b9f 0x18826e9c0ff05a5 0x145c5544dd58852 0x3c00881989baf) (w 0x369a6ecc56b0016 0x9dc3e64ddb838a 0x377e00881929bbb 0x238a6f0c4590ca9)) (q (w 0x1c3a6f1c7eb0802 0x1164158470f8dc2 0x34fc44a4de588b6 0xccc13b83209a7f) (w 0x6fc6ee82d29bcf 0x2cec3944ddd8062 0x37ae34785589bd3 0xb526f6c4a11839)))) (q (q (q (w 0x19ea6f7c02d0056 0x19526f8c3a30742 0x379a6f9c28104ee 0x1b746db4145828a) (w 0x379e0f58da69b6f 0xb4a2dcc5b91965 0x7141684df5820a 0x1284075896c9bef)) (q (w 0x42c636496d85c6 0x2fc40e28cbc9bf3 0xb026fec5591bf7 0xbdc6ec4dff84da) (w 0x15344ec4e0185e6 0x381625c854c9c07 0x31e2703c08d0fed 0x1fd263cc46b0212))) (q (q (w 0x1da2704c101020e 0x248c008800f0016 0x4400581949c17 0x3c00588489c1b) (w 0xb42707c8db0022 0x169c5d04e1184f2 0x384e32186749743 0x23f270ac5531205)) (q (w 0x2b3a70bc8d70766 0x7cc11f4e198c96 0x12ac57a4e1b8362 0x276448c88110d56) (w 0x215427c88509c3b 0x2c42a4e1f8eba 0x1f3a710c00f0022 0x1da0bdc17f02f6))))) (q (q (q (q (w 0x5fe0b4816300a6 0x902711c6ab12e9 0x3896003802d041e 0x338e4508ce31125) (w 0x3882713c00f0025 0x2c3884e219222 0x38a6490800f0022 0x274a64fc011193d)) (q (w 0x195a4e9c39b0742 0xa640cd4e2b88be 0x31ea716c56903aa 0x309433d4c7b8852) (w 0x38c626686771c5f 0x27e1d2809f007d 0x5cc0b780bd0246 0x15b43394e3381e6))) (q (q (w 0x1441194e358ae2 0xecc49a405780ae 0x8ce1f583e906ea 0x34b62a486971a59) (w 0x38de35886ad1291 0x312a5b8c2e116e1 0x6a45574e398116 0x1c2e38584e6955f)) (q (w 0x2c7271dcc8d02dd 0x4f44d94e3d85da 0x5c2720cca71c7f 0x100c5a64e3f9c7e) (w 0x1c925a6c6070c06 0x1ec2721c4a3094e 0xa6c31f8e459676 0xd3c33486650946)))) (q (q (q (w 0x388c2ec8e429c8f 0x390e3e48a430c02 0x392612a82591099 0x30ca58dc4a71635) (w 0x7146f34e4b8c36 0x22c62c4de7934e 0x393e00e81b89c9b 0x2d3425186390cc5)) (q (w 0x394609d8976969b 0x15f2729c08b02e1 0x36162cb8b431b0a 0x9022eec3d10bb9) (w 0x17ec2e24e55840e 0x296c2e24e578616 0x321e6438cbc9cb3 0x26ca72dc13d15a5))) (q (q (w 0x169c33a4e5d811e 0x398620786149cbf 0x19dc55584c90b6e 0x133433b4e638cea) (w 0x34d60de8d349ccb 0x399e4d182271965 0x2132440c8810d4d 0x344a734c25b04ae)) (q (w 0x39ae2a685490a26 0x326a736cb6d160a 0x39444124e6f84a2 0x26cc0c1817d1002) (w 0x22c047808d0fba 0x39ce02d89b29ce3 0x1b2a60fc0f3183d 0x34547394e7593aa)))))) (q (q (q (q (q (w 0x1c4a739c0c30482 0x39de1a78e759cea 0x5f44008e411049 0x5cc0b880c30306) (w 0x2e541894e419ce2 0x39ee5c48ace9cf3 0x153273ec03114e1 0x39e41604e7f9a26)) (q (w 0xcdc19c884c9cf3 0x3a0e2018de89d03 0x30e2622c02d1889 0x112c3204c3989f2) (w 0x3a1e37486ba9d0b 0x2fa2744c5e91099 0x16c466c4be98c6e 0x3a3633f88f69d17))) (q (q (w 0x23ec44a88ad04da 0x5c407989b49d1f 0x1ad400a89b582de 0xb7416d82130d76) (w 0x4d4099834f0622 0x258438d86c90256 0x23a44eb86a71456 0x212c47688c50d06)) (q (w 0x3a3c47d8895115a 0x225473c88ac9d23 0xd3c38986fd0e0e 0x3a3c748880105be) (w 0x130c2a44e79912a 0x23d4748cbdf1d1f 0x1ab435888eb11f2 0x2582749c8ef0d66)))) (q (q (q (w 0x35c4eb81630256 0x31da4ebc6b711d2 0xb7c1a68713132a 0x213413689d71002) (w 0x95412c88f71d02 0x22c74982470cfe 0x38fa4ebce410fba 0x5c263bcc1f194e)) (q (w 0x22c6da8e3f9ce6 0x39e44eb8e410fba 0x22b444a88fb1d26 0x23409d89b293af) (w 0x31de6538c77136a 0x3972739c67f11f5 0x5bc0b9813b027a 0x39cc47b8dff01c2))) (q (q (w 0x91c1a987130dfa 0x39e640082df1d26 0x397271fce3f02e5 0x39760b781730276) (w 0x74c35d86b50086 0x38407180e71902 0x1a9c3ce8d3b0e06 0x23b446289d911d6)) (q (w 0x3a0613682df1096 0x397409d80bb02c5 0x38fc047808d1366 0x225463b8e791cbb) (w 0x39e645689d70646 0x284749c46102d1 0x2862a4854b1a26 0x31dc400818711d6))))) (q (q (q (q (w 0x38fc72087dd11de 0x39e472087dd0116 0x27624ebc9d70646 0x2a1c7464e3f8a96) (w 0x225465389b50256 0xd44389870711f6 0x22b44eb88250652 0x344447c4e79848e)) (q (w 0x39e435986ad11d6 0x152c2628d129a23 0x3a364758e798a92 0x344472081810fba) (w 0x34464eb882511de 0x2a1c74ac68315c9 0x1c1c74bc67f11ee 0x1c1c74b88fa9d33))) (q (q (w 0x225416f834b0e26 0xca4688880102f2 0x91c45689d7104a 0x25844ee88d29a23) (w 0x26d665389b50256 0x3a5416f879912c1 0x23dc13689b51002 0xca447d88951ce6)) (q (w 0x1e6645689d7104a 0xa9466f82230675 0x184c4d185b31cc6 0x185234ec69d0d32) (w 0x2d024dac6a31c32 0x26d434a85e71556 0x23ac47c88f50d3a 0x23bc35986ad0d62)))) (q (q (q (w 0x1a7668889d711f6 0x6043ee8e8d1001 0x1a743cc8e4102f2 0x1a764eb882511de) (w 0x30c4d5810f02a1 0x142c6da841702e2 0x1a7447d88ef13a2 0x218c58e47998116)) (q (w 0x3a0447b49d785be 0x275c19383250cfe 0x31dc40088eb13b2 0x23ec44a88ad0a32) (w 0x17c53849d78d3a 0x1f741ff88d293bb 0x13cc4ec89c104ba 0x275c41288eb0d3a))) (q (q (w 0x234a58ec247115a 0x2c7447a8b4187fa 0x13cc4ec88eb1382 0x22b44eb88250d3a) (w 0x39d463a49c1848e 0x270428587990fba 0x209434e88fb048e 0x1c4a4e0c8ad13ae)) (q (w 0x6041a78b1d9d32 0xca447d889511d6 0x279445689d7104a 0x1f740be8e7698eb) (w 0x279463a850b0f32 0x2094194869d11f6 0x25824f2c8ad13ae 0x23dc5728c7584da)))))))) (q (q (q (q (q (q (q (w 0x2764194867f0d06 0x275c47d8895104a 0x2c741a84ae5915a 0x23bc74588f504a2) (w 0x1f74412817d0652 0x2b944e885110f32 0x23bc4eb89c113ca 0x1a7447d8895115a)) (q (w 0x1c4c3838a868f33 0x274426489c4912b 0x23ac47c88f51383 0x1e6435986ad0d62) (w 0x1a7634e88fb11de 0x18321f1c3e302d1 0x18362a586a30d02 0x1e660f78cdd1985))) (q (q (w 0x13e44b949d79d12 0x117e22f8b0c93cb 0x15f42c083930b49 0x2c761ef836a95cb) (w 0x399266ec6151482 0x2aac4e24cdf9c5e 0x153428b8aaa9a23 0x1a7443c4e198a96)) (q (w 0x188c74286268d3b 0x1b943d885551c5f 0x1852731c6bb0d82 0x106c2a54e738bc2) (w 0x337622e8cdc9ceb 0x2e5c351864d01b5 0x130c67283dd07b6 0x38642a48aab099a)))) (q (q (q (w 0xc8c19488250a32 0x35b45954e7791de 0xbdc4264e81899a 0x1d3c2564e8585e6) (w 0x17ac5fa44ad8dc6 0x34aa2f5c6150c2e 0x2fd62f5874f8826 0x345a695c595134d)) (q (w 0x71463682d11ad2 0x1e6612d87989a2f 0x356c60dcc1b1611 0x1ed438988f91002) (w 0x276447586b30d96 0x3a362a986269d13 0x6ec54acd691529 0x37f4663884c9d2b))) (q (q (w 0x1a0433f8e8905e2 0x1c7274bc69d0f32 0x196c1a98975048e 0x15f431185950cba) (w 0x9940d888f10aa6 0x3e416982d518da 0x3a243898a670f72 0x23dc36587c50f8e)) (q (w 0x276434088f30cfe 0x23e434e88eb0d66 0x1c7647a88fb1d2e 0x150427c868311d1) (w 0xca41a78719137a 0x19b41f78d39104a 0x275c30986150b42 0xb641798e851cd2))))) (q (q (q (q (w 0x1c6634e86b3115a 0x3a2627983230d45 0x19dc2478af51456 0x39a4601864d0c16) (w 0x1a7447a86b3048e 0x19d422f884c9d2f 0x15f42ca8c030cf6 0x23dc2a987c70f72)) (q (w 0x23c433f81b10376 0x23cc74b8d171a32 0x23d438e87190d02 0x23ac35989d90d3a) (w 0x391c1a9445f91f6 0x1c6635987130f6a 0x156238ec0f51365 0x7146d38e478cfe))) (q (q (w 0x361274bc69d1986 0x93c12583251d0e 0x1ee41a9834f0aa6 0x1b2c3e387130e32) (w 0x212c47688f10b2e 0x23e4359869d0566 0x23cc74b8719915a 0x23ac4ec82d90d02)) (q (w 0x21e422f85f711f6 0x66c5a08e429b0b 0x212c47688c50496 0x276417382eb0b2e) (w 0x23da5a0c8eb0d66 0x1984203867f169a 0x1e5c3da8b411456 0x165c36582eb05ce)))) (q (q (q (w 0x23b446288f10e32 0x23ac35989d91096 0x391c6f3471991f2 0x1c6434e85f71a2e) (w 0x23ec6c2868111e6 0x1af238cc87908be 0xee42be857b0042 0xc2c2e285c90bf6)) (q (w 0x66c3d88e2f04e2 0xd3c621824f1676 0x1e0c53387b906a6 0x1b2c3e287c70e26) (w 0x1a0c47b88e90aa6 0x23b446288f10cfe 0x22b432c86b31096 0xbe440082d911e6))) (q (q (w 0x17ee34e8e850422 0x15645218d2b0c0d 0x1f7433f8717081a 0x1acc1238e4906a6) (w 0x156464347178d3a 0x71438b82430cfe 0x1a7416c82f30bf6 0x16dc1d386768bf7)) (q (w 0x301238bcc030c9a 0x1b044ba8af50806 0x301c33d826b091e 0x16642cd82110c46) (w 0x15f442686370b2a 0x30cc0d881bb16ae 0x17dc42588ed118a 0x1f1453388f70d3a)))))) (q (q (q (q (q (w 0x22b447887c70f72 0x2d040d287169683 0x23c433f88f70aa6 0x17dc47589d90d3a) (w 0x16543b187dc9683 0x27d47098e49091e 0x1d8e12385f71b3e 0x164c4fac0330711)) (q (w 0x345c3b18559178a 0x17ec5a081c518da 0x117c38c868111e6 0x1acc4ec869d10f2) (w 0x2d2222fc8fb11d6 0x113c31f45fb83de 0x177a31fc6650cd2 0xf242ef471997aa))) (q (q (w 0x16a420c86168793 0x2d063c985de8ec7 0x21e25a4c7b11c5d 0x61c412880118ee) (w 0x117e475845f0302 0xb425a6cc771001 0x36d25abc2a1054a 0x23471d4bd581f2)) (q (w 0x301634e812b132a 0x23ea4f1c08d13c5 0x2d344124c778d02 0x1ab41a98b7305da) (w 0x209428c8e5c969b 0x25ea695c3230652 0x1ad40d888d306f2 0x7d413886bb047e)))) (q (q (q (w 0xbac17381f303ee 0x34ac1a783150626 0x1f143848b4d048e 0x1ab442588ed118a) (w 0x2d346fd88f0969b 0x117c60286cb0e26 0x22b447b88f90d5a 0x19fc63b855911e6)) (q (w 0x2d3643c869d11f6 0x39a442685e90c25 0x154c2be85951806 0x6c40e281bb11e2) (w 0xb5c0468c8c9a57 0xc4c0f98265048a 0x34ac73b8c05062a 0x1c1c34e867f11ee))) (q (q (w 0x1a0447988ad0ede 0x23d443c845f11f6 0x1dbe5a686cb0d62 0x404120825119d1) (w 0x34ac16981f311ea 0x1b243dc8265062a 0x346435387c712c2 0xd441a7824705b2)) (q (w 0x22b422f8e77180a 0x23cc47d867f11ee 0x2d343b7871318ee 0x7d438c4c058d3a) (w 0xecc3c185c90b86 0x2d5c69588d30ee2 0x1844734866b0d46 0xf0c2f3840f0c2a))))) (q (q (q (q (w 0xb941748a111556 0x22b442588ed05b2 0x3a04400867f11ee 0x23bc22f88f50d3a) (w 0x34ac3b983e88e33 0x234c03d823f0766 0x26d41f78a810446 0xbcc74289d70c2a)) (q (w 0x3982425c69d11de 0x212c5088aab0bce 0x23bc38c834b048e 0x23c42a988ad1cee) (w 0x23cc47a845f1bfa 0x2d343b7871318ee 0x1a7447d867f11ee 0x301435888f51382))) (q (q (w 0x2d3447d845f11de 0x23ec341887911d2 0x1dbe0dd8c328e33 0x23ec34189d50e31) (w 0x212e55585488e33 0x20924dac54b0822 0x3234400813d02f2 0x1f740b981711cf2)) (q (w 0x21e44778e411ce2 0x275e38c845f0d3a 0x38c25a6ce4110f1 0x105c4d54b5785f2) (w 0x5f440087dd180b 0x14644e8882502f2 0x117c47788fb13ae 0xb8440e445f8e32)))) (q (q (q (w 0x275e12b89468e33 0x150424c83ff11c9 0xd6423d4c778a7e 0x90c0584d2b86aa) (w 0x3616123807b0362 0xd4a6cfc5b30c2d 0x37ee16e8de7849a 0xcc2709c2450161)) (q (w 0x8a44d143318e1e 0xfdc56042318462 0x1fb2387c36f092e 0x31de63b853f0932) (w 0x38ee41b8d891761 0x2ec64a88d871761 0x1fa21d5c3ab007d 0x332666487db07fa))) (q (q (w 0x37ca720c5af0b21 0xffc46a4e4388c6 0x397612a82409c93 0xf3c3fc4e6183fa) (w 0x3c70643cf94ea 0x327e4958c9e9c1b 0x31de63b84f91c75 0x38ee3f682e10fad)) (q (w 0x17e02f85d10781 0x21dc44488731105 0xf063af874110f6 0x1e322e8c3d90839) (w 0x13fc39447418d6a 0x1acc47544ff8a02 0x39a60d88d8e8a03 0x39c646a81311045))))))) (q (q (q (q (q (q (w 0x198a73bc1c11865 0xd3a740c5690aca 0x19ea60bc4ff182e 0xf142734e858b4e) (w 0x13dc3e289730ea6 0x2c0088e269d2f 0x3a6632586769c4f 0x374a5e1c5951785)) (q (w 0x19da74dc2f104f6 0x1b5409b4e9d9be6 0x6243e84005800a 0x191c33b41378302) (w 0x119409146d585f6 0xdd42c04e9f88ba 0x3a8e4ad81609d43 0x36fa38cc719106d))) (q (q (w 0x1d72752cb3d05c2 0x3a9e007800b0022 0x21ba4c7c13d131d 0x25d217ec2fb05fa) (w 0x208a754c49707ee 0x10a43134eab8302 0x6045b94ead84da 0x231c4bc4b738d66)) (q (w 0x25e2757c8ff109e 0x25e643089251196 0x1af2758c7ab113d 0x2c5a35ec133026a) (w 0x1c7a604c36d1812 0x179c5af4eb3884a 0x3ade1108e0c9d6b 0x214275cc187101d)))) (q (q (q (w 0x3aee008800f0016 0x239275ec375126d 0x3aea75fc7ff0956 0x12ac45f4ebb9202) (w 0x3b0e17986f89d83 0x1f42713c7e31c4d 0x5ee0bd87f1030a 0x3b1640a84ab12a1)) (q (w 0x150a760cec10ff5 0x126c47d4ec79b0e 0x3b147634ec9902a 0x3afc1fe89629d8f) (w 0x258e298853f0a82 0x36a765c49b1015 0x57e0af816508ca 0x25d226cc45309b1))) (q (q (w 0xffc3f54ecd87fa 0x69473b4ecf91c6 0x3c0058dde9cef 0x235427c88229bbf) (w 0x12341ce84da9da3 0x165c4be44db890e 0x3b5615182889da7 0x194a66dccdb115d)) (q (w 0x13626e6c9991b9a 0x25fc3da8403080e 0x165c3658e2315ea 0xcc23f8ae689b3) (w 0x3b660f5858a9daf 0x25d2753c82d1d4d 0x126c47a4edb9b0e 0x35944794edd901e))))) (q (q (q (q (w 0x8264c382089acb 0x17276fc083156d 0x41c5d3405d8106 0x33c66788cd09dc3) (w 0x2422c7c6330b1d 0xe94020409180aa 0x1caa319c0a3014e 0x3b8e38887651da6)) (q (w 0x42c0b7809102e5 0x37460f88dd08123 0x31e2011c023013d 0x3e4704409f81f6) (w 0x38260c58e2c98f3 0x32625f3c36317cd 0x14b46704c998a5e 0x38b63588e6e99c3))) (q (q (w 0x2c6a292c5251871 0x1aa469045298a52 0x28ee6ca8a3a9637 0x168a558c3631561) (w 0x63437745a38aca 0x30e60048e328ddf 0x1772690c3611d15 0x1aac3b045dd8ace)) (q (w 0x8ce29582328ec3 0x2fd22f5c1ab0bd5 0x14b439c4bf58356 0x149e2938bb08e73) (w 0x14a25d8c3631ad9 0x14b469445298d56 0x2ac61d08ab09a53 0x2dc2295c52b1819)))) (q (q (q (w 0x365466e4b718d5a 0x2fd612f8bf4981b 0x347266ec3ff07d1 0x41c6d44d1d86c2) (w 0x233461088c49b53 0xbc5254e3386aa 0x2c6c4834a4b976e 0x3a2e1138e0c9cdf)) (q (w 0x387c4d989c70e4d 0x52c095853113fe 0x3b962f48614938f 0x360e5488d831525) (w 0x1545ee8def13f9 0x37be085816f02e6 0x14aa773ce5b10a9 0x2bdc26b452b8aa6))) (q (q (w 0x3ba656d841f0a9a 0x20e269ecd3d1159 0x35147714eeb8262 0x3bbe02c84f09ddb) (w 0x1522778cdad12f9 0x2f7a749c5131d26 0x3bd62a48ef3898a 0x307477bc3751205)) (q (w 0x100464c4ef988f2 0x231669588c49df7 0x2a362a68a8d0155 0x3c00881931979) (w 0x4c44814d2b8016 0x9fc0cb4efd905e 0x22b424c88b09dff 0x3c06250880e915b)))))) (q (q (q (q (q (w 0x3c0e47884a11015 0x252a2dcc5b91475 0x126447d4ef19de2 0x351c2dc4f05923a) (w 0x7960f28a949a8f 0x1cb2783ccb30b72 0x1bba396c57d0042 0x7cc18a4f09809e)) (q (w 0x274c2a64f0b8482 0x1dba786c4b71a16 0x524349476f834a 0x42c0b7809119e2) (w 0x2aa45514f0f97e2 0x2eda551c4111a26 0x333e02a8009199e 0x12342c38e2b0c69))) (q (q (w 0x10ec6a98b790506 0x5cc02a8ccf13fa 0xb5a667c10b02de 0x7241c38d330b1e) (w 0x5cc4fe8bb717b2 0x37bc6c6816f027a 0x163e6f78ccf0216 0x2ede4818e6f1215)) (q (w 0x252447a8499122d 0x39be45688be97b3 0x3c461b681b11461 0xdb43138c970b01) (w 0x325e243848b0842 0x325a789c27f1be9 0x6ec6b44f158aa6 0x3c661418df49e2f)))) (q (q (q (w 0x3bc272ac0851ca9 0x4144fd4f1b9d8a 0x896112863293f7 0x1fd278ec3fd1931) (w 0x51c5e34f1f85da 0x3c8e17688149e43 0x98c16683350641 0x80c6558a83048a)) (q (w 0x340a792c14b011a 0x4fc4e34d03811a 0x3c9e0c48ce8938f 0x52c794c1870fe9) (w 0x3c867908f2702e2 0x1fea78dcf231e35 0x2b145744f2b830e 0x3c7c7764ae98502))) (q (q (w 0x200c1768ed29ddb 0x3c9c0b94f1f9206 0x3b344734f2d81f2 0x3cc64f98f2c9e5f) (w 0x252c0588f1b1e5e 0x3cce07f89fc9e5f 0x3c144a280ff1e29 0x14c4347893d129e)) (q (w 0x1ee43e28a67091e 0x1a2c78d8f2f0f8e 0x2cec1938a2a9e2b 0x114c39287290336) (w 0x165c4ab895912fe 0x100c2038e81127a 0x1ed43dc82eb05ce 0x1f1c7788e2315ea))))) (q (q (q (q (w 0x36347964ef18d96 0x230477881811072 0x252c78d8f150162 0xb5c0668bec9de3) (w 0x1ee4518893c9e5f 0x6c4245836d0f8e 0x3fc24784871e5e 0x3bc478d849908be)) (q (w 0x239a79ac94b1e2a 0x2f543f44f3787fa 0x18c416b4bd58312 0x1f1c3dc8a310362) (w 0x121c245836d127a 0x123c24c845f01fe 0x3c6c78a8f351de2 0x2b146054ef19296))) (q (q (w 0x3cc47904ac584fe 0x1c7607f871c9e2b 0x1fd278dc2ed1021 0x121c22f4f219972) (w 0x27f2798c48f0932 0x1fd279ac149191a 0x1fc238ec0c30e3a 0x262279cc13d01f2)) (q (w 0x237279dc1490276 0x3a044628c1d09b2 0x263476687b50e92 0x1a0c78f48c58d96) (w 0x356c342845f118a 0x5d437b80e101f2 0x2c47788531011a 0x3b347688af4918b)))) (q (q (q (w 0x28ac10f8b1a9da3 0x114c3948b3b0d82 0x3b4c4bf82eb05ce 0x1e5c2cb895712b2) (w 0x1ed474087c70f72 0x391431f4f1f8d96 0x1264668845e9c8b 0x52c09e814d1da2)) (q (w 0x101c78f4ed180aa 0x3c7e7118af50806 0x305a462ced11189 0x2bd4389824b080e) (w 0x305e3658a2b1c46 0x3cc42458f111e5d 0x1fd2768c10516f2 0x117c7688f119e66))) (q (q (w 0x3c7c24784990956 0x2372768c7c70f72 0x29dc3f24f339d9a 0x38a441782510646) (w 0xbc42928353069e 0x240c389875905b2 0x1b2c4c681bb1bea 0x108406080cd0872)) (q (w 0x3fc5bc8f311e5e 0x123c24c895f08be 0x3b4438888b71e66 0x2c477885310d0a) (w 0x4441834439918a 0x3c446a4819d0342 0x12ac38e89fc92bf 0x29de3888f1f0932)))))))))) (q (q (q (q (q (w 0x3bc6478849915e9 0x10e4462814714ed 0x13e409d882e9e23 0x10e453b89031de2) (w 0x3bc64628f111da2 0x28b45b9824f182d 0x3cc47788143105e 0x10e453b80cb0186)) (q (w 0x22dc48f88c910b2 0x50e78888c51da2 0x50c6fa82d91831 0x30c0658f111e62) (w 0x10e44628a770192 0x10e60c38f208287 0x50c0588bc70dce 0x6040c387f0918b))) (q (q (w 0x29de0068f2d027a 0x305e0588f2d1dd9 0x29a60928a690241 0x5cc0dd808b02f6) (w 0x30c05e8d8d059e 0x3b4c16c8c170192 0x50c4628a770932 0x36346c14c178162)) (q (w 0x32344af8f350196 0x36344174d8388be 0x360c60b87110302 0x50c4628a771e2a) (w 0x3cb479441438162 0x11e41ba88e0918b 0x1d2407088f517b2 0x2344c681750dee)))) (q (q (q (w 0x2f6253bc9370a62 0x388c39d848f16ca 0x22c4708cc9131a 0x29dc395810102ea) (w 0x29de0a180b10a62 0x279436b809b02b5 0x1fa419486cb16e6 0x2f4c40780f91b6a)) (q (w 0x20cc48389890652 0x52c09e814d1176 0x1b24785409b8256 0x3cec7988af497a7) (w 0x1cac06180cb028e 0x50c0588a770136 0x25f4193859c8137 0x1c4c1768e3d1886))) (q (q (w 0x2f5475c4a778d96 0x26e05881430136 0xff447241439116 0x26c4a484f912e6) (w 0x280c72d8f2497ab 0x50c04d8bd5106e 0x280c348890a9407 0x1a144a84a038136)) (q (w 0x37a25ecc09b17ab 0x25842038447051a 0x14941a78af51d2e 0x13e45b9813113ca) (w 0x1d6436587130652 0x1b9c0a1428d931a 0x111e04686f68287 0x137c57d801708f5))))) (q (q (q (q (w 0x32645928d1f0922 0xff47668ea906ea 0x24b4434890b11ca 0x23e40a18765015a) (w 0x1d2439d86cb0ebe 0x26c4a4893b131a 0x356c03d8c4e802f 0x23941fe8ecd1932)) (q (w 0x23e44c6873b002e 0x1d944a4893b0a62 0xc1a00bc09b0286 0x33c0dd82a7023e) (w 0x10ec78c8b7905ae 0x2d92141c1050506 0x23941fe8ecd091e 0x5c082898d0e76))) (q (q (w 0x26c4a481430eca 0xa3409e8836802f 0x24b446788691216 0x5c501814d117e) (w 0x20da0a1c09b1292 0x233c434828d0276 0x280e48588bf125a 0x305e31a867f1c55)) (q (w 0x50c3b28a031291 0x52404d8bd9002e 0x5c04d81430eca 0x363472d8764802f) (w 0x6040c488370fda 0x14fa00bc09b002e 0x14c452288790782 0x26c3cd887a8137)))) (q (q (q (w 0x2c0a04dc6e70d16 0x21dc3ea83750766 0x220c522888510f2 0x119c0b341438a62) (w 0x15bc20e86108783 0x3c1b183670ada 0x32ac0a28a8304ae 0x396c0a18203011a)) (q (w 0x50e29880170136 0x50a3eac37511c5 0x95c75d41438d1e 0x2346558a83028a) (w 0x26c0a1887b0406 0x11546cd409b802e 0x2a440a1c44306c2 0x1bdc223810b15d2))) (w 0x189a04dc09b001a 0x312a0a2c18f0322 0x18f810a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,614090803521052000414520320094),(17,114910240563337),(27,891813343278465159),(36,3724368744495445259213762556098501381221564482),(43,584376614251204040031361687691),(46,13624287371),(47,15906463915),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(68,792729752825897095),(72,968374536876720262),(77,2765605500620620681804258920748003635009142816),(79,118207634554904),(80,68917073743762316250554513),(85,62871522110316104501043340),(88,1425502),(92,282280555164959807612756787240),(106,9187573052624927908041),(108,8929206035155875692742),(135,963870386017198219),(142,8117544759873340907660),(148,74961998034774438123348116),(155,85771571437601),(161,599232500292500700294515146886),(162,203417369329699),(174,121508115734677),(175,56826155056903920744022156),(189,702645114417979425),(191,66498447197157976588845200),(199,1085463728873414795),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(219,1324087979945549830),(220,1324114368224616454),(229,1121529912375042229),(230,599232499111764944048062873743),(231,1035927981128999046),(235,7302553858654636807934968194465862),(241,109962371203209),(242,70730757467960454830981289),(252,1342104577746755594),(253,262473513392650549699564290058),(258,1058448728514674830),(260,102266259734699),(261,1053944579064430763),(262,1053937981860438154),(263,1053944578930204810),(269,212523165492200682788326650029407069528578917757329434),(274,435807186179695350994978324614),(280,1121528813870096557),(281,827014676888993628745944915982),(297,277328793864097631546246447120),(313,16617053857906804222975521130776256530),(314,8412728729038447386824),(321,74962366902101368617779347),(322,837771247731761298),(323,56826413423925238221193362),(324,1089973376486105234),(326,174243349237442104375855337083061368258589),(329,112443752355270242096283730),(331,819741454247182390),(334,126034796609696959604080660),(343,75264192600716640590938286),(382,1135044007711572121),(385,136351858475160),(386,3449203),(408,247606446115881701997610811420),(414,138551150198940),(415,16913268865),(430,14794739153262386675778),(446,12027664488512367419398),(447,6937391252185562137352696987500616),(448,12027736550504451858438),(450,8412683688093364576391),(469,1049431081818857606),(477,1040449725516931207),(478,8302021236950171861131),(479,119860794843274),(480,74054823978158554413744268),(483,1630361895557636173),(484,1639371844329496620),(487,136351656902713),(489,14698340499),(490,1026942225639629000),(491,9298244509318241714379),(497,8744747595568908574868),(533,2028466291749516060052333485178886),(536,12470404365078758055954),(540,55314038502145408176496673),(547,968374536943911051),(552,9150404798711757217846),(559,14362820694),(598,2434136767347830231678982132613144),(602,8929264583050610270409),(607,132506990485703),(616,1117015867454570701),(618,1117015867454570648),(620,174244678749431240544524034151255879729184),(621,74961665925842512922214550),(630,133055739748507),(639,123314123386407213708361757),(640,123159664664662),(641,247616118703174372530829410332),(655,1135030266232520860),(656,106389641527148872540094481),(657,1135028616763613340),(658,12765583798204147130397),(659,871585959133777084448523345952),(660,12987052816778052313120),(661,284758551601751309691830812694),(682,194620672491619),(683,194621209395299),(684,16242262243),(686,15705358563),(687,16242229475),(688,136355079839911),(698,8892393620597372199057),(711,623996742166846376299424334007),(718,2454431560583041301546289728946210),(720,132506990485680),(721,297137347494716228791800496162),(722,13282196226605859799080),(731,1080992019110232232),(732,623996742093032377854448730280),(733,1117024664621220008),(744,1008927826593251472),(750,32947139713123221101887532),(751,1639371844329504812),(753,75264524660127665212891353),(757,9187564032779745624237),(759,1135039063399415980),(760,1080994218401956012),(761,1135037413930541228),(762,1135039063399170220),(764,1812127759),(765,1040455771153162409),(774,9335151503315935133873),(790,134704335896755),(793,53198934853679317580349574),(799,931043344366741608341088698420),(800,1675405039931916340),(804,8966135550450710519986),(808,1135043461982863572),(809,1117027414004367540),(810,1135041812513849524),(811,1135043461982617785),(816,1020099166546597750554042433568),(828,1121523865061097589),(830,9187577554574884929689),(846,117660227911766),(848,134706416558269),(851,28992077918),(858,14351864145614343323654),(859,14698127502),(860,14499438098204019736582),(861,14315123789751604543522),(862,122407096840672632358789126),(863,15089733908562725388294),(864,15089887040847405711394),(865,3449143),(866,38689795660247137419395104),(867,2810167),(868,3547451),(869,27717009502),(870,3350799),(871,3186967),(872,3547417),(873,3186971),(874,1121529912375025817),(876,3514653),(877,3547421),(878,14499591230488700059682),(879,136128068501605072126751667837006543773702),(880,14794739135668052885538),(881,14499591248083033849922),(882,3187043),(883,11745312907),(884,3186983),(886,3350823),(887,30225285546889652440727562),(889,19949416044135956002979846),(890,9335174029561080512725),(891,118209782169742),(892,1139547609419415733),(893,3187015),(894,3383607),(895,3383643),(897,3547447),(899,3383611),(900,3416379),(901,232760536037143348928926007322),(902,14429569159),(903,38689205287875036433350678),(904,1035908187906162790),(906,38690090862208706440200224),(907,626472924366146514227314466984),(908,1116992773615460380),(909,3547457),(910,55314075418151553732362264),(911,2028448957264014187361744988487686),(912,3252597),(913,14647165200672710262850),(914,14942313105852063088706),(915,1089951383434608754),(916,15052993570294320398402),(917,1080944184179867760),(918,487301631484064890391735115939970007236679),(919,1228827),(920,1261583),(921,3023183),(924,4722776353871411855374),(925,3514703),(926,3187027),(928,13466420430076284846086),(930,3449175),(932,3514711),(935,1085492868750647441),(936,2842945),(937,3416411),(938,3039579),(940,3514715),(941,916177787583101432530488442964),(942,702641815480746012),(944,299616551934922587820161171488),(945,1085494517279621265),(946,1116972981198831736),(948,1053922586415644778),(950,262474119589653374185372729350),(951,8929061902373466005673),(953,2941263),(954,3481959),(957,1139543762202845382),(958,65289816507438526236926088),(961,3416427),(963,32342381650910976496230442),(970,1544791853705740358),(972,9335137971074227364009),(973,783712103579754587),(974,4722789852024635015190),(975,3383667),(976,35063091988392191936053318),(977,35063092006408789468790858),(981,100949254004974105169363023),(985,2842959),(987,6775131975356348764950071230414920),(988,3449191),(989,5111781311226121239412233448521809),(990,837771247530205330),(991,14161199251),(992,508960090381549647),(993,136351858475181),(994,27918336094),(995,28186771550),(996,28455207006),(997,23019389022),(998,1026919683100868776),(1001,11806492700365767835677),(1002,1089933788899369031),(1018,684627416971264024),(1036,4722848418613416312911),(1053,38689869442725882091987023),(1054,103375480398456633684475911),(1056,819735405792378934),(1058,837749804301860922),(1060,80273610948686),(1061,1121521666642116812),(1062,963869287847886934),(1064,981864992377716826),(1066,1008886590141939808),(1067,125903880405126),(1069,1085489020191482032),(1071,626472622171585122908373622984),(1073,21542994014),(1075,316949224343168704206558650393),(1077,284757342233196325944452268046),(1079,138550546104488),(1081,103367400792108542938767439),(1082,9298244509318174679241),(1087,15101263965),(1088,4722789854223926640666),(1094,72846340947973834312122568),(1098,11843327642267988451354),(1110,8265105217604838694970),(1122,55314813265396503977664545),(1193,284757342233196325944452268058),(1194,14429692051),(1195,196819561537603),(1196,196819561537571),(1197,125359158403281),(1198,9150621011627119288416),(1199,9150553435094935224454),(1200,4722789854223926706202),(1201,7140022271286031101436025530712096),(1202,3449209),(1203,11806425166162566520849),(1204,8966176093294126874824),(1205,1026940026482163865),(1206,38690090808156164995727385),(1207,1103507267192979656),(1208,4722911482202540408888),(1209,4722803383716721328160),(1210,4722803383716452892704),(1211,10336018579),(1212,594245071879327059109264850984),(1213,38689869460746878073749542),(1214,4722911475605470642232),(1215,4464634545523806421080),(1216,100615380738099),(1217,74962256293719262832951494),(1218,1026940026280878283),(1219,1400971),(1220,8855419025868775497821),(1221,269902968788123804504984715298),(1222,28723642462),(1223,86321730297995),(1224,1080949679992578107),(1225,1396182408629731366),(1226,1163291),(1227,132506722082992),(1228,1117027414004408500),(1229,118211527385238),(1230,8892375605098747134086),(1231,38687840102695747849551898),(1232,1139543212648366288),(1233,1121528814205984944),(1234,12876277769596593307714),(1235,1044962122311065775),(1236,1121523864993988761),(1237,123709018415257),(1238,14429659278),(1239,14429667481),(1240,1085494518957547718),(1241,963850593868234838),(1242,1121521666642116753),(1243,138548264165510),(1244,819735406127923254),(1245,968384431072116872),(1246,3514721),(1247,2892097),(1248,9335174030110702182621),(1249,3481935),(1250,132506252411081),(1251,329429556983252263197496014572997346787360),(1252,123157785616442),(1253,123159933100122),(1254,138548264124550),(1255,837755852756664378),(1256,1139536065151606984),(1257,1094495120404390089),(1258,14631485535),(1259,8929021365028345757808),(1260,1835103),(1261,7822338331537795268742),(1262,70729650663315482233585806),(1263,221199),(1264,26599578134329822517215302),(1265,96768768712843),(1266,38689205319406831364472861),(1267,1040432131183337622),(1268,9150593984536427307062),(1269,2892119),(1270,1121530462063755417),(1271,1117015865104793657),(1272,14315123807345938333762),(1273,12550611091),(1274,117661167575191),(1275,29319919527920163138961440),(1276,120409073827982),(1277,986407080079843475),(1278,824241204979908742),(1279,102814740168794),(1280,96217603424395),(1282,14698602643),(1283,3383631),(1284,2892111),(1285,8302030243598126940214),(1286,34760011924705551143452694),(1287,34760011924706101771681818),(1288,9335174030110500782264),(1289,136353804197974),(1290,1139547611231748312),(1291,16644833409),(1292,1085494517078286505),(1293,9298244509318241714380),(1294,136905573990457),(1295,4722789871818260496410),(1296,1044962120432017583),(1297,1040432130981970062),(1298,8486484121853924925523),(1299,8929260079443331440723),(1300,138548934582331),(1301,576512433376854048),(1302,1035930179346415677),(1303,1089973374874959933),(1304,13208413754460270542886),(1305,95667310641286),(1306,8634085096041432768608),(1307,9334975834338937225364),(1308,972895731307430035),(1309,9150670557827942449320),(1310,16711983288),(1311,102816686727315),(1312,132505715417264),(1313,3481969),(1315,1135039063399211180),(1316,13872496542762679066649),(1317,73148055835457595490033799),(1318,14429937811),(1319,10537320595),(1320,1121530461929537689),(1321,1135037413930401964),(1322,1855553419247812640),(1323,123709353738368),(1324,1445688469694595098),(1325,3481963),(1326,1261591),(1327,14631157855),(1328,1121528814205796553),(1329,113643749955256794804297784),(1330,129204361674891),(1331,3416435),(1332,55616786497414924738887814),(1333,10335936647),(1334,1117021357562339383),(1335,1008926723457204320),(1336,8633913992245169733770),(1337,80273879416966),(1338,136349642858551),(1339,11693362433944188415969486204972717361466643316761),(1340,1085497266528428177),(1341,9529679895),(1342,8892393616199057277072),(1343,11806492734450561318944),(1344,103915594293390),(1345,96218677321870),(1346,8633913992245169840270),(1347,11585073225236054728730),(1348,6789226069126523469958),(1349,132506722107441),(1350,68009751991583457846370444),(1351,3023191),(1353,1035946125889290374),(1354,8633913992795529773222),(1355,123709823836373),(1356,96218408665227),(1357,118211594215559),(1358,1026942225639637192),(1359,8412710711340798976150),(1360,8486488680432355401862),(1361,8412728725739240865937),(1362,74962293209726508034818248),(1363,1103507267595632840),(1364,1026944424662982860),(1365,1121521666642092236),(1366,100616455241779),(1367,136351858401432),(1368,1135044011537080521),(1369,1026944424931451080),(1370,113643749955257344492765209),(1371,14698004619),(1372,136904768684149),(1373,136903694680169),(1374,136903694032953),(1375,75264635363109006095352008),(1376,316941969755201819257287737366),(1377,1914089222441615402),(1378,69520134534379144305860742),(1379,8486326530506415587462),(1380,15369715807),(1381,136354072559711),(1382,981864992377716831),(1383,1085492869623087313),(1384,9298280542513307254996),(1385,10335953035),(1386,119858982019126),(1387,119856968753176),(1388,15101264077),(1389,1117016417008984216),(1390,14362722399),(1391,963850593868234847),(1392,15101296841),(1393,139103322202313),(1394,891425031574052344718489354278),(1395,119311374540934),(1397,1094495120471548054),(1398,136905573990569),(1399,133056142303399),(1400,8412544060559849750675),(1401,123709823754385),(1402,4722803383716721393696),(1403,15101239504),(1404,9187573055923462799573),(1405,2028466290842674116885172300431366),(1406,127007620407462),(1407,7505387856700126030729720984199195),(1408,1121528813870252208),(1410,1026944424662892697),(1411,132502963167313),(1412,931027632500442595834974175257),(1413,76171219020335037466517712),(1414,8892375597952793968813),(1415,287236849347507371761057022026),(1416,900821639964467334),(1417,16617114724944771795730637837180223498),(1418,1544765462205054998),(1419,13577312604388730871887),(1420,1085494518957400233),(1421,13577348635934797389872),(1422,1067478470845169864),(1423,120956816359563),(1424,12618009843415447429145),(1425,9187577559523492823249),(1426,100949475365906288218857546),(1427,4722789853673566847002),(1428,38690090763120168722120729),(1429,1139536065151566024),(1430,118761685926023),(1431,436900847076179993),(1432,10336018567),(1433,15100256345),(1434,1035946675981140168),(1435,1121523865061089449),(1436,616567892894588977933727752392),(1437,15089945614031377539106),(1438,819754099772031030),(1439,130307229155533),(1440,1837530227933806636),(1441,13208413754460270772294),(1442,950360688727310483),(1443,1121523315976634537),(1444,123324084731801904668377138),(1445,13208413748962376736809),(1446,117653515804689),(1447,1044962122311319752),(1448,1121530463808970968),(1449,1990830),(1450,1085494518957662409),(1451,136904298651801),(1452,15101296721),(1453,500915750973232424705161973518060919259202),(1454,9187514500331140169928),(1455,1121528814205984976),(1456,10403102859),(1457,1228939),(1458,827009236169686802115452338255),(1459,124806851911818),(1460,119861331779735),(1461,8117522241875204046988),(1462,123708816728209),(1463,123616539322239865447612450),(1464,544987235649716256),(1465,436900844861259805),(1466,990895282651758619),(1467,2312442300053332916468614301057042),(1468,1094493471136735379),(1469,118761685827767),(1470,981886983818403975),(1471,1228815),(1472,133603012305043),(1473,623997044324487282064988283088),(1474,1878060425422848074),(1475,118207567044679),(1476,9187573055923462873301),(1477,100949106390483070995275783),(1478,1094493471136465043),(1479,2170475350252355925755882562535503),(1480,972895730301067417),(1481,1121528812326559913),(1482,221207),(1483,990895282651816076),(1484,792729753094414482),(1485,16617195862012337906097615151594356742),(1486,2028466291749552967052931537059858),(1487,1666466560019808338),(1488,75264524642109965081100456),(1489,2271889873848535090615370251567138),(1490,284758853980834210783664201807),(1491,10067517575),(1492,12282085511),(1493,9187564043226314358984),(1494,12322848430735546228806),(1495,67963555842068352477073370509482319890),(1496,132506252288153),(1497,1085496714625130601),(1498,66498742345067553988214924),(1499,911198831170329092483483123760),(1500,118211594076295),(1501,128457260727661745998151750),(1502,13208332681419164295238),(1503,118761684885575),(1504,856719797112265680849350508615),(1505,132506989699153),(1506,127008761258150),(1507,12282183827),(1508,13318999609771288756258),(1509,13872528070709319761961),(1510,118761685926041),(1511,1139536064882999453),(1512,10066550799),(1513,130872714015405558066536474),(1514,16644530296),(1515,13355924648406880313355),(1517,1855553418979311648),(1518,12349530259),(1519,1085492869623152852),(1520,1089990971155439762),(1521,1085492869623152855),(1522,1089990971021205705),(1523,9298244509318174744777),(1524,1666466566462398514),(1525,16617195862012337906097615703833329682),(1526,8929061901822569136274),(1527,8929237561452846047433),(1528,1089998115900416135),(1529,136905572950073),(1530,1121528812594897041),(1531,1121521666105204940),(1532,1044962122311344342),(1533,1121521666105114777),(1534,76171514204269013838307544),(1535,623997044361412295409798979800),(1536,9298280542513911234761),(1537,1139547610493149365),(1538,123708548259985),(1539,4722888963654916227154),(1540,911193692718559914615343013959),(1541,842273746773524627),(1542,1085489020795486384),(1543,1135041812513849533),(1544,1121523315305160857),(1545,1121523315305275561),(1546,9335174030111171870889),(1547,74962366951659658565591218),(1548,316949224232501754411876810784),(1549,62480206769690003587344522273074970649),(1550,12618090910408166268950),(1551,86321931640974),(1552,12618090910408166268998),(1553,1139547610225058000),(1554,134705812611288),(1555,1121528813870399686),(1556,963152109616575732607795412998),(1557,13761568335255637671942),(1558,9187582063123053093072),(1559,1135041812513890484),(1560,76171514204269013099806900),(1561,8929061902373466046630),(1562,12282175630),(1563,1117024664621359281),(1564,972892429752672403),(1565,963865984279191577),(1566,972895730300936330),(1567,94018647244934),(1568,1026944424931295389),(1569,11806492700365566509081),(1570,1049465169229701263),(1571,819733753773039670),(1572,72846045714490915384860847),(1574,1085463729074946190),(1575,120406792102030),(1576,8486322025257252274310),(1577,71032878224384719387189382),(1578,1085463728604979342),(1579,1044962122311000233),(1580,12550643854),(1581,118761685434503),(1582,1040428282691272873),(1583,1085497266528559277),(1584,1080963972637270070),(1585,66498447057536491931697290),(1586,8265118744350733107257),(1587,96218677100583),(1588,1634898480936575074),(1589,9150670557827942441133),(1590,1040432681274695830),(1591,824254949210833034),(1592,981902926401323098),(1593,981868288160776225),(1594,38689869402176441069002778),(1595,58491062238398822331380805706124550176),(1596,100615448510488),(1597,111829918476942290041921591),(1598,15369437304),(1599,1878064824006098994),(1600,11437499272096421175334),(1601,8892393611251523592342),(1602,128107534688406),(1603,1040455773099180175),(1604,1008885488952279121),(1605,995413729444282515),(1606,100615448510550),(1607,824243403734728790),(1608,828762948495360138),(1609,1121528813870399654),(1610,981868841540862042),(1611,7505377983709173572520184189345890),(1612,12322888959833724805134),(1613,111225898279992691517685777),(1614,16913399937),(1615,1089970077414260850),(1616,8412526042313250930856),(1617,837768498281513018),(1618,11745280135),(1619,11745304711),(1620,14698094739),(1621,102816149790859),(1622,842269349062525062),(1623,8892118868581959295122),(1624,1135037413930442924),(1625,9298244509318241452204),(1626,102814606057614),(1627,99517547561103),(1628,12282183833),(1629,1085463729074913426),(1630,1040455773099180166),(1631,100616455241875),(1632,1094503917571063974),(1633,1053944579802652841),(1634,6862977020473640075402),(1635,9335169526511208620205),(1636,131951059804241),(1637,1134992874514653275),(1638,824254950485901447),(1639,5111781311830473401178020348616860),(1640,14429905038),(1641,532377692250503800826799186058),(1642,9150566928848098377817),(1643,9150634525731381903510),(1644,8892375604000980631728),(1645,8265123232005697019962),(1646,100948885029553636389298190),(1647,1121520016770400409),(1648,12322906976431257542726),(1649,827014675118119710667733123086),(1650,1013422628717961364),(1651,8966153565944704819334),(1652,96217066496016),(1653,118209245298823),(1654,968374534997622918),(1655,968374537145409671),(1656,118209782104209),(1657,1135026963334570077),(1658,5111736709112615321188628100038700),(1659,9298172442927037055132),(1660,56826413423925238221193367),(1661,8486321992267675230262),(1662,8486321976872633163830),(1663,2028466291749516073564784185065478),(1664,842269348727054478),(1665,12550791307),(1666,96218677297287),(1667,15504023766),(1668,1135030266030686301),(1669,1135030815786868892),(1670,1040455770549117063),(1671,127558852501670),(1672,9187564041576979726537),(1673,1026944424327389329),(1674,96768768532615),(1675,1040432681274704047),(1676,828762948562706598),(1677,1062978720112394410),(1678,123159598211216),(1679,12987016787981905813536),(1680,9187564041576979701936),(1681,4722848418062922276878),(1682,8892357587952868196564),(1683,9335174027362191507637),(1684,12765628834750780792858),(1685,69823878815973622005727400),(1686,1103505618395398300),(1687,599232500292505206097327055048),(1688,1117024664621359272),(1689,131957033476281),(1690,1121523315976298665),(1691,9187528014429429596364),(1692,9335151509361906786461),(1693,436900844592824345),(1694,9150548933144977547322),(1695,9150548930945954291766),(1696,8855378519866314449039),(1697,1117024664621293736),(1698,74959009283906837427200087),(1699,623996742093032377855321178280),(1700,828762946549137542),(1701,1008923974476701785),(1702,1117015863091470423),(1703,84122774093878),(1704,1026944424595849416),(1705,12282282131),(1706,131955691233424),(1707,8855450586257519452304),(1708,986380137682550918),(1709,1117015867252736089),(1710,1135035755065368651),(1711,963853889651286094),(1712,1103483076057931942),(1713,1049465171511795922),(1714,8634085150470546735193),(1715,8929233021562488823895),(1716,96768768655499),(1717,626471413208890032881357258924),(1718,1085492869622997145),(1719,128104850071694),(1720,7932888164652555518086),(1721,9298280541963685331113),(1722,1121514518809747640),(1723,1026944424528707788),(1724,8412728729038447386839),(1725,10268844167),(1726,1085496714558021774),(1727,73146875099735434166681735),(1728,13208386729564038815782),(1729,614087779583189496900686495830),(1730,51680335159311),(1731,138548129570897),(1732,702640713217220636),(1733,8744810635517526139046),(1734,12282208403),(1735,13208337187767973437478),(1736,96768767614991),(1737,74055635513298410416554126),(1738,16175112368),(1739,31133086873891927057096778),(1740,138553900851271),(1742,614091105974070521880817033383),(1743,1121528812326486185),(1744,133602945056915),(1745,792729752087707787),(1746,16242204843),(1747,9150666051479267508390),(1748,100616790794378),(1749,15100256337),(1750,1135043460975173737),(1751,10537255051),(1752,11745337483),(1753,91819288445062),(1754,11745280145),(1755,247604330274300416515931127814),(1756,1121523863249158325),(1757,8117414168678488023180),(1758,9150675058121249792105),(1759,1116991675178483832),(1760,14698274955),(1761,846818694760842776950768074774),(1762,846824135148410040490903928854),(1763,11745280139),(1764,13355924648408021327914),(1765,12282126478),(1766,9150688575523980214422),(1767,1058442681200779430),(1768,128103306305670),(1769,968375087236792473),(1770,13651113095330339184727),(1771,8412728729038313152669),(1772,124806650757288),(1773,74962256293718160435437736),(1774,68915671629080378624761991),(1775,1026919682631073959),(1776,1135041812513841332),(1777,1089950282312196177),(1778,7859263338288086687922),(1779,11806492698715493761041),(1781,16242204859),(1782,103367622207080622914215958),(1783,14429913271),(1784,136903225057464),(1785,9298262511619103187123),(1786,968375087236792467),(1787,1040432681274720431),(1788,1040449723772100783),(1789,11806492698165737947153),(1790,73148646203360735290384559),(1791,11437499272096421175318),(1792,1121521114201645228),(1793,14497218655),(1794,136904298914000),(1795,83572481417240),(1796,1819518574713471015),(1797,1053941280395296874),(1798,1026919682631098536),(1799,98967590600782),(1800,828762948898177171),(1801,93469629595742),(1802,8486484121854260568154),(1803,1008926170479853643),(1804,1121521666642018461),(1805,96768767647783),(1806,73148276912643758413807648),(1807,67707889381477186628796509),(1808,1008905284121591904),(1809,4464548966684519170080),(1810,70729023428980979902242951),(1811,810742502202146832),(1812,1035926881885814886),(1814,1657386792259280913),(1815,112443752355270242096021554),(1816,136904298659993),(1817,12618662935181008764995),(1818,16711983320),(1819,16644964481),(1820,132502896590993),(1821,1116992772810154000),(1823,14765654111),(1824,1121523314097201318),(1825,9298262516566905512115),(1826,511805949951477854229682835761996606349346),(1827,16980459747),(1828,981838051121176593),(1829,6863017558368784269427),(1830,102816082534545),(1831,1324114368224616471),(1832,10537345171),(1833,11745312913),(1834,1058442681200550027),(1835,7342512083313423121744144143638577),(1836,1914089222441812010),(1837,10537279627),(1838,788225053955334286),(1839,1121530463808970936),(1840,842269349196734606),(1841,503637843795665278203456558679590902759458),(1842,1121530462734844057),(1843,623997044324487282614945054891),(1844,13208620915095327400015),(1845,1026944424595398801),(1846,1026944420635943057),(1847,9150593984536695742522),(1848,981870485908709403),(1849,1139543212648169648),(1850,132506252443793),(1851,8929264565456276480169),(1852,1026944424863801489),(1853,75264598474125008059506897),(1854,70729023424464184121835655),(1855,1026944424595849361),(1856,1693423836756484184),(1857,18777373921608059924081185396179214370),(1858,1121528813870317752),(1859,10884029392041627942946),(1860,1139544861981777981),(1861,1067478468093370536),(1862,13651108587333000773682),(1863,136904298954965),(1864,1121528813669064924),(1865,1013427026764472460),(1866,70729023460506727251017897),(1868,1139547609419653304),(1869,1094492919233421465),(1870,623997043402050974995499638963),(1871,995412625906122888),(1872,13208332681419566997542),(1873,68916778546300497022845068),(1874,9150404814659709632569),(1875,810742502202245148),(1877,85768417165345),(1878,111829881506892948957519927),(1879,539769061058762446553242501160),(1880,6774894315047802002097637035728950),(1881,156546505898354161178027518096747805097990),(1882,9335174030110903369933),(1883,1026919682966642856),(1885,981883686357368922),(1886,8855473044873370263623),(1887,1116976276981882958),(1888,9150422813660022513722),(1889,1139547609419407541),(1890,1135043455740551257),(1891,7140032177224197095782119742619680),(1892,1135024764042879065),(1893,8486186877131357364311),(1894,38689795628729638756933664),(1895,1089950282312065105),(1897,38690090848697360352739384),(1898,1103514962096447634),(1899,14564253847),(1900,1040455770616176806),(1901,76167639874528951283679264),(1902,8855401009271242760281),(1903,14698029195),(1904,12282110087),(1905,41210936217133817416515543696430268472),(1906,1139543210835968173),(1907,8264848490437457002592),(1908,74962256266689966742110352),(1909,1134992874111721499),(1911,8117553796209653702795),(1913,8892357587952868204697),(1914,1085492869623152793),(1915,8486484108109022879815),(1916,6937153602757642903437406078885910),(1917,100949475365900790123339790),(1918,8486484144393913065499),(1919,842273747645841542),(1920,8855121769051915493463),(1921,8486466127797655748697),(1922,1135030265761964121),(1923,5111781311226121239389141825085612),(1924,30225912763214154443350056),(1926,9298253511568553222300),(1927,623994928446035019834204807342),(1929,968376736571383955),(1931,824255500577480843),(1933,1089954680828477497),(1934,100949475365906288218857486),(1936,6752201965593921896472),(1937,138548666638393),(1939,788210208736026657),(1941,837753100084658209),(1943,8929174493463661822102),(1944,7748470262960195641433),(1946,8080498148238005682262),(1947,138546049196113),(1948,6752206471942394576920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280e51981011589 0x189c1c7863b04e5 0x10a423a80ad180e 0x253c49e89cd0aa6) (w 0x13d427b894511f6 0x2bd47118e331d02 0xc144b2898d0e92 0x10a474642738f8e)) (q (w 0x280e04d8a029467 0x9ce2988f0504e5 0xc2404d868f0d0a 0x8641a74a458566) (w 0x253c4688cf506a6 0x25f44b8871309ee 0x2672548c6cb15ea 0x218e4318353048e))) (q (q (w 0x414548848f0916 0x335c3428f1305b2 0x257c0828c0b0376 0x26c00b8a03148a) (w 0x1a14486409b8d16 0x1f5449c409b8136 0x10aa3eacc1d08f2 0x11dc432837b071e)) (q (w 0x307449c8c1d08f2 0x50e0a18a92933b 0x2674501c0e11401 0x1d244b284f71d02) (w 0x26343e38af51c46 0x267622f84990086 0x2672522c2eb1bcd 0x2676058809b088e)))) (q (q (q (w 0x230242fc85f06d5 0x32e440a4a918cfe 0x2bd427a84f714ee 0x2b1649e886d11a2) (w 0x111c22f4ae98932 0x2c433f8a9115d2 0x3c5a4cec99d0136 0x2c247904ae984b6)) (q (w 0xfbc36587b50e26 0x3c2581c49912ea 0xe3c4f886cf1612 0xacc60e8c21003e) (w 0x2f660568e8107de 0x2f645848cb91021 0x13dc1f78e331606 0x1c4c3da874909ea))) (q (q (w 0x1b2c4c68af512ea 0x267422f8499002e 0x2f2c3604b038136 0xd4a5e5c63b19ea) (w 0x6ec16c8cd71516 0x2a4c0668f2f1bea 0x25d438983ef020a 0x2c0c00b895f0d96)) (q (w 0x2a2e04d899d0162 0x37d42b082d910c5 0x3cc424580cd1e5e 0x257c0828a8b091e) (w 0x5c4ce809b1606 0x218e1768ab48ac3 0x1584548867f1589 0xa0c4af4a8b8136))))) (q (q (q (q (w 0x117c24c8a8a8507 0x267405885610506 0xa8435142838136 0x3822151c2890546) (w 0x25f42be84090e4a 0x7d40c7859d0fbe 0x175c21285c503e6 0x99415186270c46)) (q (w 0x126442788ff118e 0x1e0c3e383050f72 0x24242a988af0f8a 0x25ec1ba88d48547) (w 0x3e4167c2cf0362 0x200c14582f10546 0x1a045848ebb120a 0xf2c1f7890d198e))) (q (q (w 0x25d438987b509e6 0x242448186cb15ea 0x2c44288ae90932 0x8fa151c01708be) (w 0xb3a2b0c25b0376 0x1584008827905e2 0x83c482880301ea 0x243466386811612)) (q (w 0x25d438987b507de 0x242448189010d96 0xb3e006845f0932 0xa8a4cec5e518d5) (w 0xa0c00b80b1059e 0x3fc0a142cf8136 0x200c66a8c1a9517 0x1b2c38987b51516)))) (q (q (q (w 0x29dc4014a8b802e 0xb6417883c714c6 0x9e424782d315ea 0x15842a98ebb192e) (w 0x331c340820f120a 0x1ee41828783121a 0x1b2c3e387c50f6a 0x22bc481884f118e)) (q (w 0x2c45458105001a 0xa0c00b8909059e 0x19fc486409b8136 0x257a04dc2830136) (w 0x26a141c9fb088e 0x3345a242cf8d22 0x3c1c1088bca819b 0x361c1fb825d0e52))) (q (q (w 0x1084603845311ce 0x2344436893109e2 0x1ed449e89450aa6 0x298e1e584f30d96) (w 0x85c3318bcb1681 0xf5c2e185c90b2a 0xfbc1e58a63075e 0x25d42a987b50f06)) (q (w 0x251436587c515ea 0x24f443688d1129e 0x2c42fb868d1262 0xf5e00b809b059e) (w 0xb3c24c828308bd 0x26c05883d7091e 0x26c344809b0d06 0x2432141c14b0137)))))) (q (q (q (q (q (w 0x257a139c30904e6 0xacc1418273028e 0x42c0a142738136 0x9ce13986928507) (w 0x273409d8cf315e9 0x5340a489cc859f 0x298e0a68f3487af 0x9ce04d83d704e5)) (q (w 0x63c76d43d78d1e 0x5c02d80b114ef 0xa0c22f4a8b8136 0xf5c0068a8b0932) (w 0xb3e04d82cf1517 0x1c7479880cb12bd 0xb3c24c84ab08be 0x1a341eb809b1516))) (q (q (w 0x257c4e3427384e6 0x26c0a3809b0296 0xf5e4af89b2859f 0xb3c24c809b0296) (w 0x26c0a7809b028e 0x1e6c0c78c76859f 0x16c00b845f0546 0xa0c04d82cf02a2)) (q (w 0xa0e3658af50ebe 0x1c441eb883b1091 0xa0c09e88510e4e 0x2d841eb42838136) (w 0xa0c24c845f0216 0x1f7a141c2cf0136 0x38e463b82a39c92 0x1d7c0588cc7041e)))) (q (q (q (w 0xf5e22f86cb12ea 0xf5c006846b1b05 0x3413980170276 0xa0c06180cb1e62) (w 0x9cc34082cf0136 0xb3e2358a628507 0x9ce141868304e5 0x16c53b42838d16)) (q (w 0xd943dd43d7939a 0xb6432b876106c2 0x18d416986370ae2 0xf5c06480c30196) (w 0x117c24c80b10cfe 0x1574139809b002e 0x3a6c76242838506 0x63c6578edb10de))) (q (q (w 0x26c4af805b15d2 0x9cc058867f0506 0x305c6fa418f802e 0x63c06480cb16f2) (w 0x1574139809b0506 0x1f3a04dc2730d0e 0x2b4c0c7c189030e 0x2f1c0b7843901f2)) (q (w 0x6040c38f3884e7 0x1d72141c05502e6 0x9cc04d43d78302 0x5cc04581368873) (w 0xa0c46280c30276 0x26e058809b0872 0x1f2c60e42839116 0x253433f89508873))))) (q (q (q (q (w 0x38407c8d5b0872 0xa0c2238a0111f2 0x26c48585310eca 0xfac1c88afa8873) (w 0x1cec27a8cdd1716 0x21a44c6897312ea 0x26c49d80ad125a 0x22c47287ed07fe)) (q (w 0x4040ba807b0506 0x9cc04d890b0872 0x10b62168eb28873 0x11e423b837b06e6) (w 0x25d457a87490796 0x233c434894d131a 0x23e4021893b125a 0x280407c8d5b01c2))) (q (q (w 0xa0c34484470a62 0x10e4139809b0eca 0x32644fd845e86e7 0x26344ba873b091e) (w 0x1ec21c82730d22 0x22c3f683ff1276 0xa0c472810102ea 0xc4a139c09b06e6)) (q (w 0x123c24342839302 0x5cc0478adc86e7 0x53c37b4439820e 0x240e1808f17da) (w 0x13bc37b4657821a 0x245f681cd1536 0x1a4421c8657021a 0x15642c941cd8d12)))) (q (q (q (w 0x7241dd8387086e 0x7263468439039a 0x2cb424584330709 0x5ca0e6c9d91552) (w 0x23721c2c439021a 0x2d4a1ddc9030a5a 0x10de21c810d194a 0x10dc1c280091495)) (q (w 0x72621c810d0392 0xe16483852d11c1 0x243221bc52d0fbd 0x1d7221cc8e70a5a) (w 0xbb4362465782fa 0x9ec324471d8b2e 0x1c76352871c8c93 0x27523cdc6451671))) (q (q (w 0x2b1a3ddc6890216 0x10ec4fe86311b8e 0x1a244ea87bb1526 0x3e4183443b8392) (w 0x64c0cb8d4905ae 0x5ba3ddc1a1033a 0x2b7a3e5c10b059e 0x23160e483d3156e)) (q (w 0x2b7c462808d15b9 0x1f2c0e488c587a6 0x32c5e347cb8392 0x27540858a930286) (w 0x10ee0e4843b0f96 0x233e2b6856f0c21 0x22ba47cc1051541 0x320a4afc8ab0a5a))))))) (q (q (q (q (q (q (w 0x271e4ec89d10d36 0x23160e488c513a9 0x82221bc4370fb5 0x3c3c54685d50442) (w 0x7040e28aef19a6 0x12344fe8d53149a 0xf544e883df07c2 0x12dc55484ed00aa)) (q (w 0x15340b781730976 0x42c56481c913b2 0x38fc21d88c50f96 0x27f4526858e8383) (w 0x12e425b805513a2 0x7042a6816f02e6 0x42c56481c913b2 0x38fc21d88c50f96))) (q (q (w 0x32c02a8acc8413 0x2f8a1eac16f02e6 0x8244ec88c5119e 0x18c42c282d687c3) (w 0x333a276c4870916 0x13b45548def0a2e 0x1a1c3458b0b1706 0x42c1f089c70382)) (q (w 0x10ec4ec88cf118a 0x354c56641c18412 0x5cc0488055038a 0x27642588d1302de) (w 0x10ec08581c10392 0x7241ea40919592 0x8262a489d88393 0x15221eac5fb1ced)))) (q (q (q (w 0x1f2c4ec89d50122 0x42c0e48a9e8123 0x2443e58ac913aa 0x5f43e740918382) (w 0x7260848ba68383 0x2764285893304e9 0x10ee084816e87c3 0x2b24276c9d10871)) (q (w 0x380c71f89d907c2 0x1616502885687c3 0x239a2c7c0fb1b69 0x12843ff452f8a5e) (w 0x5e40c187d08bab 0x18c60818b8c8bf7 0x203a0e0c1c10fe1 0x369a3e5c7e90306))) (q (q (w 0x2422462c193033a 0x912296c8e30a5a 0x12dc2a649c7811a 0x27641f089d513f7) (w 0xd7c08481cc9497 0x27ec4ec41cd86c6 0x94438e49fb87c2 0x14be29788fa8e3b)) (q (w 0x294054822b00f1 0x2b8c4fd852e80f3 0x2a652583e113b2 0x18d21f0c1830025) (w 0x19142198677050a 0x27ee34b8672850b 0x1f9a525c0d9073e 0x38b44514a639c5a))))) (q (q (q (q (w 0x2fe253bc8930fae 0x77c6b94a8b8b4e 0x2b2427689d883bf 0x19fc6d78f0c89db) (w 0x18c45668a5f011a 0x27542768be5039a 0x73605489d90a8a 0x13b605483ef0e39)) (q (w 0xe6c33986290905 0x2f8c4ec46298746 0x152238ecac913aa 0x320252fcad70976) (w 0x165437e858b0362 0x13b436287130776 0x1a940c1825112ce 0x2b5417180a907de))) (q (q (w 0x1a1421b895f0122 0x14b42a484b11a26 0x2754054867f0ab2 0x1c741c28acb1592) (w 0x297c4ec8439039a 0x2460e689d513b2 0x12e457c843316b9 0x24425c8548870b)) (q (w 0x2460e689d513b2 0x73622b84630c69 0xeee0a3814b0e55 0x276420a8ab317c5) (w 0x42462d44338152 0x24cc219894a886f 0xe6c24144338122 0x27642a28ab309d6)))) (q (q (q (w 0x4245dc44eb8152 0x13bc23e816e89db 0x53427689cc8a5b 0x26142968a0509e2) (w 0x276427582090962 0x1612104c0910152 0xd9c20f8edf0392 0x10cc2fb820906c6)) (q (w 0x24434180910152 0x826493836a8153 0x2a404886830a5d 0x2a621c868d0123) (w 0x372219c14b15a5 0x10e60918127054e 0x2a21adc35b0ed9 0x322a048c0910d02))) (q (q (w 0x2a667b81510206 0x276a275c1091399 0x266c2458173005e 0x2a4289813b09d6) (w 0x28a446044ed87b2 0x282a1a5c34b0a5b 0xd2c38986fd057a 0x3c0d882b104ca)) (q (w 0x346578a83048a 0x4f419e805500b6 0xaf604880b10bee 0x24412382410161) (w 0x7062fd81c08697 0x4f420d834b057a 0xf3c181805500b6 0x7342c38e12857b)))))) (q (q (q (q (q (w 0x28a4189852f84ca 0xd4c38987071182 0x24471b868b0cfe 0x28a452c834c8b0b) (w 0x1fec0bc881e8b0f 0x1a9429785868d4b 0xaf471b834b0b0a 0x42c59a8483079e)) (q (w 0xda422b846501c2 0x33dc6968173135a 0x4f402d80550a46 0x4ac345867f09da) (w 0x243215ec0910a9a 0x13b64a288e71a52 0x120c2c1810b0509 0x1e6c339800d153e))) (q (q (w 0x34b40548457070a 0x38d43148c4106d6 0x19fc2a683d9057a 0x40c27540a98d16) (w 0x2a433f816f050b 0xe16775890c857b 0x186115822100c1 0x2a415e86e70161)) (q (w 0x362c30a40a98122 0xbc015848a857b 0x1bfc5e08ce089d7 0x148e04883b3140e) (w 0x247419f81890a81 0x361c291875f0122 0x251448e84f30fde 0x2732291c90d11ce)))) (q (q (q (w 0x148c72d84370c62 0x19fc054851f0d0e 0x235c0c487da8153 0x148e0c487de886f) (w 0x2542297cccf1bdd 0x2a9429788a916e2 0x303462082470c16 0x12e425b88cf1616)) (q (w 0x1a2c343867f0a8a 0x19fc48e80910152 0xd3c3a88d288a5f 0x1ac451482ed070a) (w 0x252c4a888151882 0x12ec25c84f31266 0x19fc4a2890d096e 0x239c48e86870152))) (q (q (w 0x209a297c52f0cfe 0x20e22c1c80302f2 0x24cc40a8c4102f2 0x19fc48e84b70976) (w 0x239a297c0a90a5e 0x13cc57a45858cfe 0x18a604886b3091e 0x4ec318cf270161)) (q (w 0x24407d817302de 0x5c408186308d8b 0x2032318c09102de 0x4ac6398d29030e) (w 0x1b144c687590c62 0x1acc28f84f30c52 0x1a1c2c280910a62 0x230433f852f0152))))) (q (q (q (q (w 0x3102054c68b0cfe 0x191c5a8451f938a 0x20140c187e08a5f 0xf6442d418f831e) (w 0x16162d98b3687b3 0x1532314c08313b5 0x3143de4631882e 0x1bfe17c8dd28d8b)) (q (w 0x1b2a383ce35157d 0x2444b946cb8122 0x1d466c68cf08e3b 0x23923b6c5971c59) (w 0x1ab4485479b8d5a 0x216e04180a48f7b 0x1d8a4afc32914a9 0xb9c35d476384ba))) (q (q (w 0x25ce0be87de92cf 0x20ca4c2c4b713a1 0x2bd475587c10302 0x24405847c18122) (w 0x266e35689508163 0x2224eac8cf1705 0x1bec1c04089838e 0x276625d854c8703)) (q (w 0x39024edce5b0fe9 0x71c2c94a29837a 0x117459a4a55870e 0x60448b4a5988ae) (w 0x24450f4a5f9066 0x2a36365875e943f 0x652548cb6905a5 0x2a6e16b8cef020a)))) (q (q (q (w 0x150a23ac09108e9 0x24429f45438122 0x139e04884e68a7f 0x138a272c09109c9) (w 0x2442a044e38122 0x14f6048853c8a83 0x11ea23cc09108f1 0x24423b447b8122)) (q (w 0x13a604884e888ef 0xfa2330c0910cc1 0x2441f543e98122 0xf9e04883e687d7) (w 0x2bd21f6c09107d9 0x2444fb4a9f8122 0x1486048852093ef 0x2ca23cec0910f39))) (q (q (w 0x2444b84aa18122 0x1a9e04886a692e3 0x1f123e3c0910f8d 0x2444c647c58122) (w 0x1f2604887c8931b 0x1eda55ac091161d 0x24443347b78122 0x2afe0488bae90cf)) (q (w 0x2e2a562c091164d 0x2445d64ac78122 0x2b2e0488b649593 0xdfa024c0910091) (w 0x2444ba437f8122 0x25ee048897a92eb 0x1d82566c091180d 0x24459747618122)))))))) (q (q (q (q (q (q (q (w 0x2b5e0488d3a95ab 0x338a4bfc09112fd 0x2444b04add8122 0x1c2e048870a92c3) (w 0x388a56fc09116e1 0x2445154ae38122 0x279604889e49457 0x2202577c0911b09)) (q (w 0x2444b148818122 0x2bd60488b7292c7 0x1362581c09118e9 0x24476944d98122) (w 0x2c9e0488ef8961f 0x3b8a594c09119b9 0x2447634b2d8122 0x25f6048897c965f))) (q (q (w 0x1f5204dc0910135 0x24400b47d58122 0x2cde0488ecc802f 0xa3259cc0911831) (w 0x244139428d8122 0xae0158ccc8123 0xfd403e807f0855 0xdd41d987ab07da)) (q (w 0x253c4958c2280fb 0x31047478ace80ff 0x2c2139c4151256 0x2d1603d8b418482) (w 0x358c11f8e6911ed 0x1ee427484210162 0xfa439a87370ea6 0x327c0988223168a)))) (q (q (q (w 0x1a1415283b3117a 0x183c34186a31212 0x2bb433b8b230b2a 0x1a0449c89410ce6) (w 0x238c4e8864b16a2 0x2b3c261841507de 0x1fc13988351256 0x1d2423c407f929e)) (q (w 0x24f43ca847484e7 0x2c5423b47959b32 0x2a465488634962b 0xfb25a9c56b159d) (w 0x1fbc08d87ab012a 0x1d1c12e86d11386 0xb7c23c80b10e96 0x2a4204ac3b301d6))) (q (q (w 0x24cc5ef411b84f6 0x95c05846d18cfe 0x1fc74786d096bb 0x18443228b1c8da3) (w 0x1ec6334b1d8ce6 0x1dd405883ed0afe 0x1c2c3ab81f31386 0xe141d9832909da)) (q (w 0xdd44a288391182 0x2e0c2ca893d11ce 0x3104343868b163a 0x24cc36884f300fe) (w 0x2c2a385c8fb121a 0x1fc38585b10d0e 0x22a2385c9330da2 0x15744a2811b012a))))) (q (q (q (q (w 0x243412b886f0d0e 0x239c1ba8815091e 0x5e405888fb127a 0x16cc33586711072) (w 0xf7c5af8c0d0c22 0x13345558c41102a 0x1b4403f870b0992 0x54204ace051266)) (q (w 0x5cc0b780570192 0x1a2c14f833d0d8a 0x183c343855d039a 0x19cc57686771646) (w 0x2b3c62086451712 0x1fc04a84150a8a 0x21ba04ac9330da2 0x348453081e7045a))) (q (q (w 0x19ec32384151266 0x2acc26485b10ce6 0x1b4403f8933012a 0x46e03f867f012b) (w 0x38a20e6c0eb1629 0x183c2a646c586ea 0x90401681ce8da3 0x1d5e03d8c988e17)) (q (w 0x298611f8c450481 0x2c561d9823311e5 0x181c302821f0b45 0x2d866da80b0963b) (w 0x2d4474282a91bc1 0x1294254872896cb 0x2dc615482fe894b 0x343a5b9c10302e5)))) (q (q (q (w 0x77e2d3868f03be 0x2c25bcc40f1d69 0x2e0e16c82471a2e 0x19da5c5c351069e) (w 0x31b25c6c2f31ac2 0xbdc51484c913ea 0x37ac65e49f59826 0x345c61982210056)) (q (w 0x1532015c1c518da 0x9e46fa4221981a 0x4160828a389453 0x25ba51cc3d10c09) (w 0x25be33d86770b62 0x15061f884f70a81 0x1dba5d3cc850b6d 0x358472f4bad83ce))) (q (q (w 0x17a462f4baf85e6 0x2f063258b509773 0x8b65af822d1601 0x168a2f2c5e51345) (w 0x4ec39345a383ba 0x263c6bd8bcb82de 0x60441a81890fd6 0x1c9a5ecc1871022)) (q (w 0x2f6407980f71cb6 0x62440888350fd6 0x1c9a5ecc1870302 0x3132603c0f701e6) (w 0x329c4444c0b811a 0x5740914c138e4e 0x18c43f54c178a92 0x274441a84cb02fa)))))) (q (q (q (q (q (w 0x2f6448c892b0a32 0x346d14c19929e 0x24644958e789837 0x1a9a622cc1917b2) (w 0xf7408e4c4b8e36 0x31143f5817d106a 0x30642a4892b160a 0x24642a58bd91232)) (q (w 0x304a08ecc1917b2 0x20d408e813d0276 0x47662287eb02fa 0x253c28c83370141) (w 0x34546628259193e 0x394c06187270062 0x2c40458db51c9a 0x1fac0bc88351256))) (q (q (w 0x246408e88110306 0x19c42d40a197b2 0x31042a283a90142 0x1fac0bc88351cd6) (w 0x246408e88110306 0x58219bc92b17b2 0x11840508067027a 0x39ac19b854b1a26)) (q (w 0x60c0bc87eb106a 0x2f6448c811d1022 0x30c39340679256 0x150c50483ea8143) (w 0x1d54274411d87fa 0x7142c943378c4e 0x216e68081748eab 0x37e21e80df019d)))) (q (q (q (w 0x3082504c429143d 0x10a42744bd98e92 0x3066342845e9827 0x3862622c553171d) (w 0x24cc4cd8aab081e 0x251262dc33f193a 0xe142a988c10d1e 0x36642ca8a0f0f2a)) (q (w 0x2d7c3088429127a 0x13cc13a83df121a 0x23ec264848f012a 0x266c555840f0972) (w 0x316c19f8c9d1266 0x266c555840f0a96 0x9d619f8c9d1266 0xcfa1efc7410bbd))) (q (q (w 0x11ea3a0c2750a9a 0x1d4c3a284e5172a 0x326421487350e6e 0x2acc49e890d06ea) (w 0x186c49984f317fe 0x23ec13a899b012a 0xcfc20a83ef11ce 0x9d419f8549193a)) (q (w 0x11ea3cac07b0e82 0x1d4c3a284e514f6 0x5d2507c7350e6e 0xbcc0e78b7d1a2a) (w 0x346c6be82431c1a 0x283c1f383af0162 0x2bb459186770c1e 0x1e541f7868f17fa))))) (q (q (q (q (w 0x2b3c2318c4109e6 0x186c5ff893d06ea 0x243421488e704ea 0x1d0420a89331566) (w 0x266c64e809511f6 0xcfc13a8549067e 0xdd4613893c8f2b 0x23ec4cd8c9d06da)) (q (w 0x2ff42a44a0f91ce 0x25430d893304ea 0x29ee64e899b067e 0x22a40e182cb1ab1) (w 0x90c46081b11902 0xfac486807b0d22 0x1ddc381873b19c2 0x1654307857b0ef2))) (q (q (w 0x239c16c80b114f6 0x24f42a98a0f07de 0x105430d85591756 0x2543ca89450e82) (w 0x1de619f899b193a 0x7fc0a48c911151 0x2c470684f104da 0x1a445a283af1182)) (q (w 0x24341f583e70c46 0x1dc4214873b14ce 0x193c2bd87a10eee 0x16cc307863708c6) (w 0x19ec4b786770b2a 0x2eac49e85530ef2 0x239c47d8275141e 0x2b3c20a840f07de)))) (q (q (q (w 0x186c2ac87411266 0xcfc4cd8c9d012a 0x1bca1d7c795128a 0x12c10b80b706f2) (w 0x189c2bd895715fe 0x1ee42748dc90b86 0x1cdc3a9878314ce 0x2de1d985530e6a)) (q (w 0x2b3c5f18bff14b1 0x186c1d78c011266 0x266c13a833f012a 0x9d419f854d193a) (w 0x9d63598e20812b 0x1ac448b433f96ba 0x6ac13a43af8d66 0x25220ac1ad034e))) (q (q (w 0x1ab445f44638d0a 0x1d06356894c8c9f 0x1a8a3bcc6b31225 0x251a3cac5e90446) (w 0x10a448347a18d62 0x24524cdc6b111ea 0x1c2c11f4a0f8d66 0x2ee415282748e17)) (q (w 0x9b445d4a59812a 0x14164d2850494f7 0x2c24d2cb930cf5 0x1acc48c4b7d9986) (w 0x38dc26483ae9727 0x316e35689429773 0x25262fc6ad1b7d 0x1ac41044c758cfe))))))) (q (q (q (q (q (q (w 0x31de33f87408413 0x241a641c6b11065 0x1ac44074c858d62 0x325e35888f49917) (w 0x235a64ec25d0161 0x2eec3a34ca58d66 0xdd45d288730bae 0xfec3f04bbb8aa6)) (q (w 0x112429b83590e46 0x38bc1878d2909d2 0x95c39082750516 0x177c058878f04ba) (w 0x299c6708dc903ea 0x1dc439d87590f06 0x285c32c857b0eee 0x32941d983af0bee))) (q (q (w 0x13a229bc5670aa6 0x1e4435a86bd085e 0x7dc0fa85df0f1a 0x1d643c18dc9031a) (w 0x177e1d987770ee2 0xcde2178271066d 0xf7e0fb81f507bd 0x1c8618a8e891a51)) (q (w 0x1e2c3c486c90eb2 0xecc19b83df1b92 0xc1422986208eef 0x372421387850f0e) (w 0x4cc35a83df13e2 0x177c4ac8777026a 0x14dc1aa837106f2 0xebc2fb80950ace)))) (q (q (q (w 0x1e8a1efc553194a 0xc14270829308a6 0x243a270c5c30f0a 0x7dc39045df8d66) (w 0x4cc19b4621826a 0x13a427084e2866f 0x1afc3d88729084e 0x841b88621066e)) (q (w 0x255c4ac857d0af6 0x1e2436487b90eb2 0xf7c2e1878b0f0a 0x18442ca866b0b66) (w 0x2fdc1e185e70c2a 0x2542a98bbb0a02 0x196420a83af091e 0x32941d985df142e))) (q (q (w 0xf7e33f8b92866f 0xcde04a89cb066e 0xcda270c6830129 0x1de404a8a0f0d06) (w 0x272219bc0950d02 0xcde04a83370d0a 0x179c5fb8e4717f1 0xcdc2d38b5f1342)) (q (w 0x10541d78a17012a 0x1a8c3358996866f 0xdd461387788bbf 0x2e4c21489e106da) (w 0x14041f7848f0cfe 0x272c1d98a170966 0x1a04507874f0d06 0xebc04a8415066e))))) (q (q (q (q (w 0x31d42ac4621994a 0x188604a86210d02 0x9d2390c6810ab1 0x268c69a8d2704ae) (w 0xebc50b80950b4e 0x96c69382748e9f 0x285c04a860f04ae 0x1dcc2be4777875e)) (q (w 0x8fc03d81b107d2 0x1e2e3ca8a810f0f 0x35a23c3c7870481 0x7cc1078dc918d2) (w 0x272c1d9878b0f0e 0x118c50786830aa6 0x184c2ca866b0d02 0x1d3c3bc87770bbe))) (q (q (w 0x19fc1ed8b930e42 0xe840588621083a 0x329419b83ef12b6 0x25450b83af082a) (w 0x15f46c883e8866f 0x1e143c487b90e76 0x316a231c5531b92 0x118a2efc3371556)) (q (w 0x2aac3cd44638766 0x7cc3c34621866e 0x118e1d9855308c6 0x24ea03fc07f0e81) (w 0x1c8619b86ad1556 0x1fc2318aab0f79 0x1a04341867f0bbe 0x365431083ef012a)))) (q (q (q (w 0x7323a0c337081e 0xf3c453881304da 0xdb42c98d9d0d5a 0x2c1422f842913c2) (w 0x1ef432783b31552 0x177c03f87210b4e 0x1a0c33f87410ab2 0x165431086850d02)) (q (w 0x123c04a8d950c26 0x73619b840f07de 0x2fe44f083750e41 0x1fc2ac84290766) (w 0x1a0c33f845f0f7a 0x1a0455485df0d0a 0x2543cd8c5f035a 0xcdc20783ef091e))) (q (q (w 0xecc2148d968c9f 0x2a2c7058ebb1c52 0x2d4c70786810d06 0x12e42618d271832) (w 0x95c12d864f0236 0x123c04a81cd0c1e 0x73619b854507de 0x103c0e6856f1555)) (q (w 0x15645fc4545866e 0x2aa43048c770c36 0x15bc04a85e10a8a 0x182619b840f039a) (w 0x31d403f8ba51425 0x1a0c3de86090e42 0x18842ef85451552 0x7342b785d70bc2)))))) (q (q (q (q (q (w 0xcdc207848f012a 0xcdc57b81cd8162 0x2aa41d38bf88a8b 0x14542a545df86d6) (w 0x233c2a283370bbe 0x284a2efc095039a 0xd7c25b87211776 0x15643de85df10be)) (q (w 0x1a0434188cf18b6 0x15140e6848f012a 0x1fe3cd833700fe 0x6b40d381ab18bd) (w 0x1fc4678c228a8b 0x31d40e68337012a 0x31b433889a680ff 0xfa20e6c9371146))) (q (q (w 0x14542a583ef0e62 0x2ee471b84c30412 0x4ac04a833700fe 0x177e35889368413) (w 0x270c3a9820909d1 0x123c23b87470e86 0xecc63a87a10852 0xcdc71b84b9192e)) (q (w 0x2f444a9420980fe 0x1ac40e6460990d6 0x82407080eb0c12 0x123c63a87a10ab2) (w 0x133464584b9192e 0x16f403f83371c6e 0x344c2a541cd8766 0x7360e680b08413)))) (q (q (q (w 0x1fc0e686831909 0x1ac447041cd812a 0x1826340893e866f 0xcdc0e680950d62) (w 0x14642a4407f80fe 0x18860548a4a839b 0xeba327c9a70161 0x2caa390c07f0a92)) (q (w 0x1ecc27147318c62 0x1d061ba842907ce 0x13923c3cce10c11 0x270c3a983eb13be) (w 0x5ba3a1c7470e86 0x48c09382a702ba 0x11ec07080eb101e 0x28543d0899b0e86))) (q (q (w 0x13cc71b83a50746 0x1c842858c8513a2 0x1fc1d78927192e 0x1e820aec6b1012a) (w 0x11ec4cd87438cfe 0x3ac3c387370e8a 0x27440ae89ab1916 0x325c390850b190a)) (q (w 0x1ac404a83af124e 0x37606e812282bb 0x177c2d68a150ef5 0x5743bdc36d06ea) (w 0x1c844e88e371146 0x1fc1d78927192e 0x1dea0aec6b1012a 0x249c4e88e3700fe))))) (q (q (q (q (w 0x2541d787210d62 0x3a457d477b992e 0x11ec24a80b301d3 0x3084645862509c6) (w 0x1e8417c86371336 0x1fc50a867b0ce6 0xe34279892510c2 0x3214358892713a2)) (q (w 0x2541d787210a16 0x3a2059ce37192e 0x139423d8495025a 0x21844cd8c210e82) (w 0x27441c684f3124a 0x142c64286b1124e 0xebc39085191906 0x322c3a18c97012a))) (q (q (w 0xe8c2d689ab0bbe 0x1d4c53387450166 0x1dec3c387350e6e 0x32144e88e3702ba) (w 0xebc49387210a16 0x1822059c6b1012a 0x13cc3588595188a 0xebc390850b190a)) (q (w 0x27ec2ef87a1012a 0x31d428587a11336 0x1fc71b8c97075e 0x228a074c0950e42) (w 0xecc50680eb0c9e 0x16b4340893f0ab2 0x38dc63a87a101d2 0x325c2858c8509e6)))) (q (q (q (w 0x2cc1f789ab1916 0x249c04a872113a2 0xf2074c3af0d62 0xeb42c881ed004e) (w 0xdd42ef85ad0cf6 0xfbc4d580e906da 0x38dc03f87310166 0xebc04a872113a2)) (q (w 0x9e64b86b1124e 0x2744288850b0c41 0x249c3908e37004e 0x25403f83af0d62) (w 0xf66b18672804f 0x1d3c15740b396a2 0x12fc6928b350b4e 0x2cc32586950d2e))) (q (q (w 0x1fc24180951c6a 0x4b64e28b2a81d3 0x25450b815d8a8a 0xabe01381ed80fe) (w 0x25428088ef0259 0x2521d6c02700fe 0xebe03f80b30d2e 0x254340855901d1)) (q (w 0xabc1d684870216 0x9c03f861b0852 0x46c1ef40e98842 0x3a40f682af812a) (w 0x1a0c3de40e9804e 0x1dcc64c41ed812a 0x88c2a98b450af6 0x23a448283751d76))))))))) (q (q (q (q (q (q (q (q (w 0xa9c35185950c1e 0x2bb405986811206 0x11a41f78b230ce6 0x34942a3864b1782) (w 0x27ea1d6ca111c6a 0x1a0c1d689d10b62 0x46c04a807f1c6a 0x9c21080e903da)) (q (w 0x46c34189ca8237 0x2c2074c09501d2 0x184408dc6130eee 0x285c03f89fa83db) (w 0x7b601381ed012a 0x2c21d6cd2f0879 0x29641f7860f08c6 0xd94325896f0d46))) (q (q (w 0x1fc3408a0f075a 0x165427089cb082a 0x169c3bc85b30b62 0x19fc5c9802703da) (w 0xeb21efc095142e 0x19fc1d644638c96 0x16c42d383df08ae 0x9c03f809503da)) (q (w 0x1af20f6c4e1142e 0x25644ab84e906f2 0x1ee43ac87af0af6 0x1e8c3c287890c82) (w 0x31d45c985530b86 0x111414586851392 0x169c1b582750ef2 0x2542ca85b10b66)))) (q (q (q (w 0x285c32c8415004e 0x1e8a13aca0f0766 0x2e4c1d985531572 0x25450b807f142a) (w 0xdac1c1843c87bf 0xf7c3bc8bc10b12 0x283c13a8a150ab2 0x175c2f485e70bc2)) (q (w 0x9c03f809503da 0x272c20a8a1701d2 0x1a545a841ed89c2 0x19ec0f3833e84eb) (w 0x268c5a8864d0b4e 0x1fc04a8a1704ea 0x1a0404a4275804e 0x14dc5c28770867f))) (q (q (w 0xdd45c783cb0af6 0x358c05b85010f56 0x184430a89c90b2a 0x3a403f80950d0a) (w 0x283c2a989cb0766 0xabc13a8779067e 0x9c2708a1703da 0x2dc3d58500882b)) (q (w 0x1de403f85951ac6 0x10541f780270236 0xcfc50789cb01d2 0x285c0f682af04ea) (w 0x19ea05bc02709c2 0x1fc04a868516fa 0xcfc05b85b3142e 0x19ca05bc027142e))))) (q (q (q (q (w 0x140431b8c450b2a 0x2dc27983af156a 0xcfc50783b30aa6 0x1de44e580e900fe) (w 0x285c0f682af04ea 0x140205bc02709c2 0x1ee42bd83750166 0x170c2ca86370f0a)) (q (w 0xecc2a983df0f46 0x2dc2eb85e1141e 0x7b415782750ef2 0x25450b84e11396) (w 0x2de074802700fe 0x19ca074c0450d69 0x15c4692411b8c96 0x2dc34b811b0ce6))) (q (q (w 0x19cc04a807f004e 0x15b4096411b80fe 0x1fc01380b70236 0x25405b815d012a) (w 0x1562013c02700fe 0x16cc50a8b47182a 0x34e43258bf4816f 0x2c8c351411b8bd2)) (q (w 0x3294096833682bb 0x25403f802711b6 0x268c12b8876804f 0x193405b8e0f0bd2) (w 0x1b2c5ed407f96a2 0x7b65ae8614812b 0x11ea13ac42909c9 0x1f4c41442af8852)))) (q (q (q (w 0xd3a19bc0271162 0x41c5f6433f9896 0x42c24343af8012 0x108421488d307bf) (w 0x22ac365895e882b 0x1ffc41181790d0a 0x16c416c82f91a72 0x383c2f486730cee)) (q (w 0x2b32234c5851d86 0x237c46a8553082a 0x190c47186810d06 0x237401384690c6e) (w 0x2cc469441580fe 0x189c75686370842 0x154c3e383050c46 0x237c46a88e304da))) (q (q (w 0x1a04341867f1156 0x105444988dd0d0a 0x1ffa03fc02700fe 0xe6c2c440b385da) (w 0x1b2c3cb4415969e 0x94430244698c0e 0x14061008e5c89c3 0xfa229bc74908f5)) (q (w 0x31fc3e24545962a 0x16460138a2a8b0b 0x27cc6bd84331365 0x10ce22f81791002) (w 0x209422f8e4d10f1 0x2b0c3e444338866 0x2ec46208ef48bbf 0x10cc5a687dc8c13)))))) (q (q (q (q (q (w 0x188604e8ea28867 0x37234ac0d302c1 0x36e206ec3610742 0x2dc433d4721854a) (w 0x296c3e447358ce6 0x6f476c8c5c8e6f 0x39e460289d08e83 0x1d3e1fe85428e87)) (q (w 0x1a723b8c0270d95 0x1654716469d8d0a 0x14442d48cd88ee7 0x76c5d145a993a2) (w 0x1de615a8ae48eef 0x23ea3bdc73b1319 0x165438a469d8d3a 0x1c5630a8611048e))) (q (q (w 0x1e1672f8c2f1d09 0x32822efc3b30bbd 0x13a2199c3350666 0x228421487878766) (w 0x1ca23c4c8971126 0x1eaa3c6c491092e 0x1ed4584478f8ef6 0xfcc39447918e26)) (q (w 0x9c54f43f387f2 0x150c4f58c1c87f3 0x16c373479b8936 0x1e8e1288a2a8f43) (w 0x1ece0be83290b21 0xdd4139c2731319 0x2096013898c8f7b 0x9c3e3485f8e92)))) (q (q (q (w 0x254e013897490d7 0x5ba4abc29702dd 0x23c386495f9a9e 0x92412689668e1b) (w 0x11d24b3c351069e 0x1a144a5442b8856 0x914042826292df 0x30c433d40859ad2)) (q (w 0x172639b85c89337 0xb1239bc2e1117d 0x268611f81b114ba 0x27260d185e91475) (w 0x31724e5c26d1589 0x1b1c6ff49df84b6 0x27ae075847913c3 0x48409283a91539))) (q (q (w 0x16602c83be941b 0x30321dfc2df0585 0xe9c74e4a0f92b6 0xa044cd85b706c2) (w 0x95c3e64a1384ee 0x9dc2b0823f142f 0x390c6ab8df29497 0x284c01584b90cee)) (q (w 0x292c13b82810f9a 0xb3410182c9147a 0x237451988d28057 0x284e46a88e311be) (w 0x19da51aca351225 0x29666f0844108aa 0x212a54ec49b0f9d 0xaba425cc4116da))))) (q (q (q (q (w 0x41c77f42af86ea 0x292e1018a4a956b 0x2424032c0651209 0x390c1e08df29573) (w 0xcd4036815e8783 0x2ad40a580f904fe 0xa044cd85b30f9a 0x57e13b82c9147a)) (q (w 0x1d146e2817b153d 0x1a446848ad30f8e 0x42c0a580f901c2 0x130c0bdc281004e) (w 0x57e0af848f156a 0x2214441852b10f5 0x134c1de888910f2 0x9940af848f06d6))) (q (q (w 0x29640a580f901c2 0xb3452585b104fe 0x266c55a868f0216 0xb2413b8785147a) (w 0x30ec43e415f8502 0x292c07c817b0fee 0x28f455a810b059a 0x1b41e0417b8592)) (q (w 0x295c0bd406d866a 0x57c33b8df300da 0x266c2d987cd004e 0x28f452582770502) (w 0x2ad40a582cd0592 0x3b7448b406d8d0a 0xff40c3879a82bf 0x21e4443887b10fa)))) (q (q (q (w 0x38443b87f71112 0x1b401380f90216 0x80c4e3417b8502 0x5ee55a82cd02f6) (w 0x307413fca8f1c59 0x24e448188dd0fca 0x15ec2a987e6877b 0x1d1c52187751c5a)) (q (w 0x237a1e0cb2706ea 0xf061e088d50a56 0x24243f5827f0fa9 0x9fe1de83c111c6) (w 0xef631284291571 0xaa1e0c6851335 0x80c11e81eb0d0a 0x2ad40a58ad3059a))) (q (q (w 0xf043358c248057 0xa0413b82c902f6 0x19dc247827e8a57 0x9dc1e085950a56) (w 0xb2455a814b15a6 0x25bc132828101c2 0x15640038cbd00da 0xa041668ab50216)) (q (w 0x1ec015887884ff 0x10043cb8a0707d2 0x23a43ee83b31c5a 0x9fc47988f511a6) (w 0x5ec56983c10b2a 0x1b416482770502 0x1a3c55a814b0216 0x1164221402b8d22))))))) (q (q (q (q (q (q (w 0x3a62036cbe10cee 0x322448b417b8986 0x1a4319427f9992 0x38d473f4069800e) (w 0x397c26382fe8503 0x6a45fa864515f2 0x39ec11643c18346 0x10041f544438356)) (q (w 0x14ae1cb85a2898f 0x1d1e17986471cbd 0x9ec3238a910395 0x133433d41cb85e6) (w 0x3ac23c478585f2 0x19ea3e6c49b0f37 0x3a5465047dd9556 0x21e601582d490ef))) (q (q (w 0x21ee1b58a411a49 0xb4243ec4990a7d 0x6fc17b887990f2 0x220e2b78e8a837f) (w 0x23e2442cf3918f1 0x14642a548878012 0x23ce0ff8c0a91a7 0x26a3a7c6af0e9d)) (q (w 0x1a140ef409b8d56 0x23e63568a4483bf 0x1a24cdcd95141d 0x233c58540698346) (w 0x233e4678aa4938f 0x7ea503ce3517f9 0x15943bb41fb831a 0x3761d280dc8eef)))) (q (q (q (w 0x10b2507c6b11715 0x1acc59c442d86b2 0x1f0601387c09483 0x1c52231c66b08c5) (w 0x60414646ad8d5a 0x1c560138350851b 0x2c3a04dc6590135 0x1abc08e4a458d52)) (q (w 0x1c5e1798716823b 0x118a357c6af166d 0x1acc14644638c86 0x2c041e08cb0851b) (w 0x38423b43c19346 0x18ae31584829497 0x28ea52bc1311051 0x13ec3924a3b844e))) (q (q (w 0x3bdc47444fd89fa 0x240a2a2c54507d6 0x23a43ef89071df6 0x2a3e0e280b094b3) (w 0x3bea548cec912e9 0x361c4ba4aa58ef6 0x346c3468058956b 0x299c1de8a2680b3)) (q (w 0x3cac45843bd8b0a 0x205452488a8944f 0x258a524c91d12a2 0xbb445f4963951a) (w 0xc42444a8d8ff6 0x25c2244c3870b26 0x8043854ab985c6 0x2b0e6ae890c8403))))) (q (q (q (q (w 0x252239bc737111d 0x2522572c8a305c2 0x2bb6472891b0d5e 0x11d250bc25b142d) (w 0x9944f34af786ea 0x186c2a8855f0c4e 0x2c2675e88e08abf 0x223622e895b1119)) (q (w 0x11dc44f80eb1015 0x5f43f04b0b95ee 0x2c2587c1371052 0xff445d4b159ca6) (w 0x2cae12d8d9e9647 0x7ea042c2070109 0xc4c188804b0426 0x86e1ca821a966f))) (q (q (w 0xe5670c84171095 0x2a9a20bc0e10f39 0x2a9e28c81cd15c2 0x271a59ccc2d0d45) (w 0x2ffa34dc6110d36 0x219a4e3c5a7111a 0xbe473248678852 0xe8c30785b6968f)) (q (w 0x1a0459f85f08747 0x98c425833a8be3 0x19b435182a50d0a 0x3542307c1eb0ada) (w 0x15b44e8860f02f6 0x250a307c5ad0b4e 0x34da425c8a114fe 0x152428a85110356)))) (q (q (q (w 0x29fc1d1854c94ff 0x36447b43a38346 0x2cfe01387c494ff 0x9c5664b4d8ea6) (w 0x15241d189fa959b 0x27ee01380948747 0x6ac4e8850b17dd 0x152428580a90a92)) (q (w 0x2e16194883096e3 0x2d0a5c5c3b307d1 0x48a5c7c3750aa6 0x27425c9c127054e) (w 0x24aa5d1c519105a 0xca44114ba58cfe 0x2eee1e1835c9773 0x1c425e0c2df1005))) (q (q (w 0x38b43f54bd1971e 0x218c4014bdb928e 0x218e01388e91216 0x24da270c40109c1) (w 0x251c483893f1466 0x2e3c4814be191ea 0x23a6485890511d2 0x2fbe6988d430a99)) (q (w 0x164a396c72d0af5 0x1d0c48d4bf59b4a 0x5f40c088130fda 0x2dda497c92f02f2) (w 0xd4410a80af0522 0x1c6c0ad8159069e 0xca444040af8db6 0x6243f641598262)))))) (q (q (q (q (q (w 0x24673415b9236 0x362427c82a2842b 0x1fc2148ca9f12ea 0x186c60042a385da) (w 0xf141e685c28db7 0x7740ea857c878b 0x268c1ed8b008afb 0x1fc40c0880487b7)) (q (w 0x61c0bc882896ef 0x154c45b4bf996ee 0x33ec4504bfd9172 0x300624c897497ff) (w 0x152a26cc49909b1 0x3cc61f4c0b9882 0x36d47298e39194e 0x305604780b0981b))) (q (q (w 0x372402583790e3d 0xf141c7842f084e 0x20642a98d2907da 0x296c4e183b31716) (w 0x109e4c687590f92 0x90a0f8c1f10755 0x6144ba43ab9b3a 0x29ac35b418587fe)) (q (w 0xbb45224a6b8282 0x48e22a81229833 0x23fc4948dd511d9 0x1f12476c5690ac6) (w 0x28cc3f343bd877a 0x1d2423b47c58fca 0x309e0048d7e984b 0x48a616c2510f65)))) (q (q (q (w 0x2a8c2a6412388b6 0x1d642734aa39c6a 0x30c607f8c6c985f 0x7be2c581ef1b4d) (w 0x309a40dc08b1035 0x4c46094c3b81fa 0x4ec3b24c3f8766 0x9443f34c45827a)) (q (w 0x2d4e5c48b529897 0xdac1cd862b16a9 0x28541b580d51436 0xf6c5fb8af916a2) (w 0x324a06ac5a71b2a 0x2692315cddf1bb2 0x9443f745b38b66 0x396c6b88172934b))) (q (q (w 0xc7416b4a158116 0x32f4004803317da 0x244a57ccda517ea 0x216c5f84b559d96) (w 0x1d5465e802f0066 0x23c538402f838a 0x2ea242dc1990eab 0x1ccc64d4ba9811e)) (q (w 0x88c1188a608e67 0x6446e4885c97eb 0x28ec5304c5b831a 0x91c09589a09477) (w 0x26863538703114e 0x222c0958e530fd9 0x60c079881298bb 0x2343b28a2b02de))))) (q (q (q (q (w 0x91c62fc171011e 0x2345e3876498d3 0x8fc12089a1005a 0x9c62e8c6918be) (w 0xc3c095888b03e6 0x1412186c8bf061a 0x13a430384490726 0x1d645218ce11a52)) (q (w 0xecc4c687c90e76 0x34a43e48a431472 0x35aa187c98d0eb2 0x344c5538e9300e2) (w 0x141628c854b16da 0x9441ee8b75061d 0x233428287eb083e 0x16f4484892b1252))) (q (q (w 0x9c4a3853102a6 0x14642a583ef15c2 0x1d0c78d894c861f 0xd3c12887eb072a) (w 0x24ac187832306a2 0x1a9c38d8067128e 0x2554393430f804e 0x6e21a8c1c91cb6)) (q (w 0x71c682488b8042 0x23c04687269343 0x2ec45598ef48e4f 0x14246888ab29473) (w 0xfdc39445099d22 0x129454f897509ea 0x2a9e4c689bd0a82 0x2f2a110c2210a95)))) (q (q (q (w 0xd0c7224b6d980e 0x262a5bac92910ca 0x359c3ea43cd879a 0x23dc0708c071212) (w 0xd441ca81730d6e 0x2224495808b1cb6 0x22245ee8c9086a3 0x204416f88a51b62)) (q (w 0x1fac12883531112 0x262e03386cb0e26 0x22246538db116d9 0x2f2e11a8cb296db) (w 0x2042603c685129d 0xb8417688a501fa 0x317617182c281fb 0xc9435d81db0c7d))) (q (q (w 0x2b7c19f89650432 0x9c49488650f8e 0x12843cd4c5f8f52 0x31a617d82b08f37) (w 0x5fa63acb6d1021 0x204406b82b10d3e 0x2294601894d05da 0x31a20bfc2d904ca)) (q (w 0x2534408864d01ae 0x5fa34fc2e105be 0x1a7c12e860b0bce 0x222412d8257193e) (w 0x1934094417f84ca 0x22246fb80d70562 0x16c45e786a281af 0x2044176894d0c9a)))))))) (q (q (q (q (q (q (w 0x229416c892b01ae 0xbb463a40d78d3e 0x35c6018129929a 0x25434f88a502fe) (w 0x95c12d8c9f145e 0xc8c4448309048e 0x73448c40d784ca 0x1b04335807f154e)) (q (w 0x204417682e9129a 0x24a4466886516da 0x358c3d588f682ff 0x19ac231807f1272) (w 0x5fc332894d0b4e 0x1a8c34186371212 0x1a045e783ef1282 0x184c2d086150b2a))) (q (q (w 0x25944c6873b1256 0x177c471417f8f8e 0x175c341890908c7 0x28bc0bf85e11282) (w 0xa3c06b83270612 0x253c56288810646 0x73c2b981ae81af 0x17a46c585c51c4a)) (q (w 0x5fe4a088890bae 0x35a0f2c1a303c9 0x1a044a740d7804e 0x246426c88f6851f) (w 0xbb440887431ba6 0x37dc38b8939129a 0x99416c869f114a 0xc8c5178ac5012a)))) (q (q (q (w 0x23341318c9f133e 0xc24444892b1252 0x91c06b8947129e 0x2aec4a644d9804e) (w 0x14843308607091e 0xb643cb875f081a 0x238a2f0c027012a 0x178448c8683061e)) (q (w 0x2504365899f145e 0x35c4a3894f0612 0x9543f58027048e 0x13644a786811112) (w 0x229416f8c7489b3 0x267c51780950ede 0x222401384d903ce 0xb4a26cc2470612))) (q (q (w 0x24ac28245e185f2 0x301c51746658bee 0x25412887eb0cca 0x199619186b10d02) (w 0x251a26fc4df07cd 0x1ac62ca869f8c2e 0x31b214fc29f13cd 0x6044f2499f81f2)) (q (w 0x23dc0818aca9577 0x1c9c4718d670276 0x14c4444824116da 0x1bd406c4ac5891e) (w 0x33843db836d0ae6 0x1bec47184dd0766 0x12a447b894d13e2 0x2db44088d670956))))) (q (q (q (q (w 0x253c41a828f1282 0x24a446684f709f2 0x123c3e489c30a62 0x9c4ba871d089a) (w 0x24223dbc5f700ce 0x1ede3db8c698d06 0x253a63bcb6d1acd 0x2db441a47b78f6e)) (q (w 0x31fe185899298f3 0x1a0c48484f918f1 0x25d44a684ab1022 0x31e601380670e3a) (w 0x35c09981350d7d 0x6c562872903e6 0x338445e88350722 0x1a1427b84f91716))) (q (q (w 0x233443286831212 0x1fc22680671252 0x123c3e489c318f2 0x9c033871d12ea) (w 0xa3c4a087b7128e 0x1afe2d38e6681af 0xdb461e8c7711ed 0x1ee429881b10afe)) (q (w 0x1ede24780270f8e 0x26a06bc0d7129d 0x122c63682d5006a 0x25445282d901fe) (w 0x91c247888915be 0x204424c88f701ae 0x19c01389750956 0x275c64f4035929a)))) (q (q (q (w 0x19ec2ca81eb0c0e 0x253c12388890df2 0x91c01a809505b2 0x19c4ba848f01ae) (w 0xd601386cb0f2e 0x251c06bc3fd11c5 0x59c0388ece8df3 0x6a414480c9017e)) (q (w 0x352460d8a0080e3 0x1c5c13c86a30c16 0x1c464f864d1806 0x1dbc6368c2705a6) (w 0x2bc439340c99112 0x251c0f9860b0482 0x175c484860308c6 0x300c35186830b2a))) (q (q (w 0x1e5c4958c9f0c9a 0x1a044a084f30d96 0x23cc4a341679112 0xd44080898b1a92) (w 0x6a461981c316da 0x1c46fb82799112 0x22243b780c902ce 0xc8c01a87c70e8a)) (q (w 0x2a7c279809505b2 0x9c5158c07145e 0x31d2038c94f00ce 0x1c4064c8a515ae) (w 0x9c5158c07145e 0x301c517812900ce 0x19c01380951456 0x126407f88f680e3)))))) (q (q (q (q (q (w 0x14cc29880671c3a 0x71413c4129806a 0x3b0c3b78c33193e 0x1d144448129129a) (w 0x253c04a82d90f8e 0x28ac5178071091e 0x1eda0b3c067004e 0xb4c2ca8ed5001a)) (q (w 0x3b0c33d86771866 0x22246368939091e 0x387461d809a84f3 0x59c6368279129a) (w 0x25416c85311112 0xd40388533129e 0x19c0138a2b145e 0x9c5158a2f0192))) (q (q (w 0x26a038cc0700ce 0x32668b82d50386 0x29040b3c3970eed 0x7147978f310cd2) (w 0x9e6613809b0ae6 0x4a43348a410d61 0xd3c10c832504f2 0x2594033888910ca)) (q (w 0x9c36587130f8e 0x1c4123803507de 0x3f404d4129917a 0x4a416c8d170192) (w 0x1c412388890d0a 0x17fc5ba40c9929a 0x6c463f817e81fb 0x185430b82bd03ca)))) (q (q (q (w 0x1b9407e89470d02 0x222445e8c5f064a 0x296c3e386c312ca 0xd3c12383ef0f92) (w 0x1c4c03388a505c2 0x9c06486850d96 0x3264a68071006a 0x1be207ec3e511c5)) (q (w 0x4a61f78889057a 0x238c5fb837511ed 0x17a42f388771d86 0x15fc06b89470c2a) (w 0x4a40d881c51272 0x222449586850d02 0xfbc01387c70f72 0x22c76740d7806a))) (q (q (w 0x3f42bf81b10486 0x24e438581f30b8e 0x39cc58085d71282 0x1ee44448b2b0c2a) (w 0x9c3e48a5b0f8e 0x91c06b803507de 0x1a7a06bc0350df2 0x32406b85950bfe)) (q (w 0x1c4123803507de 0x70c0e2809a806b 0xd601a894e80e3 0xbb44528c311021) (w 0x32616c888905c2 0x3244a684b91d09 0x25401a891905b2 0x91c47b8067004e))))) (q (q (q (q (w 0x17c430785ba8193 0x35e3418b71096a 0x35e06b84b9186d 0x27442a48ed702e5) (w 0x16242c583830472 0x13640f9874101ae 0x238c18788350262 0x250434188bd1212)) (q (w 0x253c34086850ab2 0x2464033892b0192 0x32647b8889006a 0x35e01a85491231) (w 0x270c6708db51bc5 0x3b5c4a686a90f92 0xe0c4e880d70972 0x24ac2c488e306da))) (q (q (w 0x23dc34189090ab2 0x24643408941128e 0x34c207ec889006a 0x274406b41298972) (w 0x4a44958683096a 0x1a04064868503ca 0x246447b80fd1112 0x16a45f140d7806a)) (q (w 0xd448c892b01ae 0x3264a780c911ee 0x147a06bc0771d25 0x306c05040fd9336) (w 0x8ec0b981711112 0x2042050c889038e 0xb8416f894d1c62 0x4a601a891905b2)))) (q (q (q (w 0x20444f98b6d145d 0x1c0c161833f01d6 0x28412087270d4e 0x32444480670362) (w 0x32f2050c129004e 0x22240508243011e 0xa3c2ac80c908d6 0x5fe01788a48143)) (q (w 0x32423588890142 0x5fa050c28f0ab2 0x32423588890252 0x19c04a828f0ab2) (w 0x28601380a1048e 0x246449589d1129d 0x13342a480c9806a 0x253404a82df1022))) (w 0x24640338adf004e 0x95806a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,74962256289190918019350625),(17,114910240563337),(19,129),(21,1121499123834839191),(23,8929264587448522301615),(26,16241279073),(27,891813343278465159),(30,9187577553474769576146),(36,454634856505781752285016908601761049657410),(43,584376614251204040031361687691),(44,8707921675161204768911),(46,13624287371),(47,15906463915),(48,7453281838030795161739),(49,16616688715103144019930474951534026758),(50,916146359274931756155043266610),(51,16241279009),(52,6494033120253912924299),(54,9187568539678109270162),(56,824254950284402785),(60,62871669594184056575180936),(62,454635022720153215127120197213664087130129),(63,1139547611097399374),(66,72544219934816898037104779),(68,1040428282691068039),(72,74961887142624318423302241),(74,1089981068637298736),(77,1035928528602734689),(79,118207634554904),(80,16242237554),(84,133605495619799),(85,62871522110316104501043340),(87,4828285578997270839330295718031277867827175450),(88,174),(89,83571004522553),(91,9335174030110903435433),(92,282280555164959807612756787240),(100,133055739658354),(102,116010826260627),(106,9187573055923462791344),(107,557137400505433956080138977418),(108,8929206035155875692742),(110,63173790476715710720688274),(111,329429556983314167756427346892381201023123),(116,117570471080877648846643206),(126,8892357587952934977693),(130,972895731307700371),(135,963870386017198219),(141,76473745654651475627057297),(142,34155733468823776454246414),(145,959382729375531144),(150,1139543212178546904),(155,85771571437601),(161,73148498570861897797746822),(162,203417369329699),(172,576510784042254365),(173,1117015862554853409),(174,626472924513770026206316077244),(175,8855446079355061403737),(179,277330306866190676790396420130),(189,1139547610023633080),(194,4722803380417313579025),(199,123155504037921),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(219,1324087979945549830),(220,1324114368224616454),(223,1121499123834757255),(224,85772108693537),(228,14429593735),(229,9187573047676252905653),(230,139103322177693),(231,1035927981128999046),(235,7302553858654636807934968194465862),(239,1121528813870080169),(241,109962371203209),(242,8634125667475641458857),(246,132506990543021),(247,9150666051479267647654),(248,128102769434758),(252,1342104577746755594),(253,32040223802813787805122570),(256,71032878224385271357874344),(258,1058448728514674830),(260,1026944424864284817),(261,1053944579064430763),(262,1053937981860438154),(263,1053944578930204810),(266,1094501167717859475),(269,25942769225122153660669548427196984680334556897306),(272,132506252345520),(274,435807186179695350994978324614),(278,1121528813870252205),(280,1121528813870096557),(281,827014676888993628745944915982),(297,277328793864097631546246447120),(313,576509136654090262),(314,12765664863547799822362),(319,131956428898385),(320,1121520016770629777),(321,94907429023652301324623898),(322,138552894742666),(323,56826413423925238221193362),(324,1089973376486105234),(326,279804675603064522010156875805),(327,16242270322),(328,65892213201737008997400608),(329,112443752355270242096283730),(331,819741454247182390),(334,126034796609696959604080660),(335,8523229028602338467990),(337,702645112874147868),(343,103367400792108542871592982),(359,986406528176316550),(382,1135044007711572121),(385,136351858475160),(386,3449203),(390,1116994970222682139),(391,5132048865246737934893663612919887),(408,247606446115881701997610811420),(409,68915745429563624255717533),(411,96722330548270654896406560),(414,138551150198940),(415,70372771168288),(421,11409670193),(429,32040297801453765893636102),(430,14794739153262386675778),(441,118211594076249),(446,12027664488512367419398),(447,846849518089030855946956030024),(448,14352026303791855362054),(450,1135026963334258715),(458,1121521666641600657),(465,9335174021313803460781),(469,614091105974070521880817033358),(470,73148498570862451714842824),(471,1089973376687325319),(477,1080966725309087856),(478,4908922549543367785345734207529010),(479,1396146123604959254),(480,5111783787710920992413176068178065),(482,1630361895557537869),(483,1630361895557636173),(484,1639371844329496620),(486,269902968788146322503121567778),(487,136351656902713),(489,14698340499),(490,8929264587446643253417),(491,5756041752418271895585),(492,132505983885488),(493,1121528813870227632),(495,118761685926071),(496,5387097863744825597977),(497,8744747595568908574868),(499,1504246261309063238),(500,1504246261309063182),(501,1504246261309030414),(502,1504245711217672206),(505,123314603015258981840576578),(508,53332488683552),(522,1044962122311319761),(523,680113916235669554),(531,174243681686432774924282416076835116040206),(533,465522895143708307142464802077541291606022),(534,2332724718724998253256490438705158),(536,12470404365078758055954),(537,14362001441),(539,123154966626337),(540,65289816381322892860866696),(541,14429667463),(545,9187573055923462873261),(547,968374536943911051),(552,9150404798711757217846),(559,14362820694),(564,576522881690370096),(570,1540279456911474758),(571,1540279456911474710),(572,1540279456911376406),(573,1540278906820018198),(580,8523413694331284504711),(594,123314123386405014953541657),(598,2434136767347830231678982132613144),(607,132506990485703),(611,12322933991431280402446),(616,1117015867454570701),(618,1117015867454570648),(621,74961665925842512922214550),(623,100948737442092447257190470),(624,13577380161132188786705),(625,1558296054712647754),(626,1558296054712647706),(627,1558296054712582170),(628,1558295504352788506),(629,118761685377159),(630,12766281934770598019098),(638,122407429003680743806222365),(639,123314123386407213708361757),(640,1058442131310518414),(641,247616118703174372530829410332),(642,626470204061682467768225734801),(644,1121528813669064923),(656,12987016787981636993041),(657,981863890114265121),(658,12765583798204147130397),(659,871585959133777084448523345952),(660,12987052816778052313120),(661,297137347494756763937762803746),(662,138550948626493),(663,9187573055923462799541),(667,1932092074401251350),(670,12987084341976316444752),(671,12987084341976316444704),(672,106390194929469433955590176),(673,12987084341976047943712),(674,827014676889565655717609332750),(682,194620672491619),(683,194621209395299),(684,16242262243),(686,15705358563),(687,111834013960417611940257874),(688,1085468127255675049),(698,8892393620597372199057),(702,1612345298024603689),(705,981870490875019297),(706,576524531696025650),(707,623968932629428855124313636890),(711,118209245290641),(712,4026925088),(718,2454431560583041301546289728946210),(720,132506990485680),(721,297137347494716231541116469282),(722,13282196226605859799080),(729,1121528812863619241),(731,1080992019110232232),(732,623996742093032377854448730280),(740,576519582752784426),(744,1008927826593251472),(746,684613669787197518),(750,32947139713123221101887532),(751,4722852930459380867114),(752,1121496924475826326),(753,75264524660127665212891353),(754,9187564045425672847533),(757,9187564032779745624237),(759,1135039063399415980),(761,1135037413930541228),(762,1135039063399170220),(764,1812127759),(765,85771570913305),(772,1085492869622636697),(774,9335151503315935133873),(784,564566249851293671611146838159),(788,64080595611957619311370374),(789,75264524642111064458494120),(790,134704335896755),(792,123709555286161),(793,53198934853679317580349574),(799,931043344366741608341088698420),(800,1675405039931916340),(804,8966135550450710536373),(807,127558852821175),(808,1135043461982863572),(809,1117027414004367540),(810,1135041812513849524),(811,5756041752418271371281),(816,124523824041332732282142752),(818,626470808192037409817346113568),(828,1121523865061097589),(830,9187577554574884929689),(842,8117274542246364078220),(845,1085496168627806416),(846,14362787926),(848,134706416558269),(850,837755302798901281),(851,3539072),(854,72846488431799449416040480),(855,508960090113040416),(858,14351864145614343323654),(859,14698127502),(860,14499438098204019736582),(861,14315123789751604543522),(862,122407096840672632358789126),(863,76171514199766513923522731),(864,15089887040847405711394),(865,3449143),(866,69519876230419213707763783),(867,2810167),(868,3547451),(869,3383424),(870,3350799),(871,3186967),(872,1085495618402189489),(873,3186971),(874,1121529912375025817),(876,3514653),(877,9298280541962477576307),(878,14499591230488700059682),(879,136128068501605072126751667837006543773702),(880,14794739135668052885538),(881,14499591248083033849922),(882,3187043),(883,11745312907),(884,3186983),(886,3350823),(887,30225285546889652440727562),(889,19949416044135956002979846),(890,9335174029561080512725),(891,118209782169742),(893,3187015),(894,3383607),(895,1121514516997619865),(897,3547447),(899,9187577558973267247304),(900,3416379),(901,8486322025807343861928),(902,14429839495),(903,38689205287875036433350678),(904,1035908187906162790),(906,175925887369248),(907,76473745650164369345388712),(908,1116992773615460380),(909,3547457),(910,576514084792041504),(911,2028448957264014187361744988487686),(912,136904768463029),(913,14647165200672710262850),(914,14942313105852063088706),(916,15052993570294320398402),(917,1080944184179867760),(918,59485062437019639940397353020015870024),(919,1228827),(920,1139536065151565969),(921,101252260268172000826359825),(922,9187523502580377649304),(923,1116994974383554617),(924,4722776353871411855374),(925,3514703),(926,3187027),(929,1139536065151049873),(930,3449175),(931,9187573055923462529205),(932,3514711),(935,12987016787981637378080),(936,118209782194321),(937,3416411),(938,8633913992245169700999),(939,12323069112615382417487),(940,3514715),(941,916177787583101432530488442964),(942,702641815480746012),(944,36574286124865180886564896),(945,1085494517279613073),(946,1116972981198831736),(948,1053922586415644778),(950,13577348635934461648913),(951,8929061902373466005673),(952,413),(953,1657452763560927249),(954,3481959),(956,59822521210098784730594229708680224808),(957,2744448),(958,65289816507438526236926088),(961,3416427),(962,1121523865665069209),(963,12765628834200420999194),(964,856725237389530740534217719834),(965,189339366680804412994347176927521002374045564848955466),(966,123314123386405015691821122),(967,38689574294820702671994959),(968,124528251687765581851000857),(970,9335151512112028033195),(972,9335137971074227364009),(973,12618117929805699014681),(974,576491542320398358),(975,3383667),(976,11745452171),(977,576522878737186833),(981,100949254004974105169363023),(985,32438814482449),(988,3449191),(989,1116993322700849286),(990,4722830402015615115286),(991,14161199251),(992,1080949678986199128),(993,136351858475181),(994,7505070978808051422927532427984912),(995,3440768),(996,3473536),(997,1080947483117223969),(998,12618009843414642122777),(1001,11806492700365767835677),(1002,103372086837060417840930838),(1006,9187523509180333392056),(1018,684627416971264024),(1036,4722848418613416312911),(1037,85771638923292),(1042,428),(1053,38689869442725882091987023),(1054,103375480398456633684475911),(1056,819735405792378934),(1058,837749804301860922),(1060,80273610948686),(1061,792356587177355434948380983328),(1062,963869287847886934),(1064,981864992377716826),(1066,1008886590141939808),(1067,125903880405126),(1069,70730536107031019956355210),(1071,343),(1073,113648177610738079072419930),(1075,316949224343263281998092230681),(1077,420),(1079,138550546104488),(1081,103367400792108542938767439),(1082,9298244509318174679241),(1083,579424854020289055635369484460),(1084,1121499123901980838),(1085,72846193360509895997751472),(1086,106390195037559124419862560),(1087,15101263965),(1088,576493741612023834),(1089,130304208887976),(1090,824243954093621272),(1091,1035948325248360595),(1093,1324114370304999463),(1094,8892375604000712237256),(1098,11843327642267988451354),(1110,8265105217604838694970),(1122,74962256293718157952106630),(1127,9150670557827942711496),(1129,139103322112157),(1140,59487983428382150590640564383324520527),(1142,1666464917665529957),(1145,132502896615563),(1148,1441218403963764753),(1175,1139547053219913757),(1193,53332220182560),(1194,14429692051),(1195,819741453911638070),(1196,196819561537571),(1197,125359158403281),(1198,9150621011627119288416),(1199,84672664125494),(1200,576493741612089370),(1201,74962255937879908031365152),(1202,3449209),(1203,7870367246532081557994390608412689),(1204,8966176093294126874824),(1205,1026940026482163865),(1206,38690090808156164995727385),(1207,16107659376),(1208,576527280542253112),(1209,981863889644036125),(1211,10336018579),(1212,594245071879327059109264850984),(1213,4722884455657577693222),(1214,576527279736946744),(1215,544999334170386520),(1216,100615380738099),(1217,74962256293719262832951494),(1218,9335079445721964552407),(1219,1400971),(1220,8855419025868775497821),(1222,3506304),(1223,86321730297995),(1224,1080949679992578107),(1225,1396182408629731366),(1226,1163291),(1227,132506722082992),(1228,1117027414004408500),(1229,132505983983792),(1230,9150670557278186627245),(1231,1040432681274695833),(1232,127005338452103),(1233,1121528814205984944),(1234,138548129701937),(1235,1044962122311065775),(1236,1121523864993988761),(1237,123709018415257),(1238,14429659278),(1239,14429667481),(1240,1085494518957547718),(1241,963850593868234838),(1242,1121521666642116753),(1243,138548264165510),(1244,819735406127923254),(1245,968384431072116872),(1246,3514721),(1247,2892097),(1248,9335174030110702182621),(1249,3481935),(1250,132506252411081),(1251,623997044361412295409798979784),(1252,9335169526511208628397),(1253,4722884429266077171738),(1254,138548264124550),(1255,837755852756664378),(1256,1139536065151606984),(1257,1094495120404390089),(1258,76171514199766513923891408),(1260,123709488234649),(1261,5792962266562240233496),(1262,70729650663315482233585806),(1263,1085494515534741673),(1264,12654984380961251581974),(1265,96768768712843),(1266,4722803382066648186909),(1267,1040432131183337622),(1268,9150593984536427307062),(1269,284752808613717738307371589657),(1270,1121530462063755417),(1271,1117015865104793657),(1272,14315123807345938333762),(1273,12550611091),(1274,75264155680200296123195561),(1275,3579082729847909646368),(1276,120409073827982),(1277,3758489632),(1278,824241204979908742),(1279,102814740168794),(1280,96217603424395),(1281,96217603334167),(1282,14698602643),(1283,9298280542513307295960),(1284,4722884447410435317786),(1285,8302030243598126940214),(1286,68916926097749931902288020),(1287,11806956639300933353504),(1288,9335174030110500782264),(1289,916148777717380262761916383282),(1290,968370137689366662),(1291,8892357563211104788655),(1292,1085494517078286505),(1293,9298244509318241714380),(1294,136905573990457),(1295,576511335945879578),(1296,1044962120432017583),(1297,1040432130981970062),(1298,8486484121853924925523),(1299,1008908581313396769),(1300,968375087236817043),(1301,70372771102752),(1302,1035930179346415677),(1303,1089973374874959933),(1304,13208413754460270542886),(1305,111829881547431942942285874),(1306,8634112177563386011744),(1307,9334975834338937225364),(1308,1085492869623144601),(1309,5030634339232965133009376467329192),(1310,16711983288),(1311,102816686727315),(1312,4464621025927824343072),(1313,3481969),(1314,544997684231733304),(1315,1135039063399211180),(1316,113648325319804157141647476),(1317,1540314091594899538),(1318,14429937811),(1319,10537320595),(1320,1121530461929537689),(1321,1135037413930401964),(1322,1040455773166362759),(1323,8264843959346414444571),(1324,6774919088359793276237139554197518),(1325,3481963),(1326,1261591),(1327,1080987066341130273),(1328,8597218666330316988586),(1329,111229809129352856005836879),(1330,129204361674891),(1331,3416435),(1332,55616786497414924738887814),(1333,14698127495),(1334,1117021357562339383),(1335,1008926723457204320),(1336,8633913992245169733770),(1337,80273879416966),(1338,136349642858551),(1339,13577884602226021564470),(1340,1085497266528428177),(1341,8855274888140710928435),(1342,8892393616199057277072),(1343,73148055839995283467288662),(1344,103915594293390),(1345,96218677321870),(1346,8633913992245169840270),(1347,11585073225236054728730),(1348,6789226069126523469958),(1349,9187564043226314383574),(1350,1116994972370288697),(1351,15503646887),(1352,76170222526802704309288992),(1353,1035946125889290374),(1354,8633913992795529773222),(1355,123709823836373),(1356,96218408665227),(1357,64986515114354248252702858),(1358,5608458770086332391440),(1360,4722911466257004249113),(1361,9187491977385200500881),(1362,38689795655747387625971726),(1363,8275540061166663158907882950623257),(1364,1026944424662982860),(1365,1121521666642092236),(1366,100616455241779),(1367,136351858401432),(1368,1135044011537080521),(1369,1026944424931451080),(1370,9297807601871209824288),(1371,14698004619),(1372,4722911482202137485337),(1373,576514084724932637),(1374,136903694032953),(1375,8296332496021207130562548075782162),(1376,316941969755201819257287737366),(1377,1135035763588194379),(1379,12322888955985366491143),(1380,1504253408134668358),(1381,100953275899619970961244239),(1382,63779392733266),(1383,1085492869623087313),(1384,9298280542513307254996),(1385,10335953035),(1386,53332488683545),(1387,53330005327897),(1388,15101264077),(1389,1117016417008984216),(1390,100953939833753197487767566),(1391,66524144861216),(1392,15101296841),(1393,544988887132012576),(1394,1117024661197946937),(1395,119311374540934),(1396,1085468127255666827),(1397,1094495120471548054),(1398,9150666047623862616096),(1399,3288653839),(1400,8412544060559849750675),(1401,123709823754385),(1402,53330273763357),(1403,12618036865563303231567),(1404,8929264580849372061862),(1405,2028466290842674116885172300431366),(1406,127007620407462),(1407,7505387856700126030729720984199195),(1408,1121528813870252208),(1409,4722884429816101527578),(1410,1026944424662892697),(1411,132502963167313),(1412,1080990361923018823),(1413,846820506821127387566534443087),(1414,8892375597952793968813),(1415,123155772473377),(1416,900821639964467334),(1417,16617114724944771795730637837180223498),(1418,1261713),(1419,13577312604388730871887),(1420,1085494518957400233),(1421,13577348635934797389872),(1422,4103511361042210280158765329497078970909524002),(1423,120956816359563),(1424,12618009843415447429145),(1425,8855274878243026100282),(1426,100949475365906288218857546),(1427,846820508149126327687409426454),(1428,12322861933837510909966),(1429,1121528812326477993),(1430,5030631862443092946351995080081464),(1431,871585959133813122043715788832),(1432,10336018567),(1433,15100256345),(1434,1035946675981140168),(1435,6368939089060312379133258705018920),(1436,626472924403067043765989015740),(1437,15089945614031377539106),(1438,819754099772031030),(1439,416),(1440,11812552846),(1441,13208413754460270772294),(1442,11812552719),(1443,1121530462734835865),(1444,123324084731801904668377138),(1445,13208413748962376736809),(1446,347),(1447,1044962122311319752),(1448,1121530463808970968),(1449,75264598474125007992398033),(1450,8486511163792654278743),(1451,136904298651801),(1452,15101296721),(1453,500915750973232424705161973518060919259202),(1454,16174686381),(1455,1121528814205984976),(1456,1228945),(1457,1228939),(1458,76171514204273961841918163),(1459,124806851911818),(1460,119861331779735),(1461,8117522241875204046988),(1463,123616539322239865447612450),(1464,1139534415280136365),(1465,14429610126),(1467,1008892088638775320),(1468,9335174030110903509197),(1469,118761685827767),(1470,128655344214185),(1471,1228815),(1472,133603012305043),(1473,127005874397233),(1474,1053928081825701947),(1475,118207567044679),(1476,9187573055923462873301),(1477,12322906976431257542670),(1478,1121515066753458342),(1479,886401642377635721902182555727),(1480,972895730301067417),(1481,972877035583225992),(1482,221207),(1483,990895282651816076),(1484,792729753094414482),(1485,16617195862012337906097615151594356742),(1486,2028466291749552967052931537059858),(1487,1666466560019808338),(1488,75264524642109965081100456),(1489,1139534415615557660),(1490,16980418674),(1491,8855486620552029077654),(1492,12282355847),(1493,9187564043226314358984),(1494,8929061901823307538601),(1495,9187564043223428407462),(1496,132506252288153),(1497,1085496714625130601),(1498,66498742345067553988214924),(1499,911198831170329092483483123760),(1500,85767141957691),(1501,14795212040019890470978),(1502,13208332681419164295238),(1503,118761684885575),(1504,981868287690743863),(1505,132506989699153),(1506,127008761258150),(1507,12282183827),(1508,13318999609771288756258),(1509,623994626214584597785366323367),(1510,118761685926041),(1511,1139536064882999453),(1512,487322567697236210098364656279447784841295),(1513,130872714015405558066536474),(1514,16644530296),(1515,13355924648406880313355),(1516,15827824379233628250182),(1517,111230104709620642553331791),(1518,12349530259),(1519,1085492869623152852),(1520,7505090788874315469965556129333298),(1521,1085492869623152855),(1522,1089990971021205705),(1523,9298244509318174744777),(1524,1666466566462398514),(1525,16617195862012337906097615703833329682),(1526,8929061901822569136274),(1527,1117024664621424808),(1528,1089998115900416135),(1529,136905572950073),(1530,616566985941785177053134708909),(1531,1121521666105204940),(1532,123155772538913),(1533,1121521666105114777),(1534,8634112156672665083962),(1535,8634112154473641828406),(1536,4722911471756710117408),(1537,1139547610493149365),(1538,123708548259985),(1540,911193692718559914615343013959),(1541,1026944424058880157),(1542,132502896451729),(1543,1135041812513849533),(1544,1121523315305160857),(1545,12765664862997775466522),(1546,1171591),(1547,68010047157495888950247560),(1548,544997684231733273),(1549,96768768565387),(1550,12618090910408166268950),(1551,86321931640974),(1552,12618090910408166268998),(1553,1139547610225058000),(1554,1932092624492707862),(1555,8929061901823173116039),(1556,963152109616575732607795412998),(1557,13761568335255637671942),(1558,62126366629905),(1559,1932094823784333338),(1562,12282175630),(1564,972892429752672403),(1565,8929061901823173140615),(1567,856689267750810177992959418397),(1568,1026944424931295389),(1569,11806492700365566509081),(1570,1116979029653635192),(1571,819733753773039670),(1572,72846045714490915384860847),(1573,1053921485226065969),(1574,1085463729074946190),(1575,120406792102030),(1576,8486322025257252274310),(1577,71032878224384719387189382),(1578,1085463728604979342),(1579,1044962122311000233),(1580,12550643854),(1581,1630431714076123171),(1582,11437526291493953937430),(1584,1080963972637270070),(1585,66498447057536491931697290),(1586,8265118744350733107257),(1587,96218677100583),(1588,139104462192730),(1589,9150670557827942441133),(1590,1040432681274695830),(1591,824254949210833034),(1592,981902926401323098),(1593,981868288160776225),(1597,111829918476942290041921591),(1598,15369437304),(1600,11437499272096421175334),(1603,1040455773099180175),(1604,1008885488952279121),(1606,100615448510550),(1607,824243403734728790),(1608,828762948495360138),(1609,1121528813870399654),(1610,981868841540862042),(1612,12322888959833724805134),(1613,111225898279992691517685777),(1614,16174686353),(1616,8412526042313250930856),(1617,837768498281513018),(1619,11745304711),(1620,14698094739),(1621,102816149790859),(1622,842269349062525062),(1625,9298244509318241452204),(1626,102814606057614),(1627,99517547561103),(1628,12282183833),(1629,1085463729074913426),(1630,1040455773099180166),(1631,100616455241875),(1632,1094503917571063974),(1633,1053944579802652841),(1635,9335169526511208620205),(1636,131951059804241),(1637,1134992874514653275),(1640,14429905038),(1641,532377692250503800826799186058),(1643,9150634525731381903510),(1645,8265123232005697019962),(1647,1121520016770400409),(1648,12322906976431257542726),(1650,1013422628717961364),(1652,96217066496016),(1653,118209245298823),(1654,968374534997622918),(1655,968374537145409671),(1656,118209782104209),(1657,1135026963334570077),(1660,56826413423925238221193367),(1662,8486321976872633163830),(1663,2028466291749516073564784185065478),(1665,12550791307),(1667,15504023766),(1668,1135030266030686301),(1669,1135030815786868892),(1670,1040455770549117063),(1673,1026944424327389329),(1674,96768768532615),(1675,1040432681274704047),(1676,828762948562706598),(1677,1062978720112394410),(1678,123159598211216),(1679,12987016787981905813536),(1681,4722848418062922276878),(1682,8892357587952868196564),(1683,9335174027362191507637),(1684,12765628834750780792858),(1685,69823878815973622005727400),(1689,131957033476281),(1690,1121523315976298665),(1692,9335151509361906786461),(1694,9150548933144977547322),(1695,9150548930945954291766),(1696,8855378519866314449039),(1698,74959009283906837427200087),(1699,623996742093032377855321178280),(1700,828762946549137542),(1701,1008923974476701785),(1702,1117015863091470423),(1703,84122774093878),(1705,12282282131),(1706,131955691233424),(1709,1117015867252736089),(1710,1135035755065368651),(1711,963853889651286094),(1713,1049465171511795922),(1714,8634085150470546735193),(1716,96768768655499),(1718,1085492869622997145),(1719,128104850071694),(1722,1121514518809747640),(1723,1026944424528707788),(1724,8412728729038447386839),(1725,10268844167),(1728,13208386729564038815782),(1731,138548129570897),(1733,8744810635517526139046),(1734,12282208403),(1735,13208337187767973437478),(1737,74055635513298410416554126),(1738,16175112368),(1740,138553900851271),(1742,614091105974070521880817033383),(1744,133602945056915),(1747,9150666051479267508390),(1748,100616790794378),(1749,15100256337),(1750,1135043460975173737),(1751,10537255051),(1752,11745337483),(1753,91819288445062),(1754,11745280145),(1755,247604330274300416515931127814),(1757,8117414168678488023180),(1758,9150675058121249792105),(1760,14698274955),(1761,846818694760842776950768074774),(1762,846824135148410040490903928854),(1763,11745280139),(1764,13355924648408021327914),(1765,12282126478),(1766,9150688575523980214422),(1767,1058442681200779430),(1768,128103306305670),(1771,8412728729038313152669),(1772,124806650757288),(1773,74962256293718160435437736),(1774,68915671629080378624761991),(1775,1026919682631073959),(1776,1135041812513841332),(1777,1089950282312196177),(1778,7859263338288086687922),(1782,103367622207080622914215958),(1783,14429913271),(1784,136903225057464),(1787,1040432681274720431),(1788,1040449723772100783),(1789,11806492698165737947153),(1790,73148646203360735290384559),(1791,11437499272096421175318),(1792,1121521114201645228),(1795,83572481417240),(1798,1026919682631098536),(1799,98967590600782),(1800,828762948898177171),(1802,8486484121854260568154),(1803,1008926170479853643),(1804,1121521666642018461),(1805,96768767647783),(1807,67707889381477186628796509),(1808,1008905284121591904),(1810,70729023428980979902242951),(1811,810742502202146832),(1812,1035926881885814886),(1814,1657386792259280913),(1815,112443752355270242096021554),(1816,136904298659993),(1818,16711983320),(1820,132502896590993),(1821,1116992772810154000),(1829,6863017558368784269427),(1831,1324114368224616471),(1832,10537345171),(1833,11745312913),(1834,1058442681200550027),(1835,7342512083313423121744144143638577),(1836,1914089222441812010),(1837,10537279627),(1839,1121530463808970936),(1840,842269349196734606),(1841,503637843795665278203456558679590902759458),(1842,1121530462734844057),(1845,1026944424595398801),(1846,1026944420635943057),(1847,9150593984536695742522),(1848,981870485908709403),(1850,132506252443793),(1852,1026944424863801489),(1854,70729023424464184121835655),(1857,18777373921608059924081185396179214370),(1858,1121528813870317752),(1859,10884029392041627942946),(1864,1121528813669064924),(1871,995412625906122888),(1872,13208332681419566997542),(1874,9150404814659709632569),(1875,810742502202245148),(1878,111829881506892948957519927),(1879,539769061058762446553242501160),(1880,6774894315047802002097637035728950),(1883,1026919682966642856),(1885,981883686357368922),(1887,1116976276981882958),(1888,9150422813660022513722),(1889,1139547609419407541),(1890,1135043455740551257),(1892,1135024764042879065),(1899,14564253847),(1903,14698029195),(1904,12282110087),(1906,1139543210835968173),(1907,8264848490437457002592),(1908,74962256266689966742110352),(1911,8117553796209653702795),(1913,8892357587952868204697),(1918,8486484144393913065499),(1919,842273747645841542),(1920,8855121769051915493463),(1921,8486466127797655748697),(1922,1135030265761964121),(1924,30225912763214154443350056),(1934,100949475365906288218857486),(1937,138548666638393),(1939,788210208736026657),(1943,8929174493463661822102),(1944,7748470262960195641433),(1947,138546049196113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242440880eb0fa9 0x2f8c34184c511ee 0x123c050892b159e 0x4a601a89190a92) (w 0x25346de83cf12f9 0xd448c84c3098a 0x5fe24780270142 0x344c3f582510129)) (q (w 0x1524094894702fe 0x2464495894f13a2 0x26343a482b3006a 0x3242a54095804e) (w 0x25604a80351232 0xb7c19f8665129d 0x24640338c051022 0x2b82064c095006a))) (q (q (w 0x1a1451741298a32 0x28ac4a7812902ff 0x19c06487eb04a2 0x32604a80351232) (w 0x24ac01a8d6d1231 0xb7c0bf833e8483 0x251c03382411022 0x2b3c46980950192)) (q (w 0x2541b080c9128e 0x5fe49580351232 0x2b7c1238a3b0b71 0x286c2d885b5129a) (w 0x3244a38acf02fe 0x246403388891256 0xd7c15980a1006a 0x29fa04ac09506c2)))) (q (q (q (w 0x28449c89090f56 0xa3c01380948193 0x2c143c88810812b 0x2464033892b091e) (w 0x3064408417f806a 0x24ac5558b05129a 0x28449c80351232 0x2bc1894241891e)) (q (w 0x22f4517813102b2 0x1a9c36480671252 0x2be41a8095004e 0x1a14341830f145d) (w 0x1a044a080671456 0x238c01380351232 0x130c37a42798bee 0x9e412887eb1a26))) (q (q (w 0x28401a89191256 0x199419f42798bee 0x1d0c40882ed051f 0x9e44a68dbd17b6) (w 0x1e5c033892b0bee 0x9c01a89190d96 0x2dea13cc0a111c6 0x338447b836d1552)) (q (w 0x103c34189090f56 0x263439d8279128e 0x9c49586811282 0xd448c8095114a) (w 0xfbc050893911c6 0x2464033828e812b 0x2042033c027006a 0x165c1768bdb0e86))))) (q (q (q (q (w 0x24e401a89191256 0x9e62fb88e30142 0x12e447b87ab18d1 0x2504050893911c6) (w 0xa3e01a89190d02 0x2744285839f0191 0x250414785470cf6 0x9e44a6817b0d02)) (q (w 0x2464495806705b2 0x1b2c3cb8095006a 0x238c013898d0e76 0x13cc28c80ae80cf) (w 0x1a0c34285471212 0xd448c828f015f 0x9c4c6873b012a 0xd7c2f388ce8193))) (q (q (w 0x5ec0bf80ae82f7 0x19c4a380c9129a 0x1b2c04a80351232 0x2462033c0a1004e) (w 0x2be04a8035015e 0x9041b285150411 0xd448c892b1bc6 0x5fa033c0af00ce)) (q (w 0x1b2c04a894d02f6 0x251c05780a1004e 0x24644958c2300ce 0xd64a78095006a) (w 0x19e013865d067d 0x83c0cf80f5155d 0x28639984c6812b 0x37dc68b827b142d)))) (q (q (q (w 0x3263408814815f 0xd207ac6851029 0x1a0c40a417f8d12 0xdb44e18ce08483) (w 0x1aa420089830f92 0x8243e742798bee 0x15645f1880f04f2 0x12e440984b10cfe)) (q (w 0x20343ff82411006 0x12dc40489d10192 0x9e62ac82788483 0x2052120c2411029) (w 0x7d42e2428f8cfe 0xdc439486c10bb6 0x15f431c8a5b1686 0x25fc3e487b90532))) (q (q (w 0x3d43fd87c712fa 0x165c14780350aa6 0x1ff43f9880f0d52 0x2aa41e1848f100e) (w 0x1ffc064880d1012 0x12e440982411016 0x2b3c0bd88148193 0x2aa412080c90962)) (q (w 0xd2064c4b91012 0x1a1c01a417b8d16 0xa663bd8ce08483 0x5ba15ec09f1b69) (w 0x274c559430f813e 0x2c0c147803486a3 0x4ac09e87f10652 0x1fec01387f902e2)))))) (q (q (q (q (q (w 0x3d67038cd101ea 0x27c0b9428f861e 0x32c3fa430f81ea 0xa3c18784eb090e) (w 0x3d606480f5013e 0x2a2147c2510f9d 0x386c188430f86a2 0x9b438186c91902)) (q (w 0x4f409d819486a3 0xe7e09d87f48707 0x125c29d8cff07cd 0x1cec1ba87bd08f6) (w 0x27c21f2c98d0e92 0x14f2231c4f509ee 0x541f244b589be 0x4ec0b987f501c2))) (q (q (w 0x1fcc6d88e530116 0x20145bb86b3100e 0xaf200ac7f7031e 0x200415ec7f71b62) (w 0x565bb818f002a 0xf960c782bd16ed 0x29c2263c10f131d 0x5cc3fa80311982)) (q (w 0x394c045813f0276 0x10a401a836d0fee 0x14e402284e689b3 0xed61da83e707da) (w 0xfc429d883d0855 0x20321f8c3e707ee 0xed41f883b30d0e 0x1d243ac84c709b2)))) (q (q (q (w 0x201c3f9898d0e76 0x63c4028b770d66 0x10a401a80151016 0x276a00ac3e51002) (w 0x1fda1dacee11b1a 0x292c40043e59ca6 0x1d2429a82bd02e6 0x21c359898d143e)) (q (w 0x4ac09e813b0fea 0x2ddc1da801507ca 0x563ff818f100a 0x54401814107c9) (w 0x3721dac18f16ee 0x3ac45143e581ee 0xffc56043f1901e 0x1aac2a1442b86ea))) (q (q (w 0x200c250890a898f 0x136623c847b0852 0x137e40280eb1b89 0x139e2898acf1c31) (w 0x13ae096898517c5 0x2ec409689d11de5 0x147e239869c8a27 0xd229ac62d090d)) (q (w 0x1a6433a45398cfe 0xcac13583128a7b 0x12e460e869c8657 0x348c48545a9891e) (w 0xa622dac0271286 0x1bc41bc8723177a 0xecc2e481f90de6 0x7e601387c70f72))))) (q (q (q (q (w 0x18aa10ac2150069 0xed21bcc22d0a5e 0x9c234452f81d6 0x16ee5ce83e888d3) (w 0x76413682db166d 0x17c612b8dce8b8f 0xa2220bc027082d 0x9ec01a42898c36)) (q (w 0x17fe323803484f7 0xd2307c6350069 0x186c328455b8ab6 0x18d630d86528c5b) (w 0x1562323c61b0ca9 0x18bc01a45598c36 0xd4e01383528c5f 0x150a1a6c0270699))) (q (q (w 0x9c29f4543804e 0x190e32180348a7f 0x19a2328c0270ccd 0x9c3314653804e) (w 0x10f630d843c8cab 0x1812220c61b0881 0x9c3004605804e 0x180e01386028c03)) (q (w 0xd2331c61b0d25 0x9c1a746458c8a 0x181e0138606869f 0x2b42332c61b1331) (w 0x9c3ce46678c36 0x19fe0138aa08cd3 0xd206cc61b01b1 0x9c4b846879712)))) (q (q (q (w 0x1a2e01386a68d13 0x2062349c0270f91 0x2e0401a4699804e 0x1a9e30d8bf08d3f) (w 0x2f92354c61b1561 0x9c41d46ab8c36 0x1ace0138c428d63 0x303a365c61b17d9)) (q (w 0x186c50346f18c36 0x1a8630d86a08de7 0x25ea37ac0271a45 0x9c64d46f9804e) (w 0x1c9e4b480348e47 0x364a38ec0270e39 0x186c6fe47338c36 0x1dde013896c8e83))) (q (q (w 0x1ce23bdc02712c1 0x9c31f4739804e 0x1e4601389e48c7f 0x37ea3cec0271101) (w 0x9c38747b7804e 0x149e01385268e1f 0x37323e3c0271605 0x9c59647c98c36)) (q (w 0x1ff60138b2e8fd7 0x1dba400c02712f9 0x186c3ea476f8c36 0x5e01380168fab) (w 0x50a403c61b1e5d 0x9c04841438c36 0xf5630d83d48123 0xd2324c6490069))))))) (q (q (q (q (q (q (w 0x9c2c340a98152 0x204630d8b648b0f 0x15021d7c61b075d 0x9c5044541804e) (w 0x20d60138b1c9033 0xeb241dc61b1759 0x186c06f43ad8c36 0x219630d8de081bf)) (q (w 0x1f4a440c0271395 0x9c4b347d3804e 0x1ef601387bc9113 0x177a2e4c0270b91) (w 0x9c3c745df804e 0x21f6013887c8f1f 0xd2139c02704e5 0xf0401a47478e8e))) (q (q (w 0x1b630d806c8783 0xd2452c61b1425 0x9c54844438886 0x23360138ab4917b) (w 0x2a922c2c0270b09 0x72c01a48cf804e 0x238e30d8be08397 0x258a148c0270521)) (q (w 0x9c0ac48f7804e 0x1e8e01387a282b3 0x138219fc027067d 0x9c55c44e1804e) (w 0x219e01388669213 0x271a425c0271095 0x9c21349198c36 0x186c01383bc884f)))) (q (q (q (w 0x23b630d88ec877b 0x309a494c027154d 0x186c017492b8c36 0x24e630d8c3a805f) (w 0xd24a0cb530069 0x35401a494795d6 0x616013818481ab 0xd24a6c61b15f1)) (q (w 0x9c55d494f9b42 0x28601380a092c3 0x3002057c0af0069 0x186c13c4963804e) (w 0xa66013829884f3 0x12d2187c30f0069 0x9c21544b5804e 0x10ae30d84de804f))) (q (q (w 0xd21bcc3790069 0x10a447e40358daa 0x186e4c888ba89bf 0xb1c06280bf0249) (w 0x3fc2608534817f 0x31617c89ed0dfe 0x2fe76180bf0511 0x19b41ec878b0d45)) (q (w 0x28d41f7841d0b2a 0x18542d086131226 0x14e412b85e91346 0x1a0c34089151c2e) (w 0xb1e4ae8e2c8513 0x1be42bf8bb31229 0x233c1ba8775122e 0x2bc4669845f0d26))))) (q (q (q (q (w 0x33448981b10472 0x28fc34f82d50ede 0x1ec3f0891118da 0x23442a810111ae) (w 0xca419f4535811e 0x245c144891c8dab 0xb643f089fb04a2 0xbdc179818f0022)) (q (w 0x22c46b853505f2 0x21aa144c9111b96 0x154c6e445358d86 0x1e2e762891c8dff) (w 0x259e38686851399 0x259a4b4c1470296 0xb7c19f4967949a 0x1fbc594891c92db))) (q (q (w 0x21024b8c8e71586 0x1b9c4b3497599da 0x954007496792d2 0x234629425584b2) (w 0x4f45004259800e 0x25ee07a8b7692d3 0x9b4689830f152d 0x91c0208587014a)) (q (w 0x306c685812b1506 0x3b7c729805300b6 0x20b43ae88290116 0x5e42fd82df030e) (w 0x40c4b386a512f6 0x4a187c10901f6 0x36c404f8183142a 0xc3e0818109061e)))) (q (q (q (w 0x215413186090fe9 0x67c0ce8b990306 0xe0c6748f2710ae 0x23c046808b12aa) (w 0x32c32b8ce88b0f 0x17ec07a84bb090e 0x2340478587161e 0xc3c0b781730116)) (q (w 0x91c5e98766861f 0x32022c3c9f70a7e 0x28040c945fb8a6a 0x14d4161465799d6) (w 0x91c60d8a0101c2 0x1a923b3c1b113f6 0x5cc6d880fb0bf6 0x6c404689670ece))) (q (q (w 0x27ea3b3c08d1532 0x6c454c4857879e 0x2341368535058a 0x295416f87f50ff6) (w 0x259c07d810301c2 0x25f6136866892f7 0x29544bd8767108a 0x1d9e4b3810301c2)) (q (w 0x39624a6c1c51299 0x237c4bdc6930aa6 0x38542e2497f91ba 0x177e3498a5b0bbe) (w 0x1e8610787a10415 0x260e47e84991215 0x177e0f985d70bbd 0x296c2e285531279)))))) (q (q (q (q (q (w 0x175c2ef86830d26 0x7cc2e7897f03e6 0xeb459a45df8bae 0x177c3428944875b) (w 0x280c15749858b9e 0xd94220498b920a 0x1a0c2f98a5309e2 0x16c00682270b9e)) (q (w 0x16c105845f1316 0x20943a48227041e 0x1a0c4a244418b9e 0x37fa278c5cf0bbe) (w 0x3ec450880d05be 0x13c40a180e1088e 0x16c34587030882 0x82c45c8007001a))) (q (q (w 0x177c49a8985041e 0x173c0f985d712fe 0x253202fc05f044e 0x1afa105c1c51536) (w 0x162a11acc93046a 0xdcc32944419796 0x5d411d8bd5197a 0xf3c15880c10176)) (q (w 0xc6c686831d0606 0x8ec65e40bb863e 0x259405d8967196a 0x8d41b2862d10d6) (w 0x6542ca831d0416 0x16ac441860b1a1a 0x17c2ac820d0882 0x83c3428a530bde)))) (q (q (q (w 0x17e11385cf130e 0x17c0bd82270f41 0x122c22f405f8b9e 0x1d1c2ae81ca8177) (w 0x20c437c882e832b 0x22e437c88b68417 0x246c2928836841b 0x1a043428a94844f)) (q (w 0x9b417086688563 0x14e448588970607 0xc6e3418685115e 0x123c236848308bd) (w 0x108475782eb0ca6 0x99403286270c72 0x1a1472582d10516 0x1a0448285390aa6))) (q (q (w 0x23f218ec36d0d06 0x27ec247853b0a9a 0xfbc18e82d90ca6 0x3604303838f0362) (w 0x165c2ed85d91686 0x376c4818bb70aa6 0x24142ac82471076 0x1a4c3ba8a43120e)) (q (w 0x21ac4b28b3f14ce 0x1a0c34285391216 0x25411f431d8d02 0x1a0434282cb1ad2) (w 0x35a454440959a2a 0x240c2cb8d810362 0xc7468a80951a2e 0x1a4c3ba8907120a))))) (q (q (q (q (w 0x1a0c34085391216 0x25605880e10636 0x11c43138aad0635 0xdb4245845f08da) (w 0x154c5228b43091e 0x24142ac81ef1206 0x299c3498775120e 0x1a0429c890b167e)) (q (w 0xb6404a86830d0a 0xc762cb8d8083df 0x225c0588ddb1206 0x7bc0d881e11902) (w 0x241c482855905b2 0x1a4c3ba868b0e06 0x22bc34085391216 0x264a0f7c6830d0a))) (q (q (w 0x240c547889704da 0x241c48281b1063a 0x1a4c3ba868b0e06 0x22bc34085391216) (w 0x2c21b9c6830d0a 0x68c0f584418562 0xc744818da70b16 0x1dd448389050ab2)) (q (w 0xdcc340890b0d26 0x2ea223c6830a72 0x189c247846f06da 0x1a142a98a451686) (w 0x79405840bb8a72 0x369c2c5846d83d6 0x111c15c80bb1206 0xb5444b831b04da)))) (q (q (q (w 0x299c04a81ef06e6 0x242c3498b3f0eea 0x241c48285390ab2 0x1a0c34288af0d02) (w 0xc4419286dc812b 0x6e410881f30dd6 0x91c0e982b1047e 0x1b2413688ff109e)) (q (w 0x6c42b985390d16 0x1a0c34288af0162 0x22c05087de8177 0x4ac2fc817511aa) (w 0x241c058836d01c2 0x30ac32040a18d06 0x189c225829b016a 0x1f1c2df81f70c46))) (q (q (w 0x2ec30180a11102 0x742c585930b2a 0x156464082c10362 0x241c482884f118e) (w 0x1c0c13680950cb2 0x299c3498a430d16 0x22bc3408539167e 0x30aa050c6830d0a)) (q (w 0x2ee3138e2f016a 0x7be302852b0c05 0x1ea4077873d0861 0x38bc05d844b016a) (w 0x7bc2df86230c4e 0x1f1c0fb81f5052a 0x1a4c521826d1102 0x231c3978b3f14ce)))))))) (q (q (q (q (q (q (q (w 0x22bc32c8905109e 0x14e407085730d0a 0x1f7a05dc6830d02 0x1a0c05d82511b6a) (w 0xc4205dc0b101c2 0x91c11f81f30686 0x7be3418685115e 0xc4419481391101)) (q (w 0x38bc00180010b7e 0x1b4c37487b10372 0x180c2ed86bb0d82 0x165405882db03de) (w 0xb140d881d50b16 0x15642b980a10176 0x241c48288ff109e 0x1c0c13680950cb2))) (q (q (w 0x1a4c521868b0d92 0x1a0429c8b3f14ce 0x63418685115e 0x16da001c1eb03c9) (w 0x19d433b83a708da 0x240c0328637012a 0x2cfc533826d0002 0x1a0c34288af0d02)) (q (w 0x11cc22f40a18a72 0x3842ca8ba70af6 0x11cc246845e8177 0x4e6070842106da) (w 0x10c45fb8bbb0e7d 0x148c29041b988be 0x36d426687df11fa 0x16640dc80eb1006)))) (q (q (q (w 0x19cc24781390af6 0x2d40588cc30176 0x28416c82c101c2 0x19431386370896) (w 0x299c00089030aa6 0x2cfc38189bd0eea 0x9b434588250d26 0x23fc46389010a72)) (q (w 0x22bc3408907120a 0x604a86830d0a 0xd4c3598b3b1691 0x209c1ca87de8143) (w 0x31cc0bc818311fa 0xbe440180a10177 0x19431b867505b2 0x22bc47f884f1202))) (q (q (w 0x14e42a986590d0a 0x1963418681120a 0x2ee40189010175 0x296c1a98e57067d) (w 0x3e42f041398d26 0x1c920dcc6830176 0x12e41e1845f084a 0x13fc28141d58fba)) (q (w 0x2b544a983cb0892 0x1c1417781d511fa 0x844370819b0d82 0x2b34058876f1d76) (w 0x19ec33a848f0c6e 0x9ac0dc813905b2 0x1664601806504ca 0x231c48085950b36))))) (q (q (q (q (w 0x196448388ff109e 0x154c0008897012a 0x299c3b88713120a 0x22bc3408539167e) (w 0x1c5a032c6830d0a 0x74c6db4139834a 0x2ec10886b306a6 0xbdc17c8ebb1006)) (q (w 0x8409c8e4b05b2 0x1946c0857b0362 0x154c34987130eea 0x213c29c85730ee2) (w 0x22bc340890511fe 0x444b80950d0a 0x34e441340658d06 0x91c19480b11b16))) (q (q (w 0x22bc34089fb067e 0x162c33686830d0a 0x3aec17c80bb178a 0xb641ea809505e6) (w 0x15643428001112e 0x19448186810a72 0x444b8a8f0d06 0x2ee34180651206)) (q (w 0x240c0008a8f112d 0x117a0dcc68300ca 0x2e34247847f04e6 0xb54725836d01c2) (w 0x240c05d81b90b26 0x254000889700ca 0x14e42ac86830d0a 0x256c35140018d02)))) (q (q (q (w 0xdb442f8c2080cb 0x123c34085590b26 0x14e4000868508be 0xe9c00185b6812b) (w 0x2b32001c6810d0a 0x2ffa05dc42917fa 0x392c56683bd04da 0x1a1431b864d0176)) (q (w 0x14e421486830d02 0x19d400180b08177 0x404a80bb0007 0x22aa04ac68508be) (w 0xa4205dc8b70d62 0x17b451a8d39026e 0x2fec26684cf1b6a 0x15e4490880b1c52))) (q (q (w 0x1a0c75680eb1902 0xc14361866f05b2 0x11dc0708c2110d6 0x14e421488250e92) (w 0x1a04661845f091e 0x1ac444941b98d0a 0x202a0eac539113e 0x32040dc857905f6)) (q (w 0x2ec0ea8ead01d6 0x308436182d90162 0x10a4412874908ee 0x21ac182848f0002) (w 0x2ee29c868508be 0x14e40708d530d95 0x14e421484770d0a 0x123c41287490176)))))) (q (q (q (q (q (w 0x162c000868508be 0x14e42ac80951a66 0x101c74140958d02 0x254c35984f50177) (w 0x1c6c0c38ad515ae 0x2fe419b41b98d16 0x34e20eac68b0e36 0x1a145be41e58bda)) (q (w 0xf8c69341eb8d02 0x7ac71082a5054e 0xdac0ea8bcf03ca 0x7ae16c86851222) (w 0x2c200ac1870029 0xc8c27986a31b16 0x27ec19f83f9048e 0x123c00081eb002a))) (q (q (w 0x12cc25c84c1097a 0x19bc69982d90d02 0x38820f5c685012a 0x1d41b541ef802a) (w 0x1a5c3268bb503de 0x42db86750a7a 0x2152153c65918fa 0x63c00a82b18392)) (q (w 0xae64aa8697163e 0x63c00a81c91dcd 0xae400142ef92aa 0x255415381a501b6) (w 0x130425e800117f2 0x227a001c4b30972 0x232440589370372 0xfe2153c859123e)))) (q (q (q (w 0x6e215cc8b119b6 0x205c40e882b1042 0x6e627c89890fe2 0x91c0588ce90485) (w 0xaf43e7431b95ae 0x38ba15ec9550636 0x154c1ae86b30f5a 0x249449f88cb101e)) (q (w 0x9b415e85210812 0x20944de86810a72 0x1a2c38d886b060a 0xfe427a89530796) (w 0x224a15ec001091e 0x6e415e88a30d5e 0x434183f9054e 0x9b405042a7891e))) (q (q (w 0x28d463288051132 0xa9c48b8853121e 0x1c6c43583050a72 0x22aa050c6810d16) (w 0xa9e45d88b10d5e 0xc3428def0142 0x130425c865903d6 0x2fe2001c48f012a)) (q (w 0x2c2050c00105de 0x75464481eb942a 0x245463288d70532 0x1a143408001122e) (w 0x285413080aa83ab 0x33240dc807303ca 0x1a0c4a983f907de 0x28415381d50002))))) (q (q (q (q (w 0x3b5c1c3836b05aa 0x16bc699866b06da 0xc2c585930ada 0x12f426084b90966) (w 0x1564342848f012a 0x25f2001c6810a72 0x1ce40788a305be 0x255a04ac08b0161)) (q (w 0x28672d8d7b1a9e 0x2062055c51509a1 0x1a1444741b98262 0x5dc57987d683ab) (w 0x9864b380b083cb 0x13e415ec683112d 0x20740c0848f07f2 0xf3c0f2833e85df))) (q (q (w 0x12e428a84bb01ea 0x207419482ef1132 0x7964548261111e 0x22641e78181067d) (w 0x22745548bf712d6 0x984447881d0652 0x1abc45141e583ca 0xdce3a187d68637)) (q (w 0x22740bc817d0ff2 0x304c0278c28870f 0x4c40ac88890ef6 0x1d643b887130652) (w 0x229c3eb81d5104a 0x20fc44d84cd0e86 0x7c1c3889d1122 0x20943a48c21183a)))) (q (q (q (w 0x226444b869d091e 0x75640e81e505de 0xba4089806302ad 0xca409887d30d66) (w 0x20fc44d8685111e 0x1dc436b87131122 0x2264610801f070e 0x1fe4072881d05de)) (q (w 0x20943a48c1d03aa 0x79434e848f112e 0x18c5b087d680c7 0x20943a48c1d01c2) (w 0x79444b869d091e 0x44e5cd889280c7 0x18e454868300c5 0x228444b82791d61))) (q (q (w 0x12ec34e86810d06 0x182445184cd114e 0x302c1f78e6d0fae 0x132c44988250e76) (w 0x55e4548063113a 0x7561b583dd16d5 0x1184087862118c5 0x5bc0ea83650962)) (q (w 0x1434570854b02e2 0x27403b41e58282 0x58c0b6822f00a2 0x44c609405182c2) (w 0x38407280510256 0x1d6423a8477003e 0x1a7441284290e92 0xd9422284b108c2))))))) (q (q (q (q (q (q (w 0x1fe4247883f1136 0x22740ab81e5112e 0x3072028c0630a96 0x42434e807790be) (w 0x30540b9409d81c2 0x225c14b809d01cb 0x18c44e815703ca 0x152c02881d5091e)) (q (w 0x55c031889d15c2 0x14428c88a880a3 0x2dbc4fd405180c6 0x19c32e8729064e) (w 0x18d2033c6390c76 0x30421c409d88ce 0xe6c1d289bb090a 0x256c0e689d10a22))) (q (q (w 0x5e440e40c181f6 0x5f41b988988227 0x28440e889d0302 0x55c08987f882af) (w 0x73402885388227 0x1fe40c381619132 0x582089c11302ae 0x55e08987d70312)) (q (w 0x1f5c0ab817d1039 0x91c1a641138226 0x5863b8871282af 0x44c454422f869a) (w 0xd626680348227 0x22a213cc89d1815 0x39ac02882e98a72 0x270c34942ef913a)))) (q (q (q (w 0xdce0288240869b 0x375c5f38cfd0d39 0x152c60588d31146 0x2b741f683ef0802) (w 0x22841d988250e76 0x1f5c44e889706e6 0x22740f2889305de 0xdcc73e829685df)) (q (w 0x5cc0b88daf18b2 0xbbe177807b10e2 0x36c41b9cc1f1081 0xe1e03d8871194e) (w 0x2b721f1c1cd1151 0x225c412873b0482 0x9e41f7838702fe 0xf8c02882ef0996))) (q (q (w 0x16542d38a7684f3 0x22c466d871c85df 0xf8e1868310870f 0x10262f48b5d0b41) (w 0x1862218ccc70161 0x10e62d885e916ba 0x1a2220cc4190ae9 0x19a413688bf115a)) (q (w 0x6a4180812501c2 0x218a222c1a30566 0x1bf43a487b5183a 0x356c2978dff0e02) (w 0xacc34e8445144e 0x111e0d5812d0d06 0x34e4587841314f1 0x6ac0d4863506d6))))) (q (q (q (q (w 0x24bc41b44138bd2 0x11b671c80b088c3 0x1e5469c8475961e 0x1024209846508ce) (w 0x6ac09685e9088e 0x2240458224888f 0x2c46358c0d1c72 0x68c69c8b0f04be)) (q (w 0x18dc0d5812d0bd2 0x1a8a112c409088e 0xce41d383a10d36 0x6a433285e91a72) (w 0xdac1d3869a8743 0x6ac4ad845d0156 0x184c2ca88008157 0x118405586a30452))) (q (q (w 0x89424786650742 0x1a1434085e90352 0xce411184748157 0x2ae05585388447) (w 0x88a112c51506d5 0x1a8a111c1ab09d6 0x6ac27543a79746 0x12fc06c44098156)) (q (w 0x5a2223c51b179e 0xe8422386a3013a 0x97c1158b0f0d02 0x17a429c81ab0352) (w 0x67c02b8068813b 0x68c0d48bcd0206 0x122468e80578356 0x1a8c33284590f92)))) (q (q (q (w 0x15c24340698352 0x266c22b8b0f0912 0x156420980690a36 0x3b9434085a11392) (w 0x10242f48539013a 0x15e34180ab0446 0x1a6230898f02b5 0x1a204ec13d02dd)) (q (w 0x1a602b819f05c2 0x29d4055cc0d0161 0x28340b1422380ae 0x2c3c069813b146e) (w 0x29d416c81ab0446 0x62471d40d380ae 0x35ec02b82b313de 0x15c53a80d300d2))) (q (q (w 0x34e47980b080d3 0x1a407b80f3033e 0x29d4289805714ea 0x1182034c0570356) (w 0x1a402b833905c2 0x184c5fa80b080af 0x22c2034c2290bd2 0x3a420b1c81f0302)) (q (w 0xacc03442239382 0x2ac5fc406980ae 0x16c420c4229961e 0x2c208dc5e90236) (w 0x4f40cf8409994e 0x29f20b2cb9702ca 0x17a40b2822b00ea 0x2d7453e40758236)))))) (q (q (q (q (q (w 0x46c0c780750a3a 0x15c2f480690452 0x15e0d580570446 0x192c5678b391a49) (w 0x17a40d585190d46 0x2d7458640698672 0x17a4351864b0cd6 0x46e35583ac80eb)) (q (w 0x22e4457878f116d 0x46c34e83bd04da 0x2e8208dc3ef0566 0x5960d189a304ae) (w 0x1fc0b2811b03d9 0x18dc325855900ea 0xacc34286a30d02 0x1a0c19c85e90a72))) (q (q (w 0x6ac21c8bce83db 0x36434e422383da 0x244c14c87ab06da 0x1c744e188fd122a) (w 0x13cc29c86810d26 0x2d4206cc07f0a36 0x88c1f780d90d2e 0x1a402b86830566)) (q (w 0x1d1421540d983da 0x2fec34e886b07f2 0x147406c848f17ee 0x14e403481ed09e6) (w 0x15c34181ab0566 0x1a434083a080d3 0x7b625f89b081b3 0x15640f681ab179d)))) (q (q (q (w 0x29d20f6c5e90d02 0x9b4111c669179a 0xfbc14c43a181c2 0x1cdc45c88ab0d5a) (w 0x22ba1d0c2b30742 0x121c07083a10606 0x22c473787608607 0x1fec356860907de)) (q (w 0x2f0c32a43a18e6e 0x1e944de8499098e 0x20121d6c79f0f6a 0x73415989ef088a) (w 0x219c1d08c7b075a 0x1a1402b81ab0566 0x18d4233863701b2 0x7b435180690352))) (q (q (w 0xe8623585e90672 0x73447e84990ec1 0xe8417086ad07de 0x18dc06c868300ae) (w 0x17a419c81ed0d46 0x120c1b683028743 0x1a0c15983a10d3a 0x364340868500ae)) (q (w 0x6a431a84590c6e 0xce40f686a300d2 0x38411143038bd2 0x10a42c24223890e) (w 0x22fc13682230d3a 0x18d422c83031216 0xacc0f686a30c6e 0x17a434286830352))))) (q (q (q (q (w 0x10c406c80690672 0x242a034c53900d2 0x1b5445540d9844e 0x2bbc42b41ed9046) (w 0x6c42c9836d07d6 0x2252111c6931386 0x22e409887d30652 0x5ba113c9051062)) (q (w 0x6c42fd4303882e 0x2c40f98257047e 0x9b4181812b062e 0x1c2459f43038a72) (w 0xc0e15983cf0606 0x88c3bb84eb0d39 0x184c1f78595070e 0x22ac5ae89c90c2a))) (q (q (w 0xacc2ac85e90356 0x15c03485390d02 0xc0c3fd88bf0d06 0x91c4fd42238d0a) (w 0x18541f783868607 0xacc39b85130606 0x15c34185e90356 0xce6111868500d2)) (q (w 0x32044138aef0de9 0x27ec0f687030652 0x246a1c3c68b067e 0x1c64289890b12c2) (w 0x6ac159838705c2 0x1a1403480570d06 0xfbc19c82230a72 0x88e2f48b5d0c2a)))) (q (q (q (w 0x1a0c1118a6d044d 0x14e4342806900ae 0xca43e342238d02 0x241441888b90262) (w 0x14e434280690d06 0x18dc08d43398d02 0xf6403a86a300fe 0x594342868306ca)) (q (w 0x1a0429c85590446 0x1d62f486150566 0x154c1948dc9104d 0x1b2452d8efd0622) (w 0x9b434586931102 0x1fc33580648237 0x1c2c5fa81f30236 0x1a434181ab0346))) (q (q (w 0x14e42ac822302ca 0x185419c82b30d02 0x2d7405885e90c26 0x1e043bc8e2e80cb) (w 0xb7437086c10f5a 0x2aac0ae407f85b6 0xdac458864b0a22 0xc8c1f7807512c2)) (q (w 0x2d7419f85a10c2a 0x21ac3dc830500fe 0x210c45788b717fa 0x594032881f1166) (w 0x1a042ac82230cb2 0xacc2fb86850a72 0x1a0c2f482110356 0x1c2a02bc06900ae))))))))) (q (q (q (q (q (q (q (q (w 0x23f2032c1a303fa 0x4c4485406994ae 0x2c4474f4075906e 0xafa08dc465024a) (w 0x29120aec2c11c9e 0x46403b41658932 0x370a08ccdff1782 0x14d408c4223830e)) (q (w 0x235a08cc4330a5e 0x1394271813317d6 0x214c3a4875908f6 0x23f42148825121e) (w 0xed424d849f092a 0x1464279850f0866 0xce442f82228673 0x88e28c850f076a))) (q (q (w 0x215409d809502d5 0x1ac448986a7131e 0x61c47e818f11ae 0x44c11180e1022a) (w 0x10cc1da8a270232 0x45634285190a1e 0xac208ccdb10161 0x61c0b5c11912aa)) (q (w 0x146408a83b5031e 0x20240bc882c822b 0x29402981708447 0x5e43fb42b180f2) (w 0x344c158808b1036 0x2fe411187310752 0x145411189d10382 0x45608a8bf90a22)))) (q (q (q (w 0xac6713817d1d4d 0xce60798c1702dd 0x1df40f081e70881 0x69c11284cb0076) (w 0x2c3c28881150562 0x78637380b08077 0x13cc00088190256 0x68406084331762)) (q (w 0xe945c980f701e6 0x6b411284cb1356 0x454587803b0a22 0x6a419c819e8077) (w 0xce600483e48183 0x1f0c1d189e30161 0x30400680dd01f2 0x26ac1d2877d0672))) (q (q (w 0x6a40d582250996 0x2c3c28881150076 0x21cc21285028077 0x224444d889f1616) (w 0x228c34085591516 0x54c24783fd07ee 0xf2c028889900c6 0x22745fb869d17f6)) (q (w 0x114c56640c19152 0x30444940dd884a 0x123c089895307f2 0x21ac3a280511132) (w 0x896214837e8183 0x7d41388133062d 0x1c94367819b01e2 0x7c1c788a108c6))))) (q (q (q (q (w 0x1a7403b8c210d02 0xbb417582e712d6 0x224441f889b079e 0x13dc27a8953113a) (w 0x2cfc384886b0e8a 0x22a4342888f114e 0x14444c83f90182 0x7e44b8113091e)) (q (w 0x2004344839700cd 0x224441f889b003e 0x223c45384f712a6 0xfe406088a90d0a) (w 0x44c24780511132 0x2843eb401f912e 0x22644a9889307fe 0x18c089848f00a2))) (q (q (w 0x11f4777897480cf 0x255435b816f14d6 0x13cc0a0806709aa 0x44c24783f90182) (w 0x7c028889900c6 0x1dec14d8640803f 0x19e13881330c4a 0x21c2050c25d07b5)) (q (w 0x25544ba40c18e1a 0x21c403180c11b62 0x329c62383728183 0x30426989531b62) (w 0x22640318113091e 0x7c1b2835f00a2 0x319c15f401f90e2 0x2a1c440834503e6)))) (q (q (q (w 0x2cfc384886b0d86 0x115421e405184da 0x23c793885480c7 0xc6c44c40c1811a) (w 0x6e2078c1131126 0x201440187fb09f2 0x3ac6ff41338fe2 0xa6e44c88b104e3)) (q (w 0x2400581c71975 0x81610285588017 0x215218bc0f70341 0x398a18dc0130312) (w 0x66465e4339864e 0xdfe6af88d686e7 0x18aa1c3ca9d0fc1 0x95c7428b510552))) (q (q (w 0x10a4590439784b6 0xe8e05b87348743 0xbdc1798e011a55 0xecc42443a99a0e) (w 0x27fc1d6cc130ed2 0xf665a6812b028e 0x15621f2c2e1069d 0xfde0478cbd0d1e)) (q (w 0xf64190827d0325 0x8ec046808f0d1e 0x2f02209c1c50d3a 0x38407982c300ee) (w 0x123c0318193019e 0x290c390867705de 0xf6443586930d86 0x1a44155869d0362)))))) (q (q (q (q (q (w 0x18e15282ad0542 0x20e43f7817d07c9 0x2f54345871b1152 0xc8c199868f00c6) (w 0x8e46838ddf0826 0x22c1fb81bd038a 0x18e342808f011a 0x1a74045c3d902e1)) (q (w 0x33e68181c70d1e 0x164a0deccb5062d 0x356c139c27306da 0x1a3c2ac869d037a) (w 0x2fba0dec2450406 0x13641b6858d0da2 0x1d14139848f0d22 0x22a139c69d10d6))) (q (q (w 0x1a740de827301ee 0x90c0d2868f0ab2 0x5cc07082450406 0x35bc62b40cf819e) (w 0x1a3c2ac80cf10de 0x36d2067c68500c6 0x32f42c982630066 0x156469a82431926)) (q (w 0x22a41df88148067 0x2eac54586da81ef 0x71c681808a834b 0x33c347869d0066) (w 0x814017403380c6 0x2c40318033038a 0x5240a688448067 0x1eec01686ca80c7)))) (q (q (q (w 0xb60888885186a 0x2402011c023182d 0x347c46d408b80ee 0x80e342886e837b) (w 0x8160d581a7035a 0x18a2139c2d91bdd 0x5cc6c68e27010e 0xcfc07082230306)) (q (w 0xda41b383630116 0x20240d581ad034e 0x69c0d681ab109a 0x38d42478571168e) (w 0x24ca043ca3d05b2 0xd8c1918329074e 0x21ba045c56f0ae2 0x22c0438223974a))) (q (q (w 0x6b40d58205116a 0x1b1414c4087834e 0x6b40d382228543 0x4f401642238356) (w 0x36340e684d71972 0xb61b4836302a6 0xcec0dc84f30d45 0x15c4331802d105a)) (q (w 0x88c42689010ade 0x21c0d681a70356 0xb62de8205116a 0xb4491868110dd) (w 0xb60d381ad0356 0xb646c689691921 0x9443d9822f105a 0x22c0588db50fc6))))) (q (q (q (q (w 0x9cc11740878216 0x21c4938d95048e 0x81401688b50116 0xb6451e8ea4805b) (w 0x21e0d581a7035a 0x22c3e38b951bfd 0x22743458703010e 0x80c45a402d805a)) (q (w 0x6b40d58223005a 0x12ec5e6402d834e 0xb4341886e810f 0xb60d381ad0356) (w 0xd8c3088c491b29 0xb42b7856d06ce 0x1264520408b8162 0x434495420385c2))) (q (q (w 0x269c111c017040b 0xb4488856d0ad6 0x163c71342738116 0x6b40d3818903de) (w 0x7be01689110356 0x249c0168911037a 0x1a6446d41bd8116 0x13cc0de884d0852)) (q (w 0x6b40d387710ebe 0xff415041bd8356 0x6b423588db1a0e 0xb448881ab034e) (w 0x248c0458001124e 0x9cc752402d8d02 0x7bc1a782d9147a 0x1a8c191802d11de)))) (q (q (q (w 0x15c43b88713037a 0x6ac0d681a70ade 0x1a0449180010a72 0x69c43780b10116) (w 0xb634281ad0356 0x22e20682510c09 0x6b40d5802d10dd 0x69e3a1802d834e)) (q (w 0x25420d5c5371049 0x116438341ad9e0a 0x31c5b4843f06c2 0x6f616c82d0818f) (w 0x183a06cc0d9117d 0x194a0f7c2410aba 0xb41b54273835a 0xa9601689d08543))) (q (q (w 0x2b3a155c02d1551 0xb455542ad805a 0xbbe0168b0485a3 0x3a008c02d0021) (w 0xb45fb400f805a 0xcee0168be2862f 0x2fea1b1c02d17bd 0xb42f14367805a)) (q (w 0xdae0168d1286d3 0x36721d3c02d1941 0xb46ee43bf805a 0xfde0168e7887b3) (w 0x3832209c02d1c31 0xb45594417805a 0x10960168dd68833 0x1cc2215c02d1881))))))) (q (q (q (q (q (q (w 0xb47354439805a 0x8260168208887b 0xcca096c02d0259 0xb43044333805a) (w 0x11060168d76887f 0x21da222c02d1d6d 0xb44464447805a 0x115e01687dc88ab)) (q (w 0x285a1cac02d0729 0xb448c4459805a 0x1196016862a88bb 0x302a1d5c02d0755) (w 0xb451c4467805a 0x11f6016850488eb 0x26d223fc02d0a11 0xb47484483805a))) (q (q (w 0x12ce016887a8913 0x2ba07ec02d01f9 0xb41bc40af805a 0x12f601684e686f3) (w 0x75212ac02d04a9 0xb40f241d5805a 0x12fe0168d7883cb 0xe5a005c02d0015)) (q (w 0x10ac1b1402d805a 0x31721b1c36506be 0x16ec1f5439781d6 0xbcc1ec887887d7) (w 0xd341f643d98352 0x132e3dc886a898f 0xd641ab899509d1 0x1d4c39d83ed00f6)))) (q (q (q (w 0xd5c1aa8b3f104a 0x1a0c46843559186 0x105a1aac355118e 0x2fca0dfc3d9037e) (w 0x161433480770c6e 0x8060d1820086af 0x2c21acc1790fa5 0x165c3294207840e)) (q (w 0x7436f81b687b3 0x16040eb859b0316 0x1dac3bf85570af6 0xdd439487250dda) (w 0x133e1aa83b10766 0xfb404b809906a5 0x1a4c4e183b30532 0x1c7a04bc68b0e36))) (q (q (w 0x138c27480451592 0x12742498afb0e72 0x1d3204cc3550852 0x12bc1f684e901d2) (w 0x2162074c35515f6 0xfb60c581911d42 0xe1a249cb5511e1 0xe1e45e88cd07fe)) (q (w 0x199a24ec96311c9 0x150a257cb011a3a 0xe4414c44d18936 0x134e1aa853308c6) (w 0x392a26ac3551625 0x186c19f44d79c22 0x1be415d847a89cb 0x245c0af818488f7))))) (q (q (q (q (w 0x154c49f44e7901e 0x5bc070807289d7 0x22ec1e98ca90292 0x86a039c17f0d22) (w 0x1cec1f544f18dae 0x23d45bf83eb904a 0x15242a584bb07de 0x262427d891711c2)) (q (w 0x249443080ad09e6 0x20cc03980f3120e 0x24fa27dc9770276 0x20943ac8d290482) (w 0x238404388f50372 0x22ec065812b120e 0x20cc03980090776 0x6e627d89770276))) (q (q (w 0x139457a84f112c1 0x186c52f87c10ee2 0x20cc27d81b9122e 0x4ac1dd813b1176) (w 0x2494430800912ee 0x6e61aa8073120e 0x1dea1ddc1c5129d 0x4c41ac84f19302)) (q (w 0x1c4c18488330c36 0xb7c1ac43098ee2 0x141609d8b1489f7 0x7dc37281af1b91) (w 0x24fc1fa84d513e2 0xdbc211824107d6 0x307423c84770f7a 0x1d24470892510c2)))) (q (q (q (w 0x241c3498a5b104a 0xfbc20941af86aa 0x128424a894907d6 0x139c0b8807b035e) (w 0x23d41f885050fd2 0x249443080ad12aa 0x1cc48381b9101e 0x6be159813b11c2)) (q (w 0x6be0d78d8d1145 0x6e440781010611 0x1ce0398907035e 0x203c3b8871309f5) (w 0x228c0d788330372 0x25bc45d407380e6 0xd545ad407380e6 0x6e61aa8502835f))) (q (q (w 0x1c920fbc35506b9 0xd544f8430986aa 0xfae1aa872886bb 0x1ad21f8c3550dc5) (w 0xd5435c43f586aa 0x11e61aa8abe8847 0x1672024c3550091 0xd542ee44d586aa)) (q (w 0x13ee1aa84fe89cf 0x1227fc3550d79 0xd54146400586aa 0x12961aa84a4851b) (w 0x1e32256c3550959 0xd541f9450386aa 0x13f61aa84fc87e7 0x86a05dc3550175)))))) (q (q (q (q (q (w 0xd54213421b86aa 0x14161aa8928884f 0x118a0fcc35503f1 0x32b4058435586aa) (w 0x14260be883288c7 0x122200ac5310029 0x389454a44bd897a 0x33e4b380ce8a1f)) (q (w 0x38ea288ca230161 0x1c6c2c8834f04a2 0x2a0405845138d16 0x146e63680b08a2b) (w 0x14765228b871461 0x1d52290ca710161 0x2c40e1800702f6 0x14ae0e28bae8a4b))) (q (q (w 0x2c2265c4cb1b01 0xc8c19f45338386 0x23ec76480268a6b 0x23ec40a80eb0a6f) (w 0x9640a68ac28a77 0x5cc0b880f3139a 0xacc2b980b1194e 0xd3464c83e700f6)) (q (w 0x14ec47d837507fe 0x27e43478ac28a77 0xd3464c83e700f6 0x14f647d837507fe) (w 0xbe4627814d1921 0x254c4a88ec902ea 0x155e47d8ac312c6 0x70c12281f30f39)))) (q (q (q (w 0x5340a089cd0a5a 0x23040ba812b0292 0x133c3d680668293 0x1244237847903ee) (w 0x140c3ba8305092e 0x1a4c435896312a6 0x1ec0a4890d0762 0xd3464c83e70162)) (q (w 0x24c4070853d1182 0x23ec1ba83ff10da 0x155a033c53b1152 0x2c403d80490b7a) (w 0x2b1c1f38ac919fe 0xd3438e81ab1932 0x1c3c01380f90922 0x14ec45480670a6e))) (q (q (w 0x23ec436893106ea 0x2b24281402787fe 0x126076847108f2 0x1e5c0ee83251069) (w 0x1dc423489fb0b22 0x209430f8c2480cf 0xb8c07589090cd2 0x194430f82c08293)) (q (w 0x23c4db41dd85c2 0x4f4296408f8162 0x8bc373834d8296 0x5e42c8422f939a) (w 0x20e46e380f9102a 0x306c123834d027a 0x3dc01a895087cf 0x247417082b7056a))))) (q (q (q (q (w 0x2bd4117877b0d86 0x1ecc3f7825510d6 0x34003834d0f8e 0x20e40a588c10256) (w 0x91c1f388a9027a 0x26fc1a940359836 0x24c6c381890a86 0x169c01684ae81ef)) (q (w 0x8560808214845f 0x2c215ac2450161 0xedc5eb42b79752 0x344134829c869b) (w 0x1b7419282e70c7a 0x6dc375842307e2 0x4f4653872a81a3 0x38c22f880f135e))) (q (q (w 0x1aec1fa80ad01da 0x249445d861b064a 0x12c18940e390c2 0xc1403f42698622) (w 0x27ec2a983270eea 0x2b7c2c8869310d6 0xa764308925127e 0xf9e47282e30ffd)) (q (w 0x2c21f8c3f50d75 0xd14188435186a2 0x1a2c36186c91bfe 0x131a211c26d10d6) (w 0x29ec451446f86ea 0x11e6247895288e3 0x1d3c14a83990b45 0x1c4c3af871506a6)))) (q (q (q (w 0xf6c18b8b50852b 0xf6c18b8e848733 0x12bc1548398895f 0xa7e14f8c6c8553) (w 0xa52257cb3b07d5 0x131e3038605043e 0x2c2267c5010161 0x28840584501805a)) (q (w 0xc9c0e982528a6f 0xf9456f8993064a 0x14f60708b608a77 0x2daa2a1cce90161) (w 0x20e22abc4b1084a 0x2c20bbc7ef02ee 0xe9c058423d847a 0x122c01481f0874f))) (q (q (w 0x3ec5b04029824e 0x7c611f80b0824f 0x8fe3f781891239 0x15ae3f281891225) (w 0x1112084c10901c9 0x79e121824503ce 0x95405842458162 0x14340f2854884ab)) (q (w 0x141c1b5817683cb 0x5de07a85490a9a 0x12c425f82090381 0x42c0f2868302ee) (w 0x2d820bbc16f01f6 0x5e40f2c013013e 0x5340a0875d02fa 0x5de502810902ee)))))))) (q (q (q (q (q (q (q (w 0x21540c4818703c9 0x4640bb8a050212 0x20c1eb885483cb 0x2fe458780fb02da) (w 0x5dc502810903ca 0x5041eb8a6e82db 0x28140bb816d029a 0x14b43e3416d8212)) (q (w 0x2fe40938b0e82ef 0x2c20b5c16b03cb 0x5cc4aa80c18182 0x54638420983ca) (w 0x5ac0b6820901f6 0x1020b5c1e50232 0x10605280a703d2 0xc6a053c13b0d29))) (q (q (w 0x5ac08c810912aa 0x60c3ec416b83ca 0x4f4037855683cb 0x12ec06483e10976) (w 0x42428b89550a9e 0x153425d81c080df 0x32403784408193 0x26bc01189ac80df)) (q (w 0x60c07a809f0976 0x42400981a1033a 0x8e037811912aa 0x1540a880cb010d) (w 0x70407d89ad02de 0x8e0b5816d0046 0xe467881a10601 0x116c0918435024a)))) (q (q (q (w 0x2a8c084836b179a 0x12ec2a680fb0976 0x1d7446982848073 0x3d4084810302f2) (w 0x3a9a037c03916c2 0x67c0ce8179087a 0x2545b981090342 0x1bc20882ab01ea)) (q (w 0xe6011816b0072 0xaac21c830f0225 0x2c40068cf10822 0x1be0b580230072) (w 0x12dc155806b0081 0x20c08489d90a9a 0x5ac011803900de 0xe6039872a8047))) (q (q (w 0x1ae3e3834512f9 0x8a037c2470479 0x7240f5402384c2 0x1ffc357880e810f) (w 0x19ec4d4848f18ca 0x200204fc2d90046 0xb02064c953160e 0x96c05840fb8e06)) (q (w 0x6400d86f88247 0x12c02685c88033 0x1365ae85ea8097 0x242a092c1fd0161) (w 0x1ac444f416b983a 0x1c520b6c893112e 0x6ec05841c9864e 0x1d140ee84768377))))) (q (q (q (q (w 0x19a20eec9650d86 0x37dc05841e9879e 0x7f659580b083d7 0x1192104c1b10585) (w 0xa7c058425b93be 0x89437d83548557 0x254c3a48c21071e 0x2c2112c82507f2)) (q (w 0x91c58042c19922 0x3ac3de430187de 0x1dc59388d4861f 0xd5662680b08637) (w 0x171a1c7c70b0161 0x7740b543d78686 0xf546ed416b8e8a 0xce619c871483bb))) (q (q (w 0x24da032c25700c9 0x238a12bc8dd0d5e 0xf5659f8a6708e2 0x3c21f0c40712a5) (w 0x10b40d5441193d2 0x11060f38c6c885b 0x1e3a22dc38509d9 0x252449d894307fa)) (q (w 0x12d2238c8e51216 0x10dc2918af706ea 0x1d7c13f89530ad6 0x20943a4873b0ee2) (w 0x12c617c899e886f 0x12d668f887d11c9 0x11020aece8702b9 0xd6214fc1c5053e)))) (q (q (q (w 0x14b419f444185da 0x2bc29c82d9096f 0x9b429d44bb8162 0x3fc4038f30897f) (w 0x1c5207fc8e51d7e 0xa7c05844ed8e36 0x145e21f8814853f 0x1036128840d0cc1)) (q (w 0xa561fe82950c0d 0x2072291cbbf19c1 0x2b7c454453b8daa 0xa563cb82948a9f) (w 0x135c6a489390ffd 0x117a2abc2d905da 0x3fe472849901fe 0x392c3b781a90109))) (q (q (w 0x3fc52082d90aae 0x21647288e1038a 0x57207fc1dd0161 0x7761938325049e) (w 0x72638981c90529 0xf3a14ac92b0161 0xca4289833f07ee 0xcfa1fbc81d1146)) (q (w 0x25222abc5911706 0x201a2b5c87d096a 0x277451144818902 0x21b449884be8adb) (w 0x156407f44bf9152 0xf446048ac88adf 0x15942b38b1687a3 0x7760ee83e48acb)))))) (q (q (q (q (q (w 0x35222b3c1f50621 0x135e05881c509ae 0x2c2057c0af0161 0xb844a843ab8756) (w 0x24406581428ae3 0x14722bac2951526 0x201c06681b105b2 0x14761028a930286)) (q (w 0x347c29484a3035d 0x6be2b283fd0d5e 0x9b456f82e103b9 0x24dc48f8859113e) (w 0x21ac36187710e26 0x159601387ee83bb 0x1e2a111c2230161 0x6b624781ad1722))) (q (q (w 0x6b60d686af11cd 0x384210848f0909 0x19a43138a4104e6 0x6b4454826d05c2) (w 0x154c6d68b4306da 0x24f44a889451296 0xc143dc87710f6a 0xf242e441ad90d6)) (q (w 0x1ec4717830b0b8a 0xc9419386c10f26 0x1712139c86b060a 0x132a10ec1f5043a) (w 0x27ec13981db03a6 0x202a0edc553067e 0x10f2185c82f087e 0x93440087ef091e)))) (q (q (q (w 0x3c242e143c98b3e 0x36042eb859f12f6 0x22cc54a81b1077e 0xa2e223828b1172) (w 0x2c6c303821f0799 0x165c17382eb0686 0xf142ec860085d7 0xf361c883ea878b)) (q (w 0x18fa121c2430161 0x79a21ec6c10f62 0x70c67782d504f6 0x1e1c449410d821a) (w 0x2c20e1c8971142 0xabc485410d821a 0xecc23744479276 0x69c460446f80f6))) (q (q (w 0x181a242c7d90ff6 0x123c1f78a450692 0x165c28c81cd0a96 0xde62d983788693) (w 0x269a265c64b0541 0x79c725458d8ab2 0x1a040e28559190e 0x1a042c641c59d86)) (q (w 0x93c1a941e78162 0x167659188aa8b1b 0x16322cfc161141d 0xbcc514458d85ba) (w 0x168e02f86148b43 0xe6418b8865090d 0x12042c9439987b6 0x7160e280b08903))))) (q (q (q (q (w 0x2cf22c9c2f70edd 0x1cd417d89a30bd2 0x7c05b8e85005a 0x87403f402d8b4e) (w 0x15ea05bc55303b6 0x131c2c845af957a 0x2e7a263c7710f2e 0x16c659a87070842)) (q (w 0xf0205bc0b70539 0x169c12e87630e4e 0x1524318841884bb 0x16ce3228a508783) (w 0x1fea2dbc5d511c9 0x132420c41498292 0x107a1e0c3c10906 0xf8220cc54b15c2))) (q (q (w 0x16dc1ec43e1894e 0x238446e88e507ce 0x22bc15788aa87b3 0x120e42f83e7916e) (w 0xd6e077835b1d59 0x23dc38e858f04fd 0x96612c80b08993 0x1cb22c7cead1219)) (q (w 0x165c27b84f507c2 0x235447088e50aa6 0x21ac3dc88dd11b2 0x16ee6e080b087c3) (w 0x196401e84210525 0x2b34291875a8b7f 0x1cf43d685bf0c6e 0x16c41c6835d03ee)))) (q (q (q (w 0x347c247844d078e 0x22ec5fe82a70b3a 0x20944de873b1166 0x2cfc3c1886b060a) (w 0x64216435d88d6 0x125c0248ac9076e 0xdd45928f1d1a3e 0x22dc45d82a70b3a)) (q (w 0x20944de873b1166 0x6643587b907da 0x252a216c08704fd 0x20944de8cf31a3e) (w 0x200c17182708a47 0xd8433342719216 0x20541d0890c85c7 0x22ac760818486c3))) (q (q (w 0x1fb20c2c7fb0fb2 0x3bc04c407d80fa 0xf9c358837501da 0x1d2439d88af1156) (w 0xa621d0c8250eb2 0x239c6cc890d0802 0x10aa2dfc94b0fde 0x109619d8425138a)) (q (w 0x117c69e8149117d 0x6660cc88c48293 0x2c20e3c1c70161 0x8ec058408d811a) (w 0x8e611c80b08477 0x2c211bc2370161 0x2a1405841ff83fe 0x171e53280b08b8b))))))) (q (q (w 0x2c22e4ca190161 0x32ec05845cf9732 0xde01b80b08bab 0x2c22eecd690161) (w 0xefc05845df98de 0x178e68a80b0877f 0x2c22f4ccb70161 0x1d0405845eb9956)) (q (w 0x17be6fc80b08bdb 0x2c22f9cd190161 0x1e64058450f8a1e 0x17ee6a080b08bf3) (w 0x2c2300ce610161 0x280405845618ac2 0xc07 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,1139547611030298790),(2,17530678889124769464139782),(5,8892371074009718390919),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,83569394016289),(11,9150666050926625734753),(12,2676402520823398735293147529734453943119306784),(15,119309226369078),(17,1761313),(19,76170222306109278929551377),(20,70427898954367077176230032),(21,1121499123834839191),(22,626472924403044504874311901238),(23,8523413693229625106547),(25,1040449174217523315),(26,138550210420875),(27,108863933186183),(28,131950657454192),(29,9335047882586253582369),(30,9187577553474769576146),(32,62871522002217068389302406),(36,454633859523945113938808465196839636058135),(37,58830448975883),(38,1121528812595183789),(40,52895744001403356337938458),(43,139104395567159),(44,8707921675161204768911),(46,13624287371),(47,1941675),(48,7453281838030795161739),(49,986390583378493498),(50,8892366574258851537069),(51,2434168957717639150332246824861728),(52,8265123215508995792923),(53,4243016879569996300310),(54,9187460449436949430387),(55,93469629595697),(56,824254950284402785),(57,16107331696),(58,9150566931048664883227),(59,517963990832963606),(60,62871669594184056575180936),(62,30511612167709800151641673470340260763679257591842),(63,4126125166018348756271647798104106132606124066),(66,337599989592382744609950028703127462068256),(67,14429692049),(68,1040428282691068039),(69,1657386792527863825),(70,1171595),(71,16912629903),(72,9150620989089882620001),(74,1187983),(75,3948013102775342137361),(76,31608697296444705490859237808514012121835503763462),(77,1035928528602734689),(78,10537320587),(79,616566683673594429377723441176),(80,9187564043224904753297),(83,990878239953150092),(84,121510666362994),(85,16174489745),(87,1085494516138827890),(88,174),(89,83571004522553),(91,2268364313744760512467837804218135847855647338642350030880),(92,282280555164959807612756787240),(93,279804675603033005058632851490),(95,5132066189152294008878099034480755),(96,123155101376545),(98,1121514517198987417),(99,75264487744113822135902359),(100,72844274430684240670031904),(102,116010826260627),(103,74961924054142260266500211),(104,38091735754146744303198525659444054403482143244294),(105,16174653579),(106,9187564043225575850098),(107,557137400505433956080138977418),(108,856729468851422489244722987090),(110,517967839459205205),(111,296761785104262134830914751935056557793395),(113,326701980344701921864874975172573725278214),(114,1228935),(116,17377065107396725235215872413134773559489896203139951542550534),(120,1080987068085764150),(122,123709487775768),(123,9297595910695739064337),(125,1950089428668399638),(126,1085491220086915229),(127,74962256293718160636829811),(130,972895731307700371),(132,1761415),(134,968374534729162866),(135,963870386017198219),(137,12214255649),(138,1139532211961094177),(140,1286283),(141,547234787217611050929297162374),(142,34155733468823776454246414),(145,16174686377),(146,12550774955),(147,14429659281),(148,139103322054813),(150,139104395993304),(153,554663030919910800977254080536),(155,85771571437601),(156,9335174029561080242357),(161,69521278376613707965841523),(162,203417369329699),(164,74961296860323657812492343),(171,175933739204664),(172,50031738830877),(173,1117015862554853409),(174,51509653890049997393332488773183012898),(175,8855446079355061403737),(176,321),(177,1008908581581832225),(178,4464621029226963460152),(179,277330306866190676790396420130),(181,1042420474522404676952757035030),(182,69521278227975674916429878),(187,76169189527141825707958298),(189,1532018),(191,1794162),(194,9150422813663176695866),(199,123155504037921),(201,91819019944070),(202,75264524655616365983866994),(203,98416089710726),(204,9150666051473898553478),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(210,76171514199764864320847987),(211,139103321661585),(213,47834259308566),(214,41875712499088505114676192526803099680),(215,7464798280505647108667500210544672),(219,1324087979945549830),(220,30226576990133590396829724),(221,12282306727),(222,100617260679225),(223,9187320822454533054599),(224,85772108693537),(225,104580717454776699510505498),(226,626472924034042086998635110515),(227,15503515783),(228,68457675951880885720917219554778955808),(229,9187496482082192269426),(230,139103322177693),(231,1035927981128999046),(234,66498742439654141279289496),(235,7302553858654636807934968194465862),(237,492748808054210104164368166965532556541984),(238,594280738806770214743078035488),(239,1121528813870080169),(240,1261707),(241,109962371203209),(242,837748699420696601),(243,1139538264577204339),(244,9150404799258694139926),(245,127005942538418),(246,837755297832828960),(247,1099004767009914994),(248,11812552870),(251,1805998431794724936),(252,1193230081073897613502191620003070664092303370),(253,32040223802813787805122570),(254,136905372598441),(255,11611234443),(256,8671005642625155195053),(257,4464621025927757226016),(258,7932937721842857205875),(259,15771984011),(260,1396207697464320022),(261,70730646652354481600380956),(262,70730646787462470421659686),(263,1053944578930204810),(266,1035946124077326450),(269,3166841946426044148029137236295895989476368410),(270,13355924648405873598509),(272,132506252345520),(273,614090803521196144193589633121),(274,2332729674414680884921992781348896),(275,4746623645332425819207001845456928),(276,132506184810529),(278,1121528813870252205),(279,5111783787106089102680144208855155),(280,1121528813870096557),(281,827014676888993628745944915982),(282,623997044324487282064853688491),(283,11879669903),(284,11879637135),(285,11476983951),(286,96768433111182),(287,138553498664993),(288,1925234),(289,11812520078),(290,101716906524814),(297,277328793864097631546246447120),(298,98967925956747),(299,8855473039376483287072),(300,129208052793483),(301,75264524642084675843883178),(302,5111783787106089057625456237486194),(304,1761467),(308,1414163272303001611),(312,6288161061283568877199136599269431),(313,492748808054210104164257477494990757494818),(314,12765664863547799822362),(316,123707273224246),(317,100617462112370),(319,131956428898385),(320,1121520016770629777),(321,94907429023652301324623898),(322,138552894742666),(323,56826413423925238221193362),(324,9187487455640946892896),(325,18180681344891995824495029708321436283250005151956516307681324),(326,34155844189827211689476125),(327,684626315781218328),(328,8043483056850581782560),(329,112443752355270242096283730),(330,837770146072289395),(331,819741454247182390),(332,481935193277063238),(333,6288101630491383426676629151612953),(334,4868357695575536308212293714706464),(335,127005875159182),(336,14228750536),(337,702645112874147868),(338,139103322218696),(339,8855446063957603205152),(340,9187564043225575891120),(341,127005875413142),(342,132506252378321),(343,103367400792108542871592982),(344,6641602578040793202721),(346,11409866894),(347,1499271),(348,67707889516590669651984416),(350,139100435464246),(352,101167351873674),(355,911198830801367131686362013713),(359,986406528176316550),(360,136904298930380),(369,9298280537014675251315),(372,12214747190),(373,7464226349789387355821755966365730),(375,123709622419609),(382,1135044007711572121),(384,1121528813869211697),(385,11878727712),(386,3449203),(388,1824012830304206920),(389,8892366595144202551320),(390,1116994970222682139),(391,3800425643785434095641),(395,136903762043084),(397,103371644061172647422779414),(398,108203325485551235583762470),(405,11585073224685896048666),(408,247606446115881701997610811420),(409,6973711529761297465501),(411,96722330548270654896406560),(412,276896101546914126297831146127312447542980249951420448),(413,132506252443863),(414,138551150198940),(415,4026990624),(420,911200341773872472459888615457),(421,11409670193),(422,13355924648407215857675),(423,175925887434784),(424,130872713745144500380434487),(425,175925618933792),(426,132502762373262),(427,616528899539132577154924429334),(428,1441184320109912089),(429,4125794409231288888138392282597397246993645578),(430,22747295638928515625991169282565222943986750537760),(432,846827157241300856178161147959),(433,132506252320925),(435,136903761952921),(436,9187564045425740357849),(437,123709286916241),(441,8523359623643334262918),(444,9187564043225643221106),(446,12027664488512367419398),(447,1008923974476439630),(448,14352026303791855362054),(449,94018781536390),(450,1135026963334258715),(451,5111721881940960605350609176616992),(455,1035927981665894568),(458,136904298438801),(459,11437526309087280939033),(460,5111783787106089062127956420378739),(463,5792975780659187466264),(464,313096002802976327872976822067902047248418),(465,626472924403049035414726164632),(467,98967859069096),(468,9187518997881440100524),(469,9150670557824788332686),(470,7018293122932747845498288541982746),(471,837770147146031219),(474,123155503128600),(477,1040432130981781618),(478,70730646931578211273465906),(479,9150670557824788332711),(480,136904298946705),(482,111234531356220838533414989),(483,1630361895557636173),(484,623989787670007612768554197033),(486,15052993573043636371527),(487,136351656902713),(488,7464753747913861870062463093432397),(489,14698340499),(490,4868357730336064831845895062315120),(491,777461105199692869254003482673),(492,931005871798895140596576010295),(493,1121528813870227632),(495,118761685926071),(496,337599989490938488689432702144505824526368),(497,777501304934764180010028122139),(498,1441218405239021600),(499,846820508149446098104359534614),(500,1504246261309063182),(501,1837523629186318408),(502,1612415116274950179),(504,247603725516224686323537100806),(505,15053052125886106181711),(506,1751918947952836614),(507,5030631860934665988127091226755104),(508,53332488683552),(516,1253511),(518,15200662114420499152913),(520,9150666047630171619382),(521,136904298856605),(522,1044962122311319761),(523,98967590625448),(524,1080987620392665232),(529,4243016879570600337430),(530,132506252402845),(531,2332742054721878788405404268511246),(533,123709890822301),(534,1080987070300921937),(536,1139547061341700269),(537,14362001441),(539,594280740356733582041118605399),(540,139103322177681),(541,14429667463),(542,62476170255734852596577957397422997538),(543,132506251927705),(544,1441218405171699737),(545,9187564043226246914162),(546,98967926169768),(547,6937198172229634782358807857717270),(552,9150404798711757217846),(554,1085495068377948360),(555,1121523865665241272),(556,1085466478256726191),(557,104581381609640743267958843),(558,76171514199764863985188979),(559,14362820694),(560,1139547055636545569),(561,102815814008966),(562,9187564043223227007144),(563,123709018407069),(564,62129386946608),(566,16174629009),(567,5276250746872016855119),(568,614090803668837668365634642007),(570,132506252435609),(571,1540279456911474710),(572,119303521828896),(573,6936868843000473018281953585455155),(574,76473413581746696365514897),(575,136905372737755),(576,571996610391704227035112325235),(577,69521278245990073358565398),(578,1013412174632255504),(580,136905372737756),(585,8486511197880870289497),(590,9150021957557917696032),(594,15052993577442018426905),(598,297135835857889432578000748568),(599,279804675123381625397363220514),(600,1121523313090617497),(601,8892344074404670046384),(602,106394622220108017693286432),(603,1135009371148189728),(605,72846303865313608063664160),(606,136905372737693),(607,53175408002350557323237871607190126608),(611,2434168957718266375670545084858400),(612,614090803299835209255989510176),(613,1139547611365736648),(615,129204227285134),(616,12986944724889504055321),(617,960673812940915499691307376719),(618,299613227610234533879222730786),(619,69822329100303200804716659),(620,846825948315481241548315213846),(621,74961665925842512922214550),(623,8265123192969007652947),(624,1657386792527716369),(625,1558296054712647754),(626,8855274910680699306016),(627,4021867640762111950892),(628,1558295504352788506),(629,8855491060922825105507),(630,238048294338592),(632,6752183903911110189082),(637,15052993577442286829597),(638,14942313110800872046621),(639,14942272559708702466054),(640,1121528813870317745),(641,15052993577442018517068),(642,123314123386406114666217497),(644,1080949679992348689),(647,1053944579198648455),(648,127005875323022),(649,9150404794864540024864),(650,12684992654),(651,1135039612349292568),(653,127005942538390),(654,3992146486540372869494031948657648805828501607),(655,963870381386031127),(656,1053944578527314058),(657,76171182054747505775206432),(658,128655142477938),(659,106394770402072395923513376),(660,12987052816778052313120),(661,9187564043223428407471),(662,138550948626493),(663,8264825939997686505495),(665,12282290311),(666,12684034080),(667,127558852591799),(668,2072690),(669,6715317436811498143776),(670,1187863),(671,1585320401323098144),(672,12986944727088460570656),(673,9799065616),(674,827014676889565655717609332750),(679,1135007169776058400),(682,194620672491619),(683,127005874421792),(684,15705333875),(685,129208120270962),(686,15705358563),(687,111834013960417611940257874),(688,132503433461929),(690,76170222490760163394969632),(691,11585037196439035723821),(693,106394622792065170369339424),(694,579425761341856577561457639566),(695,74962256307231708298010739),(696,138555108565047),(698,5030607100018075646784503116882017),(702,1612345298024603689),(705,981870490875019297),(706,63779392602162),(707,3549773284930045095102916887576602),(710,1441214006856851488),(711,916151799441115509039779242039),(712,4026925088),(713,9187316318855106994291),(718,1080966171660525626),(719,1040432126820319264),(720,1121514516997644435),(721,132505111232683),(722,13282196226605859799080),(724,846826250805483333048840445974),(727,108208048306892169431007289),(728,7505108120034717828284770050531426),(729,1121513417552896114),(730,74962034874184199735730190),(731,1116976276444995662),(732,623996742093032377854448730280),(733,1794187),(735,76171182108824789318459479),(738,1053944578527420558),(739,15771943051),(740,132506654916777),(743,96768433021074),(744,1008927826593251472),(746,132502762340498),(750,11812520075),(751,100615448543370),(752,1121496924475826326),(753,11812397191),(754,9187564045425672847533),(756,12147900559),(757,12550799499),(758,8634116675670220660851),(759,127008022921399),(760,1085496714558021798),(761,101167352119462),(762,1135039063399170220),(764,1139543209359646889),(765,1080978823225868431),(767,136905640812658),(768,102815948218510),(769,10335993995),(770,1657386792527724592),(771,1657386792259289136),(774,9335151503315935133873),(781,1080966175620202557),(791,15235178610),(793,53198934853679317580349574),(801,139104933027954),(802,136905641074802),(803,1135041810500321395),(804,8338887703498350567538),(807,127558852821175),(809,1693419987324829752),(811,7932888173449453944978),(817,1135035763589070963),(819,9298280537014675341427),(820,30790016974870),(828,1121523865061097589),(830,9187577554574884929689),(831,544983387359035417),(835,9187564043226247241842),(837,432),(841,424),(844,481935743771099215),(846,14362787926),(847,101167351881842),(848,134705007009907),(850,837755302798901281),(851,1040433780785995891),(852,1135044009322422387),(855,508960090113040416),(856,4243215057748501389391),(857,1441184319908610073),(861,14315123789751604543522),(864,15089887040847405711394),(865,3449143),(867,2810167),(868,3547451),(869,6863013045421294633075),(870,3350799),(876,3514653),(880,14794739135668052885538),(884,3186983),(887,30225285546889652440727562),(888,1135041810500395123),(889,9298280537015010918515),(891,118209782169742),(892,517972787932479526),(893,3187015),(895,109412029908202684592807978),(897,3547447),(900,3416379),(904,1035908187906162790),(906,175925887369248),(909,3547457),(910,53332488618016),(912,136904768463029),(913,13577312602188029493265),(917,1080944184179867760),(921,74053569468954403721560179),(923,1116994974383554617),(925,3514703),(930,3449175),(932,3514711),(935,12987016787981637378080),(936,118209782194321),(939,12323069112615382417487),(940,3514715),(942,702641815480746012),(945,1085494517279613073),(946,1116972981198831736),(947,69823804979436288843079735),(948,1053922586415644778),(950,13577348635934461648913),(952,413),(953,1657452763560927249),(954,3481959),(957,32989308665882),(961,3416427),(962,1121523865665069209),(963,12765628834200420999194),(964,856725237389530740534217719834),(967,3948067152569081397327),(968,436899197002973213),(973,12618117929805699014681),(977,62126433763345),(985,32438814482449),(987,1441182120080048145),(988,3449191),(989,1116993322700849286),(990,463919145969901590),(991,14161199251),(994,7505070978808051422927532427984912),(995,517946946456313882),(997,1080947483117223969),(998,12618009843414642122777),(1001,1441184320109936669),(1002,103371643597288691664085014),(1013,614090803520885369427733446712),(1018,684627416971264024),(1022,106394770402076797124223008),(1024,66527433523256),(1027,7785363769252576936051),(1032,76171514199764863649734771),(1036,517964540790104090),(1042,428),(1054,103375480398456633684475911),(1056,819735405792378934),(1058,837749804301860922),(1060,80273610948686),(1061,96723216208173269390852128),(1064,981864992377716826),(1066,1008886590141939808),(1067,1116992773346951200),(1069,70730536107031019956355210),(1077,420),(1079,138550546104488),(1082,9298244509318174679241),(1084,1121499123901980838),(1087,15101263965),(1088,517946396431958042),(1091,1035948325248360595),(1093,1324114370304999463),(1106,916146359718113035512695078962),(1118,9298122867039265226784),(1127,4169428079254035374094),(1129,139103322112157),(1140,59487983428382150590640564383324520527),(1142,1666451723256750181),(1148,1441218403963764753),(1184,75264524642110517722882162),(1187,986407080079573106),(1193,53332220182560),(1194,14429692051),(1196,196819561537571),(1198,9150621011627119288416),(1199,84672664125494),(1200,53332421509149),(1201,544988887064903712),(1206,32989040082969),(1207,16107659376),(1208,100954604150800158439899150),(1209,981863889644036125),(1210,968354193495605302),(1211,10336018579),(1212,594245071879327059109264850984),(1217,9150593986729276547159),(1219,1400971),(1225,1396182408629731366),(1226,1163291),(1227,132506722082992),(1230,9150670557278186627245),(1232,127005338452103),(1233,1121528814205984944),(1234,138548129701937),(1236,1121523864993988761),(1239,14429667481),(1241,963850593868234838),(1244,819735406127923254),(1246,3514721),(1249,3481935),(1254,138548264124550),(1255,837755852756664378),(1258,76171514199766513923891408),(1264,12654984380961251581974),(1267,1040432131183337622),(1269,284752808613717738307371589657),(1271,1117015865104793657),(1273,12550611091),(1274,75264155680200296123195561),(1277,3758489632),(1278,824241204979908742),(1279,102814740168794),(1285,8302030243598126940214),(1287,11806956639300933353504),(1288,9335174030110500782264),(1294,136905573990457),(1298,8486484121853924925523),(1299,1008908581313396769),(1302,1035930179346415677),(1304,13208413754460270542886),(1305,111829881547431942942285874),(1306,8634112177563386011744),(1313,3481969),(1314,544997684231733304),(1315,1135039063399211180),(1316,113648325319804157141647476),(1319,10537320595),(1324,6774919088359793276237139554197518),(1325,3481963),(1326,1261591),(1328,8597218666330316988586),(1329,111229809129352856005836879),(1332,55616786497414924738887814),(1333,14698127495),(1334,1117021357562339383),(1337,80273879416966),(1338,136349642858551),(1339,13577884602226021564470),(1347,11585073225236054728730),(1350,1116994972370288697),(1351,15503646887),(1353,1035946125889290374),(1354,8633913992795529773222),(1371,14698004619),(1374,136903694032953),(1377,1135035763588194379),(1379,12322888955985366491143),(1380,1504253408134668358),(1381,100953275899619970961244239),(1382,63779392733266),(1385,10335953035),(1387,53330005327897),(1388,15101264077),(1389,1117016417008984216),(1391,66524144861216),(1392,15101296841),(1393,544988887132012576),(1394,1117024661197946937),(1395,119311374540934),(1396,1085468127255666827),(1398,9150666047623862616096),(1399,3288653839),(1402,53330273763357),(1403,12618036865563303231567),(1406,127007620407462),(1407,7505387856700126030729720984199195),(1412,1080990361923018823),(1413,846820506821127387566534443087),(1415,123155772473377),(1418,1261713),(1420,1085494518957400233),(1421,13577348635934797389872),(1426,100949475365906288218857546),(1427,846820508149126327687409426454),(1432,10336018567),(1433,15100256345),(1437,15089945614031377539106),(1439,416),(1440,11812552846),(1441,13208413754460270772294),(1442,11812552719),(1445,13208413748962376736809),(1446,347),(1447,1044962122311319752),(1448,1121530463808970968),(1451,136904298651801),(1452,15101296721),(1454,16174686381),(1455,1121528814205984976),(1456,1228945),(1457,1228939),(1459,124806851911818),(1461,8117522241875204046988),(1464,1139534415280136365),(1468,9335174030110903509197),(1471,1228815),(1474,1053928081825701947),(1475,118207567044679),(1477,12322906976431257542670),(1479,886401642377635721902182555727),(1491,8855486620552029077654),(1493,9187564043226314358984),(1496,132506252288153),(1500,85767141957691),(1504,981868287690743863),(1507,12282183827),(1508,13318999609771288756258),(1510,118761685926041),(1512,487322567697236210098364656279447784841295),(1514,16644530296),(1516,15827824379233628250182),(1518,12349530259),(1523,9298244509318174744777),(1524,1666466566462398514),(1532,123155772538913),(1534,8634112156672665083962),(1535,8634112154473641828406),(1544,1121523315305160857),(1545,12765664862997775466522),(1546,1171591),(1549,96768768565387),(1551,86321931640974),(1552,12618090910408166268998),(1558,62126366629905),(1559,1932094823784333338),(1562,12282175630),(1564,972892429752672403),(1567,856689267750810177992959418397),(1570,1116979029653635192),(1573,1053921485226065969),(1576,8486322025257252274310),(1578,1085463728604979342),(1579,1044962122311000233),(1581,1630431714076123171),(1584,1080963972637270070),(1586,8265118744350733107257),(1597,111829918476942290041921591),(1600,11437499272096421175334),(1603,1040455773099180175),(1606,100615448510550),(1607,824243403734728790),(1610,981868841540862042),(1612,12322888959833724805134),(1614,16174686353),(1617,837768498281513018),(1620,14698094739),(1625,9298244509318241452204),(1628,12282183833),(1630,1040455773099180166),(1631,100616455241875),(1637,1134992874514653275),(1643,9150634525731381903510),(1647,1121520016770400409),(1650,1013422628717961364),(1654,968374534997622918),(1660,56826413423925238221193367),(1668,1135030266030686301),(1669,1135030815786868892),(1677,1062978720112394410),(1678,123159598211216),(1679,12987016787981905813536),(1683,9335174027362191507637),(1684,12765628834750780792858),(1690,1121523315976298665),(1695,9150548930945954291766),(1698,74959009283906837427200087),(1699,623996742093032377855321178280),(1700,828762946549137542),(1701,1008923974476701785),(1702,1117015863091470423),(1703,84122774093878),(1705,12282282131),(1706,131955691233424),(1709,1117015867252736089),(1710,1135035755065368651),(1711,963853889651286094),(1713,1049465171511795922),(1714,8634085150470546735193),(1722,1121514518809747640),(1725,10268844167),(1728,13208386729564038815782),(1734,12282208403),(1735,13208337187767973437478),(1747,9150666051479267508390),(1748,100616790794378),(1749,15100256337),(1750,1135043460975173737),(1753,91819288445062),(1757,8117414168678488023180),(1764,13355924648408021327914),(1768,128103306305670),(1772,124806650757288),(1778,7859263338288086687922),(1782,103367622207080622914215958),(1784,136903225057464),(1791,11437499272096421175318),(1792,1121521114201645228),(1799,98967590600782),(1807,67707889381477186628796509),(1814,1657386792259280913),(1815,112443752355270242096021554),(1816,136904298659993),(1829,6863017558368784269427),(1832,10537345171),(1834,1058442681200550027),(1837,10537279627),(1839,1121530463808970936),(1842,1121530462734844057),(1847,9150593984536695742522),(1848,981870485908709403),(1850,132506252443793),(1858,1121528813870317752),(1859,10884029392041627942946),(1874,9150404814659709632569),(1878,111829881506892948957519927),(1888,9150422813660022513722),(1889,1139547609419407541),(1890,1135043455740551257),(1892,1135024764042879065),(1899,14564253847),(1904,12282110087),(1908,74962256266689966742110352),(1918,8486484144393913065499),(1919,842273747645841542),(1920,8855121769051915493463),(1921,8486466127797655748697),(1937,138548666638393),(1947,138546049196113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2304cae90161 0x3954058460b933a 0x184669a80b08c1f 0x2c2044c0890161) (w 0x27d405846138ec6 0x187e53080b08c2b 0x2c2310cc1b0161 0x279c05843338666)) (q (w 0x18a662b80b08c4b 0x2c22afc55f0161 0xbc058445988b2 0x18ae62a80b0805f) (w 0x2c2316cc510161 0x17c4058463190b6 0x1c603880b08be3 0x2c231ac6570161))) (q (q (w 0x161c058405180a2 0x18e63b380b08b0f 0x2c2032c0650161 0x8d405840a18142) (w 0x2e00580b0846b 0x2c231ec9a10161 0x33c05842898512 0x18fe54a80b0819f)) (q (w 0x2c2100c2010161 0xd405843bb8776 0x8be11780b0806b 0x2c2295c52b0161) (w 0x38c05844b18962 0x96e12d80b081c7 0x2c2264c4c90161 0x147405845938b26)))) (q (q (q (w 0xa2e14580b08a3b 0x2c22b6c56d0161 0x214058425d84ba 0x81610280b0810b) (w 0x10ca016c02d0161 0x10a41ab40b18046 0x394408c884486af 0x132c33b44338812)) (q (w 0x3ab42ad44cb8b5a 0x2a419d45518aa2 0xcee2e281708153 0x2e2c1cb807b0362) (w 0x254448688e7102a 0x16b62668ad88ab7 0x5ca320c45d0911 0x1c4c1a982470bc6))) (q (q (w 0x22dc0b288ba8c97 0x91c12141659162 0x1c0c64089fb0362 0x166427346518d16) (w 0x16442348605064e 0x49c3ec446987ae 0x2c434e840d1d82 0x22c40b28771148a)) (q (w 0x1cdc45f88bb116e 0xc9421e41658566 0xcfc3da824f0496 0x93e170877115be) (w 0x10f660a87710c95 0x3cc6548b61086d 0x29ca21bc4090fd6 0x87c27345998182))))) (q (q (q (q (w 0x4dc728859889cf 0x61c1da80ab0812 0x192e1918590826f 0x247447381af1279) (w 0x1dc43af87971296 0x10da32ac6810b7a 0x61c24c83b504b2 0x195417080b10566)) (q (w 0x1a044a88681123a 0x23c4aa8026886f 0xb841598651097e 0x1a2c38187710e26) (w 0xcfc2968241097f 0x10dc2fb88e7127a 0x247434088c105c2 0x96409b46558d02))) (q (q (w 0x195e32a84370566 0x215432ece51161d 0x235a330c4090156 0x19842978d4b0f7a) (w 0x2c401182b304b2 0x10dc32a86571226 0x14be3408950886f 0x178c4e74437886e)) (q (w 0x19563ec8b61162a 0x1fbc12780950ca1 0x195443689311b5a 0xcfc12382510a5a) (w 0x1a044a582e115be 0x7ee10b81fa8caf 0x3f4259809301ad 0x35e1b186550127)))) (q (q (q (w 0x24f41e4809304a5 0x35c192886d1262 0xc8c296821906c6 0xb8456f833f048e) (w 0x96432b85f70c16 0x24e34084370566 0xe8206bc4090e55 0x26448640fd9086)) (q (w 0x15e407680ef11ce 0x163c6ff8c810322 0x1cec345870301fa 0x21ac18288250eb2) (w 0x163c2bb88008323 0x23b407e81911902 0x1a2c4358703060a 0x5f43f240fd927a))) (q (q (w 0x64608880ab0616 0x8c34680fd0481 0x24c34082e10162 0x3f65bf88ce8127) (w 0x358a049c0930a5d 0x85e33d867717d2 0x1f640d8853d0585 0x27ec12382510486)) (q (w 0x188a129c68b0e06 0x85a185c5690ac6 0x2543ec43638982 0x94e4fd825304a2) (w 0x7cc30285d700b1 0x4ac3e38881068e 0x37fc070816f02e6 0x181202cc70307de)))))) (q (q (q (q (q (w 0xf5c134831103f6 0x1641a282dd05b6 0x9b436483ef0b7a 0x1464ca805080b3) (w 0x19e20fdc4b9042d 0x10842bf85850b2a 0x384245848706da 0x1ee43458703058a)) (q (w 0x1a04460426990d6 0x94404a87ee868f 0x11a41d0c9fb0ca2 0xff43578d1f089a) (w 0x247449e894b11ce 0x1e5c36483050616 0x1dc4345886b0ebe 0xd1c13686810b7a))) (q (q (w 0x9a626082688793 0x10243ec89cf1629 0x22c451381630312 0x273404a8c1e82c7) (w 0x626204823f1072 0xed221bc0f30181 0x11a60c081870312 0x5bc0b88437031d)) (q (w 0x11a448e4437962a 0xf2434082b304b2 0xb7c71887fa8793 0x12ce129846985b2) (w 0x14be1e480931176 0x14f616f8e311029 0x252c1d0856985b2 0xf2434080930a5e)))) (q (q (q (w 0xe420487ca8743 0x9641ca841300b2 0xabc64a40598566 0x2c5452e816f0382) (w 0x1f1c0958e711dfa 0x20943a480b10a5a 0xc2c34680590a5f 0x1a2c4358797060a)) (q (w 0x9641a3826d0ee2 0x1a0404982b30742 0x5202cc2410792 0x252c486828d0312) (w 0x564368931123a 0x3ea0c4cb5d0401 0x20543a582df01d6 0xbf41b140fb86c2))) (q (q (w 0xc9c0d986c08403 0xb7c4b686b31902 0x1c0c3b887130a0a 0x21ac182830b0d16) (w 0x8042b241b384da 0x24340d988150156 0xc14436891d127a 0x806136886b11ce)) (q (w 0xbf62048e510e21 0x1a343408201068d 0xacc02c81890126 0xed416f829a8313) (w 0x1a2c38181370cc2 0x9640c480b10566 0x62612080590566 0x25b2100cad71029))))) (q (q (q (q (w 0xe8640a829b8a5a 0x12f429683850f8d 0x24c1a3868108fe 0x16612080590312) (w 0x24e08c89550331 0x1f840c4c25113f5 0x24e08480928793 0x91c12886550a59)) (q (w 0x1cdc1294505867e 0x5722bbc8bb0566 0xc9c19281d30316 0x1c0c19f89fb1902) (w 0x21ac182830b0d16 0x21a419c415d84da 0xb8416e82db07ae 0x1b24182830b02ba))) (q (q (w 0x1dc4345886b0e26 0x27846f641d384da 0x16f40e985768673 0x6622bcc0590ae6) (w 0x38452e80e50276 0x46413682e10cd2 0x29740728c448277 0x8427f457f81c2)) (q (w 0x15fc03582c50356 0x10a475685550ed6 0x1a3409d88691216 0x1c0c05885730b7a) (w 0x9b443583050d16 0x1dec340852c8043 0xb843348a5d0256 0x11844a8413b84da)))) (q (q (q (w 0x15e402c80210276 0x30c0a84021868e 0x7045b08b15021e 0x10244e7413b8046) (w 0x39444e641ab935e 0x74a230c1190812 0xd1c02c85bd0ae6 0x31144bb876483a7)) (q (w 0xe0a27fc1190812 0x32742368b150112 0x46409b8661031e 0x8402c81d30452) (w 0x243407583388aab 0x3941cf43398a2e 0x46407080eb02de 0xacc1e78338873f))) (q (q (w 0xce621f868d12a2 0x15e641c817d0fdd 0xd422bfc973104d 0xa820abc71b02ae) (w 0x2b6c73a86130a0e 0xd4601181c10276 0xce41a880ab0af1 0x74c05883470d02)) (q (w 0x8402c82b30aaa 0x1b1c16140218482 0xd9c265867a83a7 0x1aa464e841c8673) (w 0x24721a8cb5f1346 0x7244a540fb81f6 0xc2c1eb886d123a 0x239c0ae86c9060a))))))) (q (q (q (q (q (q (w 0x9b43b8868b10d6 0x1642b985bd1182 0x107634080210cb2 0x2c52265c12b0ef5) (w 0x5611f8015006a 0x8fe0958a5d06ad 0x1a0420e801502c5 0x183c14240158d1a)) (q (w 0x1404408822f090e 0x91c07b87ee845f 0x20541ed80a105be 0x8bc24784c1062e) (w 0x91c27640a1923a 0x11844d187a70a5a 0x69407d85cb0aa2 0xacc48680a10d3a))) (q (q (w 0x1a3400a834704da 0x28602c80210d02 0x63c58787211b75 0x96c35485d107ba) (w 0x174c5af835108da 0x28401181a50b96 0x16400a85a70d02 0xbec23240f78042)) (q (w 0x3ee1b38e851822 0x191c333811f1cbd 0x63c5878d1d02d2 0x1aa412f822b08ba) (w 0x169c11685e50462 0x3dc0d480a1002a 0x5634080590042 0x1a04234850513f5)))) (q (q (q (w 0x28645d8021002a 0x15cc050856902b9 0x8400a868100b2 0xda437985488143) (w 0x16405080f78b4e 0x28601080150d02 0x79420f85ad0ff5 0x47e20983950d52)) (q (w 0x328c61c8543099d 0x13342a68e3105f6 0x1334608817d0fb2 0x47e08f86a5103e) (w 0xe7c0ea812b00d5 0x35542158ad9099a 0x104c1ca86a9083e 0x17ec0b841698162))) (q (q (w 0x13340958ad90a9a 0x14b409d8d0b0ef6 0x47c13682b302d2 0x5434686810142) (w 0x5407b80590042 0x90402c80210d02 0x641ae869c802b 0x5445c82b31156)) (q (w 0x24d200cc1651162 0x24fc4a188df035e 0x1dc43cb875f122a 0x13242b5869c8043) (w 0x2860ee893a80b3 0x2d4125832507e1 0x27ec19f818b036a 0x1a2c3818c811bfe))))) (q (q (q (q (w 0x21ac182826d0616 0x2d63b887130b1a 0x242c25683710531 0xd3405a865f05be) (w 0x1d7c1f0874f07fa 0x189c225830b0ee2 0x9b443583050c46 0x154c59f8783078e)) (q (w 0x11c207bc2b30142 0x25e207bc0f70406 0x2d2c31d8529043a 0x3dc4a4829d11c2) (w 0x1dc43af8059078e 0x112c59f87830f72 0x2842a986230c4e 0x9b443583050566))) (q (q (w 0x3de1a680b480b3 0x1644f7891711ae 0x8405085530c4e 0x1e0c43583050566) (w 0x1da2010c26d167e 0x20c408c84091ca2 0x24140d9828d101a 0x217449f88df126a)) (q (w 0xc14136830b122a 0x10b44a9405990d6 0xf4146848f1046 0xc2c452884711aa) (w 0x1eba08fc86b060a 0x1a7471784970612 0xf1c05a803d05b6 0x1d3c68f834d091e)))) (q (q (q (w 0x10842258637023e 0xacc2a986270c46 0x2cfc3c187710ebe 0x21ac182826d0616) (w 0x13d41e6411f8cb2 0x347c59d85410532 0x72448182db07fa 0x21640ae825711ba)) (q (w 0xc2c3b8875f023e 0x1964435830504da 0x2dc49b411f80b2 0x2cfc3c187b910c2) (w 0x21ac182826d0616 0x2d4632803c816f 0xd3434e84210c6e 0x28d451986270c46))) (q (q (w 0x47c48988d711fa 0x8432c8059016e 0x21ac18282b30d06 0x9b400a8b3f0f06) (w 0x5040bb40218032 0x540d640598256 0x123c50e80b4823f 0x1dc43af874f069a)) (q (w 0x18dc3138b3f0f06 0x21ac18285530c46 0x251449e88e704da 0x54010811f1296) (w 0x66010891d0032 0x1ec04a827f0a89 0x209439d88a500a2 0x9b4011886b060a)))))) (q (q (q (q (q (w 0x1a0c02c84368043 0x5400c81630042 0x8634188c08033 0x3da08fc4eb126d) (w 0x2cfc3c188e70ae2 0x21ac18285530c4e 0x32a44e640f784da 0x2d20b2cb310b76)) (q (w 0x239c40a834d05be 0x154c3138b3f0f06 0x594136886b060a 0x1a0c02c8945127a) (w 0x1a0c4a58021002a 0x17f432586a28043 0x11c69483e909e6 0x10bc31b81f90096))) (q (q (w 0x1cec31386230896 0x21ac18288250eb2 0x17642ed85d70dfe 0x2cfc3c183b30b86) (w 0xfa422483f282cb 0x12c0238d2909d2 0x59413386ef0d82 0x1bfc1d985c30bb6)) (q (w 0x20943ac873b1156 0x22cc4218b3f0f06 0x22bc45c8bfd116e 0x1c4c45d858d0042) (w 0x11e46080150ee2 0x11f201ec4b90079 0xcfc1138c4b0646 0x1c4c1598a6d1096)))) (q (q (q (w 0x89a025c0150ee2 0x12e410b81cd05b2 0xe341524165802a 0x123c22780e90a92) (w 0x1ac407580ed01de 0xdd4157842918f6 0x12c32c81650d3a 0x217446f8935120a)) (q (w 0x1d643a4873b0566 0x9b41858531104a 0x12e00a886b060a 0x6d41c8834d06f9) (w 0xc745a18a45016a 0x1bec3d68e2f05c2 0x1e0c3dc86bb0dc2 0x1c4c2c6830b167e))) (q (q (w 0xc142a986270ee2 0xc9c192826d10d6 0x213c37f884681d3 0xf8c3e340ef831a) (w 0x1b243b8871307ca 0x22920b2c26d0d16 0x3a42358a3311d2 0xacc05080ef02ca)) (q (w 0x1e0c43583050f72 0x3a61368015167e 0xb645e085950cf9 0xd341ba80b50af6) (w 0xf434e88a51466 0x189c31184210c6e 0xc143dc82b30aa6 0x9b459f878310d6))))) (q (q (q (q (w 0x28942798698807b 0x202c34e84cd0a92 0x240c16c82df03f6 0x3a401e815d11ba) (w 0x21ac18282b30096 0x64010804704da 0x6d4071404b802a 0xf944c9834d1bfe)) (q (w 0x47c10e8b4b05c2 0x24fc14e88e1016e 0x1dc4389804b126e 0x21ac3dc868b0e06) (w 0x9b400a8b3f0f06 0x3dc050404b808e 0xf449e40a18566 0x844a280190142))) (q (q (w 0x252c02380150096 0xaec10640198096 0x120c45583751466 0x5445b88b9115e) (w 0x296420087c48043 0x14403d80950a8a 0x84136803d914a 0x1cec159868307aa)) (q (w 0x544358305104a 0x11e00c80b10046 0x16452e404b9182 0x24d446787e68143) (w 0x233c3f740b591be 0x305401c893d11ce 0x1640288b1500f6 0x2c4023804b0b76)))) (q (q (q (w 0xf41ea40398032 0x2c4025826d0072 0x1cec15980190046 0x544358305104a) (w 0xe61b682988033 0x22ac2ce8b870531 0x156431c8001054e 0x22c400c80151172)) (q (w 0x140c59d84c6807b 0xf0c15388ab0b3a 0xb6c16f87fb0672 0xf434e825305b2) (w 0x642b982b31162 0x196445d88b31086 0x22ec2bb84b30aee 0xca427f8836807b))) (q (q (w 0x574170816514ea 0x130401440478ae6 0x122a014c7ff024e 0x72424783d70072) (w 0xb843af83fd0e9e 0x201409387e08073 0xa462d8e2d0072 0x1a2c36487710f2e)) (q (w 0x9b41858b3f0f06 0xb7c16c886b060a 0x2f32014c59502ba 0x1cc407806d0982) (w 0xacc31c809f0052 0x57416f82d90ab2 0x89446b40298ae6 0x1d3c5b087e08073)))))))) (q (q (q (q (q (q (q (w 0x2d8413f404b9c5a 0xe4025891712a6 0x19d433b8595091e 0x31ec1ab863701c2) (w 0x434180290d3a 0x1dc43cb875f0566 0x21ac182826d0616 0x15cc0ae82d9002a)) (q (w 0xa600c803d008e 0x1f3a01cce3101e9 0x165440787ff1c5a 0x38433a8e6516c2) (w 0x1a7463d83570c6e 0x11c01480010072 0x9b40ae82d905be 0x21ac3cb8305007a))) (q (q (w 0x642b982b30ee2 0x11407680048053 0x123c5c58477107a 0x5542a5854907de) (w 0x10a460984e309e6 0x1a0c45588af0766 0x2c442188b902c6 0x20943ac87490e76)) (q (w 0x19740c74005802a 0x214201cc0950182 0x9c42bf8c95149e 0xb843b2403d8162) (w 0x5bc52e80f30cd2 0x17041ad404584da 0x1ac609804f01da 0x3ab441287591102)))) (q (q (q (w 0xc140588429028a 0x1140f4404b90d6 0xf4025812b14ba 0x9b434587030566) (w 0x411f804a808b 0x23404a8683008a 0x141368051182a 0xa405880190ae6)) (q (w 0x2692025c8c10053 0x239c40a81c9024e 0x1dc4436804f923a 0x252c0ae82df05c2) (w 0x13ec41c406d8ae6 0x72423084971676 0x239c40a874f1a3e 0x21b404fc75f123a))) (q (q (w 0xc14136830b0ee2 0xb7c16d82e110d6 0x1b434e894b02ba 0xa400c85730566) (w 0x15a4023406d8096 0x15cc025806d02ba 0x142036c0290032 0x3060b180b78072)) (q (w 0x6c433180a10589 0x12c1368051190e 0x542ac868b0e06 0x1b401180290032) (w 0x2304014c5390033 0x38410485c48097 0x2d8458a809500db 0xf2c22984d48143))))) (q (q (q (q (w 0x35e08c80d681c7 0x2742ee80e10411 0x10f438182470e56 0x25243458adf09ca) (w 0x3a603982b315ca 0x93a06bc07301ad 0x644a889311b5a 0x3b6025894b10da)) (q (w 0x80c34e40ef8052 0xcfc296891d0126 0x3bc074857112a2 0x5c2074c0290566) (w 0x1b601c817300da 0x3a434587030ae2 0x1b2074c0150052 0x2694100406d802a))) (q (q (w 0x5fc2918461010e 0xa4473894b0032 0x2c940bf8ac281df 0x252c47380ef0d3a) (w 0x1cec00c82b3127a 0x3be00a8029104a 0x21b402780870535 0xb6c161404f8ee2)) (q (w 0x1a7424d809f0092 0x25412181b1009e 0x347c12382510fde 0x239c35783fd0392) (w 0x20943af87030e76 0x24c44a587710d16 0xa402582b310da 0x3bc2b980e90cb2)))) (q (q (q (w 0x20e2024c029123a 0x61c0c083b508c2 0x1260148049123a 0x222a027c0a70ec9) (w 0x1aec1cb879b0dd2 0x24c2c688150d3a 0x21b4498846112a2 0xc94193852d1296)) (q (w 0xcfc38987030e92 0x15cc3b8868b104a 0xa4159857101da 0xb6466f404b8096) (w 0x1334230852d067e 0xb7c0c487ee8127 0xa6c4a58815072a 0xa40248093102a))) (q (q (w 0x16cc140404b8096 0xf741a4804e813f 0x234c08c841905fa 0x20c2027c4090a32) (w 0x1f6a053c7e702fa 0x20ba074c7e50f1e 0x3a40be88230f1e 0xa942a540e98162)) (q (w 0x7040948ee881db 0x1c0c05040ef8046 0x15e2050c0150d16 0x15c405080f388c2) (w 0x205207bc0290096 0x28408fc7ef0306 0xa4025857101ee 0x1fa406b850881ef)))))) (q (q (q (q (q (w 0x133404f40d78f96 0x28416c82df102a 0xa407b80490032 0x126079811e8033) (w 0x66014804b0032 0x13ec1f584050e39 0x1f6440f88f90d82 0x264c09381ab04ce)) (q (w 0x39bc76084a3094e 0x86431f80c90362 0xcfc3898703048e 0x15c3b8868b15be) (w 0x22cc42180150032 0x22c41598737117e 0x103c177402982c6 0x34a2025c12d0442))) (q (q (w 0xfa409783fb09fa 0x22ac34183b7115e 0x10c1078b4100f6 0x12c3fd80e707ea) (w 0x93419886bb0336 0x99c0708b610fb2 0x6c415f82c304de 0x1d6412382190c7e)) (q (w 0x2b7c19f87030e76 0x15c3458825000a 0x22e445988430032 0xacc39b88bf002a) (w 0x91c31f40058052 0x264c56f80298362 0x1fc0ed4043802a 0x250c434893b0aa6)))) (q (q (q (w 0x17dc0b283270086 0x1ee4345870300ae 0xc141858b3f0f06 0x54002826d10d6) (w 0x2dc021c0470032 0x10c002404b800a 0x29c1f788d28087 0x15cc2a988a50466)) (q (w 0x25401e8ead008a 0xc1403d8c15011a 0x21ac02887030e76 0x8c136868b104a) (w 0x12c02186830162 0x3b2002c015000a 0x2ec405380e907de 0xacc09d81a70afe))) (q (q (w 0xf600c8683002a 0x1fea002c0050a71 0x146421f8e7503ca 0x5e40be84848087) (w 0xcc2021c043103e 0x73c15f81d104ce 0x86431f850f0362 0xacc19f89fb048e)) (q (w 0x22cc4218057002a 0x11634587030032 0x10cc3fd82df0a72 0x1f3434e404b82a6) (w 0x1d24651836d0552 0x20943088589048e 0x14e43fd855915ae 0xacc02585a70866))))) (q (q (q (q (w 0x22c40028057002a 0x2f242d2404b8032 0x8346c081d10726 0x18fc28781b1039e) (w 0x27ec197832d048e 0x196402b85f7067e 0x22dc45c88b31086 0x5429c886b0f72)) (q (w 0x27e1598019000a 0x2ac2c882490fb1 0xb7c03f87fb065e 0xc1429c8bfd013e) (w 0x5445b886b0f72 0x210c00286590bee 0x12c40f80191166 0x328c3268b508143))) (q (q (w 0x156415c8611091e 0x12c05085390d06 0x1400c8057002a 0x254c18089fa8097) (w 0x39e2b3807e8143 0x54640802913f5 0x64345870300ae 0x1a743ab862c8053)) (q (w 0xd8c204820f07fe 0x20c43f3811911be 0xf5c4068af50156 0x541598915126a) (w 0x1cec34586c900ae 0xc14136830b104a 0xb6400c800510d6 0x9cc07340ed85be)))) (q (q (q (w 0x1ee434586c90aa6 0x9b41858b3f0f06 0x39e16e886b060a 0x3bf207bc11905f9) (w 0x3dc5168a870d06 0x19642fb80e71016 0x64002868b0d92 0x147a08fc02905be)) (q (w 0x1fcc37c82c504d2 0x47c0c5814510b2 0xa416c82df01da 0x1a2c38182b304da) (w 0x14025886b060a 0xb6472f40ed8a72 0x11940d8864d1902 0x15c2ac86110b16))) (q (q (w 0x3b429c81298b4e 0x12c3458703002a 0x1f32025c0050032 0x22c43fd80eb03a6) (w 0x1c045ec880281d7 0x1a74075812913d6 0x115469385e7062e 0xe7416c82fb0d06)) (q (w 0x19345a88e5f091e 0x18a40d8836d08ca 0xacc2ac858b0b12 0x142d38057002a) (w 0x27c02240eb8032 0x1644197881e808b 0x12143fd8249087e 0x22dc02282df00fe))))))) (q (q (q (q (q (q (w 0x5442188b317fa 0x12c32c80190bee 0x1443583050f72 0x2842014c029008b) (w 0x10fc5c2407f8972 0x1b241eb880d0b22 0xc14136830b0d16 0xb1204fc2df10d6)) (q (w 0x51442c86f908e6 0x1a7404f811f0316 0x12c00c82b300fe 0x21ac182868b0e06) (w 0x114136802905b2 0xa629c8015000a 0x2de416880fb0745 0xacc02580290b4e))) (q (q (w 0xa6002801900ae 0x2dc014404582c6 0xc8c3064045808a 0xf40ab863f0a32) (w 0x1c0c02b8c810362 0x9b41de86370d16 0x11434180b10086 0x12e00a80290032)) (q (w 0x1ec46983ef0a89 0x5415a803d114a 0x6c40f988250e76 0x1b241888a5d058a) (w 0x12c1a287c70256 0x21ac182804304da 0x6402280230d06 0x14e4014868b0e06)))) (q (q (q (w 0x4b40e38ae6807b 0x1564075858b0b12 0x169c0148023002a 0x14e400c8005007a) (w 0x239a014c8c1000b 0x247449e8951097e 0x17dc01481650a5a 0x24f201ec0050032)) (q (w 0x76a021c86d01ce 0x2cfc3c1815d10da 0x21ac182826d0616 0xa44a280438086) (w 0x5400280190bee 0xf6060803d0cb2 0x1a72021c6590085 0x254428b84250cfe))) (q (q (w 0x6415981650a5a 0x2514021826d000a 0x5400285f70052 0x522021c019007a) (w 0x64010847f08ea 0xc1402180b10046 0xc32010c03d10d6 0x1ac6ff842305c2)) (q (w 0x198c02c816f01c2 0x54002868b0e06 0x14ba022c0210086 0xf400c847f097a) (w 0x140218051011a 0xe3a010c0450042 0xfe201ec1fd0b46 0x29244008ae301c6))))) (q (q (q (q (w 0x14b419284611d8a 0x254417083e5064e 0xacc436891d127a 0x143b887b50e26) (w 0x1edc3f740438052 0x3b2425280870d82 0xfbc38e895309ee 0x91c230803d102a)) (q (w 0x27ec193852d064a 0x1dc438982b3069e 0x2474498886d0052 0x84021817f121a) (w 0xfe2021c0050032 0xe142c887910436 0x118429688391996 0x243402182df102a))) (q (q (w 0x1b5c4368931123a 0x5fc01480050ee2 0x156c34e40438042 0x11840bf842507de) (w 0xf94123852d0442 0x8415989510a9e 0x1a2c38187710e26 0x144a288250e76)) (q (w 0x8600c8043002a 0x8425e80930741 0x8602180050032 0x2ac0ad404382c6) (w 0x11603682e114ea 0xc418a81f30c59 0x5cc1a2812b0b8a 0xacc01c806d02e2)))) (q (q (q (w 0x5434586c90e06 0x882018c0430042 0x124021c41b193a 0x146074857e8097) (w 0x14010804b0061 0x59c40040218032 0xc942308ec515c6 0xf942a783270a5a)) (q (w 0x21b448e895105c2 0x842b985f70566 0x1400c87710e26 0xfbc2ad40318052) (w 0x14b434e843f08ce 0x1c0c4a883e50152 0x2514412873b0d16 0x2f9c15987710e26))) (q (q (w 0xc40bf8015000a 0x8401480470032 0x12c02280188063 0x6434580310e06) (w 0x26a40d24031800a 0x57416c82df102a 0x169c2b980050052 0x8400c80150ab2)) (q (w 0x3b22014c0c10062 0x91c05080d508c2 0xcfc4fd852d123a 0xa401880210032) (w 0x48c4374045800a 0x17fc15083db16ba 0x3a1472f88750c8a 0x1400a804505b2)))))) (q (q (q (q (q (w 0xa401080190062 0x46409b8660808b 0x8c12e818f161e 0x141598029008a) (w 0xa601880190042 0x27ec26682df1029 0x2f9c3208030808b 0x5400280210052)) (q (w 0x1141bc40478032 0x1a1c65982ad048e 0x5400280470886 0x6401080310b4e) (w 0x250420a40458052 0x8c24489d508ba 0x169c0148be7008a 0x8400280150062))) (q (q (w 0x2bfc60940058032 0x21ac18288250eb2 0x562148b3f0f06 0x81c22282f309ad) (w 0x2a3c2c985110486 0x1f6454681888033 0x273c35240219176 0x215472d88288053)) (q (w 0x86c29f4031831e 0x1f4c27c813112c2 0x26f436c832915ea 0x1163b88713104a) (w 0x21a44858c45106e 0x11e04d8091125a 0x12e547848107bd 0x12ac3eb81270ff1)))) (q (q (q (w 0x10443b880f1081a 0x15e00288a3114e 0x123c1b6811d0109 0x1ec243848d00e6) (w 0xa7c2b788070d96 0x166111810b151e 0x9fc5228d7b0165 0x127424c88dd002e)) (q (w 0x16422f88e5010a 0x139c2c8406b80ae 0x2d843f682510116 0x356c248849701f2) (w 0x1ac1fe86af12c6 0x1dc43af8797096a 0x16f402b805908be 0x14cc60a852080d7))) (q (q (w 0x15640178017000e 0xbb46bd880e80db 0x1cac4b1843d04fe 0x252403980710b8e) (w 0x16422f806d00d6 0x1a04454405780ae 0x35d2035c00500b3 0xa4c4fd842105b2)) (q (w 0x7dc35987ad1676 0x16c41c684ad07d6 0x20fc32c8bff078e 0x228400f88a31136) (w 0x1dc4389844d08d6 0x1e0c4358305111e 0xe02036c005167e 0xa64269801b0722))))) (q (q (q (q (w 0x1b42b980011716 0x209438e873b1152 0x224c44d805701e2 0x14630806b1142) (w 0x14454401b88d6 0x227c3c782bc80db 0xddc09a808080e3 0xa645c587890d9a)) (q (w 0x4341850304a2 0x1c42b983d1098e 0x1e5c39d87591152 0x1dc407888250e3a) (w 0x1564450801b08be 0x228c4498c6100d6 0x14447883f1136 0xe2a00dc0570cb2))) (q (q (w 0x254c247848b05c6 0x1a042c98ba70216 0x6c085820500ae 0xdb408e88e680d7) (w 0x1ec243848d091e 0x1ac5478019100e 0x42c10280570d02 0x663408f370036)) (q (w 0x9c07c8b610fdd 0x239c013c93d102a 0x1ae3b8875f09a2 0x254c03584b11d91) (w 0x1a0400c845f1e6e 0x1f6a00cc01b00ae 0x82c1f587511592 0x9ac19482511676)))) (q (q (q (w 0x27ec106838d0ac6 0xe2c5668585067e 0x122c31b82d906da 0x11340a286730cf6) (w 0x1c7439d8305091e 0x1084412886b12a6 0x18d2038c10b1526 0x1fe0858887059e)) (q (w 0x1bdc04a827f00e1 0x6c403f81430196 0x164c5498ba7100e 0x42c102801900ae) (w 0x19c424340718036 0x2a3c2f7864f0902 0x15c00d810b00e2 0x392a038c0190ab2))) (q (q (w 0xbe407c85e1017e 0x357c4738ec30103 0x2d82042c953091e 0x15f40cd408781f2) (w 0x37405d830913f6 0xdfc3ff83f90d66 0x4e47078211010e 0x9fc20384031e6e)) (q (w 0x236446e8553010a 0x164c45588df108e 0x1c4c2ac801b005e 0x117c43587b90ee2) (w 0x21602b801900e2 0x124c3c786831005 0xbc09c80811aca 0x123c1fe845f0ab2))))))))) (q (q (q (q (q (q (q (q (w 0xff435784d100d6 0xbc3b8875f010a 0x642ac807108be 0x50a00cc01b00ae) (w 0x42c3658a8f00fe 0x81c5a04057840a 0x91c16c82c1011a 0x1fe340894a80e3)) (q (w 0x38407c815f0f79 0x24fc37c81b10d96 0x238449b8b0900fe 0x64039805708be) (w 0x171c2ac40818036 0x2a3c353802f0e56 0x6403980570102 0x221c28e40198036))) (q (q (w 0x6e00288991226 0xa7c16c80950791 0x21ac3dc801b0bde 0x42c02b82891236) (w 0x194a00dc0051132 0x21c6a6880505da 0x246c163895d0fc2 0x157c34184de8103)) (q (w 0x15bc2e3891d16ce 0x226404080ff151e 0x1ed43cb88d7000a 0x117c43583050ee2) (w 0x21600c89170036 0x2472045c6811239 0x38415788fd0d06 0xdd437c81b10d96)))) (q (q (q (w 0x20943a488d71226 0x24e48a80051132 0x22c0498559005d 0x6c22f80850512) (w 0x1400c8899122e 0x6e29c806c8033 0x305408640858032 0x251c79b84788117)) (q (w 0x64042810b0a72 0x2740458cec8127 0x14e479b871d1a12 0x21410a810b0126) (w 0x2344fe408b8032 0xeec049c29f182a 0x64042810b0116 0xb5c13d82448117))) (q (q (w 0x14cc0838c150582 0x21400b80070012 0x1abc059409f8032 0x321a050c9fb15da) (w 0x2a3c14f86250c5e 0x177412380a08153 0x41c07c87bb1a9a 0x27c54783bb0152)) (q (w 0x64042808b08be 0x30541798244813f 0x28638882c10a66 0x14e422f8f3700d5) (w 0x1ae00c808b010a 0x7fc700862f03d5 0x32f4318808d0a22 0xeec1208093020e))))) (q (q (q (q (w 0x21404f806b151e 0x252a035c0190116 0x1ae03580190a72 0x49c41484411009) (w 0x2043f0845f0ea2 0x290c38d87b5058e 0x246c349868b0ee2 0x235c45880051132)) (q (w 0x6429c891c8103 0x10e4454401980d6 0x1dc42cb879714ee 0x228c00f889f114e) (w 0x27ea035c019000a 0x15a042c59105d6 0x2e3c473408b910e 0x25144a886930eea))) (q (q (w 0x117c3468683127a 0x1f4204fc06b0116 0x844fd835904a2 0x363416c8cb901ea) (w 0x2d840a180cd0196 0x64102810b1526 0x27c345871b00d6 0x22dc3b687d88043)) (q (w 0x212054c8bf1156 0x1dd42cb89591486 0x2b400940858d26 0x740d880990b8e) (w 0xdd415786b11462 0x21412887db0fbe 0x1d244e185bd056e 0x165c4ac88250eb2)))) (q (q (q (w 0x34200ec6930eea 0x87c20583b906f6 0x181c00a8b43078a 0x154c18e8b1b0b22) (w 0x237c46a825111f2 0x290c59f80050fb6 0x2564345871b14b6 0x5634987750b2e)) (q (w 0x7400a8b8f14c5 0x1a4c3ba8a430b2e 0x239407e87ec802b 0x202a00acb61002a) (w 0x16441768a2d01ee 0x24ec3f2825113f6 0x290c5b080a9002a 0x16dc3ea40158d26))) (q (q (w 0x3c0c593401d91aa 0x136400e8375088e 0x5407080f9010b 0xc14010845f11da) (w 0x27c412886b0e92 0x3054395401580d6 0x8603985dd0486 0x91c4fd82d905a9)) (q (w 0x3c043de40998042 0x6c404c80e101f2 0x2c24346893f0df2 0x2384035808b08be) (w 0x27e00a8949126e 0x38404c85331b65 0x241c02b845f055e 0x24dc4128749013e)))))) (q (q (q (q (q (w 0x1ac00a807311c2 0x151c00086a8802b 0x21ac18284b90b62 0x428588a88003) (w 0x14045868d17fe 0x626e8019002a 0x6dc10f82e51d0d 0x2b1c27089fb0b22)) (q (w 0x1fec3ec82510802 0x166c0318785162a 0x6c42bd83af0b2a 0xdd4346820d17fa) (w 0x210c459888f1156 0x1dd44e18a43000a 0x2ffc2d740638d26 0x20741ba868d0fa6))) (q (q (w 0x1413c801f1126 0x1a2c38d86930eea 0x53434189cc80d7 0x2d8458a81070202) (w 0x32e41b281d4813f 0x50420c8ae10a96 0x26942c840a98a1a 0x2a434180ad8a5a)) (q (w 0x64031806b013e 0x600a800108be 0x41c080814d0e21 0x1642031cb61162a) (w 0x2a4035c251145a 0x444f80630fca 0x1f5a000c019000a 0x164445482510872)))) (q (q (q (w 0x9e400f881d0652 0x2122031c005111e 0xd204fc851055e 0x14c31982550272) (w 0x404085845f013e 0x25404380e1020e 0x20943a48b61162a 0x199a05bc0150b26)) (q (w 0x440828ba716e2 0x12e402b810b0b42 0x2af44fd40bb8b26 0x1ac41288e2d091e) (w 0x1e5c45588af0fb2 0x38407e40c18ee2 0x356083829481a3 0x27c42480d10025))) (q (q (w 0x1e8a009cd8d0232 0x1f4a068c7db1772 0x1f44194813109e2 0x1ccc33a40dd8fbe) (w 0x27ec03d859505b2 0x37412888cf1c5a 0x3443b887970e26 0x30b43ef40e38182)) (q (w 0x38c07082af104e 0x30406a801301a2 0x18c05b80bb08be 0x6400a88250e92) (w 0x1ac06e40638002 0x15c0858d8d16c2 0x1c6c45b8005113e 0xec4257406b8d16))))) (q (q (q (q (w 0x1acc24a849f0b22 0x202c516847709d2 0x21c1ca80e10256 0x1444f8b61162a) (w 0x237448f8859116e 0x1d643a4868b0e36 0xdbc14c40b7904a 0x10043408067126a)) (q (w 0x2dc3f2893d04a2 0x1964035845f144a 0x240c46e8859116e 0x5400c800100c6) (w 0xabc55b89068003 0x1be40d8809901c2 0x1fc584808d127e 0x35422f87490e56))) (q (q (w 0x238449b8057104a 0x1400088a300e6 0x41c0a687ba8003 0x5fa00acb61162a) (w 0x13cc61740638002 0xfdc41283b30262 0x90444b88a1103a 0x1444782791126)) (q (w 0x19e03180010032 0x464035c2b70f75 0xd2c38a407f9b1a 0x54402d85390a5a) (w 0x2d8458a80950202 0x26603f868b0e36 0x1fc04c85390159 0x26603380630002)))) (q (q (q (w 0x13a43bd81f50171 0xecc098815905ce 0x252449f871503b2 0x249445d88e1120e) (w 0x26430d883309ca 0x1a2c38d800500fe 0x19c12088250eb2 0x6a033c00100c6)) (q (w 0xdc4e6401b8002 0xa840e6839b074a 0x36c1918ce505a2 0x355416c82f9067e) (w 0xe5408c84130582 0x8f201bc0191b1a 0x16c68580a303c6 0x23458a808700a6))) (q (q (w 0x16c056894a80b7 0x91c16c869f0582 0x14e42968591067e 0x9042ae81cb006e) (w 0x6c03180010032 0x1e3c22f400180ce 0x33b442888490e22 0x104c1f782b70ed2)) (q (w 0x33b200dcd8d0232 0x95402d40378876 0x561e9801480b7 0x2d8458a86211a9d) (w 0xcfc2898247079e 0x9e440e83290b22 0x64002888f1146 0x171c6a9819880c7))))))) (q (q (q (q (q (q (w 0x454783af0ade 0x14b42cf406780c6 0x403f80670a72 0xbb4272406780c6) (w 0x252404980f9101e 0x18c03f806700e6 0x12c0e240638002 0x1a0429c80030ab2)) (q (w 0x6454783950a5a 0x188453940038002 0x2c5404a80890186 0x91c12887d716c2) (w 0x9e440e83290b22 0x64002888f1146 0x3b5c28d404b8002 0x165416c85370cf6))) (q (q (w 0x1f64128872313f6 0x19e3498a431156 0x363408c805706e5 0x79a04cca8f075e) (w 0x34429687d10ee6 0xca43498a430132 0x2663b88713141e 0x9041dd808f0675)) (q (w 0xc03380990a72 0x18c3b88713141e 0xe000804b151e 0x15b40308b1504c5) (w 0x185404685c70b8a 0x24c083810b0e56 0x2a3c00180730042 0x400c80630096)))) (q (q (q (w 0x30d4220880e8003 0xe72d80831066 0x5e77080170101 0x44c0c780391869) (w 0x44c00b80050002 0x10200bc001000a 0x1a042fa8a4706be 0x17410380531a36)) (q (w 0x2d8477084cf0bbe 0x6604a8087162a 0x1a0c2478b270039 0x1d2401a80b10872) (w 0x1eec0708087104a 0x2d8458a81011dc2 0x5c00280010226 0xb2c6f286488043))) (q (q (w 0x16c68585c50542 0xcf4189826515b6 0xa438485390a5a 0x1eec00a8021167e) (w 0x4ac00c855d00fe 0x2c5404380950202 0x3b8400b802316c2 0x5600280010226)) (q (w 0x400a86810091 0x14401d8b588033 0x1a0c077804f014e 0x402486931486) (w 0x70429c80f28043 0x44c00c802100fe 0x5400b8001000a 0x177c2e385c4802b))))) (q (q (q (q (w 0x2d8458a8a8f012a 0x40898015002f 0x3e40494019800a 0x2a3c03f8d530382) (w 0x44c00a80190043 0xa00ac0050002 0x22ec770872b02c2 0x408980731292)) (q (w 0x5400080d7000a 0x2f7402a8d488007 0x5617c8cb9186a 0x54c6c681870061) (w 0x3b8400a83b517f2 0x4f417c82c08033 0x2c3c0c78d8d1972 0x1408980198032))) (q (q (w 0x1dc59988188053 0x5cc09580e10b06 0x2f746a4808315a6 0xa41ca83c10162) (w 0x44c0018ee1002a 0x18ca018c001000a 0x4040a8805304aa 0xbcc5b08b15012a)) (q (w 0xe541e0803105ee 0xc77080150052 0xc600080050226 0x3744261836b0149) (w 0x10201ac6750cee 0x1914321836b1a16 0x20c5698053006a 0xe541e08bdd1a92)))) (q (q (q (w 0xa0200acee1002a 0x7ba01ac6450cde 0xd45b080c70592 0xf040118031002a) (w 0xc01480050226 0x1408980170002 0x4f416040158002 0x107c21583dd16d6)) (q (w 0x35546c68b571be2 0x4c05040178826 0x44c6c680b10232 0x5405482b7000a) (w 0x1d2401480050226 0x4e0018001104a 0x1f2c00982410035 0xc01480a916ae))) (q (q (w 0x5400280010226 0x4640cf83a88027 0x363400b8013056e 0x44c00180290046) (w 0x7040008015000a 0xc014801516ae 0x600280010226 0xe4558d8f116d)) (q (w 0x3762009c99708ad 0x79c01640158be2 0x5e00085a7000a 0x2a3c2c980150ab1) (w 0x1b200ac64f0a56 0x42d38015002e 0x1fe425580c8802b 0x1444c88a7079e)))))) (q (q (q (q (q (w 0x17c1d540178002 0xe0c58a401b8002 0xb606985b88047 0x2ac64e801b002d) (w 0x5e000846d012a 0x108427780590385 0x114456584870256 0x1d644b18ae308be)) (q (w 0x1a4c41283ff1386 0x224c453801f0fae 0x247200dc0051132 0xc63b8875f0a4e) (w 0xd600d808b08be 0x311401cc09b10a9 0x27465c84091b1a 0x15d422f403b81f2))) (q (q (w 0x3e401a8031123a 0x1ff448e40318036 0xc43b880418ebe 0x258a018c0170d02) (w 0x250c46f87e707fe 0x24ec03e80d88093 0x125c4c1886911ca 0x117c47680490932)) (q (w 0x1a4c4e182910aea 0x21ac18288250eb2 0x1a419482828093 0x1244588829066e) (w 0x6c07c803b0d06 0x1a2c36487710e26 0x305410782b48097 0x612003c0070a66)))) (q (q (q (w 0x175c1df4047808e 0x7cc2e1824703e2 0xbb437f83b313f6 0x28d440288fd122a) (w 0x11c46b891b1226 0x10c40258683000e 0x296c00b801b0002 0x2472023c0310d26)) (q (w 0x10407c803b0092 0xc43b88047006a 0x203200bc0170036 0x6e45c88310882) (w 0x14018c6831151 0xbc6a98056806b 0x2a3c346802f8ab2 0x161a01ac017006a))) (q (q (w 0x12ac19484f90262 0x229c44b87f9103a 0x18ac547888f1132 0x2ac64e80890046) (w 0x4002846d012a 0x117c228848a8077 0xa644b18ae306da 0xffc45486811142)) (q (w 0x229c00f87d7112e 0x10600288991126 0x347457e84db0711 0xbd458c85cd0c32) (w 0x11642b085c90b56 0xaac31288070022 0x171c26b87bb0202 0x2a3c35380010be2))))) (q (q (q (q (w 0xec0208a8f005e 0x10c00bc017006a 0xf3c29d402f8002 0xd6002888f04f2) (w 0x1a0c2968f23067d 0x423a803500fe 0xfec64c403b802e 0x154c37c81d715de)) (q (w 0xdd43c0868d1286 0x22c49d86c108be 0x1dd4126824905ca 0x1ecc19f85571386) (w 0x21a449685f70d26 0x204c01787ed11ca 0xd403f88370652 0x22fc00b800108ea))) (q (q (w 0x282c2a640358076 0x17dc002801f0a92 0x3514358403b8002 0x117c42888490e22) (w 0x10946c682b70232 0xd400b8001087e 0x131408d85488083 0x3e45d88221055a)) (q (w 0x91c1768815008f 0x1a042968591067e 0xec020802f056e 0x29a2024c001002e) (w 0x48c05e89fb05b2 0x2340238151048e 0x3e465c8c350812 0x924145404b8002)))) (q (q (q (w 0x22dc5fe89fb048e 0x1dd400087d9151a 0x185a027c69314b6 0x17e4156823919ae) (w 0x10d440380cb191e 0x15c549800d019a 0x36000846b0216 0x1ac2028c0b303d9)) (q (w 0x28b43f888270942 0x1dc4389833f0fa6 0x30fc401405380a2 0x117c02982ed0546) (w 0x10c4003804f001a 0x14438980490036 0x20943ac802f0096 0xec02080010ee2))) (q (q (w 0x1243318035002e 0xaac1834007806a 0x17b42d5810b0bde 0x12c296868103ce) (w 0x4003855700fe 0x5c01a803b005e 0x109c1fd84fc800f 0x2d140cd89430b6a)) (q (w 0x84c12381d90d02 0x1ecc3e9895103e6 0x1c4c364832b02b2 0x1dc43458075106e) (w 0x5c01d893b0082 0x2394434892d117e 0x1c3f680351216 0xca42ab400d805e)))))))) (q (q (q (w 0x22fc006807f106e 0x1e00b803b000e 0x150c21f81830fe9 0x363408c8a730b32) (w 0x1408982b70002 0x29cc0be8542801b 0xadc2dd83d30eba 0x341148000802f)) (q (w 0x2f417881208037 0x48c0a882b1007e 0x30d4023808d16ba 0x70407c8cb91762) (w 0x3400b801b0086 0x1c0898001056e 0xdd47814007800a 0x3600e84d9164e))) (q (q (w 0x6e200bc11912bd 0x22840f983c71b92 0x26e412c862d17fe 0x117c56581031082) (w 0x5c3fc84d10952 0xffc4a9871d089a 0x54c14b8b150fae 0x1d7c00f88931136)) (q (w 0x296c4e180050ee2 0x126c0b640178d26 0x1fe40848a6b08be 0x226400b80050812) (w 0xbc015000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966266),(1,108207347195509928664449062),(2,1523767),(3,16644522099),(5,1085494515870269575),(6,56829527426905171605237891708142411798),(7,98967590600843),(8,98967590600851),(9,9187564043776002818224),(10,136904701329523),(11,75263897250125284790657056),(12,136904231542817),(13,15033909281),(15,119309226369078),(16,1117019713462992929),(17,94018781454470),(19,623991300930490175337816915992),(20,136904231567393),(21,1121499123834839191),(22,623996742093032377854448697483),(24,14698332214),(25,1040449174217523315),(27,968374535534559370),(28,69521499593425204844478585),(30,9187564042675350323376),(33,16175079569),(34,30226724568576032986365981),(38,1121528812595183789),(43,968376186748158067),(50,1085493966584332461),(53,136351723962506),(55,93469629595697),(56,1058446527544369201),(57,16107331696),(60,62871669594184056575180936),(63,16644497565),(66,6937198172229635205717515674771478),(70,1171595),(72,9150620989089882620001),(74,1187983),(75,3948013102775342137361),(78,10537320587),(79,6937123870436884031633703570169878),(83,1053928084376207393),(85,16174489745),(87,1085494516138827890),(88,704545),(90,70730646598310188976627726),(95,5132066189152294008878099034480755),(98,1121514517198987417),(103,9150625494890412605555),(105,16174653579),(106,102266863411315),(111,296761785104262134830914751935056557793395),(114,1228935),(130,972895731307700371),(135,963870386017198219),(137,12214255649),(138,1139532211961094177),(140,1286283),(145,16174686377),(146,12550774955),(150,139104395993304),(153,554663030919910800977254080536),(172,50031738830877),(181,1042420474522404676952757035030),(189,1532018),(191,1794162),(200,8892366595147625709601),(201,91819019944070),(202,75264524655616365983866994),(203,98416089710726),(206,92918531571846),(207,95117554827398),(208,99515601338502),(221,12282306727),(222,100617260679225),(223,9187320822454533054599),(224,85772108693537),(237,492748808054210104164368166965532556541984),(239,1121528813870080169),(240,1261707),(246,837755297832828960),(248,11812552870),(254,136905372598441),(259,15771984011),(266,1035946124077326450),(278,1121528813870252205),(280,1121528813870096557),(282,76171514199766513923932331),(283,11879669903),(285,11476983951),(288,1925234),(304,1761467),(314,12765664863547799822362),(319,131956428898385),(323,56826413423925238221193362),(324,1121519464799690848),(327,684626315781218328),(328,8043483056850581782560),(342,132506252378321),(343,103367400792108542871592982),(344,6641602578040793202721),(346,11409866894),(347,1499271),(352,101167351873674),(372,12214747190),(385,11878727712),(386,3449203),(391,3800425643785434095641),(397,103371644061172647422779414),(409,851283145722757277),(415,4026990624),(425,175925618933792),(426,132502762373262),(432,846827157241300856178161147959),(451,5111721881940960605350609176616992),(460,5111783787106089062127956420378739),(467,98967859069096),(468,9187518997881440100524),(470,7018293122932747845498288541982746),(477,127005875134578),(478,70730646931578211273465906),(487,136351656902713),(492,931005871798895140596576010295),(498,1441218405239021600),(499,846820508149446098104359534614),(502,1612415116274950179),(516,1253511),(523,98967590625448),(543,132506251927705),(557,104581381609640743267958843),(559,14362820694),(560,16912720025),(561,102815814008966),(562,9187564043223227007144),(566,16174629009),(567,5276250746872016855119),(573,6936868843000473018281953585455155),(575,136905372737755),(600,136904701304985),(603,1135009371148189728),(605,72846303865313608063664160),(606,136905372737693),(613,85216178167858),(616,12986944724889504055321),(648,127005875323022),(649,9150404794864540024864),(650,12684992654),(658,128655142477938),(662,138550948626493),(665,12282290311),(666,12684034080),(668,2072690),(670,9298280533164235890743),(673,9799065616),(674,827014676889565655717609332750),(684,15705333875),(688,132503433461929),(690,76170222490760163394969632),(703,981870490338148385),(705,981870490875019297),(712,4026925088),(713,1121498574078943347),(720,1121514516997644435),(721,132505111232683),(724,846826250805483333048840445974),(735,76171182108824789318459479),(738,1053944578527420558),(743,96768433021074),(746,132502762340498),(752,1121496924475826326),(753,11812397191),(756,12147900559),(757,12550799499),(761,101167352119462),(768,102815948218510),(769,10335993995),(772,132503433453707),(783,1049465169229775018),(790,1035927981263011974),(798,15503540359),(805,12683968544),(817,1135035763589070963),(837,432),(841,424),(844,481935743771099215),(846,14362787926),(847,101167351881842),(848,134705007009907),(852,1135044009322422387),(856,4243215057748501389391),(865,3449143),(888,1135041810500395123),(895,109412029908202684592807978),(897,3547447),(904,1035908187906162790),(906,175925887369248),(909,3547457),(910,53332488618016),(917,1080944184179867760),(925,3514703),(930,3449175),(932,3514711),(940,3514715),(946,1116972981198831736),(948,1053922586415644778),(952,413),(954,3481959),(957,32989308665882),(963,12765628834200420999194),(967,3948067152569081397327),(977,62126433763345),(991,14161199251),(1001,1441184320109936669),(1018,684627416971264024),(1024,66527433523256),(1036,517964540790104090),(1042,428),(1060,80273610948686),(1066,1008886590141939808),(1067,1116992773346951200),(1077,420),(1084,1121499123901980838),(1087,15101263965),(1118,9298122867039265226784),(1127,4169428079254035374094),(1140,59487983428382150590640564383324520527),(1142,1666451723256750181),(1206,32989040082969),(1207,16107659376),(1208,100954604150800158439899150),(1210,968354193495605302),(1219,1400971),(1241,963850593868234838),(1273,12550611091),(1277,3758489632),(1279,102814740168794),(1288,9335174030110500782264),(1298,8486484121853924925523),(1305,111829881547431942942285874),(1306,8634112177563386011744),(1325,3481963),(1326,1261591),(1337,80273879416966),(1351,15503646887),(1353,1035946125889290374),(1382,63779392733266),(1389,1117016417008984216),(1403,12618036865563303231567),(1412,1080990361923018823),(1413,846820506821127387566534443087),(1418,1261713),(1427,846820508149126327687409426454),(1432,10336018567),(1440,11812552846),(1446,347),(1447,1044962122311319752),(1454,16174686381),(1456,1228945),(1457,1228939),(1493,9187564043226314358984),(1500,85767141957691),(1504,981868287690743863),(1507,12282183827),(1512,487322567697236210098364656279447784841295),(1514,16644530296),(1518,12349530259),(1523,9298244509318174744777),(1545,12765664862997775466522),(1546,1171591),(1552,12618090910408166268998),(1603,1040455773099180175),(1606,100615448510550),(1614,16174686353),(1625,9298244509318241452204),(1628,12282183833),(1630,1040455773099180166),(1631,100616455241875),(1660,56826413423925238221193367),(1668,1135030266030686301),(1684,12765628834750780792858),(1695,9150548930945954291766),(1698,74959009283906837427200087),(1699,623996742093032377855321178280),(1706,131955691233424),(1710,1135035755065368651),(1728,13208386729564038815782),(1734,12282208403),(1735,13208337187767973437478),(1747,9150666051479267508390),(1748,100616790794378),(1749,15100256337),(1807,67707889381477186628796509),(1816,136904298659993),(1874,9150404814659709632569),(1918,8486484144393913065499),(1919,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6841d381bd0605 0x4640cf8193032e 0x5c06a85931b1a 0x1c00084bd0052) (w 0x200c157880a802f 0x1d2418d401d8ffe 0xc444b402f904a 0x19ec30f81f302b2)) (q (w 0x164419f824705b2 0x7c40e80150652 0xc6002888f0226 0x114473868311a9) (w 0x208c46c88471156 0x9a01dc8d7006b 0xa401d81110d06 0x12c406282f91c62))) (q (q (w 0xfe00380170062 0xa4424780bf004d 0xb540558111007e 0xa407c85e10076) (w 0x471884b1018a 0x1c00b803105f2 0xca42658602804f 0xa24458882910aa)) (q (w 0x38c42f08265004e 0xc406a80f905f2 0x2a4a013c007002e 0x35408580570f7e) (w 0x11b464e85a28077 0x1344148803f87de 0x14c400081330936 0xe1a020c7710ebe)))) (q (q (q (w 0x10434188bd007e 0xd422f85310002 0xc429880290076 0xd60138007002e) (w 0x6c41038a350b01 0x91c16c85f31682 0x2342c8833f0eea 0x215419483750d26)) (q (w 0x235c414891308be 0xa401d82891162 0x1c00b803101aa 0xab40264035806a) (w 0x12e42d081050022 0xc42c9800100ae 0x239a01dc007002e 0x16546c088df0d02))) (q (q (w 0x91c2f980130362 0x2ee40f6859105b2 0x5c01888ab11ba 0x1c34987750002) (w 0x11fc000403f806a 0x3bf2020c035000e 0x994001877b1b1e 0x4c16981b10b2a)) (q (w 0xcfc12382d90be6 0x5c018852d0b22 0x1a4c3ba845f0002 0xfc01a803b000e) (w 0x45c04b40038082 0x1fec45c86b106ea 0x1f6445788b707ce 0x20c2009c8250e92))))) (q (q (q (q (w 0x1dc438987d303b6 0x2bda022c69314b6 0x123c2c083bd0c3a 0xb4c50881b104ca) (w 0xdd402282d905aa 0x20943a486590bee 0x116349877507da 0x3bf451287871269)) (q (w 0x1a0400980451206 0xc40008b610006 0x1d6422f8027002e 0x104476803f104a) (w 0xec003886b060a 0x1c419f4003806a 0x404340852d0b22 0x1c00b80310006))) (q (q (w 0x4c09686628027 0xc0708b27091e 0x20943a4803f0082 0xd401d845f0002) (w 0x4e02181c08007 0x5c00080350006 0xe0038015004e 0x1fc003c00505d2)) (q (w 0xb040dd802c802b 0x91c16c85f30d3e 0x14e42968591067e 0x1c00a80010482) (w 0xc0bf40178006 0xc00a84ba804f 0x5e0038001002e 0x11bc0b9401b8036)))) (q (q (q (w 0x29c47380f90322 0x14e401081c10afe 0x90401380b10086 0x1400b81130036) (w 0x5600a80010006 0x171200bc5651279 0x25d401b8c150a66 0xc0038241000a)) (q (w 0x141dd8214800b 0x1c001810b013a 0x5c011846c800b 0x247429c82410a4a) (w 0x14e400a802911ce 0x1400380030002 0x2a3c2ea83a8802f 0x1400b80af0776))) (q (q (w 0x1c00a80030002 0x20943ac845a800b 0x9c0028d090482 0x1600185391182) (w 0x3e0698609001d 0x12da00bc69f0581 0x3c00b82d9097a 0x1429c8241032a)) (q (w 0x54001800702fe 0x1425e80130002 0x654007801705f2 0xc000824102fe) (w 0x1a44000c015000e 0x1613b80008007 0x2003c27d0001 0x53c00040158d1e)))))) (q (q (q (q (q (w 0x6e0a58000802f 0x2010c13f0001 0x51c0004023863e 0xa63428000804f) (w 0x2016c3210001 0x494000403182f6 0xde18c8000806b 0x201dc3350001)) (q (w 0x27fc000403f93e6 0x10e67c80008083 0x2022c5eb0001 0x77c00040478c02) (w 0x12e19980008093 0x2026c96f0001 0xac000404f90f2 0x1465ea80008057))) (q (q (w 0x2029c4630001 0x984000405580ca 0x166067800080af 0x2019c0330001) (w 0x6fc000405b9dfe 0x6143800080bb 0x17e45187a30fad 0x18617b81bb009d)) (q (w 0x241a01cc0390ec9 0x32ca031c8d511d2 0x13a032c0550c3e 0xd411d841705e6) (w 0x174029404f80c2 0x11841b0405d806a 0x22a44a286991a12 0xa4473890d0852)))) (q (q (q (w 0x5443587450d3a 0x10a423d406780ae 0x245446b83751466 0x19c44c891311fa) (w 0x1a744358745060a 0xc402b8003002a 0x41c60a817480cf 0xe2036c09100d3)) (q (w 0x1b400d8027056e 0x15ec32d8acc8073 0x154c3ba84290d62 0x23f448a86930062) (w 0x54475891306ea 0xc01c891b11ae 0x1c4201cc06700ae 0x387c13a406d813e))) (q (q (w 0x6c010812b0082 0x2d8c02d4071804e 0x36a40ba40758056 0xb02027c987009e) (w 0xb6419f407797ba 0x16c016832300ee 0x192c016407d809e 0x11401582470103)) (q (w 0x1a403e402b96c6 0xe4033804f0056 0x305403889b2808b 0x27ec3ac82471682) (w 0x9c00d8057104a 0x1dc02e803105b2 0xc022801b004e 0x19c00c803900ce))))) (q (q (q (q (w 0xb7c1a940198072 0x3401f88488073 0x1ec0288c150a8a 0x5bc0b883ef01c2) (w 0x1a7402b81e10a9a 0x5441287490e76 0x64001804580ae 0x4ac43f881880cf)) (q (w 0x18c34e801900ce 0xc00a86930eea 0x2c2c1ec406780ae 0x1da45e8884880e3) (w 0x1c401f840900a2 0x30840708b0916c6 0x19c247801f02d6 0x1ed43ba80630852))) (q (q (w 0x1dc4349886b0e92 0xc00a869d104a 0x10240d0401f80ae 0x48c42b89fb1d4a) (w 0x9c0118065048e 0xa402a80150036 0x123c52e802e8047 0x6400f8023008a)) (q (w 0x7e02b80030d3a 0x212438888cf0e55 0x8e03d8c150a86 0x233a00fc01f0061) (w 0x2124388872b00f6 0x10240f081710a86 0x36ac3c74045807e 0x1da442487111a52)))) (q (q (q (w 0x1a7400c84090082 0x9c00d812b00ae 0x3514187871080c7 0x2d3403140658fea) (w 0x196032884880c7 0x67c0ce843f0561 0x1a7401f80450bd2 0x305400c8b1500ae)) (q (w 0xc2033c1e102e2 0x1d240338003001a 0x5bc0708051104a 0x3600f80570d3a) (w 0x18e006801500c5 0xfbc4a2878f1279 0x70456d80790a72 0x8400c83d90b06))) (q (q (w 0x9460a87710f6a 0x19407280e1010a 0x5441287490226 0x5c00f801b004e) (w 0x15c34e8063001a 0x3401080190026 0xa3a006c063003e 0x43c5b1401392da)) (q (w 0xe4454401f80ae 0x3842f1801d048e 0x1d2434e817514e6 0xc345871b104a) (w 0x8c00ec01f00ae 0x15c34e8045003e 0xabc49e401f8052 0x5d4070890d11ce))))))) (q (q (q (q (q (q (w 0x15c34e88250e92 0x1ec2df80b48047 0xa400f80730046 0x1a7400a8003162a) (w 0x200fc03100ae 0x684011c0530682 0xfc598812d03c2 0xc2012c4bd099a)) (q (w 0x7c02a8025003a 0x760148019001a 0x7460a85e90045 0x1540068019097a) (w 0x243200ec029003e 0x251449e88e70dfe 0x1a4c52d862d03e6 0x8dc00380808047))) (q (q (w 0x7f401e8011048e 0x1514473400780aa 0x1ec00383ef0023 0xa400e80090046) (w 0x209439d801f0062 0x5400680570006 0x13cc40c8040800f 0x4ac26685490812)) (q (w 0x24346ae8c128013 0xa4412875911ce 0x1c00b812b0d3a 0x1e0188057002a) (w 0x15241f781150021 0x1a74017848f0a9a 0xc407088250e76 0x19c0b7817100f6)))) (q (q (q (w 0xc003801900ae 0x16a42a44011802a 0x20645b084f301c2 0x1a7400485830382) (w 0xc4010812b00ae 0x1d2400380190022 0x1e0068003104a 0x26025803b04c5)) (q (w 0x351a006c5330325 0x461918591048e 0x14c0ba823b197d 0x1c03489871b52) (w 0x1c54176828e802f 0xc8c03f81c1067e 0x2c5465c804d005a 0x144003868b0e36))) (q (q (w 0xb3415a401d802e 0x7402d8b63011a 0x760038069002e 0x7400d802700d5) (w 0x704008401d800e 0x2c5465c802d00fe 0x5c2b08029002a 0x16a008c007003a)) (q (w 0x1a40088005001e 0x26ca002c01d000e 0x1d6415b8041075a 0x6c0138015104a) (w 0x1c01880050256 0xb6403b400580ae 0x240e0833f0056 0x2c5465c802d0646))))) (q (q (q (q (w 0x1c0028061009e 0x1403a8006801f 0xd045e3819e8023 0x12f4016807705e6) (w 0x13c0148011001e 0x64002800700d2 0x1b4646400f83c2 0x1ba008c0e1020e)) (q (w 0x70402d89fb182a 0x1d240088b6105ae 0x3416c82f9104a 0x6c013807700ba) (w 0xc018800f0042 0x2522002c007000a 0x173a003c8a307ca 0x2eac1cc80430186))) (q (q (w 0x8b41188b5d0d52 0x156411a804908ca 0x1400a80290062 0x3e02c8030801b) (w 0x5ba008c005006a 0x2c54004c0090086 0x1a00cc1a3002f 0x1e3b887130a26)) (q (w 0xfc1e782bf1151 0xc8c016800104ca 0x1b0c6d381b1000e 0x2c5400a855910d6) (w 0x15c01980290346 0x702003c0050022 0x7840cf801d807e 0xcc00c8007162a)))) (q (q (q (w 0x14008863d00ae 0x6a400740078062 0x67a003c005000e 0x6c00280350c7a) (w 0x1c0078011804e 0x2540234007800a 0x342438e891c801f 0x5e001801704fe)) (q (w 0x130c33b86a10a8d 0x16a45e040199aaa 0x37c33b80e10586 0xfc17f80190de2) (w 0x145402f808d033e 0x6c40018323006e 0x20943a48559197a 0x5c004886b0d86))) (q (q (w 0x1c014863d002a 0x68c01a8011001e 0x1402b80330352 0x17c00985908013) (w 0x94415f87d68027 0x14f44fd40198686 0xbfc00980191152 0x41328073007e)) (q (w 0x1b0c00b8009005a 0x156465e886b0362 0x68c0038029002a 0x6a401a80110c7a) (w 0x1402b8033001e 0x67c01d801c8003 0x40b781e10086 0xd4008863d001e)))))) (q (q (q (w 0x15c00280330352 0xa44b840018062 0x2002003c8250e76 0x2d3c15f85951a7e) (w 0xf3c29a802d04ca 0x1c0c0038be7007e 0xc2ac80290d16 0x14403d800f002a)) (q (w 0x2d740f881b106aa 0xe02b8033006a 0xfc021803b0381 0x2c0cf800302de) (w 0x34c008800f001a 0xcc0d481a3006a 0xc40008057000a 0x542ac8c868003))) (q (w 0x15c01980350a22 0xc40028001151e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h61 h62 h79 h80 h95 h96 h97 h103 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3929,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1053,Z2021,(R Z2880 u55 55)⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R Z4027 u23 23),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,Z1274,Z2211,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u79 Z550 79),Z4126,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1442 u96 96),Z2344,Z3578⟩,⟨(R u32 Z793 32),Z1770,(R (R Z2620 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z395,Z4045,Z395,Z395⟩,(R u82 Z1319 82),Z2233,Z3222⟩,⟨⟨(R Z612 u80 80),Z4142,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1494 u95 95),Z2379,Z3633⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2670,Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R Z2114 u97 97),(R Z2991 u62 62)⟩,⟨⟨(R u65 Z441 65),(R Z4064 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2259,Z3328⟩,⟨⟨(R u79 Z648 79),Z4159,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1552 u96 96),Z2459,Z3716⟩,⟨Z952,(R (R Z1901 u97 97) u103 103),Z2719,Z3880⟩⟩,⟨⟨⟨Z244,Z4009,Z244,Z244⟩,(R Z1230 u96 96),(R u98 Z2158 98),Z3091⟩,⟨⟨Z512,(R Z4110 u103 103),Z512,Z512⟩,(R u32 Z1401 32),Z2283,Z3491⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),(R Z2539 u97 97),Z3760⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),Z2781,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,Z2029,Z2897⟩,⟨⟨Z332,(R Z4031 u23 23),Z332,Z332⟩,Z1286,(R Z2220 u123 123),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u79 Z556 79),Z4130,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1447,Z2357,Z3591⟩,⟨(R u32 Z797 32),(R (R Z1794 u97 97) u103 103),(R (R Z2641 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),Z2076,(R u125 Z2944 125)⟩,⟨⟨(R Z404 u80 80),(R Z4049 u62 62),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1329 82),Z2241,(R u63 Z3269 63)⟩,⟨⟨(R Z617 u80 80),Z4147,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u32 Z1503 32),(R u63 Z2390 63),Z3641⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2679,Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3994 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1196 32),(R u34 Z2122 34),Z3001⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,Z2266,Z3339⟩,⟨⟨(R u79 Z657 79),Z4163,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 Z1623 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3722⟩,⟨Z963,(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z276,Z4013,Z276,Z276⟩,Z1241,Z2166,(R Z3096 u59 59)⟩,⟨⟨Z521,Z4114,Z521,Z521⟩,(R u32 Z1411 32),(R Z2302 u61 61),Z3498⟩,⟨(R Z723 u80 80),(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),Z2794,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2052,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z349 u103 103),Z4036,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u18 Z1296 18),Z2224,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2367,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2086,(R u125 Z2957 125)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1337,Z2250,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z628,(R Z4151 u62 62),Z628,Z628⟩,(R Z1525 u62 62),Z2435,Z3661⟩,⟨Z917,Z1854,Z2690,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1202 32),(R u34 Z2132 34),Z3012⟩,⟨⟨Z469,(R Z4101 u62 62),Z469,Z469⟩,(R (R Z1389 u95 95) u123 123),Z2270,Z3439⟩,⟨⟨Z669,(R Z4167 u62 62),Z669,Z669⟩,(R u32 (R Z1630 u31 31) 32),Z2488,Z3733⟩,⟨Z970,(R u34 Z1922 34),Z2736,Z3896⟩⟩,⟨⟨⟨Z287,(R Z4017 u23 23),Z287,Z287⟩,Z1254,Z2179,Z3117⟩,⟨⟨(R Z533 u15 15),Z4118,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1423,(R Z2324 u111 111),Z3521⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1752,(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨(R u82 Z1012 82),Z2013,Z2802,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3942,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2056,(R Z2911 u128 128)⟩,⟨⟨Z363,Z4041,Z363,Z363⟩,(R u18 Z1303 18),Z2229,(R u125 Z3210 125)⟩,⟨⟨Z584,Z4138,Z584,Z584⟩,(R u125 Z1480 125),Z2371,Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2653,Z3829⟩⟩,⟨⟨⟨Z184,(R Z3960 u62 62),Z184,Z184⟩,Z1161,Z2103,Z2968⟩,⟨⟨(R u1 Z426 1),Z4060,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1349,Z2255,Z3319⟩,⟨⟨(R Z640 u15 15),Z4155,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1546,Z2450,Z3684⟩,⟨(R Z940 u23 23),Z1872,Z2697,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4005,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,(R u98 Z2151 98),Z3071⟩,⟨⟨Z504,(R Z4106 u103 103),Z504,Z504⟩,Z1394,Z2274,Z3456⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2513,Z3739⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2756,Z3902⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4023 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1264,(R Z2195 u59 59),(R Z3121 u123 123)⟩,⟨⟨(R u79 Z544 79),Z4122,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1430,Z2333,Z3561⟩,⟨(R u32 Z789 32),Z1765,Z2610,Z3792⟩,⟨(R Z1044 u23 23),Z2017,Z2871,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1063,Z2025,(R Z2881 u55 55)⟩,⟨⟨(R u79 Z328 79),(R Z4028 u23 23),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1277,(R (R Z2217 u111 111) u123 123),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u79 Z551 79),Z4127,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1443 u96 96),(R Z2354 u62 62),Z3579⟩,⟨(R u32 Z794 32),Z1780,Z2623,Z3803⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3949 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2065,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z400 u80 80),Z4046,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1323 82),Z2235,(R Z3229 u128 128)⟩,⟨⟨(R Z613 u80 80),Z4144,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1500,Z2380,Z3635⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2671,Z3837⟩⟩,⟨⟨⟨Z194,Z3985,Z194,Z194⟩,(R (R Z1180 u95 95) u119 119),(R Z2115 u97 97),Z2992⟩,⟨⟨(R u65 Z443 65),(R Z4079 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2261,Z3333⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,(R u32 Z1617 32),Z2460,Z3718⟩,⟨Z960,Z1905,(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z249,Z4010,Z249,Z249⟩,(R Z1234 u96 96),(R u98 Z2160 98),(R Z3092 u59 59)⟩,⟨⟨Z515,(R Z4111 u103 103),Z515,Z515⟩,Z1404,(R Z2297 u61 61),Z3493⟩,⟨(R Z720 u80 80),(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),Z2782,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1071,Z2030,Z2898⟩,⟨⟨(R u79 Z334 79),(R Z4032 u23 23),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,(R (R Z2221 u111 111) u123 123),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u79 Z557 79),Z4131,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1452,Z2358,Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2642 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),Z2077,Z2946⟩,⟨⟨(R Z405 u80 80),(R Z4053 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1331 82),Z2242,(R u63 Z3270 63)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1506,(R u63 Z2394 63),Z3642⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2680,Z3845⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3995,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1197 32),(R u34 Z2125 34),Z3003⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,Z2267,Z3341⟩,⟨⟨(R u79 Z658 79),(R Z4164 u62 62),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u32 (R Z1627 u31 31) 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3724⟩,⟨Z964,(R u34 Z1916 34),(R u125 Z2731 125),Z3885⟩⟩,⟨⟨⟨Z277,Z4014,Z277,Z277⟩,Z1242,Z2170,Z3111⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,(R u32 Z1412 32),(R u125 Z2308 125),Z3500⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),Z2795,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3938,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),Z2053,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,(R Z4038 u103 103),Z353,Z353⟩,(R u18 Z1297 18),Z2226,(R u125 Z3175 125)⟩,⟨⟨Z568,Z4135,Z568,Z568⟩,(R (R Z1470 u31 31) u61 61),Z2368,Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,Z2093,Z2958⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,Z2252,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z637,(R Z4152 u62 62),Z637,Z637⟩,Z1532,Z2446,Z3680⟩,⟨Z926,Z1866,Z2691,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3999,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1205 u23 23),(R u34 Z2134 34),Z3015⟩,⟨⟨Z486,(R Z4103 u103 103),Z486,Z486⟩,(R (R Z1390 u95 95) u123 123),Z2271,Z3441⟩,⟨Z671,(R u32 (R Z1631 u31 31) 32),Z2499,Z3735⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R u125 Z2744 125),Z3899⟩⟩,⟨⟨⟨Z288,(R Z4018 u23 23),Z288,Z288⟩,Z1256,Z2185,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z539 79),Z4119,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1424,Z2329,Z3524⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1754,Z2594,Z3787⟩,⟨Z1023,Z2014,Z2804,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3943 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z2057,Z2912⟩,⟨⟨Z369,Z4042,Z369,Z369⟩,(R u18 Z1306 18),Z2230,(R u125 Z3211 125)⟩,⟨⟨Z590,Z4139,Z590,Z590⟩,(R u125 Z1482 125),Z2374,Z3619⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2654,Z3830⟩⟩,⟨⟨⟨Z187,(R Z3981 u23 23),Z187,Z187⟩,Z1167,Z2106,Z2969⟩,⟨⟨(R u65 Z434 65),Z4061,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2256,Z3321⟩,⟨⟨(R u79 Z645 79),Z4156,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1547 u96 96),Z2453,Z3686⟩,⟨Z948,Z1877,Z2699,Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u98 Z2152 98),Z3085⟩,⟨⟨(R Z509 u66 66),(R Z4107 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1395 32),Z2275,Z3458⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),Z2525,Z3745⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2757,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z300,(R Z4024 u23 23),Z300,Z300⟩,Z1265,(R Z2196 u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z545 79),(R Z4123 u62 62),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1436,Z2336,Z3564⟩,⟨Z790,Z1766,(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨(R Z1046 u23 23),Z2018,Z2872,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3931,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,Z2026,(R Z2883 u55 55)⟩,⟨⟨Z329,(R Z4029 u23 23),Z329,Z329⟩,Z1282,(R Z2218 u111 111),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z554,Z4128,Z554,Z554⟩,(R Z1445 u96 96),(R Z2355 u62 62),Z3585⟩,⟨Z795,Z1781,Z2630,Z3805⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1108 82),Z2067,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z401 u80 80),Z4047,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u82 Z1325 82),Z2236,(R u63 Z3235 63)⟩,⟨⟨(R Z614 u80 80),Z4145,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u32 Z1501 32),(R u63 Z2385 63),Z3637⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2673,Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3986,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z2994⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),Z2262,Z3335⟩,⟨⟨Z652,(R Z4161 u62 62),Z652,Z652⟩,(R u32 Z1618 32),Z2472,Z3719⟩,⟨Z961,(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,Z1235,(R u98 Z2161 98),(R Z3093 u59 59)⟩,⟨⟨Z516,(R Z4112 u103 103),Z516,Z516⟩,(R u32 Z1406 32),(R Z2299 u61 61),Z3495⟩,⟨(R Z721 u80 80),(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u82 Z1000 82),Z1959,Z2783,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,Z2031,Z2901⟩,⟨⟨(R u79 Z340 79),(R (R Z4033 u23 23) u62 62),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z558,(R Z4132 u62 62),Z558,Z558⟩,Z1455,Z2359,Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R Z2643 u119 119),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),Z2080,Z2948⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,(R u82 Z1332 82),Z2247,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z625,Z4149,Z625,Z625⟩,(R u32 Z1512 32),(R u63 Z2396 63),Z3644⟩,⟨(R u82 Z914 82),Z1850,Z2681,Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3996,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1199 32),(R u34 Z2128 34),Z3004⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,Z2268,Z3390⟩,⟨⟨(R u79 Z659 79),Z4165,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u32 (R Z1628 u31 31) 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3725⟩,⟨Z966,(R u34 Z1917 34),Z2733,Z3886⟩⟩,⟨⟨⟨Z281,(R Z4015 u62 62),Z281,Z281⟩,Z1248,Z2172,Z3112⟩,⟨⟨Z528,Z4116,Z528,Z528⟩,(R u32 Z1413 32),Z2309,Z3506⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1746,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),Z2799,Z3916⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3939 u62 62),Z88,Z88⟩,(R u18 Z1082 18),Z2054,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z360,Z4039,Z360,Z360⟩,(R u18 Z1299 18),Z2227,(R u125 Z3208 125)⟩,⟨⟨Z572,Z4136,Z572,Z572⟩,(R (R Z1471 u31 31) u61 61),Z2369,Z3616⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,Z2094,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1343,Z2253,Z3317⟩,⟨⟨Z638,Z4153,Z638,Z638⟩,Z1534,Z2448,Z3682⟩,⟨Z937,Z1867,Z2692,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1211,(R u98 Z2145 98),Z3016⟩,⟨⟨Z492,(R Z4104 u103 103),Z492,Z492⟩,(R (R Z1392 u95 95) u123 123),Z2272,Z3445⟩,⟨Z675,(R u34 (R u1 Z1663 1) 34),Z2511,Z3737⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R Z2749 u119 119),(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z293,(R Z4020 u23 23),Z293,Z293⟩,Z1259,(R Z2191 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1428,Z2330,Z3546⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1763,Z2597,Z3789⟩,⟨Z1032,Z2015,Z2805,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),(R Z2059 u103 103),Z2920⟩,⟨⟨Z383,Z4043,Z383,Z383⟩,Z1311,Z2231,(R u125 Z3212 125)⟩,⟨⟨Z595,(R Z4140 u62 62),Z595,Z595⟩,(R u125 Z1491 125),Z2375,Z3620⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2655,Z3831⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3982 u23 23),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1176 u95 95),(R Z2111 u97 97),Z2981⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1362 u31 31),Z2257,Z3325⟩,⟨⟨(R u79 Z646 79),(R Z4157 u62 62),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1549 u96 96),Z2456,Z3697⟩,⟨Z950,Z1887,Z2700,Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R u98 Z2154 98),Z3086⟩,⟨⟨(R Z510 u66 66),(R Z4108 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1399 32),Z2276,Z3488⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R Z2537 u97 97),Z3756⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R Z2778 u62 62),Z3907⟩⟩,⟨⟨⟨Z304,(R Z4025 u23 23),Z304,Z304⟩,Z1267,Z2200,(R Z3123 u128 128)⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,Z1440,Z2338,Z3572⟩,⟨(R u32 Z791 32),Z1768,(R (R Z2616 u55 55) u59 59),Z3795⟩,⟨Z1051,Z2019,Z2875,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3932,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1065,Z2028,(R Z2884 u55 55)⟩,⟨⟨(R u79 Z331 79),(R Z4030 u23 23),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1285,(R (R Z2219 u111 111) u123 123),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u79 Z555 79),Z4129,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1446 u96 96),Z2356,Z3589⟩,⟨(R u32 Z796 32),Z1792,Z2636,Z3806⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2070,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1328 82),Z2240,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z616 u80 80),Z4146,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u32 Z1502 32),(R u63 Z2388 63),Z3639⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2678,Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3993 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,(R u34 Z2119 34),Z2995⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2265,Z3337⟩,⟨⟨(R u79 Z656 79),Z4162,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 Z1620 32),(R (R Z2482 u111 111) u128 128),Z3721⟩,⟨Z962,(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,Z1239,(R u98 Z2163 98),(R Z3094 u59 59)⟩,⟨⟨Z520,(R (R Z4113 u62 62) u103 103),Z520,Z520⟩,(R u32 Z1407 32),(R Z2300 u61 61),Z3496⟩,⟨Z722,(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),Z2793,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,Z2051,Z2904⟩,⟨⟨(R u79 Z343 79),Z4034,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1293 18),Z2223,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z562,Z4133,Z562,Z562⟩,Z1464,Z2365,Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R Z2644 u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),Z2083,(R u125 Z2956 125)⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1334 82),Z2249,(R u63 Z3272 63)⟩,⟨⟨Z627,Z4150,Z627,Z627⟩,(R u32 Z1514 32),(R u63 Z2399 63),Z3651⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2682,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3997,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1200 32),(R u34 Z2131 34),Z3007⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R Z1388 u95 95),Z2269,Z3422⟩,⟨⟨(R u79 Z660 79),(R Z4166 u62 62),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u32 (R Z1629 u31 31) 32),(R (R Z2487 u80 80) u128 128),Z3726⟩,⟨Z967,(R u34 Z1918 34),(R u125 Z2735 125),Z3895⟩⟩,⟨⟨⟨Z282,(R Z4016 u62 62),Z282,Z282⟩,Z1251,Z2174,Z3113⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,Z1418,(R u125 Z2321 125),Z3517⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1751,(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R u82 Z1011 82),Z2011,Z2801,(R Z3917 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3941,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2055,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z362,Z4040,Z362,Z362⟩,(R u18 Z1302 18),Z2228,(R u125 Z3209 125)⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,(R (R Z1473 u31 31) u61 61),Z2370,Z3617⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2652,Z3826⟩⟩,⟨⟨⟨Z139,Z3959,Z139,Z139⟩,Z1158,Z2102,Z2965⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1344,Z2254,Z3318⟩,⟨⟨(R Z639 u15 15),Z4154,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1545,Z2449,Z3683⟩,⟨(R Z938 u23 23),Z1868,Z2696,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1212,(R u98 Z2148 98),Z3017⟩,⟨⟨Z497,(R Z4105 u103 103),Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),Z2273,Z3451⟩,⟨Z692,(R u34 (R u1 Z1666 1) 34),Z2512,Z3738⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),Z2753,Z3901⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4022 u23 23) u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,(R Z2193 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z543 79),Z4121,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1429,Z2331,Z3553⟩,⟨Z788,Z1764,Z2598,Z3791⟩,⟨Z1043,Z2016,Z2859,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R Z2060 u103 103),Z2922⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,(R u82 Z1316 82),Z2232,Z3220⟩,⟨⟨Z607,Z4141,Z607,Z607⟩,(R u125 Z1493 125),Z2378,Z3632⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2656,Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2258,Z3327⟩,⟨⟨(R u79 Z647 79),Z4158,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1550 u96 96),Z2458,Z3703⟩,⟨Z951,(R (R Z1900 u97 97) u103 103),Z2707,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,(R u98 Z2157 98),Z3087⟩,⟨⟨(R Z511 u66 66),(R Z4109 u103 103),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u32 Z1400 32),Z2281,Z3489⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),(R Z2538 u97 97),Z3758⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R Z2779 u62 62),Z3908⟩⟩,⟨⟨⟨Z307,(R Z4026 u23 23),Z307,Z307⟩,Z1273,Z2205,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,(R Z1441 u96 96),Z2342,Z3575⟩,⟨Z792,Z1769,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z1052,Z2020,Z2878,(R Z3928 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
