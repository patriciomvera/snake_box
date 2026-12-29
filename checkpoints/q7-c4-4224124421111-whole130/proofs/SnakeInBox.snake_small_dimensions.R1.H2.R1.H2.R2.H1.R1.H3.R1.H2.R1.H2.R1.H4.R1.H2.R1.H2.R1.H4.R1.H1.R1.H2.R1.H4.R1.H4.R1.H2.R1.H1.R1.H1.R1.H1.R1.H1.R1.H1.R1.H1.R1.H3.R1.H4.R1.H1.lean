import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2568941 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 31339772796967) (lf 745557) (lf 3162439)) (node (lf 14161240211) (lf 12685107357) (lf 58830516477995) (lf 3408255)) (node (lf 2214830105) (lf 12175328519691929477130) (lf 134706483585203) (lf 105565599039546)) (node (lf 1941681) (lf 7852466261) (lf 8657969217) (lf 1941681))) (node (node (lf 891803995751907463) (lf 35737953558581) (lf 5973352481) (lf 3490139)) (node (lf 118209782161559) (lf 11806492703664302850080) (lf 68726792478797) (lf 85772107743256)) (node (lf 1368103) (lf 14027432077) (lf 13724936101522781667380) (lf 138551351017536)) (node (lf 130853629149350) (lf 1540278906820018198) (lf 3162395) (lf 130853629149350))) (node (node (lf 909820593553113227) (lf 136901614297241) (lf 1612345848116068390) (lf 3211625)) (node (lf 7969822186296669536392) (lf 6912925767) (lf 16175194343) (lf 105563585773596)) (node (lf 126455515504774) (lf 5436416017) (lf 13872528070710125068344) (lf 133056342933606)) (node (lf 132503030849681) (lf 8120901719) (lf 3309867) (lf 132503030849681))) (node (node (lf 936845490254913676) (lf 103366643826842) (lf 66527500755017) (lf 3424627)) (node (lf 837755303000948874) (lf 7047159881) (lf 1085498367919587536) (lf 1917034)) (node (lf 12550791339) (lf 120410953392339) (lf 139104597409980) (lf 12550791339)) (node (lf 11289920813158069854226) (lf 136903761928345) (lf 3359035) (lf 11289920813158069854226)))) (node (node (node (lf 9799024774) (lf 1396146674501730326) (lf 8389353501) (lf 3457359)) (node (lf 117108525703317) (lf 16980123837) (lf 1630361895557480490) (lf 3539327)) (node (lf 2214797329) (lf 119860459298954) (lf 134156727763122) (lf 128655343566906)) (node (lf 1062952877965000844) (lf 14295916693) (lf 3195139) (lf 1062952877965000844))) (node (node (lf 109961364447366) (lf 66524816023607) (lf 194620672491619) (lf 3440993)) (node (lf 963853893275631750) (lf 106115489988768) (lf 1639378441600868428) (lf 105563317338136)) (node (lf 30239724199943) (lf 663623) (lf 139104664576213) (lf 131955757547606)) (node (lf 35737416622097) (lf 119311441649815) (lf 3178789) (lf 35737416622097))) (node (node (lf 10537279629) (lf 136351858475160) (lf 128108608413863) (lf 3391851)) (node (lf 32437539397651) (lf 127008023060679) (lf 16040911023) (lf 128653330300956)) (node (lf 7046766631) (lf 131955422757064) (lf 136905574121688) (lf 133056611369066)) (node (lf 132504104607889) (lf 8120901717) (lf 3522863) (lf 132504104607889))) (node (node (lf 3422740499) (lf 1548349) (lf 13282160193960348811304) (lf 3252619)) (node (lf 1286173) (lf 14564335817) (lf 1085498367650955440) (lf 2064508)) (node (lf 15772115115) (lf 120410819158163) (lf 139104597409980) (lf 15772115115)) (node (lf 133602945163411) (lf 6107586587) (lf 3375425) (lf 133602945163411)))) (node (node (node (lf 581639) (lf 100617327796375) (lf 630813) (lf 3293523)) (node (lf 47832447000599) (lf 1581121) (lf 1071986469458690250) (lf 102264245534736)) (node (lf 106113677893785) (lf 7315497035) (lf 68727597867123) (lf 138550948364346)) (node (lf 3288719399) (lf 1098997070630109332) (lf 3326211) (lf 3288719399))) (node (node (lf 614411) (lf 66524816023605) (lf 15705358563) (lf 3539297)) (node (lf 84122774184073) (lf 1679561) (lf 139104127639757) (lf 128653061865496)) (node (lf 10847144907794660253702) (lf 663629) (lf 138554908754132) (lf 126458467762266)) (node (lf 62126769446953) (lf 999917878962176198) (lf 3309861) (lf 62126769446953))) (node (node (lf 385041) (lf 1414163272303001642) (lf 1071984270166999206) (lf 3244397)) (node (lf 10404368996933625331722) (lf 117661167575174) (lf 62129722499121) (lf 138548935098396)) (node (lf 1400875) (lf 63227757764691) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 63225610018867) (lf 8120901657) (lf 3309875) (lf 63225610018867))) (node (node (lf 5570453523) (lf 33539064504349) (lf 132506789404873) (lf 3506553)) (node (lf 103914654638221) (lf 15638012041) (lf 64329148424243) (lf 117659958689846)) (node (lf 129204361715851) (lf 133605361344659) (lf 8658067577) (lf 129204361715851)) (node (lf 133053390676114) (lf 122610245066955) (lf 3522881) (lf 133053390676114)))) (node (node (node (lf 11208302727) (lf 828762948696850582) (lf 14967062742) (lf 3473751)) (node (lf 100615582834835) (lf 35737953509409) (lf 1071985919098699946) (lf 128652524994576)) (node (lf 105563922071704) (lf 14027432139) (lf 68727329415221) (lf 128655746220096)) (node (lf 1071953480082866342) (lf 47834326425623) (lf 3514795) (lf 1071953480082866342))) (node (node (lf 13624254603) (lf 66524279021593) (lf 57731273482311) (lf 3359079)) (node (lf 119307280490633) (lf 1630279) (lf 16980517101) (lf 138548666662936)) (node (lf 127005338427527) (lf 925777) (lf 66528305946681) (lf 136354072559706)) (node (lf 11879702673) (lf 999917328870719638) (lf 3309863) (lf 11879702673))) (node (node (lf 5436219409) (lf 103916399648939) (lf 1908841) (lf 3375473)) (node (lf 120407060603019) (lf 5973286983) (lf 13577380161132188794928) (lf 1572928)) (node (lf 58827831861259) (lf 63227757748243) (lf 8389566525) (lf 138555109113976)) (node (lf 63225878470707) (lf 136903762043081) (lf 3473719) (lf 63225878470707))) (node (node (lf 10403111059) (lf 68723839311901) (lf 136355080093896) (lf 3391869)) (node (lf 846764701413228684) (lf 7181393995) (lf 1666395641519685682) (lf 131953610063926)) (node (lf 1400973) (lf 1744981) (lf 8658034801) (lf 1400973)) (node (lf 4094107701) (lf 122060489244826) (lf 3227973) (lf 4094107701))))) (node (node (node (node (lf 1138823) (lf 31339772796951) (lf 745549) (lf 3162443)) (node (lf 14161436819) (lf 16980091067) (lf 1630362445917470794) (lf 3441023)) (node (lf 35736342732817) (lf 129207314784459) (lf 133605898215603) (lf 117660227125306)) (node (lf 1548429) (lf 958549) (lf 1056833) (lf 1548429))) (node (node (lf 84122371432583) (lf 66524279136309) (lf 1585337443484827680) (lf 3244381)) (node (lf 118209782145171) (lf 869298094524989600) (lf 68727060930637) (lf 1245208)) (node (lf 30239724216359) (lf 1062963875027697804) (lf 13724936103172250435636) (lf 119861129461846)) (node (lf 1450033) (lf 122610110882003) (lf 3244315) (lf 1450033))) (node (node (lf 86321394720907) (lf 136902151184537) (lf 1612345298024710182) (lf 3309929)) (node (lf 7969822190145161576584) (lf 5839052807) (lf 16175194287) (lf 117658213859356)) (node (lf 126456052375686) (lf 7583965201) (lf 13872528070709319761976) (lf 136354877866086)) (node (lf 12953460881) (lf 5973401625) (lf 3359023) (lf 12953460881))) (node (node (lf 936845490254913672) (lf 103366643761306) (lf 66527500754985) (lf 3277173)) (node (lf 981886983818403986) (lf 14027399367) (lf 1085498367919587504) (lf 1966192)) (node (lf 11745452171) (lf 133605092925651) (lf 16980541628) (lf 11745452171)) (node (lf 11289920815357093109778) (lf 977398781112287384) (lf 3391803) (lf 11289920815357093109778)))) (node (node (node (lf 1105927) (lf 1396146124410372118) (lf 1024085) (lf 3490127)) (node (lf 116558434312338) (lf 139101174472861) (lf 131407546245323) (lf 85771570872336)) (node (lf 4362346521) (lf 128656552321162) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 1433647) (lf 16443449557) (lf 3260675) (lf 1433647))) (node (node (lf 1138699) (lf 66524279136297) (lf 194621209362531) (lf 3473761)) (node (lf 963870386017198226) (lf 106115221553312) (lf 139104396091627) (lf 117657945423896)) (node (lf 56628540203047) (lf 614471) (lf 139104933028053) (lf 133055269191766)) (node (lf 62126769446959) (lf 122609976631495) (lf 3195173) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 136352328261784) (lf 131407143526567) (lf 3457387)) (node (lf 50031738724379) (lf 118210990497927) (lf 1080995317913796782) (lf 131951865233436)) (node (lf 3825606697) (lf 114912656949392) (lf 136905574121656) (lf 136355146301546)) (node (lf 1080969475564880016) (lf 5973385241) (lf 3211569) (lf 1080969475564880016))) (node (node (lf 5570224147) (lf 35738222026805) (lf 13282196222757367775272) (lf 3375481)) (node (lf 33537319477275) (lf 15638077641) (lf 1085497268139327664) (lf 136351119769646)) (node (lf 15771984011) (lf 133605361377491) (lf 3129472) (lf 15771984011)) (node (lf 133603213598867) (lf 6107521051) (lf 3440961) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 1024029) (lf 3342675)) (node (lf 47832446984211) (lf 35738222010417) (lf 1071986469458690218) (lf 105562780467216)) (node (lf 106113677893777) (lf 663629) (lf 66528306159701) (lf 117660629778496)) (node (lf 1360113478899417126) (lf 1761367) (lf 3350935) (lf 1360113478899417126))) (node (node (lf 2885902347) (lf 35737953443865) (lf 16242229475) (lf 3162467)) (node (lf 101715631349911) (lf 1745097) (lf 16980484331) (lf 131951596797976)) (node (lf 10847144912192706764806) (lf 7583965261) (lf 138555110105300) (lf 128657491050586)) (node (lf 62126769446929) (lf 999917878962176150) (lf 3326245) (lf 62126769446929))) (node (node (lf 385035) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3309933)) (node (lf 102814874558611) (lf 126457260597382) (lf 62129454063665) (lf 1425454)) (node (lf 32438747488267) (lf 63227623530515) (lf 2072701) (lf 138554572243056)) (node (lf 63225878454323) (lf 103972048106303450790821912) (lf 3326259) (lf 63225878454323))) (node (node (lf 10403094675) (lf 68723570860085) (lf 136904835915977) (lf 3187075)) (node (lf 6936696433977169445004) (lf 1663051) (lf 63228563054643) (lf 119858981978166)) (node (lf 129205167022219) (lf 981902380739747986) (lf 8658067569) (lf 129205167022219)) (node (lf 3825639475) (lf 122610245001371) (lf 3547567) (lf 3825639475)))) (node (node (node (lf 11208417415) (lf 101167352037526) (lf 729169) (lf 3490135)) (node (lf 118207768879251) (lf 11806492703664571351088) (lf 1941613) (lf 131951059927056)) (node (lf 105563922071696) (lf 15906480331) (lf 68727597867093) (lf 131954281152576)) (node (lf 1071953480082866342) (lf 1540279456911474758) (lf 3547567) (lf 1071953480082866342))) (node (node (lf 11476885643) (lf 94298575369917379513745432) (lf 57731273482279) (lf 3424615)) (node (lf 119309428072601) (lf 5839069255) (lf 16175177933) (lf 1277980)) (node (lf 127005875298439) (lf 663569) (lf 66527500640313) (lf 138553095848026)) (node (lf 16174686383) (lf 1777753) (lf 3326247) (lf 16174686383))) (node (node (lf 792721505079361672) (lf 103916399648923) (lf 66528037642343) (lf 3457393)) (node (lf 120409073885339) (lf 7047028807) (lf 13577380161131920359472) (lf 1753174)) (node (lf 1342104577880973322) (lf 63228026183699) (lf 8389500989) (lf 1342104577880973322)) (node (lf 63225610002451) (lf 119311441666201) (lf 3506487) (lf 63225610002451))) (node (node (lf 12013723795) (lf 12953559227) (lf 136355549880520) (lf 3416479)) (node (lf 846763051944411276) (lf 6107521035) (lf 1666395090623021106) (lf 133053121708086)) (node (lf 1941675) (lf 696403) (lf 1056889) (lf 1941675)) (node (lf 7852204085) (lf 122060489179290) (lf 3260741) (lf 7852204085))))) (node (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 1024091) (lf 3342667)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 1630362445917470762) (lf 3473791)) (node (lf 2214830097) (lf 120410282221707) (lf 134156727894226) (lf 119859250413626)) (node (lf 1941693) (lf 14564368595) (lf 3162371) (lf 1941693))) (node (node (lf 110511187435657) (lf 35737953558569) (lf 1859683) (lf 3318163)) (node (lf 118209782145159) (lf 106115490054320) (lf 1639371844329750604) (lf 100065759117336)) (node (lf 56628003282983) (lf 5436432455) (lf 139104933028083) (lf 126458199326806)) (node (lf 35737416622121) (lf 122610110881991) (lf 3277083) (lf 35737416622121))) (node (node (lf 9731940491) (lf 105565532897432) (lf 131407277777123) (lf 3342697)) (node (lf 7969822190145161560200) (lf 6912794631) (lf 16040943847) (lf 119857237147676)) (node (lf 3288670247) (lf 132505178579089) (lf 136905641238745) (lf 138553901154406)) (node (lf 16174817457) (lf 66526426882121) (lf 3408175) (lf 16174817457))) (node (node (lf 1204243) (lf 846779546229620890) (lf 66528037642313) (lf 3309941)) (node (lf 981886983818403978) (lf 14564270279) (lf 8892402629997261095088) (lf 1982578)) (node (lf 15772016811) (lf 118211795902611) (lf 16980476092) (lf 15772016811)) (node (lf 102816619585683) (lf 1117012018828214424) (lf 3522875) (lf 102816619585683)))) (node (node (node (lf 188423) (lf 101717107957927) (lf 696349) (lf 3539279)) (node (lf 116558702747794) (lf 16980091037) (lf 130307900334251) (lf 1179664)) (node (lf 4362346513) (lf 1679437) (lf 133605831098546) (lf 133053390143546)) (node (lf 26941189349415) (lf 14564368533) (lf 3285391) (lf 26941189349415))) (node (node (lf 221195) (lf 66524279136281) (lf 194621209395299) (lf 3490145)) (node (lf 1253401) (lf 630857) (lf 132507057873101) (lf 119856968712216)) (node (lf 56628003266567) (lf 183623811153990) (lf 138555110105330) (lf 136353804124246)) (node (lf 62125695688721) (lf 122609976631447) (lf 3227941) (lf 62125695688721))) (node (node (lf 139275) (lf 1531963) (lf 127008828350631) (lf 3539307)) (node (lf 50031738707987) (lf 127007083520135) (lf 1974385) (lf 133051376877596)) (node (lf 7046832169) (lf 1728595) (lf 136905573990584) (lf 138554169589866)) (node (lf 1466419) (lf 8120901705) (lf 3162419) (lf 1466419))) (node (node (lf 3422773267) (lf 35738222026781) (lf 13282196226605859799080) (lf 3424633)) (node (lf 2214830107) (lf 15638143177) (lf 1990771) (lf 102266795671606)) (node (lf 102816082649227) (lf 120410953375891) (lf 1958111) (lf 102816082649227)) (node (lf 102266796662930) (lf 50033349713947) (lf 3473729) (lf 102266796662930)))) (node (node (node (lf 4764917767) (lf 101167352135846) (lf 12839492371139302883356) (lf 3359063)) (node (lf 47832446984199) (lf 35738222010401) (lf 1071986469458493610) (lf 119856431841296)) (node (lf 106113677861009) (lf 7315529805) (lf 66528306159669) (lf 119859653066816)) (node (lf 131403384971431) (lf 48934106587207) (lf 3449251) (lf 131403384971431))) (node (node (lf 10403029131) (lf 66524816023593) (lf 16242262243) (lf 3309923)) (node (lf 119307817394325) (lf 1745101) (lf 15906726093) (lf 133051108442136)) (node (lf 100617059360903) (lf 663625) (lf 2039929) (lf 131956025983066)) (node (lf 11216124826914795094032) (lf 972895731106496662) (lf 3162407) (lf 11216124826914795094032))) (node (node (lf 385031) (lf 1414163272302936090) (lf 1071984270166769830) (lf 3342701)) (node (lf 120407060603027) (lf 1646665) (lf 13577380161132188991568) (lf 1490998)) (node (lf 58827831894059) (lf 63228026216531) (lf 8389566573) (lf 136355683172466)) (node (lf 63225475784723) (lf 136903762043093) (lf 3408183) (lf 63225475784723))) (node (node (lf 12013707411) (lf 68723570860061) (lf 136905372803273) (lf 3219847)) (node (lf 720662262378037388) (lf 6107537483) (lf 1666395641519816786) (lf 126456051843126)) (node (lf 1450155) (lf 1089988771796639890) (lf 1056893) (lf 1450155)) (node (lf 4094074931) (lf 120410684874907) (lf 3178821) (lf 4094074931)))) (node (node (node (lf 13355901063) (lf 100617260679318) (lf 729121) (lf 3539287)) (node (lf 100615582834823) (lf 11806492703664571351072) (lf 68727060930667) (lf 136349106503696)) (node (lf 434217) (lf 13758980237) (lf 68727597867061) (lf 133053792796736)) (node (lf 130853696299178) (lf 1540279456911474710) (lf 3383707) (lf 130853696299178))) (node (node (lf 13624369291) (lf 106115288719513) (lf 1612345848116297798) (lf 3457383)) (node (lf 7969714099905612644488) (lf 6912811079) (lf 16980484301) (lf 100066027552796)) (node (lf 100067236438150) (lf 7583965261) (lf 13872528070710125199448) (lf 128658296356966)) (node (lf 106114751783057) (lf 5973401685) (lf 3162411) (lf 106114751783057))) (node (node (lf 936836693155217544) (lf 102816351084699) (lf 62129454243913) (lf 3482023)) (node (lf 120409073868947) (lf 5973352521) (lf 132507057856721) (lf 1785946)) (node (lf 1342130966160039946) (lf 12470404365078758055954) (lf 14020102025498824900668) (lf 1342130966160039946)) (node (lf 63225878437907) (lf 136903762043033) (lf 3522871) (lf 63225878437907))) (node (node (lf 14161207443) (lf 106115557187741) (lf 1925227) (lf 3359103)) (node (lf 846764701413179532) (lf 7181262859) (lf 134706483716307) (lf 136351656640566)) (node (lf 1548465) (lf 7852433491) (lf 8658034753) (lf 1548465)) (node (lf 7852236853) (lf 120410617757850) (lf 3293509) (lf 7852236853))))) (node (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 745501) (lf 3359055)) (node (lf 86321931657363) (lf 12953559197) (lf 1630362445917274154) (lf 3506559)) (node (lf 4362346525) (lf 129207314768011) (lf 134156727894194) (lf 126456320278586)) (node (lf 1941645) (lf 16443416787) (lf 3187075) (lf 1941645))) (node (node (lf 109960827576454) (lf 35737953558553) (lf 63229100089443) (lf 3375457)) (node (lf 819738705199775878) (lf 106115490054304) (lf 1639378441399517260) (lf 102264782405656)) (node (lf 56628540153895) (lf 663627) (lf 136905641320661) (lf 128657222615126)) (node (lf 62125695688745) (lf 122610110881943) (lf 3293467) (lf 62125695688745))) (node (node (lf 10537246859) (lf 136352328261814) (lf 131407277777063) (lf 3359083)) (node (lf 1269787) (lf 12027736550504451858438) (lf 16040943791) (lf 126454307012636)) (node (lf 3825541159) (lf 132505178546321) (lf 136905641238713) (lf 131957099724906)) (node (lf 16174686353) (lf 66526426882073) (lf 3457327) (lf 16174686353))) (node (node (lf 1812127763) (lf 102816283967642) (lf 66528037642281) (lf 3342709)) (node (lf 981886983751221386) (lf 15638012103) (lf 1085498367919390896) (lf 2031736)) (node (lf 12550758539) (lf 133605361361107) (lf 139104597409980) (lf 12550758539)) (node (lf 133603213631667) (lf 1794139) (lf 3350935) (lf 133603213631667)))) (node (node (node (lf 319495) (lf 101717107957911) (lf 1024077) (lf 3162451)) (node (lf 1237015) (lf 1135012671898730652) (lf 130307900137643) (lf 100065222246416)) (node (lf 88521223381137) (lf 630859) (lf 2007157) (lf 136351925076026)) (node (lf 3288719403) (lf 16443416725) (lf 3293443) (lf 3288719403))) (node (node (lf 352267) (lf 35737953542169) (lf 133606435250403) (lf 3514795)) (node (lf 31338296188951) (lf 178126521466952) (lf 16175177963) (lf 126454038577176)) (node (lf 56628540137479) (lf 1712209) (lf 136355885498580) (lf 138552827412566)) (node (lf 35737416572945) (lf 122609976533143) (lf 3260709) (lf 35737416572945))) (node (node (lf 139271) (lf 33539064487979) (lf 1071984270166999238) (lf 3178861)) (node (lf 50031738707979) (lf 127008023044231) (lf 62129722695729) (lf 136349911810076)) (node (lf 7046897705) (lf 50033618231379) (lf 136904768684216) (lf 133057014022256)) (node (lf 32439284441139) (lf 5973286937) (lf 3277107) (lf 32439284441139))) (node (node (lf 5570256915) (lf 68723839311931) (lf 136905372803303) (lf 3449251)) (node (lf 4093911069) (lf 14564270217) (lf 64329148555315) (lf 105565330604086)) (node (lf 129205167055019) (lf 133605092909203) (lf 1949918) (lf 129205167055019)) (node (lf 133053122240658) (lf 1558295504352788506) (lf 3506497) (lf 133053122240658)))) (node (node (node (lf 10134560903) (lf 101167352135830) (lf 14967070935) (lf 3424599)) (node (lf 10256632912558071889926) (lf 35738221944865) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 88521156264080) (lf 893005) (lf 68727329415253) (lf 126456722931776)) (node (lf 96768768688294) (lf 48934106488855) (lf 3482023) (lf 96768768688294))) (node (node (lf 11476770955) (lf 66524816023577) (lf 1892455) (lf 3342691)) (node (lf 101715094446217) (lf 14228750536) (lf 139104396091597) (lf 136349643374616)) (node (lf 127005875364007) (lf 7583965257) (lf 66528306077785) (lf 133055537627226)) (node (lf 12953460911) (lf 999917878962077846) (lf 3211559) (lf 12953460911))) (node (node (lf 1187857) (lf 1414162721943142426) (lf 1071983720075411622) (lf 3285391)) (node (lf 102814874558603) (lf 5436416071) (lf 13577380161132188991536) (lf 1523770)) (node (lf 58827026554891) (lf 50033618214931) (lf 68727329366077) (lf 138554706460786)) (node (lf 32439284424723) (lf 119311441764505) (lf 3424567) (lf 32439284424723))) (node (node (lf 14161191059) (lf 68723839311925) (lf 131957033582792) (lf 3375485)) (node (lf 846764701413228692) (lf 7181279307) (lf 1666395641519816754) (lf 128655075131446)) (node (lf 1548459) (lf 1089990970819895442) (lf 8658067521) (lf 1548459)) (node (lf 7852171315) (lf 122060489244874) (lf 3195205) (lf 7852171315)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 663585) (lf 3211609)) (node (lf 118207768879239) (lf 11806492703664571285536) (lf 62129722712141) (lf 138548129792016)) (node (lf 19596214312) (lf 15906513101) (lf 13724918087124272185396) (lf 136352327729216)) (node (lf 130853696299174) (lf 1540279456911376406) (lf 3277079) (lf 130853696299174))) (node (node (lf 13624500363) (lf 136902151184567) (lf 1612345848116297766) (lf 3506535)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 16175194347) (lf 102265050841116)) (node (lf 126456052433063) (lf 7583965257) (lf 13872528070710125199416) (lf 131956831289446)) (node (lf 132504104607919) (lf 5973401673) (lf 3244331) (lf 132504104607919))) (node (node (lf 936845489248239752) (lf 103366643826858) (lf 62129454243881) (lf 3391859)) (node (lf 120409073868939) (lf 7047094345) (lf 132506789224625) (lf 1884262)) (node (lf 1342130966965346314) (lf 12470512453668838203410) (lf 16980541676) (lf 1342130966965346314)) (node (lf 11289668611578937106450) (lf 136903762026649) (lf 3211577) (lf 11289668611578937106450))) (node (node (lf 12013756563) (lf 139101174472891) (lf 59930565173323) (lf 3383707)) (node (lf 1318945) (lf 58829979607051) (lf 134706483716275) (lf 138550679928886)) (node (lf 1450125) (lf 729173) (lf 1056881) (lf 1450125)) (node (lf 1499191) (lf 999919527894007962) (lf 3342661) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada3adc3390659 0x19fc31c475d85d2 0x1d7e1e886ae8c73 0x19fc2f4476188b6) (w 0x1d441e886b28ec7 0x17c62cd85f08ecb 0x19b23afc75f0e85 0x1da62f587678cde)) (q (w 0xada3b5c42f089d 0x19fc2e1476d87b6 0x19b433786288b87 0x14f2336c4230c53) (w 0x19f42b5476f88b6 0x19fc33e459d8b3a 0x1dce2b586270ee3 0x19fc2f047758846))) (q (q (w 0x1cfc1a186968bc3 0x1b8c1a1868c8eef 0x17f431285b08ef3 0x18f23bdc2af023e) (w 0x1df6221863d8b2e 0x15ac3b8c7710cd5 0x85a3c0c76f0eff 0xc643ae4783843e)) (q (w 0x19f433f86588ebb 0x19423c2c56b09b6 0x129c2d687878cd2 0x1e1c2fc4789823e) (w 0x682253c2af094e 0x4ac0c9478782de 0x27409a821a8f17 0x1e3e0d582a08f1b)))) (q (q (q (w 0x1e4639a84070d95 0x1a223c9c6870ad5 0x1b2a3cac56b0b36 0x424211479784da) (w 0x27c1db47998686 0x1e761e087748f37 0xa84211853b09b5 0x1e7e2f486270cb2)) (q (w 0x17323d0c1eb0011 0x7842d485cd8ce6 0x8a410247a3823e 0x1e9e137829a8f4b) (w 0x15c428e82730ab9 0x69c23384d68f53 0xb8c17483b68f57 0x1ebe17182d28f5b))) (q (q (w 0x5943d8c1bb0339 0x5dc0bd85608f67 0x1ede25584e08f6b 0x9823dcc3dd0a9d) (w 0xa2c37447bb850a 0x18bc31647bd8db2 0x18222f7c5ef0c5b 0x18bc30546098cba)) (q (w 0x16562ca85d68c17 0x3542ebc0d90011 0x178e33d85e28f7f 0x1f0606980d70011) (w 0x1f0e153817d0555 0x1772341c6830ad5 0x60415447958f2a 0x1db23e2c2890aca))))) (q (q (q (q (w 0x165c2e3476d87ae 0x39400380e28b8f 0x3962cc85da81c7 0x18522ccc66f0c2d) (w 0x166c2e445db8cfe 0x18560b1819c8b93 0x185e14481b70551 0x1b9a3e3c1370439)) (q (w 0x176c31347c98782 0x1f3633d86788f97 0x85a3e7c3dd0a99 0x9ec37647d18482) (w 0x78c2c685ce8fa7 0x17d4157458d8b5e 0x47c2c985b28b9f 0x16ce0b681a08b27))) (q (q (w 0x97a3eac5250a99 0x1f5e13d82a502ea 0x97a3ecc27f04c1 0xeca3edc2610076) (w 0x6fc15247dd86da 0x1f8629285068fbf 0x67a3f1c42f0925 0x19fc30347e5826e)) (q (w 0x1d1423787528c0f 0x15fc23786e28fcf 0x11bc39247e98dbe 0x15ec37347eb8e52) (w 0x1fbe2bd86fc8fdb 0x1023f8c1c50551 0x4dc0d047f381c6 0x1d041aa87308feb)))) (q (q (q (w 0x9bc13686d08fef 0xa7c3b1867c8ff3 0x1d8e13c867d8ad6 0x16ca3fdc45b0881) (w 0x109c37045b38ada 0x1d0a3ffc6e50ffb 0xd941d948018af6 0xbac23c436587ae)) (q (w 0x1a1a401c4e709c6 0x15ec3a846878c5e 0x79410b48058afe 0xbb427448078132) (w 0x165c32d480985d2 0x5dc0c284949017 0x191e33f8646901b 0x198233fc1a90541))) (q (q (w 0xdc02d46618cde 0x203e0b0819c806f 0x16a4408c6730b09 0x55c409c11f0002) (w 0x205e2898540902b 0x1b9a40cc3d10a81 0x19ec32f481b8a22 0x20762f4829e8cbf)) (q (w 0x207e3a582290e31 0x84a40dc81b0dd1 0x16140004821839a 0x143c2ae45858b0e) (w 0x208e28884f88b0f 0x209611382290d6d 0x1bae38781550dd5 0x20622cdc59b0bc9)))))) (q (q (q (q (q (w 0x4ac22145e5845a 0xec01e84989033 0xd0c0d684da904f 0x20ae25584929053) (w 0x157a2cbc5970bd9 0x165c32d482d8a1e 0x9a42b145978542 0x136a418c50f105f)) (q (w 0x12ac2af48338686 0x20de11486d8906b 0x20b241cc38b0a5d 0x20f627a883b8936) (w 0x192a41fc50f0ac5 0x6040ce464b8cba 0x5dc0be819c9083 0x157a422c5651087))) (q (q (w 0x76412948478a5e 0x212e0aa84869093 0x1754324c67b0c91 0x213e1c38374909b) (w 0x1592428c4270911 0x166c12848538936 0x215e095820490ab 0x17d4307c6730c1d)) (q (w 0x216e22c843c90b3 0x1362301c6730c05 0x544133485d8346 0x2186116871e90bf) (w 0x18ea431c49d09b1 0x9d4360463b8cde 0x219601d819c8cdf 0x872433c47909c1)))) (q (q (q (w 0x14c42a44869839a 0x1c5c213871890d7 0x20f641e848290db 0x87c437c4590a9d) (w 0x21ce23b854890e3 0x87243ac64b090d 0x68c15548778282 0x440885f490f3)) (q (w 0x131c21845f5855e 0x75c40948118992 0x79c10e487b839e 0x21fe0f3826690fb) (w 0x1592440c27b04c5 0x160c390488384d2 0xb9416848858aea 0x22261a18422910f))) (q (q (w 0x1e6a445c36b0765 0x163408f488d8eda 0x1f8e26287e28b1b 0x1502447c1e70a19) (w 0x14443b8c56b0ee2 0xbd417d85f49123 0xfdc01e830a85eb 0x6142af42fb87f2)) (q (w 0x15dc13c829c9127 0x14be280852e912b 0x225e22c850f0a79 0x13a244cc49d0905) (w 0x22762b6889b88de 0x227e1cf87cb0845 0x17d2450c111054d 0x15aa1a7c357069e))))) (q (q (q (q (w 0x197632e83578d0a 0x68c342c45909d1 0x228e11b82a10a86 0x2296274818109c1) (w 0x116c1e8866d0a85 0x229e0f385068cdb 0x1414454c4b30a65 0x22b63ca82069157)) (q (w 0x39610380e50c35 0x21fa457c33909a9 0xcd421148b182e6 0x22d61f384189167) (w 0x15aa45bc28b054d 0x19e433d86818d02 0x1a1c30d46798aba 0x1a1e1cf867b8ad6))) (q (q (w 0x228245cc17b0931 0x17fc15748bb84fa 0x22f614588a08bff 0x186a45fc2b50611) (w 0x5cc3d0461b8c5e 0x230e197832c9183 0x95c462c59b0d11 0x17cc2ee48c78ad6)) (q (w 0xec400e83b28bbb 0x232613a82528be7 0x232e2f982d30761 0x196a466c33909b1) (w 0x197626a865b8cba 0x85410b801b0281 0x234625f856e919f 0x10f23bfc77f0a85)))) (q (q (q (w 0x19ec1cd48d388b6 0x235e03e821691ab 0x158a46cc4c50add 0x236e29288939126) (w 0xb422fcc5f9055d 0x23762278451003e 0x152246fc47b089d 0x14942af48e188de)) (q (w 0x239618183f691c7 0xaba473c4770a9d 0x14cc28248e98bfa 0x18a6314853c91d7) (w 0x11b2476c34509cd 0x23be21e84430292 0x153242cc859055d 0x18bc31048f187be))) (q (q (w 0x18be462856a8c43 0xc221c8c0890721 0x23162498491007e 0x17f431286530949) (w 0x18bc12945fd855e 0x23ce0e388028ca7 0x1d6a47ac2c10659 0x11bc27048f78582)) (q (w 0x23ee090843e91f3 0x85247ec2270541 0x23247fc2170036 0x15e43b7490180ea) (w 0x1f4e11e87d28edf 0x1fb21b2c09b06c9 0x15ec2f247e98fd2 0x1ece26187b28bcb))))))) (q (q (q (q (q (q (w 0x1eaa3ccc57f0f31 0x15fc44447ab8af2 0x1d8e2bb87629113 0x1e7a336c57b0cd9) (w 0x163c000479f8afa 0x16462c880008b1f 0x22c4c5890001 0x16a408f40018b16)) (q (w 0x16a62d5811e8b17 0x47a2d5c5ad023d 0x16c408f45ad8b5e 0x16be2fb82ae823f) (w 0x15aa157c5fb055d 0x19cc319456b8d12 0x17de33986008b63 0x16d22d0c6730b41))) (q (q (w 0x19cc2de45b58ce6 0x162633a85888b7b 0x16ba2d4c6750b51 0x19a42d545af8cea) (w 0x17e633485f88b57 0x16b2000c6570001 0x195c15745ad8cae 0x169e31285a6855f)) (q (w 0x163a2fdc6250c21 0x1894474458f8c4a 0x16ee2f385ba8c03 0x16422e9c5e70ba5) (w 0xe1c29745918bce 0x179e2bb87a68a5f 0xdca308c13b03d9 0x18960418009059e)))) (q (q (q (w 0x13a2319c2f911e9 0x32c464447988f2 0x1574149853e8caf 0x202c3e6866b09ae) (w 0x19a61ab86810b3a 0xa72339c0190281 0x20c283467584da 0xb743bd468986e6)) (q (w 0x1184231877a85bb 0x1403e88768f4f 0x23260bb82608f9b 0x23d604088e984ce) (w 0x1362481c59d0bd1 0x12dc433465b8cb6 0x141c1c3850c90cf 0x241e260856e920b))) (q (q (w 0xaa2484c52711c1 0x4ec10d490b850e 0x243e48182a0921b 0x116415087690a85) (w 0x244627384e10346 0x2292489c4bd0ac9 0x9fc2b248a588de 0x196e24e865a922b)) (q (w 0x31c48bc34d07f1 0x79c464887e9233 0x246e10f82a69193 0x139a48ec9030539) (w 0x126c42e491f895e 0x2486048839c90bb 0x190a491c50f09e9 0x190423449258c02))))) (q (q (q (q (w 0x1e400449278b52 0x24ae251877a9253 0x1352496c27b0551 0x166c32b492f893a) (w 0x24c629588928caf 0x1532499c52b0abd 0x9bc33e49358a1e 0x24e611f854e926f)) (q (w 0xee23e6c0830f99 0xa342b2493b8572 0x24fe0be84e6927b 0x1592163c011058d) (w 0x109427d49418516 0x14a41b183909287 0x25162c986548723 0xdda4a3c10b0539))) (q (q (w 0x1f61db83b100fa 0x113a252c6510949 0x252616484c108e2 0x18024a5c42509ed) (w 0x724154494d861a 0x2546164844e929f 0x254e17382e309c1 0x255627382eb09c5)) (q (w 0x1e6a163c2c70659 0x13143b5479b859e 0xb0c006839e8ed7 0x255e21784908587) (w 0x68c33e4959898a 0x150c0fd852092b7 0x14a41b1850492bb 0x25764ae853c92bf)))) (q (q (q (w 0xcb24b0c0a1076d 0xbea4b1c313061e 0x16424b2c56d097e 0x259e1968031001a) (w 0xe6c1cf806b06bd 0xd7c4b3861292d3 0xd7e1cd839f00d6 0x1052309c85912d1)) (q (w 0xd7220ac5f90c46 0x188e27b84f500e2 0x216625683030921 0x175a4b5c4170add) (w 0x105c1fb83fb06da 0x25b604f83b88baf 0xc0619680310601 0x1eda4b7c31d00b9))) (q (q (w 0xdb400447b7897e 0x129e18b84a692e3 0x124a4b9c45b09aa 0x12ac2b2897582ee) (w 0xc3c2414977897e 0x164c3224979862e 0x25f60fc859292f7 0x25fe06f830707f9)) (q (w 0x10bc4c0c8b912ad 0x115c17384509307 0x261e06d8260930b 0x5cc4c4c0d704c5) (w 0x262e043808482e7 0x26361fd808106e9 0x263e184800706e5 0x23d24c8c2c10735)))))) (q (q (q (q (q (w 0x5a424c48f58106 0x26560b482629327 0xcce19984a309a9 0x7344cbc34d09f1) (w 0xc2e18583fa9333 0xbec1ba80070102 0x26760f382149337 0x20c63b888310539)) (q (w 0x572248c8b90921 0x173a0aec5ab0b7e 0xc3c45cc3010c06 0xce447b83bf0582) (w 0x8fc152430f86fe 0x26860c18060933f 0x20f24d1c01f0279 0xfe41fd834d05e6))) (q (q (w 0x11444d1844e907b 0x26960f8821c9347 0xa82452c4c11149 0x11d415b49a7843e) (w 0xf641ea82b69353 0x2546239895087b3 0x26ae22782e511b9 0x26b61f083df056d)) (q (w 0x26be12182871141 0x21aa4d8c2430555 0xfda435c2b308ea 0x90c2a7498d931a) (w 0x26d6137829c9367 0xdb44dbc0d507f1 0x26ee137829e9373 0x20824dec40b0bfd)))) (q (q (q (w 0x126c4a04821843e 0x27061418564937f 0x1fc0f749c38966 0x271e12f89c584c6) (w 0x13d24e4c4c50865 0x109c4e5c6830cc2 0x273e0f2821c939b 0x24f24e8c34d0769)) (q (w 0xbcc24b49d38966 0x275e07f805c93ab 0x15a2489c28d1225 0xd544c849d9851a) (w 0x97a4eec67b13b7 0x14324efc1e702d2 0x126c2b049e186e2 0x243604e890c93c7))) (q (q (w 0x24ba4f2c1e704c1 0x9dc2c9492f8672 0x27a6024805a93cf 0x238a4f5c4b90ac1) (w 0x14124f6c2b7096e 0x9ec15246898d12 0x6d42d485ca93df 0x172e2378140836b)) (q (w 0x3ca4f8c4b30ac1 0x24824f9c10f0092 0x9044d149218786 0x24c415b49f58a9e) (w 0x24ce49982b69263 0x164a2a8c50f0aa1 0x49c21f49f78362 0x13c4103412788c6))))) (q (q (q (q (w 0x27ee0f987a293f3 0xaa24fec23f054d 0x37c45849ff8386 0xdbc05183b29403) (w 0x281629385049407 0x27d2272c49b09c9 0x19924fac56d08de 0xf042114a078c02)) (q (w 0x282e16f843c9413 0x26da0acc1590911 0xbb446f49b786e2 0x18a42114a0d889e) (w 0xad425b88468c53 0x150c26982a0941f 0x18b43b385e90846 0x134e3c986830b3a))) (q (q (w 0xe6a508c3550739 0x73410a4a1386aa 0x77c2e985fe942b 0x159250bc1f70ba7) (w 0x286e25c8a198512 0x158250ec59b04a9 0xe2c2984a1f8302 0x10fa511c54b1443)) (q (w 0x24aa512c121084a 0x237a513c51d0a36 0x16f40af4a29885e 0xa1435e4a2b8b16) (w 0x28b620284070dfe 0x1bf2517c16d04c5 0x240c2f34a31846e 0x28d60a8819c9467)))) (q (q (q (w 0x119c4954a3784aa 0x1b43d14a3988ca 0x8c413b829c9477 0x28fe0d2858a947b) (w 0x2906135822f0539 0x2072521c1a5023d 0x98a40ec59d04da 0xe142824a4581b6)) (q (w 0x7040ce4a478716 0x292e2178a469493 0x682526c38506e5 0xc220d0c19f02ea) (w 0x293e24c84930636 0x242a4aeca0712b9 0x7ac1304a078386 0x3e403980fc94a3))) (q (q (w 0x294e0c0856480e7 0x1fc12f4a5582fa 0x60c07b4a5784c6 0x41435d4a5981ea) (w 0x296e13a86ba820b 0x200a52ec17b0339 0x7b42864a5f8376 0xecc17282d294c3)) (q (w 0x29961b68a638772 0x2982533c36b0a19 0x130c0ce4a6986d6 0x29b609e845694d7) (w 0x204a537c1411349 0x13e2096c12d024a 0x16f42c54a7183b2 0x29d632f84f894e7)))))))) (q (q (q (q (q (q (q (w 0x81253bc5c90325 0x6ac47e4a7983b2 0x29ee0e289ee91fb 0xeda53ec2f30911) (w 0x94253fc2ed05ce 0x12fc2484a81831a 0x2a16288853e9507 0x121a543c28304c1)) (q (w 0x48450a4a8990a6 0x17242cd819304a2 0x1a161978684942b 0x9cc1284a8b8a7a) (w 0x4844344a8d839e 0x2a3e213873290d3 0x1cda548c49d0ab9 0x109c27b4a93884e))) (q (q (w 0x122c1f8856e952b 0x12cc1418560952f 0x141c282808303da 0xc6c24c4a998a4a) (w 0x14434d4a9b8926 0x2a7e028868c953b 0xbb423b4aa180be 0x12d40b484969547)) (q (w 0x20c0f682b70606 0x860558020896b 0x1abc04880e51241 0x82055c7250dea) (w 0x15bc00484c7027e 0x8604183f1060e 0x22e2072c8570da5 0x1bfc19c840b081e)))) (q (q (q (w 0x177430480e50df2 0xb041cd861d0c32 0x131c05586db0776 0xf8417780211326) (w 0xdac25a82d505ca 0x73454c847d07ce 0x7b410f8a47069a 0x14140418aa30a96)) (q (w 0x101437440218a0e 0x1bfa072c6dd0157 0x39209fc6f3080a 0x260a010ca990042) (w 0x13141d1868907e2 0x84523850511b2 0xfc44c981ec8043 0x234425f83a30d12))) (q (q (w 0x14140418a470042 0x12bc24940218a0e 0xf418444b5897e 0x61424c861984c6) (w 0x2a6c15b83670926 0x141c04181ed02d2 0x2a84369461d8a0a 0x141454b868890af)) (q (w 0x24841b586189243 0x124c0c2861d0566 0x7b40b48a9b0932 0x187628385050106) (w 0x215a490ca9f0da5 0x21cc17582f1098e 0x7b40b484b5098a 0x152428385050106))))) (q (q (q (q (w 0x125a523c61d0042 0x5a40c0817d0c32 0x125c01c83088c33 0xdac30c8a47030e) (w 0x187426288730562 0x20c0f68169096a 0x186601085070a0a 0x60c24b83f504c5)) (q (w 0x215a523c169030e 0x5a41fa826302fa 0x1aea1fac08303da 0x15fc4574a97820e) (w 0x125c0c08856915f 0x18643448a4707ea 0x21cc15982f105d6 0x12d430e84c7098a))) (q (q (w 0x842a481ed02d2 0x8628385050106 0x9bc1fac8550ad5 0x17062c785c08c33) (w 0x13240a1485582b6 0x1ec20a1c19d032e 0x27410e47b18986 0x24142994a47826a)) (q (w 0x130c0cc4aa58a0e 0x2aa61068246954f 0x1c4a555c98505a1 0x271a556c7170582) (w 0x5ec2b24aaf8506 0x2ace29788929563 0x12e452fc4c314bd 0x2ade2598492956b)))) (q (q (q (w 0x14b255cc4c702ca 0x101c368452d8aca 0xf443564abb880a 0x18dc2154abd8e72) (w 0xbe41964abf8b26 0x2b0e1b78a629583 0x1152562c1350439 0x104c39d4455898a)) (q (w 0x1d12362cabb0d8a 0x2b1e28885150f4e 0x10c2564c5110e91 0x1582565c4bf0982) (w 0x131c3c34acd8a4a 0x2b3e24e86e08f0f 0x67a568c4130d75 0x13741a44ad38272))) (q (q (w 0x1aea26ec31f05d6 0x101420386e9127a 0x2b5e263880e95ab 0x59425a4ad98302) (w 0x152c551854c95b7 0xe2c15988e695bb 0xb72473cadd0a62 0x13540a581f90626)) (q (w 0xb762b984d70aba 0xc1c56fc0d907f5 0x2b8e2c1890e95c3 0x15b40bd81810331) (w 0x2b9e22d84d695cb 0x9405e4ae98356 0x2bb61428a4495d7 0x138a577c27f0549)))))) (q (q (q (q (q (w 0x2482578c46f0982 0x2482579c3470376 0xd1c57989550986 0x5dc0ce49558972) (w 0x5f454f86d30986 0x382579c4b90aca 0xfdc1fc80e1807a 0x1a8c20b836515eb)) (q (w 0x18a41e083d10db6 0x143c37384e308b2 0xe1c4b2855f070e 0x101c36e89330abe) (w 0xd1415b81070b06 0xa2435d86d915e6 0x1594141828d02fa 0x18a625c832f12aa))) (q (q (w 0x1b7a4aac2f90db9 0xd1c15b49658ffe 0x2bde06d83f895e7 0x19762b9849d0cb9) (w 0x1b8257cc3d91499 0x4740f04afb8cba 0x163c2dc85d10266 0x94412a800f00da)) (q (w 0x17a42e185e10326 0x95208ec1550536 0x4742f485e1005a 0x121208ec1550536) (w 0x101436e41e182aa 0xbb4172876a8bc3 0x1aec13480fa95fb 0x61407d86ba95ff)))) (q (q (q (w 0x2c063748409030e 0x23aa581c41707f1 0x2c0c1848565056a 0x5944d182e705a2) (w 0x20c0f4807f02ee 0x123c21784c5000a 0x24fc2b24b05807e 0xc6431288eb08f6)) (q (w 0x23742478309056a 0x2c1400482cd059e 0x1896262842f007e 0x94452dc0fb14b5) (w 0x1a0446385e3018e 0x1ba42b8817902ee 0xd9c282838f0a52 0xb343128303056e))) (q (q (w 0x10bc36b8b050012 0x73401f81510dce 0x141b9462582d2 0xdbc0044b0585a2) (w 0xc0c5824b07859e 0xdc40044b05856e 0x2c1415882cd118a 0x18942868905160e)) (q (w 0x10bc262848f007e 0x18961838008891f 0x22ac4c7c98f06e2 0x124c15982c9059a) (w 0x10bc262848f1536 0x1fc58182d09157 0x12d423d4b03800a 0x2c0c00482cf11ba))))) (q (q (q (q (w 0xadc482830706ce 0x13142478a9b1156 0x102457f4b03885e 0x15c42ce86770aba) (w 0x1414374850f071e 0xf4168836312be 0x1b7418480030072 0x126c45582b71606)) (q (w 0x131424784931536 0x256201cc6e7085e 0xe44c0430982f6 0x260201cc42f098a) (w 0x131415882cd131e 0x123e01c8527085e 0xadc58283091535 0x10bc2628b07091e))) (q (q (w 0x22247c0390a4e 0x11444d1801f03d2 0x1aec32b860c9157 0x1fc03a80fb0eb6) (w 0x18360e682b90012 0x1400e821b03d9 0x22ac22485470c1a 0x5dc0b481650dae)) (q (w 0xc7436e88f90dc6 0xbcc18183190636 0x131415b8a9b0612 0x10bc28680390a4e) (w 0x19dc52d855c8613 0x167424d8187030a 0x59437184930ae6 0x10bc26288ab15b6)))) (q (q (q (w 0x1e8403f80750dae 0xc2423982cd0012 0x10bc287848f0a1a 0x22fa184c6e90072) (w 0x23642488b0507e2 0xb342178505098a 0x141c58380830012 0xb3621783090a0a)) (q (w 0x149425987b50fc5 0xeac23982d08613 0x141457c88d90a92 0xc1c54d80070006) (w 0xb340b584c50932 0xc7621780390612 0x11cc4c2820d0a9d 0x149c15b82e5091f))) (q (q (w 0xb340b58a9b063a 0x10bc26280390612 0x11cc56c89a2863b 0x23042498a9b056e) (w 0x10bc262852703da 0xc2416680070006 0xc7430e831d0072 0x263a18ec42f098a)) (q (w 0x126454d82b70592 0xc241668003098a 0xc74482850d0072 0xc24166816b085e) (w 0x184400440398072 0x1b72184c083059b 0x11cc15b830315aa 0xc2428389050a66))))))) (q (q (q (q (q (q (w 0x5a40bd895702d6 0x10bc26284570aa6 0x29b2184c0390ed6 0x115c166800503d2) (w 0xc7631484e6859b 0x64c2e186591065 0xbc402f868d035a 0x1b8c23d857905d6)) (q (w 0x1ba429286e7063a 0xb34283850d0612 0x5e40b281690da6 0x5440b5817b02ea) (w 0x131422b812108b2 0x5ae01c876b085e 0xc26262842f156e 0x170e09b8ad903d9))) (q (q (w 0xbc4299850710ae 0x115c23d82b305d6 0x61c0c080390ed6 0x10bc0b584930612) (w 0x149c30e460d898a 0xe43b58473056e 0x10bc262816b1536 0xb3401e8b008c23)) (q (w 0xe2436e861103ce 0x241428285c306ce 0x183423982b70a4e 0x124c01c84570ed6) (w 0x13140b584991536 0x5ac25a8309085e 0x5ac25a42cd885e 0x149c5144309885e)))) (q (q (q (w 0xada2e1c4c50566 0x12cc2e188eb08e6 0xe43b580830a0a 0x13140b58a9b0926) (w 0xb3618482cd085e 0x241415b84731151 0x124c54d82cd0a0e 0x10bc01c876b02d6)) (q (w 0xf40734039898a 0xb362a786e682d7 0x27ba184c3bb0782 0x15ec3ac45c3847e) (w 0x89c487460d8aea 0xd5a308c10b0b06 0x1ada30ec4270efa 0x1aaa32bc3c10786))) (q (q (w 0xf4435146ab87a2 0x140404181f08ed7 0x11dc26f8a6a8efb 0x297427144df85d6) (w 0x1aac39647b58376 0x13243fa46578cae 0x1fd632c84d48d57 0x232a42bc4c90add)) (q (w 0xa92173c3b105ce 0xa92454c1b70512 0x1ec0f848ab9086 0x15ba45fc21b042a) (w 0x5940ce48c1898e 0x25660888ad092af 0x6724c0c0a10db5 0xe4372498f82e2))))) (q (q (q (q (w 0xeec2a786569453 0x90c13e82a694b7 0x436086868c94d7 0x196454dc85309b1) (w 0x108a56ac3390b3a 0xad41f14af98672 0x216625f885895ff 0x1b6247cc4c111f1)) (q (w 0x4445354b01821a 0x2c0e294855e94d7 0x218a4ddc5771375 0x29456248638ae6) (w 0xe461eb8390958b 0x2ba251ec5711479 0x131c4c74ae98af2 0x251e2c18946931f))) (q (q (w 0x1e02497c57f125d 0x15c444847818af2 0x2b1e2898ac69123 0x2442334c5710cd1) (w 0x15f445149118afa 0xcce2b983329147 0x24da47ec58111f9 0x15dc30c49378aee)) (q (w 0x25ce2bc89728c33 0x27ba56ac57f15a9 0x4d44d24b058492 0x2c260bb8196960f) (w 0xa92585c427087d 0xcec34f4b0d8492 0x2c4619d868a961f 0x1102589c4c30add)))) (q (q (q (w 0x4840cf4b158582 0xd2e57f834a962f 0xeda57fc2c10e89 0x4dc4014b1985a6) (w 0x4dc56e4b1b8986 0x2c7e040850c963b 0x11ea58ecb1d0435 0x8ea23dc451130a)) (q (w 0x1d6211dc5a90bbe 0x1822efc74508b6 0x25ec2354b218092 0x25ee237854a88d7) (w 0x1d52591c287054d 0x1c5a592c74108b6 0x2aac22b4b27836e 0x2ca617c83ee9557))) (q (q (w 0x2cae39585110e5d 0x1ec2596c2f90911 0x12e418e4b2f82c2 0x2cc61788028863b) (w 0x982599c1c50b85 0x5041094b3580f2 0x85a109c00500f2 0x26043514b378142)) (q (w 0x2cee25c85649673 0x27aa59ec1130d75 0x97a296c4b90a5a 0x83412f4b3f82f6) (w 0x9ec0b08b41832e 0x6dc4f74b43836e 0x2d1e1c38530968b 0x2d263a985110e9d)))))) (q (q (q (q (q (w 0x14125a5c45b0a7d 0xdac2f94b4d86d6 0x2d4606d83fa969f 0x29225a9c50f1699) (w 0xa041314a498986 0x12544e4849696ab 0x2d5e0f3825e9393 0x24e25acc07904cd)) (q (w 0x6c10b4b5b8776 0x17fa00dc1e7133a 0x1f0435d499d93ee 0x25964b284f68f83) (w 0x153a060c09d0181 0x14c2175c2eb05d2 0x131c24c453183ce 0x2d7e05086a296bb))) (q (q (w 0x1a325b0c1810925 0x28c10b41ad835a 0x2d9612c82a496c7 0x2d9e3ff845b087d) (w 0x19ee36e867b1421 0x1b821afc2c106bd 0x2dae3728b698072 0x2db62a58a210a9d)) (q (w 0x24ac51c83c50a79 0x76410345718ae2 0x295e0b08a5696df 0x2dc614481c50549) (w 0x11b22a5c5250a95 0xd1415b4b73924a 0x784426820496eb 0x21360ec84270256)))) (q (q (q (w 0x24925bbc4c11345 0x534236831106fa 0x122427d84f705b6 0x21340c9843f0886) (w 0x18f42e3842702aa 0x175432f85d90c96 0x175609581d9040a 0x2dda2ecc4bf1055)) (q (w 0x15ec3ba482b88de 0x126c1798486909b 0x2dde0e688ce924b 0x1d0a53bca770ad5) (w 0x11425bcc6fd0256 0xdac1fc4b7b8982 0x15cc1ab4b7d882e 0x64c017881296ff))) (q (q (w 0x6ac2cb8ae89703 0x2ade0b48ab68b2f 0x82a5c1c1ab053d 0x2e1e0338b8583ae) (w 0x2e260a381fb023d 0x28ca538c35514e1 0x12740f04a338aee 0x2e36114890e9717)) (q (w 0x2b925c7c16716ad 0x6040304b91826e 0x102c3004b93830e 0x251e11b8946972b) (w 0x25ca5cbc33d0ef5 0xbc0af4b99867a 0x2e764fb86669737 0x14fc1e481fd0a42))))) (q (q (q (q (w 0x64a5cfc29d0a86 0x103c4de4b9b9736 0x147a5d0c9f7137b 0x12625cec1fb173a) (w 0xf344594ba3860e 0x2e562078b949167 0x2afa5d2c4ed117d 0x4ca5d3c5110a3a)) (q (w 0x4c2099c193001e 0x88c2c940138026 0x34c00441318456 0x162c2da81329753) (w 0x2eae11a892a8b6b 0x143253ec15114f9 0x121246bc1e911ae 0x4c42ff4bad8c96))) (q (q (w 0x2ec620986c2975f 0x22cc5d9c5931379 0x17a42ce8627147a 0x29f41fd4bb58b3a) (w 0xce43ba4a7d84ce 0x12962d584a4976f 0x2dfa5dcc17b15e1 0x15aa5ddc49d175a)) (q (w 0x1e9c21f4a1d943a 0x2efe0d98832977b 0xdce286890506e5 0x242a5e0c1111215) (w 0x18bc51b4bc38226 0x28de0db8bc08c5f 0xada5e0c121032d 0xd141a389ad1212)))) (q (q (q (w 0x202c54d489d913a 0x160c33e4a9b8bda 0x2f1e1be8522978b 0x3ea5e4c28d0ac5) (w 0x143c4cb4bcb830e 0x2f361c680fc932f 0x194a5e7c5250ac5 0x6ac49b4bd183b2)) (q (w 0x8424d858697a7 0xb6c23645878fc6 0x194a236c43f0886 0x15ac2ee81d7170e) (w 0x28cc10081928fc7 0x18642bb856b0b92 0x161e2178586970f 0x2f5611581230409))) (q (q (w 0xfd25ebc42d087d 0x2f1c27d43f582aa 0x199c2148bc789ee 0x2f662c585930b62) (w 0x14825edc42f1531 0x145427b4bdd8706 0x2f7e31a811f0852 0x114a0f6c08303d9)) (q (w 0x290a22ac455086a 0x59424a4be1972a 0x16bc30f83d297c7 0x16be2b6895687a7) (w 0x187e0ba81810929 0x139c27484bb1351 0x26a61a28af28977 0x55412844bb8976))))))))) (q (q (q (q (q (q (q (q (w 0x94403689fa95e7 0x109c5dd49fb84aa 0x2dde5bb83f49777 0x19f25f2c42709f5) (w 0x2e7c1504be784d2 0x2fa604c8008973f 0x2a8e3ea8aa30a95 0x1e3a5f5c50f1069)) (q (w 0x160c5f349039206 0x2fbe0bb852c97db 0x14fc2a183810a41 0x25164a284a88a43) (w 0x13a25f8c3110951 0x1b0a5f9c471068e 0x24ca5fac723080e 0x6ac5f64bf7868a))) (q (q (w 0x2fe60d58bc497db 0x153a5fdc45b0f09 0xf86120847307c2 0x2ff634086490911) (w 0x19142364bff884e 0x68c3174c018b26 0xbe4425462f853e 0x16742f4862e9097)) (q (w 0x14ac245898c8c5f 0x12442180fc9807 0x301e11486bc980b 0x30263ac84050e71) (w 0x47a605c33b0ee9 0x303614e8221044a 0x221407f87c91815 0x26260b689889817)))) (q (q (q (w 0x1a52607c33b1099 0x302c3464695880a 0x304614082609817 0xa045aa817901f5) (w 0x30560dc880e9827 0x1ba25f3cbe704c1 0x104c3674c1795a2 0x43c60b4c198eb2)) (q (w 0x104c3604c0b9816 0x6e40ce4c1b8e42 0x6440cf86d2983b 0xa8260fc1a30242) (w 0x30320d7c225035e 0x36c2f04c0d93ce 0x26f45ca8c0c9843 0x6bc19d8775077e))) (q (q (w 0x221407f859d0bd2 0x1ba436a810f0d1a 0x243c68920835f 0x43c06b8241100e) (w 0x153405a8c12910b 0x2246094c0d8482 0x22146088c0d0a62 0x20620d7c1af1816)) (q (w 0x6bc56848858582 0x6140be8af0835f 0xefc19a889e9817 0xc0c4d64c0d8576) (w 0x6be0d786e89823 0xe3c00480230181 0x904403854d0a62 0x304e0e384ba8183))))) (q (q (q (q (w 0x1b62611c0df0d89 0x101439041af835e 0x4545a28920984b 0x2c445044c278486) (w 0x2c3c5044c298d9e 0x1dcc61484130eb2 0x183408a811101fe 0x6dc3694a09984e)) (q (w 0x6be50481ae984f 0x19fe2ce85e90cfd 0x28264128a310d49 0x209641288610d51) (w 0x12d2430c0910d45 0xe2c2984a3182d2 0x30a6237897b0a9e 0x1592615c4b909cd))) (q (q (w 0x20fc2a04c2d896e 0x2cfa617c5eb0ece 0xa145584b3f8506 0x5ec4e24ab195da) (w 0x4ac160861c938b 0x30c6141899495db 0xc22619cbb70dc5 0xa0c59d430988b2)) (q (w 0xce454d878e986b 0x8a448e4a9b8356 0x20fe41f8770986f 0x30e637181ab15a9) (w 0x30e2466c1ab1199 0x270414186d30972 0x20fa0d7c1af0db2 0x6ac36c4c3b8782)))) (q (q (q (w 0x1a5634a869e987b 0x2cfa61fc38f1201 0x17fa620c565138a 0x1aea206c411081a) (w 0x105c621c6dd080e 0x1b5461b86e6988b 0x43c62286da986f 0x27020d7c1af1242)) (q (w 0xc743714c47967e 0x31262b681a30356 0x1aec1368c4b8cfa 0x1b4c07f8c170dae) (w 0x6bc4908583021e 0x55446341af8db2 0x313e1468b3a989b 0x25a2628c1c70639))) (q (q (w 0x55450e4c5385ae 0x8c411a811e98ab 0x87c10d4c578c02 0x316e237854e98b3) (w 0x20fa62ec4ab0ac9 0x71c5904c5f843e 0x24011805a9643 0x98c528816702ea)) (q (w 0x2d52528c2810092 0x59c1314c6182ce 0x3e2632c28318c7 0x5d402d4c678092) (w 0x31a60118b550092 0xa04131817901e5 0x21c52881ee82f3 0x36c140817904c2)))))) (q (q (q (q (q (w 0x31ae4f389bc82f3 0x31b6001800501cd 0x153a637c28d18cd 0x26b4638c2b708ea) (w 0xc8c039816a98e7 0x31de04480f498eb 0xbc446782110185 0x153429582b707c2)) (q (w 0x30e12089ad0a9e 0x244c0618bcf117d 0x22fa63cc241051a 0x153c2a685cb0a4e) (w 0x9042b684bb07be 0x160c61782a08b97 0x1bae375874a985f 0x2f5a63dc0d718c1))) (q (q (w 0xa0c4ef4bd78b62 0x12cc1468acc98fb 0x15f40d58b8c98ff 0x1f6c47f80089903) (w 0x85c04c83728fb7 0x90448685ca9907 0x321e298854c990b 0x205263acc7501f1)) (q (w 0x322611282210126 0x27d2645c3390cb5 0x323623789ab9356 0x13a2647c1070ec5) (w 0x11640e384811186 0xb042208a770886 0x182c2b686df0256 0x1b841ab863d0f26)))) (q (q (q (w 0x12040e3889c8903 0x12063708c8b0dc6 0x109413183f30931 0xb0453b844302a2) (w 0x120401c86df0256 0x12061ab863d0ada 0x2bb43718c8d0dbd 0x15b437084351916)) (q (w 0x265224cc6e50db6 0x323c35d489d81b6 0x160c2408499113a 0x1ba454f86db0daa) (w 0x2942240c4190dae 0x104c37286bb01b6 0x1b9c11483c11122 0x1b5c36a86e9153e))) (q (q (w 0x1b4c24084190db6 0x2546444481835e 0x97c0e6820b040a 0x15ac2ee8a7702a2) (w 0x15940f78b3e8933 0x2aaa461c0dd179e 0x236c21a81ef000a 0x1b742b688c304c2)) (q (w 0x265609586df0242 0x1b9c5588a971719 0x1b6c2c18499132a 0x30ba24cc6e10dba) (w 0xf0411486bb020e 0x12624cac6e71562 0x1b744ca88c31862 0x136a24cc6d30db6))))) (q (q (q (q (w 0x15b452748c38672 0x22d424c86d4932b 0x22240c4810dae 0x86c04e849982ce) (w 0x98c0a88a770242 0x1ba464786bb1842 0x22d612088070b06 0x31a43ff8aab0dbd)) (q (w 0x14440908a9f09ee 0x544372843514ee 0x98413181cd03ce 0x1a0c330841901b6) (w 0x104c35d85830ada 0x22d637488b50dce 0x1aec45a889d0831 0x30e244ec6e90826))) (q (q (w 0x48453b48b5986a 0x294604e8be8949f 0x6bc36988b51139 0x392240c4810dae) (w 0x2f3c620489d882e 0x2e3420e883e916b 0x160c45a86e70452 0x22d644e86d50dae)) (q (w 0x86c61f89130185 0x9042a680bf166e 0x293a061c0a107ba 0x293e5ab887d02a2) (w 0x126c466852d0dc5 0x167432c8a4f0aca 0x1b5c44e80c30b06 0x1b4c24088b50142)))) (q (q (q (w 0x5e456840c3835e 0x6a434686e90832 0x12061148c3a82f3 0x23b20bccc4902f1) (w 0x26f245ac56d095a 0x150c2c986df08c2 0x1b94335851d0072 0x160c448859d0ee2)) (q (w 0x1b9c1e086e9034a 0x30c0bc86d68073 0x2c520bcc1af0da6 0x271412f48ed8256) (w 0x27162b684e302f6 0x8a4527c3c10a85 0x160c2404ab18b06 0x2c5642d854e8903))) (q (q (w 0x1b7c1ef87ff0582 0x18f40f38c290976 0x90440383570fb6 0x2ed259fc6db0ada) (w 0x138a610c5830532 0x1b9422c8b5702f6 0x19ac61088910a86 0x2cfc37383c10b3a)) (q (w 0x6940d185830ada 0x1a340d586e30db6 0x30259fc6e90352 0x15343ed884f12fe) (w 0x30612089ad100e 0x3043738c210071 0x2cfc4ef88b50832 0x1b5c371868d0dd2))))))) (q (q (q (q (q (q (w 0x6a40d581a30db6 0xe3c05f40c1834a 0x9044d68c730a9a 0x1b4c06080c28fb7) (w 0x30c3698c4902f2 0x1b8c61a889c8183 0x30c06086d70356 0xa0460b40c18da6)) (q (w 0x5e660386ce8187 0x1aec08385831895 0x1b4c13480c3050a 0xe7a060c0c10dae) (w 0x25400884410612 0x894110858b0b0a 0x186c53b8a3302a6 0x1f8c1ab863d0f26))) (q (q (w 0x30e2c1826f0256 0xf7c3f1c089017d 0x1bc1aa80d0967f 0x10a40ec8bd109f6) (w 0x161c2d885a10dca 0x88436f86e10b16 0x5440a98155044a 0x1b545c38a330186)) (q (w 0x19842ce867704de 0x3f2037c5830d06 0x30e02484bb0112 0x68c0d5810d0dc6) (w 0x9bc2b68a33053a 0x54e2c1856b0be2 0x6a437180c30d19 0x87c03781a30356)))) (q (q (q (w 0x1ba436d856d02a6 0x61c07c40c381d2 0x55412a84e3018e 0x2ac437186e108b2) (w 0x19ac0d181ab0072 0x15ac2ce8a330b36 0x15b406186e70452 0x9bc36a86db0b06)) (q (w 0x30e3748ad10dd2 0x167437186591185 0x153c295845918e6 0x31320a9c9ad0a9a) (w 0x1b9437080c703b2 0x4345e789d318de 0x12ee36a85831536 0x27ac25c854709c1))) (q (q (w 0x87c25d86e30c52 0x160c2b6891302a6 0x41c40e41539892 0x31240a986bb0977) (w 0x120436d41538b06 0x30c0a986e70daa 0x30e06081af0da6 0x1dd20a9c1551659)) (q (w 0x13ea240c3bf066a 0x12ea270c1d906aa 0x30442a744bb8b06 0x136c24d8459092a) (w 0x160c2b68339119a 0x26b449a45878482 0x12b624d84ad0aba 0x12b424a83f318cd))))) (q (q (q (q (w 0x55437085870dc6 0x24dc50a810d02a2 0x9bc60b82410ada 0x167433b86590ad6) (w 0x6bc36980c10dd2 0x2ddc37045a18b06 0x1f6c04e85ca903b 0x1a34642881d116a)) (q (w 0x68c0d581a90dc6 0x106413785a10b97 0x30c12085830dd2 0x6bc36980c1049a) (w 0x107c15d83008b43 0x10641f3840f172a 0x5542c5811f0c06 0x87c1188235142a))) (q (q (w 0x182c2b58a33126e 0x160c374826f0f26 0xfd451d8a1c8577 0x2244370851d02aa) (w 0x69461080390ee2 0x1b9c13783c10576 0xe60ff85830dd2 0x30436d86d30b42)) (q (w 0x12ec35d42bb8186 0x16861268c4918f2 0x55424383271099 0x12ac3b886e1052a) (w 0x158c2b2850f0936 0x1b9c1e08ad50dc6 0x160c1ab864b0b42 0x2b5462e86e2864f)))) (q (q (q (w 0x87c50a81550dc2 0x15ac2f883270536 0x143c54543278b06 0x20fc14c8563109a) (w 0xc9c0d181ab0dc6 0x160c2b6859d0cd6 0x1b4c2d086e70782 0x30c06086db035e)) (q (w 0x87c03740c38576 0x160c2b585f10536 0x1b7c22c88ec80df 0x6ac3718c0b09c6) (w 0x15b40be818500de 0xa3c1ab863d01d2 0x160c12686db04d2 0x138a037c6d50dd2))) (q (q (w 0x68c0d586e3030a 0x8a45588a3308b2 0x15b436a806f0dce 0x1ba436d859d0cd6) (w 0x31dc639406f8b06 0x12541f983030092 0x1b842c386e3095a 0x2854086815102aa)) (q (w 0x19642b5856d0cfa 0x6bc369859d0cee 0x9042c180c10dd2 0xe412084190b96) (w 0x6bc369858300de 0x93414782690db6 0x1cca01cc0c30182 0x1aea037c74d080a)))))) (q (q (q (q (q (w 0x312425d81af851a 0xe406080c3051f 0x15b44ba40398da6 0x7645408a788187) (w 0x14140f685068577 0x1b8c42988cc83db 0x196414785831676 0x105c07285830b3a)) (q (w 0xe606086d30072 0x306237856d1355 0x1642147c1850925 0xc9e216863700a6) (w 0x1b62256c56d156d 0xd341fe40398072 0x3041ee89f487fb 0x12ee1a885f48183))) (q (q (w 0x2a7a17fc2ff07dd 0x16861538587822a 0x161c2e5c289054d 0x2c2a301c6d30072) (w 0x72454f47db8256 0x20fe4ed873c903b 0x1b5a45ac4170db5 0x24d609588c394f2)) (q (w 0x165437286df0daa 0x9fc62049758d06 0x1d542ea870e9357 0x15fc400857b0e96) (w 0x90c4d589750fde 0x1b4c01c8603043e 0x1ee444286da8bab 0x1b84213843f08b2)))) (q (q (q (w 0x1b54341863b0256 0x228436346038dca 0x7641fa826904ea 0x1bd439e87410e8a) (w 0xfb427d46f58e0e 0x5540ec88c70912 0x1a0432486830cc2 0x1fbc20287108fdf)) (q (w 0x206c27b47ef884e 0x1a0c330880183b2 0x1c1457688b49143 0x1b8421387ef1142) (w 0x1bd430186e50daa 0x1bd651189b28c07 0x18ec0958b0b0dc1 0x102437947ef8d06))) (q (q (w 0x10f416086f1082e 0x1bdc37f86bd084e 0x1b7c341863b0fde 0x105c20487368de3) (w 0x1a0c31d88ed0e56 0x1bec3a087570d9a 0x29ac37a84590de2 0x22ec55d46f18da6)) (q (w 0x1b6c20b86dc8deb 0x1bd637a86f795da 0x144427b81cd0fad 0x109c37a86fd0dfe) (w 0x1b8434186610de2 0x1b4c01c85d50c06 0x1d1420986c68de3 0x175430188bb0de2))))) (q (q (q (q (w 0x180e37280390da6 0x1bc61548175138d 0x1bda37ac27d0222 0x25d437086f51576) (w 0x1b4c2ea8603043e 0x271437c46f78072 0x14fc0ba845908b6 0x1bfc3e98511138e)) (q (w 0x9342ea86f70dfa 0x180c10f824312ea 0x1b4c2ce866b0072 0x104c36646f78dbe) (w 0x25d437b87570dea 0x1b4c01c8603043e 0x15d437446038baa 0x17562ea86030d9b))) (q (q (w 0x2a7a301c12114f1 0x1bde15486f58386 0x7641fa82690b41 0x484296847a8b43) (w 0x87c121826914f2 0x1b5c0ec85a107ea 0x1b842ea84350ada 0x1b4c34185950072)) (q (w 0x206c29f46fb8daa 0x90c4d184590dce 0x1b4c2b685a1043e 0xe436b859d0cd6) (w 0x10d42ea86fb0dc2 0x9ec37845a18daa 0x1b4c2d085870072 0x2ec439745a18072)))) (q (q (q (w 0x16862d086e48de3 0x1bee2bf8a1b0dc5 0x1d4a37fc0390b42 0x15d42bf860d0182) (w 0x16842ea84350dfe 0x16861e087708183 0xe22eac81d0555 0x1b4c01c86f70512)) (q (w 0x1bfe36980390b0e 0xaa20d6c1ad0dc5 0x72449047d3822a 0xe8c05f41c99362) (w 0x175436947ef875a 0x293c37345d58072 0x105c36d859d0cd6 0x61427184590d8a))) (q (q (w 0x87c0e282a9050e 0xe42b681c90baa 0x1b4c01c85870dfe 0x17560e289b08393) (w 0xe40e4860d0b0e 0x26c20e4c6ff0da6 0xe412182a702fa 0x15fc2ba8752903b)) (q (w 0x1b8c5c586e89143 0x1a0432486e10dae 0x7b421288a10da6 0xad41a48060916b) (w 0x60c45a85330566 0x24840e189210552 0x72440e80c10072 0x1b4c01c85870dfe)))))))) (q (q (q (q (q (q (q (w 0xe437a892c8183 0xe42c380c10da6 0x41434640c18da6 0x1bfe43186e8820b) (w 0x8f43e1c1150f85 0x1b4c54f80390182 0xc6401283488183 0x20340c1806100b6)) (q (w 0x3042b681150552 0x1bd449080390392 0x2fa201cc0390da6 0x27fa060c21711fe) (w 0xd0c3ba418384f6 0xd262bf8a9c8393 0x45a085c10b0d45 0xa9e15282a70386))) (q (q (w 0x1bd635181010d75 0x1b9c1e8828918bd 0xa9a40ec6a3047e 0xe440e82890072) (w 0x44c4ff42a78316 0x22d6145881d953e 0xa9a45dc3d10e1d 0x1d62153c6d9116a)) (q (w 0x1a9a45ac6b907a2 0x105c55e48bb9176 0x207460b48ff8cae 0x1d4c20986ca903b) (w 0x271620288b492eb 0x274e35c83c30e5d 0x207640e8287182d 0x1a344fac1090d45)))) (q (q (q (w 0x1acc08086ca942b 0xa9c40e86d88203 0x70c0e28778854f 0xcec35d868d1786) (w 0x1dce3b984130846 0x1bd44fa8a070d19 0x2b43b9881d81fe 0x44c4a747738dd2)) (q (w 0x2a403c88c89447 0x293e1448bce9467 0xc4c3b3838312b9 0x1a0c22d8781067e) (w 0xad417d4a6b909a 0xc1417d4a818a66 0x195c5db4a8b87ee 0x2ade01e83f69537))) (q (q (w 0x2a92226c44d0771 0x44c5034abd8862 0x108c19c8974940f 0x2bb600281f095ab) (w 0x2dde3a988910e9d 0x2e1e38881550e99 0x1d2c3758bbb0ea1 0x2ec63ac87550e86)) (q (w 0x1f344d2801f14dd 0x2fa61d983b71787 0x233a5bbcb770ea1 0xa244f84c078316) (w 0xee417283e493e3 0x116c3bf42e58766 0x24e422388be87cb 0x233a223c3bb0ade))))) (q (q (q (q (w 0x233e45f814115da 0x27f2576c1811229 0x15543fa49fd850e 0xce422d87810b3a) (w 0x27f608989fc8feb 0x1ba420986bb153e 0x1dce3b983d10dce 0x1bd44fa89fd0d19)) (q (w 0x8fc5b886e3176e 0x293c22380ad0ee6 0x8fc3b98291054e 0x8fc5b88aa2888f) (w 0x62c11f8447119e 0xf4442644478ee6 0x1b8c19c84470dce 0xa44153856f0982))) (q (q (w 0x3fc45b86f493eb 0x2b440e89f4916f 0x286c53586e293eb 0x207427683d10aa6) (w 0x111c3738773015a 0x1dea4fec9f50dbe 0x1dfc28985150472 0x1b8c22d8781067e)) (q (w 0x1dcc426831316e2 0x1b7c4fe86e507a2 0x22dc22386e713ea 0x1b8a11cc773015a) (w 0x116c287828913d6 0x87c289c77f0ee2 0xf444fa86df0472 0x8e63b984470dce)))) (q (q (q (w 0x1dcc13f8a5315dd 0x3fc3ba44478472 0x1b8c19c8a530552 0x1b7a45bc27f120e) (w 0x1b9c1e888b70a26 0x1dcc223821f047e 0x8e614882a70472 0xa9e00e83a9110d)) (q (w 0xecc05f83891201 0x20a205fc0a1166e 0x7c0a043a988b6 0x1dfc28e823a888f) (w 0x167422d866b0ede 0x1d1c5a48a948a27 0x127456447738e9e 0x1cf42888a909053))) (q (q (w 0x221e39f87450e82 0x315245bc34310c5 0x8e435149eb84ea 0x27d60968a768473) (w 0x8e411e87c3153d 0x1f0e213883c8473 0x2b522e5c1150b95 0x1bc241ec59d0c4e)) (q (w 0xc0c24846f18782 0x2c3c2098b1093fb 0xf0c3944a4f8eea 0xd0c3654a918d66) (w 0x1a2e3ba84130d16 0x1a2c34f81c90ea5 0x1a841e186c28393 0x1a8628887808d17)))))) (q (q (q (q (q (w 0x2d3a361c2870fe1 0x13045f947f1882e 0x2b562c08bbe9593 0x1e3a587c07b1669) (w 0x13243f2478f8b02 0x2b9e2bc8ae68fcb 0xea2588c56d033d 0x1fc10943a98af2)) (q (w 0x165e2c085968427 0x2332459c57b1165 0x15f45c648cd8b02 0x196e2b9865a966b) (w 0x1dce3a887730e7d 0xfe41ba82b50615 0x2d3e21c853c8617 0x12841a881d30f4d))) (q (q (w 0x109c0f089cb09ee 0x19841ab864b0a22 0xb0436f4b8d8d06 0xfdc0f480e0977f) (w 0x2b9a5f9c50d07f2 0x22442ef4c119016 0xd3457b4c218efe 0x291613e8a449853)) (q (w 0x2e2c3d587a9157d 0x62c26547ab893a 0x30be0ba82a8957f 0x30c636380cb0e61) (w 0x11ea61cc1e50011 0x1c0a61dc1370992 0x308459247038782 0xb7429f4c218efe)))) (q (q (q (w 0x130c52e88029883 0x242a624c6d3037e 0x8e43694c4b836e 0x319e263849298bf) (w 0x2a925bbcc2116ed 0x8e46134c219022 0x31ce20986be98d3 0x104c3bb81130d8d)) (q (w 0x31cc3884c798eea 0x20f607f883c98e7 0x167431388890d19 0x195c07f883d0226) (w 0x3fc63c8744907b 0x20f641e86e298f3 0x1cba0e4c0ff0391 0x1bc40e44c858782))) (q (q (w 0x44460c8111022a 0x6dc3f241c9907a 0x20f60db82aa8de3 0x242a60cca9b0dc5) (w 0x20f410f83e5164e 0x1a72593c6570522 0x2c9c35b8799140e 0x189c11c86d30dea)) (q (w 0x30640e486570b3a 0x404503869a8f33 0x30643cc86b30212 0x40411e883c8203) (w 0x8e436981c90de2 0x40411c8c488203 0x852080c101120e 0x116c36f41c991f6))))) (q (q (q (q (w 0x135c414853e8f33 0x167433586590f32 0x177c419869e8f33 0x1e662ce86590f32) (w 0x20ce3718b670dbd 0x317a47dcb4518bd 0x317a47dc8fb1686 0x1d7c63c4b279182)) (q (w 0x20c49d84409687 0x22fc0f881210422 0x85409088329277 0x1a0c31d845b1276) (w 0xdec0908bbc9067 0x7340e989cb042a 0x1c2c2ae84a1084e 0x1d3c5a487470ee6))) (q (q (w 0x197c31d88871066 0x167434086830cee 0x24ec0e444a184d2 0x177c21386830c76) (w 0x1d5c3a9874d0e8a 0x117c22e877a8393 0x25e445f8121087e 0x192c2ae85190a2e)) (q (w 0x127421386770c7a 0x1d0c3a5859d16fe 0x72425087550ea2 0x40447d82a504d2) (w 0x1e6454e41c998d2 0x87c0db86d30386 0x2ec2250c1c90346 0x128647d84a1036e)))) (q (q (q (w 0x2ddc28883d10d69 0x22d42ce866b0a7e 0x87c5bb823d08b6 0x2ddc3af87650392) (w 0x145e0e4823d043e 0x25e41c185190ef5 0x188a2efc2750aba 0x173c08f860f0a32)) (q (w 0x10141e58979172a 0xaa434e80ff1112 0x177c3678287140e 0x109c24e845f08ba) (w 0x192c2ce86770c4e 0x117e340865f16fe 0x117c32e83250879 0x109c31e864b0906))) (q (q (w 0x1c3c3a58b7f093a 0x1d643a887430d6e 0x8f425085170eaa 0x23ec08083930392) (w 0x44c1a186948393 0x2d3422d865d0d8a 0xa94134855d0a1e 0x127457381a30556)) (q (w 0xf44444445f8202 0x44408986b10d32 0xaac07f84130d92 0x1b4c374845f036e) (w 0x189c32c86770472 0x117e0e484310b3a 0x128627687ab184d 0x2d3428bc4050e61))))))) (q (q (q (q (q (q (w 0xa94134855d0a1e 0x202c32586770942 0x1cf45bf849d0b3a 0x40422f87450e0e) (w 0x117e0e488fb0862 0x10242ae8b530e61 0x303c34d427584ea 0x25d408881130eca)) (q (w 0x117c63482ab01fe 0xf9420d865c8813 0x117e22d8409043e 0x117c35883d107c9) (w 0x117e204823d043e 0x87c22f88b507c9 0x242a22fc409047a 0x19dc13a86c71686))) (q (q (w 0x1c1c39e849d0b3a 0x10c4080845f0e8a 0x102411e81c911f6 0xdac540427598d2) (w 0x9d43714409969a 0x1014204873884eb 0x29da080c7590202 0x9d408044098876)) (q (w 0x40659384310392 0xfda0e4c92b05b9 0x215c62f427586d6 0x317a080c1010877) (w 0x2d02080c1011626 0x2bb4577856502f6 0x117e0808c5f04fe 0x128662f88a90201)))) (q (q (q (w 0x1b8c37383e50dbd 0x128410f823d0cae 0x1d441e087288943 0x1a6e381870e8bbf) (w 0x1ce234ec23d1151 0x3fc5db46b7880e 0x205c28a87a68e07 0x22a410f877f0ee2)) (q (w 0x16743ba866b0626 0x1c0c3a8873f0e9e 0x1ca607f810118be 0x44c3c8836b17e5) (w 0x1ca438187750ef2 0x2304218845f01fe 0x317c30b8c5f0942 0x4843fd445f8202))) (q (q (w 0xedc10d87038572 0xeec35180a1047a 0x1ca6341863b07a2 0x117c394869d0ebd) (w 0x12860808c5f0942 0xae427d88690885 0x1ca61d983b7069a 0x1d92250c4a10dcd)) (q (w 0x317c22f84a10d3a 0x2ad462f445f8202 0x27fa080c10108be 0x10ec080445f8512) (w 0x10ee21387288203 0x19ac35a845b1509 0xf443af88b50eca 0xb92250cb770b3a))))) (q (q (q (q (w 0x7a405185090716 0x1f72172c36f1406 0x42c36c469d8146 0x1c84350871c8217) (w 0x1dce0a0821a8eab 0x3c603180f100bd 0x1c6a3cccc3d0325 0x1ad23aac7170eaa)) (q (w 0x1acc35c86af0d42 0x205e5bb8755046e 0x3082419c6570202 0x22c455e486983ce) (w 0x50443e488783ce 0x15bc4348a331113 0xc1c26548339066 0x1acc13789469163))) (q (q (w 0x22fe38d87530e16 0x20cc2ce85e91536 0x20ce080810b0202 0x23ee0f280a310ed) (w 0x128433481f91755 0x1ad4354851117f2 0xf3445a87650ec2 0x1b4c40b83d10792)) (q (w 0x127416e490b8202 0xf2445a87650d62 0x19dc29d853907a2 0x167425088170cb2) (w 0x2304085890a85bb 0x1b1216ec10105ba 0x221c06f84a181ae 0xb7417288178012)))) (q (q (q (w 0x2edc45f42dd9066 0x404085859d0bd2 0x28f44fb42e585ba 0xccc2ff841d126e) (w 0x2dfc2ce880b0bd2 0x22d43b287610d52 0xf441e483cd1176 0xb7608082dd05ca)) (q (w 0xb9604c8141139d 0x1b7c37286a10dd1 0xfec458856e8d43 0x1014365873501ae) (w 0x1a8400487530826 0x19f23b0c2dd05ca 0x26f45ca89e71486 0x1cd461489ca8ecb))) (q (q (w 0x104c20284270d96 0x1d3c460873f0e8e 0x1d8435087531692 0xecc4cc88768ec3) (w 0x1c4c28888338142 0x1e7a458c7210e3a 0xeec45881ab0836 0x197c2ce86d30782)) (q (w 0xeec45848bb8d02 0x107445d48b18782 0x20cc2ef48bb8202 0x197c45d8b490e9e) (w 0x1d841dd82dd0d02 0x144424e8c409067 0x1c8438e871908b6 0x267457348bb8e2e)))))) (q (q (q (q (q (w 0x144441483330e82 0x14de1e683c90a6e 0x116c334c49d0cd1 0x1d22414c7250e4e) (w 0xa82334cb250cd2 0x73459b821f1742 0xecc1a6866909f2 0x28f429b88290142)) (q (w 0x17a41e683c10776 0x1a0432f859d0cb2 0x10ee050843a8a6f 0x1d143ab8c850e9a) (w 0x40446088bb0a6e 0x19ac32c83c90776 0x1a0432f859d0cee 0x19a620e86830c76))) (q (q (w 0xecc3a3834d1399 0x1d3c2ef88c10142 0x20cc334873f1692 0x177e16e87610776) (w 0x2435d80d7110d 0x205a334c6d9020e 0x177c2b7886905ca 0x1a8437145df85ba)) (q (w 0x14fc09088208ec3 0x116c3fd851109f2 0x205e38b87210e3a 0x8d41188b970f3d) (w 0xf242ce85e90f1e 0x2fa2410c1ab079a 0xeec1e086db0142 0x1d862ef82dd0ec2)))) (q (q (q (w 0x23c050839f0db5 0x20ce1c1877a9053 0x102c45dc7a70a79 0x2ddc3358231081e) (w 0x1d4c5a4873f0b3a 0x1a8635081010eaa 0x144414e826f0e19 0x230429b45398a72)) (q (w 0x87404189a48a6f 0x1d1420e85368eab 0x197c31d88170ff6 0x167434086830cd6) (w 0x4841db82b9069a 0x2841dd83b30eaa 0xb7408083c10db6 0x14de3b085df0d42))) (q (q (w 0x1d3c30e88c10e8d 0x1d5409085370e7e 0x2841d983b70572 0x1a841dd83c10db6) (w 0x14de2ef82dd0ec2 0x177e38b87f50e41 0x2b9c26d833f144d 0x167432c845b0f02)) (q (w 0x1a861f282350dd2 0x4042ef81ab0dbe 0x52c60845df8da6 0x144c1f28b7f093a) (w 0x144e38b87210e32 0x1b7c1f282990d41 0x177c4608513176e 0x40416e80ad03fe))))) (q (q (q (q (w 0x101438a45138dc6 0x2fec36f45df8e42 0x177c41081ab0842 0x2841d9836b0da6) (w 0x144c1dd83c10db6 0x1a8608082dd0a6e 0x17fc10d89f7134d 0x116c3fd83330242)) (q (w 0x108457d474f947a 0x18ec28b845b0e9e 0x167434185e90cb2 0xedc15c83cd0792) (w 0xf0436d80a10776 0x182c19c8ac08a2f 0x1d3439d874f8f26 0x1a8446085df0a2e))) (q (q (w 0xecc1b583b70572 0xeec1e086db0142 0x40416e85370a26 0x1d4c20287348a2f) (w 0x2841d9836b0a2e 0x144c1dd83c10db6 0x98a16ec2dd0a6e 0xa0c5ab45138506)) (q (w 0x79424c451782da 0x1266142826304c2 0x2ba229bc1010db1 0x143c13486a193c6) (w 0x16743c0867d0cb2 0x8dc48147618356 0xb7436987610d5e 0x101c39848178a6e)))) (q (q (q (w 0x1dac40b48bf8d8e 0x1b6a40bc1010216 0x318a33dc6e50cf6 0x242e369853717da) (w 0x202c3b7883b15d1 0xa7c2f585ed0ece 0x7945f345ed84d2 0x20ee36981ab0012)) (q (w 0x20ea495cc3904c1 0x1a8241dc5371216 0x16743c086590a1e 0x22fc5f686a18da6) (w 0xb7436980d701be 0x22fa49dc83b0a6e 0x1a824bac00901a6 0x1b4c0d589750bda))) (q (q (w 0x17b406e80088bdb 0x14dc16e883b1276 0x1a86141892a8bdb 0x165a41dc2dd1216) (w 0x159c24d814118b2 0x21dc1d9825b0a5e 0x37c4c088bf17ea 0x2fd22cbc6d301ae)) (q (w 0x2447d80dd01a6 0xeec1e0883b0b2e 0x205c29b82dd0bda 0xb7424c86ba8b2f) (w 0x126629b8597020e 0x12622f6c0d70d75 0x14dc2cb81070f82 0x20843b044998dc6)))))))))) (q (q (q (q (w 0x6ac2ce879e8b2f 0x1b642cb86de8ec3 0x165e16e86d30202 0x1b6c35480a10fb9) (w 0x1f061dd83c107a2 0x3fc5808c6f0d75 0x40429b8597020e 0x11fc4b9453785ba)) (q (w 0x116c1f7841b09aa 0x29ba23fc3cd0792 0x10f423f871506d6 0xedc1d982b9069a) (w 0xf4436d86a90142 0x18ec5db83bb0782 0x1e4c34186590c42 0x1c5c22d85530b3a))) (q (q (w 0x1b6a3eec0c7000e 0x205e1dd83c10766 0x2403c8081176e 0x159a3eec7dd1043) (w 0xcbc24d806102fa 0x167432c8bfb15ce 0x20ec0d3823a9077 0x1dfc3c081fb0a1e)) (q (w 0x1a4c056845b03fe 0x1b4c2ce86590752 0x42c07f841d0e2e 0x84a11dc7dd006a) (w 0x20440b877f043e 0x116c11d800900f2 0x107c5fd42138e2e 0x165c36981ab0dbe)))) (q (q (q (w 0xb7424c85370426 0xe7436d42138202 0x84e10986e28477 0x20ca1d4c16d0a25) (w 0xf943c082350462 0x13b410f8b9e8933 0x1fec09089a50436 0xae436f853788b6)) (q (w 0xf4436d8b5f076e 0x1c5db83bb0782 0x18ec2ce866b0bd2 0x40436c85530d06) (w 0x5c45d143a98752 0xea416e4171898e 0x18ec29b43a98426 0x167434185e90cd6))) (w 0x1b0420387148a6f 0x1f7606f80d70b2f 0x213419e833f0931 0x933))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(13,1094477526137757831),(16,9187577560622870315190),(27,6494024117452704669832),(28,14966702233),(55,138554170359914),(57,846764701413171340),(62,73148203422957272563351750),(85,2064475),(95,549710667369896746673241292953),(96,828762948696744074),(97,1062978719844131005),(112,914332989407846546),(113,119859250954395),(114,2064602),(120,7674696811760307019912),(128,1117014766332076160),(130,10470162465),(133,12886147105),(134,9664208929),(142,174243515532930815350438074963846827999279),(143,27112407080),(147,13208413748962376736809),(150,3800263492205931544586),(152,224858248519735),(153,747804643539490373091471999016),(159,138553096323126),(161,819751900950118534),(169,13355924648408021164079),(172,13355924648406880313355),(174,3910943956098701656074),(181,981896331680506002),(184,1058470171944280203),(185,1058449279075721355),(188,9150404801458388541468),(193,106115422748817),(208,15973343398),(214,131951059410991),(215,16980090908),(218,4132304886632685043728),(228,4237642504136466491769222900821201007961079848),(240,13355929156955920621615),(246,1099011914909302966),(265,5030631862445897054135172799135865),(284,106115154051119),(285,1540348726211133462),(314,1094496769940316362),(327,1071985919098593450),(339,14564253847),(343,220457719136328),(349,6369444173129812637842476311650351),(353,188022394642439),(355,100957333674372041076719688),(358,127557845844088),(366,5111781310923742174502445749633145),(370,69520134534379144507187334),(371,8597218688323234226386),(373,136903225057464),(378,3357685765020355543046),(381,1053964373293940940),(383,12765628834200420565003),(384,100957481266341228285886534),(388,101162116915287),(389,599233709365912283561411625098),(391,100949475379420385837260887),(398,139104396099760),(403,4206335084795258880006),(409,1657393389933232205),(420,131951060066351),(421,8006850813222590808208),(423,27506272503542194532073478),(427,3473536),(431,6937411062853300212682059015684176),(434,999917329071677587),(441,8966135553199758000274),(456,9335146994218279608473),(468,2765619113909849397356299073552849651563896864),(489,36271058496239748084465688),(492,136903762043084),(496,1121523314298642585),(498,4722911480553876947000),(506,4722848401019082522671),(510,120410080493651),(516,38689500507848803262783530),(518,27381006365),(522,4575197900431021375516),(541,61484056457401133789705076231845535847),(547,126457193283751),(550,69823841904471627846181014),(554,1089998668676251814),(559,139101174235281),(565,4427691511731091570728),(566,891425031574052344718489354278),(572,74962293218733705947316400),(573,9150666055327894225062),(575,4103808088595616487841157708158791888753279002),(576,70374583246880),(583,616566079173800141666003640499),(584,130857656139978),(588,38690090848697359949897760),(592,1135026965415420043),(594,4132561623149539917864),(595,558506284291883080),(598,1139539913509429435),(602,132506923581610),(605,284752506234715910802440798214),(617,38690090848689112069111840),(622,15906709713),(623,1049465171041706154),(624,111829881506892948957519927),(626,8892402627796626964589),(649,139100771664026),(651,9335146978823103701131),(656,7627107077052457967525339045756980),(662,1139547061408899260),(663,136355885244595),(664,9298262511619103187123),(667,2074218415081920548837513972483649457074216992),(668,53174028635073103473015026351792988192),(677,1139547611231748280),(680,1121523865061097589),(693,3539072),(696,62476251402708055010567876863376916520),(706,213856219643910),(707,106113677860911),(708,216055242899462),(709,26038665256),(710,4206118886174890459154),(711,222652312666118),(712,224851335921670),(713,27447951400),(714,3449143),(715,119859653607488),(716,3449175),(717,3547451),(718,3383424),(720,576527280542244920),(723,3318043),(724,26374209576),(725,26642645032),(726,26911080488),(727,129207582982319),(728,3187043),(729,1004405532986228875),(730,747746613329252432615714406440),(733,3350823),(734,3186987),(736,164378196393990),(737,1121502422638190768),(739,3481903),(740,3547439),(741,1139516820946100369),(742,3186995),(743,213310893555784),(745,207996898847108949220239237138),(746,1121528811319722137),(747,986406529451401350),(748,1139543212648317098),(749,3383639),(750,3547447),(751,138553096405056),(752,1785981),(753,3416379),(754,1693419988129865753),(755,11806479192865622130736),(758,102814740209692),(759,2892097),(760,3547457),(761,999917878962176135),(762,3099395317538511470598),(763,3187015),(764,218258695880776),(765,3318099),(766,4132561623150076985416),(767,224306009833544),(768,222656742391880),(769,11437733490063571353655),(771,3383631),(772,3481935),(773,3514703),(774,16913465473),(775,3187027),(776,35737819283481),(777,6936866361981906311838118422577222),(778,130853696299147),(779,139101174358176),(780,562985691509047338),(781,3514711),(782,4722884455657577693222),(783,130857655943345),(784,3514715),(785,916177787583101432530488442964),(786,1058466322579603590),(788,16980517073),(790,3514721),(791,589312353927108400713109340186),(793,12322906983029065572432),(796,3383655),(797,3449191),(798,3481959),(803,3383659),(804,3416427),(805,3481963),(809,576493741612089370),(811,136353804386393),(813,563012083009585200),(814,563012083009781840),(815,3416435),(816,3449203),(820,41875712506514935022449714145568800801),(822,36574175471417936736157721),(823,7084252354570109820987),(825,126455515504777),(826,96718788228419618752167965),(828,576529479565672508),(829,8929206034050524577814),(830,576496490458251296),(831,4722659247634904252433),(832,3408000),(833,3440768),(834,1085498363892015185),(835,576509136654090262),(836,9003105606939157643476),(837,963856092365529116),(842,138553096011792),(845,1117010367815032890),(846,8191340775807120760979),(848,9334894775043001237638),(853,127005875364010),(859,136354072559645),(865,132504104468637),(866,16913219740),(870,2064513),(885,9150639005139001606187),(888,127006546518191),(890,10470228001),(891,106115489857583),(893,16980123777),(895,13577938607485915627568),(897,13208765064919227703399),(916,61484056457401133789705074582578061410),(935,576522881891786822),(938,8929174493463661822102),(941,183626025746502),(942,119311240405195),(943,1117019161626460249),(944,38690090848684714022527008),(945,562985690770702365),(946,316950431645544216716296650784),(947,3449209),(948,3088705),(949,10201538649),(950,119311441690777),(951,13872496542763753201752),(952,576527280542253112),(953,8486331036854822027398),(954,70374650413088),(955,1080990364070625361),(956,16107307089),(957,378344154973241384),(958,134704335896755),(959,576527279736946744),(960,544999334170386520),(961,100617260548153),(962,576522881690370096),(963,129205167055014),(964,4575283480918569156648),(965,11142297321521979711530),(966,828762948495417479),(967,11806425149669892284448),(968,131956026343536),(969,3506304),(970,2547840),(971,8855139778499468304443),(972,11142698173774585741350),(973,8523395679932774555783),(974,576527278596030496),(975,124523824041323385426673696),(976,1094477525801844870),(977,4206100871776380977170),(978,11437526296992653131814),(979,4464585000429071990836),(980,14020088512500382261301),(981,517290349550174368700421426915617247027247),(982,999917328803635350),(983,126457864577158),(984,16174669994),(985,16175161519),(986,132507124957359),(987,1139543212648366288),(988,1121523864993988761),(989,1139513522008596634),(990,103914385932352),(991,120407060603014),(992,549711573215706706861028483136),(993,7505387898412310103546520790720615),(994,16980123808),(995,1040432131183337622),(996,16643727447),(997,2892119),(998,1035943925054292115),(999,1121530462063755417),(1000,1121496924475826326),(1001,869298093987930257),(1002,1139547611231617208),(1003,106115422945458),(1004,1139516821147631770),(1005,108203104088588605979025455),(1006,864793943195344960),(1007,1085473625686343855),(1008,1139547611231699122),(1009,65289853400915678606860438),(1010,127005875372207),(1011,9298280537558256320614),(1012,15637422182),(1013,9187528005075795230806),(1014,2031745),(1015,67405547493827958780666004),(1016,1094495120471548039),(1017,65893910491366068329742475),(1018,4722929499351104151640),(1019,8929260079443331440723),(1020,1134992872366907451),(1021,13208413754460270542886),(1022,128650578813027),(1023,133056611278947),(1024,111834936590322284357967927),(1025,9150670558927857172656),(1026,16644964481),(1027,842274297670213779),(1028,1085498366644265136),(1029,3481969),(1030,130857655943357),(1031,130854434504879),(1032,16040878255),(1033,234209172063862790),(1034,32340684347767820887670790),(1035,999914576064487513),(1036,13208332681418425950255),(1037,138555109056627),(1038,12953255969),(1039,9150639008432972570679),(1040,549692228410123826006500188192),(1041,13651153631026661179442),(1042,1116998270905163831),(1043,1071985919098314891),(1044,12618397189271915790406),(1045,9187564043226314096814),(1046,16980476021),(1047,16980541501),(1048,792358094423645468038170869792),(1050,139104597450987),(1051,105561236906039),(1052,136355885498585),(1054,106115221545120),(1055,846821717517667809981486530647),(1056,130857789939882),(1057,15973458095),(1058,139104194756783),(1059,1139547061408858324),(1060,11585073225236054728730),(1061,13355929156955450859567),(1062,66526359715872),(1063,1103514963975757970),(1064,13355960682153647882282),(1065,16980082797),(1066,2140029501773875068934),(1067,15503966383),(1068,1085496717980950733),(1069,1612416766616289350),(1070,13577871088677286715472),(1071,102816283836459),(1072,83568722632727),(1073,13577366650333239574576),(1074,1071953480082743435),(1075,626472622171621152804904214728),(1076,76171477315288311585497263),(1077,9298280542513911234761),(1078,8634112159971199967296),(1079,136903694680169),(1080,136903694032953),(1081,9187577558973267247304),(1082,1914089222441615402),(1083,8486326530506415587462),(1084,106115221422129),(1085,2176963526717463412742),(1086,1094477526070509718),(1087,1094477526070542490),(1088,106115422830746),(1089,16980475965),(1090,13208332681419566800943),(1091,623996742166801316111747072139),(1092,73450729886136376067539078),(1093,8966117539351138853014),(1094,8191322754810400415879),(1095,1094498968359362743),(1096,563016481593032760),(1097,2072820),(1098,11806479192865420607517),(1099,13873055053439984148568),(1100,13356005721448725102666),(1101,9187564047074940551344),(1102,16913260759),(1103,38688873246482259215908886),(1104,16913399937),(1105,62480206769723252257225476491819876377),(1106,136905372786896),(1107,1099011914909311159),(1108,139101174431919),(1109,1071962826535731375),(1110,576491542320398358),(1111,202317723697256),(1112,33800035586603695829493650521491826543232985800768),(1113,193522167259168),(1114,1135043455740772441),(1115,13577366650333239312401),(1116,826975986097646090927729082438),(1117,7626502960197371288641319578730548),(1118,1139516820946133145),(1119,126458468204646),(1120,15772401839),(1121,11437819058456290058278),(1122,8781713157805590659276),(1123,576493191252230170),(1124,133603213631642),(1125,8486502191785355919560),(1126,1657386792527601711),(1127,8929260061856649109678),(1128,16175161566),(1129,13208413754460270772294),(1130,576509136654188614),(1131,1094498966614499475),(1132,15772475614),(1133,16980582643),(1134,8781695141208057888968),(1135,74962256325246109491986630),(1136,1121530463808970968),(1137,139104933011692),(1138,1058467972921311437),(1139,9298280542513844240568),(1140,12550815898),(1141,9298276039463033012434),(1142,13208337187767973240879),(1143,891425031574052344718489616454),(1144,1121530461929537689),(1145,9150670558927857172625),(1146,14161502355),(1147,1504264404861640778),(1148,1121528814205984976),(1149,69521167570066619963170950),(1150,96718234826095207838384153),(1151,1117015313335664729),(1152,116560246309013),(1153,4722875425365424463904),(1154,133605831123122),(1155,16175128798),(1156,9187573055923462799573),(1158,1040432681274515591),(1159,576496490189815840),(1160,4888650045273050160963861810184224),(1161,16980222109),(1162,139104060186811),(1163,122060488786003),(1164,122060488204315),(1165,106115489857593),(1166,576496490458316832),(1167,1085498367852282032),(1168,1425552),(1169,1666466560019808338),(1170,1630433370859986986),(1171,4132543606551738744872),(1172,85222285721734),(1173,6936818045460759527558),(1174,106115422879904),(1175,1657393389933256808),(1176,139104932692168),(1177,1139547610761756872),(1178,93698613726899766747914287),(1179,562985691509030944),(1180,1121523865061171383),(1182,16980476061),(1183,1085498367919390909),(1184,139104060186781),(1185,1666456664415027250),(1186,4575296993366718709800),(1187,1441218405574606873),(1188,1085494518957662409),(1189,1666456664482406450),(1190,222664862629960),(1191,1085473625686147217),(1192,9187550532427432255689),(1193,1085498367919333575),(1194,14630608971),(1195,130857655730351),(1196,106113677860989),(1197,797207507151323168),(1198,62476312257366017395436919340032163912),(1199,1139544311555875029),(1200,8191327264457341984921),(1201,22414991430),(1202,111834567592453638510764082),(1203,15090940898555117887506),(1204,846853145309220565352855535686),(1205,15973703895),(1206,8191322758108935299207),(1207,7674768884197953249416),(1208,986406530055225478),(1209,7464233779847732975262145337491528),(1211,139104396075234),(1212,199018786078797),(1213,1121530463808970936),(1214,224854221987880),(1215,1058466323049701515),(1217,1094505567107211466),(1218,1071983720075436198),(1219,986391685037965469),(1220,846779546028187787),(1221,63475173277808086433841299),(1222,8929224051203585507530),(1223,129204428857483),(1224,1540287703315832914),(1225,1071985919098699963),(1226,8670987650769452613770),(1227,1666466566462398514),(1229,73148646162831089302405324),(1231,1121502422705299632),(1232,936852638154358929),(1233,8781695141208057626798),(1235,11806749443478283223072),(1236,132505379938449),(1237,1139543759585239222),(1238,136903761952921),(1239,136902150955161),(1240,1121502421899804825),(1241,1121523865061171353),(1242,96718788498638895130804256),(1243,1094496769939841171),(1244,999919528229183635),(1245,11806479192865622065184),(1246,27381440584),(1247,139101174210669),(1248,16980476091),(1249,16980467899),(1250,1135043455740502105),(1251,1089974476467519658),(1252,1090000867967975594),(1253,576524531696156754),(1254,4722888963655520280658),(1256,972895730300797011),(1257,1135024764043100249),(1258,1062978719843696715),(1259,936828446482432033),(1260,139104597409949),(1261,12618090917005437370455),(1262,4722884453457749278807),(1263,1094503914685292727),(1264,1094498968963268755),(1266,1094478076094898330),(1267,1842040971433844776),(1268,792721505884709000),(1269,38690238395604159854518298),(1270,9335174031211086119112),(1271,106115422945456),(1272,139104597401793),(1273,6936682921528952782993),(1274,316943781815590009364673609738),(1275,1842034374364004401),(1276,93696068076206599713513494),(1277,777460801270952862130995806248),(1278,1071985919098839245),(1280,8966176086144348250251),(1281,8966117537701804040339),(1282,1121529913046376658),(1283,12953297041),(1284,1116992773347090489),(1285,13208332681419164295238),(1286,74962256325246109492125894),(1287,1139547061408899277),(1288,12618090910408166268950),(1289,12618090910408166268998),(1290,10201727009),(1291,289703359439220281805547921426),(1292,16980476097),(1293,16980517057),(1294,576493741612023834),(1295,139104597016753),(1296,138554908754137),(1297,1085473625686122641),(1298,1612413472376422503),(1300,15772475506),(1301,3910970980995000762378),(1302,851283146124779574),(1303,846779546028163211),(1304,132506923581627),(1306,130853696299051),(1307,106114617417881),(1308,37783396483989687744757812),(1309,4206100871776380977179),(1310,11806479223652350337056),(1311,1747432393037717551),(1312,96718788228419618550841369),(1313,1819489987075645487),(1314,986394433816969373),(1315,824256600088977543),(1316,132502896590993),(1317,1094503917571219669),(1318,981904030141407378),(1319,9297861653864911667232),(1320,100615582834826),(1321,16980082865),(1322,2072753),(1323,103366643802259),(1324,87971467575444),(1325,1044952773643403353),(1326,130857789948079),(1327,1117025214578606255),(1328,8966135548799832473746),(1329,8486502191235264069766),(1330,69521425968616430548181126),(1331,1094498968963571890),(1332,73450582456316567458594962),(1333,316950131222090942203143323680),(1334,71939609680754869359984774),(1335,599232499111764944048062873734),(1336,111829918476942290041921591),(1337,20065976360),(1338,1878064824006098994),(1339,576487143736950822),(1340,11437499272096421175334),(1341,132504104689848),(1342,896335691906120106228134535266),(1343,1049460773398061206),(1345,132506923581642),(1347,139100771729562),(1348,13356582223432714371114),(1349,1053964373293940875),(1350,11585118260682304167978),(1351,8634058074443668545626),(1352,1080981568514555993),(1353,8929205975224974860378),(1354,13651113095330943262770),(1355,10469515297),(1356,9335174031210683580598),(1359,1179695),(1360,936845488912662575),(1361,9335174031211019157688),(1362,1135043461848514738),(1363,1085464278964977830),(1364,1116998273120755879),(1365,8781690634858845749382),(1366,1035945574924869696),(1367,1139543759182545066),(1368,13872496536164938293303),(1369,139104865640627),(1370,1139547061341700271),(1371,999919527893622923),(1372,139103993348271),(1373,16912711771),(1374,9298276039463570030770),(1375,1080995317913796655),(1376,1504261105521393734),(1377,73450730043779953600913542),(1378,968374537145409671),(1379,76170812682995428460666956),(1380,1085494517279621265),(1381,16175194339),(1382,1139547611231781052),(1383,128651249983597),(1384,1278077),(1385,1071983716719779975),(1386,1657386792259166225),(1387,129205167063215),(1388,130307900006575),(1389,132506923581615),(1390,1121530463741853880),(1391,999919527356768395),(1392,1058467972920877195),(1393,35737886392352),(1394,130307094601894),(1397,65289410570967669760229521),(1399,1139516821147680944),(1400,1121528814205984944),(1401,11585037196439035723823),(1402,8191340772506639499410),(1403,999919527893885085),(1404,1585337445162614816),(1406,1094503917571219657),(1407,1135033558256771143),(1408,12886081569),(1409,139104530301141),(1410,9150454358104572559512),(1411,73146875099735434166681735),(1412,103915661418662),(1413,13208386729564038815782),(1414,9150454358654328373400),(1415,103366643605651),(1416,122607359090854),(1417,16175055023),(1418,108208048306936699987705926),(1419,130853696299047),(1420,69521425955105635021537414),(1421,74962293209700666021634215),(1422,75264635363083714307678358),(1423,1094498966211616915),(1424,1085481870144282769),(1425,106115221422237),(1428,1558304301049856026),(1429,9298249001915302977622),(1430,1630361895557619754),(1431,16174768303),(1432,128103306305670),(1433,1121528811319943351),(1434,544971292731113504),(1435,968375087236792473),(1436,100615448084504),(1437,16980517052),(1438,106113677795356),(1439,75263491412736369298186390),(1442,106115422945455),(1443,138554908754131),(1445,113643749955257346237980728),(1447,930969599633468174883711811655),(1448,999919527357014173),(1450,102815746990234),(1451,1094478076094898346),(1452,842270998262898835),(1453,1121523863517585497),(1454,1058470170803429546),(1455,118209782145048),(1456,1071985919098495146),(1457,968375087236792467),(1458,7121285486749288890539),(1460,16309346410),(1461,15503081578),(1462,1135044011537268920),(1463,11437499272096421175318),(1464,139104395731128),(1465,36271907132035531643879464),(1466,1085484072456224913),(1467,5111781311528574055189794104475704),(1468,9150620988537844391975),(1469,1085495069049110694),(1470,133605361377434),(1471,28455182449),(1472,747731501535123798469728419846),(1473,96718788444595699669393440),(1474,11437247068317056942099),(1475,9298212957725321977899),(1476,222109201014823),(1477,109412398870107956040917039),(1478,21270183533375360497716019850662862895),(1479,1094478076094898315),(1480,1067480120246591663),(1481,130306087846033),(1482,27180113992),(1484,7464233779847732975262145337466952),(1485,91284894117785883143168038),(1486,297140974715081595626671513649),(1490,837770698042949747),(1491,4612231018310575874088),(1492,842259452384067718),(1494,1914089222441812010),(1495,4464490409992684773431),(1497,68724309000232),(1498,4722929499347882410016),(1499,70376328200224),(1500,1121528813869990059),(1501,4612203994514123972650),(1503,15435751495),(1504,96768768688167),(1505,599232500034174211926862971030),(1506,35738154827808),(1507,921139219441970303187357696050),(1508,16980541597),(1509,1067456476317171860),(1510,8006846298075407032460),(1511,139104933011644),(1512,4722884429816101527578),(1513,4612194960923368480800),(1514,11437526291494759424041),(1515,117581244339748101895807014),(1516,7504798598752878648182125481050152),(1517,9335174031210683621558),(1518,1675407238955417652),(1519,1000367381845531653392973578280),(1520,4612010313338176544815),(1521,1071986469458493615),(1522,13651108587333000773682),(1525,139104396075125),(1527,1139547061408899243),(1528,1639378441600868427),(1530,119861130002518),(1531,76473745654671269252628625),(1532,508942496047685664),(1533,4722911480553876881456),(1534,576519582752784426),(1535,4722884455657577725994),(1536,886401340035455312855132602406),(1537,42041886293353041827052630464945414358),(1538,8781438396992003932305),(1539,1035929081647349807),(1540,138555109884024),(1541,136905372786877),(1542,576508585958440982),(1545,1121528814340046993),(1546,130854434496657),(1547,2064540),(1549,138551351279680),(1550,130853629149329),(1551,15972311079),(1553,1135009920904814731),(1554,138551350747200),(1556,999919526350135379),(1557,1139543212849496240),(1558,139104395829436),(1559,106115489947808),(1560,8486484144393913065499),(1561,131949985988640),(1562,16980517051),(1563,9150404786065225777184),(1564,842273747645841542),(1565,9150666051479267631279),(1567,134702188167317),(1569,1786012),(1570,14967038108),(1571,16980074674),(1573,106114617442461),(1574,4722848400468722704410),(1575,16980517021),(1576,139104396099729),(1577,6937420966373134871370592548429897),(1578,4722848401019082498074),(1579,4464490409992684838969),(1581,1121528813870317752),(1582,139104396075196),(1583,106115154428032),(1584,102814874550411),(1585,103366643630219),(1586,139100771532939),(1587,1062978719843737770),(1588,106115154452608),(1589,562989540202487848),(1590,119859250946183),(1591,1139498677192310929),(1592,9187564034979037544632),(1593,138550948626490),(1594,4787188471190629277661340588286092),(1595,7859033637662647066764),(1597,12550643851),(1598,1139544312159625399),(1599,1139547611231772829),(1600,4464621008333423632416),(1601,601707171445247327774319198361),(1602,1135024762164027481),(1603,623997043402050974995499638963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568941,get4 s2568941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c43e8a930e65 0x1fec469812108fe 0xecc1db834d0572 0xf041e88b3917ea) (w 0x188431d84990776 0x16743c986830cb2 0x35c06f87dd117e 0x11fe06385530202)) (q (w 0x2ce41db82b90a6d 0xeec1e083d10db6 0x1c36c86df0932 0xb742a9847f0202) (w 0x1d521d4c3a90426 0x280c40b83b70e06 0xeec1e086db0146 0x1a0c31d8009176e))) (q (q (w 0x9a44f9869688ff 0xa8414e86c70366 0x1cc42f4821f080e 0x20c1b6859d16c6) (w 0x1b6c050881700ee 0x245db83c10ebe 0x404350847f0e2e 0x99a03bc3a905ba)) (q (w 0x1da23fc16f03ca 0x1b6203bc3a91042 0xf0433d43a9952e 0x10944bc89728933) (w 0xdf44ae8505067a 0x20a41ce82bf069a 0x143c1e0845b011e 0x29343f142bf89da)))) (q (q (q (w 0x2c0229bc5050d12 0x19ee07f83a918de 0x19ea344c2851255 0x19ee03b82dd0202) (w 0x126234bc0d70751 0x42c2a9808f057e 0x186c2ce866b0cb2 0x1e0434086490f26)) (q (w 0x85a15fc6db0782 0x14da24cc00703e2 0xafc24c821b144a 0xf943c0821f0a1e) (w 0x1c07f86db0782 0x18ec22d83a90216 0x2ca438a42bf8d06 0x194c36b44998e32))) (q (q (w 0x2d741a68499052a 0x10fc15c84250772 0x86c0e681210882 0x42c050821f166e) (w 0x68c5e084408933 0x10841db84db0572 0x28424c83e50776 0x1964310863b057e)) (q (w 0x116c2ce87930d06 0xea406c86df0216 0x31c01e803b0d2e 0x10865d483a8857f) (w 0x205c36f878307c9 0x2403f80790102 0xb74080867b057e 0x1dfa03bc0770426))))) (q (q (q (q (w 0x17a411b8a410f4e 0x315c15042138b3a 0x16742f480590682 0x1b9c03b86e280b3) (w 0xafe0f489e080ef 0x1e416ec07f10ed 0x12661c780fa8683 0xddc15983851631)) (q (w 0x19ee63280e48a6f 0x2f234bc4051909 0x10ec35446a18236 0x1c0e38b871d0e32) (w 0x1d561e888b10d51 0x240f28a870d89 0x1f7647d80088ebf 0x13ec16b85150ba5))) (q (q (w 0xd541cd80651396 0x1d5c3a28009084e 0x1004201806f0e5e 0x1e4c30d884d080a) (w 0x7fc34b86830cc2 0x1a5e1aa8be48ba7 0x9343af86890ba5 0x1dc468867b0fba)) (q (w 0x222e9c0771626 0x2b1c3ab447f88fe 0x10143bf87710806 0x174e46485d28cf7) (w 0x14f411a84610ec9 0x1d9c2888891147a 0x1a262ce85e90d06 0x1b723afcab50e75)))) (q (q (q (w 0x276c36f45d38ba6 0x1e4c30d87e38dca 0x20a636d83c11043 0x8d4213894503c1) (w 0x1bc39087450462 0x192438887570cf6 0x19ee20184050d02 0x1b6435182130dad)) (q (w 0x100c20080a11067 0x22c65af8a6e9077 0x1da29bc53714c5 0x276c37248bf91a2) (w 0x28441986de91f7 0x20ce29b84030802 0x14da485c829000e 0x1c48583d116be))) (q (q (w 0x20a608085d31052 0x1a7c200840300b1 0x166202884d0e42 0xe7416b8011069d) (w 0x25721a7c6db073e 0xfd413584810f4e 0x100420286830ece 0x1b6437083c10806)) (q (w 0x1c1b981cd0dae 0x1b4c36d843109da 0xb0c06685f48d3f 0xdcc0e688c70902) (w 0x1a7c383873d02aa 0x186c218802b000e 0xf0420184010f26 0x2a22161c6d30db6)))))) (q (q (q (q (q (w 0xfd4463826907d6 0x40416143eb82aa 0x19f41188a428587 0x180413485f5923a) (w 0x298c29788b30ac6 0x1c04388883b10ee 0x10143c9862d0da6 0x1a7e08084030802)) (q (w 0x7341f5c3eb0dc1 0x1a7c374883b10ee 0x1b4c3408649080a 0x2b0234fc1010ba6) (w 0x1e4c30587090836 0x20ec1f580aa9077 0x21dc1db81cd0572 0xb0c1dd83d116be))) (q (q (w 0x1b4c34086491052 0x1a7c36f43eb8ba6 0x174c41482c307d6 0xfae43382b68587) (w 0x1ebc1f584b912a5 0xb0a34fc3bb076e 0x1eda161c0771626 0x1d9c1978835112e)) (q (w 0xb0a3d7c683109a 0xb5c50b42c3917e 0xd5450984fb1396 0x1a0c33087930c36) (w 0x28c3e68a629053 0x100c41486db10cf 0x189c0ff84230802 0x1c2421380650b3a)))) (q (q (q (w 0x2d7c39448298e0e 0x20a41dd83d10d36 0x2434186610c76 0x1c343838709084e) (w 0x186c47d86da8d37 0x33c17f47298f26 0x5416b85cf0b0a 0x1cf40328a111426)) (q (w 0x1ca400487410fee 0x1e4c310861b0db6 0x100421182c30d36 0x174c2ce86270806) (w 0x544338008802b 0x2f0c40b40158586 0xf4436d8b5f076e 0x174c00a83bb0782))) (q (q (w 0x7a43e6850c802b 0x5421880cf8012 0x2fbc2ec40158586 0x5645f80148587) (w 0x5600a8b1300ed 0x9a424086010be9 0x126c423856506f2 0xc4c0aa8427090a)) (q (w 0x1a043ba87330c92 0x1cc4344873b0f5e 0xbfe1e087370e0a 0x102c2888a3d1175) (w 0xc4c2ce866b0bd2 0x40438a875f0eea 0x1b4c1e087370e62 0x40438a86db05fe))))) (q (q (q (q (w 0x12bc52f437980ee 0x28f41e68be08903 0x16742f48689126e 0x17d605085368ba7) (w 0x290c3b285fb18a5 0x24dc2058a3d034a 0x16742f483c10eea 0x102234dc7930c36)) (q (w 0x168429e81e10526 0x158c2b2850f0936 0x167433583c104d2 0x10260aa86810c92) (w 0x95411882351475 0x554204891d07ea 0x1a6c39d87af0e66 0x13b4382856b0b36))) (q (q (w 0x2c4c36944098782 0x1c540ff86db0812 0x17a441844098e62 0x28f45f047058b3a) (w 0x16742f48729926e 0x5436e4741879a 0x1d7e4688718802b 0x24aa3b2c03f07f5)) (q (w 0x30a436047f7945e 0x109c414c4131396 0x40438e87170e32 0x11fc18383fa9063) (w 0xd3421c839a908f 0x19ac30d8af70a7a 0x16743c988290d82 0x1c7428887130826)))) (q (q (q (w 0x1dc41884bf12d6 0x1c742888717002a 0x273438c48298202 0xecc1a688d10e2e) (w 0xf4438986a90142 0x144441483bb0782 0x1dc080871d0e42 0x1cac344872e9053)) (q (w 0x2ed2418c39d0e4a 0xe6a433c67d034a 0x219c397889795fe 0x186c01f826304d2) (w 0xd3447a80090f26 0x22ee36983f907f6 0xfc47dc95b0339 0x1392485c4c307f6))) (q (q (w 0x139629e855d08b2 0x2424381e510bd 0x139428885550e92 0x19ac33b86490346) (w 0x1674340867d065e 0x20a41fd82f30eea 0x1fdc13480770986 0x192453e44e5802a)) (q (w 0x1d3434081e5084e 0x139400487450eae 0x22ec3fb82691216 0x1396414801500ee) (w 0x1d26495876504c5 0x225a3b2c8670da5 0x1e4c30d83f9069a 0x1d2413487650e5e))))))) (q (q (q (q (q (q (w 0x20a400a84e5108e 0x1d5c5f2874c89cb 0x9a40e688670e8a 0xd3401f826304ce) (w 0x1a0c33083f907f6 0x20a400a87dd0da6 0x5b447d476589ca 0xfe41b68009108f)) (q (w 0x1d9426187f704d2 0x1394414801500ee 0x19f2272c07711a2 0x1d2451e826917c2) (w 0x16742f483cd190a 0x1d3421d88b48e93 0x6945da87450eae 0x1f7463182690cfa))) (q (q (w 0x1a0c31d86610e92 0xeec41480150da6 0x245c4e5443b89ca 0x1cac5958727084e) (w 0x130c42347258e4a 0x9a4392869d0012 0x5403b843b0fee 0x13941e083bb1052)) (q (w 0x1b4c4b587488877 0x139403b843b097e 0x2d72272c0151052 0x139423f816f060e) (w 0x10ee00a84330876 0x192423fc7c30e31 0x1a0c34087af0cc2 0x22272c7170e3a)))) (q (q (q (w 0x10ec1fc88f518ca 0x25c436d443b802a 0x10e438c839b060e 0xfec1a689cb084e) (w 0x19ac288853d07f2 0x1d543c9861b0b3a 0x1a0c330871d0e42 0x23c53744398e2e)) (q (w 0x1b4c3c9861b1062 0x15643744725869a 0x8dc4a387710e4f 0x1ad2395c59d0bd2) (w 0x1a9c35c86af0ba6 0x1c9453780a10e56 0x1b4c00a8439000e 0x1d32353c1010876))) (q (q (w 0x1c963448b8717fe 0x1ca638387290e89 0x1c94386869b0ead 0x1b6c1cd82d70e52) (w 0x1e4c30d85e90eea 0xbcc35389710b3a 0xf9c1fc83fb069a 0x40421d84390da6)) (q (w 0xb04394469b802a 0xfe41a6839b05ae 0x1e4c3ba85e90c36 0x1a9e36986db0b3a) (w 0xfe41fd836d0c49 0x10ec21c869b0d4e 0x1c22312c101002a 0x174e27a84270ba6))))) (q (q (q (q (w 0x1ca234dc7410e19 0xf3429c869b0ba6 0x1a0c330859d0bd2 0x2e1c428874c8a73) (w 0x14e22e9c7450eae 0xfec17985d3122e 0x2a0a2e9c6810c92 0x1a742e98009060e)) (q (w 0x18941dd83c10db6 0x10ec21c86d30866 0x2c4c0808077002a 0x24dc36b443980ee) (w 0x130c01f819d0346 0x1ad43e186b0807f 0x28411d45d38d5e 0x1f34537423b811e))) (q (q (w 0x8dc2e9823b0c4b 0x13941fc8705069a 0x19843c9861b002a 0xb0c34086490d06) (w 0x10ec03b84390866 0x1a74458423b8202 0xf041e886db0776 0x8ee00a843b0476)) (q (w 0x10e638b847f0e39 0x8ee03b8b130475 0x2ab221dc8870011 0xb5c36d82c10e52) (w 0x1dd42f4861b0736 0x1b6c1e0859d0f26 0xfc556447f8da6 0xe6c00486db15fe)))) (q (q (q (w 0x10ec36d87930c36 0xf0423f810100ee 0xdc41b5843b0db6 0x4041fc83fb069a) (w 0x1dca01fc0150476 0x11fe382843b843e 0xe74047839b155a 0xdac3c9861b0db6)) (q (w 0xf041fc834d0202 0xfc1fc836b0db6 0x1dc58980150476 0x2406986c4802b) (w 0xfe00a84a1002a 0xf041e88b39102d 0x1cdc344873a8477 0x128633d87150e62))) (q (q (w 0x8ec36d8b5f0c49 0x1b4c25083c107a2 0x1dc2668101007e 0x2201fc0771626) (w 0x139606e84a181be 0x5545c384130d91 0x31cc60d87f9143a 0x1b4c5248a4e8ba7)) (q (w 0x31c01d80d90ba6 0x306c3fc862e8c4b 0x174c36984c318e6 0x31c312800901aa) (w 0x27ac360462f89ca 0x19ee38087210e32 0x1c445c387f91439 0x2fa29cc67b0a72)))))) (q (q (q (q (q (w 0x67408d81a3134e 0x1b4c2618a490e06 0x205c1a6876b0a72 0x2ce42f4863b0cc2) (w 0xeec063859d0d06 0xec1e086db07a2 0x1a7400480d90202 0x18bc1dd83c10db6)) (q (w 0x1dc080803f09ca 0x1c5201fc8bf002a 0x2ce429b40bf85fe 0x2406b8c4285ff) (w 0x1e0c3824537802a 0x1e406981010b2e 0xfc00a853700fe 0x35c17f8bf48a6f))) (q (q (w 0xf441e080150012 0xecc5fa45398a6e 0x14e403c808101a6 0x14dc1e083bb002a) (w 0x20fa272c01509ca 0xde437283551652 0x186c00a80c70db6 0xde627287930c42)) (q (w 0x1b7427281011065 0xf4417f437986f2 0xbfe1bc83c10db6 0x1b6a1bcc4c310ed) (w 0x205c3c9861b0fc6 0x5417f80790102 0x1b6c03b86d3017e 0xfc55a84e50202)))) (q (q (q (w 0x1e453140bf80ee 0x5417f8081017e 0x1dc01f84330586 0xe741a682fa817f) (w 0x29ba17fc7930c36 0x68c23c45378986 0xe6c1348aad0cfa 0xacc1c3834d0ac6)) (q (w 0x23c29b899b05f6 0x186c1978a0f05fe 0x2fc03b87930eea 0x139408086db007e) (w 0x20450782fa85ff 0x2fc03b801505fe 0x8dc38242fb807e 0x29bc17fcb390db2))) (q (q (w 0xd0458983930202 0xbec58984e5002a 0x29ba17dc077007e 0x1b6c34e8b131672) (w 0xbec1dd83c107a2 0xb0c05f84e500ee 0xfe03b8433007e 0xec5ab82831549)) (q (w 0x79c44780810012 0x2fe218803f002a 0x23c17dc47f0db1 0x1ba4004802b069e) (w 0x1dd42cc8403080a 0x1b6c1e086830812 0x143c3c185a0869f 0x1fc03c80810a16))))) (q (q (q (q (w 0x2c4c36d8431069e 0xfc00a80770202 0x2dc10c4079817e 0x43c0a0805d01fa) (w 0x1ae459c8269039a 0x84c12a88c700b2 0x1c443a28b870802 0x30942cd832f006a)) (q (w 0x100c00484050ba6 0x1b4c063856b0eea 0x16417f82fa80b3 0x5405f83930dba) (w 0x194a02cc0790202 0x20ec0e6852f105e 0xedc15c823b06f2 0x101437480770776))) (q (q (w 0x31c03c83d116be 0x1a7c05f86dd002a 0x2d7c1b184050dd2 0x1b7403c80770476) (w 0x16602c83d1007e 0xfc02c8007019d 0x1e03b8b130862 0x5202cc07f163d)) (q (w 0x2203cc0070942 0xde203fc3c10c4a 0xd341ce808f1566 0x1664004803d07ee) (w 0x1c03f83c10d06 0x15bc0808077002a 0x2203cc0790db6 0x16403c836b156e)))) (q (q (q (w 0x5401f8431000e 0x208436e4007917e 0x17d408540158782 0xea463780e4807f) (w 0x1c07f81011602 0xea406b842080f3 0x5600a86da80ff 0x5405082dd007d)) (q (w 0x1c08080790216 0xb943dd8668802b 0xfe1d4810b03ce 0x33414b826b13e9) (w 0x5540e688c707ea 0x1b7421886e106e6 0x12fc25588f280f3 0x1b6436b80e500f2))) (q (q (w 0xac08086df1602 0xcb42878b4e80f3 0x126c20e841f0abe 0x55417c884b0912) (w 0x19242ce866b0dc2 0x1b741ab86090d02 0xfac53f87b6816f 0x1eb45ba40bf897e)) (q (w 0x3941c880b7017e 0x2403c80a10dae 0xea4580810b00ee 0x1e608080070dbe) (w 0xdbc36d83c11321 0x2640438085069a 0x1a0c2cc807903d2 0x42c1d486df007e)))))))) (q (q (q (q (q (q (q (w 0x5400381010da6 0x12fc2558494802b 0xec36b80e5016e 0x1b7c03b800902d6) (w 0xd04080800700fe 0xfea00ac0150da6 0x3184004403f860a 0xdd41fc40798752)) (q (w 0x2140508876810b 0x3fc085804318ee 0x2403c81f10752 0x40400380151602) (w 0x216172810a80f3 0x2de21982c30871 0x2dc390843b1121 0x1a0c34086610c92))) (q (q (w 0x42c04c871d0f82 0x1dc003801500f2 0x103c2fe40b78202 0x11845c6855d0816) (w 0x206c374853d04de 0x167433b866b099a 0x2fe1e086d70da6 0x1b9416187c30dc1)) (q (w 0x2fc53286da819b 0x1a043308649019a 0x21405b86e50d06 0x1dc21980790132) (w 0x1c00a86df0216 0x2ab41cd40798202 0xf0416088d4810b 0xfe41a6836b0db6)))) (q (q (q (w 0x1efc00a80790dbe 0x1c08080150752 0x562138b2c800f 0x1e03b8b13000d) (w 0x31dc030802516e9 0x7045248043006e 0x1e61ac84ba806f 0x185205bc16d04cd)) (q (w 0xdbc28640bf836e 0x33e125821a819b 0x5ae15a831b1319 0x84e18280df07f5) (w 0x2a7c11dc8570da5 0xb7643086da84ab 0x1be2172c12b0f49 0x1bba17dc68f15aa))) (q (q (w 0x12fc48f42ff904a 0xd060db819e8637 0x212a1a7cacf0dc5 0xb2c4464379893a) (w 0xe1e0dc805a8597 0xa6a1c8c3390dc5 0x1e5c38d43eb8356 0x279401d8ba88813)) (q (w 0xe4085442196ae 0xb3c09c84568873 0x4ac36f443b8992 0x1cfc09586f888c3) (w 0x1aec081868c88f3 0x9fc50f8b048207 0x12564aa86e088ff 0xe2250c1b7101d))))) (q (q (q (q (w 0xe225dc1111896 0x2a7a272c56d033a 0x674369450b80b6 0xb7616e86d48a5f) (w 0x248229bc1c71241 0x210c4cf419b8336 0x1686090846c8a73 0x17fa0c4c1610311)) (q (w 0x1b4a1e5c3cb079e 0x2e0c0d185d38fca 0x59421a45f5853e 0x6e456981991556) (w 0x12408c41998992 0xc5c26c45fd80be 0x622312c33d0cb2 0x65a0c4c2810092))) (q (q (w 0x36c5aa462f82fa 0x19ee260889a8cd3 0x18a33ec4b9127d 0x14ac47045fd8bfa) (w 0x1a3e2578af08d13 0x2722235c14f08d5 0x2d4045469b863e 0xbbc01440b5871a)) (q (w 0xbbe2be87048053 0x12cc1c6c17d0ac9 0x1a760f28b588afb 0x9760f2825d0615) (w 0x86c10b81351871 0x1a9e28887208d3f 0x106235ac75b0e35 0xd1c5fb46b981ba)))) (q (q (q (w 0x1c0e3d886d2868f 0xfba382c5830db1 0x764385470d86aa 0x1ca626188428e4b) (w 0x10c217fca0905fd 0xa742cb4445888a 0x1984341472b8e0a 0xa0c2b1473789ee)) (q (w 0x2374171844e8e7f 0x1d260b28c1c8e83 0xe821a0c56d0681 0x1c143c947558c36) (w 0x123e2b6848e8ecb 0xa3a3b9ca750d01 0xd5a3c1c56d02ca 0x8c4eb479790ea))) (q (q (w 0x1ebe112858a8f5b 0x15b43d8cc150071 0x1f0604380f48f77 0x19e23e1c03907c5) (w 0x196a2b9c49d0ae6 0x58436946798672 0x1f764d687d48f9b 0x240a041c08303dd)) (q (w 0x4540c147e38b02 0x4ac3ca82048fef 0x205e034858c8f2b 0x22da410c1f50b19) (w 0x53449348258366 0x203e261880e9053 0x11b2417ca2118b5 0x182c3c948318402)))))) (q (q (q (q (q (w 0x20ee11687709067 0x1e5a417c82f12f5 0x26a4275479785f2 0xef41df85fe907f) (w 0x18ce4198632908f 0x21462f4866b1145 0xf0c21187cb1421 0x217e16086868f97)) (q (w 0x2c52430c42f1329 0x1a0c42f863b0776 0x1a02433c2c1084e 0x5b431748758e0a) (w 0x1c3c11487008c5f 0x221e28884f690ef 0x231a446c4b91005 0x6ac0c9489783b2))) (q (q (w 0x15741c1851e8327 0x147e2ce867704de 0x2baa44dc31912dd 0x34c07948a3821e) (w 0x3ce19c866c81a7 0x17a336c039076d 0x321a26fcb3109be 0x2db423b82b305da)) (q (w 0x6ec55342b383ce 0x11de213873685db 0x1b8a39bc3a70f85 0x294c2fe47c38afe) (w 0x70c57745fd8506 0x197c4b245fd8bfa 0x219c37048b190ea 0x1c1437286db0dbe)))) (q (q (q (w 0x42c0e182aa90cf 0x1b8a45ac0ff142a 0x217c382857f1666 0x27404786a30786) (w 0x30e405286df0db6 0x15341dd8c32916f 0x198437284f70a1e 0x11bc4e188a10d06)) (q (w 0x115c22a8425086a 0x7342b688b5116e 0x274108820f03ce 0x1ba245bcc39003a) (w 0x22ee37086e3125e 0x2d1c1ba83850a99 0xe1457b8c16870b 0x30e405281e703ca))) (q (q (w 0x219a1c2c8b7041e 0x22fe48388d11666 0xfec427848b0abd 0x300c2b1448b87f2) (w 0x122e245825b0aca 0x96c498816b0ac9 0x10d422984730616 0xe1445f848b157e)) (q (w 0x23c0f281e70ade 0x74052820f0422 0x218a0b5cc39116e 0x9740cb43858356) (w 0x1b4c0f38787036e 0x22dc61c80a50422 0x1324433425d82d6 0x29404781e70ade))))) (q (q (q (q (w 0x9743698787116e 0x83c61c821102d6 0x1cec4e98a1082d7 0x1a0c2cc85e10eae) (w 0x1f2c389425d8e0a 0x6ac38e87150d52 0x296c548845909b6 0x23441c887050846)) (q (w 0x1e4c405862d10ce 0x1faa245c70506ae 0x1de42fe825d0672 0x27404781e7065e) (w 0x5e1078017014a 0x1b9435187cb0db5 0x241c22a80170dba 0x22d4382848b086e))) (q (q (w 0x7445b816b013a 0x83c1088c39014a 0x1ba00bc1e7011e 0x9642b289d30cba) (w 0x136c24d81a3032e 0x2edc52d845909aa 0x1b8c1ab880b0672 0x1b4c3c3856f0986)) (q (w 0x84438288b5002e 0x30e4052809d041e 0x65a00bc16b116e 0x8e20b5c1b716ca) (w 0x8e212ecaef1142 0x1b4c12e81c30692 0x84400b816b1666 0xc6434d4017841e)))) (q (q (q (w 0xd641d386da82d7 0x143c28c812d0a9a 0x1ffc27b84fb087e 0x47a12ec6e5096a) (w 0xec41ec82bd129a 0xdf428c834d024a 0x10f421f886705a6 0x23443ff84f709f6)) (q (w 0xd5c32f863d04ba 0xbb438286d310ea 0x10cc36f816714f6 0x20bc374845908ea) (w 0x84404781cd16da 0x83c00b802b0006 0x22c2092c1e70dca 0x158401e850f1392))) (q (q (w 0x18a40b38c6511f2 0x49450d84b90506 0x5c0f381cd0dca 0xf644d680a8807b) (w 0x97654a86c8824b 0x5a15ec4990a61 0xaca1a4c2110c5e 0x1aac0cb834914a6)) (q (w 0x5c0b6820f0422 0x132a159c6d3007a 0x15942a284b108aa 0xad439b856f0ac6) (w 0xc09282a70562 0x61c1788aa0854f 0x14ac25e82b70302 0xa9c2a784dd0a9a))))))) (q (q (q (q (q (q (w 0x5c01e82b30316 0x83c0f381e50422 0x15fc11c403d8aca 0x3e405a854c854f) (w 0x2d60f282bd01f6 0x59e0b38c2304c5 0x59c06b80470169 0xf601e820f002e)) (q (w 0x11e3a981ab0e41 0x2a601c84170151 0x4942a68c65168d 0xc054821307f2) (w 0x62c01e825b1886 0x79410780170566 0x96412d8b5503ce 0x22c43724017807a))) (q (q (w 0x2a60b78c66807b 0x297205ac1370681 0x4962b68a19036e 0x59e0db856d1155) (w 0x4dc10681651579 0x6dc2b68341033a 0x2c6c4e28b7682df 0x5ec10f823d02de)) (q (w 0xd040ce82a5026e 0x1b9c306856d1086 0x79636981b7024a 0x83e0db856d0a71) (w 0x5bc0bd8b1b16ed 0x8f447f8341033a 0x183405a8167043e 0x83c09286e703ca)))) (q (q (q (w 0x2d60db818b0ada 0x8e42ba8b710dd1 0x49611f80b50da6 0x59e36982a70dc5) (w 0x8e2092c125016a 0x2d436981250fda 0x6ac24e8718824b 0x1c1426d84d5008e)) (q (w 0x5be0dc86d2808f 0x24244bd83df0489 0x7962608c130a4e 0x682107c2df08d5) (w 0xf8a109c1370992 0x25ec62d838b1012 0x2441cf423d8982 0x31c07a42598786))) (q (q (w 0xace11f88a8854f 0x21f215ec0170435 0x2c3a00ec01f003a 0x1ba200fc69d02ee) (w 0x2c3c00442f18cb6 0x204422588888683 0x7c10e88c900b2 0x1c7200fc1e7000a)) (q (w 0x1c1438c871708ee 0x132409c8984843b 0xaf615e82148273 0x6a43a3883f0d31) (w 0x113421843498356 0x261a1c5ca6706d6 0x40c36c43a7850a 0x9d620b82748207))))) (q (q (q (q (w 0x26d21efc5250a09 0x1324569444b8aee 0xd065c78340889b 0x1a23bc57f15f1) (w 0xac416540078af6 0x122e2bf86248597 0x2fea054cad90151 0x16042fa44998af2)) (q (w 0x132e2bf87f4896b 0xda269c58309a5 0x68c1a44037821e 0xa44382829e8693) (w 0x1e29a8006853f 0x2eda1f2c57907c9 0x36401b44dd8afe 0x14c61ee87f0806f))) (q (q (w 0x2da29cc2f30eb5 0x46c06240b781be 0x15de41b86d4818b 0x494373857b0201) (w 0x1b7c5df87fa8203 0x15fe36d86e70dc6 0xfbe1f780c701f1 0x4022c0c5c30201)) (q (w 0xace3e18c5f0566 0x59c0db8b09133d 0x8fc46b45838202 0x160c09a80090202) (w 0x59c05a88570862 0x59c05a885711ce 0x2304080823f0566 0x1a2a05ac167016a)))) (q (q (q (w 0x160e3ba89d30826 0x19743ba845916b5 0xacc07245c38202 0x1aec57086e08beb) (w 0x1ba42fa84130b86 0x2d415987c30dc6 0x1602092c1250ef2 0x16060928167037a)) (q (w 0x1d741f182750fe5 0x24e4014805f05d2 0x149c0ca804509be 0xacc56e88e7017e) (w 0x44c05a85810006 0x8fc0de82ab022a 0x65a014c1250202 0x2d40de802902c6))) (q (q (w 0xa63e18c5f024a 0xa407f8c690555 0xa63e18101047e 0xa601486f102cd) (w 0x1160148a1b0dd1 0x11602285750471 0x11436987290fbd 0xa60148101047e)) (q (w 0x39c071803501f9 0x1164af889c806b 0x105c3d08c7b0d89 0xa0c420856480bf) (w 0x28341da40b582c2 0x224c15b85010592 0x20ec36a40bf8ada 0x1aca071c6e707a2)))))) (q (q (q (q (q (w 0x38c35686b10e9e 0xae41d585050a1e 0x201405f82b111be 0x79c05384170ada) (w 0x1142568c3503d6 0x15141da405f80be 0x14042a640e38a0a 0x128412280e30746)) (q (w 0x29c2b6844f14da 0x1b12053c1eb03ce 0x31ec05383ab07be 0x17e20b805f0f42) (w 0x3054053c0270d41 0x1e841d78c7b187e 0x254401c844f1366 0x312080c3dd0ada))) (q (q (w 0x31ec60a8c3f004e 0x2401c8b450ada 0x7ac28281010a8e 0x17c1ee856d12a2) (w 0x305448080a6804f 0xeb43d084a118f6 0x15b44a883dd004e 0x9e02f8039008a)) (q (w 0x2aa43f780b511d5 0x305425089010236 0x1142b68c7b0b66 0x9c02f87a10072) (w 0x1b9c5e780e4804f 0x15ac2ee8205045a 0x1b543f4828100bf 0x115c09086a3188a)))) (q (q (q (w 0x10ec1678039089e 0x15b40e681e7004e 0x1b4a013c437082e 0x2b540238695182a) (w 0x11643f387210672 0x1cd2023c56d080a 0x1164023873b125e 0x10dc2ce865900de)) (q (w 0x105c28385470fae 0xeac227846f1142 0x11e623856d0a1a 0x15b4413816910c1) (w 0x23a46238533008e 0x11420b80270a0e 0x105c3f080e4804f 0x85c01c824a808f))) (q (q (w 0x2eba037c0290f8e 0x1b9c29f84030802 0x1a0c3b386dd0daa 0x116416a8471100a) (w 0x1fbc17f872a814f 0x26a412383a90236 0x9a433e82890be2 0x1fb404685650ad6)) (q (w 0xadc46f8913097a 0xeac2b6844f014e 0x1be1d6806f082e 0x2a92046c0c30ac9) (w 0xdbc287804700de 0x11e022850d0a0e 0x9c3be88931139 0x84405f406f808e))))) (q (q (q (q (w 0x15b425c84bd08f6 0x30e1468c44814f 0x149405380c58aca 0x151c1d7821a814f) (w 0x4062b6845108ae 0x46e1d284490a9d 0x83408d80e3089d 0x14142b681010422)) (q (w 0x38c053853281c7 0x1bc2828047008a 0x5f44d4819a814f 0x11ec2b2867d02ee) (w 0x261415b8525097a 0x1bc28280450ada 0x1594421813c81c7 0x4064a482b7096e))) (q (q (w 0x4f405f84bd1089 0x15b429280e30202 0x1ec0028505008a 0x9c03780a714c2) (w 0x15b40d04027808e 0x9e013889c808f 0x16bc2b6817516c1 0xdbc0f5850c80df)) (q (w 0x2fe0dd8536814f 0x38e10883ad0a19 0x332080c56d0f69 0x2852045c08b00ea) (w 0x238c40140cd8072 0x9c2b684b9017e 0xf443b840bf913a 0x1b8442586d68237)))) (q (q (q (w 0xa443a86490dba 0x3fc07c83a8824b 0x3ec08c850a82cf 0x504339808b18da) (w 0x15b40ce80390da6 0x5ec0148027008a 0x30c2b28181030e 0x33a022c417113a)) (q (w 0x15b40ce80450072 0x15940c0817b0052 0x11644e88db0186 0x38c0cf81250da5) (w 0x159424d8181008a 0x105c44e856d0186 0x22e2bb86e6808b 0x1b9a061c8770dd9))) (q (q (w 0x1b8c067c6df1696 0x1a0c3b3850f0116 0x7b42928805004e 0x38e05f889d008a) (w 0x1b8c3418767019d 0x22f435940cf900a 0x1be43a885e50f22 0x159442e82a481f7)) (q (w 0x4641458c428233 0x20142ce86590672 0x33c10f80fb043e 0x149440286830ece) (w 0x9c07184170a1e 0x227405f804503da 0x105c25988c4808b 0x12c404640bf8ada))))))))) (q (q (q (q (q (q (q (q (w 0x11644e8045017e 0x1a92046c8db1139 0x1bf205fc6af0f2a 0x4ac02f40cf8236) (w 0xbfc05f80cf0dbe 0x27bc2b1850f0e0a 0x79c12482830da6 0xe452a8c47039a)) (q (w 0x2274022808d016a 0x9e20b856d004e 0x9c27f873f1139 0x114623889c808b) (w 0x9ec617825e808b 0x42c3d88b0080bf 0x17e2b680ff00be 0x3fc5038c4b0199))) (q (q (w 0xb2405983b4811b 0xa9415b82490176 0x60427e85290862 0x158c5e784b3097a) (w 0x227414487c50aca 0x1592059c0270052 0xe42b6884314ba 0x2d620b80e514aa)) (q (w 0x5f405dc56501c9 0xf4417740bf8302 0x1b64066c6a30dce 0x227446d82ff0216) (w 0x2da2067c0b3016a 0x192436e86d702a6 0x10c43f288750da6 0x31421284b30302)))) (q (q (q (w 0x31620b80e5082e 0x11e01c8137008d 0x1a32071c1b9131d 0x3ee36c86e30366) (w 0x11405980c5019d 0x8b40794027804e 0x1afc13c8710808b 0xd407b40b38ff2)) (q (w 0x3160848774806b 0x1c6a067c4c70da5 0x24a41fc40f38672 0xdac2f983070766) (w 0x2212084c02704ea 0x2efc1cd4119864e 0x108c19a89bc8237 0x944019815c824b))) (q (q (w 0x8dc373414184a6 0x87c59b81538d46 0xf043f886da82bb 0xaa408541958776) (w 0x9f437a419b81fe 0x2e9c242419f8216 0x66e0cf819a8367 0x66e0cd81bd0215)) (q (w 0x3fc1d481bd1259 0x34e04380d283d7 0x24106c02313d1 0xa044c481b914ae) (w 0x66e07f819b03d6 0x7ae160842711a5 0x1cc2108c3c710a1 0x1ce4399872303d6))))) (q (q (q (q (w 0x5fc02e81ca8473 0x8fe120890c8397 0x91600280271585 0x1eba123c4ed10d5) (w 0x24c5c2424b8442 0x53c0a3843e8557 0x17a410085e6828f 0x5542ce83f514ee)) (q (w 0x109c38342b384de 0x1e7437342c98e12 0xf0453542e98db6 0xba43bb86e70dc6) (w 0x7bc27688050db6 0xbfe0aa878a85d3 0xc9e5258afd056d 0x1b7a062c33b0189))) (q (q (w 0x1b8c37381ab0932 0xe8e30d839c86df 0x23221d2c005160d 0x79c44783730102) (w 0xeae223866c86e7 0xbb609a816105d9 0x17fc28d837f0ee1 0x16742f4829b13ce)) (q (w 0x167432c84d708ca 0x8d429d81c8875b 0x25f42ae41c98462 0x28e40f98bde875f) (w 0x26f45ca83af093a 0x1e0429e814f08ca 0x19dc335840b0a22 0x15e434186610b3a)))) (q (q (q (w 0xa409886bc875f 0xf344de81c90d82 0x167432c8677075e 0x4c620585110af2) (w 0xd720e4c8910d9d 0x1af4411820700d6 0x1b042c9802903ea 0x188c214857313ce)) (q (w 0x15ac34185dd0cc2 0x19ac29f8b4b08ce 0x173c31a860f0b3a 0xf041e689bd172a) (w 0x102c20781310392 0x14442a985791576 0x197437141318d9e 0x6dc56b41c98dd2))) (q (q (w 0xd76333851e83eb 0x121430c89f709de 0x2dfc325849d151a 0x9bc2b9856b0b36) (w 0xd764fb835c875f 0x89418982df0ef5 0x202c2f3865b09ae 0xe0c2b585f116fe)) (q (w 0xb7e24e826f0ae6 0x243a189c27d1445 0xe7a119c1a50466 0x2dca1dac2c10782) (w 0x53e0a782e10a76 0x13a218ac3150f11 0xe3c5e543c78e82 0x4d409b8006871f)))))) (q (q (q (q (q (w 0x10ee434856e87c7 0x1b0221fc55709ed 0xd4c27d44478196 0x19442c285f903aa) (w 0x133c25489450c9e 0xb6c0188011029a 0xd5c31e8b0b14ee 0x2ff418886810cbe)) (q (w 0xa423f41d5884e 0xd4e28885728623 0x2b02224c4c30da5 0x107c19644519066) (w 0x100420185ce88af 0x11ee54c86e488e3 0x1dca23fca670dc9 0x12a60ec88971232))) (q (q (w 0x2f3c12487f705d1 0x130c0b08a5704be 0xa942a980290992 0x128413f82a901fe) (w 0x21343734249836e 0x9240b08aae85d3 0xa44d542498052 0x2f3c0c08b0c895b)) (q (w 0x12de13f8029122a 0x92436985870f89 0x108a124c4ad096e 0x2a9437244ad8af6) (w 0x132628686e4896f 0x137e1a6842509e6 0x1b943f084450a95 0x9c40e98252888b)))) (q (q (q (w 0x13a61a683a284e3 0x1b92277c41711a1 0x1bec38244f3979e 0x7b60f686e489fb) (w 0x15ac27ec4fd0d99 0x1142283c5dd0a03 0x16fc16285f91416 0xbe45fe815b10aa)) (q (w 0xb1627e86830c76 0x1dfa122c2450dc9 0x119419b84db0532 0xcde27e859d0cb2) (w 0x22b2250c56d0941 0x1b5416e819f1236 0x3fc0f381cd004e 0xe408584fd0072))) (q (q (w 0x12840cd8b00833f 0x1bd202fc05f033e 0xe421c819f811a 0x142e0cf810a8873) (w 0x186228fc1b90fc9 0x1b642b681cd146a 0xfc402045378052 0x304641816310ca)) (q (w 0x6e402485370a1a 0x1ba436b851f0862 0x10e402f856d0752 0x142c12080270052) (w 0x412286c0291602 0x26c2046cb01011a 0x6e4046451f837a 0x11340a145378872))))) (q (q (q (q (w 0xd7c1d786df02a2 0x101420e840b0cb6 0x1e4c2cc860b083e 0x14d427686e30d06) (w 0x1b8429b80270db6 0x1b5c374850d0daa 0x23428f86d900be 0x13f407f84390a16)) (q (w 0x7344828c128287 0x10c40ce81510c32 0x1ba436b814303ca 0x17c286856d0db2) (w 0x10e4285808d0a3e 0xfaa02fc53701fe 0x13f43c2408d89fa 0x4c609886ca8287))) (q (q (w 0x52c0ec82210281 0xfae3b586e6875f 0x7c21b5c36b0dc9 0x141437241f189da) (w 0x141628486e48873 0x1b92217c42f0dc9 0x13b421a45098f42 0x13fe27f86e4886b)) (q (w 0xa82281c5030dc9 0x13f414d42a189fa 0x7be27681ee8537 0x108a1bbc4ed06ed) (w 0x1494372442389fa 0x147e29486e48a1b 0x150a292c4fd0a81 0x13f429e452989fa)))) (q (q (q (w 0x14ee27e853e8a6f 0x1b921b1c3630dc9 0x13b41ba436786ce 0xdc61b886e486eb) (w 0x135226cc4fd09b1 0x13f426b44d589fa 0x14f627e855c89af 0x1b920f3c1e70dc9)) (q (w 0x7a437245278a4e 0xa7627e829c83d3 0x10ca26dc4fd09b5 0x13b441c443389da) (w 0x150627e889e8a7f 0x1b922a1c4fd1159 0x21f4372454591c6 0x1f6276807c8a8f))) (q (q (w 0x16722a5c9090dc9 0x13f43b8455d89fa 0x15d627e86828ad7 0x1e4a2bbc4fd0d01) (w 0x13f41ab457989fa 0x15ee48286e486af 0x26322c0cb030dc9 0x13f44ee458789da)) (q (w 0x16be27e8a408b3b 0x1b922d9c9b70dc9 0x8437245bf94d2 0x170e27e87748043) (w 0x239a2fac4fd0c39 0x13f44e545f989da 0x18363f086e48bfb 0x1b9208ec4fd0239))))))) (q (q (q (q (q (q (w 0x13b4296460f8fe2 0x6e00d86e48a5b 0x1b9230ec8a70dc9 0x2b34372462396ae) (w 0x18a653086e48c4b 0x1b92317c4fd0ca5 0x2df4372464f93be 0xfd627e83f48ca3)) (q (w 0x1b92329c7d50dc9 0x2f6c372465d9546 0x148627e85208cdb 0x30da339c4fd14ed) (w 0x13f4606468189fa 0x1a2e27689c68d07 0x29aa34ac4fd17a1 0x13b4467469989fa))) (q (q (w 0x1a7627e877e8d37 0x1da33fc4fd0cfd 0xafc372407789fa 0xb0e27682c2857f) (w 0x1b9228bc5170dc9 0x9d4372405980b2 0x108621086e484eb 0x1b92350cc7f0dc9)) (q (w 0x13b422a46a598fa 0x1aa643f86e488ab 0x1b92185c4ed0615 0x27b437243df87be) (w 0x66627681988d57 0x225a356c7dd0dc9 0x13f433a46af89fa 0x1af627e885e8ceb)))) (q (q (q (w 0x1e5a365c4fd17f9 0x13f431946cd89fa 0x1a1e27e86868c67 0x2db20f2c1e50dc9) (w 0x13b410e46f189da 0x160e27e8582843b 0x1b9237ac8c90dc9 0x13b40b543418682)) (q (w 0xe2e1c586e482d7 0xf2298c5310dc9 0x7c372403d89da 0x1bee27e8772803f) (w 0x2aba00ec01d0dc9 0x281437246fd89da 0x1c7646d86e48e0b 0x1b92084c1090dc9))) (q (q (w 0x13f448e47239306 0x1cae27e8c4c8e53 0x1b92399c4fd1075 0x13f40924027804e) (w 0x6560ca86e4824b 0x8ca053c0a70dc9 0x13f462a423389fa 0xc9e19386e48e6b)) (q (w 0x1d8216fc4fd05bd 0x13b41d2473789fa 0x1cee50086e4874b 0xeb239fc88b0dc9) (w 0x13b404143ad89fa 0xace27e82b28107 0xd72062c4fd0189 0xdcc372435d89fa))))) (q (q (q (q (w 0x10ee21d86e486e7 0x752276c4fd0f39 0x13f422841d589fa 0x12a627e84a888a3) (w 0x1c2a02fc05f0dc9 0x43c07a44098812 0x1b961b583f889fb 0x2eb23a7c1d90a85)) (q (w 0x17a23abc357084e 0x1ff40f0475b8aba 0x3e23b0c6df0dc2 0x135a039c07301ce) (w 0x1bb2073c4d9041e 0x3e638487070fb6 0x872107c4bd13b1 0x1caa25ec6ef03b2))) (q (q (w 0xeec26e46ed83b2 0x1dae08387288e57 0x27da3b8c55d0c4d 0x16642ba45af8b5e) (w 0x1d6c14d47739422 0x1dd607f8c4a8eb7 0x10e2282c1cd0a09 0x9bc3944777869a)) (q (w 0x1dfe43784da8efb 0x1b9a054c42f0151 0x1e1639487818452 0xfe23c3c63d06ad) (w 0x212314c62900b2 0x166436d856b0452 0x21636d83c10aea 0xa7412580550b09)))) (q (q (q (w 0x1c3c02982ab020e 0x7fc3678b790e3e 0x21428085dd0be2 0xdac55a86d30db6) (w 0x15b45658629069a 0xa241348c4f111a 0x7fc61a88930a1e 0x21625c856502fa)) (q (w 0x9a4314c6810db1 0x130433e89a90206 0x313c2c081ff010a 0x1c7425c85650512) (w 0x1ca410084f6810b 0x1c0438482c91616 0x15d4330863b0e0e 0x13e406383fc8403))) (q (q (w 0x802384c1d90d2a 0x304c18c87090206 0x19842878c4f0cfa 0x24cc22c8a1b0aea) (w 0x5dc21985d908ea 0x12e42b282691816 0x224c2958085186a 0x1a5448c84f88403)) (q (w 0x130c36980f903b2 0x7fc22c82010ada 0x15d4330863b0a1e 0x302c0bb84330bb2) (w 0x12e42b282691126 0xd2207cc085186a 0x76425e829f07ea 0x6a45e2420183fe)))))) (q (q (q (q (q (w 0x1b4c10087010d22 0x138c4d484c30206 0x14042f880f909d6 0x143c29584330bb2) (w 0x9a4605817d02ee 0x15946278c351126 0x3e60428a1b0972 0x1c0435f80c30ed5)) (q (w 0x1c64172873c8207 0x76412883f50dd6 0x14042ee859b0206 0x10cc55a82c30da6) (w 0xa0c1348a1b03fe 0x21407c852d051a 0x40c260831c8207 0x21407c852d02fa))) (q (q (w 0x3e60ec86fa810b 0x2682081c28d0751 0xa2408141a982fa 0x10ac36541039676) (w 0x2bc40dd882a8403 0xb9613686948513 0x198c3228831178d 0x88411285ad0b26)) (q (w 0xc6444187288633 0x40c25c8553099a 0xd262ba86610c76 0xb2227cc1a51801) (w 0x14d425c83491382 0x1a2a1a4c43312ee 0x109c38c8b2d02a2 0x1c5438087190506)))) (q (q (q (w 0x10cc0ff89770692 0x21450d83570c96 0x9a439487008693 0x12e429689c10186) (w 0xd244e087068a57 0x40c25c81ff0a56 0xb9438b43499436 0xc62172cc310d8e)) (q (w 0x32c0a885d9151e 0x19d442482510452 0x40c2a984cd04da 0x166c2f881d90866) (w 0x15d4330863b0a02 0x313c50d834905ca 0x143c25e452b810a 0x54413485d90ac2))) (q (q (w 0x1c5406586af0d2a 0x286c25c81ff0a56 0x32e1a48433010a 0x972295c4270d91) (w 0x12e42b0850f12ee 0x8a4295831884bb 0x9a40bb87290bb2 0xb9406586c104ba)) (q (w 0x7642ba863b0cc2 0x154c26684330692 0x21450d8c4f0206 0x5e40d18af08197) (w 0xa220bcc729178a 0x1584296850f1296 0x111c38a425d8972 0x143c29d822905cb))))) (q (q (q (q (w 0x138c22c86e71126 0x9a4605817d1092 0x12e40ff81d904ba 0x166c06584c1189e) (w 0x15d433087670a02 0x10d212eca1b010a 0x12e41448c0b18ba 0x1d9c416853a8513)) (q (w 0x30c380829d0bd6 0x130427184590e1e 0x14ec3b4829c8693 0x5f412e8348888f) (w 0xa2429689c104d2 0x40c25c81ff0196 0x8a422340cb9436 0xb9438e878484bb))) (q (q (w 0x286c6278103010a 0x207c39442898196 0x15b425f87350ebe 0x40c55a888d0da6) (w 0x1adc0bc42e59436 0x2140ff859704ba 0x116450d8c4f0206 0xa2417284c109c6)) (q (w 0xe34065871d0972 0x30c39441798972 0x2140ff8597186a 0x5e450d8c4f0206) (w 0x157a042c0cb0e3a 0x220c042850f0972 0x4c10240858972 0x1bdc3694013840e)))) (q (q (q (w 0x32e14580ff0eea 0x1b4a081c3c107c9 0x41c36341798c2e 0x16432842078e2e) (w 0x143c28240598b7e 0xa261bd899084bb 0xb961a883830bf9 0x98407b807503dd)) (q (w 0xd4611688908693 0x8f2194c3290b85 0x8a414e423d838e 0xe363aa857886f7) (w 0x111e059866f0e41 0x138e11483c109a5 0x1c021d2c0a50749 0x1d62282c70b0fc6))) (q (q (w 0x13b438f452b990a 0x111c05987008ac3 0x111e2ab82508167 0x1a3437183430391) (w 0x22c3f143438dc2 0x176637186d90b7f 0xad615a83030b0d 0x2e720c4c1b90311)) (q (w 0x15cc3948bc50706 0x17ae4f3829c8b0f 0x65c09085070409 0x87c0b0825f039a) (w 0xa436a81bd054a 0x1c7407241bd84f6 0x220434580db0a0f 0xa4154811702c2)))))))) (q (q (q (q (q (q (q (w 0x45e0db81bd04f6 0x2d120b0c4130dd1 0x45e36b81170486 0x1372086c19b0219) (w 0x6f637188bb0612 0x26ea184c1c515e1 0x19be137844b075e 0x19d61bd826918b9)) (q (w 0x24aa257c4af17c5 0x13144c9417382e6 0xea4394467d885e 0x139a348c0b30db2) (w 0x9c20c46af9352 0x1afe14086228d6f 0x2742360c1b9032d 0x1b2621e84fb0572))) (q (q (w 0x1612375c2270ef9 0x1d4a384c05500a6 0xbec26d822518d6 0x2f1410f854f08b2) (w 0xd5c405877915c6 0xbec55686b485f7 0x2c0417983570c12 0x15f40dc861f0376)) (q (w 0x187e2b689570346 0x1ad61c889671379 0x54422582030c31 0x6ec407819d0dae) (w 0xe5c04986e90d6a 0xada35ac3bf0ada 0x164c23a8847061a 0x894110854f037a)))) (q (q (q (w 0x1c140e68543043e 0x2efc1c6834d0992 0xd5c40584310776 0xe436d86b500be) (w 0x14042f883570c12 0x1b6436a805f004e 0x1b6c1df80390c3e 0x9e38e80270776)) (q (w 0x1d42498bcb0d21 0x240b28783043e 0x11cc09c854f0a12 0xfcc29382b70992) (w 0x840b8830307e2 0x15b4336842f0e46 0x1d61e084ac8043 0x1b6c09cc4ed0dcd))) (q (q (w 0x1a32239c105082e 0x30aa239c4730676 0x1bea23ac56d0376 0x3240ee82710a46) (w 0x134027859100f2 0x1a3442386010cca 0x1c7435d84110dae 0x1b6c21183bf077a)) (q (w 0x11cc29a8105082e 0x305c2a985010b36 0xcbc23a8778809b 0x1dc401c8c17009a) (w 0xcec1e185c2809b 0x41420b86db0d46 0xf0c211404f809a 0x13e027868c8193))))) (q (q (q (q (w 0x15b41c88c510dd1 0x11c416c845084e3 0x52c4fd441b8836 0x17c42cd829f053a) (w 0x11a6322846888e7 0x11d601c82411639 0xada194c3290d0d 0xad61fc82b506d2)) (q (w 0x210200fc01f0add 0xeca1b4c56502f6 0x9742a144ad8136 0x105c39f425d8ad6) (w 0x191626387488c3f 0xe2a263c4c712ad 0x130c257438b882e 0x58c0bf8040895f))) (q (q (w 0x6b43bc86fe8083 0x1620b1c6e30dc2 0x1e1c58540a7814e 0x6c1a0821682ff) (w 0x258c423421783ce 0xd06049839712ce 0x150c2bc84f10745 0xe5e11680910e66)) (q (w 0xe8e11489f90a49 0x28f457182350b15 0x1dda261c55d0bd2 0x13c63b789910a1e) (w 0x94a0acc2fd02b1 0x3012019c2510066 0x3fc1d4810b0112 0x22c448835e85fb)))) (q (q (q (w 0x10142bc860b0c36 0xa5412846658782 0x14042ca859b16de 0x1d5a128c1d90aea) (w 0x116c457466d83aa 0x1a4644886e88d0f 0xe4235ac7250df1 0x2fa37cc32f114a)) (q (w 0x1ee435140bf882e 0xeec22c82cc8dff 0x13740a1879f043e 0x11aa166c55d15c6) (w 0xa8423b81f905c2 0xa7e2f48627053e 0x1b8c235c3910599 0x1c3e05f856d063a))) (q (q (w 0x1aec26c87bd10a5 0xe442ae84070cb2 0xc7238ac5530dc6 0x1c3c38a831d8ada) (w 0x1c3e05f84170dba 0x1b4c08b860315c9 0x44410f81ad07d6 0x159415482a50226)) (q (w 0x101c2ee86bb0f7a 0xc7437184dd0a02 0x1adc36c80290daa 0x1bea301c5530dba) (w 0x9ac0e9825307d2 0x17fc4fb8c150dae 0x126c28784d505c2 0x2ec32c859b0ac6)))))) (q (q (q (q (q (w 0x157428084010806 0x6ac36986dd09ba 0xe4407d8407035e 0x1b7435b856d0dc6) (w 0x2fc38786030522 0x2fe05f831d082e 0x6be197867b0721 0x136a05fc0bf1139)) (q (w 0x9a434a4253853e 0x6e40db8b00853f 0xc7607f82a9036f 0x2d605f80b50a15) (w 0x76453c80af0415 0x2fe09886d0815f 0x70c14387d31039 0x3fc22f8c168263))) (q (q (w 0x28dc49041318262 0x4c60988105103a 0x70e031832100b5 0x42c09887ad1601) (w 0x12458043e98262 0x4c41d4813107d2 0x10060988b0087d3 0x4c420080230215)) (q (w 0x140c12f80728803 0x1b840b584970c1e 0xc2b286e90cb6 0xc8444d85f3065e) (w 0x5f40ba81a3063e 0x1b8c16582b70386 0x27c05e80891352 0xfa41d4810b0802)))) (q (q (q (w 0x3fc0988b01016a 0x3fc0be81c2817b 0x42c05e876d0802 0x42a0b5c1311602) (w 0x70e05a813112da 0xbe42bc862107dd 0xd341bb867d0dc2 0x132c36f82cf0772)) (q (w 0x15945a886e90dba 0x1b9c1dd809f000a 0x1b8c18f875d07ba 0x2c041eb80b51352) (w 0x1db419080ff02d6 0x42c05e83a907d2 0x3e4061409f8262 0x70c09d834d0daa))) (q (q (w 0x1b7c22c82cf08aa 0x224428884cb0a6e 0x15a42ae86e90cd6 0x27c03982750a7e) (w 0xc8418f86e302d6 0x1db437389a90eba 0x2f41dd83dd07ae 0xfa408583a91602)) (q (w 0x1ce09880ff0006 0x27e09883a90bae 0x4c41d480b51371 0x2406c8c6e817b) (w 0x1cc07f80bd0dd2 0x2f60988b010752 0x26a40d1865b0dc5 0x9402e805b065e))))) (q (q (q (q (w 0xc1463b86e1056e 0x42c07f8043060e 0x30e0988b010752 0x30c004808714b1) (w 0xea4085807301fe 0x27c05e87bf0262 0x27e03981310752 0x2f636b87350dc1)) (q (w 0x30e34a82950e9d 0x114437080b511b1 0xb4c36e832f0572 0x3e604f82e300e6) (w 0x3920b5c0b50771 0x1db418f83a9127a 0x70e04f81310216 0xb2e05a83630761))) (q (q (w 0x30a167c0b512c1 0x2d41db808f054e 0x30e04482cb01fe 0x42c16786d51352) (w 0x4c458083a90086 0x65e0cb86d2854f 0xec3ad808d0346 0x17a401a80f504d2)) (q (w 0x4a443d403b8aba 0x6e40a186d30292 0x2c402d802b0346 0x42c07f86e30076) (w 0x2c041d480430dae 0x8a410481210a86 0x177436a808f0dce 0xb3c283832f0a02)))) (q (q (q (w 0x1cc00482a70216 0x70c03e83b70dae 0x27c07c80b50262 0x1cc00480430186) (w 0x1b5436b8b010752 0x42c07c81c3059e 0x26c1db402b8262 0x2d407c81c30056)) (q (w 0x4c436c81310216 0xee04d82448057 0xd402dc17d00c1 0x1f61ed88a2806b) (w 0xbcc2bc860b08ad 0xee415c81850646 0x12c07a80fd0102 0xac07f807d056e))) (q (q (w 0x21c05a83650136 0x4c41d481311602 0x206063829e80fb 0xd204dc1c10da5) (w 0x10c04f802b01fe 0xea4039807d0012 0x16a01ac1311602 0x24021802b01fe)) (q (w 0xea4580807300fa 0x60463a405b8262 0x1740308025056e 0x10c01a808900b6) (w 0x3fc1d48b010012 0xac04f80730262 0x96098810b00fa 0x34c00480d718c5))))))) (q (q (q (w 0x1cc07f80490502 0x2c041d4810b004a 0x137435940258262 0x942a787b90776) (w 0xccc3bd402b843e 0x155426a40358a36 0x88c29b8035067e 0x1a7432c866b0456)) (q (w 0x162a01ac3c10aba 0x16e11282210e12 0x211c1cf82d70845 0x1a7202ec40f137a) (w 0x17d2030c5c30d0a 0x1062007c00f0022 0xbb43694073816a 0x2d41e186da80fb))) (q (q (w 0x109442d40898d46 0x82c0e684de813f 0x1cba058c12b110a 0x1c4c11b889105de) (w 0x30e01480b50e5a 0x1b6419782110721 0x15742b682e90dce 0x35e17786e881a7)) (q (w 0x224061802901a5 0x1b6c16e83288187 0x30e05a80890186 0xa436a83970dcd) (w 0x22406186db0216 0xc3816a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1035949972367917177),(7,63229100089351),(9,767611684168065468537604784168),(10,13355960682153648021546),(11,1121499123834839191),(13,842274297670066290),(14,896319142465953906),(15,999901933895573618),(16,41376988307058068531616612304790347890),(18,1761313),(19,616563661026859866146051342425),(20,1581239),(21,9187559540175703318552),(25,1414163272303001611),(26,4612231016111686737975),(27,72845861093901949281116299),(28,14966702233),(29,1035946122064060530),(30,8634112159971267207218),(31,999919527558070411),(32,909824443253211275),(34,4464621029224144437273),(35,127008559784089),(38,8228234247457905778832),(39,1004423125910388880),(44,8338914727845095194738),(45,292765315551846418),(46,123323421648819865220546582),(47,9298280538114655928353),(48,72846562074660554299342880),(55,129207784693935),(57,1827034),(58,1585333595127021600),(59,9150666050929243381894),(60,34759827421229969580310534),(62,1085470326815514670),(63,864793943195303969),(64,851265549442179127),(65,116010692010099),(66,16980516919),(68,14966521945),(69,136352328237113),(70,11806425149670160793647),(77,132503030603822),(79,1612416774937829446),(83,8338914727844826472562),(84,1058472918575865970),(85,2064475),(87,93695994037013331371630617),(88,886458763679773548573985464342),(89,1135012671697158205),(90,1827031),(91,986391134678147211),(93,15839477948),(94,1053944571412996122),(95,9298276037809067155484),(96,828762948696744074),(97,1117015313335869465),(98,5905784849),(100,1585314902959194137),(101,139101174210593),(102,9335169477571867246624),(103,16040943662),(107,4575337514217754787872),(112,914332989407846546),(113,129204361502859),(114,2064602),(115,911160140858078926698029940784),(120,7674696811760307019912),(121,131954280898624),(125,131954281414705),(128,132506722230447),(129,544997684231725112),(130,10470162465),(132,1058466323452584050),(133,12886147105),(134,102816081780769),(139,136902151102522),(140,7261384920476589719386057563324422),(141,1540357522304196690),(142,18943669410322057190275958781503733807),(143,27112407080),(146,1837662170402979872),(147,13208413748962376736809),(150,3800263492205931544586),(153,747804643539490373091471999016),(156,136345280970784),(159,138553096323126),(160,777458383419313630123598921768),(161,62129386946608),(163,1612345298024603689),(167,4132543599405718667321),(169,136349642924089),(172,1630361895557357579),(174,9150553435097082110009),(176,2064413),(177,13577938677313427341359),(179,864794492884058145),(181,118211594469526),(183,11879456814),(184,1058470171944280203),(185,71031328720404924974973062),(188,139101174235182),(191,517972787999858726),(193,106115422748817),(196,1062952328141971601),(201,11142342363015744405542),(202,986362543550120025),(203,96768433111086),(204,8523359628592478822515),(205,102816082436129),(207,122608499752993),(208,15973343398),(212,114361894174865),(214,131951059410991),(215,136904701247569),(217,7342541798106049106441000790081576),(218,4132304886632685043728),(219,11879702561),(222,111230473644551599465095200),(228,1135039054674198608),(229,72543223887200860568289416),(234,2515303550009019421672902249234470),(240,13355929156955920621615),(242,75264524642091273383190642),(243,102816619585650),(244,100617327632498),(245,108203325485551235583762519),(246,1099002566376079474),(247,100067571810419),(248,102266595065971),(250,129205569806511),(256,13060808273374600577066),(259,1035933477881298977),(262,6493974576208073072775),(263,139104597155997),(265,15503646895),(267,846779546632380530),(270,70730646814484620961644594),(281,292759817054060569),(284,7261716727097430492021553269448794),(285,15503966254),(286,75264524642103368145371281),(287,1121523313090437255),(290,1035946121862733938),(291,9298280541962477576307),(292,139102583791803),(293,213309618331703),(296,34759015656392788417978390),(297,8357263916845346266559273704488992),(298,15503966352),(300,1540278906014588953),(302,63473070155292609173970966),(312,122605278298193),(314,120410953302130),(324,1540287703315832917),(327,1071985919098593450),(333,1441187618913452080),(334,1441187618913452064),(336,1441187618644951072),(341,11437373171306787553299),(343,220457719136328),(345,37782879758955350617096239),(346,581898921927755125688324218995),(349,6369444173129812637842476311650351),(350,1121499123901980838),(351,1017933924591100018),(353,9335169526511544582259),(354,17780513774476179783868162535894171658),(355,100957333674372041076719688),(356,8634112156672665083962),(358,508950742720446496),(359,972895730301067417),(366,117659959230487),(367,309519165923645180187874066480),(370,63228495978581),(371,8597218688323234226386),(372,136345348079648),(373,136903225057464),(375,9334597485234819104800),(376,1134969235685638192),(378,3357685765020355543046),(381,41875732781492666828910607954814042144),(382,8781609551371237990433),(383,91277847448039477437923375),(384,100957481266341228285886534),(388,1121528814205984961),(389,579423041849184339849221587059),(391,100949475379420385837260887),(392,9335169528157993132184),(393,1085473625619013777),(394,4575283480918904700968),(396,503677388511116232134092336718141211484215),(397,132506923434160),(398,106115489980449),(403,1058472920589369458),(404,48384350355478),(411,4464621020979015458849),(416,12322825909438941421591),(417,1135039063197352040),(419,9335174030111238922385),(420,56826413423914242232500339),(421,8006850813222590808208),(423,131957099831405),(424,4612231017210124361753),(425,4612231017211802509372),(427,424),(430,2535598340524442603861469882122289),(431,6937411062853300212682059015684176),(435,120410819158130),(436,139104194363567),(437,120410953375858),(439,9150666050919712956463),(440,120410684416114),(441,8338910223695779127410),(442,963886882650996851),(444,109412398870107955571154991),(445,11806461178467179749408),(450,111225787599529898595065903),(451,788217905451991176),(453,70730241089731879131857010),(454,47834259308566),(455,9039972066339973210266),(456,1966161),(465,7626953570371634206016490975977494),(466,7932937721842857205875),(467,1139531114798792861),(468,12886179873),(469,69521204589650608676610198),(470,2535600816102105108162437013962792),(471,52174531574125303540517569615538561070),(474,1540297599927115798),(483,72846562326922615833936048),(485,224306345377817),(489,36271058496239748084465688),(492,136903762043084),(495,1139547610090717298),(496,1121523314298642585),(497,999899734335611001),(498,544997684231733304),(501,16644243545),(506,481918149437308975),(510,120410080493651),(516,8855301948774091194429),(518,27381006365),(522,4575197900431021375516),(525,213312437182553),(528,6936818045460960821362),(529,193519952724000),(535,129208120270962),(537,15436898419),(538,15705333875),(540,134155586912370),(541,76171477220684131839893618),(543,111830250518345513156714546),(546,76473745645662968808358002),(547,94905289052747901348233258),(548,16175194158),(549,11806479192865622130720),(550,127005405601927),(554,1044962120431878259),(560,126447528566823),(564,15053047625036465766440),(565,1080926037338357792),(566,891425031574052344718489354278),(568,26038984776),(569,1072090530805345312993221885984),(570,75264635363105154784239766),(571,193521630511136),(572,8855473083357954695207),(573,9335174026812032729202),(575,1017933926738837618),(576,1117025214511497391),(581,226506979254320),(583,616563963369134864528970277043),(584,130857656139978),(586,15705260107),(588,544997684231667760),(592,122608500039855),(594,4132561623149539917864),(595,558506284291883080),(596,67103463184996986633248810),(598,8191327264458147045523),(599,132506923385007),(602,96722588789153246367678496),(603,1135043460707270770),(605,122608499794073),(606,579425458704555253046377447483),(609,14315236417676849315872),(611,15772025007),(612,124258908258418),(613,563016481458937944),(617,4464621020978478514208),(618,1657386792527921232),(619,1657386792527921200),(620,1657386792527724592),(622,7584022560),(624,111829881506892948957519927),(625,4464621020428722692128),(626,122607359049881),(628,1932160244524965910),(630,66526292607008),(631,132506923524311),(632,7627032830268672713277070407041111),(633,139104932561010),(636,59485386977857125768531098909794492454),(638,5792971277609987088524),(639,134705409581170),(640,432),(642,72542633564303475236790304),(644,842271545871089778),(646,139104933027954),(649,139100771664026),(651,9334894775044410531954),(655,139104664330354),(656,931043344219167655751412285492),(658,1693419988130136120),(659,136905641074802),(660,1693419987324829752),(661,1135043459901522009),(662,1139547061341356147),(663,130853696258094),(664,9187464955233519591538),(668,183632065863750),(669,1693419988130267192),(670,1711436585663037500),(672,3247018814125625311254),(673,30790016974870),(674,139104932954226),(675,842273746773524594),(677,9187564043225643262066),(680,1121523865061097589),(686,413),(688,9150449799522517778464),(693,66528238829624),(696,62476251402708055010567876863376916520),(697,563013732679901244),(698,420),(699,416),(700,428),(701,124259109585010),(702,16980467889),(703,13208985781440458965030),(704,139104060350578),(705,9298122869241979469856),(706,213856219643910),(707,309521281802300121991927529504),(708,216055242899462),(709,26038665256),(710,4206118886174890459154),(711,222652312666118),(712,224851335921670),(713,27447951400),(714,3449143),(715,119859653607488),(716,3449175),(717,3547451),(718,517970588104065111),(720,891425033308082321392344514600),(723,3318043),(724,26374209576),(725,26642645032),(726,26911080488),(727,1012731670370267162274479472665),(728,3187043),(729,999919524336787570),(730,747746613329252432615714406440),(733,3350823),(734,3186987),(735,74960485185548572250464288),(736,164378196393990),(737,5906235424),(739,3481903),(740,3547439),(741,1139516820946100369),(742,3186995),(743,213310893555784),(745,127005875372078),(746,1121528811319722137),(748,9150666030035836985376),(749,3383639),(750,3547447),(751,138553096405056),(752,1785981),(753,3416379),(754,1693419988129865753),(755,11806479192865622130736),(757,123624471534788698534379552),(758,102814740209692),(759,2892097),(760,3547457),(762,517972787932479526),(763,3187015),(764,9298280541413661147251),(765,3318099),(766,63779392733266),(767,224306009833544),(768,222656742391880),(771,3383631),(772,3481935),(773,3514703),(774,1139547610090455154),(775,986407080079450226),(776,35737819283481),(777,6936866361981906311838118422577222),(778,130853696299147),(779,139101174358176),(780,562985691509047338),(781,3514711),(782,1099002566443196530),(783,986407080079573106),(784,3514715),(785,846779546565165170),(786,1139547610761625714),(788,1116998272918454304),(790,3514721),(791,32989308665882),(793,481941791085092944),(796,3383655),(797,3449191),(798,3481959),(802,15772016785),(803,3383659),(804,3416427),(805,3481963),(807,1058449279075934322),(808,120410952908914),(809,1139547609419415666),(811,136353804386393),(813,563012083009585200),(814,9335174029561080250482),(815,3416435),(816,3449203),(818,5030513005691436874640720019488848),(820,120409073991837),(822,307043890308155370335036063782),(823,53175488817531951890326901203159859232),(825,26391433527334),(826,792358098593123057195991621664),(828,68727060914224),(829,1121528813870252208),(831,292764765259038737),(832,1116992767508578336),(833,47833655017494),(835,1657391190910009447),(836,9335174030110903435477),(837,846779546498056307),(839,1121528814138876080),(840,1134973634269085752),(842,517946946456313882),(843,111829881547431942942285874),(844,37481165033591828967522336),(845,8486340044604436758643),(846,66527433523256),(847,6899911046515867697290),(848,1139547610694262898),(850,1139539910891855986),(851,9298023770806375309376),(852,842273747041992818),(853,9335174030109628235890),(854,9335174009766783688818),(855,8892402629995918655633),(858,8855274924974552252467),(860,1004420377198420115),(862,56630755123222),(863,842273747042017394),(864,96218677297297),(865,132504104468637),(866,16913219740),(868,61484056442545548688442607980019204146),(869,58830449360938),(870,59380809293866),(882,999919528229159026),(885,4611978784842451255321),(886,4243233054552609906714),(888,1135044010865786995),(890,102816619380850),(891,106115489857583),(892,16711999569),(893,63779392602162),(894,1139513522277138547),(895,1121523864993988632),(897,16174628910),(898,1121520566325100658),(900,26105733138),(902,12765664862997775466522),(906,1139542653227499568),(910,16980582514),(915,16912392253),(916,35738154893344),(917,14563549216),(922,481918149437284378),(923,4464621016580431929376),(925,8670956105778502656114),(928,8781695141208057888977),(939,517973337956999210),(941,35738154893360),(944,109416420787241579843117103),(945,562985690770702365),(946,3506368),(947,3449209),(950,119311441690777),(953,517963990832963606),(956,16107307089),(957,378344154973241384),(959,111230362855973273595412528),(960,136343804387383),(961,1058470172212830383),(965,11142297321521979711530),(966,828762948495417479),(967,11806425149669892284448),(972,11142698173774585741350),(973,8523395679932774555783),(977,4206100871776380977170),(978,11437526296992653131814),(979,4464585000429071990836),(980,14020088512500382261301),(981,517290349550174368700421426915617247027247),(985,16175161519),(987,1139543212648366288),(989,122608097108113),(991,120407060603014),(992,5903665253401217884300),(994,16980123808),(996,16643727447),(998,12550758446),(999,1121530462063755417),(1000,1121496924475826326),(1004,1139516821147631770),(1005,108203104088588605979025455),(1009,508942495779250208),(1010,127005875372207),(1022,128650578813027),(1024,111834936590322284357967927),(1025,9150670558927857172656),(1027,842274297670213779),(1029,3481969),(1030,130857655943357),(1032,16040878255),(1033,234209172063862790),(1034,32340684347767820887670790),(1035,4206118886174890459159),(1036,13208332681418425950255),(1037,138555109056627),(1038,12953255969),(1040,4206132400272307453970),(1041,13651153631026661179442),(1042,13577366650333239451665),(1043,1071985919098314891),(1044,4132543606551738744881),(1045,9187564043226314096814),(1050,139104597450987),(1054,106115221545120),(1059,224306345467980),(1067,15503966383),(1068,1085496717980950733),(1078,8634112159971199967296),(1080,136903694032953),(1081,9187577558973267247304),(1082,3408064),(1084,106115221422129),(1088,106115422830746),(1090,13208332681419566800943),(1091,13651153631026661310514),(1097,2072820),(1098,11806479192865420607517),(1100,13356005721448725102666),(1106,136905372786896),(1113,193522167259168),(1116,826975986097646090927729082438),(1117,1657463217445486696),(1120,15772401839),(1121,11437819058456290058278),(1125,8486502191785355919560),(1126,1657386792527601711),(1128,16175161566),(1132,15772475614),(1138,1058467972921311437),(1142,13208337187767973240879),(1143,891425031574052344718489616454),(1144,1121530461929537689),(1147,1504264404861640778),(1150,96718234826095207838384153),(1155,16175128798),(1160,4888650045273050160963861810184224),(1168,1425552),(1169,1666466560019808338),(1170,1630433370859986986),(1175,1657393389933256808),(1178,93698613726899766747914287),(1179,562985691509030944),(1182,16980476061),(1184,139104060186781),(1185,1666456664415027250),(1186,4575296993366718709800),(1191,1085473625686147217),(1196,106113677860989),(1201,22414991430),(1204,846853145309220565352855535686),(1209,7464233779847732975262145337491528),(1211,139104396075234),(1212,199018786078797),(1215,1058466323049701515),(1221,63475173277808086433841299),(1224,1540287703315832914),(1227,1666466566462398514),(1233,8781695141208057626798),(1236,132505379938449),(1238,136903761952921),(1239,136902150955161),(1246,27381440584),(1247,139101174210669),(1258,1062978719843696715),(1267,1842040971433844776),(1268,792721505884709000),(1272,139104597401793),(1275,1842034374364004401),(1278,1071985919098839245),(1283,12953297041),(1289,12618090910408166268998),(1290,10201727009),(1292,16980476097),(1300,15772475506),(1301,3910970980995000762378),(1302,851283146124779574),(1304,132506923581627),(1307,106114617417881),(1310,11806479223652350337056),(1311,1747432393037717551),(1313,1819489987075645487),(1314,986394433816969373),(1315,824256600088977543),(1320,100615582834826),(1321,16980082865),(1327,1117025214578606255),(1329,8486502191235264069766),(1336,111829918476942290041921591),(1337,20065976360),(1340,11437499272096421175334),(1345,132506923581642),(1349,1053964373293940875),(1350,11585118260682304167978),(1359,1179695),(1365,8781690634858845749382),(1366,1035945574924869696),(1368,13872496536164938293303),(1372,139103993348271),(1375,1080995317913796655),(1376,1504261105521393734),(1378,968374537145409671),(1380,1085494517279621265),(1384,1278077),(1387,129205167063215),(1389,132506923581615),(1390,1121530463741853880),(1391,999919527356768395),(1392,1058467972920877195),(1393,35737886392352),(1401,11585037196439035723823),(1402,8191340772506639499410),(1403,999919527893885085),(1408,12886081569),(1416,122607359090854),(1417,16175055023),(1419,130853696299047),(1424,1085481870144282769),(1425,106115221422237),(1431,16174768303),(1434,544971292731113504),(1438,106113677795356),(1439,75263491412736369298186390),(1455,118209782145048),(1461,15503081578),(1463,11437499272096421175318),(1469,1085495069049110694),(1472,747731501535123798469728419846),(1476,222109201014823),(1477,109412398870107956040917039),(1480,1067480120246591663),(1481,130306087846033),(1482,27180113992),(1484,7464233779847732975262145337466952),(1485,91284894117785883143168038),(1490,837770698042949747),(1497,68724309000232),(1500,1121528813869990059),(1501,4612203994514123972650),(1503,15435751495),(1506,35738154827808),(1507,921139219441970303187357696050),(1508,16980541597),(1510,8006846298075407032460),(1513,4612194960923368480800),(1514,11437526291494759424041),(1515,117581244339748101895807014),(1516,7504798598752878648182125481050152),(1518,1675407238955417652),(1525,139104396075125),(1528,1639378441600868427),(1532,508942496047685664),(1536,886401340035455312855132602406),(1539,1035929081647349807),(1540,138555109884024),(1541,136905372786877),(1545,1121528814340046993),(1547,2064540),(1549,138551351279680),(1551,15972311079),(1558,139104395829436),(1562,16980517051),(1564,842273747645841542),(1565,9150666051479267631279),(1569,1786012),(1571,16980074674),(1573,106114617442461),(1575,16980517021),(1581,1121528813870317752),(1586,139100771532939),(1587,1062978719843737770),(1589,562989540202487848),(1592,9187564034979037544632),(1595,7859033637662647066764),(1600,4464621008333423632416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6a069c32f1221 0x156439440f5816a 0x8dc06b82370ad6 0xa437386d90112) (w 0x1b4a06bc0290216 0x13a412e40f983ea 0x22419441318af2 0x70e05a82dd0db6)) (q (w 0x224373822d0261 0x1b6c36a80910186 0xe72048c0b501ae 0x1d9c2ca85990746) (w 0x24604886a28187 0x1c1206bc48f056d 0xbac1a5413186ce 0x2d4452823d18b6))) (q (q (w 0x35c01041f58122 0xfc419387050992 0x15b421784910606 0x22437c85c28043) (w 0x167436e40d78122 0x23ba108c6db0dbe 0x2e5418d86430ffa 0xe4419a8271038e)) (q (w 0x137431d868d065e 0x2242ba80c50b86 0x1b7c5df80910a6a 0x31605a80d70db6) (w 0x19a206bc71d0121 0x112c0d186d71772 0x18c435d85f10542 0xcbc10f80c90826)))) (q (q (q (w 0x2d436d88a503ea 0x6220fac6e90122 0x1b4c35d86d71722 0xe1413c826f0d1a) (w 0x17c440584b5104a 0x1b8c06486310c56 0x35c37481f50722 0x7d605a86db16d6)) (q (w 0x18442e181a3035d 0x1cc36c81f50daa 0x24606280910112 0x258c20583350c25) (w 0xd5c2e185990c12 0x35c37481af8aea 0x1cc1f386db177e 0x2440628089016a))) (q (q (w 0x2f342a540898216 0x2460248c131816 0x31604480290385 0x22206bc32b1131) (w 0x27c2044c0c5033e 0x22435140c58a1a 0x67e3e480f48113 0x70403087e50115)) (q (w 0xba419d83910d1a 0x22401c856d0dce 0x1d0433d419f833e 0x2d42b6846f0376) (w 0x7d60dd868e8387 0xeba023c0470111 0x1b5a116cb6f0526 0xb340d1822d15ae))))) (q (q (q (q (w 0x11f40fa86e30722 0x15dc2f180390316 0x7d604485010bba 0x7640de8c470dad) (w 0x824105821f039a 0x68c2268aab0242 0x70c3718391059a 0x1b642b681f5086a)) (q (w 0x17742ae86590db6 0x2d402386d50a02 0x6f60448039033e 0xcec33d81c10d19) (w 0x6f20e1c32f0722 0x1b540e184230682 0x67c0448039008e 0x182c2ae86270db6))) (q (q (w 0x6620cfc0b50af2 0xca0ccc0b5026e 0x16dc2b1858904d2 0x254287881b0026) (w 0x29e42b581490126 0x22c55880c303b2 0xf0436b81990daa 0x62c37386d9021a)) (q (w 0x2c0421b80890072 0x178c2ae866b0aea 0x1b6c28085dd0aee 0x2c42061c0b5033e) (w 0xa643bf41998372 0x48437188c3043e 0x6e417e8b111826 0x17742ae86590ada)))) (q (q (q (w 0x6f60e186d90a02 0x12c07e808109f9 0x20405c83868103 0x1b540de89ad0096) (w 0x1b6408680470dae 0x3fc04480390186 0x2060cf8b010752 0x10cc044806f0071)) (q (w 0x134c371406f8102 0x2e636c86e70116 0xb0422084590201 0x2c5c2ba863b0187) (w 0xe40dd86db0dbe 0x2d4040856d0112 0xb3460f85f481fb 0xe4437186e1177e))) (q (q (w 0x3d42b686d90dbe 0x1be040806f01fa 0x124207ac33f0b85 0xb0437180fd8a72) (w 0xe42b686df15b6 0x1b6c04084330112 0x4840cc419f816a 0x1b7c58082c10bea)) (q (w 0x1b6c04080890072 0x67c03786e1016a 0x130a037c5790c16 0xe0417a4081947e) (w 0x15742f4866e833f 0x5820dec5770bc6 0x1aec02681150c2e 0x1bc0398a3702c3)))))) (q (q (q (q (q (w 0x2b420fac0890072 0x7d412486e9146e 0x1bc04480b50072 0x406237810080df) (w 0x1c720fac3c10d31 0x9bc2c3422d80de 0x8f622d8034846f 0x1d0c3a583390c65)) (q (w 0xe212ec7390ea2 0x170a080c0890202 0x70435742718ef2 0xea434042798ada) (w 0x2ce059829f8db2 0x9e209bc1370331 0xe403784b90b02 0x138c37341998112))) (q (q (w 0xea436a829f0812 0x66405a86db0db2 0x13401c81370166 0x792059c0730112) (w 0xe40dc87e500de 0x8b460b41378112 0x9bc34040b38166 0xfcc1c7853283cb)) (q (w 0x7b43c18ab90926 0x10bc24881650426 0x22401c806f0ada 0xa341b4416580e6) (w 0x9e604480390ada 0x158214fc1e50dad 0x1b6c14f86930676 0x2406a87c0853f)))) (q (q (q (w 0x12401b844d054f 0x2d4059829f021e 0xe40dd80730dd2 0xdc153429f8112) (w 0x3fc580820d0092 0x22401c81bb053e 0x158201bc0b300e6 0x1ea45d941bb81e6)) (q (w 0x12740a68465053f 0x1b84371892f0cf2 0x196433b86d70dce 0x9e437480370aba) (w 0xde0598165008e 0x1bc02f80fb05f5 0xeec1df86d90167 0x2d436d810104e2))) (q (q (w 0x22401c802100be 0x1cc0378047045a 0x8dc36c4047806e 0x4dc37186d716d6) (w 0x8429a805f008e 0x8b437480890072 0x86039803700de 0x13201bc7790271)) (q (w 0x1cc04480390c8a 0x2c042408036808f 0x2d436d80890072 0x3544c540378042) (w 0x241b881e90132 0x43c0dc80e3041a 0x22401c8047006e 0x131a023c06f00e6))))) (q (q (q (q (w 0x13604480390afa 0x1394401848d0871 0x14940e0834d0a1e 0x19ac371808b0236) (w 0x15e42ae84cb0c36 0xdc37386df0782 0x22401c806f0ada 0x11c01080b50db6)) (q (w 0x151201bc04d0dd2 0x22432989ad0962 0x7a4060404780de 0x1e3403780e30012) (w 0x22412080390112 0x11d427f81708183 0x1f440f487b30012 0x9043c6807300de))) (q (q (w 0x24da06ac0890072 0x12bc36b86d901f6 0x35404c8009060e 0x11c37480c11602) (w 0x22401c82410f1a 0x131a023c073006e 0x30604480390382 0x3041c8840b06bd)) (q (w 0x182c30d81af1602 0x1b7c5df8579004e 0x1b6c1f3806f0112 0x11c02686e9016a) (w 0xde0398021006e 0x15b40e08b170185 0x13c437180b50db6 0x1b6c04480390782)))) (q (q (q (w 0x1b9c580806f0862 0x19ac2bc861b0dbe 0xdc2ba863b0aba 0x1a32023c021016a) (w 0xe4419d86e90332 0x11c174804d835e 0x1bc3738bbf0782 0x2d403986db07ce)) (q (w 0x6e430a40478042 0x10430a40c18ada 0x1efc19d832d05e6 0x304305804f0d1a) (w 0x15b45df80090af2 0x10c415f80b50db6 0x1cc0378021006e 0xe402382410f1a))) (q (q (w 0xe640d740418112 0xd341ef86e90652 0x1bc04480270236 0x186c21886db07ce) (w 0xdc05a80410af2 0x106023802100e6 0xafc3c680c10011 0x22401c806f0482)) (q (w 0x14340f6404f80e6 0x13c02f806f0183 0x10c402380411602 0x860378021006e) (w 0x291c00486b90de9 0x1bc05a81e7016e 0xde03980890072 0x1a0417787270ad5))))))) (q (q (q (q (q (q (w 0x2d436d86e70782 0x8401b86d90116 0xe403780a88083 0x1eec04440478112) (w 0x1c7459780b3009f 0x70c2e183bb077e 0x1b6c04480390db2 0x1bc02380b5006e)) (q (w 0x170a023c0210082 0x2245df8027009a 0x1b6c03983e700de 0x8401b80b5008e) (w 0x13c58040278082 0xe2010c021004e 0x84039808902c2 0x8425d8088804f))) (q (q (w 0x128401c4027804e 0x8601080270112 0x18da013c1e50dd1 0x15fa01bc42d0b22) (w 0x8448340398256 0x11e01088c08083 0x13636980211625 0x2362027c02111a1)) (q (w 0x11cc280405f8042 0x1ce10986d280df 0x215a044c33904a5 0x163c2e840a98042) (w 0x2d61e581248167 0x30e207822f0b26 0x1245908c771351 0x11c3694049821e)))) (q (q (q (w 0x22632c808881ab 0x15c2071c0210add 0x144427b82e503a6 0x15d4330855d0cd6) (w 0x49654580088203 0x4de010836b0b66 0x1a0b0c0a90da5 0x10cc1614165874a)) (q (w 0x66628784a882e3 0x25ca0b2c02102c9 0x137432c83c9079a 0xf244b941b98aba) (w 0x70619c84dd1166 0x1b4a096c1dd0259 0x129429e416582ca 0x12145f886ca8387))) (q (q (w 0x19543338bc7049e 0x15d4330826b0b26 0x5340a2817e83bb 0x109c3948ae303ba) (w 0x840528006828b 0x164c333852082ff 0x496010812483cb 0x42203bc02100ed)) (q (w 0x20d20f4c4770776 0xab45cc41ed8a3e 0x1b6c1e283368427 0xd1c3db422d804a) (w 0xf54344422f8956 0x130445289a90e82 0x6c4150427188de 0x28c1224279844a))))) (q (q (q (q (w 0x8406c803e8147 0xd841ea88ca807f 0x183c09240d98042 0xdac26e81e90776) (w 0xa9e1738548848b 0xab65fc826909e5 0x11bc117843504e1 0x9c60de874c845f)) (q (w 0x94a161c6190e89 0x248a129c55d0cb2 0x844658873069a 0x13dc28788928597) (w 0xb5e62586d285a7 0x23c2171c02111c9 0x3fc41e42eb8a4e 0xbd628786fa85db))) (q (q (w 0x844a0892507f5 0xbf62c889bc85f7 0x3d217ac34d05e9 0x8f436d40f5879a) (w 0x9cc1fa423d804a 0x196410941d383a6 0xc241a742138aba 0x2ea139c6e90936)) (q (w 0x109c21f40bb8936 0x1aea181c6df0ec2 0x6b420384d9137e 0x157432c87790dc6) (w 0x7560ea8818860b 0x1b7c3b084270256 0x15dc32485750c76 0x87c591430982aa)))) (q (q (q (w 0x11c369812b14f2 0x305c28085dd0dae 0x1aea18dc6df0f8a 0xc7e37484130d86) (w 0x4e218dc05f0635 0xdb425641398722 0x843cd43218042 0xd344a188268647)) (q (w 0x2418383f707f6 0x164a193c0210642 0x13dc1bf85ff0a2a 0x137407a812712f2) (w 0x1b8c37381d90ffa 0x198431d86d70dbe 0xca62bb86490aea 0xcd618d83338dc2))) (q (q (w 0x1e2153c021054d 0xa9c36d83bf001e 0x13dc27d850f069a 0x1ff41dd815912f2) (w 0x1b7c37181d909ba 0x19242ba86610dae 0x1b8419a82a78aee 0x7540f043358636)) (q (w 0xca6153832883ab 0x125420d85f7058d 0xb1e2bc860b0dba 0x1b4c57982690ded) (w 0x14042cd86e10152 0xcd418d86d703b2 0x2a4042831e8153 0xfd418183088153)))))) (q (q (q (q (q (w 0x19242ba866103b2 0x7a436e43038aee 0x13b431684050db6 0x2dac36f85790372) (w 0xc261c886e308fa 0xc6e0f4830f0db5 0x1c7437480e5080a 0x15e426e860b0c5a)) (q (w 0x1b7c37183090dce 0x2a4184c47d16d6 0x173a18fc02111a2 0x3d434c83c90426) (w 0xcde18784dc866b 0xdc04a80b10719 0xb0444280530556 0x14042ee847d0256))) (q (q (w 0x3821a3c5750c76 0x1b9413a81370642 0xeec1f581950db6 0x8437384dd09da) (w 0xe4409bc71d01c3 0x656054831f0dc6 0xa2c15481a30e29 0x65414886dd1886)) (q (w 0x9d63d4811e832b 0x22cc24e8467053d 0x1b8c37386e91176 0x19642bc862d0dae) (w 0xb5a148c55d0cee 0x1aec503868d00a2 0x6560ca86e90826 0xf0435185d50dcd)))) (q (q (q (w 0x1b6c5df81af04b2 0xf9c483843100b2 0x842bc861b0052 0x65404286e901ca) (w 0x1dea054c0a9063e 0xdfc17081a7151a 0x72433c859b081e 0x1b8c0aa850109ba)) (q (w 0x1b5c09b81958dd2 0x2ec36641378dc6 0x310c072828b0dba 0x1b840aa8391026e) (w 0x18d410040bb8dae 0x6bc5ca83250582 0x18b445984ed0782 0x2a436a41378af2))) (q (q (w 0x10140d740a98052 0x13141918326834f 0x4e40dc86db0dbe 0x1b8c26e83bb0dce) (w 0x11f41c885750cc2 0xbd457a41af8aa6 0x6e601083210f9e 0x18d41ca842909f5)) (q (w 0xc3c1df86011172 0x6bc12181b90db6 0x1aec20384110dba 0x15e430583bb0222) (w 0xe441bf85750cc2 0x6be23e86e309ba 0x44c20a81ad0915 0x148a0d6c6e301d2))))) (q (q (q (q (w 0x23c37d8b6f03f6 0xae41d883b7069a 0x104415788b90cc6 0x15740ec81ad0d76) (w 0x17742bc860b0776 0x1b8c26e837f0a02 0x2cf418241ad8042 0x230436981ad080e)) (q (w 0xf0c1e783d10db6 0xe442a981af0d46 0x1b8c26e86d703b2 0x24820d6c02108fa) (w 0x6b460b8113008e 0x45412a40478152 0x11c37083290152 0x5540cc41ad8042))) (q (q (w 0x66642b86d31126 0x1a8c1e183cf058e 0x1b5c1948437035a 0x1b841c886e309ba) (w 0x4a0d6c021008e 0x153c21b85bb043e 0x53415386a30796 0x19e44ac840f08b2)) (q (w 0x1ba445d8291032a 0x196402386e1035a 0x14042ae83bb0bba 0x1b8c1c881d909ba) (w 0x662009c0a90dae 0x4c18440478042 0x1640888c42832b 0x7d434c86db07d6)))) (q (q (q (w 0x4c05480290aa6 0x1b9c0ca86e30862 0x104c59e41998dbe 0x6643748343035b) (w 0x1b8c37386df08b6 0x2ea0ccc1950152 0x66442b86d3032a 0x1b4a0ccc0210026)) (q (w 0x30421888570176 0x4c0cc81950052 0x16436d40bb8042 0x1de40ccc0e50192) (w 0x256435d86a30226 0x6be01486e90826 0x6e621885790c5a 0x6bc2128b8b0475))) (q (q (w 0x15e42bb862d0c92 0x8437486e30dae 0x4c05480bb0372 0x2344009c1950dc2) (w 0xfac1a840bb8042 0x1d5a0cac6a30dce 0x6fc0ce8151088e 0x1ff40ec86d309ee)) (q (w 0x14042cd86df0606 0x67637485750cc2 0x305a0d7c0850025 0xc0c22441118222) (w 0xa40cc419d833a 0xcec0d6868c8333 0x444351819d0332 0x15e431681af0dd2)))))))) (q (q (q (q (q (q (q (w 0x1b8400980a90dae 0xeda054c0bb0862 0x841fd40bb8042 0x66601083fe8223) (w 0xfe20cec0210765 0x8453141ad8042 0x6e601082e6835f 0x1a0dfc02115ed)) (q (w 0x8457040078042 0x7d6010830a8393 0xf8a0fdc0210875 0x8415a42018042) (w 0x7e010801e8477 0x2a2010c02115bd 0x2002009c0130082 0x2a636b86df0ffa))) (q (q (w 0x4f212ac49b13a9 0x4d4369413d8316 0x5b60b686d2826b 0x268a145c8110da5) (w 0x297c36942918316 0xaa652386d2853f 0x20aa157cac50da5 0x62c34d42b58316)) (q (w 0xb9e63386d285af 0x1b4a17ac69f0da5 0x66c36940b7816e 0x72e0c581ca8337) (w 0x1b4a0c5c18b0755 0x145c36941fb83f6 0x80610086d28607 0x1b4a0c4c1890da5)))) (q (q (q (w 0x4343694117822e 0xc1636086d2821b 0x1b4a0d0c1a10da5 0x6dc3694309863a) (w 0xc2e61d86d2836f 0x1b6a176c2ed0da5 0x8f4374430f804a 0x87c01c82ec863b)) (q (w 0x1b8c2ba81030c76 0xc3c37386df004a 0x20344a740398026 0x12fc07f86c3020a) (w 0x253c19781a8863f 0x1b0c1798105065a 0x182c5df80ff063e 0x4c18780390af2))) (q (q (w 0xc7e40d8a708353 0x1a8a0bcc0ff02f1 0x2bc54f821f0b96 0x1b7c09586d714f2) (w 0x14042ee8179018a 0xbf2057c1a90026 0x23b402a82ab08ba 0x1a8c12182ed0256)) (q (w 0x2efc47b82590062 0x166428085dd0dbe 0x15e430585750c76 0x2bc37486e3061e) (w 0x13c0d480130dae 0xbb443c82fe815f 0x5e60428038818b 0x6161848185053d))))) (q (q (q (q (w 0x14c54684631025 0x2540c2815511da 0x1ba408d83b500d6 0x166c37086df02f2) (w 0x15d431d85990a02 0x1b9c1e086d7015e 0xe601c8013061e 0x96435182430189)) (q (w 0x17242cc8039177e 0x2bc37085010aea 0xc3c07f86d70dbe 0x2be02f80398026) (w 0x342062c1610071 0x16ac1ac85a3005a 0xbec37481d31046 0x15d4330815507ce))) (q (q (w 0x31c37385770c92 0x32c18f411b8d76 0x3ac35d811b0dba 0x76437683f517aa) (w 0x198428085dd0dc2 0x3ae18786e70aea 0x2f208dc0cb0025 0x46c35d80ef01da)) (q (w 0x2f600980c5015e 0x16c4215855b03c1 0x17741fa8bd50b16 0x166c54685770c92) (w 0x12da076c1550a02 0x44417986cb084a 0x7842ab856a81df 0x12dc1518425043e)))) (q (q (q (w 0x1b9c2bb8649038a 0x3bc06387350dd2 0xa1c07681cd02aa 0x1eac37183c101fe) (w 0x10dc07586770dd2 0x157432c86e10dce 0x2b4418785770c92 0x1b5c05780bd0dd2)) (q (w 0x3ae01c8013018a 0x1b7462180cb0155 0x1512009c01301d6 0x1c72055c1e10936) (w 0x1b8436b8039008e 0xad45038162808f 0x78420984250d76 0xa402386e904e6))) (q (q (w 0x157432c86d70dc2 0x2bc06285770c92 0x1b32023c0390026 0x11c36e80bd04e6) (w 0x2bc37081550026 0x4e06280390dae 0x2dac21481d9110d 0x127413a4039886e)) (q (w 0x19845ca86350072 0x15d423284670cee 0x1ba437180350aba 0x1b5201ac30f0dce) (w 0x47a009c0290026 0xdec109860103fa 0xf241e682790a76 0xf942f4866b061e)))))) (q (q (q (q (q (w 0x4c36c855d0206 0x22c2a986e308b6 0x4c37386df03fe 0xa241af403988fa) (w 0x176c3168477061e 0x14a433586710c0e 0x5c401c404788b6 0x2c040e386ae815f)) (q (w 0x19d40f684ab097e 0xe4057855d0bd2 0xe600986d90dce 0x15ac1be841f0cc9) (w 0x186c18783c11322 0x1ba413785790e52 0x1b7c36c808b0072 0x4c0ff86d70dce))) (q (q (w 0xcd431d8bd68073 0x792057c45b0aea 0x1ca433581b104d6 0x2f6114855d166a) (w 0x3161e080d300e9 0x32e1e08beb0ad5 0x6e2069c2ab00b5 0x3ae2a7854d132e)) (q (w 0x82c15580951701 0x3be12780ed8256 0x1c1c3c5802f1455 0x7640768bd88223) (w 0x9e43f181f90222 0x15742f481ab17f2 0x198428085dd0b92 0x3ac36d40ed8aea)))) (q (q (q (w 0x82c1dd8341043e 0x76409584dd040a 0x1c0438b871b01e6 0x182c28085dd0026) (w 0x3ce2ba86610af2 0x11640a1831509ad 0x157432c85530056 0x1b6a015c1f90356)) (q (w 0x9e43f1802b01da 0x154c29a88fd17f2 0xae079855d0bd2 0x1612075c3dd01d5) (w 0x3ac36d82ab012a 0x14c10f82270d66 0x1ad453c820b0496 0x3cc015870b08f2))) (q (q (w 0x198428085dd03fe 0x35423e871d0aea 0x24d436f402b8072 0x57c03485c081d7) (w 0x814104802f001a 0x3b6095878b14f2 0x29e4135812317b1 0x234076870703b2)) (q (w 0x4c36c40f38356 0x3b60d580ec8237 0x544466825511ed 0x47e0d584330f16) (w 0x3cc112822117b1 0x11f408f870703b2 0xc3c2a980390a6a 0x11e40698a7881e7))))) (q (q (q (q (w 0x7fc08d80f30e16 0x17242ae86590bd2 0x15e430585010bba 0xc3c06a85750cc2) (w 0x18ec44240d38056 0x81a079c30f0aea 0x109400980f30d42 0x34c01c81ff08f6)) (q (w 0x442015c0d50056 0x14140d582790442 0x17a400987010e16 0xe628085c90aba) (w 0x110437d84590aa1 0x2ec0ce82b9069a 0x14042ee820b011e 0x1ba205dc5750c76))) (q (q (w 0xac23e811b037a 0x2f4c37440d38dae 0xac079c11b0dc6 0xe623e80d30072) (w 0x1c6a05dc3dd0175 0x34e2bc860b01fa 0xb9c147818702cd 0x186434a8151018e)) (q (w 0xc3c16080d304de 0x1b5c0ec86e9019e 0x10cc01580130dbe 0x16c08d40cf8072) (w 0x1b5c075812b0556 0x177401c830f0dbe 0x137201cc0cf0a02 0x11f43a287530636)))) (q (q (q (w 0x15e4305855d0c4e 0x17436d405b87ce 0x80c37189f703d2 0x112c0a582210282) (w 0x11f402d826f126e 0x166c2ae86270bd2 0x3942bc861b0a02 0x1b5c08d80390056)) (q (w 0x16c07986d680b7 0xd1c36b402b8056 0xac18780390dbe 0x1a4104402b81aa) (w 0x7e411280ee8073 0x17245e28ae30f16 0x31c202dc5010bba 0xaa02ec9ad05d6))) (q (q (w 0x36415b402b809e 0x1692067c3d9048e 0x24c04a80d10002 0x166c2a1862f0066) (w 0xf0405c40d38a02 0x17c01540d98dce 0x19d42f780c48057 0xf040658690818b)) (q (w 0x166c15d85e68197 0x3ae13785f10bba 0x3be04a81290415 0x18142ff82d90601) (w 0x3f6015833281e7 0x3f401582a70dc1 0x4461ee832081fb 0x9bc16f829901a5))))))) (q (q (q (q (q (q (w 0x138428c86d90dc6 0x15d4330842709ee 0x1ba208fc30f03b2 0x764074811f05a6) (w 0x1b7c36b83a9084e 0x198400980fd0dc2 0x1cf207ec02b0aea 0x189c3a3874b0382)) (q (w 0xff208fc55d0cb2 0x21b444c84fb05e6 0x1984390871b0e32 0x4a62bb86490aea) (w 0xdf41ad802f0589 0x15d433084fb09ee 0xbe4241849f002a 0x204a0a0c5770c92))) (q (q (w 0x10f41ac8149025e 0x56427d85190bea 0x1c6443684bd155a 0x18ec0ff87170e42) (w 0x19840ec85770c92 0xa4c53c412f8aea 0x7641fa812b05fe 0x7640aa82c30297)) (q (w 0x5c60b080fc82c7 0x18640d181510a5d 0x4c2ec4179926e 0x10dc0d58088830b) (w 0x61429a811b0aba 0x1b8c0ff80fd02e2 0xe2404383748113 0x204a043c1ad01ee)))) (q (q (q (w 0x64c13580930246 0x1bb41fa802d04a2 0x3bc2e486e102aa 0xac28085dd03b2) (w 0x46c36b86e3061e 0x302044c08902e2 0x38a060c08903fe 0x39a077c0c10516)) (q (w 0x1f8c2ae82210cb2 0x31aa073cc810356 0x1f8c5fc833f044a 0xeb207bc1ab0cb6) (w 0xa3427940fd867a 0x1b9c22d80bc82e3 0x154c36b86d90dbe 0x2f637180130112))) (q (q (w 0x40a0c2c3830f4d 0xc3c36f86e70116 0x2f400981ff0207 0x40c37140bd8dc6) (w 0xe4407082c68207 0x1b8405c86e701ea 0x10dc009802b01b2 0x2e604481ff017a)) (q (w 0x1b8a05ec1610179 0x198c5ee40b98172 0x119c2b5826b0b5a 0x22c55883c1011a) (w 0xc3c0ff86d90dce 0x2f42ae866b0bd2 0x22400985530dae 0x3bc046c6e30172))))) (q (q (q (q (w 0x1b6415686e28173 0x15dc32480aa817b 0x30421280b90dc2 0x1b5c044802b011a) (w 0x2ae22586e8811b 0x15742f486d90f02 0x2e6009808d0dae 0x4c05c81ff0205)) (q (w 0x2e404686d7006a 0x2e604686e8806b 0xb040d38593108d 0x3cc2e140c18db6) (w 0x102c202840f09a2 0x14d41ae89f7046e 0x1b8c2bc860b126e 0xd404487290442))) (q (q (w 0x46c36b80b904de 0xd740e780d28173 0x107c202865b0532 0xc3c1378107093a) (w 0x14d437086e90dc6 0x22436b808d006a 0xd605c811b0056 0x1ba437182370dc1)) (q (w 0x2361e082ee8113 0x2e651f81d70e11 0x198431d84270631 0x4ac0ea40e18aea) (w 0x1c6438b886d02aa 0x15d42bb86490c76 0x1614149803281df 0x1b6c04a82ab00b6)))) (q (q (q (w 0x82c358824b0176 0x17742e4812b0296 0x87c0ec85010b36 0x21401a4033844e) (w 0x1c7c353821c80b7 0x15d433080a88177 0x2aa054c02b00b6 0x1d12055c55d0bd2)) (q (w 0x9c4055817901c2 0x112429a84cd0db2 0x16c05486d703b2 0x2ae009802b006a) (w 0xa74571827709f1 0x15d431d855d0bd2 0x8841128c0081c3 0x1c1c388812b01c2))) (q (q (w 0x133400987010592 0x16c2ba863b006a 0x155c0f040e18056 0x87443680ef07ea) (w 0x7642bb86490e32 0x1cf401980ea81df 0x38407781630e9a 0x177405485350156)) (q (w 0x16c00985010b92 0x169c06840338056 0x34c2fa86951712 0xd640ac82c104de) (w 0x3a427b84fb025e 0x1b7c1d484270d2e 0xc3c01280130dd2 0x15d433080330dc2)))))) (q (q (q (q (q (w 0xac02d85770c92 0x205a019c6d703b2 0x8141048277034a 0x15742f4829d15c6) (w 0x9a054c5010bba 0x302013c05b03fe 0x1b7402e8059061a 0x1a8c10f8221044a)) (q (w 0x1b7c375844b080a 0x7fc08d80270dd2 0x15742f480330862 0xd436b802b00b6) (w 0x1660988c12804f 0x5342b5851d0369 0x15c55883c10bce 0x2c0437486e70116))) (q (q (w 0x19ac2f484cd03fe 0x16c01a830f0aba 0x1b5c009811b004e 0x34016858480af) (w 0x1cd40eb8a3f0412 0xacc30c8a8d0256 0x1ba436f808b04de 0x14042cd85dd03fe)) (q (w 0x4c36b805702aa 0x46c01586e100b6 0x2c042248058801b 0xcbc5c984e6805b) (w 0x26c01686dd0c66 0x3fc2188b010dbe 0x4c22486e1061e 0x9c0158033006a)))) (q (q (q (w 0x2a3405c400d801a 0x166c37482b30c32 0x1b5c00681550a02 0xac02d86e10236) (w 0x1a740a68672801b 0x25a2013c22b0246 0x290c41485fb05b6 0xb64f384688057)) (q (w 0x3600680410069 0xce0098c4f0751 0x1ab201ac1211749 0x15e120850d041e) (w 0x19ca02cc26f00dd 0x3436a405b8242 0x26e0d582cc80df 0x35408d86e30672))) (q (q (w 0xc2c0b286da8157 0x17fa05cc6e70272 0xb2c16a83d30b5e 0x1b8c36f87fd12f2) (w 0x17a41c985350dc2 0x174c1bf83bb0aba 0xb34324865f0346 0xce4009887509ba)) (q (w 0x1b5c21a80b90dc6 0x306055806f0236 0x904068c0350be9 0x1cc35186df177e) (w 0x30436d84dd0786 0x10d405c86e10dc6 0xce404d806f0156 0x1b7204dc11b0dc6))))) (q (q (q (q (w 0xb3c30f82b91582 0xeec1e883eb16be 0xce42bc84dd0c16 0x13b436d80b98dce) (w 0x1b8404d806f0dce 0x1be37183390156 0x1bc29a871d0111 0x2ac00986d70db2)) (q (w 0x21c40a1406f8136 0x832044c1ab0fc6 0x1dc1b780ff02de 0x42c1d48b010722) (w 0x1b64037800d0daa 0x1cc36a409b8026 0x4042534073801a 0xae4227842505ca))) (q (q (w 0x14c02a80790736 0x50c18b845908ce 0x186c03981ab119a 0x15742bc822d0cb2) (w 0x1b5c23e84c51452 0xf041c880130db2 0x1d6a03cc06f061e 0x119c2da823104d6)) (q (w 0x1cc0d581550286 0x1e437083570b8e 0x1b5c373800d0722 0x26c21b80130db2) (w 0x34437040738dc6 0xb04085824101aa 0x1cc18780130dbe 0x1e6006806f0daa)))) (q (q (q (w 0x26e04e81350435 0x3436a82410cb9 0x15cc2878adc8157 0x1b5c05586e904de) (w 0x354370810b0482 0x4c037800d0daa 0x1e6039811b00f2 0x90400682d70da9)) (q (w 0x3436a80130216 0x2ae03c807300de 0x31c1f681990db9 0x194c374826f0c5e) (w 0x1af41c683bb069a 0x86c10a808f039a 0xc3c160810b0482 0x126c46640c185e6))) (q (q (w 0x55421286e1092e 0x1b5c3cc844302a2 0x34618780130582 0xd342a7809f0991) (w 0x23c35e838d0776 0xd5c31e82c10432 0x34409080c0811f 0x2ac08d88f705e6)) (q (w 0x171c304863d00f2 0x1b5c36f83571016 0x1bc36a830f0026 0x2c0203cc073001a) (w 0x2ae037809f8026 0x1b8c03c81b70ba5 0x306006806f0daa 0x346371805f00f1))))))))) (q (q (q (q (q (q (q (q (w 0x1b840aa80350f31 0x42c12086d701a2 0x171c060800d0daa 0x4c03786e306ae) (w 0x7c410c403580e6 0x1b54002813b013a 0x9a40b340d3801a 0x166c12b8af3018e)) (q (w 0x55421281e10c9a 0x73400986d70dc2 0x191c32c892e81c3 0xfc22c86dd06f2) (w 0xbac16882b708a6 0x2402180e107c2 0x9410d82150132 0x8fc06082410dae))) (q (q (w 0x1ba406886e1093a 0x1e41d4803500ae 0x1b5408580ab0dc6 0x1bc0098073001a) (w 0xafc01080088087 0x121c21286dd05e6 0x17143248b8b06f2 0x127402181210f32)) (q (w 0x8fc06886e102aa 0x15c37480c10dae 0x1b8c03c83a9006a 0x1cc00686d50216) (w 0x27a2010c06f0026 0x1c0118021038e 0xd6373800d0daa 0xd601a80410041)))) (q (q (q (w 0x1a7413583310309 0x1b9c39482e90ad6 0x1b5c36f83eb0087 0x4c36c803502a6) (w 0x68c1f5806080af 0x13040a986e715c6 0x8401a805700c3 0x1b7a01ac0130db2)) (q (w 0x1b640a986d70086 0xd4087801307d6 0x8401a810f00c2 0x68201ac0130db2) (w 0x1b5410080210892 0x2a7c021c6e7001a 0x1340104035806a 0x164c459840c80af))) (q (q (w 0x1ca43168231046a 0x1b6413686e70eca 0xd435d80130dae 0x167c0298000806b) (w 0x186c4c8806b012e 0x3400987650d7a 0x1c1e0800b061e 0xc3c00686d50dce)) (q (w 0x2b436f8043006a 0x600980350216 0x116421a81a3078d 0x1b6434e80cb0536) (w 0x15742f480210982 0x2e00986e70782 0x10d40aa805b1555 0x8426080250dc2))))) (q (q (q (q (w 0x206c20781c280b7 0x16c23e80330dd2 0xa64118823501a6 0x1b9c266800b043e) (w 0x19dc18786d90dae 0x8400980250aba 0x16c09d8b7a8017 0x1a740658459086a)) (q (w 0x840058297052a 0x3436a86d90dae 0x4c373830f0782 0x1b40d287a28017) (w 0xfd439a811d03ee 0x16d40a486728067 0x1a74019826b052e 0x55428085c90ad6))) (q (q (w 0x16e4036858e8067 0xfd439a805300aa 0xa6414a82350266 0x2c5b581550066) (w 0x1b5c373800d0782 0x172421b830f0db2 0x10c01a80130a02 0x4c01a810b0002)) (q (w 0xf740c5821a8003 0x7cc4a2400b8482 0x12240ee82f707ea 0x1d840aa8145028e) (w 0x154c4bb86e10ffa 0x1b5c29a8021099a 0x21d432486df0db2 0x10cc1ab863d0026)))) (q (q (q (w 0x1a8c5af800a8067 0xd6061844a8017 0xd437480330e39 0x1574119862d0bd2) (w 0x4c36c86d70eca 0x3436a80570016 0x294459f400b8002 0x26b412382b70392)) (q (w 0x112c10f84bf13fa 0x17d40ac812c806b 0x1b843fe81d307ea 0x1aec08780350087) (w 0x69406184130d46 0x9bc49b844b0dba 0x10cc01986e9080a 0x1b5436c86d70042))) (q (q (w 0x157431385e9001a 0x1a3400988750c92 0x45df805700a2 0xce00586db0dbe) (w 0x110201ac71d0001 0x103c0c683bd029e 0x24dc02c81a70896 0x15c01980350dd2)) (q (w 0x1b5c01084cd001a 0x1b6c5df86df0db2 0x18f4009855d0bd2 0x2d2005c00b06ae) (w 0x1040054033881e 0x2a0c010400b8042 0x1460278020806b 0x91c5288b3f056d)))))) (q (q (q (q (q (w 0x216401a89ad060e 0x42c120843301fe 0xea4627800d0daa 0x8400080130016) (w 0x1ba413785e10086 0x1b5c01083a9189e 0x19245df86df0db2 0x2c187801310ea)) (q (w 0x904378403580ae 0x2c36a80130216 0xd4117846f001a 0x24201ac0010042) (w 0x6407840438982 0x23c0b38009038e 0x904187803f057e 0x12c00686d50216))) (q (q (w 0x27c01083450752 0x31c0e685e10026 0x1b84218873507ea 0x13436c826f00a2) (w 0x1aac37480430dbe 0x90402e82eb0562 0xd41d4810b0dae 0x2c07f86d5013e)) (q (w 0x8400680130002 0x2005c24d0003 0x1bf4000400d8f9a 0x660cd81048027) (w 0x2010ca450001 0x20c0d640198032 0x1ba201ac00104ce 0x5a4000403f9776)))) (q (q (q (w 0x12e28480008087 0x2028c0df0001 0x36c000405381ba 0x16612d800080af) (w 0x202dc27d0001 0x98c000406184be 0x1b6132800080d7 0x2037c2610001)) (q (w 0x99c0004073850a 0x23e005815e80f3 0x77a048c00b03c5 0x2c0ad40978016) (w 0x27e0f380008133 0x2055c16d0001 0xa0c00040ad84fe 0x31e14080008183))) (q (q (w 0x2065c8070001 0x151c00040d19102 0x36e516800081a7 0x206ec1bf0001) (w 0x187400040df92fe 0x3ae311800081c3 0x2077c00b1735 0x193c00040f184f6)) (q (w 0x3d60c1800081e7 0x2080cc650001 0x1fc00041038bda 0x41e188800080ff) (w 0x2087c4210001 0xbd4000411b8d52 0x4b63458000823b 0x2097c6690001))))) (q (q (q (q (w 0xe9c00040b7816e 0x4ce15e80008263 0x200bc0170001 0x2c2c641398dea) (w 0x51651880008277 0x200ec01d0001 0xc4c00041498336 0x5363ec80008297)) (q (w 0x20a7c73b0001 0x30d400040f981f2 0x5561b9800082a7 0x203ec07d0001) (w 0x1a9400041598492 0x57e0fd800082b7 0x20b1c3030001 0xd24000401b8036))) (q (q (w 0x59e0c4800082cb 0x208bc00b022d 0x30e4000410d821a 0x5b635f800082d3) (w 0x20b7c1730001 0x7c00041738a26 0x610b8000803f 0x5020bcc00b1041)) (q (w 0x2c05441418016 0x2a602b8c168017 0xd60068013006a 0x91206cc0d90db5) (w 0x1b8c053855d0c4e 0x1c7406c40a78862 0xd406a80a702b2 0x22c1e08046814f)))) (q (q (q (w 0x1b8c36f86e70722 0x12c395860e808f 0x1b8c23f865100a2 0x12e01a80d50862) (w 0x9a41bd80f10375 0x15742f486e700d6 0x36636d86d50152 0x1ba437085870db1)) (q (w 0x1ac13481170dc6 0x12c06c80a90a6a 0xd406a800d014e 0x660748018806b) (w 0x1ba4367823d0d8d 0x56401080190dc6 0x5245804019804a 0x1b5400680190043))) (q (q (w 0x4bc1d44019806a 0xd400c800d022e 0xaa432b85c28033 0x104c29540358672) (w 0x15c06080bf09ba 0x1b8c0308079055e 0x1ca4436404b80ee 0xd3410d84fb043e)) (q (w 0x7d40d6826902fe 0x198401486e700d6 0x294c0cb40a78aea 0x68c15080ba8153) (w 0x15742f481970152 0x2943b1852a81b3 0x68c05f84dd0176 0x87c0cb80a90436))))))) (q (q (q (q (q (q (w 0x29c02b805901b2 0x1409a804b039a 0x1b8c01480770006 0x1b8c01a80768007) (w 0x34001809f08fe 0xe06a80190862 0x30418287790b05 0x2409a82af0552)) (q (w 0x18403c80b700a6 0xd600c800d025e 0x4a4394821f0bf1 0xa4035817304d2) (w 0x159460d404b839a 0x65c0d181810542 0x5a408e8135043e 0x17a4025805100b2))) (q (q (w 0x4bc06a80290aba 0xc01a8017001a 0x4d40cb40038032 0x3ac05b800902fa) (w 0x34001809f057e 0xe00c80d50862 0x1ba4134835302bd 0x15c371813100de)) (q (w 0x5e01486e70752 0x1b9c00b81eb013d 0xd5c31e86e10dc6 0x6400186df061e) (w 0x2ac004401781aa 0x90409780cb0136 0xc08583a9002e 0xe02680190052)))) (q (q (q (w 0x165c1bd80db0de5 0x14042f8826900e6 0x14ec2878566802f 0x126c2ae866b099e) (w 0x1b6200ccb350452 0x1b7a01ac6d5166a 0x157432c86e30d0e 0x12e3738a190936)) (q (w 0xe4400c845b09a9 0x5c36c86d50dbe 0x1b9c371855d0cb2 0xc07280030096) (w 0x6607c8020802f 0x974371831d0dbd 0x840ac830f0032 0xc00b80250daa))) (q (q (w 0x16f40178098802f 0x1c7420d864b002a 0x1b8436e85c306ae 0x5c06a86df0722) (w 0x6600180e50006 0x8608681170db1 0x5e02680170032 0xabc1dd81cd0d91)) (q (w 0x1374213845b02fe 0x18f439c87310472 0x1b8c2ba866106ae 0x734157401980ee) (w 0x1ff40f581410db6 0x47c00c86df0dce 0x1dc1ab863d0aa6 0x1b9a00cc0e50dc6))))) (q (q (q (q (w 0xc3c37086df03d6 0xd5c31e86e30032 0x12e03e80068033 0x1d2c00a81510e05) (w 0xd5c32587430e72 0x5c00180190096 0x58c299401981aa 0x15ec15780a30012)) (q (w 0x6404f815501c2 0x5c00180d50862 0x12e06a86e08033 0x3ec35d849b02cd) (w 0x125416684070906 0x1b7c1c887fd0db2 0xd5c02586dd0c96 0xc37180d50052))) (q (q (w 0x64010804d002e 0x340b686c48043 0xc06a84310c1a 0x5c00c8021013e) (w 0x1b7c01f86e08007 0x1b8400a86dc801b 0xd437340158dbe 0x3600686e2802f)) (q (w 0xf200cc15100d5 0x58400140219036 0x1ec00281ae8007 0x5340ac81ef0106) (w 0x544021800c800b 0x812002c0d1000a 0x362ba859508c2 0xfe0d5878b0dbd)))) (q (q (q (w 0x23a025ca7301dd 0x171c01f404d94e6 0x2fe4134801906ae 0x81200cc6d50db2) (w 0x1b8a01fc1d10442 0x6600280030032 0x64c112802f0099 0x1b6409580ed007e)) (q (w 0x1b8c36a847d0dbe 0x15d42ca83570b8e 0x2efc2fa404d8006 0x13436f86e10256) (w 0x6436a830f0006 0x1cc0434005800a 0x9407f83a90216 0x13602780048033))) (q (q (w 0x14600280850da9 0x14ec29282e10059 0x8a42f4866b06f6 0x7441118204805b) (w 0x3c018881280a7 0x4440a400f8d96 0x13dc02981db001e 0x1ff409581271032)) (q (w 0x1b7c40d86e70dc2 0x19842ca83570c7a 0x13436a80030aea 0x33c072400f80a2) (w 0x120c24d84eb068a 0x2efc0e3832b0db6 0x1f6c40c8459153e 0x192c36f86e10ffa)))))) (q (q (q (q (q (w 0xc02683570c7a 0x1b54002800f00a2 0x1e3c112804a800b 0x89c37f400f8356) (w 0x3d2008cae3043e 0x3c40964031822a 0x1444016404b8086 0x14605883a0809b)) (q (w 0x1b8c095803f001d 0x12c23e86df0db2 0xd5c2e3855d0bd2 0xc02785750b2a) (w 0x182c19b400f8daa 0x12e0a58ad0807f 0x1b8a029c003153e 0xd5c325805301ae))) (q (q (w 0x1b842fa86e90ffa 0xc36f812b001e 0x63c008801680a7 0x2efc19586db0912) (w 0x1f6c22c87fd0c96 0x1b842fa83570c7a 0x14c36c86df0256 0x17d2008c003001e)) (q (w 0x54400940538cda 0x1b7c370812b00a6 0x3c00180110aa6 0x46020800f8daa) (w 0x1b8c36c81ab08d5 0x5ec50c40138006 0x4400980ad025a 0x4e1c880748023)))) (q (q (q (w 0x1b6400b81a50099 0x3a00bc6e70aba 0x15c0b2404d80be 0x305c02d811300b3) (w 0xd3c07386d901ca 0x13400784370dc6 0xc54f80110dd2 0xad4025801680b7)) (q (w 0x1ba454f805b099a 0x10dc001804d086a 0x1aea007c011001e 0x654209895900b2) (w 0x3c36a401181e2 0x5e4f380b4801f 0x12641dd80890dcd 0x6ac02f86df09ba))) (q (q (w 0x3c01486d90dc6 0x38a025c3910006 0x1cdc129404d957e 0xa436c81ab0722) (w 0x10dc00186e3001e 0x12e001804b009a 0x5c394404d8082 0x15e4316840f0186)) (q (w 0x69406185ea802f 0xce2f486270066 0x16a409986410b41 0x2b8c13b821f028e) (w 0x15d431d8535178a 0x10cc0a2804a80b3 0x644029405b809a 0x9a42964053831e))))) (q (q (q (q (w 0x301a029c053178a 0x15c35d8895043e 0x18601486d9035a 0x1d5c10f85570e51) (w 0x11b4090818d0266 0x14d428c85a90c82 0x1640d285750c76 0x63c030801480df)) (q (w 0xf42fe81cd069a 0x54c374805900de 0x14042bb85f10c92 0x133402786e10ffa) (w 0x3c01486d90096 0x5602686df0006 0x1b6402580530dd1 0x1b8400a800f0052))) (q (q (w 0x13436f800300b6 0x25c2e68080807b 0x28f401085fd00e2 0x17c401e85530a22) (w 0x1b9c02d85010ffa 0x1b6402686df002a 0x3c01481ff0006 0x6402b83a8801f)) (q (w 0x3d40824015801e 0x904099401981fe 0x10c063806c8043 0x1c2416a85ce807b) (w 0x12e02b80650476 0x9402581ef0079 0x128c02b8003001e 0x1b8432c840b119a)))) (q (q (q (w 0x5437486790aba 0x1b640d5800f0752 0x76c0cf403d8006 0x13ec1cd832d05aa) (w 0x109415c82d109ea 0xd5409e829108aa 0x19842bc861b0c16 0x157c072404b8aea)) (q (w 0x1d0421284f50a1e 0x198436e8355004a 0x1314007830f0aea 0x1b74012804a809b) (w 0x50c22c8055098a 0xe4401e81ab061e 0x3c00186e30daa 0x72c031404b8db2))) (q (q (w 0x3fc026804b0046 0x233424d810b1602 0x50c22c855d0cb2 0x6ac1c8800f007a) (w 0x8e00186d90dc6 0x8c1a7893d0dd1 0x1964466849b0752 0x1b64001800f0aba)) (q (w 0xbc437040238dc6 0x1fc004816f0202 0x90411f80c70196 0x1b640d5810b0752) (w 0x17c370403d8006 0x12e37186e90cf2 0x1c2419580670e19 0x186c31084711426)))))))) (q (q (q (q (q (q (w 0x1b742bc8773045a 0x1b9c1e0804b002a 0x3c1878023007a 0xc36c86e30356) (w 0x107410840158722 0x17e2011c02500ae 0x1b84021806b00e6 0x90401081210bea)) (q (w 0x8c1b780050dbe 0x1b641878391177e 0xc007810b0752 0x143c5e44015802a) (w 0x12e0208014807b 0x13c09085f50dc1 0xd3406e40218042 0x1b9c1e082111322))) (q (q (w 0x2efc01180050042 0x5408583a9004a 0x12c36f85790c36 0x2852002c00f061e) (w 0x5600c8a07135e 0xa436a801101c9 0x5401281590dd2 0x1502002c00f000a)) (q (w 0x16fc001400f8786 0x5616080508023 0x2a00cc21f0035 0x5b2010c6e90256) (w 0x13c371402382a2 0x15740198610804b 0x1438e40338dd2 0xcc04286e28097)))) (q (q (q (w 0x1a8c36a82270fc6 0xce001810b0db2 0x27c025815d0199 0xcc08586d9000a) (w 0x3240a983908067 0x1a8c31680330db6 0x1ba2019c10b0af2 0x1b641198033002e)) (q (w 0x5e08580030d46 0x12ac36a80c50dcd 0x1400580028067 0x14279404b8daa) (w 0x1b9c2f286a2809b 0x143c36a855d0cd6 0x2b4014804d020e 0x14084404d802e))) (q (q (w 0x14417183d880a3 0x394028c00506d6 0x1143734053809a 0x1b8c02f86a30dbe) (w 0xa436a8053009e 0xe440074045802e 0x1b6c02786a3177e 0x5c014804505ba)) (q (w 0x54001400f80be 0x194402b8ad0802b 0x178402686e9000a 0x1372022c04d0dd2) (w 0x1a8c02286db0786 0x11607184c10dc6 0x73416e847f01c9 0xa9410f800d0412))))) (q (q (q (q (w 0x4ac218800501e2 0x1b5436f85750b2a 0x71400180170052 0x5c0718045157e) (w 0x2074001800f009a 0x12cc312400d802e 0x18fa007c0050182 0x2e5431a4017807e)) (q (w 0x1a0c00b8885085a 0xf9c23e86e90dbe 0x14436d8003000a 0x462014c05f001e) (w 0x1b7c0498095002e 0xf9c23e80050052 0x14436d805f0006 0x2200bc6d50dc6))) (q (q (w 0x1f440a7801f013a 0xa6002800d013e 0x5e014804f002d 0xdac06f860f0011) (w 0xb8c3b64029800a 0x141b5803b0052 0x1b6a014c05f001a 0xf9c0028029008e)) (q (w 0x82014c01700be 0x1b6404586df0066 0x1b6c00184bf000a 0x17c00b802909de) (w 0xa7460d40218daa 0xdac0b540298bd2 0x9a401486390afe 0x48402b815b01e6)))) (q (q (q (w 0x27410f80d30272 0x13c004801d0036 0x5c010814f003e 0x26006800500be) (w 0x2ba007c00f01ca 0x1bbc38f87170256 0x17c001847d000a 0x4200bc553001e)) (q (w 0x3022008c017001e 0x4fc2ef80031902 0x2400786e30022 0x24072800502b6) (w 0x5e43d24009809e 0x24c01b400f8256 0xc00a888500aa 0xc3c0c9802f000a))) (q (q (w 0x171c01280030256 0xd5c2ca85990c76 0x2436a847d0aea 0x1451486df0db2) (w 0x824034813a8023 0x10c0b640158f4a 0x241d48011000a 0xdac08881248013)) (q (w 0x46002800d0a62 0x5e00280bd0005 0x1b8c00b80f70dd1 0x1b5400bc6d90006) (w 0x6e02080090dc2 0x5e00480170dc1 0x1b6c4238bbf034d 0x21437480050022)))))) (q (q (w 0x164c18680e50daa 0x87c112822100ba 0x5c04286e90016 0x1b5400d86df0256) (w 0x3400280030db2 0x3c001400b8012 0x6ca007c595000a 0x634324802d0aae)) (q (w 0x15743f181230256 0x12c01a862910ea 0x1b5436c80030dd2 0x2437086e70116) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103366442541170),(1,46),(2,115),(3,126456119214201),(4,1925312),(5,136902084050976),(6,152),(7,1042382086884655580696340135954),(8,1135043458425602080),(9,1585399018350632992),(10,6287846593078309081428506400063526),(12,100614374572089),(17,100615850967083),(19,4464508412844644319273),(21,31240868792888314689176574866795672119724833382447),(24,12953264273),(26,864791192133828640),(28,11437233557519047376915),(30,16979828853),(32,1974503),(36,1085453832195088529),(43,14698127515),(69,136352328237113),(70,9334597484685063290912),(72,1378164161628233746),(79,12282388594),(89,168776242905094),(92,74961333740280115494740000),(99,1548445),(105,100616455241842),(113,238),(114,2064602),(126,2535600816102105130680435150815272),(129,10403012636),(135,846777345796784242),(141,100616723710066),(155,309521584033727994707084394528),(169,2072817),(182,100616723734642),(184,139104932307058),(262,6493974576208073072775),(391,704545),(423,131957099831405),(450,111225787599529898595065903),(453,70730241089731879131857010),(456,1966161),(468,12886179873),(546,76473745645662968808358002),(630,66526292607008),(655,139104664330354),(686,413),(693,66528238829624),(698,420),(714,3449143),(716,3449175),(748,9150666030035836985376),(752,1785981),(788,1116998272918454304),(831,292764765259038737),(846,66527433523256),(941,35738154893360),(978,11437526296992653131814),(1000,1121496924475826326),(1320,100615582834826),(1359,1179695),(1380,1085494517279621265),(1408,12886081569),(1514,11437526291494759424041),(1558,139104395829436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x30b42b1851f056d 0x1e9200bc0051592 0x1b7c095800f0072 0x9a42ca868d002e) (w 0x15d433f81a3034a 0x442ec80350c52 0x1b6436a808b0dce 0x38a005c0030016)) (q (w 0x27c0068241088a 0xe2c069400f800a 0x1404f800d0142 0x46c20981028023) (w 0x294400086e902ee 0x343e88241001e 0x60028009013e 0x1040468019000d))) (q (q (w 0x4dc01186ba800f 0xe4400386e90826 0xf9c00886db09da 0x3e37386e1000a) (w 0x1405c81530dc5 0x1b6c00380128023 0x142ae86270022 0x1b8400780e50dce)) (q (w 0x2400586d90002 0x140b883a88003 0x107c1c240078002 0x2e001855d0cb2) (w 0x15c00580490dc5 0x2c0437083a9001a 0x400386e90db2 0x1c072400b8012)))) (q (q (q (w 0xf42b540078016 0x1b9c1e0808b0752 0x2e000830f000e 0x6ac1c2846701f9) (w 0x1a7436c86e3069e 0x157432c830f0782 0x15643ad400f8dc2 0x1400183e70056)) (q (w 0x146c2ba85990d3a 0x461e0856b0a3a 0x2440ab80950165 0x2f54013820900d2) (w 0x165400280030246 0x442f040138aea 0x1ba400784cd0db2 0x1c373808b0016))) (q (q (w 0x418780090006 0x3c0958014801f 0x15ac2ca851d0026 0xf0400586e90aea) (w 0x1c37386d90116 0x1b8418780050daa 0x1e00480030002 0x3408781750419)) (w 0x1c063800502da 0x407f83a91602 0xc54f800d0062 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u110 := (R u46 Z2329 46)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568941 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1343,(R u48 (R u46 Z2330 46) 48),Z3642⟩,⟨(R u65 Z450 65),(R u86 Z1534 86),Z2719,Z3882⟩,⟨(R u48 Z790 48),(R Z1877 u33 33),Z2948,Z4050⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u34 Z2131 34),(R u63 Z3273 63),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R Z139 u71 71),Z1395,(R u48 Z2453 48),Z3739⟩,⟨Z548,(R Z1631 u31 31),Z2761,Z3918⟩,⟨Z917,(R u98 Z1944 98),(R Z2990 u50 50),Z4078⟩,⟨(R (R Z1181 u71 71) u95 95),(R (R Z2196 u47 47) u59 59),Z3441,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R Z244 u71 71),Z1430,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨Z615,(R u39 Z1763 39),(R u127 Z2837 127),Z3946⟩,⟨(R (R Z966 u81 81) u84 84),(R u48 Z2029 48),(R Z3094 u59 59),Z4155⟩,⟨Z1218,(R u48 Z2229 48),Z3524,Z1218⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1496 u95 95) u125 125),Z2655,Z3837⟩,⟨(R Z665 u79 79),(R u34 Z1813 34),(R Z2906 u128 128),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u86 Z1051 86),Z2091,(R (R Z3225 u125 125) u128 128),(R u86 Z1051 86)⟩,⟨(R Z1259 u17 17),Z2269,Z3589,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1366 u31 31) u59 59),(R u46 Z2339 46),Z3684⟩,⟨Z498,(R u86 Z1541 86),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R u48 Z795 48),(R (R Z1900 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨(R u86 Z1126 86),(R u98 Z2152 98),Z3319,(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1401,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3760⟩,⟨(R Z560 u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z2779 u22 22) u50 50),Z3925⟩,⟨Z934,(R u39 (R u7 Z1965 7) 39),Z2997,Z4120⟩,⟨Z1190,Z2205,Z3488,Z1190⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1444 u84 84) u90 90),Z2630,Z3803⟩,⟨Z624,Z1780,(R u127 Z2850 127),Z3956⟩,⟨(R u18 Z974 18),(R (R Z2058 u103 103) u112 112),(R (R Z3118 u123 123) u128 128),Z4159⟩,⟨Z1228,(R u48 Z2235 48),Z3543,Z1228⟩⟩,⟨⟨(R u1 Z420 1),Z1500,(R Z2670 u50 50),Z3854⟩,⟨Z671,(R u98 Z1836 98),(R Z2910 u128 128),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u86 Z1058 86),Z2097,(R (R Z3229 u110 110) u128 128),(R u86 Z1058 86)⟩,⟨Z1277,(R u46 Z2283 46),Z3614,Z1277⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1381,(R u48 (R u46 Z2344 46) 48),Z3704⟩,⟨Z522,Z1606,(R Z2747 u125 125),Z3902⟩,⟨Z815,(R u34 Z1911 34),Z2966,Z4064⟩,⟨(R u7 Z1135 7),(R Z2166 u110 110),Z3327,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1407,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3764⟩,⟨Z593,(R u98 Z1735 98),Z2787,Z3935⟩,⟨(R Z940 u17 17),(R u48 (R u39 Z2013 39) 48),(R (R Z3016 u90 90) u114 114),Z4127⟩,⟨Z1200,(R Z2217 u123 123),Z3495,Z1200⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),(R (R Z1469 u31 31) u61 61),(R Z2642 u123 123),Z3813⟩,⟨(R Z640 u15 15),(R (R Z1794 u97 97) u103 103),Z2875,Z3960⟩,⟨Z1023,Z2067,(R Z3123 u128 128),Z4163⟩,⟨Z1239,(R u48 Z2242 48),Z3560,Z1239⟩⟩,⟨⟨(R u1 Z426 1),Z1506,Z2679,Z3863⟩,⟨Z711,(R u98 Z1841 98),Z2922,Z4039⟩,⟨Z1065,Z2109,(R u63 Z3265 63),Z1065⟩,⟨(R (R Z1286 u81 81) u90 90),Z2313,Z3619,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1391 u123 123),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3721⟩,⟨Z541,Z1623,(R Z2752 u125 125),Z3913⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1932 98),Z2972,Z4074⟩,⟨(R Z1177 u95 95),Z2185,Z3337,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),Z1414,Z2597,Z3784⟩,⟨Z606,Z1746,(R u86 Z2794 86),Z3939⟩,⟨Z962,(R u48 (R u39 Z2019 39) 48),Z3087,Z4131⟩,⟨(R u86 Z1211 86),(R Z2222 u123 123),Z3505,(R u86 Z1211 86)⟩⟩,⟨⟨(R u7 Z363 7),Z1478,Z2647,Z3826⟩,⟨Z653,(R u34 Z1801 34),(R Z2883 u55 55),(R (R Z3966 u15 15) u79 79)⟩,⟨Z1043,Z2080,(R u46 Z3196 46),Z4167⟩,⟨Z1248,Z2257,Z3577,Z1248⟩⟩,⟨⟨(R u65 Z443 65),Z1516,(R (R Z2697 u84 84) u114 114),Z3874⟩,⟨(R Z721 u110 110),(R u39 Z1866 39),(R (R Z2935 u59 59) u61 61),Z4046⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2117,(R u63 Z3269 63),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u18 Z1299 18),(R (R Z2325 u110 110) u125 125),Z3635,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1344,(R u48 (R u46 Z2331 46) 48),Z3661⟩,⟨(R u65 Z452 65),(R u86 Z1535 86),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z791,Z1886,Z2958,Z4054⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u46 (R u34 Z2134 34) 46),(R u63 (R u48 Z3274 48) 63),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z172,Z1398,(R u48 (R Z2460 u47 47) 48),Z3745⟩,⟨Z554,(R Z1653 u95 95),Z2767,(R (R Z3919 u15 15) u79 79)⟩,⟨Z922,(R Z1955 u110 110),(R Z2991 u50 50),Z4114⟩,⟨Z1182,Z2197,Z3445,Z1182⟩⟩,⟨⟨Z275,Z1439,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z616,(R u39 Z1764 39),(R u127 Z2841 127),Z3950⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2031 48),(R Z3096 u59 59),Z4156⟩,⟨(R u86 Z1222 86),(R u48 Z2230 48),Z3536,(R u86 Z1222 86)⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1497 u95 95) u125 125),Z2656,Z3847⟩,⟨(R Z667 u79 79),(R u98 Z1826 98),(R Z2907 u128 128),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u86 Z1052 86),Z2093,(R (R (R Z3226 u110 110) u125 125) u128 128),(R u86 Z1052 86)⟩,⟨(R Z1260 u17 17),(R Z2271 u112 112),Z3591,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1367 u31 31) u59 59),(R u48 (R u46 Z2341 46) 48),Z3686⟩,⟨(R (R Z509 u66 66) u90 90),Z1542,Z2729,Z3896⟩,⟨(R u48 Z796 48),(R (R Z1901 u97 97) u103 103),(R Z2962 u123 123),Z4061⟩,⟨Z1129,(R u98 Z2157 98),Z3323,Z1129⟩⟩,⟨⟨Z194,Z1403,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3761⟩,⟨(R Z561 u79 79),(R (R Z1657 u95 95) u128 128),Z2781,Z3929⟩,⟨Z935,(R u39 (R u7 Z1971 7) 39),Z3003,Z4121⟩,⟨Z1191,Z2207,Z3489,Z1191⟩⟩,⟨⟨Z288,(R (R Z1446 u84 84) u90 90),Z2633,Z3806⟩,⟨Z628,Z1781,(R Z2855 u103 103),Z3957⟩,⟨(R u18 Z981 18),(R (R Z2059 u103 103) u112 112),(R (R Z3119 u123 123) u128 128),Z4160⟩,⟨(R Z1233 u84 84),(R u48 Z2236 48),Z3546,(R Z1233 u84 84)⟩⟩,⟨⟨(R u1 Z421 1),Z1501,(R Z2671 u50 50),Z3858⟩,⟨Z674,(R u98 Z1837 98),(R Z2911 u128 128),Z4032⟩,⟨(R u86 Z1059 86),Z2102,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u86 Z1059 86)⟩,⟨Z1280,(R u46 Z2285 46),Z3616,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1388 u95 95),(R u48 (R u46 Z2345 46) 48),Z3706⟩,⟨Z528,Z1617,(R Z2748 u125 125),Z3903⟩,⟨Z817,(R u46 (R u34 Z1916 34) 46),Z2968,Z4068⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3328,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1411,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨Z597,(R u98 Z1736 98),(R u86 Z2788 86),Z3936⟩,⟨(R Z941 u17 17),(R u39 Z2014 39),(R (R Z3017 u90 90) u114 114),Z4128⟩,⟨Z1202,(R Z2219 u123 123),Z3496,Z1202⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z3816⟩,⟨Z650,(R (R Z1795 u97 97) u103 103),Z2878,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1037,Z2074,Z3177,Z4164⟩,⟨Z1242,Z2247,Z3561,Z1242⟩⟩,⟨⟨(R u65 Z437 65),Z1507,Z2681,Z3866⟩,⟨Z718,Z1852,Z2932,Z4040⟩,⟨Z1069,(R Z2112 u97 97),(R u63 Z3266 63),Z1069⟩,⟨(R u18 Z1290 18),Z2317,Z3620,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),(R u48 (R u46 Z2446 46) 48),Z3722⟩,⟨Z542,(R Z1628 u31 31),Z2753,Z3914⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1937 98),Z2977,Z4075⟩,⟨(R Z1178 u71 71),(R (R Z2191 u47 47) u59 59),Z3339,(R Z1178 u71 71)⟩⟩,⟨⟨(R u65 Z237 65),Z1415,Z2598,Z3787⟩,⟨Z610,(R u39 Z1751 39),(R u86 Z2795 86),(R (R Z3940 u15 15) u79 79)⟩,⟨Z963,(R u48 (R u39 Z2020 39) 48),Z3091,Z4132⟩,⟨(R u86 Z1212 86),Z2223,Z3506,(R u86 Z1212 86)⟩⟩,⟨⟨(R Z400 u71 71),Z1479,Z2652,Z3829⟩,⟨Z654,(R u34 Z1802 34),(R Z2884 u55 55),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R Z1044 u17 17) u22 22),Z2083,(R u46 Z3197 46),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1251,Z2258,Z3578,Z1251⟩⟩,⟨⟨(R u65 Z446 65),(R u86 Z1528 86),(R (R Z2699 u84 84) u114 114),Z3875⟩,⟨(R Z722 u110 110),(R u39 Z1867 39),(R (R Z2938 u59 59) u61 61),Z4047⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u46 (R u34 Z2122 34) 46),(R u63 (R u48 Z3270 48) 63),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u18 Z1303 18),(R (R Z2326 u110 110) u125 125),Z3637,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),(R u48 (R u46 Z2332 46) 48),Z3670⟩,⟨Z455,Z1536,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u48 Z792 48),Z1887,(R (R Z2959 u123 123) u125 125),Z4055⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2145 98),Z3317,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z185,Z1399,Z2488,Z3756⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),(R (R Z2776 u22 22) u50 50),Z3923⟩,⟨Z924,(R u39 Z1959 39),Z2992,Z4118⟩,⟨Z1187,Z2201,Z3446,Z1187⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1441 u84 84) u90 90),Z2621,Z3800⟩,⟨Z617,(R u39 Z1765 39),(R u127 Z2843 127),Z3951⟩,⟨(R u18 Z971 18),Z2053,Z3111,Z4157⟩,⟨(R u86 Z1223 86),Z2231,Z3538,(R u86 Z1223 86)⟩⟩,⟨⟨Z406,(R Z1498 u125 125),Z2664,Z3848⟩,⟨(R Z668 u79 79),(R u98 Z1827 98),Z2908,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u86 Z1053 86),Z2094,(R (R (R Z3227 u110 110) u125 125) u128 128),(R u86 Z1053 86)⟩,⟨Z1273,(R Z2275 u112 112),Z3596,Z1273⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1369,(R u48 (R u46 Z2342 46) 48),Z3688⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1546 86),Z2733,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u48 Z797 48),Z1905,(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨Z1130,(R u98 Z2158 98),Z3324,Z1130⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1404,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3762⟩,⟨Z565,(R u34 Z1719 34),Z2782,Z3930⟩,⟨Z936,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3013 u90 90) u114 114),Z4122⟩,⟨Z1192,Z2209,Z3491,Z1192⟩⟩,⟨⟨(R u39 (R u7 Z304 7) 39),Z1447,Z2636,Z3809⟩,⟨Z637,Z1782,Z2859,Z3958⟩,⟨(R u18 Z983 18),Z2064,(R (R Z3120 u123 123) u128 128),Z4161⟩,⟨Z1235,(R u48 Z2240 48),Z3553,Z1235⟩⟩,⟨⟨(R u1 Z423 1),Z1503,(R Z2673 u50 50),Z3860⟩,⟨(R u46 Z675 46),(R u98 Z1839 98),Z2912,Z4034⟩,⟨Z1063,Z2103,(R u127 Z3260 127),Z1063⟩,⟨(R (R Z1282 u81 81) u90 90),Z2294,Z3617,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),(R u46 Z2354 46),Z3716⟩,⟨Z532,Z1618,(R Z2750 u125 125),Z3908⟩,⟨Z820,(R u34 Z1917 34),Z2969,Z4069⟩,⟨Z1168,Z2172,Z3333,Z1168⟩⟩,⟨⟨(R u65 Z225 65),Z1412,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3773⟩,⟨Z604,(R u98 Z1739 98),(R u86 Z2789 86),Z3937⟩,⟨Z960,(R u48 (R u39 Z2016 39) 48),Z3071,Z4129⟩,⟨(R Z1205 u22 22),(R Z2220 u123 123),Z3498,(R Z1205 u22 22)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),(R (R Z1471 u31 31) u61 61),(R Z2645 u123 123),Z3817⟩,⟨Z651,Z1799,(R Z2880 u55 55),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1038,Z2076,(R u46 Z3194 46),Z4165⟩,⟨Z1245,Z2252,Z3574,Z1245⟩⟩,⟨⟨(R u65 Z440 65),Z1510,Z2690,Z3868⟩,⟨(R Z719 u110 110),(R u39 Z1854 39),(R (R Z2933 u59 59) u61 61),Z4044⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2114 u97 97),(R u63 (R u48 Z3267 48) 63),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u18 Z1293 18),Z2320,Z3632,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),(R u48 (R u46 Z2448 46) 48),Z3724⟩,⟨Z546,(R Z1629 u31 31),Z2755,Z3916⟩,⟨(R u18 Z891 18),(R u98 Z1938 98),Z2978,Z4076⟩,⟨(R (R Z1179 u71 71) u95 95),(R (R Z2193 u47 47) u59 59),Z3341,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1426,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z613,(R u39 Z1752 39),(R u86 Z2799 86),Z3944⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2025 48),(R Z3092 u59 59),Z4153⟩,⟨Z1216,(R u48 Z2224 48),Z3517,Z1216⟩⟩,⟨⟨(R Z401 u71 71),Z1490,Z2653,Z3830⟩,⟨Z663,(R u34 Z1810 34),Z2897,(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z2086 u33 33),(R Z3199 u61 61),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1254,Z2259,Z3579,Z1254⟩⟩,⟨⟨(R u65 Z447 65),Z1529,Z2700,Z3880⟩,⟨(R Z723 u110 110),(R u39 Z1868 39),Z2946,Z4048⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2125 34),(R u63 Z3271 63),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R u18 Z1306 18),(R (R Z2327 u110 110) u125 125),Z3639,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),(R u48 (R u46 Z2333 46) 48),Z3680⟩,⟨Z486,(R u86 Z1540 86),(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u48 Z793 48),Z1898,(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2151 98),Z3318,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1400,Z2499,Z3758⟩,⟨(R Z559 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z2778 u22 22) u50 50),Z3924⟩,⟨Z926,(R u39 (R u7 Z1962 7) 39),Z2994,Z4119⟩,⟨Z1189,Z2203,Z3447,Z1189⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1442 u84 84) u90 90),Z2627,Z3801⟩,⟨Z618,(R Z1770 u33 33),(R u127 Z2847 127),Z3955⟩,⟨(R u18 Z972 18),Z2056,Z3112,Z4158⟩,⟨(R u86 Z1224 86),Z2233,Z3540,(R u86 Z1224 86)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2665,Z3849⟩,⟨(R Z670 u79 79),(R u98 Z1828 98),(R Z2909 u128 128),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u86 Z1057 86),Z2096,(R (R Z3228 u110 110) u125 125),(R u86 Z1057 86)⟩,⟨Z1274,Z2276,Z3613,Z1274⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1370,(R u48 (R u46 Z2343 46) 48),Z3697⟩,⟨Z512,(R Z1549 u90 90),Z2736,Z3901⟩,⟨Z814,(R u46 (R u34 Z1910 34) 46),Z2965,Z4063⟩,⟨(R u7 Z1132 7),(R u98 Z2163 98),Z3325,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1406,Z2525,Z3763⟩,⟨Z571,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u86 Z2783 86),Z3934⟩,⟨Z937,Z2011,(R (R Z3015 u90 90) u114 114),Z4123⟩,⟨Z1199,Z2214,Z3493,Z1199⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),Z1452,(R Z2641 u123 123),Z3810⟩,⟨Z638,Z1792,Z2872,Z3959⟩,⟨(R u18 Z985 18),Z2065,(R (R Z3122 u123 123) u128 128),Z4162⟩,⟨Z1236,(R u48 Z2241 48),Z3559,Z1236⟩⟩,⟨⟨(R u1 Z424 1),Z1504,Z2678,Z3861⟩,⟨(R u46 Z687 46),(R u98 Z1840 98),Z2921,Z4035⟩,⟨Z1064,Z2106,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1064⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2302 u47 47) u61 61),Z3618,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1390 u95 95) u123 123),(R u127 Z2420 127),Z3719⟩,⟨(R Z533 u15 15),Z1620,(R Z2751 u125 125),Z3912⟩,⟨(R (R Z825 u79 79) u112 112),(R u46 (R u34 Z1922 34) 46),Z2971,Z4073⟩,⟨(R (R Z1176 u71 71) u95 95),Z2179,Z3335,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z226 65),Z1413,Z2594,Z3774⟩,⟨Z605,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2793,Z3938⟩,⟨Z961,(R u39 Z2017 39),Z3085,Z4130⟩,⟨(R u86 Z1210 86),(R Z2221 u123 123),Z3500,(R u86 Z1210 86)⟩⟩,⟨⟨Z353,(R (R Z1473 u31 31) u61 61),(R Z2646 u123 123),Z3823⟩,⟨Z652,(R u34 Z1800 34),(R Z2881 u55 55),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1039,Z2077,Z3195,Z4166⟩,⟨Z1247,Z2253,Z3575,Z1247⟩⟩,⟨⟨(R u65 Z441 65),Z1513,(R (R Z2696 u84 84) u114 114),Z3873⟩,⟨(R Z720 u110 110),(R u39 Z1855 39),(R (R Z2934 u59 59) u61 61),Z4045⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2115 u97 97),(R u63 Z3268 63),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u18 Z1297 18),(R (R Z2323 u110 110) u125 125),Z3633,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,(R u48 (R u46 Z2450 46) 48),Z3726⟩,⟨Z547,(R Z1630 u31 31),Z2756,Z3917⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u98 Z1943 98),(R Z2989 u50 50),Z4077⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R Z2195 u47 47) u59 59),Z3427,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1427,(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z614,Z1754,(R u127 Z2834 127),Z3945⟩,⟨(R (R Z965 u81 81) u84 84),(R u48 Z2028 48),(R Z3093 u59 59),Z4154⟩,⟨Z1217,(R u48 Z2228 48),Z3521,Z1217⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1495 u95 95) u125 125),Z2654,Z3835⟩,⟨Z664,(R u34 Z1811 34),Z2904,(R (R Z3975 u15 15) u79 79)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z2089 u33 33),(R (R (R Z3224 u110 110) u125 125) u128 128),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z1256 u17 17),Z2265,Z3582,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z449 65),Z1530,Z2706,Z3881⟩,⟨Z777,Z1872,Z2947,Z4049⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u46 (R u34 Z2128 34) 46),(R u63 (R u48 Z3272 48) 63),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1341,(R Z2328 u125 125),Z3641,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
