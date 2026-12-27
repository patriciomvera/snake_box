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
private def s2441957 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 30239992635415) (lf 1024077) (lf 3178821)) (node (lf 1237015) (lf 11658900736126696718364) (lf 1630362445917274154) (lf 3277173)) (node (lf 846764701413228692) (lf 15638143177) (lf 134706483585203) (lf 126454307012636)) (node (lf 129205167022219) (lf 8043744303020015894674) (lf 3195139) (lf 131954281152576))) (node (node (lf 84122371432583) (lf 66524279136309) (lf 128658297348290) (lf 3162451)) (node (lf 819738705199775878) (lf 11806492703664571351072) (lf 68726792478797) (lf 3441023)) (node (lf 2214830105) (lf 630859) (lf 112434676543674628493180980) (lf 16241279011)) (node (lf 1071953480082866342) (lf 188022327492630) (lf 3522841) (lf 16241942642))) (node (node (lf 13758603405) (lf 136902151184537) (lf 131407143526599) (lf 3408225)) (node (lf 7969714099905612644488) (lf 1859779) (lf 16175194343) (lf 15704653930)) (node (lf 1368103) (lf 1712209) (lf 136905641238745) (lf 16912859260)) (node (lf 132504104607889) (lf 136903762043081) (lf 3309863) (lf 131956025983066))) (node (node (lf 5570453523) (lf 102816351084699) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 120407060603027) (lf 118210990497927) (lf 132506789224625) (lf 126454038577176)) (node (lf 3825606697) (lf 63227757764691) (lf 139104597409980) (lf 117660227125306)) (node (lf 102266796662930) (lf 122610245066907) (lf 3506487) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 1396146124410372118) (lf 8389238813) (lf 3293509)) (node (lf 47832447000599) (lf 12685107357) (lf 130307900334283) (lf 3375481)) (node (lf 2214813719) (lf 1663051) (lf 134156727763122) (lf 136349911810076)) (node (lf 1400973) (lf 696403) (lf 3326211) (lf 14362001475))) (node (node (lf 10403029131) (lf 66524279136297) (lf 860261) (lf 3408215)) (node (lf 10330428900450345598996) (lf 106115490054304) (lf 13429788193594314358860) (lf 10201727000)) (node (lf 106113677893785) (lf 14027432139) (lf 139104664576213) (lf 12483674170)) (node (lf 1450033) (lf 119311441748167) (lf 3440927) (lf 16913031292))) (node (node (lf 936836693155217544) (lf 136352328261784) (lf 1071984270166999206) (lf 3514795)) (node (lf 7969822190145161560200) (lf 1745091) (lf 16040911023) (lf 16912613500)) (node (lf 100617059360903) (lf 7583965257) (lf 136905573990584) (lf 13087719478)) (node (lf 63225878454323) (lf 136903761928345) (lf 3309867) (lf 15435874405))) (node (node (lf 10403111059) (lf 102816283967642) (lf 132506789404873) (lf 3178861)) (node (lf 120409073868947) (lf 1646665) (lf 1085498367650955440) (lf 136349643374616)) (node (lf 1400875) (lf 63228026183699) (lf 8658067577) (lf 128655343566906)) (node (lf 3825639475) (lf 122060489244826) (lf 3359035) (lf 136355548954736)))) (node (node (node (lf 11208302727) (lf 100617327796375) (lf 663585) (lf 3424585)) (node (lf 10256777044238889312274) (lf 16980123837) (lf 129207851638955) (lf 3219847)) (node (lf 157232310468630) (lf 129207314784459) (lf 66528306159701) (lf 12482723875)) (node (lf 1941681) (lf 16443416787) (lf 3514795) (lf 1597541))) (node (node (lf 13624369291) (lf 35737953443865) (lf 57731273482311) (lf 3391835)) (node (lf 88520954929289) (lf 1597507) (lf 139104127639757) (lf 12214992950)) (node (lf 105563922071696) (lf 14027432077) (lf 138554908754132) (lf 14362722390)) (node (lf 11879702673) (lf 122609976533143) (lf 3195173) (lf 128657222615126))) (node (node (lf 7674638256168252833928) (lf 33539064422427) (lf 1908841) (lf 3342691)) (node (lf 6107144219) (lf 116561924391106) (lf 62129722499121) (lf 100065759117336)) (node (lf 100067236438150) (lf 132505178579089) (lf 8389566525) (lf 126456051843126)) (node (lf 63225878437907) (lf 1117012018962432152) (lf 3162419) (lf 16643981413))) (node (node (lf 14161240211) (lf 68723839311931) (lf 131957033582792) (lf 3285391)) (node (lf 981886983818403986) (lf 12101532530700077023240) (lf 64329148555315) (lf 100066027552796)) (node (lf 11745452171) (lf 120410953392339) (lf 8658034801) (lf 138550948364346)) (node (lf 7852204085) (lf 745557) (lf 3244349) (lf 138555109113976)))) (node (node (node (lf 13356032135) (lf 101167352037526) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 118207768879239) (lf 35738222010417) (lf 1062978719843958954) (lf 3506557)) (node (lf 270365) (lf 981896882577490058) (lf 68727597867093) (lf 14630469667)) (node (lf 131403519221931) (lf 1098997070630109332) (lf 3211543) (lf 15705071722))) (node (node (lf 9731940491) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 3293533)) (node (lf 119307280490633) (lf 811075) (lf 16980517101) (lf 14362476630)) (node (lf 417827) (lf 663627) (lf 1693423836756607080) (lf 15704899690)) (node (lf 132503030849681) (lf 999917878962077846) (lf 3326245) (lf 138552827412566))) (node (node (lf 3422740499) (lf 1414163272302936090) (lf 66527500755017) (lf 3506535)) (node (lf 6107389979) (lf 56630687899719) (lf 13577380161132188794928) (lf 13087473688)) (node (lf 3288670247) (lf 131955422757008) (lf 139104597409980) (lf 138550679928886)) (node (lf 102816619585683) (lf 6107586587) (lf 3359031) (lf 133056342933606))) (node (node (lf 86321931657363) (lf 68723839311925) (lf 59930565173291) (lf 3482023)) (node (lf 4093878293) (lf 13490512009) (lf 1666395641519685682) (lf 13087506460)) (node (lf 15771984011) (lf 133605361377491) (lf 8657969217) (lf 119859653066816)) (node (lf 1499191) (lf 8389353557) (lf 3440961) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146674501828646) (lf 630813) (lf 3195205)) (node (lf 1677910035) (lf 12953559227) (lf 1630361895557480490) (lf 3309941)) (node (lf 846764701413228684) (lf 14564270217) (lf 133605898215603) (lf 128653330300956)) (node (lf 1053944579064422538) (lf 8929188018558074372242) (lf 3227907) (lf 133053792796736))) (node (node (lf 110511187435657) (lf 35737953558569) (lf 133056343859394) (lf 3277139)) (node (lf 1253401) (lf 11806492703664571285536) (lf 68727060930637) (lf 3473791)) (node (lf 4362346525) (lf 7315497035) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 130853696299178) (lf 188022327394326) (lf 3244315) (lf 16643981379))) (node (node (lf 114908697043081) (lf 105565532897432) (lf 131407143526567) (lf 3440993)) (node (lf 7969822190145161576596) (lf 630857) (lf 16175194287) (lf 16107307120)) (node (lf 56628540153895) (lf 663629) (lf 136905641238713) (lf 102266795671606)) (node (lf 1466419) (lf 119311441666201) (lf 3326247) (lf 133055537627226))) (node (node (lf 10403094675) (lf 103366643826858) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 102814874558603) (lf 127008023044231) (lf 1085498367919587536) (lf 128653061865496)) (node (lf 3288670217) (lf 63228026216531) (lf 3129472) (lf 119859250413626)) (node (lf 133053390700723) (lf 122610245001371) (lf 3522871) (lf 136355146301546)))) (node (node (node (lf 1597579) (lf 101717107957927) (lf 12839492371139302883356) (lf 3342661)) (node (lf 3691175955) (lf 16980091067) (lf 130307900334251) (lf 3424633)) (node (lf 270363) (lf 7181279307) (lf 133605831098546) (lf 138548935098396)) (node (lf 1941675) (lf 7852433491) (lf 3350935) (lf 14362894422))) (node (node (lf 11476770955) (lf 66524279136281) (lf 893029) (lf 3424599)) (node (lf 10330428900450345598984) (lf 106115489988768) (lf 139104396091627) (lf 10470162460)) (node (lf 106113677893777) (lf 15906480331) (lf 139104933028053) (lf 12886327360)) (node (lf 62126769446953) (lf 122610110881991) (lf 3490079) (lf 119861129461846))) (node (node (lf 936845489248239752) (lf 1531963) (lf 1044962122311188646) (lf 3539297)) (node (lf 1269787) (lf 1679561) (lf 1080995317913796782) (lf 85772107743256)) (node (lf 127005875364007) (lf 925777) (lf 136904768684216) (lf 117659958689846)) (node (lf 32439284424723) (lf 1117012018962530504) (lf 3326251) (lf 15704342629))) (node (node (lf 12013723795) (lf 1548349) (lf 136904835915977) (lf 3244397)) (node (lf 120409073868939) (lf 5436416071) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 163831125205026) (lf 102157552558725185994768402) (lf 8658067569) (lf 131953878499386)) (node (lf 4094074931) (lf 122060489179290) (lf 3391803) (lf 138554572243056)))) (node (node (node (lf 13355786375) (lf 828762948696850582) (lf 193522637078560) (lf 3162443)) (node (lf 100615582834835) (lf 139101174472861) (lf 1071986469458690250) (lf 3375485)) (node (lf 1318945) (lf 120410282221707) (lf 66528306159669) (lf 12885426211)) (node (lf 1548429) (lf 14295916693) (lf 3547567) (lf 15435874371))) (node (node (lf 13624500363) (lf 66524816023593) (lf 1612345848116297798) (lf 3473755)) (node (lf 101715631349911) (lf 581699) (lf 16980484331) (lf 12886081600)) (node (lf 105563922038928) (lf 15906480269) (lf 138555110105300) (lf 14631157850)) (node (lf 16174686383) (lf 999917878962176198) (lf 3227941) (lf 131955757547606))) (node (node (lf 1204243) (lf 32439015923739) (lf 66528037642343) (lf 3359079)) (node (lf 50031738724379) (lf 1630279) (lf 62129454063665) (lf 102264782405656)) (node (lf 126456052433063) (lf 132505178546321) (lf 8389500989) (lf 128655075131446)) (node (lf 92484965266054652776169490) (lf 1117012018828214424) (lf 3277107) (lf 16912449637))) (node (node (lf 14161436819) (lf 33539064504349) (lf 136355080093896) (lf 3375473)) (node (lf 981886983818403978) (lf 14027399367) (lf 64329148424243) (lf 102265050841116)) (node (lf 15772016811) (lf 133605092925651) (lf 1056889) (lf 12885450816)) (node (lf 4094074901) (lf 745549) (lf 3277117) (lf 4094074901)))) (node (node (node (lf 891803995751907463) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3440975)) (node (lf 118209782161559) (lf 35738222010401) (lf 1071985919098699946) (lf 3359103)) (node (lf 4362346521) (lf 1053954476615417994) (lf 68727597867061) (lf 15435874339)) (node (lf 131403384971431) (lf 1761367) (lf 3375385) (lf 16107044931))) (node (node (lf 10537246859) (lf 106115288719513) (lf 128108608643271) (lf 3342685)) (node (lf 119309428007061) (lf 1630403) (lf 16175177933) (lf 14630912090)) (node (lf 811043) (lf 663623) (lf 13872528070710125199416) (lf 16107552880)) (node (lf 12953460881) (lf 999917328870719638) (lf 3162407) (lf 14630559834))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 66527500754985) (lf 3211625)) (node (lf 50031738707987) (lf 6912925767) (lf 13577380161131920359472) (lf 117657945423896)) (node (lf 3825541159) (lf 131955422724240) (lf 16980541628) (lf 105565599039546)) (node (lf 133603213631667) (lf 6107521051) (lf 3408183) (lf 136354877866086))) (node (node (lf 117108525703317) (lf 68723839311901) (lf 58830516477995) (lf 3391859)) (node (lf 86322065875085) (lf 14564335817) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 102816082649227) (lf 120410953375891) (lf 1056833) (lf 12885729344)) (node (lf 31339772796967) (lf 8389353501) (lf 3506497) (lf 31339772796967))))) (node (node (node (node (lf 1204359) (lf 1396146674501828630) (lf 1024029) (lf 3227973)) (node (lf 3691192343) (lf 106115557187741) (lf 131407546245347) (lf 3342709)) (node (lf 846763051944411276) (lf 15638012041) (lf 134156727894226) (lf 131951865233436)) (node (lf 1450155) (lf 8929206032956583854226) (lf 3260675) (lf 136352327729216))) (node (node (lf 109960827576454) (lf 35737953558553) (lf 133056612294850) (lf 3342675)) (node (lf 31338296188951) (lf 11806492703664302850080) (lf 13429734148749317144652) (lf 3506559)) (node (lf 4362346521) (lf 663629) (lf 139104933028083) (lf 16912449571)) (node (lf 130853696299174) (lf 1540278906820018198) (lf 3359007) (lf 16644595832))) (node (node (lf 97317584773257) (lf 136352328261814) (lf 127008828350631) (lf 3473761)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 16040943847) (lf 16241524850)) (node (lf 1324087979945549858) (lf 7583965261) (lf 136905574121688) (lf 105565330604086)) (node (lf 32439284441139) (lf 136903762043033) (lf 3162411) (lf 136354072559706))) (node (node (lf 12013707411) (lf 103366643826842) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 120407060603019) (lf 963880284776317062) (lf 1085498367919587504) (lf 131951596797976)) (node (lf 7046832169) (lf 50033618214931) (lf 1958111) (lf 12483076154)) (node (lf 133053122240658) (lf 122060489244874) (lf 3211577) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 101717107957911) (lf 14967070935) (lf 3211591)) (node (lf 5838659603) (lf 139100906021021) (lf 130307900137643) (lf 3449251)) (node (lf 270359) (lf 7181393995) (lf 2007157) (lf 1425443)) (node (lf 1548465) (lf 958549) (lf 3449251) (lf 14630469699))) (node (node (lf 13624254603) (lf 35737953542169) (lf 958565) (lf 3473751)) (node (lf 84122774184073) (lf 106115221553312) (lf 132507057873101) (lf 1179683)) (node (lf 106113677861009) (lf 13758980237) (lf 138555110105330) (lf 1425475)) (node (lf 167133284016168) (lf 122609976631495) (lf 3522847) (lf 14362124374))) (node (node (lf 936845490254913676) (lf 33539064487979) (lf 1071984270166769830) (lf 3162467)) (node (lf 1946378259) (lf 1745097) (lf 1974385) (lf 10200834072)) (node (lf 127005338427527) (lf 7583965261) (lf 2072701) (lf 119858981978166)) (node (lf 63225878470707) (lf 977398781112287384) (lf 3178801) (lf 16107044965))) (node (node (lf 14161207443) (lf 35738222026805) (lf 136905372803273) (lf 3309933)) (node (lf 837755303000948874) (lf 7047028807) (lf 1990771) (lf 10469269532)) (node (lf 163834346430498) (lf 102158438002440724053245970) (lf 1056893) (lf 133053390143546)) (node (lf 7852171315) (lf 120410617757850) (lf 3522875) (lf 136355683172466)))) (node (node (node (lf 11208417415) (lf 101167352135846) (lf 1859683) (lf 3293515)) (node (lf 118207768879251) (lf 16980091037) (lf 1071986469458690218) (lf 3391869)) (node (lf 2214830105) (lf 129206375243915) (lf 68727329415253) (lf 1597475)) (node (lf 1941693) (lf 16443449557) (lf 3383707) (lf 15436636262))) (node (node (lf 909820593553113227) (lf 66524816023577) (lf 1612345848116297766) (lf 3490139)) (node (lf 101715094462601) (lf 614467) (lf 15906726093) (lf 1179715)) (node (lf 319523) (lf 1062963875027697804) (lf 2039929) (lf 1425509)) (node (lf 106114751783057) (lf 999917878962176150) (lf 3260709) (lf 133055269191766))) (node (node (lf 1812111379) (lf 1414163272303001642) (lf 62129454243913) (lf 3424615)) (node (lf 3959644179) (lf 5839069255) (lf 13577380161132188991568) (lf 105563317338136)) (node (lf 126455515504774) (lf 131955422757064) (lf 14020102025498824900668) (lf 131953610063926)) (node (lf 92487031301390908245950482) (lf 1794139) (lf 3309875) (lf 128658296356966))) (node (node (lf 7748434236364146507923) (lf 68723570860085) (lf 136355549880520) (lf 3408241)) (node (lf 981886983751221386) (lf 14564270279) (lf 1666395641519816786) (lf 105563585773596)) (node (lf 12550758539) (lf 118211795902611) (lf 8658034753) (lf 13087801408)) (node (lf 7852236853) (lf 1024091) (lf 3350935) (lf 7852236853)))) (node (node (node (lf 1122313) (lf 1515577) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 118209782145171) (lf 35737953509409) (lf 1941613) (lf 3383707)) (node (lf 270361) (lf 1053962173196812426) (lf 66528305913909) (lf 15704342563)) (node (lf 96768768688294) (lf 47834326425623) (lf 3424537) (lf 16107724912))) (node (node (lf 10537279629) (lf 136902151184567) (lf 128108608643239) (lf 3318163)) (node (lf 119309428072601) (lf 1663171) (lf 16980484301) (lf 1179749)) (node (lf 434217) (lf 614471) (lf 1693423836756607032) (lf 16241770610)) (node (lf 16174817457) (lf 136903762043093) (lf 3211559) (lf 126458467762266))) (node (node (lf 3422773267) (lf 103916399648939) (lf 66528037642313) (lf 3309929)) (node (lf 10404369013426366930962) (lf 12027736550504451858498) (lf 132507057856689) (lf 119856968712216)) (node (lf 2751782921) (lf 1728595) (lf 16980476092) (lf 12482797626)) (node (lf 133602945163411) (lf 1558295504352788506) (lf 3424567) (lf 138553901154406))) (node (node (lf 116558434312338) (lf 11658630518499585720348) (lf 1630362445917470794) (lf 3424627)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 134706483716307) (lf 119857237147676)) (node (lf 129205167055019) (lf 133605092909203) (lf 3162371) (lf 126456722931776)) (node (lf 31339772796951) (lf 1024085) (lf 3522881) (lf 31339772796951))))) (node (node (node (node (lf 1597575) (lf 1396146674501730326) (lf 8389304349) (lf 3260741)) (node (lf 5838675991) (lf 139101174472891) (lf 131407546245323) (lf 3252619)) (node (lf 846764701413179532) (lf 8560262142083443769480) (lf 134156727894194) (lf 133051376877596)) (node (lf 1548459) (lf 1744981) (lf 3293443) (lf 138551351017536))) (node (node (lf 109961364447366) (lf 66524816023607) (lf 827491) (lf 3359063)) (node (lf 10330320810210796666888) (lf 106115490054320) (lf 13429788191944845590604) (lf 3539327)) (node (lf 88521223381137) (lf 893005) (lf 136905641320661) (lf 12215238710)) (node (lf 130853629149350) (lf 122610110882003) (lf 3408159) (lf 16912449603))) (node (node (lf 792721505079361672) (lf 136351858475160) (lf 1071984270166999238) (lf 3490145)) (node (lf 7969822190145161576584) (lf 1646787) (lf 16040943791) (lf 16644178040)) (node (lf 1324114368224616482) (lf 663625) (lf 136905574121656) (lf 12214362166)) (node (lf 32439150206995) (lf 136903762026649) (lf 3244331) (lf 138553095848026))) (node (node (lf 14161191059) (lf 103366643761306) (lf 136905372803303) (lf 3539307)) (node (lf 120409073885339) (lf 1035937878814244998) (lf 1085498367919390896) (lf 133051108442136)) (node (lf 7046897705) (lf 63227757748243) (lf 1949918) (lf 126456320278586)) (node (lf 133053390676114) (lf 999919527894007962) (lf 3309881) (lf 133057014022256)))) (node (node (node (lf 106662426919046) (lf 101717107859607) (lf 14967062742) (lf 3342663)) (node (lf 5838921751) (lf 12953559197) (lf 131407411962059) (lf 3187075)) (node (lf 221207) (lf 12175328519691929477186) (lf 68727597867123) (lf 12214255651)) (node (lf 1450125) (lf 14564368595) (lf 3482023) (lf 14631329882))) (node (node (lf 11476885643) (lf 66524816023605) (lf 1892455) (lf 3490135)) (node (lf 101715094462613) (lf 869298094524989600) (lf 16175177963) (lf 1425552)) (node (lf 105563922071704) (lf 15906513101) (lf 136355885498580) (lf 1597614)) (node (lf 12953460911) (lf 122609976631447) (lf 3178789) (lf 126458199326806))) (node (node (lf 936845490254913672) (lf 33539064487963) (lf 1071983720075411622) (lf 3309923)) (node (lf 3959660571) (lf 1745101) (lf 62129722695729) (lf 11678187544)) (node (lf 127005875298439) (lf 7583965257) (lf 8389566573) (lf 12214640694)) (node (lf 63225610002451) (lf 1117012018962530456) (lf 3211569) (lf 16241279077))) (node (node (lf 12013756563) (lf 35738222026781) (lf 136355549880550) (lf 3342701)) (node (lf 981870491076804746) (lf 7047094345) (lf 64329148555347) (lf 11678220316)) (node (lf 12550791339) (lf 102158438020455122562727954) (lf 8658067521) (lf 136351925076026)) (node (lf 4094107701) (lf 999919527894007962) (lf 3178813) (lf 138554706460786)))) (node (node (node (lf 13355901063) (lf 101167352135830) (lf 63229100089443) (lf 3342667)) (node (lf 100615582834823) (lf 1581121) (lf 1071986469458493610) (lf 3416479)) (node (lf 4362346525) (lf 129207314768011) (lf 68727329415221) (lf 14362001443)) (node (lf 1941645) (lf 16443416725) (lf 3293449) (lf 15704342595))) (node (node (lf 86321394720907) (lf 94298575369917379513745432) (lf 1612345848116068390) (lf 3244381)) (node (lf 119307280507017) (lf 680003) (lf 139104396091597) (lf 1597584)) (node (lf 352291) (lf 5436432455) (lf 66528306077753) (lf 15436464230)) (node (lf 132504104607919) (lf 972895731106496662) (lf 3309861) (lf 136353804124246))) (node (node (lf 1812127763) (lf 1414163272303001626) (lf 62129454243881) (lf 3457383)) (node (lf 6107127827) (lf 6912811079) (lf 13577380161132188991536) (lf 10201096216)) (node (lf 126456052375686) (lf 114912656949392) (lf 16980541676) (lf 136351656640566)) (node (lf 92487031319405306755432466) (lf 6107586635) (lf 3391797) (lf 131956831289446))) (node (node (lf 46732801122323) (lf 68723570860061) (lf 1925227) (lf 3457393)) (node (lf 1286173) (lf 15638012103) (lf 1666395641519816754) (lf 10469531676)) (node (lf 15772115115) (lf 133605361361107) (lf 1056881) (lf 117660629778496)) (node (lf 93091568025198314593337364) (lf 745501) (lf 3375425) (lf 93091568025198314593337364)))) (node (node (node (lf 145140367032329) (lf 35737953558581) (lf 133606435250403) (lf 3490127)) (node (lf 118209782145159) (lf 11806492703664571351088) (lf 68727060930667) (lf 3408255)) (node (lf 532513) (lf 1679437) (lf 112434528969722038816768052) (lf 16107044899)) (node (lf 1071953480082866342) (lf 188022327492678) (lf 3490073) (lf 16241279043))) (node (node (lf 112710479126669) (lf 136901614297241) (lf 128108608413863) (lf 3375457)) (node (lf 6789122479188201341064) (lf 1728707) (lf 16175194347) (lf 15436218470)) (node (lf 1315106070263562274) (lf 183623811153990) (lf 1693423836756508728) (lf 16644423800)) (node (lf 16174686353) (lf 119311441764505) (lf 3260711) (lf 128657491050586))) (node (node (lf 5570256915) (lf 103916399648923) (lf 66528037642281) (lf 3342697)) (node (lf 102814874558611) (lf 127008023060679) (lf 132507057660081) (lf 10201374744)) (node (lf 7046766631) (lf 50033618231379) (lf 139104597409980) (lf 13087752250)) (node (lf 133603213598867) (lf 122610245066955) (lf 3473719) (lf 131957099724906))) (node (node (lf 116558702747794) (lf 11658900734477227950108) (lf 1630362445917470762) (lf 3178869)) (node (lf 720662262378037388) (lf 14027399305) (lf 134706483716275) (lf 10469810204)) (node (lf 129204361715851) (lf 133605361344659) (lf 3187075) (lf 128655746220096)) (node (lf 31339772698647) (lf 696349) (lf 3547567) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa3f9c3790765 0xae421947f58696 0x14041da47f78566 0x4ec21a47f9842e) (w 0xbec16847fb826a 0x1ffe34e86528ffb 0x17dc2d2c69d0b49 0x17da401c1111003)) (q (w 0x36408848058d3a 0x1f143b7811f100f 0x17f62c985fc9013 0x17e4405c68d0d15) (w 0x203e20f8446901b 0x190a408c3c305a1 0x104a409c68b0d1a 0x114c29c4815823e))) (q (q (w 0x1ef406c8766902f 0x206e2d2863e9033 0x20762ca869b0ac5 0x1a6a40fc69d0d11) (w 0x158c31f88218d3a 0x1a22412c4131047 0x114c40b84330ffe 0x17a634e85e88fff)) (q (w 0x4fc304863d0b6d 0x163c32b4827858a 0x1a22415c4391053 0x20b62b188219042) (w 0x207c2ec482f902e 0x20ce10e82169063 0x19ca3fec3290ff9 0x136c34d88358d3a)))) (q (q (q (w 0xcd416848378ac6 0x20ee2c985ac9073 0x129c30286870cd5 0x5f40d344a7858a) (w 0x25c0a482188cd7 0x1f041fb8704907b 0x21063528562907f 0x210e2b185930d4d)) (q (w 0x9bc38245ad8b5a 0x211e0498216908b 0x212621c81410435 0x104a425c0990771) (w 0x77c007484d8c7e 0x16bc34785d0909f 0x80a2e8c13f03aa 0x9c414f4851844e))) (q (q (w 0x146c13a855490a7 0x20d432948558ad2 0x6cc272465389aa 0x127424f87c10986) (w 0x215e0d981a2906b 0x62c2ac485982e6 0x12ac271485b830e 0x217e1e2854a90bb)) (q (w 0x1dc2430c5250a11 0x1d6a431c787050a 0x218e4318293051a 0x219634a86970c81) (w 0x191a433c78b001d 0x19e430e46478c92 0x187e324861e90d3 0x3a2c6c58d0bb9))))) (q (q (q (q (w 0x17aa2eec0e101ca 0x17743b145eb8d2e 0x1e3c007486b8ebe 0x39c06f80e310db) (w 0x1ea4007486b90d6 0x21c63ba800e90df 0xab2439c75f001d 0x158a43ac2a9031a)) (q (w 0x210c2f148778d42 0x21e60c882aa9087 0x204243dc2910aba 0x52c0cf4811877e) (w 0x3cc00480f090fb 0xaf415f83e481e3 0x176634e85d881e7 0x18aa43fc1c304ad))) (q (q (w 0xe8c2d4862b8d1a 0x220e34e86269103 0x3a442c58d0b51 0x18ac30d48878e92) (w 0x22260b881a28c37 0x222e14881af0555 0x1ddc3a582270f6d 0x223e0a5821a911b)) (q (w 0x1a52448c8830c7d 0x16442d548938d2e 0x179434885b08b23 0x8fc10b45ab827e) (w 0x225e30082c4912b 0x162e09f858b0b71 0x15222dcc17b034d 0x61413148998a4a)))) (q (q (q (w 0x99244dc283054e 0x5f40cf489d850e 0xaec15f83ba913f 0x228e31583a29143) (w 0x141a452c1b7054d 0x107c24a48a78a4a 0x22ae0a581a49153 0x18fc456c69d0c31)) (q (w 0x18c634b8630915f 0x22c63d984670f5d 0x69a459c0f10069 0x9bc38548b58296) (w 0x201434d48b784e2 0x9ec45cc5630546 0x1de41b187829177 0xaec160844e917b))) (q (q (w 0x23062298436917f 0x8e63e885ab0471 0x3a2d5c5650b71 0xdd41da45b98e5e) (w 0xbf42394375877e 0x1c02461c4e709ca 0x1a92462c767019e 0x15cc3f446a58c92)) (q (w 0x76410b48c78aee 0xc0427448c98126 0x163c33b48cb85f6 0x61c0ca84968b1f) (w 0x233e0d481a4919b 0x11a33ec68d0cf9 0x2014330402b8056 0x5bc0d148058542)))))) (q (q (q (q (q (w 0x234e347857c91a3 0x235609f80010b5e 0x19ea46bc5110a79 0x17dc151467b8d2e) (w 0x1f8c113877e91b3 0x23760e1821291b7 0x15f62bf857d0001 0x15fe2ca866108fd)) (q (w 0x14fa2cac50f09f1 0x1ba2330c2071062 0x1caa418c225044e 0x17b246fc727044e) (w 0x8ac29e45938b26 0xbc018849a91c3 0x139c17e835691c7 0x12ac24a48e589ca))) (q (q (w 0x23a6286855691cf 0x23ae286826b0ab5 0x13ea476c4ab0aad 0xe5429748ef839a) (w 0x13d424e88e891e3 0x23d6286855a91e7 0x68a332c6790cc9 0x6340d148f78322)) (q (w 0x157447dc18711f3 0x23fe297855691fb 0x198a480c1cd04ad 0x12742ae46638d2e) (w 0x24162c982549207 0x13a2483c49d09c5 0xafc1f749098352 0x1a3c310490b857a)))) (q (q (q (w 0x10ca486c6010c43 0x1a3c309490f88a2 0x2446143855a8c27 0xfba489c22b0f09) (w 0x127c26c491586f2 0x24663468654922f 0xeea48dc2770de9 0x68a48ec0150032)) (q (w 0x207c30c491f805e 0x248623984e2903f 0x1dfa491c5310a89 0x11f2492c77d082e) (w 0x14342a248f391e6 0x11c42a2492788a2 0x24ae33284809253 0x3a496c1550435))) (q (q (w 0x6a4156492f8db2 0x446986009263 0x131c2104601858a 0x72c46a48d38992) (w 0x3f2499c1c50397 0xaa249ac03b051e 0x76c10d4937848e 0x24ee0ed82689273)) (q (w 0x13aa49ec28304cd 0x9ac2ae493f8352 0x250e1ca85569283 0x25162b6857b0f0d) (w 0x9a24a3c2f505c9 0xed24a4c1db02ee 0x2044425494b86f2 0xeec17a83b49097))))) (q (q (q (q (w 0x253e2ad8740929b 0x3a454c4c51151 0x4424a8c09d013e 0x76c2854953810e) (w 0x158c410853c92ab 0x14124abc50f1043 0xc418d4959883e 0x155a4adc3e907ca)) (q (w 0x9ec150495d832a 0x1404297495f8ade 0x120c12984fa92c3 0x1144286853884a7) (w 0x11f24b1c4470a0a 0x119c2744965893e 0x104a4b4c56512cf 0xaa2448c3a31122))) (q (q (w 0xd7c300496b8252 0x1a8c2b1435f86ca 0x195c4b6c6790d47 0x6a422884e88caf) (w 0x25be11a82a50a7e 0x25c6274819109c5 0x3a4b9c6790c65 0x25de0a6897582e2)) (q (w 0x13944bcc4bb05a1 0x206c209497b9196 0x25f606781109037 0x25fe4a980871101) (w 0x141a4c0c4b10925 0xd3c26a498383b6 0x12cc299498588aa 0x544105854b130f)))) (q (q (q (w 0xe0422485050a16 0xb944a382cd05ee 0x251e20f8565092a 0x149c4c4c4af08e9) (w 0x82c2a489889317 0x262c2828507071e 0x25cc1ee498985a2 0x1ca426a80d90cee)) (q (w 0x1ccc1ae89490696 0x25244c385049293 0x11ac39d873f0ae2 0x5444c482cd08d2) (w 0x1cbc223844f08a2 0x252624e841f0aca 0x14a44b9c3f50e81 0xb7c28282d1130f))) (q (q (w 0x1ccc4a48947075a 0xc2418b83150062 0x1594397849b092a 0x7824a3c009083e) (w 0x107c4a3850b0302 0xefc36749498012 0x26260408085076e 0x19240e185e10409)) (q (w 0x2ac1ca859f0a12 0x1b3c050822b076e 0x14224c6c7271312 0x2334154498f8386) (w 0xe401a49918aca 0x8124c9c50b0916 0x264c0e188439086 0x1c9c357899111be))))))) (q (q (q (q (q (q (w 0x26341df83b70162 0xb9c4c4801d0012 0x76393872f1292 0x44c08f89910e55) (w 0xcfa00ec40f003a 0x21e2058c413115e 0x1bba43cc565119a 0x1abc01b88af87ee)) (q (w 0xe54282848b006a 0x14344c7498d876e 0x1a242f0853d040a 0x189c317869d0c92) (w 0x263439882db0746 0x1cdc00480a1010a 0x1c9c367822b1292 0x22be03d88ae931f))) (q (q (w 0x464064807b0ddd 0x16b408849938226 0x265e37780d1132b 0x264c45780c9024e) (w 0x12426f8354915f 0x265c1678037008e 0x2cc43c872b023e 0x72457c6af115e)) (q (w 0x263c1df83b7016a 0x1cbc4a482e70e66 0xefc1db8989115e 0xb9c399898f0e4e) (w 0x81200ec72f1292 0x12ac3a048af910a 0x7600e840e931f 0x24a24c9c1c10e55)))) (q (q (q (w 0x8741024997895e 0x196421984510a8e 0xe8c31786490bc2 0x26660e187270bc3) (w 0x26641e380890d9d 0x265c1de873105b6 0x149c2828509082a 0x1cea4ccc7370e4e)) (q (w 0x15c42b4898f931e 0x266c1f6801c9337 0x764a489990e7e 0x263a4ccc2690e51) (w 0x4424c7c5770ada 0xef44cb481b9036 0xd2c26a499d8a4e 0x47c43c872a933f))) (q (q (w 0x26242d681110226 0x1b3c04485e090f3 0x14240e18997078e 0x178639387370a4e) (w 0x23c440c8810221 0x177437749a18196 0x268e3978119081e 0x1cc416d87311342)) (q (w 0x74065872710f2 0x252439b872f05ce 0x1cc416d85e090f3 0x21e44cd873f133a) (w 0x74017849b082a 0x762b289490e6e 0x1786206898d0e65 0x17820c0c1811275))))) (q (q (q (q (w 0x1ca406c81110102 0x103439981810b5a 0x26c1df83b68bc3 0x178443cc11d0d9e) (w 0x178600e872f05ce 0x104a0bcc179128d 0xb1431f8947868e 0x1a6c1f9860b0d3a)) (q (w 0x42c485630bea 0xedc1df86cf0106 0x1cd4386872d0102 0x26542068733070e) (w 0xb9c2f088790196 0x178600e81790e5e 0x21e6209834b0e75 0x1a743a0863f0956))) (q (q (w 0x25262b1869b07ea 0x1cca4c6c3d5081d 0x26864c6899d87da 0xa4c15449a58bc2) (w 0x10cc0af8144934f 0x18bc32486590872 0x1704312836f073e 0x161c2c4863d0bea)) (q (w 0x1c34396808d0002 0x32c20783d51102 0xe1c276873105b6 0xbc24d841503f2) (w 0x268c0bc87370aca 0x263c00e85e1134a 0x5e634f8562803b 0x17862aa86950d2e)))) (q (q (q (w 0x1bba34ac11d0d9d 0x15541fd826b020a 0x158c34d869d0d26 0xe5c39f87411336) (w 0x141428685270a52 0xb401884890e66 0x7624e801d062e 0x1a7e2b186a50c5d)) (q (w 0x122c13446a58746 0xeda440c84f0a16 0x22024d1c3bf012a 0x201c08887290196) (w 0x16b44d186cf023a 0x103417387331312 0x2206397801d001e 0x26724c4c5ad100d))) (q (q (w 0x1014377499d9292 0x1cbc4c687330bba 0x1bc28485290e82 0x7400788811342) (w 0x62c24d45dd8e5e 0xeda4d1c5651343 0x1a924a8c95105ce 0x3c0ee80750102)) (q (w 0x1a449649a58e5e 0x254439882db134a 0x7742848395072e 0x1cdc4c785dd0e4e) (w 0x7400789a3083e 0x23c45145dd8e5e 0xb6c451c5630d42 0x1c9c39b88810e62)))))) (q (q (q (q (q (w 0x1cfc4cd800f03ba 0x1224282850b0a4e 0x220600e85dd0e5e 0x1034172898b088d) (w 0x122428283191102 0xb3c397801d0bba 0xa34377401d8aca 0xfd41fb87410bbb)) (q (w 0x253e1fa894f1103 0x1b3c395823b1321 0x2546089811d023e 0x10344a889490e65) (w 0x2646257873a9293 0x261c284894f03c1 0x1420687331292 0x23341314949803a))) (q (q (w 0x122e4aa81db0916 0x1b3a305c60b0589 0x205c4c849a38186 0x158c34d869d0d12) (w 0x65c08349918a1a 0x1abc03d8127119a 0x32c076897f0d9e 0x140018565133a)) (q (w 0x1594393848b12a2 0xb6c451873105b6 0x1cdc00e89490e62 0x149c4c8873e8917) (w 0x1cdc24584890a0a 0x252600c84488917 0x107c282898b088e 0x25444c7848a92a3)))) (q (q (q (w 0x10ca00ec565003a 0x122e39d84530cae 0x11a32bc09b0d9d 0x194c21940b5816a) (w 0x141424285668ca7 0x114c1a58652890b 0x2546324862e8ca7 0x7439989870909)) (q (w 0x25fe2c986a6890b 0x12124c5c56304b6 0x159a242c01d07ca 0x76242801d090e) (w 0x210a242c5ff0bc5 0x1caa2f1c0890456 0x5c1da498f92de 0x15b43a049918766))) (q (q (w 0x264417383b2933b 0x19de4b68676934b 0x2464219496d89aa 0x26a62b184510d42) (w 0x228c393823f0a8e 0x15ac27f8929079a 0x105439b87310e76 0x26b625a82d09357)) (q (w 0x1b3a00ec72f003a 0xe4449449af847e 0x1cbc25a82d1071e 0xd2c4b644b5803a) (w 0x1cfc229849d0aee 0x12d639b873b096a 0x159a4d8c0a51345 0xddc4d649b3897e))))) (q (q (q (q (w 0x26d60478110935b 0x1caa4dbc82d0a7d 0x26e6089811f0556 0x1484304863d0d05) (w 0xd340f889bb858a 0x261426a85390a7e 0x114c2bb86730d12 0x26fe2298432937b)) (q (w 0xd7416d869f073d 0x12b416883730e62 0x1cdc00e872f096a 0x266c4cb873e9383) (w 0xb441c783911382 0x7439784b5095a 0x265e0368216896b 0x12d44e0c4c50acd))) (q (q (w 0x25764ae855a9387 0x26bc39349c58a4a 0x181630282c4935f 0x1cca4e3c9c512e5) (w 0x7439789c7135a 0x112400c82e4935b 0x11d422349c7888e 0x272e22884d49393)) (q (w 0x1a7433989c70696 0xeb4398839f0c4e 0xd7424e872f1386 0x2724169873b003a) (w 0x12d420f84c5135a 0x12d62338544803b 0x267200ec4af0039 0x744cd873f138a)))) (q (q (q (w 0x189e11e8218803b 0x1d044cdc5250aad 0x744d6c3f5133b 0x3c04a86949387) (w 0xc441f249cd8e5e 0xb444e189cf8e66 0x8f439549d18e5e 0x10344d6873293a7)) (q (w 0x273a4d6c01d13a2 0x273e39782d107ea 0x10ca4eac4710a95 0x26b44c649d7882a) (w 0x15dc451498d93a2 0x276639b82db0e76 0x96410a827113a5 0x10e406589ab0282))) (q (q (w 0x1a342f6865507da 0x158c35386a10bfe 0x276439381770e52 0x125c20a816905b6) (w 0x263439983110926 0x26b4398872f05a2 0x1cdc00e873b0aee 0x744ce89d10aca)) (q (w 0xeec04d83d28bdb 0x1824162498d8766 0x143420a8504933b 0x1a2432a88170866) (w 0x1a6c350869d0d1a 0x141232ac4530ae2 0x19542b146a18a66 0x23a440b46558ae2)))))))) (q (q (q (q (q (q (q (w 0x20744d5c5710d12 0x17b439f8571003a 0x273c3a087370e76 0x26ae4d58740935b) (w 0x158a409c8130a71 0x26ac34e869b0ae2 0x1ccc1fa87370e76 0x195234dc73f081a)) (q (w 0x1cdc39d873f05b6 0x17b44d6869b0e62 0x57c23245ed803a 0x1aba32ac4330872) (w 0x1774394469b86a2 0x24822eec0d901a2 0x744e189ab8d36 0x17b425f872f05a2))) (q (q (w 0x1a6c4d484e2935b 0x103439882db0ada 0x10544cd87410ace 0x273e25f83110926) (w 0x26aa486c90d0589 0x12fc4d68733139e 0x7439782d10bda 0x70435745ed8e6e)) (q (w 0x26b608f89ab8e56 0xf9231ac6490c69 0x25fc2b149cf891e 0x1ccc4e7856692ff) (w 0x17b429385051386 0x15ec148872a939f 0x149c2b687410ab2 0x21c08e889093a3)))) (q (q (q (w 0x24a41a583c70d9e 0x24a639b82db0e76 0x19242718659121d 0xe8c448862f0682) (w 0xf1c3678087023a 0x274e04782048c5f 0x24a431789a90a89 0x1ccc206873105b6)) (q (w 0x273c2b289d11386 0x742938505082a 0x1cea317c5ed0e6e 0x26cc39d4929905e) (w 0x270e4c385ec9353 0x1cda245c48b0e6d 0x12fc49049299252 0x1fd440f8816939f))) (q (q (w 0x87404089b0903f 0x1a24316853d0746 0x1874089869d0cf2 0xd0419f80b10c32) (w 0x207c39d84bf1242 0xc244d2873105b6 0x1cbc4e1873307ca 0x1cdc317873f003a)) (q (w 0x17b41cb83950a1a 0xf941fa87328c3b 0x1d042828567091e 0x123e00e861d0aae) (w 0xc6230ec07b0731 0x19e624a84930066 0x182431e866d0949 0x25fc12b4609858a))))) (q (q (q (q (w 0x237c11a86569363 0x153c3ff46578e56 0x1d02329c2db0ca6 0x1cec32987ff8aae) (w 0x1cdc28284150ae6 0x27461fa87fe9387 0x24841ab81bf1185 0x1cfc16789c31243)) (q (w 0x15cc24787310aca 0x742f6862f0e7e 0x105418484929387 0x194e16d8653103e) (w 0x1cdc32989210e75 0x143429487410aca 0x15cc24787311386 0x742f682cf0e7e))) (q (q (w 0x9ac15346538c5e 0x1ccc4c389d0903f 0x15cc2478653081a 0x742f6862f0e7e) (w 0x17b61428264891f 0xcfa317c45109c9 0xb6c3fa465385b6 0x271c22885389243)) (q (w 0x3a4c3c73f0e5e 0xed44c889c380d6 0x1a743448987081a 0x1cbc18c87f50c32) (w 0x2724169873b0612 0xd0420946198066 0x61432189b909ce 0x10344c3868b0d1a)))) (q (q (q (w 0x61c39783190ace 0xe5429386190066 0x142c282850d059e 0x7420f84931152) (w 0x25ca30cc48f098a 0x1ccc45481870aba 0x1cbc30c82d10622 0x131400e841f0926)) (q (w 0x119c2714619891e 0x1cfc29287408d17 0x141430c85730ada 0x10d2247c48f083e) (w 0x5410a46198282 0xb04211469d842e 0x2766032807e8847 0xb921c0c2bf0701))) (q (q (w 0xafc1c242e58576 0xc6615e8318870b 0xb9a1c1c2bf0705 0xaf418d42e78576) (w 0xc7615e831c8637 0x24523fec2bd0ff9 0x4dc0b64915881a 0x205e2b8881682db)) (q (w 0x1482230c42908c1 0x15ec40a4521885a 0xb7615982dc902b 0x118a187c2b5061d) (w 0x10a423244638852 0x148e216852288cb 0x75a28fc42d0a3d 0x4e40ea41d78272)))))) (q (q (q (q (q (w 0x74e09c81d283ab 0x12a20a2c1350289 0x10ac25244a98856 0xdbe15b836e894b) (w 0xdb21b5c2b706d5 0x4dc0b5436d856e 0x51e09a814682d7 0x106220dc13b0835)) (q (w 0x4ec20e44198276 0xdd604a8374883b 0x2162470c57311c1 0x4e42e848598986) (w 0x8e639182388ba3 0x22ea1afc2b706bd 0x15d442648bb8ade 0x161e2c38000909b))) (q (q (w 0x22c4c5890001 0x160c00045818b02 0x62c280008b07 0x4fa2c2c5af027d) (w 0x16cc09f45af8b62 0x16ce2da813e8b63 0x7da09fc5b7027d 0x180c16241f78bae)) (q (w 0xb1630382c48b6b 0x158a178c61105e1 0x1a5c0fb45638d4e 0x1676346859c83ef) (w 0x167a178c68d05e1 0x17fc2d0459f8c92 0x16de347864c8b43 0x17122ddc68f0b75)))) (q (q (q (w 0x1a442c045c58d1e 0x16be34885ae8b03 0x160a2dac6910b69 0x1a1c2d845838d0e) (w 0x175e34386048b63 0x22dfc6710b7d 0x19c42d940018ce2 0xb1633882c48b67)) (q (w 0x18522cbc63d0b2d 0x18f431c45ff8c7a 0x161e31e85868c07 0x170a302c63d1339) (w 0x17d42e545c38bea 0x16262fa85888b97 0x106220dc2b90835 0xae420e44198572))) (q (q (w 0x106e213841a883b 0x107220cc4270831 0xb04210441d884e 0x181e1c889608beb) (w 0x3a308c2c1001d 0xac400746158e2a 0x18f63c8800e8c73 0x3a324c795001d)) (q (w 0x1e74007464d8f42 0x1a1e37c800e8ce3 0x3a346c7a5001d 0x15bc429468f8f32) (w 0xf7408783a48d23 0x5e443b86310c56 0x194e18686528d2f 0xa82353c47309d1))))) (q (q (q (q (w 0x1cc28346f984de 0xaa439547158702 0x116422d88268f23 0x1e960c382648f43) (w 0x20742fb485384d2 0x19de33b84d892c3 0x142a4cec5870ba9 0x159a4edc5070722)) (q (w 0x36c0b549dd8982 0x259433286a293bf 0x15f24f0c7390e76 0x181444b85c913be) (w 0x120c1ee82d5064e 0x199431a833f08fa 0x1cd4351884110d2 0x277e186870d0e5a))) (q (q (w 0x27224f1c1950ab5 0x149c25a49e585a6 0x27a616a860093cf 0x11f24f5c28f0555) (w 0x53c10c49ed882a 0x27c60b2858a93df 0x14fa4f9c9610549 0x6a422882a5101a)) (q (w 0x18924fac4e709c6 0x12f42ae49f78b12 0x27ee233897093f3 0x207a4fec2870ab9) (w 0x127c33b481f843a 0x27fe17185b88cef 0x1ca2500c4c109c5 0xd741f44a0381ce)))) (q (q (q (w 0x281e1d080cb140b 0x1e960ed87a51275 0xaa2504c5fd0541 0x25844af4a0b843a) (w 0x28364b082a092bf 0x402507c4af09cd 0x3442ad86ef072e 0x13622eec0cb0bba)) (q (w 0x8d44d149319262 0x268e395821d0cae 0xee2508c9c90e6d 0x117c4134a138102) (w 0x1a4c26a885508ba 0x181432e4a158ce6 0x16bc32d8460942f 0x264403485b89433))) (q (q (w 0xfa40188a1b876a 0x287e1b88a1d87ca 0x284616982db1421 0x209a510c1bd0559) (w 0xa0c1554a238946 0x289e24f84d4944b 0x28a629584b30aad 0x26ba515c52b12b9)) (q (w 0x14ac2ab49af936a 0xd7418483e4945b 0x18ac30f83a5067e 0x1522517c8771082) (w 0x83c1da4a318a1a 0x28d613888b89467 0x152a51bc1cd1085 0x143c3ff4a39847a))))))) (q (q (q (q (q (q (w 0x8ec4b547ff8a1a 0x40c031807c9477 0xb4c1dd4a3d820e 0x14a44f189d0947f) (w 0x1cf4520c72f05a2 0x1cd41af89de9487 0x261a4efc34b0e1a 0x277c39c841f098a)) (q (w 0xfc4302864f0836 0x21dc405853908ba 0x1cfc39687350e62 0xb72522c42f0e7a) (w 0x1fd422e85b50c1a 0x2104405861f0a72 0xa542ae4a4790ee 0xa4c11d82a89493))) (q (q (w 0x47c08e872b0d9e 0x1cd41f88a469497 0x10bc18f873b0e5a 0xc341cd873f1252) (w 0x29363998a430e66 0x124c4e4831513fd 0x123c20f84c506fa 0x29145268739003a)) (q (w 0x1cec39e873f1252 0xc563998a43063e 0x13640d4804d0d5d 0x274424e8333065e) (w 0x1cec1a5881d0ce6 0x290c18a850d13ff 0x1a6c27143158e66 0xfdc52486ee9487)))) (q (q (q (w 0x293625b8733148b 0x181420d82d9073d 0x141409f85b706ba 0x1cac20a822f0b0a) (w 0x1bbc24e829308fa 0xfcc1fb89d10ab6 0x1cf4386872d0e6a 0x293416883870a52)) (q (w 0x202c331853902ce 0x21dc0bc88210c56 0x1ccc3978739061a 0x745224a4d8e7a) (w 0x1ccc39f8a4d149f 0x27a2526c7310e7a 0xd7412b839f01b6 0x10544ed85050386))) (q (q (w 0x1ca4135847d05a2 0x253c2ad849d096e 0x1cbc1f9838d13a2 0x1434386872d0e6a) (w 0x12a423e40db861a 0x18ac33180da929f 0x158c43b81790b26 0x23b439c40db8e82)) (q (w 0x1cc4526850d01b6 0x293639e87410e66 0x237c52185650ff1 0x27442ae82930cae) (w 0xfdc377821d096e 0x141424e89ec8ff3 0xb44294837313a2 0x14e4228872f0ff2))))) (q (q (q (q (w 0x5e4410880b0cc6 0x29223fcc30d10ee 0x237e1fb86ef096e 0x199c09282351411) (w 0x1ec23e872b0d9e 0x12741358293082a 0x27442ad85050732 0x237c168852906e6)) (q (w 0xe6639783f70dde 0x1cf24f6c18d09cd 0x293c39c47f98ff2 0x1fe639e873f0ff2) (w 0x23b439c830d0731 0xc5452687f90a1a 0x1cf43a087330e7e 0x1fe6440855c862b))) (q (q (w 0x1cdc20f84c51421 0x123c1ae839f05b6 0xf7402b85889103 0x1642c44057861a) (w 0x193c02b841909f6 0xfcc1f886050c16 0xe7c1d082db05aa 0x5e4315867d0c62)) (q (w 0x1c34396873510ee 0x282639888ed86c6 0x4fa508c2dd0fe9 0x290e38687350a26) (w 0x106452183d709e9 0x18343278a11061a 0x117c22e85b50c0a 0x1cb439a84d508a6)))) (q (q (q (w 0x19f41a583f107e6 0x19cc420861f10ee 0xa4c4d14a11903a 0x1ffc2ae83971042) (w 0x12744d1c9d111fe 0xe6c39f84ed1422 0x1802521c3f70dde 0x111c169833f068e)) (q (w 0xda4277853908a2 0x1cdc26085dd07ba 0x12dc23e82d1082e 0x1c343968735093a) (w 0x13b423b8425061a 0x13b44d145dd8e5e 0x268e1fb86ef0e7e 0x177625585dd0e71))) (q (q (w 0x18c4331861f1346 0x21dc0bc88411016 0x1cec1f883f30e7e 0x11824d1ca091486) (w 0x2084504c53902ce 0x268e4d187409487 0x1ce4186841708f9 0xc52527c49d0956)) (q (w 0x1caa18ac7331346 0xa4c2ae49a38542 0x47c377872b14a3 0x6fc3574a538232) (w 0x14a41b9861c94ab 0x295e2c5866e8c3b 0x1cec39f88ed1421 0x27441ca88fe91db)))))) (q (q (q (q (q (w 0x23b627688ed093a 0x27fc4de850d148d 0x1cec3968735103a 0x127400e8739061a) (w 0x26f639e839b0e7e 0x1ce412c81691151 0x291c2c9830d07b6 0xfcc39687350ac6)) (q (w 0x2c21edc42f07e2 0xf6c49449ff861a 0x1574394850d04d6 0xe6c4de87f913a2) (w 0x1cf452082cf0796 0x1cec1f983f111da 0x17721edc7410e7e 0x187c31a880b0cc6))) (q (q (w 0x1776420887702f2 0x13b42ee894311fd 0x201423e45dd8e7e 0x1b3c20a8125046a) (w 0x293439788110a0a 0x156c13582930e56 0xb441868529071e 0x127400e84b70e72)) (q (w 0x1cf4399873f0e5e 0x1bbc2ee8a490e82 0xf6c1f983f107ee 0xc563a08733062a) (w 0xa821edc25307b9 0x58429d45dd824a 0x2082402c45f09b6 0x181409f8513045e)))) (q (q (q (w 0xd2c26a845f08ba 0xfc41f986a30b1e 0xfd41ea831491db 0x26f608984129253) (w 0x6a439582930555 0x23fc24e84d911da 0xb34351858f09da 0x210432389bd1252)) (q (w 0x1d041fb86ef0696 0x1cb4386873f07ea 0x1b41c248ed8e6a 0x111a494c3b90766) (w 0xb7c2608a1188d2 0x241e22889069483 0xaaa523c41509ed 0x1bbc1498a4d8382))) (q (q (w 0x494090872b0d5e 0x263c3674a598226 0xd0435781270256 0x130418a81130826) (w 0x293c21287371482 0x13b41ea872f0956 0x1cfc42086470e82 0x293e16688fe931f)) (q (w 0x1d043578127062a 0x139c4b7899294b7 0x250c1c889a492df 0x130447f8557059a) (w 0xd04357896f0aca 0x296c3678a590826 0x13b41ea872f131e 0x1cfc42086470e82))))) (q (q (q (q (w 0x12ac02b8738931f 0x1b3a02bc70d0e5a 0xd04357812712de 0x293c18a81130826) (w 0x1cdc30584c100ae 0xe841cf82db05aa 0x198c4c7873106c6 0x18d432385fd1016)) (q (w 0x158c43b817912a2 0xf5439687351082 0xfc41f9873f09da 0xfd43a083f70dde) (w 0x111a02bc8ed0e76 0x107c26288ed85be 0x46452586ee92df 0xc3439c498f8226))) (q (q (w 0x292e20f8a409327 0x293e17b82f309c5 0x296627382fd09c9 0xcfa52dca4b0039) (w 0x131440742dd85ba 0x29760e084e8901f 0x1ce252fc1bf09d5 0x16c4ca4a61901e)) (q (w 0x35c1ee4a6387b2 0x107c2494a6394c6 0x22e2533c4c514cb 0x25bc00e4a698352) (w 0x183416e830d0e72 0x1354228845d0b6a 0xe6c3968735093a 0x27943fa496f8e6e)))) (q (q (q (w 0x124c33c83090596 0xb744c984c5083e 0x1cfc397873712de 0x1cec1a5839b07aa) (w 0x1cb439a85b50c1a 0x14fc0f885208c1b 0x183422988170cf3 0xc5417482c50d02)) (q (w 0x187c323858f137a 0x21dc42086a31016 0x1cb439a873b0696 0xfc41f983d50e7e) (w 0x183602b873d07ea 0xe544b7c3730a09 0x1054520839905a2 0x296c39c830d08fa))) (q (q (w 0x1d0446f872f093a 0x5e43318a4907ea 0xfd43a083f70dde 0x183402b873d0e7e) (w 0x237e294896e8733 0x268a33cc6790a71 0x14842ad81f50526 0x17f43a088210a1a)) (q (w 0x8c063496f8ac6 0x8d436783c3024e 0x195e10e872b0cae 0x7044c9c293055d) (w 0x25bc10e86570256 0x10c419f84110d5e 0xba416286810cf2 0xc3423e88df05a2))))))))) (q (q (q (q (q (q (q (q (w 0x12ac25b87390842 0x1cb439a872f093a 0x1bbc1f883f30e7a 0x202c1fa874107ee) (w 0x187c0bc866310ee 0x1aba4b7c7371082 0x1cfc08983150cae 0xa8c1a0893e862b)) (q (w 0x14e422883150826 0xa4c286872b1042 0x25bc2ae89d104d6 0x21042fe880b0c8e) (w 0x18341cc856310ee 0xfdc37783d50e7e 0xc5602b83f50e82 0xe661cf83d70fe9))) (q (q (w 0x1cdc20d89df14c1 0x1cd4302864f0e7a 0x19e422882db0e5a 0xb4c16a82c50d02) (w 0x18ac405861f0732 0x1cb439a88771082 0xe661f883f507e6 0x181417480db130d)) (q (w 0x11f420a841b0c9e 0x12742558739061a 0xfc41f9872d0e6a 0x130439e83f50e82) (w 0x1cc41cc873b0e6e 0x202c39f8057062a 0x29240bc866310ee 0xfd43a083f70dde)))) (q (q (q (w 0xcfc1a3835e80af 0x18ac30f839f07ae 0x15c16d88771082 0x1c3439a83150e62) (w 0x26c1dc405787e6 0xd1c1a1860081b7 0x5740ff8144862b 0x116417884370a7e)) (q (w 0x1cd42df82c5068e 0x57640589190e5a 0x209a0ffc0870d9d 0x59c22c82f183de) (w 0x143c4ab85390aaa 0x10040ae862306de 0x1cd424e84b90e82 0x224c405870d0e5a))) (q (q (w 0xe8c02d838902f2 0xb6c43b862b073e 0xc94190833e86bf 0x159425f895a8733) (w 0x13940df835687af 0xb3c1eb85bf89c6 0x14e422888ff059a 0x1cfc39785570a1a)) (q (w 0xe7c02d858887af 0x1c3439882db0746 0x14e422c860b0e5a 0x13b41eb87410a1e) (w 0xe640ae862306de 0xd741c4805b06be 0x202c30f839f0746 0xb6c43b88410c56))))) (q (q (q (q (w 0x1ccc39f872d0e6a 0x20820aec73100ae 0x118409e81670a42 0x181432d86830cf2) (w 0x4f643b880b0b6a 0xd7e260846912e1 0xe7c1d1805b06dd 0x1ce423e83370c1b)) (q (w 0x1cf420d835f003a 0xd7e1a0849d0e6e 0xd7c2878a0912ad 0x225c32d864f0c42) (w 0x1d041fe85b50c0a 0x1cd41a383430972 0x1cc402b873f0e5a 0x202c315815d099a))) (q (q (w 0xd7e0bc866310ee 0xb541cf83670b11 0x102c31b863b0bae 0x19fc22886788c77) (w 0x1cdc20d85b7088e 0x4341d04657882a 0x16c4fb836e927f 0x11f21b7c39f0746)) (q (w 0x258c20f8739067a 0x198c43b880b06ba 0x25be169873d02f2 0x261e00e8469101d) (w 0x25bc1d0808d0b11 0x1814305864f0836 0x1cb439a836f05aa 0x18ac39b84c10e1a)))) (q (q (q (w 0x1e424d1c49d10ee 0x155410e826b0536 0xff44d1850f12ae 0x44c25c87410802) (w 0x15c39f835f0826 0x5e4449815d0e62 0xd7e24e88410c8e 0xcdc4c3847d0e71)) (q (w 0x188420d860d05a6 0xd1c30288970c9e 0x127439b872d0e6a 0xb541b747918e7a) (w 0x21dc4058a42930f 0x153c4b7893e9347 0x183419d84131346 0x196c32786210836))) (q (q (w 0x16d43028897027a 0x1cdc26084cd0e6a 0x18ac42089870c8e 0x4f6396870d10ee) (w 0x43432b896f0741 0xc941cc841305a6 0x130409e8401064e 0x21dc405862b0e6e)) (q (w 0x4f642086470c3e 0xf5c2ab839111fd 0x16d432d89a287af 0x104c08683a28caf) (w 0x143c32b834705aa 0x13b41eb87410802 0x1cfc3968735027a 0x133439880570e66)))))) (q (q (q (q (q (w 0x21dc405862b02ba 0x4f61af88410c8e 0xff43778a490e81 0x4f61af813d07fe) (w 0xb120aec90d0c19 0xd74311848f05d2 0x1cb439a839f0c1a 0xddc247435f8e7a)) (q (w 0x1392486c72f05a2 0x4ac155496f831a 0x125c0c289b89347 0x4fa4dec497030e) (w 0x193c20c84f703d2 0x201429c845d0c0a 0x202c33e850f12ae 0x2016351858f10ee))) (q (q (w 0x274626a854f0a71 0x1cf41af82d3101d 0x1cb439a8477100a 0x1cdc43b862b0e1a) (w 0xa740f7827c93bf 0x143c4ab8555142a 0x4fc42a816a84fb 0x136413e841b08fe)) (q (w 0x1cd44ef8739093e 0x198c40e870d0e5a 0x1a8c2c781791126 0x17c4229864f0e76) (w 0x11742eb86050b8e 0xff44e8845108be 0x1cb439a84050802 0x1a8c2c788771016)))) (q (q (q (w 0xd2c42086470826 0x21ec39549d18e76 0x1caa4efc1130246 0x13640d4829d1326) (w 0x18ec4f2c3271327 0x1cd410e89df0dde 0x44c1a5870d0e5a 0x277c31d49f78e82)) (q (w 0x1d04386872d0e6a 0x208425987fe8c77 0x163c43b862b13ee 0x210432384130d46) (w 0x1b3a504c7410696 0x204052821d018e 0xc1418083a10a7e 0x258c223835d08a2))) (q (q (w 0xdbc20f82d31102 0x1cb42628a090e7a 0x21dc405862b0e1a 0x210432384130226) (w 0x4f44e8873b0696 0x29602b873f0e62 0x11f408684ef0741 0x208431d83270642)) (q (w 0x198c43b862b13ee 0x104c351858f02f2 0x18ee1a588410c8e 0x18de2eb86370815) (w 0x22064ef86ef13ca 0x44c3968735043a 0x277c31b49638e82 0x277e3a0872d0e6a))))) (q (q (q (q (w 0x10541d0835d0a09 0xc9c190847d021a 0x258c410850d13be 0x1ce431d873d130e) (w 0x1c343968737014a 0x5e433188770c56 0x191c20986a30b1e 0x274439d834b1082)) (q (w 0x15c39f8731027a 0xe7c277836e814b 0x10bc16d88170916 0x1cfc386872d014a) (w 0x202c315873100ae 0x29609e873b10ee 0x104c0528389127d 0x21dc420862b0c8e))) (q (q (w 0x1cc409e873b0696 0x13d4030836a814b 0x292c247413d89ee 0xc44249448b86f2) (w 0x3942dc44ef895a 0x10341f283eb06f6 0x47c510872a8c77 0x195c1a384130226)) (q (w 0x1cd44ab850f043a 0x133442086470e5a 0x2641dd493f885e 0x16e41e982e312c7) (w 0xb3c18980e11436 0x256c1f283e90596 0x24fc39e83790916 0x294206873f0e5e)))) (q (q (q (w 0xff420080570e66 0x4fa245c4050dde 0x704156493f845e 0x24fc395812b13a3) (w 0x1bbc38687350d5e 0xcfa49fc21d080a 0x181449f49df861e 0x143c29c845b08b2)) (q (w 0x202c396873512ae 0x24fe1fe840110ee 0x20444f2c32d0091 0x20c00986cf024e) (w 0x44404085890776 0xd041a384110c16 0x1c3439687350e5e 0x101437783fd0802))) (q (q (w 0xb4c4b186ce93ef 0x27dc209833f023a 0x3842dc8a1b0d5e 0xfa418480cb0062) (w 0x1bbc206837907ca 0x24fc39d49f7880a 0x1cd41a3834b0cae 0x143c1fe84010e5a)) (q (w 0x122c49f87368caf 0x191c4fb873d0e7e 0x158c41d88410c3e 0x122e02b8733014a) (w 0x127c2f8827d09b1 0x205c22e88050bae 0x195c209848b0e76 0x27dc39e850f0a72))))))) (q (q (q (q (q (q (w 0x1cd4202840107fa 0x1ccc39f870d0e5a 0x20ec40e80a500ae 0x224c43b880b0ac6) (w 0x2104323861f02f2 0xf5a13ec6a30b1e 0x1d0443b880b0972 0x13b402b873304fa)) (q (w 0x87422e888087af 0x1cb439a88210a72 0x1a8c2c788771016 0x191c20981130e82) (w 0x278c3ff448b9082 0xd2c3a0848b0a1a 0x87424e89928917 0xffc46b88ff0dde))) (q (q (w 0x104c089848b070e 0x13b41eb873b0696 0x191c43b880b0e7e 0x1d04351858f1082) (w 0x21721ebc05704fa 0x12dc52f448b897e 0x19e4228848b12b6 0x1cd439786050d06)) (q (w 0x175e3a087330e5a 0xf4c00981270091 0x204165832d0776 0x16e4245811112b6) (w 0x1bbc29c80e108a2 0x175c1c383ff071a 0xd0c208873b0d5e 0x1cbc1a083470696)))) (q (q (q (w 0xc450d80cb0e7e 0x10343a083e907ca 0x175e399873d06f2 0x17c64e680990d29) (w 0x104c19f82d30776 0xfa418480310bae 0xf5c39e837907ca 0x202c30f864704fa)) (q (w 0x158c43b88411076 0x15c39980a5081a 0x29619384a680af 0x125213ec45309aa) (w 0x12ac2ae83d7830e 0xc8423e44a7897e 0xde450e4321864e 0x162c32f45d7881a))) (q (q (w 0x1a56188890c8caf 0x2992357c1ef0b15 0x13143ffc41f1342 0x113c17b8448900b) (w 0x2206143826690bb 0x9a249fc0e704c9 0xc04245499383ca 0x38c13349cd85f6)) (q (w 0x282603c807493c7 0x28561f580710705 0xfa428480cb10fd 0x286e16d839e90ff) (w 0x1cda50ec35d073d 0x5dc24d4a4b901e 0xa0c0bb826694b7 0xd1425184d494bf))))) (q (q (q (q (w 0x299618483ea94c3 0x1c4535c31b07d5 0x29b64ad83830012 0x122a537c1db0429) (w 0x23ac1504a7188d2 0x59423148eb9042 0x26842494a7389b2 0x16c42e3816c9343)) (q (w 0x285e50b846294eb 0xa9a53bc6470825 0x153c23e4a79847a 0x29f60c9804c94f7) (w 0x23ca53fc01902a1 0xfa41f5835d0612 0x112453f844691e7 0x2a060f3821a94ff))) (q (q (w 0x1b3a4fdc4c113f5 0x8741524a838482 0x53c0e78726950b 0x14c1b385b909f6) (w 0x225c2db857d0832 0xd9c04683a48b6f 0x2a2623682d0950f 0xe7c19f83610629)) (q (w 0xb4218ac2db150e 0x104a545c3c1077a 0x191c16d8a2f021a 0x104a517c34b1082) (w 0x17c616983b90be2 0xf14367811d0825 0x2a3e1a58824951b 0x11ac4764a91823e)))) (q (q (q (w 0xb3c25785be91db 0x13142338923059a 0xb441c385b68b7f 0x113c228846b14c2) (w 0x1cb439a872f088e 0x26622dbc42f0e1a 0xd9c27d81c303a2 0x128c5398a609333)) (q (w 0x161c2be865d112e 0x16dc20a84911332 0xc5c3fa82d305aa 0x1cd418483e30622) (w 0x11dc29a870d0e5a 0x103439884c5085e 0x2a0c15644a38696 0x6a44128113023a))) (q (q (w 0x16de351858f09b6 0x1c9c367811d1369 0x11442a5823d0482 0x16de42085910b6e) (w 0x1c9c52f81cd0e51 0x13ec5188999847a 0x32c1f6835d09ea 0x128c4d084150b6e)) (q (w 0x19f4434858f07fa 0x2a4443b86a30e56 0x1d042df873b0696 0x103439884c500ae) (w 0x128e39e87331382 0x16de22382f5138d 0x151c39585fd1509 0x104c1ca81c10c96)))))) (q (q (q (q (q (w 0xd0417d87fd06ae 0x139427181a9135a 0xd5e02b83110912 0x16fe1e483c705a1) (w 0x32c08e80871035 0xe3c1e383ed0d9e 0x8fc29885469463 0x21c04786cf0e4e)) (q (w 0x206c25789bc94bf 0x151a4dec3ed0196 0x2054286872b1332 0x19ec32184f509f6) (w 0xf841d086290c56 0x28c452f89bd06ba 0x1cf42068731098a 0x29544b443e188ce))) (q (q (w 0x10541ab83e10682 0x15c39784670b6e 0x25aa1abc40d098a 0x1b3c12083e1851e) (w 0x191c3778413023a 0x2a44420872b080a 0x128c1ab873b0696 0x1d0439980571382)) (q (w 0x1ccc51789a886af 0xc5c2f8833e8947 0x96450145f18612 0x32c20285530dde) (w 0x18a612082ac8aa7 0x154a4b4c6cf0e56 0x17c41f5849902d2 0x248c22884d5093a)))) (q (q (q (w 0x21a40bc85eb0e82 0x210432386a30b1e 0x287c4d9873b0696 0x1cec1a58a8d00ae) (w 0x15c25187311366 0x210432384230e66 0xc52251c3570e6e 0x1c3439687350672)) (q (w 0x154e399840d0e62 0xcfc18484af0925 0x1cc416d85650aa6 0x26822a9c733081a) (w 0x154c39d89210612 0x128c2b2840d0e62 0x21dc351862b10d2 0x1cf41ab87370846))) (q (q (w 0x11b449143578e66 0x25bc2ae44a3859a 0x154e26284ab08ce 0x1caa2f8ca1507c9) (w 0x105427b8999102a 0x15142a584470a1a 0xcfc16882d308d6 0x1cbc18483e30622)) (q (w 0x23342ae4999898a 0x90415448cd8966 0x1bbc367872b0526 0x44c08c811d023e) (w 0x27044cc88cc9353 0x210433e88690c8e 0x131439e88770d46 0x154c39d834b1452))))) (q (q (q (q (w 0x12c416848cd80ae 0xa4c1e483c70aba 0x46408e86ef0d9e 0x191c40a84130e56) (w 0x15c397834b1082 0x23342a9873b0963 0xd2c20948cd80ae 0x210432389a91333)) (q (w 0x26a602b84a70e76 0x11444dec2410a95 0x47c26a86cf0e56 0x108c4d44a03823a) (w 0xd5e1ab8733119a 0x29640d482a51355 0x103451948cd843a 0x152c2248a7f06e2))) (q (q (w 0x119c2518923138e 0x19cc50144a38982 0xa82491c81d104a 0x59450b49a984e2) (w 0x1cec1a589229357 0x248e02b872f0946 0xdec501c0e107d1 0x18ec18985b9142b)) (q (w 0x127c491463b881a 0x1d0439784a30e76 0x18ec37744a380ae 0x111c1718741080a) (w 0x1304397842508ce 0x9c4151463b80ae 0x16dc31d8a8a9247 0x128c02b84c108ce)))) (q (q (q (w 0x128e39c872f084a 0x90440e86731261 0x47408f86cf0e56 0x18ee1a580570226) (w 0x1cec1a5849f104a 0x128e3a087390946 0x5ac28b81c909ed 0x1c3439a85cb0b16)) (q (w 0x287e1fe860a9263 0x11fc26a84571262 0xd2c24f830b130a 0x1cb439a873b13c2) (w 0x19f440e8673082e 0x1ce40bc866310ee 0xcdc53d813c8617 0x1884498c65505b6))) (q (q (w 0xff430288970cba 0x105c20983470686 0x19f448c881d0c7e 0x27860bc866310ee) (w 0x47408f89ad12d1 0xc2c26689e10226 0x1cd43a084a30e6e 0x1cf402b85350e5a)) (q (w 0xc2e1ab87390e66 0x12e420688cd138d 0x152c53f89dd131e 0x128e39784c108ce) (w 0xc564a8861f0629 0xfb40658953135d 0x13d41ae83150612 0x11442a585450a1a)))))))) (q (q (q (q (q (q (q (w 0x1cb439a82db0866 0x10ca18ac5910e1a 0xd7416984f5124e 0x265404083b50772) (w 0x1cc420688f30196 0x24644208057062a 0x5e433188770cfa 0x9041574315882e)) (q (w 0x1bbc367872b0526 0x46408e811f135a 0x128c39b83150226 0xabe40e85f700ae) (w 0xc2c1578a8f0e75 0xd5c39c872f084a 0x272a18ac73d0e66 0x9042ae854b093a))) (q (q (w 0x1bbc367872b0526 0xc5408c811d023e 0xd2c40e867300ae 0x109418582af0e76) (w 0x1ccc1ab87390e5e 0x87446e42af8e7a 0x12dc3fe84e2862b 0x103454583bd07ca)) (q (w 0x119c22385b70752 0x127452844a38982 0x46431d872b0dde 0x18ee1a58413102a) (w 0x1cbc251873b1046 0x161c2e044a380ae 0x2a1c451815f028a 0x1cb416d84330872)))) (q (q (q (w 0x208e4a884170e1a 0xd1c2c483890c15 0x1434209808309ea 0x1cd42ab8a53132a) (w 0x207431f870d0e5a 0x21e2466c8770cfa 0x32c466811d096e 0xf14479831f0d9e)) (q (w 0x208c398840d1516 0x18fc48c867d0cc6 0x2074420887702f2 0xabc2518737082e) (w 0x1ccc39e80570616 0xd5c39c872f084a 0xc2e1888980855f 0x7921abc28b0ab9))) (q (q (w 0x128e131826700de 0x185a411c4c50845 0xb6c54389df0b12 0x21dc33e84f490f3) (w 0x23764b982ae919b 0xeda479c1d90435 0xfd4157492786ba 0x26062598a4892d3)) (q (w 0xabc46e83f70dde 0x26be0c284e6931f 0xd2c26a849d1489 0x237402b84670e76) (w 0xabc40e867308a2 0xf6c1b485889397 0xfc43fc860b0e52 0x1c34396873507e6))))) (q (q (q (q (w 0xb5c1b4c47d093a 0x1cdc20b843307b7 0x246433e86631396 0x210443b81790c6a) (w 0x263c39c830d0e7a 0x278622888dd055e 0x136426a82ed1355 0x12e439d834b0fea)) (q (w 0x14d43968735093a 0xfc41f98a45085e 0x1b3c2ee872a9453 0x734393823f047a) (w 0x143410e84f7049a 0x1fe439485450a96 0x105c23e8483093a 0x19f43318a290e6e))) (q (q (w 0x5e42fb86730c3e 0x1cf440e884110ee 0xabc4c78739061a 0x1b3e4f0805711ba) (w 0x27e2394c1130091 0xfdc37787f9852a 0x158246ec72f1516 0x12c436749e1852a)) (q (w 0x12c42a9873a8963 0x12c64b4874100ae 0x1d0436788dd00ad 0x1cea2a9c2af12d2) (w 0x1b3c2db84c10c76 0x10944e589690e82 0x270440e863f0e5e 0x23761a084e88c77)))) (q (q (q (w 0x111a2a9c5530c75 0x12c421285b70756 0x1cbc4e585530aca 0xc341ed44b18d9e) (w 0xd1c1b443db882e 0x25a43a083db067e 0x263c39c830d082e 0x187c31a867d0cc6)) (q (w 0x1cdc420887702f2 0xabe39e82af0962 0xbd42db83a9091d 0x1cbc407841f098a) (w 0x11ac34a880486d3 0xf6e1bf850a8753 0xf92258c0850221 0x2041dd45538656))) (q (q (w 0x1a5604b89ee8c77 0xde420685531515 0x164430f89f68d9f 0x1ccc40e88410c7e) (w 0x277a4b4c2af07ea 0x12fc2ff873b0696 0x105420e84930c9e 0x18b443488290866)) (q (w 0x299c39b82db073e 0x24341ae831f0622 0x13b423b848f003a 0xd2c513401d8e66) (w 0x17fe50e8504883b 0x119c39b842105b6 0x19cc4a8841d0e76 0x7439c881d1082)))))) (q (q (q (q (q (w 0x1cbc22883010a82 0x1cc415783f500ae 0xff41b7401d92d2 0xb6c420895106df) (w 0x123c1e481fe931f 0x1a7c1cf83a306ba 0x15c1b4873705b6 0x744b48731055e)) (q (w 0x10044c389aa83ff 0x10744c783fd09b2 0x2074339834b093e 0x26e21b4c84112a2) (w 0x47c4d6872b051e 0x104c20286ef0793 0x138c1fe8790891f 0x130424783410686))) (q (q (w 0x1d0439884ed0e6e 0x123c16d836e891f 0x254433183690e76 0x207442081790c7e) (w 0x1cc400e81ff0e72 0x1cd43a083f512d2 0x13b429a870d0e5a 0x266a00ec057055e)) (q (w 0x271400e41ff8d9e 0x13ba00ec057055e 0x1cdc48682db13ae 0x1144233846d097e) (w 0xb6c2ff82ae86df 0xb4c16d8a4a891f 0xea44c7873689b3 0x1c34396841d0e72)))) (q (q (q (w 0x2074339874109da 0x1ccc02b85d70e62 0x114400e82af12e6 0xc2434d83348753) (w 0x10143778041067e 0x149c16884bb0e82 0xdbc21082db091e 0x119c39b88771232)) (q (w 0x187c4a885d70e62 0x744b987331082 0xea439d846d055e 0x5721b7c72f00ae) (w 0x1cdc16d836f068e 0x1cd41d4873b08ce 0x21044a884ed0e5a 0x1cc43a0840107fa))) (q (q (w 0x25cc39980570bae 0xd7a0aec01d055e 0x162a1afc4ed09b2 0xda439c436f84f2) (w 0x1c34396873506be 0x21044a884ed0a6a 0x1cc43a0840107fa 0x25cc39980570bae)) (q (w 0xd7e0ae801d055e 0x207431f83c90825 0xd7c39d84050dde 0x1e4450043698e82) (w 0x188c30682db0e6e 0xda41a08347058a 0x1cc40ae835f0e76 0x198c1fe84010bae))))) (q (q (q (q (w 0x1cd4420817912a2 0x1ccc3a084ed0e5a 0x76157801d12e6 0x15620aec03d008d) (w 0x12dc4cd435f8972 0x721b4c37705a2 0x7602b82af138a 0xa9a02bc7150a09)) (q (w 0x16bc2e742af8506 0x28ac16843a9835a 0x108651682d08793 0x10d2247c1ab0b15) (w 0xaa226cc45b0286 0x1a0c28f45cf8256 0x6ec15545d78c0a 0x1a6e41d88068bff))) (q (q (w 0xdcc34fc5270a09 0x27344a182d08d9f 0xb3c1e546ef8956 0x23c403470d8596) (w 0x139c0ca82aa8e2b 0x77c134472f837a 0x1a0e30286828e67 0xe1239ac37f1405)) (q (w 0xc044e44737871e 0x204c2094739888e 0xb3c25b88fe8f23 0x14fc26982a49027) (w 0x191c40585f70826 0x24364208877103a 0xe7a4a1c3630741 0x213c132496986c6)))) (q (q (q (w 0x261e148855c92e7 0x1cec3a0898f8972 0x15ec2bb856d0e56 0x266e2c982588e83) (w 0x155a00ec7410039 0x1d0625b84e30a82 0x14c24d5c1910ab1 0x105421a49ad872a)) (q (w 0x107c4e449b98282 0x54036800e9397 0x2736202875880db 0xa3437849d78de2) (w 0x27be1fa83f70eb2 0x1d5a4fbc17b04cd 0x258434849f9846a 0x280e0b481a29403))) (q (q (w 0x117c5114a1d84b2 0x3542c44a2788ba 0x8bc13c82a09453 0x9b411682a09457) (w 0x207413788d8945b 0x28be073826691b3 0x28c61ca838f0a09 0x68a246c48d0345)) (q (w 0x137c0d14a338372 0x291620f8a3089bf 0x138a525c38f0701 0x6140d34a518876) (w 0x6e40d24a53834a 0x104c432855494ab 0x1254195831890cb 0xb341e84a598936))))))) (q (q (q (q (q (w 0x1a0c33c43cf879e 0x19e60dd89ea87a3 0x402341c1df04c9 0x210252fc28d01be) (w 0x18c0834a738af6 0x6442ae40638206 0xf6a541c18d14f7 0x2a163a48887109e)) (q (w 0x2a1e133806f04c5 0x2a3607f81930201 0x230a549c18b0345 0x7842854a958366) (w 0xed417a82e6952f 0x2a6e1bd8a998776 0x142a54ec1a90339 0xde454b4a9f86f2))) (q (q (w 0x2a8e0bd89929543 0x862552c4c30345 0x9943b04aa78296 0x113a554c26b04e2) (w 0xb7c1684aab82a2 0x2abe33d84f8955b 0x2352558c1cd0405 0xaba559c2b9084e)) (q (w 0xbdc1dc4ab5837a 0x5c2274ab78602 0x71413a8254802f 0x243e48785449573) (w 0x155255dc4170f7d 0x105c27b4abd893e 0x121c1ef8566957f 0x12cc14585589583)))) (q (q (q (w 0x141c282807303c2 0xcac24d4ac38a4a 0xc042384ac5892a 0x2b2604783a0958f) (w 0x1d62565c4c70039 0x2b3e3a68acd87ea 0x2b463de83f50fb9 0x1c12569cacb0acd)) (q (w 0x125256ac76b019e 0xc6256bc4bf095e 0x126c56cc2670062 0xb441bb8495032a) (w 0x1cc0f08177158a 0x2b6e28282bf0a0e 0x2b062828ac100ad 0xb34560837915b1))) (q (q (w 0x126c24a819515b6 0x1cc0f08177158a 0x2b0656585070a0a 0x158a4cfc577133d) (w 0x1722482c271120a 0x55a56cc16b0b0e 0x2b6e0d1819d0992 0x23ea56ec56512b5)) (q (w 0x5240d34adf8aca 0x215e261885695c3 0x2b8e0a480970435 0x2b9628389db0a65) (w 0x692573c4c3033d 0x23ec1334ae98986 0x2bb6105824495d7 0x1dda577c85d05c9))))) (w 0x128a578c77d05b6 0x62c2ae4af38516 0x15eb 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(11,8781690634855624401031),(14,174),(21,6494024117452704669832),(43,9003105606939157643476),(49,846764701413171340),(54,950366185211486346),(82,37480722275698114818539586),(88,576504737735163936),(90,55919313131750608245760140),(109,8191327264457341984921),(120,119859250954395),(121,14899962051),(158,916177787583101432530488442964),(159,1819509228529057826),(162,161631833489447),(163,161635054714919),(174,792721505884709000),(181,19998916651),(182,19999309867),(188,3408000),(192,8966176068551893532811),(229,247607957310063223629165166626),(233,11289668611578937106450),(234,11289920813158069854226),(235,11289920815357093109778),(251,126034796609696959604080660),(255,76473745663669123195527362),(284,74957828291419568188227608),(297,7505387856700126030729720984199195),(318,4103511361706986564570592505292025766269747266),(343,106115422945456),(354,14794739153262386675778),(366,100957333674372041076719688),(370,117661167575174),(371,126457260597382),(376,2028448957264014187376591012954146),(389,9335124487216131956941),(391,1486246157188956235),(394,824250001340702771),(396,119860459298954),(397,128656552321162),(398,128657491845258),(400,199018786078797),(427,16980476091),(431,139104597450940),(436,626472924476876537508805542082),(437,12470404365078758055954),(438,12470512451469814947858),(439,123617277192009961460531234),(442,999917329071677587),(448,981902380739747986),(449,1089988771796639890),(450,1089990970819895442),(460,22414991430),(468,4132521061064267595810),(484,1139547608614240450),(487,136354006220952),(488,511805950012342414503419297276739015213122),(491,1071986469458690237),(493,1094498968963268755),(496,106115221397657),(524,194620672491619),(525,194621209362531),(526,13577380167729594327144),(528,9335174027360312295618),(529,16242229475),(560,13282160193960348811304),(561,13282196222757367775272),(562,13282196226605859799080),(578,3547447),(581,1139543212648366288),(582,8781717661403674181807),(583,123616834470152191827386402),(593,1089974476467519658),(594,1639371844329750604),(595,139104396075234),(596,1639378441600868428),(600,1288059732145422361),(602,1121530463808970968),(620,13208413748962376736809),(623,8892402630545473134762),(631,8892402629447102718157),(655,13724918087124272185396),(656,13724936101522781667380),(657,13724936103172250435636),(681,1067475172176052429),(689,3539072),(702,213859441066002),(703,1860046026913366058),(704,216058464321554),(705,218257487577106),(706,1747451634491129890),(707,222655534088210),(708,224854557343762),(709,1842027226665910306),(710,3449143),(711,3481969),(712,3514655),(713,3547451),(714,13651153631026661179442),(715,3318025),(718,3449113),(719,3514649),(720,3547417),(722,3383583),(725,1004405532986228875),(726,2351232),(727,1769969632627982370),(728,1787984031137464354),(729,1805998429646946338),(730,14499591248083033849922),(731,71939646596776410427867330),(732,95667310641286),(733,3186983),(735,1121515617918664857),(737,3350823),(738,3186987),(741,3350827),(743,869298094524833937),(744,34458075451054643992657938),(747,2434178864865468816033824912195636),(748,3383607),(750,11806492703664571351065),(752,576529479565672508),(753,4722911466257004249113),(756,3383611),(757,3416379),(758,869297544366366874),(760,8929224051203585507530),(762,15705358563),(766,3547457),(767,106115489857681),(768,30226244885683271100547090),(769,3318109),(770,14942313105852063088706),(771,136355885244595),(772,277331515939669829996165791810),(773,15052993570294320398402),(774,103375628089504463476916294),(776,124804368777350),(777,3187019),(778,80273610948643),(780,1612380482799722594),(781,2810191),(782,76473524181140849449738393),(783,3514703),(784,3187027),(787,1121502422369616022),(788,1121502421899804825),(789,3449175),(791,1085498367919128681),(792,3416411),(794,3514715),(795,307039356209056951327043108892),(796,80273610948675),(797,999917328870719511),(798,80273610948709),(803,3514721),(804,1035908187906162790),(806,1089951383434608754),(809,12322906983029065572432),(810,7302553858654636807934968194465862),(811,1625854444552126498),(816,38690090808139122565496854),(817,3416427),(818,3481963),(821,1071985916481233062),(824,1080944184179867760),(827,4722929494952654798896),(828,106113610784913),(829,3416435),(830,3449203),(833,1094478076094660755),(835,702641815480746012),(837,9187564047075276284112),(838,1116972981198831736),(839,1053922586415644778),(840,11806479192865622130736),(842,1040432681274515591),(843,4722776358269995270214),(845,1950108670390173718),(846,101167352135815),(847,1121529913046376658),(848,9298276039463033012434),(849,3473536),(850,70374583222294),(851,74962293218733705947316400),(855,15089887045796080451618),(871,1121529913046393045),(887,9335137998014409965762),(892,96718788228419618752167965),(902,136354006221005),(906,10551947485560669921312),(916,936828446482432033),(919,1085498366040219808),(921,1094477525197996179),(922,1094496769939841171),(923,1089990971155439762),(924,74962256325246109492125894),(928,76473745654672369301192909),(968,4722911482203211431968),(976,2454431560583631633390943951290402),(978,133603213631642),(1017,8966117539351138853062),(1018,183626025746502),(1019,196819561537603),(1020,16980222109),(1021,196819561537571),(1022,119311240405195),(1023,1094505567107211466),(1024,2629919),(1025,176473763954710),(1026,133606435250378),(1027,1288079525166710806),(1028,86447346669393527330840598),(1029,3449209),(1030,3088705),(1031,1094503917638443206),(1032,977399330331181209),(1033,1139547061408899277),(1034,23622975553),(1035,1693419988130340967),(1036,1035947773545725979),(1037,576504734916231190),(1038,3383424),(1039,106114683740217),(1040,70376865300536),(1041,133056947904739),(1042,8590589984),(1043,247613398103517356856889901090),(1044,3481959),(1045,1914086473058533414),(1046,3088512),(1047,576527280542457959),(1048,1116976274834137143),(1049,100617260548153),(1050,70125741106263291079778394),(1051,576522881690370096),(1052,71334445713610160748380300),(1053,3547423),(1054,828762948495417479),(1055,131956026343536),(1056,3506304),(1057,576491542320398358),(1058,8855139778499468304443),(1059,828762948696744083),(1060,108205613165563492789141574),(1061,67103316007406802958491783),(1062,1855549572299366432),(1063,8965991420966902775942),(1064,11437526296992653131814),(1065,12550815898),(1066,14020088512500382261301),(1067,16174669994),(1068,16175161519),(1069,16980541611),(1070,1071983720075436198),(1071,1121523864993988761),(1072,1139547611231568050),(1073,851266649557827642),(1074,38690238436163496750579744),(1075,963850593868234838),(1076,3481935),(1077,707150362641645626),(1078,981864992377716826),(1079,1134987379708313724),(1080,864771402066083904),(1081,837749804301860922),(1082,12953518240),(1083,3440768),(1084,465561775549407417097021457150760245018658),(1085,16980123808),(1086,8781690611216795689130),(1087,777500098112332844367042019387),(1088,1139516821147566234),(1089,3383639),(1090,2547999),(1091,819735405792378934),(1092,130853696299147),(1093,139101174358176),(1094,9150548936445525671993),(1095,1040432131183337622),(1096,4722758340022389440534),(1097,3416445),(1098,1121496924475826326),(1099,14315123807345938333762),(1100,1139547611231617208),(1101,106115422945458),(1102,1139516821147631770),(1103,8781708627814328426662),(1104,122060220686486),(1105,70374583222327),(1106,1085473625686343855),(1107,1139547611231699122),(1108,1094504467595583658),(1109,1071983717189550255),(1110,3383631),(1111,1292563883072307222),(1112,9187528005075795230806),(1113,65893910491366068329742475),(1114,1071983717189542058),(1115,1134992872366907451),(1116,576496490458251296),(1117,562985690770702365),(1118,8929206021953145167936),(1119,130857387450534),(1120,13208413754460270542886),(1121,9150670558927857172656),(1122,1035930179346415643),(1123,16644964481),(1124,842274297670213779),(1125,1085498366644265136),(1126,576524531696156754),(1127,130853629116465),(1128,130854434504879),(1129,131406874820783),(1130,3689646080907303731218),(1131,13872528070710057934904),(1132,4722659249284238802973),(1133,9150639008432972570679),(1134,1085498367650693201),(1135,1139544311555875029),(1136,1693419988129865753),(1137,1071985919098314891),(1138,8892402629995381784720),(1139,9335137999664885547178),(1140,16980476021),(1141,96723400198198908129050656),(1142,9187550532427432255689),(1143,13651108582383788974135),(1144,136355885498585),(1145,842273746773524627),(1146,16980082805),(1147,130857789939882),(1148,130854568714410),(1149,15973458095),(1150,139104194756783),(1151,1139547061408858324),(1152,11585073225236054728730),(1153,16980082797),(1154,4722929468561154261034),(1155,1085498366039531625),(1156,1085498367650955313),(1157,122060489121946),(1158,4722911480551326548000),(1159,108208048433055081740124230),(1160,139104597057723),(1161,9150449786876590481433),(1162,1094495120404332698),(1163,111225898334040836727767088),(1164,3449191),(1165,7084252354570109820987),(1166,999917328870465671),(1167,1071953480082743435),(1168,1504264404861640778),(1169,96718788498638895130738720),(1170,8634112159971199967296),(1171,972895730300797011),(1172,73148203422957272563351750),(1173,1914089222441615402),(1174,8486326530506415587462),(1175,684627416971264024),(1176,152227352245898735853438927594917670208271500755955756136309334088),(1177,30225580726326077035970594),(1178,7121163874714264961163),(1179,9150454358654328242328),(1180,1094477526070509718),(1181,1094477526070542490),(1182,106115422830746),(1183,986391685037965469),(1184,16980475965),(1185,1540294300586926102),(1186,16913006721),(1187,193522637021216),(1188,8781695141208057766023),(1189,8966117539351138853014),(1190,999917328870744214),(1191,901329760961728956335557017674),(1192,3514711),(1193,1288077324331466777),(1194,1094498968359362743),(1195,576529479901274168),(1196,1099011915513651410),(1197,8634076146023964180674),(1198,2072820),(1199,4722929468560952786973),(1200,2629760),(1201,8191322758108935299207),(1202,13356005721448725102666),(1203,9187564047074940551344),(1204,1540294300586926150),(1205,869298094524833945),(1206,576522881959002192),(1207,1085498367919587517),(1208,132507124957392),(1209,73449401725068866288173190),(1210,873794546454118534),(1211,8523269556600267137170),(1212,1085497816552898754),(1213,72846562326914918312853680),(1214,1288061931168702486),(1215,2580608),(1216,16980467869),(1217,1099011914909311159),(1218,13577380161132188983369),(1219,16980476097),(1220,576510784042172438),(1221,576493191252230170),(1222,614085362801592058547415859383),(1223,16980517057),(1224,999917878962176135),(1225,8929066404872709161106),(1226,70370891874326),(1227,950360688727310483),(1228,193522637348896),(1229,1950091627960025114),(1230,168779464327186),(1231,202317723697256),(1232,130857656139978),(1233,869298093987963025),(1234,69521425955105635693035714),(1235,1139516820946157725),(1236,96718788498638895130804256),(1237,139104597016753),(1238,138554908754137),(1239,1085498367919390891),(1240,576493741612089370),(1241,16175161566),(1242,1288077325875019802),(1243,70376865202232),(1244,1612413472376422503),(1245,2515308503280075497729613917339700),(1246,1121523865061171353),(1247,13208413754460270772294),(1248,15772475614),(1249,873796744135131270),(1250,16980582643),(1251,71939646596776410226426050),(1252,74962256325246109491986630),(1253,614091710584599346372348018886),(1254,138550679355421),(1255,74962293209729256948105416),(1256,1085473625417711761),(1257,1396163716999209010),(1258,9187559539076259971256),(1259,138550680191030),(1260,116560246309013),(1261,133605831123122),(1262,16175128798),(1263,100957481266341228285886534),(1264,139104597409949),(1265,846779545692643467),(1266,7674768884197953249416),(1267,9187573055923462799573),(1268,247614305093047990156351782930),(1269,106114684551325),(1270,1085498367919390909),(1271,851283146124779574),(1272,15089909585234358575138),(1273,576496490189815840),(1274,4888650045273050192507201143636000),(1275,846779546028163211),(1276,9150404751430072582169),(1277,136905372786896),(1278,139104060186811),(1279,4722848418062922203168),(1280,4722929468561154310192),(1281,130853696299051),(1282,122060488786003),(1283,12618572865936971489302),(1284,63475173277808086433841299),(1285,106115489857593),(1286,576496490458316832),(1287,1085498367852282032),(1288,8892402627248079315142),(1289,999917878962077719),(1290,999919528229183635),(1291,2434149150677748508063339809095720),(1292,277330306866276256178634031138),(1293,188023401275474),(1294,94909458282657221672656922),(1295,15053106169081097683010),(1296,132504104665248),(1297,20771479616325677961960456857401491490),(1298,106115422879904),(1299,20771641885508748347590385332159676450),(1300,1842008535437951003),(1301,96718788498669681859010592),(1302,96718788228419618550841369),(1303,986391685037899933),(1304,133605831155925),(1305,1085498363825438865),(1306,4722929468561154244640),(1307,4722884429266144387094),(1308,1121523865061171383),(1309,869298094457725081),(1310,7822266251954263097484),(1311,999917328870326343),(1312,1085494518957662409),(1313,931039717589282765553613455432),(1314,1094503917571219669),(1315,1666456664482406450),(1316,16980476061),(1317,981904030141407378),(1318,1085473625686147217),(1319,1085498367919333575),(1320,72846562344937014410477767),(1321,15973343398),(1322,1085498363825406097),(1323,1643868843061608482),(1324,8781708649257623699594),(1325,1071985919098699963),(1326,8892402627796627103889),(1327,9334894762398818926739),(1328,13577380167729594302541),(1329,12765723409792058523667),(1330,122060488785995),(1331,1094504467595583690),(1332,797207507151323168),(1333,8634076146023561117834),(1334,599233709365912283565304414402),(1335,1094477526137757862),(1336,9335137998015349522633),(1337,3506241),(1338,3911160132179350323234),(1339,235853834747936),(1340,1121502422705299632),(1341,16980082865),(1342,936852638154358929),(1343,8781695141208057626798),(1344,8929061901822569136274),(1345,2072753),(1346,601707171482019217629267410998),(1347,103366643761299),(1348,9187564044324886380738),(1349,1121515618656944322),(1350,87971467575444),(1351,8590860320),(1352,8590860353),(1353,130857789948079),(1354,9150670558927857172655),(1355,8966135548799832473746),(1356,8486502191235264069766),(1357,69521425968616430548181126),(1358,96218677297201),(1359,1094498968963571890),(1360,73450582456316567458594962),(1361,73146911988719982226849931),(1362,132502963740842),(1363,1040432681274695830),(1364,64684099083895969310842941),(1365,71939609680754869359984774),(1366,8523364152535621886146),(1367,1878064824006098994),(1368,11437499272096421175334),(1369,445884953096634386),(1370,132504104689848),(1371,1049460773398061206),(1372,11585118260682304167978),(1373,8634058074443668545626),(1374,114852675792886373922201660),(1375,13651113095330943262770),(1376,1099011915513610422),(1377,9335174031210683580598),(1378,1071985919098724522),(1379,131957033582809),(1380,188022327492663),(1381,1958123),(1382,138550679658550),(1383,138553096323126),(1384,138553901924454),(1385,1925342),(1386,1080966175620202523),(1387,132506923581610),(1388,297269464129617938),(1389,819751900950118534),(1390,8818597629956588142786),(1391,14966825135),(1392,1071957328373563527),(1393,824256600088977543),(1394,1135043461848514738),(1395,1085464278964977830),(1396,132502963740838),(1397,1071959527396819098),(1398,1116998273120755879),(1399,71939609680763666593792134),(1400,1035945574924869696),(1401,1139543759182545066),(1402,16980082859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441957,get4 s2441957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e454ac4c31529 0x2be6259849495ef 0x2baa57dc4c702e6 0x15742964aeb82de) (w 0xfd41fb870a8a5b 0x2bfe469850695fb 0x2a62580c3f70de5 0xc3419f4b038992)) (q (w 0x2c1e1be8a98960b 0x2962584c1490435 0x13142264a59898e 0x1bf420287c6889b) (w 0x105c3a84afd95fa 0x29660be8a589617 0x126a335c4c70cd5 0x5340d24b0d82fa))) (q (q (w 0x159400a81a4961f 0x2c4610c82151386 0x644589c4c711a1 0x23e647c8262962b) (w 0x108c56bc17315ad 0x2b1c2a44b1783ba 0xb344ea4b198a8e 0x275658c8531072a)) (q (w 0xd6a58dc0e507d5 0x27ca1acc3590596 0xb6c32a435b8af6 0x2c7e22984d6963b) (w 0xcfa590c0230181 0xa9a30dc39f0c36 0x13042724b23850e 0xc40764b2588ce)))) (q (q (q (w 0x2ca61f283e9164f 0x139c27584c108e5 0x2cb61a982d09657 0x25b2597c0e707d1) (w 0x203a4b6c56b093e 0xfa2598c30105ea 0x82c2a54b33881a 0x3d259ac46b10ba)) (q (w 0x8f41574b378062 0x15b42b987f09673 0x15ec11289f29677 0x20ac3514125824a) (w 0x1cc0f3482b882e 0x13845524b3d8a02 0x1392270c2fd08e2 0x1f9259fc1b31526))) (q (q (w 0x132445a4b41861a 0x2d0e33984d4916b 0x159a5a2c0710769 0xbdc4d24b478992) (w 0xa4415349a58766 0x1ac0f34b49835e 0x6725a5c219042a 0x131c2b34b4d82d2)) (q (w 0x2d460b981a2969f 0x12c25a9c17f0345 0xb5450b4115822a 0xaa2258c4290566) (w 0x109250bc241050a 0xb0446944258582 0x1b615f806c91a7 0x13ba3f9c40d0fe5))))) (q (q (q (q (w 0x130434544ef897e 0x2d5608f86b28d17 0x155a50bc129142d 0x15bc4914b578a52) (w 0x245e2b589169247 0x1872584c09f1611 0x15a4515461d877e 0x2ace09d8ab29457)) (q (w 0x2d4a581c5651605 0x15ec2ee4b53898e 0x212e003884a96b3 0x175a4adc0f312b5) (w 0x15dc20e45d7885a 0xda615f8368883b 0x2b7256cc13715b1 0xb6c2584add898e))) (q (q (w 0x20be2b8882e8963 0x288a4abc56912ad 0x10a45134a238856 0x1e8621487a0944f) (w 0x29b23c8c5730f21 0x231c4124a6d81e6 0x27d62ba89f496b7 0x124c24a80330631)) (q (w 0x26162bb89848633 0x2a8a530c56b14c1 0x13144e54aa38012 0x28d62b78a349397) (w 0x9f2482c56f1209 0x464385427d8ae2 0x2a060a48a8096bb 0x3b6001800501d9)))) (q (q (q (w 0xb925afc1870339 0xb96407841f1292 0x10d24a4c4530ea9 0x91c1534b61882e) (w 0x2d96261856696c7 0x2d9e005800d10e1 0x1f725b4c1410349 0xb9c1dc4b6b85b6)) (q (w 0x130c0a588c296db 0x2dc60a58b1896df 0x25d25b9c0710a15 0x8624bacb6703ba) (w 0xd2c4ff4b6796e2 0x112442e847493ff 0x16bc2f2823688eb 0x2dc647d82aa8bcb))) (q (q (w 0x2dd63ee84530fe1 0x118a5bbc03d0099 0x119c2a344638cae 0x1f6422987ec8caf) (w 0x1f5422987e296f3 0x2df60d7877c96f7 0xf72577caef089d 0xc342414b7f861a)) (q (w 0x2e0e0b788569703 0x1d25c2c305004d 0x1a4132407586ba 0x2e2604d8216970f) (w 0x13d25c5c4b90ab9 0x14b41af44f586c6 0x62c1314b8d8972 0x6741058262971f)))))) (q (q (q (q (q (w 0x6bc141816f1723 0xabe0d782ae9727 0x2e563f5850f0fcd 0x1d5a2f9c5b30be5) (w 0x114c29d4b978a1e 0x2e6e1bc85049733 0x16225cec3791321 0x39c1f54b9f819a)) (q (w 0x2e8e2868b9a9743 0x99a519c4c31465 0x208c24c4ba58512 0x76c1314823892e) (w 0x2ea60348268974f 0x76c5378015042d 0x2eb6247860a9757 0x6920d3c16f034d))) (q (q (w 0xbec2a54baf8292 0x76c2984bb185fa 0x2ece263849a8a63 0xfba5dac1910929) (w 0x97415343ef8612 0x151c4d6854a976f 0x8ac0448660935b 0x2ee60e682048cc3)) (q (w 0xce01780331229 0x1bf248ac16f150d 0x14942a34bbb819e 0x2efe20b87bc977b) (w 0x2eea5e0c35105a1 0x130453f4bbb81b2 0x2f0e143826294ff 0x29fa473c4bf11cd)))) (q (q (q (w 0x55c0d24a7f88ce 0x23c04286da978b 0x2f262b98824978f 0x1d2a5e5c0d10de5) (w 0x2f1e5e386d1010e 0x2f36206837907d1 0x2f3e17982fb0fe5 0x2be25e8c56b0d45)) (q (w 0x6340cf417782ee 0x177611285dc95f3 0x4fa5e9c16d04a9 0x2f56216815b03e2) (w 0x2f5e04a8099001d 0x28025ecc0cf1361 0x89c4f94a018ade 0xafc16486a097b7))) (q (q (w 0x20b429d4bdd8582 0x2f7e1fe8604905b 0x12025f0c23516b1 0x123c3424be382d2) (w 0x17dc208892297cb 0x175a48bc673122e 0xa8420083fd03e2 0x287a5f3c49f0aaa)) (q (w 0x9e42478a1f8802 0x19cc349898517ce 0x9e624f881d0bee 0x2f960f88be50a3d) (w 0x19d4449855507fa 0xc5c24d467589aa 0x2f7e2008bde97d3 0x2f4a5f5c4ed1695))))) (q (q (q (q (w 0x162a2f4c5e9039a 0x23e25f6c2290442 0x37c43348f982f6 0x135c29b855497df) (w 0x7744cb850a97e3 0x2fd6332847e97e7 0xa145fbc4050df5 0x2fee2c58a1e97f3)) (q (w 0x207431f8a2b128e 0x28325fec81d0bee 0x24125ffc11f111a 0x1c5c3d687890396) (w 0x2fd45e841cb843e 0x266c2b14c01893e 0xa8411181ca9337 0x9c42b7881d0bee))) (q (q (w 0x5a43bb874b023e 0x47c50641cb8ec2 0x30163d084349807 0x15bc603c2711805) (w 0x302e3bb888d1813 0xfd424b83110f55 0x30363c585bf095a 0x6cc24b832909cd)) (q (w 0x149c23682d1095e 0x1b6c60685490a96 0x1e2c604821d044a 0x15bc5484497898e) (w 0x302c3d884970f66 0x68a24bc7770e96 0x28065008c0b8352 0x22c2c385c90bd1)))) (q (q (q (w 0x210a2ecc5d91772 0x17dc15089b10212 0x1c5c3c485d90bd3 0x7343bb82710ade) (w 0x2f4a2ecc74b0f6a 0x158c2c985b10b8e 0x9c42b787170f5a 0x1ddc2ec8223043e)) (q (w 0x125c3a587b5039a 0x28d413c83a8892f 0x1c5c3d68789023e 0x88c10f87af0ade) (w 0x1ddc3a58c09044e 0x6e435c427989da 0x16c623384c909d2 0x16c62d883411029))) (q (q (w 0x16c43d9834b1029 0x171e2648a008b63 0x223453986470b61 0x125c3bb82790b8e) (w 0x1454311836a84f3 0x36427b84fb0b66 0x5e44d8867b01aa 0x17a224bc2710ade)) (q (w 0x9c42b785b1903a 0x1d2c3da81cd0eee 0x125c06a8ab28b8f 0x15bc38b87ad1362) (w 0x88c10f81cd04e2 0x72c13c87b50b8e 0x72e3b087770e96 0xe0213cc50d1579))))))) (q (q (q (q (q (q (w 0x302a24bc50b13b6 0x50410445c782d2 0x1ecc13c87b08bb3 0x1e2c26184c715fe) (w 0x17a609489ea84f3 0x5e444982790acd 0x15ac5b287b284f3 0x6d435c427984f2)) (q (w 0x1ae409589ea9403 0x33c37d8aff9402 0x2872604c1cb0ec2 0x3024500897f92fe) (w 0x72c13c85650ada 0x115c5fd42798ec2 0x287624f841d130a 0x9dc37d8aff0395))) (q (q (w 0x17a213cc2790ec2 0x5040ce45e9835e 0x5a45e3820915ff 0x164c37d82550bd2) (w 0x26c42b180cf090a 0x1d2c3da81cd0ada 0x210a5fdc7611402 0x2804153821d0ada)) (q (w 0x9dc37d85e9178e 0x1ed40e68bfb04d6 0x72c13c87610e96 0x1bec2f486da84f3) (w 0x15f2500c119023a 0x6d44d14bfb81aa 0xab410e88429347 0x1ae43a581b50256)))) (q (q (q (w 0x1bec2f48bc70ada 0x72c13c81c3080a 0x9e614a87b88397 0x72c3dc829514f5) (w 0x9e60e582789813 0x30360e58b8b0f71 0x13243d784531059 0x14943db818b0346)) (q (w 0x156c3d9855d0a1a 0x149444681cb0f72 0x15e40e587b90ab6 0x2eb22bcc7770f66) (w 0x30342bc482d869a 0x1ee213ccc0904f2 0x25fa2bcc1cb1506 0x1bec137857b019e))) (q (q (w 0x229c5ff4a838eee 0x9bc2bd8a8311a6 0x72c3dc87770df6 0x9e62bc876104f2) (w 0x1ddc541c57b1171 0xe2c2914bad8352 0x16ee2dd85848a47 0x2eb41358a7b0f71)) (q (w 0x2ffe14a855a975b 0x87c06a8ab309ed 0x16c44d8867b0446 0x1ed40e6877702f2) (w 0x2ffc2bd850d0e96 0x1d840e587b90eee 0x364501898a9567 0x159c26487ae9813))))) (q (q (q (q (w 0x12341f24c0d882e 0x1ec42638c090f56 0x1594549448d981a 0x13dc27c835d091a) (w 0x14342ae81790cf6 0x1d2c3da81cd0ab6 0x72c3dc857b04d6 0x2eb455987610eee)) (q (w 0x2f62246c2790396 0x9bc3a587b5039a 0x123437d857b0eee 0x9e63b082790eee) (w 0x1d2c3b0888d0b61 0x2ffa246c1c30eee 0x1ee4559848d0a4a 0x1bea246c1cb04f2))) (q (q (w 0x9e40e1848d17b2 0x12363bb857b0ec2 0x1942d8c1970209 0x13fc59e8a9700de) (w 0x1bec0f1855b0aba 0x9e4246826b04de 0x1ddc0e587b90ec2 0x156a13cc777023e)) (q (w 0x7344d8448d8a4a 0x2cf60d489f29567 0x1ee414985e916c5 0x1d825b1c2790396) (w 0x1edc2b984c312fe 0x2eb61358761019e 0x2eb43d9834b1791 0x28045b186fb0f6e)))) (q (q (q (w 0x1ae2500c2790af2 0xaac1238b63825a 0x15e45008279054e 0x28062b88b988af3) (w 0x9e40e582910f71 0x1ed45e38a36975b 0xa9c246821d0482 0x1d840d7874b175a)) (q (w 0x15e44c787b30aee 0x72e13c81cb0f72 0x13042a5839512f5 0x1e2c3d988b10cae) (w 0x72c39842798f5e 0x10e417684648397 0x22c2be4465886a 0x13dc29184fa8af3))) (q (q (w 0x22c620f8ac28a47 0x13da290c38d0a41 0x193c09f84190a26 0x28de03981e092f7) (w 0x2b0e25584bf09cd 0x112e22684250895 0x1ee2226ca290221 0x2eb62bd8761180e)) (q (w 0x2ff25ecc57b1805 0x1eb43c4857b023e 0x2ff63db82330e2e 0x2eb248bc81d122d) (w 0x17ea5fec7b917fa 0x1a622fdc34b14ee 0x19d422a8be714ee 0x127c2fd82a11246)))))) (q (q (q (q (q (w 0x1ebc3d987b10696 0x159c5a384c3098e 0x15ec38b87ad0f12 0x14d43b087b904e2) (w 0x17ee08f84ed17fa 0xb5c309c61313bd 0x129625286090cd2 0x147c16b86130cfd)) (q (w 0x12942aa81f10bae 0x22b4449840107fa 0xd04209863f0c82 0x1eb43c48477141e) (w 0xf542b284ed0a6a 0x2eb410e84cd04f2 0x17ec4b089230352 0x47c3dc857b04e2))) (q (q (w 0x25e2252cbfd0ec2 0x25e22ebc5490a4e 0x13a423685d71462 0x15222ebc78b09ce) (w 0xd4416885271462 0x17d42eb8bb10d72 0x133413c842f094a 0x6a410e85650f16)) (q (w 0x2ff42fd89611246 0x1d8408f87b90af6 0x15945a844a5975a 0x258449181a90baf) (w 0x47c3dc857b0bf6 0x143443246098ec2 0x127c33a84510a8e 0x1ecc1a586090f62)))) (q (q (q (w 0x8744b08923094a 0x1eb42fd840f175a 0x1ee4138857b0e2e 0x13b45fe85350ec2) (w 0x12ec54444a5823e 0x2cb22a3c4e709d2 0x18262a385fb86a2 0x29a2252c4a50e61)) (q (w 0x1d843dc82710af6 0x19062bd89608c27 0xc3c16b8347067d 0x2f4a16bc6170c16) (w 0x113404082170386 0x10041fe82d70b96 0x20ec2c9861f01b2 0x9e42b1884112fe))) (q (q (w 0x184c32082a1043a 0x1c5c3d6878908ee 0x1d843dc82710af6 0x13340e5873117fa) (w 0x11365ef865c861f 0x20ac21a846505da 0x21dc48c8b69082e 0x248c10e816104f2)) (q (w 0x1ec430986410542 0x15ec3d68789061e 0x14d43b087b904e2 0x1cc425287b517fa) (w 0x28d43dc4279899a 0x22ac3d7430f8ec2 0x123c0e48bd28c27 0x10041fe82d70b96))))) (q (q (q (q (w 0x25fc434859301b2 0x1eb43c48bd10ac6 0x1ed4138857b0e2e 0x184c0d484770e62) (w 0x1d843dc830f0352 0x1ecc0e58731094a 0x6c45bb42d784f2 0x1d842bd8916861f)) (q (w 0x1ecc3dc82d70f62 0x105c60045cb84f2 0x52c0b487af0c27 0x172c0d481a50346) (w 0x9e43d982d70f62 0x1ed43dc81cb0e62 0x155213cc777094a 0x19cc3498a1d0a2e))) (q (q (w 0x1ebc3d8849f103a 0x130c26484c70f66 0x15ec38b87ad0f12 0x9e439887b504e2) (w 0x1ddc25287b90ec2 0x2bda13cc777023e 0x1ecc0e581b31156 0x150c4ae42d784f2)) (q (w 0x12960d984b909ca 0x33c10b80811035 0xa5443386fb162e 0xd04588855d0292) (w 0x6cc4558ac316a6 0x1d843c589b30956 0x172e25281cb0af6 0xe02320c1b30f65)))) (q (q (q (w 0x28c40ee88cb06d2 0x149428388990a0a 0x10d425c862e86d3 0x105c43b81411232) (w 0x17d41b487b51696 0x1ec40e588ab0f5e 0x12942bd85cb0c82 0x9e43bb82d70f66)) (q (w 0xb5e22989b684f3 0x2a3a1b4c09310cd 0xd2c42643818af6 0x1dda252c57b103a) (w 0x9e639882790702 0x172e44c8ac71779 0x10da317c57b1679 0x295c25446418282))) (q (q (w 0xc8e19184a88ceb 0xd4e234835309d1 0x120a33fc26b1715 0x9e234cc1790cc6) (w 0x1eca13cc777023e 0x1ddc13c84c30702 0x9e63bb811f0e62 0x41a1c0c8fb020d)) (q (w 0x19e413c4761807a 0x219611386f0909b 0x1f120ebc99d03ad 0x99a449c7f107ea) (w 0x5ec4f1489982de 0x245e1fa86ba915b 0x23424b0c4050de1 0x101438449798362)))))))) (q (q (q (q (q (q (q (w 0x168c06e497f8fe2 0x6c40d140dd8b06 0xacc15b83a48b07 0x5040d2801c8b47) (w 0x1740eb499d8352 0x22bc4da41d78272 0xfd43a648af811e 0x9fe2f9827e93c7)) (q (w 0x87c2c245f383d6 0x2876575801c941f 0x295e0ca818d1649 0x29a616a83471121) (w 0x92304c1bf0c11 0xd2c3614305860a 0x2a260d7801c94ef 0x27e641889f90da1))) (q (q (w 0x20c641889130da9 0x139a489c3890c6d 0xa2c5c74ac78972 0x25441ec83a09623) (w 0x2e2a58bc841132a 0x49c57e4b2d8516 0x245e48b86c8967b 0x1faa5c7c39713b1)) (q (w 0x1f025d6c70504f6 0x2bf25d8c70501a2 0x15f43344bbd881a 0x2f9e17383b697a7) (w 0x2ff620183ff0c15 0x26c25ffcb1106ad 0xa545c54c038386 0x10b42148538980f)))) (q (q (q (w 0x1eac047874c9813 0x303e255855c981b 0x304616082bb088d 0x2dda609c1bf1585) (w 0x5d45d24b77837e 0x5d60ba8266982b 0x38c5f74c178516 0x306601e810297df)) (q (w 0x306e001800501dd 0x287a60ec185008d 0x3643a14c1f86de 0x308e01180489843) (w 0x2cda60cc2951831 0x211a59bc33500c6 0x1ec07f484780de 0x30560718c14984b))) (q (q (w 0x1552048c5990121 0x24c24b459983e2 0x14c42a44c27842e 0x2cde59b81028a63) (w 0x1572614c34b09b5 0xb6c21c4b119622 0x219643287089857 0x2362616c07b0185)) (q (w 0xd1c41248d98246 0x23662bd88d8985f 0x1c7c3e6879b104d 0x1f941fa87be9863) (w 0xf5e2b283d69867 0x28de2828a370a0d 0x125261ac191008d 0x15940bb4c37832a))))) (q (q (q (q (w 0x30e618483ec82ef 0x180261dc35d07d9 0x46437a436186c2 0x12e44b7835e987b) (w 0x464379435f8aca 0x30fe1fa877092df 0x1f7a5fbcbf70f71 0x217a620c7e5131e)) (q (w 0x2e643b74c438482 0x1aaa5ccc7670ed6 0x4b41554c458232 0xebc1d380c2988f) (w 0x15dc2b687ea9893 0x274609689d09897 0x3a626c11912f9 0x1a7610b869d0126))) (q (q (w 0x1b52627c2830bfd 0x2c5a628c11f023a 0x6ec3544b17810e 0x4643654c53823a) (w 0xb6c3eb4c55823a 0x2bf42068bf698af 0x1fac202870498b3 0x317609582ac98b7)) (q (w 0x1aa200fc01f014d 0x48438240a7823a 0x18ac5034c5f8dca 0x281e0438877132a) (w 0x4ac5264c61823a 0x173e14985ce98c7 0xc94405838d07a1 0x21dc229882f069e)))) (q (q (q (w 0xb3c4ad4c659792 0xc4c4ad4c678a66 0x28c43504c6987ca 0x2136095884c98d7) (w 0xa3c153818f0209 0x111622283ba98db 0x31be3b880d90f8d 0x19e2638c5f515c9)) (q (w 0xb3c1e94c738256 0x104c1a58c5a98eb 0x1fac4ab87e698ef 0xbd41e94c798fd2) (w 0x1d8a63dc3b50776 0x6444fe4b019602 0x20742a78b4293fb 0x2d0e1a58453105e))) (q (q (w 0x179263ec1bb14f1 0x1a2440b89b70a36 0x2c7a63fc81d08a6 0x1b2436086c3093e) (w 0x1f7c5ca8abe9903 0x143c55e4c838fce 0x1f5c3ee87d90faa 0x25f440386fc957b)) (q (w 0x207431f8c76990b 0x1b2420286aa98ef 0x3226287882e990f 0x11c02682ff004d) (w 0x1a3416b867085ff 0x10345ce4c8b8c92 0x2f5609a8bd4973b 0xd4a426c84d04f1)))))) (q (q (q (q (q (w 0x15945d743538982 0xb9626282e4975f 0x22aa5c3c06b170d 0x15c458f48ab8992) (w 0x32362b281a4963f 0x118a629cc5318a1 0x10ac05244638852 0x19d62158674814b)) (q (w 0xf42499c1391265 0x15cc4a343d19812 0x2f6e2ba8bda928f 0x1f5a33bc56b0ced) (w 0x29aa641c7e91906 0x29ae1f48383059e 0x13aa647c4170c91 0x77459344eb88a2))) (q (q (w 0x2c9e28583e907ca 0x1412648c08712f9 0x163c58f4c93857e 0x26dc4ab8b74992b) (w 0x32661ae8b2e992f 0x1e22517c285145d 0x61415545a38b46 0x1c0406987bc9937)) (q (w 0x327e0ec800e993b 0x32860a584c908e9 0x2de64db8c9716f1 0x325e3728c910e09) (w 0x6dc2618a931185 0x6bc4f54ca3803a 0x329e2638494994b 0x2b925bccb7918f1)))) (q (q (q (w 0x4ac3804c7991a6 0x1c02654c4050d7e 0x1ebc3b386e11922 0x1ecc64b876a8f5f) (w 0x1dbc6488708992f 0x31da648c7b70dd2 0x281c3544c778226 0x31dc09589170d72)) (q (w 0x31843e04a078226 0x1fac3d986e507ea 0x31de65487dc98c3 0x281c094812d190d) (w 0x32a60d788aa940f 0x3182655c1af0559 0x2df44f54c61951e 0xa5c655821d05ae))) (q (q (w 0x32b663986c696fb 0x281c00e8c5516fa 0x31cc3614b7d98c2 0x31845be8c5f195f) (w 0x2df411d8caa96fb 0x281e00e8a071952 0x281e50389dd1946 0x7230cc6190429)) (q (w 0x2e4c00e4b7d855e 0x28fc21b4b7d96fa 0x79c0a0821100e6 0xa3c3814a3f9696) (w 0x25b24bec76912fa 0x50421b897d0676 0x28fc10b82150102 0x24642b1883b08a6))))) (q (q (q (q (w 0x504602497d90ee 0x72446682150712 0x155425084170386 0x2e543ef8c830ed6) (w 0x25f43f3871f0f36 0x1a4c33d8919157a 0x9ac40e817910ee 0x246451f86188943)) (q (w 0x1f745ba841710ee 0x18663f787eb0fca 0x10d422b8455104d 0x14541908b4b0282) (w 0x20a433285550a2e 0x2f4424f84170d26 0x1fa43ed87e3103a 0x1fb439187a30fa2))) (q (q (w 0x44c13586190942 0x281c5be82ad054e 0x8745bc44a19512 0x145c41344a18942) (w 0x9dc2aa8321071a 0x145465687088a2b 0x1e8c391845708aa 0x1a4c20b849f0fa2)) (q (w 0x14565e88665103a 0x14544b683370865 0x105c414866508fa 0x1dbc3f18bd1093e) (w 0x1fb43f887e90fb6 0x245a19bcb7d0942 0x2e6c57e84a18256 0xa9c13585550a1a)))) (q (q (q (w 0x127c58f81a9055a 0x1f4c6324515940e 0x13b40d782ad0226 0x114c43b89190fee) (w 0x1c0c09586c08c33 0x14540d782ad080a 0x19cc349801d0c32 0x145619b85f5103a)) (q (w 0x2e6c30cc3f50f79 0xa9c13585550a1a 0x127c40e86931512 0x281c28a87dd0faa) (w 0x1ef228ac3370bea 0x9dc1fd85551746 0x25f620287ea8fdb 0xab462d812b0d85))) (q (q (w 0xb5a28ac5151512 0x27aa28ac515043a 0x1a4c3f6870118ee 0x1d9c3ea849f103a) (w 0x17d450385150fba 0x1456544833716fa 0x1fb65cd837918cd 0x1fac3f683fb0f81)) (q (w 0x27ac657870493d7 0xcdc2fa8a070a2a 0xfd43f687c48a2b 0xcdc28a87f1140e) (w 0xa9a19bcad30bea 0x1fb61478515835e 0x95a4f5c37907c9 0x2d1c00e4a07819e))))))) (q (q (q (q (q (q (w 0x7219bc337147f 0xcde19b8abd96ca 0x2c8c2ae818b1721 0xcdc00e828713fa) (w 0x745a4833693fb 0x324416b87ae963f 0xb5c35f47af992e 0x1ebc09586c70d86)) (q (w 0x8ec42085910226 0x8ee4fe8b1f043a 0x7411d888b066d 0x1ebe1fb87c48477) (w 0x1e8258fc113151d 0x26dc41088d70a26 0x1a241928b49043a 0x1f5c3f3881d104a))) (q (q (w 0x2c7c38f879b0fd2 0x2c8e0898337003a 0x2c9a363c12b0d8d 0x29dc095883f06f2) (w 0x44c5918b1f104a 0x8ec5a785f513fa 0xcdc00e888b003a 0x27f60a08a528477)) (q (w 0x8ec58fcaf70039 0xa442ff423b866e 0x8ee51f823a866f 0x1dac3b38c890ed9) (w 0x32243c14a3f8ee2 0x2c8e3be87810f0e 0x1bac3708c890dcd 0x2de459182350dca)))) (q (q (q (w 0x2c9e0ed8c788dcf 0x6060ed818118e1 0x2f82265c3170995 0x1fac3b586e504e2) (w 0x8ec3734b4b8f02 0x3ac0718afc8dcf 0x2c9c00e41818302 0x2d2a373c6e70ace)) (q (w 0x314440e85f7151e 0x23ca373c6e70476 0x2c8a479c09302aa 0x159a5a5c23b1522) (w 0x1f0407183eb0996 0x1fac20283f50e0a 0x1b9c4798b4b0ce2 0x1f0464c88cc8997))) (q (q (w 0x10141fa84170e0a 0x1f9c5a787d70fbe 0x132c5a587eb172a 0x6045ee800e8997) (w 0x132c2b38b2711e6 0xe8c13c41818dce 0x1552265c0810136 0x9c451a850f09a2)) (q (w 0x209a3ecc7dd0fb2 0x1fdc3fd882f071a 0xd3c60487d908a6 0x2464119822f069a) (w 0x2de45e486890d26 0x28fc08f881d10ee 0x1f6611d81811646 0x10041fe87a10a71))))) (q (q (q (q (w 0x20745bc8689045e 0x2e543eb879b0e3e 0x1f6411d8b230fd6 0x127c0b08c948fb3) (w 0x1dfc63f82d717a2 0x1dec389877d0f0e 0x7e400e8b4f1522 0x23ce11d86e70146)) (q (w 0x29dc09380370099 0x1f040d487350ce2 0xfd451a83410e0a 0x1dac08f8bc9080a) (w 0x8ec47987810fd6 0x6063ec81810dce 0x1e1c373c3f50ef1 0x187c1a58b048fb3))) (q (q (w 0xfd43e048f39082 0xa2c5d34a3f8fd6 0x327c1324a9182f6 0xda604d83689647) (w 0x30625a5c28b1645 0x5fc5f44b7d824e 0xfdc3bc4b93898e 0x8d44104b9b8dea)) (q (w 0x2f8609380fc9747 0x22f25f4c11f1879 0x9f245ec3a1023e 0x14141a684150642) (w 0xb641ae838b07a2 0x114c04084cb0742 0x9f6276850d1812 0x141402b8a4b1859)))) (q (q (q (w 0x2fa460c8b5480af 0x47c3be434d8226 0x132e08f887087a3 0x2a3c0c0823b0699) (w 0x292e0718be8869b 0x1534040827d1179 0x2074344867318a2 0x5e4331884112a2)) (q (w 0x114c43b89190fee 0x85a13ec279105e 0x15a3fbc00903ce 0x9f43fb82191372) (w 0xb5c417821d0a1a 0x2fa462880090226 0x15e43b891908a6 0x9f63bf8b7f0ef1))) (q (q (w 0xeec5d9835d023e 0x10dc21a82d3082a 0x26c10e82190282 0x246402b82d718a2) (w 0x114c42088770c6a 0x292c5f480e507a2 0x15e0658031005e 0x1a41e8883305ad)) (q (w 0xd3402b84cb00de 0x2a3c00e81810476 0x1624617860a80af 0x1e844db434d811a) (w 0x20742fb8235145a 0x1b945be86c28fef 0x1e6c38f83f10fee 0x20ce3e083f3107e)))))) (q (q (q (q (q (w 0x8ec3c08c170ed6 0x225c02c857c917b 0x9bc62683ff1362 0x1e6c38f870515aa) (w 0x1dac42085910f9a 0x1b940938c229373 0xe341688821046a 0x26e407b8637070e)) (q (w 0xb41898a77128e 0x2f241a0832507d6 0x18fc00587cd0f36 0x305c45e83d5103a) (w 0x1f5c11d87810a9a 0x345a58180805b 0x1eca45ec0570ce2 0xfa41ae837b1436))) (q (q (w 0x1e0442089511066 0x22f43b586710476 0x15c3eb8181005a 0x38c075883e805b) (w 0x1320c0c02d00ae 0x1b9436181270362 0x2f241f883410fee 0x1e041f9879b0e3e)) (q (w 0x1f04078876b0476 0x16446a47f78052 0x2f644d8822f0466 0x1fdc072870504de) (w 0x740c0876b132a 0x1e6c38f823b0f02 0x32c02b87d70f9a 0x3a441f4181805a)))) (q (q (q (w 0xd343d947f781be 0x26543e6879b0e3e 0xfc454c87c107e6 0x1a403880cb0f82) (w 0x15c01681810ce2 0x8bc11988d4869b 0x384382826f17b2 0x14c3fb876b069a)) (q (w 0x8ec3c081810ce2 0x15c3e6879b0e3e 0x15c3c0811f005a 0x2a3c3f4402d8476) (w 0x16641504057805a 0xd360ee83da8303 0xb43c2811f00ad 0xe3c5b6402d8476))) (q (q (w 0x13ea02bc385059a 0x3021edc1390276 0x15c54c45998262 0x1fde55e802c80af) (w 0x23aa257c4af1529 0x2c8a419c81d0bee 0x1cc4cb48bd93ee 0xbd417c80c491d7)) (q (w 0x21b41fa886e932f 0x1a1c202886e9373 0x24b6261892c93ef 0x2dca489c2b71225) (w 0x47c3bb4a2d80de 0x2c8e18983ea9497 0x2d2e07280e10995 0x2f025b6c4171701))))) (q (q (q (q (w 0xac612804d0046 0x6e40058a33006e 0xd861b383608057 0x22225b9c17b04d1) (w 0xdf42854b7d835e 0x27454d4bc183ba 0xafc15d83b29537 0xb3c19585f0980b)) (q (w 0xbde17b82e68be3 0x308e16382bb1391 0x30b6167837712b5 0x2ab63f98c051559) (w 0x2a5a2dbc4670b6d 0x30be16082bf001a 0x165261ec06700f9 0x12ac18c4c5f940a))) (q (q (w 0x20c6418874498c3 0x319e2b885690fd5 0x15a62b4856b0fd1 0x1dfa63bc1170d55) (w 0x47c3bc4c79823e 0x324602c85d098ff 0x200a64ac1b90039 0x2f9a2eec5dd010a)) (q (w 0x782401c00500d6 0xcf44df4be786fa 0x326611f8b88992f 0x141a651c1af0349) (w 0x319c3f84be797ce 0x32b61a587c098cf 0x212a657c30d12c9 0x171c12c484b85c2)))) (q (q (q (w 0xd4e0dc83528b8f 0x32c603c80950181 0x32ce2bb857b0f01 0x1e0265ac1230e09) (w 0x15a46334845908a 0x32de068811498cf 0x139a4b9c8ad12e5 0x32ee0c28cb98316)) (q (w 0x1d6a65ec0df001d 0x5342274cbf823e 0x25ca660c4c905c6 0x3a4b9c8ad197a) (w 0x302c1524cbd82f6 0x330e2b289789817 0x72662c1af11a1 0x33260948cc7994a))) (q (q (w 0x1594665c1a30039 0xf4e1e983b6999b 0x15b43f3898f0fdd 0xb046494ccf8aee) (w 0x6860d0801c9927 0x2f2a668c8fb14f1 0x128a5e5c111100e 0x292669c16f050e)) (q (w 0x5cc2124cd587e2 0x6c4587819f15de 0x15400f419f8992 0x115409f85870b2e) (w 0xa9426d81ef0462 0x17f42d0858f0546 0x206c40a864b0c8a 0x11c200fc34b023e))))))))) (q (q (q (q (q (q (q (q (w 0x20c2c44455956e 0x16862068a9a8b2f 0x2e92322c18d0339 0x17c3004a9b81ce) (w 0x13044b34ab78712 0x162c1b7818092cf 0x12e44f64181943e 0x2a402a811093db)) (q (w 0x19e438340558106 0x1e0c08981190d8a 0xcbc4114679823e 0x41c05c80489047) (w 0x3fc05c8050974b 0xc0c0134051807e 0x15d62ba8832804f 0x68a419c18d0ab9))) (q (q (w 0x25e43594b039606 0x2ea60ec8ba899af 0x15942d5820b11f1 0x85c0a48c9e99b3) (w 0x52c2274c9f8432 0x3376074840e99b7 0x251266fc1b30039 0x215c00e4ce18aba)) (q (w 0x32cc672c18719c7 0x33c4574ce199c2 0x12e46594ce7839a 0x25a24a2c94519c2) (w 0x2f4c2544cb392a2 0x33860e6876a97a7 0x3042674c4c311f5 0x20c2675c4670982)))) (q (q (q (w 0x734104483193f2 0x3016602878a99db 0x12d625a89a50a89 0x15166428bcb0ec5) (w 0x26964a282a11735 0xc6624983290631 0x124e27b867d10ed 0x17725e5c28b0ab5)) (q (w 0xbcc22345dd8236 0x5cc2c149c7938e 0x32162b28ca28b07 0x2cd2651c9510749) (w 0x5bc00e4b358aca 0x2abe557817899df 0x30de2b28173186d 0xe961ee833d0749))) (q (q (w 0x1bea678c021009d 0x44c627884d0232 0x24ae49586a2909b 0x292a394c0210e51) (w 0x28ea426c6b9109a 0x28ee13c81cb051e 0x1ee207dc0fb1869 0x8407d4a4b87ea)) (q (w 0x28ec5f782890ec2 0x1eac2ae8a4a81f7 0x3ec51d828901ce 0x1d864bc801c81f7) (w 0x1e407f4a3b8aca 0x72c144889897df 0x3ee398812701f6 0x178261ac2430a95))))) (q (q (q (q (w 0x19da2b5c49f0ad6 0x1cc0f245e18696 0x33d60968c4e99e7 0x207431f884d1331) (w 0x17a45e34cf7928a 0x1ee40b78bc299f3 0x70c67c86fb080a 0x1d2c0e58203040e)) (q (w 0x21dc2c68cf70e62 0x33e410e82ae99f3 0x15dc67b81cb0e62 0x1ee45b1888a99ef) (w 0x2f1c2f486fb080a 0x1cc44268577132a 0x72c39888990196 0xa1c5fc87b89133))) (q (q (w 0x2fda44cc1cb1132 0x1b6c35c80fb0516 0x72c13582a1044a 0x17dc3bb874b109a) (w 0x128a5b1c899128a 0x12340e5873102de 0x1edc446890c97f3 0x22643bb8945109a)) (q (w 0x33e61a78412911b 0x22365b18bf91119 0x4940d58cf90301 0x127c35c80fb0db6) (w 0x1eb444687b917ee 0x1d2c42687890e2e 0x17dc44c8777128a 0x251440e86930c7e)))) (q (q (q (w 0x19ac3d840fb9132 0x1cc467b814101f6 0x59450c40fb8396 0x60626188d0824b) (w 0x6cc07d87b30396 0x68a07dc0fb0f66 0x2a920e5c4c309ba 0x7ec23244dd836e)) (q (w 0x1ae630f884088cb 0x1cc238bc22b1041 0xc3449540fb81f6 0x1d4c1b18b7e8e63) (w 0x1ae4329474b8e9a 0xd241a2860a8ca7 0x223616d86a4868b 0x2a40b181f311a9))) (q (q (w 0x15605582a500aa 0x2ae2b284c90059 0x1eca0b1c1170df1 0xd741b189ab1606) (w 0x19f427b84fb0a1a 0x25143ef8877082e 0xc45a48bb30f82 0x82c3f3842301d6)) (q (w 0x98c5d386710386 0x22f40a587d7150e 0xa2c0b781490f3a 0x85c10e895e83e7) (w 0x7cc3f5825f022e 0x1c141418781128a 0x275464148998512 0xa8410e82170386)))))) (q (q (q (q (q (w 0x21dc2b1867d0bfa 0x108c6538cb504d6 0x25143c088991276 0xa0c0ca81870512) (w 0x22f244cc1f30296 0x22f644c81490f3a 0x38c3e083fb0e09 0x1fac037867101d6)) (q (w 0xfee0f98149117a 0x24ae4a2823d18cd 0x257e06f80e30ce1 0x6c43c08c771175) (w 0x1c145c881a9035e 0xfec10b48bb82de 0x22640f987eb1176 0x7ce0a488bd12be))) (q (q (w 0x2a7414f43fb8432 0x8ea44cc781128a 0x20742fb8899047a 0x2be42b2826b043a) (w 0x2514143892a9133 0x231c11d48999132 0x189c0f981af191a 0x19f4641462783e6)) (q (w 0x69a45dca7b10ee 0x22ec0ce48bd83e6 0x19f4641816f0516 0x22f426484c710ee) (w 0x25140e181f31272 0x2a744f948bb8c4e 0x189c3c089450236 0x5bc11f86e5043a)))) (q (q (q (w 0x86c0f983fb1176 0x154150411b83e6 0x5bc44c826280ab 0x7ce08d820f041a) (w 0x45c4ca420f842a 0x226c1fdc9450f02 0x83c0a4895f0e0a 0x7cc04082690196)) (q (w 0x6bc1fd420f8236 0x32c4568705033a 0x17d44aa43fb84ce 0x5f4537814b00da) (w 0x22343eb406d82f6 0x189e08d80810992 0x2eac0368ba90ce1 0x2bba036c1f30236))) (q (q (w 0x22343eb814b002e 0x10941cd811b0102 0x19c200bc62700da 0x1eca036c09d013e) (w 0x5e08d806d002e 0x5f45d48ae10ce1 0x5a036c11b098e 0xaba00bc06d128a)) (q (w 0x5e200bc01703e6 0x5ec322406d928a 0xfea313c01703e7 0x46c040862702f6) (w 0x5ec10743fb802e 0xfec08d8211002e 0x25a460683a2802f 0x1dbc113875a8237))))) (q (q (q (q (w 0x1e1408b8708841f 0x1f0406c876a87f7 0x2cec4c788c68c4f 0x12e44614645928a) (w 0x226e0e6898a9133 0x9c42aa838d0a3d 0x4fa28fc81d0d26 0x24cc2c3825704da)) (q (w 0x158c2c989950116 0x161245dc297128a 0x43c2bc825704da 0x210c5fd8a0e917b) (w 0x164c49988bd132a 0x22f614b89450ac6 0x20742fb82a50446 0xa82495c297128a))) (q (q (w 0x5640b08203049a 0x27924d5c297128a 0x2144c449e58652 0x28660938b20941f) (w 0x12a06fc0df01f9 0x14c207ecb8509c2 0x26b423882cd0602 0x6cc573430183b6)) (q (w 0x14c62638b0c89c3 0x16e2249c4170925 0x159452989ad83b2 0x323c3474a6f8422) (w 0x1a62543cb4f0992 0xa9c4368945061a 0x97413081991216 0x24ba0ccc00f02d2)))) (q (q (q (w 0x21c44468369003e 0x18f430a8081128a 0x6740d482af0c72 0x130c32486710332) (w 0x1a3c2b38a870992 0x84410689ad0cd6 0x29bc0ec81db0c9a 0x66626485b8803f)) (q (w 0x7c5d7818515c1 0x47437041d98aca 0x31440dd82ac86d3 0x72053c113014e) (w 0x18c403641d983b2 0x18ac50283a08c9b 0x2a3c00b466b90ee 0x29c00e85670986))) (q (q (w 0x7c04b820d128a 0x2edc0ce401f83b2 0x84400f801d035e 0x5c39d401f841a) (w 0x29e1948822802f 0x7c00e817b09c1 0x2afc3df41d98422 0x21c655f87029047)) (q (w 0x7ce10881f3003d 0x6740f98a7b0601 0x5ec1068211116a 0xe1200fc1d9003e) (w 0x7c00e41d98722 0x2bbc1d8844e803f 0x7642a441f38aca 0x11c5aa41d98e6e))))))) (q (q (q (q (q (q (w 0xe417f420d8226 0x5ec42b42ff8006 0x52c4ea4301803a 0x740ed85ab19b2) (w 0x5f465343018602 0x24be1418b108723 0x15944c381af1525 0x1c243638ca4930f)) (q (w 0x1b1e4c387f1080a 0x52c105817318e1 0x6bc2b28c850346 0x26b45b78b78935b) (w 0xa9c0a5818b043a 0x26b647d8c850346 0x29be0d7856519a1 0x261c3638b3b1359))) (q (q (w 0x261e0d7856514de 0x26b60408c03042d 0x72537c9870039 0xf1c1214a7b8362) (w 0x182429389e70cae 0x132452949e78982 0xbb426a4a878296 0x32c07f4a9385d6)) (q (w 0x2a961488c7c953b 0x8ea55fc23d1691 0x26b44ca4ae19676 0x7e00f8218935b) (w 0x3c30882bf12a9 0x1df4249878295f3 0x2172249c9450efe 0x13a2581c4c9029a)))) (q (q (q (w 0xd841cf4b0d8372 0x7c10a4b118676 0x12c010812e803f 0x11142fa4215809a) (w 0x24fa222ca9f06f2 0x31dc359493f851a 0x2d8e66789449643 0x14124f5c40d13d5)) (q (w 0x13044964b6f8a4a 0x168600285a0925b 0x2c3a2b7c56f1351 0x15dc4cc49a98992) (w 0x2c3e2b987f69333 0xe42425c2cb1095 0x130c0554b15962a 0x271e60889c68157))) (q (q (w 0x29d23fbc9450fed 0x1cc4014a75826e 0x49621481249007 0x2c5a4f3cceb13cd) (w 0xadc55b4b17823a 0x1460938050956f 0xd8208dc39b0235 0x15dc5a14361856e)) (q (w 0x15ee2bd890c9687 0x2f4a015c1270055 0x15cc640490d826e 0x2c3e29a8b0e96f3) (w 0x318216bc57105ad 0x15dc5474b85897e 0x16de67585b6951f 0xaa556c40d1559))))) (q (q (q (q (w 0xf145ce402b81ca 0x2ea618487f49723 0x3225b9c0eb16e5 0x10a421a40c98262) (w 0x2ebe0938c1c9757 0x2bda5d9c1291935 0x1cfc5378ae113ba 0x8ec363873e95c3)) (q (w 0x8ea363cae1118e 0x8ee53786c70ae6 0x2caa363c18b1185 0x2d4400e44bb8976) (w 0x29be0d78b709187 0x2b861ee80cb0205 0x15dc11d8aa50d85 0x2ce411d4aa59896))) (q (q (w 0x7455f823a9657 0x6bc5af8a78957f 0x2fca53cc23b003a 0x1fb44fb823b047a) (w 0x52455f823b047a 0x261c5a385f514f2 0x261c5a389d5003a 0x8ec11e8abf003a)) (q (w 0x1fb600e8987169e 0x261e5528a771049 0x261c00e81b51655 0xf344f588b293ef) (w 0x9c02582fb0ffa 0x66c01c80fd1472 0x2c644ea8b7d0a4e 0x1fb44fb8003157e)))) (q (q (q (w 0x6d4156812d0256 0x9e4c3823b047a 0x6d401381710339 0x9e00e89870fda) (w 0x8f4013811310e9 0x32a400e40278476 0x33a44524027804e 0x9c11d823d003a)) (q (w 0xe61fa8762804f 0x32e40d140fd8ee2 0x12b418c89ae8337 0x2143a6423b958a) (w 0x23843ac423d8dba 0x1d3217dc7f10dd6 0xfd436e87c511c2 0xedc00c81a68633))) (q (q (w 0x55c2d543cd8132 0x159400e83cd001e 0xc6417d43cd9006 0xbee59d881d0d12) (w 0x1b3c1648a97079a 0x10341b985050a1a 0xb344ed880311be 0x2e8c3bc43199462)) (q (w 0x2e8c3c343cd8dba 0x224c1e683f50dd6 0x6452943cd9676 0x7404d83b705ce) (w 0x159418c8027079a 0x14343678a31059a 0x237c20683730a0a 0x6940d984748633)))))) (q (q (q (q (q (w 0x7436785650296 0x2cf401243cd8632 0x294c57680c50186 0x33041e68a9700d6) (w 0x28c41668565003a 0x14141cb86cf13b6 0xc6446f840d06e6 0x143436782fa879b)) (q (w 0x10341b982fb8a0a 0x41a3f6c3cd11be 0xa607a80f10052 0x52c0f98249154d) (w 0xf343f6801d1982 0xbea078c3190d9e 0x3c401388df081a 0x4b453741f386e6))) (q (q (w 0x742f48afc8493 0x237c20680f103e6 0x218c1138bd881e3 0xfdc385897304d6) (w 0x92c1fa87f10eb2 0x214466b41f383b6 0x16ac0d18141035e 0x12140bd81c30aca)) (q (w 0x7cc3e2874d0ac6 0x2cec1648cc1109e 0x76c18c840d0d9e 0x3c646f89db01e2) (w 0x314462a8285126d 0x3c400e41f38226 0x213c60a8afc81e3 0x1572164c40d17ba)))) (q (q (q (w 0xbee0b7828b11ee 0x140416f8739076d 0xc662b2895d05a2 0x1b7437188f30dc9) (w 0x1d344ff8754879b 0x25ca367c7170ea6 0x1f141fb8709051a 0x14341e6801d0d9e)) (q (w 0x272416983ad0a0a 0x159446383190596 0x77c0ed80a1081a 0x7cc0788177165a) (w 0xf4a0bbc2c903b6 0x5dc16382bf0576 0x77c0ed80a101e2 0x7ce2a083b682ef))) (q (q (w 0xafc15d8c111926 0x7cc28242c98aca 0xe9c280854883e7 0x2aac662824303e6) (w 0x76c0508565088e 0x2dbc57e424383be 0x213c60a8243075a 0x103405081770592)) (q (w 0x16620bbc1df03b6 0x2e3c4bc8243804a 0x26f442783b1182a 0x23b400e8c11088e) (w 0x322164c3c50aca 0x30544bc8b8f004a 0x26e400e82af0aca 0x14145b782c90a86))))) (q (q (q (q (w 0x159447681df081a 0x90a064c177078a 0x331460a897913b2 0x32415f83af109e) (w 0x3c42b288ed078a 0x1a82064c177003a 0x4c45768c4905f6 0x16ac4bc8cc513b2)) (q (w 0x740788565182a 0x2f7459689c88487 0x90c42782c70576 0x32606481770aca) (w 0x3260648cc10039 0x10342b28761122d 0x245a064c0c917fe 0x90e0d181778362))) (q (q (w 0x25dc00780031556 0x150c10b88a71982 0x113c22383af0a0e 0x142c15f837d075a) (w 0xabe00e8565081a 0x2dfa164c88f0039 0x14e43e242fb81b2 0x33544cf43cd85f6)) (q (w 0xf343cb87bf0fbe 0x21dc40581790c62 0x183a1e6c81d0ce6 0x14ec1a582dd17da) (w 0x1dbc3a1876b061a 0x1d8c38887650ed2 0x21dc30f880b079a 0xba423488c71082)))) (q (q (q (w 0x269216ec451085e 0x2fa40988c491062 0xa442fe85fb048a 0x15742b1826b13da) (w 0x1fe425e864500fe 0xe6c16e82d11392 0xeb42b284470a9a 0xb2420682bf06ba)) (q (w 0xf5c2ae407f875e 0xabc572807f0966 0x142c283837d0a1a 0x7203fc0c901e2) (w 0xdf40f0844f0296 0x1594064807f075a 0x84461183188263 0x159425c84bd08ea))) (q (q (w 0x63443e801c848b 0x1494122855d030e 0xec410c42458aca 0x1594224844f0a86) (w 0xeac21f854a855f 0xb240f984468593 0x159415782110416 0x91429941f38a0a)) (q (w 0x141403f80f103e6 0x6340d041f38262 0xb4425e855d030e 0x3c42b28c2f10ba) (w 0x5420d0c0c903e6 0xb4425b855d11f6 0x12f447e420b9482 0x68410581510632)))))))) (q (q (q (q (q (q (q (w 0x141407885650a4a 0x2a5c0358005185e 0x1fc064813103e6 0x10447d810480d7) (w 0x544206856515fa 0x6862b28a5282a3 0xb440a8820b803a 0x19403586a111da)) (q (w 0x30bc54b8005145a 0x32403f813103e6 0x2ed2035c0f10aca 0x742eb8565030a) (w 0xdf40ef850a80ff 0x4c618388388193 0xec09980f51519 0xebc285403b807a))) (q (q (w 0x159412141518422 0x1034649800f02e2 0x82c00e81491782 0x140417b83b683bf) (w 0x8fc64c83c510be 0x740a481df0a66 0x82c0a8806b01e2 0x4140b880f482a3)) (q (w 0xec0d888fb0346 0x9c01d83810266 0x2ef42068565003a 0x2f04078815100fa) (w 0x1f60a4801c8077 0x552099cc15001e 0x4cc0778c1b11f2 0x76c4aa87a5057e)))) (q (q (q (w 0x15945e0820b0076 0x1f6201dc06b081a 0x14042a4821d13e6 0x25142068a8b076e) (w 0xe9c183413396aa 0xb4409986a108de 0x6441318359066a 0x25e45c181a9031e)) (q (w 0x23ec66288d102de 0xd6409841338aca 0x5460c781910362 0x4c41ac8baf15f9) (w 0x5440d1818b0312 0x63e2b28b3e82ab 0x2bf20aac1551869 0x4c41ac815518e6))) (q (q (w 0x5440d1818b0312 0x4c62068565031e 0x6240a8c04b122d 0x11c417e85650346) (w 0x1454b83a70262 0x540998a370a66 0x642068003063a 0x54c0ab80070022)) (q (w 0x3c4035807f0076 0x77e206891682ab 0xec0a981550362 0xd04412415580d6) (w 0x6cc304854716aa 0x150c28a8155128a 0x2a5c29983a70262 0xc7447d8133146e))))) (q (q (q (q (w 0x1c00a80110032 0x54c0ab8003000a 0x1fc03580f10aca 0x46105803b081a) (w 0x332a00acb410f8d 0x662b2818d030e 0xee089810317d1 0x644035c18b1999)) (q (w 0x4403fc0190aba 0x1f1450786e88023 0x202c5cc88210eae 0x1e12078c8c710ee) (w 0x83c3a14131823e 0x1e0411387e88267 0x8ec5c241538eaa 0x7ce54787e882ab))) (q (q (w 0x10342b2817711a1 0x7400884ff1796 0x10345ff8afc8417 0x2e0c00e420f8416) (w 0xa2467782628423 0x245a105c20b041e 0x10345de828f1346 0x44c663420f803a)) (q (w 0xb7c05983b68477 0xa9c1688247017a 0x64427e85290bea 0x156c24684b3097a) (w 0x83c148887b0aba 0x2ce00882c1004e 0x18c081891f0c21 0x26a457e8127007a)))) (q (q (q (w 0x2f60bb85f5122e 0x1f14107c2270add 0x1fc2b280bc8487 0x23ec2068011003a) (w 0x245a03fc01d0aca 0x6c40c8818d0aba 0x103400e807f0bae 0x1efc41a857e80ff)) (q (w 0x8945ac83f50bee 0xfd436e40bd84e2 0x91405e89e2848b 0x199a05ec0390dce) (w 0x1bac5c080850d36 0x1f1c3ac87710fca 0x68c21e8169017a 0x2cc20a8565034a))) (q (q (w 0x175c2fa820b00fe 0x4420681df0362 0x2cc03f8c51003a 0x143444c80f0817b) (w 0x12cc2ae8557031a 0x271420685650bea 0x14341af878081e3 0x14f42ba899908a2)) (q (w 0x18fc43b880b136e 0x1d5a0efc945103a 0x77c3b787c5141e 0x17dc4d541df928a) (w 0x21dc40e86990b1a 0xc345ed80d91176 0x1b3436b86d30dd2 0x1b7c36a86dd0da2)))))) (q (q (q (q (q (w 0x3c420f81df0dc6 0x25146288831082a 0x1fc05e8011138a 0x1fe206820b0166) (w 0x682059c3f50dd5 0x17d205ec01d0296 0x1fc00e80bd0bae 0x103400e81770022)) (q (w 0x5de0d88b5281e3 0x17d407884b311f9 0x159403f801d017a 0x9ec3b840118022) (w 0x40203fc8b70de6 0x7343f740298052 0x3c612c825b04e2 0x26f20d0c08f0ea1))) (q (q (w 0x9c07d41df8b7e 0xd2c3c0420b84f2 0x9661e283b4848b 0x142a13cc34b0ed5) (w 0xfa44e180690c22 0xde44c88317076a 0x190213dc01113d6 0xb6c0d042af88a2)) (q (w 0x287a164c3a1073e 0x95216ec413068e 0x1e406f42df94ea 0x576010815c81bf) (w 0xba616d8417137d 0x1d8c06880d90de5 0x171c15142fd9776 0x164c2fe811704de)))) (q (q (q (w 0x23c35842a38ac6 0x207c4804307932a 0x16342d385eb1772 0xa4c49b43198b52) (w 0x8943bc431d804e 0x19407f43598dba 0x1d321afc1e700de 0x33c151437d9842)) (q (w 0x25142b287090ede 0x1eba151c0270f0a 0x1d5c4da820b081a 0x1c243b780cf0546) (w 0x4458342a38e7e 0xfdc35d4381800a 0x56c21a43a78d56 0xcbc4b343ab82ce))) (q (q (w 0x107c51643ad964a 0xdcc1df83b4875f 0x105c3b343b18022 0x2c2c3a943cd8ed2) (w 0x1d54417875687a7 0x32c07d86bf115e 0x8740e181e104ce 0x291459882d087af)) (q (w 0x111e06c83dc887f 0x1eec3e784f50f59 0xe82224c42d084e 0x14540446f92a2) (w 0x1bac637895288e3 0x125c03887a488eb 0x310224bc1db12aa 0x138225bc9450ada))))) (q (q (q (q (w 0x2642270c14902de 0x18144bd44f598d6 0x141e04b847089fb 0x25ea28ac6af0aa9) (w 0x145424f8a2703d2 0x59c22e8a1f17be 0x1bb437f882f0a72 0x1a241fe850f0dee)) (q (w 0x21dc33e881d0d26 0x255c38445158ae2 0x159a28ac7090a2a 0x5a412d45418022) (w 0x14945f38b6e84b7 0x152604288068a8f 0x15c61bc80111651 0x241a2bfc4c919b5))) (q (q (w 0x6bc58945998682 0x175e0c588568b8f 0x4dc09d8b810e39 0x147e342851e8c1f) (w 0x11fc482848f09e2 0x2f44332849f1572 0x9c42b585630b26 0x147e247851e89e3)) (q (w 0x15bc4d881090409 0x12142fe821f038a 0x209a0e2c2710ac6 0x135c111832505de) (w 0x2f442c786910cee 0x15ac1c685630bfa 0xcfa2c7c49f04e2 0x161a23dc61f08f6)))) (q (q (q (w 0xbb423d84fb00be 0x1f443d187230c16 0x15a40bc867b1082 0x9c42b5838d099a) (w 0x105c231405f8ede 0x134c02f82c30642 0x147c2478bd10cca 0x1dbc2668569093e)) (q (w 0x1f440d58723027e 0x17c1a2896c80bf 0x123c28f81cd1202 0x1e8c391858f09e2) (w 0x15a42b185930fa2 0x9c42b5838d099a 0x7143b787e3093e 0x17e3b784cd0ad2))) (q (q (w 0x71609b813b08fd 0xb0e26784d10f21 0x17b2176c28518c5 0x9ac505434581ce) (w 0x13461a3860a88f7 0x134e1f9882507e2 0x13c6420863514c5 0x295228fc2db0745)) (q (w 0x2d8c4cd45698986 0x2d8c138899a8b1f 0x1c1c4d186c48c83 0x1e0c2c7826b04ee) (w 0x266a13bc73d0c82 0x2d8c13b87ef0cfe 0xd9404683a484ef 0x9dc54787e686cb))))))) (q (q (q (q (q (q (w 0x1cf40b4816f0eda 0xe960d886c484ef 0x9de13b873d199a 0x1f9a2c7c679021e) (w 0x106c34c46418696 0x19441d182db067a 0x33343f081691452 0x21dc315858f1186)) (q (w 0x1ed45b1879f0e42 0x1db406c87c3081a 0x9dc39e856511a2 0x9de39e83a50cf2) (w 0xcf64fd8467138d 0xdbc2b581f11419 0xe5c2d841f1891e 0x2d8c33c882486df))) (q (q (w 0x1cf45b28640872f 0x2c3a13bc39704ee 0x6941cbc1490296 0x28341278842874b) (w 0x106e14b8945132a 0x1caa2c7cb270acd 0x22aa320c027150e 0x34c37a46518366)) (q (w 0x94e18482528ccf 0x21fa33cca6512c9 0x19fe13b850d06f2 0x72348c50f0ad5) (w 0x1ae4582469b8986 0x1abe20b8cae8d57 0x2aba26ec4dd0039 0x143c0e68ab307b2)))) (q (q (q (w 0x1ae6208833e87b3 0x1b161f883f3112d 0x1b92367ca9f04ed 0x9ea373c577131e) (w 0x1b9c37546f3887e 0x140448846e78ada 0x141428683d68a03 0x12341238cf50a02)) (q (w 0x234c0b7891504c6 0xa9c01384c90986 0x331414382ab0226 0xaf42984247835e) (w 0x5bc57943d78582 0x1d52123c027048e 0x91c00e45018aee 0x14c62bb87c0848f))) (q (q (w 0x12da2b9c5730825 0x123425144b78aee 0x9c62588c7050e 0x15b43ee46f7928a) (w 0x1b9e37389448e0f 0x2514013856d0eb1 0x15b62b687708e43 0x9da395cae504ed)) (q (w 0x15dc3b547398a16 0x1d8649982548e7b 0x21406c83190a91 0x15dc3ce4319928a) (w 0x9cc0e482568a93 0x1db61ae846e8aef 0x231a3c1c86104ed 0x2a244a247919716))))) (q (q (q (q (w 0xc64669873c8f3f 0x263c280801d09da 0x9da18cc945004e 0x1b9c18c848d891a) (w 0x44c3c882a70482 0xa9e4a2879f0556 0xc6600e816f0ded 0x68c27c835d15b9)) (q (w 0x7345dc85db0cf6 0x9dc28684bd0316 0x1cf44e2855b0aba 0x90437380850632) (w 0x14c40d78b49043a 0x9c15385010a92 0x25143c8898f003a 0x1c22153c9450522))) (q (q (w 0x28dc13b4319819e 0x14c60a08b4c8a03 0xa9c62584dd1289 0x15261538c4a89bb) (w 0x150c0b78027146d 0x61c45284c309ca 0x6dc0c58b250bea 0x5cc3228549128a)) (q (w 0x2d822a1c4dd003a 0x2ee42ef882913fa 0x5cc25b816f0ada 0x130c2728451043a) (w 0x6dc0c58b250e0e 0x229412086e7010a 0x251400e84dd030e 0xa9e15386450e42)))) (q (q (q (w 0x1524153854304ed 0x26d425bc5ad054f 0x150e153856289bb 0x7ca2a4c57d0d89) (w 0xa241fd456390ae 0x99c14182670ac6 0x158e399827687f7 0x1e021c0c38104ed)) (q (w 0x15b63c3877f0d22 0x1e044228cb51171 0x26da2d6c2a70ed6 0x11741a484db053a) (w 0xa76153881d0ce6 0x8bc1198a2317e1 0x182c24782a7053e 0x2e7c5348bfc8693))) (q (q (w 0x1832247c2a7021e 0x1624320862515e2 0x26544da808d0e8a 0x1dec3b98713091e) (w 0x21dc31583ff0eee 0x13b415388410b22 0x4437a8be907ee 0x31446528c54891f)) (q (w 0x159466244db8226 0x176c4bc8b548bb7 0x1b522edc01d0aca 0x8ec62a45df823e) (w 0x22aa373cc510c8b 0xf7c01a46f78362 0x1a746138171123e 0x25d40d140358a16)))))) (q (q (q (q (q (w 0xf401a80270aca 0x8fc41e80110aca 0x17d4013877517d2 0x7408f81b10c82) (w 0xd60138b550dce 0x2d54285c23b1889 0x18a60da86288e0f 0x74390c1b10e0d)) (q (w 0x28dc29386088e67 0x30bc2b289e70bea 0x1dd62b28a028e7b 0x5942188a9308c5) (w 0x104433b896d1146 0x19cc3ba8ab91802 0x127c036881d0bd6 0x1e1c3ad873d0f02))) (q (q (w 0x47c63c87450e26 0x4442685350e66 0x1c1c31480350bb6 0xa9c089801d0dce) (w 0x10461538836806b 0x1f7a218c5150e09 0x125c07d446396f6 0xe644ef45158416)) (q (w 0x210430f85890c2e 0x35c1b245db854e 0x185e0b48ccc86cb 0x87c16f47078352) (w 0x9da16fc161039a 0xde413b47339152 0x79e27681e686f3 0x9da282c50504ed)))) (q (q (q (w 0x107c13b45098a12 0x14be276852e883f 0x109239ec84f04ed 0x13fc13b442589da) (w 0x140e281827689ff 0xa7a152c2a70549 0x13b40f2429f854e 0xe16276838483cb)) (q (w 0x9da209c2a70825 0x14a413b45258a4a 0x14f6153853c8a53 0x14e229fc2a70a7d) (w 0xa9c29d4539854e 0xdce1b982768a77 0xe0a1bbc37704ed 0xdfc13b438389da))) (q (q (w 0x135615384d486ff 0x155226bc2a709ad 0x76c13b4555854e 0x78e27681e283b7) (w 0x9da293c52704ed 0xa9c15041dd83ba 0x108e27684228543 0x235a3bac4ed11e1)) (q (w 0xa9c4484791854e 0x1a8635082768f3f 0x210a058c2a70161 0x24e413b47ad854e) (w 0x178e15385e28f6b 0x228a3e1c2a71035 0x13b447f47cf854e 0x1f9e27689288fc3))))) (q (q (q (w 0x1a5a3f6c80f04ed 0xa9c40e4697854e 0x200e15388208fdf 0x9da407c2a71485) (w 0xa9c43b461d8c3a 0x5e615381789037 0x1a8a40ec2a71081 0xa9c4c546a3854e)) (q (w 0x20864ed8276903f 0x2652413cb5704ed 0x299c13b4835854e 0x1fce3f98276906f) (w 0x9da41cc4ed14d9 0x13b440941ff83fe 0x21064e582769027 0x9da421ca3104ed))) (q (w 0x2a8413b47358e6a 0x215e5608276909f 0x9da412c2a71049 0x13b45514805900a) (w 0x2186542827690bb 0x296c4ed0a59 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(8,16309280983),(10,1135035763588563019),(11,131953946189936),(12,1827005),(14,174),(15,1121499123901980838),(19,1581239),(20,65893393982526506971332754),(21,72845861093901949281116299),(22,74962256289212361784475776),(25,1094495120404078731),(26,9298280543063197343777),(28,119859250700346),(29,864794492884058145),(40,537328848756432790100636803217),(42,3568508561318233504757197521050798358194757654),(43,599232500440088165882096926854),(47,614088988508747883508341940279),(49,846764701413171340),(53,15906627760),(54,3408064),(58,6567734527056520831059),(62,12282290311),(63,1135009371148263485),(72,14462634693044667080722),(82,4575283480919106191426),(83,1090000316467355818),(85,9150661521487938240640),(88,43985431740448),(89,138548666392600),(90,55919313131750608245760140),(94,15503974583),(100,1094498968694907027),(109,8191327264457341984921),(110,27203266172774358056132626),(111,56826413324833400894414988),(118,102265051635847),(120,777502515926371432365142917146),(121,14899962051),(125,14362787926),(126,138553096355898),(138,1288059731944095769),(141,12618554831199376433222),(146,33853797224871843798065186),(152,136352327729185),(153,9150449853955188408377),(158,916177787583101432530488442964),(159,1819509228529057826),(162,161631833489447),(163,161635054714919),(168,9298140912229402378376),(169,9150666030035837517881),(170,9335137999664885547226),(174,6493974576208073072775),(177,11806492703664504242205),(181,19998916651),(182,19999309867),(186,103366643630219),(187,129204361502859),(188,416),(192,132503701946543),(199,132506722230447),(204,1076487314333581446),(205,1085498366040080559),(207,8929264580848835149969),(208,1035927976699158551),(211,130854434496678),(226,199018853261347),(229,1085497817961980074),(233,11289668611578937106450),(234,11289920813158069854226),(235,4206154918270511505435),(236,9187568539678109270162),(237,102816619585650),(238,100617327632498),(239,9187523495984113393817),(241,102266796662899),(242,100067571810419),(243,102266595065971),(248,556723222466168892127839933873859724591136),(249,136355548954656),(251,126034796609696959604080660),(255,76473745555581632492617842),(261,14362820694),(262,864787894874734625),(263,96718677800160054364004384),(264,1974459),(266,62871226962404327608647815),(284,74957828291419568188227608),(285,12953296929),(286,981884784526180375),(289,6490985157319089344654892337651744),(290,131954280898624),(291,139102583791803),(292,1071962825931563153),(297,7505387883296789250697935456788507),(300,9187478466036227055766),(301,1414224295198343194),(315,1982578),(316,131953878245434),(317,8966176086146294669506),(318,104580717454782197068726298),(319,307039355139028688265290203164),(334,544997682218278945),(335,1441187618913452080),(336,1441187618913452064),(337,86447346691911527884062752),(338,1441187618644951072),(339,129),(343,1612416770911297606),(353,4464634545524208705568),(354,14794739153262386675778),(356,1540357528612429906),(363,66528037625912),(366,123323420685049545835954208),(367,52174531574135881825911143057186021425),(370,8966176093294126874824),(371,126457260597382),(372,108203325485551235583762519),(374,1085473625619013777),(376,2028448957264014187376591012954146),(379,128108541304966),(381,1558304301049856059),(382,119859250954267),(383,792721505549164683),(384,76171514118675878886400139),(386,128102769434758),(387,6715263431551201050650),(389,9335124487216131956941),(391,936844940499198097),(394,824250001340702771),(396,1116978477548396571),(397,128656552321162),(398,9335169500118231785624),(400,199018786078797),(401,1639378441600868427),(411,139101174235281),(414,9187564047074940698838),(418,986394433817034909),(420,2329668621640077112017333238393589183991879524110379155490),(422,1094498968963309715),(425,1085494517279613073),(427,16980476091),(428,8043645190834743615543),(429,35737886392352),(431,8929061899623143284876),(432,34760307054594133097775138),(434,1558433493666160659),(436,126454038577185),(437,12470404365078758055954),(438,12470512451469814947858),(439,9039972066339973210266),(441,118211795902578),(442,999917329071677587),(443,120410819158130),(444,120410953375858),(446,981886985562406939),(447,120410684416114),(448,1035946121862733938),(449,963886882650996851),(450,981901281160478835),(456,1062978719843836079),(459,999899734335611001),(460,22414991430),(466,8781650078820149354617),(467,14631010448),(468,4132521061064267595810),(469,1612345298024603689),(470,1121528813870227632),(471,1094503917570711699),(472,1094492921246458006),(484,1139547608614240450),(486,8634112156672665083962),(487,136354006220952),(488,126456722931745),(489,8634112154473641828406),(491,129205704024239),(492,316950433453550337362550546487),(493,203417369329699),(496,106115221397657),(503,999919527893614667),(509,9150427329908933083256),(520,62129386946608),(521,23622975520),(524,194620672491619),(525,2398342472750273396758),(526,1657393389933256808),(527,129208120270962),(528,9335174027360312295618),(529,15436898419),(530,15705333875),(536,9150666010240803037212),(543,8966176092743431454914),(546,601709589444483044662576472214),(547,1558295504352788539),(548,1666464917665529957),(549,1089998668676251814),(550,1625868191668961346),(554,8855486620552499224726),(560,13282160193960348811304),(561,9150666053128802877545),(562,59822521210098784730594229708680224808),(567,235851083300886),(568,8929061901823173116039),(570,708177872841491408119566884896),(573,106113609998393),(578,3547447),(581,1139543212648366288),(582,139104932561010),(583,1094497317883707456),(585,73148646198845036336513074),(587,8966135553199758074039),(592,1135026965818122397),(593,1089974476467519658),(594,66528037314592),(595,139104396075234),(596,1639378441600868428),(599,1117025214511497391),(600,36271648796553706417479720),(602,616567892931446430686386995394),(603,287),(605,9150670542433102135472),(613,864771402066083873),(616,15052993570294655975490),(617,15053119679880986378272),(618,1657386792527921232),(619,1657386792527921200),(620,13208413748962376736809),(621,11745296417),(622,47832447057946),(623,8892402630545473134762),(624,1085470326815842439),(629,1085497266528452713),(631,1085496717980950733),(632,576510785048805395),(634,623996742166783320956839018631),(638,33798574714909144209789510966561735517053030563874),(639,134705409581170),(640,1099002566376079474),(641,124808731189362),(642,134155586912370),(643,8929061901823173140615),(644,134154512908402),(645,12953190433),(650,1094498968896454742),(655,188023401275414),(656,1675407238955417652),(657,921139219441970303187357696050),(658,139104933027954),(659,136905641074802),(660,139104664330354),(662,1117027413601517683),(663,136355885252723),(664,96768767647783),(668,206716307144808),(669,1693419988130267192),(670,206716307144760),(671,206716307046456),(672,16309403863),(673,432),(674,10552519497145680920598),(675,76473745663672971351769270),(676,3689758681894849101842),(681,1067475172176052429),(682,1711436585663037500),(689,842266599142613106),(692,132502896558225),(693,563013732679901244),(694,623994323982949520452337795132),(695,11806479192865622130720),(696,8966104026351219736722),(697,193522167316512),(698,1139477230540750880),(699,11585073224685896048666),(700,1751936542622105623),(701,544997681681334304),(702,213859441066002),(703,1040455772025577647),(704,216058464321554),(705,130857655722129),(706,1747451634491129890),(707,222655534088210),(708,224854557343762),(709,1842027226665910306),(710,3449143),(711,76171477315278965736661167),(712,3514655),(713,3547451),(714,13651153631026661179442),(715,1842008533760155671),(716,1085498359395721297),(718,3449113),(719,3514649),(720,1035948325248360595),(721,188030850195478),(722,3383583),(725,1004405532986228875),(726,8855301948774091194416),(727,1769969632627982370),(728,1067456476317171860),(729,1805998429646946338),(730,14499591248083033849922),(731,75264524673637914204905686),(732,95667310641286),(733,1328616869145673762),(735,1121515617918664857),(737,3350823),(738,3186987),(739,129205569806511),(741,9335174031211019157688),(743,1139516820946133137),(744,34458075451054643992657938),(747,16175177903),(748,1396207697397170198),(749,32039854994047398375079954),(750,4722659249834464329753),(751,105563317084184),(752,68727060914224),(753,544983387359035417),(754,247607352773361936419373989912),(756,106114617417881),(757,3416379),(758,869297544366366874),(760,8929291606847599067341),(761,307039355139028687715534389276),(762,15705358563),(765,1085484072456175761),(766,3547457),(767,106115489857681),(768,30226244885683271100547090),(769,3318109),(770,14942313105852063088706),(771,136355885244595),(772,9187564047073665368209),(773,15052993570294320398402),(774,103375628089504463476916294),(775,199027308847139),(776,124804368777350),(777,4612203994514123972650),(778,80273610948643),(779,14966718507),(780,126458467950694),(781,391858252927287366),(782,9335020892325443477618),(783,3514703),(784,3187027),(787,1080983769819512859),(788,9187347839653445312657),(789,3449175),(791,97311141593120),(792,3416411),(794,3514715),(795,307039356209056951327043108892),(796,80273610948675),(797,999917328870719511),(798,80273610948709),(800,15503646784),(802,12953255969),(803,3514721),(804,1035908187906162790),(806,2842816),(808,132506654793903),(809,4722848424660730306640),(810,7302553858654636807934968194465862),(811,1121530463808970936),(816,38690090808156164995727385),(817,3416427),(818,3481963),(819,7084252335878412132379),(821,8191340741716421042198),(824,1080944184179867760),(826,37480832969660159670681634),(827,563012083009585200),(828,896335691905971458300621709410),(829,3416435),(830,3449203),(831,777493448134849667089595596859),(833,1094478076094660755),(835,702641815480746012),(837,1121528814205984976),(838,1116972981198831736),(839,1053922586415644778),(840,4612231017211802509372),(842,1040432681274515591),(843,409875400350056518),(844,576519582752784426),(845,1974511),(846,7158165463548002771082),(847,1121529913046376658),(848,9298276030116244635762),(849,424),(850,70374583222294),(851,74962293218733705947316400),(853,576519582283071558),(855,109412398879118454434881627),(860,183623408468001),(866,1747451637108637762),(867,9150670558927454077099),(871,1017933926738837618),(883,1245217),(887,9335137998014409965762),(889,73450914551755290728562882),(891,127005875363985),(892,96718788228419618752167965),(899,14965678123),(902,136354006221005),(906,10551947485560669921312),(907,576527280541982745),(912,11879702561),(916,7674534665130150518817),(917,1135043460707270770),(919,1085498366040219808),(920,576520133112717354),(921,1062978720179241074),(922,999919524336787570),(923,1089990971155439762),(924,124258908258418),(926,7158178972145177116786),(928,76473745654672369301192909),(933,856725237389530740534217719834),(944,777456570251949644512605061160),(950,235859404840982),(954,136355885293683),(961,1139547609016713330),(968,1693419988063002680),(975,391857152744226838),(976,299613227610234533880162320418),(978,133603213631642),(982,30790016974870),(983,136354072559645),(986,842273746773524594),(993,43982612807702),(999,5839044663),(1004,138553096405056),(1008,1139547061006008435),(1011,67103426741923787801411699),(1014,1058473471284658290),(1015,413),(1017,986407080079966322),(1018,183626025746502),(1019,9150621010532909899910),(1020,16980222109),(1021,196819561537571),(1022,119311240405195),(1023,1094505567107211466),(1024,2629919),(1025,8121122872),(1026,129208120066162),(1027,1288079525166710806),(1028,86447346669393527330840598),(1029,3449209),(1030,3088705),(1031,113652309244507547402813512),(1032,977399330331181209),(1033,1139547061341495411),(1034,23622975553),(1035,1693419988130340967),(1036,1035947773545725979),(1037,420),(1038,428),(1039,32438948806682),(1040,124259109585010),(1041,916146359274931756155043266610),(1042,655392),(1043,139104060350578),(1044,3481959),(1045,4722884455657577693222),(1046,18777373889420711876228171802628988962),(1047,66528239034471),(1048,1116998272919207993),(1049,16980476081),(1050,2147696662),(1051,1062978720179503218),(1052,70730351788230514128289907),(1053,3547423),(1054,828762948495417479),(1055,131956026343536),(1056,74962256311735308865028210),(1057,124259378307186),(1058,8855301932278463569979),(1059,828762947153240211),(1060,108205613165563492789141574),(1061,999917328266371207),(1062,14362001441),(1063,68312389450507019835555954),(1064,11437526296992653131814),(1065,12550815898),(1066,14020088512500382261301),(1067,1099007516862759026),(1068,16175161519),(1069,16980541611),(1070,6899902034917157068915),(1071,1121523864993988761),(1072,559615093345517799776568885302),(1074,9150404801458388541468),(1075,963850593868234838),(1076,3481935),(1077,707150362641645626),(1078,981864992377716826),(1079,1134987379708313724),(1080,916146356987535491015058538524),(1081,837749804301860922),(1082,12953518240),(1084,465561775549407417097021457150760245018658),(1085,16980123808),(1088,1139516821147566234),(1089,3383639),(1090,2547999),(1091,819735405792378934),(1092,130853696299147),(1093,139101174358176),(1094,70375657103382),(1095,1040432131183337622),(1097,138555109884024),(1098,1121496924475826326),(1099,14315123807345938333762),(1101,4722884429266077171738),(1102,1139516821147631770),(1103,8781708627814328426662),(1104,122060220686486),(1107,1139547611231699122),(1109,127005875372207),(1110,846779546028187787),(1112,9335174031210683621558),(1114,127005875364010),(1118,247607957531442168560718463008),(1119,130857387450534),(1120,13208413754460270542886),(1122,1035930179346415643),(1124,842274297670213779),(1125,1085498366644265136),(1126,576524531696156754),(1127,130853629116465),(1128,130854434504879),(1129,16040878255),(1130,3689646080907303731218),(1132,35738087718941),(1133,9150639008432972570679),(1134,1085498367650693201),(1137,1071985919098314891),(1138,8892402629995381784720),(1139,1139543212648317098),(1140,16980476021),(1141,116010826260627),(1142,9187550532427432255689),(1143,13651108582383788974135),(1146,16980082805),(1147,130857789939882),(1149,15973458095),(1152,11585073225236054728730),(1153,16980082797),(1154,562985691509047338),(1156,1085498367650955313),(1157,122060489121946),(1158,37480832969660160610230290),(1159,108208048433055081740124230),(1160,139104597057723),(1161,37480390162237847622975516),(1162,103366643802259),(1163,16913219728),(1164,3449191),(1165,7084252354570109820987),(1166,999917328870465671),(1167,1071953480082743435),(1168,1504264404861640778),(1169,11806479192865622065184),(1170,8634112159971199967296),(1171,972895730300797011),(1173,247607957531442168561255333920),(1174,8892407104456205975686),(1175,139101174456498),(1176,152227352245898735853438927594917670208271500755955756136309334088),(1177,3689646084756601200680),(1178,7121163874714264961163),(1181,1094477526070542490),(1182,106115422830746),(1183,1139531114798792861),(1184,16980475965),(1185,1540294300586926102),(1187,193522167259168),(1188,8855256877040266960950),(1189,8966117539351138853014),(1190,999917328870744214),(1191,901329760961728956335557017674),(1192,3514711),(1193,1288077324331466777),(1195,68727597850680),(1196,1099011915513651410),(1197,1053964373293940940),(1198,2072820),(1199,8855279414832968810608),(1200,100066028134454),(1201,8191322758108935299207),(1202,13356005721448725102666),(1203,1121528813870252208),(1204,1540294300586926150),(1205,869298094524833945),(1207,102265050841121),(1208,132507124957392),(1210,601696894284350887331099623488),(1212,130854434496657),(1214,138554572144669),(1215,138555109376120),(1216,16980467869),(1217,1099011914909311159),(1218,1657386792527913033),(1220,576510784042172438),(1222,614085362801592058547415859383),(1223,16980517057),(1224,999917878962176135),(1225,8929066404872709161106),(1227,7416487435122425118868),(1228,23623245856),(1229,576493741612023834),(1230,15972311079),(1231,202317723697256),(1232,130857656139978),(1233,869298093920854161),(1235,1139516820946157725),(1236,127005405601927),(1237,6491138615640113003696900110884896),(1238,55617339787097661344317466),(1240,576493741612089370),(1241,16175161566),(1242,1288077325875019802),(1243,70376865202232),(1245,2515308503280075497729613917339700),(1246,1121523865061171353),(1247,13208413754460270772294),(1248,15772475614),(1250,16980582643),(1254,138550679355421),(1255,74962293209729256948105416),(1256,1085473625417654417),(1257,1396163716999209010),(1259,138550680191030),(1260,116560246309013),(1262,16175128798),(1264,139104597409949),(1265,119858982264886),(1266,923349534779777160),(1267,75264598474125005643235473),(1268,247614305093047990156351782930),(1269,133605361377482),(1270,1139543212849496253),(1271,851283146124779574),(1272,15089909585234358575138),(1274,596759038729620380975490334752),(1276,1116992773347090489),(1277,136905372786896),(1280,13872496542763753201720),(1281,130853696299051),(1282,122060488786003),(1283,1414163272303001629),(1284,63475173277808086433841299),(1286,576496490458316832),(1288,8892402627248079315142),(1289,999917878962077719),(1290,999919528229183635),(1291,1121502422637977753),(1292,65289410557456870878118033),(1293,188023401275474),(1294,15973441690),(1295,1837537374155374658),(1296,132504104665248),(1298,106115422879904),(1299,2535600816102142132265419658395682),(1300,1842008535437951003),(1301,11806479223652350337056),(1302,133605830647955),(1303,986394433816969373),(1305,132502896590993),(1306,562985691509030944),(1309,14966808721),(1310,7822266251954263097484),(1311,138554573013104),(1312,1085494518957662409),(1315,1666456664482406450),(1316,16980476061),(1317,138552827142230),(1318,1085473625686147217),(1319,1085498367919333575),(1320,72846562344937014410477767),(1321,15973343398),(1322,1085498363825406097),(1323,136905372786877),(1324,8670987648018593210506),(1325,1071985919098699963),(1326,8892402627796627103889),(1327,9334894762398818926739),(1328,1657393389933232205),(1333,599233709365912283561411625098),(1336,9335137998015349522633),(1337,3506241),(1338,477436539572674600),(1339,16107307089),(1341,1450129),(1342,936852638154358929),(1343,9187564043226314096814),(1345,35738154827808),(1347,15503646895),(1348,1581233),(1349,1121515618656944322),(1350,87971467575444),(1351,925728),(1352,9335146978823103701131),(1354,1117025214578606255),(1355,8966135548799832473746),(1356,8486502191235264069766),(1357,120409073991837),(1358,720662261975318555),(1363,1040432681274695830),(1364,64684099083895969310842941),(1365,71939609680754869359984774),(1366,73450766923757856256327884),(1367,576524531696025650),(1368,11437499272096421175334),(1369,4722884429816101527578),(1370,132504104689848),(1371,3689722655297256046619),(1373,8634058074443668545626),(1374,1974494),(1377,1139543212648169648),(1379,1139543212849496240),(1380,188022327492663),(1381,1958123),(1382,138550679658550),(1383,138553096323126),(1384,138553901924454),(1385,1925342),(1386,1080966175620202523),(1387,132506923581615),(1388,36287776382994),(1389,819751900950118534),(1391,14966825135),(1392,856711332602670283501880361034),(1393,824256600088977543),(1395,1085464278964977830),(1396,132502963740838),(1397,130854434496666),(1399,8781690634858845749382),(1401,1139543759182545066),(1402,16980082859),(1403,1139547061341700271),(1404,8965959893568273334406),(1405,139103993348271),(1406,16913219740),(1407,96768768688167),(1408,119859250954298),(1409,1040455772226838663),(1412,968374537145409671),(1414,8892402627796626956433),(1415,1035949972367917177),(1416,6936868840884262511121097659269154),(1418,129207784399023),(1419,70374851797017),(1421,999919527356768395),(1422,7302553858654636807934968194588744),(1423,139104865886438),(1424,105563586428961),(1425,999919527558070411),(1426,1121528814205984944),(1430,16980517051),(1431,999919527893885085),(1433,120410953367706),(1434,616563963369134864528970277043),(1435,4787188471190629277661340588286092),(1441,68727597834343),(1442,8191327264454456033427),(1443,15503966383),(1445,8080538681735304495137),(1446,96768768655403),(1447,15772401839),(1449,129204428857483),(1450,12886081569),(1453,136355548626976),(1454,138548935098401),(1456,13208386729564038815782),(1458,16175055023),(1459,75264635363083714307678358),(1460,130853696299047),(1461,1135033558256771143),(1462,13355960682153648021546),(1463,1139547611231699154),(1465,986391134678147211),(1466,9298276032309361516649),(1467,1085481870144282769),(1468,911200040096166680830109605936),(1472,1630361895557619754),(1473,16174768303),(1475,103366643605651),(1476,968375087236792473),(1477,16980517052),(1478,1139547061408899260),(1480,9187573043827760636039),(1481,1058470171944280203),(1482,9298249016208954138736),(1483,9150404784419448447030),(1485,119859653607488),(1486,1094495120471548039),(1488,999919527357014173),(1490,537328848129171434000406945932),(1491,1094478076094898346),(1492,183632065863750),(1493,1612345298226266150),(1494,9298239962829606625341),(1496,1080983767806246939),(1497,869298093652418713),(1500,11437499272096421175318),(1501,119857236893723),(1503,8486484121854260568154),(1505,1139516821147631786),(1506,8781686107067412504710),(1507,117659959230487),(1508,8120827936),(1510,133605361377434),(1511,1094495120404390089),(1514,222109201014823),(1515,968380582781444234),(1516,4362567736),(1517,544971292731113504),(1518,138555110088899),(1519,1824026575273263170),(1520,56825306493165181198278796),(1521,1630397080600928330),(1522,19940793260981850140194676532354359330),(1524,12886179873),(1525,837770698042949747),(1526,15089981642828732096546),(1527,5903665253401217884300),(1530,1914089222441812010),(1533,1751936542890541083),(1536,563012083009732650),(1538,122060287795286),(1539,16980517021),(1540,206716776947813),(1541,792353562686036554479437283360),(1543,139104396075196),(1545,1139543212648169617),(1546,12550643851),(1547,139100771532939),(1548,1139498677192310929),(1551,309515235623463854381952466978),(1554,7859033637662647066764),(1556,1657395039200673840),(1557,1612345298024849446),(1558,1094503367211442389),(1559,133603750527158),(1560,72539681625894416395173928),(1561,138554170359914),(1563,1058470172212830383),(1564,120410617364555),(1565,120410080493651),(1566,116562393759893),(1567,138550948094010),(1569,1121523864994062489),(1570,10470162465),(1571,869298093987930257),(1574,157234122432534),(1575,106115422748817),(1576,12886147105),(1577,11879514145),(1578,10470228001),(1579,1080990361923018823),(1580,138553431654486),(1581,138554572505200),(1582,869295894964707473),(1583,916142732534537542699544633394),(1586,2596455474971368998528150913171488),(1588,1053964373293940875),(1590,869295893689614484),(1591,1135026965348057115),(1593,12953297041),(1594,1117012018358452376),(1596,128655746220065),(1597,74961592138866218084008086),(1599,119859653066785),(1601,7505115550093248009750285254524978),(1603,16912711824),(1604,563016481593237607),(1605,614090803520885369427733774392),(1606,122607359090854),(1608,34458075451054643992657943),(1610,16174686353),(1611,13208413754460270772299),(1612,1121514516997619865),(1613,106115489947808),(1614,8486484144393913065499),(1615,58639802162356030840946826),(1616,9150666051479267631279),(1617,1932092074401251350),(1621,106115221545120),(1622,131956025802833),(1624,65289927079803932852248712),(1625,1932107468168159302),(1626,1080949679992610849),(1627,1288079524898250777),(1629,132507124760747),(1630,7158178969948368552070),(1631,105565598990369),(1633,122608097288337),(1636,12953297049),(1638,14966718634),(1646,1004420377198420115),(1647,1974449),(1648,8855274888140710928435),(1649,1974442),(1650,1974461),(1651,34759827313132582266470429),(1654,11437499272096353927190),(1655,1532075),(1656,7674638256168789745799),(1657,133055068422323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da415c2a71055 0xa9c46646838d06 0x21de453827690c7 0x9da43ec97504ed) (w 0x2e7413b42e585ca 0x22462768b8c90ff 0x9da44cc4ed1729 0x2e9c13b48a39306)) (q (w 0x229e5ee8276914b 0x9da330c2a70cc1 0xcc13b48a9952e 0x22be15389b08067) (w 0x9da459cbcf04ed 0x172c13b48b7979a 0x22c645882768b97 0x266a45cc2a71811))) (q (q (w 0xa9c58b48bb854e 0x128e27684a29187 0x3192463c2a71565 0x256413b48cd854e) (w 0x237e1538c8a91af 0x26da470c4ed1905 0xa9c01648f1854e 0xd361a68276805b)) (q (w 0x17c2479c2a71311 0x13b402b45f189da 0x23e6548827680af 0x177247eca2d04ed) (w 0x30b413b45dd854e 0x241e4f5827691ff 0x9da494c2a71815 0x30bc13b4937955a)))) (q (q (q (w 0x112e276844a9273 0x29aa49dc93b04ed 0x2dbc13b494589da 0x67e276819e92ab) (w 0x226a0b1c2a702c5 0xa9c37c489b854e 0x15615380548df3 0x1a62446c2a71119)) (q (w 0xa9c3984699854e 0x2ae15380aa8e63 0x19aa329c2a70ca5 0xa9c352466b854e) (w 0x25664f382768d4b 0x26b20ecc4ed03b1 0x13b4249496d854e 0x25ce57c82768927))) (q (q (w 0x29a3d2c7a504ed 0x13b44c940a789da 0x1cde276873692eb 0x9da222c44504ed) (w 0xa9c55749779722 0x260e2768af292f7 0x9da34fc69f04ed 0xa9c1834987938a)) (q (w 0x9ee13d8276860f 0x28323ffc7ff04ed 0xa9c38b4989854e 0x3c627680f08e2f) (w 0xb72008c01104ed 0x13b41af42dd854e 0x326064827686bf 0x9da4c5c2a71851))))) (q (q (q (q (w 0x151c13b45418a82 0x15c62b882768a8f 0x9da1d7c3af04ed 0x13b4224443f887e) (w 0x134e15384d28893 0x141a238c4ed08e1 0x252c13b450789da 0xec61d882769297)) (q (w 0x9da276c4ed19e5 0x125c13b44f589ea 0x13c615384f0892f 0x9da0f8c2a703e1) (w 0xa9c355458f8b1e 0xa9e15383d88d57 0x9da1ecc6f304ed 0xd413b448f891e))) (q (q (w 0x9de28a8276806b 0x99a28ac8450ed5 0x5e2341c683197a 0xde41f446318c62) (w 0x2116287853a8de7 0x2fd24c9c1cd0f59 0x11fa4cac6a3082e 0x1a8c3328731177e)) (q (w 0x26961ae82fa9337 0x40a4d6c7ef0bed 0x2d82031c06301ea 0xd3c41640f588a6) (w 0x12f625e89e0905b 0x26be3a281cd0925 0x1d524d8ca8f0ed5 0x46438149b7951e)))) (q (q (q (w 0x270e3ba89109373 0x1174204840705e1 0x1d52178c1670d22 0x1d3c3a982f1156a) (w 0x8743ac87470e1e 0x70c141826285e3 0x5f458a841509ee 0x1a2433e853905e2)) (q (w 0x2e5c4ab87ef1036 0x1d5c37889c30eb2 0x101e40989b685e3 0x25843ac87491022) (w 0xbc43a286f1022e 0x10244fc85748813 0x1d1408b89610eb2 0x45e378875705e2))) (q (q (w 0x45c1e28c55151d 0x10341a883a685e3 0x10143ac8b650e82 0x1bc417887550986) (w 0x7408b87491516 0x20b44098754822f 0x2364412822f07fe 0x1c3c3a787571312)) (q (w 0x48c3a1826f0e8e 0x130c3a042f18de2 0x8b441683410eaa 0x1d3c4c488d9104a) (w 0x48c13787470e1e 0x1b44378874307fe 0x7408b82f1078a 0x48c4c442f18eb2)))))) (q (q (q (q (q (w 0x1d2454588111062 0x1d0c378826f052e 0x25841784117822e 0xb2c63a4117822e) (w 0x1d644c789b68247 0x48408b8745080a 0x46454741178de2 0x10143ac88130eaa)) (q (w 0x45c3688811078a 0x2c4208bc6f10e92 0x1d1c387874f128e 0x20e2090c4130806) (w 0x482178c95b071e 0x3ec3ab881d12a2 0x2c72090c6f1022e 0x2464345875107a6))) (q (q (w 0x1d3c178881b0be2 0x14d43aa811701f6 0x1bbc25f874085e3 0x181432e82f0874f) (w 0x100c3a3874f068e 0x1d5409083a707fe 0xfdc3a684130682 0x2232178c7490de2)) (q (w 0x16fc1ffc751178e 0xbc42b287410b6e 0x1d5409083a7084a 0xd0408b80fb0e92) (w 0x18fa08bc9990826 0x46408b81218fde 0x206a08bc9d70de2 0xe9e4a182f18c56)))) (q (q (q (w 0x45c0738c3d0201 0x20c44ab4101871e 0x2f1c33544038eae 0xcb4545440981f6) (w 0x1d6461e80ff0806 0xe3c080828d050a 0x39c3a48ba1165e 0x45c0738409022e)) (q (w 0x1d540d484ea8203 0x1a4408f8a830a72 0xa143ac8745172e 0x40c344826b051a) (w 0xcac19687ef0ea6 0xfac3ab83290622 0x39c3a48811078a 0x255a195c101022e))) (q (q (w 0x2fc3ac8409843a 0xf2c03c830314be 0x204597838f0706 0x3ec08b80e70cd6) (w 0x2fe19581010eae 0xfac1c1832d17dd 0x2fc2df83c707d2 0x1d2407381010656)) (q (w 0xbac2a440bf822e 0x285c3a288150203 0x45c3a3870f0e9e 0x2f22181c7ef0c7e) (w 0x4061d3808d0202 0x1d141fa82470eb1 0xc0c3ab8101023e 0x207404689510236))))) (q (q (q (q (w 0x1c3c3a780fb074e 0x173a181c74d0e8e 0xfd408387590176 0x1ac4142803f022e) (w 0x2ee08b811f0e8a 0x27bc358803f1749 0x1d5c05d8bc90682 0x1d241818811078a)) (q (w 0x156a05dc74d022e 0xccc51e43038eea 0xa3454583bd0aba 0x45c3a4828d0606) (w 0x1d3436888c301f6 0x1d3405d8acd017e 0x23d440140bb817e 0x2fe14982a9043a))) (q (q (w 0x1a4422e81c909f9 0x28843aa8a27105e 0x1d3c154826b0aaa 0x8740b387470e1e) (w 0x255c20083fd0a72 0x1d1405f8759172e 0x1a4c3448757022e 0xaa640d867d0fde)) (q (w 0x8cc288858b09a1 0x1d3c29f8539045e 0x1a243ab87470e1e 0x1fbc31f8815064a) (w 0x182c4f8835a8607 0xcae28885130a6e 0x10bc431848b07a5 0x287c40783890eb2)))) (q (q (q (w 0x16bc2c5865b0c16 0x1a243a3870f0e9e 0x8cc4db84cd0fde 0xbbc1958803045e) (w 0xd04192830308a2 0x18fc154811f102a 0x1c3c3a787570fde 0x2ee05d87430e8e)) (q (w 0x256c13d86ef06a9 0x241c45983790652 0xc0e08e86d08553 0xa7a199c1190de1) (w 0x47c3a2429f935a 0x311a199c333051e 0x47c3a283330376 0x70c28443338d62))) (q (q (w 0xe3e1ae85048707 0x2622181c3330605 0xc44483433384e2 0xef641486a2874f) (w 0xa8a1e5c9dd163d 0xf2c24782a1044e 0x9ac2a185fd1076 0x13044f685fb1642)) (q (w 0x7e45968939163e 0x15741488c07104e 0x231a1e5c9870972 0xaf43af83ed0196) (w 0x7ec27b448b857e 0x1da41e68b611312 0x19f448c87670eb6 0x32c61d44d19036))))))) (q (q (q (q (q (q (w 0x13ae0e688c709f2 0xca42758b2109a1 0x143460389ed0c12 0x11444c7881b0cfa) (w 0x239c245846d0842 0x9ac52b81870846 0xf2c59684b90aba 0x122e34d895d0a56)) (q (w 0x634245869b09c9 0x2c7c245c4b90aba 0x134426088fa89a3 0x741e5848b1122) (w 0x122e0e6897a8797 0x29f2268c29517d1 0xa4426844eb831a 0x2c00684ca89a3))) (q (q (w 0x13445c544f9800e 0x2c940d98a7e89a3 0x14ae5278a1089fb 0x148a29bc26f118d) (w 0x162c340865f08ca 0x119610f82230b66 0x1c4423289411311 0x12e42a684cd0eca)) (q (w 0x206c33e891909a2 0x18bc0c0801c8a93 0x11940fd8baa8303 0x143427b81390302) (w 0x13342a4828b0ab2 0x246426884b90a9a 0xf320c0c81b0cfa 0x14d425c818106ae)))) (q (q (q (w 0x128a0c0c423094e 0x105c3bf8b8102d2 0x1de43ad877f0516 0x108c0fc84a70302) (w 0xf2c4c786a30cca 0x9ac4c4875a8303 0x12e444883570266 0x6041ab876683f7)) (q (w 0x134425c81f903f6 0x14dc3be4181931e 0x11920fdcc9d0e02 0x5a43dd88e71576) (w 0x95411380d3026e 0x133413786f91202 0x73421184d10a9a 0x24642a185930bfa))) (q (q (w 0x6040fd881b0cfa 0x9561e58c07131e 0x239c2ac850d135d 0x226c463816904d6) (w 0x7e412a877901a6 0x108c1e5898f0972 0x105c38140d38302 0x1434253887084ab)) (q (w 0x119229bc4b90ab2 0x2624473822704aa 0x1bfc29b826b030e 0x7ec06986ed0dea) (w 0x73440d89190cfa 0x153426684230302 0xf2c4c78c0709a2 0x21940d48b2481a7))))) (q (q (q (q (w 0x13f20c0c9891506 0x1564448850d148e 0x199c3bc41fb8972 0x2574286853b044e) (w 0x240427284510632 0x7ec1358a57031a 0x301c25c81f9039a 0x150c2c980d30982)) (q (w 0xf2c40d867d1016 0x303c21241fb931e 0x95625c84fd14ae 0x17e440588e90a75) (w 0x1dbc099875b0542 0xc6626084e508a2 0x13f629d880d0541 0x9ac0c681fb0631))) (q (q (w 0x34c12a889106ae 0x263c26884b903f2 0x7ee11384fc81a7 0x60212ac2271311) (w 0x7e45cd81fb0f5e 0x263c60384d10796 0x2c7c26084e508a2 0x20cc06989870972)) (q (w 0x12e42ab40d38972 0x12e44a080d30a1a 0x6060a3820281a7 0x7ee003800b0995) (w 0x128a18cc1190d0d 0x3418c43579936 0x22da18cc0070016 0x12a1e5c84f11fa)))) (q (q (q (w 0x1d54358804b837e 0x121c4ad44d18696 0x2554091855d0ace 0x1b3c12f89070fe6) (w 0xfa407588610132 0xde400883bb0796 0x4459786f1139a 0x2c212fc3cb06f2)) (q (w 0x1ff4168832d09a2 0x21fc17080131086 0xc2407582d310c2 0xf2c48383e904be) (w 0xde400887490606 0xd2c4e7875484bf 0x122454580b10682 0xb8417185f50622))) (q (q (w 0x1d2418183bb05a6 0xc2412f83790022 0x20d2243c87f120e 0x32c24380810606) (w 0x121e008837907d2 0x11142208a530e4d 0xe54168831105ce 0xeec4a5850905ea)) (q (w 0x121c443806900de 0x1d2448383e90062 0xc612f83790022 0x1c9a037c50d0705) (w 0xc0c412425f898e 0x21a435142f58696 0x110604686008707 0xff41688a710eb1)))))) (q (q (q (q (q (w 0xc941a08441070e 0x1c3c3a789470826 0x3ec3a483030e8e 0x111620f84ef0062) (w 0x12ac413852b05a1 0xb92243c41f09de 0x14e43508451059a 0xd7446b850d090e)) (q (w 0x190c441880b073e 0xcf43ab84450c7e 0xc407d8749083e 0x251c1a1844085cb) (w 0x1c3c3a78757104a 0xc407d83030e8e 0x243a19ec81d0c8e 0xf1c34f8527082a))) (q (q (w 0x2f1c1c38377067a 0xf1e40d89190062 0x114427183510d61 0x13bc25684150866) (w 0xcf41c48a1a86a3 0x20744a8803101f6 0x1d1410e856e867b 0x16fc18181df0a96)) (q (w 0xb4419e846d0e92 0x17f448c83c706a2 0x1d243ac85431036 0x1d541728751178e) (w 0x1d0c018825f05ea 0x1ac40dc872683bf 0x77c41283411586 0x77e18182f50eaa)))) (q (q (q (w 0x2aaa172c2f50ea9 0xddc454800515ae 0xb94277846905a2 0xb6c3a8841f0fda) (w 0x3ec3a481df05a6 0x203a0efc03104be 0xbbc302825f8cba 0xc941fe880b0a72)) (q (w 0x1d5c5cb881b104a 0x1d1c3a7842f14fe 0xcf621287550606 0xc0c1a8c3411049) (w 0xf1e1ff80fa86ef 0x874220c35b0e89 0x259c32b81a90382 0xddc1688395078e))) (q (q (w 0x1d543a485bf1516 0xc0c41286b10696 0xffc1a98726878f 0xd2c3aa86b1078e) (w 0x2a2c07d8303104a 0x8da1e3c7490b7e 0x203c3488c1f03de 0x59c30285e70cba)) (q (w 0x2e5c4ab853905de 0x1d1c387874f07fa 0x110211bc757064a 0x13040b2816714ba) (w 0xd2c3aa84610d62 0x11441a0842f0606 0xffe3a0881282cf 0xeb43ab8b970a71))))) (q (q (q (q (w 0xcf432e81b902ce 0x1d3c1ff875917be 0xd0440d880b0e8e 0x1d5426088250d62) (w 0x97a0b3c303151e 0x1d1c3a78bdf172e 0xd4c00e425f8eae 0x97c31b838705a2)) (q (w 0x1d3c2178167078e 0x45c07b87490e8e 0x1d54192881b1016 0xc0c41286b1151e) (w 0x59c1a3882482cf 0x97c3ac41678606 0x59c40583470dde 0xf5440d8825078e))) (q (q (w 0x13343a48303085e 0x4ae09586b082cf 0xf1c3ab8117017e 0x2fe3a683f50eb2) (w 0xcaa08dc1010235 0x20c4478880305de 0x1d1408d80fb1022 0xfcc3158757017e)) (q (w 0x1d3440d8825078e 0xc0c3a3870f0e9e 0xbbc31b40bf8e92 0x100c418879111e2) (w 0x45c07b87470e9e 0x2094192881b1016 0x2ec09587570606 0x45c3a4840d1022)))) (q (q (q (w 0x46e1e380bf07aa 0x59c0dc88cb0d4d 0x7454787550d62 0xc0c05f80bb0aca) (w 0x1ac205dc3c706ee 0x46c1e780bb024e 0x1d5205dc3c7022e 0x1d6408b834b180e)) (q (w 0x8da05fc303104a 0x4f409180a3082e 0x14e417782c50c46 0x1d3c41287571016) (w 0x206c33e8747063e 0xc0c1fa8b9707fa 0x46e05d870d0736 0x1d4c20c84ef1291))) (q (q (w 0x188c09e84150236 0xbbc5ef82c50c9e 0xff4405867d0a72 0xfd440d88250e9a) (w 0x1d5c3868b970736 0xc7c18187470e9e 0xf4a08dc0bf0176 0x2ec20a84ef067a)) (q (w 0x1d5405f83f50e9a 0x24c43a8412b85ea 0x46c29a8753067a 0x198c40d867d1232) (w 0x2f7c32e812b02f2 0xbd41a382c50c46 0xff43a7882507ea 0x2ec18f80bf0606)))))))) (q (q (q (q (q (q (q (w 0x12b419a411b8e8e 0x1ac401f811b0622 0x1d341a082f50eaa 0x45c18183f5104a) (w 0x221a05fc0bf0176 0x14467880e101ca 0x1d5435881b9024e 0xc0c4128341151e)) (q (w 0x1822028c0bf022e 0x2a3c35887550986 0x2ec18182cf0e92 0x14409140bf817e) (w 0x101a028c0bf0176 0x1d341fa87590606 0x14605d80bf00a2 0x109205dc67d1035))) (q (q (w 0x22fc0078aef02fe 0x45e19d8824817f 0x207208dc2270541 0x15b43c241239946) (w 0x1fc48d87868257 0x59e10e896c827b 0x15ea11bc9890196 0x27c23842f5844e)) (q (w 0x1d6a19ec02d0657 0x106a03fc13d00fe 0x2ecc133413d844e 0x4a449a4353850a) (w 0xdde01380030142 0x2841bb80af12d5 0x28614780270006 0xc01381af15b5)))) (q (q (q (w 0x286050802f003a 0x106020819711c9 0x2be16581bd0975 0x2f920cbc7ef0ce5) (w 0x15ac4c48a83071a 0xad45018698835f 0x6e435a41bd8572 0x7426081bd06ef)) (q (w 0x6f442c8796837b 0xb7c49141bd8e5a 0x303a1c6c2710ade 0x23ba1d6c11b04d6) (w 0x111a1e3c2b70572 0xf621e7c2b7056a 0xf1a1ecc41f09de 0x2c3435a43c78176))) (q (q (w 0x10cc1a0845107ff 0x18b44348829067e 0xad4159808f0b46 0x6f43c987890572) (w 0x100e25f8541097e 0x72c1ff4407878e 0x101c3ae817d0722 0x6f42018423097e)) (q (w 0x5f426f839087ff 0x108c25f83c70eba 0x1cb41ff81bd0806 0x24645b484388723) (w 0xf1e15c82b31036 0x10cc19f859908f9 0x1a8c48c88690cca 0xae415a82b31036))))) (q (q (q (q (w 0xe443cb81bd0f26 0x1a5a0dec72d0986 0xe4615b82b50566 0xacc1ffc3830fe9) (w 0x18c41e74403856a 0x2ec27d43cf8f1a 0xad415987f48177 0x207430f81bd0f36)) (q (w 0xacc1a5861a837b 0x101e3c482b7056a 0x1cb2201c4030f35 0xcc20186b51466) (w 0x8d424489f48833 0x1e8c27a86d70682 0x1bbc40886390162 0x9ec18885a11516))) (q (q (w 0xad415984bf07b2 0x10641bc80110562 0x9c3b9811f0806 0x2c648381bd0e8e) (w 0xca4196804b0d69 0x27c1dd831b0026 0x100c20c81bd0e8e 0x2c40088379120e)) (q (w 0x154c1948a508097 0x1684496831b0776 0x18e40ee809d069a 0x1d1c48380b10096) (w 0xde40088403037a 0xbc41cf404b8832 0x12c3c482b70566 0x1e341c887888097)))) (q (q (q (w 0x4455e40b18096 0x261c3d340b18162 0x9ee025878d07ea 0x25943c9841f0f2d) (w 0x18cc4148665137e 0x1e9439580cb07ba 0xadc15c82b50566 0x1d1c0ed80b10f36)) (q (w 0x1e9c13d87a3037a 0x1cb2158c04b0f1a 0x274178c63911f2 0xac40de8747013e) (w 0xe4409187888723 0xe4604082b70566 0xf663da84430a81 0x53c1ec80c905e1))) (q (q (w 0x1d1c1c887b50562 0x187c3fa40c9837a 0x3243c989bf0cb2 0x1e8c15c82b50566) (w 0x101c058879b04f6 0xf3a058c0b10f36 0x12e058875d0096 0x12c15b82b90175)) (q (w 0x2c61378a068097 0x1e4c2b28377078d 0x2ec1ff879a8177 0x212205dc2b50566) (w 0x12c40d81c31232 0x2ee05d872c8193 0x93c10e801f0eb9 0x1dcc08f8a8306b6)))))) (q (q (q (q (q (w 0x246421c81410096 0x6f43a380271036 0x12e3c982b30572 0x131c0b486990f2d) (w 0x6a439681a5033a 0x50458787a30096 0x24643c48439013e 0xacc40d88350246)) (q (w 0x47c15b82b9056a 0x6f43a380270ee6 0x32404080bb0f26 0x1d1c15c82b30f26) (w 0x233c152404b837a 0x295435a40bb8bfa 0xad415987f50f36 0x12c0a584c90706))) (q (q (w 0x12e0de87470e5a 0x32620f84c514b5 0x2622091c4c51555 0x6f603f848f17d2) (w 0x162213dc04b0b2d 0x134c13d811101ae 0x1c4c3bd86d518a2 0xac602585431076)) (q (w 0x2452159c1b11999 0x17ec27342b58512 0xae61ca855e856f 0xa82178c011081d) (w 0x22921bbc1111002 0xb4c49343838512 0xb421c8c43309f6 0x159444f439586e2)))) (q (q (q (w 0xcce1128332878f 0x12c1f983f11375 0x1fa4107876a879f 0xf663f587810eaa) (w 0x1faa1ffc0111381 0x116429c4403891a 0x4ec615871a880f 0x16c40de4419826a)) (q (w 0x30dc10e8065092a 0x152c39e800f02e6 0xb4439c846b1606 0xc441ef83e30a4e) (w 0x1ffc42b8b93057a 0x11062b288b1083e 0x2b1a0b3c1671311 0x104a221c5650366))) (q (q (w 0x110c53b4445988a 0x7464384450682 0x4b431441218242 0x9bc06781668887) (w 0x2a0c38388ba888b 0x1b12223c26f019e 0x20941a384598af2 0x238c42e44618096)) (q (w 0x27a2234c56514b2 0x2214088446b8096 0x2d1c39d4205840a 0x4a454482aa88db) (w 0x3ac3384487850a 0x46438244ab81d2 0x1e0428a8988895b 0x234c2c186c28977))))) (q (q (q (q (w 0x13461a685f5003a 0x16b40e4816111a9 0x1f3438f88af0976 0x1e0465a85150ed6) (w 0x9c26884df8096 0x38407480cb00a6 0x8a412c87e889a3 0x10342c281431562)) (q (w 0x12b44da87b30afa 0x163413981150dca 0x207440d88af0b22 0x1f3438f8053039a) (w 0x1dac03880690196 0x1f5c070870501d2 0x50e02584d10eaa 0x1eca12cc0690701))) (q (q (w 0x1d54065825909ba 0x384256814309a2 0x22ba12cc46d0287 0x1dac41a84bb03fa) (w 0x19043aa42738a2a 0x1ecc41a8447011e 0x50c2568259081a 0x3a4070876b0e0a)) (q (w 0x50e1f480e98196 0x120c3ef425986fe 0x19941f683090922 0x158c0b484150d46) (w 0x2439e80e90e72 0x11b61bf800d000a 0x3a40b48c390d31 0x1f7c1bf8739082a)))) (q (q (q (w 0xcfc1598a768923 0xfb4184801d08d6 0x1e0c3f5840107fa 0x3a43e6871f00a6) (w 0x207430f840d0f66 0xcfe248837f04b2 0xc7c486854d0a65 0xc6c241847d059e)) (q (w 0x199402980090612 0xcfc1f6804b0d46 0x142420a80e90fbe 0x1d52167c37f0e72) (w 0x1f3c040821d0426 0x1ecc3f4851f1006 0x1952109c81d12a2 0x1fac2ed8347089a))) (q (q (w 0x50410985350f06 0x107c3eb8c570872 0x1a8c41482cf08ee 0x1ce428484150a1a) (w 0xf543e6871f00a6 0x96420687b306fe 0x22343eb42138096 0x1634104814115de)) (q (w 0x13fc3d9808f1036 0x70c12c840d0aca 0x84c0ee8755000a 0xd445e8780859f) (w 0x107c18d84bd18da 0x56c44687d707da 0x87462682090e0a 0x206c3d685910b1a))))))) (q (q (q (q (q (q (w 0x241678505103a 0xdfc07487cd0e3e 0x1940e1846d0ed6 0x84c0ee8755011e) (w 0x12c12c840d0f66 0x742f48704859f 0x16443728153189a 0x23c40e85e30f5a)) (q (w 0x1fa420687b30eaa 0x84c0e181dd059e 0x84e236876b04b2 0x966412897914ed) (w 0xb3e00e823f16cd 0x21c08bc1170d49 0x47c3d986e50637 0xf4093835e867f))) (q (q (w 0x145456a88ae86bf 0x2a32226c0270ed6 0x1b0c0748065024e 0x84a226c1c3089a) (w 0x113622681e383c6 0x11b607480731665 0x274c104858717a9 0x214a241c04b011e)) (q (w 0x2b5426f449181d2 0x1fa444c853c8977 0x134648a873a897b 0xfa400e82b30d85) (w 0x1344248807304ba 0x113419f407381d2 0x78c013846d0f02 0x105c3ef41e380e6)))) (q (q (q (w 0x25ec03c80748567 0x1cc07480530976 0x45a03ac1e30426 0x1ecc3728087023a) (w 0x47c1f0878081d3 0x8746268705022e 0x20743d68591067f 0x1cc3b581cd01d2)) (q (w 0xf863d9808f0426 0x1cec44788950059 0x3a41f087550126 0x50a1f0c1e3000a) (w 0x12f20a1c3e106f6 0x8fc08f87e90aea 0x9c34e8781043a 0x3a40f18009001a))) (q (q (w 0x1fbc3448143081a 0xcfc5dc41e38426 0x16340f18755011e 0x3a440e881b0b22) (w 0x1dac0a1840d0f66 0x100a0a1c21300e6 0x20d20f1c26b04e2 0x73410242138102)) (q (w 0x253a19fc76b0c4e 0x62c47b43e1861a 0xbbc1e744038aba 0x14f429f83f503da) (w 0x1f0c10285a91016 0x12c22c41ed8222 0x60258000840b 0x1622177c04b0b0d))))) (q (q (q (q (w 0x12c31b43cf8096 0xb1602582c4889b 0x182a22cc04b112d 0x12c2da446d8096) (w 0x12ee025857c8923 0x21e225ec04b0b01 0x12c51444d18096 0x138e0258ad889bf)) (q (w 0x2f7a277c04b0f41 0x12c50f44fd8096 0x142602585788a0b 0x2fea293c04b1265) (w 0x12c052452b8096 0x75e02581d6814b 0x233206ec04b01b9 0x12c48645378096))) (q (q (w 0x150602588d48a7b 0x1522a4c04b1179 0x12c49540558096 0xb7602582dc8a97) (w 0x307a269c04b09a5 0x12c3b045538096 0x157e02586c48aaf 0x4021a4c04b0691)) (q (w 0xa2c246404b8096 0x22da080c3f50fd6 0xd4c41f428b8956 0x1a0c00e43538516) (w 0x1b9465b8705050a 0x1f043aa879d06a6 0x9c145881d0b22 0xd4c4af883e86a7)))) (q (q (q (w 0x2794483428b8516 0x1e7440886c3025a 0xde41dd801310fe 0x14a463d43538022) (w 0x1fac14381ff0ab6 0xde4008879d080a 0xa2c1a9828b10fe 0x1c1407784ad0426)) (q (w 0x32c14580050006 0x1fa411581ec81df 0x1d543e68101023a 0x2140f6c6e5004e) (w 0x39c3e084870dca 0x32c013875501de 0x7fe243883e81df 0x2ec42f681c30f59))) (q (q (w 0x1fa4115808503da 0x1d5437287c10202 0x22dc0ff80ef004e 0x3e405440ef81de) (w 0x177408a85a90b3a 0x2a608f8225010a 0x27e0ed809f0435 0x1b0c1968a7b0429)) (q (w 0x10143f582a907ca 0x1c1405486e51022 0x1e7445b80cb01ce 0x1d5443f80ef0f02) (w 0x441bc891d013e 0x740d88ada8023 0x19c4019893b0d86 0x460a180110956)))))) (q (q (q (q (q (w 0x13c2019c11f0f01 0xd1c2af84bb0672 0x1fa438f87cd1792 0xcc00887c10202) (w 0x1bc3d6401181de 0x10344a5406f9006 0x28600480a0813f 0x21f2054c4c70b05)) (q (w 0x13345bc40ef804e 0x1d6c463874481f3 0x1e1c223870a8203 0x244c50d4115804e) (w 0x209431583470686 0xf5408a80f71036 0x92c206820b0fa6 0x1a741af81dc822b))) (q (q (w 0x1b243f5802b10de 0x7441e87a90696 0x18fc40a41ed847e 0x21c44641ff8fde) (w 0x7fc0f686eb0427 0x9c3c384470e16 0x7b6125840d0416 0x92c105831b0dd5)) (q (w 0x7fe0138787023e 0x2dca0f6c1ed0fb9 0x20f4464800f0602 0x7b210ac01d047e) (w 0x2f40138787023e 0x7b63d482150ee2 0x1d6410ac08f022d 0x1e1a10dc40d0f72)))) (q (q (q (w 0x47c36486eb0886 0x86e00e821b023a 0x1faa145c88d0fb9 0x2ec5c1864b1332) (w 0x1e1c0a5801f043a 0x21c2b2828b004e 0x7fc3b8801d0f72 0x9c0f68c510dd6)) (q (w 0x2a3a0f6c40d0436 0x9c3c381ff823e 0x4545c187708437 0x1f7410d87eb023e) (w 0x4560138787003a 0x492145ca550d91 0x2f641ad834703ea 0x47c412880311e2))) (q (q (w 0x4540a5828a824b 0x159400e821b0fd6 0x89c3928124822b 0x4540f687f10eb2) (w 0x2932092c4cd085e 0x1b24273812d032a 0x17a45ae88250682 0x15a210dc1b70aca)) (q (w 0x13a422886610282 0x47441283410d92 0x1e1c0db821b0dd6 0x1fc43dc8565024a) (w 0x4543ac840d03da 0x2d7411d8786824b 0x2a3c3f541b7823e 0x6dc00e812503db))))) (q (q (q (q (w 0x15a415784e8824b 0x20a43f5801d0372 0x18b436483410696 0x1f745b5851f0f3e) (w 0x1d6404781b7024a 0x159420687b9022a 0x49625d8458822b 0x2e0210dc11f0f0d)) (q (w 0xef45b0428b89c6 0x2074279846e8553 0x8ac04487170f5a 0xbac1928ab6855f) (w 0x18fc08e89b50826 0x2241d085910fde 0x95a180c81d12a2 0xe3a150c2a1062a))) (q (q (w 0xc5640b8a1b0a1a 0x147403b81c703ed 0x12442d7826d045e 0x1de0a285bd097a) (w 0x9b40e3c5090b09 0x7de38f87cd0ed6 0x7f645781fd1069 0x105c414867d08c9)) (q (w 0x28d4351881b06b6 0x1c7c3e687df17b6 0x88c53a889a865b 0x26ac2a44353843e) (w 0x150c44d85f7090a 0x1f343eb832d0fde 0x231c3b5432d8e3e 0x1424088438f8c4e)))) (q (q (q (w 0x88c2c284b70e3e 0x9b4313871f0f9a 0xcfa1d0c76b071e 0x9ac246871f0a12) (w 0x1fac3e6871f0b0a 0xcfe3b5878104e2 0x13467880370995 0x2d545f48c510226)) (q (w 0xef65aa81fb0bf6 0x3a237c49f0e61 0x36443644879272 0x23c10588a1081a) (w 0x206c2c682090102 0x21cc0e681691136 0x3c15d844f0282 0x60a227c6110992))) (q (q (w 0x18440fc844f0246 0x2682091c00f0576 0x1d242bf8183098a 0xaf415d86110246) (w 0x20140c14123801e 0x184409184870afe 0x48e00782bd0576 0x3c15d857f0039)) (q (w 0x5bc55541838c22 0x3c30881990576 0x19c2091c1830246 0xf5c261868f08de) (w 0x1594485886d003a 0x1ea412e8af48307 0x5a439c82610306 0x60e0078611057e))))))))) (q (q (q (q (q (q (q (q (w 0x1a6418680f30f1d 0x16e41eb868f082e 0x192400781690306 0x1ea20c1c5650246) (w 0x19240b486130aba 0x62c338868f0246 0x131c0c3800f0986 0x1ea44aa80aa8333)) (q (w 0xafc39c81c3120a 0x66449c873901de 0x3c15f861102d2 0x2ae00e818310e6) (w 0x744077c3cf09a5 0x5f443980d9103e 0x1a8c3328b6d0f32 0x3c31e861502d2))) (q (q (w 0x21b409186490b72 0x60e047888c82fb 0x1a3c18684f101dd 0x16e431e861507ae) (w 0x7520ccc86d001e 0x7ac00085d308c2 0x23cc40f88bb00b2 0x5a40cc887301b2)) (q (w 0x5f4436863d0c2a 0x9c0da8bc482fb 0x48c055819983f6 0x5f435b800f0b72) (w 0x5bc2dc417d801e 0x62c27288de83ab 0x85c0c28473043a 0x2040e186d9112a)))) (q (q (q (w 0x20d440f89530e92 0x3c1638169136a 0x20742c888730156 0x32c1f641fb8246) (w 0x66415e82bf03f6 0x2ac2dc817d0d6e 0x2ae09181d5001e 0x2ac433840d01e5)) (q (w 0x1d52055c00f02fa 0x23b41e4412399c2 0x10f41e3417d884a 0x251c102419988d2) (w 0xfd439287d30c8e 0x7e00f8bea83ab 0xf3a0fdc2350ae9 0x134c13d883501ae))) (q (q (w 0x3ba10bc70f0e9e 0x317212ec6bd0d5a 0xac406b825d036a 0x85c0428225106a) (w 0x98610e80a3003a 0x7435d828f1345 0x28c130874d06b2 0x1aec0da88d084c3)) (q (w 0x1d342a28359003a 0x20742c880a3047a 0x1bb406b80ee858f 0x21465b88350dfe) (w 0x159413082c7042e 0xac2077c81d0b22 0x69405d825d036a 0x81c3d68141039e))))) (q (q (q (q (w 0x28c10b801d010a 0x1de20e7c543090a 0x5040d280bb036a 0x1d34103801d0d76) (w 0x159407781cf047a 0x3be2a184850146 0x1de438c87bb00a9 0x1eec2a041a5804e)) (q (w 0x694118822d0e32 0x17dc2cd881d0b22 0x3bc01387790fde 0x1d8a0e7c40d05e2) (w 0x35400786fd182a 0x5240e78053019a 0x3bc00e88350f1e 0x1f1400f840d05e2))) (q (q (w 0x17dc0d2821d046a 0x20742c887ef0b36 0xbc407780270ef2 0x26543de40cd881a) (w 0x5a424e81a58f7e 0x28cc2738ac30296 0xd043e385690372 0x266420982dd0f82)) (q (w 0x1aec00e827b0f76 0x18fc2b28719019a 0x103417880ef0fde 0x20d406b84ba819b) (w 0xcec21940ef84f6 0x1f343e889fb0f92 0x1a2421484271172 0xd0440d89190fde)))) (q (q (q (w 0x1c7c60986ac839f 0x1164077860f0e4a 0xd041a381cf09a6 0xfd44cc841307e2) (w 0x18fc33280cd07e6 0x5f2066c7ef0d46 0xbc42b289810ff2 0x20c17740ef881a)) (q (w 0xbc40a5801e8107 0x7e00e823f081a 0x7c06686d901dd 0x3bc1fb86ca81df) (w 0x7c066840d0dba 0x103400f86dd0166 0x12ec334401f819a 0xc3420b83e109e2))) (q (q (w 0x1b3437281550dc6 0x1bac36e86a30cca 0xfcc077c3f5151e 0x108c2b286dd0dc2) (w 0xedc47581d882ab 0x20f442f83c505ee 0x55400e809b047e 0x33420682f1003e)) (q (w 0xbf412d83cc803f 0x49c66181a316a6 0x30c0628025008a 0xe1400782cd0726) (w 0xafc1ae88eb09f6 0x79a012c83d0aca 0x1944ec800f182a 0xaec17382cd132e)))))) (q (q (q (q (q (w 0x20f40e18025076e 0x7420682f11712 0xd6c35940258136 0x3334022c1a90362) (w 0x216c0a84065804e 0x14bc03281850312 0xb9c16682f305f2 0x69a032c21d003a)) (q (w 0x159403284710292 0x249427d4065803a 0x70c58a816f1252 0x9c2b28b0908e2) (w 0xbc4211809b003a 0x19f43f785f7081a 0x3643ad40c39036 0x2f8448b40c58ef2))) (q (q (w 0x3c038806715fa 0x6240b8852d0ab2 0xafc6668adf0316 0x9c00e82f1008a) (w 0x1941db835d0186 0x164c33e8025043a 0x103417885431036 0x9605e809b003e)) (q (w 0x2bf448b8127061d 0xd043ba801d12ba 0x10341788025104a 0x3bc36e4025803e) (w 0x1b2a022c6e10846 0xfd41fb86eb180e 0x1b5437484a50dca 0x103400f86dd004e)))) (q (q (q (w 0x23c200fc025019a 0x2f6c0d484e908a2 0x112012c341044e 0xd0436e83f312ce) (w 0x3254374834b0dca 0x1b2c17686d5004a 0x1b4406c80d10da6 0x1aa41a586e50dba)) (q (w 0x1161028834804b 0x1b3436f8347004a 0x157a012c6dd0da2 0x9441240658976) (w 0x267410440258aca 0x150c24281cd0a96 0x201c25e809080cf 0x6e403584e68123))) (q (q (w 0x742b287550d62 0x20941a58341003e 0x159466f819a80d7 0x30e4128341003a) (w 0x189a022c3470089 0x1f3438f80451476 0x20941a580c314ee 0x692022c40d00d6)) (q (w 0x108c0e5846902d2 0x2f8c66640c3893a 0x30c0cc87bf0672 0x127427486a30cca) (w 0x159435d81b909ce 0x226a061ccad0682 0x5641d440d18c2e 0x46c5ed885104da))))) (q (q (q (q (w 0x1f144b38bc481df 0x49c3bc80ef19e2 0x7340688bbb0bd2 0x1aec0dc80c30ec6) (w 0x1143dd8719195a 0x1fbc2a185f7090a 0x20941a0834b00d6 0x33400f8025003a)) (q (w 0x7e20682f10aca 0x572012c9150039 0x2fa45aa84cb0362 0xd5a022c01d0226) (w 0xbc40898045004e 0x96012801f081a 0x22b45f48c4f1889 0x7400f8113004a))) (q (q (w 0x44c39082aa804b 0x1140d88b54808b 0x2fa2035c01f003a 0x740228b55007a) (w 0x44c2068063003e 0x9400e804517d2 0x247c01d4025803e 0x2d540358025006e)) (q (w 0x7c2b2804517d2 0x6e41de4025803a 0x6600c80248077 0x1b9a012c11d0dd1) (w 0xc7200cc01f0032 0x1eb200fcc550226 0x1ae0e688c708f6 0x1912061c4310e15)))) (q (q (q (w 0x3360dd828f188e 0x2b9a068c1130bfd 0x7408484850bb2 0x25bc0e688af0a86) (w 0x231a084c0270606 0xc0c135896f0216 0x3440668283004e 0x47600c8ad28217)) (q (w 0x15ac2c9867f15f9 0x2d7408e89b90a86 0x25bc13580190522 0x34406681190e0a) (w 0x47606882830216 0x13ac2fd80b50761 0x42c18c811313a2 0x64c322811d0382))) (q (q (w 0xc1205ac0cd01a2 0x6406383b90026 0x31e27e813e8027 0x11a05ac0b50a15) (w 0x2d52027c04f0662 0x2d462880b50e52 0x33401e8b54819b 0x33605a8be9016a)) (q (w 0x3142068c0b516a9 0x34605a80d10042 0x21fc281826300c5 0x19dc63c80a70932) (w 0xd04001855d036e 0xcbc19889e51322 0x13c0c681850352 0x17ec019884b05a2))))))) (q (q (q (q (q (q (w 0x34404c80c100f6 0x3340038be918a2 0x44c05a8b550032 0x44c0c6804e8183) (w 0x3144060881101a2 0x13e05a800716aa 0x6405a896318a1 0x207431a8ae081a3)) (q (w 0xe140648c79061a 0xf4417183bb06ba 0x2e840db8c7f1686 0x4c404c80050aba) (w 0xcc19787fd078a 0x2d541df80190bf6 0x20441988113009e 0x3045f480cd000e))) (q (q (w 0x4ca04cc0b518a2 0x53c1ae83030916 0x1144171844b01a2 0x143c5a1853907a2) (w 0x1fbc0db868912ae 0x18c48387750ac2 0xcbc019804f0132 0x4c42fd87fd0662)) (q (w 0x3041e283bf1022 0x3346288be916aa 0x2d40898003000e 0xdec07083e6809f) (w 0x2c6c26540638032 0x2fa4027801900c6 0x6450a4063816a 0x306204cc0b517d2)))) (q (q (q (w 0x26410d84cb01ca 0x2d545f4804f0226 0x19dc0194099816a 0x11c1a085fb0352) (w 0x31e416880230092 0xdc18b8313184a 0x2d545f48c510226 0x2a32060c2bd016a)) (q (w 0x44c06084cb00f2 0x2d45f48c51009e 0x2fa403180991696 0xb42031c04f016a) (w 0x26600c88a1129a 0x306463829b1325 0x2702064c6ab18f1 0xb4c3558c790032))) (q (q (w 0x13c1738c7f0682 0x33603180b505e6 0x199463c81c50691 0x133c2fb86730d26) (w 0xffc216851b0a32 0xa7c3f786a3053a 0x89c153880311e2 0x2d462883c50262)) (q (w 0x1bdc00e40d184e2 0x34418180b516aa 0x86c0198b4307a2 0x31441e2813118fe) (w 0x17ec5f48a49016a 0xcbc18f83bf16aa 0x18c05a8c511022 0xeca068c0b5197e))))) (q (q (q (q (w 0x36a085c01906e6 0x2a7406040db8032 0x44c00c83b90102 0x17ec060c07b0216) (w 0x314406d830309f2 0x2d45aa8be9006e 0x55c3998c788217 0xbc1ee819d061a)) (q (w 0xd5407f832f0196 0x6c40238023015a 0x2fa401b8c510226 0x207431a801d16aa) (w 0x314406d8c7f008f 0x32fc02784cb0216 0xecc3f3835d0772 0x6405a84f901a2))) (q (q (w 0xdc0608063019a 0x2d545f4804f0996 0x34406d8303197e 0x2d462880cd09f2) (w 0x2b404a83b8815b 0x314400c80cd01a2 0x3fa056c0b509f2 0x646588043168a)) (q (w 0x10e03c80950226 0x322060c6410201 0xb4c17380c1075e 0x31463f8341009e) (w 0x3fc1e180ad00c6 0x2044198810704d6 0x314403c811309f2 0x1c41dd80b517d2)))) (q (q (q (w 0x10c408833101fe 0x44c00c809500f2 0x13e45aa8be918a2 0x14bc2b04043816a) (w 0xfd4080821b04d6 0x31fc00c8737131a 0xf141e18063018a 0x832060c0b518a2)) (q (w 0xa405c80cd94f6 0x2fa401b8c510226 0x193413e40b996aa 0x58429340d19082) (w 0xb5c18188af0822 0x4c41e8802d08a6 0xeec05b80cc8217 0x9ac08580d106ba))) (q (q (w 0xd0400c80c10172 0x18c062877b197e 0xdc05685fb0f02 0x2fa402780430996) (w 0xcbc1e283c316aa 0x2d427c8c511022 0x2e641b80c8816f 0x5fc05340c198fe)) (q (w 0x3043558c79003a 0xcbc05b82d305ce 0xd041e187fd1022 0x13e40318c7f18a2) (w 0x2d402780430996 0x29d40ad8208814f 0x150c35581ef090a 0x4040e6889b1326)))))) (q (q (q (q (q (w 0xed4040809b0606 0x3143bd8019070a 0xcbc05c80b500c6 0xbcc17382d10652) (w 0x32fc628834105a6 0x13e4056806318fe 0x29c05a804f0086 0xecc1ae80468137)) (q (w 0x18c63f80190772 0x132c27c8b550bf6 0x26c06d804f0086 0x1f9c05a8c51014e) (w 0x18c00c80a70136 0xfd414a821a8087 0x18c63f81130052 0x641ba80b517d2))) (q (q (w 0x2d45f48c5100f6 0x162c23640438086 0x26e0c6804c808f 0xf0c50c40298052) (w 0x207430f86b8814f 0xb4c0ca83350612 0x3fc08380710776 0x44c05382d1007e)) (q (w 0xdd404a800d0086 0x2d45aa80790032 0xa201fc0b517d2 0xdc03180430226) (w 0x2fa4027803f0996 0x26a014c0b516aa 0x132c01b80430226 0x2fa45aa804f007e)))) (q (q (q (w 0x64459b4071816a 0x124026802305a2 0xdc014807b00e2 0x30145f48b550996) (w 0x2d408980190736 0xfc0218063009e 0x2fa40898ba48047 0x132c01b804316aa)) (q (w 0x2d545f4804f007e 0xdc04d80b50046 0xfc5f48b550996 0x10c02780b50226) (w 0x5d2011c0b518a2 0xa2406f84cb01c6 0x8c0278113007a 0x2d45aa8be918a2))) (q (q (w 0xa654786e48047 0xfe10e802310be 0x10e28c8a61008d 0x10c1a7854f09a9) (w 0x1a2411482210a72 0x10e3f788f10ce6 0x26e43608c7318f1 0x21d409686c08093)) (q (w 0x284347404d8482 0x641da8991012a 0xbbc2e4816c809f 0x3134067808b1136) (w 0x165443d87e480c7 0x1c0c094804f06ba 0x1c743b481cd00c6 0x150c41d80270ea6))))) (q (q (q (q (w 0x5e433d804d0fc6 0x1f94286891080e3 0x5e433d859512f6 0x2ecc5e1407b86ba) (w 0x70c1a28c33050a 0x1343f1804f00f6 0x8a429d404f80e2 0x101449787e480f7)) (q (w 0x13c38180710386 0xed41ae897a812b 0xbc42d8bd70a1a 0xbe00c8bc3113a) (w 0x181c0f28b870769 0xa1c01789110032 0x10143f2402f804e 0x13c3818095005e))) (q (q (w 0xbe026879900e2 0x13e0248a8f0fbd 0x2ba038c01913ba 0x13402488250682) (w 0xbe3cc802f1022 0x1da44d380630e05 0x1f943608911025a 0x1434287821d1076)) (q (w 0x1f7c41782d70a86 0x1c7403887d5005e 0x1343f180270ea6 0xf2c07386f2805f) (w 0x642028c330e06 0x6455e40638fca 0x2562fa806280e3 0x1f2c04a854d0a6d)))) (q (q (q (w 0x1f7c3f180270092 0x134038802f0faa 0x1c623088f2809b 0x1d4a04ac049151d) (w 0x18ea04dc02701a6 0x32c4b888350876 0x18c61983790de6 0x12441283410136)) (q (w 0x13040178019004e 0xbe04a87df009a 0x1ec404780491069 0x1360138753005e) (w 0x104a031c4430039 0x25628283a305d6 0x26e2028cc90e05 0x132050c0cb0cd5))) (q (q (w 0x1da46648703019e 0xbc04d87e5048e 0x2a3c5b287de805f 0xde427a404d8092) (w 0x1ec418087ce8137 0x1f2c38e804d081a 0xbc37180270ea6 0xa4c4d186c0805f)) (q (w 0xfd43f283f70e06 0xbe00e802f0f7e 0x2872026c019081d 0x138400e40a78196) (w 0x2be0758c16815b 0x29e2b280a71069 0x1ee205ac88d0f79 0xfd411a80b78aea)))))))) (q (q (q (q (q (q (w 0x643db87ab0eee 0x8d44ab80b68173 0x9c00c87b70eee 0x3062ba8114816f) (w 0x45a05bc31b016d 0x2dc064c0fb178e 0xabc01240b78032 0x213462880270606)) (q (w 0x2e205bc019016e 0x8d402a40b9804e 0x1c643dd87c50ef2 0x230c2cf85910bee) (w 0x9c043881d0fde 0x19443ed40b98172 0x643db8087111a 0x2f62043c1f3003a))) (q (q (w 0x101437d80e71552 0x76c05c81fb022a 0x1ddc11a80b70416 0x3360438019004e) (w 0x8d440185511311 0x34e109877c81a3 0x30611a80d10181 0x334060864101a5)) (q (w 0x314405c8027010e 0x171c00e4087804e 0x20743b6806e8173 0x30608b80fa80df) (w 0x32604380190191 0x2dc012822b00dd 0x21c07d83030112 0x2a0a012c0c90032)))) (q (q (q (w 0x14e42a984511212 0x2f243448341068e 0x255c2b282330fde 0x1b7c2878a8f0dca) (w 0xab2043c6e90d9a 0x2b1a044c11318a6 0x1b941a086a9037e 0x47c2b28a8f104a)) (q (w 0x12c65940b7804a 0x2dc36a404b94e6 0x9404340b7804a 0x1b5405b86eb023e) (w 0xcec3064087804a 0x25441fe82c50c46 0x209440e8343068e 0x6436d86df07ea))) (q (q (w 0x9405b86eb010e 0x1b6a043c0250bbe 0x9405bcbc7022e 0x32604380270032) (w 0x7c37584090111 0x21c01286e90192 0x1bc10e8874803f 0x7c36886db0dd2)) (q (w 0x2f1c0648113004a 0x7e00c8087004e 0x9600c8b2d0415 0x640128a8f0f65) (w 0x1be00c8a4a804b 0x1bec1a08cbb1535 0x2a3c202882501d2 0x943dc806f0f56))))) (q (q (q (q (w 0xc6c00c85650416 0x16442fb8054804b 0x20743f783590b3e 0x1c643dd87790e9a) (w 0x110459a82d080ab 0xf7c21f869f0e72 0x107c4d082bd0622 0x261c00f406f8aca)) (q (w 0x18343108458810f 0x21a41cc83fd068e 0x206c35188250c56 0x191462880248113) (w 0x15943974025804a 0x7c1a889fa8193 0x7e01285df0052 0xe641a383611435))) (q (q (w 0x1a8c412862b10d2 0x1b84014c2db1036 0x1b6c36686df003e 0x33601285df0032) (w 0x22437540d185e2 0x3342ef86df010e 0x7c37082db07aa 0x9406880190db6)) (q (w 0x191401380b6803f 0x7e0128019003e 0x16ac34a88c9001d 0x32340d4835b043a) (w 0x82c3c587770296 0x9600f801901f6 0x1a545538093017d 0x159405d821d116a)))) (q (q (q (w 0x19040a5801f0032 0x2b1a043c543003a 0x97c35881150372 0x1d5c1728947099a) (w 0x45c412808f0682 0x18fc217801d0aca 0x21c20787ef0d12 0x9600e80250032)) (q (w 0x2de0a382ef0b81 0x30205dc56515d5 0x237205fc019010e 0xb9440a84670366) (w 0x159405f808f0e8a 0x1fbc31f8025003a 0x9600c808701f6 0x21e5dc829905bd))) (q (q (w 0x2ee41048229016d 0x2fe2a18485039a 0x3060a682b5001d 0x67a066c11f0c81) (w 0x12140e682090282 0x64426808f0a86 0x34e0d88c8c81a3 0x32fc073885d0182)) (q (w 0x64207801d01a2 0x2d5427c80cd0606 0x126a012c02517d2 0x3600682bd0156) (w 0x306183810f022d 0x1342068c08f19d9 0x36e1a582db0732 0xa206fc1430ce1)))))) (q (q (q (w 0x2a3c3eb80e38f9a 0x3a640d89190832 0x1f243a881a100cd 0x246420c85650efa) (w 0x1c00640679036 0x108c56b40078aca 0x3ae2eb8a94801b 0x1114380802b0d7d)) (q (w 0x7c3be87670c92 0x7401280ea81ff 0xd7c020810481d7 0x211c380869d00f2) (w 0x1d9c07f84450012 0x141c2b287950efa 0x740d98025009a 0x3ac00f823f19ca))) (q (q (w 0x10dc228818e8013 0x504004804185b6 0x74075823f17d6 0x206c48c820b003e) (w 0x1d9a004c2110032 0x19e00c80fb00ce 0x2da440d89190081 0x740d980fb00ce)) (w 0x2400c80250aca 0x13 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26910933010),(3,1058470172212879498),(4,8892335051810506956832),(6,1085496718249025651),(8,1080982120619196528),(9,576945348234175100076168495248),(10,1135035763588563019),(11,131953946189936),(12,1827031),(14,174),(15,1826968),(17,1761313),(18,127008559857779),(19,1581239),(20,4243215062696236171296),(21,72845861093901949281116299),(22,9150666050929243381894),(23,15705055338),(24,986406528108871734),(25,131954281152545),(26,9298280538114655928353),(28,119859250700346),(29,72845602916056006147579937),(31,9187559540175703318552),(32,108207753190551770224058406),(33,37783396483986938629906466),(34,106115489980449),(35,30226244885683270161072162),(36,15704342561),(37,299616249814134637255480066080),(38,1827034),(39,16108044394),(40,119309226369078),(42,539799892283066741510212100118),(43,569519521498012310903213572211),(47,614088988508747883508341940279),(49,136902150922385),(50,450409995348230162),(53,58336574272455841167917078),(54,3408064),(55,616565172479421921543903895666),(56,3689758674747285323808),(57,1080984319642722416),(58,4868320580647692619117267629506610),(59,567611094625990752923688031009460812308514),(61,13872496542763148828713),(62,12282290311),(63,1135012671697158205),(65,222653386530839),(67,52178486666293329288804682820804288534),(68,37783138171015414086680608),(72,5800994477725609761187244215042066),(74,1010265470147132343037234249750),(76,968390482211733654),(77,623996741539576006402936725618),(79,986407080079573106),(80,999919519638183958),(82,558506284291883080),(83,122608096116758),(84,15772016785),(85,94018043199622),(86,132503702003847),(87,139102919286923),(88,1414166021082071069),(89,138548666392600),(90,1035947767103152150),(91,459389154841870354),(92,15772164283),(93,122608097288346),(94,15503974583),(95,299616249887777480767975899154),(96,100065222516768),(97,9298276037809067155484),(98,981890284365807643),(99,4612136417976033542178),(100,1085490119703011488),(102,15503646753),(104,11437499287489785290790),(105,122607291908241),(109,6937411063155900674533031076880418),(110,3320675160739683721234),(111,1080984316354281584),(113,72539792432474492632317984),(116,1080990362124345376),(118,102265051635847),(119,435612939698086789559390399353373533159456),(120,777502511240898437642916806682),(121,14899962051),(122,108203325485551235583762470),(124,911200039874400415334211051568),(125,14362787926),(126,138553096355898),(127,2687552893257180057574366918004078045286940704),(128,58035302350015978734583834),(132,4888538615556761360649307285848097),(138,138553432170620),(139,5838733334),(141,11806461178467179749408),(144,14966554768),(145,8855274924974552252467),(146,3689727158896883417106),(149,623996742056138868812214173756),(152,136352327729185),(153,9150449853955188408377),(158,4464404832252774842390),(159,1819509228529057826),(161,131956093378672),(162,161631833489447),(169,9150666030035837517881),(174,6493974576208073072775),(177,1441187618846343197),(179,6751801097942783492122),(181,19998916651),(187,129204361502859),(188,416),(192,93702598165047054264844328),(193,6912925751),(199,132506722230447),(203,369),(208,1035927976699158551),(215,20771621605576233774097302412956287008),(222,76170554748371905972944952),(226,199018853261347),(227,3689596541311402655767),(233,11289668611578937106450),(234,129666591857667714983395351),(235,513442246847520795),(237,102816619585650),(238,100617327632498),(239,71032472414033342697488407),(241,75264487221637981244203067),(243,102266595065971),(246,138554572242976),(248,67959316865511071794822338479277752352),(249,136355548954656),(251,594267438039958052233718071319),(254,2213875032562933694490),(255,925761),(261,14362820694),(263,96718677800160054364004384),(264,1974459),(266,5838921760),(269,138551351017505),(283,6752206424658093236256),(284,74957828291419568188227608),(285,12953296929),(286,981884784526180375),(289,6490985157319089344654892337651744),(290,131954280898624),(291,139102583791803),(292,1071962825931563153),(297,7505387883296789250697935456788507),(298,544971293066715168),(300,1080994765003415584),(313,594269254159215452690130927642),(315,1017933376915390550),(316,131953878245434),(318,104580717454782197068726298),(319,307039355139028688265290203164),(325,13355924648408021155858),(336,53175488961148411874944578649900449818),(337,86447346691911527884062752),(338,1441187618644951072),(340,517972787999858726),(345,8855491060922825105507),(347,72846562344926566835159185),(348,1139540462661181628),(353,4464634545524208705568),(356,1540357528612429906),(359,9187577558970112614550),(363,66528037625912),(366,1837662170403078176),(370,16107618358),(371,126457260597382),(372,108203325485551235583762519),(375,27179368466),(378,544997681681326112),(381,1558304301049856059),(382,119859250954267),(383,792721505549164683),(385,12214255649),(389,9335124487216131956941),(394,931034281038656337069954883671),(400,199018786078797),(401,1639378441600868427),(405,7932937721842857205875),(406,39881586526881909498945701433584123930),(409,4611978784842451255321),(411,139101174235281),(414,5030631862445897198256961233477747),(415,2776769484514664250376527209783676460987645984),(418,986394433817034909),(422,1017933924591100018),(424,1712160),(425,284758249259498832057036365850),(429,35737886392352),(434,1558433493666160659),(436,126454038577185),(437,12470404365078758055954),(438,12470512451469814947858),(439,9039972066339973210266),(443,2398346976348357214230),(444,120410953375858),(446,981886985562406939),(447,120410684416114),(448,1035946121862733938),(449,842273747042017394),(454,53175488817531951890484530488921219104),(455,72543592795026647973068855),(456,61484056442545548688442607980019204146),(458,8080642294216836841666),(459,999899734335611001),(464,4868318102952823195203302366568480),(466,8781650078820149354617),(467,1058466323385393266),(468,4132521061064267595810),(469,1612345298024603689),(470,792358098593123057195991621664),(485,8338914727845095194738),(486,8634112156672665083962),(487,27447803922),(488,126456722931745),(489,8634112154473641828406),(492,6490995069910590485377454237941792),(493,203417369329699),(496,901329760961728956335557140556),(503,999919527893614667),(509,9150427329908933083256),(513,139104194363567),(515,1693419988130259017),(520,62129386946608),(524,196828017123363),(525,2398342472750273396758),(526,1657393389933256808),(527,129208120270962),(528,9335174027360312295618),(529,15436898419),(530,15705333875),(545,1121502421832638609),(546,824194469896388637),(547,1004338454991208477),(548,1666451723256750181),(550,37480390162238397378789404),(554,8855486620552499224726),(556,1747451636638908488),(560,3689758672546852765719),(561,9150666053128802877545),(562,33801217365467661710479232388333880493770145194018),(565,30226355602178709735620626),(566,1837523629186318408),(568,6863013050369096867955),(570,708177872841491408119566884896),(577,93696067950090416581525522),(578,3547447),(583,1004408280489803840),(585,70730646814484620961644594),(587,8338910223695779127410),(592,1135026965818122397),(593,846779546498056307),(595,139104396075234),(596,1639378441600868428),(598,131951865233441),(599,1117025214511497391),(600,36271648796553706417479720),(602,616567892931446430686386995394),(605,26105626642),(606,26374062098),(613,864771402066083873),(617,224307083698208),(619,1657386792527921200),(620,13208413748962376736809),(621,11745296417),(622,47832447057946),(623,224854087581723),(625,3892666386),(630,116010692010099),(631,36573880323514957748928546),(632,50032745381907),(634,623996741539576004203577925746),(636,13087801377),(638,222659494051912),(639,134705409581170),(640,1099002566376079474),(642,224308761493576),(643,6863013050369298194547),(644,213858702868503),(650,8855301948774091194429),(655,188023401275414),(656,1675407238955417652),(657,921139219441970303187357696050),(658,139104933027954),(661,213858971303963),(664,96768767647783),(667,37481165033591828967620640),(668,206716307144808),(669,1693419988130267192),(670,4575296993366718636050),(671,206716307046456),(672,450388552724004882),(673,432),(675,76473745587105728426328178),(676,30225543832837928878620704),(677,30225543832837929415491616),(681,37782621536066815012438050),(682,1711436585663037500),(683,94904366458811549051338792),(692,132502896558225),(694,623994323982949520452337795132),(695,11806479192865622130720),(696,8080642280469719826546),(697,193522167316512),(698,1139477230540750880),(699,11585073224685896048666),(701,544997681681334304),(706,1747451634491129890),(709,1842027226665910306),(710,3449143),(711,76171477220684131839893618),(712,3514655),(713,3547451),(720,1035948325248360595),(722,3383583),(733,1328616869145673762),(737,3350823),(738,3186987),(741,9335174029561080250482),(744,34458075451054643992657938),(752,68727060914224),(754,247607352773361936419373989912),(756,106114617417881),(757,3416379),(761,307039355139028687715534389276),(762,15705358563),(766,3547457),(769,3318109),(775,199027308847139),(776,124804368777350),(777,4612203994514123972650),(780,126458467950694),(782,9335020892325443477618),(783,3514703),(787,1080983769819512859),(794,3514715),(800,15503646784),(803,3514721),(809,481941791085092944),(817,3416427),(818,3481963),(821,999919524134969366),(824,1080944184179867760),(826,37480832969660159670681634),(828,896335691905971458300621709410),(830,3449203),(838,1116972981198831736),(840,4612231017211802509372),(843,409875400350056518),(844,58830449360938),(846,7158165463548002771082),(849,424),(855,109412398879118454434881627),(867,9150670558927454077099),(889,999919528229159026),(906,10551947485560669921312),(917,1135043460707270770),(922,999919524336787570),(933,856725237389530740534217719834),(978,102816619380850),(982,30790016974870),(993,43982612807702),(999,5839044663),(1004,138553096405056),(1008,1139547061006008435),(1015,413),(1019,9150621010532909899910),(1021,196819561537571),(1028,86447346669393527330840598),(1032,977399330331181209),(1033,1139547061341495411),(1035,1693419988130340967),(1036,1035947773545725979),(1037,420),(1038,428),(1039,32438948806682),(1040,124259109585010),(1041,916146359274931756155043266610),(1042,655392),(1043,139104060350578),(1044,3481959),(1045,517972787932479526),(1047,66528239034471),(1048,1116998272919207993),(1050,2147696662),(1053,3547423),(1054,828762948495417479),(1058,13872514559911175979064),(1062,14362001441),(1064,11437526296992653131814),(1066,14020088512500382261301),(1068,16175161519),(1071,1121523864993988761),(1073,63779392733266),(1074,9150404801458388541468),(1077,707150362641645626),(1083,1139547610090455154),(1087,986407080079450226),(1088,1139516821147566234),(1092,130853696299147),(1093,139101174358176),(1094,6912925718),(1097,138555109884024),(1098,1121496924475826326),(1100,9298239943588489093232),(1101,517946396431958042),(1105,1099002566443196530),(1107,138555109695602),(1108,8338874179505261527154),(1109,127005875372207),(1111,32989308665882),(1115,120410952908914),(1116,25233924197),(1117,32989308600346),(1120,13208413754460270542886),(1122,1035930179346415643),(1123,517946946456313882),(1124,842274297670213779),(1129,16040878255),(1133,9150639008432972570679),(1136,7505115550093174195750185911320626),(1137,1071985919098314891),(1145,50031738748950),(1148,9334894775044410531954),(1149,15973458095),(1151,1053964373293965426),(1152,11585073225236054728730),(1153,16980082797),(1155,120410953302130),(1161,37480390162237847622975516),(1163,16913219728),(1164,3449191),(1168,1504264404861640778),(1169,11806479192865622065184),(1170,8634112159971199967296),(1172,96722847007572817363796000),(1179,69823546729544850863652978),(1180,107214867447922),(1182,106115422830746),(1183,1139531114798792861),(1186,579423041849184339849221587059),(1187,193522167259168),(1190,999917328870744214),(1192,3514711),(1193,1288077324331466777),(1194,1139547610090717298),(1195,68727597850680),(1196,75264524642091273383190642),(1197,1053964373293940940),(1200,100066028134454),(1202,13356005721448725102666),(1204,1540294300586926150),(1207,102265050841121),(1209,6899906522572792053874),(1210,6899902032168378056819),(1211,9187464955233519591538),(1214,138554572144669),(1215,138555109376120),(1216,16980467869),(1217,1139513522277138547),(1218,1657386792527913033),(1219,16980582514),(1220,35738154893344),(1221,202317723664432),(1226,517973337956999210),(1228,23623245856),(1229,8486484121854327742506),(1230,15972311079),(1231,202317723697256),(1232,130857656139978),(1233,869298093920854161),(1234,1558361476728315963),(1236,127005405601927),(1237,6491138615640113003696900110884896),(1240,131953878056992),(1241,16175161566),(1242,1288077325875019802),(1246,1121523865061171353),(1247,13208413754460270772294),(1248,15772475614),(1257,1396163716999209010),(1259,138550680191030),(1262,16175128798),(1265,119858982264886),(1271,851283146124779574),(1280,13872496542763753201720),(1282,122060488786003),(1284,63475173277808086433841299),(1289,999917878962077719),(1293,188023401275474),(1298,106115422879904),(1301,11806479223652350337056),(1303,986394433816969373),(1305,132502896590993),(1306,562985691509030944),(1309,14966808721),(1311,138554573013104),(1312,1085494518957662409),(1321,15973343398),(1324,8670987648018593210506),(1338,477436539572674600),(1339,16107307089),(1345,35738154827808),(1347,15503646895),(1349,1121515618656944322),(1351,925728),(1356,8486502191235264069766),(1357,120409073991837),(1368,11437499272096421175334),(1380,188022327492663),(1381,1958123),(1382,138550679658550),(1383,138553096323126),(1384,138553901924454),(1387,132506923581615),(1393,824256600088977543),(1396,132502963740838),(1403,1139547061341700271),(1405,139103993348271),(1406,16913219740),(1407,96768768688167),(1408,119859250954298),(1412,968374537145409671),(1415,1035949972367917177),(1418,129207784399023),(1425,999919527558070411),(1441,68727597834343),(1443,15503966383),(1446,96768768655403),(1447,15772401839),(1450,12886081569),(1453,136355548626976),(1454,138548935098401),(1458,16175055023),(1459,75264635363083714307678358),(1460,130853696299047),(1461,1135033558256771143),(1462,13355960682153648021546),(1465,986391134678147211),(1466,9298276032309361516649),(1467,1085481870144282769),(1481,1058470171944280203),(1485,119859653607488),(1488,999919527357014173),(1492,183632065863750),(1494,9298239962829606625341),(1500,11437499272096421175318),(1514,222109201014823),(1517,544971292731113504),(1524,12886179873),(1526,15089981642828732096546),(1527,5903665253401217884300),(1536,563012083009732650),(1539,16980517021),(1560,72539681625894416395173928),(1563,1058470172212830383),(1566,116562393759893),(1567,138550948094010),(1569,1121523864994062489),(1570,10470162465),(1576,12886147105),(1580,138553431654486),(1581,138554572505200),(1583,916142732534537542699544633394),(1588,1053964373293940875),(1591,1135026965348057115),(1596,128655746220065),(1599,119859653066785),(1604,563016481593237607),(1608,34458075451054643992657943),(1611,13208413754460270772299),(1612,1121514516997619865),(1615,58639802162356030840946826),(1616,9150666051479267631279),(1621,106115221545120),(1631,105565598990369),(1636,12953297049),(1646,1004420377198420115),(1649,1974442),(1651,34759827313132582266470429),(1655,1532075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164408880cb0175 0x1c3c0144067903a 0x1e6047874f011e 0x327a004c2110011) (w 0x20462c821d015e 0x5bc0538a9b1252 0x1594105878b0eee 0x29e3f785f70032)) (q (w 0xa2057ca8f0fad 0xa640d89190832 0x2bc3f786891172 0x79c4cc80748177) (w 0x2d9c44a850d0386 0x20405d81f3047e 0x29c3f7863f022e 0x640128009081e))) (q (q (w 0x159412c801f003a 0x1f0203ac009003a 0x12e3c0871f0096 0x2ba053c34f1049) (w 0x94004811700f2 0x2600c807501f6 0x2682033c08f00cd 0x2b5c16d80331752)) (q (w 0x108c00e856507a2 0x64004884d004a 0x20ac0a080d280eb 0x741e88b5505b6) (w 0x31e400c884d004a 0x207430f80750012 0x1fbc2fb838c8013 0x1dc2012c1790bd6)))) (q (q (q (w 0x1d63e387590e2a 0x26c2003c00b000d 0xcdc06182e519ce 0x4b422182ad043a) (w 0x3ec00f8121036a 0x2e00c8009004e 0x311203cc5e9003d 0x128a05dc01f0bd2)) (q (w 0x24013828302de 0x4b41a880c881d7 0x2403c801f0242 0x324075800a8193) (w 0x30a005c00900f2 0x1e419b81870212 0x6d4221826b144a 0x44c05d8119008a))) (q (q (w 0x26004801f0016 0x72005c9b50e95 0x119c0c740098012 0x1e60048986808b) (w 0x10a05dc271035d 0xd2c329404388a6 0x1f143f487db0fc6 0x116022801c8193)) (q (w 0xada075ca771049 0x2192083c5650372 0x2fa44c48133088e 0x1fc084c009091e) (w 0x34e0a580d28217 0x2425c8827020d 0xbd41514107803a 0x42440e85150b22))))) (q (q (q (q (w 0x242478be905ca 0x34c49c810b020e 0x34e0048121003a 0x6c4455800912b1) (w 0x1bfc2a44107803a 0x824202813903ae 0x159404789b5133a 0x121440e85910012)) (q (w 0x2a0c00c820b0a86 0x6f44b0821f0446 0x22ac03c807f022a 0x48400e81b101a6) (w 0x134004848f17d2 0x306060820a81a7 0x12541f1836f0a65 0x2a1c2808c3715f6))) (q (q (w 0x159420f89a102e6 0x426026801d0012 0x742b282950805 0x4760708bee8217) (w 0xf401589a9001e 0x24e406980c1024e 0x6cc02680190012 0x132a060c01f003a)) (q (w 0x57401e802b023a 0x6cc060811316aa 0x34c026801f003a 0x17e17a805e8057) (w 0x17c060c2451049 0x17e2a185fd07b2 0x11740e28855018d 0x178424f88b902ca)))) (q (q (q (w 0x4c463c8033083a 0x1a4c331805f197e 0x1fbc0bc86730d12 0x42c08a802b05ca) (w 0x34c084804d017a 0xd402280ea8057 0x2403c801d00de 0x40a022c02b009a)) (q (w 0x2ec3aa405f91f6 0x1d3c38787430ea6 0x32c02f40c78e8a 0x16440638565136a) (w 0x49c01e8107103a 0x641058035008a 0x7c00e806f0a6a 0x2405e8079022a))) (q (q (w 0xae026802b01a6 0xf600e80a90241 0x12bc07540459302 0x17e015801d16aa) (w 0x77404980e11411 0x5dc0ae800f06fe 0xf402f81270362 0x229c026801f003a)) (q (w 0x77a01ec009008a 0x45c1054045811e 0x82c00480450032 0x17e026803d0032) (w 0xc0c037c18307a1 0x64105805f00f3 0x1afa01ec03d0056 0xac00c820b111a)))))) (q (q (q (q (q (w 0x3c0ee869c80bf 0x7c41e800902ee 0x24e00f823f003a 0x2e4a003c2c1000d) (w 0x216400782cf09fe 0x1c004889503ba 0x7411f883d009a 0x20402f40a9803e)) (q (w 0x1c01e80930152 0x1c0228116800f 0x2402680190416 0xf444683d0807b) (w 0x82c0268009008a 0x1e003802b0032 0x2bdc01ec0890229 0x2435f86bd05b6))) (q (q (w 0x209453b83d5003a 0xac00c820b009a 0x2ba40a480fe80bf 0xd3400e81b1015e) (w 0x13400380090bea 0x2da402040938056 0x6410585650372 0x224222844c8153)) (q (w 0xd0c122876b0712 0x2a3c50d88b9128e 0xb6c05481f3104a 0x191c4a8820b07aa) (w 0x24643f78689103a 0x24c00c804d1036 0x17e02f801d0012 0x7418a80a90065)))) (q (q (q (w 0x2d5400485f50416 0x20744a883d10262 0x206c48c87ef0d12 0x17c0158019000e) (w 0x251c1a1891280bf 0x111c41282c90112 0x1d3c3a1875705b6 0x191c04781a10e8a)) (q (w 0x2440e811712a2 0x64026820b07aa 0x17c03c805f0056 0x17e01580190416) (w 0x1e62b281b11111 0x17d41a680ff015d 0x134004802b000e 0x7402f823f107a))) (q (q (w 0x172c01e4093803e 0x50421c8041084e 0xb6c44680810432 0x82c1ea801d0126) (w 0x2400f823f0032 0xac026881b1232 0x1d3c044403d80be 0x45408b839d0f9e)) (q (w 0x24164835d12aa 0x25442fa820b07aa 0x1c00c803d103a 0xf602f802b009a) (w 0xd3441e8079001d 0x7c00e8009047e 0x14942804041809a 0x10401a800900f3))))) (q (q (q (q (w 0x17c01e8b5509f2 0x2401580070bea 0xae0048972800f 0x2b8c0158cdd0f49) (w 0x2400c81db16e6 0x26026801f003a 0x72015c5bb0301 0x6400480fb00ce)) (q (w 0x28ec00380090d62 0x28ec5aa4009800e 0x482003c0070012 0x7c00e85650492) (w 0x332400f4009800e 0x1f42003c009000e 0x1c4ee40099172 0x1d9423087428033))) (q (q (w 0x1f442308756803f 0x1d4c4d283b4806b 0x1f2a01ec00700a2 0x106334842707c2) (w 0x2d3a026c1cd01dd 0x13c425d4051800e 0x1d3c3a98459061a 0x1c4284804080bf)) (q (w 0xd41f8894700be 0x20d4307864707e6 0x1c5b24035903a 0x31ba02fc01d0083) (w 0x1c4d9406787ea 0x2a600389c08127 0x1dbc09989570ee1 0x31e543801c817b)))) (q (q (q (w 0x7465080510849 0x9b40d581c681a7 0x734457854b11e6 0x1f4439187570fd2) (w 0x2a3c3e040e181b2 0x3fe038875481d7 0x1f3438f876b018e 0x2d1a081c0190f82)) (q (w 0x40a083c01d000e 0x42608f8103951e 0xfc4086846b0745 0x254431a836507e6) (w 0x1c4c011884d103a 0x40c08487790ef6 0x8b42c582dc8207 0x724085c2390213))) (q (q (w 0x28d45ed8758822b 0x486028801c823b 0xaa096c0070acd 0x15220a3c26d0356) (w 0x4f20a5c54b0356 0x2c8c1ca413d811e 0x53600380e507d2 0x1d5c38481cd0161)) (q (w 0xe544ad40b18ede 0x53e00380f31026 0x17dc03f811b13ad 0x150c2c980b10fde) (w 0x1094520814e80ff 0x209419d839e8163 0x256c1ae80b10416 0x2544081807f1026))))))) (q (q (q (q (q (q (w 0x1c05480c7103a 0x53e10f83a880ff 0x1fc42a5856f02c2 0x1f44391876f0eae) (w 0x31c3f785f7099a 0x1c943e9804c82a3 0x8cc1d4404d8eb2 0x15bc515874f0e1e)) (q (w 0x1fbc2fb804d041e 0x2f408e881b0b1a 0x31c03f8c0702a2 0x1fe069804d899a) (w 0x1dbc3ab814b0fd1 0xaa05ec7d10e46 0x46c558826d02b2 0x1d540a9812317b6))) (q (q (w 0x1fbc2fb871f0f9a 0x267a015c81b0b1a 0xaa069c4290856 0x46a015c42f151e) (w 0xac4d84147828e 0x47c026807f017a 0x82c1ae8ac88057 0x1c40980b112b6)) (q (w 0x2ac40af8180809b 0xb742e18bed0a76 0x40a03fc1cd0a1e 0x1e1c40e8951009a) (w 0x1634320874500fe 0x1fbc31f86891036 0x1c4c3bd875b0f0a 0xac060842f0152)))) (q (q (q (w 0x2b241b380be809b 0x213440e8951011e 0x1904181407f8046 0x1d6c3c2804d00fe) (w 0xae217802b0e26 0x1360038b470e7d 0x33c13781fd02c5 0x25203fc7ef0bee)) (q (w 0x2544111821f0b16 0x1fbc40e841b0c7e 0x31a40074095811e 0x3e00383790e6a) (w 0x643b5834b16b5 0x15ec00782728163 0x22dc1dd80cb05c6 0x89c1bc841b0102))) (q (q (w 0x3e49c8031000e 0x3c105813d05c9 0x13401581030162 0x47c0548019018e) (w 0x1c0508834801f 0x2860078640809b 0xf3a058c4df1069 0x302058c0b10116)) (q (w 0xec00e40bd8032 0x2d545f488ff0e6a 0x40c054802b017a 0x113201dc007001e) (w 0xc7c184841512ca 0x1cd44ad83e51152 0xb5401d87810712 0x46456487cf06ba))))) (q (q (q (q (w 0x2f4011884d17d2 0x207403689510cc6 0x1dec081802b07aa 0x2843a280a90efe) (w 0x2c3a007c007001e 0x1bfc038402b8656 0x226c03f81370dfa 0x1eb201dc2fd1602)) (q (w 0x7c08d84d90be6 0x1dbc0998767079a 0x7e43b187650e22 0x206c48c87ef0bee) (w 0x7e01d80f7001e 0x1f1201ac0d90069 0xd438c87bb01de 0x16343f785f703f2))) (q (q (w 0x198c00f81cd1036 0x2d3400e401f80da 0xfaa01dc0d91136 0x94a050c0070196) (w 0x2bfc00e40a986ba 0xfc405240bd8352 0x1dac3b7899f128e 0x114c3f786730c7e)) (q (w 0x1dbc3b587670ec6 0x11dc02f854d001e 0x204238802c814b 0x16444048757003a) (w 0x12a05fc007103a 0x19f41058449151e 0x1c015404b9036 0x7402582e50057)))) (q (q (q (w 0x31e007805f017e 0x1612070c0e10f89 0x40e313852b01a6 0x5640818b4d1135) (w 0x6a41368141026a 0x3845ed811b10a2 0x31c0fc81cd003a 0x1fbc33985f700be)) (q (w 0x1612063c81b0b1a 0x38606c852b0f76 0xcf2052c0c70149 0x52c3ab40c7800e) (w 0x36c00e820b018e 0x1dbc3ed87230fa2 0x20744a8861f0fd2 0x36e1ea8477018f))) (q (q (w 0x82a081c05f1361 0xac00e40e981d2 0x1d5409180ee827b 0x1c7c3e680e9027a) (w 0x206c2c687ef0bee 0xac07440ef801e 0x1c6c0a5875081d3 0x2a3c07741238f92)) (q (w 0x40c02f80a501b6 0x4f402540a5801e 0x17c00781f9017e 0x153400f87548097) (w 0x12c54780a500be 0xa6014820a803f 0x7cc3e687d7027a 0x3dc288844c8097)))))) (q (q (q (q (q (w 0xd3c0578009102e 0x251441280ed064a 0x7cc025801d0056 0x15340168003000a) (w 0x3c05287ef0d12 0x1c00f83d500be 0x262426c81f68007 0x54c3aa84170836)) (q (w 0x206c48c87d70fbe 0x6ac03b4005801e 0x251c1a584110642 0x1d4c3a783d301ea) (w 0x1fec33187ef0c7e 0xbd440d891908a6 0x26c40f980050246 0x17c052806d0006))) (q (q (w 0x89c0a34003801e 0x1c6c3a881cd17b6 0x1fbc2fb87d70f92 0x2d32002c81b0b1a) (w 0x3400e401f8352 0xe5c2b486c8801b 0x32016c01d000e 0x14ac2c2400d801e)) (q (w 0x1dc464487668097 0x31a03bc76f0ed6 0x3a400e40a587ea 0x3400781ed014a) (w 0x54a05fc00308ee 0x9c44c48005105e 0x7b405280bf0a1e 0x11dc001800f00ee)))) (q (q (q (w 0x13f42ea4005801a 0x46c26c8552801b 0x13dc030800d03a6 0x246433e8a2b080e) (w 0x1fbc40d85fd0d12 0xf342a1850f10c6 0x1c443b787710ece 0x18941b5400d8eca)) (q (w 0x22c1c5858b0076 0x13ec27b826d0282 0x13640d487ad13a6 0x734113811b1562) (w 0x19f40168759023a 0x206c2fe84851232 0x1c943f28543082e 0x343ee87f10fa6))) (q (q (w 0xb60078003000a 0x1c8c3e8811509ed 0x42428b82388077 0x7e439187d10076) (w 0x26240b0881b0cfa 0x1d5a01dca3504e2 0x191c0b0803b029e 0x207420b8a351312)) (q (w 0x1f4439187db0fc6 0x340168271099a 0xee0078003000a 0x7400384c30749) (w 0x11a030ca350352 0x1d443a7870f080e 0xff4113822f0466 0x1fbc4c486890802))))) (q (q (q (q (w 0xec030850f04e2 0xc002800d005a 0x25c00d402d801e 0x14fc11a86eb0042) (w 0x1c5ba87f1161e 0x6c17a87588037 0x26fc364814105a6 0x1f943f5841701ea)) (q (w 0x1fbc34487dd0fe2 0x141200dc81b1232 0x7c424f8021930a 0x1c8c3ed87e30fd2) (w 0xee3f786730fa2 0x30c2023c2c30fbd 0x11c34887d7080e 0x28ac2aa840107fa))) (q (q (w 0x15bc0b0803b0a1e 0x1a4c00d8271146a 0xb43f785f70d12 0x14001800f001a) (w 0x11fc19186988007 0x19bc3428523049a 0x206c33e826d0b16 0x5940ac82a8800b)) (q (w 0x105c4c4835b000a 0xac4a9820a800b 0x19d44ca801d04a2 0x1c4c36a88310642) (w 0x20742c887850eb6 0x24641d5806d0cc6 0x3c001877d1036 0x71c2f2400d83de)))) (q (q (q (w 0xeac4ca8251106a 0x6e0f7881b1232 0x28c00d83270ce9 0x1dec38981ef001a) (w 0x206c48c83ab0eb6 0x3600780030efa 0x1df43bd802b0051 0x1e140078831003a)) (q (w 0xfac06240298006 0x2c3a015c0070196 0xc2401581010a0e 0x1b4331847d003a) (w 0xb6003877f124a 0x19d428981c90925 0x34014802d0642 0x24c492877f0756))) (q (q (w 0x1df43c2875b0e26 0x198c40d8919099a 0x36007800300da 0x94441a8083027d) (w 0x24641d589950036 0x14fa00dc1ef1036 0x16c177813f08b6 0x20d424984fb0a26)) (q (w 0x1c4c4ca8251049a 0x1a243be875b0ef6 0x249440d867d0fde 0x1e1c13589030efe) (w 0x2c3c04084708053 0xc240158101106a 0x1b4331847d003a 0xb6003877f124a)))))))) (q (q (q (q (q (q (q (w 0x33c20583870fc1 0xee3c3875b01b2 0x22ec45781d10a79 0x12a433686030076) (w 0xa4016849d0642 0x198c26687850eb6 0x3c492800d00da 0x30400180930efe)) (q (w 0x2a4015400d8006 0x1d6c06580c507d2 0x1b4331881b0cfa 0x93c62f4029800e) (w 0x1c065850f0aaa 0xb61e782dc8057 0x1d6c3bd871301aa 0xc3f7863f001a))) (q (q (w 0xff427785388077 0x1d6c38988550802 0x1fbc34986890a1e 0xb740e883ce808f) (w 0x127424a8169103e 0x1c4c211803b008e 0x343be875b0ef6 0xc3f7863f0f0a)) (q (w 0x1e0201dc4bf001e 0x143c007877d105e 0xec0018785001a 0x6e43638a328077) (w 0xc00e86b30986 0x127c00d4047801e 0x11c3c0812b1402 0x1a2401d89250efe)))) (q (q (q (w 0x1d6c3bd87130fde 0x143c2a6800f0efa 0xe0018785001a 0x1d9402f85370c4d) (w 0x3c00187670ede 0x17c29b87c0801b 0x3643e287bd0f76 0x36001800f001a)) (q (w 0x207430f83091241 0x1bcc105805f0fd2 0x1c06587db0142 0xf2c1d685f48037) (w 0x43c335403b8062 0x1c1cb8218808f 0x22dc023820a80c3 0x1c001800d0196))) (q (q (w 0x1de087888c801b 0x20e263814914a5 0x207a050c05f03e5 0x8740e1835b003e) (w 0x2c3c03083971612 0x7441a8081000e 0x18410e8574803f 0x8cc0a288c0814b)) (q (w 0x72054ca0105b6 0x28441a8081014a 0x3fc3e040bf801a 0x2fc547871f0f9a) (w 0x2dda05fc10300be 0x15cc48b8341024e 0x1c2c00f820b08ea 0x1fbc31f87c707ee))))) (q (q (q (q (w 0x189200fc81d0b22 0x33e1b680c7879e 0x5417d84f10712 0x1c9400e80510fca) (w 0xe6c40e86350f8e 0x36e05f80030206 0xa84054826d0a41 0x12f40a086850b7a)) (q (w 0x1c945b588c1079e 0x82c04681f90fba 0xc00f87eb01b6 0x1fbc34485f70206) (w 0x150c2c9881b1232 0x3c05f88350102 0x1c200fc00d0142 0x1d643e387250fa6))) (q (q (w 0x7e08180bf003e 0x2bc00485370e75 0x7cc3f78689014a 0x1c641a805f0102) (w 0x1fac3ee87d30a6d 0x3c03887f100be 0x1daa038c00d0006 0x23c105803b05ae)) (q (w 0x1dbc3b387430266 0x17d2050c003001e 0xf2c48380990622 0x82c374861d06f2) (w 0x1fc04780850e12 0x492052c0810eae 0xc9416489470712 0x2343a7870f104a)))) (q (q (q (w 0x18fc01d820b136a 0x29440e859112a2 0x20d43f785f70142 0xc00f8071001a) (w 0xae404c403b801e 0xf9413583110912 0xf2c04f811b0bea 0x26600383790062)) (q (w 0x6843a785370ea9 0xec04c820b136a 0xc00f80a1014a 0x164404087ef0bee) (w 0x3c0388835103a 0xe9c408403b801a 0xf2c04f85f50133 0x23c042820b0dd6))) (q (q (w 0x20401d87a90eb2 0xc0078071106a 0x2622006c01f001a 0xb200fc75703fa) (w 0x1c643dd87ef0c7e 0x274a01dc0d901aa 0x1d0c09989b503ae 0x153403340718006)) (q (w 0xfe406740678ec6 0x18d418684f107ba 0x1d8c3b48067103a 0xc090800d0e22) (w 0xec0b340678736 0xee006803904e2 0x2861be80d90485 0x4e402c80910e99)))))) (q (q (q (q (q (w 0x28441a88af03fa 0x9c42b788310146 0x20742c8839b00ce 0xec00687ef0bee) (w 0x1dbc515807080cf 0x2844da89e280e3 0x1634033820b00e2 0x207440d85f70b22)) (q (w 0xee006803b0fde 0x32c45b80770415 0x3c3b380030076 0x7404185f480cf) (w 0x25341dd82e709ea 0x1de003837900e3 0x23438887650059 0x20d404080770416))) (q (q (w 0x15343f7863f00ce 0x3c01d8003001a 0x1de06588b6805b 0x45c04080610039) (w 0x82c1388989043a 0x155200dc0770036 0x6a030c42d0856 0xb401d8003001e)) (q (w 0x584085401b801a 0x18fc12b892303d2 0x169c2d285eb0bee 0x1f44138811106ee) (w 0x20403840838e46 0xde40fc854d0106 0x1842e84071800e 0x1a4c11780590107)))) (q (q (q (w 0x262441a88af02c2 0x7e40388a350fde 0x7a4041407184e2 0x22bc0b08693011a) (w 0x28d43f78989106a 0x9c400d80710416 0xc00781f9005a 0x37200dc03b001a)) (q (w 0x20d2016c7ad00ba 0x264369405d80ce 0x1740408085013e 0xc00783cb0bea) (w 0x6c3a1875f0076 0x17426e820a80bb 0x17600d874300ce 0x2624018807703f9))) (q (q (w 0x32c023406784e2 0x6c02e80670416 0x1c001800d0076 0x20d41178c908077) (w 0xec00f81fd115e 0x26240b0869300c2 0x1741388a350fde 0x36001800d0036)) (q (w 0x9f44a3805b00c9 0x1de4479877b0e26 0x207431a87ef0c7e 0x4843ad80c50f0a) (w 0x286c105401b801a 0x1c1f486f306ba 0x20744a8877d0196 0x10429b8780803f))))) (q (q (q (q (w 0x82a01dc54d0ef6 0x1d1404687f70136 0x1e1c16e80b1079e 0x7c41a801d0076) (w 0x1e143ad877b0e26 0x17d4001801b0efa 0x3409087ef0c7e 0x47c001c007001e)) (q (w 0x6e086888c801b 0x1df200fc023109a 0xee011884d0036 0xe001800d001e) (w 0xa92006c19701a5 0x52c3e0400f8356 0x11e38c87bb0e9a 0x52a007c223001d))) (q (q (w 0x1fac1fa87250fa6 0x261c61f8acd07ea 0x174023876280bb 0x19a42e2816a80bb) (w 0x1a6433183f307c2 0xf343b4830d00da 0x19e4c38c3e80cb 0x134a038c09d0701)) (q (w 0xd741e782fb0f96 0x183c02b8a9900a6 0x23cc31a86630102 0x26c4003881d00da) (w 0x41c090801d0656 0xb644b4405380be 0x2341e7846d015e 0x26c447983f307e2)))) (q (q (q (w 0x254433e844907b6 0x82c1b1881d1036 0x3ac02f810700a6 0xfd40f6405380be) (w 0x17c001898700af 0x14e02f80eb00a6 0x3c410181a90a61 0x740e683530a96)) (q (w 0xfd43ac87d30e4a 0x164c40d858d01b2 0x943e340778a86 0x3f403b87bb0e9a) (w 0x962118477094e 0x226c13689ab067d 0x1d541d0838f0a96 0x1fbc2fb871f0f9a))) (q (q (w 0x2a3c001881b0b1a 0x26c402380d9004a 0x960298107004a 0x20742c8898700e9) (w 0x17203ac20b07ea 0x14c00180250126 0x1d8c01c8064804b 0x109c2304039899a)) (q (w 0x2c413686850a46 0xf430781cd1202 0x2c040820b07ea 0x164429a80d911e6) (w 0x206c33e881d0c6a 0x1b433185430b26 0x1b7202ec0390006 0xdac1e2808b00aa))))))) (q (q (q (q (q (q (w 0x1d343c7839b096a 0x120a02ac00706ba 0x189402a820b06ce 0x13ec058850d0716) (w 0x1efc0e684171046 0x1743de87190e9a 0x206c33e858d0072 0x340a540398006)) (q (w 0xf4307832d001b 0x20406c881d0c6a 0x364005820b11e6 0x11c40e86350b22) (w 0x1b433180391362 0x2e0128053020e 0x1d643e9872508c1 0x17d42a388f307ea))) (q (q (w 0x38201cc07500ce 0x15bc0fe8223043e 0x1c644c387c704e2 0x1d8c3a687ef0bee) (w 0xc012800b0072 0x24da005c053020e 0x9616582cd0782 0x39401b82950209)) (q (w 0x31a41b88c3d025e 0x1b0c06f81b105fe 0x79c64c8a8f000e 0x41c02f85a100a2) (w 0xde001832b0016 0x5840d6852b0b99 0x9c451a856f02ce 0x1fbc2fb871f0fd6)))) (q (q (q (w 0x17c4d88037151e 0x7fc0714037803a 0x246420c80af0073 0x17c01b820b1036) (w 0x1442fa4037820e 0x8dc45b403d92aa 0x2a3c3b587eb04e2 0x1040838379007a)) (q (w 0xf6001800b006e 0x223408781e302cd 0x26c454780030fae 0x104083803d0416) (w 0x20d201bc01d006e 0x1194002402d805a 0x12cc2104005882e 0x21c1708a12807b))) (q (q (w 0x1f340a1854b0ce2 0x150c2c9881b0b1a 0xfa020c00d000e 0x2ac421a822508a2) (w 0x163409a813b0e36 0xf201fc81b1232 0x2e4c1858a8b0082 0x11dc00180f3098e)) (q (w 0x143ef403d800e 0xf400687d70f9a 0x24642a68535003a 0x1b4331881b0cfa) (w 0x40c01f80030846 0xdc005805f05ca 0xe2002c003020e 0x82c10a87510e1e))))) (q (q (q (q (w 0x17c01b8107000a 0x88c10f804a800b 0x1fac138856f118e 0x1fbc2fb871f0f9a) (w 0x1c746008724801b 0x3201cc1370276 0x1417289b1151e 0x15c2002c03700be)) (q (w 0x21fc1f4886b00d2 0x1c1bc83d5013e 0x21406587c2801b 0x341e286d307d2) (w 0x1c018837904f2 0x1b944bb8610801b 0x1fac3828333029a 0x52a012c0250286))) (q (q (w 0x19cc012803901a6 0x107c4c387ef00fe 0xc41e58019001a 0x1401b800b1272) (w 0x23c026400d8006 0x82c00c802585ca 0x3601b800b001a 0x255443b837f03c1)) (q (w 0x6404487588033 0xc4105874f07aa 0xb6c44680450bea 0x663a880310416) (w 0xc60ad8135016d 0xf61e280b30479 0x2ee406a80310411 0x44c6554031839a)))) (q (q (q (w 0xfc12084da807f 0x11611d896e8083 0x1502023c02705c9 0xe4402d81f508ae) (w 0x246412b84fb09ee 0x150c2c9881b0cfa 0x4c42f404b8102 0x1f6c1208443078a)) (q (w 0x1b8424f81290056 0x1a4c08387dd118a 0x82c40d867d0fde 0x13dc1c5836a8057) (w 0xac20b804d89f6 0x23c04284df0c4a 0x36440d867d0102 0xae01c81cd01aa))) (q (q (w 0xc420b8bd509ed 0xac5dc820905de 0x206c33e858d0072 0xdaa015c1cd01aa) (w 0x13dc241838b018e 0x1f5c38f841709f6 0x19f42c681cd0056 0x35406c81071036)) (q (w 0x82c047866a8057 0x9c01580318796 0x11c00e802f0bea 0xae00380cb020e) (w 0x261426f87bb0a09 0x189c6378719093e 0xbc06c802b1032 0xae08387ef0ce6)))))) (q (q (q (q (q (w 0x1c3ed84551885 0x143c22f807a80a7 0x1b8413a858500a6 0x1f5c10587c90fba) (w 0x4311804d082e 0x73444d81370976 0x9c1ea83cb118e 0x206c33e87ef0d12)) (q (w 0x136444940558416 0x7d40258585007a 0x105c27b8509085a 0x19f448c88c7039a) (w 0x12e41a80851036 0x26143dd83cf0a09 0x1fbc339849f07ea 0x110c00989bc80bb))) (q (q (w 0x204013803d0482 0x4c29b87f08027 0x1bac1fb870b0252 0x12c02e87c70fa6) (w 0x22c01780270072 0x2b4451f8835010a 0x204045808500aa 0xac4da88350416)) (q (w 0x164400e802f0bea 0x4e0838047103a 0x231414989a30d7d 0x281427d402b820e) (w 0x206c33e81cd082e 0x32c0138031000e 0x41c2fa802b000e 0xa4c4d186ba8057)))) (q (q (q (w 0xae06c802b05fa 0x117c558815909ad 0x1c042bb85850452 0x1f5c37080530bd2) (w 0x134213841708f2 0x4dc25d80010c46 0xf541e581cd1136 0x16343f78673004e)) (q (w 0x150c2c9881b0cfa 0x17a438040318416 0xf63de86e107ee 0x188c14083f70099) (w 0x142400081f50bde 0x226c20b813709ee 0x206c33e88c7039a 0x22c40e8591136a))) (q (q (w 0xd43e04001906a 0xf40008547151e 0x20404580850062 0xac4da88350416) (w 0x164433180130a9a 0xa5c023881d02f2 0xbc08385f5004e 0x17a44624013803a)) (q (w 0x41c009801d06d2 0x2134047851e8057 0x8c40e89510606 0xae01580270026) (w 0x1caa018c08f00d5 0x8744e981c30082 0xc0c011884d007e 0x206c2c685f5004e))))) (q (q (q (q (w 0x9c181802b0062 0x4c0898023109a 0x44c4458107003a 0x74028801d0026) (w 0x4e00e800716ca 0x17c00980451362 0xae1e5820a8027 0x13ec1ae83ef0d31)) (q (w 0xc6003881b0cfa 0x2c3a01ac00707d1 0x1c5d0403d800e 0x1160038678807f) (w 0x72003c0070b1d 0x5ec00e4047836a 0x136469801c8097 0x72028ca590039))) (q (q (w 0x2c5400e40539612 0x1961fd801c80ab 0x72003c0070039 0x10400e406791f2) (w 0x106011884c803b 0x1a6216842709ed 0x1ae00980050eb5 0x32fa036c1830fb9)) (q (w 0x32fc03540758026 0x4c001406b8026 0x2494014800080ef 0x484009877d0efe) (w 0x1ac00980050a9a 0x127c05880208003 0x1df43c387810efe 0x863f786730e26)))) (q (q (q (w 0x401080130009 0x4c03581cd00d2 0x6090881b0cfa 0x121406881350905) (w 0x13dc0e680410a86 0x19f420b84fb06ce 0x1d402081cd1036 0x4c0008c7907a2)) (q (w 0xacc3eb40018242 0x1de4357877e8043 0xa63be87870f02 0x1e2000c1070001) (w 0x4b2034c00103f2 0x13603b8069009a 0x14d40d780a70aa5 0x1d6c3b2871100ee))) (q (q (w 0x3c3b480010026 0x1d6c09087ef0bee 0x1343b8876b0026 0x4c006406980ea) (w 0x1d600980c080d7 0x5943e784010961 0x14d42f0841d07fa 0x1e1c3bf878100ee)) (q (w 0x1d43f786730082 0x1e60098121009a 0x2c1e5806d01f5 0x13400081f90026) (w 0x1b609085f500f2 0xe405d8a750aad 0x9c403085430b26 0x15bc111821f0d26))))))))) (q (q (q (q (q (q (w 0xaa01cc7ef0bee 0xe438f8627012a 0x9c42b7806103fa 0x1a400081f900da) (w 0x17d403c80770a6a 0x1343f786930bee 0x603c806b0242 0x17c000811f00f1)) (q (w 0x4c00287448003 0x3400c40058002 0x4c3a280030016 0xdc03a40038002) (w 0x1600980050017 0x1400180130015 0x4c00d83d08007 0x1f410c40058082))) (q (q (w 0x14001400b812e 0x40018303019a 0xe125800180be 0x260c002ccef0001) (w 0x260c000400d8002 0x1204184803e8027 0xc420b87dd093e 0x39c1a281c311c2)) (q (w 0x206c33e86a30cca 0x184c3f840198002 0x236c422401b8fb6 0x1d4c3f187e508c6) (w 0x1a62015c7ef0d12 0x1a8c4148417192e 0xe620287dc806f 0x1fa201bc97d006e)))) (q (q (q (w 0x30c01b801b8036 0x660b4802f0032 0x3d401682010061 0x1e1c3ee8227082e) (w 0x1a8c41483d50eb2 0x3c2a9402d8006 0x1a443a8877d0f92 0x17dc053802d0c26)) (q (w 0x2264431402d8fde 0xd741ed802d0042 0xdc06180e7006a 0xac00d881b0cfa) (w 0xba4019402d8002 0x6c016804107a2 0x20a40b480190056 0x28bc00040198d46))) (q (q (w 0x3d405e898a805b 0x20a43f7867308a6 0xc64be80390d46 0xbc01680c312fe) (w 0xe6090800d0032 0x1a442b6811b0eb1 0xfc13584a2807f 0xac00c87ef0bee)) (q (w 0xba41e8404d8002 0x1a8c414804d0082 0x1014061404d8056 0x13403287f101ce) (w 0x2eb2026c0010032 0xcc08d897501ce 0x1d5403987810fd2 0x3400c8039009a))))) (q (q (q (q (w 0x409087ef0bee 0x9a427680348033 0x18c36140358002 0x2a3c3aa80850dca) (w 0x1401a80cb106a 0x200cc019003a 0xa14000403981ce 0x1861338000809b)) (q (w 0x2031c2650001 0x9a40004069851a 0x1b6001816a80d7 0x2039c1db0001) (w 0x2324000404b8096 0x1de49e800080eb 0x203cc9ef0001 0xc271407b9102))) (q (q (w 0x146028800080fb 0x9fa03fc8a30001 0x2a6c00040818006 0x5e00b80008107) (w 0x2042c93f0001 0x2e4000405580aa 0x22624b8000810f 0x2046c0ad0001)) (q (w 0x1940004091848e 0x1e003800080cb 0x2033c0670001 0x4400040938706) (w 0xe001828a8003 0x16402d83d309f5 0x2a3c62d40118116 0x1400980350072)))) (q (q (q (w 0xe420b8044806b 0x1245f483d10436 0x1400980350066 0x48435186650032) (w 0x6601280fa8027 0x64012ca8f0001 0x1bfc02140138026 0x2d7438487010dda)) (q (w 0x2440168119095a 0x89c3d640198046 0x1ac04781c30076 0x640988be90072) (w 0x4c1818041000a 0x740418be88033 0x4e0098019000a 0x4c00cca8f002d))) (q (q (w 0x9ac3488006805b 0x5c04280630436 0x9c0988be90072 0x1c1748072800f) (w 0x20a402480170262 0xb41e880410d46 0x1e0908013004e 0x1d4005804b0155)) (q (w 0x2fa4003823f0106 0x4c013802d18a2 0xf4346400780be 0xfc08d87548017) (w 0xb607c8ad08027 0x206c33e8a8f11c1 0x1d640078080806b 0xd40f58139093e)))))) (q (q (q (q (q (w 0x17f401b8013147e 0x1a8c33280290a86 0xac4cd842b0036 0x46c03c874c801f) (w 0x17f413580691736 0x14dc3be40138a86 0x4c032401b8ef6 0x1c034807b17d2)) (q (w 0xf42009c00500c2 0xa610d80331686 0x1f62015c00500ed 0x1c567802b04aa) (w 0x18413580650026 0x1dc014402b800a 0x4c00280650056 0x44da82768027))) (q (q (w 0x238c02840018eaa 0xb436140299596 0x128415581a9008e 0x19cc01880c3009a) (w 0xbc00688930fde 0x4c2118029000a 0x4403e402b800e 0xac006800f106a)) (q (w 0x108c40d867d0052 0x3600980cb000e 0x3e00680250121 0x153400d82f505c9) (w 0x17d42a1883b0002 0x484006800f03e6 0x3e00380130196 0x1fec02e81d50f8d)))) (q (q (q (w 0x1a8c414881d08a6 0x1fc200dc8350116 0x22c00d872300ba 0x2b3c568804f106a) (w 0x150c41d8001001e 0x1c00681210bea 0x102000c0130196 0xc0c043800d80de)) (q (w 0x7140218618801f 0x19943e78b6b093e 0x1f5a009c0410d46 0x3240048013003e) (w 0x1fbc344800f0092 0xc0c00680910082 0x600380010046 0x2a3c01080030fbd))) (q (q (w 0x48407580d70013 0x3aa007c6a30cca 0x3c08880110012 0x19942a1883b0242) (w 0x261c40d867d0d46 0xa004c0070002 0x1f9400a841709e2 0x108c02a87c70fba)) (q (w 0x1b2001c6a30cca 0xff44c284590b8a 0x1efc2008613093e 0x19cc3dd87c10f7a) (w 0x15400183f50fde 0x15c05a40038846 0x2b3c01280fb011e 0xe00380090006))))) (q (q (q (w 0xc181801d0019 0x4c2000c05f0002 0x10402483d105d2 0x20a401380170032) (w 0x23401e40038d46 0x2db40b48ce28013 0x19943ed87c50fc6 0x1c00180090d46)) (q (w 0x14ca001c1210002 0x14c038800b00ce 0x1cc044807f1042 0x1c09085f50006) (w 0x6400040038002 0xc3434b400980be 0xf4463f82db06c6 0x48400480410092))) (q (w 0x260008027000e 0x21dc002809315f9 0x1cc00381210bea 0x41c00080030012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h44 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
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
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1355,(R u48 (R u46 Z2343 46) 48),Z3632⟩,⟨Z512,(R Z1526 u22 22),(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R Z720 u110 110),(R u98 Z1839 98),Z2948,Z3955⟩,⟨Z1069,Z2112,Z3319,Z4075⟩⟩,⟨⟨Z172,Z1398,(R (R Z2537 u81 81) u114 114),Z3697⟩,⟨(R Z559 u79 79),(R Z1629 u31 31),Z2761,Z3883⟩,⟨(R u48 Z790 48),(R u46 (R u34 Z1910 34) 46),Z2990,Z4011⟩,⟨(R Z1178 u71 71),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3439,Z4098⟩⟩,⟨⟨(R u86 Z293 86),Z1439,Z2632,Z3759⟩,⟨Z613,(R u98 (R u65 Z1695 65) 98),(R u127 Z2837 127),(R Z3913 u8 8)⟩,⟨Z917,Z2011,Z3111,(R Z4033 u23 23)⟩,⟨Z1228,Z2257,Z3505,Z4129⟩⟩,⟨⟨(R u1 Z426 1),Z1490,Z2670,Z3801⟩,⟨Z651,Z1781,Z2904,Z3934⟩,⟨(R u18 Z981 18),Z2067,(R (R Z3229 u110 110) u128 128),Z4054⟩,⟨(R (R Z1282 u81 81) u90 90),Z2315,Z3578,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1367 u31 31) u59 59),(R u46 Z2349 46),Z3639⟩,⟨Z522,(R u86 Z1534 86),Z2732,Z3858⟩,⟨(R u15 Z725 15),Z1852,(R (R Z2961 u123 123) u125 125),Z3959⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u46 (R u34 Z2122 34) 46),Z3327,Z4081⟩⟩,⟨⟨(R u65 Z225 65),Z1403,(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨(R Z588 u44 44),(R (R Z1655 u95 95) u128 128),(R Z2779 u22 22),(R Z3895 u8 8)⟩,⟨Z815,(R u98 Z1932 98),Z2997,(R Z4018 u23 23)⟩,⟨Z1182,Z2198,Z3463,Z4102⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1446 u84 84) u90 90),(R Z2642 u123 123),Z3763⟩,⟨Z617,(R u98 Z1732 98),(R u127 Z2850 127),(R Z3917 u8 8)⟩,⟨Z960,(R u39 Z2017 39),(R (R Z3120 u123 123) u128 128),Z4037⟩,⟨Z1242,Z2269,Z3524,Z4141⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2679,Z3810⟩,⟨Z663,Z1799,(R Z2910 u128 128),Z3938⟩,⟨Z1023,Z2083,(R u63 Z3265 63),Z4060⟩,⟨(R u18 Z1290 18),(R (R Z2325 u110 110) u125 125),Z3589,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1381,(R u48 (R u46 Z2450 46) 48),Z3654⟩,⟨(R Z536 u3 3),(R u86 Z1541 86),Z2745,Z3868⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1886,Z2968,Z3985⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2151 98),Z3337,Z4089⟩⟩,⟨⟨(R u65 Z238 65),Z1411,Z2597,Z3735⟩,⟨Z596,Z1659,Z2787,(R Z3901 u8 8)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1944 98),(R (R Z3016 u90 90) u114 114),(R Z4023 u23 23)⟩,⟨(R u86 Z1211 86),Z2214,Z3489,Z4119⟩⟩,⟨⟨Z405,Z1455,Z2647,Z3774⟩,⟨(R u15 Z622 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2875,Z3923⟩,⟨(R (R Z964 u81 81) u84 84),Z2053,(R u46 Z3196 46),Z4044⟩,⟨Z1254,(R Z2274 u112 112),Z3553,Z4149⟩⟩,⟨⟨(R u65 Z450 65),Z1504,(R (R Z2696 u84 84) u114 114),Z3823⟩,⟨(R Z667 u79 79),(R Z1824 u44 44),Z2921,Z3944⟩,⟨(R u86 Z1052 86),Z2091,(R u63 Z3269 63),Z4064⟩,⟨(R u18 Z1303 18),(R u48 (R u46 Z2330 46) 48),Z3601,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),Z2511,Z3680⟩,⟨Z547,Z1617,(R Z2751 u125 125),Z3878⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1900 u103 103),Z2977,Z3997⟩,⟨Z1159,(R Z2166 u110 110),Z3424,Z4094⟩⟩,⟨⟨(R u86 Z276 86),Z1418,(R (R Z2620 u55 55) u59 59),Z3747⟩,⟨Z606,(R u34 (R u1 Z1669 1) 34),(R u86 Z2794 86),(R Z3907 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 (R u7 Z1962 7) 39),(R (R Z3092 u44 44) u59 59),(R Z4029 u23 23)⟩,⟨Z1218,(R Z2221 u123 123),Z3496,Z4123⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2655,Z3791⟩,⟨(R u15 Z634 15),Z1754,(R Z2883 u55 55),Z3927⟩,⟨(R u18 Z971 18),(R (R Z2061 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),Z4049⟩,⟨Z1273,(R u46 Z2283 46),Z3572,Z4155⟩⟩,⟨⟨Z486,Z1513,Z2707,Z3830⟩,⟨(R u46 Z690 46),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z3948⟩,⟨(R u86 Z1059 86),Z2102,(R u63 Z3273 63),Z4069⟩,⟨Z1341,(R u46 Z2335 46),Z3616,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1363 u31 31) u59 59),(R u48 (R u46 Z2344 46) 48),Z3633⟩,⟨(R u15 Z513 15),(R u86 Z1528 86),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨(R Z721 u110 110),(R u98 Z1840 98),Z2958,Z3956⟩,⟨(R Z1075 u81 81),Z2114,Z3321,Z4076⟩⟩,⟨⟨Z185,Z1399,(R (R Z2538 u81 81) u114 114),Z3703⟩,⟨Z565,(R Z1630 u31 31),Z2767,Z3884⟩,⟨(R u48 Z793 48),(R u34 Z1911 34),Z2991,Z4013⟩,⟨(R (R Z1179 u71 71) u95 95),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3445,Z4099⟩⟩,⟨⟨Z392,(R (R Z1441 u84 84) u90 90),Z2633,Z3760⟩,⟨Z614,(R u34 Z1719 34),(R u127 Z2841 127),(R Z3914 u8 8)⟩,⟨Z926,(R u48 (R u39 Z2013 39) 48),Z3112,Z4034⟩,⟨Z1235,Z2258,Z3506,Z4130⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1495 u95 95) u125 125),Z2671,Z3803⟩,⟨Z652,Z1792,(R Z2906 u128 128),Z3935⟩,⟨(R u18 Z982 18),Z2076,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4055⟩,⟨(R (R Z1283 u81 81) u90 90),Z2317,Z3579,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1369,(R u46 Z2354 46),Z3641⟩,⟨(R u15 Z524 15),(R u86 Z1535 86),Z2733,Z3860⟩,⟨(R u15 (R u7 Z726 7) 15),(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z3960⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2125 34),Z3328,Z4082⟩⟩,⟨⟨(R u65 Z226 65),Z1404,(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨(R Z590 u44 44),(R (R Z1656 u95 95) u128 128),Z2781,(R Z3896 u8 8)⟩,⟨Z817,(R u98 Z1937 98),Z3003,(R Z4019 u23 23)⟩,⟨Z1200,Z2201,Z3465,Z4114⟩⟩,⟨⟨(R Z402 u71 71),Z1447,(R Z2644 u123 123),Z3764⟩,⟨Z618,(R u98 Z1735 98),(R Z2855 u103 103),Z3918⟩,⟨Z961,(R u48 (R u39 Z2019 39) 48),(R (R Z3122 u123 123) u128 128),Z4039⟩,⟨Z1247,(R Z2270 u112 112),Z3525,Z4143⟩⟩,⟨⟨(R u65 Z446 65),Z1500,Z2681,Z3813⟩,⟨Z664,(R u34 Z1800 34),(R Z2911 u128 128),Z3939⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),Z2086,(R u63 Z3266 63),Z4061⟩,⟨(R u18 Z1293 18),(R (R Z2326 u110 110) u125 125),Z3591,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1388 u95 95),(R u48 (R (R Z2460 u44 44) u47 47) 48),Z3661⟩,⟨Z541,Z1542,(R Z2747 u125 125),Z3873⟩,⟨Z777,Z1887,Z2969,Z3987⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2152 98),Z3339,Z4091⟩⟩,⟨⟨(R u65 Z239 65),Z1412,(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z597,(R u34 (R u1 Z1663 1) 34),(R u86 Z2788 86),(R Z3903 u8 8)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1950 98),(R (R Z3017 u90 90) u114 114),(R Z4024 u23 23)⟩,⟨(R u86 Z1212 86),(R Z2217 u123 123),Z3491,Z4120⟩⟩,⟨⟨Z406,Z1464,Z2652,Z3784⟩,⟨Z628,Z1746,Z2878,Z3924⟩,⟨(R (R Z965 u81 81) u84 84),Z2056,(R u46 Z3197 46),Z4045⟩,⟨Z1256,(R Z2275 u112 112),Z3559,Z4151⟩⟩,⟨⟨(R u65 Z452 65),Z1506,(R (R Z2697 u84 84) u114 114),Z3826⟩,⟨(R Z668 u79 79),(R u98 Z1826 98),Z2922,Z3945⟩,⟨(R u86 Z1053 86),Z2093,(R u63 (R u48 Z3270 48) 63),Z4065⟩,⟨(R u18 Z1305 18),(R u48 (R u46 Z2331 46) 48),Z3602,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z1393 u95 95) u123 123),Z2512,Z3683⟩,⟨Z548,Z1618,(R Z2752 u125 125),Z3880⟩,⟨(R u15 Z783 15),(R Z1901 u103 103),Z2978,Z4005⟩,⟨Z1168,Z2170,Z3432,Z4095⟩⟩,⟨⟨(R u86 Z281 86),Z1426,Z2623,Z3749⟩,⟨Z607,(R u98 (R u65 Z1689 65) 98),(R u86 Z2795 86),(R Z3908 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 (R u7 Z1965 7) 39),(R Z3093 u59 59),(R Z4030 u23 23)⟩,⟨(R u86 Z1222 86),(R Z2222 u123 123),Z3498,Z4125⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),Z2656,Z3794⟩,⟨Z637,(R u39 Z1763 39),(R Z2884 u55 55),Z3929⟩,⟨(R u18 Z972 18),(R (R Z2062 u103 103) u112 112),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4050⟩,⟨Z1274,(R u46 Z2285 46),Z3574,Z4156⟩⟩,⟨⟨Z498,Z1516,Z2719,Z3835⟩,⟨Z702,(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨Z1063,Z2103,(R u63 (R u48 Z3274 48) 63),Z4071⟩,⟨Z1343,(R u46 Z2339 46),Z3618,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1364 u31 31) u59 59),(R u48 (R u46 Z2345 46) 48),Z3635⟩,⟨(R u15 Z518 15),Z1529,Z2727,Z3849⟩,⟨(R Z722 u110 110),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z3957⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2115,Z3323,Z4077⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1400,(R (R Z2539 u81 81) u114 114),Z3706⟩,⟨Z571,(R Z1631 u31 31),(R Z2776 u22 22),Z3885⟩,⟨(R u48 Z796 48),(R u46 (R u34 Z1916 34) 46),Z2992,Z4015⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R Z2196 u47 47) u59 59),Z3460,Z4100⟩⟩,⟨⟨Z396,(R (R Z1442 u84 84) u90 90),Z2636,Z3761⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R u127 Z2843 127),(R Z3915 u8 8)⟩,⟨(R (R Z938 u3 3) u23 23),(R u39 Z2014 39),(R (R Z3118 u123 123) u128 128),Z4035⟩,⟨Z1236,Z2259,Z3517,Z4131⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1496 u95 95) u125 125),Z2673,Z3806⟩,⟨Z653,(R Z1794 u103 103),(R Z2907 u128 128),Z3936⟩,⟨(R u18 Z983 18),Z2077,(R u127 Z3260 127),Z4057⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2323 u110 110) u125 125),Z3582,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1370,(R u127 Z2420 127),Z3644⟩,⟨(R u15 Z525 15),Z1536,Z2736,Z3861⟩,⟨(R u15 (R u7 Z729 7) 15),(R u39 Z1866 39),Z2965,(R Z3981 u23 23)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u46 (R u34 Z2134 34) 46),Z3333,Z4083⟩⟩,⟨⟨(R u65 Z227 65),Z1406,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨Z593,(R (R Z1657 u95 95) u128 128),Z2782,(R Z3898 u8 8)⟩,⟨Z820,(R u98 Z1938 98),(R (R Z3013 u90 90) u114 114),(R Z4020 u23 23)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),Z2207,Z3467,Z4116⟩⟩,⟨⟨(R Z403 u71 71),Z1452,(R Z2645 u123 123),Z3765⟩,⟨(R u15 Z619 15),(R u98 Z1736 98),Z2859,Z3920⟩,⟨Z962,(R u48 Z2025 48),Z3177,Z4040⟩,⟨Z1248,(R Z2271 u112 112),Z3545,Z4145⟩⟩,⟨⟨(R u65 Z447 65),Z1501,Z2690,Z3816⟩,⟨(R Z665 u79 79),(R u34 Z1802 34),Z2912,Z3941⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2088,(R u63 (R u48 Z3267 48) 63),Z4062⟩,⟨(R u18 Z1297 18),(R (R Z2327 u110 110) u125 125),Z3596,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),Z2488,Z3668⟩,⟨Z542,(R u86 Z1546 86),(R Z2748 u125 125),Z3874⟩,⟨(R u15 Z778 15),Z1888,Z2971,Z3990⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2157 98),Z3341,Z4092⟩⟩,⟨⟨(R Z244 u71 71),Z1413,(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),(R u86 Z2789 86),(R Z3904 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1955 u110 110),Z3071,(R Z4026 u23 23)⟩,⟨Z1216,(R Z2219 u123 123),Z3493,Z4121⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1469 u31 31) u61 61),Z2653,Z3787⟩,⟨(R u15 Z630 15),(R u39 Z1751 39),(R Z2880 u55 55),Z3925⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2058 u103 103) u112 112),(R Z3199 u61 61),Z4046⟩,⟨Z1259,Z2276,Z3560,Z4153⟩⟩,⟨⟨Z455,Z1507,(R (R Z2699 u84 84) u114 114),Z3827⟩,⟨(R Z670 u79 79),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3946⟩,⟨(R u86 Z1057 86),Z2094,(R u63 Z3271 63),Z4066⟩,⟨(R u18 Z1306 18),(R u48 (R u46 Z2332 46) 48),Z3613,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z141,Z1394,Z2513,Z3684⟩,⟨Z554,Z1623,Z2753,Z3881⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z1904 u103 103),Z2981,Z4007⟩,⟨(R (R Z1176 u71 71) u95 95),Z2185,Z3434,Z4096⟩⟩,⟨⟨(R u86 Z287 86),Z1427,Z2624,Z3756⟩,⟨Z610,(R u98 (R u65 Z1692 65) 98),(R u86 Z2799 86),(R Z3910 u8 8)⟩,⟨(R u18 Z891 18),(R u39 (R u7 Z1971 7) 39),(R (R Z3094 u44 44) u59 59),(R Z4031 u23 23)⟩,⟨(R u86 Z1223 86),Z2252,Z3500,Z4127⟩⟩,⟨⟨(R u1 Z423 1),Z1478,Z2664,Z3799⟩,⟨(R Z643 u5 5),(R Z1770 u3 3),Z2898,Z3930⟩,⟨(R u18 Z973 18),Z2064,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4051⟩,⟨Z1277,(R (R Z2302 u47 47) u61 61),Z3575,Z4157⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z1521 u22 22),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z718,(R u98 Z1837 98),Z2946,Z3951⟩,⟨Z1064,Z2106,Z3317,Z4073⟩,⟨Z1344,(R u48 (R u46 Z2341 46) 48),Z3619,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1366 u31 31) u59 59),(R u46 Z2348 46),Z3637⟩,⟨(R u15 Z519 15),Z1530,Z2729,Z3854⟩,⟨(R Z723 u110 110),Z1850,(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2117,Z3325,Z4078⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1401,(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨(R Z587 u44 44),(R (R Z1654 u95 95) u128 128),(R Z2778 u22 22),Z3886⟩,⟨Z814,(R u46 (R u34 Z1922 34) 46),Z2994,(R Z4017 u23 23)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2197,Z3462,Z4101⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1444 u84 84) u90 90),(R Z2641 u123 123),Z3762⟩,⟨Z616,(R u98 Z1730 98),(R u127 Z2847 127),(R Z3916 u8 8)⟩,⟨(R (R Z940 u3 3) u23 23),(R u48 (R u39 Z2016 39) 48),(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨Z1241,Z2265,Z3521,Z4132⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1497 u95 95) u125 125),Z2678,Z3809⟩,⟨Z654,(R Z1795 u103 103),(R Z2909 u128 128),Z3937⟩,⟨(R u18 Z985 18),Z2080,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4059⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2324 u110 110),Z3586,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1375,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3651⟩,⟨(R u15 Z531 15),(R u86 Z1540 86),Z2738,Z3866⟩,⟨(R u15 (R u7 Z735 7) 15),(R Z1877 u5 5),Z2966,Z3983⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2145 98),Z3335,Z4084⟩⟩,⟨⟨(R u65 Z237 65),Z1407,Z2594,Z3722⟩,⟨Z594,(R Z1658 u128 128),(R u86 Z2783 86),(R (R Z3900 u8 8) u23 23)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1943 98),(R (R Z3015 u90 90) u114 114),(R Z4021 u23 23)⟩,⟨(R u86 Z1210 86),Z2209,Z3488,Z4118⟩⟩,⟨⟨(R Z404 u71 71),Z1453,(R Z2646 u123 123),Z3773⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),Z2872,(R Z3922 u23 23)⟩,⟨Z963,(R u48 Z2028 48),(R u46 Z3194 46),Z4042⟩,⟨Z1251,(R Z2272 u112 112),Z3546,Z4147⟩⟩,⟨⟨(R u65 Z449 65),Z1503,(R (R Z2695 u84 84) u114 114),Z3817⟩,⟨(R Z666 u79 79),(R u34 Z1811 34),Z2920,(R Z3943 u23 23)⟩,⟨(R u86 Z1051 86),Z2089,(R u63 Z3268 63),Z4063⟩,⟨(R u18 Z1299 18),(R Z2328 u125 125),Z3598,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),Z2499,Z3670⟩,⟨Z546,Z1606,(R Z2750 u125 125),Z3875⟩,⟨(R u15 Z780 15),Z1898,Z2972,Z3995⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2163 98),Z3357,Z4093⟩⟩,⟨⟨Z275,Z1415,(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),Z2793,(R Z3905 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1959 39),Z3086,(R Z4028 u23 23)⟩,⟨Z1217,(R Z2220 u123 123),Z3495,Z4122⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2654,Z3789⟩,⟨(R u15 Z631 15),(R u39 Z1752 39),(R Z2881 u55 55),Z3926⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2059 u103 103) u112 112),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4048⟩,⟨Z1260,(R u46 Z2281 46),Z3564,Z4154⟩⟩,⟨⟨Z469,Z1510,Z2700,Z3829⟩,⟨Z671,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨(R u86 Z1058 86),Z2096,(R u63 (R u48 Z3272 48) 63),Z4068⟩,⟨Z1311,(R u48 (R u46 Z2333 46) 48),Z3614,Z1311⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1395,Z2525,Z3686⟩,⟨Z558,(R Z1628 u31 31),Z2755,Z3882⟩,⟨(R u48 (R u15 Z787 15) 48),Z1905,Z2989,Z4009⟩,⟨(R Z1177 u95 95),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3437,Z4097⟩⟩,⟨⟨Z288,Z1430,Z2630,Z3758⟩,⟨Z612,(R u98 (R u65 Z1694 65) 98),(R u127 Z2834 127),(R Z3912 u8 8)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3096 u44 44) u59 59),(R Z4032 u23 23)⟩,⟨(R u86 Z1224 86),Z2253,Z3503,Z4128⟩⟩,⟨⟨(R u1 Z424 1),Z1479,Z2665,Z3800⟩,⟨Z650,Z1780,Z2901,Z3932⟩,⟨(R u18 Z974 18),Z2065,(R (R Z3228 u110 110) u125 125),Z4052⟩,⟨Z1280,Z2313,Z3577,Z4158⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z1525 u22 22),(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R Z719 u110 110),(R u98 Z1838 98),Z2947,Z3953⟩,⟨Z1065,Z2109,Z3318,Z4074⟩,⟨Z1349,(R u48 (R u46 Z2342 46) 48),Z3620,Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
