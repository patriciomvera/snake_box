import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 16913031292) (lf 286731) (lf 286731)) (lf 7046832169) (lf 7047094345) (lf 139104933028053)) (node (lf 1171471) (lf 96768768655502) (lf 16309182611) (lf 3162411)) (node (lf 47832447000599) (lf 16443154581) (lf 12839492372788570325020) (lf 136349106503696)) (node (lf 213006) (lf 12550815898) (lf 58830449360938) (lf 102266258800686))) (node (node (node (lf 1543626759) (lf 15435874405) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 7181262859) (lf 136905641238713)) (node (lf 95667109314694) (lf 11879702697) (lf 14564368533) (lf 3195205)) (node (lf 88520954929301) (lf 100617260679318) (lf 106993846205060452603936802) (lf 128653061865496)) (node (lf 1400995) (lf 95509714816837451367415836) (lf 15906726061) (lf 13087719478))) (node (node (node (lf 9740205152083120300038) (lf 136355683172466) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 6862972516324592599178) (lf 13758980237) (lf 139104664527069)) (node (lf 7674638247921714299016) (lf 32439284424723) (lf 53332287348809) (lf 3342691)) (node (lf 1269787) (lf 94300641436780481642561560) (lf 57731273482279) (lf 126454307012636)) (node (lf 1368103) (lf 581699) (lf 1990771) (lf 15369453626))) (node (node (lf 13624254603) (lf 15906218125) (lf 1712209) (lf 3326217)) (node (lf 12013756563) (lf 8929061901273753084066) (lf 136354006106264) (lf 85771570872336)) (node (lf 837755303000948874) (lf 136901614182553) (lf 16712016103) (lf 704547)) (node (lf 127004935774343) (lf 1876173) (lf 68727597867123) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 15435874390) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 14027399367) (lf 9298276040563618513076)) (node (lf 139279) (lf 26941189365777) (lf 6241820755) (lf 3178801)) (node (lf 3691175943) (lf 31339772796951) (lf 14832738461) (lf 10939990040)) (node (lf 106113677893785) (lf 35738222026797) (lf 129207851638955) (lf 11677646894))) (node (node (node (lf 4764917767) (lf 16242221170) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 1053954476615417994) (lf 136905573990584)) (node (lf 360314359609671692) (lf 106114751766673) (lf 48934106587207) (lf 3342661)) (node (lf 101715631349909) (lf 35737953558569) (lf 8634112179769926238370) (lf 10469269532)) (node (lf 434221) (lf 35738154893360) (lf 16980484269) (lf 15369420854))) (node (node (lf 110511187435657) (lf 1417261) (lf 15906611405) (lf 16980476124)) (node (lf 1204243) (lf 92487031301390908245950482) (lf 48934106505241) (lf 3342697)) (node (lf 32437539397651) (lf 106115288719529) (lf 56631426072614) (lf 138548935098396)) (node (lf 30239724199943) (lf 1630403) (lf 63779392733234) (lf 136351925076026))) (node (node (lf 11476885643) (lf 26941189316623) (lf 6510223377) (lf 3326235)) (node (lf 46732801122323) (lf 1482805) (lf 1810587) (lf 100065222246416)) (node (lf 414364153013288972) (lf 9150449853405299277976) (lf 136904835915945) (lf 1335397)) (node (lf 127005875298439) (lf 5839069255) (lf 68727329415221) (lf 1597536)))) (node (node (node (node (lf 1335435) (lf 16912449622) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 14564335817) (lf 2039929)) (node (lf 3154239499) (lf 35737416572945) (lf 5973385237) (lf 3326259)) (node (lf 100615582834835) (lf 30790016876566) (lf 1135028616360984732) (lf 105563317338136)) (node (lf 105563922071696) (lf 33539064438813) (lf 129207784521898) (lf 126455514972206))) (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 7315497035) (lf 68727329366109)) (node (lf 114908697059469) (lf 12953460905) (lf 48384350765126) (lf 3277139)) (node (lf 119309428007061) (lf 66524279136297) (lf 860261) (lf 102265050841116)) (node (lf 1482915) (lf 106115288670369) (lf 15906709713) (lf 136351656640566))) (node (node (lf 1812045835) (lf 3288702989) (lf 5436432455) (lf 3195139)) (node (lf 3422773267) (lf 133602945179827) (lf 66526963769417) (lf 3285391)) (node (lf 10404224881745549475850) (lf 136901614297257) (lf 1044962122311188646) (lf 12215148598)) (node (lf 88858040197222780681601030) (lf 11953940565911115726914) (lf 134706483716275) (lf 12885606464))) (node (node (lf 95118293049483) (lf 26391433527310) (lf 14027399313) (lf 3260709)) (node (lf 117108525703317) (lf 7852204085) (lf 1663131) (lf 13087408144)) (node (lf 720662262378037388) (lf 33539064422427) (lf 136904835670185) (lf 15704809578)) (node (lf 8486322021408760414342) (lf 6912794631) (lf 112434676543674628493180980) (lf 15436636262)))) (node (node (node (node (lf 873787397950750854) (lf 15704342624) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747504683) (lf 15638012041) (lf 66528238960696)) (node (lf 385039) (lf 97318524526737) (lf 16443416787) (lf 3326265)) (node (lf 1253401) (lf 100617327796375) (lf 6510313552) (lf 10201333784)) (node (lf 352291) (lf 68723839311925) (lf 13429720636300764741676) (lf 138550143057966))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 7315628109) (lf 68727262249052)) (node (lf 114910844559501) (lf 1466419) (lf 1777753) (lf 3293533)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 1908965) (lf 10469687324)) (node (lf 1482925) (lf 12953452704) (lf 15839592624) (lf 13087752250))) (node (node (lf 5033385995) (lf 11611234445) (lf 5369315398) (lf 3326211)) (node (lf 12013707411) (lf 133603213631667) (lf 136903761928345) (lf 3252619)) (node (lf 10537361547) (lf 136901614280857) (lf 66527500755017) (lf 12886237248)) (node (lf 96218610196615) (lf 1679561) (lf 134156727894194) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 97318524510351) (lf 63227757748243) (lf 3211559)) (node (lf 1677910035) (lf 12416622771) (lf 53332555767837) (lf 15369109520)) (node (lf 990878240020267148) (lf 32989308600346) (lf 59930565173291) (lf 16644333688)) (node (lf 2751782921) (lf 5436416071) (lf 136905641320629) (lf 16241942642))))) (node (node (node (node (node (lf 286739) (lf 786518) (lf 286739) (lf 286739)) (lf 7046897705) (lf 5436416009) (lf 139104933028021)) (node (lf 1140973575) (lf 96218677297294) (lf 1089987672217763986) (lf 3244331)) (node (lf 3691175955) (lf 1098979476296319124) (lf 16980353237) (lf 138548129792016)) (node (lf 180238) (lf 12550750362) (lf 130307900334283) (lf 105564793733166))) (node (node (node (lf 2617368583) (lf 15436914790) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 12175328511995280900106) (lf 136905641107641)) (node (lf 1187857) (lf 106114751783057) (lf 16443482325) (lf 3227973)) (node (lf 119307280507029) (lf 1515577) (lf 106994141352965631956762658) (lf 133051108442136)) (node (lf 1466531) (lf 95509714830349899516968988) (lf 139104127639757) (lf 12214517814))) (node (node (node (lf 9740205152083657170950) (lf 138554706460786) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8633859947400709554314) (lf 14832771277) (lf 139104597410012)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 66526963769431) (lf 3178857)) (node (lf 1946378259) (lf 106115288719541) (lf 57181517660230) (lf 128653330300956)) (node (lf 30239724216359) (lf 614467) (lf 64329148555315) (lf 126456320278586))) (node (node (lf 10403045515) (lf 1062946280693907596) (lf 6510223437) (lf 3277077)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 1117012018828214424) (lf 9663963152)) (node (lf 1286173) (lf 7084382990303170461848) (lf 15638257865) (lf 1335382)) (node (lf 100617059360903) (lf 1876181) (lf 66528306159701) (lf 704579)))) (node (node (node (node (lf 1335431) (lf 15704342614) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 14564270279) (lf 9150688575524852891828)) (node (lf 3154255887) (lf 35737416622121) (lf 7852433491) (lf 3244337)) (node (lf 5838659591) (lf 31339772698647) (lf 16980353181) (lf 95667712540696)) (node (lf 106113677893777) (lf 35738222026781) (lf 129758144512202) (lf 11677728814))) (node (node (node (lf 4765048839) (lf 16643981413) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 1679437) (lf 136904768684216)) (node (lf 360314359609671688) (lf 12953460909) (lf 48934106587159) (lf 3244363)) (node (lf 119307817394325) (lf 35737953558553) (lf 8929260084949279064226) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 4362567736) (lf 15906480301) (lf 126456051843126))) (node (node (lf 110512261243017) (lf 3288703019) (lf 14832738445) (lf 139104597410012)) (node (lf 1812111379) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3178861)) (node (lf 32437539397643) (lf 106115288719513) (lf 128108608643239) (lf 11677319203)) (node (lf 56628540203047) (lf 1663171) (lf 63779392602162) (lf 138550948364346))) (node (node (lf 13624500363) (lf 25841409253391) (lf 53331750395921) (lf 3178789)) (node (lf 10182981059645553156114) (lf 3825639475) (lf 14832787611) (lf 102264245534736)) (node (lf 88521223397525) (lf 1531963) (lf 16712016073) (lf 1876131)) (node (lf 6715398561535624495238) (lf 6912811079) (lf 68727597867061) (lf 1597541)))) (node (node (node (node (lf 1597579) (lf 827488) (lf 1597579) (lf 1597579)) (lf 15637749897) (lf 15638077641) (lf 66528306077753)) (node (lf 3154239495) (lf 11215841098488869093392) (lf 7852499029) (lf 3178809)) (node (lf 100615582834823) (lf 30239925518358) (lf 53332555800657) (lf 10201096216)) (node (lf 105563922038928) (lf 68723570860077) (lf 1941613) (lf 128654538260526))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 6241787981) (lf 68727329366077)) (node (lf 88520417992841) (lf 11879653521) (lf 48384350765078) (lf 3293523)) (node (lf 119309428072601) (lf 66524279136281) (lf 893029) (lf 105563585773596)) (node (lf 1417385) (lf 106115221553312) (lf 15906709681) (lf 138550679928886))) (node (node (lf 1812062219) (lf 7315267629) (lf 5436432399) (lf 3227907)) (node (lf 5570256915) (lf 102816485367955) (lf 53332287234073) (lf 3178869)) (node (lf 102814874558611) (lf 136901614297241) (lf 127558852591782) (lf 12482723875)) (node (lf 88859811084653856798556166) (lf 1646787) (lf 134706483585203) (lf 12885688384))) (node (node (lf 112710479093899) (lf 26391433494542) (lf 114912656949392) (lf 3309861)) (node (lf 954862087250813074) (lf 4094074901) (lf 120960373571738) (lf 9664380944)) (node (lf 8117288054694580748428) (lf 32439015923739) (lf 9150634525732254580904) (lf 16241279011)) (node (lf 1384489) (lf 127007083520135) (lf 112434676557187076642734132) (lf 15704342595)))) (node (node (node (node (lf 1105927) (lf 16241279072) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 8560262142083443769480) (lf 66528238829624)) (node (lf 96216999387275) (lf 11879702701) (lf 14295916693) (lf 3277117)) (node (lf 396330512580509704) (lf 101167352135846) (lf 6510280784) (lf 10201374744)) (node (lf 417827) (lf 35738221912093) (lf 13429788191944442740780) (lf 102266795671606))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 6241755149) (lf 68727262249020)) (node (lf 114910844690577) (lf 32439284441139) (lf 53332287348821) (lf 3318163)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 1941733) (lf 10469769244)) (node (lf 1876141) (lf 106115221553312) (lf 15839396016) (lf 12482953274))) (node (node (lf 5033517067) (lf 15906218155) (lf 5369315342) (lf 3350935)) (node (lf 10403111059) (lf 133602945163411) (lf 136354006204616) (lf 3187075)) (node (lf 12550643867) (lf 106115288604825) (lf 66527500754985) (lf 1597475)) (node (lf 127005338443943) (lf 1745097) (lf 134156727763122) (lf 128655746220096))) (node (node (lf 918820095555379338) (lf 792729753094504590) (lf 12470386349580669698066) (lf 3260711)) (node (lf 1677910023) (lf 12148170901) (lf 68725987057741) (lf 126453501706256)) (node (lf 990879889489035404) (lf 32438948806682) (lf 59380809351242) (lf 16912449571)) (node (lf 7046766631) (lf 5973286983) (lf 139104664576213) (lf 16643981379))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827478) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 5973286921) (lf 136905641074869)) (node (lf 1140973575) (lf 1450033) (lf 1744981) (lf 3309867)) (node (lf 5838659603) (lf 1499191) (lf 14832803997) (lf 85772107743256)) (node (lf 1745010702) (lf 102816283967642) (lf 130307900334251) (lf 11677491246))) (node (node (node (lf 4764852231) (lf 15705350250) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 15772262603) (lf 136905574121688)) (node (lf 216182128902242312) (lf 12953460911) (lf 14832803989) (lf 3260741)) (node (lf 101715631349911) (lf 35737953558581) (lf 106994141370980030466244642) (lf 136349643374616)) (node (lf 1859747) (lf 1581121) (lf 139104127639725) (lf 12214599734))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 15906513101) (lf 16980541676)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 53332287348761) (lf 3211625)) (node (lf 1946378251) (lf 101717107974297) (lf 57181517660198) (lf 133051376877596)) (node (lf 56628003282983) (lf 680003) (lf 64329148424243) (lf 128655343566906))) (node (node (lf 11476787339) (lf 1433647) (lf 6510223433) (lf 3293463)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 1810643) (lf 10939924496)) (node (lf 51131384569883) (lf 9150449853405433594024) (lf 15638257833) (lf 786467)) (node (lf 127005875364007) (lf 1026937276964864194) (lf 66528306159669) (lf 1597526)))) (node (node (node (node (lf 1597575) (lf 16241279062) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 15638012103) (lf 9298262528114529304756)) (node (lf 3154239499) (lf 35737416622097) (lf 6241853525) (lf 3162419)) (node (lf 5838921751) (lf 30790016974886) (lf 139103053717661) (lf 100065759117336)) (node (lf 106113677861009) (lf 68723839311931) (lf 129758144512170) (lf 11677769774))) (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 5436448843) (lf 1121530463204868280)) (node (lf 360314359609655304) (lf 11879686289) (lf 48934106488855) (lf 3342667)) (node (lf 101715094446217) (lf 66524816023607) (lf 8929278099347788546210) (lf 95667980976156)) (node (lf 1384611) (lf 4362567728) (lf 139104127393965) (lf 128655075131446))) (node (node (lf 900812294115631238) (lf 4094009387) (lf 15906480269) (lf 3162371)) (node (lf 1812127763) (lf 102816619602099) (lf 66526963769429) (lf 3244397)) (node (lf 3959644179) (lf 136902151184567) (lf 127558852821190) (lf 11678277678)) (node (lf 56628003266567) (lf 1728707) (lf 63228495937586) (lf 12885450816))) (node (node (lf 1155085) (lf 216198623455920142) (lf 53331750363153) (lf 3195173)) (node (lf 86321931657363) (lf 4094107701) (lf 1728715) (lf 105562780467216)) (node (lf 121506840682651) (lf 33539064487979) (lf 16712016041) (lf 15435874339)) (node (lf 8486322024707362447522) (lf 6912925767) (lf 66528305913909) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 1876064) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 14027399305) (lf 66528305946681)) (node (lf 122887) (lf 11215908654132547092496) (lf 14564368595) (lf 3211577)) (node (lf 83573018345606) (lf 101717107957927) (lf 53332488683600) (lf 13087473688)) (node (lf 1335331) (lf 68723570860061) (lf 68726792478797) (lf 133052584837166))) (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 7315529805) (lf 68727329235005)) (node (lf 114909770817679) (lf 12953460881) (lf 48384350666774) (lf 3342675)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 958565) (lf 10469531676)) (node (lf 1482921) (lf 12953518256) (lf 15906513073) (lf 105565599039546))) (node (node (lf 5033287691) (lf 7315365933) (lf 5436399631) (lf 3260675)) (node (lf 5570453523) (lf 133603213615283) (lf 66526963769369) (lf 3309941)) (node (lf 10537361555) (lf 106115288703129) (lf 127008761233574) (lf 12483584058)) (node (lf 88859811120682653817520134) (lf 1679555) (lf 133605898215603) (lf 12885729344))) (node (node (lf 95118293082253) (lf 25841342136334) (lf 1728595) (lf 3326245)) (node (lf 954862087519248530) (lf 7852236853) (lf 1810525) (lf 9664462864)) (node (lf 990879889489084564) (lf 32989308665898) (lf 1925227) (lf 16241680498)) (node (lf 3288670247) (lf 126457260597442) (lf 139104933028083) (lf 15705071722)))) (node (node (node (node (lf 1006706695) (lf 16643981408) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 1663051) (lf 66527433523256)) (node (lf 96216999387271) (lf 106114751783081) (lf 14832836821) (lf 3350935)) (node (lf 396347555212083220) (lf 101167352135830) (lf 1859683) (lf 15369175064)) (node (lf 811043) (lf 68723839311917) (lf 16980484331) (lf 105565330604086))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 14027432139) (lf 68727262117948)) (node (lf 6493974569610265067656) (lf 32439150206995) (lf 66526426882133) (lf 3162467)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 2007269) (lf 10469810204)) (node (lf 1876149) (lf 106115221553312) (lf 15570960560) (lf 12483035194))) (node (node (lf 10403029131) (lf 11879686285) (lf 5369282574) (lf 3211529)) (node (lf 12013723795) (lf 133603213598867) (lf 119311240331416) (lf 3219847)) (node (lf 12550627475) (lf 136902151184553) (lf 13282128667113555558440) (lf 1335363)) (node (lf 100616656707719) (lf 1876169) (lf 133605831098546) (lf 133053792796736))) (node (node (lf 918828891648401546) (lf 96768768688294) (lf 12470512450370236071954) (lf 3309863)) (node (lf 3691192343) (lf 16443154611) (lf 53332555702301) (lf 128652524994576)) (node (lf 1812127759) (lf 102816351084699) (lf 59380809351210) (lf 16912769148)) (node (lf 3825606697) (lf 7047028807) (lf 139104664576181) (lf 16644595832))))) (node (node (node (node (node (lf 1138823) (lf 1876054) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 3837319128084159971336) (lf 139104664330421)) (node (lf 3154255887) (lf 35737416622125) (lf 5973385299) (lf 3326251)) (node (lf 47832446984211) (lf 31339772796967) (lf 16980353229) (lf 10200834072)) (node (lf 88521223381137) (lf 35738222026805) (lf 130307900137643) (lf 13087653934))) (node (node (node (lf 2617434119) (lf 16241279077) (lf 2617434119) (lf 2617434119)) (lf 90067113590792198824411146) (lf 15772246155) (lf 136905574121656)) (node (lf 360297316978098184) (lf 11879702673) (lf 16443416725) (lf 3293509)) (node (lf 119307817394327) (lf 66524279136309) (lf 133606435250403) (lf 138548666662936)) (node (lf 434217) (lf 35738222010417) (lf 16980484301) (lf 12214640694))) (node (node (lf 92919001391241) (lf 8633913991695749628042) (lf 14027432077) (lf 16980541660)) (node (lf 7674638256168252833928) (lf 63225878437907) (lf 66526426882121) (lf 3309929)) (node (lf 3959660571) (lf 136901614297269) (lf 57181517430822) (lf 136349911810076)) (node (lf 56628540153895) (lf 811075) (lf 63779392733266) (lf 133053390143546))) (node (node (lf 13624270987) (lf 26941189349391) (lf 5436416017) (lf 3244315)) (node (lf 7748434236364146507923) (lf 8929061901273685835922) (lf 1810635) (lf 95667175669776)) (node (lf 414364153013288980) (lf 9150418326558640242840) (lf 136904835915977) (lf 1335392)) (node (lf 127005338427527) (lf 1630279) (lf 68727329415253) (lf 786499)))) (node (node (node (node (lf 1204363) (lf 16643981398) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 13490512009) (lf 9298276040562678857908)) (node (lf 122891) (lf 35737416605713) (lf 7852466261) (lf 3309875)) (node (lf 84023517546404981246148614) (lf 30790016974870) (lf 139103053652125) (lf 102264782405656)) (node (lf 88521156264080) (lf 68723570860085) (lf 129758144315562) (lf 15369355310))) (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 6241755211) (lf 2072701)) (node (lf 79724190736521) (lf 106114751733905) (lf 47834326425623) (lf 3162451)) (node (lf 119307280490633) (lf 31339772715033) (lf 827491) (lf 100066027552796)) (node (lf 1417379) (lf 4362534960) (lf 9298226494919463764140) (lf 133053121708086))) (node (node (lf 1138699) (lf 4094042157) (lf 8707854109071898132620) (lf 3187075)) (node (lf 5570224147) (lf 100617462112403) (lf 53332287332377) (lf 3342701)) (node (lf 3959644171) (lf 101717107875993) (lf 127558852821158) (lf 12214255651)) (node (lf 56628540137479) (lf 1859779) (lf 134706483716307) (lf 13087801408))) (node (node (lf 86321394720907) (lf 26391433527334) (lf 14027432081) (lf 3227941)) (node (lf 99516339658901) (lf 3825639445) (lf 1728667) (lf 9664225296)) (node (lf 121506840682637) (lf 33539064487963) (lf 15638012073) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 5839052807) (lf 112434528969722038816768052) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 15435874400) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 15638143177) (lf 66528238960728)) (node (lf 3154239495) (lf 106114751783085) (lf 14832804051) (lf 3277113)) (node (lf 100065692762246) (lf 101717107957911) (lf 6510313560) (lf 10201251864)) (node (lf 319523) (lf 35738221977629) (lf 68726792478765) (lf 136351119769646))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 5436448781) (lf 68726792364093)) (node (lf 114909770817677) (lf 7084346957107568115856) (lf 47834259308566) (lf 3244381)) (node (lf 7969714099905612644488) (lf 66524816023605) (lf 1876195) (lf 13087506460)) (node (lf 1876137) (lf 12953518240) (lf 15839592656) (lf 12482797626))) (node (node (lf 2885902347) (lf 11879686315) (lf 5033746447) (lf 3293443)) (node (lf 10403094675) (lf 102816619585683) (lf 136903762026649) (lf 3342709)) (node (lf 102814874558603) (lf 136902151184565) (lf 1908841) (lf 12885426211)) (node (lf 100617059377319) (lf 1745091) (lf 134156727894226) (lf 15369502784))) (node (node (lf 112710479126669) (lf 97318524510375) (lf 63227757764691) (lf 3162407)) (node (lf 1237015) (lf 4279914871868140961812) (lf 68725987057749) (lf 9664503824)) (node (lf 990879889489084556) (lf 32989308665882) (lf 59930565173323) (lf 16643981347)) (node (lf 3825541159) (lf 109964519030918) (lf 136905641320661) (lf 16241279043)))) (node (node (node (node (lf 4764803079) (lf 16912449632) (lf 4764803079) (lf 4764803079)) (lf 32438747488267) (lf 7181279307) (lf 136905641238745)) (node (lf 79174434898054) (lf 97318524493969) (lf 16443449557) (lf 3178821)) (node (lf 396347555212083208) (lf 101167352037526) (lf 63229100089443) (lf 126454038577176)) (node (lf 1368227) (lf 68723839311901) (lf 15906726093) (lf 12214362166))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 15906480331) (lf 68726725247036)) (node (lf 7674566190327676371080) (lf 63225878454323) (lf 48934106603545) (lf 3309923)) (node (lf 7969822190145161560200) (lf 94300641405253634983526424) (lf 1892455) (lf 15369207836)) (node (lf 1026919682631073954) (lf 1597507) (lf 129757943038128) (lf 12483076154))) (node (node (lf 11476770955) (lf 15906250925) (lf 4966629390) (lf 3293449)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 136354006204568) (lf 83572547584016)) (node (lf 12550627467) (lf 136902151184537) (lf 13282196222757233557544) (lf 1597603)) (node (lf 127005875314855) (lf 1745101) (lf 2007157) (lf 136352327729216))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 16309199059) (lf 3326247)) (node (lf 5838675991) (lf 16443187381) (lf 68725987057693) (lf 133050571571216)) (node (lf 213014) (lf 12550815914) (lf 59380809154602) (lf 100067235512366)) (node (lf 3288670217) (lf 5973352521) (lf 134706483601589) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2423c41107c9 0x5041c04849810e 0x2136293854c9097 0x213e19082070639) (w 0xc72428c23b06fd 0x8ec14148538646 0x215e0e5826e90ab 0x9c40a082170705)) (q (w 0x78c18f48598302 0xb641bf485b8226 0x217e1f384b090bb 0xc82430c1110639) (w 0x162a431c5490382 0x9c2432c3cb079e 0xb7400c48678442 0x1b6c34648698346))) (q (q (w 0x1a360d582c90cd6 0x183a435c32d0619 0x19c2c7486d85fe 0xa6c2d0886f84fe) (w 0x3f40c148718462 0x21d617c82de90e7 0x16da43bc38d0755 0x7942a748798b3a)) (q (w 0x21f62fa85da90f7 0x6fa43fc59d0b15 0x15ac312488186aa 0x1f943b180189107) (w 0x221e1b98312910b 0x22260aa81590031 0x222e0ad87b90eaa 0x22363be88010031)))) (q (q (q (w 0x1d663e787590031 0x1d9e3b387e90031 0x1d563dc87550031 0x223e324825f0771) (w 0x9f2440c35b1101 0x14f4322489183ca 0x6244ac53b1127 0x14f4321476b8ed6)) (q (w 0x36c08b48978a76 0x1e843a880189133 0x226e14b83b88ea3 0x1f443d1832d101d) (w 0x227e0f28320913b 0x1ec2450c50707c9 0x228e3d287a30986 0x2072452c20b037d))) (q (q (w 0x229e3d287d3065a 0x6ac34a86dd0cd9 0x201c3b181be8d2b 0x22a634f83d08ec7) (w 0x22ae0d081a306fd 0x220645588951101 0x1df6418877d037d 0x22ae1aa835b1102)) (q (w 0x196e0d5865b0ce9 0xbbe1e882ef0d52 0x18a233ac0630505 0x95c1bf48ad8bea) (w 0x17e445248af876a 0x67c314862b0a7a 0x22c6034837e914b 0x8e43b348b38702))))) (q (q (q (q (w 0x8ec13e48b58f16 0x22e615283b4916f 0x163245dc5f50bb1 0x158441c48bd8a4e) (w 0x23062fa8624917f 0xee2461c5611011 0x7942a948c58556 0x23260f28282918f)) (q (w 0x232e1c6838b0e91 0x1f1a466c39f0759 0xa0a467c7450716 0xe7c3cc48d18472) (w 0xf3c2aa48d38e5a 0x1a5419f48d58792 0x19d41c146959056 0x1e1c00c46758472))) (q (q (w 0x147c40c48d78e9a 0x236e17d80f491b3 0x237629b853d0bad 0x7ba46fc23904fd) (w 0x82c2de41ef833e 0x16e4209857291c3 0xa7414048e38b76 0x51c3a048e583ae)) (q (w 0xb341bf48e78f86 0x14e429e862691d3 0x44416b831c91d7 0x104420b85bc91db) (w 0x1e24261879691df 0x6cc0dc836691e3 0x23d614683ae91e7 0x23de02f80650179)))) (q (q (q (w 0x16e247cc21111c5 0x11142d748fb8b26 0x6dc10885bd0b72 0x23fe10682b691fb) (w 0xe022d7c53b0b5d 0x1b6c326490185f2 0x6ac002866b1207 0x86e10d8223120b)) (q (w 0x186a111c5570c31 0x88413a490789aa 0x242e14682709213 0x1936327864d0009) (w 0x172a327c5df0c75 0x95c122490d8bc2 0xcac1968724921f 0x7b60cf81ec9223))) (q (q (w 0x1e5a489c2b10769 0x9d248ac7c90442 0x72c2a449178396 0x69429b852a9233) (w 0x246e27f86388a57 0x85c48ec5930b19 0x104c239491f8c76 0x1642490c5b90b76)) (q (w 0xeba491c06500ce 0x16742c64925865a 0x24a62ef85c8924f 0x191a495c2170505) (w 0x1674321492d8bbe 0x1f3c19687fc925f 0x228628188a09263 0x191a499c49f0c15)))))) (q (q (q (q (q (w 0x13d4496493585fa 0x24e61618376926f 0xed249dc4990905 0x164c324493d8692) (w 0x25062b185b6927f 0x16da4a1c1c10aa1 0x128c32449458b26 0x1abe36d86ae928f)) (q (w 0x155c2a149498d3e 0x253630086469297 0x15ca4a7c3950e65 0x25462db85bb041e) (w 0xf924a9c1b306d1 0xbfc3064955892e 0x186a4abc6250c56 0x177c30c49598996))) (q (q (w 0xc7410381ee92b7 0x1c2400c495d8642 0x240c34f47098e2a 0x241234fc3d1000a) (w 0x62481c2bb0582 0x14f44ab41ad835a 0x14742ec495f8c4a 0x258e16c832092c3)) (q (w 0x190a4b2c2d90709 0x72c4044967893e 0x14a629b852892d3 0xe024b5c40b07ed) (w 0x844314496d85b2 0x21c374496f8c4a 0x3fc0bf49718efe 0x25d616c85dc92e7)))) (q (q (q (w 0xdda4bbc2cf0639 0x178430d4979871a 0x104c204855292f7 0x25fe29385d692fb) (w 0x182a4c0c39f0755 0x16e24c1c2fd0ba6 0x15842de49858562 0x26260c483b6930f)) (q (w 0xa144c5c5570b79 0x263619e83af0c3a 0x16e44c7c5ab07c9 0xbf41bf499191de) (w 0x265604481809327 0x186a4cbc14702fd 0x2640c049998646 0x26762d1858a9337))) (q (q (w 0xb7a4cfc2d90bb1 0x16840df49a18706 0x16424d2c5ff1347 0x26a629389a7884e) (w 0x177411f85ff05bd 0x1d3429389a90bae 0x132c25a49ab801e 0x26be0448182935b)) (q (w 0x268a4d8c4610b79 0x268e314896f05f2 0x12d426b81010e15 0x12e43c489b387da) (w 0x1d342fb85db1346 0x26d63c8877f0f1e 0x23c44dbc10d0969 0x1e243c589b987da))))) (q (q (q (q (w 0x1dfc4d58791136a 0x26d6086817e9357 0x15942a749bb8282 0x6fc4dfc1df137b) (w 0x26a42eb82370bfe 0x26a63c7874d0a4e 0x13ca4e0c4650a35 0x17dc2ed89a3093a)) (q (w 0x145a4e1c78f0e9a 0x271e27989c589ea 0x270c4e4c78b11e2 0x272e4b9870a9387) (w 0x17dc2ed89a309ae 0x27360a0878f0e9a 0x1a7435a847d0961 0x42c08280050cb2))) (q (q (w 0x13c0bf874b0f0a 0x23c43c483ed0282 0x1e4424285c10f16 0x1e244e189cd1352) (w 0x12d24d4c4271356 0x12e44d949ab87da 0x1e2429389a30f22 0x1e3c2fb85d70bb6)) (q (w 0x13fc28b49b38e9a 0x23c4444872d1387 0x1e643c587870e9a 0x272407085db0bf6) (w 0x1d343c389a90032 0x96c12048899366 0x26ce2ee859110d2 0x3dc08889ad0e15)))) (q (q (q (w 0x1e1c00c82db01ce 0x36c4ae40e78e9a 0x1e5c3c483ed01ce 0xb6c2ed85f7094e) (w 0x149c3c888890efe 0x1e1c4d480191366 0x26e43c440e78e9a 0x6416d877f0f22)) (q (w 0x17742fb878b0e9a 0x39c3c385830bae 0x82c4d248899352 0x22241fb854d0aaa) (w 0x1d3407385830bae 0x25ca073c7870f1e 0x1c2c3c484f30282 0x176c4d184d7093a))) (q (q (w 0x22263c7874d0bee 0x7744aec34f063d 0xb642c2837e9347 0x1aa41e849a992ea) (w 0x6fa4d6c4630d53 0x3dc18f85a103ba 0x17fc30d84b50646 0x26ce3c7874d0bbe)) (q (w 0x61c0df826102f5 0x1b9c08989a301e2 0x13a44b989950e16 0x1d344e3814102c2) (w 0xb4400480070f1e 0x1dfc4d489b30bb6 0x23c44db878907da 0x1e2c3c483ed0f2e))))))) (q (q (q (q (q (q (w 0x5863c880e71112 0x175c2fb89b30f2d 0x1e2c1f688f11342 0x17fc2fb84f10f12) (w 0x160c2c385d70bba 0x243a6879102c2 0x7844de416181ce 0xf42a74889837e)) (q (w 0x22240d989a49343 0x58429385d70bfe 0x39e3c7874d01ce 0x26da0b0c0810305) (w 0xd4c314474d87da 0x269619183ba9113 0x7ba4d4c3510c55 0x26ce18d831d0072))) (q (q (w 0x39c4dcc59f07c9 0x1c2a073c78f0f0e 0xfb425849bd86a6 0x2726106831e938f) (w 0xf924e6c51d0a85 0x1e3c3c3859f08fe 0x81c31540e781ce 0x153a4e7c5690a9e)) (q (w 0x274e2b489d183be 0x27562fc82d10bb1 0xf424dec9bd0efd 0x43418746a38d46) (w 0x153c01e83f693af 0x158431249d98a9a 0x27762fa864293b7 0x13d44efc4b90a2d)))) (q (q (q (w 0x278e2ef863c93c3 0x176a4f2c0890dcd 0x1c2a4f3c5f905a2 0x27ae25a89e981fe) (w 0x183a353c6a707a1 0x27b62eb85dd05fa 0x157a4f7c4f50c85 0x27c62a1854903f6)) (q (w 0x1e624f9c5f50c89 0x252c2db49f58c92 0x1b9c044845c93ef 0xfb44fb846108de) (w 0x10942c5851d0f12 0x25264a483d093ef 0xf924fcc4c30a35 0x39c3c3878f13ee))) (q (q (w 0x135c4f549f78f22 0x252c31249eb8972 0x1e241f689eb1297 0x1e442fb85d70a3a) (w 0x140c32149eb93ee 0x27ee230851a93ef 0x1e2c478878f12a2 0x14624f5c9eb01ce)) (q (w 0x8441da49fd89ea 0x28062ab85b893ff 0x185a501c56113b1 0x1e1c4ec88f10aae) (w 0x177c3c585f70f2e 0x28164f585270bae 0x1e1c502842507c9 0x39c293858b0f1e))))) (q (q (q (q (w 0x15842db49eb93d6 0xc7401c831a940b 0x28261a68628940f 0x236a295c3cf0a55) (w 0x69429448db81b2 0xb960d182e48a53 0x182a0f5c19f03d5 0x14f4306460b8a7a)) (q (w 0x14b60d2852c8c1b 0xfda1fac3c907e9 0x68c17143f78792 0x9060d0824085c7) (w 0x90a122c1a10489 0xf3424142438342 0x7c60cf81f08907 0x1822173c1a305cd))) (q (q (w 0x68c17046098a7a 0xb7e0d182de85c3 0x183a436c53d10d9 0x684123460f8a7a) (w 0x10a61e58428848f 0x21d22b9c5390ae5 0xf3449d48758346 0x24ce29e89329277)) (q (w 0x25aa487c1a1121d 0x14f44c1496b8792 0x8a60cc82289307 0x17c22aec5310ab9) (w 0xf0c21145f18a6a 0x8ae0cc822a8847 0x17ca2afc5310abd 0x14d42f745f38a6a)))) (q (q (q (w 0xb2e0cd82ca8bdf 0x742164c19b0591 0x14cc2cd41d1832e 0x166629985988b37) (w 0x11ea23ec3c508f9 0x664113447b878a 0x7560cb81d4844f 0x148a0e9c19703a5)) (q (w 0x6742904523833a 0x14960ce85248a43 0x1a324d1c1131345 0x1ddc34a468d8336) (w 0x86e0cc821a8d2b 0x1232bc6570009 0x194400246598cb2 0x194e32980048ca3))) (q (q (w 0x6aa002c6550009 0x19b40d546558cd6 0x19b633781aa8cd7 0x6aa337c6710355) (w 0x1a841e841ab8ce6 0xf4635283d08ce3 0x19da339c6db0d79 0x1b6c34046778db6)) (q (w 0x194636e86508d03 0x19c2335c6dd0cd5 0x1b6432946718dba 0x19b636c866c8ca7) (w 0x19ea350c6d90d45 0x1b44002467b8da2 0x19be368866e800b 0x197a1e8c6d107a1)))))) (q (q (q (q (q (w 0x1aec332465f8d76 0x1a8e35d86b28ccb 0x195a352c6bb0d71 0x1aec35346578d76) (w 0x198634e86608d4f 0x19fa334c69d0cd1 0x1a74343467f8d3a 0x1a4634e86908d0f)) (q (w 0x196234cc69d0d31 0x67c00c46598d3a 0x6c60d88018833f 0x620d2c1a50031) (w 0x68400c4195832a 0x68e0d180188343 0x620d7c1af0031 0x1da400c469d8eba))) (q (q (w 0x1ae63b780188d67 0x6235dc7750031 0x1de400c46bd8e56 0x1b663b880188da3) (w 0x6fa00cc6e50031 0x440df400b8016 0x5600a81be8023 0x148a0dfc75f037d)) (q (w 0xf1c2904523878e 0x14961e385248a43 0x1482291c52f0a45 0x14bc29245218a5e) (w 0x1b6e3f6876a8a4b 0x14b236ec3cf0a51 0x12644c1452d8a6e 0x6961e781a48dcb)))) (q (q (q (w 0x1a720cac75b0329 0x1fac359469d877e 0x6fe3f681be8d67 0x1aea35cc7f10d71) (w 0x1cdc35e46bb8ff2 0x1b463fe86d08d7b 0x6236cc7f50db1 0x12f435340198de2)) (q (w 0x2c0d1472b898e 0x3f418747378022 0x1d7e1c583aa8ebb 0x90a3b4c5a70c91) (w 0x195c347476b80d2 0x1dbe07f89ae8d1f 0x17723b8c72b0355 0x16ba3bac5d90932))) (q (q (w 0x1de62db85bd04be 0x60c08581050cb1 0x282e1ce865a9307 0x1a7a506c5f713b5) (w 0x2632507c3ef07d2 0x17ec3234a118996 0x285628e857a9427 0x1b0250bc1e9063d)) (q (w 0x217a50cc5230cb2 0xa141d7485f88ea 0x1ad250ec5bb1437 0x2c46b4a1f8cb2) (w 0x191a510c011002a 0xccc30d4a238bea 0x258615c8960944b 0x289e313854b0635))))) (q (q (q (q (w 0xeb2429c2b910a5 0x28ae2de8a29850a 0x4340c14a2d8ac2 0xed2518c089145f) (w 0xa141dc4a338646 0x2141f8845c946b 0x28de07e817e87e3 0x1e3c1ab835d1441)) (q (w 0x5dc05c83b89473 0x28f607881749477 0x1b2251fc035033d 0x1b142ae4a418cb2) (w 0x5044ca4a438cd6 0x291e0a38994948b 0x26f2524c3ed08b9 0x16842dc49bd936a))) (q (q (w 0xc8c2ef86289497 0xae41c04a4d8c7a 0x2622528c141149f 0x35c0794a538696) (w 0x191a06bc17b02ee 0x13d432440f389ea 0x295e040845e94ab 0xf92510c78f1441)) (q (w 0x25434f4a139426 0x185c101855c94b3 0xf9252ec61b14b7 0x1b3a286c50d0a1e) (w 0x77c4ae4a5f8cb6 0x259e24e896692bb 0x12e4530c5170f15 0x29961568a2094c7)))) (q (q (q (w 0x2512533c5630a99 0xbf41c049458aae 0x29ae15a83b894d3 0x16da536c5210b91) (w 0x16e2537c40d0812 0x1e0a538c5bb0826 0x29ce14282b5075e 0x1e6253ac2b50b79)) (q (w 0x122c1f286390b4e 0x164c3c78787090a 0x29e629389ec94ef 0xfbc25a802108bd) (w 0x29f6293858a94f7 0x185c30e82f10be1 0xef615a83bc94ff 0x17f42ec4a818316))) (q (q (w 0x1084047845e9507 0x119423186a90cb2 0x16743c9810b0a36 0x2a163a587850f1a) (w 0x7e400e830b03a1 0x101c22e85470c3a 0x19ec1e884650ab2 0x27a20fcc7850f1a)) (q (w 0x6ac1ce87831312 0x80c2ac82ed0d4e 0x25ec30b863b0646 0x7e4358847d0bc2) (w 0x1e6427f84fb0e5a 0x1e143c68593150a 0x12d406784890e96 0x1162203c3ed0962)))))))) (q (q (q (q (q (q (q (w 0x196233dc433085e 0x11643738055010a 0x16dc230847108ba 0x2542042c74b0f0a) (w 0x254629f878f08c2 0x116402a80210cb1 0x2144a84a8588ba 0x12d425880cf150a)) (q (w 0x1d2c3c483ed11e2 0x155c2ac86a90f0a 0x19243cc85e10c2e 0x19ec0fc86b108fa) (w 0x12d424480cf080e 0x1e143c683ed0962 0x23c43c484f50f2e 0x80c2f8861a810b))) (q (q (w 0x1b5453f855d034e 0x69e33886a70d8a 0xf9c2288a150a99 0x12241f284b10ac6) (w 0x1e3c3c381a7090a 0x7e63c887850f1a 0xe6c203c33b0355 0x28841d683af05d2)) (q (w 0xa1415a82b30f06 0x185a2acc74b0f1a 0x15642de8557125a 0x1a8435386b70a02) (w 0x1b9c27a87850f1a 0xf9c2a645598c5e 0x12241f284b10ac6 0x17042968559090a)))) (q (q (q (w 0x16742d3879303f2 0x1e3c3c3862f0b52 0x7e623085930f22 0x1de453c885f1099) (w 0x15661ec83db0ac6 0x12c425a80cf08f9 0x1e4c2bd845110bf 0x1e54291855901ce)) (q (w 0x11842c987910f1e 0x178452d897a8ab3 0x1b1435f86af0ab2 0x13dc33886a71152) (w 0x118c23481f90f32 0x1e5c3c2878d08ca 0x7e604288f10f12 0x33c23e8a850d69))) (q (q (w 0x21322acc4b1096a 0x146a496c0e70ac6 0x1e4a0fcc8f103f2 0xf9c228892d0af6) (w 0x1afc357852310be 0x1e3423286a71152 0x1e542c987910f0a 0x254621f8428925b)) (q (w 0x285623283e90ab1 0x185c3c186350759 0x16ec2ab8285056a 0x118423486e70b6e) (w 0x28543c681a70a36 0x146a0d3c7850e96 0x29720d3c1a70866 0x270450ac6710d8a))))) (q (q (q (q (w 0x19243cc84fb0bc2 0x1e5c3c2878d034e 0x214478878909ea 0x13dc4fa408583f2) (w 0x21627a81f9010a 0x27aa0d3c94910bd 0x1e3c3c383e508fe 0x1e5e0c583b883f3)) (q (w 0x1ade35086b70a01 0x17242e380d508f5 0x167c212858a81ab 0x27d62ce86489293) (w 0x117422c80550845 0x29fe27a89f494b7 0x21647880850a2d 0x2a1e0af842709e5))) (q (q (w 0x7a60f483f30aa9 0xfce2aa840d0a9d 0x103632385d30701 0x1a7a544c15b0701) (w 0x105c43c4a8b811e 0x55c1c14a8d8822 0xeb2548c23f151f 0x11d42584a93871a)) (q (w 0x185630a863c952b 0x2a5e1c082570ed5 0x1de254cc2350705 0x186a54dc3d90ac6) (w 0xb6418d4a9d8bbe 0x2a862b18878953f 0x1462042c0850f15 0xa1447d4aa389fe)))) (q (q (q (w 0x142428283e491f7 0x2a9e2ef8626954b 0x28b4554c4610a31 0x2aae1a683b4945b) (w 0x7aa318c6310af5 0xf62a7854d007a 0xc8418f82f905c9 0x2abe25c8628955b)) (q (w 0x2ac61d585170646 0x19041918a730b7d 0x1b9c2b586250c56 0x145c23084690972) (w 0x29ce04284f50a32 0x16dc1068a6508e5 0x41425b4ab38b72 0x15ac1f24ab588f2))) (q (q (w 0x11942318a8a956f 0x12c422c845f08ee 0x29ee1f68a7b156a 0x272a545c4b90a35) (w 0x13cc1b089cb8282 0x2acc2d085831442 0xf6c1ef849913b2 0x276c4ab862b0c0a)) (q (w 0x1e243c787870ac2 0x13dc25d85149573 0x2ae655c80849577 0x2af62a6840b13b1) (w 0x1e2c2c189fb0b6d 0x135c1f245838972 0x272c2794abf89b2 0x18324e5c49509ae)))))) (q (q (q (q (q (w 0x189c18e8ac185fa 0x434385877f06a6 0x5fa561c0f701fe 0x2b1e2798ac58282) (w 0x2b1c564c4750965 0x12e43c489cb1586 0x158455e85830ac2 0x160e55c80850f0e)) (q (w 0x29624e5c35f0775 0x29ec22f84bb011e 0x118c23283ed156a 0x260c356842294b3) (w 0x2964229818100b2 0x1d2c3c2878d08c6 0x146253dc7890aea 0x194c3558a5b09f6))) (q (q (w 0x29ec22e808f012a 0x2ad42ba874b0f0a 0x1aae3c8878907da 0x1e643c587950b06) (w 0x14144ef89568b07 0xad43c18a2d11a6 0x118423485bd0dce 0x2142b084f50f1e)) (q (w 0x276c251895691a7 0x110c4234a2d8ac2 0x12e428a4847893a 0x13d43c788d3145a) (w 0x15ac4ab48d3810a 0x234c3554a2d87b6 0x1e2c3ca87990b06 0x1aae2d286488b07)))) (q (q (q (w 0x160a469c35f0c55 0xaac3c14a5b93ea 0xa1410683af1442 0x228253dc32314e2) (w 0x160c52d8a7394e6 0x160e3c5878f0f0e 0x296e2b08a2d13b1 0x2ae6042878f0f0e)) (q (w 0x214561c5611579 0x2ae63c3852d1572 0x18ec1bf836d0f01 0x164c2d7825b0afa) (w 0x177c2e48ab30572 0x189431583df0c0a 0x1e643c9879512ae 0x1e22559c78f145a))) (q (q (w 0x2acc2ab854307da 0x2ae43c8851f010a 0x352559c7930f2a 0x27c41f684510c62) (w 0x22a436386af0c63 0x119423184f70d4e 0x12e428f851b0a2e 0x1e6455c87911566)) (q (w 0x21430887850f1a 0x160c3c9878b0f2a 0x16a453d89d89567 0x273c31586031442) (w 0x29ee3c3856113b6 0x29661f68a5908b1 0x13cc0a089731379 0x171c23a8a59083a))))) (q (q (q (q (w 0x155c31586250bbe 0x1e143c683ed0a86 0x147c04287890e96 0x26f60428a7b0f22) (w 0x2aca53dc5ad0c91 0x1e4c3c3852d137a 0x26f63c587950b06 0x2ace30183470c4d)) (q (w 0x2ae604287871585 0x9c0e886570cf9 0x26dc25a842103f6 0x29642a18549156a) (w 0x1d2c3c2878d07da 0x1e443c48ac78a3e 0x1e544de84b91572 0x1e4c3c3852d0f16))) (q (q (w 0x1e3c52d49bd8b06 0x296e3c3852d010a 0x12ec35386c713e1 0x2964563841f0982) (w 0x1d2c3c2878d07da 0x296c3c887890a3e 0x1e4c3ca80850c22 0x26f453984f513be)) (q (w 0x1e2c3c787870b06 0x2676212899c8b07 0x19224dec6030c8d 0x3841714a598b46) (w 0x29ce1bf8a5b8706 0x255e1ed841312ad 0x89e32a8681044d 0x18a2340c2d70641)))) (q (q (q (w 0xb341c04ab9868e 0x16dc27a8aa8958f 0x2b2e2ce89f50ac2 0x15b42dc820d0c55) (w 0xec4b54acd8b3a 0x1e1c2938abc92d7 0x2b4623085ba959f 0x1b9a55cc5f91571)) (q (w 0x118423485bb055a 0x2b564e7803c95a7 0x277256bc4810bb9 0x104454d4ad99142) (w 0x285e0898a1695b7 0x1c2c56ec4c50a35 0x271c3c84adf86a6 0x7e423a842514fa))) (q (q (w 0x175a073c9eb01ce 0x1e4429483ed152a 0x105c30f80e70ac2 0x160c25c80850f0e) (w 0x13644f440e78f12 0x12c425a847513d6 0xb542ed49e98972 0xfb44f449eb8bf2)) (q (w 0x160c0428acf0f22 0x12c24f4c0e70f12 0x15ec27b845114ee 0x118c2db8593125a) (w 0x2af428e8a8b08c2 0x17043c3879115b6 0x1e4c3cc87890972 0x156655d855888a3))))))) (q (q (q (q (q (q (w 0x118c53084f7034d 0x11441f6855908ca 0x1e643c480e713d2 0x17043a587850f1a) (w 0x39e25c878b0b06 0x39c2fa80f314c5 0x2992073c0850b06 0x11a42df86e7041a)) (q (w 0x27344a440f388c2 0x15ac3c881f907da 0x2140fcc5570ac2 0xeaa228c7890b06) (w 0x71c32d85598732 0xd7c1a987830efe 0x10ac12486a90e16 0x288426084bb098a))) (q (q (w 0x11fc17c84b107ca 0x175c2ec832308ea 0x1e343c787870c52 0x1e2c042874b0f0a) (w 0xfb42c1879901ce 0x15dc5698458939b 0x17e431c8a210b26 0x150c2a389cd0bbe)) (q (w 0x15ac3c8852907da 0x11443c985610ada 0x160c04287870aae 0x11463c487990f16) (w 0x18e42c980f30a31 0x189431585df0bf2 0x1e2c042858308a2 0x2792079c79901ce)))) (q (q (q (w 0x117420e844f08de 0x13fc396807908b2 0x28842d5878b0f32 0x27342fb83e50bf2) (w 0x14a42ab83ed0a8e 0x15b42b0879103f2 0x160c07984f50f12 0x1e1c3c780850ad6)) (q (w 0x119428981a683f3 0x15843c883ed03f2 0x13dc2e087850f1a 0x1e243c5879909f6) (w 0x7e62c1808501e6 0xc3418881070595 0xe341cc865b03ea 0x1e0c12483af0756))) (q (q (w 0x1a441b0835f1442 0x130426286a90e16 0x1e3456f877f0a36 0x17e42e0874b0f0a) (w 0x7e431583230c4a 0x1e6427b84fb0f12 0x1e2c04280e701e6 0x24b42db41078b06)) (q (w 0xf44358885f07da 0x41c23084650a26 0x13dc27d878903f2 0x17043c2878d01e6) (w 0x3ce2c187990f16 0x1912083c0750179 0x167432241f98b52 0xf942d389dc88a3))))) (q (q (q (q (w 0x175c2bbc47f1142 0x15842b584510a52 0x17d4312878f0f0e 0x2142c180e701e6) (w 0x39e0668656810b 0x2afa079c2d91365 0x96c12045298b4e 0x1c2e30286288b07)) (q (w 0x1d2e2b6856103dd 0x16ea3c3c60107c9 0x2b523c6c5a1055a 0xf923c8c62b06a6) (w 0x5144c14793929a 0x178431e492d8302 0x156c0e38544939b 0x27960a0818093bb))) (q (q (w 0xc32346c2eb0d19 0x17dc2eb49e98646 0x2a344b383e494c3 0x15944c249678b3a) (w 0x1e462b08790930b 0x15a4531c3610c55 0x29de15c831a94cb 0x191a54ac6030c51)) (q (w 0x180c3224abb8c3e 0x28843018626959f 0x2b4e15582b11472 0x191256ac5fd0c8d) (w 0x3942414adf8bfa 0x2b8e1ae862a95c3 0x169c321861f0b6d 0x2b9e17f864495cb)))) (q (q (q (w 0x1832574c2850769 0x2bb63138aeb893e 0x1f2577c4210cad 0x8e41c144418882) (w 0x10dc24882ee95e3 0x5a40b381fd04a2 0x5a619e87b082cf 0x1642128c23b0709)) (q (w 0xe5431f42ef8a4e 0x124610b827e886f 0x1962579c4690a31 0x156257ac14d029e) (w 0xbc431e4559866e 0x195257bc3990756 0xeaa57cc2870516 0x6aa19ac387066a))) (q (q (w 0x1d4257dc2870516 0x2bf63d480150022 0xe0a57fc4690dd1 0x2c57e4b0182b6) (w 0x127c24a85d695fb 0x2c1604e82809607 0x9fa583c2a708e5 0x8ec1c14b09854e)) (q (w 0x2c362938b029617 0xa0a587c29b04fd 0x60a487c281121e 0xa9c1404b1181fe) (w 0x2c5616a837e9627 0x137e26f83db09c1 0xeda270c7a915f9 0xaa41dc4afd86aa)))))) (q (q (q (q (q (w 0x2c6616e8380962f 0x7c258dc15302e9 0x105c1f24b1d8416 0x149c5868abd163f) (w 0x1d444348ad6961b 0x17e42ec4b218f42 0x76c13e4b2385aa 0xe0c070837e964b)) (q (w 0xd541ad84e0964f 0x2cae0e082729653 0x238a596c2c30b91 0x11ca597c1b30536) (w 0x3740d14b31887a 0x175c17e82de9667 0x9344824b358bba 0x2ce60f2831e966f))) (q (q (w 0x2cee1c683810f75 0x2cf60d0819f0505 0x7aa59fc25b0b71 0x7ae2a685550416) (w 0xeb25a0c22104dd 0x160c2c54b438716 0x72c35c45838b22 0x7340e28904968b)) (q (w 0x2d26475882c968f 0xc325a5c5570a89 0xbf43224b4d8586 0xf1c2978904969f) (w 0x2d4615583b48a5f 0x2d4e01a80370aa9 0x2d562be85c30c75 0x153a53bc1c114ed)))) (q (q (q (w 0x11844c54b578ac2 0xaec1c783749317 0x26e647789b896b3 0x267a5adc51f0b91) (w 0x2c7c3134b5d8bea 0x2c7e16f8875037a 0x175c5afc4e50c8d 0x10fc2c84b618bea)) (q (w 0x2640c1443f8b1a 0x2d960e5827296c7 0x189a5b3c10d0965 0x15c44778b69841a) (w 0x8d429d873707ca 0x2c7c2c585911646 0xf34581894909da 0x2c7e2ec85d701ca))) (q (q (w 0x8d45b5c5a10b19 0xbe429c873716db 0x18a44b7862510ea 0x175c07283cd163e) (w 0xe341ba4b1f8bb2 0x1bfc15187dc96df 0x4400586ba96e3 0xa5c0054b739052)) (q (w 0x2c3aa4b75853a 0x9f25bbc7c10022 0x4400581a1033e 0x18c51f4b79837e) (w 0x2dda031c27f04fa 0x2c9c0314a3f802a 0x2de600a8b7896ef 0x8b45bdcb770705))))) (q (q (q (q (w 0x1914251860a96fb 0x543ac4b7f8c92 0x2e063eb800b0022 0xc825c1c29b00c5) (w 0x21b25c2c1e30226 0x16ba5c3c5d90eea 0x16e42de8b89888a 0x2e361f983f69717)) (q (w 0x1f425c7c5270aa9 0x153a5c8c7d907da 0x38c2ed4b938a4e 0x834103827c81c7) (w 0x251e4a3860a972b 0x2e5e1418231121d 0x16325ccc5a9165d 0xe0a5cdc2310b4a))) (q (q (w 0xbe41bf4b9d845a 0x18264a38608973f 0x11ca4a3c19f0641 0xbe41904ba187be) (w 0x2e962ce85b89747 0x146a5d3c6c10a45 0xb8c1c04ba988d2 0x147c3d54bab9202)) (q (w 0x2ebe12b8382975b 0xeea5d8c23b0b21 0x38c58c4bb386ba 0x2d4c0f3828081c7) (w 0x2ede0ec8b04976b 0x2ee601980390501 0xc7c18d8bbb9666 0x2efe4508648977b)))) (q (q (q (w 0x8c45b54bc184b6 0x2e861ed8ba09787 0xbf44c980690701 0x96c12f827c978b) (w 0xa040328244978f 0x81c0d98b951793 0x12409b4bcb841a 0x101400f8042979b)) (q (w 0x11a4055851b08ba 0x2ae2b085b8803f 0x27c2202c76b1201 0x8842be44a98952) (w 0x2f461ae8626979f 0x153a5e9c47107c9 0xc543154bd58ad2 0x192a5ebc56707e6))) (q (q (w 0xd3418d4bd98a1a 0x2f7619583ae97b7 0x1e2a5efc51f0a91 0xd3431548f191e2) (w 0x130c265871897c3 0x1c94262881c97c7 0x135438b4be597c6 0xd241dd4be79006)) (q (w 0x3941724be9853a 0x151a2e9c2fd0ba6 0x2f9c4074beb87da 0xbf418d4be597ca) (w 0x2fbe20c80c097db 0x2fc640c84c50e41 0x2fce39184c51035 0x9f25fac2970769))))))))) (q (q (q (q (q (q (q (q (w 0x3741724bf780ca 0xc3a5fcc31f0636 0x21ba5fdc3270576 0x2fdc140486f847a) (w 0x2ff6226807c97ef 0x5d40bd864900ba 0x189c24f89b880bb 0xa024dcc62b1716)) (q (w 0x2e2a5ffc20f0416 0x18ac5f24c018ada 0x76c5bc4c038972 0x1892602c5370dba) (w 0x14f41f1853909ba 0x8e45994c0787ba 0xeda604c3810706 0xaac2704c0b86be))) (q (q (w 0x18141f24c0d8562 0x304607b813c981f 0xf92609c0ef027d 0xd646094c158c0e) (w 0xf7c26e4c17957e 0xf3c2964c1987b2 0x18603084408a5b 0x2bf2220c34b1651)) (q (w 0x2f8c5f34b298312 0x2f9e0c48c0a97c7 0x1cda4fbc5fb13ed 0x6ec5cc4737802a) (w 0x306e1188b0e9733 0x14ba516c3dd1459 0x23744f6452f833a 0x15de1e6857691bb)))) (q (q (q (w 0x30024f6c1bb17b1 0x6f460b4bd98366 0x26460dd89909803 0x1cda5a3c197168d) (w 0xb740714737837e 0x305e2838a5881c7 0x28ea597c1bb165d 0xa945694a3b8316)) (q (w 0x11a4045845c95a7 0x1f0451f4c1d87da 0x1dd430785d8947f 0x1e064cd8780983f) (w 0x18f2610c1e31559 0x26841fb4c23873e 0x11ca4d0c84d0a4e 0x147c2a24c25888a))) (q (q (w 0x30a61a183b4984f 0x1b82615c4690e05 0x96c1224c2d88d2 0x2de2617c27d17ee) (w 0xf642d74c299852 0x4c00b87589863 0x30d60e082809867 0x1b042924c378102)) (q (w 0xd241a18a209873 0x14e429d85b89877 0x30fe1f68838987b 0x31060f281d711c5) (w 0x15ca621c033063d 0x8bc0d74c319862 0x30cc16882db1702 0x311603480629867))))) (q (q (q (q (w 0x311e2c5806b0481 0x29f403582570481 0x8145fc4c49917a 0x31362b086269897) (w 0x313e31382fd0639 0x44628c0151679 0xa5c14e81bf16ea 0x4400a86d096eb)) (q (w 0x1552629c82d0016 0x17844084b8d971a 0x8c413e4c55901a 0x1fe226807e98af) (w 0xe0262cc2ab1555 0x1dac1c04c5b81b6 0x31760dc88e90ed7 0x16e249ec2b11279))) (q (q (w 0xb645c34c5f8b0a 0x318e2d4864898c3 0x2a7c60f81df0db9 0x18240fc4c6585b2) (w 0x96c1bf46098b52 0x3cc1028a9e98cf 0x20a42f0883098d3 0x17845b94c6b905a)) (q (w 0x4400a86d1111a 0x692635cc6b0016 0x14dc0058011002a 0x31be166873698db) (w 0xed2638c015033d 0x89a639c8e904ee 0x16e0cc805b049a 0x1a6a113c0890151)))) (q (q (q (w 0xf7c214424d8cde 0x31de2f087b098eb 0xd7463cc29d0769 0x31f611d8b7a98f7) (w 0x31fe0a281430cb1 0x31ba640c09d0505 0xc72154c2a9055e 0xabe16c8a9f0072)) (q (w 0xe40ee8c6f0639 0x3216089813a9907 0x18aa621c0351885 0x1832643c4130822) (w 0xa0a306c2d9059a 0x2a9c2e44c8983c6 0x30c66188b8a9917 0x31ba646c1e50635))) (q (q (w 0x323e18e831f03be 0x2f82648c1df1719 0x248c04f4be195da 0x324e1f685489247) (w 0x32563138aeb0c55 0x325e19981010621 0x31b264cc2c3061d 0x2f463138bd106ae)) (q (w 0x326e1a3835118d9 0x1c7400880150e11 0x1b6264ec71d0016 0x209400a80110016) (w 0xd3c0eb831e993f 0x5400581a09943 0x32966368c1e9947 0x329e15881d904f9)))))) (q (q (q (q (q (w 0x16e42de85a708e5 0x5bc05b807a9953 0x91c2dd864904c6 0xf540df85830b52) (w 0x2efa03dc0130796 0x14ac03d83e50b4e 0x1ee2fa86030c02 0x2de32285b30c4d)) (q (w 0xed20b7c2cf0635 0xc6c60640b7816e 0x32ae2b0803c981b 0xb0c6558b5b0d71) (w 0x67c6368c0d060a 0xdfc3aa82ab037e 0x2dcc0d08927193e 0x6fc00a80110016))) (q (q (w 0x17d43018c6d0e6e 0x22e405b85df0a7a 0x2de1da82ab1226 0xf925adc5f50c4d) (w 0x2f3c51c4c0d88de 0x147c1bf8a3f16f2 0x164c2d985610d72 0x167464f81bf0342)) (q (w 0x4400a800b0d76 0x31b429d87371176 0x2dc1ab835d0b52 0x2884569827c9473) (w 0x4400581a1033e 0x14ec2d48015037e 0x28e405b835d06ae 0x32b628f8bce95a7)))) (q (q (q (w 0x1ae4656837f147d 0x28e45698265007a 0x327c45d86bb0342 0x4439b80150016) (w 0x16742d48c6d037e 0xd341ab853b0b26 0x2d3251cc0b706ba 0xdfc51f8ad38396)) (q (w 0x68435c88bb16e6 0xd3427083230346 0xd5c1ae81bf18da 0x224c0054c9f816e) (w 0x2dc1ae8357193e 0x224c0084c9f9472 0xd5c1ae8a39193e 0x224c00a4c9f816e))) (q (q (w 0xd741ab8a39193e 0xd341328cab016e 0x2dc1ab835d18da 0x327e61e8b789127) (w 0xd5c4498a21054a 0x7e2449c0b706ba 0xaac05b85b90c42 0x1c5a05bca391126)) (q (w 0x11ca449c10d01fa 0x2c3b344438886 0x9fa51cc011002a 0x32b60038035048a) (w 0x32be38780ff0f75 0x224c38680ff0f45 0x32c600880189127 0x1ae251cc8151471))))) (q (q (q (q (w 0x208c00880150016 0x32ce00a8b729047 0x219a65ac08716c9 0xae44d94cb78132) (w 0x1ec40e588369973 0x32f614683ac9977 0x117a65fc7d30dea 0x330e1f68cc18132)) (q (w 0x2582662c10d0621 0x186443585450bbe 0x331e04c827292c3 0xc7a664c32b0755) (w 0xb041894ccb9906 0x15c1144ccd819a 0x6aa114c37506ee 0x333e29a81f705e2))) (q (q (w 0xe45e28c5b033d 0xbf417f831b063a 0x334e1428cc699a3 0x2dba66ac0f716c5) (w 0x23432b4cd78586 0x166621c859899b3 0x2d3266dc10d1005 0x191a2a0c6190a82)) (q (w 0x204439c8cdd8a16 0x145c2ef8aae99bf 0x2abe40184ff0c7a 0x1892670c14706ed) (w 0x20ca671c53d0a72 0x9cc43387ad0396 0x339e15183b899cb 0x33a61bf831504f9)))) (q (q (q (w 0xf3c1e683d711b9 0x33b616c85da99d7 0x2f1a4a9c1b912a5 0x13d40bb4cef83ca) (w 0x33ce0ec828099e3 0x1a9a67ac0870301 0xe645054cf789ee 0x33e662188849417)) (q (w 0x33ee27d84f70d51 0x33da67ec4d11381 0xb443b14cf789f6 0x34062e08bf899ff) (w 0x2762681c4010c2d 0x752682c54d0812 0x341e13782710046 0x196a684c2d30701))) (q (q (w 0x2212685c331064e 0x315430c4d0d884e 0x34460eb87629a1f 0x5c20a9c1531109) (w 0x19dc6834d1380de 0x31545964d078caa 0x44c09c4b2d901a 0x195433b81d29a2b)) (q (w 0x346611e827e9a2f 0xfcc2aa8b5307ed 0x237e04d88de9a37 0x1ce268ec65919f5) (w 0x81401e4d1f89fe 0x185630a85169a43 0xeac67e865b19f6 0x18541d54d238ab2))))))) (q (q (q (q (q (q (w 0x16e41838b4a8c2b 0x2a4c5b782850756 0x14742c285271012 0x1e8c10b838d0bb2) (w 0x19325a5c7d11016 0xa145494d25829e 0x34a644e83aa9a4f 0x335c4064d2b8fa2)) (q (w 0x34b62b6862699af 0x34be3e8838d1a51 0x24125eac1db17a9 0x60c129814f012a) (w 0xb04184863b06f2 0x20143f18b6f1526 0x34c6192838d0ec2 0x1d8c0f9821710ee))) (q (q (w 0x2d2c2ef8d2f0bf2 0x202c11887d10f46 0x85c3e887a319ae 0x335e07b81829697) (w 0x2034161821716dd 0x34d60a387389a67 0x34de055825b1715 0x1d8a69cc53f1186)) (q (w 0x2b6c24a84dd06b2 0x31344ed82a10536 0x15d43178d2f1a72 0x17642ed85750dba) (w 0x34c25a5c7bb1696 0x34c61c683ab0652 0x34e6150829b0ec5 0x85c3e88d310f45)))) (q (q (q (w 0x34cc5a587bb0bbe 0x2d2e3dd87d10f46 0x34ce2cf84250b1d 0x34ee3f28807157e) (w 0xa6c2c7843d0b75 0x15ac3b183e50b42 0x18ac2fc85f70ada 0xcac38b8d3b0c52)) (q (w 0x1f9440388770646 0x34ee1fd8542887b 0x1e8c697843d1015 0x21dc3e8443d8fa2) (w 0x19b434182289a5f 0x20145b78a930496 0xca4192838d0ec2 0x203416187d11a5e))) (q (q (w 0x10f6132843d0f46 0x11b42ab8d3b0a35 0x1a2c67d85b90526 0x19b432d85930af2) (w 0x87431d863d050a 0x1f8c4018d311526 0xe341328761100a 0xc942ec85df1012)) (q (w 0x1e8c36e88770652 0x276a341c5750fa2 0x177c2348d319516 0x164c153863b0de6) (w 0x34ee2b08a050b7a 0x18ec2c98d390155 0x12e44ed85df0bf2 0xe3469d84610a36))))) (q (q (q (q (w 0x1a0c43b889d1006 0x11ea341c43d0fa2 0x173433785e70d62 0xddc10e814d0b92) (w 0x60a69dc38d16de 0x14bc08483130046 0x34ec112821d029a 0x1d844028b6f06ee)) (q (w 0xca419282c3071a 0x10f4341880d1a5e 0x1eec3e887a31696 0xddc184817e887b) (w 0x2d2e27f8af28d07 0x7041894d2f8e72 0x34f615283b89a77 0x6041bc80810921))) (q (q (w 0x34fe1ad87628923 0xa026a0c1890771 0x224c0c14d438102 0x1bcc3b180891652) (w 0x351614e82a3052e 0x1e5e04487970de5 0x60a6a3cbc91649 0x35146a088930f2e)) (q (w 0x10f43dd81470e72 0x352415284909a93 0x6026a5c7bb087a 0x10f46a48d450f2e) (w 0x352c3dd83950e72 0xa7414b8762887b 0xc3a3cbcd411652 0xd5c3144d498646)))) (q (q (q (w 0x2bd43544d4b8bf2 0x353e084864c9a9b 0x193408480830305 0xa4414783250caa) (w 0xa3e1c68a930756 0x19b4147868b0525 0xca4192814d029e 0x2dbc1d583770496)) (q (w 0x1d8440287e31526 0x1f441c682650f46 0xa3e3dd843d0572 0x9ea149c39519c1) (w 0xc4c10b81c11a8a 0x1e8c0c1808106ea 0xa4c39c87971126 0x1eec21e82b9051e))) (q (q (w 0x62c6a483ba84f7 0x2412336c7a30546 0xcbc0298083029a 0xe3c187818302fe) (w 0x19b4379827b0726 0x1e5c44987170f46 0x10f415c82930e72 0x1f8c40287610f76)) (q (w 0x14a44f9427b851e 0xc8c44e85f50c52 0x1f443f288070756 0x1924538850c851f) (w 0x2494407432f8b52 0x17f4077830306b2 0xa1414d82a10ec6 0x1f4413d88110f46)))))) (q (q (q (q (q (w 0x14a62ef8222887b 0x2652336c3230755 0x30bc0e0886b06de 0x19242fa859d101e) (w 0x20443d187bb0c8e 0x2044147850b04f6 0x1bcc21e87d104f6 0x10542de428f830e)) (q (w 0x3b408b468b8832 0x12c656813d027e 0x1d8c6178bcb11de 0x17f42d3859d07ca) (w 0xcbc32386490bf6 0x201c3f2827b1022 0x10f413d88110a16 0xa145a1428f851e))) (q (q (w 0x1eec14787390fa2 0x1e5e53888a0887b 0x1ce41c581470921 0xd458e4d458fa2) (w 0xa3c21e8d44963b 0xa145ee428f8f76 0x35161508762887b 0x35263d18cc90e2d)) (q (w 0x5fc6a8c36f061d 0x1e8c1958d491aa7 0x1f4414787171126 0x80430c428f8f76) (w 0x122e24585f29a93 0x180c324825f1a89 0x2044492880f19be 0x1f4414281630f46)))) (q (q (q (w 0x9c0fa8d168be7 0xe24161886b1932 0x42418941f5870e 0x1954404864d039e) (w 0xdd410b824b164a 0xddc192814d029e 0x20143f183ad0756 0x7cc40682c30ec2)) (q (w 0x2f1c0848d3a9a2f 0x192412587630a5e 0x53c1ba85c90c06 0x22741948325029a) (w 0xeb41d583771a2e 0x1e8c40682c30fa2 0x20442f986470bbe 0x7d22f9c7bb04f6))) (q (q (w 0x203c44e89250a82 0x17243e88761100a 0x7d63d1880d0586 0x15b468bcabf0c55) (w 0x1d8c69dc3610b4e 0x180c3f288070b52 0x177c324826503ea 0x1eec13d88110c8e)) (q (w 0x19220fac28f0be6 0x16a43b14d4584b6 0x1ce41c58ce09aab 0x203416187d103ea) (w 0x7d63dd87a3051e 0x20442f98a231a55 0x338439c45f384f6 0x7d415c85f319c3))))) (q (q (q (q (w 0x61c5fe45f38f76 0xbf40ba81790c96 0x3c07080d90372 0x2ff2170c2e705c2) (w 0x5d40bc818704c2 0x2cd400780e101b2 0x191c32485d10ba6 0xe2c39c82e185c2)) (q (w 0x20443dd81f50be6 0x20320fac7d104f6 0x1eec15c82c3051e 0xcac187428f8f46) (w 0x1f4438b87a31126 0x33820fac28f03ea 0x142c39c42e78a16 0x7d43e882e70716))) (q (q (w 0x9ec40887bb051e 0x9fc10b837883eb 0xb9e1b08762851f 0x191a2e9c2a503e9) (w 0x2e945e545f385fe 0x17cc1da464b8422 0x33863258d5497fb 0x9ec4088bfd0c92)) (q (w 0x2ff62e981f5076a 0x200c27a8be50a2d 0x16a455485ba9a57 0xd541ad876309ea) (w 0x9ec40883b51a56 0x200c5fe85d303ea 0x2ff64de87628ba7 0x9ec40880b70ba5)))) (q (q (q (w 0x4240c141f583ea 0x5340a7864d0126 0xeac1d6868315f2 0x174e693881084f7) (w 0x9ee13d83250755 0x26e4315849f1321 0x201c46180ab189a 0x9ea341c8090fca)) (q (w 0x9ee3b088050fc6 0x1f441c687890f46 0x164c3274d279022 0x1eea327c8bd163e) (w 0x157a693c1f51a4e 0x34ae2a2854907fa 0x33361608ccd06ed 0x195435f852513b9))) (q (q (w 0xf926aac64d0cae 0x355e2dd88ef0892 0x1722327c5270c9d 0x1b040d585210bd2) (w 0x70c06686590cae 0xb0c5a68c990392 0x1ce40a383789ab3 0xc2c0c14d5b8312)) (q (w 0x357615a86f28617 0xeca6afc3311209 0x72c4048527170e 0x9d46ad82b9050a) (w 0x35521d9c37504e2 0xaec1b981850212 0x4241938d5e9aab 0x33346aa8313061a)))))))) (q (q (q (q (q (q (q (w 0x355610c821f0396 0x7ac0c0801b15e9 0x18fc1fc83e719f6 0x10742c9845b08be) (w 0x202429382ef117a 0x1c5c1d982171aaa 0x20143f1809910e6 0x203c3c487a30ec2)) (q (w 0x15d42e088111006 0xfe61428d408767 0x349c0fa878904e2 0xcc40e1830c9aab) (w 0x42432686551ab7 0xdc41b681850206 0x21cc38b8d55043e 0xe4c1c787390132))) (q (q (w 0x20143f183b3072a 0x7d43c487a30ec2 0x1eec408880f1a4e 0xc440c589a48767) (w 0xa14043817d0de6 0x20240e5826f04ea 0x148c1298bce934b 0x2bd432686c10caa)) (q (w 0x219c13a81c90386 0x1ce44d2853f0132 0xde40a68147029e 0x17043b088050fc6) (w 0x2044405822116b2 0x88451a826e934b 0x534160837a946b 0xa146a087169aab)))) (q (q (q (w 0xe5439c886710e6 0x62c0e18a349a83 0x21c32686f30caa 0x35546a0808d0126) (w 0x26941ca83930e72 0xecc405822116b2 0x1e8c3b088050fc6 0x204469381f50f12)) (q (w 0x5f418943b38f76 0x70c29749a584ea 0x53c1c989a50392 0x2d646aa837b06ea) (w 0x247648e863a946b 0xcc408181090a5d 0xb0c0e585410626 0x196c0e18b4c8663))) (q (q (w 0xcc429086c11a16 0x20142ba891d071e 0x87c10b851d0ec2 0xcc61618a350432) (w 0x28d419882211015 0x203462a8b2d0586 0x1e243d1880f0766 0xcc640887bb03ea)) (q (w 0xa140e5835f0d05 0x21cc13882750e2e 0x349c0fa87890132 0x53469243b38f46) (w 0x24761b981808a83 0x1b0c35f85251a55 0x4240fe864d0cae 0x9cc48e8313061a))))) (q (q (q (q (w 0x88430887610fc6 0x2640e58ccd043e 0x17043d1864f1012 0x193e110880b042e) (w 0x193c361c3711335 0x1e243dd83b31022 0x150432a43b383ea 0xe4c0e481c30c9f)) (q (w 0xdec1ba8b59134a 0x1ce41fc8272923b 0x29b21fcc939028e 0x2bd432b86c1199e) (w 0xfe40e581c91ab2 0x53404c88730e2e 0x88410c821f1272 0x20143b082c3123a))) (q (q (w 0xb0c48e86c30fc6 0x1f8c19883b3101a 0x1e243d18761100a 0x349c3dd881103ea) (w 0x40e0818d4e8663 0x240a1d9c5250a89 0x86410f81c90386 0x1b0e110837487f3)) (q (w 0x240c32c8c3913b9 0x9ec3e848738582 0x7d43c487bb0f46 0x247655e89da84f7) (w 0x122e2e4848b0b99 0x196c33986d70a42 0x277619483250caa 0x240a51ac52716c1)))) (q (q (q (w 0x841458a6d811a 0xc441b6827504de 0xe240e58b2d90d6 0x20143f18b2c96b3) (w 0x153a596c3890ec2 0x14a629385d90a52 0x15f45b0c4310b35 0xdb4294880b0b02)) (q (w 0x201432d86cf0572 0x30e61c387610712 0x143430e82e117c9 0x14a42a783f30aae) (w 0x1ce43f288070a4e 0x1f443dd827b0716 0xb86198889d101e 0x16041bd805901cd))) (q (q (w 0xc3c170880b0442 0x195433985231872 0x7040e481c30356 0xe1c1c485c1165a) (w 0x203c44e8b591012 0xcc431787d104f6 0x1eec3d181f50f12 0x39e3f188050ec2)) (q (w 0x17342f180cf08f5 0xdea170c6a30b92 0xb8429082210a82 0x7240d586550ce6) (w 0xb0c1878b4d1ab6 0x1f8c5ac80e7101a 0x1e243d18761100a 0x9ec1c3838903ea)))))) (q (q (q (q (q (w 0x227440787d10f76 0x2afc5ee871681cf 0x2d662858a22965b 0x30e62e585df19bd) (w 0x87c0108657019e 0xe9c0d5826f04e6 0xb0c5a683130652 0x1f8c0e58b59101a)) (q (w 0xe243178761100a 0x333e1c58739070e 0xc341d38b4113b9 0x24fa4eec2c30712) (w 0x24fe02c857f0a16 0x24fc32b80d31871 0x122c290822106f6 0x195432d86730dae))) (q (q (w 0x27740e481c30356 0x333c5ac880d0586 0x18bc3b088050fc6 0xe2c39c83870712) (w 0x1f4413d80e70c22 0x7d43c487a30f76 0x28cc18840e78662 0x9bc13a828502fa)) (q (w 0x122e0e5827b86f2 0x151c14285571749 0x2776010802904e6 0x9cc5a0c2851749) (w 0x15142a48557004a 0xc4468586c10a4a 0x87c10c887313ba 0x20143f1880b0916)))) (q (q (q (w 0x9ea245c1cb0ec2 0x277448245258442 0xc4c10f8219064e 0x1f8c1ba8d5b061a) (w 0x21ce0e58761100a 0x202c43982c30915 0x122e0e58ccd0a4a 0xfcc0f084811a19)) (q (w 0x10fc2d283e50ec6 0x9ec10b88bd05de 0xae454185dd0eea 0x202c29387e5100e) (w 0x78624588090a4a 0xc8c0be8ae904e5 0xddc186827b8626 0x25f44a041e183c2))) (q (q (w 0x164c324850d0a4b 0x195c35f8523179e 0xde44058d35127e 0xb0418383f90a52) (w 0x201c40287e30572 0x20242e087e50ec2 0x249a1fcc1c90382 0x202c10b88738a4e)) (q (w 0x7841fc86c306ea 0x2d320f0c48b1012 0x172213dc2c304f6 0x1afc0d585210bca) (w 0xfe40a6865687f3 0x87c10c827b0392 0x24e436183751ab6 0x122c0f0880d0586))))) (q (q (q (q (w 0x1eec3b088050fc6 0xcc40fa87890f46 0x30320f0c80f01ce 0x16742dd8a7113ee) (w 0x1f9440382890de6 0xac45d2427b850a 0x167456f42898aae 0x2e92144c2890ec6)) (q (w 0xa262ab82890556 0xc4404680211205 0x122e3b088050fc6 0x1e2249cc18d0189) (w 0x9bc13d8a6d012e 0x1d8440287e304ea 0x7d43c487a30f76 0x2dc0f0427b8662))) (q (q (w 0x33620f0c0e70662 0x86413740938126 0x13342f849dd849e 0x195c30c861d0daa) (w 0x84245808d0402 0x9bc1428a330622 0xaec160836d04ea 0x170431787610fc6)) (q (w 0x72c4ee8803101e 0x15d414483b28917 0x5f413a42898b82 0x202c11083b386f6) (w 0xc4c68586c10512 0x203c4ee848b061a 0xa260e58761100a 0xa2216fc0e505bd)))) (q (q (q (w 0x39c19887bb016e 0x7d43c487a303c2 0xecc10f81028513 0xc4c6ad83270caa) (w 0x203c4ee8b4d0767 0xb0c3b088050fc6 0xa2440680b70917 0x1e243d187bb0396)) (q (w 0x784073833103ea 0x1864100827a8513 0xae429385d90bbe 0x9ee0fa878904de) (w 0x191448185df1a91 0x2f3c2c0859300aa 0x148c04986be8dab 0x8413d880b0daa))) (q (q (w 0x9bc1428a330622 0x1f8c160836d04ea 0x203c4ee8761100a 0xa24404848b101a) (w 0x7d43c480e703c2 0x8619887bb0f46 0x277401083b30619 0x1e8c3b088050fc6)) (q (w 0x203c0f081f50f12 0x15450c40218f76 0x954433857f179e 0x2d842c04055849e) (w 0x1b3c291827b979e 0x15432a865b0ce6 0xdb418385291016 0x1f8c15c82bb0582))))))) (q (q (q (q (q (q (w 0x20243178761100a 0x17040e181c90382 0x26744508a128577 0x1f94403852707e6) (w 0x122e367859a8767 0x160421880590cb2 0x1ce2294c62f179e 0x14a20a5c14b127e)) (q (w 0x33402a8659174e 0x52c3b087e3061e 0xe444c4873880ab 0x1a6c0a483a28723) (w 0xe4432a866f0c9a 0xc8c19983270e2e 0x202c0a58055064f 0x20143f1837b0766))) (q (q (w 0x20241d2862f0ec2 0x21cc40540558b82 0xaec02a82170442 0x70c0e481c11012) (w 0xfe40a7865680ab 0x5f40668271049e 0xdec3b088050fc6 0x178c23d42bb8586)) (q (w 0xe8c2e485cd0292 0x1a8c360869b0a42 0xe441fc8d0b0cde 0x2fec19183330e2e) (w 0x20142ba82bb1aa2 0xdec1d2862f0ec2 0x133423d41498586 0x195417a861b0b96)))) (q (q (q (w 0x1964326824f0d6a 0x32640be80cd10ce 0xb0c3b088050fc6 0x524405814b064e) (w 0x1d8440287e306f6 0x203416183a50c5e 0x1b042f2865a8293 0xb8406785210b96)) (q (w 0xfe432b818507f2 0x87c10c837104d6 0x203416181490442 0x840e481c300aa) (w 0x1d8440287e3101e 0x7d43c487a30f76 0x78407388030662 0x39c19880b70512))) (q (q (w 0x1562ce85ba8043 0x884073c09904e9 0x52e24e8d568293 0x249c322851d1251) (w 0x85c110880b0b3a 0x17940d541e186f6 0x86643b87ba83eb 0x5fc0c1809515e9)) (q (w 0x86610c8810843f 0xb22135c5271719 0x2dbc67d814d0d22 0xa141258cfd0922) (w 0xe3430a8a931a46 0xc143b088050fc6 0x203c19b833b0f76 0x92e40180210b82))))) (q (q (q (q (w 0xe3454982871a45 0x1f8c12587890513 0x20444018761100a 0x203c10c833b0f76) (w 0x1344681851a8497 0x18ec129865b19f6 0x1f8c1c689cd1526 0x1eec4018761100a)) (q (w 0x92c62a880d101e 0x203c10c833b066e 0xa9c2dd424b9022 0xd1c1a887628577) (w 0xb862b687628593 0xf943b1847f13cd 0x16842cf856d0ad6 0x1f9440385bb0b7a))) (q (q (w 0x1094118858e864f 0x15b42d883e50ec6 0x2ae4314862b0bee 0x2a2c64387e5100e) (w 0xc8c010832708c2 0x204454982850432 0xe4612587bb1006 0x18a445285f7131d)) (q (w 0x17642d58cfe8747 0xe8c581861f07ca 0x16ec2de8c2f0ad6 0xe8e01087e5100e) (w 0x196c57a82eb12f1 0xfc422e83eb19f6 0xf9423786f30112 0x18a43b185f70492)))) (q (q (q (w 0x146428d84b91572 0x1d8440388050fc6 0x321c23081fd0fca 0x1a0c29f86dd0746) (w 0x2a4c142839117b2 0x843dd88031022 0x86612582190646 0xe462fb8b030c51)) (q (w 0xe8e12b825f0b1d 0x16ec2de85ab156d 0xfc62378bd28767 0x1d8c1c883f98766) (w 0x1a0c29f86dd13aa 0x11ee2e987ba8723 0x2044290c38d0cd9 0x2a2c31445298f76))) (q (q (w 0x1bcc23783e50bee 0x14a464383ad051a 0x1f94403832708c2 0xe3412582190f12) (w 0x1eec01088031022 0xc8c1c8432788f6 0x88448588770de6 0x201c193880b17b2)) (q (w 0x8643c480990fca 0x1eec01088110496 0xb444d9421988f6 0xacc1568762864f) (w 0xdd4068868c8723 0x278c55845ab86f2 0xfac23284588ba7 0x108e35686a90846)))))) (q (q (q (q (w 0xcfc15c81a90451 0x2bd407b80fb063a 0x108c3438699043e 0x53c2e984fb09ee) (w 0xc8c0fe86830922 0x15d423d83ab1526 0xc143b088050fc6 0x1eec408838d1006)) (q (w 0x843c4824b0c22 0xff467b86c681f7 0x147c5ef85451a56 0x2fdc0b78cf88353) (w 0x6a40e0828117f2 0xc8c0fe86830ba6 0x202c23d83ab1526 0x200c40287e301f6))) (q (q (w 0x18443dd8811071a 0x1e2410c880d0496 0x2ee444240fb8042 0xc6c5fb8bba82df) (w 0x1f420d4c1e51672 0x17a448f421f88f6 0x108c15c865b06ea 0x60407b814f063a)) (q (w 0x20143f180990306 0x1eec2ba80210ec2 0xa1c2e984fb09ee 0x14ac1d58a9303fa) (w 0x87c29486830a7e 0x1eec408838d1006 0x3ec10c880d0496 0x32e436142198fa2)))) (q (q (q (w 0xa145ec86830a7e 0x20441c685291526 0x202c13280210496 0x1f4410c80fb0f76) (w 0x31044378bbc81f7 0x87e150864a8433 0xa6c1188c4104f9 0x92e4fd898c8453)) (q (w 0x200c407871717ca 0x155c4ad89ec87fb 0x1d8c67085b914e2 0x1ce414283fd068a) (w 0x87c1d5838b075e 0x843dd87e50646 0x101c1d7421f901e 0x11b426683890d4e))) (q (w 0x146428b83ad08d6 0x1bcc17489f509ea 0xa1415082a70ec6 0x1f8c2ce82190452) (w 0x1f943b08807100a 0x203c01088030f76 0x433 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,79792682979110599140712462),(16,12483739734),(30,8560329705972183711912),(42,139103993200816),(45,247610677466957843638193053736),(46,76472675432724834878128272),(48,111611974123661),(49,7158129430352400441490),(61,344407132515118404760361015938876989309089),(63,1067447680156934282),(66,1425454),(73,14942159963120948363279),(85,136905037242544),(91,16980582593),(106,12470521474612927840340),(107,66498742309027761852973196),(113,134156727574675),(115,3154460710),(121,73450729886136926427529384),(125,138551351525462),(129,14351864157160289263626),(131,53199119357155448965939336),(164,58827831894054),(165,8412710712440176263344),(169,6899789433930282745942),(176,1171478),(179,1115162498626862568999740453831568170053509146),(180,9150404751430072582169),(183,6494042126903478927446),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,2312442309423725647719788750356546),(212,8523269561548874842287),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(232,10846928735012546469894),(233,10847144907794660253702),(234,10847144912192706764806),(240,76468801229104255399747610),(244,1040455772226904199),(245,8523413684433464967302),(246,1035927981531660455),(247,1035923583082487942),(248,1035927981128999046),(250,1000292126065686686834744426530),(252,16980541613),(268,626472621950026011448783323201),(269,2170465435547780508135207559380998),(271,76473708513457102499004481),(273,128101225758776),(275,43983686475788),(277,10994736881380184383498),(288,837765199746654346),(289,1053937981860438154),(290,1053944578930204810),(291,1053944579064422538),(293,544988887131889689),(294,11695686131284848214050),(296,1058448728716075162),(309,1094503917570801798),(317,901257829248209510607052177450),(324,20771641853318679109707976815784820770),(327,6494042121949904592922),(329,68723436568605),(340,68915893003520062491336849),(343,1094477526137757831),(349,129756332155025),(356,1121498024323154006),(357,11289920815357093109778),(367,950361788171845811),(368,1121524412400894038),(369,1089971177462849682),(370,1089973376486105234),(371,9187311813606010724438),(375,1094503917571096746),(389,31339772698638),(403,73450729872625577655386280),(407,9335079428676514062493),(408,138550948839510),(410,35738087759897),(456,98967925956694),(465,129206173704365),(473,75264044941185760913391789),(478,106115221422225),(488,14794739153262386675778),(504,1026937277300359313),(505,127008761258150),(506,15436677319),(507,13423403142),(508,75264044941178063124013201),(510,136349643096129),(514,70729060363004822636822699),(518,9335146996966924705946),(532,128656552321162),(539,563009333223710749),(542,97311141584921),(543,129207784546474),(544,869296444452053046),(545,121510062260368),(552,16980541675),(574,1522279351851835410),(577,133055135768722),(581,1837536825003573292),(596,7301964594057559489180127000682568),(623,16644776088),(624,819754099772031030),(646,9335079443521531822237),(656,101713214709819),(657,194621209362531),(658,129757875871910),(661,16242229475),(662,16242262243),(663,29922832695026112912244742),(672,14351864159359312551942),(684,68727597441077),(686,1621353597059530792),(687,1621361843598065704),(697,1117020816129196200),(699,9335174031210213695688),(705,8670987639222433071242),(716,1639370194860875820),(717,1639378441399271468),(725,2312442300960211771139970346336296),(727,1135037413930401964),(745,9187041551993266511932),(759,13724918087124272185396),(760,13724936101522781667380),(761,139102986379445),(772,1139547061408399533),(773,1117027414004367540),(774,9298262511619103187123),(775,1135043461982617780),(778,4612231007314788229180),(792,32887555836044991548041888464164121765243184095304),(806,14351864145614343323654),(807,2028404386283927211470834052063238),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,3318025),(816,3350793),(818,3318039),(820,3350811),(821,14499591230488700059682),(822,12415672380),(823,14794739135668052885538),(824,14499591248083033849922),(826,102816082608267),(827,3186983),(829,6241755206),(831,3350823),(832,842273746773524627),(833,9298280510623711019094),(837,13490323593),(839,11326598117525976858630),(842,614054529363309102598229131288),(846,80273610948675),(847,2028448957264014187361744988487686),(848,14647165200672710262850),(850,3318109),(851,14942313105852063088706),(852,15052993570294320398402),(853,139103993299117),(855,3187027),(857,80273610948709),(859,307039356319737415769300418588),(860,1035908187906162790),(861,1089951383434608754),(862,702641815480746012),(865,481918149437308975),(872,1116972981198831736),(876,1053922586415644778),(877,125903880405126),(878,15705358563),(882,136355885244595),(900,684627416971264024),(901,1121515068766748853),(917,122408203798455938494070850),(923,1026919683100868776),(933,1121524411998199942),(934,56630755123255),(936,819735405792378934),(938,837749804301860922),(940,864771402066083904),(942,30790016974873),(943,35738087784477),(945,98967590600790),(947,80273610948704),(948,16980345037),(949,8633918497494601662635),(951,5838675985),(952,20106601897586841678289148997976522786),(954,133605831123122),(956,1135035764528775372),(958,1135006073687965820),(960,102266258800666),(963,76473745672681269380055234),(966,129206576324753),(968,9187519004480590168217),(969,76473745596115677668245698),(971,9335115476168250769584),(1041,1035926881885814886),(1059,1026942225639678146),(1060,26391433527313),(1061,12550815771),(1062,1094503917638443206),(1063,100617260703894),(1064,129205167079599),(1065,100615380738099),(1066,1058448728514674830),(1067,463901001410535466),(1068,102807558807566),(1069,828762948495417479),(1070,133603213631658),(1071,12470512452569527910470),(1072,828762948696744083),(1073,6752310054181652938822),(1074,15839617219),(1075,481917598943272974),(1076,8965991420966902775942),(1077,544971292731129894),(1078,1135043461982617785),(1080,129204361732235),(1082,837771247731761298),(1083,68723839295544),(1084,139103993397456),(1085,1044962122311065775),(1086,1139547611231568050),(1087,139103993348298),(1088,9334921798841869369497),(1089,136905573990601),(1090,80273610948694),(1091,2176963522319282823190),(1092,1121530462130856089),(1093,86322065752122),(1094,1134987379708313724),(1095,1139531664957218976),(1096,1040432131049119914),(1097,12215058455),(1098,2072805),(1099,16980418780),(1100,100065961238662),(1101,106114617548960),(1102,1116998272918667321),(1103,1040432131183337622),(1104,1139536064882999490),(1105,136351656386614),(1106,9187573042176412975271),(1107,1116998272918749241),(1108,14315123807345938333762),(1109,7121285487298574753916),(1110,1139547611231617208),(1111,869297544769192109),(1112,102816283844747),(1113,12550815883),(1114,6899852479376994861102),(1115,1058448728581857446),(1116,12953518255),(1117,1139547611231699122),(1118,1094504467595583658),(1119,1135044010932404326),(1120,1139547611231748312),(1121,136904834859094),(1122,12953428128),(1123,1044962120432017583),(1124,1040432130981970062),(1125,1134992872366907451),(1126,68723839205405),(1127,8929061886975671803965),(1128,842269348726947979),(1129,1121523865061171353),(1130,15503745190),(1131,783706608773414958),(1132,1053905541636317280),(1133,116560246309013),(1134,9298276039463033012434),(1135,842269899086766219),(1136,114361021833383),(1137,9150648036531136495784),(1138,869295345141883022),(1139,1035930179346415643),(1140,102816619602090),(1141,16711983288),(1142,842274297670213779),(1143,14564270256),(1144,136351119515694),(1145,1116994424628682904),(1146,35737886384145),(1147,6494024117452704669832),(1148,74962108728774972057002160),(1149,15570149425),(1150,9298212957179056849065),(1151,7084382987553988771984),(1152,102816753819802),(1153,16616688732438838669006218255830958086),(1154,2028404384168011861222355525255174),(1155,544999333096259609),(1156,481917598876090382),(1157,292759817121046542),(1158,563016481592983602),(1159,8633913992245169733770),(1160,1116976274834137143),(1161,12953518249),(1162,9150422825756194070571),(1163,463901001343385614),(1164,463924642386993199),(1165,563013732344274973),(1166,9187577554575287926978),(1168,129756063727760),(1169,1058470166910853254),(1170,66524816007216),(1171,139103993348266),(1173,96218408665131),(1174,15089828501748160110606),(1175,139104597401820),(1176,1116999922856960055),(1177,1117027414004408500),(1178,139102986346675),(1179,16979501149),(1180,62871263855890825760325768),(1181,134706416476306),(1182,12953510057),(1184,129757875929289),(1185,1044962122311188519),(1186,13959536745),(1187,58639654561363699512197254),(1188,15772434637),(1189,9187577545770603921478),(1190,139104932823253),(1191,7084252354570109820987),(1192,130307833028746),(1193,1116998273120706712),(1194,8412710709141372993730),(1195,76171514204266814009647305),(1196,544999332425170969),(1198,1040432130579177622),(1199,9298280542513307254996),(1200,601675432936124829964601581606),(1201,1094477526070509718),(1202,1094477526070542490),(1203,9335110972568355045570),(1204,1035875196986581031),(1205,14564253847),(1206,133603213631642),(1207,136905573990569),(1208,819750799357165583),(1209,5838684185),(1210,1094498968359362743),(1211,828762948898046099),(1212,562985691509047322),(1213,563016481593032760),(1214,127007620407462),(1215,1099011915513651410),(1216,68723839270941),(1217,15089828501748159987722),(1218,129757875806377),(1219,136904701509808),(1220,106115221397657),(1221,11812020305),(1222,936815248852656153),(1224,8560266647881624453293),(1225,134702725243050),(1226,213009),(1227,3959660566),(1228,101712946692184),(1229,385050),(1230,139103993348301),(1231,1099011914909311159),(1232,1094503917638443208),(1233,100616656593031),(1234,2029367053930761338907),(1235,129207784259723),(1236,1121523865061089449),(1237,56630755123222),(1238,123314123386402266510065730),(1239,180241),(1240,15570698321),(1241,8486331036855090659496),(1242,5838921754),(1243,48384350666807),(1244,5111783785897200194555966939070636),(1245,10402586679),(1246,139104932823221),(1247,127008761110697),(1248,6510280777),(1249,68725987016733),(1250,14831853656),(1251,56630755123282),(1252,824256049930616982),(1253,1121502421899804825),(1254,563016481593065532),(1255,1121523315976634537),(1256,1044962122311065769),(1257,1121523315976364201),(1258,1121529913046130869),(1259,47832514355250),(1260,1044962122311205058),(1261,136905574113496),(1263,14563418204),(1264,14832836705),(1266,1269774),(1267,1121529911972389045),(1268,101708516966438),(1269,1121529911972421813),(1270,76473561164692741804105885),(1271,139104597409885),(1272,108807751447820059793752134),(1273,139104933011692),(1274,16980467932),(1275,139104530301141),(1276,66526963753040),(1277,14026547288),(1278,14831853648),(1279,128106058088617),(1280,15839133801),(1281,1121523315976503490),(1282,136905037242576),(1283,101167352135815),(1284,1121530462130938039),(1285,123617277192009961460531234),(1286,1121529913381945557),(1287,2028456387322249135360833805762570),(1288,936815248785547289),(1290,2454458794962264474872131665592386),(1291,1040432681274515591),(1293,11878801464),(1294,129756331253816),(1295,12507189738243388162054),(1296,810743601982406702),(1297,139104933011676),(1298,544999332492271641),(1299,75264635322574957228515506),(1300,11878801468),(1301,127557307998268),(1302,1135044011537137865),(1303,5838921742),(1304,5838921745),(1305,12953452601),(1306,1139547611231772903),(1307,3691200537),(1308,98967590600800),(1309,8117508750867732578449),(1310,8117526747124300202137),(1311,837768498281513018),(1312,13318846477486608433158),(1313,259998239548003133278107533346),(1314,1269777),(1315,3959660561),(1316,56630687957006),(1317,129208186962093),(1318,9187451394952519974969),(1319,12550619187),(1320,12549775387),(1321,106115154288793),(1322,16980475997),(1323,9597173830),(1324,139103993299149),(1325,8929066404873380454570),(1326,13282200732404309229640),(1327,13466573562360965169186),(1328,1121529913046376658),(1329,1121523865060974745),(1330,1121523315305160857),(1331,127008761258182),(1332,134702725243034),(1333,12953321617),(1335,15839338695),(1336,15839338672),(1337,1089973926376145066),(1338,127557309046929),(1339,101167351095335),(1340,623996742166823858302160109778),(1341,139102986543277),(1342,1094504467595583690),(1343,16980467805),(1344,106115221397649),(1345,1139544311555596466),(1346,123615616849935886723506194),(1347,1058466872805515403),(1348,12550815901),(1350,139103993274569),(1351,102815746990219),(1352,129205166907531),(1353,68723839295536),(1354,1139547609419415733),(1355,8633918497494803005611),(1356,129205167038618),(1357,1135035764461666505),(1358,134698295296056),(1359,1094477526137757862),(1360,1139539913844850889),(1361,68725986951197),(1362,1026942224498704541),(1363,136904768422005),(1364,14026547292),(1365,136902151168176),(1366,8929061901822569136274),(1367,9187307279764041465885),(1368,9187577480348923600956),(1369,1139547610493149365),(1370,63227757641747),(1372,1121529912375042229),(1373,1139547610560561369),(1374,1044962122311344322),(1375,9187505488733100589209),(1376,1135041812513849523),(1377,1121523315976642754),(1378,1269782),(1379,102816619602074),(1380,116004383023126),(1381,1139547610694869089),(1382,1139547610694746281),(1383,139104932954293),(1384,15839133777),(1385,4243215040154167599151),(1386,139104530170037),(1387,133605830836371),(1388,76473745663678469782438082),(1389,1135035764461740233),(1390,53332153073689),(1392,133055135768755),(1393,1121523865061171369),(1394,9335174018565091754189),(1395,139104060121269),(1396,12953518129),(1397,1135041812513890484),(1398,76171514204269013099806900),(1399,122407687177019236001398790),(1400,102816082509963),(1401,6510313489),(1402,15089733922307694616582),(1403,68725651284021),(1404,117269494144196338226946082),(1405,122105197422654854925770786),(1406,106115020095641),(1407,819734303528853558),(1408,12550750365),(1410,792729752825897095),(1411,941364485729689775),(1412,96218677125262),(1413,129205167055002),(1414,73450914551760238665105602),(1415,96218878656654),(1416,5838675982),(1417,96218408689806),(1418,133603213615274),(1419,106114483224721),(1420,133603213394067),(1421,8117409653533988520083),(1422,1049465169229701263),(1423,9187577560622870315190),(1424,73450582312183234219262006),(1425,1121529913046163637),(1426,1040428282691272873),(1427,12550750355),(1428,106115020071065),(1429,91812442529806),(1430,5050884557558932928389536868130864),(1431,1117022465396433069),(1432,114912589840528),(1433,873796744135131270),(1434,8966135548799832473746),(1435,16616688737389691836617105506075492358),(1436,1040432681274695830),(1437,6567734513308464062525),(1438,7158124910807975280774),(1439,127555161399467),(1440,139103993397297),(1441,35738087718941),(1442,69518621698681120282239015),(1443,2089335797133173826439968242941962),(1444,15369437304),(1445,68725986533393),(1447,139104060088499),(1448,12953518253),(1449,127008760782983),(1450,37783175100541702561488938),(1451,136904701657254),(1452,139104933011613),(1453,1139547611231748280),(1454,9335174031210079281335),(1455,16980541651),(1457,385046),(1458,463901001410535438),(1459,48384350765111),(1460,1121530463204548777),(1461,129207784284330),(1462,129207784399021),(1464,8929021365024385925136),(1465,8929034874177625145458),(1466,8412584591307564245134),(1467,7158178970498392998043),(1468,8412526042313250930856),(1469,873801143859667114),(1470,873801143859667117),(1471,1139547061408858292),(1472,864790096045736000),(1473,7158124925653261443218),(1474,824256600088977543),(1475,9298276039463032791218),(1476,1135037413930442924),(1477,1135035764528513196),(1478,127008760971398),(1479,1094503917571063974),(1480,126456722677824),(1481,1094503917638443174),(1482,101716571013289),(1483,6862977020473640075402),(1484,1139547060603052205),(1485,1139539913509036205),(1486,102816082665626),(1487,102816753819818),(1488,14295900304),(1489,833266548525547670),(1490,139103993397424),(1492,6510280721),(1493,8929066406522781909138),(1494,8486321992267675230262),(1495,102816216883354),(1496,1058470170803527855),(1497,1121502421899878560),(1498,1040455770549117063),(1499,792729753027223687),(1500,96768768532615),(1502,58639691477384140665700490),(1503,1139540463399272642),(1504,9335079431976256905387),(1505,129207784300717),(1506,134702725243019),(1507,130303873360038),(1508,70729023428980979902275750),(1509,1053944579802652841),(1510,65289410570967669760229521),(1511,486447590205251631),(1512,9187577554575019221164),(1514,1121523315976298665),(1515,75264155684704996470218931),(1516,1135044010999939241),(1517,1121502422369714342),(1518,35737819283481),(1519,517972787932479526),(1520,623997044361371742119478616244),(1521,10201538649),(1522,16644243545),(1523,136902150955161),(1524,869295345141883040),(1525,57181517570086),(1526,1103483076057931942),(1527,70427603743407104456769676),(1528,1053925882802675799),(1529,1089954680358510679),(1530,106115221545133),(1531,96768768655499),(1532,8929061902373466046630),(1534,9335174018562071527510),(1535,128104850071694),(1536,616555801939071663091001532552),(1537,127555698098265),(1538,70730536080009972552138919),(1539,16711983256),(1540,7158178969947227742342),(1541,136902150979737),(1542,8412670175644946546833),(1543,75264672202539662455619765),(1544,7969822190145161461783),(1545,65288783476248604570755208),(1546,76473598022154291630325941),(1547,16980467917),(1548,14564303000),(1549,129204361732238),(1550,463924093771964433),(1551,9298276039463032750258),(1552,73146875099735434166681735),(1553,563013731270271005),(1554,130306155282576),(1555,517972787999858726),(1556,68915892985501815422681256),(1557,1134986279256858705),(1558,702640713217220636),(1559,8744810635517526139046),(1560,623996741945458425264772317352),(1561,4929100957977402469016370397888576),(1562,96768768458791),(1563,96768767614991),(1565,7121276478999942758446),(1566,1876144),(1567,1135033558256771143),(1568,74962108706231131907154087),(1569,101167351849095),(1570,7158129430351393734795),(1571,71335294344893546842390699),(1572,73450951463264431780536494),(1573,73146875104243433854083241),(1574,136905574113464),(1575,9187523484988258820246),(1576,4624869764775942602002249773301894),(1577,1116991675178483832),(1578,1135040155125456982),(1579,1058442681200779430),(1580,136902151168173),(1581,102816283811987),(1582,8633918500243850543278),(1583,1058473471016042667),(1584,76171477315281164759933111),(1585,16980345005),(1586,5111781311830583955540573393682601),(1587,130304678707373),(1588,73450729886136926427553966),(1589,76171477310752275358351477),(1590,124806650757288),(1591,8412557571359201657000),(1592,564559297457987292910505246854),(1593,58337570707452373950128295),(1594,128657156300938),(1595,9150404784419448447030),(1596,106115221545129),(1597,136902151102633),(1598,1058452577610760367),(1599,15089733908563463725062),(1600,788223404419457159),(1601,68915671629080378624761991),(1602,65288783485251954930679943),(1603,136903225057464),(1604,824254950485901447),(1605,9187523484983694737458),(1606,1040432681274720431),(1607,69823878640316744065187990),(1608,1040455771018829958),(1609,56631426211878),(1610,9298280542513306992820),(1611,544983387358937113),(1612,517946396499173398),(1613,1121521114201645228),(1614,810742502202212376),(1615,810744701695393960),(1616,824254950418882710),(1617,68915929865476964667949194),(1618,76171477315255875388407976),(1619,869290946759827591),(1620,1139538262496772240),(1621,9187519004478308466856),(1622,70729023428980979902242951),(1623,102264782405655),(1624,564555065922452710034360025104),(1625,8929251051358054056050),(1626,463901001410535441),(1627,58827831902255),(1629,9150620988537844391975),(1630,35738154819601),(1631,864770299735277615),(1632,4966629423),(1633,56630687907887),(1634,47832514355238),(1635,3221610534),(1636,35738154885145),(1637,68915671629080378624622727),(1640,1103488573884522677),(1641,11878653990),(1642,1237039),(1643,1237006),(1645,6442901527),(1646,16980541597),(1648,626469295596236646196434034774),(1649,16711983320),(1650,70730646769417284110114830),(1651,106114617442449),(1652,6899915550115562381482),(1653,138555110088899),(1654,1099011913835569335),(1655,1067480117562171565),(1656,720662262377971805),(1657,792729753027199111),(1658,3154329617),(1659,122408351372412926619615298),(1661,123315045737123898500644930),(1662,8120967241),(1664,6863017558368784269427),(1666,1044962122311278786),(1667,16949685320931284596141119062757670946),(1668,102816485163155),(1671,9298248950786871181368),(1672,6752319075129434103894),(1673,5903665253400882323595),(1674,65288783485255803557019783),(1675,75264192587193745604542617),(1676,1058442681200525451),(1677,127008760971407),(1678,20771215915288153484462596383238602758),(1679,702630267856855126),(1680,70126220951324129169359015),(1681,20771641853318679109707977365339308066),(1684,9150449851749722759228),(1685,13282196221657587449894),(1686,136905573728425),(1687,702630267856797713),(1688,1121530463136784464),(1689,15772262570),(1690,85767678812187),(1691,76171514168240217020301483),(1692,98967926202454),(1693,76473745636652471689748633),(1694,12953444512),(1695,7121276477350540943446),(1697,96768768655375),(1698,139102986281131),(1699,579425760714622238660811366566),(1701,1121529912375124149),(1702,2028448957264014187375489957715974),(1704,2250768520160596942870),(1705,274752016621166614),(1710,106114751053840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb445418c8d0db9 0x101e5fb8bbc8453 0x2e643b1842383ae 0x1f941148d390352) (w 0x11ae28586488453 0x6040678083021d 0xdb41b885cd02fe 0x21ec404851f0afa)) (q (w 0x8418285930b66 0x11ac15386f30f76 0xe2419d81ab0cca 0xeb41d782e90e72) (w 0x20141428d391686 0x1502067c7bb0ec2 0x19540c181810052 0x151413f855b0102))) (q (q (w 0x70410b821d17be 0x238c2c98c2f0afa 0xa628f81b505d2 0x2e640148d1117f1) (w 0x46406781a91012 0x8a4406852d07fa 0x1f8c10f82191016 0x1f943b08807100a)) (q (w 0xa640780210f76 0x1f42067ca71177d 0x1ce2014c0fb0052 0x29c431089ed0ebe) (w 0xb2469c8ce10b72 0x1eec3f28323068e 0x2784314410f8042 0x33c69c860313ea)))) (q (q (q (w 0x43c3f288070b3a 0x12e44f785168433 0x2acc30185b30c52 0x30ba10ec0211a72) (w 0x190c2a2821f8382 0x12e428f851709ea 0x27542ab8629101a 0x202436e8ab30c06)) (q (w 0x202c3f280210352 0x175c47785768453 0xdb640385f5115a 0x1d8c2a285a91401) (w 0x2fe428f81c103ae 0x1b74114836d101a 0x1f9401081a91012 0x43c10c821d1016))) (q (q (w 0x3ec3e888030052 0x43e1918a1a8053 0x8661a2834f0ec5 0x143210ec1111109) (w 0x22b45ad8a23082e 0xa601487888453 0x201c08788f91749 0x18243b1447b8b3a)) (q (w 0x2b9c1068c490923 0x167423d80cf0b3a 0x11ee13287e5100e 0x82294c21113a1) (w 0x249a193c1b5064e 0x6e4193852b188e 0x16743e8847b04ca 0x1922193c02901f6))))) (q (q (q (q (w 0x83c43c846113fa 0x3ec2ce88030ec6 0x7e42e889b28ab7 0x156c0d98257124e) (w 0x8401480fb04ca 0x11ec3f28807019e 0xa407d859d0fa2 0x1824120455b864e)) (q (w 0x14ac493858b00d6 0xa413283270ab6 0x2a0a193c0fb0b3a 0x15de293855b85a2) (w 0x201c2868b430e71 0x11c44a045e38fca 0x1f4414282b70bc6 0x2aa402a45e38b3a))) (q (q (w 0x6e44fa84f50bc6 0x99440187bb036a 0x33a2f1c0fb0052 0x16743f288071892) (w 0x8423d8c4a8c3f 0x187c24882650c3e 0xc9c2f180cf04ca 0xa43f288070b3a)) (q (w 0x151a193c7d101f6 0x12e420d447b8382 0x29bc2b7804b08c2 0x14343b185190a2e) (w 0x191432485fd09ea 0x312025c7e5100e 0x61c02382150b62 0x12c04586f30566)))) (q (q (q (w 0x9bc39c80810382 0x1eec1108b4310ce 0xeaa248c021069e 0x123c2f845ab8b56) (w 0x1402247c6190c3a 0x146428d841f099a 0x123c2ab85bd08c2 0x1a9436b85930afe)) (q (w 0x1ce457d865b0096 0x16ac1c58387074e 0x7cc2488285050e 0xc143b088050ec6) (w 0x1eec110862f0042 0x22c379404b8b82 0xa141568867091f 0x201c0d985a911c6))) (q (q (w 0x156c02544918f76 0x297c2cd404b8042 0xe241c3833b0a03 0x1a822adc3ad075e) (w 0x1b342a1848507d6 0x166c2ab846f07ca 0x16e42dd8a710de6 0x156c142828d050e)) (q (w 0x2f3c2c085930862 0x1244025880d0a3e 0x201c40287e307fa 0x203c31787e50ec2) (w 0x200c3dd88090442 0x341a025c80b0dba 0xe241c383af0676 0xc143b08805075a)))))) (q (q (q (q (q (w 0x1eec110880f0042 0x14745e744918a7e 0x77c2dc854f0b26 0x11c42de455b8aca) (w 0x169c4aa459b8ac6 0x17f42ed86450c8e 0x201c2ad876305a2 0x166c01087bb0fca)) (q (w 0x16ac2d48bbe8b57 0x16ae2cd87e5100e 0x5d22f1cd350f75 0x178c286818701de) (w 0x156c1bc87630282 0x88401087e5100e 0xc0a2f8c59b0f76 0x7841f282b90c0e))) (q (q (w 0x5d40bd814100ee 0x843dd834501de 0x61c40387e50a1a 0x14340c3817683c3) (w 0x17c40a085e300ea 0x8843f2880706f2 0x182a181c59b0f76 0x1d44f6817b094e)) (q (w 0x61c0f087630b52 0xc0c1c587390a1a 0x203429683fd137e 0xa34379859b0b56) (w 0x1f944038491050a 0x12c3dd880b0042 0xa407d87d1064e 0x5ee2ce89f28097)))) (q (q (q (w 0x90439c8257065d 0x162c1d6806b0716 0x201c0bd852b124e 0x5ee2ce87bb0fca) (w 0x16740bd8285019d 0x5ee13287e5100e 0x17d411481f90591 0x14020f0c7e5100e)) (q (w 0x16041378431038a 0x784406851f179e 0xe241c583870e72 0x843b08805075a) (w 0xc0e3dd82210c5e 0x122a193c66d06d9 0x2f3c2c0865b0862 0x203428f86c3057e))) (q (q (w 0x18bc3b08805064e 0xa2c14287bb0442 0x9ea15fc303050e 0x784367880d0a3e) (w 0xe2c1c387390cb6 0xc0c1458287057e 0x5ec40586dd0442 0x1eec3b088051012)) (q (w 0x2b2c0bdc62f0042 0x16a42ad876283c3 0x1eec1d682850156 0x202c01085611566) (w 0x16a453789d884f7 0x14b44e9854d0ec6 0x9ec1c5873916b2 0x5ec2b08ab303c2))))) (q (q (q (q (w 0x8440187bb0fca 0x3ec3e880290096 0x12e51e83e48053 0xd4c2b384d90c55) (w 0x5ee28f858081f7 0x6040c180270a81 0x2fe20f0c09904ea 0x3dc18f427b83ae)) (q (w 0x26e42dc42bf8382 0xc9e14688488607 0xb2a1b6c32d0e5d 0xbc09d42cb8d1e) (w 0x70415c831287fb 0x122e56283808863 0x2e2a248ca4f13ad 0xa344924501845a))) (q (q (w 0x16ae04c8a2e8ab7 0x17c65d48a311145 0x1b6c1c1822d18dd 0xc7418f8ca103c6) (w 0x6040c1814101ee 0x704136460791da 0xe0c18f826d842e 0x6040c1814101ee)) (q (w 0x56c57886068c3f 0x214146861e8c0f 0x78c20346078c0e 0x8e45474643801a) (w 0x214142861e8c97 0x19b65d782b68ccb 0x190c339c64b0da1 0xa34043861e8d0f)))) (q (q (q (w 0x130c34380850d1b 0x23b442d86728d0f 0x21404386648ce7 0x130c3ef86870ce6) (w 0x6442f888ed1752 0x28bc61b8cc48be3 0x26d4528830e8ccb 0x1a3e1968673821a)) (q (w 0x62348c6ed0dd2 0x1a6e32186998c96 0xe02350ccd7063d 0x82c1c1825b18de) (w 0x11842dd85bd0d42 0x56c04c86f90a36 0x1a6234dc69b0dce 0x1a8234cc8ed10b6))) (q (q (w 0x56c3368099040a 0x64434d86990dce 0x130c348866d91da 0x33122f8c5f10e02) (w 0x23c419182810382 0x28bc040810f010e 0x2ea234ccba91146 0x1a643ef86a18986)) (q (w 0x1a4438046998be2 0x186a34cc6990d23 0x9f44b1822d18d6 0x1a8c18a83808d47) (w 0x1a8e087815b0646 0x1a8c352c8f50109 0x33a2351c1910646 0x444a346ad845a))))))) (q (q (q (q (q (q (w 0x31bc0df80150016 0x1a8e26186a28d9b 0x5e2367c22d1601 0x50436ac38304b2) (w 0x1b3c35246d78302 0x64419186a318a6 0x21404386d68d47 0x6443518b810d9e)) (q (w 0xd141a78129024a 0x1b52351c5f10d32 0x1be4366819102b6 0x1a641a783450d46) (w 0x17c62f881250252 0xcb434cc9c30e5d 0x124434c46a38986 0x270c39789bb0986))) (q (q (w 0x1eca351c4c30d46 0x1a8e351868f8d1e 0xa02352c9c31089 0xe0421886d782c2) (w 0x2e746294431853e 0x31fc4d685188dcf 0x1fec51789b5012a 0x1d1c27f87771056)) (q (w 0x13043d88845030e 0x1a8c3a386a50976 0x270a3afc5f1030e 0x1f843ef87330986) (w 0x1a6626186989093 0x194e329866702a1 0x1ca40e4808d01a2 0xc3c0c1817f0e6a)))) (q (q (q (w 0xcb408689c3198a 0x1a3c046c4c30d32 0x16ac3d8466786d6 0x61c3af88488d1f) (w 0x57c1c246998be2 0x9fc0eb829918de 0x1d7e11c809b0506 0x9fa437c73f0d7a)) (q (w 0x3dc040831d06fa 0x21ce0a0817f0302 0x216c47689c310dd 0x20c43af888c90df) (w 0x216c47684c310de 0x26c514827e8ebf 0x1d1c368839f0472 0x23b442d875f108a))) (q (q (w 0x1944fd80c08ebf 0x268c35e838300be 0x85c13a486f808e 0xc6c1c288f18382) (w 0xeac19d8d2291f3 0x25ec1d3861e923f 0x31bc3a28249123e 0x21bc04c88f905b2)) (q (w 0x1cf439a808511da 0x266a437c73f0e52 0x26430f491f8282 0x247c43782851253) (w 0x270c261875f010a 0x96c1c1486f8986 0x250611f8382927f 0x33f44a3c92d0d51))))) (q (q (q (q (w 0x145c27c84fd0132 0x1ffc261875f010a 0x21bc3a4877b105e 0x21144e1874690df) (w 0x23e604c88f892ab 0xa2c1438af70d29 0xc1408c88cd0756 0xe7c27f875f010a)) (q (w 0x61c43788450e8e 0xfb45ef883c8ebf 0x1d7e3af884892b7 0x1a662f881870d32) (w 0x1cbc396810f0cc9 0x130c4e1836b011a 0x25ec3a2408d8646 0x43e4e1838105b2))) (q (q (w 0x146c04784651a39 0x60408581050a2e 0x234087814102fe 0x270c39a873d0e52) (w 0x1cca046c4c30646 0x236261808d1386 0x16ea087c3230ce5 0x146c23082ad127e)) (q (w 0x196404781808ccb 0x13f423286a90ce7 0x41428b851b09f2 0x19940a0817f0216) (w 0x1ecc1a783450d9a 0x20c43bd8749021e 0x130c04687ff105e 0x21144c08746811b)))) (q (q (q (w 0x49404687df021f 0x61c34c86658646 0x56c24845f18be2 0x10a34cc7a5114e) (w 0x14405280a90806 0x60c08581050cae 0x22d2028c65f0302 0x21c04280a590b6)) (q (w 0xe9c1c181ab00a2 0x4644e68403873a 0xb5c3f387651026 0xcdc1c082d91036) (w 0x3104203472d8676 0xeb42c98085050a 0x1fa440a863b197e 0x204c08c84030fa6))) (q (q (w 0x178416b87e70eca 0x1bd41c082d91036 0x20743e9833b066e 0xb6440d85e10c36) (w 0x28e2201c81d0702 0x263e094834f0daa 0xeb421c82530ee1 0x2b221cc5590c76)) (q (w 0x10cc21d80830086 0x6ac32f872b00a2 0x1cb421c839d074e 0x1d9440981190676) (w 0x17842ac84c70fce 0x1461c082d91036 0x23d404280a50705 0x100c1c082d700a2)))))) (q (q (q (q (q (w 0xe04166898f00a3 0x20e3e986f5103a 0x28e436788f50f15 0x1a640ad8082814b) (w 0x2602041c5f1103e 0x20c0c840ad914e 0x1f4c056873a8107 0x23e445a40ad903e)) (q (w 0x23b41c2831d0226 0x10e450086168807 0x18ec19d82850b26 0x17844c083ad0c7a) (w 0x100c21cc2d91036 0xe7c3f387651026 0x100e40f87d30e76 0x1cec20183231301))) (q (q (w 0x5fa201c81f0fa6 0x197e18e863d81ee 0x1d9440984390282 0x207c39d839f0fce) (w 0x1cec4c0881e8873 0x2b420184390646 0x1f4c40e8083030e 0x15b427040838be2)) (q (w 0x54433486b48873 0x2d9c2f8c0d308fa 0x2bfc51789b500a6 0xc0a8472b8a36) (w 0x1aa40d586690007 0x17c425b83c119ee 0xc9451789b500a6 0x14cc1298439021a)))) (q (q (q (w 0x18a431585df0c76 0x13dc39584b90982 0xeb40fe85d309f6 0x19a4000800282a3) (w 0x13ec67b86a90356 0xf1425b400189ee 0x11544db40038782 0x17c628d8aff145e)) (q (w 0x41e383c50b8d 0x14cc1298325136a 0xeb431d81fd0872 0x1304314862b0bbe) (w 0x5442e985f10972 0xa0404240018756 0xa1404081c104d2 0x66c06882ca82a3))) (q (q (w 0x60c0a889a484d3 0xa34374810d02fe 0x85c1168085075a 0x58c1b580010706) (w 0x60c383810572 0x18426b848309e5 0xbf416981790c52 0x6e4030c0ef05aa)) (q (w 0x20c0c383810002 0x113422385b68003 0x18ac095817900fa 0x264042823917fe) (w 0xe0c0c38a2f0102 0x18404188eb0e6e 0x212030c1870106 0x113611682cb96c6))))) (q (q (q (q (w 0xe0c1c0810d00c2 0x21411d8bd880c3 0xcfc1d7828511ea 0x4640f9866f0d2e) (w 0xcfe3a787a70c22 0x14ce25c8aff0a35 0x8b404289711215 0x18a417e87370be3)) (q (w 0x184374833f0a66 0xe741cc8383042e 0x23ac0c383810002 0xa441d740018106) (w 0x2299c32900c3 0xf8403e400182b6 0x5e412c805f0e6e 0x4a40ad83810706))) (q (q (w 0x20c000835906c2 0x9341d04001830e 0xe865188702849b 0x600087b3030e) (w 0x21cc0eb829b18dd 0x21c07b8085063e 0x504475818102fe 0xc7a337c3530cd3)) (q (w 0x19b408984b907fa 0xd4c476866f0032 0x5040ab816b0cbe 0x31ba0b5c353030e) (w 0x4ac18f820b0daa 0x23ac3148627024e 0x1b5400543fd86a6 0x17c0bc465f9346)))) (q (q (q (w 0x197c0d1866f8706 0xff430683d701e2 0xd4c47688eb059a 0x4041816b0702) (w 0x13fc086872e8003 0x266c042416b82fe 0x1cae1cf85d28d2f 0x5ae0b589b50e5e)) (q (w 0x10e614284390605 0xc0a396c3ed1231 0x1e2e15987718ada 0x20c0b5c14102d5) (w 0x26d43d948738002 0x21ce439890b8282 0x18a248cc2390d79 0x263e2fc897193be))) (q (q (w 0xc4a4d2c3250ca9 0xbf44b849ad82a2 0x1af414f8cf29373 0x2145ce82390e6e) (w 0xe0c51780810132 0x2124e8c8eb139b 0x277604c89d3973a 0xb2a4e8c72b13a1)) (q (w 0x27424f1c3830476 0x263c1c089d185ba 0x23c04a8652931f 0xb8c064818313db) (w 0x1cd4086836b0702 0x26e41c049ef8e52 0x1cae39589b513de 0xb744e6498f931e)))))))) (q (q (q (q (q (q (q (w 0x12e425942dd8702 0x17e44f5862908ea 0xb7608688eb05ba 0x14740e085550e81) (w 0x173418983e707da 0x27b406982c5156a 0xb743a2817f0306 0x1ca439a810d06d6)) (q (w 0x273611d8c8085bb 0x21cc4c784ff05b9 0xb7604180010322 0x263e1d68af715f5) (w 0x27b61cf84ff0ba5 0x20c16e89ef8e5e 0xae44eb42dd8002 0x28064c0872e93eb))) (q (q (w 0xc8c509c38113ea 0xb76439800105ba 0xca441f852f0b01 0x5140a18453012a) (w 0x60c28c830f13c6 0x85c1cb839b02fe 0x4341c082b90706 0x60c4d683ac8737)) (q (w 0xe6c1c082b913c7 0x5fa1cdc749021a 0x13044db4a1982ca 0x25432c86a907d2) (w 0x5fc0c181450286 0xe6c27c84fd021a 0x1d243bd882f0ffe 0xfa426084b48737)))) (q (q (q (w 0xe6e1cd87b2947b 0xb76000887305ba 0x23b435e885b0d2d 0x5041a9815f13da) (w 0x23b442d89188d2f 0x68c0228c8490e7 0x18a430683d7094e 0x9d248cc35311da)) (q (w 0x21404c8183057e 0xe7c1c1821710e6 0x2e746508c6e857f 0x26c11c8b0890e7) (w 0x23b442d86bd149f 0x15c13a4a5186a6 0xc7c3298a5f8382 0x60407b810b020a))) (q (q (w 0x294404280990306 0x174c27f87350e52 0xd4c1b582bf0322 0x277c48c42bf8d2e) (w 0x44c034888c8d2f 0x2946476831d06fe 0x135c536c2ad07f1 0x246400689a30016)) (q (w 0x23ac166815f111a 0x2942541c35311da 0x64454182bf06a6 0x27746374a51857e) (w 0x1aa4315892d0ada 0x119423184b90976 0x1ffc47585190a2e 0x27763a4877b105e))))) (q (q (q (q (w 0x3dc04c88730f31 0x1e660b28a190302 0x268c26b83f918dd 0x23ac4468919001a) (w 0x21ce142835311da 0x260c35484c11381 0x13c52780850132 0x13f43cc83ad10e6)) (q (w 0x23ac0c889dd09f2 0x1dec41787ff06a6 0xafc52883810e92 0x6041800105ba) (w 0x61c3768a310f39 0x1a7a16ec191057f 0x2543ccc4630976 0x146428b81450286))) (q (q (w 0x1f5451e817f0306 0x1ccc27f87cd0eae 0xafc439c10d0fc2 0x1d6215fc0010f3a) (w 0x1834078865f0cde 0x1f5c166866907fa 0x2e021fec35311da 0x82c0ab8bc50daa)) (q (w 0x44c31586290eb2 0xc7418d81270242 0x6441fe835311da 0x437682bf0106) (w 0x41423287988243 0xb2c28c85170216 0x1f5434b804f149e 0x1ccc27f87cd0eae)))) (q (q (q (w 0x1d621fec7e1030e 0xc741c081131162 0x4841a988ed07fa 0x60418001057e) (w 0x48637a8a310f49 0x4344f142bf8002 0xff640f873b073e 0x9a440c859716a9)) (q (w 0xc9410b823b0356 0x260413f86570652 0x20404a808f0286 0xeb40c1817f050a) (w 0xdac2d5808507fa 0xe7c3f387651026 0x50e086881f0e76 0x1f4c3d282bf030e))) (q (q (w 0x22d454742bf8002 0x1a34042885b0ece 0xd4c47680010fa6 0x1bd40c882bf0106) (w 0x15e42e443fd8002 0x2bec11582f10c76 0x51413a86570d0a 0xc7c4c081810382)) (q (w 0x3dc0858105050e 0xdac04c8b63075a 0xe7c3f387651026 0x8ae16c881b0572) (w 0x21442d8a4f0ecd 0xd4c476881f0456 0xe0407b8ac48457 0x1cec1a9822b063a)))))) (q (q (q (q (q (w 0xff42bcc7d3030e 0x615f80830002 0x4343978aff1545 0x16ac3d940838306) (w 0x21404c8083057f 0xbf463d87368107 0x23ac28b84b90c52 0x193406984b287fb)) (q (w 0xd0431486930972 0xa045ba82e905fa 0x7040cb81f70046 0xc3c001808100a6) (w 0x43451789b50626 0x23ac30882b9074a 0x1ecc27f83fc8683 0x20c5fa83410e5e))) (q (q (w 0xd7c0c681890232 0x31342e8854e8107 0x145c26187008683 0x30b44fc43fd95e6) (w 0x30ac4fc465f8e8e 0xff432f84ff108a 0x20c0c681890cbf 0x19a626185168107)) (q (w 0x1462337c84b1369 0x19be0c6866f15fe 0x1a163978a310dc1 0x1a1427f83a10f65) (w 0x20c0c681890cde 0xe8620c804c8107 0x31ba337caf30e05 0xed2342cc590ada)))) (q (q (q (w 0x2f140084693975e 0x60c256845c8d2f 0x1a145f046d58a36 0xd2c47582d9059a) (w 0x6fc63980848f33 0x82c34b819f16c6 0x49c08988d31412 0xc7418d88af01ee)) (q (w 0xd2c47588ed0f32 0x2de234bc0010106 0x2145fa88e516ea 0x197a3ccc081010e) (w 0x40c681890d2e 0xd062b083408d2f 0x40c686970241 0x1a4e52286929163))) (q (q (w 0x31bc4eec2050769 0x60c07b831f0d26 0xb341a588150f32 0x44c45987668d27) (w 0x1a4c1a588ed063a 0x63434b86f51162 0xc9c04240018002 0x1e6610b822d0d2f)) (q (w 0x18aa193c217064d 0x278e5ff88b193be 0xe6419f4a198102 0xcfe2e98a2f073a) (w 0xcfa1ccc5690aa5 0x1cdc19380851432 0xc9e3cc88eb05aa 0x277c31484a31581))))) (q (q (q (q (w 0x212193c4f5064e 0x28bc04089e30132 0x113447582d50e6e 0x2a9219fc6e9021a) (w 0x18a400c84d9001a 0x1e6647582fd05a6 0x1e6439b8bff1929 0x2140b088eb0472)) (q (w 0x434226833f16c6 0x19bc19384f50dd2 0x5b41c184f505ba 0x2bca193c0010322) (w 0x19be000833f89ea 0xc3a3ccc8a31751 0x1ecc422810d065a 0x19bc34849e38fc2))) (q (q (w 0xb544e84327864e 0x19be0c388730e56 0x61c33789ef0f39 0x419384e909ea) (w 0x19bc1cd87e08cdf 0x4193818709d2 0x4ec5148bb88737 0xb4c57886d1008a)) (q (w 0x1a9425c86e705f6 0x1a8c3a38431073e 0xc9c0c3884909d2 0x415c839b13c6) (w 0x10c608682cb021a 0x1ec2337c6a31091 0x61c1cd866f0862 0x13a41c04327864e)))) (q (q (q (w 0xc9e00083270737 0x27d437485f109c1 0xb740b68383042e 0xd6419180010322) (w 0x1e7216ec32706c2 0x1eca218c9f51402 0xb740c3843113ae 0xe6c19383230572)) (q (w 0x1e6437442dd8002 0xc8c0c389d70863 0x17c619382dd0572 0x64404689d70f61) (w 0x49419182b90be2 0x41cd82dd064e 0xc9e251860c85bb 0xc9c27a835312e1))) (q (q (w 0x1c022f8c00105ba 0x95c28b84c30d0e 0x6435086d08cdf 0x1c02343c85b0c96) (w 0x19b2348c4c30d1a 0x19b60c382dd1752 0x19b426186910fbd 0xb740c38687010a)) (q (w 0x314c36786968cdb 0x19a410b82cd0e02 0x5b41c1818709ea 0x17c4336834f0002) (w 0x1f7a336c2dd05ae 0x427a866d0cd2 0x1d7c16e466d8be2 0x19942f8866d0322))))))) (q (q (q (q (q (q (w 0xe6c2f8866d0322 0x23ac34242dd8002 0xc9c32f834b0c4e 0x20c0008189031a) (w 0x4274838105ba 0xb764d786f48107 0x17c6041810d030e 0x17c404181430fa5)) (q (w 0x2140f188b48287 0x5b4346831f0706 0x18a40c886f5024e 0xb5c19383530af2) (w 0x20c3e981430f4a 0x1a6405641278002 0x1443e940ad8106 0x292028c6f5103a))) (q (q (w 0x1bd40288323069e 0x1463e9818702da 0xb3402884e90805 0x207c093881d015a) (w 0x41cd80010106 0x1bd4349812080a3 0x1440c684e90702 0x1372000c0010106)) (q (w 0x18a4313849d082e 0x15b415985bc80a3 0x29614c827e8107 0x321c5f740ad845a) (w 0x49e03b83e48243 0x9c20a1c89316c5 0x275c38643278132 0x5a438645799622)))) (q (q (q (w 0x12ac2e541699222 0x9d414581d48957 0x16402b8cc304e2 0x60435486530cfe) (w 0x146c27b84fb08ca 0x26408581050a2e 0x3fc16545cb96c6 0x199607f8b628be3)) (q (w 0x19b614f81d70501 0x19fe0df80111945 0x1a1630183590c51 0x90c0bc85a300f9) (w 0xb8c12d800f01da 0x4ea343ca230c92 0x180417188db01ba 0x11c1b0896f115a))) (q (q (w 0x122435b46918d0a 0x1a1434887368d27 0xd8409d469799c6 0x34841a04699808e) (w 0x18ac17e8aeb0ba2 0x202434188c3189a 0xab415987368683 0x1a8619188f48d07)) (q (w 0x20f2351c28d0c3e 0xd1436646a58b3a 0x1a8a367c31d069e 0x1a1c1c04087810e) (w 0x2c04285815b137a 0x13a41c146878322 0x34b2373c25b0c8e 0x1b9c34b87370266))))) (q (q (q (q (w 0x14ec0c385f505aa 0x6e412d8a5a8e57 0x3c1218b268ebf 0x21261f68bde8f33) (w 0x1d4435c88738396 0x5c3fa81eb0d76 0x2afc00683c90026 0x14b42d385a90d2e)) (q (w 0x404281870e56 0x1cae000859d0a76 0x9640248aa90181 0xe0c27a88a104ae) (w 0x1e6245ac1bb0c92 0x2afc45084f3084a 0x1a5c26c813311d6 0x57407280a1116a))) (q (q (w 0xb8c0048017001e 0x61c3958acf13e6 0xdfa099c0010d0e 0x1cae63386978ed6) (w 0xcc2d8820f0181 0x11c34c862b1132 0x26d43a845b186c2 0x3d42d88abf001a)) (q (w 0x26f4323867f0c02 0x504274815d00fe 0x14ec1bf83811166 0x1fe39585a318ce) (w 0x4cc0008687030e 0xe6e1cd86488b63 0x1a1e2b682b30b71 0x138234cc8291965)))) (q (q (q (w 0x12b428d472b8b56 0x19fc2c6476b88ba 0x16c41cd479998da 0x2d8a099c0010266) (w 0x4cc2d8c7a519b6 0x95c0674133810a 0x1a1a44cc93f0706 0x13a463146879a76)) (q (w 0x2282488c899116b 0x25c64de868509b2 0x2746380832d0dd1 0x13cc03585870485) (w 0xe0432486e5127e 0x2c04285815b0c8e 0x27d6347808493c7 0x24de30d89370a2d))) (q (q (w 0x1b9632386e509e5 0xe0c121806b138a 0x21434b809913ca 0x13e44a34a018986) (w 0x251e28d851708c6 0x16a42ce8a0113e9 0x28064e2864893eb 0x2144fa868f0986)) (q (w 0x167463382429433 0xae41cd837f1166 0x1e94453810d061e 0x4ce00081331432) (w 0x13cc035858712a1 0x191c51186491276 0x161e580850b02b6 0x1aec4a8c1c11091)))))) (q (q (q (q (q (w 0x4c3fa82150d72 0x1a1c2b682b3137e 0x1cdc29680471346 0x16a434b82d9059a) (w 0xd4c47688eb0b3a 0x44c1198b329433 0x1242b8813b18de 0x23ac55f83e50c56)) (q (w 0x12ac28b4a2986a6 0x3400986bb16c6 0xae41c180f51452 0x13a428384a30bbe) (w 0x19144f9839b09ea 0xd4c47685870c92 0x67c18d44ab959e 0x293e0058011148b))) (q (q (w 0x28660428a190955 0xd4c47581131995 0xb34343873694a3 0x310c0904a5b9166) (w 0x2afc3c987670c56 0x16b412f84e902be 0x23b4475893f04c2 0x1d9a090c7e906a6)) (q (w 0x23b44758a5114b6 0x28a22d6c7e906a6 0x141c251838301ea 0x1924322839b09d2) (w 0x23b42d681b90242 0x2864090c7e906a6 0xd4c47685870322 0x16e22d6c0010266)))) (q (q (q (w 0x24fc5bf47939a76 0x22541c0873705b2 0x28a61a783451433 0x320c30583d70359) (w 0xc7c16c82cd0e6e 0x191c631863d063a 0x23b40a084e902be 0x11c4060460b912a)) (q (w 0xacc02f80651142 0x90c009806b0dca 0x286449f80470b3a 0xe0416c82cd16fe) (w 0x17e44a860b0706 0x1aec35c88490db1 0x21044ad88368183 0x64402f80008c17))) (q (q (w 0x4cc00085ad13c6 0x2f7c4d388189093 0x70440b852b07da 0x206c40a831f191e) (w 0x130c49b495b99aa 0x286445a86cc94a3 0x4941a78345112a 0x409985ad1092)) (q (w 0x4ce0d98a18824b 0xd022d6c91f0109 0x1e8c379828d16ca 0x49404c83810fa2) (w 0x236a1a0c5ad010a 0xe442dd4849894e 0x204439c84ff1552 0xd040c3893f1006))))) (q (q (q (q (w 0xd060dc81250b5a 0x110e53884430b75 0xe0c12b825902f2 0xd0409485ad127e) (w 0x260439c41298322 0x296e3e888111433 0xd041918129030e 0x19fc1c24129824a)) (q (w 0x85c13843418e6e 0x2a2e33f837e9507 0xc2c1394a8f8e6e 0x1bcc185c28d11ea) (w 0x1f44554c7a311eb 0x2ace0428099024a 0x2abe408839f155d 0x1ce4557835905cd))) (q (q (w 0x2acc0c382e78fa2 0x2bea094c1250252 0x2641854aaf8d4e 0x1f44185c7a30de6) (w 0x2b06231869e956f 0x1f44408889d1431 0x4a455b81871433 0x1d8a094c085024a)) (q (w 0x1f944b886871222 0x1d7c6334911900e 0xab43cb8c62956f 0x5140c047978b52) (w 0xae418786550206 0x2b2e04280990d2e 0x167456583970755 0x20143f187610f46)))) (q (q (q (w 0x7cc04283af050e 0x1e5c1c880cf0ec6 0xe0a565c8070fca 0x40c274804f0486) (w 0xae417e830f0c8e 0x33c32a859d0d2e 0x2b2c142828b05d2 0x1f8c3cb83af050e)) (q (w 0x1f943b08807100a 0x1aa2565c0850f46 0x1ce256fc4fd09f2 0x2b2e3e8889d1596) (w 0x2b2a581c3970cb5 0x4a455981871222 0x21c3794129824a 0x21409481250fa2))) (q (q (w 0x27b64f688109567 0x24440c387390fa2 0x2c9e55981251006 0x1852595cb2b063d) (w 0x203c408839f09fe 0xebc191861e9687 0x118c353461f8132 0x146426684d1169b)) (q (w 0x1f8c1cb8afb0a2e 0x2d560428761100a 0x13442318337155d 0x145c28c83ab099a) (w 0x2143b088050fc6 0x61c39c861f16aa 0x335409d44cd810a 0x2124023834f1266))))))))) (q (q (q (q (q (q (q (q (w 0x334434b876305b2 0x21432486470b3a 0x107422d44d18fca 0x13d43cb84d09093) (w 0x61c39c8b43099a 0x200c3e8880f1566 0x49409488070fca 0x70413a4125964e)) (q (w 0xacc470831e8253 0x31bc36742b3869e 0x13461c68cbc899b 0x1e6a367c3230c55) (w 0x13443d948e1945e 0x26447085ab0dd2 0x26447049338052 0x16ac57f86d491c3))) (q (q (w 0x16ac3d24aaf8132 0xa4593caaf1567 0x6025aac125010a 0x2d8604c8b59828e) (w 0x21447085ab0e5e 0xa45aa818716cf 0x4341654b55824a 0x60c07b8b2a96df)) (q (w 0x11a436a80289657 0x49404286eb0116 0x251c25d86a8974b 0x51423284631306) (w 0x1edc3a987810daa 0x1e0604280990f7e 0xa143a5800d07f1 0x7041058a3f198e)))) (q (q (q (w 0x22b4342860117f2 0x21425c862b0c52 0x2b7a4a3c35311d6 0x24b428d851708ca) (w 0x61c3c08730974f 0x2e960928029174a 0x15ac2b6856100f5 0xd4c475862b0c52)) (q (w 0xe3461586d480f7 0x6025d7c099075a 0x13ec08584651a9a 0x174c0c186d509ee) (w 0x309405545d3871a 0x1bdc2e987029777 0x2ebc14686ef0dc6 0x174c3a44bbd8132))) (q (q (w 0x51c39a873d0e52 0x61c5e2c0990302 0x2caa5dec085177a 0x2aec6544bd38132) (w 0x2f4c142807b09b2 0x2141a981910a16 0xa45aa8ba5177a 0xd4c5e9407b824a)) (q (w 0x70448487429577 0x60418f8055028e 0x60c36a80f708c2 0xa1404c8353010a) (w 0x1ec0c387439576 0x4940148085177a 0x2caa03dcba516aa 0x1cea484c6f5051a))))) (q (q (q (q (w 0x2ef60c38ba596b2 0xd4c04280991212 0x49403d87bd16aa 0x24261918b2a80f7) (w 0x2ea43754be18c36 0x130c04c8ba697df 0x61c5d3873097f7 0x1efc261809917de)) (q (w 0xa43e487530f6e 0x309623486d497df 0x130c5f04c398e02 0x26432385df1872) (w 0x24da5d7cbaf0a16 0x150457c4be1874e 0xeac08583370302 0x2f865f08c3996c6))) (q (q (w 0x1c0426182890e06 0xa2c37786e30dee 0x64404c8baf051a 0x2d5403d8bef0052) (w 0x9c25d7c125010a 0xeb404c818106e2 0xe9c528874686e3 0x1d1a528c8cb0716)) (q (w 0x1ca461c4c4796b2 0x6040a387350e7a 0x14d429886168e6b 0x26439a8c468a6b) (w 0x2ebc0c3837114a2 0x494014808517de 0x1a84595407b80f6 0x1cec0c386f50d43)))) (q (q (q (w 0x1cd61d680990716 0x1cd41468bbd0de9 0x21403d87bd0132 0x1bb203dcb55024a) (w 0x1cca39ac7d3184a 0x26439a818716b2 0x1ec3da8029010a 0x29c4598407b824a)) (q (w 0x4962ce858f00aa 0x1cd619b83870755 0xe0a528c5610c55 0x3dc0a0831f11e2) (w 0x29fc28b48f18302 0x19fa5aac8a30f5a 0x1cda5d7c37f18ce 0x2ef644a8baf0ebe))) (q (q (w 0x2fbe1e783c90a99 0x1e62612c35918d9 0x311e2ce8055055a 0x31265118bbd0c91) (w 0x1a5a625ca690c51 0x112c55f4c6785aa 0x29a40ba81710c52 0x2f2225c0ef06b2)) (q (w 0x8cc12b81a1008a 0x29a603a83831632 0x18ac26c89a115d5 0xe0a639c561189a) (w 0x55c0a94c7b8466 0x320603a817682a7 0x4f409a84a111b5 0x1140898a070943)))))) (q (q (q (q (q (w 0x1d412b80bc990b 0x268c621800b0706 0xeca647cac7008a 0x5dc2828aa5190e) (w 0x2c1c1825904ae 0x23ac0ad800d0896 0x32a655780849947 0x32e61c1825902e1)) (q (w 0xc2e0428ca90615 0x2ea4654ca2f0dd1 0x1a3e3478cbf8986 0x31a665c55b101d) (w 0x5dc12b8aa5190e 0x11400580750706 0x321e475815b001a 0x31ec07685ab0ea1))) (q (q (w 0x321c1a08ccd9972 0x26e2667c8eb02b6 0x3bc1c0817509ea 0x10e647584389373) (w 0x10e466aca830705 0x5c3a84cd9801a 0x3354142843911ee 0x11c5178cd90706)) (q (w 0x2644dc8ccf0366 0x3b40d7443982b6 0x1d8c6438cb918f6 0x23ac0ad87e50896) (w 0x23ac14287709373 0xc9a3b8c1b30fca 0x3352193c383042e 0x26421c89b90ee2)))) (q (q (q (w 0xfe221cc15b010a 0x32e41c180f104ae 0x3439581bb0ee3 0x333424884e09373) (w 0x1dc43b144919372 0xd8424888070fca 0x21421c83231202 0x3b458d443982b6)) (q (w 0x10e621c850b0b0e 0xd436e897d018d 0x29a446e83e5008a 0x13942848ceb10d2) (w 0x3b4171823504ae 0xe041c1817701e2 0x6ec03a8cb918f6 0x277c609449182b6))) (q (q (w 0x136c08b81388ee3 0x14143b88049008a 0xe040ba82d309ea 0x172a3b8c15b01de) (w 0x1d3c3cf87b31146 0x2141b585ab0f4e 0x237621c89e302c6 0x4f407888ef09b5)) (q (w 0xa1418780f7026a 0x11c1c083af0572 0x23743d1889d0ec6 0x278c0ad87710922) (w 0x124603d830b0872 0x11c42378aa50095 0x12e3f2815b0b7a 0x23740db8211041a))))) (q (q (q (q (w 0x10e4248890106ca 0xc2e0ad807b0616 0x31ec00c828d0d41 0x2146518c6f06cb) (w 0x23b43088b4902b6 0x2a445ec443986a6 0x24a4142828d0032 0x23b404c84391346)) (q (w 0x2140ad835311f2 0x11c635186f28873 0xd4c47685870871 0x28409780bc8873) (w 0x32e463d82571232 0x323c1c18c6f00ea 0x2861a986111692 0x23dc48c856d15d9))) (q (q (w 0xb641c18929050a 0x284023835311f2 0x23b447c85870872 0x56c563808506a6) (w 0x31bc30386f8817b 0x964678866e8873 0xb5c1c1807b0872 0x25ea12cc15b0702)) (q (w 0x1bfc38084398986 0xc8c1d7828d0e06 0x2141c082d904b2 0x21404c89e302b6) (w 0x1c04261869a84b3 0x23b45958285051a 0x21404c8259069e 0x12465058cfa84b3)))) (q (q (q (w 0x21404c825908e1 0x96603d830b017a 0x314c6478c7b035d 0x23b4563882d0ffa) (w 0x65435985ca88e3 0x6ec63d8c8f0d3a 0x23b4182816306d6 0x181c61e8c6e8c0f)) (q (w 0x130c47c8bd3050a 0x31ec446447188e2 0x2b1c418877d191e 0x1b52238c47111da) (w 0x32e409680c708c2 0x181e042809900ea 0x181c629843916e5 0x235455244398646))) (q (q (w 0x24fc53888e302ee 0x10e4418877d00ea 0xb6416b8315050a 0xc8c5638381075e) (w 0x2140ad89e308e2 0x1acc26185ca8873 0x23dc368869d032a 0xc141b58bd3050a)) (q (w 0x23dc1428b2a88e3 0x2641c18471111a 0xd3c4d188ed02c6 0x56c0428439008e) (w 0x23dc1c1443993c6 0x11c595828508e3 0x323c4428c7b0022 0x201c563809911da))))))) (q (q (q (q (q (q (w 0x12c2098aa48c0f 0x95c0bb812d018e 0x1d8c1c180751972 0x201c3f28607069e) (w 0x2b1c05e82590872 0x21403d815b0616 0x2f64de8c488097 0x4b600580151961)) (q (w 0x16b4193828d1951 0x26455480850132 0x2f44854259810a 0xb8c03f430b89d2) (w 0x13a44858a230c92 0x5ac18581b502ba 0x27ba03fc2590096 0x5c1fc416b8b56))) (q (q (w 0x1cdc49f89f305c6 0xe0c27082570702 0x34009875085c7 0x140c171897105a6) (w 0x23ac2d587b3017a 0x12e45d3430b8702 0x1e7c39787b30d22 0x26451787a70e9e)) (q (w 0x1fc0b5830b0702 0x1fe12c804b010a 0x1ecc05e850305c5 0xe0415c89d70f52) (w 0xd641b089e51426 0x21404c807f0646 0x60a03fc2590096 0x19544cd81450206)))) (q (q (q (w 0x92452d8329064a 0x1e8c39c891105ce 0x1fc3f188050ec2 0x12c042809904b2) (w 0x2f617e873680ff 0x1ec433389f51401 0x12c0428b6f1146 0x2b2c47a416b80fe)) (q (w 0x1fc0b587a31432 0x1fe02580850132 0x281c18f802f0941 0xe7c65e416b8226) (w 0xb8e35e801904b3 0xd04494828517b1 0xb3447582331282 0x2644f2838311f2))) (q (q (w 0xb8c44642e7810a 0x1e4a171c08505ce 0xa3400c856d0026 0x23b40428929050a) (w 0xd92173c35311d6 0xb9c637430b91da 0x21447c80990616 0x2794171835311d6)) (q (w 0x5ac47680850132 0x1ec025807f06a6 0xf5428884f285c7 0xb9e1e683d70796) (w 0x23dc1078aed1351 0x23ac1198011008e 0x68c1c1830b86a6 0xb3416c88ed05ce))))) (q (q (q (q (w 0x2640b589e511f2 0x4c34342e786a6 0x24fc2ce8c6f0486 0x23e447583830956) (w 0x2794173808506a6 0x21404c807b05c6 0x263a171c07f0096 0x130425d86d5169a)) (q (w 0x21144aa84ff073e 0x1fec41587770e8e 0x21404c865f10de 0xb9e025807f05c6) (w 0xc5c32f808d021d 0x16b417383230702 0x236025807f05c6 0x1ac37284f507f9))) (q (q (w 0xe0c5bf859d0486 0x23e4166813305b2 0x234514805f010a 0x17e03f82e30b5a) (w 0x1d8c04386870de5 0x23e416689ed18f6 0x23b40b5888502be 0x1ce43f2880706a6)) (q (w 0x268c63184cc810f 0x57c0ae88850226 0x11c2046c80709d2 0xb3463d8763008e) (w 0x23b40b588f9110a 0xa343798285011a 0x1e5c10c408d8c3e 0x187c14686f3011a)))) (q (q (q (w 0x1f9439c80871686 0x12c03f805f100e 0x1ae2025c08500f6 0x5463680111956) (w 0x303c314405f8016 0x1fe6008abf0092 0x180c03f850f0c8d 0x2c08b408786b2)) (q (w 0xf940248571027a 0x2afc31586290c02 0xf942b5862a811b 0x15b4315410f957e) (w 0x8662d587a88267 0x864640850514d9 0x2d1406042e3810a 0x160c59a81eb0ea2))) (q (q (w 0xf2400980170796 0x2141e7800d079a 0x5d4078810e8183 0x43a173c17700ee) (w 0xb9e17385090a0a 0xb9c1ac83610e55 0x24cc10c85ad05c6 0xa4060808500f6)) (q (w 0x1dc0bb42198096 0x320444b8087011a 0x2afc09f408d8a16 0x540b9804700ee) (w 0x225c043808d01da 0x1aea046c50b1902 0x43418788bb0586 0x5439b80110016)))))) (q (q (q (q (q (w 0xd8451f84e118da 0x16b4640808d0646 0x142c44b8b27010e 0x21403d80c10432) (w 0x4fa046c04b0052 0x43c1ed80f1009a 0x4cc060c8eb157e 0x8661a988eb157e)) (q (w 0x3452171c0e110c1 0x2afc08780c101e2 0x8644d1835311d6 0x15c439b89b28183) (w 0x8661a988eb01f6 0xf9407884a302e9 0x2afc31586290432 0x1fe1a988eb00fe))) (q (q (w 0xb9e28280f102e5 0x4f2193c0ef0269 0x3ec20c89b30632 0x18ac314860107ca) (w 0xd061a988eb157e 0x1e1a1b2c50f14f5 0x1a1431586290432 0x8661a988eb157e)) (q (w 0x18ac456820b17f1 0x176077805c87af 0x2fe4008800b033d 0xff647588ad07ae) (w 0x2d6a209c737149d 0xc7418f82e50416 0x6b403981730246 0x23ac1fe84131346)))) (q (q (q (w 0x4d2091c50f06a6 0x44400a831f0412 0x2fe2091c12301da 0x6cc1b283410452) (w 0x8a61a988eb0372 0x247c284807902ed 0x22321a0c0850182 0x5c00c875509a2)) (q (w 0x2141a0800d0026 0xd4c475810e8683 0x1066284817687fb 0x2644f282e707fa) (w 0x22321fec075010a 0x1d6c3f587550ba6 0x340098017077e 0xd0221cc0850132))) (q (q (w 0xc9a1a0c43907fa 0x268c18f800b005e 0x10e406043278226 0xff60d18a448183) (w 0x104a238c15902aa 0x5d407780ed035a 0x304284817700e6 0x23ac1a0832708e2)) (q (w 0x1062039c3530872 0x11c4039807f00ee 0x23ac21c8341064e 0x23ac091407386a6) (w 0x21c02e407f86a6 0x864193847100fe 0x142c1a988eb0452 0x1fe4f284f280bb))))) (q (q (q (q (w 0x142c02e83cd0796 0x1ec046809900e6 0x1ce0258029010a 0x1cc0258b670051) (w 0x1bac12c8730810f 0x2d64370408d8f96 0x2344658cbd0183 0x2fe2046c0850132)) (q (w 0x18ac314874b0bee 0x23ac0dc83f909ae 0xbf4558412386a6 0x15b42b08a3f1366) (w 0xeb414281230606 0x1f2c398839f09fe 0x2f141a9843911d6 0x1462046c085011a))) (q (q (w 0x11a465e899502ca 0x1da2091c6eb0e62 0xa3406042298a0e 0x21404c81231576) (w 0x2644a38ba68183 0x1d4c3db87bf0e62 0x2343a180850182 0x1cc043835302d6)) (q (w 0x12c014808500f6 0x21e54982be80e7 0x1e7c3d882890f65 0xa2c2d587a70e9e) (w 0xa404288e1010e 0x2644338b54810f 0x23404c8be0811b 0x1d3c3cf88a30f62)))) (q (q (q (w 0x21447085ab0f4e 0x191a043c0870052 0x2bd467d408d817a 0xc144e185ca8183) (w 0x24241d741238986 0xbd430d416b8132 0x1d4c5fd83a7049a 0xa1c26187bf0f6e)) (q (w 0x297c32b424d8516 0x3dc0858105063e 0xcdc57d81810306 0x9341d580990646) (w 0x1efc3e4812302d6 0x212091c7530f6e 0x24540f0424d86e2 0x2be442280cf0d4a))) (q (q (w 0x20b43fd8387071a 0xa143fe87771056 0x30457b41e1810a 0x42c23286950302) (w 0x1fec5b186d50756 0x30604c87771056 0xc7417485a90e6d 0xc8c34a82b30b76)) (q (w 0x1b541d580f708c2 0x784060884516c6 0x26441683050232 0x1c041458287050a) (w 0x48c1268085051a 0x34404940c1810a 0x118c24986b68127 0x130c36a85170c36)))))))) (q (q (q (q (q (q (w 0x24dc3ff882f19fa 0x130c1c5838d074e 0xf0c22f40d18132 0xdd40cc8c390782) (w 0xc8c18e85350572 0x130c5b183ab01ee 0x30412680d10132 0xa403980870246)) (q (w 0x2162025c0850096 0x15942de40738132 0x2644788182810f 0x200c55980848183) (w 0xc2c4ad40d18096 0x323c16c81b30ece 0x161c22588f90142 0x200c3f4881502b6))) (q (q (w 0x286042835311da 0x57c47c81210455 0x28439d8c850ece 0x23b4401868d0dea) (w 0x1ec068808506a6 0x682050c04b103a 0x3461bf88b3140e 0x330c57c867703a9)) (q (w 0x15c02c855904ea 0x58c4f18653103e 0xdac3f387651026 0x21414580990c22) (w 0x100c51480c08243 0x6040b581410242 0x336c08581050f4a 0x1844042809916c6)))) (q (q (q (w 0x28602588030142 0x1662060c3451365 0xbac57b863b0d86 0x1504365865505e2) (w 0xa2c08583ab0302 0x5ac5b1838d050e 0x1f9c3b28813103e 0x1cd432a41218132)) (q (w 0xa2c08581810a82 0x20740b58b63050e 0x2643f387651026 0x48c02e8ba48247) (w 0x2acc04c87e90242 0x12c40180a10f7a 0x9d2025c07b010a 0x17611086c314ee))) (q (q (w 0x1e42050c5271921 0x2d3c5bf4121957a 0x4ce1b081328247 0x5ae1ac85f90c51) (w 0x2e2a0ccc1cb17d5 0x5ca0eac5b9156e 0xdb43a341e1908e 0x13841968c528457)) (q (w 0x2c00a86bc849b 0x23ac3c542598022 0x31cc2b08c4e8513 0x17640728874857f) (w 0xb7c2ec40e58bae 0xf2c2c142df8bae 0x3132178c3cf0026 0x1584090430b8bf2))))) (q (q (q (q (w 0x5260e581488243 0x11a42dd82ad0dd9 0x2dbc3e8432788c2 0x4821a0c04b0f3a) (w 0x13d4279436d8f9e 0xdc622d8515083a 0x157a1bac47509e5 0x11940e681fb1482)) (q (w 0x2ad45ef85430842 0x147c1f68cc31492 0x1f343ab87d103f7 0x1e0c04c86110fa6) (w 0x2643c144038096 0x3dc2a081848833 0x71414a831f0d12 0x9d412781c1039a))) (q (q (w 0x716110805d10ce 0x31a45ae8bd901e5 0x1d5c60e81c50f6a 0x1f6436e87db0f9a) (w 0x1f7420c87d10f06 0xd043e983530806 0x3ce02587db0fb2 0x73414ac4770d3d)) (q (w 0x12c4210841f08ca 0x330c5248ab517be 0x1f440e6c3ed0986 0x1f343ab87d50132) (w 0x26640e244038f06 0x25d42eb87b50bbe 0x1d5c60e84b108ea 0x106426183ed0f9a)))) (q (q (q (w 0x1b743e984030fba 0x1f6c07987df0682 0x1f4402587d90f06 0x1c2c5c040f38096) (w 0x16741448abf021e 0x1bb42c585a10b3e 0x1f5c6618c1d083a 0xd4c3e9810f8f9e)) (q (w 0x1f4402583410f06 0x14ac02580f30fb2 0x13340278582838b 0x1aa42d082b30cb2) (w 0x3dc08584770b16 0x1bb4230846308ca 0x2ad425a84b1083a 0x1f5c6618c1d08ba))) (q (q (w 0x1e0c3e687570faa 0x1e0c261809907da 0x1f7c29587dd0fb2 0xd043e981c50fa2) (w 0x189a027c04b01e6 0x7042ab831b0ba2 0x43c28e85490a86 0x1f443e983ed06a6)) (q (w 0x43e1a0804b0f06 0xacc5c082d10181 0x1bb423080f70f1a 0x1e0c60e8a49096a) (w 0x249a060c7d907da 0x19220e2c275042e 0x100e2c582b389ce 0x1f7c3e984c30181)))))) (q (q (w 0x3cc027810f0132 0x12c3c183410fb2 0x482027c04b0fa2 0x2642060c7cf0a5a) (w 0x7040ef8b8119a6 0x18ac2a985f70bf2 0x1f3c3c18561189a 0x12c1a08353009e)) (w 0x285c07d83f70182 0x12c1a0804f06a6 0x183 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,79792682979110599140712462),(16,12483739734),(20,12886425686),(30,8560329705972183711912),(37,105564794462273),(39,126456723521689),(40,1121530462466408600),(42,139103993200816),(45,247610677466957843638193053736),(46,55617339692522069169659918),(47,616563055051262997194981310566),(48,35737886334993),(49,7158129430352400441490),(57,12549750831),(61,105564794527897),(63,120960373571598),(65,136903157686417),(66,1425454),(67,127007553093801),(70,9335079442970366541992),(73,122406174435908355400884239),(80,8966176092741149466758),(82,788225053955334286),(85,136905037242544),(86,842269349196734606),(91,16980582593),(94,1103507265045233832),(96,1121524962962030745),(103,1139540463399223472),(104,7158178974896976445586),(106,12470521474612927840340),(107,66498742309027761852973196),(113,134156727574675),(114,9003105606937009922230),(115,3154460710),(125,1121523314298642585),(129,14351864157160289263626),(131,53199119357155448965939336),(145,1139547061408858291),(146,1139539910153552016),(147,68916594038347704447410317),(148,91812375379982),(150,8412526040113757683728),(153,136903694557337),(161,12215058479),(164,481941788937347119),(165,8412710712440176263344),(168,3288653839),(169,842259452384034902),(176,1171478),(179,1115162498626862568999740453831568170053509146),(180,1116992773347090489),(181,1121529912375025817),(183,6494042126903478927446),(189,517972787932512298),(202,80273610948643),(204,468430991934283823),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,2312442309423725647719788750356546),(212,8523269561548874842287),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(226,9335110971457433550862),(230,164715775412646497947492376487936091504654),(232,10846928735012546469894),(233,10847144907794660253702),(234,76171255913823182133838000),(240,4624926718783162843926515575586956),(244,1040455772226904199),(245,8523413684433464967302),(246,1035927981531660455),(247,1035923583082487942),(248,1035927981128999046),(250,1000292126065686686834744426530),(252,16980541613),(253,19940752678828459861642515122036686862),(268,626472923037818810783281545369),(269,2170465435547780508135207559380998),(270,6752197464743073595478),(271,8744810635517526138919),(273,128101225758776),(275,43983686475788),(276,2072781),(277,9150404801458388541468),(288,837765199746654346),(289,1053937981860438154),(290,1053944578930204810),(291,1053944579064422538),(293,544988887131889689),(294,74960116241692341310070841),(296,1058448728716075162),(300,8412526040113757782044),(308,282270278373146871828672757766),(309,1094503917570801798),(310,770207348722884622),(317,73146875104243433854066857),(324,76171513988069839686934673),(327,6494042121949904592922),(329,68723436568605),(330,156546505898354161178027518096747805097990),(340,68915893003520062491336849),(343,1094477526137757831),(345,16980476107),(349,129756332155025),(351,623997044103112816540047843478),(356,1121498024323154006),(357,1425430),(366,9664462870),(367,9003105606937009897652),(368,1121524412400894038),(369,828762947153240211),(370,1089973376486105234),(371,7859033637662647066764),(375,1094503917571096746),(376,129205704016046),(385,623997043992418846796533858476),(389,1121529913381683381),(403,8707727989033629524032),(407,9335079428676514062493),(408,138550948839510),(410,35738087759897),(415,14831853585),(416,105565331505305),(434,139101979648157),(438,75264155684691800518500416),(440,7748326118632846917646),(442,120959836307539),(456,98967925956694),(460,1121523314097201318),(461,139104060137650),(464,1049431081818857606),(465,129206173704365),(473,75264044941185760913391789),(478,106115221422225),(488,14794739153262386675778),(491,626472923480504640305651679401),(504,1026937277300359313),(505,127008761258150),(506,15436677319),(507,13423403142),(508,75264044941178063124013201),(510,7158165463545855164550),(513,139104060530914),(514,70729060363004822636822699),(515,7158165463547868733606),(518,9335146996966924705946),(521,564559297605610791693488291986),(529,7158165463547868733609),(532,128656552321162),(536,1116992772810481718),(539,563009333223710749),(542,97311141584921),(543,129207784546474),(544,869296444452053046),(545,129757204578448),(550,102815948431382),(552,16980541675),(565,16980476061),(568,7158165463546593501318),(573,91816201084998),(574,1522279351851835410),(577,133055135768722),(581,12550815766),(583,79170608947215),(584,20771215915288153484462613428554760226),(596,7301964594057559489180127000682568),(614,68915671624570731414888598),(623,16644776088),(624,819754099772031030),(640,76170960756886063776391339),(646,9335079443521531822237),(656,101713214709819),(657,194621209362531),(658,129757875871910),(660,1040455771153162409),(661,16242229475),(662,16242262243),(663,29922832695026112912244742),(665,35737819226129),(666,8121000024),(672,14351864159359312551942),(684,68727597441077),(685,544971292731105297),(686,1621353597059530792),(697,1117020816129196200),(699,9335147005214604058805),(700,6715299437806151417870),(705,8670987639222433071242),(717,127007083331729),(725,5838921775),(727,1135037413930401964),(728,12214599727),(753,102265051070491),(759,13724918087124272185396),(760,11677655065),(761,139102986379445),(772,1139547061408399533),(773,74962330094207448950431782),(774,9298262511619103187123),(775,1135043461982617780),(778,4612231007314788229180),(792,32887555836044991548041888464164121765243184095304),(798,1237018),(801,828762948562706567),(805,102816082534539),(806,14351864145614343323654),(807,2028404386283927211470834052063238),(808,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,9298275991628773335127),(816,3350793),(818,5838856217),(820,66526963794007),(821,14499591230488700059682),(822,824254950418817166),(824,14499591248083033849922),(825,15089733908563262324742),(826,102816082608267),(829,6241755206),(831,1026919682631098536),(832,842273746773524627),(833,1026919683100909713),(834,1139547609419391129),(837,13490323593),(839,74960116079521517602725902),(841,307039356319732912169673048092),(843,1053945129088696492),(844,1089970077414260850),(846,80273610948675),(851,14942313105852063088706),(852,15052993570294320398402),(853,139103993299117),(854,6899915550115562381485),(855,3187027),(857,80273610948709),(859,307039356319737415769300418588),(860,1035908187906162790),(861,1089951383434608754),(862,702641815480746012),(865,481918149437308975),(870,68915671624575129729958038),(871,136904768684089),(872,1116972981198831736),(875,96768768655382),(876,1053922586415644778),(877,125903880405126),(878,15705358563),(883,1139544862049657005),(900,684627416971264024),(918,463924643527843887),(923,1026919683100868776),(934,56630755123255),(936,819735405792378934),(938,837749804301860922),(940,864771402066083904),(942,30790016974873),(943,8929291587603662266541),(945,98967590600790),(947,80273610948704),(948,16980345037),(949,436896997979643918),(951,5838675985),(954,133605831123122),(956,1135035764528775372),(958,1135006073687965820),(960,6862972475087268560925),(966,129206576324753),(972,8707921674059747000488),(1041,1035926881885814886),(1059,1026942225639678146),(1060,13623754766),(1061,12550815771),(1062,1094503917638443206),(1063,100617260703894),(1064,129205167079599),(1065,100615380738099),(1066,1058448728514674830),(1067,463901001410535466),(1069,828762948495417479),(1070,133603213631658),(1071,12470512452569527910470),(1073,6752310054181652938822),(1074,15839617219),(1075,481917598943272974),(1076,8965991420966902775942),(1077,544971292731129894),(1078,1135043461982617785),(1080,129204361732235),(1081,4243233078744013266991),(1083,68723839295544),(1084,139103993397456),(1085,1044962122311065775),(1086,1139547611231568050),(1087,139103993348298),(1088,9334921798841869369497),(1089,136905573990601),(1090,80273610948694),(1091,2176963522319282823190),(1092,1121530462130856089),(1093,86322065752122),(1094,1134987379708313724),(1095,1139531664957218976),(1096,1040432131049119914),(1097,12215058455),(1098,2072805),(1099,16980418780),(1100,9335079428677252259994),(1101,106114617548960),(1102,1116998272918667321),(1103,1040432131183337622),(1104,1139536064882999490),(1105,136351656386614),(1106,9187573042176412975271),(1107,1116998272918749241),(1108,14315123807345938333762),(1109,7121285487298574753916),(1110,1139547611231617208),(1111,869297544769192109),(1112,1121523862912901212),(1113,12550815883),(1114,16979959963),(1115,1058448728581857446),(1116,12953518255),(1118,1094504467595583658),(1119,1135044010932404326),(1120,1139547611231748312),(1121,136904834859094),(1122,12953428128),(1123,1044962120432017583),(1124,1040432130981970062),(1125,1134992872366907451),(1126,68723839205405),(1127,8929061886975671803965),(1128,842269348726947979),(1129,1121523865061171353),(1130,15503745190),(1131,783706608773414958),(1132,1053905541636317280),(1133,116560246309013),(1135,842269899086766219),(1137,9150648036531136495784),(1138,869295345141883022),(1139,1035930179346415643),(1140,102816619602090),(1141,16711983288),(1142,842274297670213779),(1143,14564270256),(1145,1116994424628682904),(1147,6494024117452704669832),(1149,15570149425),(1150,9298212957179056849065),(1151,7084382987553988771984),(1152,102816753819802),(1153,16616688732438838669006218255830958086),(1154,2028404384168011861222355525255174),(1155,544999333096259609),(1158,563016481592983602),(1159,8633913992245169733770),(1161,12953518249),(1163,463901001343385614),(1165,563013732344274973),(1166,9187577554575287926978),(1167,1269807),(1168,129756063727760),(1169,1058470166910853254),(1170,66524816007216),(1171,139103993348266),(1173,96218408665131),(1174,15089828501748160110606),(1175,139104597401820),(1176,1116999922856960055),(1178,139102986346675),(1179,1139477232688496696),(1180,62871263855890825760325768),(1181,134706416476306),(1182,12953510057),(1183,130304678666394),(1185,1044962122311188519),(1186,13959536745),(1188,15772434637),(1189,9187577545770603921478),(1190,139104932823253),(1191,7084252354570109820987),(1192,752164366870962263),(1193,1116998273120706712),(1195,76171514204266814009647305),(1196,544999332425170969),(1198,1040432130579177622),(1199,9298280542513307254996),(1200,601675432936124829964601581606),(1201,1094477526070509718),(1202,1094477526070542490),(1203,9335110972568355045570),(1204,1035875196986581031),(1205,14564253847),(1206,133603213631642),(1207,136905573990569),(1209,5838684185),(1210,1094498968359362743),(1211,828762948898046099),(1212,562985691509047322),(1213,563016481593032760),(1214,127007620407462),(1215,1099011915513651410),(1216,68723839270941),(1217,15089828501748159987722),(1218,129757875806377),(1219,136904701509808),(1220,106115221397657),(1221,11812020305),(1222,936815248852656153),(1225,134702725243050),(1226,213009),(1227,3959660566),(1229,385050),(1230,139103993348301),(1231,1099011914909311159),(1232,1094503917638443208),(1233,100616656593031),(1234,960671696029278924051612762146),(1235,129207784259723),(1236,1121523865061089449),(1237,56630755123222),(1238,247725470584586255),(1239,180241),(1240,15570698321),(1241,8486331036855090659496),(1242,5838921754),(1243,48384350666807),(1245,10402586679),(1246,139104932823221),(1247,127008761110697),(1248,6510280777),(1249,68725987016733),(1250,14831853656),(1251,56630755123282),(1252,824256049930616982),(1253,1121502421899804825),(1254,8670811983992216232071),(1255,1121523315976634537),(1256,9150404794861318774800),(1257,102815948292142),(1258,1121529913046130869),(1259,47832514355250),(1260,1044962122311205058),(1261,136905574113496),(1262,106115221495975),(1263,14563418204),(1264,14832836705),(1266,1269774),(1267,1121529911972389045),(1268,101708516966438),(1269,1121529911972421813),(1272,108807751447820059793752134),(1273,139104933011692),(1275,139104530301141),(1276,66526963753040),(1277,14026547288),(1278,14831853648),(1279,128106058088617),(1281,1121523315976503490),(1282,136905037242576),(1283,101167352135815),(1284,1121530462130938039),(1285,123617277192009961460531234),(1286,1121529913381945557),(1287,2028456387322249135360833805762570),(1288,936815248785547289),(1290,2454458794962264474872131665592386),(1291,1040432681274515591),(1293,11878801464),(1294,129756331253816),(1295,12507189738243388162054),(1296,810743601982406702),(1297,139104933011676),(1298,544999332492271641),(1299,75264635322574957228515506),(1301,127557307998268),(1302,1135044011537137865),(1303,5838921742),(1304,5838921745),(1305,12953452601),(1306,1139547611231772903),(1307,3691200537),(1308,98967590600800),(1309,8117508750867732578449),(1310,53332153016342),(1311,837768498281513018),(1313,259998239548003133278107533346),(1315,3959660561),(1316,56630687957006),(1317,129208186962093),(1318,9187451394952519974969),(1320,136904701575352),(1321,106115154288793),(1322,16980475997),(1323,9597173830),(1324,139103993299149),(1326,13282200732404309229640),(1328,1121529913046376658),(1329,1121523865060974745),(1330,1121523315305160857),(1331,127008761258182),(1333,12953321617),(1335,15839338695),(1336,15839338672),(1337,1089973926376145066),(1338,127557309046929),(1340,623996742166823858302160109778),(1342,1094504467595583690),(1343,16980467805),(1344,106115221397649),(1345,94011465785358),(1346,123615616849935886723506194),(1347,1058466872805515403),(1348,12550815901),(1349,8412557569709867106472),(1350,139103993274569),(1351,1026923531458674856),(1353,68723839295536),(1354,1139547609419415733),(1355,8633918497494803005611),(1356,129205167038618),(1357,1135035764461666505),(1358,134698295296056),(1359,1094477526137757862),(1360,1139539913844850889),(1361,68725986951197),(1362,1026942224498704541),(1363,136904768422005),(1365,136902151168176),(1366,8929061901822569136274),(1367,819734303528902703),(1370,63227757641747),(1371,1090001414502400173),(1372,1121529912375042229),(1374,1044962122311344322),(1375,9187505488733100589209),(1376,16617317549041412627748196443207319558),(1377,1121523315976642754),(1378,1269782),(1379,102816619602074),(1380,116004383023126),(1382,1139547610694746281),(1383,139104932954293),(1384,15839133777),(1385,4243215040154167599151),(1386,139104530170037),(1387,133605830836371),(1388,76473745663678469782438082),(1389,1135035764461740233),(1390,53332153073689),(1391,123314123386407213708361757),(1392,133055135768755),(1393,1121523865061171369),(1394,9335174018565091754189),(1395,139104060121269),(1396,12953518129),(1397,1135041812513890484),(1398,76171514204269013099806900),(1399,122407687177019236001398790),(1400,102816082509963),(1401,6510313489),(1402,15089733922307694616582),(1403,68725651284021),(1405,122105197422654854925770786),(1406,106115020095641),(1407,819734303528853558),(1408,12550750365),(1409,1012665177679282903948303024157),(1410,792729752825897095),(1411,941364485729689775),(1412,96218677125262),(1413,129205167055002),(1414,73450914551760238665105602),(1415,96218878656654),(1416,5838675982),(1417,96218408689806),(1418,133603213615274),(1419,106114483224721),(1420,133603213394067),(1422,1049465169229701263),(1423,9187577560622870315190),(1424,73450582312183234219262006),(1425,1121529913046163637),(1426,1040428282691272873),(1428,106115020071065),(1429,828762939971723278),(1430,5050884557558932928389536868130864),(1431,1117022465396433069),(1432,114912589840528),(1433,873796744135131270),(1434,8966135548799832473746),(1435,16616688737389691836617105506075492358),(1436,1040432681274695830),(1437,6567734513308464062525),(1438,7158124910807975280774),(1439,127555161399467),(1440,139103993397297),(1443,2089335797133173826439968242941962),(1444,15369437304),(1445,68725986533393),(1448,12953518253),(1449,127008760782983),(1451,136904701657254),(1452,3959660558),(1453,1139547611231748280),(1455,16980541651),(1456,3959808029),(1457,385046),(1458,463901001410535438),(1460,1121530463204548777),(1461,129207784284330),(1462,129207784399021),(1464,8929021365024385925136),(1466,8412584591307564245134),(1467,7158178970498392998043),(1468,8412526042313250930856),(1469,873801143859667114),(1470,873801143859667117),(1471,1139547061408858292),(1472,864790096045736000),(1473,7158124925653261443218),(1474,824256600088977543),(1475,9298276039463032791218),(1476,1135037413930442924),(1477,1135035764528513196),(1478,127008760971398),(1479,1094503917571063974),(1480,126456722677824),(1481,1094503917638443174),(1482,101716571013289),(1483,6862977020473640075402),(1484,1139547060603052205),(1485,1139539913509036205),(1486,102816082665626),(1487,102816753819818),(1488,14295900304),(1489,833266548525547670),(1492,6510280721),(1493,8929066406522781909138),(1494,8486321992267675230262),(1495,8744783614469786189992),(1496,1058470170803527855),(1497,1121502421899878560),(1498,1040455770549117063),(1499,792729753027223687),(1500,96768768532615),(1501,9187518995133667606672),(1502,76473487382212898962440360),(1503,1139540463399272642),(1504,9335079431976256905387),(1505,129207784300717),(1507,130303873360038),(1508,70729023428980979902275750),(1509,1053944579802652841),(1510,65289410570967669760229521),(1511,486447590205251631),(1512,9187577554575019221164),(1513,101167351070767),(1514,1121523315976298665),(1515,75264155684704996470218931),(1516,1135044010999939241),(1517,1121502422369714342),(1518,35737819283481),(1519,517972787932479526),(1521,10201538649),(1522,16644243545),(1523,136902150955161),(1524,869295345141883040),(1525,57181517570086),(1526,1103483076057931942),(1527,15571148995),(1528,1053925882802675799),(1529,1089954680358510679),(1530,106115221545133),(1531,96768768655499),(1532,8929061902373466046630),(1534,9335174018562071527510),(1535,128104850071694),(1537,127555698098265),(1538,70730536080009972552138919),(1539,16711983256),(1540,7158178969947227742342),(1541,136902150979737),(1542,8412670175644946546833),(1544,7969822190145161461783),(1545,65288783476248604570755208),(1546,76473598022154291630325941),(1547,16980467917),(1548,14564303000),(1549,129204361732238),(1551,9298276039463032750258),(1552,73146875099735434166681735),(1553,563013731270271005),(1554,9187500967539139477657),(1555,517972787999858726),(1556,68915892985501815422681256),(1557,1134986279256858705),(1558,702640713217220636),(1559,8744810635517526139046),(1560,623996741945458425264772317352),(1561,4929100957977402469016370397888576),(1562,96768768458791),(1563,96768767614991),(1565,7121276478999942758446),(1566,1876144),(1567,1135033558256771143),(1568,74962108706231131907154087),(1569,101167351849095),(1570,7158129430351393734795),(1571,76473229087275015120158865),(1573,9187451429043555442842),(1574,136905574113464),(1575,9187523484988258820246),(1576,4624869764775942602002249773301894),(1577,1116991675178483832),(1578,1135040155125456982),(1579,1058442681200779430),(1580,136902151168173),(1581,102816283811987),(1582,8633918500243850543278),(1583,1058473471016042667),(1584,76171477315281164759933111),(1585,16980345005),(1586,5111781311830583955540573393682601),(1587,8966171564952132108460),(1589,76171477310752275358351477),(1590,124806650757288),(1591,8412557571359201657000),(1592,564559297457987292910505246854),(1593,76171514172743263737774233),(1594,128657156300938),(1595,9150404784419448447030),(1596,106115221545129),(1597,102815948292235),(1598,1058452577610760367),(1599,15089733908563463725062),(1601,68915671629080378624761991),(1604,824254950485901447),(1605,9187523484983694737458),(1606,1040432681274720431),(1609,56631426211878),(1610,9298280542513306992820),(1611,544983387358937113),(1612,517946396499173398),(1613,1121521114201645228),(1614,810742502202212376),(1615,810744701695393960),(1616,824254950418882710),(1618,76171477315255875388407976),(1619,869290946759827591),(1621,9187519004478308466856),(1622,70729023428980979902242951),(1623,102264782405655),(1625,8929251051358054056050),(1626,463901001410535441),(1627,58827831902255),(1629,9150620988537844391975),(1631,6715263427703581892622),(1632,4966629423),(1634,47832514355238),(1635,3221610534),(1636,35738154885145),(1637,9149972405865710739473),(1640,1103488573884522677),(1643,1237006),(1645,6442901527),(1646,16980541597),(1650,70730646769417284110114830),(1651,106114617442449),(1653,138555110088899),(1654,1099011913835569335),(1655,1067480117562171565),(1657,792729753027199111),(1658,3154329617),(1659,122408351372412926619615298),(1661,123315045737123898500644930),(1662,8120967241),(1664,6863017558368784269427),(1666,1044962122311278786),(1668,102816485163155),(1671,9298248950786871181368),(1673,5903665253400882323595),(1675,75264192587193745604542617),(1676,1058442681200525451),(1677,127008760971407),(1679,702630267856855126),(1684,9150449851749722759228),(1685,13282196221657587449894),(1687,702630267856797713),(1688,1121530463136784464),(1689,15772262570),(1691,76171514168240217020301483),(1692,98967926202454),(1694,12953444512),(1695,7121276477350540943446),(1697,96768768655375),(1698,139102986281131),(1699,579425760714622238660811366566),(1701,1121529912375124149),(1704,2250768520160596942870),(1705,274752016621166614),(1710,106114751053840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x862079c353057d 0x3ec45086ab14b2 0x9d2087c7cf0fae 0x17243da818506e6) (w 0x177c66880f70382 0x313463980f30aa6 0xfdc3e787830ac2 0x14741a98a1701f6)) (q (w 0x1e0c04c87dd06da 0x3cc293836c81e7 0x13c02580c1021e 0x57c1c140c18682) (w 0x1ed4476875901e7 0x26413a82170442 0x1f6c2968b8d0382 0x13c50b804b0f06))) (q (q (w 0x27e43e9410f8682 0x2e043e985a9064e 0xc7418f82d103be 0x86607b82ca8243) (w 0x13c1a0810f0242 0x12c06087df0fa2 0x9cc100821a821f 0x11e404c810b04ea)) (q (w 0x7041f384b50962 0x18742ab854f0a9a 0x1f74296861b0bca 0x4863ed87cd0faa) (w 0x17642ab83150a9d 0xc8c30d85df0c3a 0x186c2ef81f8857f 0xd3c1a28b8106db)))) (q (q (q (w 0x1f44261810f0646 0x3043ef83410fa6 0x304425a410f8096 0x27642a683e7081e) (w 0x178430b8557157a 0x1f443e787dd0a5a 0x267c6688c1e86e7 0x9d411087b505b2)) (q (w 0x1e0c3e78b8d0382 0xb4410c831c8833 0xe4c1f7864e8873 0x1b0c25a8185071e) (w 0xc6c3da80f70572 0x7cc0ef8c65063e 0x1f843e687570faa 0xc9c28a438f8fb6))) (q (q (w 0x1745e785930c6e 0xb6447680d080bb 0xe3c5c0805d0f6a 0xdcc20c851d0872) (w 0x1f3c03d8a170132 0x1f4c261804f0682 0x3043c187df0fa2 0x12c3ed810f0fc2)) (q (w 0x219c47d8bce80bb 0x33b4277838081a3 0x26406887b505b2 0xafc2ef85570a3a) (w 0xc8c090861b0c3a 0x1f4c3e884c300ba 0x3043ef804f0682 0x17602587db0f06))))) (q (q (q (q (w 0x2d02068c36d0fc1 0x7040e282730a96 0x26402e8219063e 0x12c1a0804f0f06) (w 0x15c5608370821f 0x11dc1f783e90282 0x61413a847508f2 0x3dc0e084b3096a)) (q (w 0x4f2090c31d0636 0x276455e8319081e 0x172428e8b8d0a9a 0x185c2ab81210572) (w 0x1ec08787e10bc2 0x1f3c3e687570faa 0x1f7c3e884c30fba 0x1e0c04c87d30182))) (q (q (w 0xd040278a170096 0x25ec0688b8080f7 0x1ec191834f068a 0xd043e987d10986) (w 0x30402587dd0fbe 0x177416d81a280f7 0x85c17784ed084e 0x1f3c3c1809904ea)) (q (w 0x285c5c681c10096 0x17403d85270682 0x1f4426182bf009e 0x3043ef83410fa6) (w 0x13c03d85270096 0x95c33f404b80ba 0x17665d860a809f 0x1ebc41a81491075)))) (q (q (q (w 0xa14039407b8f8e 0x2dc0254073876a 0x3460e58c268183 0x1f0c3db87bf0399) (w 0x339402e81970f8a 0xa1404c802104e6 0x172087c07b0776 0x6340108099197e)) (q (w 0x12c0608073021e 0x21cc401405d810a 0x20643d2881b102e 0x176042805d00e7) (w 0x1f143d68ad31065 0x43e08680208183 0x82090c1cb0622 0x1e7c3d88099039a))) (q (q (w 0x48609087a70e9e 0x1f0c3d5810f1931 0x30603d80c10242 0x1ef2087cbbd16fd) (w 0x1e9440d881715a6 0xd5408780c18182 0x174191835f06b6 0xcc202ec0850096)) (q (w 0x1f141618313021a 0x147c3968330821f 0xcc2087c1cb021e 0x1e7c3d6809903f6) (w 0x1ec308810f0e9e 0xe544c487408243 0x20d441c82c30d86 0x5263e187ab1066)))))) (q (q (q (q (q (w 0xbac1638b4701cd 0x16042e485970842 0x88428f85e10afa 0x1e7c3d687b10f66) (w 0x1ec087879b0f4e 0x1ee0a481210182 0x1a5a073c5ab1015 0x189c57581b905fa)) (q (w 0x309c073410f91a6 0xfb43d141218396 0x4843d6851f0a86 0x1eac2d588088243) (w 0x66440641218242 0x155c09087af106a 0x1eb2087c085021e 0x23ec5b240e781ce))) (q (q (w 0x315440880991236 0x21cc2ab880f0e72 0x1a5a0ccc9890293 0x17842e482b9115e) (w 0x147c0cc87b10f66 0x1ec0738121021e 0x486042804b00ba 0x4841db80011011)) (q (w 0x12c042805d00f6 0x2034261874c8243 0x4843d78841106a 0x214025807b021e) (w 0x2a5c539407b80ba 0xae40a481890772 0x147c0e5830d0a8a 0xd7c1aa80c101ce)))) (q (q (q (w 0x21402e807b0646 0x155c0ea40e78096 0x1784539861904ae 0x39c3d884410f66) (w 0xd7c060835500ba 0x214025807b0646 0x25ec26188088183 0x17406088371072)) (q (w 0x12c03d832306be 0x306086880c80bb 0x1ebc41a81cb0622 0x21403d832300ba) (w 0x8202ec08500e6 0x223a039c7ad0b56 0x2644338a3f0a16 0xedc1dc835b050a))) (q (q (w 0x32da03dcb290312 0x82073c3b5050a 0x962087c7310f02 0xf429c8609028e) (w 0xdec1af835b06aa 0x43c11082c301ce 0x1cc02e852d00f6 0x1cba073c0850096)) (q (w 0x1e6c04c807b16b2 0x214025807301ce 0x1ee2d5833080e7 0x1ec04240e78f5a) (w 0x24e457f407b80e6 0xf9c018845d08c2 0x7042aa8b8d1a36 0x2641388275050a))))) (q (q (q (q (w 0x39c03d879b0442 0x17429680850096 0x2204574403180e6 0x85c091875f04e2) (w 0x2dc4f283830702 0xc4042804b0132 0x29cc29c804e80e7 0xedc1ad8355007a)) (q (w 0x39e025807b8772 0x204203dc18900f5 0x4087c6f31a5e 0x12c03d80e7031a) (w 0x174296803100e6 0x2142d5880c8063 0x2142d880310f5e 0x176261861a8063))) (q (q (w 0x17465d8cc50f61 0xc8c07285df0042 0x1ce05b86dd076e 0x1ee04c868f0041) (w 0x2dc03980e7831a 0x1ce02580850062 0x1ff462988a1111d 0x177c29e856300ba)) (q (w 0xd6c1aa80e5007a 0x2dc01083b70646 0x39c01880730096 0x1ce02580b7010a) (w 0xd6c1aa88c518d9 0x1cc0738121876e 0x1ce042804b016e 0x22aa073c2050a9d)))) (q (q (q (w 0x48e31783b7118a 0xac415587370d2d 0x318a0a4c2ab18ce 0xed445585a90886) (w 0x66644a862f0292 0x71644a8baf0735 0x6620e6c6e70c89 0x48e0188123031a)) (q (w 0x12a039c04b00e6 0x14f439b4199876e 0x23146368b8701ca 0x302c0cc835b06aa) (w 0x39603980310096 0x146c61589c31859 0x7ee31484b903ab 0x2142708b6500bd))) (q (q (w 0xa140fd85f90562 0x63404c8189076a 0x2d441af88eb010a 0x394039803106be) (w 0x3940c6807b0096 0x1de202fc0850096 0xf741f0853908e6 0xee40de814881cb)) (q (w 0x7ee39b8ca48293 0x88661e83bb06b6 0x31b460f80e50e6d 0x302c11082b1056a) (w 0x39602588c50292 0x40c68189021d 0x1cc018804b01ca 0x2bf451c403180be))))))) (q (q (q (q (q (q (w 0x17e1dc82b10556 0x17c0c48b610e75 0xc4042804b0f7a 0xc402f804a80e7) (w 0x12c091807280bf 0x394000880281cb 0xc6018807300be 0x560df80150825)) (q (w 0x12c02fc34b0769 0x2cac04240738062 0x2641a58073050a 0xc602580850062) (w 0x331a039c18d0779 0x291c39d40e58382 0x484201410f8312 0x63455741218b3a))) (q (q (w 0x6640258021010a 0x1ef408786f48247 0x12c0cc818d0246 0x4945388bc0821f) (w 0x6341d8853718da 0xd6c2ce81210806 0x29aa090c2f106aa 0xd7c03d4123831a)) (q (w 0x12c08780850246 0x178453e881a80f7 0x155c22d8619083a 0x16ec2dc88e308c2) (w 0x28e404c82ab0b42 0x1ec40f8815103a 0xc8c04280310242 0x43c1aa835b06be)))) (q (q (q (w 0x8d4092407b8096 0x43e09183b51102 0x13c453982ef11c5 0x1d8c54c82350b42) (w 0xd5461e83b90002 0x43c1da835f06b6 0x1bcc5a58802821f 0x264a090c7391022)) (q (w 0x191444a87991506 0xaac04c82850b3a 0x21403d810f0562 0x482092c04b0062) (w 0x262409283b70002 0x486025807b0246 0xd542208a2f0ec5 0xac415580990242))) (q (q (w 0x12c0428031021e 0x4440cf407b80f6 0x43e18e831b140e 0xbf42c7826d0635) (w 0x19243228c6d09ce 0xa14042859d0806 0xc6a090c3b50556 0x2141da828501ca)) (q (w 0x396025807b0696 0x282455f852b1291 0xbf4168834b189a 0x4961a588eb0e6e) (w 0x2640c0865f0bc5 0x207c149873a8293 0xae409281490f7a 0xbc4155812101ca))))) (q (q (q (q (w 0x63404c83b51312 0xc403d834b076e 0x235a072c0850096 0x281c45981c1198e) (w 0x225400041218636 0x61668c6f0ec6 0x454c84f10745 0xedc1da82850242)) (q (w 0xd2c01880e511da 0x244a000c04b00f6 0x12c03d80010696 0x15a45ad8bf88003) (w 0x3fc392403183be 0xed415a818e8097 0x1ee1328001076e 0x2640c189370095))) (q (q (w 0x2f9419182650002 0x1ec1a682650002 0x203c54e81cc8097 0x178c0c040e58ec6) (w 0x2f94025809901ca 0xc8c1a1834d0692 0x12e132800100f6 0x248203dc18b162d)) (q (w 0xd9403d85a90556 0x39449b8c5281cb 0x327426a8c528243 0xd341a4812101ca) (w 0x99400083230686 0xa145e9404b8096 0x12e02580e5876a 0x48638886650fa1)))) (q (q (q (w 0x12e13280010096 0x4b2092c3471529 0x96c53e412d8df2 0x1ec36f414985de) (w 0x1ec3794199993a 0x1c9a0e6cba90ec6 0x19940cc42218cca 0xd0c0e6851b08d2)) (q (w 0x20420ccc2650002 0x96628b81cd9a3e 0x88427f86650e09 0x96428b82650002) (w 0x9940008be50332 0x39649e80e5069a 0x66639384c51021 0x46a12cccf50de5))) (q (q (w 0x131438f40418082 0x7ee0fd8cb28237 0x402580e50241 0x15b44d4404b84ca) (w 0x4860dc860881cb 0x5e2136c3a50095 0xf7c271407180e2 0xafe23486fe84eb)) (q (w 0x31c2163c2cd18b9 0xbc600881bf0016 0xc9e18d89dd1365 0x25da198c2fd05c9) (w 0x16a423543418222 0x77c107854e86db 0x1c3c26287ba86e3 0x1c14262873886e7)))))) (q (q (q (q (q (w 0x55e0ab8c7a871f 0x313a1c9c0b70241 0x37462d43bd868e 0x104e61e88e2881f) (w 0x226220cc3dd12ad 0xd441eb44398376 0xc61a8803087af 0x240a144c1b30511)) (q (w 0x6ec1d9419b8336 0xfe60dd83f88767 0xc0a197c1bb065d 0x104420c4303987a) (w 0xf5e0da83d68833 0x52a018c1b50061 0xab41fc414b987a 0x11062348a4887f3))) (q (q (w 0x3052221c25b0cfd 0x2284225c6470ed2 0xd0c1db446b837a 0x12ae07f89968943) (w 0x1c8a268c3cd0bad 0xc3f144e392e6 0x1446265861c8a0b 0x68a28ac1d7116d)) (q (w 0x25ec40d455f85ae 0x130c3de4571903e 0x23540d445878f76 0x30c420941a983ca) (w 0x136345804c8b33 0x16ae40f84c31021 0x1c0a2d6c0890dfd 0x8c413f45b18112)))) (q (q (q (w 0x9ee0da827a8b97 0x17463e58b590e91 0x9f22e9c34b0775 0x130c51c45e39792) (w 0x2de22f2c76318a6 0x161c3e446078692 0x182e14e83ba8c13 0x26ba30fc34918f1)) (q (w 0x224380463781ee 0x5c06d8c088ca7 0x9dc1bf4667822a 0x8b433f42778636) (w 0x19de63782768cdf 0x3462343c1d717ed 0x61c09a46898136 0x8f44d3468b81da))) (q (q (w 0x1a3e16b83808d1b 0x1a4611d82d70709 0x2b5a34ac08119ad 0x3dc429469b85b6) (w 0x1a7e0bf83ab06ee 0x68a350c09b1611 0x8ec1c285910796 0xcec03046918d22)) (q (w 0x1a1e150868680c3 0x9f2351cb090dfd 0x2cba352c2a103ae 0xf1434946c38b42) (w 0x1b2e034885c8d27 0xb9c06180491819 0x1a84037809b11ee 0xa52061c2a70026))))) (q (q (q (q (w 0xcc487429588f2 0xa0c106866e85cf 0x8e41c2466f8502 0x14e429d85b6870b) (w 0x6dc1b188ea8dab 0x8145ec46e5837a 0x1b9e65585610a9e 0xf3c1e680171669)) (q (w 0x1cae61785ba8e17 0x276a396c0890dc1 0xae43ae47358bf2 0x182e1ad860a8e87) (w 0x624594889b18da 0x1d6e153859a8e97 0x339a3aec59d14e1 0x5a41d7475f8316))) (q (q (w 0x143644a850c82d3 0xe0416a822d0e6d 0x79c58247718706 0xe660ed83988ef3) (w 0x2d8a0abc1570021 0x8e40d0478181fa 0x1e2e1428b7a8f0f 0x24923c8c32d12c1)) (q (w 0x1e2c1d74793850a 0xa945be88808f17 0x1b2c4b647979172 0x1e661918a808d97) (w 0x1b346378b9f0639 0x75c5ca831e8d9b 0xcc14146cd8d9a 0x1ede16b83190346)))) (q (q (q (w 0x2123ddc0331911 0x9fc04247c58cde 0x2bb42b68ae28fff 0x2dc0da856d06ba) (w 0x13461e784d09063 0x292201ac03503e1 0xd5c5bc48338102 0x20d645c835d86ba)) (q (w 0x2c7413f4853987a 0x8c42dc885984fa 0x16842c748618b42 0x21be0dc8a7290cf) (w 0x133e26784d30d51 0x18a2439c2ff06c5 0x14b243ac34717da 0x1de413e8b8d0462))) (q (q (w 0x1454296488f8532 0x254c637820d0a52 0x14560f28b390642 0x1962294c26102f1) (w 0x146422d8cfb00b2 0x22ee106827a9133 0x23761a38bed1899 0x456003800f0229)) (q (w 0x2cda470c2bf1035 0x33402b802703ee 0x60c0c0827304e2 0x13fc611402785da) (w 0x281412f898685db 0x23c62d080aa91c7 0x9e1d780270759 0x3e408e80cb02fd)))))))) (q (q (q (q (q (q (q (w 0xd6c1aa86988197 0x31a47cc3bb11eb 0x61247dc137108e 0x3c62249038102) (w 0x5cc09780c69213 0xd1434c412f80ee 0xc6c3db831e9217 0xe8a3dbc23b03ae)) (q (w 0x2b21d1c5a50566 0x7942aa49118136 0x12e02587d29227 0xc7248ac5e112b1) (w 0x2643e24919868a 0x2da42de47c58102 0x2afc099491b8ada 0x24ce1538c349253))) (q (q (w 0x24e6008800b18a1 0x2cfc58749419836 0xd6433f49478536 0x2e7c539495586c2) (w 0x25662b08bee92af 0x4da4adc2c30625 0x21943fa496181ea 0x25c65f789d88feb)) (q (w 0x23044e78acd0a59 0x21945df49778ada 0xa6c5be498f8b3a 0x26661a884229323) (w 0x2924d3c2310cfd 0x2dd414040a58462 0x212e42589729367 0x2fd430f86770769)))) (q (q (q (w 0x1dbc3824677837a 0xc7c4b5862a8edf 0x152c525876292d7 0x8ec69c827d164a) (w 0x27402280c49373 0x22140a98d0893b3 0x11c108868a93bb 0x27961ad898893c7)) (q (w 0x27b62308391018d 0x1f944f7c0f107e1 0xfc406349f5900e 0x282604081809403) (w 0x782509c15b0041 0x335c09b40b18162 0x83450041e18102 0x45c0d6813d00de))) (q (q (w 0x3b407888070fca 0x28060c3804703c2 0xfc4063841b024d 0xdc09e820d0422) (w 0x7840788a010066 0x11c0c388070fca 0x1d844028026824f 0x7864f287d10fc6)) (q (w 0x31e03b846f018d 0x2c60c389ef0161 0x16f44f7c5570c39 0x2afc407889d0162) (w 0x61c40387e5018e 0x12e450989e5008e 0x3b40b940b1824e 0xa7c0f08788818f))))) (q (q (q (q (w 0x2c604080b1050a 0x61c1c889fb0189 0x2c402381b51006 0x11844fe8174824f) (w 0x61c09f820d018a 0x2c450980471006 0x27d409fc1270972 0xf9401d841a83c3)) (q (w 0x1bc03b813d035a 0x31405f820d041e 0x4fc07880ed03c2 0x1f9405881270972) (w 0x2c60238187100e 0x24040ba89e11825 0x11456280ef0042 0x2b43b181871006))) (q (q (w 0x2fe07b80b10042 0x1f9405f81531811 0x56c48040bf8042 0x2fc4ee8045026a) (w 0x192c056876301de 0x401080b1030e 0x4da062c695017f 0x5c427a80af13be)) (q (w 0x2fc401818702ea 0x27b428c40c5818a 0x1941c140f1808a 0x5dc27a80f1110a) (w 0x3b4077876300ea 0x2c405f8a13018a 0x2c601081871006 0x258205fc4a501e9)))) (q (q (q (w 0x1c5a062c3db0822 0xa5c5bd40f18162 0xdc1fb40f5845a 0x1894439862a824f) (w 0xe0427785dc827b 0xd413e413f85aa 0xcac078403584fe 0x1e8c46683af0e72)) (q (w 0x54e247827281e3 0x1bca0d6c3551a7d 0x8ec3c541e1996a 0x10460c68ce687b7) (w 0x1e8a20dc9930c89 0x8ec49344a5924a 0x21ce5738b7e8c97 0x23362ab8d050b79))) (q (q (w 0x258628d898b0c39 0xc8c3cb880317c6 0x1e5e15283b50fca 0x129601084a50fa2) (w 0x290a3cbc7970041 0x102409349dd8402 0x76c04382810aa2 0x5741c041278aca)) (q (w 0x1d8c5da888505a6 0x1e2c1168239024e 0x129414280210fca 0x18443cb889d0fa2) (w 0x15f42c980ce85a7 0x202428f878b042e 0x1e5c3e8889d05a6 0x1f9430884a5050a)))))) (q (q (q (q (q (w 0x192c405880d100e 0xb842dc42d38042 0x8b42be8593159e 0x2afc31642e1842e) (w 0x2dea252c7170813 0xb8601087e505c2 0xcac2d385b30949 0xebc3018acf0646)) (q (w 0x147c17082851a72 0x201c3d187e51012 0xb8605b87d11016 0xd64205849d09b9) (w 0x1d8c301862713b6 0x15844c8854d17fa 0xb4c40782e117aa 0x8440687e50c96))) (q (q (w 0x15843f2891c85a7 0x28b450142e1901e 0x102e40787e50c46 0xb842058abd14a1) (w 0x203c2b082d30fca 0x1f4444e83ae85c3 0xa1424ec2a50817 0xa9449287d0894b)) (q (w 0x227430c454d850a 0xc8c30c45518c22 0x1f9446685511172 0xb8462a87a30a9a) (w 0x88c5c542e185a6 0x88e152823b045a 0x2e2c1dd80b51245 0x6cc6538b950b7a)))) (q (q (q (w 0xa9401a885904fe 0xeec51982228777 0x1542111c021054a 0x8ec1168b8b0aae) (w 0xf6c5c5454d8042 0x153401a88590366 0x22743e880210fca 0x88c3e887930c22)) (q (w 0x88e17082d30f46 0x264c2d98b2d0c59 0x1f9421f858d173e 0xf6e69c8285100e) (w 0x172436483071a55 0xebc1d683291416 0x1d84402880b0a3e 0x8ec1ed43079012))) (q (q (w 0xc1e4078285060e 0x2042c884611091 0x216413f8bd90b7a 0x2bbc0d54623806a) (w 0xac0e38597058a 0xba42a2857d0b92 0x5ec2ab87630a86 0x202c5c58bd90a3e)) (q (w 0x188c10b823b045a 0x1d8440287d1060e 0x8440687a30fc6 0xb8440482d31022) (w 0x20d2015c223101e 0xeec1528807045a 0x88c407802b060f 0xae17082d30042))))) (q (q (q (q (w 0x1aa2111c3070041 0x165c2ca865b07d6 0x150c2a2857d038e 0x202c5c5851f0aae) (w 0x188c10b823b045a 0x1f8c3b088050042 0x179c2f488090f46 0xc1e40885e1101e)) (q (w 0x147c1d686330af9 0x202410b823b1016 0x15ec02d857c8777 0xebc1d683290c66) (w 0xeec1ed880b0a3e 0x88c3e88307050a 0xac2f085e9101e 0xb4c40882e11012))) (q (q (w 0x841b587a3100a 0x2dea015c265101a 0x264c62687e5094a 0x8ec29589b9173e) (w 0xae010802b0a5a 0x1674010841b14e5 0xadc3ae405b8a5a 0x227450e8bbf07e2)) (q (w 0x201c3f287630c06 0x191432484a30fa2 0x211c4bb42238b3a 0x6d42ce864916fe) (w 0x14b4295856510f2 0xac11188070fca 0x14b4010805b046a 0x5b4000818e80b7)))) (q (q (q (w 0xed417e82b50702 0x191443983b716fe 0x167402d80b70c92 0x16e296802b0042) (w 0x5b638b8be51449 0x28144078c550002 0x16c295802b0f46 0x203c62a85c885a7)) (q (w 0xdfc4c98c4d0572 0x1474406858512ae 0x8402d852d0a56 0x1ce4594816c85c3) (w 0x5b6308880309fe 0xe0417ec14104b1 0x200c0b68518860f 0x5b6230881118aa))) (q (q (w 0x2944302800109b9 0x158420c835717a2 0xb84169816d101e 0x14ac01587a30372) (w 0x26143b1416d80b6 0x5b453982350b0a 0x5b6010852d0a56 0x2942169c15b09e5)) (q (w 0x1bca170cc4d15d6 0xf6e05883bb8ab6 0xac3c4861b17c6 0x5b43e887a3065a) (w 0xbb439c805b18aa 0x5b43e888111006 0x82176c05b18aa 0x23fc055441994e6))))))) (q (q (q (q (q (q (w 0x14b420c82350b0a 0xb84010802b02da 0x14ac02d82ed101e 0x2ac2c28a728833) (w 0x14b429584190722 0x1066176880f0042 0x2ac181858512ad 0x14b429587e50ac2)) (q (w 0x6d415b805b0042 0x5b401584190372 0x1e243d186f31996 0x106e0b687d10056) (w 0x2042176c2ed101d 0x5b43e8805b01e2 0x34c4401416d8836 0x16f4181846105fe))) (q (q (w 0xbb42b0816d050a 0x14ac02d84190372 0x282c1d5405b8fca 0x2c438b832b099e) (w 0x201427d84ff0e72 0x5b63d187e30ec2 0x2c439c8b0315bd 0x22745f28cfd0756)) (q (w 0x5b4408894d101e 0x1d84402828b050e 0x1f941f887890fc6 0xe9427a8803100e) (w 0x20444a6880e82db 0x1e8c0b680f1124a 0x13d440387e507e2 0x1184401851b0a32)))) (q (q (q (w 0x22045f2416d8056 0xbb61da80b70726 0x13fc39c815b1475 0x1f4415a82ed1022) (w 0x146428d84f502da 0x5b623080211006 0x56c1c08ae109e5 0x146427a84ff0e72)) (q (w 0x204423088031742 0x1bcc045845b083a 0x16d452a430388c2 0xc0c40182ed0a32) (w 0x250c40442ed88c2 0x14cc5ee801e8607 0x1aa43e88661051a 0x123421783fb05da))) (q (q (w 0x117440185190a36 0x5b4379808b08b6 0x1e8c3f188050042 0x7e230802b0f12) (w 0x9c4111808b1ab9 0x85c11a8285041e 0x84493805510f2 0x5b6015878900b6)) (q (w 0xad4138c48f04e1 0x343c40742ed850a 0x1d8c1da832306ae 0x16f41abc55713fe) (w 0x31542a843a585da 0x1c5c022803e87f7 0xc34189832b01ee 0x14bc06482c5110a))))) (q (q (q (q (w 0x22c14582870de6 0x15140408091012e 0xfd40f682e904de 0x15ac3b181cb122e) (w 0x203c2b688c30ac2 0x20343d1855707f6 0xfe3e8802b0f12 0xa14022c0f104e1)) (q (w 0xe943e8803f0b7a 0x8410b823f046a 0xac3c4816d1022 0x1143c44091803e) (w 0x109c01f40458056 0x204402282850b7a 0x16445b5801f02da 0xfe3e8805b0122))) (q (q (w 0x18fc2e183a70619 0x116c35384330c72 0x782022c26715f6 0xfac022809781e2) (w 0xba42a38545090a 0x15ac3b181cb07ca 0xfec407856d1186 0x1f943b088050aae)) (q (w 0x203440387a30fc6 0x1f44408802b0f12 0x9e0458026808b 0x16f414280f10de6) (w 0x1f4401f80450193 0x20443f18761100a 0x7c015878902da 0x164420e843f16d6)))) (q (q (q (w 0x16c048858d0b26 0x1162d98356807f 0xf9c1398b650605 0x29d424741ed88be) (w 0x1142de828503da 0x16442c6841d007e 0x1e8c0b6809116d6 0xac3c4801f00b6)) (q (w 0x24340698258807f 0x86c65582c5101e 0x2d940e181c91012 0x1d8c04582e904e6) (w 0xad415882ed0de6 0x1f8c40282850556 0x1e2402d880d0f46 0x2adc02240918056))) (q (q (w 0x204404885bd0b76 0x8401f880b003e 0x8442028366808b 0x16f41da888112ae) (w 0xe0a048c393016e 0xbb410b816d85fa 0x840228091056a 0xac3c4803f003e)) (q (w 0x11242d98408808b 0x2464de8603159e 0x70440488c30a9d 0x1bcc045827316ca) (w 0xcac38b80910722 0x24941d7880f0646 0x22e40387e5050a 0x21c2b1846b0ec5)))))) (q (q (q (q (q (w 0x155c2d480d11012 0x1f9404585bd0b76 0x7c02d880d0f46 0xac3c4803f1016) (w 0x203a02dc0450fa2 0x155c1fd80d11186 0xac3c4880d0f46 0x1f4402d88110192)) (q (w 0x201401f880b008a 0xac3c487e30ec2 0x2f9428d401f803e 0x16f4230802b9006) (w 0xed4108835b016e 0x23ca01fc7630562 0x1f944c88b510002 0x176a022c0b70042))) (q (q (w 0xe04323805b89d6 0xfc16a808b8bfa 0xfe010801f008a 0x6d416a805b0ee1) (w 0x11a409b802a808b 0x200c05f819111de 0xb4379850b1142 0x22145dc8cf3013a)) (q (w 0x1d8c69c8b7b0472 0x1f9432380e3008a 0x644062402b900e 0x10342794045882a) (w 0x5740b7804480b7 0x10a45f2805b02b6 0x15bc2de83f10c36 0x201c2d3864107ca)))) (q (q (q (w 0x8e42fd85df101e 0x17f469c8b7b0476 0x1d8c69c80cf0fca 0x1f9444e802b0bfa) (w 0xfc010801f100e 0x25bc423891a8057 0x1dc427589ea808b 0x17d451180450ec6)) (q (w 0x7c40387e50056 0xfc41dd402b8042 0x16e40387e5143a 0x1bcc14283f10b79) (w 0xf942b7855b075e 0x227402d85a70123 0x1f942fa85fb101e 0x1f4400f88070f46))) (q (q (w 0x3160158789007e 0x112440387e50121 0x2463c486450c8e 0xa14186808712d1) (w 0xae428c892508c2 0x24424b88030bb6 0x21e3c4864709ea 0x201c3f28045101d)) (q (w 0x1141968086808b 0x1f443d1801f0c8e 0xac3b180c5007e 0xb541118696808b) (w 0x8400f8045036a 0x16a015c02b007e 0x17ec3c4880f113a 0x16a40fc899113e6))))) (q (q (q (q (w 0x7c3d187e50056 0xae01f87d10042 0xfe3e8856d1a51 0x200a022c9811021) (w 0x227431484b91386 0x202dc02b1022 0x843f281ad1322 0xd9c5628900810f)) (q (w 0x841da80871126 0x1f440158044810f 0x1141ed8738808b 0xc3a022c7d10f46) (w 0x2bec0bf81830126 0x2014449855902d2 0x20443d187e30ec2 0x22743e8880f0056))) (q (q (w 0x11644e880f008a 0x4fc2a58a090501 0x8ec3b181410b32 0x2144c88b7b0ee2) (w 0x201c3f28087008a 0x21e010802b003e 0x1bcc4d784210205 0x221432a857f013a)) (q (w 0xfc071839d0c66 0x1f4440585df0bd6 0x8ec5ff82170a9a 0x20145bd88b90472) (w 0x1e8c3f187e50ec2 0x840158811003e 0x21c10881f3101e 0x155c3c8801e807f)))) (q (q (q (w 0xfc3c487a30396 0x1f442b28809101e 0xfe0438211076a 0x16841d9844704c5) (w 0x17dc3b183e5046a 0x21e40387e50bf2 0x2c7c048c51d0a89 0x155c010801f010e)) (q (w 0x1e8c0e5856b0ada 0x5da043c03f1186 0x2a9403c81790256 0x1ce41f2871702b6) (w 0x1f4402d84950656 0xc341918b510c52 0x1f942ec85d70572 0x1d8c2b588070f46))) (q (q (w 0x15b400f80211646 0xa341fc86f280b7 0x1d8c3d180970fca 0x230c01588110ada) (w 0x18842fb8b510fa2 0x1b74591876300b6 0x7c3d181cb010e 0x230c2b0856d0042)) (q (w 0x1b74591405b807e 0x2144c88c7d0ec6 0xfc2b6856100b6 0xfe010801f0fca) (w 0x2c8c1bf823b0db9 0x2c8a02dcd3905aa 0xe440f040878122 0x16c3c481cb010e))))))))) (q (q (q (q (q (q (q (q (w 0x7c3d185611186 0xfc14285570042 0x2024293813e80b7 0xdfc34b821710ae) (w 0x114155876305aa 0x8400f87a304ca 0x16c01f820f050a 0x11424e8084808b)) (q (w 0xfe01f828500b6 0x1dc420584ef13d5 0xa941508285100e 0x116010801f1a72) (w 0x145c28d846d19ed 0x18ac40181ab0972 0xc8c1948325073a 0xebc1d686f3101e))) (q (q (w 0x1d8440280f1124a 0xa1401f87a30fc6 0x1d8a02dc02b1022 0x1f4415882ab18ce) (w 0x114010801f00b6 0x2024293803c80b7 0x16c022803f003e 0xdfc10b8856807b)) (q (w 0x149c0734087850a 0xfc00f8809007a 0x21c010403d80b6 0x1143c487a3007a) (w 0xb5434181e080b7 0x1143c4803d00b6 0x7c40387a3050a 0x25c408403d8042)))) (q (q (q (w 0x1ce2022c7a30056 0x12e4058805b9386 0xcac31588030e2e 0x21ac186880f0646) (w 0x72c01f802b1022 0x11414686f30f46 0x1cc44940458572 0xc341898323010f)) (q (w 0x27a41da40918f46 0xf415c80450fa2 0x50a022c7a30396 0xa340a940938162) (w 0x1e8c0e580930de6 0xc8c458889c8127 0x24c39c84ff1302 0xfc01588110fa2))) (q (q (w 0x25e1848b628127 0x50c0d6818d1189 0x24404b8311010e 0x24c18387a30396) (w 0x11602288030042 0x16e4010825b02d9 0x21e051803d007e 0x21c5c585271a09)) (q (w 0x11440485bd0fca 0x7c015803f007a 0x107423f82d2810f 0x13d427f857b0e72) (w 0x268428e880b0a32 0x166c1f88d051006 0x164c23080870de6 0x11440485b90b7a))))) (q (q (q (q (w 0x204400f88070fca 0xf401f80210056 0x31f42808b7a803f 0xf43f2802b007e) (w 0x7e010801f0f12 0x1aa2010c3551171 0x2412015c4bb0982 0x7fc00e824f05e6)) (q (w 0x47c1d780cb023a 0xe3431f401d8306 0xfe28f89f0807b 0x11620380f50c0d) (w 0xdfa00ec01d0755 0xcb43da4087845a 0xa8459240918f92 0x4c11c8b7a8127))) (q (q (w 0x6d40eb8044812f 0x6400b80f51852 0x19da022c6f9012e 0xa5c35640978686) (w 0x310c02240b197ea 0x4b414e834911ca 0x62022c0970162 0x19d2062cbf70c86)) (q (w 0x2a9c38040c983ae 0x147c1d7833d0b92 0x1b7c46386fd0df6 0x3442d803b0f6e) (w 0xa1410780c90032 0xae416b86ff018a 0x1bb418d8a9f063e 0x9540fa40c583ae)))) (q (q (q (w 0x17241d584210cae 0x60c2c080f90afa 0xae437f86fb0a3e 0x2ee419089630a2a) (w 0x1bbc37186f70036 0x1c0436f86ed0df2 0x1a02064c6fd0102 0x8ec06480190cce)) (q (w 0x83433782170472 0xc8c1a78b9506a2 0x6d437c8045018a 0x11f200cc1d703e6) (w 0x11625a84b7090e 0xf431d84930bdd 0x193c0c040c5871a 0x42419283290712))) (q (q (w 0x3260c183af075a 0x40c1bb83870ca9 0x15044d240cb82fa 0x66c065817f061e) (w 0xca404780950197 0xeb41d780c90712 0x3460c38bcc8193 0x38e02a820f10f1)) (q (w 0x4e2073c1130439 0x52a059c13b0166 0xa6c39b40f1908e 0xb34352827d0207) (w 0x3dc5b188d68213 0x83c645411d85ae 0xa0436c804f0a3e 0x1ae408e8bb10506)))))) (q (q (q (q (q (w 0xc5c16682b911aa 0xb6435d81a50632 0xb5c0d183cb0db6 0x26bc00c411d8d2a) (w 0x190c3dd804f0cda 0x47462180f7059a 0x1c6200cc31711d6 0xb2a08ec8031622)) (q (w 0x205a00cc0f70032 0x131436f411f91b2 0x4de32c802a8257 0x86409cc2390211) (w 0xc5c00c831911d6 0xc7c17081ee8033 0xd442b68c948287 0x30f450d87d68297))) (q (q (w 0x1cdc11980f282a7 0x50c191834d02a6 0xb6400c80070296 0x11cc36a4143859a) (w 0x13720a9c3dd07c2 0x183446d8629026a 0x16ec00c81911742 0x325449f804d0ad6)) (q (w 0xc545a88b830536 0x54c09c86cd02ae 0x52c0a182390d42 0x6416682d705b2) (w 0x1cda026c013000e 0x4d616682d90296 0x4e64758353180d 0x13c1548b01031d)))) (q (q (q (w 0x6cc16683b5076e 0x50e05880010376 0x2f9413685711039 0x50c19180850002) (w 0x50e05882d918b2 0x50e0a182d90725 0xb3444a893d0e6d 0x9b4510414b8286)) (q (w 0xed449e82a51472 0x16320a9c143059a 0x241c64e41578476 0xd2451c8c5318d6) (w 0xb640a983230696 0x54e0a58143059a 0x18441a68b490269 0x4d60a1814b02a6))) (q (q (w 0x25e04b81d70029 0x8fc20789590361 0x540f788e9058e 0xd343088b49012e) (w 0x50c0ef83268287 0x22bc04b831d140e 0x4d45ed86111692 0x9b446b4143869a)) (q (w 0xc74459840f0ece 0x22bc04b8135140e 0xed204bc1350636 0x2054136878f04ee) (w 0x30f204bc135012e 0x9b461d814b854a 0x54e04b81bb102a 0xd241a180b11515))))) (q (q (q (q (w 0x28e41368c3a8163 0x7120b4c3490686 0x25c09a83490686 0x152c31e896282db) (w 0x178430c416f983e 0x104c2ab816f1036 0x9b40b6881f0b72 0x95c12d81410646)) (q (w 0x50c058816906fe 0x4d41a181530702 0x20720b4c0970692 0x2140a1816904da) (w 0x4d404b81530162 0x2c657388b8812f 0x2a7209acbf50029 0xd2c5f281350646))) (q (q (w 0x187c32280b1026a 0x13942eb40b1912a 0x50e1528b78826b 0x50c0a9c3431171) (w 0x16a4058861f0a76 0x16a406740b18162 0x2c441687fd052e 0x187c0a98c52819f)) (q (w 0x1c92058c0b1019e 0x174a067c80f0956 0x1c0415180cf031a 0x314a067c4ff15e6) (w 0x50e2508be91136 0x6243808be51751 0x33c3a381430316 0x2c404b87c9108a)))) (q (q (q (w 0x9ec6758406819f 0x50e14e81d70692 0x17a0b4c2d11231 0x8c4433405f852e) (w 0x9fc12d8c4082db 0x6ec0dc816f9366 0x2f1c2094177852e 0x6ae33480ce8323)) (q (w 0x2f94379834b00e5 0x6ac28c851708d2 0x21b463a84f28357 0xb6c19085db01b6) (w 0x27bc46341ad8902 0x23542038323006e 0x6b444741c383ca 0x13d40e181af013e))) (q (q (w 0x8c446a840717ee 0x7944d9829704fa 0xd2c5f281b90376 0x79446a8297080e) (w 0x6b436186dc835b 0x70e05880cf0356 0x307c038849b0905 0xed41dc8315031e)) (q (w 0x2fdc484806709e6 0xa5c0dc8013001e 0x17e058805f09ea 0x17c04f81e30321) (w 0x6b40e182970286 0x25c05880cf0356 0x1c614b8aaa80bf 0x6ec0dc805f02dd))))))) (q (q (q (q (q (q (w 0x1c1202fc071052e 0x7342e884ff1622 0x2fd41a5805f00f6 0x1c404b80b10356) (w 0x17c040816e80bf 0xa5c0dd81b900e2 0x1ee0408b5880bf 0x3fc39d8a530e31)) (q (w 0x25c3de818316b2 0x5dc040805f1006 0x4e400a405f80e2 0x1c60a9805f069a) (w 0x52c00a83b116f1 0x17c04b80b10286 0x1c202fcd3d02a6 0x47202fc05f0c3e))) (q (q (w 0x17c04280990002 0x17e02f808504da 0x283462684d706c5 0x6cc0dc83f90bee) (w 0x25e04486e880e3 0x2c610389010cfd 0x2e5a067c3470615 0x7945c6800716a6)) (q (w 0x127c47784dc823b 0x178a0a1cc4d14a2 0xc7a0a5cb7903ae 0xf344ba41538032) (w 0x103c0b7c1a1034a 0xa84093417790ba 0x6460f383f2824f 0x12c20d5c2a70b79)))) (q (q (q (w 0x23c04a8455052a 0xc6a0d6cadf125a 0x7741a8815382a6 0x71629d84428387) (w 0x175a0e4cc8d0001 0xd141a041cb8bea 0x5de365817683bb 0x26420f0c1b71251)) (q (w 0x30f407841ed92b2 0x7ce5f78abc81e3 0x311a0fac895177d 0x2fbc68240e381c6) (w 0x6fe0df89388433 0x1c210dc53113b9 0x61c097407192b2 0x8761e28294825f))) (q (q (w 0x9fa061c1870185 0x256456142238476 0x30e0ac80c28467 0x2ac4c380711711) (w 0x8d60af838480e3 0xe5c029802304d1 0x28bc4da8cc513ae 0xa146a140238756)) (q (w 0x2642e58084847f 0x225454742558102 0x99e0e285b884b3 0xda2136c1891135) (w 0x17c44f831d0002 0x81610289c884df 0xa0a138ca931701 0x214117c90f045e))))) (q (q (q (q (w 0x24007809e84e7 0x214116828284ef 0x9a2143c0810132 0x1e04393429585d6) (w 0xaa610383b4852f 0x238a048c0910f35 0xa6434442b188c2 0xb1e14f8bb6858b)) (q (w 0x351a166c75d131d 0xb4e0d986dd180a 0x232c398839f0f95 0xb861c6861485af) (w 0x40a175c98d0e4d 0x7142c841038542 0x216c1fe42ed8b16 0x1eaa179c34503ba))) (q (q (w 0x2afc46942fd821a 0xa402f801e8607 0x1eac080871e8053 0xbb2183c9c70966) (w 0x2c7a184c527139e 0x11ea185c5f913aa 0xfb417e430d8aae 0x33ea18bc4b30962)) (q (w 0xc6628b851b08ca 0x18fc57b82530ca9 0x7f61d683ab03fa 0x21720b3c3ff02cd) (w 0x108a121c6cb0486 0x2643ff43278542 0x265437443418102 0x5ca1a1c17f021a)))) (q (q (q (w 0x38617280e101b2 0x2d8c0408bff0109 0x1f140c143498306 0xd360ef81528697) (w 0x1f7a1abc353142d 0x1f7c1c5805f0d3e 0x1d1c3e4814700be 0x1ec44da802886b7)) (q (w 0x1d1c3e4814706b6 0xd9e65084cc86b7 0x8ec1e783cb0b21 0x10b421a857a86ef) (w 0x2ac2228986870b 0xb6c06d889e8713 0xe5e5d687ac8723 0xaa1cec0350001))) (q (q (w 0x25b43ce43a59306 0xe821d8ca2f074f 0xa3401342138426 0xa36271880c804f) (w 0x12c2046c8970119 0x27e440b43a18986 0x31ba1ddc809106e 0x14e418f83210422)) (q (w 0x2ec05c81708643 0x2ee0048c208173 0x5c61d7828504c5 0x78c116829b04f9) (w 0x2ee08980ba84c7 0xf6e1788c6d16ad 0x251208dc11b102d 0xa9411143eb88c2)))))) (q (q (q (q (q (w 0x30f40108b788447 0x1c6464b881c87e7 0xcd432743f58f4a 0x2c5c47a83b687f7) (w 0x199440643b7831a 0xeba202c7230f2a 0x1012145c28b0672 0x130c25a44058002)) (q (w 0x59c1d5440787da 0x59e27f89c31546 0x942204c0fd1aa5 0xeb43ee440b9666) (w 0x103e1ac8d16881b 0x51c1ca828f0809 0xa3e3e388430e8a 0x1014549899516e1))) (q (q (w 0x210c1478147050a 0x1d1403d87c70e8a 0xa94206407b8f8e 0x164c15d428f850a) (w 0x5540ac86ba8577 0x103611d8992872b 0xde220ac5ad0301 0x62c20a4419871a)) (q (w 0x18bc1b583b900f6 0x101420c87dd054a 0x118453f851880f7 0xa3c202405580aa) (w 0x10141538414851f 0x7d653881f4882b 0x23bc06844198ff2 0xf9407680df0dfe)))) (q (q (q (w 0xa3424c893b132a 0x142c1ca864709e6 0x32b42d387f91052 0x107420285a9185e) (w 0x164c2ce883b0afe 0x10541b588cf0832 0x34603d884306f2 0xe4c47a84090e45)) (q (w 0x17c45c87af0646 0x10141bc80d10fba 0x178a03dc07b1086 0xc72068c1b30416) (w 0x1ec3e3428d86a6 0x1c8c1b387ae80f7 0x3dc40680ff021a 0x85c03d822d02fe))) (q (q (w 0x1a6203dc4051052 0xe562028b9f172a 0x6044ca80810d45 0x5ca03dc07b080a) (w 0x2cc05784b9138a 0x1ec0a080f70d16 0x1aec07681871036 0x2be202809d0136)) (q (w 0x101413f80810306 0x210c02a82448167 0x1b4c12980c50186 0xeb404a85410196) (w 0x1fdc3b987c706de 0x1f742028829104e 0x1ec029818711f2 0xcb415c83811036))))) (q (q (q (q (w 0xc4418983250652 0x101414081c10282 0x1f7405981610306 0x15603d818711f2) (w 0x23dc0b980491549 0x1a6407782f300de 0x58402a87af0cda 0x50420287f91052)) (q (w 0x156059818700f6 0x1a6417d8d1305e5 0x10143fc866d063a 0x3043d7406f830e) (w 0x15407b80af00de 0x242a02ac07b0282 0x3dc06087af1942 0x1be37f8055080a))) (q (q (w 0x210a057c34f1215 0x1f1c27a850b05c2 0x3bc480884102ea 0x1b5a059c14106b2) (w 0x1bc0598699040e 0x61c47c87dd00aa 0x1bfc40d807b080a 0x2c4086834a80ab)) (q (w 0x2bc1ca89010f5e 0x51c3e381411052 0xc4a037c07b101a 0xc94057c1c104d2) (w 0xd240118095042a 0x23b43d7810d0306 0x1fdc16380470d76 0x203420288df028a)))) (q (q (q (w 0x51c3e383b70fba 0x2bc140402380f6 0x4340c18081012a 0x1a6417482f30f5e) (w 0x237c406806f0046 0x1d140a381450f8e 0x1fe43fb86ff00aa 0x26ba011c07b080a)) (q (w 0x2034023c0890ed6 0x8c051881b057e 0x5e403682268047 0x59434c874501de) (w 0xa9c14782a10dfe 0x504202851909ea 0x206c011828500f6 0x101415388e080ab))) (q (q (w 0x12d2011c0550046 0x15628d818308aa 0x206c4068bf301fe 0x7f2011c0230e46) (w 0xc641c684c119f6 0x9b43ee832f1086 0x42c4c187230a82 0x1fdc3b9817d01fe)) (q (w 0x51c3a2814f104e 0x8c5be87c7101a 0x206c03d87f9080a 0x115c291858080db) (w 0x1b0435a804507da 0x25441d821715ea 0x1b40c182550682 0x20340a687f70ee6)))))))) (q (q (q (q (q (q (w 0x10140118b7d0f8e 0x8c14d807b0ff2 0x159462f4023880a 0x862036c1270126) (w 0x1b2037c8e30ac2 0xbe444f406d8542 0x28e2b08d3680f7 0x261a057c4a70a51)) (q (w 0x35441d540b38432 0x2e7c5c040c182fe 0x424049829b191a 0x79413e805f0fae) (w 0x58446440938476 0x1f4a062c89f01ee 0x1f7c27984f50cd2 0x32345c68c9b0b12))) (q (q (w 0x37c0f287d10462 0x31411e875901b6 0x1f7a062c05f113e 0x1f442ab8c9b0a22) (w 0x2e5c2a985550e22 0x1c01d80330226 0x227c6468323018a 0x31604981e500be)) (q (w 0x36e15386370dd9 0x2ab43ac8bb900be 0x42602f809303ca 0x81414080811621) (w 0xb3c06e8bf906d2 0x31404981e500be 0x45408440dd8232 0x24c0f280dd155a)))) (q (q (q (w 0x184408c805f0fa2 0x8c4081827c81bb 0xb3c5fc83511702 0x24c06281e50fae) (w 0x42602f80dd0fbe 0x1f7c08488dd05c9 0x24c06281e501ba 0xb3c08140dd80be)) (q (w 0x17c3c180c50fae 0x14742f085c88213 0x11445c687df0fc2 0x42419882e511ba) (w 0x8c06282b903ca 0x24c06e87110176 0x269a049c05f0f06 0x6a413e82f9069e))) (q (q (w 0x1f5c06e87110126 0x17c3c180c503ca 0x2ed41088c328127 0x79402f81a904fa) (w 0x2e0412f88bc81bb 0xb4406e820f009e 0x17c3eb8b930a4e 0x1e0c04980c503ca)) (q (w 0x2b4422e409380be 0x14b4040891307ce 0x30bc02f87830126 0x1e0c04981e504f2) (w 0x36c55640c580be 0x314140890f001e 0x17c3c1809303ca 0x30241b88bb8818b))))) (q (q (q (q (w 0x8b41be8c6f0642 0x7943eb87cf018a 0x1e0c049852d10f6 0x4444a940c580be) (w 0x42602f8245035e 0xec0a2c1e51719 0x14b40628913113e 0xee02f87830126)) (q (w 0x79401d80db04f9 0x40a062c05f0f06 0x31459c889f05f2 0x7943eb803b04fa) (w 0x45201dc05f0f06 0x2fdc14d8011068a 0x17c01987d7013e 0x12f420f86a88067))) (q (q (w 0x18742c08af5098e 0x147400d87d106f6 0x9f406e82171866 0x1ed415c82f90206) (w 0x8440198963113e 0x1f343ab87d70aae 0xec04987db0faa 0x17c3ef878303ca)) (q (w 0x45444f40338646 0xa6c00882d1068a 0xdc04f868717ee 0xec3eb8033118e) (w 0xce02f878303ca 0x32340d482d10205 0xa6c4be8bba806f 0x33c1a883db11c6)))) (q (q (q (w 0x7943eb80370066 0xce02f803b0f06 0x1f4c23484d50a35 0x1c4406787df0dda) (w 0x2e043eb8037068a 0xa0446482570542 0x1e0c01d81e50066 0xa9c3c1403380be)) (q (w 0xda2062c03300be 0x33e02f81091202 0x33c1a381c50155 0x44404983910352) (w 0xec3ac82db113e 0x7943e7827d17ee 0x1e0c01980c50ef2 0x132c54e40cf80be))) (q (q (w 0xd445e587df19da 0x4443e88711019e 0x1d6416d889f01be 0x6a45fb87790646) (w 0x24c01d8033018a 0xce02f878303ca 0x21da01dc0d10b79 0x224a049c38d149a)) (q (w 0x252458640c580be 0x2e3c01140cf8a4e 0x36e0a08a0881a3 0xc8c00f82b90af1) (w 0x36c1c0805f076a 0x22c12c40db8102 0x2254058820706fa 0x22c06d82808117)))))) (q (q (q (q (q (w 0x2c61da80f516f6 0xed431780f51156 0x22c481828081b7 0x18bc45587150202) (w 0x36c3d0801f076a 0x1cda045c14100be 0x3761bf8b95162a 0x37404587430701)) (q (w 0x225431788ab0e2a 0x17c3d083b50646 0x26ec3b8408b81b6 0x22c02f87a10366) (w 0x225402f801f01b6 0x13a42f9408b854a 0x56c5d540db9202 0xa0405a818f04ee))) (q (q (w 0x2de410882070b7a 0xed41dc88ab01b6 0x2254317805f054a 0x8b443740b58116) (w 0x22e02f808b016a 0x22c00080c50596 0xf041e18cc0816b 0x2f629e80bc818b)) (q (w 0x8a06dcb870045 0x21f401140dd8bba 0x894210858081bf 0x5963ba8022822b) (w 0x5ce0e381cf0335 0x60c086868f0f61 0x66e040815d101e 0x26e04e809b0da1)))) (q (q (q (w 0x1c940a08b9d06cd 0x43407f89950f62 0x1c0441689af01ee 0x26e407819b0136) (w 0xac08581050ce5 0x146428b817f08c6 0x66e3ea87cd0eae 0xac1d8809518fd)) (q (w 0x1ed428c851708c6 0x1d5c0cd8141028e 0x2b7a0cdc7d50f9a 0x2540be8c7f147a) (w 0xac5c8885e83fb 0x1e7432c80330d6a 0x7f40bf89b5020a 0x1d5c04c808f012a))) (q (q (w 0x13e43e887d50f9a 0xe9c3da41fd89fa 0x6045ac8a2f0282 0x66c3e885c103fa) (w 0x66e3e987d10e66 0x7f61b08bff0c55 0x2dd444d8bb305e1 0xa8c4e542059366)) (q (w 0x7044438184841f 0x85c13f827d0102 0xa7c14c81be830b 0x35e12e80d68423) (w 0x85601182d91095 0x86653c85ff12fd 0xc9a112c29b18ad 0x22f40114227869e))))) (q (q (q (w 0x956293830a84a7 0x8a12cc2d10045 0x17e4011425f85aa 0x9e62fe802284d3) (w 0x8a147c5db0045 0x21a401142bf8a4e 0xb462e0852c859f 0x8a16ac5d50045)) (q (w 0x17d401142e18b9e 0xba62fd802285cb 0x8a17dc47f0045 0xb64011430b8902) (w 0xc662fb802285b3 0x8a16dc2db0045 0x17042954321914a 0xc9e2e0895e864b))) (q (q (w 0x8a198c9750045 0x2134011434b93ce 0xdfe4fb802286e3 0x8a1c8cab90045) (w 0x2c8c0114395963e 0xec65908022874f 0x8a1dacb190045 0x170409043b798c2)) (w 0xabe15780228243 0x1dcc5c118d5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,8412544060560386654376),(12,1121499123834839191),(14,2028458857761755621914343507148810),(15,1491030),(16,106115020218521),(17,1982578),(19,3689646088054599073809),(20,1523798),(21,123314123386405015691821122),(24,9335174024610325127337),(25,127005874454574),(26,8486322025807343861928),(27,8966158076693439766703),(29,8634013077484957196457),(30,563009333223759931),(31,891353100303295315547496448070),(32,5354774034573095824041765148688390),(34,12470512452018630737938),(35,53332153073681),(37,105565397712943),(38,9298280512273448853643),(39,1026919682966642856),(40,1121530462466408600),(42,53332220239894),(45,702630267856814166),(46,544999333096513592),(47,1581239),(48,66524815892497),(49,7158129430352400441490),(54,129208119845033),(55,136904701657261),(56,5111783787710662724463904775602321),(57,106115221364881),(61,8523229028602338467990),(63,120960373571598),(65,136903157686417),(66,1425454),(67,102816284008621),(69,139101174456495),(70,1139531664017686696),(72,9150449853955188408377),(73,9187451394952520015931),(75,100065222246415),(77,1116995523670302840),(80,8966176092741149466758),(81,9298280538115193307307),(82,1058442131310518414),(85,136905037242544),(86,842269349196734606),(87,74055451198996002899206298),(88,626471109280150005964858581144),(89,1121523866068074672),(90,16980123835),(91,16980582593),(92,7711536246266635911313),(93,8929061901823173140615),(94,134702188298408),(95,995394484165582994),(96,292766415130648598),(97,8412503513868276998283),(98,548911),(99,66496823744058005826723980),(100,30225580753349874091950114),(101,136123914217843328727649065152279419633670),(103,8966176092744169758914),(104,1058472919313989746),(106,12470521474612927840340),(107,544757696995631995089851752600),(109,9298276030114432434290),(110,124258908258418),(111,1139547609016713330),(112,599229476797202399425694245004),(113,9335110972567750869137),(114,136903694672041),(115,824242854582894678),(120,121510599082160),(121,12550750347),(122,873804443132747949),(125,1121523314298642585),(129,1026919683100909743),(131,53199119357155448965939336),(132,41210814433556603670356409465697288326),(135,7158165463548002771082),(138,58830449238027),(141,1035911484024758359),(142,8523413677836462317741),(143,1053968764360220768),(144,139104865329267),(145,12953264273),(146,1139547609419407541),(147,127008761045161),(148,91812375379982),(149,5608458770086332391440),(150,810742502202146832),(151,4462667441652123926058495919726737),(153,136903694557337),(154,134156727894237),(155,16617317561422626556905373725637033990),(156,16711983287),(158,75264192533143952200892568),(159,133605830910133),(161,1121523313157734552),(162,1040455771018879110),(164,1094503917571096749),(165,579424854020289055635369484460),(168,3288653839),(169,1121499123901980838),(171,1062978719843836079),(176,1171478),(178,124259109585010),(179,20771215915279992976898767254022496282),(180,1094475326912929942),(181,1121529912375025817),(182,129206173687981),(183,73449143448125039587704966),(184,8707642418994327593016),(185,2089335797133432116889645822042122),(187,1094477526070386822),(189,517972787932512298),(194,6494042076319836364822),(200,1040455772226838663),(202,80273610948643),(204,1134990677303369817),(205,133603548954688),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,2312442309423725647719788750356546),(212,1040432681274704047),(213,127557308899473),(214,1282428977981055136912677754346740860418539549),(215,873793445264703622),(216,873797843311214726),(223,8412526041763293757582),(225,1121499123834757255),(226,130304208887976),(228,1040432681274720409),(229,1139547611231699154),(230,1134992874514653270),(232,10846928735012546469894),(233,10847144907794660253702),(234,1134992877668802648),(238,100617461899411),(240,1121508470421790873),(244,1040455772226904199),(245,8523413684433464967302),(246,1121523313359052973),(247,1035923583082487942),(248,1035927981128999046),(249,127558852821209),(250,139104060194992),(252,16980541613),(253,76171477247701880575164530),(254,9187451422445478813838),(258,75264044855601973555363982),(263,9187347839653445312657),(264,8412526042863006523534),(265,128102769434758),(266,842273743283347481),(268,623996742166823858302160093365),(269,31738066224962816346259490),(270,2332724718724998253256490438705158),(271,8744810635517526138919),(272,1134990677303287855),(273,1058452027854938254),(274,129204361732262),(275,873798944769253529),(276,2072781),(277,9150404801458388541468),(279,8633913992245639692430),(281,136904701657305),(282,102816284008587),(287,96218407903247),(288,837765199746654346),(289,8966171564952266326188),(290,1053944578930204810),(291,1053944579064422538),(293,544988887131889689),(294,74960116241692341310070841),(296,1058448728716075162),(297,1062978720179241074),(298,1121529913650503861),(300,100617462112370),(303,102816485367922),(305,842273747377692807),(307,1044934081409015976),(308,136905640812658),(309,1094503917570801798),(310,869290946961055897),(311,74961924036126762446684310),(312,58035080944080239098028080),(313,8633913991145658105902),(314,1117012018358452376),(315,9866182799),(316,139104664068210),(317,8929061902373466005673),(323,102815948390415),(324,9298280516121806577809),(325,35737282355225),(326,1121496924475826326),(327,134154512908402),(329,68723436568605),(330,282270278373169389826809610246),(331,1134990677303025711),(340,106114684625063),(343,842274297670066290),(344,136904701222993),(345,16980476107),(349,114360954527853),(351,129208120270962),(354,1058442131310518411),(355,96218610016391),(356,1121498024323154006),(357,1425430),(358,139103993364656),(359,7158178972145177116786),(360,15705333875),(361,70730536107033769406750889),(362,124808731189362),(363,1135009371148263485),(364,102816619585650),(365,100617327632498),(366,9664462870),(367,9003105606937009897652),(368,134705409843314),(369,828762947153240211),(370,139104933027954),(371,70729023424472431063023751),(372,139104664330354),(373,76170001165871622382092353),(374,1058470170803470504),(375,1094503917571096746),(376,1026919682631073959),(377,7158160958848662446218),(381,14295916658),(382,1035927976699158551),(385,75264192587193745604616345),(387,8486322012607365177426),(388,75264598447103409489789108),(389,14161174642),(390,128104312660038),(395,1035927975759634514),(396,136905641074802),(400,9187451427393482580082),(402,15436898419),(403,9298280537014675341427),(407,1139517370165207197),(408,1017928977057505394),(410,35738087759897),(415,14831853585),(416,11812552719),(417,100065222516762),(420,15637749782),(421,1121511768218574962),(422,9187518983037966016681),(427,1121523313090437255),(429,136351925371000),(430,75264044855604722401665196),(434,139101979648157),(435,68915671624572380950765718),(438,16979959965),(440,1058473471284658290),(441,837753100084912186),(442,120959836307539),(443,129205704024239),(447,139104060350578),(450,58830449418317),(452,136904701485232),(455,702645111263797276),(456,1121515066753458290),(457,139104462839981),(458,9187577556224219463794),(459,8634112154473641828406),(460,1121523314097250473),(461,139104060137650),(462,8486322025807008301209),(464,544988887064920134),(465,139103992946861),(466,2028481147634597968372238003585034),(467,1121520564580032626),(472,68311208710241123220471862),(473,9187433426190589100205),(474,102814673166450),(475,76171477238698530483658866),(476,76171477031524700146016371),(477,136354877718608),(478,1121523862846480534),(488,14794739153262386675778),(491,9335174016363987919017),(493,9187519005577685860520),(501,7315726417),(504,1026937277300359313),(505,7121235942205115662489),(506,9150404799261445906470),(507,13423403142),(508,1121512868468334737),(509,16616688747295327807977961454347427846),(510,7158165463545855164550),(513,139104060530914),(515,544992186270933014),(517,581890458266250536892253683846),(518,1103511113872875695),(519,75264192587193745604518041),(520,106114617385105),(521,1117022465396441256),(536,1116992772810481718),(539,563009333223710749),(540,1139517370903404698),(542,97311141584921),(544,463924093771718670),(549,9335079442971776008373),(550,102815948431382),(568,7158165463546593501318),(574,1522279351851835410),(581,12550815766),(584,20771215915288153484462613428554760226),(596,7301964594057559489180127000682568),(597,47832715468825),(615,123314123386405014953541657),(616,16376553667),(623,16644776088),(624,819754099772031030),(642,548886),(646,1139532215182966941),(656,101713214709819),(657,194621209362531),(658,129757875871910),(660,8744747577974642131092),(666,8121000024),(684,68727597441077),(686,1621353597059530792),(687,7158178974346951868550),(697,1117020816129196200),(699,9335147005214604058805),(705,8670987639222433071242),(707,102262702284858),(716,76171477274750966398550184),(725,138546787590233),(727,1135037413930401964),(728,138548129792015),(744,1135009371148746766),(753,8633913992795529773222),(754,1116991675178483801),(760,11677655065),(772,136351924822074),(773,869290946692645017),(775,1135043461982617780),(792,32887555836044991548041888464164121765243184095304),(805,1139539913509134511),(806,14351864145614343323654),(808,14499438098204019736582),(809,136349106503695),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,9298275991628773335127),(818,5838856217),(820,66526963794007),(821,14499591230488700059682),(822,824254950418817166),(823,68915671633582329186009230),(824,14499591248083033849922),(826,102816082608267),(829,6241755206),(831,1026919682631098536),(832,842273746773524627),(833,1026919683100909713),(834,1139547609419391129),(835,100617059377291),(836,1058442681200550027),(838,129207784300683),(840,581900129672843494267743715462),(841,37480390175748646505087004),(845,133605830877331),(846,80273610948675),(847,824194469963718682),(848,96218677125259),(850,100617059385513),(851,14942313105852063088706),(852,15052993570294320398402),(853,139103993299117),(855,3187027),(857,80273610948709),(859,307039356319737415769300418588),(860,1035908187906162790),(862,702641815480746012),(865,1117021915640619181),(871,136904768684089),(872,1116972981198831736),(876,1053922586415644778),(878,15705358563),(882,1121522214183026840),(883,76171514168239666928992430),(900,684627416971264024),(901,133603750527158),(917,8634013077484957196454),(918,85771570872335),(922,1121529913381945525),(923,1026919683100868776),(933,1022423230030520473),(934,56630755123255),(936,819735405792378934),(938,837749804301860922),(940,864771402066083904),(941,127007083323537),(943,106114617417873),(945,98967590600790),(947,80273610948704),(948,16980345037),(951,702645110592208913),(956,1040428282691068039),(958,1135006073687965820),(963,7158178969948368552070),(965,7158178969948300779576),(966,129206576324753),(972,106113409359929),(989,824254950485975175),(1018,15839289450),(1041,1035926881885814886),(1048,136905439584425),(1049,78621994311760),(1059,1026942225639678146),(1063,100617260703894),(1064,129205167079599),(1065,1121502421899927724),(1066,1058448728514674830),(1069,828762948495417479),(1071,12470512452569527910470),(1072,8671005642625155195053),(1073,6752310054181652938822),(1074,15839617219),(1080,129204361732235),(1082,1121515066753458342),(1083,68723839295544),(1085,1044962122311065775),(1087,139103993348298),(1088,9334921798841869369497),(1089,136905573990601),(1090,80273610948694),(1092,1121530462130856089),(1093,86322065752122),(1094,1134987379708313724),(1096,1040432131049119914),(1097,12215058455),(1098,2072805),(1100,170157800778008366903696169689291595825158),(1103,1040432131183337622),(1104,1139536064882999490),(1105,136351656386614),(1107,1116998272918749241),(1108,14315123807345938333762),(1110,1139547611231617208),(1114,16979959963),(1115,1058448728581857446),(1116,12953518255),(1117,8929061901823307538601),(1119,1135044010932404326),(1120,1139547611231748312),(1122,12953428128),(1123,1044962120432017583),(1124,1040432130981970062),(1128,842269348726947979),(1130,15503745190),(1135,842269899086766219),(1137,136904701509805),(1139,1035930179346415643),(1141,16711983288),(1142,842274297670213779),(1143,14564270256),(1144,1121525515335106733),(1145,1116994424628682904),(1149,310374242490502703344517289643383903584392),(1150,9298212957179056849065),(1152,102816753819802),(1159,8633913992245169733770),(1160,842269349196734603),(1161,1040455772025577647),(1162,4612231017210057261081),(1164,824258249557745814),(1167,1269807),(1168,129756063727760),(1170,66524816007216),(1173,96218408665131),(1174,15089828501748160110606),(1175,139104597401820),(1176,1116999922856960055),(1177,96216999378983),(1178,139102986346675),(1179,1139477232688496696),(1184,71032804491454371071328398),(1187,127555094290574),(1188,15772434637),(1189,9187577545770603921478),(1191,7084252354570109820987),(1192,752164366870962263),(1193,1116998273120706712),(1194,9187505471138766872729),(1195,1089973926577488042),(1196,16711999683),(1197,517946396431925270),(1198,1040432130579177622),(1200,792700061380968504),(1202,1094477526070542490),(1203,9335110972568355045570),(1205,9187523493234663153830),(1206,133603213631642),(1208,127558852821192),(1209,5838684185),(1212,562985691509047322),(1213,563016481593032760),(1215,1099011915513651410),(1217,15089828501748159987722),(1219,136904701509808),(1220,106115221397657),(1221,11812020305),(1224,106665178685613),(1225,134702725243050),(1226,213009),(1227,3959660566),(1228,9187352347652193116329),(1229,385050),(1230,139103993348301),(1231,1099011914909311159),(1233,100616656593031),(1236,1121523865061089449),(1237,56630755123222),(1238,247725470584586255),(1239,180241),(1240,15570698321),(1242,5838921754),(1243,48384350666807),(1246,139104932823221),(1247,127008761110697),(1248,6510280777),(1249,68725987016733),(1250,14831853656),(1251,56630755123282),(1254,8670811983992216232071),(1255,1121523315976634537),(1256,9150404794861318774800),(1257,102815948292142),(1258,1121529913046130869),(1259,47832514355250),(1260,62870636662092568835793031),(1261,136905574113496),(1263,14563418204),(1265,70426164699198327459307665),(1266,106114214764697),(1269,1121529911972421813),(1273,139104933011692),(1276,66526963753040),(1277,14026547288),(1282,136905037242576),(1287,2028456387322249135360833805762570),(1288,936815248785547289),(1290,2454458794962264474872131665592386),(1291,1040432681274515591),(1293,11878801464),(1294,129756331253816),(1295,12507189738243388162054),(1297,139104933011676),(1298,544999332492271641),(1299,75264635322574957228515506),(1301,127557307998268),(1303,5838921742),(1304,5838921745),(1306,1139547611231772903),(1307,3691200537),(1308,98967590600800),(1310,53332153016342),(1311,837768498281513018),(1315,3959660561),(1316,56630687957006),(1320,136904701575352),(1323,9597173830),(1326,13282200732404309229640),(1328,1121529913046376658),(1329,1121523865060974745),(1330,1121523315305160857),(1331,127008761258182),(1335,15839338695),(1336,15839338672),(1338,127557309046929),(1346,123615616849935886723506194),(1347,1058466872805515403),(1348,12550815901),(1350,139103993274569),(1353,68723839295536),(1354,1139547609419415733),(1357,1135035764461666505),(1360,1139539913844850889),(1362,1026942224498704541),(1370,63227757641747),(1375,9187505488733100589209),(1379,102816619602074),(1380,116004383023126),(1386,139104530170037),(1388,76473745663678469782438082),(1389,1135035764461740233),(1390,53332153073689),(1394,9335174018565091754189),(1395,139104060121269),(1400,102816082509963),(1401,6510313489),(1402,15089733922307694616582),(1403,68725651284021),(1407,819734303528853558),(1408,12550750365),(1411,941364485729689775),(1413,129205167055002),(1414,73450914551760238665105602),(1415,96218878656654),(1416,5838675982),(1417,96218408689806),(1428,106115020071065),(1431,1117022465396433069),(1432,114912589840528),(1434,8966135548799832473746),(1436,1040432681274695830),(1437,6567734513308464062525),(1438,7158124910807975280774),(1451,136904701657254),(1452,3959660558),(1455,16980541651),(1457,385046),(1462,129207784399021),(1467,7158178970498392998043),(1468,8412526042313250930856),(1469,873801143859667114),(1470,873801143859667117),(1472,864790096045736000),(1474,824256600088977543),(1477,1135035764528513196),(1478,127008760971398),(1480,126456722677824),(1481,1094503917638443174),(1482,101716571013289),(1484,1139547060603052205),(1485,1139539913509036205),(1486,102816082665626),(1488,14295900304),(1489,833266548525547670),(1492,6510280721),(1496,1058470170803527855),(1498,1040455770549117063),(1505,129207784300717),(1507,130303873360038),(1509,1053944579802652841),(1515,75264155684704996470218931),(1519,517972787932479526),(1521,10201538649),(1522,16644243545),(1523,136902150955161),(1525,57181517570086),(1528,1053925882802675799),(1530,106115221545133),(1531,96768768655499),(1534,9335174018562071527510),(1535,128104850071694),(1537,127555698098265),(1547,16980467917),(1548,14564303000),(1554,9187500967539139477657),(1557,1134986279256858705),(1558,702640713217220636),(1563,96768767614991),(1566,1876144),(1567,1135033558256771143),(1573,9187451429043555442842),(1574,136905574113464),(1577,1116991675178483832),(1590,124806650757288),(1591,8412557571359201657000),(1595,9150404784419448447030),(1598,1058452577610760367),(1601,68915671629080378624761991),(1606,1040432681274720431),(1609,56631426211878),(1612,517946396499173398),(1614,810742502202212376),(1615,810744701695393960),(1616,824254950418882710),(1622,70729023428980979902242951),(1623,102264782405655),(1626,463901001410535441),(1634,47832514355238),(1636,35738154885145),(1640,1103488573884522677),(1645,6442901527),(1646,16980541597),(1653,138555110088899),(1655,1067480117562171565),(1659,122408351372412926619615298),(1661,123315045737123898500644930),(1662,8120967241),(1664,6863017558368784269427),(1668,102816485163155),(1677,127008760971407),(1689,15772262570),(1694,12953444512),(1698,139102986281131),(1701,1121529912375124149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a202c99f0045 0x33ac011440993e6 0x10664f58022882b 0x8a20dcb350045) (w 0x288c011441d95b2 0x108e45680228843 0x8a214c5770045 0x28d4011443593aa)) (q (w 0xbbe1778022887f 0x8a16fc2df0045 0x52401140a18142 0x110e4bf80228293) (w 0x9ea1c9c5c10725 0x1a6c011427b8b82 0x111e39a8022888b 0x20c2224c70b0045))) (q (q (w 0x259401144518b82 0x11ae2e088ba88af 0x8a236c5c112ad 0x134401141cb8396) (w 0x11fe460802288f7 0x8a240cd4b0045 0x2e4c011413f827e 0x12364b680228907)) (q (w 0x8a038c0710045 0x5bc0114135826a 0x5de0bb802282df 0x8a247ca610045) (w 0x2b5401143098612 0x90e12180228927 0x8a070c5c101c1 0x170405d4495961a)))) (q (q (q (w 0xde01b80228177 0x8a135c26b0045 0x2c401140cf819e 0x5ae0b580228163) (w 0x8a0b4c1690045 0x864011419b8336 0x8e12a80228433 0x23f212ac9d10dd9)) (q (w 0xb445c644978366 0x6f42254499847a 0x126e28f857c8897 0x6b213ac3d904e9) (w 0x1e7c3a787a719fa 0x7c3d8851b09fa 0x259a0d6c4b90e5e 0x224c4d5449d95ca))) (q (q (w 0x8cc55f84a18f56 0x6b424e82d115ca 0x13d400f87a10f52 0x277c25c851b08c2) (w 0x270c3d241ad8f4a 0x6b43d9872f0972 0x127604b8182835b 0x1eca251c2b9051d)) (q (w 0x1f4a252c79b10ee 0x1f7a253c669124a 0x20ac3bb8701004e 0xa6c04284a70ff6) (w 0x13d414282ad0556 0x16a4182801f14e2 0x172155c1bb1142 0x177c22480b51262))))) (q (q (q (q (w 0x1ff43f4801f03f2 0x16a432483050556 0x35202ec5a90812 0x19c435886c50952) (w 0x171c1c2848707a2 0x146428f851707fe 0x25643fa87e90fe2 0x35630883bf0fd6)) (q (w 0x18ac376832302e1 0x16fc156804f04ba 0x6e428c846108d2 0x5c62b581bb0366) (w 0x16a42df86cf1435 0x32d4042425d8ad6 0x1bd40fa82850536 0x1f4c40b825d07e2))) (q (q (w 0x354450850302e2 0x6ec27a81f90bbe 0x5c602e83930b52 0x16fc38c843d0fa5) (w 0x12e44238abf0a2e 0x22842b5850702e2 0x13d40fc85df01aa 0x1741c981bb0b52)) (q (w 0xa6c000813c82e3 0x5c450280ab108e 0x22842b581b3060a 0x13d40fc85df01aa) (w 0x1741c985a90376 0x1fa2055c5a90c92 0x35627a88a10a32 0x17602e80ab0241)))) (q (q (q (w 0x4ea055ca6f14cd 0x8b401a41218426 0x159c23f413d8366 0x7e62ef84a282e3) (w 0x1bc528820709c1 0x1eca109c44716ae 0x121427b83e51542 0x146c2198461034e)) (q (w 0x1e7c3d3866919fa 0x252400f87a90f42 0x2ac1f2425d857e 0xafc4a4859d06fe) (w 0x1ec4451825c8157 0x1e8415f80cf0426 0x118c0d340cf8f52 0x1ec445189f919fa))) (q (q (w 0x69e00f879f0f4e 0x123c18c851d1295 0x121417d81a709ae 0x25c22e42139126) (w 0x16dc12ec46108de 0x167c28e85430aae 0x12244e342ab9292 0x1ec445181a70cd2)) (q (w 0x14843ce41a7803e 0x1ea455f83030c56 0xf940d3856b0f42 0x1e843d982130556) (w 0x33c3d588930f52 0x2a3444142138f36 0x69c2ce841d05ca 0x1e8406787ab0426)))))) (q (q (q (q (q (w 0x7aa067c7a50f52 0x106c05e80091786 0xf9417d81650886 0xdc410589490ac6) (w 0xfb43d582bf01a2 0x1ea43d080cf07ce 0x1b1c52e4009803e 0x185c2008a14819f)) (q (w 0x145c28d843309ee 0x14fc37387b118ee 0x1e9425c879f0f4e 0x27ea068c2d10c5e) (w 0x7a0b2c7a50972 0x1e720d3c4b90942 0xad41918213875e 0x69c4c38c4d050a))) (q (q (w 0x2afc0b283e5093e 0x11a437487a10f52 0x69e3d284b90a36 0x1e741d6828b0921) (w 0x1d6c53a82850efe 0x1e7c3a787a7130e 0x1ba40d384170942 0x145c0b2846908ca)) (q (w 0x7c3d284b90a36 0x1e843d48abf0e1a 0xc1c23b86b6834f 0xb44119879f0f4e) (w 0x58c25c846512ce 0x2afc21987a5035a 0x1ecc3d487a1003e 0x12e428d8517034e)))) (q (q (q (w 0x29d410941a78f4a 0x157437482010406 0x155c230853f08d2 0x1ec463b86168407) (w 0x1b1c15382030712 0x8a43d98cf701a2 0x1ba428b879f0f4e 0x12e43d2851b08d2)) (q (w 0x33dc63b80ce8407 0x33e3d8879f0f4e 0xf943ad800109bd 0x69c06786b7090a) (w 0x1e7c3d3853f0406 0x6b40b187a90f42 0x11a437485170866 0x27043d284b90a36))) (q (q (w 0x1eca101c7a50972 0x80c2328967019e 0x12e428b851b034e 0x1e943d487a10a7e) (w 0x1d4407b89e28407 0x16f44ec89ab0ae6 0x30c15387ab11de 0x423486e90406)) (q (w 0x12e428d81ad0f52 0x137c00f81650f4a 0x61c57f4165834e 0x146c0d684df02ca) (w 0x5960d387a50972 0x69e0b2800104e9 0x5940d6850f0ed1 0x3441cb42038f66))))) (q (q (q (q (w 0x80c0b2851d1292 0x34431887aa8427 0x84c0d386110f5a 0xf443588cf70d8e) (w 0x13dc3d3851b08ca 0x80c3d284b90a2e 0x3463cf81650856 0x344212859f089d)) (q (w 0x118423486e900ee 0x12e428b851b09ea 0x1de0b287a5035a 0xe22068c2170935) (w 0x5643a841a7854e 0x61c09789d902aa 0x13d423486e9054e 0x12e428d84610a2e))) (q (q (w 0xf6426e8077035a 0x1de3d2816507be 0x25c2097cbff037d 0xb420b2c3dd0a72) (w 0xa0413e8d1b0462 0x6aa0d6c1e516f2 0x6ae2308c2b117e 0x80e03682d1024d)) (q (w 0x84e46a84991679 0xf920b2c53702c9 0x8a626d89590712 0x1bd2019c04b0065) (w 0x5940d6404b8256 0x8ec1688d1a8257 0x8a20d6c27d0502 0x8ce47789871742)))) (q (q (q (w 0x29444ed82ff07b5 0xbaa13ac2a10536 0xcf448a881f13f6 0xbae1a383da8557) (w 0x12e423088e314a2 0xab615681428607 0x5960b2835105d5 0x1f82175c37718f9)) (q (w 0x11ca183c2d7129e 0xf742db8c3d056a 0xad629d853907c2 0x11cc08682a70595) (w 0xf841ee85b7187a 0x6ec3b1853b0a72 0x10143d481b7037a 0x1c721b8c5370a7a))) (q (q (w 0x43b185e50556 0x6ec0de81b71702 0xaae1b88139105a 0xc8c19e810f0e39) (w 0x6f40db8b810fda 0x17944bd43858376 0xae411a83850713 0x208c412851f0b92)) (q (w 0xee4155887b02ae 0x14e429b8139105a 0x6dc3be83710a76 0xe2209cc1bd0376) (w 0xdc40dd81bd036e 0x2e04126877d105a 0x6ec09c81b7037a 0x6dc05c82b682af))))))) (q (q (q (q (q (q (w 0x1cfc583815b0376 0x30f425c81311386 0xc9c37288eb0b6e 0xf741b8813902ae) (w 0x14ec29c83e307c2 0x6ec0db877d102a 0x9c43be40b9837a 0xa140de81bb036e)) (q (w 0x225405c87c1187a 0x16ac42240b9856a 0xc1c16b87b48263 0x55e49585808273) (w 0x1e603c82611241 0x22820dbc0b907c9 0x2e400841bb8172 0x2e05c800a8023))) (q (q (w 0x211a0dec0b912cd 0x2e4552424d8172 0x9c605c8abe84c3 0x31ba155c0b90e6d) (w 0x2e464142b58172 0xb5e05c841c856f 0x19fa071c0b901c5 0x2e40fd43078172)) (q (w 0x5605c801483f7 0x30a1b8c0b90cdd 0x2e434140c38172 0xe2605c8940870b) (w 0xfc21c9c0b912a9 0x2e447d43b98172 0x6fe05c81be87b3 0x13a1aec0b906b9)))) (q (q (q (w 0x2e40a5404f8172 0xbc605c82f08297 0x40a1b3c0b906cd 0x2e424a41038172) (w 0xf7605c840e87b7 0x812108c0b90421 0x2e410c42058172 0xb3605c82cc8433)) (q (w 0x35201bc0b9006d 0x2e405540d58172 0x4be05c812e8157 0x8ca114c0b90451) (w 0x2e413a42338172 0x2e605c830284eb 0x5fc0a781730621 0x205c09e87bd061e))) (q (q (w 0x9243d288130fce 0x28c0b08b0e82e7 0xd7c38c80fd02e6 0x17c3d2832306ba) (w 0x2de45c80b7054a 0x5fc0a38cdd0e75 0x8417f871901fa 0x22e43de8bcb1472)) (q (w 0x17602f87a500ba 0x1de43c3408b8116 0x2404544815d031e 0x2dec51c83f305f2) (w 0x125c69e87e916fa 0x3f645c82a50116 0x840e083f5003d 0x2dc02f8a390bc6))))) (q (q (q (q (w 0x22e4152808b092e 0x28c400f402181fa 0x23cc0c686f50f4a 0x17c05b8d3d0042) (w 0x96c2cc40219172 0x2f2c02e8413006a 0x22e405b82a500be 0x125c2cc405d8042)) (q (w 0x2dec2c980d08117 0x22c44080b103ea 0x8440b805d027a 0x1fa415280b71172) (w 0x11f2010c05f1032 0x12dc24380d3143e 0x14c04a83ed1356 0x5d202ec18302fe))) (q (q (w 0xadc0a9408b82aa 0x9fa058c1b9068e 0xf042c0821714ae 0x21205bc3c70786) (w 0xdbc4eb40d1818a 0x34e1958cc912e6 0xe3f1810d0005 0xf042a48c3708bd)) (q (w 0x15ea07ec3c70786 0xf042a1845907d6 0xe820b0c3c70786 0x31b20b9c3c50782) (w 0x5d60b685910d4a 0x5d418382a11331 0xc3cf83bf02da 0x4332871282eb)))) (q (q (q (w 0x271c3f7418f8f0a 0xf141c880230972 0x7d63f180030f3e 0xa3442d82db0d39) (w 0x131407b871306a6 0x5d421384b10a0a 0x63c1e283c103ea 0x1f8c3f380030f3e)) (q (w 0xa6c0b2803682eb 0x63c0b080b70fde 0x1fcc3f180030f3e 0x5cc3f140b782ea) (w 0x2dc3fd41618fce 0xf1c2e640b782c2 0x1bba05bc0b7078a 0x60c07e8089054e))) (q (q (w 0xae443140fd8fde 0xf0407e80f7016e 0x1fbc001879f078e 0x8fc0c140b781a2) (w 0x2c4c37740d1875e 0x116422f84690102 0x7943f383c30782 0x3143c280030f3e)) (q (w 0x5740cf4003816e 0x78c34683770d22 0x4e41d5819a816f 0x120c011812e818b) (w 0x3f6141828104ae 0x1c620b0c3b90b75 0x70c0054173946e 0x63e30281b682eb)))))) (q (q (q (q (q (w 0xc4c66280530529 0x70e00189b5145e 0x15b415f81f3139d 0x3dc18f889283e7) (w 0x77c4b5855283eb 0x196a11fc56906a2 0x2c40ba42578516 0x86413c84428163)) (q (w 0x86614d886082eb 0x1e743ec810d00b9 0x41a145c0030eae 0x239c0f88187005e) (w 0x1bec5ce8211045e 0x1744d780810282 0x7c086818302fe 0x6cc25c816b0002))) (q (q (w 0x324c3b641078006 0x1e2a0cbc197033a 0x6763d084a5045a 0xecc5e3825d1241) (w 0x151c0e0829b07f2 0x18a431583190aae 0x1eac1f6819d0646 0x12e40cb81070f42)) (q (w 0x8641458001003e 0x72a083c01f0002 0x1b74083842109ca 0x298a083c0010432) (w 0x1740408823025e 0x65c0b5810d145e 0x4cc270412f8006 0x5ac000801f025e)))) (q (q (q (w 0x312083c4b9020e 0xc8c06c858d0a52 0x18ac16781af0462 0x3742b38191017a) (w 0x13b42788319036e 0x1a341e5842509ce 0x10fc15f8309072a 0x46e08d8808818b)) (q (w 0xb6c0db8319051d 0x67c2098a71064a 0x109427681e503c6 0x5b45e182250536) (w 0x168443281b310e2 0x1cec52386f4825f 0xd6c4fc816d8f7a 0xe2c34f41918052))) (q (q (w 0x26d4374805f0dda 0x30b423486eb028e 0x6460b680290322 0x6762d884ff0e59) (w 0x4b414d85a90b75 0x25a10cc1330d0a 0xae44da80f7051a 0xa4c0a3899716b2)) (q (w 0x30b42348c2b0dd6 0x53c1d2851a844b 0x1cf439887290302 0x6742e884ff09f6) (w 0x5b401482250a32 0x10a0cec0030322 0x29c32881ff0cba 0x3340a7810b0152))))) (q (q (q (q (w 0x2244ca89af0876 0x1cc439486e10d6e 0x67431781190e7a 0x146c25d84c10a32) (w 0x10e001802902da 0x23c37186f7026d 0x2d644ca810b020a 0x29e0018147132e)) (q (w 0x1d4c01580891259 0xc05387bf0dd6 0x146c28c804309fa 0x2b92021c16d0052) (w 0x1bc426c82710376 0x10c23084690432 0x6440b68001033a 0x26bc5ac8cae8087))) (q (q (w 0x10c014876f0112 0x1bac25586e0814f 0xa402180a70dbe 0x2a60c6820e814f) (w 0x3361c581470d3d 0xa1410b834116b1 0xe2c0a383ad06f2 0x4de17e801e8233)) (q (w 0xd444d4820b02a5 0x6460018a0e82db 0x67625a84550a35 0x3841ec804904c1) (w 0x1462024c075030e 0x74c23183ed0cf6 0x195c32c867d0056 0x60c0a78095033a)))) (q (q (q (w 0x3860018b6302fe 0xc00241d383ee 0x7de0018658800b 0x1ada0ffc0031305) (w 0xc1e8420f8006 0x89600186a68433 0x1aa212ec0031151 0xc338428b8006)) (q (w 0xa56001864c8527 0x2a1215bc0030ca1 0xc57a43038006 0xc260018cf6860f) (w 0x24b21aec00319f5 0xc267436f8006 0xe5600188988717 0x72065c0030195))) (q (q (w 0xc064401d8006 0xae001802a8193 0xfea013c003004d 0xc0b343a18006) (w 0xe96001849082cf 0x1082001c00300b9 0x7e4187405d938a 0x17c01941f98c36)) (q (w 0xb4e0da82d28067 0x178a06bc1b901ad 0x4643a443b3995a 0x271a1dfc05f0fc2) (w 0x27e423284630d26 0x16ac1df81630a2e 0xdac014881f105e 0xb6c02482aa82c7)))))))) (q (q (q (q (q (q (q (w 0x43c179811101b2 0xa2415380c3111a 0x216c40f88011856 0x83a06cc3530002) (w 0x146c33d84c10976 0x3fc4d5420f8a32 0x3643938199077f 0x20bc08c8749041e)) (q (w 0xa440f805f0fc2 0x284442240d986d6 0x6ac165420f88c2 0x17c3f0820f1356) (w 0xa439380ff0332 0xf061b581990a36 0x444027821304b1 0xd5c59c81a90392))) (q (q (w 0xd4c46481e5047e 0x30fc06c43c38002 0x13411a40d99072 0x216c0a988ed033e) (w 0x20421e2c00106a6 0x22fc46340d981b2 0x36429f80fb07ee 0xd4c42d83c50f96)) (q (w 0x8a206cc0011002 0xc8401184d715b6 0x9240ed82c30efa 0x54406582810626) (w 0x3241918329050a 0x20bc05487e10182 0x23c04087cb0ef6 0x1ecc0868183012a)))) (q (q (q (w 0x6640ce40cb9022 0x207c0c185b10196 0x32e40887b3021a 0xc4c3f0832901c1) (w 0xb0c0a680a913ae 0xc0bf81990e06 0x32c41c89ab135e 0x43440f877b105e)) (q (w 0xb2c3e588110f66 0x32e40887b3021a 0x204404280010441 0x14fc0d58adc833b) (w 0x8a64d588388443 0x43439381990442 0x4cc01a42219022 0x55a190c23b054e))) (q (q (w 0x25410e81c1083e 0x147c5ef8081011e 0xc8441f8183096e 0x2a43a684b9020e) (w 0x20e461f89af0e06 0x43451e877b105e 0x2f41c041578f66 0x2b41c183930c52)) (q (w 0x60c0a080810b62 0x20440868a6502fe 0x207c3d9819d0442 0x12e40d5851a817b) (w 0x8840ab853f017a 0x20443d980cb033a 0x7b40b240bd903e 0x3fc11481e502a6))))) (q (q (q (q (w 0xf043e585f11022 0x2f406c87270332 0x2b7205ec81f1022 0x1f844088727041e) (w 0x264415a40cb80be 0xc8c0b1831d0f96 0x328441c88451002 0x2f40ce881f0196)) (q (w 0x44446f83fc81b3 0x58c06c885b0f96 0x16f42ab861d0646 0x146c2308c2b054e) (w 0x67406588451002 0x20e440f80bd0262 0x1c0c1538bf681b3 0x44408989af111a))) (q (q (w 0x93c10d415781ee 0xeac1d7846505ea 0x58e4fc861b0c3a 0x7940ab8b390646) (w 0x67406580d90a7e 0x20443bd805f0fc2 0x2f40988845103e 0x20443bd81628197)) (q (w 0x211440f87b3065a 0x14fc06580bd0262 0x146c0918c2a81b3 0xccc4b04157903e) (w 0x1f8415281570e4e 0x4c4422881f01b2 0x36606587b3017a 0x3640428001052d)))) (q (q (q (w 0x20e206cc0cb0f66 0x1ecc08680d9080e 0x207c05e88450196 0xa5412e40bd9022) (w 0x1f2c16c826e8197 0x5da06cc1b30372 0x254c3e580d90226 0x1f2c1db86dd00be)) (q (w 0x227c07b80d081b3 0xb6402f87e103ca 0xc8c06c82430dba 0x123206cc7cb076e) (w 0x55e3e58131923e 0xb640ab88510109 0xc7206cc0d90f96 0x55e16c82af02ee))) (q (q (w 0x1df2098c1310109 0x3641a38351010e 0x4c416c836b02ae 0xc3c2e284b2810f) (w 0x3661998101144a 0x2c4a098c4b900a9 0xaf417b4177813a 0xe1c19b85ed01d2)) (q (w 0x19e415b82930cd6 0xafc06d40e983a2 0x67663682ec81b7 0xa20d5c4490341) (w 0x1d541618313021a 0x6841e485550382 0x160c12341d1834a 0x6940e887a11226)))))) (q (q (q (q (q (w 0x7460d083cb0792 0x244c12381490481 0xf240d281d10356 0x23520a4c1a10796) (w 0x244c04280990252 0x68410b81a50792 0xc8c45c89308253 0x22140e08cc512b2)) (q (w 0xf240d281eb0aaa 0x4a609487510342 0x43848b111109 0xeb20d5c0850132) (w 0x126a0b3c39f02ce 0xdf41cd80dd0b26 0xf2c1e6821709e6 0x114c15d857e83a3))) (q (q (w 0x20040e880d508c2 0x1af41e9821702ce 0x1b640d286b3032a 0x22437883770ece) (w 0x68409486b90356 0x130423180ca81ab 0x145c28c81050976 0x222c27984f5110a)) (q (w 0x1acc0ca817f01aa 0x1d9c1b583cb079a 0x68404a808f0eb2 0xc229817a8197) (w 0x13cc27a88850a32 0x1d9c065814102fa 0x85c1e583cd032a 0x1ae40d583770db2)))) (q (q (q (w 0x7c2065c1a10252 0x17c15182810552 0x22437880810196 0x32e0d081290356) (w 0xc15c817d06f5 0x15cc13340d581ba 0x19b41468919009e 0x1e8407b82b90e2a)) (q (w 0x26d40bf837b12e6 0x6ac0d083d3042e 0x14620bdc1290eaa 0x13d401581eb88c6) (w 0x5040be84f31356 0x35455a81f702f6 0xf340d286b3032a 0x23c04a80810796))) (q (q (w 0x85c0d080890de2 0x1ae41f680cb0eaa 0x6843f488850252 0x16ec2d482448197) (w 0x11a4378887f054e 0x6944428a4908c2 0x6ac09486b90796 0x3560d087670196)) (q (w 0xf601e875f0f9d 0x1af203fc4f500fd 0x164c03f8437007a 0x11a437882a70b76) (w 0xf344428a4908c2 0x1ae406a888d0796 0x4a40d587550196 0x1bc201ec1a10ece))))) (q (q (q (q (w 0x118423485bb054e 0xf542d788851492 0xaa03fc3770d72 0x145c231888506de) (w 0x13d428586bd0a32 0x1acc0ca807f03a2 0x1b6411680cb034a 0x6840d5803d06ee)) (q (w 0x6843f481290d72 0x1fe1f6845e807b 0x2ce2065c3510511 0x2e8c18f407b80f6) (w 0x116c217851881ab 0xd441a6412988c6 0xa9c38040318062 0x6560b683d682f7))) (q (q (w 0x68616189ad0191 0x6ae17f82f9051d 0xa04141820d009d 0x7b604a830683a3) (w 0x1602106c0f510a5 0xc9a02bc05700b2 0x1ef2107c6250c0a 0x3063e987a50182)) (q (w 0x85e27a85190e31 0x86e08284ad0605 0xfe40258469042d 0x2f9438b87150c02) (w 0x6642d486490e32 0x81c0e8404b8e32 0xd2404280811806 0x224c0e8cb630306)))) (q (q (q (w 0x180c0258c9d032a 0x1c640cc8be50972 0x1c542b581ba8097 0x66402586470c4a) (w 0x12e25c8be50e32 0x312a026c04d0abd 0x7b40ff41959202 0x24c34f835d029e)) (q (w 0x1c6c02f8711071a 0x74a0f6c7170e0e 0x26d464c8313029a 0x7b438688930586) (w 0x74e38b87070e36 0x7b61a38cd10c51 0x2fc436383ed007d 0x2e43c682250236))) (q (q (w 0x146436f846108c6 0x12ec38d8be315e6 0xdcc0f680e5193a 0x1c5c260804b03a6) (w 0x12e45f287150e32 0x86c2268b00807f 0x13fc1ae85130e0a 0x7b40728c9d007e)) (q (w 0xdcc38a87070e36 0x1c5c260804b03a6 0xfe38c84b917ca 0x2e740ca81d11939) (w 0x26d45b18141010a 0xdcc01f870d1126 0x13045f284b903a6 0xfe02587170e32))))))) (q (q (q (q (q (q (w 0x64410d86af0089 0x13ec1ae851304ba 0x1a7c0a7814d0126 0x12e402f8711071a) (w 0x130425d87070e36 0xfc02587170e32 0xa2a022c70f17ca 0x254183835d03d6)) (q (w 0x114449817f0306 0x12ec383871b0e1e 0x12c38b87190982 0x56c0b3838e808b) (w 0x1c4416c83810282 0x1c64383871b00be 0x12e022803f0096 0x9a427789010c51))) (q (q (w 0xfe436f40b98832 0x224c5f28715135e 0xd8c31483190096 0x12c25c80b9193a) (w 0x3965f2803f008a 0x327407280f50595 0x2e402588930e2a 0x12e45f2803f008a)) (q (w 0x59e230808281cb 0x224c05c81d101c9 0x2f9425c80450096 0x7b400f403f807e) (w 0x10e2022c7e50052 0x1f940cc804b916a 0xa40b680450ec6 0x2f9401f84c5003e)))) (q (q (q (w 0x57c0d740e58972 0x136026838102ba 0x98c1c582570109 0xa428c8af708c6) (w 0x17c3e888050ec2 0x57e12484c5003e 0x2644cd80f90729 0x2c04116808516c6)) (q (w 0x6c0af81cd0a26 0x1d8c072862f009a 0x1d84402804502da 0x134c00f80290fca) (w 0xfc5f284b9098a 0x8446a283408037 0x204092850b1472 0x6a41f6811a808b))) (q (q (w 0x24c14283230cf6 0x11405e8a9310ee 0x21416e81f70516 0x1cec0a7814d012a) (w 0x4640bf818316c6 0x1d945f284b90f7a 0x1f4c25f84c91026 0x200c01f80ff00be)) (q (w 0x7b40258a38808b 0x12e45f287e9008a 0x78c14340938036 0x2d8c02680850306) (w 0x1140f68a390126 0xfc5f284b901fe 0x13600d88030fd2 0xb7439d87990fa5))))) (q (q (q (q (w 0xb0c0a381a1061e 0x1d943de81730306 0x24e40181011026 0x26f454a84e91201) (w 0x2e740ca8a3881cb 0x2d8c0b980850282 0x1343d281010126 0x200c01f8be50972)) (q (w 0x3fc0e8404d8036 0x6c401804d036a 0x6c022404d807e 0x12040c58204808b) (w 0x1cec37a80d30fa6 0x51c0408089010a 0x3fc0b9818316c6 0x112069c7bd1006))) (q (q (w 0x34c3d2839103a2 0x3fc0268be50972 0x11600d8803007e 0x5fc5b1814113a5) (w 0xfc07f8a3901a7 0x11405c801b1006 0x74425c8be5009a 0x12e407f80450172)) (q (w 0x200c026803f17ca 0x24cc0e1401b8036 0x1160a08194807f 0xcf44bd89371021) (w 0x17c40788030fa2 0x2e602a881c809b 0x7405e89370ec9 0x3e629a833d12f6)))) (q (q (q (w 0x14c07c80331721 0x25cc0c184b50172 0x6c026805f01fe 0x36402a87a4809b) (w 0x13400f88930172 0x8dc129404d8036 0x9ac05082f10b4a 0x24da050c0070852)) (q (w 0x1ff405540b9867a 0x36600188368157 0x203c07f87770156 0x178c234817a8157) (w 0x79401b895315ba 0x3fc4d5883700be 0xb2c07cc80f0036 0x13440780ff0156))) (q (q (w 0x7ec12c80da8157 0xafc4df812f006e 0x20dc332808501f2 0x13400d80ab1356) (w 0x6aa055c80f01fe 0x32341b8890109de 0x17c416c809b03ca 0x3fc05589ab106e)) (q (w 0x2ae026801b101e 0x1ce40ad8b3b0755 0x6c05c80bd1386 0xcf4026802905b2) (w 0x2e6055805f0fa2 0x29c2ef850b125d 0xdfc50e83b90c36 0x36e2ba859d0fea)))))) (q (q (q (q (q (w 0x145c30d86350755 0x4061df87d881f3 0x40208dc01b0495 0x2ac05c811b0066) (w 0xe82055c05f0036 0x5fc100824f012a 0x18741d783ab0306 0x7a40db40b9867a)) (q (w 0x11144ce82e90ece 0x1fa415f80a10886 0x85405c87bc8143 0x1d94026801b01fe) (w 0x1f4c40e88031026 0x7e2055c05f0156 0x6c02a40b99592 0x46e449801f0203))) (q (q (w 0xccc05c41258156 0x224c09287a5103a 0x2ac00f804d0036 0x1c640808716809b) (w 0x1e3404640ab809a 0x146c36f84f508c2 0x77c04280270a2e 0x6c383871b1672)) (q (w 0x100a013c31d009a 0x3dc0fa8027064a 0x13438c859d1126 0x9c1918936804f) (w 0x1c4438c87250036 0x1b7a013c0ab009a 0x146c230846901c6 0x6c191831d04b2)))) (q (q (q (w 0x224c07b804d0e32 0xda2071c0270156 0xb640ab884f15ce 0x1c9400d859d01b6) (w 0x224c07b804d0e22 0x9e07180270156 0x185c1d285571455 0x145c28d846108ca)) (q (w 0x17844bd80db8676 0x1c94383871b0036 0x40602680e38e32 0x77c22184ed05d9) (w 0x2fac38f4125857e 0x36c2ef8613024a 0x7d418e81c104b2 0x1c1c38d801b0646))) (q (q (w 0x40438c87170e4a 0x13407b8893017a 0x2ac01380bd01f2 0x1c44392801b0e32) (w 0x224c02a4027809a 0x1c5c38c805f0157 0x9e013801b009a 0x16f42d4820b0119)) (q (w 0x1b7c49a83850b76 0x11a427a831f063a 0x3dc449832308c2 0x15449b851b0a2e) (w 0x1c6438b87250036 0x38c39340f9809a 0x38e026871101f2 0x64429180570301))))) (q (q (q (q (w 0x217c08283ed08aa 0x86435f86b100aa 0x118c23284f70612 0x1c6c00d851b0a2e) (w 0x38c39087170e0e 0x9c02680f90e4e 0x15e0a88cc4804f 0x9e02680270e31)) (q (w 0x6c44980550e31 0x134013805f0e2e 0x34c27a8bfc804f 0x9c00d80310a2e) (w 0xc64018029003e 0x192c0de816d03dd 0x11545ef404d982e 0x134405851b0306))) (q (q (w 0xb2405881530382 0x7c013801b0096 0x202440187e50052 0x1bca018c031064a) (w 0xad45d484610106 0x12c164831d0a36 0xa400f80270036 0xc407b88030fca)) (q (w 0x71402785ba8063 0x32c0ad8b01158e 0x146c379873908c2 0x20444018ba91386) (w 0x7c01487e50062 0x102018c0270036 0x198c32e833901d6 0x26bc1f48119066a)))) (q (q (q (w 0x1ef400282b7003a 0x1543b288130fa6 0x14c259847908ee 0x12d40bf8183004a) (w 0x1600d803101fe 0x205c05882d10289 0x2144d580d31616 0x60c02a81410132)) (q (w 0x9c00d800502fe 0x72002c03101fe 0x204c3e987a50656 0x60c02a80530eca) (w 0xc407f800502fe 0x13bc24640058036 0xa416c802701be 0x56c02d401d803e))) (q (q (w 0x200c00e80870702 0x7c01482d90036 0x964513401d800a 0x59400a8269086a) (w 0xbec20b81b68063 0xd2c1a38c190c4e 0x208c3f8839104d2 0x6da018c0270062)) (q (w 0x93406b404197ae 0x294405381931742 0x9c15688e30286 0x9c1588adc8097) (w 0x1484025404d803a 0x2f402687e90f7a 0x6c4d580308097 0x15440b403181fe))))))))) (q (q (q (q (q (q (q (q (w 0xc411f804d9356 0x7407f80270036 0xc541394031800a 0x37c04c80a100a2) (w 0x11d402a82e50842 0x20401984b30096 0x9c00d8183009a 0xc4002801d01fe)) (q (w 0xc416c848a8063 0xc600e80ff000a 0x1f4c3d2832b0181 0x28e2025c0ff00aa) (w 0x12cc23a80550832 0x146013801b009f 0x154c3d281c10385 0x12d41f38055004a))) (q (q (w 0x6c0c1804d0ad2 0x3fc0028051004e 0x74018804b06d6 0x3fc06940058036) (w 0x74018804b000a 0x75c00a40058036 0x104062401d82a6 0x13b41ed848f01ba)) (q (w 0xafc17683cb084a 0xc341de402583e6 0x9c00d805c8063 0x217c357825c8083) (w 0x146c33d84f708ca 0x17c08d404b8a2e 0xb74151820c80a3 0x1e943f480850126)))) (q (q (q (w 0x224c013805116c6 0x1202dc00500be 0x8c178405180a2 0x841cc80fd014a) (w 0x20404480850dea 0x26dc0c18b6307ce 0x9c00d80510f4a 0x1402f8893003e)) (q (w 0x6c026402380b6 0x8c02f8893003e 0xef44494005800a 0x158402a802701ee) (w 0x1438b80270036 0x32744fd88e28047 0x14013801b047e 0x1438b801b0156))) (q (q (w 0x8e00287190046 0x23c0c0805900fd 0x19ec23289c7043a 0x26ac28b851b0216) (w 0x8c38f802787da 0x1c5c383871b0036 0x1c9a028c0050e32 0x1c6c00d80410096)) (q (w 0x1c7c1f680510e32 0x1600287170046 0xc8c46888ed07f9 0x140c180d10102) (w 0xc6c33a855e8037 0xa141d78323142e 0x1f943e881e5035a 0x8e002801f0052))))) (q (q (q (q (w 0x285c59c81110425 0x34404083231192 0x1060f280050306 0x1ec44f81030255) (w 0xcc02080f712ba 0x67a020c0050002 0x2c4c0df81e71a12 0x2e7432987fd0406)) (q (w 0x182457881410102 0x20ac3bb87df0342 0x504517810d0986 0x8c02088a3136a) (w 0xeba028c0050002 0x28bc45387d300ae 0x104451805100af 0x14600280010046))) (q (q (w 0x16ec2d4844b09c1 0x1ba405e82a70eb6 0x33f41018469019e 0x118427a87b10f42) (w 0x15428d8517021a 0x10429f80050002 0x15e02b87a480b3 0x8c028804100b2)) (q (w 0x2ca011c0050002 0xb44028c56104ea 0x6545ce81be80b3 0x1444788c2480b7) (w 0x14532827514a2 0x8c00084b900b2 0x9c402d4051800a 0xe6410e87bd0856)))) (q (q (q (w 0xf9c1f783e90342 0x1d9440987e90f4a 0x50404080530fa6 0x60c02a84b50966) (w 0x8c002800102fe 0x14e0288041003e 0x146c2b082751361 0x14c08680770f4a)) (q (w 0x7c01180050002 0xd9a011c0510082 0x106002802901ce 0x14680834f147d) (w 0x106020801e80a3 0x14651f81d700a1 0xd9c3dd809f10a9 0xbcc028823b016e))) (q (q (w 0x1baa028c68d000a 0x2c2a029c79b1462 0x14c02ccbb109e2 0xddc3dc4053864a) (w 0x1a34020805300a2 0x4446504051864a 0x141798b3d0712 0xf2c01e859080a7)) (q (w 0x27c0298017802e 0x14e34680050176 0x17645187a7004d 0x65c0c18a2f05fa) (w 0x194c261804c80f7 0x20e1a1807b02fa 0x104028836b00a6 0x8c192868d0d86)))))) (q (q (q (q (q (w 0x1ef2028c0050002 0x216002800100b2 0x2141b5805300ad 0x200c19280050002) (w 0x9a028c02300a2 0x1f242c387bf0ea6 0x1b0c02087c3010b 0x1400083250d1a)) (q (w 0x23e15382ea810f 0x327a043c0870f79 0x24e00282f3044e 0x1a3400280bb002e) (w 0x286086895a8133 0x704050805d0f55 0x1ec0408b13032e 0x17601180050002))) (q (q (w 0x264043868d0082 0x14415386c3011e 0x140008023064a 0x104047809900ae) (w 0xc9434682a70d86 0x14400280010046 0x13c44e6840a80a3 0x2db45d880b706ce)) (q (w 0x264346800506ee 0x63a03dc2a71786 0x21e1ee86290ad6 0x7841388a3f06b2) (w 0x162047c0050f72 0x1ec0294099864a 0x1eac51886fa80a7 0x1ba404b844080f7)))) (q (q (q (w 0x71c37b80e0814b 0x29408680a1135e 0xd0c0a6819700f6 0x28ba055c08f0143) (w 0x20843d582fd0342 0x21a058c1970fb2 0x9c41ce8c9f0726 0x21e002800103c2)) (q (w 0x1e92006c00d002d 0x1f4c3b288130192 0x21c14282a70156 0x10404c808f00a6) (w 0x340288bc31292 0xc9400280010d1a 0x11ac62940178046 0x143fe82f30126))) (q (q (w 0x141a7827a80a3 0x1d0406186fa80a7 0x208c066846905e6 0x1fc43ec87c30776) (w 0xa2043c0050002 0x11043804085810a 0x1441ad80c30ca6 0x9a028c029000a)) (q (w 0x65c02884c30a6a 0x42c14a40518052 0x14c0288086811f 0x14601180050002) (w 0x30c37d8469008d 0x1f0c35c80cd0e82 0x11e01480050fb2 0xd4c315830d10e9))))) (q (q (q (q (w 0xc406a4087800a 0x21c25c804d01ee 0x540ee804707da 0x2ec014805106a6) (w 0x8c002800100a6 0x25842f080da802b 0x1f64410876d0986 0x2f414d8029106e)) (q (w 0x5400280011732 0x262c2a340318046 0xc4028c3ed1492 0x96c0e08b0f0102) (w 0x8c0148b2f178e 0x1400080150536 0x1bec19f81788063 0x43c076804900f2))) (q (q (w 0x3c08882e30e82 0x1f643e18047019a 0x6e401180bb0fe2 0x141a980010536) (w 0x251a024c0150062 0x1442a380810aae 0x124028c29b07da 0xc41a98d010382)) (q (w 0x1400080150372 0x3dc16e40158052 0x28e42f180d5054e 0x16e2018c0050002) (w 0x704018829b178e 0xfb42a18bdf0aae 0x5440c8817023e 0x14c01480170046)))) (q (q (q (w 0x8d200ac0050002 0x40208687056a 0x43f28991000a 0x8e40794031800a) (w 0xf44c940418da2 0x64444801d046a 0x12e4261804106a6 0x3dc0888113009a)) (q (w 0x66002800106ce 0x7044c880510fe1 0x6414d822d04fa 0x6600280010062) (w 0x407b81130035 0x1d9a00dc7e9000a 0xd9c34082630cea 0x254400280010036))) (q (q (w 0x200c3e98819102e 0x5c01180150032 0x7c05887c2802b 0x21402e80a08033) (w 0x8c00a8019003e 0x2c4c18081208037 0x440f886290c56 0x12e400d81330726)) (q (w 0x45c01180050002 0x1940038015001e 0xc5c27a8374803b 0x1a4035801d0a2e) (w 0x760118015003e 0xd6407781210c55 0x12e400d81330022 0x1c00a800f022e))))))) (q (q (q (q (q (q (w 0x400e86a1014e 0xa840f8400f800a 0x13cc033827f0506 0x145c18b84f508ea) (w 0x1a840538159001e 0x140008007003a 0x1e0118015003e 0x3e0f8809f121d)) (q (w 0xa0a008c03905cd 0x7609d802d005e 0x2c1ac80ef0022 0xd415380a7001e) (w 0x425c801b0266 0x91400a8023000a 0x3a008c017000e 0xea007c035054e))) (q (q (w 0x20c00f401b8542 0x7c0868076805b 0x3bc0168359003a 0x3c153800b014e) (w 0x3dc230801b006a 0x914008804d0a36 0x7c0028001000e 0x1e00b8023002a)) (q (w 0x1440e088330501 0x16ec230801f0032 0x6cc14d839d04b6 0x8c0028001000e) (w 0x6840c14007802a 0x204c3de87a519b6 0x5400387d30eca 0x20c4998bde800f)))) (q (q (q (w 0x20dc04d883d07da 0x3e00f80050002 0x1eac41180451369 0x20402d4011803e) (w 0x660bf81830282 0x150c0728557041d 0x12b4086839709c2 0x6e25c801f0032)) (q (w 0x130c00781330022 0x7c00280010972 0x4343a78026801f 0x13409b810d0f4e) (w 0x7c00b8023001e 0x4f2007c007002a 0x400780118536 0x8c0038015000a))) (q (q (w 0x12e4099801a801f 0x4400b80570e9a 0x1e9400380050002 0x3c40b8015003e) (w 0x2040fe40078046 0x140868a2f0032 0x464db84b9001f 0x10a00ac1230009)) (q (w 0x1c00280178822 0x2c1788b8c8033 0x6243a5860b0017 0x6e0028b2904da) (w 0x17c5fa822d08d9 0x231464f401d800e 0x10c039818d06aa 0x1c152801b000a))))) (q (q (q (q (w 0x741f940238406 0x1415282030046 0x8e0028001000e 0x327c51f82a30141) (w 0x9b40c4860b1472 0x17c00f80191652 0x140008023000e 0x8422880828033)) (q (w 0xa9400a805907e6 0x74192805f003e 0x8c00c80050002 0x96418d4007800e) (w 0x1c00281e5068a 0xd641348c4c8033 0xf200ec007000a 0x268c34386a50222))) (q (q (w 0x1922011c0051942 0x9c40b8402799de 0x1421083650a1a 0xb4c093402d800e) (w 0x4d4323402f8542 0x582018c00704f2 0xd7c20a4035854e 0x1c0028bf501ea)) (q (w 0xa9c5da4039816a 0x13b418582ef0292 0x1c15f81750d1a 0xa3a01dc0050002) (w 0x9e41dc808d05f6 0x1c5c585bd0376 0x464115403d8372 0x1c0cd83ab0122)))) (q (q (q (w 0x152c01880418272 0x1d6c15385e3007a 0x400c84490372 0x14021803b000e) (w 0x2f0c0054031803a 0x140008007057e 0x42416d889e807b 0x52c5fb8891035e)) (q (w 0x1c01b82a702ee 0xd201bc1e511aa 0x1c2d4803586fe 0x327c022c0050002) (w 0x1260028001054e 0x102029cc6d0015 0xf401b84490092 0x1c00280430002))) (q (q (w 0xd4c0d4403d8062 0x1c02280708083 0x1400082990082 0x940208449008b) (w 0xc40298299007a 0x1c00280430002 0xb1c13585e28063 0x1c0d981db053e)) (q (w 0x10c01880050002 0x252403e4031800a 0x1a3427784e502f2 0x1c15f81750076) (w 0x1407781b90002 0xf626180548077 0x10c40868a2f0ca6 0x400c80418052)))))) (q (q (q (q (q (w 0x22c0d84043800a 0x1d6c15382610766 0x6e402181870186 0x64224803101de) (w 0xec00380050002 0x30201dc01d0062 0xec3d2810d114e 0xa400280010032)) (q (w 0x2bc3074019803a 0x2e6c2c684f109ce 0xbb4118811d05be 0x140008007057e) (w 0x25e43e4401d80a6 0xb54279814113f2 0x2f404f8b850572 0x2fdc28484611662))) (q (q (w 0x24842dd8525065e 0xcc01480070536 0x8bc46a8cef023a 0xce002800103ca) (w 0x14000850b004d 0x401b8032804f 0x6400e8053000a 0x118454d40338062)) (q (w 0xee27a82610a32 0xec0d78155018d 0x61c03a80c30ef2 0x1c22480310082) (w 0xdb400280010536 0x6400e80530066 0x23c32a40338062 0xa444d78115029a)))) (q (q (q (w 0x2f45498559132a 0x47401386f50a3a 0xa40028001006e 0x1f4c40c80530492) (w 0x20743de88130eca 0xcc0188019003a 0x76014803300ae 0xb54238806709e5)) (q (w 0x235413082db0346 0x3ec08e83c30392 0x1c1a9835703ca 0x13ca013c0050002) (w 0xb8404f80670076 0x2f1c4ed806303ce 0x16e411980a304ee 0x1bc2b0829b128e))) (q (q (w 0xb400380050002 0x11240028001004a 0x14c0188007004e 0x94022801d0032) (w 0x9c22480050002 0x640298031000e 0x11437a402d803a 0xb43d2810d135e)) (q (w 0x7401280270892 0x4003801900a6 0x660188029000a 0x76002806d0001) (w 0x640028001005e 0x9e45af828e8033 0x372012c00704b2 0x31b4155819d09da))))) (q (q (q (q (w 0xacc2c74027800e 0x9401382310b4a 0x1c02012c0050002 0x205a016c9f9135e) (w 0x92017c7650006 0x9600280010046 0x1b0c15386890125 0x60c26186528063)) (q (w 0x640148033809a 0x140b480f7005e 0xbe00380190052 0x27e4256865308b9) (w 0x9a016c02d0a36 0x14000802f0d86 0x1400080310032 0x1c01284150032))) (q (q (w 0x8e00280010046 0x1400082a10599 0x142c24986ab004e 0x22012c007014e) (w 0x167401a4009821a 0xbe0028001000e 0x1400083a310c1 0x112401780248063)) (q (w 0x362012c0070046 0x1c01ac03d0eee 0x2401dc029006f 0x8c00c8029000e) (w 0xde40e78306807b 0x11f40c283110d6a 0x12dc1608285097a 0xfb418783a90172)))) (q (q (q (w 0x1e94453838d0012 0x1d943de8817103a 0x9405e803d0fa6 0x1400080070046) (w 0xb5a011c0190052 0x11ec26c82710b46 0x1c00282e50846 0x1bec3718002804b)) (q (w 0x640148007135e 0x9c411e8d32807b 0x4003839105e6 0xb6c0874041800a) (w 0x216c00382c5035e 0xa7c4cc4043800a 0x40208043004e 0x32021c00506a6))) (q (q (w 0x9a006c3cf0026 0x140008ca1025e 0x4c07b803c8027 0x3401180410086) (w 0xd841ac8026801b 0x4e0028031004a 0x14012c1070099 0x3400480190046)) (q (w 0x2f2004c0070052 0xfb42618b990096 0x1bec37b8701025a 0x14000800708d2) (w 0x5a400c8029005a 0x1c01980f71942 0x6401480050002 0x1cac0f18046801b)))))))) (q (q (q (q (q (w 0x208c1dd829908c2 0x1b7422280050002 0x8e00c8009000e 0x52c209821f00a1) (w 0x8c016c029054e 0x3dc650800702d2 0x400c80090076 0x3a2006c00d000a)) (q (w 0x53c028842d08ce 0x2654030807f1492 0x1400082650112 0xc085881d1026) (w 0x9243b28007102e 0x8c01686f48047 0x3dc65081691472 0x1d943de88170006))) (q (q (w 0x14000800d0fa6 0x6400483050052 0x118c349400d800e 0x145c18b804b19fa) (w 0x1ec41f681190a36 0x1e743d3879b1146 0x1c01a810d05fa 0x15c00680190052)) (q (w 0x11a006c00d0052 0x6400486dd088a 0x341a9885b000e 0x142011c0050002) (w 0xc7c155802d8382 0xc07b8ca1051a 0xa400081970046 0x1b7421a800506a6)))) (q (q (q (w 0x3400c8009000e 0xc7c0168a388047 0x205c00180f71942 0xd4c21a80230eca) (w 0xa40028001000e 0x3400c80090dba 0xb63d3804a8047 0x2f402684af136e)) (q (w 0x41c18b84750396 0x1b740148007000a 0x3400c80090046 0x1e9466d80028013) (w 0x24001c765102e 0x6401480070046 0xcc427784568013 0x3600381a502de))) (q (q (w 0x2e14006815d0919 0x400382d9046a 0xfc380400d800a 0x20404a88a30986) (w 0x1c0c18055135e 0x7c1b580050002 0xed200cc009001a 0x237c3bc875102ba)) (q (w 0x58c2348255054e 0x1d3c45187b10a36 0x1c00c810d0f3a 0x7c29f80050002) (w 0x2a00cc009001a 0xafc00e8b6d027e 0x6402b400b800e 0x66004800d003e))))) (q (q (q (q (w 0x7c002800f0001 0x8e098801d801a 0x24006801f093a 0xb3c1c040298032) (w 0x2b414c809d16ee 0x4003822d1222 0x29942704031800a 0xce003800502d6)) (q (w 0x1e8401880550972 0xa4011800d003e 0x64004800d003e 0x146c10d802a8047) (w 0x1ba404b84690252 0xa6086874f0f4e 0xc401981a704e1 0x8c08687a10052))) (q (q (w 0x3400f80050002 0x13a011c0190012 0x34c25c83e70732 0x1e9466d801d0022) (w 0x400380190046 0x24006801f000a 0x34203801e8023 0xa401780bc8033)) (q (w 0x1e9c00f80070096 0xa3a00ec7a11146 0x97c206838309de 0x14000823b000e) (w 0xfb400e80188047 0x3400f87b10f56 0xb1c46f83b08033 0x1b7409f84e1053e)))) (q (w 0x1e8405280310032 0x1400080070f56 0x44004800d003e 0x43400880368033) (w 0x24006801f0032 0x24006801f00ae 0x4c01680bc8033 0x4e006801f000e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,1035927977504538711),(2,152),(3,115),(4,1573050),(5,15772475579),(6,1532087),(7,9187451429042950692919),(8,1892544),(9,616565172442366236732709978166),(10,1581201),(11,869296994409218201),(12,2031808),(13,127006546452637),(15,1491030),(16,128655813894240),(17,15772115125),(18,616563659883116681634249367574),(19,129204697268392),(24,106665178669201),(28,106115422871725),(47,1581239),(61,1035927979517853783),(82,6715263417807977242678),(83,12483526800),(84,1121502421832638609),(90,16980123835),(95,995394484165582994),(120,121510599082160),(131,75264118638075766801055833),(159,124257364779122),(179,136900540244049),(234,1134992877668802648),(253,9298276004824792498290),(273,1058452027854938254),(296,1058448728716075162),(310,869290946961055897),(315,9866182799),(362,124808731189362),(443,129205704024239),(467,1121520564580032626),(522,138555109695602),(624,819754099772031030),(754,1116991675178483801),(773,869290946692645017),(815,9298275991628773335127),(838,129207784300683),(878,15705358563),(934,56630755123255),(1041,1035926881885814886),(1115,1058448728581857446),(1116,12953518255),(1220,106115221397657),(1266,106114214764697),(1347,1058466872805515403),(1428,106115020071065),(1467,7158178970498392998043),(1482,101716571013289),(1523,136902150955161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xe9c28d816709c1 0x29400980310dba 0x1eac3d083ed020e 0x4400f8007000a) (w 0x4e00c8009001a 0x14009810d0049 0x34008801f000e 0x4400180190012)) (q (w 0x24006801f000e 0x1400b80008007 0x5400140098006 0x2405a865f001b) (w 0x7c00280010036 0x5a008c00300be 0x6c00880210016 0x2e00180050002))) (q (q (w 0x4005835f1171 0x1d32005c003000a 0x182c41184e10bca 0x4594826d0312) (w 0x17c005801f000a 0x29a004c0090006 0x241af80a91312 0x2600180050002)) (q (w 0x2a1c05f80f10275 0x27c08b868d05aa 0x2ddc0ec820904a2 0x279414e8277116e) (w 0x8ec0138223172a 0xe402f80070046 0x3400280010006 0x279432f40118012)))) (q (q (w 0x1b74010813f03f6 0x7c00384150022 0x401c805f0016 0x2405a800d000a) (w 0xddc00840078006 0x4600480050002 0x12e400780a500f5 0x2f9c008802103aa)) (q (w 0x2405a800d000e 0x7c00280010016 0x300be 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h94 h95 h109 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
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
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4102,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u18 Z983 18),(R u34 Z1811 34),Z3003⟩,⟨Z300,(R (R Z1180 u95 95) u119 119),(R u109 Z2109 109),Z3517⟩,⟨Z522,(R u82 Z1334 82),(R Z2354 u45 45),Z3916⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4018⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4141,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u39 Z1868 39),Z3112⟩,⟨(R (R Z352 u79 79) u103 103),(R u120 Z1215 120),(R u98 Z2158 98),Z3633⟩,⟨Z592,(R (R Z1393 u95 95) u123 123),Z2511,Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),Z1525,(R u120 Z2783 120),Z4037⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4165,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1070,(R u98 Z1938 98),Z3220⟩,⟨Z402,Z1247,Z2228,Z3774⟩,⟨Z618,Z1420,Z2598,Z3955⟩,⟨Z917,(R u34 (R u1 Z1663 1) 34),Z2912,Z4058⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),Z2011,Z3359⟩,⟨(R u65 Z449 65),Z1283,(R (R Z2274 u107 107) u112 112),Z3896⟩,⟨(R Z665 u79 79),Z1440,(R u120 Z2678 120),(R Z3995 u107 107)⟩,⟨Z953,(R u98 Z1740 98),Z2966,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4118 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1826 98),Z3013⟩,⟨(R u39 (R u15 Z309 15) 39),Z1185,(R u34 Z2122 34),Z3545⟩,⟨(R u15 Z529 15),Z1344,(R u109 Z2364 109),Z3921⟩,⟨Z815,Z1502,Z2745,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,(R Z1901 u103 103),(R (R Z3120 u123 123) u128 128)⟩,⟨(R (R Z377 u16 16) u136 136),Z1222,Z2172,Z3641⟩,⟨Z603,Z1399,Z2537,Z3941⟩,⟨(R u18 Z894 18),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u120 Z2794 120),Z4043⟩⟩,⟨⟨Z185,Z1076,(R u98 Z1948 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z406,Z1259,Z2232,Z3800⟩,⟨Z624,Z1425,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3960⟩,⟨Z934,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1135,(R u39 Z2020 39),Z3449⟩,⟨Z469,Z1288,(R u111 (R u109 Z2306 109) 111),Z3901⟩,⟨(R (R Z695 u16 16) u142 142),Z1446,Z2682,Z4003⟩,⟨Z963,(R u39 Z1751 39),Z2972,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4123 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R u98 Z1836 98),Z3071⟩,⟨(R u39 Z316 39),Z1199,(R u34 Z2132 34),Z3561⟩,⟨Z541,(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2381 u112 112),Z3925⟩,⟨(R (R Z827 u79 79) u112 112),Z1508,(R (R Z2752 u119 119) u125 125),Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,(R u34 Z1911 34),Z3194⟩,⟨Z383,(R u120 Z1226 120),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3703⟩,⟨Z607,Z1403,(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨(R u82 Z903 82),Z1649,(R u120 Z2897 120),Z4048⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1088 18),(R u39 Z1959 39),Z3319⟩,⟨(R u1 Z423 1),Z1265,Z2240,Z3823⟩,⟨(R Z643 u45 45),Z1429,(R Z2643 u119 119),Z3984⟩,⟨Z938,(R u34 (R Z1729 u2 2) 34),Z2947,(R Z4068 u107 107)⟩⟩,⟨⟨Z281,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u120 Z2056 120),Z3493⟩,⟨Z498,(R u18 Z1303 18),(R u111 (R u109 Z2317 109) 111),Z3905⟩,⟨(R Z718 u94 94),Z1455,Z2693,Z4008⟩,⟨Z967,(R u39 Z1765 39),Z2990,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4136 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1025,(R u98 Z1841 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1211,(R u98 Z2151 98),Z3587⟩,⟨Z565,Z1381,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1513,(R Z2776 u56 56),Z4033⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,(R u34 Z1922 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z395,Z1235,Z2223,Z3747⟩,⟨Z614,Z1411,(R u98 (R u82 Z2583 82) 98),(R Z3950 u107 107)⟩,⟨(R u82 Z910 82),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4052⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1108 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3327⟩,⟨(R u65 Z440 65),Z1274,Z2269,Z3854⟩,⟨(R u109 Z653 109),Z1436,Z2655,Z3988⟩,⟨Z949,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4073⟩⟩,⟨⟨Z293,Z1158,Z2080,Z3500⟩,⟨(R u15 Z513 15),(R u82 Z1316 82),Z2342,Z3911⟩,⟨(R Z722 u94 94),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2707,Z4014⟩,⟨(R u18 Z973 18),(R u34 Z1800 34),Z2995,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4115 u107 107) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z985 18),(R u34 Z1812 34),Z3004⟩,⟨(R u15 Z305 15),(R (R Z1181 u95 95) u119 119),(R Z2114 u107 107),Z3521⟩,⟨(R u15 Z524 15),(R Z1337 u94 94),(R u109 Z2361 109),Z3917⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2732,Z4019⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R Z1877 u45 45),Z3113⟩,⟨Z353,Z1216,(R u98 Z2160 98),Z3635⟩,⟨Z595,Z1394,Z2512,Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),Z1526,Z2787,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4166,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1072,(R u98 Z1942 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z403,Z1248,Z2229,Z3793⟩,⟨(R u15 Z619 15),Z1421,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3956⟩,⟨Z922,(R u34 (R u1 Z1666 1) 34),Z2921,Z4059⟩⟩,⟨⟨(R u65 Z231 65),(R Z1126 u94 94),(R u39 Z2013 39),Z3417⟩,⟨(R u65 Z450 65),Z1285,(R Z2275 u112 112),Z3898⟩,⟨Z671,Z1441,(R u120 Z2679 120),(R Z3996 u107 107)⟩,⟨Z960,(R u98 Z1742 98),Z2968,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4119 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u98 Z1827 98),Z3015⟩,⟨(R u39 Z310 39),Z1187,(R u34 Z2125 34),Z3547⟩,⟨(R u15 Z530 15),Z1349,(R u109 Z2365 109),Z3922⟩,⟨Z817,Z1503,(R (R Z2747 u119 119) u125 125),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,Z1905,(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z378 u16 16) u136 136),(R u120 Z1223 120),Z2174,Z3665⟩,⟨Z604,Z1400,Z2538,Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u120 Z2795 120),Z4044⟩⟩,⟨⟨Z187,(R u18 Z1077 18),(R u98 Z1949 98),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u1 Z411 1),Z1260,Z2233,Z3810⟩,⟨Z626,Z1426,Z2624,Z3981⟩,⟨Z935,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4064⟩⟩,⟨⟨(R u65 Z239 65),Z1141,Z2026,Z3488⟩,⟨(R Z484 u2 2),(R u18 Z1290 18),(R u109 Z2309 109),Z3902⟩,⟨Z698,Z1447,(R u120 Z2690 120),Z4004⟩,⟨Z964,(R u39 Z1752 39),Z2978,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4133 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1012 82),(R u98 Z1837 98),Z3086⟩,⟨(R u15 Z317 15),(R Z1205 u56 56),(R u34 Z2134 34),Z3581⟩,⟨Z546,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2446,Z3926⟩,⟨(R (R Z828 u79 79) u112 112),Z1509,Z2753,Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,(R u34 Z1916 34),Z3195⟩,⟨Z384,(R u120 Z1227 120),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3704⟩,⟨Z610,Z1404,(R u34 (R u18 Z2560 18) 34),Z3946⟩,⟨(R u82 Z906 82),(R (R Z1653 u94 94) u95 95),(R u120 Z2898 120),Z4049⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1089 18),(R u39 Z1962 39),Z3321⟩,⟨(R u1 Z424 1),Z1267,Z2241,Z3842⟩,⟨Z650,Z1430,(R (R Z2645 u119 119) u123 123),Z3985⟩,⟨Z940,(R u98 Z1730 98),Z2948,(R Z4070 u112 112)⟩⟩,⟨⟨Z282,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2059 u103 103) u112 112),Z3495⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),(R (R u109 Z2327 109) u125 125),(R Z3907 u107 107)⟩,⟨Z719,Z1464,Z2697,Z4011⟩,⟨Z970,Z1782,Z2991,Z4093⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4138 u112 112),Z88,Z88⟩,Z1027,Z1850,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z329,(R u120 Z1212 120),(R u98 Z2152 98),Z3602⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3932⟩,⟨(R u18 (R u1 Z838 1) 18),Z1514,(R Z2779 u56 56),Z4034⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,(R u34 Z1923 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z399,Z1236,Z2224,Z3756⟩,⟨Z615,Z1412,(R u98 (R u82 Z2586 82) 98),(R Z3952 u112 112)⟩,⟨(R u82 Z912 82),(R (R Z1657 u95 95) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1109 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3328⟩,⟨(R u65 Z443 65),Z1277,(R (R Z2270 u107 107) u112 112),Z3866⟩,⟨(R u109 Z654 109),Z1437,Z2656,Z3990⟩,⟨Z950,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4074⟩⟩,⟨⟨(R Z295 u66 66),(R Z1176 u95 95),(R Z2086 u45 45),Z3503⟩,⟨(R u15 Z517 15),(R u82 Z1322 82),Z2343,Z3912⟩,⟨(R Z723 u94 94),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4015⟩,⟨(R u18 Z974 18),(R u34 Z1801 34),Z2997,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4116 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u34 Z1814 34),Z3007⟩,⟨(R u39 Z307 39),Z1182,Z2117,Z3524⟩,⟨(R u15 Z525 15),Z1341,(R u109 Z2362 109),Z3918⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1499 u95 95) u125 125),Z2733,Z4020⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u109 Z1886 109),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z374 u16 16) u136 136),(R u120 Z1217 120),(R u98 Z2161 98),Z3637⟩,⟨Z597,Z1395,Z2513,Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),Z1606,Z2788,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,Z1074,(R u98 Z1943 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z404,Z1251,Z2230,Z3794⟩,⟨(R u15 Z620 15),Z1423,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3958⟩,⟨Z924,(R u34 (R u1 Z1668 1) 34),Z2922,Z4060⟩⟩,⟨⟨(R u65 Z232 65),Z1129,(R u39 Z2016 39),Z3428⟩,⟨(R u65 Z452 65),Z1286,(R u111 (R u109 Z2303 109) 111),Z3899⟩,⟨Z681,Z1442,(R u120 Z2680 120),(R Z3999 u112 112)⟩,⟨Z961,(R u98 (R Z1745 u66 66) 98),Z2969,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4121 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),(R u98 Z1828 98),Z3016⟩,⟨(R u15 Z314 15),Z1190,(R u34 Z2128 34),Z3553⟩,⟨(R u15 Z531 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2374,Z3923⟩,⟨Z820,Z1504,(R (R Z2748 u119 119) u125 125),Z4026⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,(R u34 Z1906 34),(R Z3123 u128 128)⟩,⟨(R (R Z379 u16 16) u136 136),(R u120 Z1224 120),Z2179,Z3670⟩,⟨Z605,Z1401,Z2539,Z3943⟩,⟨(R u82 Z901 82),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2799,Z4045⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1081 18),(R u98 Z1950 98),Z3317⟩,⟨(R u1 Z417 1),Z1262,Z2235,Z3813⟩,⟨(R u15 Z630 15),Z1427,(R (R Z2641 u119 119) u123 123),Z3982⟩,⟨Z936,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4065⟩⟩,⟨⟨Z247,(R (R Z1150 u31 31) u151 151),Z2029,Z3489⟩,⟨Z486,(R u18 Z1299 18),(R u111 (R u109 Z2313 109) 111),Z3903⟩,⟨Z701,Z1452,(R u120 Z2691 120),Z4005⟩,⟨Z965,(R u39 Z1763 39),Z2981,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4134 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,(R u98 Z1838 98),Z3087⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1208 u56 56),(R u98 Z2145 98),Z3582⟩,⟨(R (R Z560 u79 79) u107 107),Z1369,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3927⟩,⟨Z830,Z1510,Z2761,Z4031⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,(R u34 Z1917 34),Z3196⟩,⟨Z388,(R u120 Z1228 120),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3706⟩,⟨Z612,Z1406,(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨(R u82 Z907 82),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u120 Z2901 120),Z4050⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1094 18),(R u39 Z1965 39),Z3323⟩,⟨(R u1 Z426 1),Z1268,Z2242,Z3848⟩,⟨(R u109 Z651 109),Z1432,(R (R Z2646 u119 119) u123 123),Z3986⟩,⟨Z941,(R u98 Z1731 98),Z2958,Z4071⟩⟩,⟨⟨Z287,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2064,Z3496⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2329,(R Z3909 u112 112)⟩,⟨(R Z720 u94 94),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2700,Z4012⟩,⟨(R u18 Z971 18),(R (R Z1793 u103 103) u107 107),Z2992,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4139 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,Z1852,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z332,Z1213,(R u98 Z2154 98),Z3613⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1390 u95 95) u123 123),Z2488,Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),Z1515,(R u120 Z2781 120),Z4035⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,(R u98 Z1932 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z400,Z1241,Z2226,Z3765⟩,⟨Z616,Z1413,(R u98 (R u82 Z2587 82) 98),Z3953⟩,⟨(R u82 Z914 82),(R (R Z1658 u94 94) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3352⟩,⟨(R u65 Z446 65),Z1280,(R (R Z2271 u107 107) u112 112),Z3868⟩,⟨(R u109 Z663 109),Z1438,(R Z2670 u56 56),Z3991⟩,⟨Z951,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4076⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1177 u95 95) u119 119),(R Z2089 u45 45),Z3505⟩,⟨(R u15 Z518 15),(R u82 Z1323 82),Z2344,Z3913⟩,⟨(R u15 Z735 15),Z1490,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4016⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),Z2998,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4117 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R Z1824 u164 164),Z3010⟩,⟨(R u15 Z308 15),Z1184,(R u34 Z2119 34),Z3525⟩,⟨Z528,Z1343,(R u109 Z2363 109),Z3920⟩,⟨Z814,Z1501,Z2736,Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,(R u109 Z1898 109),(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z375 u16 16) u136 136),(R u120 Z1218 120),(R u98 Z2163 98),Z3639⟩,⟨Z598,Z1398,Z2525,Z3939⟩,⟨(R u18 Z891 18),Z1617,(R u120 Z2793 120),Z4042⟩⟩,⟨⟨Z184,Z1075,(R u98 Z1944 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z405,Z1254,Z2231,Z3799⟩,⟨(R u15 Z621 15),Z1424,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3959⟩,⟨Z926,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4062⟩⟩,⟨⟨(R u65 Z233 65),Z1132,(R u39 Z2018 39),Z3445⟩,⟨Z455,Z1287,(R u111 (R u109 Z2304 109) 111),Z3900⟩,⟨(R (R Z694 u16 16) u142 142),Z1444,Z2681,(R Z4000 u112 112)⟩,⟨Z962,Z1746,Z2971,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4122 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1829 98),Z3017⟩,⟨(R u39 (R u15 Z315 15) 39),Z1196,(R u34 Z2131 34),Z3560⟩,⟨Z536,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2375,Z3924⟩,⟨(R (R Z825 u79 79) u112 112),Z1507,(R (R Z2750 u119 119) u125 125),Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,(R u34 Z1910 34),Z3177⟩,⟨Z380,Z1225,Z2185,Z3697⟩,⟨Z606,Z1402,(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨(R u82 Z902 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2804,Z4047⟩⟩,⟨⟨Z194,(R u18 Z1087 18),Z1955,Z3318⟩,⟨(R u1 Z421 1),Z1264,Z2236,Z3817⟩,⟨(R u15 Z632 15),Z1428,(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨Z937,(R u98 (R u65 Z1695 65) 98),Z2946,Z4066⟩⟩,⟨⟨Z275,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u120 Z2053 120),Z3491⟩,⟨Z497,(R u18 Z1302 18),(R u111 (R u109 Z2315 109) 111),Z3904⟩,⟨Z712,Z1453,(R u120 Z2692 120),Z4006⟩,⟨Z966,(R u39 Z1764 39),Z2989,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4135 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u98 Z1839 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z319 39),Z1210,(R u98 Z2148 98),Z3585⟩,⟨(R (R Z564 u79 79) u107 107),Z1370,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1512,Z2762,Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,(R u34 Z1918 34),Z3197⟩,⟨Z394,Z1229,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3745⟩,⟨Z613,Z1407,(R u98 (R u82 Z2577 82) 98),Z3948⟩,⟨(R u82 Z909 82),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4051⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1103 82),(R u39 Z1971 39),Z3325⟩,⟨(R u65 Z437 65),Z1273,Z2265,Z3849⟩,⟨Z652,Z1433,Z2647,Z3987⟩,⟨Z948,(R u98 Z1732 98),(R (R Z2959 u123 123) u125 125),Z4072⟩⟩,⟨⟨Z288,Z1156,Z2067,Z3498⟩,⟨Z512,(R Z1311 u154 154),Z2341,Z3910⟩,⟨(R Z721 u94 94),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2706,Z4013⟩,⟨(R u18 Z972 18),(R (R Z1794 u103 103) u107 107),Z2994,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4140 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R u39 Z1855 39),Z3111⟩,⟨(R (R Z348 u79 79) u103 103),Z1214,(R u98 Z2157 98),Z3632⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1392 u95 95) u123 123),Z2499,Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),Z1516,(R u120 Z2782 120),Z4036⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,Z1069,(R u98 Z1937 98),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z401,Z1242,Z2227,Z3773⟩,⟨Z617,Z1418,Z2594,Z3954⟩,⟨(R u82 (R Z916 u66 66) 82),Z1659,(R (R u120 Z2911 120) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1115 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3357⟩,⟨(R u65 Z447 65),Z1282,(R (R Z2272 u107 107) u112 112),Z3895⟩,⟨(R u109 Z664 109),Z1439,(R Z2673 u56 56),Z3992⟩,⟨Z952,(R u98 Z1739 98),Z2965,Z4077⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),(R u109 Z2096 109),Z3506⟩,⟨(R u15 Z519 15),(R u82 Z1329 82),Z2345,Z3915⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4017⟩,⟨(R u18 Z982 18),(R u34 Z1810 34),Z3001,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
