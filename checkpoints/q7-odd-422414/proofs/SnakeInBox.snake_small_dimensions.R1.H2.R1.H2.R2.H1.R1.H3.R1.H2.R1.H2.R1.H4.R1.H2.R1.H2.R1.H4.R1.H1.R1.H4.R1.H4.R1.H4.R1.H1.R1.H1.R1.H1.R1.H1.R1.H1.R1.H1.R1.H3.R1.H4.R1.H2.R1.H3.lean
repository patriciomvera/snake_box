import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102266258800686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 15906480331) (lf 136905641107641)) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 1777753) (lf 3359023)) (node (lf 12282159239) (lf 94298575369917379513745432) (lf 8929278099347788546210) (lf 3408225)) (node (lf 106113677893785) (lf 1859779) (lf 139104396091565) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 663625) (lf 16980484317)) (node (node (lf 95667109314694) (lf 16241279077) (lf 95667109314694) (lf 95667109314694)) (lf 133602945163411) (lf 1558296054712647754) (lf 3473719)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 1612345848116068390) (lf 3457387)) (node (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 900803498022609030) (lf 126456320278586) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189349391) (lf 133605361361107) (lf 3350935)) (node (node (lf 5570453523) (lf 16644964472) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 68725718605853) (lf 3522881)) (node (lf 102814874558611) (lf 12953542813) (lf 136905372803303) (lf 3342709)) (node (lf 56628003266567) (lf 14564335817) (lf 2007157) (lf 16107405340))) (node (node (node (lf 11476787339) (lf 138551351017536) (lf 11476787339) (lf 11476787339)) (lf 106114751783081) (lf 14832804051) (lf 3408159)) (node (lf 117108525703317) (lf 101167352135830) (lf 1135028616763703452) (lf 3162451)) (node (lf 121506840682651) (lf 1135012671294636188) (lf 1630361895557480490) (lf 3506559)) (node (lf 3825606697) (lf 129206375243915) (lf 139104933028053) (lf 14631067738)))) (node (node (node (node (lf 1597575) (lf 119858445107246) (lf 1597575) (lf 1597575)) (lf 58827831861259) (lf 15906611405) (lf 136905573990584)) (node (node (lf 139279) (lf 126458467762266) (lf 139279) (lf 139279)) (lf 63225610002451) (lf 5973286937) (lf 3506479)) (node (lf 101715094462613) (lf 136901614297269) (lf 893029) (lf 3539297)) (node (lf 105563922071704) (lf 1679555) (lf 9298226494919463764140) (lf 95667712540696))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 131955422757064) (lf 1056893)) (node (node (lf 7674566190327676371080) (lf 16912449637) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929043885775664726162) (lf 121510733439179) (lf 3326265)) (node (lf 3959660571) (lf 1531963) (lf 15638257863) (lf 3244397)) (node (lf 1417385) (lf 1035937878814244998) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 1006739467) (lf 136351925076026) (lf 1006739467) (lf 1006739467)) (lf 1360113478899384334) (lf 133605361344659) (lf 3547567)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 6241755165) (lf 3227973)) (node (lf 120409073885339) (lf 12550774941) (lf 136905372803273) (lf 3449251)) (node (lf 100617059377319) (lf 14564270217) (lf 68727329415253) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 1597541) (lf 13624500363) (lf 13624500363)) (lf 106114751766673) (lf 16443449557) (lf 3522847)) (node (lf 1677910035) (lf 35737953558581) (lf 8657805393) (lf 3211609)) (node (lf 10805813389) (lf 175930450911280) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 12416524455) (lf 1053962173196812426) (lf 9298276040562678857908) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 128654538260526) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 5436432399) (lf 68727329366109)) (node (node (lf 3154239499) (lf 136354072559706) (lf 3154239499) (lf 3154239499)) (lf 92487031319405306755432466) (lf 14564368537) (lf 3244337)) (node (lf 101715094462601) (lf 101717107875993) (lf 1941733) (lf 3457383)) (node (lf 417827) (lf 1876169) (lf 1925351) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 1728595) (lf 1056833)) (node (node (lf 7674638256168252833928) (lf 133056342933606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171315) (lf 990912328639266970) (lf 3473723)) (node (lf 50031738724379) (lf 172627285327898) (lf 15504007335) (lf 3482023)) (node (lf 1876141) (lf 7047028807) (lf 134706483716307) (lf 105563585773596))) (node (node (node (lf 5033287691) (lf 119859653066816) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 6241820755) (lf 3277077)) (node (lf 14161436819) (lf 1396146674501828646) (lf 121510733455517) (lf 3211591)) (node (lf 981870491076804746) (lf 16980123829) (lf 8855486620552901755048) (lf 3391869)) (node (lf 127005875364007) (lf 6107537483) (lf 112434528969722038816768052) (lf 12482723875))) (node (node (node (lf 95117487743115) (lf 15704342595) (lf 95117487743115) (lf 95117487743115)) (lf 132504104607913) (lf 14564352151) (lf 3260709)) (node (lf 3691175943) (lf 66524816023607) (lf 193522637176912) (lf 3473755)) (node (lf 14832345229) (lf 1597507) (lf 59930564993069) (lf 119856431841296)) (node (lf 11879653513) (lf 7315497035) (lf 66528305946681) (lf 1966243)))) (node (node (node (node (lf 1543626759) (lf 138550143057966) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 183623811121166) (lf 1711438235534458972)) (node (node (lf 385039) (lf 15704342629) (lf 385039) (lf 385039)) (lf 102816485367955) (lf 136903762026649) (lf 3326259)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 57731273482279) (lf 3342697)) (node (lf 1466531) (lf 1026937276964864194) (lf 16175177961) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 13087752250) (lf 92919001391241) (lf 92919001391241)) (lf 1941677) (lf 12470404363979179180050) (lf 3227907)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 1482931) (lf 6241869901) (lf 3375425)) (node (lf 6107127819) (lf 12550758555) (lf 66527500755017) (lf 3506547)) (node (lf 30239724216359) (lf 14027399367) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 128655746220096) (lf 10403029131) (lf 10403029131)) (lf 11215841098488869093392) (lf 5973385237) (lf 3391773)) (node (lf 46732801187861) (lf 101717107957911) (lf 139103053717661) (lf 3408207)) (node (lf 1279072873654468628) (lf 16980025501) (lf 59930564976683) (lf 3383707)) (node (lf 8486322021408760414342) (lf 7181262859) (lf 136905641320661) (lf 1597475))) (node (node (node (lf 95118293082253) (lf 16241279043) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320616) (lf 14497235094) (lf 3211559)) (node (lf 100615582834823) (lf 66524816023605) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 19193348110) (lf 811075) (lf 132507057873101) (lf 128652524994576)) (node (lf 15637749897) (lf 7315628109) (lf 13872528070710125068344) (lf 16644333688))))) (node (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 13758980237) (lf 136904835801273)) (node (node (lf 1140973575) (lf 16913031292) (lf 1140973575) (lf 1140973575)) (lf 63225475784723) (lf 8120901717) (lf 3408175)) (node (lf 819738705199775878) (lf 94300641405253634983526424) (lf 1876069) (lf 3440993)) (node (lf 106113677893777) (lf 696397) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 9597689991) (lf 119858981978166) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 663569) (lf 139104597410012)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 1558296054712647706) (lf 3506487)) (node (lf 1269787) (lf 136901614182553) (lf 1612345298024710182) (lf 3506539)) (node (lf 1384611) (lf 15503794375) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 128655343566906) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189316623) (lf 16309248211) (lf 3449251)) (node (node (lf 12013707411) (lf 16913399932) (lf 12013707411) (lf 12013707411)) (lf 1482901) (lf 8389369941) (lf 3547567)) (node (lf 120407060603027) (lf 16980123835) (lf 136904835915977) (lf 3252619)) (node (lf 56628540137479) (lf 15638077641) (lf 68727597867123) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 16443416787) (lf 3440927)) (node (lf 954862087250813074) (lf 101167352037526) (lf 1135028616763637916) (lf 3277139)) (node (lf 10537361557) (lf 1581121) (lf 15906726115) (lf 3539327)) (node (lf 7046832169) (lf 129207314768011) (lf 139104933028021) (lf 1876003)))) (node (node (node (node (lf 1204363) (lf 11677769774) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 14832738445) (lf 136904768684216)) (node (node (lf 3154255887) (lf 128657491050586) (lf 3154255887) (lf 3154255887)) (lf 63225878437907) (lf 8120901657) (lf 3522863)) (node (lf 119307280507029) (lf 106115288719529) (lf 958565) (lf 3342691)) (node (lf 1335331) (lf 1745091) (lf 1974507) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 128655075131446) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 114912656949392) (lf 8658067521)) (node (node (lf 7674638247921714299016) (lf 16913309820) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061900174174208146) (lf 120960977617098) (lf 3359035)) (node (lf 6107144219) (lf 32439015923739) (lf 15638257831) (lf 3309933)) (node (lf 1482921) (lf 1646665) (lf 1666395641519816754) (lf 95667980976156))) (node (node (node (lf 2885787659) (lf 138550948364346) (lf 2885787659) (lf 2885787659)) (lf 1360112928808026126) (lf 8929206032956583854226) (lf 3383707)) (node (lf 14161207443) (lf 31339772796951) (lf 8389369885) (lf 3260741)) (node (lf 120409073868947) (lf 16980074669) (lf 136905372803241) (lf 3187075)) (node (lf 100616656707719) (lf 15638012041) (lf 68727329415221) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 1876163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607917) (lf 16443482325) (lf 3178789)) (node (lf 1677910023) (lf 66524279136309) (lf 1585337443753328720) (lf 3359067)) (node (lf 14832378013) (lf 1441222253865271344) (lf 1941613) (lf 100065222246416)) (node (lf 11342766217) (lf 1679437) (lf 2039929) (lf 15704342563)))) (node (node (node (node (lf 1597587) (lf 16107552814) (lf 1597587) (lf 1597587)) (lf 96218878664843) (lf 5033746447) (lf 14020102025498824900700)) (node (node (lf 3154239495) (lf 138553095848026) (lf 3154239495) (lf 3154239495)) (lf 102816619602099) (lf 16711885001) (lf 3162419)) (node (lf 119307280507017) (lf 136901614297257) (lf 2007269) (lf 3178857)) (node (lf 811043) (lf 1745101) (lf 1925295) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 1417387) (lf 63228026200147) (lf 3162371)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 120410617757850) (lf 3506491)) (node (lf 3959644179) (lf 1414162721943142426) (lf 15503777959) (lf 3391859)) (node (lf 1876149) (lf 5973352521) (lf 134706483716275) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 12885729344) (lf 2885902347) (lf 2885902347)) (lf 35737416622125) (lf 7852433491) (lf 3211543)) (node (lf 7748434236364146507923) (lf 1396146674501828630) (lf 139103053766861) (lf 3244363)) (node (lf 981886983818403986) (lf 12953428125) (lf 9150634525732254580904) (lf 3416479)) (node (lf 127005875298439) (lf 7181279307) (lf 112434676543674628493180980) (lf 12483584058))) (node (node (node (lf 112709673787531) (lf 15705071722) (lf 112709673787531) (lf 112709673787531)) (lf 132503030800529) (lf 14564253847) (lf 3309861)) (node (lf 10256632912558071889926) (lf 66524279136297) (lf 193522637144144) (lf 3490139)) (node (lf 8117288054694580748428) (lf 581699) (lf 13429720636300764741676) (lf 9664503824)) (node (lf 15637815465) (lf 6241787981) (lf 66527500640313) (lf 16241279011)))) (node (node (node (node (lf 2617368583) (lf 102266795671606) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 183623408467982) (lf 139104664527069)) (node (node (lf 96216999387275) (lf 15705350250) (lf 96216999387275) (lf 96216999387275)) (lf 133603213615283) (lf 136903761928345) (lf 3359031)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 56631493189671) (lf 3359083)) (node (lf 1859747) (lf 1630279) (lf 16175177937) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 12470512450370236071954) (lf 3260675)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 8389369947) (lf 3440961)) (node (lf 6107389979) (lf 102816283967642) (lf 66527500754985) (lf 3539315)) (node (lf 56628003282983) (lf 14564270279) (lf 134156727894194) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 16107700288) (lf 11476770955) (lf 11476770955)) (lf 11215908654132547092496) (lf 7852499029) (lf 3490077)) (node (lf 10182981059645284720658) (lf 101717107859607) (lf 139103053652125) (lf 3457359)) (node (lf 1279072873654468620) (lf 16979959965) (lf 58830516477995) (lf 3408255)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 112710479126669) (lf 16241942642) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 118761350283414) (lf 3162411)) (node (lf 10268893319) (lf 35737953443865) (lf 106994141370980030466244642) (lf 3293533)) (node (lf 19193315342) (lf 1630403) (lf 139104127639757) (lf 16107307024)) (node (lf 8560118009301034123400) (lf 7315496973) (lf 13872528070709319761976) (lf 16912449571))))) (node (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 14832771277) (lf 136905574121688)) (node (node (lf 1140973575) (lf 14630559834) (lf 1140973575) (lf 1140973575)) (lf 32439284424723) (lf 5973385241) (lf 3440943)) (node (lf 1253401) (lf 106115288719541) (lf 827491) (lf 3490145)) (node (lf 106113677861009) (lf 11953940565911115726914) (lf 9298240007368016167084) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 12214640694) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 132505178579089) (lf 3129472)) (node (node (lf 44533509398543) (lf 16643981413) (lf 44533509398543) (lf 44533509398543)) (lf 6863008549520194945170) (lf 1558296054712582170) (lf 3522871)) (node (lf 1946378259) (lf 7084382990303170461848) (lf 15638257891) (lf 3539307)) (node (lf 1417379) (lf 13490512007) (lf 64329148555315) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 16107651130) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417126) (lf 14698569875) (lf 3482023)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 2007221) (lf 6241820701) (lf 3178821)) (node (lf 102814874558603) (lf 12550840477) (lf 136904835915945) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 14027399305) (lf 66528306159701) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 14295916693) (lf 3473695)) (node (lf 954862087519248530) (lf 100617260679318) (lf 1135028616360984732) (lf 3293523)) (node (lf 14832345243) (lf 1441222253865271344) (lf 15772442827) (lf 83572547584016)) (node (lf 7046897705) (lf 1053962173263995074) (lf 9150688575524852891828) (lf 1335397)))) (node (node (node (node (lf 1335435) (lf 15369355310) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 8707854109071898132620) (lf 1121530463204868280)) (node (node (lf 3154239499) (lf 16107913306) (lf 3154239499) (lf 3154239499)) (lf 92484965266054652776169490) (lf 12691900403601361141784) (lf 3178801)) (node (lf 101715631349911) (lf 106115288719513) (lf 1876195) (lf 3408231)) (node (lf 319523) (lf 1679561) (lf 1974503) (lf 102264782405656))) (node (node (node (lf 13355835527) (lf 16107618358) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 131955422757008) (lf 1056889)) (node (node (lf 7674638256168252850316) (lf 128658296356966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 120960977617050) (lf 3391803)) (node (lf 50029725442067) (lf 172627285393450) (lf 128108608413863) (lf 3342701)) (node (lf 1876137) (lf 5436416071) (lf 1666395641519685682) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 12885450816) (lf 1812062219) (lf 1812062219)) (lf 11745452199) (lf 1744981) (lf 3178765)) (node (lf 12013756563) (lf 31339772698647) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 120409073868939) (lf 16980074653) (lf 132506789159081) (lf 3219847)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 68727597867061) (lf 12214255651))) (node (node (node (lf 9887797121270329483274) (lf 15435874371) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030833297) (lf 14832803989) (lf 3195173)) (node (lf 3691192343) (lf 35737953558569) (lf 193520221225040) (lf 3391835)) (node (lf 10537312397) (lf 12953460897) (lf 68726792478797) (lf 102264245534736)) (node (lf 15637749927) (lf 5436448843) (lf 66528306077785) (lf 15704809578)))) (node (node (node (node (lf 873787397950750854) (lf 133052584837166) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 183623811153990) (lf 1711438235534524524)) (node (node (lf 122887) (lf 15435874405) (lf 122887) (lf 122887)) (lf 100617462112403) (lf 14564270233) (lf 3277107)) (node (lf 119309428007063) (lf 136901614297241) (lf 1892455) (lf 3211625)) (node (lf 1368227) (lf 1876173) (lf 1892527) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 1450157) (lf 63227623530515) (lf 3187075)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 7852204085) (lf 1810525) (lf 3522875)) (node (lf 6107127827) (lf 12550824107) (lf 1044962122311188646) (lf 3424627)) (node (lf 1026919682631073954) (lf 7047094345) (lf 134706483585203) (lf 13087506460))) (node (node (node (lf 5033385995) (lf 15369502784) (lf 5033385995) (lf 5033385995)) (lf 35737416622121) (lf 6241853525) (lf 3244315)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 121510733389981) (lf 3342667)) (node (lf 981886983818403978) (lf 16980123821) (lf 1925227) (lf 3539325)) (node (lf 6715398561535624495238) (lf 7181393995) (lf 112434676557187076642734132) (lf 12885426211))) (node (node (node (lf 112710479093899) (lf 1966147) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607889) (lf 14161600663) (lf 3326245)) (node (lf 100615582834835) (lf 66524279136281) (lf 1859683) (lf 3539291)) (node (lf 1812127759) (lf 614467) (lf 13429788191944442740780) (lf 15369109520)) (node (lf 12416524425) (lf 7315529805) (lf 13872528070710125199448) (lf 16241680498)))) (node (node (node (node (lf 4764852231) (lf 105565330604086) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 1712209) (lf 16980549869)) (node (node (lf 95667176464522) (lf 1966181) (lf 95667176464522) (lf 95667176464522)) (lf 102816619585683) (lf 1117012018828214424) (lf 3408183)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 1612345848116297798) (lf 3391851)) (node (lf 434221) (lf 6912811079) (lf 16175145169) (lf 128653061865496))) (node (node (node (lf 110512261177481) (lf 12483076154) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 14698586323) (lf 3293443)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 6241869853) (lf 3473729)) (node (lf 50031738707987) (lf 12953542837) (lf 13282128667113555558440) (lf 3277173)) (node (lf 56628540153895) (lf 15638012103) (lf 134156727763122) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 133053792796736) (lf 13624254603) (lf 13624254603)) (lf 106114751783085) (lf 7852433429) (lf 3522845)) (node (lf 86321931657363) (lf 100617327796375) (lf 1135028616763703500) (lf 3490127)) (node (lf 1279072873654419468) (lf 864793395117523100) (lf 1630362445917470794) (lf 3441023)) (node (lf 3825541159) (lf 129207314784459) (lf 139104664576213) (lf 1597603))) (node (node (node (lf 112711552868493) (lf 16643981379) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 14497136790) (lf 3244331)) (node (lf 12282175639) (lf 66524816023593) (lf 8634112179769926238370) (lf 3318163)) (node (lf 157231907782670) (lf 1663171) (lf 139104127639725) (lf 133050571571216)) (node (lf 1400875) (lf 14027432139) (lf 136905641238745) (lf 16912769148))))) (node (node (node (node (node (lf 1335431) (lf 13087653934) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 15906513101) (lf 136905574121656)) (node (node (lf 3154255887) (lf 15369715802) (lf 3154255887) (lf 3154255887)) (lf 63225878470707) (lf 8120901705) (lf 3457327)) (node (lf 84122774184073) (lf 101717107974297) (lf 860261) (lf 3514795)) (node (lf 88521156264080) (lf 1646787) (lf 8855504637150434525356) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 15369420854) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 132505178546321) (lf 8658067577)) (node (node (lf 6493974569610265067656) (lf 16644874360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8929061901273753084066) (lf 1558295504352788506) (lf 3211577)) (node (lf 1946378251) (lf 9150449853405299277976) (lf 128108608643271) (lf 3178861)) (node (lf 1482915) (lf 15503777927) (lf 64329148424243) (lf 10469269532))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 16309182611) (lf 3514795)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 8389369933) (lf 3195205)) (node (lf 120407060603019) (lf 16980074677) (lf 128108608430249) (lf 3424633)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 66528306159669) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 1876035) (lf 13624369291) (lf 13624369291)) (lf 106114751783057) (lf 14832836821) (lf 3490079)) (node (lf 1237015) (lf 1515577) (lf 6241853521) (lf 3342675)) (node (lf 121506840682645) (lf 175930450911288) (lf 15772442795) (lf 85771570872336)) (node (lf 11879653543) (lf 1053954476615417994) (lf 9298262528114529304756) (lf 15435874339)))) (node (node (node (node (lf 1597579) (lf 126455514972206) (lf 1597579) (lf 1597579)) (lf 90068884532266470469812234) (lf 5436432455) (lf 2072701)) (node (node (lf 122891) (lf 133055537627226) (lf 122891) (lf 122891)) (lf 92487031301390908245950482) (lf 16711885013) (lf 3211569)) (node (lf 119307817394327) (lf 136902151184567) (lf 1908965) (lf 3424615)) (node (lf 352291) (lf 1745097) (lf 1974447) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 133053121708086) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 131955422724240) (lf 8658034753)) (node (node (lf 7674638256168252850312) (lf 16108011622) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 120960977551514) (lf 3440955)) (node (lf 32437539397643) (lf 172627285393434) (lf 15504007367) (lf 3285391)) (node (lf 1482925) (lf 5973286983) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 13087801408) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 5973385299) (lf 3244301)) (node (lf 14161240211) (lf 30239992635415) (lf 139103053766869) (lf 3342661)) (node (lf 837755303000948874) (lf 12953493661) (lf 136904835670185) (lf 3375485)) (node (lf 100617059360903) (lf 1663051) (lf 66528305913909) (lf 12215148598))) (node (node (node (lf 86321394720907) (lf 15436636262) (lf 86321394720907) (lf 86321394720907)) (lf 106114751733905) (lf 16443416725) (lf 3227941)) (node (lf 3691175955) (lf 35737953558553) (lf 193522637176920) (lf 3440987)) (node (lf 14832345237) (lf 106115221553312) (lf 68726792478765) (lf 105562780467216)) (node (lf 12416589993) (lf 6241755211) (lf 66528306077753) (lf 1966115)))) (node (node (node (node (lf 1105927) (lf 136351119769646) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 183623811153934) (lf 1711438235534524508)) (node (node (lf 3154239495) (lf 15436914790) (lf 3154239495) (lf 3154239495)) (lf 133602945179827) (lf 16711884953) (lf 3309875)) (node (lf 119307280490633) (lf 106115288703129) (lf 57731273482311) (lf 3309929)) (node (lf 1400995) (lf 1876181) (lf 131957100691630) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (lf 1417357) (lf 63228026183699) (lf 3195139)) (node (node (lf 1812127763) (lf 16108044394) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 6241869909) (lf 3350935)) (node (lf 3959644171) (lf 12550824091) (lf 1908841) (lf 3473779)) (node (lf 1368103) (lf 7047159881) (lf 133605898215603) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 126456722931776) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 7852466261) (lf 3375389)) (node (lf 46731190542357) (lf 1396146124410372118) (lf 139103053766813) (lf 3359055)) (node (lf 1286173) (lf 16980123805) (lf 59930565173323) (lf 3359103)) (node (lf 8486285992611741450374) (lf 6107521035) (lf 139104933028083) (lf 12886237248))) (node (node (node (lf 112711552835723) (lf 1966275) (lf 112711552835723) (lf 112711552835723)) (lf 7084346957107568115856) (lf 14497235142) (lf 3162407)) (node (lf 10268893331) (lf 35737953542169) (lf 63229100089443) (lf 3178845)) (node (lf 19193348118) (lf 680003) (lf 139104396091627) (lf 126453501706256)) (node (lf 15637881001) (lf 5436448781) (lf 13872528070710125199416) (lf 16643981347)))) (node (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 663629) (lf 16980549853)) (node (node (lf 95667176464518) (lf 1966309) (lf 95667176464518) (lf 95667176464518)) (lf 133603213631667) (lf 1794139) (lf 3424567)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 1612345848116297766) (lf 3441003)) (node (lf 827445) (lf 6912794631) (lf 16175145137) (lf 16107372568))) (node (node (node (lf 110512261243017) (lf 15369453626) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349415) (lf 16309199059) (lf 3326211)) (node (node (lf 5570256915) (lf 16242311282) (lf 5570256915) (lf 5570256915)) (lf 1515701) (lf 68725718605909) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 12953542829) (lf 13282196222757233557544) (lf 3309941)) (node (lf 56628540203047) (lf 13490512009) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 136352327729216) (lf 10403045515) (lf 10403045515)) (lf 97318524526737) (lf 14564368595) (lf 3359007)) (node (lf 99516339658901) (lf 101167352135846) (lf 995415378645057692) (lf 3539279)) (node (lf 10805813403) (lf 1135009372759752860) (lf 1630362445917470762) (lf 3473791)) (node (lf 7046766631) (lf 120410282221707) (lf 139104664576181) (lf 14630469667))) (node (node (node (lf 918828892453707914) (lf 16644595832) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 14094483606) (lf 3309867)) (node (lf 12282159251) (lf 66524816023577) (lf 8929260084949279064226) (lf 3375457)) (node (lf 88521223381137) (lf 1728707) (lf 139104396091597) (lf 136349106503696)) (node (lf 32438747504683) (lf 14832738507) (lf 136905641238713) (lf 100067235512366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147a465c44308ed 0xe62466c18d0326 0x1d6432f48cf8782 0x1a12468c6b90cbf) (w 0x122c3cd48d38e92 0x235e3ac86b891ab 0x2366460848b0f3d 0x1b0246dc13b02ed)) (q (w 0x235445946c18c92 0x23763a4874691ab 0xf0424e48df8d76 0x238e24a839891c3) (w 0x1c0a472c7590d01 0x1bfa381c7470e92 0x239e0bd87478cbe 0x192e32587570c49))) (q (q (w 0x1bfc474c7590ead 0x23b627988eb8c4a 0x1c42355c7590d55 0x23be29187118c8a) (w 0x1894474c8e90e89 0x1a0646b868091e3 0x233a479c2e705c1 0x192433448f587fa)) (q (w 0x23de0df82448cd3 0x23e644684bd0f81 0x191c47dc7610c49 0x19243b148fd8cce) (w 0x1cc433248ff8c4a 0x39c17049018d0e 0x148c0db82e49207 0x241e07d847c920b)))) (q (q (q (w 0x52484c13b02f1 0x1a4a485c1990546 0xa3c33586938e96 0xbc4168490d8342) (w 0x244616085e8921f 0x75a489c0250089 0x11f248ac0330746 0x24040bc49178a66)) (q (w 0x246e35c83669233 0xa9248ec0ed02f5 0x1aac35c491f856e 0x18a41b3832d1243) (w 0x249624b860a9247 0x5ea493c5d70b79 0x1c12468c36911a2 0x24a635f87058e0e))) (q (q (w 0xdba495c7310db5 0x18c43c7492d84e2 0x1b7638386dc925f 0x13c2321c6430d3d) (w 0x51c00a49318e8e 0x1d6437549338286 0x1aca49ac6ff0dd7 0x1d4c35649378c8e)) (q (w 0x1bca49dc6611273 0x18c441a4937926e 0x24fe3188850927b 0x20e43e989331075) (w 0x21943f080149267 0x5240a081450fc3 0x220c00a49339266 0x1f5c00a49418ffa))))) (q (q (q (q (w 0x1f4c00a47d7909e 0x190436747d39072 0x18924a1c675070a 0x23fc352475d8eba) (w 0x124624888e291ff 0x924471c6450d0d 0x2c0a946bd8d7a 0x4c0a7415382aa)) (q (w 0xdfc2554155801e 0x1d6434d494586fa 0x251e13e832e8d37 0x188a351c6470d45) (w 0x198a4a4c5110a26 0x1a8c16b494b8c86 0x1f3c00a46a38cce 0x1cc43af47cf9042))) (q (q (w 0x9244a6c6250d0e 0x1a2e324868a929f 0xe624a8c1d105c9 0x1d4c3a8495389a6) (w 0x191e323866692ab 0x6d24abc4970c11 0x1d34336495983da 0xe12353c1a10d4e)) (q (w 0x1ff40da495b8d8a 0x190433a47fd9156 0xacc36786418342 0x175c30442b3870a) (w 0x144c2ed89588ceb 0x25660ca86090c16 0x14344aec5130b75 0x24a6494836892bf)))) (q (q (q (w 0xb924b0c44508f1 0x11fa4b1c1950332 0x16ea4b2c37b06fe 0x1af41b449678bae) (w 0x1b5e3ac86d68d7b 0x25ae20c89698dfe 0x217a4b6c7530dd9 0x230a4b7c62b0c4e)) (q (w 0x18124b8c8b50a82 0x24ac33249738bae 0x18c4316885e92eb 0x25e6316883092ef) (w 0x39234fc8d30d3d 0xb0e161846d02de 0x1a1c322866502f5 0x19160a9806a88db))) (q (q (w 0x18941b488d70ead 0x229435383028d0f 0x1f2c40380148607 0x25944b180148d4f) (w 0x39615d80e48f97 0x16e2469c62d1165 0x92246bc50d0a26 0x6540eb496388da)) (q (w 0x210409487bc83af 0x199c383876092f7 0x1d8647e817a8ccf 0x181a4bec62d1181) (w 0xb824bfc50f0a26 0x1c6a4c0c0f5053a 0x814198471b8eb2 0x261612b836a9307)))))) (q (q (q (q (q (w 0x29a4c3c7490e69 0x9da02dc05b00c2 0x14442c4427783de 0xd9c490832e8b13) (w 0x1a7e34f824a9243 0x19ac4c4c74b0c65 0x81c4c5c1a10002 0x17142fc498d8402)) (q (w 0x26463a98732931f 0x1c324c9c2050495 0x2162386c7330ea6 0xda24cac8bb05e2) (w 0x2340c2470d02 0x16b2319c6350c66 0x1d4c34146358b86 0x1e8a4ccc6ad132f))) (q (q (w 0xd7a4cdc2ef05e2 0x205a4cec1a90356 0x200a4cfc849040a 0x1ad24d0c7ff05e2) (w 0x6fc29146498c92 0x66c28684fe8d6b 0x268e355874e89ff 0x188a4d2c4cb0c25)) (q (w 0x15dc31149a78b82 0x254e26789529353 0x265c39949ab8956 0x16a42b589a68e67) (w 0x269e0a584ac932f 0x188a4d6c7310e41 0xb142f249af858a 0xa1c19749b18c46)))) (q (q (q (w 0x1c763a9871c9367 0x13dc2b049b58d3a 0x1cd43a4871e936f 0x26e62d4855d0e6b) (w 0xb424ddc6490659 0xdfc25949bd837e 0x1d2c37049bf86fa 0x1dea4e0c6c50dc3)) (q (w 0xbd442f49c384ae 0x271e22184b2938b 0x11fa387c7490e1d 0xe623a4c02f0066) (w 0xeec23c49c988ce 0x11a41e483989397 0x273e11a835c939b 0x179a4e8c27d05c9))) (q (q (w 0xb06302860b0582 0x274e42b84f710b1 0x18124cbc9970ab9 0xc924eac5370b82) (w 0x7dc2a849d7856e 0x91a4ecc6050c12 0x7a40eb49db91c6 0xb944efc2e113bb)) (q (w 0x1e4c3c3801493c3 0x1e4e15f836e8f0f 0xe1400089890d89 0x262615c82a48d8b) (w 0x278e2ca859309f9 0x279630f82c50bd1 0xb020d1c1a30029 0x16ea4f3c6050a26))))) (q (q (q (q (w 0xa7c17249e989ea 0xb9c29b860693d7 0xcea4f6c2d50a3e 0x250c0d049ef853e) (w 0x27c611a836e9287 0x188a4f9c2510b41 0x192419749f588d2 0x27e62a7860493ef)) (q (w 0xe6227ec50d09f9 0x218201ec1ad007a 0x13ba4fdc6290c62 0xe4c27149fd9252) (w 0xf7425744e189c2 0x124448344e389a6 0x280623585b893ff 0x1822501c441095a))) (q (q (w 0x11fa0fbc60503ee 0x102c05549cb9396 0x1d1c2774a05880a 0x48c25a8a0782ee) (w 0xffc2564a098956 0xcdc0a74a0b8966 0xa7c2df4a0d819a 0x28463a98660941f)) (q (w 0x17e2509c93b02f1 0x170c474c62511d2 0x285e47584ee942b 0x128450cc96d0eb5) (w 0x18a425d8a1b8c4a 0xf441eb86c4943b 0x287e49d833087a3 0x12b4255806707cd)))) (q (q (q (w 0xb4c4a5817a9443 0x289631583669447 0x289e15e85b50bc9 0x28a62b0832b0b5d) (w 0x28ae01383bf0089 0x236c376ca110dd9 0x1892508c13b094a 0x28b6398875f8ebe)) (q (w 0x28be1ea812b0949 0x1c8639087310de1 0x28c61ea85610942 0x5e4519c74709e5) (w 0x5da51ac0890846 0x8c0224a378252 0x1292011c0b1015a 0x24d42774a398976))) (q (q (w 0x5e251ec4a31477 0x264333c6250cce 0x290614f85ba947f 0x9f447fc8ff05a5) (w 0x29164b484149487 0x5da516ca2d0db5 0x2243b04a4791fa 0x5dc4a582d29493)) (q (w 0x28ce51981769297 0x13ca525c21d13dd 0x122c2774a4d8842 0x2946137836e949f) (w 0x1d4c3adc75b0c49 0x13ba52ac75114a7 0x132c50b4a578e02 0x296e06389e094b3))))))) (q (q (q (q (q (q (w 0x206452ec34d0f55 0xb8a52fc4bb097a 0x184a530c1cb0622 0x1b3c1c24a6394aa) (w 0x1d443a98a568d9f 0x295e07e87888ea3 0x242a532c54b0c0d 0x19243b14a67843a)) (q (w 0x11da534c6250666 0x1b045124a6b8752 0x1b0c3524a6d8e12 0x11dc01884788d4b) (w 0x1204535ca6b14df 0x29ce189860a94e3 0xb7c170802f03ad 0x29de09d8a6894eb))) (q (q (w 0x1cfa478c8f10bf5 0xe142e986cd0dfa 0x29ee18582de94f3 0x16ea53ec0cb05c1) (w 0xe1253fc5db052e 0x294c35646c98d92 0x1812529c3310d5b 0x18a440c4a818a82)) (q (w 0x2a1618782e29507 0xb82543c5d70c45 0x4ec1994a898c02 0x2a3618a82e29517) (w 0x13c2547c39b08f5 0x18943ab87590dfe 0x285a3acc4bb0eaf 0x2a4e25a8a918902)))) (q (q (q (w 0x182c54ac1ed0aa1 0x2a6609d84a4952f 0x11dc23f80fd0939 0x1b3636683849537) (w 0x16e42df82bd0bd1 0x2a7e3a482e2953b 0x147429181df0a7d 0x2a862c5881283bf)) (q (w 0x122c23c80f70f11 0x18a450b4aa38902 0x25a42784aa58976 0x108c0448aa7882e) (w 0x4ac52e88009553 0x19940bc4a5d8276 0x106436dc6db0e62 0x27041c247318112))) (q (q (w 0x25ae4b584f29383 0x1bca555c3691005 0x119c25546f38e0e 0x2abe0a684b2955b) (w 0xcba536ca6d09dd 0xbfc52b46ad8d5a 0x29aa4d0c8031342 0x188c40c4a5788d2)) (q (w 0x128a558c4b50976 0x185a50cc6251432 0x2240bc49a39346 0xb8401782de9567) (w 0x2ade1878608956b 0x244a27fc38109fd 0x30c072491383d6 0x13f60cd84fc81cb))))) (q (q (q (q (w 0x752155c1990555 0x144c2f241d5832a 0x179e28985e68bcb 0xaa2280c19b0a01) (w 0xdfc22542a98332 0x87e0cb821e8897 0x892110c1970441 0x65c1114225832e)) (q (w 0x7660ca81d88447 0xa9a1d4c37b0751 0x66415242a78332 0x24462898910854b) (w 0x161a2f4c5130bd1 0xdf41f345878a22 0xf961be83e487cf 0x23d21f4c37d07d1))) (q (q (w 0x143c2a848f586fa 0x161628885848aa3 0x247a2a9c50f0aa5 0x144c4e6491f8332) (w 0x278e0cd89e2939b 0x2792513c513144d 0x63c10649e588d6 0x24560ca8914841b)) (q (w 0x174a29ec5070a79 0x18c427945d38a16 0xe861b983a09573 0x83a1edc37507b5) (w 0x141c29f420f831e 0x175628585d48a7f 0xa422e8c50b0ba1 0x64414742918322)))) (q (q (q (w 0xa360c8828c851f 0x15ca2bac5090ae9 0xddc21c45738a12 0x10ee1bb843a8873) (w 0x71a105c18f0415 0x6340e241c7831a 0x13e60c984f8838b 0x298227dc19309f5)) (q (w 0x6644c44a6181f2 0x24360c8890c9313 0x2632181c7f70605 0xdd41e8498d831e) (w 0x27f631889fc87a3 0x255dc62b0d0d 0x18fc000463d8c7a 0x18de31b80008c7f))) (q (q (w 0x231cc6390001 0x19ac0d040018c76 0x19ae33681a08c77 0x682336c66f0341) (w 0x19cc0d0466f8ce2 0x19c636383848343 0x18921c2c6cb0709 0x1d4c32c46258ec6)) (q (w 0x196e383865a8cb3 0x19da32ec6c30cb9 0x1d2c33d46738e96 0x18de3a686368cef) (w 0x19c2335c74d0cd5 0x1d0c31c46718e9a 0x19b63a1866c8c73 0x233dc7430d91)))))) (q (q (q (q (q (w 0x1cbc33740018e5e 0xe1639783848cdf 0x1bea361c6fd0dc9 0x1bf431e46c78dfa) (w 0x1b2637e86cc8c7b 0x1aa234cc6b70d31 0x1adc31f46a98d6e 0x6560ca80148c7f)) (q (w 0x520d3c1a70029 0x62c00a419b8336 0x65e0cb80148317 0x520ccc1990029) (w 0x1f6c00a41a5834a 0x1b2e3f280148d6f 0x52366c7e90029 0x1fc400a46e58fea))) (q (q (w 0x1bf63d480148df7 0x52383c7f90029 0x1c0da40158fda 0x3600681b4800f) (w 0x6d2008c0110369 0xde427c41b58fba 0x13ee1bc84fa89f3 0x13ea27cc50509f1)) (q (w 0xe0427e44fb8a0a 0x140628685008e5f 0x289a3a1c50d13c5 0x144c4f2474b88c6) (w 0x66e1c0819a8e9b 0x1ada0c5c7d90315 0x21a436546b786e2 0x6d643581b48d97)))) (q (q (q (w 0x1b92366c86f0d99 0x21dc37d46e590f6 0x1bf63da86fc8df7 0x52383c87f0e0d) (w 0x18ac1b2401590e6 0x1d4e314875886cb 0xcba3b1ca570b71 0xb6448f47a98262)) (q (w 0x3400381988fb7 0x1f961ea84a68fbb 0xf5450d47e98276 0x1fc61ea8a108fdb) (w 0x1fd629c853b1285 0x27823fcca550c2d 0x88a434c0050196 0x33c435c33b0466))) (q (q (w 0x192c35c486f8016 0x2796360836893c7 0x1a5a50dc6ed02f1 0x2240bd4a278c7a) (w 0x28062308a0094ab 0x2af62dd84630b7d 0x28ba55fc6db0835 0x161a560c8fb0de6)) (q (w 0x130451745878472 0x2b1609d832e9587 0x105a563c4f50b7d 0x1841114ac9945a) (w 0x2b364f1836a9597 0x1b9a509ca130661 0x1c3534acf8c7e 0x16f2568c00d0022))))) (q (q (q (q (w 0x2b5613e8ad38862 0x22436dc6db082d 0x9f42188ac695af 0x27a613e89e8958f) (w 0x12aa479c27d11e5 0x79c16f4ad98886 0x2b76223847e95b7 0x106256fc3a708fd)) (q (w 0xf42042c085073e 0x278c5124ae1886e 0xc6418f8ad095c7 0x278c1b34ae5901a) (w 0x2b9e495841a93c7 0x185c3d485a70945 0x169e2d386168f53 0x2054574c5c30ff1))) (q (q (w 0x192c17f891a95d7 0x2bbe073847c95db 0x16a2578c27d1205 0x1b2438b4af38b82) (w 0x2bde31f871895eb 0x14f257cc9910b51 0x1a9a57dc66b0e2a 0x2bf623c8a6f018e)) (q (w 0x2bfe25584ad00ce 0x8d413d4b01887a 0xb9c1b3427b86de 0x2c161738a249607) (w 0x188a583c12302ed 0x2c262f085878b0e 0x11e2585c5e10c45 0x17043044b0d8862)))) (q (q (q (w 0x1ea2587c61705ce 0x128a3d4c4c10262 0x21a2588c12b0982 0x25b4517486981a2) (w 0x179616285e49627 0x11fa377c9870ddd 0x17943114b15805a 0x2c5e36883a08bcb)) (q (w 0x15d252eca5d0949 0x158458cc55d0456 0x2b464068ad09637 0x20424e0c9c10875) (w 0x741d04b1d8b16 0x13dc2c6880e8743 0x20441ea856b0aba 0x79429e4b1f8aee))) (q (q (w 0x200a590c8e90bea 0x136c1cc4b2386ce 0x9d455544d989b2 0x2c963b48aab84a2) (w 0x2972593c4310fd9 0x19043964a5d8de6 0x27d623389f48e5b 0x1792594c26d15a1)) (q (w 0x28a42534b2b93ea 0x105436883a0965b 0x121c2738671082e 0x1b462e18a628743) (w 0x2cbe1cd843108ed 0x11f423b80cb0895 0x2cce2e186169663 0x15ca59acaa11021)))))))) (q (q (q (q (q (q (q (w 0x13dc58d45738e52 0x1c74409858d101e 0x25431f4b1b8eb6 0x25545998b1a966f) (w 0x1ca440b83d50eb6 0x2cd43ab841f0cf6 0x201440584870906 0x206258dca17102e)) (q (w 0x118c5354b1f963e 0x26c4311838f13ea 0x20344038b1f0b1a 0x1d6c38e88190b46) (w 0x204c58d84bb096a 0x4d4371843a9637 0x25b420f84a5070a 0xf543f6875b0eae))) (q (q (w 0x120c58e88051016 0x205c58d8813090e 0x9d41b58802963b 0x103c28e4b1f84a2) (w 0x241e1d38906966b 0xa3a58ecb1d142d 0x8a4198832d027a 0xda417c82f10342)) (q (w 0x1894360864906ce 0x20044018ad103b6 0x297c1ad835706b2 0x206425e87ab0f92) (w 0x1a543648b1b0976 0x202c40b8487070a 0x2c7425b84b9100a 0x17ec15a85d29673)))) (q (q (q (w 0x2cee21f85b88ba7 0x16344094b3d88d2 0x2cee2ee8b3a967f 0x2c8a2e9c5d30be9) (w 0x1894360881906ae 0x5fc01d811e9683 0x268417f8789092a 0x2d041ab82e71006)) (q (w 0x145c20a84230ed2 0xeac1c2873d0ba6 0xf542ae8b3b0732 0x15dc2bf881109fa) (w 0x202c40688070ad6 0x12dc25c8815100a 0x12ec40c84bd0f56 0x1d6c38e875d11ba))) (q (q (w 0x268640788fb0dba 0xda45a0c41d13e5 0x200c2fa853709e6 0x268455883570b82) (w 0x23ec36088dd0e0a 0x204c59f86250eba 0x206425e87ab102e 0x2ce458d8b1d0976)) (q (w 0x177e2ef85ba9343 0xe4c58dc58b1441 0x1b2258ec8070bca 0x2c8259cc1a10842) (w 0x17925a1c75d11ba 0x2c7658e862308c6 0x2d0e33887151685 0x13325a2c2cb0519))))) (q (q (q (q (w 0x16e237cc67b0df2 0x30421c4b478862 0x2bf25a4c5ab0b52 0x12b41f183dd0922) (w 0x2d2e40688070956 0x12bc22281470d4d 0xd3c0064b4d8956 0x18541178368969f)) (q (w 0xdba5a8c2f90342 0x2d560c18b5384ea 0x108c3b48b511006 0x132c3d587c91016) (w 0x1441ed4b5185ce 0x13dc5abc419082a 0x1b845a88b490a2e 0x19ec364895b0da6))) (q (q (w 0x170c2fa853b0a72 0x1b04402880b142a 0x1d7446e89870c4a 0x23ec36e875b12aa) (w 0x2a228bc4c3098e 0x5fc2488b518806 0x11fc07480270f12 0x20404780e70c7e)) (q (w 0x1084367817902ee 0x202c4068807083a 0x130c26387c9100a 0x13cc00b84cb0f56) (w 0x1a9c57e8a350ed2 0x12b409180670286 0x1eac25a84430956 0x145c4094b598996)))) (q (q (q (w 0x201440584211686 0x13cc2e184c3098e 0x202440b8b59102a 0x1c1431286691342) (w 0x10440bc451791f6 0x12bc09184f31687 0x203c27b855d079e 0x15ac2bb88110b1a)) (q (w 0x189433484b5163a 0x23ec382875b0e3a 0x268440485171032 0x168258ec8130b46) (w 0x162c510857f1556 0x1b2439f85d30a6e 0x12d4402880b100e 0x2a22e9c8191012))) (q (q (w 0x11fc24e802702fe 0x204073838d0806 0x162c0bc81771442 0x13143d581430d4e) (w 0x204c3b485d3089a 0x1074210841f0846 0x2bf40918817100e 0x12d425684ab00ce)) (q (w 0x13cc40488150886 0x23743828517163a 0x1d7447d86c10cd2 0x2b7a28bc9a10c4a) (w 0x241c5a645d38202 0x202c40783a1079e 0x122c3c48483100a 0x1a9a1d0c4b50902)))))) (q (q (q (q (q (w 0x201c5a589ff088a 0x241e1f183dd101a 0x11f448380fb1699 0x13dc4088b570736) (w 0x19ec36984e70742 0x121c24188051016 0x12d4240848b0f12 0x132c3d584c71012)) (q (w 0x23ec4c386dd1692 0x170c4ad86e10eba 0x121c402880b098e 0x39c0bb43a18906) (w 0x241e59f880e8da7 0x1474555c39b08f9 0x16a409185ed0da6 0x28841e78431095e))) (q (q (w 0x17942b5857f0aba 0x120440b88071602 0x2b7e40884f70b46 0x2bf61fc83ef0ab9) (w 0x18943348adf1011 0x1c743ae89870e1e 0x241c55088130eb6 0x268425a83a11032)) (q (w 0x2bfa1d0c8170a2e 0xe8440a49078886 0x12d428b8481120e 0x285c1d0c9a11012) (w 0x2b7e1d184768a2f 0x1eaa57fc7510c2d 0xe6431984d1024a 0x11c2568a0b012a)))) (q (q (q (w 0xe6c35381230836 0x11e423b8a6f0da6 0x201440688071546 0x5ec20884810f92) (w 0x120423c80e709e2 0x202c309856d12b6 0x19a42418487100a 0x1b743ad89550c4a)) (q (w 0x11dc1d188fb0e0a 0x290c2de4b1d8902 0x2a72521c5c10be2 0x290c58e84fd1402) (w 0x3f43ff8aa11022 0x110c483847901ce 0x2034403860f15d6 0x268440484810742))) (q (q (w 0x205c28b848b0f12 0x290e119821e8743 0x16ac5a480c1159d 0x11c2f681c30b52) (w 0x1a9c3ff851d0a46 0x11dc53780fd0736 0x1f244028aa308f2 0x122c3c484830902)) (q (w 0xf4c2b8855c9547 0x18fc31986cf0c76 0x1a9c14481bd008e 0x11f407e80fb0ffe) (w 0x147428f839b073e 0x16a42d785ed0b8e 0x202c5518431088a 0x121c24087c9100a))))) (q (q (q (q (w 0x122c3c488090906 0x1c742c6880f09ee 0x1d743ad870f130e 0x145c40a858b1022) (w 0x16821e9c9a1102e 0x186c04486c1164a 0x13f42dc87610c4a 0xee41de83a30b16)) (q (w 0x11e423b895301ce 0x20641e98443120e 0x120440688070742 0xe8628b89a11012) (w 0x204a1e9c147138d 0xf8c25743a18742 0x39408e4517829a 0xcec1a582228ae3))) (q (q (w 0x26861d3847c920f 0xcec551c2b90551 0x2bae4988176959f 0x185a58ec27d05a5) (w 0x2d2e5128b258be2 0x2c32437c0d110dd 0x10c42d64b4d81ce 0x12ba5adc27d16af)) (q (w 0x25b45884b5d879e 0x2d862bf85e496bf 0xe625b1c29f05bd 0x8325b2c4d509a2) (w 0x11f2106c66d0cfa 0x18442ae467d874a 0x2d9e2bf86228c23 0x12bc21883cf132d)))) (q (q (q (w 0xadc1554997895a 0x11f25b4c2e505c6 0x16825b5c3a30926 0x182c30d82e7163e) (w 0x204c3b485490c0a 0x285c20e84230902 0x1c141d084b509e2 0x2c7e31286c111f6)) (q (w 0x2db6249848f0731 0x268210fc065043d 0x12641cc4b6f8202 0xc841b744998936) (w 0x119c20288ce96e3 0xe3c2a482c0919f 0x2dd62f3860896e7 0x182a5bbc2bf15a1))) (q (q (w 0x2c7c4a94b798642 0x11f429682e2963f 0x12b25bdc0fd0c16 0x118c58d4b7d8286) (w 0x201c16086050726 0x23c3194b1b901a 0x2dfe3b08a47017a 0x16bc1f585c912b6)) (q (w 0x10c41cc80e70b52 0xe7423b8b0108fa 0x14dc28e839b073e 0x20344038b731636) (w 0xe843e488051016 0x261c38784f71032 0x205459f880f0eba 0x18445a44b019022))))))) (q (q (q (q (q (q (w 0x1b84308c1df081e 0x130c364895b0e2e 0x13cc50b8421083e 0x1c3c32586ff09ee) (w 0x1d6c38e875d130e 0x203c4098b010902 0x20144058819167e 0x202440a83a10bd6)) (q (w 0x1472580caa11022 0x10c41cd85a913aa 0x291c073847908fa 0x1c3c1d089970246) (w 0x1d6c38e875d130e 0x27562c6880f09ee 0xbc0f482db03a9 0x204a0eac47d0a6a))) (q (q (w 0x2a844088b0113aa 0x181a16dc8151012 0x1b3a4eac5e30612 0x16a4210863f08a2) (w 0x285c07580e9011e 0x291c0bc85c109e6 0x1f24402880b0c46 0x23ec323864b0dfe)) (q (w 0x204a58dc75d130e 0x1e240918b1b0afe 0x2db424b899707d6 0x1d743ad89870e3a) (w 0x120459f880f09ee 0xe844068b0105b6 0x20444038809102a 0x39c5bf42db9542)))) (q (q (q (w 0x256c1cd839f08fa 0x14dc1f584210a3a 0xb041cc84f10b92 0x10c423085a90b5e) (w 0x1c3c4c38b7314d6 0x204c325875d0dfe 0x201c59f880f09ee 0x1f24402880b101a)) (q (w 0x12d440888150742 0x172625a8a911032 0x7561d181d50c15 0x2a8416d8b1f0b91) (w 0xb6e404880d100e 0x138c2bd83390ad1 0x164427f45c987ba 0x2c063348ab28f13))) (q (q (w 0x2c6e3ae89870b51 0xa741724b1f89ee 0x2e06184860896ff 0x29ca5c1c2c50bcd) (w 0xe408f4b858a8a 0x14c2b686c4970f 0x15842ae839f073a 0x150440784f70a3a)) (q (w 0x1c3c38e8a391026 0x1d6c21984370de6 0x202c3f688fb0eba 0x20541d087c9100a) (w 0xb6c25d881107aa 0x16345354b898a6e 0x10c4160838f1026 0xe8440688070fda))))) (q (q (q (q (w 0x2e2416d84bb1022 0x204a160caa11032 0x2e2e1d08b898a82 0x2cb410484370c7d) (w 0x12dc52f86cf1002 0x1f24402880b0972 0x4ec1054b2d8ac2 0x10dc029863d0cfe)) (q (w 0x8ac59687ed094a 0x15842ae839f073a 0x2e2c40784f70a3a 0x1bcc38789870e3a) (w 0x201447d875d0eb6 0x20441ea88150f92 0x1f2629b82db1542 0xa1c3ff830f1645))) (q (q (w 0x182c2e082e70b56 0x13dc52f88010c0a 0x1ae44c38b3f101e 0x204440a864b0eba) (w 0x1f241d082db1542 0xf5452e88fa8f93 0x1f2416d8aa11022 0x10cc57042c18582)) (q (w 0x29762408aa48f93 0x2cb2160ca910581 0x13dc1ea839f073a 0x108400d8b2c94bf) (w 0x297c20a841b0a46 0x20441ea84f70582 0x1c3c4c3871d1542 0x1d743ad86dd0de6)))) (q (q (q (w 0xb6c59f880f11f6 0x261c3ae42c1902a 0x297e54485ba85b7 0x16fa544c5db1701) (w 0x254c5434ae18892 0x2cb613685a09647 0x15fc2cb4b818b06 0x3b40bb4ab19562)) (q (w 0x102420084aa9717 0x2e3e2698a86971b 0x2db25c8c0e708fd 0x29aa5c6c443171a) (w 0x11dc40383bd1712 0x2e4e20283989713 0x1bfc3238b59142d 0x2024240864b11f6))) (q (q (w 0x16f252ec2c114ba 0x20625acc5db0536 0x2ac43f64a5d94ba 0x2cfc27e85b90862) (w 0x175c406880716da 0x20441608a5d0742 0x2e345c74ab19542 0x2ac44048b8d96da)) (q (w 0xb04406880714ba 0x2d1c3f64a5d8742 0x2d1e40884fd1563 0x2e3e16c88ff0ffd) (w 0x201c409858b168d 0x206459f84bb0582 0x27042108758967f 0x1fb451c844f017e)))))) (q (q (q (q (q (w 0xfac2c5881107aa 0x176440985490732 0x202c4068807167e 0xe8416085a3100a) (w 0x2a9447d86f30976 0xebc4e047599032 0x2cfe2758415089e 0x16843b481ef1651)) (q (w 0x2fc59f841d0846 0xf543f6856d1472 0x15ac409858b1022 0x182c2e085db0c26) (w 0x1b7437987590c0a 0x192c47d86ff0e9e 0xb042d188051016 0x206425d8a5d0742))) (q (q (w 0x1da62218b888eb3 0x13f42df827d171d 0xb9c55088130b1a 0x11e407387690c16) (w 0x29741d088070886 0x1d6616087591012 0x1da6543834d09bd 0x204c2a08807168d)) (q (w 0xb0452e85d70c0a 0x2a1a405c3a10eb2 0x11044a983990afe 0x2a8440588089543) (w 0x15242c584fd0b72 0x203440388130a82 0x29743ac85d70c0a 0x2dda27ec3a10582)))) (q (q (q (w 0x13f425a8a870472 0x1d642eb81f70c12 0xb061d082c114ba 0x128a1d0c29f14e9) (w 0xc08144fd82ea 0x202e0f985508eb3 0x1a3e12c866b0d1d 0x29761c785e113b1)) (q (w 0x2ca62a5854103ad 0x16a42d782b10ba9 0x2c265848398967f 0x2c2e4a98b0b0731) (w 0x12ba306c5c10c19 0x4ec0be4b4796ca 0x2e260c3836e96ef 0x2b42381c70309dd))) (q (q (w 0x137a5c7c35506a2 0x6f428f4b95871e 0x48c0bc41bd8a76 0x2e66157890c972f) (w 0x17425cdc39b0a39 0x272239fc6c90e7e 0x3fc23c4b9d87fe 0x17642dc4b9f888e)) (q (w 0xa325d1c43f1743 0x11245be4ba58d2a 0x2e9e22f844a96fb 0x19025b0c39316c1) (w 0x24dc1984ba985f2 0x2eae13e82de926f 0x2e3a5d6c5e30c11 0x178c3034baf8a96))))) (q (q (q (q (w 0x9ac1388ae515a2 0x2b9430e86069763 0x233c3024ae58b02 0x24d42764bb38c46) (w 0x200409884bd094a 0x12041ab83430f56 0x18a440c86311006 0xc7c5c747ab883a)) (q (w 0x16843d58b8f8c16 0xf545d78bb115ca 0x204c40c858b1022 0x18b43148803102e) (w 0x288a3d5c8090c62 0x186c3024bb581da 0x2ee636e8722976f 0x286e0958a1b145d))) (q (q (w 0xb025ddc61f0c09 0x2b942d047ab8f56 0x18c44018baf1762 0x2064409862d102e) (w 0x117c5104ae58c52 0x2ec62bf85770732 0x1ffc39d828713ed 0x13dc15582e10b52)) (q (w 0x48c218844508e2 0x12ac40788111002 0xd0c2e08601095e 0x16342c5881506a2) (w 0x2c2c543862307fa 0x2b941e088cf1762 0x200c40b88131032 0x201c318862d0c52)))) (q (q (q (w 0x1eae3d582c1101a 0x182a400ca830581 0x2ebc5c74807863e 0x20043d586311006) (w 0x205a400c2c11026 0xb0616088010c5a 0x181c400c4690bcd 0x203e09884a29007)) (q (w 0x204601780cb0329 0x8b41fb84590565 0xace0ad815903c2 0x20c222cc4cb14d9) (w 0x86c19d481385fe 0x20661ea84a48437 0x13c24fbc48b1061 0x122c50b4a6d8846))) (q (q (w 0x4cc09b863e9507 0x2e3e17c836695cb 0x2ebe1b382b50c2d 0x2ec612982550c75) (w 0x2ef609a81390c79 0xd9a5dfc3f50ae9 0x9540d04bc185ee 0xae419d4bc384a6)) (q (w 0x4400687ce978b 0x108c3b54bc7904e 0x2f1e0038bc69793 0x12825e5c3d50ac1) (w 0x2f1a49ac4ef126a 0xc741b74bc7904e 0x18c447d4bcd84de 0xd4c1a78bc6979f))))))))) (q (q (q (q (q (q (q (q (w 0x7e41e5802297a3 0x242c5704bd38162 0x16ea5eac8210f9e 0x13ba5ebc29b0bb6) (w 0x4c44c14bd98dfe 0x2f76095817897b7 0x9225efc9530959 0x1c342d44be1836e)) (q (w 0x2f863458be08e1b 0x2f8e23b881108f9 0x12b25f2c3fd0855 0xcea5f3c39908ce) (w 0x3240cc4be985ba 0x12bc2308b9297d7 0xaf41524b938966 0x18525f6c5bf0b72))) (q (q (w 0xeec1d44bef8ade 0x2fce23f847917e3 0x110c2df4bf5888a 0x16e415e85be97ef) (w 0xa942df4bf98886 0x2b3a5fdc44317f2 0x282c5f34bfd8432 0x2ffe0e882e297cf)) (q (w 0x300619d833d0551 0xe624ccc9990659 0xaac1704c038746 0x2da40eb81ab03d2) (w 0x7040dd898a980b 0x302627b85a8980f 0x912605c97f114d 0xa1c1684c0d8d16)))) (q (q (q (w 0xde4282898a981f 0xf1c1de847c9823 0x305611f832c9827 0x193e31c864f00d9) (w 0x2fc260bc61f1705 0x2fc623f8479005a 0x2f9a4ccc9990495 0x259423f84790746)) (q (w 0x30664c885ae97cf 0x91419681b71755 0x2f7a5d5c68b0c92 0x274260dc3990882) (w 0x13dc44549d1836e 0x4b406a8158983b 0x4b627b85aa81ab 0xa9260fc5d71481))) (q (q (w 0xffc15c8569066a 0x15a2610c57b0c46 0x308e31184a9066a 0x3084612c37f16d9) (w 0x175c2dd85b901a2 0xa946118768984f 0x2cf461381b30a22 0x16ec2dc80d11842)) (q (w 0xd2c3ee47698bae 0x181448f82b70a1e 0x3443b4860903ee 0x175c2dd85b906fe) (w 0x11b6236824a8ed3 0x92a610c0ed0ec1 0x2643b0494d929a 0x253a613c0ed1847))))) (q (q (q (q (w 0x2a94428494f837e 0x1eae4de87aa9853 0x1f02615c4430b71 0x13ba616c8450252) (w 0x7bc3034c2f8996 0x30ce33481789863 0x189261ac2390ad1 0x18f433f49bb9376)) (q (w 0x1c3724c378416 0x1a61cc8a3001a 0x1f7261dc26104ba 0x89261ec26104ba) (w 0x1c3e942258466 0x76261fc83f001a 0x30fa0ecc24f0b2a 0x443eb4c3f8022))) (q (q (w 0x310642a8007001a 0x310e2dd8abd1221 0x17e2536c4cb14d9 0x282c1f347038e06) (w 0x8e43114c458966 0x7bc0f4824e988f 0x12ec25e87c69893 0x31363a185ba9897)) (q (w 0x1e0a627c3930855 0x1e52628c7c50916 0x154a629c8910916 0x12f43d74c559826) (w 0x316636b841698af 0x105a62dc3d50829 0x111c5f94c5d87aa 0x76662481d898bf)))) (q (q (q (w 0x1bc2630c39b0835 0x2b9e250839b15ce 0x1a631c1cf05c9 0x13ca632c319063e) (w 0x132c4494c678846 0x1dfa625cc4b0f6e 0x16343974c698846 0x13dc4144c6b8b16)) (q (w 0x2b4e2e08ad298db 0x40a637c31f06dd 0x2a52638c47914de 0x31ce3038609078e) (w 0x179c234838f152d 0x51c2574a9798e6 0xe3c6274c7587c6 0x10b41c6842e989f))) (q (q (w 0x10be2d984fe885b 0x2d1615780b91689 0x2b2263bc2c51351 0x19c0a74ac987aa) (w 0x16842c6855298f3 0x31ee3188a168aa7 0x181a63ec1ef0b41 0x109c1cc4c7f863e)) (q (w 0x320e0a484ac9903 0xea2386c70d0a39 0x32162258b31000a 0x2322643c2050abd) (w 0xb7a644c6290c5a 0xbbc5664c8b861e 0x23bc3af4c8d8c62 0xc3c30548ef89ee)))))) (q (q (q (q (q (w 0x984185836e991f 0x324e06882aa9923 0x154264ac2bd0b6a 0x22f264bc3c30b1e) (w 0xaf416f4c9987aa 0x11dc1de8a6a9937 0xb7c06482aa993b 0xea423e4c9f85c6)) (q (w 0x11ee1d4847a9943 0x328e01b80fb023d 0x319400680110029 0x319618f83191136) (w 0x329623b83bd0c15 0x329e25a84ad1895 0x47c01983bf0085 0x9ac5e34ca988fa))) (q (q (w 0x9bc5e34cab84e2 0x2640bd4cad84d2 0x1b3c046863e995f 0x32ce03d835c9963) (w 0x1d0a280c3810a01 0xdfc40847438702 0x305e2358c169023 0x2f3254ac50f1529)) (q (w 0xdf45ce4bcd830a 0x32d63158368973b 0x1f725c0c4251701 0x40463147dd8022) (w 0x2dce1c88b7298c7 0x30425c7c627171d 0x18c41b34c118326 0x32962498ca4996f)))) (q (q (q (w 0x28824ffc00913fd 0x235c54e4a21928a 0x27061bb89c0953b 0x1cfa52ec39714b9) (w 0xdfc550473f8a16 0x2e4e4df8b929543 0x31ca61bc18f186d 0x189c50a4c7392fe)) (q (w 0x2ebe3158bae942b 0x1fd2603c18d180d 0x1f465947f58a0e 0x274001809e80fb) (w 0x27e0da87dc813b 0x26ea3eec00b17f9 0x20fc61f4bfd8c56 0x2af42f485ba987f))) (q (q (w 0x2c560148b149967 0x53a65cc1cf16d1 0x93a65dc003000a 0x13dc28f4cbd844a) (w 0x132c38284ee997f 0x330e21187809983 0x2b42662c2b905c1 0x75a663c30b060a)) (q (w 0xb8a664c2ab000a 0x7446394ccb8052 0x333e06785be999b 0x16ea668cccd05c5) (w 0x79c64f4cd38a62 0x335e2a0860699ab 0x336630382bd05c1 0x1c00680110e0d))))) (q (q (q (q (w 0xf2c0224cdb914e 0x337e07e82e099bb 0x1582670c29f1885 0x73439747218e42) (w 0xa7c5b18ce39966 0xe840f38b6299cb 0x228c2e188aa99cf 0x440cd48ab914e)) (q (w 0x33a62868007001a 0x652675c293013d 0x33b60da800d0022 0x22fa677c4630bcd) (w 0x20c2678c8c30b86 0x110c5374cf38b86 0x49c092863e99eb 0x33e6075863e99ef))) (q (q (w 0x2aba67dc149095d 0xd246754cfd87c6 0x15a2680c33b19ff 0x1b40ae47898f12) (w 0x2d8c01782e080db 0x33ac1704d03853e 0x2722017c02f0396 0x11e423f89650776)) (q (w 0x332e0158cca9393 0xf0e1e183c10c15 0x341614f82930bcd 0xb82683c3cf0965) (w 0x7346754d0981fe 0x283a685c2e105c6 0x189c5744d0d88e2 0x128c569861695d3)))) (q (q (q (w 0x192c379874f15a7 0x200c6474d0f91f6 0x182a689c54b1a23 0x151468ac6071002) (w 0xa1c1694d17863e 0x31fc18c8ce885a7 0xc4c6744c7f8c0e 0x1a44e34d198612)) (q (w 0xc94304406580ca 0x3400887869a37 0x34763cc80070f32 0x5268fc2db0b59) (w 0x226c008800d000e 0x348e47e89089a43 0x34960088007032d 0xc3c1858ce91965))) (q (q (w 0x34a61fe85a09a4f 0x1eda14ac29505bd 0x5e44848d2b8252 0x321c39a85aa9a5b) (w 0x34be143873589ee 0x1cce2d587330489 0x92c29184130ac1 0x1ac44718711135a)) (q (w 0x13dc0df8205065a 0x162c56886cd1a42 0x30fc143858f0b1a 0x27c4b38c390686) (w 0x44006800719d2 0xd441aa85eb1816 0x34c416f8bc69a63 0x27c0088007032a))))))) (q (q (q (q (q (q (w 0x6d42f58c0b001a 0x1efa698c35106aa 0xcb419782050252 0x34ce69686611272) (w 0xe642128497030d 0x18742f085a10786 0xd5c00986070c16 0x9c42a58c6f035a)) (q (w 0x175c3034d359a62 0x31bc49281869a6f 0xd5c69882710a96 0x34ee4b484ec9a73) (w 0x4c444784f71111 0x192438d83310ac2 0x13b269ec7090dfe 0xe6269ecd3d097a))) (q (q (w 0x17842d083c3084a 0x152c13881ad0c3a 0x21cc30383c39a62 0x34c42a58d390b16) (w 0x34ae09d8d2a9a7f 0x34f2532ca651a61 0xb041ea8481040a 0x1f843e986fd0c16)) (q (w 0xe242c7841d1442 0x1684004837f001e 0x187c30e83c30b1a 0xd0c69c8d3f14ca) (w 0x34d4138858b06ae 0xf0e698854b1a6e 0x6fc64389b505a1 0x26d62c78ad08fa7)))) (q (q (q (w 0xf0c18f83190b02 0xa1c27b87d294cb 0x1f4c1a18c3e8fa7 0x1b94532858d0d9a) (w 0x440038d2112ce 0x2f1c674800d013e 0x14442b585770b02 0xc7c187831905ce)) (q (w 0x114c57a45778786 0xec40f1853f07e2 0x148c2b085af0b56 0x8143e982450a3e) (w 0x26b438888e309ee 0xb4434e89910d42 0x319234ec1bf050e 0x30fc350c69d0b16))) (q (q (w 0x1b344b38c390686 0x17ac0cc86cb0d6e 0x33a41878bc705ce 0xf0c18c831f036a) (w 0x259c3508c388fa7 0x17ac19486a1923e 0x33a41878bc705ce 0x29961e18319063e)) (q (w 0x225c5328343107d 0x1f4c003850310ce 0x1f4e1e1831f0632 0x225c1a186a1187d) (w 0x1f4c006850310ce 0xc3c5e382e70bd6 0xf0c18c831f19d2 0x137c61588a28d43))))) (q (q (q (q (w 0x162c69086230d3a 0x2f1c17385eb06ae 0x140c1ca8ce9061e 0x30fc1cb889710ce) (w 0x1a8400885130686 0xf0c18c831f0aee 0xc7c18c89b50b1a 0x163c16043c38786)) (q (w 0x206c102882a8aef 0xf0e1aa83c28d43 0x2a0a3e9c62d0ead 0x29963c689b58c5a) (w 0x1f82541c9b50f41 0x4400386fd097a 0x18b44764ad1801a 0x319609587ae95eb))) (q (q (w 0x34c60df80ed0f35 0x1b3269acc5d1055 0x225c0068011000e 0x30e60088c389a73) (w 0x22ca606cc0d0c49 0x12b269ec831037e 0x34fe2218a0b1392 0x35061de83c71195)) (q (w 0x350e1dc83c11195 0x280446585271939 0x271c6a08399173a 0x110c2568a0b137e) (w 0x351e04c88e69a8b 0x2e2a6a4c0990835 0x17044f44d4b8252 0x1c3c2fb890f0a3e)))) (q (q (q (w 0x9224f4c8dd0c86 0xbbc1b34d4d8132 0x3dc07d81969a9f 0x354e2a288069aa3) (w 0x35564fd85e312ed 0x2dda4b1c09912c5 0x23431e4d578132 0x174434c87409ab3)) (q (w 0x1812147c2b1051e 0x216a2e8c5130a1e 0x7bc13c47419386 0x356e31788c09387) (w 0x2b405481f104f1 0x357e1788acc9abb 0xe041bf838b1539 0x17242c9821e9ac3))) (q (q (w 0xa7c2de421f8ad2 0x1d0c2b382229ac7 0x24de49b84a49acb 0x4ec6b3c08702f1) (w 0x35ae3608cb69ad3 0x32da6b6c4c30d91 0x130c3674d6f85fe 0x121c5264d71898e)) (q (w 0x35b62638d6c949b 0xe626b9c5a3193d 0x29f42df4d759406 0x26b42af4a7d8542) (w 0x1d3c5928a169aef 0x19046b88b258c96 0x1bfc5c78367149a 0x2c9448d4d798c96)))))) (q (q (q (q (q (w 0x1ae46bc491b8c96 0x113c21d4b258c96 0x35ee09b86329af3 0x1d822b9c66d0ae5) (w 0x1fd428f4d7d81ce 0x360621887e89aff 0x12926c1c4230ead 0x2b4a2acc6190ab2)) (q (w 0x5f2569c95512da 0x1d5a6c2c3311276 0xc643044d878996 0x3c43194d898bb6) (w 0x641d986c49b17 0xfdc024845d016a 0x5dc27784f10c2e 0x1d3c0ad815902f2))) (q (q (w 0x1aac32d86470e0a 0x4a4265832f0d66 0x12ec57540498c52 0x278a05ac6290276) (w 0x18bc6af43f785ce 0x357e318868688bb 0x2e2a6c6c6ed145d 0x278a6c7c6b90cbe)) (q (w 0x12f44074d918c62 0x175622985d49b27 0x1ab25abc5c116ad 0x9445664d95850e) (w 0x13c458087089b2f 0x1acc3238d4a9603 0x366e49c89b29b33 0x14fa6cec0f102f5)))) (q (q (q (w 0x367e28f85230762 0x16ec6d0c2c51965 0x92c0ba82d69b47 0x35ee0998d7a9b4b) (w 0x3bc6c54da78c76 0x36a624384ea9b17 0x26ea6d5c4bb0c2d 0x36b613e89bb840a)) (q (w 0x17562d585d50b5d 0x35626d7c54518fd 0x7fc1224d598126 0x29a40ba824a9b63) (w 0x3441524db3840a 0xb6e16d85aa9b6b 0x92a6dbc61d0b75 0x23f40be4db98132))) (q (q (w 0x1644280853482fb 0x240648082469b77 0x2b4e25d813b15a5 0x2b4a6decd6d1785) (w 0x2a62569c13b128e 0x1ba42464dbf87aa 0x1094640448d8ce2 0x3206102832c8dd3)) (q (w 0x2e626e0c29714e9 0x2e66198832d017a 0xf6c1ce84210829 0xfda6e1c6d50d9e) (w 0x39c46d4dc58c62 0x31cc15e8a969b8f 0x372e578832e9b93 0x202a6e6c4f70b5d))))) (q (q (q (q (w 0x202e33a8d37078e 0x178c2a883c70c11 0x22c20b4dcf93aa 0x177e14b85de9ba3) (w 0x1582396c72d0ae9 0x367a6e9c75b0e3a 0x375e3208dd58e32 0x376615c82bf05bd)) (q (w 0x19a46edc0991211 0x377e6ac8bc29bbb 0xb8a6f0c1c9193d 0x378e0bd81b701ce) (w 0x8c43274de58496 0x3a407583fb0096 0x28dc0ad83310c32 0x19a432e864912aa))) (q (q (w 0x12e09487090e02 0x1eb20adcc2910c1 0x289c148423185e2 0x232425d88908523) (w 0x193e47384f287f7 0x340232ec42315e9 0x95c3434701828a 0x30a60408760944f)) (q (w 0x4fe31c8655027d 0x28fa31cc1fd08d9 0xb9c57146558246 0x2f1c2a5882c95c7) (w 0x64405e82909bcf 0x2f662408bd88523 0x291a6f4cc230581 0x153c3054deb81ce)))) (q (q (q (w 0x330c3ab4ded8732 0x37c6211877a9bdf 0xb02503c12b140d 0x1ae44c24df38132) (w 0x12ec3fc49858c96 0x266c409878a9beb 0x266c4e2878e9027 0x37de3ef813e938b)) (q (w 0x34960da800d1a49 0x37e62f1831b0c11 0x37ee008800d02a1 0x113c1f680931961) (w 0x128c2528bdd086e 0x285c4b683b30cd2 0x12f43ad87570c4a 0x21c3bf4cb18256))) (q (q (w 0x9b4139809e9bfb 0x21c43f58cb084db 0x37fe45c87bf1132 0x228a503c4bd140d) (w 0x228c61c4e0191ae 0x380e6f888ec9873 0x381612b808b0d01 0xb7a703c2f113c5)) (q (w 0x1c0068e09832a 0x3836045876e9c17 0x1fb2707c0e71845 0xf5451c4e118976) (w 0x1e0425d87709473 0x11be23780e49c27 0x38563e0812b1119 0x1d4a70bc6330e4d)))))))) (q (q (q (q (q (q (q (w 0x24641234e198846 0x1dbc21187d29233 0x12f46c64e1b90be 0x223445b809902f2) (w 0x286a6c6c7c11c2a 0x32c445f4e1d897a 0x21d444687ef113a 0x37ec19d4e1f8f82)) (q (w 0x13143674e219a4a 0x1fb44384e238992 0x13c2712c37710c6 0x2f841714e27896a) (w 0x38a670782e297c3 0x291a715c66917b9 0x39c5f04e2d8276 0x28da5f0c7610c4a))) (q (q (w 0x1ab2481c27d1206 0x73464f4e2f84fa 0x38ce1028a529c63 0x38d628585070be9) (w 0x1ae47118ba906cd 0x23b43258a170842 0x18c4513876c9753 0x6dc17382e29c6f)) (q (w 0xda271cc24906d6 0x15043054e3b8c62 0x25b41f684a49c7b 0x12e43ad87571c7f) (w 0x390e6758a749c83 0x3882722c3470019 0x13942584e21813e 0xdfc1c5837d0712)))) (q (q (q (w 0x392655288329c8f 0x382a725c13b1035 0x6647044e0b813e 0x39360f582e29c13) (w 0x24924cfc99f1175 0x39461918e4f8a96 0x381a5c3c311170d 0x194c0794e078c62)) (q (w 0x18c425d891a9ca7 0x63c0c6824a9cab 0x39666c58bb09caf 0xc1e183829719bd) (w 0x2afa72dc0df0235 0xb5a72ec37306ea 0xe408c469f8d3e 0x39861ea87be9cbf))) (q (q (w 0x3032731c40b0151 0x10846d44e65836e 0x12943e484a29b53 0xc6c2ed86088f93) (w 0x39a6027863c9ccf 0x2ea2118c2310f89 0x1ca42ba4ba984a6 0x1c00886fa9cd7)) (q (w 0x21d44a14e6d801a 0x222a737c7ef113a 0x303a738c8bd0976 0x247a60ac287182a) (w 0x39ce2dc85bb01a2 0x36e2726ce4d023d 0x1a2c0df8e75840a 0x29746f64e778c4a))))) (q (q (q (q (w 0x39e61a588349bdb 0x29da2edc5db0c0d 0x9f414f8835040a 0x39ee2d9860694ef) (w 0x1ec2545c2051515 0x39c6f44e7d897a 0x3a0625e8a2e9cff 0x2a62741cda11481)) (q (w 0x32fa390c2050e42 0x2644a74e85837e 0x3a2609481789d0f 0x3a02745cd830ee1) (w 0x3872740c75b12da 0xf0c45d4e1d8132 0x1de2746c8bd116e 0x3a226b4c8431ad2))) (q (q (w 0x3a3e42187bf0132 0x3a4641d80991a59 0x3a4e1aa835119d1 0x24c625e893117b9) (w 0x336a74ac5451d25 0x3a5e1e1835506a2 0x16ea509c1291425 0x2f6c4484e99858a)) (q (w 0x2f6e42488bb0f8a 0x230a74dcbdd1d21 0x81445b4e9d8c52 0x24244254e9f908a) (w 0x284e04c8a129d43 0x3a8e1028bab0c49 0x382e0da80111c15 0x15c607e857119bd)))) (q (q (q (w 0x3a960bd893b0659 0x15c25a9c18516a5 0x8144cc4ea78902 0x3aa607e82e29333) (w 0x366c3304eab83ce 0x3a446968c569b37 0x315e47d87570c8e 0x34b474dce9b0f5d)) (q (w 0x3abe6f884169d5b 0x24c63b389310ee1 0x25f404c8df118ad 0xdf41f181a298af) (w 0x3ace1c785709d63 0x28da6b4cd691115 0x376c3c64eb581ce 0x1c3f04eb78f2a))) (q (q (w 0x39b23f0c011001a 0x23e42774e6d913e 0x223275cc65f0dfe 0x212275dc8451bb6) (w 0x1f8275ec8910276 0x122c42447e1910e 0x314c75b8ddb1d7f 0x378e6f182489d83)) (q (w 0x108c3bf848b0ec9 0x2322761c4ef09e2 0x3a6a762c7a50916 0x3afc3c64e9b8132) (w 0x3b1e26587c49d7f 0x13cc27784bb1985 0x3b2e043817a9d93 0x3b3646184cb0f81)))))) (q (q (q (q (q (w 0x3b12767cddd0e11 0x39b2768cec30976 0x2322769c26904ea 0x3b447644ec79d8e) (w 0x391e0aa8e469d93 0x3b46137818318dd 0x9bc76ac18306dd 0x3b666e482e29daf)) (q (w 0x24b276dc8d909dd 0x285461c4edd8616 0x5e437688189dbf 0x29d453f809e9dc3) (w 0x27a771c58d18d6 0xd4c6904ee59816 0xd4c1a787e09dcf 0x2646f8864e9dd3))) (q (q (w 0x3bae04f89668c9f 0x175c62383511d26 0x3bbe01489ea9ddb 0x3bc613782710c9d) (w 0x29ac1cc85fd1701 0x3bce2898ca51746 0x17a43a683931441 0xd4c72381871de6)) (q (w 0x110c289809f13e2 0x1cbc53a82971856 0x3b6a723c58b0b1a 0x2ac37f8045194a) (w 0x2bac0bb841d0cbe 0x1c402f8bf301ce 0x61c0a78cbb04d2 0x12ac09184b502c2)))) (q (q (q (w 0x40454f414f8966 0x53c1be83e3034a 0x110c46b809f13e2 0x11fc0198bf2829f) (w 0x1d1c76d416185c6 0x12ac09184b502ee 0x2a7e29885be8e8f 0x149473d4ef59916)) (q (w 0x323c29488ca9cf7 0xb8c299847e9def 0x3bee23985349df3 0x30ac77b85fd05ba) (w 0x3bde2218ef51cf6 0x12ca54fca9f05bd 0x119c27247478e8e 0x3bf6240864f0306))) (q (q (w 0x232c1d1852f1ae9 0xf7c0338a211dfa 0x27c5f589f10e8e 0x3bdc6b08a9f052e) (w 0x174c46b8ef901ce 0x35d611e85970886 0x3bf625a8d471db5 0x295a77fcb3d1539)) (q (w 0x11ac2554a57871e 0x310c2de85651222 0x2cf42b284aa9e03 0x32ec1d2849d16ca) (w 0x34fc23f847917e6 0x35842c88f0105b2 0x1272780c44311ae 0x11e41d1852f167a))))) (q (q (q (q (w 0x244259ec2d908fe 0x11ac5104a5794ae 0x53a488c9110726 0x164453a82970542) (w 0x8f40828e471aea 0x35d61878f00829f 0xe8c0338aad0939 0x34fc23f84790f96)) (q (w 0x1cbc15082d90ba6 0x35d448885b90b7a 0x53c187844311ae 0x110c256414f820a) (w 0xd7c0af816b155b 0x6a40d5827106de 0x2f644654e478616 0x32940bb83a90cbe))) (q (q (w 0x12ac3a38123096a 0x40407f8eb1138e 0x110c2c8816101ce 0x12b2780c30b17b3) (w 0x35845f580671dfa 0x2a7c0738ef70e8e 0x8f42cb85d31df2 0x391c78084430616)) (q (w 0x15420a7c105029e 0x2adc723c6070926 0x236c7484ef7861e 0x3bf638486691d36) (w 0x193c0c18c4b09de 0x15440738c8f0902 0x3bdc64a8ca502c2 0x29d414b809f13e2)))) (q (q (q (w 0x162c11e830f12fe 0x85c61a4ef78b22 0x29d40cc8e6d042f 0x8dc0554c35847a) (w 0xd4c0c34f0384d2 0x27c4f88f031e0b 0x11f424e88e10722 0x332c1718033004a)) (q (w 0x12ec5084f078202 0x28463f087fd187e 0x3bf66258efd1db5 0x39c5088f0986a6) (w 0x75c61a82e3079e 0x29d414b85b71e0e 0x35842c8858b047a 0x30d621f84471dee))) (q (q (w 0x1bac75684fd1d21 0x3b6c38486ff0cd2 0x39b227ecc4b1dfa 0xc1427e8f0b86a6) (w 0x162c0828431186a 0x314a27ec14f1dee 0x193c75f8ec5016a 0x27c477e81831be2)) (q (w 0x58414b809f01ce 0x25aa05ac23d14ea 0x3a424b5c0991be2 0x1c243348e9b1d9e) (w 0x2ac03c8c4b1db6 0xe4c214896b04d2 0xe945158481093a 0x2fc423f84790736))))))) (q (q (q (q (q (q (w 0x16f467482d917e6 0x2d41828a570b72 0x3bdc6b084fd11ae 0x53c082858b0b22) (w 0x75c00183e8816b 0x167427082e3081a 0x8dc11c8471184a 0x325455b860706a6)) (q (w 0x25fc2c68ee314ea 0x14ac64743e9861e 0xc3c1708c8b08e2 0x11c429582e289fb) (w 0x13f464a8ab70c0e 0xfa618783e90b2e 0x20e4441804b0df9 0x3bcc00783710fb2))) (q (q (w 0x61c24084ef0146 0xea41a984771896 0x16e44f882a10202 0x31ac7718a7502c2) (w 0x32944bf81050b1a 0x14a423b404b861e 0x17f477d4371991e 0xb7473d85b906e2)) (q (w 0x12c2cb8ef9153e 0x2842025c30f07d2 0xdc63f08d2107aa 0x212c3d78b5f1075) (w 0x2647568d330cc2 0xb8c073837106a6 0x9f414b8f0703ae 0x10fc218823d14ea)))) (q (q (q (w 0x348470887fc86e3 0x314c63343e98fc2 0x14a67618ec91c26 0x24e437f8a4f17b5) (w 0x167662586610cbe 0x3a6c748813b1479 0x414625859d1d82 0xb7c2988da28b3b)) (q (w 0x4ec2458a3c8dfb 0x30fc77287d98976 0xa5c1a987e10ffa 0x12c218859d0dfa) (w 0x1bf60a780b5047a 0x1ff461f87d919b5 0x3a8444947d98fc2 0xc141a987d892d7))) (q (q (w 0x12c218859d0dfa 0x1bf60a780b5047a 0xdc4182835307d1 0x414218859d0dfa) (w 0x8f40a780b50096 0xa5c784809e86e3 0x41477c8a9f01ce 0x8f40a780b50096)) (q (w 0xfa62c6837111ae 0x14bc2f4846908ed 0xc1459e8c430b7a 0x2d4025810507d2) (w 0xfa61b8823d029e 0x1cbc54e838f0ec5 0x12c6b0837107d2 0x12e0a7823d016a))))) (q (q (q (q (w 0x2d604c88e70a51 0x26742408ed10c9d 0x3b5c77e43719aa6 0x39c2c68371016a) (w 0xdc618581cd05c6 0xfa64ce8ed70169 0x193c2cecc6b0b7d 0x29ec4ac848108e2)) (q (w 0x1bf6073830b0352 0x1d8e64a8471156d 0x193c138854b03f5 0xea402084770902) (w 0x1bf416e8763194a 0x1bf618580e70202 0x7b43b1cc950c0d 0x1bf417082e302c2))) (q (q (w 0xdc4185899d1da2 0x9bc76a899c86e3 0xc2c07383e88dfb 0x100469443e986e2) (w 0xf3c757858b07ca 0x1b5c12581fd00d6 0x14a438486ff0d16 0x5a40af8099013a)) (q (w 0x8f44ce836f0dfa 0x7b40e581e70f96 0xb8417182a1036e 0x12c1b8830b07d2) (w 0x224a025c14f020a 0x31420a7c84b0276 0x1db20b4cebf146e 0x5dc04387710276)))) (q (q (q (w 0xe4c24e437182f6 0x6ac6718a7a87d3 0x1f661828d268a53 0x159c3348b0713dd) (w 0x11c42778a0f0e12 0x2c1a473c0e70902 0x6543848a4b0cd2 0x239c6478d611db6)) (q (w 0x7b407f83411896 0x162c2c883a11e02 0xb840738d0316c6 0x1f6614f833f0fb2) (w 0xc3c53a84fd1de9 0xcfc67444fd853e 0xa7c19e84fd1966 0x3fc080819a89fb))) (q (q (w 0x1cbc6868c8e91cf 0x7340f68ce505c2 0xcf427e830b14f6 0x8f4025829f0fb2) (w 0x21c3b0404b820a 0x282c1ef8a0889fb 0x31443d488c49413 0x3afc762848b18a6)) (q (w 0x25b44aa86ff09de 0x5ec330865f1272 0x2d45aa80991896 0x3b7c66d40b5820a) (w 0xd4c5a747a98ffa 0x293e08288d89423 0x295e1878cd91a21 0xaaa583c4230ef9)))))) (q (q (q (q (q (w 0x2ca459ec0050572 0x14ac6e44b5f847a 0xb841718a5716be 0x75a52bc30f12fe) (w 0xaac00280d11df2 0x8f417082e30572 0x2fca5afc04b1c1e 0xb9400280d10b1a)) (q (w 0x122c3d44bdb96d2 0x28d43bf47a999b6 0x2c1c2578a150246 0x3b0c27984b51986) (w 0xf9c11d80ab11d6 0x1274470838d0b42 0x11f4240845f0896 0xcc015874904d6))) (q (q (w 0x1ea40018005004a 0x2f6c2c681d718aa 0x2d7c17383050b16 0x12c7078a57047a) (w 0x10a47814025820a 0x12741cb8393013e 0x11fc23c8a2b122a 0xaac00580d10142)) (q (w 0x285445f40a185c2 0x3b34277423b9186 0x24561828cc491c3 0x2d7e277823b1d8d) (w 0x295c0128a4f1c05 0x282527c04b1c1e 0x8f417181d3122a 0x12c7078a57004a)))) (q (q (q (w 0x122c7634915820a 0xd4c4758edb16be 0x23ae17383050f52 0x4147078a57122a) (w 0x245652780250096 0x293e42582051179 0xb841718b3d03ad 0x9448a88eb047a)) (q (w 0x12c0828e0f14ae 0x18cc210895a804b 0x21d43f7889d0986 0x5e2475c3f31186) (w 0x191c345824b00a6 0x245604688fb0c4a 0x212c42382e71429 0x5e40db813705c6))) (q (q (w 0x191c475808d122a 0x23b450b80e901d6 0x295e4608c2311f6 0x21a45b480331809) (w 0x2d7e23c847d167b 0x12ba5edc1ab1c61 0x16842c585890802 0x197c37f84f3083a)) (q (w 0x58205ac17b016a 0x39c6028bf190d2 0x6a411e8099016a 0xdbc0b5815f17b6) (w 0x34440e5899d04e2 0x6ac1858c9f03da 0x295a05ac04b004a 0x2d40d68a971c1e))))) (q (q (q (q (w 0x12c0d58c9f17b6 0x11e205ac0250616 0x1d840738c0510d2 0x7b4647877f010e) (w 0x6ac11e8c9f0396 0x1bf4240830b17b6 0x9405a848b0616 0xcfc72140258096)) (q (w 0x2f8a05ac30f12fe 0xe5c0018033093a 0x33ac0da81d70722 0x29d419f82e30526) (w 0xcfc3d44a57816a 0x295c3d4c2e7060a 0x163405a81051c1e 0x295e025823d004a))) (q (q (w 0x3442612c33f19d5 0x30d6187833d0a56 0xc3c4bf8c251916 0x31561a081869887) (w 0xb84612c89f1849 0x946218e0f0f52 0x23023d4ca570096 0x3b6453a423b8476)) (q (w 0x29d2621c30f12fe 0x8ea612c23d184a 0x12c6218c2505ce 0x8f452b87a9004a) (w 0xf1c5ba4c259c1e 0xa4c6888551071e 0x344a5bac30f14ea 0x1622633c30b0356)))) (q (q (q (w 0xa740d185a107be 0xb8425781cb03da 0x39c2c5812305c6 0x264611894502f2) (w 0x107425a8c4b0c8e 0x6a44768a1711f6 0x162618582710682 0x285c07480eb11d5)) (q (w 0x1f2c0238c2311da 0xb8c17081cb053a 0x30942c4830b1c1e 0x108c62c48eb804a) (w 0x1543624c258dfe 0xe6c20d841907da 0x3a4075817908fa 0x1204611809901ce))) (q (q (w 0x1fdc43e8489090a 0x191c36e848b114a 0x1ea45ba8c5991f6 0x94025823d14ae) (w 0x319c62c402591d6 0x1ea601288eb0096 0x295e2408d531181 0xe2c23184811939)) (q (w 0x120464786090bce 0x295c62c830b0356 0x23ac24580250f52 0x2644cc40258096) (w 0x27c00389e08097 0x31ac2ef83550bcf 0xd5c26f47a98b1a 0x144c1ca89491856)))))))))) (q (q (q (q (w 0x8f47078b3b0f52 0x2a2c74747a998d6 0x191c3248e9b1d22 0x58422188fb0c4a) (w 0x582475c2e104fa 0x383c4754a578886 0x1ea4185835718b3 0x1ea61a1858d0b16)) (q (w 0xb841a88bf10555 0xd544a485e697e3 0x383c5f883050616 0x8f42c68a17096a) (w 0x941a180250f52 0x4a40738d848bcf 0x3afc1ab8c5111d6 0x16342c5823d133e))) (q (q (w 0x3a5a3d4c3c30132 0x2cfa3d4c7a90616 0x1c5439e81df165e 0x157c1f88671070a) (w 0x1c744c8870f0ac2 0x235427b875b0eba 0x267c3d488c50b1a 0x21f4240860f047a)) (q (w 0xf0c2c588bb114a 0x1214244848b0686 0x77e01281050bce 0xb8c2f3c4710b71) (w 0x34dc33a852b0a4a 0x19c5f546718bae 0x2a7c3d4c747095a 0x40407389450886)))) (q (q (q (w 0x1bfc27784b511f2 0x39c1ab8caf0cbe 0xd5404f4b2f8ce2 0x11f459d849d0722) (w 0xa5c0e685330a62 0x19c459782e105c6 0x27346a180aa8a67 0x1c403380631836)) (q (w 0x282423b85bd04d2 0x14bc4738ce90e8e 0x2fdc22183810a1a 0xd54568467181ce) (w 0x13bc25a894906ae 0x2826657865f0dfe 0x39c16c864f0ce2 0x14cc185830f060a))) (q (q (w 0x14bc59d849c8ce3 0x2b4623c847f0776 0x2b4422183571b19 0x1644299830f0ce2) (w 0x14ce01281df020a 0x110c4a287a914e9 0x165c0738bd91dda 0x12d447c89490202)) (w 0x32bc32f86ff09de 0x19c6073823d06ae 0x179e2eb85e70ce9 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(17,515043509127709532471063355532),(18,9298028308491600781337),(23,68915671629080378624761991),(30,7822338328240803946633),(36,37782621509041917975085085),(37,481917599077490726),(45,6494024117452704669832),(50,133605361016971),(54,5760867891106229318638368031113226),(62,7564029863616033464461),(66,1504258905759424519),(78,11678122127),(79,1026919683100868776),(80,1520416684362510430762516283694988634736543922375151984774),(90,75264118642582117221253288),(106,10478165015062468829203),(114,116560246309013),(150,13651113095330943262770),(159,1825580289944514897476308764278790),(167,1135026965348057115),(169,119859250954395),(170,107214867234971),(173,1135026965750415424),(176,1035943375365660822),(180,86447346525261848728248342),(190,70370489188366),(197,80273610948643),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(208,14905419600110310195234),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(218,107214464712872),(222,13208413748962376736809),(226,10847144907794660253702),(227,10847144912192706764806),(234,75264192600716640591093934),(235,1035923583082487942),(236,55919534564749182701256838),(239,8892199938869990645785),(251,136905573990569),(261,10994520702001000833034),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(267,1058470170803413131),(269,1058448728716075162),(271,5132034008455146133830219586699419),(272,1053944579064430763),(273,1053937981860438154),(274,128655344099466),(280,9150404801458388541468),(285,9298276038914215706680),(310,8892357563211104788625),(315,7084382987553988771984),(317,72542670448848202592682128),(326,11289668611578937106450),(327,36272091640008663909163026),(328,282270278373146871828672757766),(330,828762948898177171),(338,837769598330101906),(339,1089973376620331187),(340,1089971177462849682),(341,1089973376486105234),(345,3166841946426044148032764345832170247262806042),(352,1425454),(353,14832279698),(361,11437499272096421175318),(365,576524531696156722),(385,614054529363309102598229131288),(387,133602945179801),(434,1441220604597829680),(440,10552519497144875737110),(450,14794739153262386675778),(464,73450729886136926427529384),(468,126457260597382),(481,139104932995265),(488,247615514018863101733507317766),(489,1094495119531548811),(493,12175328519691929477130),(498,128657491853515),(499,128656552321162),(500,1117012018358452376),(507,12416188481),(509,1135043460169924701),(534,16107839632),(535,134705611301043),(540,1522266157712302098),(541,1522279351851835410),(549,1089990970819895442),(556,4722929481205940682781),(558,66524816007216),(566,211692274780913678),(567,134702188167317),(573,8486475166888049688710),(582,297135835857880420980431011864),(584,1026940025743884441),(588,9187505488733100589209),(620,9335079443521531822237),(624,138553297944732),(625,1139539913039519898),(636,194620672491619),(637,194621209395299),(638,70371898474513),(639,16242229475),(640,16242262243),(651,1058466873409495179),(660,623996742166819333808791634089),(665,601708681680044999994159521817),(670,1621353597059530792),(671,1621361843598065704),(680,1080992019110232232),(681,74962293209714411527602344),(684,7708172342585058639872490431930394),(696,65289816507440175504367752),(697,269902968788123804504984715298),(698,1639378441399271468),(699,1974318),(706,1135039063399415980),(707,9335151511563212128460),(708,5111763965556727203068282885832751),(718,133606837731506),(723,114852675792885822756905011),(740,9335110971468977643707),(744,16711983320),(745,127007687368839),(746,921139219441970303187357696050),(749,1121529913448792245),(751,1139544311555612853),(754,9335169527061367455956),(755,9335174031210079256727),(756,1135043461982617780),(774,1121523865061097589),(776,152227352245898735853438927594917568786319055415146388936003821640),(786,3539072),(793,14351864145614343323654),(794,13651153631026661179442),(795,14499438098204019736582),(796,770141377353924622),(797,14315123789751604543522),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,3449143),(802,539802914745270831757384581259),(803,3514655),(804,3547451),(805,3383424),(807,8855085744101576269846),(810,10402922543),(812,3416349),(813,3514653),(814,8120893457),(815,3383583),(819,8590147598),(820,3547423),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,2821375061956276285247543336972181281287372847),(825,3186983),(826,1139547611231617208),(827,3186987),(829,14647165200672710262850),(830,118760745910407),(832,4722659243236857823246),(835,8590467120),(837,3547439),(839,247603725700719154157431570448),(841,3186995),(844,3350835),(845,3383607),(846,19940752678828459972228400124432670767),(847,16624574905800796888285198),(848,8633913996085943459883),(849,1292563332980850710),(850,3547447),(851,783706608773414958),(852,3350841),(853,3383611),(854,70372704010266),(858,13208332681418425950255),(859,80273610948675),(862,4722659243236857790478),(864,3547457),(865,3318099),(866,2028448957264014187361744988487686),(867,3318109),(868,14942313105852063088706),(869,80273610948709),(870,1035908187906162790),(871,15052993570294320398402),(872,4722929499351238410332),(873,19194372122),(875,3383631),(877,43985431379982),(878,3514703),(880,3187027),(882,1089951383434608754),(884,8892357580805304238225),(885,3383643),(886,2842911),(887,3039579),(889,3514715),(892,2515266406971510306941989988876316),(893,131951194357894),(894,9298028310144627318929),(896,68915671624569631903293579),(897,4722911482202406191160),(898,3514721),(899,1116972981198831736),(902,35063091988392191936053318),(903,3449191),(904,3481959),(909,3383659),(910,3416427),(912,32342381650910975959195695),(918,307042076661049923723839471650),(919,15705358563),(920,43985162944529),(921,287236849347309189185243791398),(922,287236849716500806075570077743),(927,297140974714950986839901093940),(928,1080969473349263407),(929,1859759),(931,614090803115345265367855398934),(932,14094229639),(933,136355885244595),(934,16645005533),(936,209465555779672),(937,8389353552),(939,8590688336),(940,819738705199775883),(941,3408000),(942,3440768),(943,3473536),(944,8590114830),(945,9187523499831867146419),(948,9335174031210683580598),(963,684627416971264024),(964,1090000867967975594),(969,106115020226720),(981,93699757690744714754973746),(996,7017998479299053705291418459914246),(997,824241204979908742),(999,819735405792378934),(1001,8120926288),(1003,864771402066083904),(1004,5111768930010826829493971509772416),(1005,837771247530205330),(1006,8929066404873044705419),(1008,981883686357368922),(1010,1558304301049856026),(1012,1558304301049856059),(1014,576519582350270546),(1016,481935743770910742),(1018,2454431560583041301546289728946210),(1020,70377133736028),(1022,1135006073687965820),(1024,1135041812513890484),(1025,76171514204269013099806900),(1027,1121523865061171369),(1029,76473745663680668939780273),(1031,12765561280206010277917),(1032,116009685147786),(1033,1116992773347090489),(1036,1558304301117038618),(1076,1035943925054292115),(1077,8633918497494601515146),(1079,1053958323832209555),(1109,1135043461781430389),(1125,133605361385670),(1126,196819561537571),(1127,1026942225639678146),(1128,576496489652731918),(1129,136354877939814),(1130,1117019161626460249),(1131,16309330130),(1132,136355549216857),(1133,157236270161942),(1134,3449209),(1135,3088705),(1136,12987642866949487067224),(1137,3481903),(1138,3383599),(1139,124806851911818),(1140,576527280542253112),(1141,40380047025322714041445413451935514671),(1142,8590655568),(1143,4722884455657577693222),(1144,576527279736946744),(1145,100615380738099),(1146,1026940026280878283),(1147,11142297321521979711530),(1148,131956026343517),(1149,3506304),(1150,2351232),(1151,576491542320398358),(1152,1292559484488859662),(1153,10552366373102573477917),(1154,108205613165563492789141574),(1155,76473192009122789901680778),(1156,157236270161934),(1157,8965991420966902775942),(1158,282280554095039643588122443794),(1159,11437526296992653131814),(1160,76171477324292764208873657),(1161,109962371203209),(1162,70371898605579),(1163,127008089890966),(1164,216198623455821838),(1165,576529479901085761),(1166,157233853964302),(1167,837771247731761298),(1168,4722659249284775821338),(1169,4611978784842518511658),(1170,136904768422041),(1171,1139547611231568050),(1172,194072392769584),(1173,3481935),(1174,1085473625417785504),(1175,105563317870616),(1176,65892213201737007855960078),(1177,707150362641645626),(1178,4722780864069048614986),(1179,3394610777814538207258),(1180,3416379),(1181,2580767),(1182,105565599572026),(1183,119859653386330),(1184,1134987379708313724),(1185,2028448957264014187371642338213922),(1186,14765744323),(1187,172635338530842),(1188,16980418780),(1189,252231819058167830),(1190,576486593645559822),(1191,4722830383871055749134),(1192,1040432131183337622),(1193,9335079443522806939842),(1194,3416445),(1195,136905573728409),(1196,9187573042176412975271),(1197,14315123807345938333762),(1198,133606032556210),(1199,16309330098),(1200,120411019985043),(1201,26391433494550),(1202,1597590),(1203,1139547611231699122),(1204,2892111),(1205,10552672637127211581454),(1206,3416411),(1207,136352327803005),(1208,1135044010932404326),(1209,1139547611231748312),(1210,2744607),(1211,16644571265),(1212,136351656714294),(1213,1035930179346415643),(1214,16644964481),(1215,16711983288),(1216,842274297670213779),(1217,1414189110826229786),(1218,576496490189807633),(1219,3449203),(1220,102266796662930),(1221,2028404384168011861222355525255174),(1222,2170465435547780508135207559380998),(1223,113643749955256794804297784),(1224,3416435),(1225,11142315338119445266446),(1226,9150639008432972570679),(1227,7505387898412236316570225952514146),(1228,3947868971642804027406),(1229,1116976274834137143),(1230,138550948733084),(1231,9150639005139001606187),(1232,127008089751687),(1233,1418704259755442268),(1234,14020102025498824900637),(1235,990912328639144083),(1236,1139544862318485724),(1237,76472970792326687528386754),(1238,3481963),(1239,139104060407989),(1240,76473708765686722736128212),(1241,1414193508872806426),(1242,8120926233),(1243,13355960682153647882282),(1244,35063092006408789468790858),(1245,576519580135342127),(1246,11437445227251558137903),(1247,14698438810),(1248,34458075586179676921987090),(1249,8855301948225745174700),(1250,1116998270905163831),(1251,133605361270938),(1252,1026942225169875094),(1253,14094508182),(1254,1103501219409182857),(1255,864793395117564060),(1256,100615380688935),(1257,8634112159971199967296),(1258,1139547610493149365),(1259,7084382990303103352984),(1260,75264635363109006095352008),(1261,1914056233065988110),(1262,1035929630799093894),(1263,69519986937908557633470598),(1264,8486326530506415587462),(1265,8590467128),(1266,238052857880624),(1267,9298280542513307254996),(1268,69955552220664109067963232467118645286),(1269,1094477526070509718),(1270,7261870236196289693586831184281622),(1271,1094477526070542490),(1272,106115221528736),(1273,1085497268139327537),(1274,139104060383445),(1275,1116992769119141913),(1276,1121530462131003561),(1277,16913006721),(1278,50583440990256),(1279,1026932878515314823),(1280,133605831188693),(1281,1094498968963555482),(1282,8154384215269987958920),(1283,576510785988304918),(1284,5131989429918313424006015760064534),(1285,120410617782426),(1286,98416760938634),(1287,1094498968359362743),(1288,1026926829188128907),(1289,32438747480093),(1290,563016481593032760),(1291,8590688344),(1292,576511335945879578),(1293,481935743770664974),(1294,68725584314442),(1295,157783878352922),(1296,1053963273782313164),(1297,252231819058135054),(1298,175930249584696),(1299,70373106638865),(1300,7505387856700126030729720984199195),(1301,109412682498185),(1302,2744448),(1303,1558304301117038621),(1304,3948044635120968810538),(1305,576509136183967766),(1306,70374649970705),(1307,157234122432534),(1308,1558314197728321562),(1309,190773858107480),(1310,4722780864069048614938),(1311,8590319642),(1312,1099011914909311159),(1313,102266259726474),(1314,194069171617862),(1315,8590147606),(1316,8590114833),(1317,8966176068551893532811),(1318,193522637414473),(1319,9298212957725321977899),(1320,869295894494970001),(1321,70372703944730),(1322,19193315345),(1323,8966153568146010071190),(1324,70377133506589),(1325,69519986937908556828139654),(1326,9335174029561080512725),(1327,75264598406563314047271062),(1328,100616656593031),(1329,576529479565672540),(1330,837753101695549498),(1331,73450914385104509913620614),(1332,576493191252230170),(1333,1035946675645513922),(1334,1585337445967437841),(1335,14497235079),(1336,1035943376439492697),(1337,1121523865061089449),(1338,8486331036855090659496),(1339,4929100957977402257311998371430447),(1340,2515308503280075497729613917339700),(1341,869295345343209638),(1342,1094498966614499475),(1343,1121529913046130869),(1344,1121530463808970968),(1345,1089954680828477532),(1346,1121502422369616022),(1347,1139547611231781084),(1348,1121529912375042229),(1349,11585037213481465954351),(1350,1121496923670519958),(1351,118761349890119),(1352,14563672156),(1353,14832836736),(1354,1080992019110232231),(1355,5111783787408652626005323712725159),(1356,1558296054712582203),(1357,9150539939143084458167),(1358,9298276039463033012434),(1359,8966158066797835116722),(1360,626472924476876542457144828104),(1361,133053122240658),(1362,8389353560),(1363,576511335207616526),(1364,70374918799377),(1365,14496743495),(1366,133605428519066),(1367,986403780672577675),(1368,73753441131996094210474075),(1369,19193348113),(1370,101167352135815),(1371,1121530462130938039),(1372,193519952724033),(1373,8389140528),(1374,133605831123122),(1375,40686628061198),(1376,576519582350270493),(1377,1558314197728321565),(1378,172629432950834),(1379,133597307232307),(1380,576519582283071502),(1381,1053937981860438159),(1382,70373106712624),(1383,8929066404872709161106),(1385,126042102344548467646095419),(1386,134156726722611),(1387,43985431379985),(1388,133605428519114),(1389,828762948696940713),(1390,133603951558803),(1391,127008090243273),(1392,1094498968963268755),(1393,101713416527937),(1394,15089733922307694616582),(1395,7342218522535402225678),(1396,68727597850716),(1397,576511335207223318),(1398,70376864882713),(1399,14497136663),(1400,101167351095319),(1401,1666466560019808338),(1402,8120893520),(1403,13318846477486608433158),(1404,1878064824006230098),(1405,259998239548003133278107533346),(1406,1630361895557636173),(1407,576529479565541464),(1408,576511335207223313),(1409,175934276632641),(1410,175934276608065),(1411,133050571571281),(1412,5132066196407620016681475903127746),(1413,626472924218563573681246240962),(1414,14496743507),(1415,114857140314786375599358009),(1416,1558314196654506013),(1417,1878059874660343837),(1418,14094033031),(1419,1765467133854670854),(1420,901329760961706433388141428779),(1421,576524531696156754),(1422,1396214294534086678),(1423,4722888963655520280658),(1424,931039717589282765552942252104),(1425,626472924476854024459007885506),(1426,2596457950850930848764559878324258),(1427,950329897300754523),(1428,9187564044322335940742),(1429,9335169527061367455961),(1430,8892393620597372199057),(1432,1089990971088339142),(1433,14020102025499160502364),(1434,13208337187768711651403),(1435,15089733908562725429258),(1436,2028448958775319035842518483009570),(1437,139104530219221),(1438,599232500034174211926862971030),(1440,1085497268138287153),(1441,157235599204378),(1442,1378133375638200343),(1443,68916852301775236653883546),(1444,111838108835827811588194388),(1445,940931148645387678607005655105),(1446,14496194583),(1447,8412584586908913606795),(1448,62871706699349633019265160),(1449,1085473625417654417),(1450,1085473625417687185),(1451,1666466566462398514),(1452,1121529911972421813),(1453,1666447872617250931),(1454,120960977158219),(1455,73148498561838757839224982),(1456,9335169527061703000269),(1457,1094477526137757862),(1458,8412710713539151020189),(1459,1139544862318362829),(1460,8929061901822569136274),(1461,136904701452438),(1462,1121521666105114818),(1463,127008090022023),(1464,1121502421899804825),(1465,9298280542513911234761),(1466,41875732786451682312077987517155360936),(1467,1288079525166628878),(1468,1121523865061171353),(1469,9187518998980884619417),(1470,1094495670428213395),(1471,842273746773524627),(1472,1085495067303846033),(1473,138554908754132),(1474,1121523315305275561),(1475,65288746528717261354746001),(1476,7121271971550816567440),(1477,157233853972505),(1478,76473745663674071132086466),(1479,1441220608355999797),(1480,14094483479),(1481,8412701700842472407194),(1482,995415378108162204),(1483,19194404878),(1484,6368958896100904042723409526079528),(1485,1612398074985767010),(1486,1026942225639629000),(1487,133605159788691),(1488,1121529913046376658),(1489,136905506963669),(1490,14757656497436332810258),(1491,1089990971155439762),(1492,174244678465415597907581059483146012344349),(1493,130873009199293903900368938),(1494,1139547609419415733),(1495,14020966716625669070901),(1496,117269494144196338226946082),(1497,626472924513747514806054297794),(1498,252231819058159630),(1499,9335174027911947329752),(1500,2974031),(1501,1139547610493460696),(1502,14942272563556993163270),(1503,1639378441399312428),(1504,1441222253865246745),(1505,122105197422654854925770786),(1506,102816485294234),(1507,819754099772031030),(1508,100065222467638),(1509,1630361895557619754),(1510,106114214731921),(1511,3506241),(1512,869294794916208694),(1513,70427603630808318149271692),(1514,601707171482019217629267410998),(1515,1121529913046163637),(1517,8929264565456276480169),(1518,157236269916174),(1519,76472970792326687394119834),(1520,6789226048228889583630),(1521,972886384183664778),(1522,114912589840528),(1523,8523422703179470684310),(1524,6899906535768877908119),(1525,873796744135131270),(1526,8966135548799832473746),(1527,14020102025498824892461),(1528,5132048862223242650136033227030678),(1529,126457931284614),(1530,1035948320885989510),(1531,133605831172274),(1532,133605831172277),(1533,8966135553747634798738),(1534,562985691509047338),(1535,1040432681274695830),(1536,73147133372170714242826386),(1537,8523422699330777702594),(1538,599232499111764944048062873734),(1539,2089335797133173826439968242941962),(1540,13651113095330943262802),(1541,15369437304),(1542,576487143736950822),(1543,11437499272096421175334),(1544,29922832695026112912244742),(1545,15638012054),(1546,777520040665255826518918438959),(1547,16443654365),(1548,1878064273109434418),(1550,8634058074443668545626),(1551,9335174031210079281335),(1552,70372435369998),(1553,8590319638),(1554,194068768497678),(1555,70372435550233),(1556,9597616150),(1557,134156727894235),(1558,131953878859803),(1559,1585337445967921181),(1560,1121530463204548777),(1561,29058351118),(1562,623997044361367238520052572327),(1563,163425616307353245215308726278),(1564,1089970077414260850),(1565,8412584591307564245127),(1566,564559297937638673671957897362),(1567,837768498281513018),(1568,864790096045736000),(1569,41875732786451682312077985317528076438),(1570,1053962723422060682),(1571,139104597278893),(1572,833262149740863630),(1573,138553096110173),(1574,1099011912761753775),(1575,14295900304),(1576,1116978479696125980),(1577,1117012564556595289),(1578,869297543225475216),(1579,74962256235149373234872367),(1580,4929204959145839116387379571589167),(1581,1504261105521393734),(1582,1504261105521393678),(1583,1094501163355758726),(1584,183631797108750),(1585,100617260753031),(1586,837755298705260571),(1587,76171514204273959291510953),(1588,136349106503761),(1589,1974499),(1590,8486321992267675230262),(1591,1121502421899878560),(1592,972892980448002194),(1593,9187577558973266985127),(1594,1058466873409249419),(1595,1139543212648267957),(1596,914332989407846546),(1597,6174736449),(1598,8892393620597372297385),(1599,9187577554575019221164),(1600,1414189110826254383),(1601,990912328639144093),(1602,73148498570862451714842824),(1603,13355929156955920621615),(1604,16913465473),(1605,1121502422369714342),(1606,35737819283481),(1607,1121523865061171383),(1608,869295345141883040),(1609,1089987120784113843),(1610,134704335896755),(1611,1049465171041706152),(1612,1135035757280059467),(1613,1103483076057931942),(1614,1049465171511754946),(1615,8929061902373466046630),(1616,1035946674974015622),(1617,7969822195093433688199),(1618,136903292166328),(1619,1135022565288525917),(1620,534845713757844749573837471888),(1621,8892199938323725557814),(1622,7121262966551994310710),(1623,19193520150),(1624,316947410364129949557987754013),(1625,9298276039463032750258),(1626,175930249584688),(1627,21475369016),(1628,73146875099735434166681735),(1629,102265051635847),(1630,70729023428980979499384970),(1631,13208386729564038815782),(1632,1932114617275449373),(1633,138548129792081),(1635,7121276478999942758446),(1636,599232499111751435999570624679),(1637,101167351849095),(1638,75264635363083714307678375),(1639,1094498966211616915),(1640,75264635363083714307678358),(1641,1099011915244781735),(1642,73146875104243433854083241),(1643,1121530463808970936),(1644,9187523484988258820246),(1645,1116991675178483832),(1646,1049431082355728518),(1647,101167352135833),(1648,76171477315281164759933111),(1651,73450729886136926427553966),(1652,124806650757288),(1653,8412557571359201657000),(1654,8412526040113757872262),(1655,1135041812513841332),(1656,1135040163111444597),(1657,9150404784419448447030),(1658,133605361385607),(1659,15089733908563463725062),(1660,123615100178949695544115210),(1661,990912328102273181),(1662,1058466323049701515),(1663,8412557571359201624221),(1664,68915671624569631903293594),(1666,9298262511619103187123),(1667,120410617364555),(1668,101167352135827),(1669,69823878640316744065187990),(1670,8966135552648190288023),(1671,73448811159008440918695962),(1672,623997044361371742119478616244),(1674,9298280542513306992820),(1675,76171514204268461733347497),(1676,1121521114201645228),(1677,616567892008974100318041473176),(1678,810742502202212376),(1679,576524531696025650),(1680,1053941280395296874),(1681,70374851567630),(1682,1026919682631098536),(1685,119857236893723),(1686,1288149350664855566),(1687,287236849716500806075570118703),(1688,8486186851289478258711),(1689,70730203930465924903460878),(1690,100953939833753197487767566),(1691,1139547611231748280),(1692,1035926881885814886),(1693,184174372388944),(1694,9150620988537844391975),(1695,1094500068474699926),(1696,133606300934345),(1697,133605361328329),(1698,1094502817858281626),(1699,23689814038),(1700,183623408468015),(1701,1288061932712206361),(1702,166029477404710),(1703,1441222253865263129),(1704,873792346222944394),(1705,1121523315305357481),(1706,134703060787329),(1707,1288079525166833686),(1708,14942159963120948363279),(1709,136355549028417),(1710,4868293345967603203088656224075916),(1711,532528),(1712,138555110088899),(1713,1099011913835569335),(1714,124806113878154),(1715,157233317101585),(1716,86446830160559465074343983),(1717,29058670648),(1718,14942425704639981224002),(1719,175929981149209),(1720,15053106169082238533698),(1721,6863017558368784269427),(1722,5111768930011786087209052176572568),(1723,1914089222441812010),(1724,1522279352187379730),(1725,14351864159359312551942),(1726,10134487054),(1727,487304456093550977346198510397108112375842),(1728,1558361476728315963),(1729,8590688273),(1731,70377133441053),(1732,1121529912375124149),(1733,14351864157160289263626),(1735,176475307458585),(1736,532536),(1737,1558295504352665629),(1738,576523978181894170),(1739,97315369525304),(1740,1418666321905950745),(1741,1292596318933803034),(1742,157233853874183),(1743,108816532174561988472799270),(1744,9298276040563685605554),(1746,767614100285683728870908674075),(1747,2028404386283927211470834052063238),(1748,1585337445699518537),(1749,1711438235534524507),(1750,806214709224628271),(1751,75264635322574957832405161),(1752,11142099159290017587238),(1753,747754473302466325815465656343),(1754,950361788171845811),(1755,1139544312294162610),(1756,166029410254886),(1757,1089998668676251814),(1758,20771215905378286088261154794421739554),(1759,1558304301117038651),(1760,73450729872625577655386280),(1761,67797402372312751034125638329052971018),(1762,1515585),(1763,157240296955963),(1764,5111783787408652626005323712716967),(1765,11585384041230308163607),(1766,13651108587333000773682),(1767,626472924366146514227314466984),(1768,1504246260973297681),(1769,576519582752784426),(1770,123323642009937538569273382),(1771,59485386955573298366970991795922845730),(1772,12282405030),(1773,157236270161967),(1774,238050374803503),(1775,2028404388097315963414624241598479),(1776,73146875104243433854066857),(1777,91284451747277604525563918),(1778,91284451747277604458414094),(1779,9187527987488173162550),(1780,11677990934),(1781,10134487066),(1782,42041886280970014250817021570335572137),(1783,1134986279525515356),(1784,16107307089),(1785,1425423),(1786,70377133736027),(1787,4421788142752551492939548494741510),(1788,1139547609419391129),(1789,68916815309192502525001883),(1790,1116971880478531599),(1791,73148645865543478868140079),(1792,15369650290),(1794,576496489585786897),(1795,8120705079),(1796,7158165463545855164550),(1797,8412544060560386654376),(1798,864770297587687439),(1799,10134487087),(1801,1135026962529230864),(1802,131956026343451),(1803,13466420430076284846086),(1804,8389353489),(1805,1116998270368579648),(1806,58829979377693),(1807,8929305115443229360175),(1808,68916815340722098231640220),(1809,15052993575241854238749),(1810,1053962168162811971),(1811,193528878596176),(1812,828762947891232815),(1813,238050374557710),(1814,70374851567638),(1815,98414881103898),(1817,576519580135317530),(1818,1693423836756484184),(1819,837748699890663471),(1820,6491118844266153752437046743785486),(1821,21475369008),(1822,1121528813870317752),(1823,15384998938672699645978),(1824,70374851715098),(1826,9335079424827954888843),(1827,75264635363109005356892328),(1828,1135007167763120182),(1829,837769592356388891),(1830,65288783485260751829147798),(1831,1121528810715816089),(1832,136905372278937),(1833,14462490561363849658374),(1834,68727597654081),(1835,166029410197518),(1836,16616688747294119177346791548467208202),(1837,65288783476248604570755222),(1838,4496506894),(1839,55616823422429918951276689),(1840,1053928080819183644),(1841,66800826302568819349110920),(1842,752171509736661034),(1843,1121529912375025817),(1844,122406174399872410482499590),(1845,1783493629475127340),(1846,131953476337832),(1847,72538648572195291275821096),(1848,1135035763588415581),(1849,9003105606937009922230),(1850,1360145915297783846),(1851,4722848424658582560815),(1852,1139516270451359802),(1854,864776896603971648),(1855,11678179456),(1856,70375925571613),(1857,76171477315281164759916722),(1858,108203104088588605979025455),(1859,576517380843634735),(1860,157234122432526),(1861,981863892194656346),(1862,1053948423999258730),(1863,10552591554739719454767),(1864,10552519497145681395759),(1865,139103456207016),(1866,9335174025712857014465),(1868,133605830860978),(1870,16913399937),(1871,1080992565912002603),(1873,55617339787123499867701295),(1874,265739868624306190),(1875,64079857665638975358959705),(1876,101167352037529),(1877,828762948629766297),(1880,8670956114573656211590),(1881,65289410679070553894232200),(1882,157240296693789),(1883,10552519497145412608024),(1884,10589512082077089005656),(1885,1288161449454551087),(1886,1117012566838542363),(1887,1116994972370542650),(1890,1135043455740772441),(1891,1135043456009175133),(1893,157233317068817),(1894,138554572505181),(1896,1121502421430018193),(1897,869293696008650897),(1901,12987624852550709149788),(1902,1085473625350676640),(1904,481935743770640398),(1907,8633945520191474737258),(1908,981890832914423898),(1909,626472924476817994559859818664),(1911,8965959893569615552647),(1912,58337201704986662536601622),(1916,1040446974993031318),(1919,9298276039463033053394),(1922,869289846644080784),(1925,1080970025521971357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110c5fb85650e8d 0x41411e85971412 0xc3c18582d901ce 0x77c0828671060a) (w 0x22322b2c533004a 0xd5c61688f9147a 0x77c52b81610862 0x14ce2b28533004a)) (q (w 0x11e423f83bb0939 0x15962eb8c728777 0xc14338c3551cd9 0x14cc01287478616) (w 0x245c171453383be 0x120433a88d88f53 0x245c18788d8922f 0x77c01281050a66))) (q (q (w 0x32bc1ab8eb88a67 0x3be42958762922f 0x1d8e70782e305c2 0x27c0508f0504f5) (w 0x2f6c1dd839706a2 0x28617181d305c2 0x344504c3510555 0x8f417087630142)) (q (w 0x947078533020a 0x940ef874703be 0x17c02c80aa8143 0x79c0ca8eb1095e) (w 0x282416f8a7503d6 0x13cc25a841d128a 0x32bc32f86ff09de 0x40407f864f122e)))) (q (q (q (w 0x8f45f8823d01ce 0x1d1c11e85970ec7 0x29d400282aa8e8f 0x178c64f81ed03ae) (w 0x23641878c8f0c12 0x41411e87470902 0x28429981df004a 0x1aca012c0250686)) (q (w 0x319c05a40a19982 0x14ce1a78d1c83bf 0x3c2a3a3c78306a6 0x2844c14917869e) (w 0x22dc48b8c2d0f82 0x3b9a050c8c3108a 0x6546454917869e 0x6d404f80070022))) (q (q (w 0x461a78353001a 0x2820dac9bb187d 0x3a92050c5910b1a 0x1bf41028765010e) (w 0x39c2c8878d0f3a 0x73416f827d05c6 0x604778836e9413 0xb8c0738a0906be)) (q (w 0x2840d581a9039a 0x81473240a1804a 0x1ebc095883a9413 0x335c1628d1094af) (w 0x9445044ad18a82 0xdbc64f8c3f1a42 0x28260c0834f06a6 0x199e09480870ccd))))) (q (q (q (q (w 0x323a597c97f0021 0x3f46544b3f8a82 0x2fc60438de497b3 0x260e33089391305) (w 0xaac02182bb0239 0x46c23280e48577 0x306e07e8cdf08f2 0xe8c0c080430ae1)) (q (w 0x11f421f81cd17b2 0x3f45b7847905c6 0x1e7a5ecc4810f3e 0x30fa654c0250b1a) (w 0x9441378d211d46 0xd4c0c2834f06de 0x2f6465481851836 0x16340508481004a))) (q (q (w 0x34415d4bd98b22 0x2dbc23e84790746 0x12043cf80fd19be 0x2f6c50442bb97b6) (w 0xaec3cf81851836 0x12042c6859117b2 0x1e7a050c0250142 0x193a15dc0250b16)) (q (w 0x2dc40f382e301ce 0x5e2327c181165e 0x13cc3848669185a 0x37c404c864f17b3) (w 0x2cbc0f98b708c9f 0x329c2784b2f8302 0x85c32f80670dfe 0x39c07c8beb195e)))) (q (q (q (w 0x11bc1c383cb023a 0x27c2a88c95085e 0x18246f8897f14ea 0x12046478b2f1512) (w 0xaec11e858b0c9e 0x6a41af42178142 0x323c5448b2f042e 0xaec2c5864f0902)) (q (w 0x25fc54b8c9e842f 0x9ec0878ab68797 0xf2c0d582c51886 0x8f415d858b042e) (w 0x1243a342178142 0x1e9437e8a7504fa 0x1e5c3c287910f1a 0xd7c15c8a74885f))) (q (q (w 0x2dc413782690022 0x25fc10b842f030a 0x460508025047a 0xb8c01980d11809) (w 0x3f466f847d08f2 0x9ec755836e842f 0x8f42c582bb0302 0x2646f88bd884d3)) (q (w 0x315a13dc2690b16 0x3f417181d719ea 0x267424080a1047a 0x9a42c580110576) (w 0xcc0eb401184f6 0x10be66a836e84d3 0x4413d8481042d 0x4605082bb047a)))))) (q (q (q (q (q (w 0x1e5c3c189030091 0x14ca13dc7910f0a 0x191c13d83530dfa 0x943c687a511f6) (w 0x9bc76942bb8022 0x11be0c2834f06de 0x27c41378dc106bd 0x28411e846f06de)) (q (w 0x11be00882bb030a 0x14ce53a8cc9193d 0x193e0c2834f14a2 0x267453a82b90a65) (w 0xaec237864f0dfb 0x4600880a1047a 0x1e0c13d81291305 0x2fc45aa876484f7))) (q (q (w 0x1894323868b0f3e 0x1e74102827b11f6 0x44012878d0f4a 0x245c1a981b484f7) (w 0x29d414b82bb84fa 0x26ec3bc446f847a 0x191c765864f8eda 0xb7c073827d11f6)) (q (w 0x6041b781e705c6 0xaec53a446f88de 0x8f41a7836f04de 0x6d469042bb8302) (w 0x8f453a827d052e 0x28415d846e836b 0x23aa15dc27b0022 0x193c043876101ce)))) (q (q (q (w 0xaec11e8a7504fa 0xaec4ce80a10022 0xdbc11a81b488df 0xaec237899d030a) (w 0x6d613d80110142 0x22fc45b8cf10259 0x28240d5842e8577 0x6d413d80110302)) (q (w 0x28411e86fc8023 0x2dea008c011036a 0xd4c68e40a1892e 0x44186830b060a) (w 0x35d43ca41b5804a 0x1e7457487a11a1e 0x124094827d1c66 0x1e8c0da87830996))) (q (q (w 0x1e143c8878d0f4a 0x44186830f0f2e 0x1261ab8011804a 0x1e0c0dac129147d) (w 0x9ee012878d0092 0x10be18684970ce9 0xf0c42481b50f89 0x6d421788c0836b)) (q (w 0x6d6008827b0092 0x1242c5858d18b1 0x19c2217c27b061a 0x3f418382e3039a) (w 0x6dc6d9446f861a 0xb841718e8f04fa 0x189407386470d16 0x9ea327cc2311f6))))) (q (q (q (q (w 0x11be217801108de 0x464137803503ad 0x39462b818506de 0xb8c0b0843f0886) (w 0xc3411e80fd19be 0x6d42f5827b0092 0x1dfa0dac46f085e 0x2d4c42487c50cce)) (q (w 0x1eda217c30d0786 0x193a237ca3711b6 0x164413d830d0092 0x199c05088488ccf) (w 0x1d8a338c27b061a 0x8f410bc2170902 0x9ec0da842f061a 0x165c00886710092))) (q (q (w 0x12413d842f0ce2 0x2112217c23d0022 0x85a333c58d0cce 0x162c333827b061a) (w 0x46008823d036a 0x21431f8e230fa5 0x4940938a4d0846 0x20dc3d788410eda)) (q (w 0x193c0bc87d1107a 0x192c37f8b530132 0x4447d86dd0c8e 0x9ec186842f0cce) (w 0x4411e85970092 0x13dc4cb40118cce 0x4961a080108093 0xb843978d0d12b1)))) (q (q (q (w 0xa7c5b187d9067e 0x77c3cf41b5861e 0x8f43d18ca9036a 0x20420dac011004a) (w 0xcfc19e8a9f001a 0x73414f82e11816 0x39c27e421796c6 0x2b445a98d0b0efe)) (q (w 0xc3410b8c0b067e 0x192c37f88e084f7 0xc3461a8e28885f 0x85c13d88c10022) (w 0x85e00881b5061a 0x323c294858b1181 0xb840f6836f021e 0xa7c5b183a119ce))) (q (q (w 0x6d41868217047a 0x2a5c754427b8022 0x25fc0ef8b750356 0x77e008830d047a) (w 0x1d5c4608b5318d1 0xd0413d81df1d8e 0x85c0da830d0022 0x77e0438be0836b)) (q (w 0xcf419f85291a39 0x2ba43d04217853e 0x9ec3ec821684f7 0x8f409287830996) (w 0x943d285eb0022 0x6144f84025836a 0x120407e87a8824b 0xc341a0858d085e))))))) (q (q (q (q (q (q (w 0x29b20dac011004a 0x192c3dd87750dfe 0xcfc5a987fd013e 0xcfc73642178682) (w 0x29d4149821704f7 0x9418681b5047a 0x3acc1d442178022 0x39c171847d03d6)) (q (w 0x2642c487610902 0x6d4008830d0682 0x6d6012821714c2 0xcdc3ab8465194d) (w 0x61408e8df101ca 0xb841718e4d03d6 0xd04217848101fa 0x85c0088025061a))) (q (q (w 0x6145284025836a 0x85e04c8918836b 0x4600883430049 0x9622189111855) (w 0x1121d0c4431629 0xf1605380ad078a 0x35120fcc1f919b9 0xc2466c442f8a1e)) (q (w 0x13f60d58d1688cb 0x36a2294c6291349 0xf0c63345898c5a 0x15ce28485728c9f) (w 0x1cb2333c8631bed 0x26fc5a346718a12 0x1cb63148df48dfb 0x2a5a22cc62908b1)))) (q (q (q (w 0x25fc6e4474792fe 0x1d963168a4c8ec7 0x87a3d4c6291b55 0x18a4569421f8af6) (w 0x1f4e21184168f6f 0xaee46082bb115d 0x165a3ecc5c51285 0x22c3e94811847a)) (q (w 0x324c0b047d38eda 0x14dc2d0416185c2 0x23ae3a68d6291c3 0x12b425582a118f1) (w 0xdfc2dc49038b7e 0x1f0c0438bdc9223 0x320a48bc77d111e 0xcf461c49438862))) (q (q (w 0x6dc6a64959867e 0x1ef409888889307 0x26762ca82c0932f 0xb024d2c0011749) (w 0x4416049f18b26 0xdec1c58a9a9413 0x29461308e6c949b 0x93a530c33f067a)) (q (w 0xcd40738a6d9852 0x39b254bc2df05c6 0x298419e8a970392 0xcdc2574a61867e) (w 0x29865308a08952f 0x9ea54dc39b15dd 0x2986530830b060a 0x79e64f81e70a65))))) (q (q (q (q (w 0x1dea12ec25d14a1 0x6dc6bf4a499492 0xa0458d82df08a2 0x15b42b784f704fa) (w 0xaec4228ae90c2a 0x1fbc43a8cf1116e 0x264438788af117e 0x192c3ad875d0e9e)) (q (w 0x294653088c31182 0xc3417388d90475 0x8145d54a5194a2 0x372c51b4a9f8582) (w 0xb846e3888c95a3 0x1cbc12e829717f2 0x22dc1288a9f108a 0x97642286250cd2))) (q (q (w 0x19a43e08c2d15a1 0x2a7e42286250c92 0x60c46c865d0ef5 0x9741b78a9f0302) (w 0x1e0212eca5114c2 0x1564529465d8112 0x9444684c10262 0x192c3a788b71186)) (q (w 0x1f02012c75b12da 0x2114736802506a6 0x1cbc12e83050616 0x964608a5114c2) (w 0x318212ec01113e1 0x12d45744559879e 0xcbc56a880e94a3 0x92530c6ab0dd6)))) (q (q (q (w 0x6ac6f0402584ba 0x2b461858bda953f 0x2822569c0871231 0x960128aef8b2a) (w 0x2c3256fcadf0731 0x13045894b0d8902 0x280454e4b138cc2 0x2d1e2218903165f)) (q (w 0x28225aac6f31031 0x960128b758b1e 0x925bdc30b153d 0x2b6c53a4ba58686) (w 0x2a2e13e8a8a95b7 0xdba03bc0770819 0xd44736426184c2 0x28245d28b7b06aa))) (q (q (w 0x110c4814bab804a 0x12d46f8818311f2 0x2e945d58a1711da 0x240e50485930e5e) (w 0xd441aa8c911cd9 0x240e0128a091206 0xe6c2d789d10a45 0x2e9623c847d0862)) (q (w 0x23bc73685df117d 0xb8c1cd81b70392 0x3f4186847d06aa 0x1cbc45788b711b2) (w 0x28242c989030902 0x2bbc012cb75004a 0x177e14e8d08861b 0xe1e1c3837f1499)))))) (q (q (q (q (q (w 0xeea481c4f71749 0xa8407f85bd08d2 0x2582526c447173e 0xbfc3c3496181fe) (w 0x7ac0eb4aef8fae 0x1d0c6d08c4c83af 0x3a0a0f5cd61053e 0x2dd614f8a4b0e5e)) (q (w 0x2eae14f89df13d5 0x1e7a5ecc3e30b2d 0x192c35c885b1ade 0x3fc4f04bdb861a) (w 0x19a40bb4be1853a 0x26044ee8b7e97e3 0x2f64257498181ea 0x1f0444684b5028a))) (q (q (w 0x230c52c8aa5142e 0x26065ed89810df6 0x285c6b68bc30d0d 0x22344a18b1a93bb) (w 0x2a9427b84b50f82 0x22bc45b8a1714b2 0x230c67888bf0b26 0x2d6c4f049819302)) (q (w 0x170c5adc0fd08f2 0x1f2a5ecc86110ba 0x12045ec47cb81fa 0x33c45ad88be97b3) (w 0x12045ed875b1322 0x3f44814b5b9302 0x22dc2188b1e9837 0x22fc2c980fd08f2)))) (q (q (q (w 0x12045ad88af19e2 0x38224c0cbdb1302 0x2d6e6b0819b19c2 0x26040f580fd1755) (w 0x14e44ee41eb97b6 0x22bc67889818bea 0xbe43f788751186 0xb0442d823b1c6a)) (q (w 0x30d6186864b0e8a 0x30d424080fd16bd 0x1a1a5afc1eb17b6 0x17d430a87f5045e) (w 0x1d3c17c84c70986 0x192c11d8ae90e8a 0x33c445788750fde 0xc3442d88c3117e))) (q (q (w 0x12ec3a887a88477 0x30d62f883668ea3 0x310e17280d116d1 0x23bc62bc593116d) (w 0x310c0db88af117e 0x3f423c847d0736 0x2f6c5af823b0902 0x51c37e423b83d6)) (q (w 0x1bec1d58e9f07c6 0x94c5be89dd1732 0x12d43e0888d04aa 0x2a9455d8b8f06ce) (w 0x1fbc2d18a1714b2 0x1ae444f889d10ea 0x211431286490c96 0x2b25afc2c70582))))) (q (q (q (q (w 0x37c40bf809b00de 0x22341288b7d0df6 0x2aec25a841d0f82 0x285c57a8a59154a) (w 0xc3442d88c316be 0x7ae11d81eb17b6 0x8bc1f881bb1cdd 0x173430c852106ca)) (q (w 0x1d3c38785ed0be2 0x192c3ae872d0d72 0x121c24182c1143a 0x14720ddc4bb115e) (w 0x1c3c2f686190aae 0x192c3ae872d0e9e 0x6ec2c988b7143a 0x230c457888d0976))) (q (q (w 0x10c4221839b10b6 0x120407e847908fa 0xc345ed823b03d6 0xa744ef8b7e8377) (w 0x8ee1a58e4483d7 0x37ec0e48c4916c5 0xd1c1a5814d00be 0x155e14f82190676)) (q (w 0x1e0c3ca8cb10f41 0x17363cb87850f22 0x1ef44448cb11161 0x1e163f3886d112a) (w 0x1e4619d81fd0d01 0x254c188803f0ae1 0xd3470f403f8476 0x2645d486bc93bf)))) (q (q (q (w 0x21d43f7834d0f82 0xb8c0db81db113a 0x227c11d83110582 0x10f41a680e496bf) (w 0x27842408479023a 0x277c17181d716be 0x2f6c1888e7f1756 0x216c0dd82c10476)) (q (w 0x1bea072c89f061a 0x462072c0e517c2 0x11e24efc0dd02fe 0x3aec1604b5f8902) (w 0x106a5bfc8fb0c8e 0x158404c824b0a36 0xf3c1f188b71d3e 0x357c1208a528a37))) (q (q (w 0x135c6168ba982f2 0x1c745bf851b095e 0x1d6c32386dd0d16 0x216c16088fb0c4a) (w 0x3940dd8845061a 0x191c5d4451b915e 0x211442d82c111f6 0x394186851b0246)) (q (w 0x364c5868a168a37 0x3aea5bfc7c111f2 0x12b25d4c8fb0c8e 0x285c25a8bdb888a) (w 0x3f42228b5e9887 0x1bec5d48c4311b2 0x394160851b0caa 0x39c07e816881cb)))))))) (q (q (q (q (q (q (q (w 0x3afc46d8c5282d3 0x28a228dc0e701fa 0x110c3ce87a109ee 0x12b41e783e30862) (w 0x3afc26b8a47095e 0x191c07380fd02d2 0x1d6c4c8871d11f6 0x2ea621f85bc8cab)) (q (w 0x23a23e5c7cb0f0d 0x4141934c4385fe 0x1f2c70481a3034e 0x39f442841a3870e) (w 0x135c25641a7942e 0x21643f28850864f 0xb8c0408d7c8f97 0x1a1c1738251049e))) (q (q (w 0x86411d81c91b22 0x116c621879e8fcb 0x2bd41f986f901fa 0x227443a885b142e) (w 0x310e32586ff0eca 0x2234621848b0ca9 0xc340738a3711b6 0x211447d86470c1e)) (q (w 0x23ec3798b7e9887 0x1a1a5bfc88d108a 0x98c73640a5814a 0x5cc1ad80ad01be) (w 0x2943bd806f02fe 0x12d420e8aed0f3e 0x31660408a1715ea 0x18fc630c0b90d59)))) (q (q (q (w 0x316424184870d9e 0x2424720801916fe 0x1fbc4468e2d0276 0x191c023889d10ea) (w 0x227c3f2884511f6 0x18ca5bfc30d10b6 0x1ab44ad80190172 0x30b451b84c502f2)) (q (w 0x227443a87ef0f82 0x316642288fb0c8e 0x1e7c0bf803b0151 0x116c1cc88e905fe) (w 0x31640ab86f9089a 0x1741ef8df10eca 0x10741f984af00c6 0x21d450b8af5096a))) (q (q (w 0x11c007889f113a 0x316624f864b0dfe 0x22fc5d284f718ad 0x2dfc62c84811a7e) (w 0x264438787e51886 0x216c307875b0eba 0x2dfe457889f061a 0x3644621c2e70bbd)) (q (w 0x315e37d830d10b6 0x39b4173803913bd 0x1dec1ad83591b22 0x39c57680a50f3e) (w 0x223447c8e2d1212 0x285c57a88fb0c8e 0x29650b84b517b6 0x2424253801907a1))))) (q (q (q (q (w 0x11144468e2d0276 0x236407e8b5f0862 0x1bcc0528483090e 0xc3442d88fb0c8e) (w 0x1bec059889d0fde 0x6ec5bf8c57108a 0x120448140a581ca 0x22dc4c8870f01ce)) (q (w 0x1d6c3ae8a47142e 0x155c47c88bf0b26 0x3940dd8145029a 0x29409188af113e) (w 0x2e4114898a81cb 0x1ab452982f905fa 0x5e400c8d5f1b22 0x211447d8a470c8e))) (q (q (w 0xc3442d804701ca 0x48c44e88750fde 0x23e450b40e5814a 0x39a20ddc1410296) (w 0x5e4481c1a10032 0x191c17c82fd0452 0x291c6af8d9114a6 0x6ec42289df91f6)) (q (w 0x2cc06380cf16be 0xc3442d80e50df6 0x48c44e88750fde 0x310c1b340a5814a) (w 0x2b82072c64b0d72 0x2c3425141bb8542 0x2b8647d86f3142e 0x2b82052c0a51181)))) (q (q (q (w 0x3282570ca4701ce 0x2bb6225838f08be 0x12f462587bb0fc9 0x6440c985ae95eb) (w 0x2dfe1a688c6961b 0x39c2b58b2b1749 0x13dc1ea8c230aba 0x12d425e8c4b0f86)) (q (w 0x173460d87c297b7 0x2b84240848b0256 0x261c38e8bdb142e 0x1d6c3c28dff0e1e) (w 0x1ec22e6c2c10eba 0x1efa3c2c4bd15ea 0x1e0c3de87c31836 0x2b84240848b0256))) (q (q (w 0x1c3c4c38785142e 0x162c2e6858b0eba 0x21822e6c0a5061a 0xb9c0ef4783869a) (w 0x39aa0efc257130a 0x15742b0867b0402 0xd3444083d50eca 0x1c7447d870509ee)) (q (w 0xd3473847858eb6 0x1e141a688b4930b 0x12dc25c898516fe 0x237450b8aa51c6a) (w 0x2f623c2c2c10eba 0x122c3c1878f0c1e 0x13dc7078ba48f07 0x12043ae89870e1e)))))) (q (q (q (q (q (w 0x39c459988bc930b 0xd34325874f130a 0x27845c38cfe930b 0x1e8457ac0fd02fe) (w 0x1dda599c8a30efa 0x261444b88d515ea 0x122c3c181df1666 0x1d744c387850902)) (q (w 0x77e2e6830d0582 0x77e0ef858f0149 0x17362458bd90f1d 0x77a3c1c0390155) (w 0x2eaa0efc0a50b16 0xcec10c82c11c1e 0x2fca0efc1df053e 0x308c0738ba5174e))) (q (q (w 0x222c27b8889111e 0x261c387888f0016 0x162c0ef88890eba 0x163c4044785814a) (w 0x1e160ef80a50f0a 0x2eac17f80fd0f29 0x1e145ba87e51b22 0xc340ef8851110e)) (q (w 0x1e165f081a283bf 0x2942c781df061a 0x170c5c7898083bf 0x192c35c875d11ba) (w 0x2c73f8c048fcb 0x26165768bf29303 0x2f0a53bca7710b1 0x1b244f1868705f2)))) (q (q (q (w 0x20d441b87d10eca 0x38d447d87050582 0x12e425b875d11ba 0x191c6ed830d142e) (w 0x2bb60ef82c111f6 0x210c3f684e718b5 0x376c57ac8fb0dba 0x2d7c23e84310736)) (q (w 0x23ec32384810a36 0x163c57681df0582 0x2f0c1b54aed814a 0xfb430b86c90be2) (w 0x12ec5c78a1d0eae 0x120c325874f0d72 0x162c0524b33890e 0x2fca576caed16ff))) (q (q (w 0x121c6de4b8790d2 0x1f9455d8b8f15d2 0x337a5ecc64b0d72 0xbfc3ca82e71b5a) (w 0x21442c5888b13c6 0x35b430b4bdb861a 0x2e3c1b38bc30be2 0x192c3a786b91576)) (q (w 0x2f6c1604be1890e 0x163c5edc0a51076 0x77e05281df15da 0x250a576c58b10b1) (w 0x285c58d87b1096a 0x215c42c84f714b2 0x2942c5830d10ba 0xc3442e85c303be))))) (q (q (q (q (w 0x215c58f88589287 0x3f423c84310b16 0x250c240848b0f1e 0xc3442e88610b86) (w 0x1fcc5924943814a 0x2c962e18b1f90f2 0xed443c87f313b9 0x23b459285f50b5a)) (q (w 0x1d1471a875d130e 0xbe4343825504a6 0x277632586b906ce 0x62c35b87e50dc9) (w 0x22f20c5c6cb0d9a 0x277445a88c71b9a 0x10c4034833b04fa 0x12d44c384ad095e))) (q (q (w 0x1e141608a170eba 0x163c4a181df061a 0x1ade052858b014a 0xcec13e85ad163d) (w 0x12b4257843100d2 0x185c30a84b50a12 0x192c3ae89870e9e 0x22f460d8ec48d97)) (q (w 0x17c436588b5118e 0x1a1c1b3825304aa 0x1ae438789870f0a 0xc34160864b0eba) (w 0x1adc240894303be 0x1c3c4c38ba48d6f 0x163c35b46cb89ee 0x1ade052858b014a)))) (q (q (q (w 0x261c38e804910b1 0x1d743ad858b096a 0x1f9642b885d142e 0x1e824a1c199120d) (w 0x1f623c1c77d0f06 0x16bc2d6819306f2 0x10f41cc83ab0f06 0x1a1c128825304ae)) (q (w 0x1a402e833b04fa 0xbfc4a1823b00c6 0x10c443782f905fa 0x2d844a489e31c6a) (w 0x1d144c384ad095e 0x1d7425a83f3083a 0x26fc50b88ed0c96 0x77c35b82c10fca))) (q (q (w 0x2942c5830d014a 0x3f4365875c8fb3 0x215c42e878f15da 0x337c3ce46cb8902) (w 0x2c6c2d684f704fa 0x1ae41b382e70be2 0x250e3ae89870c96 0x254c188803b0ae1)) (q (w 0x228c5418b070476 0x23522b8c4d7096a 0x15c44a18897007e 0x118425a84d70eae) (w 0x26fc25984af0862 0xfe2c5848b0902 0x16b44d8859b0f05 0x2524218843d0476))))))) (q (q (q (q (q (q (w 0x10742d04571895a 0x12a43108757193a 0x95c2f88571096a 0x9f4343836704a2) (w 0x18c034805d0676 0x1d7435c8987007e 0xb0436587850c96 0xc343ec84810916)) (q (w 0x29435b81df137e 0x2bba01fc0a50b1e 0x216408283e3088a 0x2c6c14084f70602) (w 0x1b3c21886a90c6a 0xed429d84ad095e 0x17d425a84c70986 0x213450a8a1711da))) (q (q (w 0x192c3a285c310a6 0x17343ae8987106a 0x261c42e8861058e 0x2602180c8570eba) (w 0x2e3c6de44a9807e 0x15c63f388b5196a 0x12a4222818b1281 0xb0450b84b5095a)) (q (w 0x77c186803f0602 0x11f42f68b9a8317 0x1e9427b80fd1636 0x2d2c45a88c7117a) (w 0x12cc2578431096a 0x192c3a786b90902 0x2f62254c75d0e1e 0x16a40c883790a0a)))) (q (q (q (w 0x1fcc5f0459b8c6a 0x15c22e6c8a110f2 0x16a42cd83790a0a 0x121c61a8b4b0b9a) (w 0x261c325874f0d72 0x26dc45e45718eba 0x166e45a88c7149e 0x15c42188a510959)) (q (w 0x12a41e7859b0b9a 0x12a6245875b0e3a 0x12cc07e83e30f0d 0x12044b0848b16be) (w 0x62c2c584a88ae3 0x77c01f83010582 0x2942c7830d014a 0x1e84024879c8317))) (q (q (w 0x21a460240498f36 0x278c17f804901fa 0x1f9450b84b5095a 0x1c743ae898703be) (w 0x2940c5858b0eb6 0x2352024c30d007e 0x68c60280fd0caa 0xc062408961061a)) (q (w 0x12b45af84d702d1 0x12424583008953 0x163c0ef818b007e 0x2dd45ad403f814a) (w 0x77c556803e8093 0x12422488ea8317 0x1cbc2688a9c8603 0x110c23c857102d2))))) (q (q (q (q (w 0x285c47d84810c8e 0x12d40ef803f0602 0x19448341698316 0xc0614f89ef0b16) (w 0x285c32384430951 0xc040c584b511f6 0x77c01f8169014a 0xf3201fc0a50b1e)) (q (w 0x2d7a01ec54d007a 0x132c57441698a36 0x48c6f589848317 0x3940d341df807e) (w 0xfc0ef8141061a 0x31c067847881cb 0x394240803f03be 0x52c0a681a281cb))) (q (q (w 0x39601f830d01ca 0x30120a0c58f13c1 0x69e2c781231bd6 0xfc0d380cd14b5) (w 0x396052858f01ca 0xf42d0827719cd 0x69e20683990a9a 0x31443ce84bd0fd9)) (q (w 0x1074476848b18a6 0x3f42388475034e 0xd2c30e81411bf6 0xb143a68cb30aae) (w 0x68c0338059028a 0xdfc21880cf0a26 0xa7c5078a41157a 0x39401f80a5061a)))) (q (q (q (w 0x293c19841a78e5e 0x189455286491096 0x4820efc2c10246 0xb8c75b849103ae) (w 0xbfc2bf816302be 0x1d2c4f1862305ce 0x37ac4f08bf314ee 0x19a425a894902a6)) (q (w 0xe1c0918625142e 0x2f6c0ef80a50582 0x394186803f034e 0x5047178af482bf) (w 0x11f41cd81690862 0x19a428d80a50902 0x2f6c01f81230c4a 0x2942c7815f034e))) (q (q (w 0x57e0668cce8283 0x285c2458d5f0f1d 0x350c2d080fd04a2 0x254c30d89c91a82) (w 0x12ac5a384b509a6 0x235c0cc8067028e 0x110c5fb8c2b141e 0x57c052830d070e)) (q (w 0xfc072872f0282 0x119c535403f96fe 0x216427b8bca81cb 0x21220a0c85d10a2) (w 0x162c45d41699bb6 0x10c413e85af09ee 0x32bc0738bf313c2 0x261c47d8647118a)))))) (q (q (q (q (q (w 0x29445988170eba 0x38743e241a7807e 0x12452588bb069a 0x267c19840498e0e) (w 0x1eda0ebc8490276 0x162c0eb41df9272 0x21246ed86611272 0x205c05288910092)) (q (w 0x34fa024c1a7007e 0x23ec3238caf01ce 0x69c0248817114e 0x126052858f007e) (w 0x12461180e703d5 0x191c0b4803f102e 0xfc40b889111f6 0x308c0738bf482d3))) (q (q (w 0x5a401f88170092 0x5a607f8d3e8093 0x1acc1b388f3065d 0x163c02441a78d7e) (w 0xcc23e4049814a 0x7ae10c833a83af 0x16fa13bc5dd1751 0x2fd2180c2a1088e)) (q (w 0xf7c255438781fe 0xdfc1bd847688eb 0xf7c0a684ae8917 0x146e1de83a88953) (w 0x14040cd88e715b9 0x155e22289a68a9b 0x1c3223ac4751441 0x6fc487457189ee)))) (q (q (q (w 0xe4c2208a208b37 0x20b42cd88ae8b9b 0x232c2458c028bbb 0x7dc4eb85ba8bdb) (w 0xc944bf461b8c12 0xe6232ac1b3035a 0x2fb2354c89f10ee 0x1ade1c0837f0026)) (q (w 0x2072071c0c501c5 0x189c46146cb938a 0x22f440c88928e1b 0x1e0e1ff83e48e97) (w 0xa6016802908f9 0x1dc23c2c6271181 0x1e1e71687610112 0x1ede41380ed0f31))) (q (q (w 0x105a3ecc13b0945 0x1bb43ec465d8cba 0x4ec57047e591b6 0x20ac74388ac90d3) (w 0xf54098893691ab 0x23ae6df888c91cf 0x2a62479ce2f1a1d 0x1bb61ea89090dda)) (q (w 0x137249bcd8f1a9d 0x12824a1c38d071e 0x8146408561158e 0x1c6c37586ab07aa) (w 0x22c61284f08d57 0x10c450e49618846 0x26c61388c6e9303 0x1e024dbcb2714d5))))) (q (q (q (q (w 0x23ca4e2ccc31ba2 0x23ce4fd84b50276 0x1cfa4a6c1bf1299 0x115c20f8421175e) (w 0x2a943ab86c112aa 0x275e312875b0e5a 0x2a624eec4231601 0x25b44848a4b8822)) (q (w 0x18943ad87530cd2 0x36444aa8b0e94a3 0x246c4488a5b8eb6 0x27ec25a88f310a2) (w 0x18a425a8a5091e7 0x14064847a94a3 0xb0473b882288f7 0x1634444858f061a))) (q (q (w 0x2dc45e94a779116 0x101413a81830b42 0x3a2c541c40b0812 0x16343978a0109ba) (w 0x162c27084b514ee 0x23ce4798a510c52 0x19a44b68a4b12d5 0xca4312875b0eae)) (q (w 0x152c539496b9126 0x12d44fd896a9497 0x11ec48f4a7791e6 0x12d4644896a88f7) (w 0x1972563c8f3155b 0x280426e8a831986 0xf54378872f1256 0x12d445e874b0b1a)))) (q (q (q (w 0xcba32ec89309c2 0x13b422783d10182 0x25b437f8a990fb2 0xe74330865f1272) (w 0x1e043988ab3073e 0x4ec45487fb1986 0x2adc23d86088de3 0x11ee230846b0b7a)) (q (w 0x1374378ca830de1 0x19742c888b508f6 0x224c09d8a77158e 0x12d4270894311e6) (w 0x235c56f447b8652 0x1cc622382a48cbb 0x22dc3e08e9f11cd 0x3243ed48f38652))) (q (q (w 0x2b1e04e806a94ef 0x276256ec31519bd 0x18ac42d49d98ba2 0x77e0ef866095bf) (w 0x2b86202840b17a5 0x2bbe30285270b71 0x13d43248a8b0b75 0xf5440c87210dea)) (q (w 0xc6439847218276 0x2adc30485b90b76 0x2ade57784769517 0x294623d8a511119) (w 0x230a386c70d1191 0x22ea23dc47b14a2 0x2e62473c7c511ce 0x18a45494a5185de))))))))) (q (q (q (q (q (q (q (q (w 0xc741304aef88f6 0x23ae47588b684c3 0x1cbc57acb271539 0x28ec54c4b01917a) (w 0x12d463d88609477 0x2c3e23d8aef0902 0x28ea556caef1559 0x224c45e83d5096a)) (q (w 0xb0469d89c49477 0x3a74541858f1986 0x22f41ea84b51476 0x3a724e2c4811126) (w 0x164445a896b0de2 0x13745878aad138a 0x119c577889309c2 0x168223dc4b508f6))) (q (q (w 0x356c42d46f1939e 0x27161d289fe92d7 0xbc408f80fd1045 0x5fc01d836705ce) (w 0x1b0462984230ee2 0x12d43128a170eae 0x214444384d91122 0x13c42088d2c823f)) (q (w 0x25b43238705094a 0x27fe09d875b11f6 0x291a51dc0e71c59 0x277e69589df18c2) (w 0x128c2188a3b08f1 0x28ee09d875b12da 0x2142556c38d1729 0x22143ef889113be)))) (q (q (q (w 0x25dc25a8a3b10c6 0x12d4434811e93bf 0x47e4ef847b12ee 0x1f0233ec1010cf9) (w 0x21a647d86f3101e 0x16545708ac70349 0x102c0c4832516de 0x24fc6958aea864b)) (q (w 0x4340588df10fca 0x149c23e80e70222 0xc9418a891f12ce 0xafc1ae82350466) (w 0x118426f84050816 0x150455b8431088e 0x181433a878303ee 0x47c0a984b50bae))) (q (q (w 0x34ca086c32908f6 0x9f42c782c10132 0x43439789d90b76 0x11ec08f8aad0bae) (w 0x16ec22387da821b 0x150c609872f193a 0x19d4194810d09b2 0x47c2eb86050ba2)) (q (w 0x162c4ec410d88f6 0x54e2c885d7155a 0x1f92192c63110b5 0x1524609888d01ce) (w 0x3274218815309b2 0x174425a810d0b22 0x11ec08f85d70c0a 0x3a4431688fc821b))))) (q (q (q (q (w 0x47e4ff83291122 0x224431687211d19 0xd44152830d0c5a 0x16e422385bb0c1e) (w 0x163c160858d0e5e 0x12d423d810d0652 0x35a4102833282a7 0x128c37a86690c92)) (q (w 0x47a293c3290276 0x1cc4626411f896a 0x47c160859514d6 0xd44194897d061a) (w 0x47e23d810d02a6 0x16e2390c2051461 0x16543978c4d0e62 0x16e432e872e8e63))) (q (q (w 0xb0232ec38f071a 0x16ec62684f50e42 0x1f6437a8649128e 0x1974218888d0276) (w 0x12d40a9811f116e 0x47e086847b06ae 0x267a0a9c62d19b5 0x1c86194865d8c5a)) (q (w 0x47a3edc62d1121 0x25f4434411f8e9a 0x16445358431111a 0x47c25a858b155a) (w 0x47e23d810d06ae 0x423f2c97d1db5 0x3a4c54548698c5a 0x43408f85d703ee)))) (q (q (q (w 0x2a42086c47b0652 0x47e25a810d12ee 0x239a47eca930219 0x163c47e862d0e42) (w 0x25f450b48e7896a 0x120425a88e711fb 0xd5c08f48e7821a 0x23f208fc8e708f6)) (q (w 0x43424084b50b16 0x18b4549411f823e 0x47e086811f1122 0x244c0c480b10a4d) (w 0x8d42c782c105c6 0x1bc41ae82a50c06 0xae42188471088e 0x1cbc4b385b904fa))) (q (q (w 0x125c19484b50b1a 0x101423d85d70926 0x119c26f840b0812 0x1bfa152c10d023e) (w 0xc94277435d8d56 0xd761ae88b68a4f 0x4ec5628ad50945 0x1bfc37587090c92)) (q (w 0x203c73084a08c07 0x165439785b90862 0x1bfc375835d0582 0x175c24082a50a4e) (w 0x12d423d810d023e 0xd760988a60854b 0xc3c39785e719a1 0xf0c1a887310b2a)))))) (q (q (q (q (q (w 0x36bc39746ab8bae 0x23cc35582c08dd7 0xca425a82a50786 0xb02152c11f08f6) (w 0x19a4194858f1d22 0x120449f84ef0e12 0x1aae446810d096a 0xf0c44646f1854a)) (q (w 0x47c15286f10e63 0x35ac37a42a588f6 0xf541ab84a110aa 0x25fc44d843105ce) (w 0xa9426c888711ae 0x47c249847b096a 0x180c29342a5821a 0x180e2eb84810b16))) (q (q (w 0x1f621aec35d0f81 0x198406b896d1382 0x3aec210815901aa 0x13b444e87c10f3e) (w 0xd7432b86ff0276 0xf0c4f883290b46 0x125c2eb84810c06 0x137c1f586ab01ab)) (q (w 0x12d423d82a508ce 0x354398810d023e 0x119c25a84df07d6 0xa94086811f08f6) (w 0x136c2c586a881ab 0x47c24982a501aa 0x35623d810d08ce 0x187c1c4838b09b9)))) (q (q (q (w 0x35e1c0837f0b72 0x18bc43040d581aa 0x1ec2086c96f1192 0x2eaa08fc8591582) (w 0x2cba0acc9eb03ae 0x1c320ebc4770a5e 0x28bc45e42a58f0a 0x4ac5c5435d8f8e)) (q (w 0x11ee4db88bc8713 0x13b62518bf10de9 0x180e449862b10a1 0x195e647854b0169) (w 0x12841ea8b110f7d 0x1aae04c894c8d53 0x1bc63bb81bf0ed5 0x2062386c3d512c1))) (q (q (w 0x1bcc20f89c1026a 0x1d5c3f68483090e 0x1dfc3b98aa5179e 0x1cc670d8e190ef2) (w 0x37ba3b9c91b13ad 0x1dba398c9fb0e62 0x21aa386c8590e1a 0x10c454747859216)) (q (w 0x21561ea87ed0836 0x2ccc46bc4831381 0x21543f588991176 0x191c0738179026a) (w 0x12041d9841f1256 0x1d7c47d8c231c4a 0x2642d18a170eae 0x11f42188ae690ab))))) (q (q (q (q (w 0x23ce24088e788f2 0x23f60e9810113d5 0x2162489c7ed1085 0x43458087ed10aa) (w 0xb043978a9d0862 0x1cbc50084b50b1e 0x20dc4eb48558b1a 0x20d425a884b0c56)) (q (w 0x21542f580d50b46 0x235402a8e588c57 0x308c3f588991056 0x10c43f68a1d0946) (w 0x120423d8a6b175e 0x38944b689550d72 0x11ee3ad864b142e 0x37a41ea80e711cd))) (q (q (w 0x11ec24088590132 0x12d416089fb142e 0x11ee2c7858d1286 0x21aa251c47114bd) (w 0x292c0b28349001a 0x11ec14f8a0f0946 0x18ac5eb84dd072a 0x280427088550b1e)) (q (w 0x246a23dc58d0e5e 0x180c4288893096a 0x3c409f462b9122 0x2454611817901de) (w 0x6fc47d86470132 0x21563ef886302ae 0x128c52583490fc1 0x2154411829f141e)))) (q (q (q (w 0x18ac5eb858f1012 0x11ec41d88890c06 0x138406a858d0e5e 0x1cbc5008af488f7) (w 0x212c42486270b1a 0xd0406a84b51086 0x1f4a301c4e108f6 0x13743148a83145a)) (q (w 0x210c42582c107aa 0x16343978a010682 0x138406a858f0c06 0xd0441d460388f6) (w 0x138423d80d50c06 0x180e3a68a4088f7 0xcec5658d5d0e61 0x102c0b2834902d6))) (q (q (w 0x11842db84dd080a 0x16542d184b503ae 0x354270847b108a 0x75e08684b51522) (w 0x10c408687ed116d 0x12d40eb8a01153a 0xe4090410d88f6 0xf5445b41d78646)) (q (w 0x85a398c41b0c57 0x1e4438642178e82 0xb7a3c8c7410132 0x1f4e14f8d19039a) (w 0x21ac19d805b0f21 0x182c2d989c303ea 0xb042a289fb03ee 0x16e25a80d5108a))))))) (q (q (q (q (q (q (w 0x17045e58aff1179 0x1c6c19d85bd03fa 0x1cc22d9c4ef0dfe 0x1ac23f80810736) (w 0xa8c48583350206 0x13bc37f86d70b66 0x10c431589348b67 0x120424b84f50b66)) (q (w 0x5944fd878300b6 0x33a43e9816b02e2 0x13844228349068a 0x43425a80d508f6) (w 0x2344386405b8b2a 0x357407387410132 0x29bc58a847f119e 0xc1d3886b0b6e))) (q (q (w 0xd240b582c100b6 0x1434422816502e2 0x27ec23d80d5096a 0x186a02dc59509c2) (w 0x1c320b8cc710b6a 0x1dea2d9c4f11252 0x7f40308e051aba 0x5c40eb809c80c3)) (q (w 0x5c6005833b00d6 0x340b8806110b5 0xb045eb89fb0f0a 0x2e1400640618692) (w 0xd245eb80610f0a 0x2f8c2a2853480c3 0x18400183a7000e 0x5940b7834902d6)))) (q (q (q (w 0x2f5c2058405072a 0x3b46574061908a 0x75e416879f02e3 0xb0427787090cd2) (w 0x16d624b848113f6 0x16d414f84a3141d 0x280426e884500c2 0x12d4086859500b6)) (q (w 0x11ec3c184e101aa 0x211202dc47b111a 0x11ec27080d50682 0x12d4489405b80b6) (w 0x38943b94061854a 0x168c25a885b1602 0x1cbc500847b054a 0x354030834100b6))) (q (q (w 0x2a74218847b09c2 0x223402d872f1402 0x2b7c461405b88f6 0x43610c819680c3) (w 0x230c5488a5b10b5 0x12d423d805b00c2 0x138406a88450682 0x1862c9805b88f6)) (q (w 0x2112072c46101c9 0x128e06a847b8b16 0x59419d45b580b6 0x26413e824b03fa) (w 0x22bc41685dd037e 0x186e17889e88bbb 0xb42315c58b00b5 0x1d7432188ff1a62))))) (q (q (q (q (w 0x1e2c4fb8c7a8daf 0x26f236bc8130dae 0x1b5c42b881d0d96 0x32ca36bc75d0c86) (w 0x59419d83450ace 0xb442ee8d3c82cb 0x1d7c471875d0c86 0x328c0b3811c8acf)) (q (w 0x354401b856705ce 0x87410a8a671a4a 0x9f453585b70ad2 0x1eac45740378536) (w 0x85617888c082cf 0x1d74321803702ce 0x12d4160827d0dae 0x216c644882d02ca))) (q (q (w 0x39426e840907fe 0x16444a185b509c2 0xd04030862b00b6 0x137201bc4e10b6a) (w 0x1382030c395072e 0x59614f805b02ca 0x59e230846b1ac5 0x16d40308165006d)) (q (w 0x17043fc88c2806f 0x20b2030c9fb13b2 0x1820b2c8af037e 0x162c4fd84b51522) (w 0x16c4a18591006e 0x22bc355882c806f 0xdc1a085b480b7 0x7dc68d403789c2)))) (q (q (q (w 0x186230846b16b2 0x235a235c6290021 0x2fc27884ef083e 0x1bfc37985891032) (w 0x21243f6864b11f6 0x24f4421883d096a 0x210c3978ab089bb 0x1c241778d6a8acf)) (q (w 0x120424b84ef0f1a 0x2a0442245b5896a 0x24f441a881b0b6a 0x13742eb85670bae) (w 0xdc2d184b5127a 0x1eba26ec0d51076 0x18b4421883b1d02 0x13741ab80d51092))) (q (q (w 0xf0c4224567806e 0xdc26e85670b6b 0x214226ec4a301aa 0x286c42c411f823e) (w 0x18bc56045678f62 0x1f1456088ba8b6f 0x25b451787c08bbb 0x22344bb88b70eb6)) (q (w 0x1aae25a858d0c57 0x186a36bc58d1059 0x10c4538470d91c2 0x1b1238dc7ed142e) (w 0x25c04880b90906 0x243c16a853909de 0x1a6c30d87050492 0x1ae435d86bf11ca)))))) (q (q (q (q (q (w 0x24617881bf06d6 0x1a6e411871b1055 0x2f74128870d0cc5 0x22b404c81bf0122) (w 0x1c6c3f588990f7e 0xd9a2eece250bba 0x14dc30d86bb8d76 0x6fc04882510b42)) (q (w 0x1f7c448888905e2 0x1a6c08f85dd110a 0x25dc2c782c11c4a 0x10141f584b5155a) (w 0x1cbc59d84df0812 0x12d431580370d56 0x9c0148a04823f 0x39c548847d0752))) (q (q (w 0x1d0435d864305aa 0xbc40df809104a2 0x22743f78875115e 0x25dc1f584b51182) (w 0xb042c5882d155a 0x1644072859309be 0x216a014caad023e 0xd3408f80290b16)) (q (w 0x13741a1803709ba 0x7bc4054029806e 0x47e2b388508123 0x2044988e1513b9) (w 0x159e1928565049e 0x31241b38081023d 0x1c24360856705ce 0x2441928df10a4e)))) (q (q (q (w 0x2f4c0fa8d36823f 0x624048811f0162 0x102c2408497013e 0xd2c19a8395080a) (w 0x2cec5eb84df13b2 0x163c2ca872f189a 0x2ab42eb84dd096a 0x18208fc0370052)) (q (w 0x16cc428406188ce 0x1d041928df113fa 0x152c63e8d3688cf 0x16343978967013e) (w 0x7d405884668acf 0x7dc69b84811386 0x62416085d70a8a 0xd2c1a38e6c8bbb))) (q (q (w 0x186c2ee85968c37 0xd2c202840b0ace 0x18426f8621068e 0xa426e84b50caa) (w 0x3baa030c11f006e 0xc6c1a5811f99d2 0x125c2e8867503ee 0xa42eb84dd00c2)) (q (w 0x27f442d4061806e 0x159e5e984810e82 0x1c244288e2b0f61 0x1d0404c852713fa) (w 0x159c69b81f50162 0x125c0c4858b0122 0x102c67481f70902 0x137c1a3834b080a))))) (q (q (q (q (w 0x164c1608aad01ca 0x16442eb84dd096a 0xdc01480610ed2 0xd3401b84dd0686) (w 0x2122014c03709ba 0x20d43d788430b6e 0x18606a883b096a 0x24633e858d007d)) (q (w 0x18bc048849514c9 0x13644228849106a 0x35425a883f00c2 0x180a030c029006e) (w 0x16cc629409198d6 0x2c46f8874108ce 0x7d418889770312 0x334c0068b6303de))) (q (q (w 0xb0430f83470696 0x12d42ca88fd0346 0x10141ca829f006e 0x2440b384df0816) (w 0x180a048c02900c2 0xa403080910e5e 0x15342978bf28123 0x293422380f50602)) (q (w 0xa404880050016 0x18601b8061069a 0x292048c0d508f6 0x25ac24e81590202) (w 0xc440038baa82b3 0x56407e830719be 0x164426f83950b26 0xd2c0b3829f155a)))) (q (q (q (w 0x24403080370b16 0xdc048834d0052 0x186316830c800f 0x35401480071092) (w 0x1e01b80070686 0x20ec2ca8e1d0581 0x19d2048c0d50f5e 0x1bd424086c11606)) (q (w 0x16e421884a1126a 0x175c25a80910e5e 0x20ec42183d5106a 0x35401b8007127a) (w 0x1cbc16c89668123 0x19d430285431826 0x24426d84d916da 0xdc00385d70052))) (q (q (w 0x24625180d5107e 0x346433a847105c1 0x307c14f8d630696 0x164c39741598bae) (w 0x5642da809082cf 0x35401b8029000e 0x9f4490400781ae 0x7445ff82e505ce)) (q (w 0xde15f82e08053 0x18a445f83c3118d 0x200c2a588068123 0xf0c0d5854b063e) (w 0x5661c0891081af 0x2a1c2eb857f0732 0x6fc34f41a39292 0x7d63238cae83df)))))))) (q (q (q (q (q (q (w 0x31920aac155137d 0x5da180c17711b6 0x2be43304307943e 0xe0654d84188623) (w 0x119e24284890d9d 0x11ee1848c9b0c11 0x30e203bc58300ed 0x12e4278449d844e)) (q (w 0x2fa412744a3883e 0x154226ec219029a 0x3a431f44df9826 0x14be0a48d008a4f) (w 0x2db22a6c90102f5 0x2fc36245518afe 0x14c31f456788a2 0x92412380b7003e))) (q (q (w 0x197c4728caf02f2 0x145c345b38132 0x1b043458e388b6f 0xef454a82e28bbb) (w 0x125c18a847d0c16 0x188627e88b08c07 0x18ae18e83171871 0x19560b988cf0241)) (q (w 0x2c234dce5f1871 0x45e03d8173022e 0x278a022c3c90089 0x244462462f8c5e) (w 0x31c19d40918c5a 0x32c622469f853a 0x1bbc25346ab8296 0xfc42f46bb8b5e)))) (q (q (q (w 0x1bd609489b28ddf 0x15d2386c4f71175 0x18c4620471b9c2e 0x217434e881c8ed3) (w 0x214c426885710b2 0x6c43b4469d8c62 0x213a3b9c1b3035a 0xd2c3b447838c62)) (q (w 0x152c3c2c9fb068e 0x1eae31888568f23 0x21623d7c2bf1a49 0x18c440e47d38c62) (w 0x200e14388448ff3 0x1da2403c63110b9 0x1a7634e83130612 0x5040988b550e45))) (q (q (w 0x35426d86310f62 0x1dcc4bb89fb16da 0x81425a893f0f06 0xa2c35d40d58fa6) (w 0x1c9c2ba4141886e 0x824101871a89b7 0x1aee31888528413 0x1ec209ec13d0281)) (q (w 0xc4c48f41418c62 0x16e415b80d10ed2 0xade4bb89fb12ce 0x17ac30382e70d3a) (w 0x31ac2c5858d12ee 0x24f4192858f0582 0x25dc61887848d3b 0x1c8e11a869c8e37))))) (q (q (q (q (w 0x1a723c2c49312ed 0x254c3118c470b32 0x1e0c3b9832513f6 0x2db406a8b668b33) (w 0x1dcc4bb89fb0b32 0x162c2c687ab0f06 0x24f4192858f0582 0x9f456d87f88b33)) (q (w 0x15fc69787350b42 0x17f43008399100e 0x16642e085e10bae 0x1dcc4bb89fb127a) (w 0x1f4c2c687ab0f06 0xc942c782c10b16 0xe7436245998f0a 0x9242918207012e))) (q (q (w 0x10cc345870f048a 0x15744dc87250e3e 0x263204bc4f707aa 0x1f5c0ed8919002e) (w 0x48c0a587690132 0x254c254886b046a 0x1dcc426809710a2 0x16343d586bb0f06)) (q (w 0x163c160858b0fa6 0x9444fd832507d6 0x644144827f0c62 0xb042c687ab037e) (w 0x157204bc3250b1e 0x26b412485230826 0x1cec39b868b0e22 0x1fe40df80970b56)))) (q (q (q (w 0x13dc2c782c115b6 0x162c3e9858d0f56 0x2a5a04bc251064a 0xf3c1ea893f12a6) (w 0x16ac39b89ad0aba 0x13dc2d0809704fa 0x18041cc88070afe 0x178c2f085d70bfa)) (q (w 0x1dcc4bb89fb0b82 0x1f4c2c687ab0f06 0x16643c283250b16 0xc942cf871a812f) (w 0x25dc3c885a08d3b 0x1a742a886bb864a 0x25dc4fd8599012e 0x25e19287830ee6))) (q (q (w 0xe6426980d51279 0x17f41e386230d76 0x1e0c3b989770b42 0xb042c5858d0f56) (w 0x15ac4fa83250b1e 0x1c8a06ac9fb012e 0x1546192859f0d3a 0x16660df82870e65)) (q (w 0x8142cc81e70ff1 0x13dc12882c1127a 0x38320f3c7ab100e 0x1a2c12385998c62) (w 0x9f413685ab0e76 0x91e1288773064a 0x24fc21884931355 0x15845e585a9079e)))))) (q (q (q (w 0x914341871d1322 0x91c56d87f9037e 0x163c16087830ee6 0x18042f185c104a2) (w 0x15442eb880709ee 0x1eac4bb89fb01aa 0xc942c587d30b1a 0x19c41f58b6c848b)) (q (w 0x1dcc30785ab04fe 0x1eac40384f70f06 0x1fe41608201031e 0x9141a5876903b6) (w 0x17042eb860103ce 0x16342c7858b0fa6 0x3542a885e3064a 0x25e4fd8977012e))) (q (q (w 0x1cec34585990491 0x6fc3b48273012e 0xb043d587f90696 0x175c30081e704a2) (w 0x17044fd89770bc6 0x162c3e980d50aa2 0x25e192858d0b1e 0x1a2c33485991bc5)) (q (w 0x9f413685ab0e76 0x201c27b809715b6 0x17042f185d70c02 0xb0406a82510aa2) (w 0x162c2c787ab0fa6 0xc944bb89fb0b1a 0x978ee6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,16309264602),(6,1026919682631073931),(8,106115154051119),(10,1053922586415644778),(17,515043509127709532471063355532),(18,1117019164378587264),(20,571983612963129092403693576218),(23,68915671629080378624761991),(27,100617462104214),(30,40047374898444427758836872034806734993),(31,9150620989088540393593),(34,977373488317800582),(36,9150620989089882620032),(37,481917599077490726),(45,8855473083359028437034),(48,136352395354233),(50,133605361016971),(54,5760867891106229318638368031113226),(59,72845898136035275971076235),(62,7564029863616033464461),(66,1504258905759424519),(72,133053860028530),(75,119310971830401),(78,11678122127),(79,1026919683100868776),(80,1121523313157791897),(82,9150666050926625734784),(90,75264118642582117221253288),(107,1121529364297031849),(113,954879131560116373),(114,1035949424625909954),(134,7158178969948368552070),(139,36558171682014199202284711022618157201),(143,76473745663674068514472104),(146,869295894763348113),(150,13651113095330943262770),(158,4243192539749424783379),(159,1825580289944514897476308764278790),(160,105563586306076),(167,1135026965348057115),(169,1116991675178483841),(170,120409610993820),(172,16376553667),(173,1135026965750415424),(175,133605830647955),(176,73148498426729669506531478),(178,1080990366620311591),(179,15436898479),(180,8966144560946687983763),(184,157233854144537),(190,70370489188366),(197,68727597850653),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(208,14905419600110310195234),(209,76473745663681218024734920),(210,873793445264703622),(211,129361814882706616601763866),(218,869295894494912657),(221,1094498968963309715),(222,13208413748962376736809),(226,10847144907794660253702),(227,10847144912192706764806),(234,75264192600716640591093934),(235,1288161447038353455),(236,55919534564749182701256838),(239,1292666692107460667),(245,842270998598467723),(247,31131869222130632009891854),(250,28790087702),(251,136905573990569),(252,128103306305670),(260,20605244982255134494965230216925036550),(261,10994520702001000833034),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(266,1117024653345759287),(267,8855301925677031571482),(269,1058448728716075162),(271,626468692609219500911581560987),(272,1053944579064430763),(273,1053937981860438154),(274,128655344099466),(280,9150404801458388541468),(285,1139536062601035915),(302,129205569773696),(304,869290946692645017),(308,1035937327380496551),(310,8892357563211104788625),(315,139104530112690),(317,1080970025991831720),(326,11289668611578937106450),(327,36272091640008663909163026),(328,282270278373146871828672757766),(330,828762948898177171),(338,138555110064257),(339,1089973376620331187),(340,1089971177462849682),(341,1089973376486105234),(345,3166841946426044148032764345832170247262806042),(347,604188189753600277585306419329),(349,916151800548492188690220367922),(352,1425454),(353,14832279698),(361,11437499272096421175318),(365,576524531696156722),(384,1288131758479073302),(385,614054529363309102598229131288),(387,32438411804694),(390,136352395354240),(392,1292596872448065618),(402,16107700353),(403,1139531116342124698),(430,104581381609606656260014171),(434,1441220604597829680),(440,10552519497144875737110),(448,1504321028166443022),(450,14794739153262386675778),(451,1035948323100582022),(452,1288079524898250777),(464,133605360787591),(468,126457260597382),(477,1117009269914534038),(481,139104932995265),(482,435805674616520401644369838214),(485,5111783787408652625982233968566452),(488,247615514018863101733507317766),(489,1094495119531548811),(493,12175328519691929477130),(498,128657491853515),(499,128656552321162),(500,1117012018358452376),(507,12416188481),(509,1135043460169924701),(534,16107839632),(535,133606300934298),(540,1522266157712302098),(541,1522279351851835410),(549,1089990970819895442),(556,562998336295469085),(558,66524816007216),(562,1121523862846480534),(563,15052993573043099418649),(565,106115154026543),(566,211692274780913678),(567,1288149350664855574),(570,1053963273782313099),(573,1121515066753458342),(581,1769667),(582,297135835857880420980431011864),(584,1026940025743884441),(588,9187505488733100589209),(590,1089970077145382957),(593,193522637168717),(596,990912328303599755),(620,9335079443521531822237),(621,1747464832456163372),(622,542274261241364605049249054859),(623,1080992019109970070),(624,138553297944732),(625,1139539913039519898),(630,414381199000289302),(636,194620672491619),(637,194621209395299),(638,9298280542513239957673),(639,16242229475),(640,16242262243),(651,1058466873409495179),(653,128108541304966),(659,123615100178949695544049670),(660,1711436585663037469),(663,68916852234211894783967389),(665,599232499111769452597506064552),(670,1621353597059530792),(671,1621361843598065704),(678,216198623455789070),(681,74962293209714411527602344),(683,120960977428627),(684,183632066568206),(690,76473745663680668939780263),(691,16617236416925606785221221818539524102),(696,35063092001903540909523014),(697,32947139636544433371283490),(698,1639378441399271468),(699,1974318),(706,1135039063399415980),(707,9335151511563212128460),(708,193522167414857),(716,864770301949763599),(717,93696215596106098189680687),(718,133606837731506),(723,114852675792885822756905011),(729,15238852613418789494818),(730,1139547607875928122),(731,1035928531287326867),(740,9335110971468977643707),(742,1094503367077224661),(744,16711983320),(745,127007687368839),(746,921139219441970303187357696050),(749,1121529913448792245),(750,1072111387911986405949902807054),(751,102816686727315),(754,9335169527061367455956),(755,9335174031210079256727),(756,1135043461982617780),(758,73450766964291902237212876),(769,9187559539074044993686),(774,1121523865061097589),(776,152227352245898735853438927594917568786319055415146388936003821640),(781,139104328573096),(784,76171514204247569401266278),(786,3539072),(789,8929093428119875035250),(791,8120705080),(793,14351864145614343323654),(794,13651153631026661179442),(795,14499438098204019736582),(796,770141377353924622),(797,14315123789751604543522),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,3449143),(802,539802914745270831757384581259),(803,3514655),(804,3547451),(805,3383424),(807,9187568552321285021865),(810,310372248648528833011484091986929035346056),(811,616566985831226315848868618414),(812,3416349),(813,3514653),(814,9150639005139001679915),(815,3383583),(819,539769060099315557196938428422),(820,3547423),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,37480722140563735033741346),(825,3186983),(826,1139547611231617208),(827,3186987),(829,14647165200672710262850),(830,118760746180743),(832,4722659243236857823246),(835,8590467120),(837,3547439),(839,247603725700719154157431570448),(841,3186995),(844,3350835),(845,40212879281571180919325734689263722610),(847,842273747041968275),(848,8633913996085943459883),(849,1292563332980850710),(850,3547447),(851,783706608773414958),(852,104580717175522187203534930),(853,8634062617628936134794),(854,70372704010266),(858,13208332681418425950255),(859,133603750527158),(862,4722659243236857790478),(864,3547457),(865,3318099),(866,2028448957264014187361744988487686),(867,3318109),(868,14942313105852063088706),(869,9150449851754151936057),(870,1035908187906162790),(871,15052993570294320398402),(872,4722929499351238410332),(873,19194372122),(875,15503638582),(877,43985431379982),(878,3514703),(880,3187027),(882,1089951383434608754),(884,8892357580805304238225),(885,75264635336085756714516649),(886,481935743770910734),(887,74961887183172657988239424),(888,8486322008206566809616),(889,3514715),(890,1414193508872806429),(892,2515266406971510306941989988876316),(893,131951194357894),(894,8412701696994047139994),(896,68915671624569631903293579),(897,4722911482202406191160),(898,3514721),(899,1116972981198831736),(902,9150638968851158327395),(903,3449191),(904,3481959),(910,3416427),(912,9150638998538911440939),(918,8389558363),(919,15705358563),(920,12323506033797517328398),(927,297140974714950986839901093940),(928,1080969473349263407),(929,1859759),(931,623997044361407791257462669479),(932,14094229639),(933,104581381609640741120475162),(934,16645005533),(936,576529479565533272),(937,8389353552),(939,8590688336),(940,819738705199775883),(941,3408000),(942,3440768),(943,3473536),(944,8590114830),(945,623997044361407791257462661287),(946,23623311433),(948,864790096045736065),(953,15369502849),(961,13087801473),(963,981863892194385942),(964,1090000867967975594),(969,106115020226720),(980,208915598835803),(981,126456723152998),(983,1026922431410167976),(987,125906296438807),(996,7017998479299053705291418459914246),(997,104580717454782197068726298),(999,819735405792378934),(1001,128655746408554),(1003,864771402066083904),(1004,1558296054712647739),(1005,136354072633434),(1006,8929066404873044705419),(1008,981883686357368922),(1010,1585403424383631452),(1012,1558304301049856059),(1014,576519582350270546),(1016,481935743770910742),(1018,2454431560583041301546289728946210),(1020,105565331136566),(1022,1135006073687965820),(1024,1135041812513890484),(1025,1080966172868272179),(1027,133053792919666),(1031,12765561280206010277917),(1032,131957100691503),(1033,1116992773347090489),(1036,1558304301117038618),(1076,106115153993775),(1079,1053958323832209555),(1109,1135043461781430389),(1125,133605361385670),(1126,196819561537571),(1127,1026942225639678146),(1129,136354877939814),(1131,299615947582670724200646901778),(1132,136355549216857),(1133,157236270161942),(1134,3449209),(1135,3088705),(1136,1085497266528452713),(1137,3481903),(1138,3383599),(1139,7969669030370274263054),(1140,576527280542253112),(1141,12766227891575069573179),(1142,8590655568),(1143,4722884455657577693222),(1144,576527279736946744),(1145,5534437603312335929358),(1146,1026940026280878283),(1147,11142297321521979711530),(1148,131956026343517),(1149,3506304),(1150,1094501715594895495),(1151,576491542320398358),(1153,16616688715104353277841031299877453839),(1154,108205613165563492789141574),(1155,76473192009122789901680778),(1156,157236270161934),(1157,8965991420966902775942),(1158,282280554095039643588122443794),(1159,11437526296992653131814),(1163,86447125308448151752818735),(1165,576529479901085761),(1166,157233853964302),(1169,4611978784842518511658),(1170,136904768422041),(1171,1139547611231568050),(1173,3481935),(1174,1085473625417785504),(1175,105563317870616),(1177,707150362641645626),(1179,576496490122526745),(1180,3416379),(1181,2580767),(1182,105565599572026),(1183,119859653386330),(1184,1134987379708313724),(1186,14765744323),(1187,172635338530842),(1188,16980418780),(1189,252231819058167830),(1190,4722830383870988599310),(1191,4722830383871055749134),(1192,1040432131183337622),(1193,9335079443522806939842),(1194,3416445),(1195,136905573728409),(1196,1089977225246474354),(1197,14315123807345938333762),(1198,133606032556210),(1199,16309330098),(1201,26391433494550),(1202,1597590),(1203,1139547611231699122),(1204,2892111),(1206,3416411),(1208,1135044010932404326),(1209,1139547611231748312),(1210,2744607),(1211,16644571265),(1212,136351656714294),(1213,1035930179346415643),(1214,16644964481),(1215,16711983288),(1216,116006866083914),(1217,166037463367727),(1218,8929260079446553149574),(1219,3449203),(1220,102266796662930),(1221,2028404384168011861222355525255174),(1222,2170465435547780508135207559380998),(1223,113643749955256794804297784),(1224,3416435),(1225,11142315338119445266446),(1226,9150639008432972570679),(1227,8486484144393913065499),(1228,3947868971642804027406),(1229,1116976274834137143),(1230,1892398),(1231,9150639005139001606187),(1232,127008089751687),(1233,1418704259755442268),(1234,1338782651207984607975840436797446),(1235,990912328639144083),(1236,1139544862318485724),(1237,76472970792326687528386754),(1238,3481963),(1239,139104060407989),(1240,1121528811319795872),(1241,1414193508872806426),(1242,8120926233),(1245,576519580135342127),(1247,14698438810),(1248,34458075586179676921987090),(1250,1026932878716641415),(1251,133605361270938),(1252,1026942225169875094),(1253,14094508182),(1254,1103501219409182857),(1255,864793395117564060),(1256,100615380688935),(1257,8634112159971199967296),(1258,1139547610493149365),(1260,9187577558973267247304),(1261,1914056233065988110),(1264,8486326530506415587462),(1265,8590467128),(1266,238052857880624),(1267,9298280542513307254996),(1269,1094477526070509718),(1270,7261870236196289693586831184281622),(1271,1094477526070542490),(1272,1925166),(1273,1085497268139327537),(1276,1121530462131003561),(1277,16913006721),(1280,133605831188693),(1281,1094498968963555482),(1283,576510785988304918),(1284,106115154428032),(1285,120410617782426),(1286,98416760938634),(1287,1094498968359362743),(1288,1026926829188128907),(1289,32438747480093),(1290,563016481593032760),(1291,8590688344),(1292,576511335945879578),(1294,68725584314442),(1296,1053963273782313164),(1297,252231819058135054),(1298,175930249584696),(1299,70373106638865),(1300,7505387856700126030729720984199195),(1301,109412682498185),(1302,2744448),(1305,576509136183967766),(1306,70374649970705),(1307,157234122432534),(1308,1558314197728321562),(1310,4722780864069048614938),(1311,8590319642),(1312,1099011914909311159),(1313,102266259726474),(1314,194069171617862),(1315,8590147606),(1316,131951060058134),(1317,1121528812863414441),(1319,9298212957725321977899),(1320,52174511276860419380520079875125870617),(1321,70372703944730),(1322,19193315345),(1323,981886983817609243),(1324,70377133506589),(1326,9335174029561080512725),(1329,576529479565672540),(1332,576493191252230170),(1333,1035946675645513922),(1334,6494042137350181486614),(1335,14497235079),(1337,1121523865061089449),(1338,8486331036855090659496),(1339,102266997989527),(1340,2515308503280075497729613917339700),(1341,869295345343209638),(1342,1094498966614499475),(1343,1121529913046130869),(1344,1121530463808970968),(1346,1121502422369616022),(1347,1139547611231781084),(1348,1121529912375042229),(1350,1121496923670519958),(1354,1080992019110232231),(1356,1558296054712582203),(1358,9298276039463033012434),(1359,8929061902373466005673),(1360,626472924476876542457144828104),(1361,133053122240658),(1362,8389353560),(1363,576511335207616526),(1364,70374918799377),(1365,14496743495),(1367,986403780672577675),(1369,19193348113),(1370,101167352135815),(1372,193519952724033),(1373,8389140528),(1374,133605831123122),(1375,40686628061198),(1377,1558314197728321565),(1380,576519582283071502),(1382,70373106712624),(1383,8929066404872709161106),(1384,8929264569304701395113),(1385,216198623455821841),(1387,43985431379985),(1388,133605428519114),(1390,136901480038553),(1393,101713416527937),(1394,15089733922307694616582),(1396,68727597850716),(1397,576511335207223318),(1398,132504036917312),(1400,101167351095319),(1401,1666466560019808338),(1403,13318846477486608433158),(1405,259998239548003133278107533346),(1406,1630361895557636173),(1410,175934276608065),(1411,133050571571281),(1412,5132066196407620016681475903127746),(1413,626472924218563573681246240962),(1414,203417369329699),(1416,1558314196654506013),(1417,1292601819713462301),(1419,1765467133854670854),(1420,901329760961706433388141428779),(1421,576524531696156754),(1422,1396214294534086678),(1424,931039717589282765552942252104),(1425,626472924476854024459007885506),(1428,9187564044322335940742),(1429,9335169527061367455961),(1430,8892393620597372199057),(1432,1089990971088339142),(1434,13208337187768711651403),(1435,15089733908562725429258),(1436,2028448958775319035842518483009570),(1438,599232500034174211926862971030),(1439,9187564043225643098295),(1440,1085497268138287153),(1441,157235599204378),(1442,1378133375638200343),(1444,111838108835827811588194388),(1446,14496194583),(1447,8412584586908913606795),(1448,62871706699349633019265160),(1449,1085473625417654417),(1450,1932103070188789786),(1451,1666466566462398514),(1454,120960977158219),(1455,14094090329),(1456,9335169527061703000269),(1457,1094477526137757862),(1458,8412710713539151020189),(1459,1139544862318362829),(1460,8929061901822569136274),(1461,136904701452438),(1462,1121521666105114818),(1464,1121502421899804825),(1465,9298280542513911234761),(1467,1288079525166628878),(1468,1121523865061171353),(1469,8929093428670369226921),(1470,1094495670428213395),(1472,1085495067303846033),(1473,138554908754132),(1474,1121523315305275561),(1476,7121271971550816567440),(1477,157233853972505),(1478,76473745663674071132086466),(1479,1441220608355999797),(1480,14094483479),(1481,8412701700842472407194),(1483,19194404878),(1484,6368958896100904042723409526079528),(1486,1026942225639629000),(1487,133605159788691),(1488,1121529913046376658),(1489,136905506963669),(1491,1089990971155439762),(1493,73450729886136376067539078),(1494,1139547609419415733),(1495,14020966716625669070901),(1496,117269494144196338226946082),(1497,626472924513747514806054297794),(1498,252231819058159630),(1499,9335174027911947329752),(1500,2974031),(1501,1139547610493460696),(1502,14942272563556993163270),(1503,1639378441399312428),(1504,1441222253865246745),(1505,122105197422654854925770786),(1506,102816485294234),(1507,819754099772031030),(1508,100065222467638),(1509,1630361895557619754),(1510,106114214731921),(1512,869294794916208694),(1513,70427603630808318149271692),(1514,601707171482019217629267410998),(1515,1121529913046163637),(1519,76472970792326687394119834),(1522,114912589840528),(1523,8523422703179470684310),(1525,873796744135131270),(1526,8966135548799832473746),(1527,14020102025498824892461),(1529,126457931284614),(1531,133605831172274),(1532,133605831172277),(1533,8966135553747634798738),(1534,562985691509047338),(1536,73147133372170714242826386),(1538,599232499111764944048062873734),(1539,2089335797133173826439968242941962),(1540,13651113095330943262802),(1541,15369437304),(1542,576487143736950822),(1543,11437499272096421175334),(1544,29922832695026112912244742),(1545,15638012054),(1546,777520040665255826518918438959),(1547,16443654365),(1548,1878064273109434418),(1550,8634058074443668545626),(1551,9335174031210079281335),(1552,70372435369998),(1553,8590319638),(1555,70372435550233),(1556,9597616150),(1557,134156727894235),(1558,131953878859803),(1559,1585337445967921181),(1561,29058351118),(1563,163425616307353245215308726278),(1564,1089970077414260850),(1565,8412584591307564245127),(1566,564559297937638673671957897362),(1567,837768498281513018),(1568,864790096045736000),(1570,1053962723422060682),(1571,139104597278893),(1573,138553096110173),(1575,14295900304),(1578,869297543225475216),(1581,1504261105521393734),(1582,1504261105521393678),(1583,1094501163355758726),(1585,100617260753031),(1589,1974499),(1590,8486321992267675230262),(1591,1121502421899878560),(1592,972892980448002194),(1593,9187577558973266985127),(1594,1058466873409249419),(1595,1139543212648267957),(1596,914332989407846546),(1597,6174736449),(1599,9187577554575019221164),(1600,1414189110826254383),(1601,990912328639144093),(1602,73148498570862451714842824),(1603,13355929156955920621615),(1604,16913465473),(1605,1121502422369714342),(1606,35737819283481),(1607,1121523865061171383),(1611,1049465171041706152),(1612,1135035757280059467),(1614,1049465171511754946),(1615,8929061902373466046630),(1618,136903292166328),(1621,8892199938323725557814),(1622,7121262966551994310710),(1623,19193520150),(1625,9298276039463032750258),(1626,175930249584688),(1627,21475369016),(1628,73146875099735434166681735),(1629,102265051635847),(1630,70729023428980979499384970),(1631,13208386729564038815782),(1635,7121276478999942758446),(1637,101167351849095),(1638,75264635363083714307678375),(1643,1121530463808970936),(1645,1116991675178483832),(1652,124806650757288),(1653,8412557571359201657000),(1654,8412526040113757872262),(1655,1135041812513841332),(1656,1135040163111444597),(1657,9150404784419448447030),(1658,133605361385607),(1659,15089733908563463725062),(1660,123615100178949695544115210),(1661,990912328102273181),(1662,1058466323049701515),(1666,9298262511619103187123),(1667,120410617364555),(1668,101167352135827),(1669,69823878640316744065187990),(1674,9298280542513306992820),(1679,576524531696025650),(1680,1053941280395296874),(1681,70374851567630),(1682,1026919682631098536),(1685,119857236893723),(1686,1288149350664855566),(1689,70730203930465924903460878),(1690,100953939833753197487767566),(1691,1139547611231748280),(1692,1035926881885814886),(1694,9150620988537844391975),(1695,1094500068474699926),(1697,133605361328329),(1699,23689814038),(1700,183623408468015),(1701,1288061932712206361),(1705,1121523315305357481),(1706,134703060787329),(1707,1288079525166833686),(1708,14942159963120948363279),(1711,532528),(1712,138555110088899),(1714,124806113878154),(1715,157233317101585),(1717,29058670648),(1718,14942425704639981224002),(1719,175929981149209),(1720,15053106169082238533698),(1721,6863017558368784269427),(1723,1914089222441812010),(1724,1522279352187379730),(1725,14351864159359312551942),(1728,1558361476728315963),(1729,8590688273),(1731,70377133441053),(1732,1121529912375124149),(1733,14351864157160289263626),(1736,532536),(1738,576523978181894170),(1739,97315369525304),(1740,1418666321905950745),(1741,1292596318933803034),(1742,157233853874183),(1743,108816532174561988472799270),(1746,767614100285683728870908674075),(1747,2028404386283927211470834052063238),(1751,75264635322574957832405161),(1752,11142099159290017587238),(1754,950361788171845811),(1755,1139544312294162610),(1756,166029410254886),(1757,1089998668676251814),(1761,67797402372312751034125638329052971018),(1762,1515585),(1767,626472924366146514227314466984),(1769,576519582752784426),(1770,123323642009937538569273382),(1771,59485386955573298366970991795922845730),(1772,12282405030),(1774,238050374803503),(1775,2028404388097315963414624241598479),(1779,9187527987488173162550),(1782,42041886280970014250817021570335572137),(1784,16107307089),(1785,1425423),(1788,1139547609419391129),(1790,1116971880478531599),(1792,15369650290),(1795,8120705079),(1796,7158165463545855164550),(1797,8412544060560386654376),(1799,10134487087),(1801,1135026962529230864),(1802,131956026343451),(1808,68916815340722098231640220),(1809,15052993575241854238749),(1811,193528878596176),(1814,70374851567638),(1815,98414881103898),(1817,576519580135317530),(1819,837748699890663471),(1821,21475369008),(1822,1121528813870317752),(1823,15384998938672699645978),(1824,70374851715098),(1827,75264635363109005356892328),(1828,1135007167763120182),(1829,837769592356388891),(1831,1121528810715816089),(1832,136905372278937),(1833,14462490561363849658374),(1834,68727597654081),(1835,166029410197518),(1837,65288783476248604570755222),(1838,4496506894),(1841,66800826302568819349110920),(1843,1121529912375025817),(1846,131953476337832),(1847,72538648572195291275821096),(1848,1135035763588415581),(1849,9003105606937009922230),(1850,1360145915297783846),(1852,1139516270451359802),(1858,108203104088588605979025455),(1860,157234122432526),(1862,1053948423999258730),(1866,9335174025712857014465),(1868,133605830860978),(1870,16913399937),(1871,1080992565912002603),(1875,64079857665638975358959705),(1882,157240296693789),(1886,1117012566838542363),(1894,138554572505181),(1896,1121502421430018193),(1902,1085473625350676640),(1904,481935743770640398),(1908,981890832914423898),(1911,8965959893569615552647),(1919,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c4bb848f0dd1 0x35604b83250ee6 0x13dc2d48c330e75 0x1f4c21881230b82) (w 0x162c2558b930c46 0x10ac2038be50ee6 0xc9462781a3100e 0x15820f3c97713f6)) (q (w 0xf5410284171772 0x24f42c587d309ee 0x2e5c19d4245864a 0x15842d581fd04fa) (w 0x1b64334871d1322 0x13dc1ea84170dbe 0x188c2e0858b0fa6 0x1eac0f3893f048a))) (q (q (w 0x68c20388070b1a 0x27ec06a8c4f0856 0x233c20e832512ee 0x25c1e087730f06) (w 0x25c06a8598812f 0xcc204bc3250aee 0x204c36540d58456 0x916292872e8347)) (q (w 0x91e5408c9d0c09 0x79a203c0970c09 0x16842c782c10b32 0x2e042c682350f56) (w 0x79e4fd838d09a6 0x19d2292c5e11909 0x25dc04b89fb056e 0x1546318876e856f)))) (q (q (q (w 0xc942ccc0990aed 0x1a765db85a08b3f 0x133c1cc85491775 0x25dc3c1877309a6) (w 0x133e4fd8097064a 0x39c218831114a9 0x1eac27b847d08ee 0x201c2c5858d0fa6)) (q (w 0x17041dc89fb12e6 0x152421385510c0a 0xc4604b8977064a 0x17842c081e70731) (w 0x25144ea86050ed2 0x292c4fd84cf1292 0x79e192809712ee 0x2f7c1e78123157d))) (q (q (w 0x14ca1dcc9450956 0x26bc2ff87690696 0x2a841cc857f16ce 0x79c2a08c9d087a) (w 0x292c2678949128a 0x25dc192858f012e 0xc442d041e793f6 0x27543b48581046a)) (q (w 0x25c52581e70a92 0x79e4fd8977064a 0x48c23e8559095d 0x24ac0bd817901ce) (w 0xc4639d87370cd2 0x27ec62381f70ed1 0x25c30482bf012e 0x162c27b87d28aa3))))) (q (q (q (q (w 0x1566192858d0f56 0x1aee5118b4d0b59 0xc8c21889a718e1 0xd2c2ac87690b52) (w 0xb9c35d8287127a 0x167c18881e70ff2 0x201c2f185c1012e 0x27ec26785510bae)) (q (w 0x30243e941e792ee 0x32743d5858b0862 0x2514192860b1c7a 0x170404b859f0622) (w 0x133c2a885d7100e 0x79e0f3897713f6 0xf540bd89750835 0x24fc3fc87d301da))) (q (q (w 0xc8c598892f0736 0x162c0fb860b0bc2 0x25cc52581e70b3e 0x25dc04b83250a96) (w 0xd643b4431193f6 0x133e18889fb06b6 0x158457e88cd0411 0x1c3c1cf813d0aba)) (q (w 0x3b8455f84f70e3a 0x201c33086631cba 0xf5415b8d2d0276 0xd1c3e9872f127a) (w 0x183c0d78d5518ee 0x79c49f859f13f6 0x15043d58537099e 0x188a09ec977064a)))) (q (q (q (w 0x16045438a6b0a4a 0x15242a0813d0ed2 0x25dc192809713f6 0x4f60f387830622) (w 0x50649f812b0281 0x25cc55f839b1661 0x27ec4bb8097027a 0x167c0f384cf0282)) (q (w 0xc462c587d2856f 0x18142f082b707aa 0x25dc192809713f6 0x25e09e81e7127e) (w 0xc4209ec40712ed 0x152426c81411dc2 0x25dc19289fb027a 0x24fc3c187730b3e))) (q (q (w 0x187c04b84b503ce 0x20ea04bc09713f6 0x13ba09ec46f0602 0x25c47d41418976) (w 0x2c215bc64703cf 0x176a180c07b084a 0x34415443118632 0xc961a180968553)) (q (w 0x367a203c1e315f5 0x200471e446f8592 0x25c4f144cf99ae 0x149637485a089b3) (w 0xa6e14d8c6b1d31 0x1b122a0ce9f0495 0x2a6405d844f00a2 0x643798e41101e)))))) (q (q (q (q (q (w 0x291c47d864702f2 0x1d5c50b83b30252 0x64101898a8aa3 0x291c0bc8331009e) (w 0x1d6c49c88fb0c8e 0x15661e18832809f 0x12b22cfc6291b0d 0x2b5a2edc4ab18f2)) (q (w 0x1dec45b8df107aa 0x1aee0e4861a8bc7 0x227c67580371cd9 0x2b8c17040378392) (w 0x25c35d88c3066e 0x1b2e01b833f10b6 0xb8413e87630575 0x261c360836705ce))) (q (q (w 0x27bc2c9875d0c4a 0x8cc04b885b0d96 0x1aec0e88037067e 0x25c18782a4806f) (w 0x1b2e01b82e28d77 0x1b6642d809706cd 0x1ae436c830f0619 0x1aea36cc2e70c96)) (q (w 0x1aee36c80970686 0xc34152c3430549 0x216a01bc037150a 0xb9c01b86d989b2) (w 0x1aec16f40378d96 0x1c6e04b8a468d97 0x72438d833d04f5 0x39c19d81230d96)))) (q (q (q (w 0xa94012427b806e 0x94404084dc804b 0x38543438761188a 0xaec218834d0e36) (w 0x39c3ae89870b5e 0x22dc45784f7006e 0x216c04b88bf0b26 0xcdc13e8595004a)) (q (w 0x1bea012c27b053e 0xcd435d8ab50bbe 0x1d82012c0250432 0x40437d427b812e) (w 0x1b2e01b82a581fe 0x1c6e66682c51cd9 0x223238fc0970eb5 0x33bc3e084751586))) (q (q (w 0x1c7c1a183411186 0x16ac39c89910de6 0x22bc2c988b709ee 0xa4c13e88bf0d96) (w 0x2d8c60b85c105be 0x43c0c347238d76 0x26c13d834118de 0x181c0f9824f0102)) (q (w 0x39c2ca87230c12 0x943658219006e 0x25c536410f8d76 0x43c675833f046a) (w 0x86401b80e7113e 0x43e35d82df0d96 0x1b2c073809b1491 0x230a0c3c097006e))))) (q (q (q (q (w 0x39b41a581771626 0x51444682c50f82 0x137466688b70246 0x1aec07385930676) (w 0xb743658219004a 0x61c08781c9006e 0xdc11a871a806f 0x43c0e480250d76)) (q (w 0xdc19f871a806f 0x1aec012810f0392 0x21241788834804b 0x223409d8844806f) (w 0x61e1fe8b50821f 0x2c0a5886f1889 0x9ac1388c3883e7 0xf362a383cc8433))) (q (q (w 0x2aa26ec1850161 0xb6a0fcc1f9192e 0xf0c43b42db89ee 0x151e00886291106) (w 0x151c35dc0971c1d 0x151e14e81990d4e 0x151c353c58f0df5 0x193c05a4547853a)) (q (w 0x193e04b8c22816b 0x308a2a3c1010a8d 0xd0c74e46cb9d3a 0x25fc0d4823a8e37) (w 0x1df416d87768e47 0x9cc13d80870ef2 0x168213dc3c3012e 0x2734020857f084a)))) (q (q (q (w 0x1060fd83c90226 0x104132827b0581 0x152c52586070b82 0xa7c13e8723013e) (w 0xc16e80e70526 0xb644bf8547001e 0xb02020c58b0b1a 0x163c26780b50d76)) (q (w 0xa4c16c829f0082 0x2d6096888a8083 0x112a096c0410049 0x4b416041fb88c6) (w 0x9962388aae825b 0x10409680e70d95 0xb761b4885a84f7 0x8ec380826509c1))) (q (q (w 0x10243c485970a8a 0x18243038b6d07fe 0x9964bf800f182e 0x2e14304823b19dd) (w 0x145c256859716da 0x10264bf800f0952 0x7ee5d381fb0c11 0x27c11b8c2900d5)) (q (w 0x39c1f28597170a 0x9942048e9d12fe 0x4b411e8337066a 0xa7c14985470082) (w 0xb643048d050726 0x8dc2c88c9c846f 0x99420481fb001e 0x4b411e8337066a))))))) (q (q (q (q (q (q (w 0xa7414985470082 0x8de16c860b053e 0xe6414ec3e10f11 0x18745c2854f0b2e) (w 0xa7c11b823b0bc2 0x25fc0208547001e 0x182419a812d047a 0x223211bc2d90c16)) (q (w 0xd0c04b87c1140e 0x39c11b848104f6 0xcdc19a82650812 0x151c020812d047a) (w 0x10614f829305b2 0x39c02083410c9d 0x25d46a44041825a 0x1c41e2412d995e))) (q (q (w 0x152c68a42378006 0x342c3b142658626 0x27c189826505c6 0x9960208293053e) (w 0xc1466d8869198d 0x18b4381427b8616 0xc3c6058e0a8527 0x38bc17042d98bd6)) (q (w 0x2243b5430581ce 0xe4e0f487ae8617 0x33aa1f0c26706dd 0xb8c170833f0392) (w 0x322c1e38a9487cb 0xa5e14b8d890622 0x1dfa188cc890619 0xd440a944098c5a)))) (q (q (q (w 0xf0c76e842586aa 0x118e0948ad28897 0x33b2182c305148d 0xb7c0e481cf067a) (w 0x25fc19f83e50082 0x10417143e5861e 0x12a61878c8b0083 0xc6019803113d5)) (q (w 0x1a7a015c02b1ddd 0x33a44ae40338466 0xa7c4f782330726 0x283a0f4c2bf03d2) (w 0x1a7c06580331aca 0x7a417240338016 0x2eaa065c29f05c2 0x32c0af87430a62))) (q (q (w 0xa7c002803305ca 0x215c16d885c8067 0x2c20f4c09710b2 0x10416f42db8312) (w 0x22dc29287788083 0x2f7a12bc87304ae 0x19f216fc38f087a 0x1021c9c39916da)) (q (w 0x6220e5c1cb0626 0x133e05680ab006a 0x16e2048c091012d 0x18a461744e18bae) (w 0x14962698b608a2f 0x5021c3c005070d 0xc3c13d41418c52 0x112e225809684f7))))) (q (q (q (q (w 0x1d4201fc62d007d 0xe344e245318c52 0x16e600586aa8a8f 0xb7a11bc1a9046d) (w 0x122c53542df872e 0x1aae2458c9c8d3f 0x195a10fc3dd043d 0xe3c0724657967e)) (q (w 0x1aee04b86ee81cb 0x101a106c18f0419 0x18a452c44078a0e 0xf61c7803c8d97) (w 0x45a2b3c3770acd 0x25c16e411782fe 0x8260c7820885bb 0x246a12bc25104ad))) (q (q (w 0x1ae471d46318c62 0x14d42398a728ddf 0x15140e6831305c6 0xfe2f5803e88e7) (w 0x39229ac3910a8d 0x189c36840e58716 0x151e1848dce8717 0x16da01ec4270079)) (q (w 0x3f430145b781fe 0x95e44d82568c07 0x11b2368c49719e9 0x5340f547018132) (w 0x1c0e6ee86de83d7 0xf5420b84e90dd9 0x29ea274c7030132 0x92c64081b704fa)))) (q (q (q (w 0x30aa376c68b0c92 0x105c1e78ad90c3e 0x1c8466d86ed0dbe 0x13a4448858d0e5e) (w 0xc34424858b1176 0x108c2c788171bfa 0x1b7e18883510efe 0x2bda376c3550621)) (q (w 0xcc46cf8085025e 0x1a2449c870f0dba 0x92c14586830d0a 0x13dc0db87c51332) (w 0x76c4628c9f06ae 0x1bb413d8cdb0dbe 0x22cc3fb887d06a2 0xc3442487210b1a))) (q (q (w 0x37f4188858b1176 0x1dfc211858f102e 0x60c50987c4810b 0x21242c58721010a) (w 0x205c188830d0896 0x21618883430b1e 0x184042897d0619 0x2162c1855280c3)) (q (w 0x2b42097c1c90581 0x18418785451a6e 0xb6616c806084f7 0x2dec0e485e705c5) (w 0xc362ca82d90e5e 0x264160859306a2 0x184187834306aa 0xd542c9830c8623)))))) (q (q (q (q (q (w 0x1a186c061061e 0x179c2b18a871646 0x19d469b83c70b2e 0x17ac60582e3193e) (w 0xf1e13d8061061e 0x2db415286390539 0x18418785eb1816 0x165c0b080e710ee)) (q (w 0x15940f6861d14e6 0xc3c1e381b718e6 0x21dc18682c10622 0xd5403082d904f6) (w 0x3a7413dc34306a2 0xc3619e82d8853b 0x164c188c29d1411 0xaf4723847a878f))) (q (q (w 0x9ec18783cb16f6 0x12a464583110b2a 0x30ec65e42bd80c2 0x17ac6058ccb078e) (w 0xaf414b84a9061e 0x1bec03083110b2a 0xc3c64582e30192 0xc3c53e42bd80c2)) (q (w 0xaf40e786fb00c2 0xf1e18885950e5e 0x1d1c225c2c518e5 0xaf41888595078e) (w 0x164c030830f04f6 0x137c23242bd8622 0xf2c0d5876101ce 0x9ec14e8061061e)))) (q (q (q (w 0xe6426a8b88878f 0x329423a8c3d01fa 0x110c5fb8ba317e6 0xc3c2f58c0b052e) (w 0x2c007800300c2 0x178a14bc72f057a 0xa74446810f04ba 0xf1c12e829688cb)) (q (w 0x44160808908ca 0xc32008c77b053a 0x104188833f0392 0x184187801104bb) (w 0x184187825c8023 0x23d456c864484bb 0x323c02280ab119e 0x1764126807103f2))) (q (q (w 0x72416283cb05b2 0x9ec2f58c0b18e6 0x26c12e800f0006 0xdbc0c28183057a) (w 0x44030830f04ce 0x93c109835e808b 0xdbc0c180451bb2 0x18418782670136)) (q (w 0x97400882bd04f6 0xc42008c29d1412 0x2e0a008c0110b2a 0x181c23484710b3a) (w 0xbc11e86571652 0xcfc13282e10082 0x17ac60580110786 0x182022c061061e))))) (q (q (q (q (w 0x114160407187ca 0x162c008404580e2 0x2664578846c80e3 0x26403888bd149e) (w 0x11400883c31096 0x6dc2358061061e 0x32040fa86b28137 0x11ac4258071117a)) (q (w 0x9f402280110786 0x26c17180e71916 0x442bb8061061e 0x1160ef89088023) (w 0x1863ca80ed1045 0x1d2a038c35d1125 0xbfc424409b829e 0x61402141df8f1a))) (q (q (w 0x32ba08ec11d0236 0x295c0bc41f58d46 0xa8c2df41f99a5a 0x2db45394213888e) (w 0x97664c8892849b 0x27a132c44f1381 0x9ee4b38a870472 0x216a01bc0371035)) (q (w 0x154210ac82d042a 0xf1410b4297897a 0x8e611c8a86842f 0x224414ec2f11449) (w 0xb1610a8d90857b 0x364216cc2ef1b21 0x3dc069430d8346 0xc3e17d836a81a7)))) (q (q (q (w 0x2b4055817f1455 0xd761f183d28623 0x13bc27984211ae1 0x2ebc117863a86bf) (w 0xda41b381e10c32 0x836114820c878b 0xf1e197832d00a6 0x572159c3b30565)) (q (w 0x194432080db045a 0x33d206dc3850d9e 0x175c0fb415d8902 0x1e541778850845b) (w 0x21240ef862e8797 0xf4e725882283bf 0x27921f2c22d023d 0x119642d80970e82))) (q (q (w 0xd9c27882b309dd 0x196435c86ff06d2 0x294a159c6610cbe 0x1462f43678262) (w 0x12a62d18b7288d7 0xbb45d88db10c75 0xfd42ae44df85d2 0x77428f43ed87da)) (q (w 0xafc08f41dd83ca 0x79633a822d0ba2 0x303435c82c906c9 0x8b6102864b1376) (w 0x298a15fce730c11 0x13dc42045458c52 0x31b441545519086 0x158e4d183308aa7)))))))) (q (q (q (q (q (q (q (w 0x83a29fc7190a7d 0x8e40f245658cfe 0x14c1cf86c483cb 0xeb421b84331796) (w 0x13dc40c841b07da 0x24ac1ea8c5d0fda 0x23ec379875f135a 0x10de21087568867)) (q (w 0x32e22cbc0f91519 0x18a4746459d800a 0x11f22e8c0970c5a 0x17c439645d984d2) (w 0x29ba2f1c9e3142e 0x3e42ce45e79dfe 0x18e674a8c7e81f3 0x110c256874d1855))) (q (q (w 0x123c21f869e8c8b 0x111c4c4443f871e 0x16ee2eb84e10b76 0x1faa328c0ed11b5) (w 0x195e0c781931796 0x35ea32cc2e91449 0x20e0bd81770106 0x238c19989d10495)) (q (w 0x5e433086651272 0x190417b89e28667 0x369a33fc8a10fe6 0x24461146859782) (w 0x191c2ab89168d47 0x6043ab88fb096a 0x2c1c35180ed0f42 0x2054008882f0122)))) (q (q (q (w 0x25640df86208aaf 0x198c32182d70686 0x2ed417a8caf118a 0x1886008882f01da) (w 0x10c0f8c1f106dd 0x10e08c811b0792 0x10c08cc33f0c55 0x21c2ab86210f42)) (q (w 0x1413e88150efa 0x1a6a021c0c30192 0x4660c28119067e 0x1e840768c231029) (w 0x2442abc011105e 0xa6406180430232 0x10e0088aa30192 0xd0c46386270c49))) (q (q (w 0x2562061c669118a 0x46619f862b036a 0x1df214cc62714b1 0x30c40a8d670232) (w 0x22c42c688be8187 0x21c008882f129a 0x7f446286270efa 0x231c40a81190676)) (q (w 0x10c06181230686 0x256406b88be8087 0x308441740438086 0x10c2ab40878022) (w 0x8641b740438122 0x26404880868187 0xd3c31580c2810f 0x1f0c0c088bf06a6))))) (q (q (q (q (w 0x1e8447d86471d12 0x211c0488099010e 0x1362021c8150086 0x10c3d0885d05fe) (w 0x2f0c1878640810f 0x1fcc30c8baf0ade 0x217404b88151142 0x152c24e40918086)) (q (w 0xbdc3058bad0c82 0x22843f982e705f6 0x22e404888c713c6 0x107c2c584670d92) (w 0x121424489550d72 0x1d6c32587570902 0x25c4508879142e 0x2314021885d0f42))) (q (q (w 0x11f2048c087117e 0x205420c839b1c1e 0x10c04b88fb0dba 0x120427388150132) (w 0x136442e40918122 0x2284129825514a2 0x25c312864910ba 0x205445c82050086)) (q (w 0x1894360885d06d2 0xd7a061c043012e 0x25c45088790cfe 0x25c47d870510ba) (w 0x217440a825504a6 0x309c41741198086 0x152c2d0857f049a 0x231c1a3834b1872)))) (q (q (q (w 0x21ec45182510232 0x10740618847118a 0x2054021809711da 0xb9c4c180408233) (w 0x464646836b105e 0x217404880c3108e 0x1b0404388c50f42 0x10c04b86250d16)) (q (w 0x21e45f858b102a 0x23b425b84210d9d 0x1c142518467142e 0xbdc65b409191f6) (w 0x95417d8acc8187 0x291c05d84a68233 0x86647d86f3026a 0x21ec45181170921))) (q (q (w 0x48c31289e504a2 0x191c40a809902f2 0x12d4476841d010e 0x25c47d870509de) (w 0x46a08bc04310ba 0xf461c411b87ee 0x2c41cc802d00f2 0x228c01a8301015e)) (q (w 0x103201ac17f10f6 0xe41cc8c390b06 0x2b405880630076 0x37c01a86e500de) (w 0x45c08d80dd01c2 0x23b4277841d096a 0x1c1445f887b1146 0x27941288c2301ce)))))) (q (q (q (q (q (w 0x23ec42e88150c4a 0x21c0bf8043012e 0x30e40b78076807b 0x18c01d80390732) (w 0x1b9403780ad0162 0x38406f86e9006a 0x5fc43d88a301ba 0x5fc01e84810236)) (q (w 0x308c07388bf010e 0x205431289e504a2 0xd6021809710ba 0x2f0c32680d900d9) (w 0x18f431986cf1c46 0xeb4010841f19ee 0x94c04c8d49082e 0x36a01cc127016e))) (q (q (w 0xf65d7861708ae 0x1b6125855b0a45 0x20bc6c882e71d4d 0x22e4458806d037e) (w 0x254c2c5858d0076 0x107c207803d118e 0x118450b8757086e 0xf3c25784b3096a)) (q (w 0x1f0c095888f0072 0x95409180b7006a 0x26461189e502f2 0x1c3c47189550d72) (w 0x189432d86470dba 0x1d743af875b0c96 0x228443c87f311f6 0x25c40a887b1146)))) (q (q (q (w 0x21c021885d020a 0x2a9a01ac8bf0146 0x12cc25683cf096a 0x1bfc71384aa8073) (w 0x5e436d865f079e 0x205201cc0390246 0x10c42e8097144e 0x3a2201ac0350efa)) (q (w 0xc54170403b9276 0x10e0fe824e807b 0xd2036c52708cd 0xfa01ac8bf0b1e) (w 0x278a037c1cf03a2 0x1de1b180970bde 0x12bc03cc3cf1451 0x48c19384d70862))) (q (q (w 0xa0c21a85ae810f 0x1c9c39486330cf6 0x8bc0f185750ce2 0x30341d88051003a) (w 0x18943458cbf0496 0x1d6c4c8875f0e22 0x7627b8dd307e2 0x182a028ca2d18b5)) (q (w 0x30ac00340ad94ee 0xe0452a40af8e86 0x12e44ad40898112 0x2db42f640b1896e) (w 0xd206cc4d509a2 0xf0c3cf40db97ee 0x18a43d2862d0f46 0x19741e18e9e81bf))))) (q (q (q (q (w 0x18a452741178582 0x45e11e8097022e 0x1ff208dc33d012d 0x26c419e81d18c52) (w 0x93604b833f0786 0x934141c3431911 0x25c08b871b012e 0x45c38d80968603)) (q (w 0x25c62a8116861f 0xc0608283010146 0x35221b4c6291169 0x22a21b5c37306ea) (w 0x393c0e843818c52 0x37c190833f067a 0xa0c04b830f0786 0xa0e04b81170602))) (q (q (w 0xc060df858d06d1 0x96c4b143ad861e 0x7440ed866d0d22 0xb5416b82af0236) (w 0x25c1b1833f075a 0xe042e88201031e 0x190c08b8283064a 0xa0e31487808237)) (q (w 0x46e08d8663195d 0x1562192c3431065 0x25c00889790c52 0x2f5c2b880348703) (w 0x1cbc0e884310736 0x25c423c847d0b82 0xcfc2c685370a96 0xc84492849712ae)))) (q (q (q (w 0x18a464480970f4a 0x3b40738343075b 0x174418783810236 0x367a08bc117012e) (w 0x37c04b411b8e26 0x44314883281bf 0x18b4424430f812e 0x9f469f8d328703)) (q (w 0x32406681ad0702 0xf0c4c482a702a6 0x441a1835706aa 0x54e04c82b9012e) (w 0xc0618783011331 0xeb21fbc6291095 0xda40f780e701da 0x174413e81170b1a))) (q (q (w 0xc041fb41ef861e 0x9f404c815303de 0x36bc67441538ba2 0x3442eb84e10e5e) (w 0xd0c1aa8989054e 0x25c008897d1d3a 0x54e0a981ef8572 0x1c02153c6290f8d)) (q (w 0x45c2c68369037e 0xae618780df01da 0xfdc1a78463054d 0x9d412681d10506) (w 0x9441b6823504e2 0xfda0e8cc89012e 0xa9c0738129075a 0x604141846d1ace))))))) (q (q (q (q (q (q (w 0x1a24323836f16a6 0xc840e880990496 0xda40df82b9020a 0x1744644830f0b1a) (w 0xd20e8c117012e 0x18b443f424d8b7e 0xa9e21280968507 0x48c1e789c70fb5)) (q (w 0x1b74198841718ba 0x92c34186891272 0x107437484090116 0x444bc81bf0506) (w 0x13a43ed4283812e 0x24e41988123085e 0xa0c2d08db90d06 0x9c40d68153157a))) (q (q (w 0x163446981bf0e5e 0xd0c1c0801112f2 0x7441e181170ba2 0xa1c0254271812e) (w 0x25c0088979037e 0x12c13880348097 0xd0c1c0858d11a6 0x25c0e883c30ba2)) (q (w 0x12c0a98db68097 0x9c628a872f03a2 0x9c4141c58d11a5 0x9c604b81d10786) (w 0x26b42af84f70505 0xe04143832d0d62 0x441e189790686 0x15ac1388035012e)))) (q (q (q (w 0x7442e881170096 0x25c0e883c3054e 0x25f20e8ce9d0097 0x91469b42718096) (w 0xa1c01a824592ce 0x21143e0803b065a 0x441388321105a 0xd0c0258153022e)) (q (w 0xee04b81d106ae 0xd41438d990659 0x37c736831f048a 0x4441688450f82) (w 0xd0c0258153022e 0x7441a8835506ae 0x12c4be803b012e 0x366c328403b8132))) (q (q (w 0x1bac08f404b8276 0xcba08bc9670bae 0x153c736411f8502 0x74618c8e6c82a7) (w 0xea122c9270069 0xc7c0e842718b16 0x12c42241d1812e 0x20b474e888d0686)) (q (w 0x12e04b801104e2 0x3212141c007150d 0x1aac52e835502a6 0xc8449284971bf2) (w 0xa0c01a804b01be 0x9c474e8591012e 0x1874304404b8076 0x15f42bd81d116da))))) (q (q (q (q (w 0x3a7401d804b0a22 0x138a025c27110ee 0x2db46f64153843e 0x2c8c27f421f92fe) (w 0x87c1c6857b02a6 0xd440e88e6d12fe 0x21dc74e809706aa 0x12c01d859104e2)) (q (w 0xec138897c8077 0x25f2025c9f10077 0x87e01d82c10b1e 0x17046a5895701bd) (w 0xa1c35789870b56 0x17442ca88af09ee 0xd44d986b30c8e 0x12c0f781ad022e))) (q (q (w 0xd5c3e0803b0582 0x87c1e18e6d03a2 0x4a404b835106aa 0xd5c10f83c30f82) (w 0xf0c416404b812e 0x25c008897901bf 0xd0c2da804b8096 0xd0c0258381012e)) (q (w 0x32cc01a404b812e 0x3a7401d8576812f 0xafc01a403b8096 0x22ec56488908097) (w 0x163c46041178076 0x7be235803483a3 0x87e01d868710b5 0x1ab450c874f0b4d)))) (q (q (q (w 0x28fa138c03b0c96 0x99c5b842838076 0xa9e01d8c2284cf 0xec47d42b98582) (w 0xc0601d8760857f 0xd2187c22f0ae5 0x168c15543198886 0xc7e2de80348557)) (q (w 0x1402198c90b0069 0x16c401a43518b46 0xdb601d84f286d3 0xd21c0c03b09dd) (w 0xec2fc43ad8bae 0x102601d85fa87ef 0x17da20cc03b0be9 0x110401a44258076))) (q (q (w 0x10de2248034886b 0x184a220c4470069 0xec30c44438076 0x112601d8614888f) (w 0x13aa230c03b09e1 0xec30b44638076 0xa7e14f803488d7 0xd2151c2a30069)) (q (w 0x271c01a42a18542 0x12762d184fe88db 0x279a255c03b131d 0xec50b44d98b46) (w 0x13ae501803489d3 0x28d2277ca9d0069 0xec47f44f18076 0x13fe543803489e7)))))) (q (q (q (q (q (w 0x28f2280c03b1465 0x168c2f245278076 0x155e01d864a8a9f 0x2c822acc03b11d1) (w 0xec31245718076 0x160e01d875c8afb 0x1d7a2d3c03b0eb5 0xec3f645b18076)) (q (w 0x16f601d8a688b6b 0x291a2dfca010069 0x232c01a45d18076 0x17965c680348baf) (w 0xd22f7caa10069 0x2a2401a45f5973e 0x17e62d18b2a8bef 0xd22fdc5a316c1))) (q (q (w 0xec340461396fa 0x185e5fd80348c2b 0xd230cc5a31809 0x168c5b4461d97f2) (w 0x189660f80348c43 0xd2313c03b11d9 0x168c600462997ae 0x18b62d187dc8c57)) (q (w 0x23ba325cbd50069 0xec58d464d8076 0x196e67a80348ca3 0x1d5a32ecc2b0069) (w 0xec575466d8076 0x19fe2d188aa8cf7 0xd2340c5a319e1 0x2d8c01a46839482)))) (q (q (q (w 0x1a266b080348d0f 0xd227ec5a309f9 0x19401a469197da 0x1a6e01d86ac80cb) (w 0xd2217c42f0069 0x34fc01a46a39a86 0x1abe01d89ba8d5b 0xd233ac6750069)) (q (w 0x168c3b146b194fe 0x1b1601d8c0c8d67 0x253a36dc03b140d 0xec72046df8076) (w 0x1bae01d8a528dcb 0x365235ec03b0d79 0x168c29946ed8076 0x5862d181608a67))) (q (q (w 0xaea380c5a31679 0xec47842bb8b46 0x1c6e2d18a9e8e07 0xd2052c03b0149) (w 0x9dc01a41bb8376 0x69e01d81a684ef 0x1492390c03b1c59 0x168c4c245258b46)) (q (w 0x12601d80488e47 0xd20b4c1690069 0xec49b415f82be 0xa601d80288e4b) (w 0xd2003c0070069 0xec4a6472991fa 0x17362e680348e5b 0xd2399cad90069))))) (q (q (q (q (w 0xec55445ed8bda 0x1cde01d8a188e6b 0x1e1a35bc6b70069 0xec02d47398076) (w 0x35e2d180d680b7 0x2792251c03b0945 0x168c6dd473b8076 0x1d1e4f780348e83)) (q (w 0x17723a5c03b1599 0x168c64245dd8076 0x138627080348ea3 0xd20acc1590069) (w 0x362401a475792e6 0x1d762d18cee8eb7 0x374a027c03b009d 0xa6c01a475f8076))) (q (q (w 0xa5e01d82968537 0x7ea0bec03b02f9 0xec18241fb8b46 0x7a62d181e8860b) (w 0x2b3a065c0cb0069 0x168c5d347618b46 0x1b4636880348ec7 0x347a019c0330069)) (q (w 0xac01a47698076 0x1dbe4af80348057 0xd23b9c03b17dd 0x2e8401a40318062) (w 0x8e611c80348efb 0xd21f2c3e50069 0xec1b3427b84f6 0x1dfe01d8d2286cf)))) (q (q (q (w 0xd21afc03b06bd 0xd7401a415d82ba 0x84e109803486bb 0xf12159c03b0565) (w 0x11401a43c58076 0x1e0601d8d96808b 0x4622ddc5bb0069 0xec51341198076)) (q (w 0x1e1601d8e328f07 0x360a219c03b0865 0xec2b147878076 0x178e01d85e28ac7) (w 0x1672048c03b0121 0x168c07c459d8b46 0x7960f2803481f3 0xaa2342c03b0d09))) (q (q (w 0x179c01a42a98b46 0x8b601d822c8b47 0xd221fc43f0069 0xe8401a45e78c8a) (w 0xe601d80388743 0x7210cc03b0431 0xec028401d8076 0x14605780348077)) (q (w 0xd2057c0d90069 0x2642a040359cce 0xc54050860281b3 0x13045aa82be8143) (w 0x15064b685a68983 0x32322c3191889 0x13ca3c4c26304be 0x13dc6bb4791850e))))))))) (q (q (q (q (q (q (q (q (w 0x125c08147a18b62 0x210c32688408f47 0x19241408c808f57 0x6ac2a347af8afa) (w 0x2104742881a8357 0x12d427445479086 0x207414381e88f87 0x2164742881c8f8f)) (q (w 0xbbc3c847d390ae 0x1e4642d879f105a 0x1f0a3edc6cb1065 0x163c41647dd8902) (w 0x1eb424086ca8fdb 0x1fe62bf882c8fe7 0x357c20e89f31059 0x1fe431185fd0c4e))) (q (q (w 0x2db42408343103a 0x1f6c3ee88271042 0x18ba2fec7ad0902 0x120414c47db8346) (w 0xa6619288310f5a 0x208441384910fb5 0x20b2192c81d1062 0x1fcc41983250bf6)) (q (w 0xa663ee85fd0532 0xc9641685251045 0x19c21b3c81b06ce 0x4643d082f704a6) (w 0x16344148d911abe 0x1a8441583eb0f9a 0x125c3c5882d0582 0x1a8441987ad06ce)))) (q (q (q (w 0x20b21b3c2c10532 0xd9e1b385fb8b16 0xd9a192c4bd0649 0x124418643678fda) (w 0xd8c410882716da 0xc343f98366861b 0xd9e1c683e8861b 0x80c2e387f51669)) (q (w 0x154c3d08b490aba 0x261c38787cd1052 0x1b8c2d889ad0b06 0x155440f8825070a) (w 0xeac24086270dae 0xeac2fd882a8757 0x15742c685528757 0xf3c2fd882b0b0e))) (q (q (w 0xe64234843d1356 0x17e42b583670756 0x12f426484c51046 0x13a44d68833096a) (w 0x209c41885b10d96 0xa6440d84811042 0x20ca14cc7ad020a 0x207424086cb01be)) (q (w 0x37e14c87ad061a 0x62c41983250701 0x125c41885570dfe 0x209c06f878b0922) (w 0x37e3d684811042 0x285214cc5570dfd 0xc3624088310346 0x5cc186840316d9))))) (q (q (q (q (w 0xd041a2883301c6 0x33ec641845f069a 0x37c0a48821104e 0x2382071c4810f86) (w 0x357c20c882d04a2 0xd04419881d19e6 0x10042ab8745069a 0x125c37e883107fa)) (q (w 0x20844138491092a 0x38c06f81490902 0x39241a680de81c7 0x38e24080e31046) (w 0xd3c4168cab06dd 0xd5c4198a1505ce 0x20c406f8481103a 0x16940438822864b))) (q (q (w 0x80c375832d0276 0x20b44d4882b1672 0x17042e285c31066 0x102420c82f905fa) (w 0x37c40f87cd104a 0x261c3a288311036 0x26b42be86490b06 0x2ae427483f30b62)) (q (w 0x21e2ab86ff0902 0x1454328858b0aa5 0x1c54367857108a2 0x1f34412866b0c82) (w 0x155c3a28481103e 0x38ec129857686df 0xbe417e882d06de 0x21c1da80770ab2)))) (q (q (q (w 0xc9455c84e907e6 0x20c42ab86b90dfe 0x1de3ee80e30902 0x1474350840f0ac1) (w 0x20ac2a985370582 0x162c2d088290b1e 0x160c387882d0b1a 0x189c20e85b1135a)) (q (w 0x162c21440878902 0x1a8c18c83fd1442 0x19a42be40e38e66 0xdbe35c8cb6864b) (w 0xdba1d5c2e70e95 0x1c442d843e98cbe 0x31ac3a6865c87fb 0x1a440af84ac8803))) (q (q (w 0xb1c1a58c6b0632 0x2ecc2d044018802 0x8d4585840f8a92 0x8e41d684d302b2) (w 0x10062c081b10802 0x16040d8840f12a5 0x4a4376440f846a 0x103c3da88390853)) (q (w 0x187c26b84010696 0x109e2138b2c881f 0x12c422fc1230dd9 0xdf61bf837d1072) (w 0x16b4091843117bd 0xb042a382870dda 0xb1c29b85490b1e 0x261c38785c10362)))))) (q (q (q (q (q (w 0x16342c5837d0b06 0x1004207834b188e 0x38ec357825688d3 0x95e16382870f8e) (w 0xb0412b8e371069 0x11a42d086e90b1e 0x162c2be86c106fa 0x163411a85c10bc2)) (q (w 0x6c4207834b188e 0x95e20083550b02 0x20d41bec0371b21 0x21642cd88ac881f) (w 0xa1c19686af133e 0x15f43528649081e 0xb1c2c7858b0582 0x100412b834b06aa))) (q (q (w 0x152421342578b1a 0x1c6423785d48803 0xbb433786410e7a 0x1f446c8842785d2) (w 0x1c3c113860f107a 0x11a61a58583130e 0x17ac234834b0aa1 0x11a61aa8e790b16)) (q (w 0x2102207c34b081d 0xb1c20784690696 0x265c376446986aa 0x162c60e842688df) (w 0xbc4098818f110a 0x183c65b89b3065a 0x19243608287044e 0x160c4c3870f0afa)))) (q (q (q (w 0x95c1ad846908de 0x214409886ec892b 0x11a412b8355092a 0x109c27b87be8263) (w 0x1ee46c8858b05e2 0x11bc09887a70f62 0x11a42c1870f130e 0xd541ad82270c1e)) (q (w 0x32da098c58d04ae 0x11a6178842511be 0x31ac27484810095 0x8e425a83ad0097) (w 0xd6c12b8d2a88df 0x2bb44ca8d90892b 0x163c160858b0f0a 0x12a24ac49506aa))) (q (q (w 0x8e425a83ad0652 0x12e09882c7092a 0x12c1aa82c7081d 0x12c1a5846e8097) (w 0x32025c131058e 0x1ab2098c317063a 0x185c06d815f0192 0x20845b6874c82bf)) (q (w 0x282c39788270cba 0x2aa18bc319095a 0x108c416876b04da 0x2914230426d904e) (w 0xefc031805d04da 0x196c2eb87cf0736 0x12d41e786a3062e 0x12b42368a0b0732))))) (q (q (q (q (w 0x187418c882109d6 0x1cbc0af80db0546 0xcdc06d405d904e 0xc64413815f095a) (w 0x1f3c67e805c84db 0x282c5b6865b0bda 0x36c15183191042 0x62202ec82702be)) (q (w 0xc2c05480ab195a 0x39c040847f004e 0x1bfc32f817702f2 0x196c36884810702) (w 0x139432584050816 0x1740918149029a 0x57c30e831909de 0x2a62df84b5104e))) (q (q (w 0x1c244e486690da5 0x1204054838109a6 0xc640a6864b0cb6 0x2a625a882702be) (w 0x1762df805d0bcd 0x9b402e81230151 0x2a607385d080bb 0x17602e8c6b1059)) (q (w 0x2db2055c74f08d5 0x2f22136c821104e 0xd5c06f430b8306 0x12044118aa51066) (w 0x12446b7878a862f 0x1ae44188317103a 0x209c410855704da 0x1c0c1da86f8862f)))) (q (q (q (w 0x209418681a30956 0x237406f8157103e 0x13a431383f30b06 0x1dc18588310902) (w 0x37c41388210922 0x189c1368317093e 0x1b5c2a9426d8902 0xc2c1ad81528617)) (q (w 0x116c22885a909ea 0x55c40f88250df2 0x127c13680df07d6 0x261c24084e91066) (w 0x120431384210b06 0x37c0bf807682a7 0x189c5e4826d06ce 0x25a469a40778902))) (q (q (w 0x1ffc211808b06da 0x9cc043430d8bf6 0xd6c2bf8359178e 0x1dac13680df105a) (w 0x54c4118481061a 0x37c419834d1066 0x20b42c5830a810f 0x1b5c308882882a7)) (q (w 0x1c3c03b85eb1056 0x169c38e8583130e 0x1b8c6b6871702a6 0x189c5528421070a) (w 0x120427484c3104a 0x207c13683eb010e 0xf742bc840c80ef 0x108c3b5807b00ee))))))) (q (q (q (q (q (q (w 0x208c25a841d105a 0x120455284e90c4e 0x1fb4043826d01be 0x21e07385dc80ef) (w 0xc1206fc2f1196d 0x3644091815385ce 0x9ce13e876e84db 0xc16289850d0cb9)) (q (w 0x7f42b084130e59 0x19341b081490ec2 0x6c40d982c7037e 0x1c7444d84f70582) (w 0x371453a430b8b4e 0x6c40d981ad1882 0x12d42408c7a861b 0x10c433f8a2109b2))) (q (q (w 0xc3413e85af0b56 0x160c4c3830b104e 0x226c69c81f309ee 0xe542c5858f0b1a) (w 0xc14620850f072e 0xc160d981b1035a 0x1f8c28180990865 0xc1444384bb10ce)) (q (w 0x6cc0d881ad0ffa 0x226a182c58f0582 0x225a182c3050b16 0x302a182c3050b1a) (w 0x190c168890f05ce 0x163469c81bf0b06 0x6b4620858f0582 0x9f441381b10366)))) (q (q (q (w 0x1434182876f0d06 0x36d470043058a26 0x14ca185c1b30ede 0x6b40d88c410756) (w 0x9f45fe430d8366 0x209c18683178ede 0x6cc0d68c41045a 0xb0441f82050362)) (q (w 0x6b418b8c40845b 0x20fc10281b10366 0x18f404a8992861b 0xa0402a8bc3180e) (w 0x1e143af868b017a 0xc3427b857d0d5e 0x34e4102822d04a6 0xb042c5858d1136))) (q (q (w 0x1ff4182883f0b1e 0x310443387e30a06 0x8b60d881b3035a 0x143c6af8b410cd9) (w 0x8b44a484b50a22 0x6c40d981ad1882 0xc16080859c845b 0x227a186c3151249)) (q (w 0x10a4185422d845a 0xd0c41f8011104e 0xc2e11683570f76 0xc5e116832112fd) (w 0x1a7c27b84310ca1 0xe442e18a150902 0x162c44d830b0ffa 0x6c444f858d1a72))))) (q (q (q (q (w 0xb42185c1b3035a 0x15f4352830b04e6 0x6c42c68d39037e 0x4441381b3035a) (w 0x227c2c782c1045a 0x168412886de84e7 0xe443ba842b0116 0x209c288850f072a)) (q (w 0x163469c822d0022 0x20340d981b1035a 0x9ca045c89f0b1e 0xc5c5a988a705ce) (w 0x22e045822d113e 0x6fc17387b705a9 0x163469c857d0d4a 0x20340d981ad0362))) (q (q (w 0x44413889f0b1e 0x9ca0d6c08b045a 0x1e640d68c0b05ea 0x8b400888270116) (w 0x6b65bb88448117 0x27620b9c18102e5 0x1f643b841b1875a 0x191c1b841b38eda)) (q (w 0x9bc5a7422d857e 0x17c03a8353014e 0xd4c2c240a78116 0x118a139c40d06ae) (w 0xb042c98273096a 0x10b415f8705045a 0x19c03a84811be2 0x6040538145028e)))) (q (q (q (w 0x19e045800f0922 0x37c415f870508c5 0x1d40b984b50902 0x29e045800f0922) (w 0x34053826f09b9 0x19c32a834f06a6 0x454089849100ea 0x60400780e70216)) (q (w 0x22c00880030206 0x1d60f8812080cf 0x40c088818103e1 0x2842053c0110006) (w 0x29e053810b8116 0x29c09083530261 0x4400181030302 0x362053c08b00ce))) (q (q (w 0x15f43458c7502ca 0x3640d6888c81b3 0x39c00882bf0c8e 0x3661a082c10132) (w 0x42c06c83a30799 0x88403540d9885a 0x2232035cc7507be 0xafc42286471aae)) (q (w 0x27406c839900d6 0xd4c00780e70582 0x604130808b0682 0x40c070810700ce) (w 0x5bc08580110006 0x42c0da80a702da 0xc08180a70212 0x4c403a406b8022)))))) (q (q (q (q (q (w 0x6041a9810b02c6 0x40c033806b0116 0x24b2033c0110006 0x42c0c0806b863a) (w 0x44001810300ce 0x22c5b68c7080cf 0xe34135808480eb 0x2760458398810b)) (q (w 0x254a053c08b0921 0x22c00640d98116 0x3860458b6c801b 0x1792083c08b1611) (w 0x22c2f741098116 0x4460458b648217 0x27a089c08b0931 0x22c4d5409f8116))) (q (q (w 0x4c60458be6822b 0x33aa0a2c08b1739 0x22c01741638116 0x5b604586ac805f) (w 0x1bf20b7c08b1a49 0x22c11d41738116 0x5a604581688303 0x1ba20d6c08b0bd9)) (q (w 0x22c1dc41b58116 0x8860458e2083e3 0xe4a116c08b0a5d 0x22c1f2423b8116) (w 0x9ae045827a84c3 0x1e22057c08b015d 0x22c0af426f8116 0xc2401780408117)))) (q (q (q (w 0xb343a5402f835e 0xafc36e836a82bf 0xb04102875e835f 0x9ce41b837906ea) (w 0x148a13dc58b10e1 0x163c40281bf07fa 0xde41b9858d10da 0x163c402430b90ea)) (q (w 0x48c55f8099062f 0xc7643a837506e6 0x5b4073812d062d 0x21d41ba8373063a) (w 0xddc1ba8a1c862f 0x163c139827a863b 0x128425e87b3069a 0xddc1ba81e70de6))) (q (q (w 0x207c18b88630022 0x2d9c07042738616 0x9ee00383ad03ca 0x218c139831d1101) (w 0x169a139c875062e 0x9cc1bb83791832 0x9f4387890484e7 0x2132139c2730b06)) (q (w 0xc2c40f80111abe 0x7f43af8870862f 0x90c402824f0b26 0x148c0db831704a2) (w 0x160c180870f0102 0x21b41bc837506e6 0xdcc436827301ce 0x9ce185881f06f2))))) (q (q (q (q (w 0x9cc0d785951009 0xbc0e5816e835f 0x72e2728a20805f 0x9ce047813902f1) (w 0xc2e0d780e919f1 0x5dc1808135166d 0x1e3c04882730616 0x15f433487d510a6)) (q (w 0x274c3af4317835e 0x8d413c431d8aaa 0xfa40bb40238046 0xfdc2e3840684f3) (w 0x954320434f8812 0x3fc098435384a6 0x12b21aac5b7088a 0x2721b3c43d01ca))) (q (q (w 0x12dc53c436b887a 0x19c21b6c1af0972 0x22321b8c22f04aa 0x362a1b9c4e9097a) (w 0xdd60d7828300a6 0x70e07881c313d9 0x14e428e83af0831 0x1284273841486ef)) (q (w 0x12d40f28e7086f3 0x54e0a98d90870b 0x2c2133c18504cd 0x10841c8c2731b16) (w 0xafc31384e90c8e 0xebc01d4393835e 0xee0d784e70162 0x106c31b8421162d)))) (q (q (q (w 0xc0436e80f1082e 0xb021cac1af057e 0xc94394859503ae 0xd3447c432581f6) (w 0xe5e50e88c30b6a 0xe9c192847f0862 0x164445b888d07aa 0xe661a188c2864b)) (q (w 0xeae240888d154a 0xebe0a5814d0df5 0x31c002823d13c1 0x6ec3a182c1019a) (w 0x7844818e88819b 0x87c32382810452 0x174434d86eb0db2 0x211444e87ef057e))) (q (q (w 0x3341dcc1af0f82 0x52c09180b30022 0x117c42240cd8286 0x336066882d0296) (w 0x31e06680c703dd 0x191c74480991339 0x1f040a58845057e 0xb02063c0c70286)) (q (w 0x7845cc40cd8506 0x1b043248e3b196e 0x230417a82928287 0xf3625a84810926) (w 0x12d446088d90525 0xa4e3cf88c105ea 0x9142ab80ab1185 0x32418f85c10526)))))))) (q (q (q (q (q (q (q (w 0x12b425a816d01ee 0x2ae4168437018e 0x2ae05580c702d1 0x2fca149cc2d0d35) (w 0x2fac06380050262 0x344002800b0026 0xee661683b881a3 0x238c4c98ddf0d89)) (q (w 0x16a1f2c1af0b62 0xd5419d805b83fa 0x39c11e80c70262 0x86c6224131854e) (w 0x31c00581310582 0x22da098c0d1088a 0x2c14461421b89ee 0x216c1dc83271a12))) (q (q (w 0x34406380b30022 0x2ac2ab86b9088a 0xf8416043558262 0x1dec173818303ae) (w 0x295427987910f82 0x191c3cf80ed1a96 0x60e4168287057e 0x60c06980dd0525)) (q (w 0x31c1aa882d050e 0x3440558131108a 0x37c46040ab888a 0x34670a85d0818f) (w 0x34e1ea8b191795 0x5e405289511be5 0xb9c65b86b90cbe 0x216c150800505c2)))) (q (q (q (w 0xf206ec0f50022 0xf606e80f50542 0x114c324828f065d 0x50429885270e12) (w 0x211412288c30976 0x223405985eb0066 0x110415082c70156 0x230a019c5f50902)) (q (w 0x23041dd82771caa 0x223422080ff0066 0x4442d82a10156 0xed41b64033807a) (w 0x10241c081410562 0x197c46e86ff07ee 0x5dc280894b0cc6 0xcc41978844807b))) (q (q (w 0xfdc2e0831f04fa 0x1984331893911ba 0x11040058013000a 0x6bc1c840dd9182) (w 0x22743f780f58eca 0xf406e8299111a 0x2274055888d1182 0x85201ec033105a)) (q (w 0x12ec01e88c306ae 0x2ac44684e911f2 0x3dc23c403d8066 0xf424088d901bb) (w 0x38fc4e0403d8882 0x5dc276867b0cc2 0x230c24284890976 0x32407b82450f3e))))) (q (q (q (q (w 0x2cc240847901ce 0x2ac220888d113a 0x1c9442d4131807a 0x1bfc0a088c306ae) (w 0x5dc36d865f0f82 0x125c06e418381da 0xf409881830f3e 0x2234019882d0882)) (q (w 0x6bc4c640338156 0x60d78000807b 0x18fa098c1af0c79 0x6bc3644183835e) (w 0x9160d7895a83af 0x18ca13bc1af0d9d 0x6bc31b428f835e 0xa660d7873e8527))) (q (q (w 0x2b92150c1af1779 0x6bc61b42e1835e 0xdb60d78c0686ab 0x33da1c8c1af0fe9) (w 0x6bc6e143b5835e 0xeee0d78d588773 0x35ea1f0c1af1b15 0x6bc71143e9835e)) (q (w 0x4fe0d7813e87e7 0x119a148c1af0521 0x6bc10443f7835e 0x101e0d785b28413) (w 0x1232027c1af009d 0x6bc14b4409835e 0xd7e0d7835e852f 0x10ca159c1af0565)))) (q (q (q (w 0x6bc048440b835e 0x10360d786848123 0x20a207c1af1349 0x6bc00e4083835e) (w 0x2c60d780b0803b 0x1e7a036c1af00d9 0x1a1c41682ef092e 0x32dc173860703da)) (q (w 0x216c1c087090d82 0x186c1a188f903ee 0x127c46183ad069a 0xd043e041af954a) (w 0xd0470a41ed8712 0xe262ca82b883ef 0xe9c1d7816d01ce 0xf546a4899c8827))) (q (q (w 0xafc36e8413111a 0x2aba209c8b70736 0x1644209441587be 0x1b6c20a888c8827) (w 0x21dc24080a708e2 0x104c23b441581ce 0x1f0420a80d10632 0x4400580670206)) (q (w 0x7dc019441581ce 0x1054019c6fb0156 0xebc032833a83ef 0x2c03380e701a2) (w 0x19c06844158066 0x34607380330016 0x282c1a180e509c9 0x19c18c83af095a)))))) (q (q (q (q (q (w 0x105401980d10546 0xebc0b6403383ee 0x385447c873681a3 0x7de2188341111a) (w 0xa8e01980d117e6 0xd0c46185411621 0x2234209847f0862 0x1f0401980d10546)) (q (w 0x101473140338682 0x1dec0c281870e66 0xe8443b80a709e2 0x11fc013865b0902) (w 0x145c1cc40278632 0x1bfc019865b0902 0x9c3cf8b8b0cbe 0x2a40198011105a))) (q (q (w 0x1400187c102a2 0x9e1a081230066 0x3ec1d581f708f1 0x191c0f640a98066) (w 0x2234054879f057e 0x2c72054c011105a 0x1704384831f0d4a 0x230417a83cd0702)) (q (w 0x12d40a280750f3e 0x282c24080e701f6 0x196c259816d095a 0x1401380a90632) (w 0x21dc008882d0066 0x266c6b58708804f 0x12d403a882d0702 0x12b4505810101f6)))) (q (q (q (w 0x2ac18c887702da 0xb92019c65b0902 0x39b203ac29f0202 0xb0412f82630c3a) (w 0xf7404c84cf0e5e 0x4543bd81f10806 0x230c27884d301c6 0x11fc22c839b074e)) (q (w 0x1b4407d80a7042a 0x1f04392879f0a6a 0x21dc01981230292 0x12041d0802710b6) (w 0x1d2403a882d0cb6 0x24943a640338632 0x2f1413781d900a2 0x11dc1cd812d0582))) (q (q (w 0x40c39a80a70ef6 0xf3c03184b50e8e 0x282c21780e700ca 0x34437d84b3095a) (w 0xc6443b8033075e 0xb1442d40338156 0x18e1a688c280a3 0x164445b83d5072d)) (q (w 0x10c4019888d0752 0x37a032c47908fa 0x2942be882d0d82 0x181203ac85b1182) (w 0x8742b5856906d2 0x25541e788b7088e 0x10c42d38a1d0b6a 0x1d40f288c30976))))) (q (q (q (q (w 0x1bec03283a3077a 0x11040038027111a 0x196019847d08f2 0x1b7c5d883e1054d) (w 0x2ebc20885930582 0xf5425d8753116e 0x6c41bc88c307ae 0x216c3f7889d035e)) (q (w 0x1b744578027111a 0x169c4aa82bf0de6 0xb14019857d0d82 0xc9401883a5105a) (w 0x11e41cd843100ca 0x9c019885b08fa 0x2a9403187c08063 0x1204019888d06e6))) (q (q (w 0x9c02840318062 0x19601386d880c7 0x25414784bb0789 0x22740bb8301026a) (w 0x2234013885b0fde 0x1c0f288c301ce 0x169c4aa82bf0c8e 0x11c019857d0d82)) (q (w 0xc407b80fb0df6 0x1d4177879e80eb 0x20b4013885b00ca 0x12040d7402780c6) (w 0xcc4468063004e 0x9c01282b8804f 0x2f42013c03101ce 0x2c03340318022)))) (q (q (q (w 0xce0d480848017 0x1882031c0110c55 0x4a4375406583a6 0x20d4376881c80cf) (w 0x21614482d680eb 0x22a054c3190959 0x8ac1aa40d18426 0x38e1ea8bcb0aba)) (q (w 0xa0a08ac3fd197d 0x4ec14141458246 0x321c235857482a3 0x10942ac851908aa) (w 0x1c9c12282f90b9e 0x1e1405e828f06da 0x26b42ab874f0d5e 0xf8431d41878b62))) (q (q (w 0xcb4029832e8353 0x1a6c16585d0835f 0x766147863a8363 0x44e19181130241) (w 0x88a090c145137d 0x5162ca82330b22 0x66c1bf83350499 0x743d041ed832e)) (q (w 0x7c604c872c803b 0x21920fbc58b0df5 0x13dc2b083d50242 0x16c44d681f7002a) (w 0x5140f682c10d9a 0x48635381fd032e 0x290c09085930449 0x4e40c141218242))))))) (q (q (q (w 0x3ce04880f2828b 0x5564a284d702a9 0x3d20cbc8031059 0x1fec45486470e0a) (w 0x4d40c140f58976 0xc2c18085d1012a 0x9cc3e688250122 0x19b20f6c2bf0c8e)) (q (w 0x1b7420f841707de 0x2543e441f7857e 0x30c146421382f2 0x8760748130842b) (w 0x20d2111c7311119 0x2242112c8510276 0xa4c729423381be 0x242446d809504bf))) (q (w 0x120c274426384e6 0x120c12242a3848a 0x191c13983e10726 0x4ec0a942b9857e) (w 0xbd607682a6858b 0x6ca18fc4971bf1 0x1b39c26 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,14832844914),(5,106113409409163),(6,98967590600843),(8,1581239),(10,1053922586415644778),(14,20605366676720917908702815054700265506),(17,39881059109979086308279635356167577740),(18,131953946189999),(19,16107659378),(20,69822218379288215059652634),(21,842273745229897842),(23,9187320822454533054599),(24,106114147655734),(25,9150670542433102078125),(26,1121515066619011186),(27,9150449853955188408377),(28,120410616758286),(29,14315155341340563955801),(30,264949393471234821048244518918),(31,126456119214201),(32,1121499123901980838),(33,792729752825872427),(34,563012631691485198),(36,1117019163707261062),(37,139104395567159),(39,264949393729511754428645064722),(40,136355549544630),(45,1080990366621327407),(46,120408737988662),(48,981884784526180375),(49,7121285479051029528691),(50,69822329095781459772366963),(51,3959767069),(53,1085473624411078809),(54,247614909260620715815583432710),(55,100617059360889),(56,104581381609640743268221020),(58,7084387493898434904090),(59,119309226369078),(60,7505387883296789250697935456788507),(62,7564029863616033464461),(65,14352854951277334020113),(66,11437499269896189689875),(67,130872971774374953070288910),(68,1504359520200687633),(69,1017933924792713330),(72,224307083698201),(75,9298276030114096889970),(77,104581381609640745281486940),(78,116561924391106),(79,98968060395688),(80,136905305284761),(82,1117024664419754118),(83,119310703411353),(84,120960977158258),(85,16107921555),(86,9187523502580646174871),(87,75264155662188647130833010),(88,1747451637243011144),(90,916146359274931756155043266610),(97,175926222954521),(99,1441288236307062839),(101,842273745968218226),(102,1425434),(104,1017933924523991154),(105,110025605586145804857073740),(106,1414190210337841178),(107,1121528811319795827),(108,1139532216458084546),(109,124259512238194),(110,118761349914771),(111,175929981149239),(112,136903761952962),(113,7342497225312351914061631659786246),(114,15436849365),(121,1010243096091092193041686085638),(122,129666591857668816911130647),(124,6863013050369298194547),(131,626472924366164548418442690754),(132,9335174018015335825522),(133,76473745654661923538010226),(134,7158178969948368552070),(135,131956026589211),(136,995415927595483293),(137,616555801939017619895204610184),(138,517972787999858726),(139,9150639022727563444238),(140,35737282355225),(141,117279012911864392695742502),(142,4381495708741934918596408827347078),(143,1414193508872790042),(144,94018043199622),(146,869295894763348113),(150,40686628233238),(151,100616656707630),(152,1823976541990764550),(158,1288149352678916118),(159,222846737750257574251306500102),(160,193522435842136),(161,1072090532096639916151027367978),(162,15089846498554013696006),(167,1135026965348057115),(168,6107389999),(169,100609676501018),(170,139102919352506),(172,16376160370),(173,1135026965750415424),(174,120405583872089),(175,292764215570391063),(176,69520097645399546329743475),(177,842273747646120104),(178,1080990366620311591),(179,15436898479),(180,986388934044049522),(182,120406859235442),(183,98967590625448),(184,157233854144537),(185,986399382491603098),(190,1745010702),(192,139100771647627),(193,1841990940500246534),(195,2304963846186673591222255970925536447169231986917961187334),(197,68727597850653),(202,873790146729820294),(203,1080966177365057587),(204,873796743799586950),(205,124804368777350),(208,14905419600110310195234),(209,1116998272919207993),(210,873793445264703622),(211,15791237168294919626778),(212,247604632505755320172889169930),(213,9335174029561080242357),(214,8523382169133691535474),(215,172627285393419),(216,32439418675226),(217,104581381537565556238598160),(218,1085484072456175761),(221,1017933924591100018),(222,13208413748962376736809),(225,886458769066929894236673728519),(226,10847144907794660253702),(227,10847144912192706764806),(229,76170960698353014797861020),(232,16644431992),(234,75264192600716640591093934),(235,1824012830304206920),(236,247603725516224686323537100806),(238,1612345298024603689),(239,1116994972370346042),(242,1139547609688113266),(243,3506368),(244,70730646814484620961644594),(245,986391134678147211),(246,100061665476633),(247,126453904728178),(248,56628540203050),(249,1053962721878720659),(250,247725470450499606),(251,630798),(252,1288149352678916110),(253,9187460449436949430387),(260,307042076919304344603996602374),(261,10994520702001000833034),(262,262473513392673069347169959946),(263,10994736881380184383498),(265,7018421859326256281319520256409626),(266,792374110366181863118170431506),(267,2676350789927893805992545740904227871224315930),(268,6107512851),(269,1080992561147732067),(270,14942015835837506338822),(271,16107700272),(272,8043622688235273388188),(273,12323506033806040154126),(274,981890284365807643),(278,8080516178031825715357),(280,9150404801458388541468),(281,11807033219734508675127),(283,53199119357152700186869899),(284,1139547609687761010),(285,9187433423991565901959),(290,1747451636638908488),(291,9187577559522083487938),(294,124258908258418),(299,1139543211574140983),(302,1135035763588563019),(303,16321753051493542756696070),(304,9335174016363585175666),(305,86441553675609468240592914),(306,34458075608697675058839570),(307,1121502421832638609),(308,1035937327380496551),(309,76473745587108476802629746),(310,100615716347963),(311,810745251450986635),(312,4612203982968177778714),(313,19193880587),(315,1837523629186318408),(316,35737886212118),(317,9335174030110030839922),(321,385050),(326,11289668611578937106450),(327,1751918947952836614),(328,34456525915544701768908806),(329,1769933346462318598),(330,828762948898177171),(331,450409994475814941),(332,36272091640008665385730100),(333,132503701987442),(334,1441220608355999799),(335,102816619585650),(336,1824007879146037254),(337,14315218391735279910984),(338,131953677492362),(339,385046),(340,950359589014364275),(341,837768498751094899),(345,86744117320531287323418650),(347,2351296),(348,299611716010202126827884134423),(349,916151800548483178192161366066),(350,96723216136084338197930039),(351,428),(352,1425454),(353,14832279698),(354,100611421380667),(361,11437499272096421175318),(364,4362526745),(365,515041091276016255618669183112),(366,175937968144432),(367,1139531116543754394),(368,1842004685469474822),(378,3691372569),(384,180238),(385,614054529363309102598229131288),(386,837770147750010995),(387,32438411804694),(389,1841990940970115082),(390,136904768413849),(391,32947139636544433706827810),(392,515043206896254627164032450700),(395,105563317559360),(396,14698569842),(398,69520318695538267999698986),(399,139104932503705),(403,1139531116342124698),(408,7158178972145177116786),(409,55313890536329616965189646),(423,62476170258210127769589112657001414690),(424,15705333875),(425,123616354697173141394153506),(430,1058466319492538482),(431,1837662170403078232),(434,1441220604597829680),(435,126458535780506),(437,986404330562715842),(438,255045873156951779398740230154),(439,27649384504),(440,307042075775556668590215520290),(442,14351814613166945746967),(443,113652235457531251960594505),(446,9150449853955188465722),(448,23623073880),(450,75264266329140635869462621),(451,126458535534739),(452,1892374),(453,563016481593196636),(456,299613227610234533879222730786),(457,3689758690690203926551),(458,30830338766012625379770378),(468,126457260597382),(470,139104933027954),(474,1841990941238583302),(476,8276050094276458866470414835089418),(477,1823983689890152463),(481,139104932995265),(482,960756330244797695202607767586),(483,6368939089060275454118814315561000),(485,8043645190834743615543),(488,247615514018863101733507317766),(489,981886985562406939),(493,12175328519691929477130),(496,1751930493898776586),(498,17780452845533653648742641614165655570),(499,128656552321162),(500,1751932692922064902),(502,1630361895557537869),(505,1837523629790265373),(507,1837523629521862681),(509,1135043460169924701),(512,9187564045973415370897),(515,1860211499453505570),(516,36271464338120168576712728),(517,284758551601791844287768707086),(518,53171148233307038469627069818600628230),(519,143617366974359995321851920390),(524,1693419988130267224),(530,1693419988130267192),(531,33801217365467661710456948560858443338369357676578),(532,63225878470685),(535,128107802738802),(538,120410819158130),(540,1522266157712302098),(541,1522279351851835410),(543,136904634441842),(545,1711436585663037532),(548,208915598835820),(549,9187559539074112331943),(558,66524816007216),(560,23623073872),(562,1950190592932839471),(564,544999333566095415),(565,208915598835804),(566,120410080493682),(569,1121523315976364201),(570,1053963273782313099),(573,1121515066753458342),(581,1769667),(590,15436898419),(593,23623065677),(596,9298280541962477576307),(597,13872496542212319518776),(608,563008783400542234),(620,9298280537014675341427),(621,1747464832456163372),(623,64473683330876377718920003313610309666),(624,1139547610090717298),(625,1139539913039519898),(628,753752),(631,9298276030116244635762),(636,194620672491619),(637,194621209395299),(638,9298280536463375671411),(639,1139547610761887858),(651,193522435817501),(653,128108541304966),(658,9335169526510470668403),(660,1711436585663037469),(666,13490135175),(670,1621353597059530792),(671,1837534625711849512),(674,68727262249052),(675,7261682063565781206096727329161263),(678,216198623455789070),(679,9335169523761758765171),(680,8634112156672665083962),(681,8634112154473641828406),(683,413),(689,4612208486565657526298),(690,14905446625006609326090),(691,2028471242300489109506482273075206),(696,113652309244507546731610184),(697,32947139636544433371283490),(698,1639378441399271468),(699,1974318),(702,432),(705,420),(708,193522167414857),(715,1121496923670519943),(716,1974287),(718,6863013050369096867955),(719,8389263389),(721,9298276030116109803634),(723,416),(728,424),(730,58830046847058),(732,1053962721878532243),(733,9335174021861546049650),(734,32438948806682),(735,124259646742642),(740,9335110971468977643707),(742,1053963273782337650),(744,213014),(745,127007687368839),(747,120411020378226),(748,8486475147094693044374),(749,8117553796211801292946),(751,102816686727315),(753,563016480049553473),(756,1135043461982617780),(763,1121515066753458290),(769,1121528264047124633),(774,1121523865061097589),(777,990912325082046578),(778,292760367212609550),(780,569508639874179046496250413171),(781,139104328573096),(782,124259512262770),(784,6863013045421294633075),(786,9335174021861613166706),(787,720976),(788,1121520564580032626),(790,6899902034917157068915),(791,8120705080),(792,68727597662273),(794,13651153631026661179442),(796,76473745668179320563572908),(797,14315123789751604543522),(800,15089887040847405711394),(801,3449143),(802,1053962719663833202),(803,3514655),(804,3547451),(806,517972787932479526),(807,12885286934),(808,63779392733266),(811,199027308847139),(812,1441220604597821493),(813,120411019862130),(814,134155586986098),(815,3383583),(819,539769060099315557196938428422),(820,3547423),(822,753744),(824,37480722140563735033741346),(825,3186983),(826,1139547609419415666),(827,3186987),(830,118760746180743),(832,1135039055613829235),(836,138555109695602),(837,3547439),(839,247603725700719154157431570448),(841,3186995),(844,3350835),(845,3959832602),(846,626472924403049029917168238768),(847,126458334429384),(850,3547447),(852,104580717175522187203534930),(853,128108541444306),(855,58827831918639),(856,1121520564311597170),(857,623997044287575753677247668339),(858,13208332681418425950255),(859,107214867447922),(861,9150620994039631102016),(862,292760367212576782),(864,3547457),(865,3318099),(867,3318109),(869,8389328925),(872,1121516714007257202),(875,15503638582),(878,3514703),(879,463901001410535438),(880,3187027),(882,6107537434),(885,3959767066),(886,63225878470682),(887,27649384496),(888,8486322008206566809616),(889,3514715),(890,1414193508872806429),(893,131951194357894),(896,569516196250901509626647462003),(897,66527433523256),(898,3514721),(899,1116972981198831736),(902,9150638968851158327395),(903,3449191),(904,3481959),(909,6863017558368448749683),(910,3416427),(911,3408064),(912,6107389974),(913,8486484141098331586675),(918,463901001343385614),(919,15705358563),(921,120960977551474),(923,50583642456090),(924,119856431587350),(925,29058670640),(928,1044962120431878259),(932,14094229639),(933,4362534960),(936,69521278381151396816289907),(937,8389353552),(939,1139547610493419634),(940,819738705199775883),(941,1121515067424546930),(942,1135041810433212531),(943,58830449360938),(944,6899902032168378056819),(945,981904029939548275),(946,23623311433),(948,63779392602162),(953,1711436585663029293),(958,1121520566325100658),(959,6107389966),(960,11878801464),(961,4362461201),(962,58827831894042),(963,753681),(969,106115020226720),(976,517973337956999210),(977,9187455929892188864646),(980,208915598835803),(981,70730646787462470421659686),(983,517972784979550255),(995,579425458704555253046377447483),(997,104580717454782197068726298),(1001,7261682063566002567025611843829807),(1003,864771402066083904),(1004,1558296054712647739),(1008,981883686357368922),(1010,1585403424383631452),(1012,1558304301049856059),(1016,481935743770910742),(1032,131957100691503),(1036,1558304301117038618),(1131,299615947582670724200646901778),(1133,157236270161942),(1137,3481903),(1138,3383599),(1139,7969669030370274263054),(1141,12766227891575069573179),(1145,5534437603312335929358),(1147,11142297321521979711530),(1155,76473192009122789901680778),(1158,282280554095039643588122443794),(1159,11437526296992653131814),(1166,157233853964302),(1169,4611978784842518511658),(1170,136904768422041),(1173,3481935),(1177,707150362641645626),(1180,3416379),(1184,1134987379708313724),(1186,14765744323),(1187,172635338530842),(1194,3416445),(1195,136905573728409),(1202,1597590),(1206,3416411),(1213,1035930179346415643),(1216,116006866083914),(1219,3449203),(1224,3416435),(1225,11142315338119445266446),(1226,9150639008432972570679),(1230,1892398),(1231,9150639005139001606187),(1232,127008089751687),(1238,3481963),(1241,1414193508872806426),(1242,8120926233),(1247,14698438810),(1253,14094508182),(1255,864793395117564060),(1257,8634112159971199967296),(1258,1139547610493149365),(1260,9187577558973267247304),(1261,1914056233065988110),(1272,1925166),(1276,1121530462131003561),(1285,120410617782426),(1286,98416760938634),(1290,563016481593032760),(1294,68725584314442),(1296,1053963273782313164),(1297,252231819058135054),(1298,175930249584696),(1307,157234122432534),(1308,1558314197728321562),(1317,1121528812863414441),(1319,9298212957725321977899),(1322,19193315345),(1335,14497235079),(1337,1121523865061089449),(1339,102266997989527),(1362,8389353560),(1365,14496743495),(1367,986403780672577675),(1369,19193348113),(1373,8389140528),(1375,40686628061198),(1390,136901480038553),(1396,68727597850716),(1401,1666466560019808338),(1406,1630361895557636173),(1414,203417369329699),(1416,1558314196654506013),(1441,157235599204378),(1442,1378133375638200343),(1446,14496194583),(1451,1666466566462398514),(1454,120960977158219),(1455,14094090329),(1461,136904701452438),(1468,1121523865061171353),(1479,1441220608355999797),(1480,14094483479),(1495,14020966716625669070901),(1496,117269494144196338226946082),(1503,1639378441399312428),(1505,122105197422654854925770786),(1506,102816485294234),(1507,819754099772031030),(1510,106114214731921),(1513,70427603630808318149271692),(1529,126457931284614),(1534,562985691509047338),(1543,11437499272096421175334),(1544,29922832695026112912244742),(1545,15638012054),(1546,777520040665255826518918438959),(1558,131953878859803),(1567,837768498281513018),(1568,864790096045736000),(1570,1053962723422060682),(1571,139104597278893),(1573,138553096110173),(1582,1504261105521393678),(1585,100617260753031),(1600,1414189110826254383),(1603,13355929156955920621615),(1606,35737819283481),(1618,136903292166328),(1623,19193520150),(1626,175930249584688),(1627,21475369016),(1629,102265051635847),(1631,13208386729564038815782),(1657,9150404784419448447030),(1661,990912328102273181),(1667,120410617364555),(1680,1053941280395296874),(1692,1035926881885814886),(1694,9150620988537844391975),(1699,23689814038),(1700,183623408468015),(1705,1121523315305357481),(1711,532528),(1717,29058670648),(1721,6863017558368784269427),(1724,1522279352187379730),(1728,1558361476728315963),(1736,532536),(1742,157233853874183),(1743,108816532174561988472799270),(1746,767614100285683728870908674075),(1762,1515585),(1770,123323642009937538569273382),(1771,59485386955573298366970991795922845730),(1779,9187527987488173162550),(1784,16107307089),(1795,8120705079),(1796,7158165463545855164550),(1802,131956026343451),(1821,21475369008),(1822,1121528813870317752),(1831,1121528810715816089),(1832,136905372278937),(1835,166029410197518),(1837,65288783476248604570755222),(1846,131953476337832),(1847,72538648572195291275821096),(1848,1135035763588415581),(1850,1360145915297783846),(1858,108203104088588605979025455),(1860,157234122432526),(1871,1080992565912002603),(1882,157240296693789),(1886,1117012566838542363),(1894,138554572505181),(1896,1121502421430018193),(1908,981890832914423898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576540 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a0b9c3df02e5 0x13ba191c19b0332 0xd6400643258e5e 0x125c0f2432d86b6) (w 0xd5612782c0866b 0x9da1acc5c30891 0x24943cf43698c82 0x115c14c437385ce)) (q (w 0x9c42f18baf0842 0x12ec3a98aa50f52 0x1ae42d389550dca 0x15ec27f42718aae) (w 0xc8471e88b68533 0x53400a4379892e 0x1b44217808b01a2 0x1efc1a08842872f))) (q (q (w 0x10242278b110fb2 0x15141d983f50de6 0x22645528753057e 0xe5c4458385020a) (w 0x19d445e83790e5e 0x125c5bc85eb0022 0xde619089570b82 0xe162e88b4d0e6d)) (q (w 0x170445e84cb08d5 0x1efc1a185570e9e 0xe5e19089570682 0x28dc00a800b0f7d) (w 0x11e453780e701ee 0x210c14387690862 0xde415f8647072e 0x125c19089570b82)))) (q (q (q (w 0x521bcc0111056 0x11e453780f70016 0x18d41ab88bc8017 0x169c4c8800b0862) (w 0x444158843050e 0x20ac42184290f7e 0x2e1bc88bb0022 0xd0c45e43978682)) (q (w 0x2c1bc88bb0316 0x22da005c3970f7e 0x1e4c690418b8b1a 0x1de40c2827500d6) (w 0x189c20e84230066 0x21cc053848106f2 0x2a2005c8b70016 0x39c43df808b0292))) (q (q (w 0x22f427486cb096a 0xce397800b0022 0x12f4035c3570f7d 0x13a41a1808b1116) (w 0x1cbc00580110066 0x222c14b806a8067 0x22643f588430116 0x1cbc1a1800b0022)) (q (w 0x7dc1ba824480d7 0x1a2c352827d1b4a 0x25c1418099054e 0xb0414d81bf0afa) (w 0x20ac44c87eb0b1e 0x22b4397800b0022 0x22ec0198483090e 0xe1204bc06b06f2))))) (q (q (q (q (w 0x22c4458e710276 0x120403580971086 0x1cbc00580110066 0x128c15c400b916e) (w 0xce2ab86ff0e42 0xb02005c18b0015 0x163c45b406b84ce 0x29e04a82e0812f)) (q (w 0x1e7400882f51055 0x2e04b82c10016 0x1d7a04bc1350ba1 0x69a0c2c05300aa) (w 0xb020c5c6f301ce 0x150c06c41a78422 0x1e92108c1e50eae 0xf2c1b74275954a))) (q (q (w 0xa6e42888230aae 0x5f21b7c4350ef9 0x19e4149808f026e 0xb4c16b82f3038a) (w 0x5f62be86a5050e 0x1bea0e2c31b1cb5 0xa3c389431b8156 0x15f423282c086f3)) (q (w 0xe660988bc2872f 0xe8627d81830e15 0x206c3d682971045 0x129214bc8250f9a) (w 0xae21d2c66d0822 0x212440d82b98eca 0xafc38284a3107a 0xe4c1f0803a874f)))) (q (q (q (w 0x229441888bb0077 0xeae15f864704e6 0x1dc4158d8108f1 0x14140698898875f) (w 0x3d441943bd8e4e 0x17441d283fb0976 0x3d615f864702f2 0x71a044c4810111)) (q (w 0x19e429e85c508d2 0x60c149871904ee 0x23221e5c255003e 0x28e44214045808a) (w 0xf5410c828e879b 0x9cc412882b048a 0xef21ebc2bf0c8e 0x1d941eb803307c2))) (q (q (w 0x128c1d283ab096e 0x174413986570e0a 0xafc3238179012a 0x162446b85b4874b) (w 0x50441e88491086 0x4d40a784a30976 0x26cc41841418276 0x836412820c829f)) (q (w 0x26721d5c1510581 0x121c1c943bd8506 0x163442240338066 0x163408783bc87af) (w 0xfbe06f881a87bb 0xfd60c186e70875 0x131c23043fb88a2 0xfdc1af43fd883e)))))) (q (q (q (q (q (w 0xff417b86410807 0x71c5e186bc880b 0xd7a17dc2fb05ee 0x1c141fe840980da) (w 0x19e417d8a250d7e 0x3ac18582930262 0x104e202830285f7 0x117441944158502)) (q (w 0xf8404144179576 0x19a436e80888107 0x108c2be82bf0c4e 0x12b40b9836a8113) (w 0x10145124173828e 0x1f121b5c6b90dfe 0x106e42488310dea 0x1a3a214c0df1065))) (q (q (w 0xf2c4c9442b85fa 0x4dc099889d116e 0x1d946af8e5703ee 0x145404c83bd054e) (w 0x155c37f857d0d16 0x165416088c1108a 0xfba1e5c58d0b22 0x20b21f7c5570d72)) (q (w 0xacc75a442d81be 0xa609484cb0052 0x1d9413b848306bd 0x163442d443387fa) (w 0x23021e5c3cb086b 0x6c465b44378b1a 0x10ee2ab86b90252 0x184c23a819b09dd)))) (q (q (q (w 0x12d415944418b9a 0x1f0461685db1d12 0x2643f7889d0156 0x6640cd80da888f) (w 0xc6426b861308ea 0x55418c85d3088e 0x16441ee85950582 0x3f46a387e488ab)) (q (w 0x12d408889cb01ce 0xc642e984470882 0x115434485950582 0xf5c1e583dd0b22) (w 0x381c02e44418b1a 0x110421b83cb07ba 0x10de0aa86888797 0x17421e5c3cb0869))) (q (q (w 0x60a053c301014e 0x10d605380f101de 0x38ec72b83e91761 0xdc317444182f2) (w 0x5c1478726806f 0x9cc01f80d30432 0x206c2a884a307aa 0x20ec3e888491086)) (q (w 0xafc32385570dfe 0x115e182803e88ab 0x236c65788910582 0x124067872288b3) (w 0x1242ce87008093 0x2fca067c47d08f2 0x1d2431040498092 0x33c02480050ec6))))) (q (q (q (q (w 0xafc323845901ce 0xf4c1d240498796 0x1c7422a80491046 0x162c15f871f0de6) (w 0x26d2024c60f0796 0x2dc257825f096a 0xa9c1418123030a 0x5c1f3858f0582)) (q (w 0x206c2a8803f0006 0x33e3e888491086 0x264c3b281c1030d 0x1efc3e287b904a6) (w 0x4dc0fb8e571abe 0xa0c04c897b0252 0x155c3a286ff0796 0x15dc0c3c57d0d16))) (q (q (w 0x124292858b019e 0x1ebc5d844558796 0xfc14788a51176 0xf9c6a480030042) (w 0x4cc6af84af079e 0xa9c1418123026e 0x261c58682bf0dba 0xb0451084310b06)) (q (w 0x33c22a84d70b1e 0xf2c02485250b16 0x8a4559842a87cf 0x4a465b811f00ce) (w 0x1ae43d681871abe 0x192415f86470aae 0x1f3441888250afa 0xbf4195804e80cf)))) (q (q (q (w 0x188c2b58d910f42 0x16a414582810b82 0x135c51084310b5e 0x1f34415855300ce) (w 0xf9c41488251062 0x162c2c18987019e 0x1261e580490a4a 0xe92027ce071091)) (q (w 0x19e15f86f30276 0x155c35c82c70466 0x33e38f871d009e 0x1ae416380df0835) (w 0x47e2be86490aae 0x37c4ca84f71165 0x288421885af1b22 0x160c4c385570d72))) (q (q (w 0x61c26b811e830f 0x33c292804f050e 0x183c1e580490b16 0x13e21880788093) (w 0x18ea03cc10f0505 0x33e09d83e9110a 0x211208fc08f02f1 0x30c12f41878092)) (q (w 0xa0c22081370266 0x115c16082a70132 0x1ae4163803f002e 0x1a2c15f86470aae) (w 0x10b444e87ef0afa 0x23041e585570d72 0x1260c380490187 0x3d2021c2510085))))))) (q (q (q (q (q (q (w 0x3d615f86f30276 0x21120c3c30f0891 0x10ca061c58b0186 0x37c14642338d32) (w 0x2e3c2d580c10466 0x160c3608705130e 0x15f42e182bf0ca2 0x20f4424884b0aa2)) (q (w 0x1c9c12985748183 0xfc414183e91abe 0xb045278c870ebe 0x1fec01f801708ae) (w 0x1c7445a88bd09ee 0x15f436084290e3e 0x12406180c11192 0x10542d542338796))) (q (q (w 0xc3e3fb88a50ee6 0xcae101856f0abd 0xc3c20285cb0605 0xf92181c7f7114a) (w 0x4dc099828106da 0xb044cf87850d5e 0xc3e45d87f7114a 0x160c4c382c70605)) (q (w 0xc0e55d8d9103c2 0x4dc31d80830d1d 0xc0c418814f05d2 0x784195830f047a) (w 0x1c143a786490e3a 0x1c7c55d8d910c8e 0xafc2ab84f70afa 0x22943fb88b31176)))) (q (q (q (w 0x12406180c10466 0xbf40c340838796 0x36443a784c705f2 0x1fac2ab8abb0c62) (w 0x4cc0c881d8829f 0xb043c286af026e 0x1424117814f0b1e 0x1d3c17c82fd0892)) (q (w 0x5c2ab8abb1b22 0xddc1b44187807e 0x154c41488250f9a 0xbc417c82fd0ee6) (w 0x1d3c38784c70986 0x18c46c8814f0e8a 0x61c2e185570b06 0x30411980830b86))) (q (q (w 0x20e1e580490186 0x22bc73784f706ed 0x131c261822f116e 0x170c5c786310892) (w 0x2aec51281e11182 0x1d143a7870f1186 0x20c2ab85830d72 0x12606180490796)) (q (w 0x20e101822f0abd 0xc740918b5d0449 0xb0410287850183 0x68c4da84b508ae) (w 0x217c41a83cb0f1e 0x1f1a061c04910b2 0x20d427485f108ae 0x48c2578224829f))))) (q (q (q (q (w 0x1d407c803e830f 0xf3c0a784b5030e 0x20d4643855d0582 0x21644e9871f0e3a) (w 0x1e140e082e081f3 0x17cc1608277022a 0x53c1f683b30906 0x214c3ea866d09d2)) (q (w 0x1c7c38e8857106a 0x3520a7c85913a6 0x30641a822b0182 0x19c42e3828103d1) (w 0x53c25a8afd0182 0x21640ee80c301f2 0x20d43ea858b13a6 0x160c387885710be))) (q (q (w 0x1c7c38e857d0c92 0x872061c3cb0092 0x75c39540f981d6 0xfb41d98bbf0906) (w 0xb4a0a7c66d09d2 0x91422b881d07c2 0x13a41f683b30906 0x190c42987d50cda)) (q (w 0x20d464382c10b06 0x1c7c38e855d00ae 0x1672101c8570f42 0x1d42e8803f01ce) (w 0xf3c10184b5030e 0x20d4643855d0582 0x21644e9871f0e3a 0x4a426b87b080eb)))) (q (q (q (w 0x20d406a80c1044a 0x1334226854e8183 0x218441a813b0252 0xa2c10440d5896a) (w 0x1bac34d81790032 0x1cac36380d50ba2 0x3040a78afd0aea 0x20d442980750ad6)) (q (w 0x192415f864710be 0x30c38f871d0afa 0x162c42c83cb13a6 0x12442d804910c2) (w 0xc9c027818680eb 0x89409487b109ae 0x160c4c388350246 0xd62027c71f0e3a))) (q (q (w 0x216a060c5570e9e 0x2ba2061c58b0092 0xe4206ac1370ace 0x2d7c1c084190986) (w 0x5c06a85d101ce 0x1f54060803f0ada 0x1d1437f885710a6 0x155c3a785c30ee6)) (q (w 0x1f1c21888350502 0x1c3c3a2837710b2 0x274c32888570b06 0x155c2e180c303d2) (w 0x12441a885f00ea 0x194c07940498796 0xb041498183195e 0xb1c01f858f002e)))))) (q (q (q (q (q (w 0x15da03ac2bf0c8e 0x20f403a83a7195e 0x4d409c88490fa2 0xf2c15f86471076) (w 0x6740a14075821e 0xb0410280990882 0xb1c01f858f002e 0x381c1e940c18d16)) (q (w 0x15f444280c10187 0xafc32385570d72 0x224409d858b1116 0x1d409d888d0276) (w 0x2a203ac0490796 0xfc0ae8381096a 0x3562ab86ff0183 0xf2c4248049006e))) (q (q (w 0x3ce26b80a8806f 0x4a409188c90f8a 0x1bfc09180c0829f 0x37c02e40c18aae) (w 0xf2c2ab86b90182 0x48c01b814f0092 0xb8a01bc04900ea 0x40401f407580de)) (q (w 0x53e073816c8183 0x21140aec2830aed 0x5744604187806e 0xa0c4f8419d806e) (w 0x1d2c02185bc8407 0x1bc63182e704fa 0x5e4040803f00ea 0x174407382bf0c8e)))) (q (q (q (w 0x6741e582830582 0x20b2021c037030e 0x1fbc44e888d0066 0x6740ae80430ba2) (w 0x1a6a019c037030e 0x80c39780db04fa 0x93423a81988087 0xf2c021818680df)) (q (w 0xce01980370092 0x224430785990089 0x12442480331182 0x10cc00b8182806f) (w 0x11637f8043807e 0x20ec2ab8139026a 0x1120c3c83d0fa2 0x4cc3ef88850aae))) (q (q (w 0x80c0c3813b026e 0x1161e58033006e 0xa7437582fd0419 0x23c1f78417144a) (w 0x1ae45c785550506 0xdc06181790aae 0x183c02282bf0c8e 0x1bfc0a040378066)) (q (w 0x11641d860f0aae 0x86425384bf07e9 0x1bcc04783d51032 0xafc32381790032) (w 0x20ec42180450ba2 0x12401b80330fa2 0x5c1cc82c0806f 0x1e5407e803f00ea))))) (q (q (q (q (w 0x364417382f905fe 0x22443ef88851576 0x54c09d81370266 0x11601983cb006e) (w 0x12ec55284810709 0xf4c09d82bc80eb 0x2e413188228187 0x174434d81b10322)) (q (w 0x28940d181050186 0x1ae415f8647006e 0xde02280330aae 0x48c0b680fd03bd) (w 0xb02022c049006e 0xea404c85a302ce 0x30e18c89cb08fe 0x2e3c1dd8bc31abd))) (q (q (w 0x30a082c5570d72 0x1142e8817901ce 0xcc30782bf0c8e 0x1161e580370092) (w 0x1c1c26883e30649 0x2a408080d50f8a 0xc640b4816d08da 0x142422440c38246)) (q (w 0x4a406140d58a16 0xdc024860f0796 0x104a061c033008a 0x32d415781e10452) (w 0x24e435c86ff065e 0x9e418386610cbe 0x5063fb88a502ee 0xf3c1608099157d)))) (q (q (q (w 0xe6c39787330b26 0x11fc2d18cbb0222 0x39c0b68bf31396 0x10dc163860f0282) (w 0x35448641418632 0x1d3c17c80b90452 0x174434d86eb03c2 0x50455d85571b22)) (q (w 0xf2c02280c3058e 0x11601b80330092 0x3dc38340c386fa 0x48c1ae816d01f6) (w 0xa740d8872f0462 0x364402e808b0876 0x36440d185570d72 0xcc01b80450186))) (q (q (w 0x5e2019c3cb0092 0x89410140378566 0x2ec1fd40458066 0x1f543e58819011e) (w 0x1dfc00c8859044a 0x1bcc41a88510e42 0xcc0248045057e 0x10c21a881c808b)) (q (w 0x1ec407988610866 0x48c09481370266 0x1bfc41a88530faa 0x163c42d40438aae) (w 0x217c02182830582 0xf2c0198049008a 0x2114376882c8067 0x1c19a4043821e)))))))) (q (q (q (q (q (q (q (w 0x12613888c2808b 0x2546ce40c38276 0x3de1cf8d4881e7 0x1c9c33b828f0416) (w 0x9cc2ae80d30456 0x1b743af871d0946 0x1c7c10c86ff0c8e 0x210c2ab82bf07aa)) (q (w 0x34e3e888410aa2 0x3ee307858b058a 0xc0420889810d3d 0x50655284810ea6) (w 0xea4226801707a1 0x1a7c23e88e70ea2 0x4d40a080e702ea 0x108424082130952))) (q (q (w 0x1d4c55286470de6 0x1f4442584bb057e 0x4ec0ae4141907a 0x3ee01980fb0282) (w 0x5761d6815904f5 0x5a652585f7187d 0xf342da813504c9 0x107c210858b1086)) (q (w 0xafc3a98aa50de6 0x57441e884b0976 0xcc1ee80fb058a 0xa040fb867081f7) (w 0x192404c8c81190e 0x357c04185770afa 0x222c27b8d9103ba 0x1c3c3ef883b0b16)))) (q (q (q (w 0x11f20aec8890b06 0xc3424b80170a36 0x39c202879504be 0xa9c12981370266) (w 0xb1c2c782c10506 0x78437f88850fbe 0x1ae441d8a251576 0x1c7c38e815d0aae)) (q (w 0x57607d83dd0066 0x7ba0c3c86504f5 0x176417140ff81fe 0x1e5407e8e4f092e) (w 0x22143ef82e7080a 0x97c17084088333 0x264c05c81370382 0x197c4728caf02f2))) (q (q (w 0x66451289230d72 0x94c0a1870907fa 0x264102861504aa 0x2224163858f0582) (w 0x61c44988850fbe 0x5742c5888b1076 0x3ee07d803307ba 0x50e422815113e1)) (q (w 0x60c3f488990121 0x2fcc059843104c6 0x6404786570e46 0x191c379871d01ce) (w 0xafc38f87210efe 0xeac1828845058e 0x3ec1ee8143108a 0x792047c0fb111a))))) (q (q (q (q (w 0x50a059c29901c2 0x11c4171414381f6 0x9ac27083130392 0x62c3f8415183ca) (w 0x12ec09d88b711d6 0x1cbc35881511186 0x4ec0668007108a 0xcc1ee8143108a)) (q (w 0x3ec446808f01f6 0x3360a0883a811f 0x10e047858b0085 0x1adc00380b30185) (w 0x10c2c5888d108a 0x332021c08f0066 0xcc41d80d30c1e 0x39c4d983ae8187))) (q (q (w 0xafc379813b0e42 0x30c066c57d0c92 0x91c24b829a81a7 0x16bc2e0843110ca) (w 0x222c14384f7016a 0x30c06988891046 0x30e0198583130e 0x30c42280cd1119)) (q (w 0x30e021808f07ba 0x212c5528d791439 0x4371883904f6 0x191c10c827301e6) (w 0x206c42182bf07aa 0x9cc01d40cd8fa2 0x20cc45487fb0136 0x1d432386f3117a)))) (q (q (q (w 0x1cbc2dd82bf0e42 0x1f8201dc0cd0276 0xd472780cf044e 0x6c417682e9092e) (w 0xb64512879505ce 0x1f7c432827b1126 0x191c07985570d72 0xec41d8823057e)) (q (w 0x1cbc2dd8048806b 0x223401a88450276 0xcc02180c3006a 0x2f4a01ac08f07ba) (w 0x5cc03982510312 0x188407382a50a9a 0x37c40558e9f0a56 0xb0404c80a1083a))) (q (q (w 0x150c06c81070b2a 0x85a01dc03302aa 0x30b40c4805f00b2 0x1bec1ef8173095e) (w 0x311c73640439d3e 0x11c423d8d730bfe 0xe4222852b0c42 0x5542a180d90076)) (q (w 0xd42ca82c10132 0x16342c8835108e6 0xdc3e0403b8066 0x135c024cc2d006f) (w 0x16644e87ef096a 0x1f41ad81890045 0x124c0ea4023820e 0x37c40118e6c80bf)))))) (q (q (q (q (q (w 0x4041994023883a 0xd6c4e78c2d0086 0x11cc1608e9f1cda 0x17c06c810713aa) (w 0x111401981550b2a 0x17c06c80230072 0xd44239803b13aa 0xb0405080990b22)) (q (w 0xcc01a81550b2a 0x122011c58d07ae 0x22743f784b50222 0x30b476680368077) (w 0x19201bc89d0fde 0x10e055831b054a 0x10a024c0e905f5 0x150c01d803702e6))) (q (q (w 0x165416080990066 0xde01a858d0046 0x94c657865f06d5 0x11c30a804904aa) (w 0x3a7c46180430f3e 0x145416387ef113a 0x1654160830d0132 0x3c00986fa8077)) (q (w 0x164401d80370012 0x163401a80330046 0x55408482108047 0x230c01482c0806f) (w 0x1f0422387ef113a 0xcc01b8319015e 0xe3c24981ac8053 0x11d418d4037871a)))) (q (q (q (w 0xc642e9858d0052 0x163437d40298b22 0x174c014800f0026 0xd41eb80230632) (w 0x124c2a4869c8047 0xac4338402981b2 0xf3c2d485af0aba 0xa425684af0862)) (q (w 0x6d42c588430aa2 0x160c4c387d106ce 0x954129803b8c1e 0x7dc091876d04a2) (w 0x26414187830e76 0x10e2be858f0582 0x9a428d85970f19 0x292c26c847d07ee))) (q (q (w 0xe045d784810c82 0x1f4441e84b501ca 0xe7c20740499096 0x16a42d78d490b96) (w 0x12b42578431079e 0x162c4218551030a 0x39c12a82530092 0xa9c39d8123016e)) (q (w 0xb1c2c782c10506 0x1d3c35c857d0fa2 0x160c4c382bf0dba 0x155c37f884b07fa) (w 0x1c7c38e80431082 0x123c34f40438066 0x124c2544049887a 0x264c44c840c80bf))))) (q (q (q (q (w 0x188400b81b704be 0x9541298e570c32 0x1a2c09b813301ce 0xa0c1538d5f0d72) (w 0xb0404c85570afa 0xb1c1c3858f0b16 0x10e01a80230086 0x1a419681c9049d)) (q (w 0x1c6a032c147095e 0x1940c440698626 0x39c6e2816080cb 0x94411b40738602) (w 0x6243bd831b1cda 0x8da03ec4d7043e 0x13dc3bc826f00ca 0x311c21885c10ca2))) (q (q (w 0x362c9800d08ea 0x6541738781049d 0x1f40068e090242 0xaac56e80730102) (w 0x22bc04483870356 0xc1401a80230086 0x1932006c03300d2 0x13a445b84811556)) (q (w 0x78c15a8e6e80cb 0x130c19585a9073a 0x193408a8abb144a 0x1ae445b88c309ee) (w 0x1942c189870aae 0x18842c98431036e 0x7dc18080e717e6 0x1a32032c305070e)))) (q (q (q (w 0x54c0f0825907d2 0x13dc55d8a250656 0x1ae43f788b71186 0x2542c980890aae) (w 0x1c7411e800d00ca 0x10c42288af0e3e 0x1032006c0350046 0x94c44e879f01d6)) (q (w 0xa9c72b8d5f04aa 0xb0430180990506 0x15f435c868b001a 0x10c42280330aae) (w 0x39c30c400d8046 0x21dc2c782c1054e 0x8c00680090026 0x10e0b384e0801b))) (q (q (w 0x1cbc06d8a771949 0x282c27281110b26 0x10c21f84ad02da 0x8c422826d0632) (w 0xcc01a800d0b1e 0x2b2021c58f10ee 0x5b42178a0b01c2 0x100434f40658632)) (q (w 0x110c240856b02d2 0x180417140698702 0x1bc32d81010e92 0x255437f8069096a) (w 0x48c0bc86610cbe 0x9342e0884b00ca 0x162c397865d09c2 0xe442284230eda))))))) (q (q (q (q (q (q (w 0xe604c831901fe 0x384096839b0bad 0x5b450583cf01ce 0x932032c3190966) (w 0xc642c5872f128e 0x1ccc1e78d4880d3 0x8ec23f84d50736 0x111c0a3831b054a)) (q (w 0x199449c892b00d2 0x19409181790cc2 0xe404c8319087e 0x12d410285628073) (w 0x544a085c10246 0x25140aa831b0b16 0x4c41c8159137e 0xb0401c8009001e))) (q (q (w 0x3401180330086 0x1aac302400d806a 0x5618c83ad0212 0xb9c18f8e4f187d) (w 0x8e646874b0f1a 0x94c0fb81230075 0xb0404c828304aa 0x1db4011858f04a2)) (q (w 0x55440d808904ae 0x364404184268047 0x264c3bc403989ee 0x32043ce403b8de2) (w 0x1dc24b828702e2 0xf3c6a4839b08fa 0xec0da8029095e 0x94409180e706ce)))) (q (q (q (w 0x357c14182a70132 0xafc36e86470112 0x162c2be86490d16 0x554011858f0582) (w 0x342c6871f0e3a 0x46a011c033006a 0x357c153825506ea 0xb0404c81bf0e5a)) (q (w 0x206c2c585510b1e 0x1c3c2f587d11082 0x1e8c24540298b06 0x10e004801312ca) (w 0x152c28d802d0621 0x1eb426c847d00f6 0x130c1e2402d80ee 0x22b444c88bd0772))) (q (q (w 0x1cb45fe88b480cb 0x10d41f08065040a 0xec0da802d050e 0x4a409b80e71cae) (w 0xa0c153809904a2 0x2242c782c11abe 0x155c3a786b9093e 0x15f434582bf0dba)) (q (w 0x2742c583eb0052 0x8c02f80490086 0x3401a80330b1a 0xe52014c8450047) (w 0x4cc02c8e5716ba 0xa0c04c8123026e 0x1a2c28a85950582 0x34014882d0afa))))) (q (q (q (q (w 0x2bca016c0350046 0xee34f89d90862 0x147c177853706e5 0x6340c987e7181e) (w 0x10e2c1870f0c86 0x22740b284df181d 0x160c321828307d2 0x191c079857d0d16)) (q (w 0xe46af4049857e 0x164c457889d116e 0x183c2f580490582 0x1c742c189870e1e) (w 0xa402180330e3e 0xb40068023105a 0x8c416402d8066 0x4cc0ec4039801a))) (q (q (w 0x6bc17682e90452 0x357c5128bfd0dda 0x1ae43f7889d1186 0x3cc2be86490aae) (w 0x10e14382bf0c8e 0x8c01680390052 0xa602188448047 0x5cc3cf86d10335)) (q (w 0x2ac3e082d9015e 0x1634422843b006e 0xd435b805d0116 0xb60198023001a) (w 0x4f43b88ed11dd1 0x8e431c403791b6 0xe600883ad0b76 0x191c39c80a3006d)))) (q (q (q (w 0xc840924037857e 0x1843f080890366 0x354c23c84310fd2 0xafc37980110eb6) (w 0x9d4030404381ce 0x10c024c481092e 0xdc2c880ed0016 0x44003803907ae)) (q (w 0x10d4170811e8073 0x1f7c44288930866 0x155c37f80f51122 0x7e2021c2bf0c8e) (w 0x1654160809906ae 0x191c07880110086 0x10e1c48039057e 0x10c3e883a71075))) (q (q (w 0xe601c80110712 0x4401c83d30779 0x1e9409d80748073 0x1704304832100c2) (w 0x12423c84310b5a 0x39c2c189870022 0x12609d86ec8087 0x3b402183c3111a)) (q (w 0xde01c8037050e 0x1db404882670f19 0x25c52a82c10306 0x9cc3e8883d054e) (w 0x7ea021c2bf0c8e 0x11e44d0811d018a 0x12045b583211aa6 0x39c07683930f1a)))))) (q (q (q (q (q (w 0x1f4441d80f30086 0xafc3238037107a 0x6c0be40378072 0xb5c75e81330fbe) (w 0xc042e88721195e 0x160c32182bf0c8e 0x17142b8401b850e 0xb8438c82770906)) (q (w 0xb0404c828303ee 0x1f7c44287650b2a 0x6c07880491122 0x155c3a286ff0a2a) (w 0xa8a00dc0370072 0xe9c04b828f0162 0x1d9425180f304e6 0x20f43e888491076))) (q (q (w 0x1bfc32380370036 0x6e0088557057e 0x208c14b835701e9 0xa5a01bc0111036) (w 0x1b5a018c0110062 0x354c01840438022 0xe400d8077006e 0x1abc1ed401b8022)) (q (w 0xb8409b86d5072a 0x26472b828303ee 0xa1c2be868b133a 0x3c4077849f0a2a) (w 0x352406c8b5c8063 0xf5a01bc39b0746 0xc61c4801b0062 0x6c0b681230779)))) (q (q (q (w 0x10c1c480e70062 0xc614386ae8037 0xe646180751119 0x10e2021c0111059) (w 0x1262d785ab08a6 0x10e437181c30001 0x16bc2d585c108a6 0x22bc3f782bb09ee)) (q (w 0x261c3878643050e 0x4dc09d801b0b06 0x1cbc008808b0266 0x43c00d80430016) (w 0x44376808a80b3 0x1cbc02c803900bf 0x30b201cc01b0086 0x19c446405986ae))) (q (q (w 0x16402f86ed0b76 0x169c38e80390c1e 0x6c39780110086 0x11f202cc5930073) (w 0x35241cd879f092e 0x7dc17086d507b6 0x5d407880ed1cae 0x1a2c15f86dd01ce)) (q (w 0x230202fc1370afa 0x7fc0f08c1105d6 0x6fc39686df181e 0x1c2c373804909f2) (w 0x5d472b82e100be 0x261c2aa81370266 0x3c424f857d0d16 0x190c1438039054e))))) (q (q (q (q (w 0xa0c02c82c10b06 0xb0403c80590582 0x53c153403980b2 0xe8202fc2830246) (w 0x17c03c40658326 0x10c02c82c10072 0x2222021c58f0073 0x48c0ba814f0e5a)) (q (w 0x814018813b054e 0x16616082830036 0x97a033ce750581 0x20cc153835f00da) (w 0x4cc17087ad06ae 0x1f344128129026e 0x1e841f885570dfe 0x6c00882051052))) (q (q (w 0x1a2c03381c10506 0x8142a9857d0ebe 0x6c02c88290582 0x1741e940678022) (w 0x1e1403380590022 0x162c00580430582 0x9fc01e40398072 0xc0416b80930512)) (q (w 0xa42021c5830c86 0x24c0468059855e 0x174418082d705aa 0x1a601c884480cf) (w 0x20ec3e880cd074d 0x6c008872f0116 0x6fc033803900d2 0x160c321881b1082)))) (q (q (q (w 0x19e00d80110072 0x15da02cc05905a9 0x3172033c06900ce 0x2641c9840b09ce) (w 0x1b7442187d1107a 0x44420881b057e 0x1ce01c801b00ce 0x1a3412d83f30f0d)) (q (w 0xdd40f1813f0306 0x1cb436f81850402 0xec403980990506 0xd8c0df85470f56) (w 0x210c42087d1107a 0x19c2a885830e1e 0x206c07780f10036 0x1a42bb80110072))) (q (q (w 0x6c2cc83008037 0x16416b401b80d2 0xe602681bf0126 0x14c11481310ac9) (w 0x3c40ba872d0dbe 0x162c00d404d81de 0xe40bd401b80d2 0xe633486a502ee)) (q (w 0x1d7a029c44501b9 0x261c2d784311a0e 0x73c16040598b06 0x1a631682c080cf) (w 0xb02039c23d120d 0x94160407998c6 0x1ee11e81f2804b 0x176203ec1eb0581))))))))) (q (q (q (q (q (q (q (q (w 0x7441604081847a 0x23608682c08107 0xca047c23d072d 0x2d5c35540338036) (w 0x1a049c60b0c12 0x216a003c0b3002a 0x14142d540158036 0x125c04940958a16)) (q (w 0x303c17382ef0f3e 0x544228165032e 0x261c2be86a5058e 0x1adc00340938b06) (w 0xcc4f882c70126 0x1da429b860c800f 0x11e41cd84310a42 0x1a9416b80e708fa))) (q (q (w 0x24e2c1870f0afa 0x25e00d80231069 0x26e00d80230029 0x3752049c4970125) (w 0x22bc07980a700ca 0x1c3c33481b1026e 0xb2c16481910b06 0x192417483c7050a)) (q (w 0x289455d81e10afa 0x155c3a780d50d72 0x1c2f585551186 0x211400a809b0066) (w 0x5402f8034800f 0x1e04d801b000e 0x17e428822500e9 0x1e2c8858b000d)))) (q (q (q (w 0x1a943248c1506c9 0x125c02940658d82 0x274c02786ec80a7 0x8c003801b10b2) (w 0x216a027c0970036 0xa600d804f0052 0xa204bc21b115d 0xc442c4029933a)) (q (w 0xa1c35788b68143 0xa60038029108a 0x17a016c01b0059 0xd202fc01b0116) (w 0x22e163801b0116 0x1c39780150052 0x15dc014c015005a 0x80412988f6805b))) (q (q (w 0xc4049879c8147 0xbbc1738287037e 0x1cbc02785ba8127 0x16340198007058e) (w 0xbb46eb404f8052 0x28c6c882e9014f 0x20d42a88841037e 0x6c3e8883d1086)) (q (w 0x160c387857d0d16 0x24c03240ab800e 0x28401888bd115a 0xcc2f5802d0156) (w 0x1c027801b0afa 0x6c02f8860805b 0x13c016872f058e 0x1cbc0454031800e))))) (q (q (q (q (w 0x16340188007005a 0x15bc73740078052 0x207402e80348053 0x52016c0070036) (w 0x6c04d802d001a 0x52016c58d002b 0x19041f940318aee 0xd4011805c809f)) (q (w 0x36003801b001a 0x125c727808105c5 0xa9c0738023862a 0x6c006881d002a) (w 0x1e0198031000e 0x116c2c589d30b51 0xd7c26684210ace 0x5b437b862709d2))) (q (q (w 0xfa4170899100da 0x48c09b8129044a 0x7dc38280e701d6 0x193c14183170e3e) (w 0x1f5441a801503ce 0x6c3c7809910a6 0xb4018800d000e 0x3617c8370800f)) (q (w 0x1a00ac1d71785 0xd0c003401b8652 0xc61a68006805b 0x142019c0df1165) (w 0xd040034035805a 0x14a4241802880a3 0x1d9428b81bd04fe 0x25c15d868107fa)))) (q (q (q (w 0x1bfc41688af1186 0x16c438885570e9e 0x1f044608583130e 0x27c401a800b00a2) (w 0x20b4063885a8053 0xa62ab86b90052 0x1044035891d0f3d 0x1f043af859f1be2)) (q (w 0x14441688c3012e 0x15f433481fd005a 0xd601489f10016 0xcec03482a91889) (w 0x1dea02fc007178a 0x3b4559879f00d6 0x17c09185d1105a 0x27c42be8669006a))) (q (q (w 0xcf400340358052 0x1a61a3800680cb 0x1a035c345000d 0x53400340818662) (w 0x24e0a580068117 0x1a04dc149000d 0xcec00340a1866e 0x2b600d820e8157)) (q (w 0x1a057c01b0519 0x69c00340b1853e 0x30e19f80068167 0x1a062c34b000d) (w 0xce400340c78692 0x33e00d8932819b 0x1a069c5c9000d 0x2abc00340d58c4a)))))) (q (q (q (q (q (w 0x396314800681bb 0x1a031c063000d 0x6c5a2407380e6 0x3ee0b1800681eb) (w 0x4fa07fc01b0ccd 0x60400341018036 0x4262ef8006820f 0x1a086ccfb000d)) (q (w 0x16e4003410f8442 0x46e11680068223 0x1a012c025000d 0x1f4003407b80f6) (w 0x106020800680fb 0x1a065c0cb000d 0xac003411d8ec2 0x47e00d840e8057))) (q (q (w 0x1a046c08d000d 0x186c003402f805e 0x1e01380068243 0x852013c01b01c5) (w 0x6c02640e38036 0x6e00d8038809b 0x27e201cc9f1116d 0x134c06c861f01c2)) (q (w 0x1a40b780cd095e 0x7f404b875f079e 0xe4059802913e2 0x19b40808b4280d3) (w 0x43402c84b50512 0x3cc24f81570136 0xf641e7857d0cd2 0xbb434740598ebe)))) (q (q (q (w 0xb745128baf0f0e 0x1e842b780591d9a 0x216c45788c3012e 0x1ae441687ef113a) (w 0xe403485570e9e 0xd60fe803513e2 0x2e405d85530b5d 0x14d401d403981de)) (q (w 0x1bec076879f092e 0x261c2e8882d012e 0x24c04581230b06 0x27c4014803500be) (w 0x18742d183228053 0x1a01ac31901a2 0x16fc23a40298052 0x197418c80350bd2))) (q (q (w 0xefc08940358c3a 0x31c0b585d7013e 0xb0c0e580e1013a 0x2a450580030206) (w 0xee18c864502da 0x274a02cc0790149 0xb8c2d782e71b22 0x20c62280c10862)) (q (w 0x2842c189870022 0xc033805904fa 0x2c406d4059814a 0x27c4014872f00b2) (w 0xc4c097804080b3 0xc24225829480bf 0x2cc017808d02de 0xbe014805900be))))) (q (q (q (q (w 0x443eb8dc51c11 0x2ac03e809300f2 0x102034c029005e 0x216c6c882e70d66) (w 0x17c07d8011018a 0x1a6014805900d2 0x8d4033802b06a9 0x1ac403e8361034a)) (q (w 0x1a405880d50376 0x16402f802f0236 0xa400889f10e5e 0x20cc67985a88053) (w 0x1c34459402b8aa6 0xa62bb8028805f 0x22dc01380f31059 0x223409a8139012e))) (q (q (w 0x26b42be866913e2 0x9c45b40598b62 0x644468273012e 0x1640bb81790072) (w 0x26b42be866913e2 0x1c2c189870b62 0x151200cc5770052 0x92013c50b0a12)) (q (w 0x5ba00cc0190aee 0x9608d806b018e 0x22c04d8a0d01b5 0x664ce80188053) (w 0x208c3d6812b0981 0xe1202cc82b1066 0x6202fc4810256 0x3245f9405b80b6)))) (q (q (q (w 0x47405580050552 0x1340bc400580b6 0x155404c805b8602 0x9fc17482d080cf) (w 0x19e3f7806680d3 0x22dc05180a71b21 0x162c002406b812e 0x9fc2e381e880f3)) (q (w 0x10c01c80f1007a 0x6fc29d864d003a 0x1f5442988590fa6 0x1c4442b885f103a) (w 0x1f62c189870b62 0x155c35c80df1a79 0x141c01e40838032 0xe40788255022a))) (q (q (w 0x191c18086df00b6 0x190c0348987057e 0x357a045c18f0b06 0x22e0f8808b0482) (w 0x3c401e83bb0495 0x76c16a82891786 0x34e4178890f08ba 0x1f9c44a88b3115a)) (q (w 0x12c04180690116 0x160c32185b111c6 0x3465b40838032 0x1e843af83f11abe) (w 0x362ab86b90c1e 0x16aa046c23f0e75 0x97c2e3869501c6 0x84049c03d0002))))))) (q (q (q (q (q (q (w 0x1ae412083010072 0x1f342c189870aae 0x14ec291882b040e 0x15f4412808d0a3e) (w 0x20a42d887110aa6 0x20c4415800d1abe 0x20c3e688290aa6 0x183c03c807d0032)) (q (w 0x3600c8005005a 0x81c6cf83e10e25 0x310400e81db0086 0x274c0df804b0d6a) (w 0x20743ea885310b2 0x16c4388860f10ae 0x20e0df808a8087 0x34e417a8e510f35))) (q (q (w 0x136a041c04b0106 0x1d7c0e083f1051e 0x16c4471824b0f42 0x367c1cf8378811b) (w 0x94c046823f0c9a 0x357c05b818504aa 0x20ac14182a70132 0x20c3e688290aa6)) (q (w 0x16c438885eb0c1e 0x342f5858b0086 0x360028019005a 0x16a021c0990031) (w 0x238c15f86471cae 0x20e04c805b8b62 0x26e13f82eb05a1 0x4c40de85070341)))) (q (q (q (w 0x81c10084f71d0a 0x1cb402d803901e2 0x1c4447183011cae 0x6fc04d89870b62) (w 0x27e04c85830c86 0x60c6ea40a38032 0xe407881e3040e 0x261c18086df0e5a)) (q (w 0x1c440df851f0b06 0x22ec04c80a78b62 0x6405187f7005e 0x1b8415084388147) (w 0xedc29e87130e2e 0x28542128769089e 0x1d140dc82cd059e 0x2a607885c30aae))) (q (q (w 0xf417981e30849 0x2a404d82490496 0x5e401c80f10137 0x1d1415f86470602) (w 0x190c2d888e30aae 0x22543f38583130e 0x22d404c85c3115a 0x28e00c80a31166)) (q (w 0x2ba422483f90acd 0x704010864c8153 0xc040bc81850152 0xddc3a782bf0c8e) (w 0x155c3a285b10e22 0x33cc41580990153 0xac41985531062 0x28c3e688251052))))) (q (q (q (q (w 0x6403c8583130e 0x13dc05340ab801a 0x16c44718e5700b6 0x6402dc5eb0132) (w 0xc846c887d2814f 0x1814304853705ce 0x1e6c24b84790eba 0x1c4418080e701da)) (q (w 0x26405380190b62 0x2ac00680790032 0x32dc061881c80f3 0xdb42e585ab01ea) (w 0x155c35c8825044e 0x434a8583130e 0x14fa058c7cd0382 0x841d881e30306))) (q (q (w 0x2ce32681150492 0x35c3058dc51039 0x2cc0588bc71bce 0xc040bc8039030a) (w 0x1dc41987cd0bd6 0x16c447182bf0c8e 0x154c4148583130e 0x1e42c580991056)) (q (w 0x1400c800d0156 0xafc3238066800b 0x364168019115e 0x216a033c09f1181) (w 0x17ac3f7889d00d6 0x238c15681bf00ce 0x19445785b10e22 0x1400c800d105a)))) (q (q (q (w 0x19e4ed85b0801b 0x32035c0ef0109 0x6e40d4400d8b16 0x9241808201040e) (w 0x2642d888e300ce 0x1ef40bf81c480ef 0xf843cd8127092e 0xc040bc80e701da)) (q (w 0x1e63f382bf0c8e 0x1ae121806b0775 0x22543f382ad00ed 0x1ac03c803280ef) (w 0x1e0c5e18bb10eee 0x22b403b806510ae 0x1415687e7112a 0x160c32185570d72))) (q (q (w 0x28a019c019001a 0x64019800d00b6 0x29c045807c80b7 0x6fc02d860f00ca) (w 0x6400680050066 0x80401c836c8067 0x19c1248301040e 0x160c4c385b111c6)) (q (w 0x2074129836c80b7 0xab42f580650166 0x2a2033c8250f9a 0x19c418802b19e6) (w 0x5e402d8039030a 0xab441980990602 0x16c447182bf0c8e 0x20943e68583130e)))))) (q (q (q (q (q (w 0xae41585531052 0x2094156809900b5 0x148a02dc82b1052 0x614098836d0042) (w 0x191c18081790072 0x261c2d88711057e 0x7429140398b06 0x2f0c01c82430482)) (q (w 0x16c032881d04a6 0x154c415802b0c1e 0xcc3e688251052 0x6400685b10e22) (w 0x62002c005055a 0x1600281230506 0x216c034889d1785 0x92c12482070262))) (q (q (w 0xc0407880ef0d4a 0x642be868b1cae 0xe6c01b8222801b 0x1c0c460401d8032) (w 0x11f429b8481092e 0xb343cf801d0e82 0xafc36e800d036e 0x5e409180ed01ce)) (q (w 0x22dc180857d0cd2 0x922006c58d005a 0x10c006402b82be 0x1634002400d800a) (w 0x16440068033905a 0xa9c00c400d800a 0xe62c88004806f 0xf641f086591761)))) (q (q (q (w 0x125c23e839b1a92 0xac44e88b70f3e 0xae07680e71cae 0x18c03280c302dd) (w 0x14470a404380f6 0xac42d84fd0086 0x5e409186c10dba 0xc0415f86471186)) (q (w 0x3401c857d0d16 0x6404c8019000a 0x2304340809a8057 0x1a94461889d116e) (w 0x395c28a85570e8a 0x3c4077857d0d16 0xafc32381790602 0x1401580990032))) (q (q (w 0x3601c8019001a 0xb34015c03d0495 0x1634006403985d2 0x102002c033000a) (w 0xa9a006c313039a 0xce04c857d010e 0x304c18d8a73020d 0xb7c070809d0476)) (q (w 0x514048403d81a6 0x3ac091803d111a 0xc0414180e701d2 0x22743f780990f3e) (w 0x142c88603093a 0x10146c8403d8032 0x46412980438e0a 0x230c3cf8033057e))))) (q (q (q (q (w 0xf442d889d0fde 0x642c880110c06 0x14d416d403d800a 0x1fc33e83c10792) (w 0xc416f84e3013a 0x97a02dc0030022 0x2dc09c81830122 0x2234062805a80c7)) (q (w 0x944091801700c6 0x357c141808f014a 0x1fbc04c885b0602 0x1400882c7113a) (w 0x16e2c8803d0032 0x19e5c783530865 0x227446188c11abe 0x15f438286c10fde))) (q (q (w 0xf402d885b057e 0xf600280190022 0x6440884730241 0x16e01e800506a2) (w 0xc417c804f0f81 0x11f424084e9069e 0x155c3a286dd003a 0x22746af825504a6)) (q (w 0x48c18080e70fde 0xafc38287650506 0x4442d85150032 0x120c255401d9182) (w 0xa3c31d824505f2 0x25c0528185002e 0x95405b8765003a 0xa0c382874504a6)))) (q (q (q (w 0x155c6af81f70602 0x22dc02d88c1057e 0x22743f7809910b6 0xf400c80050022) (w 0xc342968040803b 0x12043cf847d062a 0x13e44e835f07ee 0x172c23580251d99)) (q (w 0x5ec073804f0c82 0x227465b86b90cbe 0x954129800d0fde 0x1d5400c801110b6) (w 0x36461870907fa 0xfdc02780fd0f3d 0x961fe889d06be 0x342e587a91119))) (q (q (w 0x1c243aa80250c82 0x94c46187ef113a 0x64008885b04aa 0x36008885b1ad6) (w 0xc3407e852d08f9 0x3e40bd404f892e 0x10145e187090cd2 0x11c027879f05ee)) (q (w 0x10408481d30df6 0x94c12a800d05ce 0x230c3f7889d0032 0x1bba006c01110b6) (w 0x1cec3848025080e 0x230c3f78019001a 0x100a006c01110b6 0x1e7c38281850616)))))))) (q (q (q (q (w 0xafc0fb83010506 0x6400680970c06 0x22dc46187ef113a 0x1b043828066801b) (w 0x23042be82bf1abe 0x264461885b001a 0x4400e889d0fde 0x3601e8019000a)) (q (w 0x3200ec0a90ca1 0xc5c02440258b1a 0x418a827d0dc6 0x6dc0e0804105ca) (w 0x39c05b81850166 0xa9c141868b130e 0x215c4e9857d0b06 0x4404c87d510b2))) (q (q (w 0x131427440018bd6 0x49c1da806d0772 0x3ac03180310f7e 0x22643ce88ad03ee) (w 0xfca01ec2bf0dba 0x1b431384e90842 0xc43de8127076a 0xc63cd81f701d6)) (q (w 0x614046823f0165 0x1a2c72b80b709ee 0x225401840478afa 0xb1c011803d008e) (w 0x39c141860f0bd6 0x15f43458e57054e 0xcc12980990b16 0x342c580250002)))) (q (q (q (w 0xafa018c019000a 0x8c3cd403d8086 0x39c44a88b5007a 0xcc12a8253054e) (w 0x2642be868b1cae 0x22f401e879c8087 0x614075811e807b 0x67c44c80950f2e)) (q (w 0x2dc2c189870a0a 0x1040db80b28093 0x364427b82e7030a 0x17ac1638049007a) (w 0x94c14182a7016e 0x1a2c72b803304aa 0x10c01180990afa 0x8e2c582a701ce))) (q (q (w 0x2ec433981c70055 0x8c000402b84aa 0x6401280310b16 0x23ca000c00d000a) (w 0x21440ad83d50976 0x156c2d5402390c2 0x7c0578d490496 0x2ec401586930042)) (q (w 0x86056824a803f 0x261c15f86dd003d 0x15f43458e570b06 0x2f431a401f8132) (w 0x17441808105017e 0x1da2015c583130e 0x18c0b90176 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711696499),(2,13020610675),(3,1966194),(5,15705055338),(6,16107716723),(8,1581239),(10,2028448957264014182868043046445090),(12,1589294),(13,15975393834818532139030),(14,170161290386949751159460534823135345917966),(15,1293599769184053270912741976732052417962762258),(16,747805852612852412913304059914),(17,76170370280911374379384846),(18,15503736947),(19,8389435484),(20,124259512049778),(21,309521584070589943910532136982),(22,2072769),(23,9150639029324633497699),(24,63779392118803),(25,100609676410927),(26,623996741834741925979390132338),(27,1589270),(28,3367558182447834701111730496104180258072281094),(29,2810232855136673019900315296400031804155904114),(31,126456119214201),(34,1139547609553379442),(35,168799994745464306335924380214121887621134),(37,139104395567159),(38,32040334496790677607899159),(40,1581213),(41,136903895752851),(44,9298212975321401229366),(46,120408737988662),(47,50583642513437),(48,981884784526180375),(49,30226503041000217893855238),(50,1581237),(55,4746643462651248569659384772214898),(56,104581381609640743268221020),(57,9335106441476708581423),(58,8389353498),(64,873796743262683250),(65,58281028935727),(68,17),(70,1382802749978196040931287809183357161607118858),(73,152225241674468053572493690328570829924975451342157856560759521286),(74,203417369485362),(80,1466523),(87,1378131176279400466),(89,3367575879624069057099966653983551840432799754),(90,916146359274931756155043266610),(97,1581229),(99,1417373),(101,100615649935474),(103,86322065752154),(109,124259512238194),(110,120410617757835),(111,175929981149239),(114,136904365744242),(122,168229104672791),(123,1504258905357017095),(127,65889777709046191922167814),(133,76473745654661923538010226),(135,981883686357368988),(136,128657558528147),(139,9150639022727563444238),(143,16322417255883433553510406),(152,1823976541990764550),(167,120406858940439),(182,120406859235442),(194,58830448975883),(243,3506368),(244,70730646814484620961644594),(246,100061665476633),(250,247725470450499606),(251,630798),(290,1747451636638908488),(299,1139543211574140983),(302,1135035763588563019),(304,9335174016363585175666),(321,385050),(327,1751918947952836614),(339,385046),(347,2351296),(348,871546361352709740154652475415),(351,428),(384,180238),(396,14698569842),(438,255045873156951779398740230154),(439,1121520566727778418),(453,563016481593196636),(457,3689758690690203926551),(496,1751930493898776586),(540,1522266157712302098),(624,1139547610090717298),(628,753752),(683,413),(697,32947139636544433371283490),(699,1974318),(702,432),(705,420),(728,424),(794,13651153631026661179442),(802,1053962719663833202),(803,3514655),(806,517972787932479526),(807,12885286934),(827,3186987),(837,3547439),(841,3186995),(852,104580717175522187203534930),(861,9150620994039631102016),(864,3547457),(865,3318099),(872,1121516714007257202),(875,15503638582),(893,131951194357894),(898,3514721),(903,3449191),(911,3408064),(918,463901001343385614),(919,15705358563),(925,29058670640),(940,819738705199775883),(946,23623311433),(948,63779392602162),(1032,131957100691503),(1137,3481903),(1145,5534437603312335929358),(1173,3481935),(1194,3416445),(1206,3416411),(1219,3449203),(1257,8634112159971199967296),(1297,252231819058135054),(1362,8389353560),(1479,1441220608355999797),(1480,14094483479),(1495,14020966716625669070901),(1496,117269494144196338226946082),(1505,122105197422654854925770786),(1507,819754099772031030),(1510,106114214731921),(1570,1053962723422060682),(1573,138553096110173),(1623,19193520150),(1631,13208386729564038815782),(1694,9150620988537844391975),(1700,183623408468015),(1711,532528),(1736,532536),(1832,136905372278937),(1835,166029410197518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576540 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x9f412285c503d1 0xc00b8073051e 0x1f5435d81f70eca 0xafc382885f10a6) (w 0x61409180b70022 0x21644e982a70506 0x4400c88610b16 0x21644e9801c807b)) (q (w 0x217c01e85c30b16 0x2643ea885310ae 0x6400680050022 0x5201ec001004a) (w 0x3200ac5c70b8a 0x94c02340418b16 0xa9c45d88b30e76 0x10e2be80990506))) (q (q (w 0x2543b480150065 0x1cc622827d0862 0xfc0fb87650006 0x160c4c382bf0e0a) (w 0x15f434580991cae 0xce02182830246 0x5403180b51111 0x1cc13e80950e76)) (q (w 0x7dc3b28003002e 0xafc38282c7007e 0x395c1538583130e 0x48c2be868b0132) (w 0x6402180330506 0x19341cf80928007 0x9540c2808d047e 0x22f439d84f704a6)))) (q (q (q (w 0x10c00188b51152 0xa9c1418e57016e 0x1a2c36082c70132 0x642c189870afa) (w 0x401280050082 0x15cc1c54003807a 0x18d421c838308a2 0x2ec43618693015e)) (q (w 0x1cec12982551786 0x1b045c7868b1cae 0xdb433b8020802b 0x395c39d82531762) (w 0x4e400a40178d16 0xafc3238179002e 0x1b045c78583130e 0x5601580310afa))) (q (q (w 0x1a5c2d580f51b21 0x7041b681310b96 0x1cec0c282530166 0x229445d88b3005e) (w 0x26472b8583130e 0xa0c05b857d0d16 0x7c39d4017854e 0x2dc2be8895115a)) (q (w 0x7200fc2a70506 0x1a2c72b801509ee 0x47a00ac5c30afa 0x25465f81850382) (w 0x5428385051132 0x5c2e18b8f003e 0xa9c1418e57016e 0x15f434586c10132))))) (q (q (q (q (w 0x162c2c189870e1e 0x4012803d0006 0x3400282c70032 0xe40880188003) (w 0x5e407381230195 0x2640008019195e 0x400340058032 0x12006c58b000f)) (q (w 0x3b401b4005856e 0x5e3c7881d002b 0x5b432281110eb1 0x95401c8d90803b) (w 0x1e742be8d5f0d16 0x3bc07680f10f2e 0x7e00c8099054e 0x1e2c02e81ed1045))) (q (q (w 0x5c0068001003e 0x6c2be4017800a 0x7e02680748037 0x5a010c2ed0071) (w 0x20c3cd4025805a 0x642c88555002a 0x5c2c58011105a 0x163400a879e8057)) (q (w 0x5c008858d105a 0x44014801c802b 0xf544798aa4803b 0x3b403087a50976) (w 0x4400e82a701ce 0x543978001004a 0xac00580190132 0x440f6400b802e)))) (q (q (q (w 0x5402e8822802b 0x44005878b0022 0xae2005c001002e 0x6c00c401583ee) (w 0x218400f80178002 0x1f5440e885710a2 0xbc469e401b8032 0x98424d810a803b)) (q (w 0x394005825709c2 0x1634003401f8002 0x3741ff84e4804b 0x94001402980de) (w 0x36c01480808007 0x2c368831900a6 0xea014c00106de 0x14c06d8029019e))) (q (q (w 0x39424f800b0da2 0x7c000872f06de 0x34012872f0006 0x112001c00100ba) (w 0x98200fc00b0002 0x394005804b092e 0x39c011402b8002 0x215c03a801702ea)) (q (w 0x5e00d885110c2 0x222c6c880990041 0x10c403880270d52 0x39c07780f108f2) (w 0x642d888e3006e 0x1cbc015800b092e 0x6e397802b1896 0x1cb2010c25d1a91)))))) (q (q (q (q (w 0x352444480ff00ae 0x8e25d80990506 0x395c5d8805507c1 0x2641418d5f1a92) (w 0x2ebc2d8892b11c6 0xe6c0108023004e 0x39c07780f108fa 0x1ae40058497006e)) (q (w 0x642d8892b0aae 0x6c0ab872f0056 0x5c38f896d12aa 0x3439780070056) (w 0x162003c003004a 0x2c7288bc7018e 0x1cbc416800101ca 0xc00386d7003e))) (q (q (w 0x543274003801a 0x1bfc42987d50132 0x1e42f88510aae 0x7d400ac0a1029d) (w 0x6fc13e80010032 0x288a00bc01910ae 0x6404c81f5003a 0x1cbc00080db04fa)) (q (w 0x406d8015001a 0x36c00b800d0e5e 0x34001872f0002 0x402e4015804a) (w 0x1c00c4015802a 0x23ca003c0150006 0x45c1ea839309ce 0x1fdc45d88910132)))) (q (q (q (w 0x6406f80e7114a 0x1c01b85570d72 0xe00a8003001a 0xc041ea80f700c5) (w 0x20943e6809902f2 0x208c41585b11256 0x79c32380191052 0x54012800d0006)) (q (w 0x160168003800a 0x1dc43b3805f09d1 0x140288028800f 0xc00680250e5e) (w 0x4012872f006a 0xc0088005001a 0x194061810e8003 0x40058003179a))) (q (q (w 0x1a005c00300a2 0x2c0288c4b0112 0x600180050002 0xdfc00040038012) (w 0x1e1bd8000800b 0x2004c00f0001 0xc00486fb0026 0x145c882a68003)) (w 0x15dc0004003800e 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4018,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,(R u98 Z1937 98),Z3113⟩,⟨⟨Z300,Z4101,Z300,Z300⟩,Z1242,Z2223,Z3536⟩,⟨(R u107 Z558 107),Z1415,Z2539,Z3759⟩,⟨Z815,(R u98 (R u65 Z1695 65) 98),Z2794,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,(R u48 (R u39 Z2016 39) 48),(R u94 Z3223 94)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4147,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1277,(R (R Z2297 u47 47) u61 61),Z3577⟩,⟨Z617,Z1439,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1770 u43 43),(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4059,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1132,Z2096,Z3328⟩,⟨⟨(R u1 Z426 1),(R Z4163 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),Z2339,Z3619⟩,⟨Z650,(R u94 Z1529 94),Z2678,Z3849⟩,⟨Z936,(R u98 Z1836 98),Z2965,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4078,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1213,(R u98 Z2148 98),Z3462⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),(R Z2378 u112 112),Z3697⟩,⟨Z701,(R u94 Z1552 94),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u18 Z981 18),Z1888,Z3003,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4127,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1251,(R u48 Z2241 48),Z3542⟩,⟨Z594,Z1424,(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1731 98),Z2804,Z3922⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,Z1285,Z2307,Z3587⟩,⟨(R u15 Z621 15),Z1447,(R u119 Z2626 119),Z3813⟩,⟨(R u82 Z906 82),(R Z1795 u103 103),(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4063,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1154 u31 31) u55 55),Z2109,Z3339⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,(R u48 Z2344 48),Z3635⟩,⟨Z654,(R u94 Z1534 94),Z2690,Z3861⟩,⟨Z948,(R u98 Z1840 98),Z2971,Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4089,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1222,(R u98 Z2157 98),Z3467⟩,⟨(R u15 Z513 15),Z1395,(R u48 Z2449 48),Z3726⟩,⟨(R u94 Z711 94),(R (R (R Z1630 u16 16) u30 30) u31 31),(R Z2751 u125 125),Z3900⟩,⟨(R u82 Z998 82),(R Z1904 u103 103),Z3017,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u39 Z1962 39),Z3194⟩,⟨⟨(R u39 Z316 39),Z4131,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1260,(R u107 Z2253 107),Z3547⟩,⟨Z599,Z1428,(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u127 (R u119 Z2843 119) 127),Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1095 18),Z2064,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,(R u18 Z1297 18),(R Z2327 u125 125),Z3594⟩,⟨Z628,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u119 Z2633 119),Z3830⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z2946,Z3946⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4069,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,(R u34 Z2122 34),Z3417⟩,⟨(R u65 Z452 65),(R (R Z1363 u31 31) u59 59),Z2362,Z3644⟩,⟨(R Z666 u79 79),(R u94 Z1539 94),Z2696,Z3874⟩,⟨Z961,(R u39 Z1854 39),Z2989,Z3985⟩⟩,⟨⟨⟨Z276,Z4093,Z276,Z276⟩,Z1226,(R u107 Z2200 107),Z3493⟩,⟨(R u15 Z529 15),Z1401,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3738⟩,⟨(R u94 Z717 94),Z1659,Z2763,Z3908⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),Z3087,(R Z4010 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4033,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4143,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1267,Z2265,Z3561⟩,⟨Z612,Z1433,Z2598,Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),(R u119 Z2886 119),Z3933⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,(R u94 (R u82 Z1120 82) 94),(R Z2086 u43 43),Z3321⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u94 (R u82 Z1319 82) 94),(R u48 Z2331 48),Z3614⟩,⟨(R u15 Z633 15),(R u94 Z1481 94),Z2655,Z3840⟩,⟨Z922,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1205 u56 56),(R u34 Z2132 34),Z3452⟩,⟨Z478,Z1370,Z2374,Z3682⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1545 94),Z2710,Z3881⟩,⟨Z967,(R u39 Z1868 39),Z2994,Z3990⟩⟩,⟨⟨⟨Z287,Z4097,Z287,Z287⟩,Z1230,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3500⟩,⟨Z546,Z1407,Z2511,Z3745⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2782,Z3913⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),(R Z3094 u59 59),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,(R u98 Z1938 98),Z3117⟩,⟨⟨(R u15 Z305 15),Z4102,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1245,(R u48 Z2235 48),Z3538⟩,⟨(R Z559 u79 79),Z1418,Z2541,Z3760⟩,⟨Z817,(R u34 Z1723 34),Z2795,Z3918⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R u48 (R u39 Z2020 39) 48),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1280,(R (R Z2299 u47 47) u61 61),Z3578⟩,⟨Z618,Z1440,(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u82 Z901 82),(R u107 Z1780 107),Z2912,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4060,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1135,(R u107 Z2102 107),Z3333⟩,⟨⟨(R u65 Z440 65),(R Z4164 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 (R u82 Z1331 82) 94),(R u48 Z2341 48),Z3620⟩,⟨Z651,(R u94 Z1530 94),Z2681,Z3854⟩,⟨Z937,(R u98 Z1837 98),Z2966,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,(R u98 Z2151 98),Z3463⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),(R Z2379 u112 112),Z3703⟩,⟨(R u94 Z703 94),Z1606,(R u119 Z2727 119),Z3886⟩,⟨(R u18 Z983 18),Z1898,Z3004,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4128,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1254,(R u48 Z2242 48),Z3543⟩,⟨Z595,Z1425,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z830,(R u98 Z1732 98),(R u127 (R u119 Z2834 119) 127),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),(R (R Z2059 u103 103) u112 112),(R u63 Z3268 63)⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,Z1286,(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨(R u15 Z622 15),Z1464,(R u119 Z2627 119),Z3816⟩,⟨(R u82 Z907 82),Z1799,(R (R Z2934 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4064,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1155 u31 31) u55 55),Z2115,Z3341⟩,⟨(R u65 Z447 65),Z1344,(R u48 Z2345 48),Z3637⟩,⟨Z663,(R u94 Z1535 94),Z2691,Z3866⟩,⟨Z951,(R u98 Z1841 98),Z2972,Z3982⟩⟩,⟨⟨⟨Z244,Z4090,Z244,Z244⟩,Z1223,(R u98 Z2160 98),Z3488⟩,⟨(R u15 Z517 15),Z1398,(R u48 (R Z2456 u47 47) 48),Z3733⟩,⟨(R u94 Z713 94),(R (R Z1631 u16 16) u31 31),Z2753,Z3901⟩,⟨(R u82 Z999 82),Z1905,Z3071,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4030 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1052,(R u39 Z1971 39),(R Z3198 u61 61)⟩,⟨⟨(R u15 Z317 15),Z4132,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1262,(R u107 Z2257 107),Z3553⟩,⟨Z600,Z1429,(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R u127 (R u119 Z2847 119) 127),Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2070,Z3317⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨(R u15 Z630 15),(R (R Z1473 u31 31) u61 61),(R u119 Z2639 119),Z3835⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2947,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4071,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1184,(R u34 Z2125 34),Z3424⟩,⟨Z455,(R (R Z1364 u31 31) u59 59),Z2363,Z3665⟩,⟨(R Z667 u79 79),(R u94 Z1540 94),Z2697,Z3875⟩,⟨Z963,(R u39 Z1855 39),Z2990,Z3986⟩⟩,⟨⟨⟨Z277,Z4094,Z277,Z277⟩,Z1227,(R u107 Z2205 107),Z3495⟩,⟨(R Z536 u43 43),Z1403,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3739⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R Z2776 u56 56),Z3910⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z3091,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4034,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3220⟩,⟨⟨Z329,Z4144,Z329,Z329⟩,Z1268,Z2269,Z3572⟩,⟨Z614,Z1436,Z2610,Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R u119 Z2888 119),Z3934⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,(R u82 Z1121 82),(R Z2088 u43 43),Z3323⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),(R u48 Z2332 48),Z3616⟩,⟨(R u15 Z634 15),(R (R Z1499 u95 95) u125 125),Z2656,Z3841⟩,⟨Z924,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4075 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1208 u56 56),(R u34 Z2134 34),Z3456⟩,⟨(R Z483 u2 2),Z1375,Z2375,Z3684⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1546 94),Z2719,Z3882⟩,⟨Z970,Z1877,Z2995,Z3991⟩⟩,⟨⟨⟨Z288,Z4098,Z288,Z288⟩,Z1231,(R (R u107 Z2220 107) u123 123),Z3517⟩,⟨(R u107 Z547 107),Z1411,Z2513,Z3747⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2787,(R Z3914 u56 56)⟩,⟨Z1021,(R u34 Z1924 34),(R Z3096 u59 59),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u39 Z307 39),Z4125,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1247,(R u48 Z2236 48),Z3539⟩,⟨Z565,Z1421,(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨Z820,(R u34 (R Z1729 u2 2) 34),Z2801,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,Z2053,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z363,Z4149,Z363,Z363⟩,Z1282,(R (R Z2300 u47 47) u61 61),Z3579⟩,⟨(R u15 Z619 15),Z1441,(R u119 Z2621 119),Z3809⟩,⟨(R u82 Z902 82),(R u107 Z1781 107),Z2921,Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4061 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2103 107),Z3335⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 (R u82 Z1332 82) 94),(R u48 Z2342 48),Z3632⟩,⟨Z652,(R u94 Z1532 94),Z2682,Z3858⟩,⟨Z940,(R u98 Z1838 98),Z2968,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u98 Z2152 98),Z3464⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2381 u112 112),Z3704⟩,⟨(R u94 Z707 94),(R (R Z1628 u30 30) u31 31),(R u119 Z2738 119),Z3895⟩,⟨(R u18 Z985 18),(R Z1899 u103 103),Z3015,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4027,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,Z1955,(R Z3123 u128 128)⟩,⟨⟨(R u15 Z314 15),(R Z4129 u56 56),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1256,(R Z2247 u43 43),Z3545⟩,⟨Z597,Z1426,(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R u127 (R u119 Z2837 119) 127),Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4046 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),(R (R Z2061 u103 103) u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,Z1288,(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨Z625,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2630,Z3817⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4065,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u119 Z1168 119),Z2117,Z3372⟩,⟨(R u65 Z449 65),Z1349,Z2354,Z3639⟩,⟨Z664,(R u94 Z1536 94),Z2692,Z3868⟩,⟨Z952,Z1850,Z2978,Z3983⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4091,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1224,(R u98 Z2161 98),Z3489⟩,⟨(R u15 Z518 15),Z1399,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3735⟩,⟨(R u94 Z714 94),(R u94 Z1646 94),Z2761,Z3902⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z3085,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4031,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4141,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1264,(R u107 Z2258 107),Z3559⟩,⟨Z601,Z1430,Z2594,Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R u127 (R u119 Z2850 119) 127),Z3930⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R u94 (R u82 Z1113 82) 94),Z2074,Z3318⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1303 18),Z2329,Z3596⟩,⟨(R u15 Z631 15),(R u94 Z1478 94),(R Z2644 u123 123),Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2948,Z3948⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4072,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1187,(R u34 Z2128 34),Z3445⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),Z2364,Z3670⟩,⟨(R Z668 u79 79),(R u94 Z1541 94),Z2700,Z3879⟩,⟨Z964,(R u39 Z1866 39),Z2991,Z3987⟩⟩,⟨⟨⟨Z282,(R Z4095 u56 56),Z282,Z282⟩,Z1228,(R u107 Z2211 107),Z3496⟩,⟨Z541,Z1404,Z2488,Z3741⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1666 1) 34),(R Z2779 u56 56),Z3911⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),(R Z3092 u59 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4035,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z2011,(R u94 Z3221 94)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4145 u56 56),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1273,(R Z2275 u112 112),Z3574⟩,⟨Z615,Z1437,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u18 Z894 18),(R u39 Z1752 39),(R u119 Z2891 119),Z3935⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,Z1129,(R u107 Z2091 107),Z3325⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R u48 Z2333 48),Z3617⟩,⟨Z637,(R u94 Z1527 94),(R Z2670 u56 56),Z3847⟩,⟨Z926,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1210,(R u34 Z2137 34),Z3458⟩,⟨Z486,Z1381,(R Z2376 u112 112),Z3686⟩,⟨(R (R Z697 u16 16) u30 30),(R u94 Z1547 94),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R u18 Z972 18),Z1886,Z2997,Z3992⟩⟩,⟨⟨⟨Z289,Z4099,Z289,Z289⟩,Z1235,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3521⟩,⟨(R u107 Z548 107),Z1412,Z2537,Z3756⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2788,Z3915⟩,⟨Z1023,(R u98 Z1932 98),Z3111,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1248,(R u48 Z2240 48),Z3540⟩,⟨Z593,Z1423,(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1730 98),Z2802,Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z2056,(R u63 Z3265 63)⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1283,(R (R Z2302 u47 47) u61 61),Z3582⟩,⟨(R u15 Z620 15),Z1446,Z2623,Z3810⟩,⟨(R u82 Z903 82),(R u107 Z1792 107),Z2922,Z3941⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2106 107),Z3337⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u48 Z2343 48),Z3633⟩,⟨Z653,(R u94 Z1533 94),Z2683,Z3860⟩,⟨Z941,(R u98 Z1839 98),Z2969,Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1216,(R u98 Z2154 98),Z3465⟩,⟨Z512,Z1394,(R u48 Z2446 48),Z3706⟩,⟨Z710,(R (R (R Z1629 u16 16) u30 30) u31 31),(R u119 Z2739 119),Z3896⟩,⟨(R u82 Z997 82),(R Z1901 u103 103),Z3016,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4028,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1048,(R u39 Z1959 39),Z3177⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4130,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1259,(R u107 Z2252 107),Z3546⟩,⟨Z598,Z1427,(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R u127 (R u119 Z2841 119) 127),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R (R Z2062 u103 103) u112 112),(R u63 Z3271 63)⟩,⟨⟨Z404,(R Z4154 u56 56),Z404,Z404⟩,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3593⟩,⟨Z626,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u119 Z2632 119),Z3823⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4066,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3375⟩,⟨(R u65 Z450 65),Z1355,Z2361,Z3641⟩,⟨(R Z665 u79 79),(R u94 Z1538 94),Z2693,Z3873⟩,⟨Z960,Z1852,Z2981,Z3984⟩⟩,⟨⟨⟨Z275,Z4092,Z275,Z275⟩,Z1225,(R u98 Z2163 98),Z3491⟩,⟨(R u15 Z524 15),Z1400,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3737⟩,⟨(R u94 Z716 94),(R (R Z1657 u95 95) u128 128),Z2762,Z3903⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z3086,(R Z4009 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4032,Z88,Z88⟩,Z1059,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u39 Z319 39),Z4142,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1265,(R u107 Z2259 107),Z3560⟩,⟨Z606,Z1432,Z2597,Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R u119 (R Z2855 u103 103) 119),Z3932⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u94 (R u82 Z1119 82) 94),Z2083,Z3319⟩,⟨⟨(R u1 Z417 1),(R Z4158 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),(R u48 Z2330 48),Z3613⟩,⟨(R u15 Z632 15),(R u94 Z1479 94),Z2647,Z3839⟩,⟨Z917,(R u34 Z1813 34),Z2958,Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4073,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,(R u34 Z2131 34),Z3451⟩,⟨Z472,(R (R Z1367 u31 31) u59 59),Z2365,Z3680⟩,⟨Z671,(R u94 Z1542 94),Z2706,Z3880⟩,⟨Z966,(R u39 Z1867 39),Z2992,Z3988⟩⟩,⟨⟨⟨Z283,(R Z4096 u56 56),Z283,Z283⟩,Z1229,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3498⟩,⟨(R u107 Z542 107),Z1406,Z2499,Z3742⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2781,Z3912⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),(R Z3093 u59 59),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,(R u48 (R u39 Z2013 39) 48),(R u94 Z3222 94)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4146 u56 56),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1274,Z2276,Z3575⟩,⟨Z616,Z1438,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R u18 Z898 18),(R u39 Z1765 39),(R u119 Z2892 119),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,Z1130,(R u107 Z2093 107),Z3327⟩,⟨⟨(R u1 Z424 1),(R Z4162 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u94 (R u82 Z1325 82) 94),Z2335,Z3618⟩,⟨Z643,(R u94 Z1528 94),(R Z2673 u56 56),Z3848⟩,⟨Z935,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4077,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1211,(R u98 Z2145 98),Z3460⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3688⟩,⟨(R u94 Z700 94),(R u94 Z1551 94),(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u18 Z974 18),Z1887,Z2998,Z3997⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4100,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3524⟩,⟨(R u107 Z554 107),Z1413,Z2538,Z3758⟩,⟨Z814,(R u98 (R u65 Z1694 65) 98),Z2793,Z3916⟩,⟨Z1025,(R u98 Z1936 98),Z3112,Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
