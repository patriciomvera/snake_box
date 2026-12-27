import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2498365 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 6510223433) (lf 136905641238745) (lf 141838208024582)) (node (lf 3959644171) (lf 66526963769417) (lf 3391803) (lf 3959644171)) (node (lf 62125695639569) (lf 9298167940976811278492) (lf 3416479) (lf 62125695639569)) (node (lf 1540272) (lf 68727060930637) (lf 126456051843126) (lf 1540272))) (node (node (lf 3154255887) (lf 50033618231379) (lf 139104597410012) (lf 3154255887)) (node (lf 188431) (lf 136903761928345) (lf 3457359) (lf 188431)) (node (lf 7852204085) (lf 123709823844560) (lf 123154966773776) (lf 7852204085)) (node (lf 14362935495) (lf 1080995317913796782) (lf 123159664394326) (lf 14362935495))) (node (node (lf 3422773267) (lf 1744981) (lf 3293443) (lf 3422773267)) (node (lf 56628003266567) (lf 999919527894007962) (lf 3244381) (lf 56628003266567)) (node (lf 12416639129) (lf 66528037642343) (lf 131951596797976) (lf 12416639129)) (node (lf 6107537483) (lf 1085497268139327664) (lf 131956428636256) (lf 6107537483))) (node (node (lf 5838921751) (lf 1540279456911474758) (lf 3326245) (lf 5838921751)) (node (lf 4094042157) (lf 123709890977949) (lf 3539307) (lf 4094042157)) (node (lf 68723570860085) (lf 59930565173291) (lf 1490998) (lf 68723570860085)) (node (lf 14832738507) (lf 68727597867061) (lf 136355683172466) (lf 14832738507)))) (node (node (node (lf 79187223900077411688054791) (lf 7583965201) (lf 136905573990584) (lf 79187223900077411688054791)) (node (lf 120409073885339) (lf 123709622509769) (lf 3522875) (lf 120409073885339)) (node (lf 16174686353) (lf 14967070935) (lf 3383707) (lf 16174686353)) (node (lf 1679561) (lf 132507057873101) (lf 136351656640566) (lf 1679561))) (node (node (lf 122891) (lf 50033618214931) (lf 3129472) (lf 122891)) (node (lf 237585) (lf 50033349713947) (lf 3342675) (lf 237585)) (node (lf 1396146674501730326) (lf 194621209395299) (lf 136349106503696) (lf 1396146674501730326)) (node (lf 7047028807) (lf 13577380161132188991536) (lf 133055269191766) (lf 7047028807))) (node (node (lf 14228324501) (lf 6241853525) (lf 3482023) (lf 14228324501)) (node (lf 3825541159) (lf 53332555816989) (lf 3514795) (lf 3825541159)) (node (lf 1531963) (lf 66528037642313) (lf 100066027552796) (lf 1531963)) (node (lf 7181262859) (lf 1666395641519816754) (lf 128658296356966) (lf 7181262859))) (node (node (lf 14362787991) (lf 122610110882003) (lf 3408175) (lf 14362787991)) (node (lf 25841409253391) (lf 121510733389981) (lf 3482023) (lf 25841409253391)) (node (lf 68723570745373) (lf 1630361895557480490) (lf 1835104) (lf 68723570745373)) (node (lf 14027432077) (lf 139104664576213) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 13423018121) (lf 123709085556881) (lf 14020102025498824900700) (lf 13423018121)) (node (lf 121506572181645) (lf 119311441666201) (lf 3547567) (lf 121506572181645)) (node (lf 63225878454323) (lf 6510321753) (lf 3506559) (lf 63225878454323)) (node (lf 1630279) (lf 138554371817676) (lf 123157785346106) (lf 1630279))) (node (node (lf 1179791) (lf 12470512451469814947858) (lf 8658067569) (lf 1179791)) (node (lf 794641) (lf 1558295504352788506) (lf 3490135) (lf 794641)) (node (lf 1499286) (lf 1612345848116068390) (lf 95667712540696) (lf 1499286)) (node (lf 15638012103) (lf 132507191877809) (lf 126458467762266) (lf 15638012103))) (node (node (lf 3691192343) (lf 16443416787) (lf 3522823) (lf 3691192343)) (node (lf 7046897705) (lf 68725718605853) (lf 3424615) (lf 7046897705)) (node (lf 1414163272303001626) (lf 136905372803303) (lf 123155772080156) (lf 1414163272303001626)) (node (lf 15705145547) (lf 1999091) (lf 138553901154406) (lf 15705145547))) (node (node (lf 972878684850667668) (lf 1777753) (lf 3522863) (lf 972878684850667668)) (node (lf 1360112928808026126) (lf 139103322218701) (lf 3309941) (lf 1360112928808026126)) (node (lf 16980091067) (lf 130857723322570) (lf 1982578) (lf 16980091067)) (node (lf 5033746447) (lf 2039929) (lf 5033746447) (lf 5033746447)))) (node (node (node (lf 5033517067) (lf 132505178546321) (lf 139104664527069) (lf 5033517067)) (node (lf 990895282651873420) (lf 136903762026649) (lf 3342661) (lf 990895282651873420)) (node (lf 63225878437907) (lf 1013431976714764496) (lf 1179664) (lf 63225878437907)) (node (lf 5839052807) (lf 16175194287) (lf 133053390143546) (lf 5839052807))) (node (node (lf 936828446616682632) (lf 133605361377491) (lf 8657969249) (lf 936828446616682632)) (node (lf 30239724216359) (lf 120410684874907) (lf 3440987) (lf 30239724216359)) (node (lf 31339772715033) (lf 15571148998) (lf 119856968712216) (lf 31339772715033)) (node (lf 15638143177) (lf 1085498367919587536) (lf 136354072559706) (lf 15638143177))) (node (node (lf 3691175955) (lf 14832803989) (lf 3522847) (lf 3691175955)) (node (lf 32438747488267) (lf 105180088500219139439820828) (lf 3309929) (lf 32438747488267)) (node (lf 12617998490) (lf 131957033582792) (lf 133051376877596) (lf 12617998490)) (node (lf 7315497035) (lf 66528306159701) (lf 138554169589866) (lf 7315497035))) (node (node (lf 6107144219) (lf 53332287348761) (lf 3473719) (lf 6107144219)) (node (lf 1450033) (lf 139103053652125) (lf 3187075) (lf 1450033)) (node (lf 12685090993) (lf 68727060930667) (lf 102266795671606) (lf 12685090993)) (node (lf 183623408467982) (lf 13872528070710125199448) (lf 183623408467982) (lf 183623408467982))))) (node (node (node (node (lf 2617368583) (lf 7583965257) (lf 136905641107641) (lf 2617368583)) (node (lf 6107127819) (lf 66526963769369) (lf 3440955) (lf 6107127819)) (node (lf 11216124826914660876304) (lf 9298154428528259072156) (lf 3473789) (lf 11216124826914660876304)) (node (lf 1507504) (lf 68727060930605) (lf 128655075131446) (lf 1507504))) (node (node (lf 139279) (lf 63227757764691) (lf 139104597409980) (lf 139279)) (node (lf 1812127759) (lf 9150562459341049888920) (lf 3490127) (lf 1812127759)) (node (lf 7852236853) (lf 63229100089443) (lf 126453501706256) (lf 7852236853)) (node (lf 15436677319) (lf 1974385) (lf 126458199326806) (lf 15436677319))) (node (node (lf 5570256915) (lf 5973385299) (lf 3326211) (lf 5570256915)) (node (lf 56628540137479) (lf 1810525) (lf 3318163) (lf 56628540137479)) (node (lf 16711622839) (lf 62129454243913) (lf 136349643374616) (lf 16711622839)) (node (lf 7181279307) (lf 1990771) (lf 133055940280416) (lf 7181279307))) (node (node (lf 118209782161559) (lf 1540279456911474710) (lf 3309863) (lf 118209782161559)) (node (lf 7315267629) (lf 139103053766869) (lf 3244397) (lf 7315267629)) (node (lf 68723570860077) (lf 1630362445917470794) (lf 1523770) (lf 68723570860077)) (node (lf 15906480331) (lf 13724918087124272185396) (lf 138554706460786) (lf 15906480331)))) (node (node (node (lf 13745036271623) (lf 62128917192781) (lf 136904768684216) (lf 13745036271623)) (node (lf 14631010459) (lf 136904298930391) (lf 3309885) (lf 14631010459)) (node (lf 131953275027600) (lf 123160269373654) (lf 3408255) (lf 131953275027600)) (node (lf 1745097) (lf 139104127639757) (lf 138550679928886) (lf 1745097))) (node (node (lf 3154239495) (lf 63227757748243) (lf 1958111) (lf 3154239495)) (node (lf 794653) (lf 1558296054712647754) (lf 3408215) (lf 794653)) (node (lf 1396146124410372118) (lf 1892455) (lf 138548129792016) (lf 1396146124410372118)) (node (lf 5973352521) (lf 13577380161132188794928) (lf 136353804124246) (lf 5973352521))) (node (node (lf 14228357269) (lf 7852466261) (lf 3514795) (lf 14228357269)) (node (lf 7046766631) (lf 68725718605909) (lf 3162467) (lf 7046766631)) (node (lf 33539064422427) (lf 66528037642281) (lf 102265050841116) (lf 33539064422427)) (node (lf 58829979607051) (lf 1666395641519685682) (lf 131956831289446) (lf 58829979607051))) (node (node (lf 101715094462613) (lf 999917878962176198) (lf 3440943) (lf 101715094462613)) (node (lf 1360113478899417126) (lf 139103053766813) (lf 3539313) (lf 1360113478899417126)) (node (lf 11658617006051033448476) (lf 130857723322570) (lf 1884262) (lf 11658617006051033448476)) (node (lf 15906611405) (lf 136355885498580) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1812062219) (lf 132505178579089) (lf 14020102025498824900668) (lf 1812062219)) (node (lf 121508719730837) (lf 136903762043033) (lf 3178821) (lf 121508719730837)) (node (lf 32439284424723) (lf 6510321745) (lf 3539327) (lf 32439284424723)) (node (lf 5839069255) (lf 138554573168844) (lf 126456320278586) (lf 5839069255))) (node (node (lf 1425551) (lf 12470512453668838203410) (lf 8658067553) (lf 1425551)) (node (lf 1946361873) (lf 121510733439179) (lf 3539287) (lf 1946361873)) (node (lf 1515577) (lf 1612345298024710182) (lf 100065759117336) (lf 1515577)) (node (lf 14564335817) (lf 132507057856689) (lf 128657491050586) (lf 14564335817))) (node (node (lf 5838675991) (lf 14832836821) (lf 3244315) (lf 5838675991)) (node (lf 32438747504683) (lf 68725987057749) (lf 3457383) (lf 32438747504683)) (node (lf 1414163272302936090) (lf 132506789404873) (lf 126454307012636) (lf 1414163272302936090)) (node (lf 1679437) (lf 1990866) (lf 131957099724906) (lf 1679437))) (node (node (lf 972878684850651272) (lf 53332287348821) (lf 3178801) (lf 972878684850651272)) (node (lf 11812593806) (lf 123709890863261) (lf 3252619) (lf 11812593806)) (node (lf 139100906021021) (lf 15839617226) (lf 2031736) (lf 139100906021021)) (node (lf 183623811153990) (lf 66528306077785) (lf 183623811153990) (lf 183623811153990)))) (node (node (node (lf 112710479126669) (lf 132506252353681) (lf 139104664527037) (lf 112710479126669)) (node (lf 990895282651824268) (lf 136904298930377) (lf 3359055) (lf 990895282651824268)) (node (lf 3825639475) (lf 123709958095064) (lf 100065222246416) (lf 3825639475)) (node (lf 6912794631) (lf 16040943847) (lf 136351925076026) (lf 6912794631))) (node (node (lf 936845489248256136) (lf 119861130461395) (lf 3162371) (lf 936845489248256136)) (node (lf 56628003282983) (lf 999920078253867210) (lf 3473755) (lf 56628003282983)) (node (lf 66524279136297) (lf 130857454854342) (lf 123155503644696) (lf 66524279136297)) (node (lf 15638012041) (lf 1085498367919587504) (lf 138553095848026) (lf 15638012041))) (node (node (lf 5838659603) (lf 1761367) (lf 3178789) (lf 5838659603)) (node (lf 58827831894059) (lf 123709890978005) (lf 3342697) (lf 58827831894059)) (node (lf 12617998490) (lf 136355080093896) (lf 136349911810076) (lf 12617998490)) (node (lf 6241787981) (lf 66528306159669) (lf 133057014022256) (lf 6241787981))) (node (node (lf 50031738724379) (lf 66526426882121) (lf 3522871) (lf 50031738724379)) (node (lf 62125695688749) (lf 9298167940976811344076) (lf 3219847) (lf 62125695688749)) (node (lf 12617973936) (lf 62129722712109) (lf 117659958689846) (lf 12617973936)) (node (lf 1712209) (lf 13872528070710125199416) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 4764917767) (lf 7584096337) (lf 136905574121688) (lf 4764917767)) (node (lf 6107389979) (lf 123709622509781) (lf 3473723) (lf 6107389979)) (node (lf 11879702673) (lf 15101321435) (lf 3539325) (lf 11879702673)) (node (lf 12617973936) (lf 13429788191944845393964) (lf 131953610063926) (lf 12617973936))) (node (node (lf 3154255887) (lf 63228026200147) (lf 139104597278908) (lf 3154255887)) (node (lf 157231907782670) (lf 1794139) (lf 3539279) (lf 157231907782670)) (node (lf 1396146674501828646) (lf 194620672491619) (lf 128652524994576) (lf 1396146674501828646)) (node (lf 1646665) (lf 62129722695761) (lf 128657222615126) (lf 1646665))) (node (node (lf 5570453523) (lf 6241820755) (lf 3350935) (lf 5570453523)) (node (lf 10847144907794660253702) (lf 53332555817037) (lf 3375457) (lf 10847144907794660253702)) (node (lf 16711622809) (lf 66527500755017) (lf 138548666662936) (lf 16711622809)) (node (lf 7181393995) (lf 64329148424243) (lf 136354475212896) (lf 7181393995))) (node (node (lf 12215058583) (lf 1540279456911376406) (lf 3326251) (lf 12215058583)) (node (lf 1433647) (lf 121510733455517) (lf 3375473) (lf 1433647)) (node (lf 68723570860061) (lf 1630362445917470762) (lf 1753174) (lf 68723570860061)) (node (lf 14832771277) (lf 139104933028083) (lf 138555109113976) (lf 14832771277)))) (node (node (node (lf 110511187435657) (lf 62128917192777) (lf 2072701) (lf 110511187435657)) (node (lf 14631256219) (lf 123709622509721) (lf 3326269) (lf 14631256219)) (node (lf 32439284441139) (lf 1843297) (lf 3441023) (lf 32439284441139)) (node (lf 1745101) (lf 139104396091597) (lf 117660227125306) (lf 1745101))) (node (node (lf 122887) (lf 63228026183699) (lf 1949918) (lf 122887)) (node (lf 204817) (lf 1558296054712647706) (lf 3424599) (lf 204817)) (node (lf 1507511) (lf 1612345848116297798) (lf 85772107743256) (lf 1507511)) (node (lf 7047094345) (lf 13577380161131920359472) (lf 138552827412566) (lf 7047094345))) (node (node (lf 1237015) (lf 14564368595) (lf 3547567) (lf 1237015)) (node (lf 3825606697) (lf 68725718605901) (lf 3309923) (lf 3825606697)) (node (lf 32439015923739) (lf 13282160193960348811304) (lf 117658213859356) (lf 32439015923739)) (node (lf 129207314784459) (lf 1666395090623021106) (lf 133056342933606) (lf 129207314784459))) (node (node (lf 101715094446217) (lf 999917878962176150) (lf 3457327) (lf 101715094446217)) (node (lf 1360113478899417102) (lf 139103322218709) (lf 3391859) (lf 1360113478899417102)) (node (lf 11658900734476825231388) (lf 15973843179) (lf 1917034) (lf 11658900734476825231388)) (node (lf 14832738445) (lf 138554908754132) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 2885902347) (lf 132506252353737) (lf 14020102025498824769596) (lf 2885902347)) (node (lf 846763051944411276) (lf 136904298930389) (lf 3227973) (lf 846763051944411276)) (node (lf 63225878470707) (lf 12987084341976316444752) (lf 83572547584016) (lf 63225878470707)) (node (lf 56630687899719) (lf 16175194347) (lf 128655343566906) (lf 56630687899719))) (node (node (lf 114910844559497) (lf 133605092925651) (lf 8658034801) (lf 114910844559497)) (node (lf 6509797393) (lf 121510733439131) (lf 3359067) (lf 6509797393)) (node (lf 31339772813337) (lf 130857454854342) (lf 102264782405656) (lf 31339772813337)) (node (lf 15638077641) (lf 132507057660081) (lf 131956025983066) (lf 15638077641))) (node (node (lf 47830433718279) (lf 16443449557) (lf 3408159) (lf 47830433718279)) (node (lf 58827026571307) (lf 68725987057741) (lf 3539303) (lf 58827026571307)) (node (lf 1414162721943142426) (lf 136904835915977) (lf 128653330300956) (lf 1414162721943142426)) (node (lf 5436448843) (lf 2007157) (lf 133056611369066) (lf 5436448843))) (node (node (lf 1269787) (lf 66526426882133) (lf 3408183) (lf 1269787)) (node (lf 15973351599) (lf 139103322218653) (lf 3375481) (lf 15973351599)) (node (lf 16980091037) (lf 15973834954) (lf 2064508) (lf 16980091037)) (node (lf 183623811153934) (lf 66528306077753) (lf 183623811153934) (lf 183623811153934)))) (node (node (node (lf 1171471) (lf 1080978823225868432) (lf 139104664395965) (lf 1171471)) (node (lf 221207) (lf 123709622395033) (lf 3408207) (lf 221207)) (node (lf 4094074931) (lf 123709958095056) (lf 102264245534736) (lf 4094074931)) (node (lf 56630687883271) (lf 16040943791) (lf 138550948364346) (lf 56630687883271))) (node (node (lf 936845489248239752) (lf 133055269994707) (lf 3187075) (lf 936845489248239752)) (node (lf 30239724199943) (lf 999920078253867162) (lf 3490139) (lf 30239724199943)) (node (lf 66524279136281) (lf 15973802182) (lf 126454038577176) (lf 66524279136281)) (node (lf 8560262142083443769480) (lf 1085498367919390896) (lf 126458870415456) (lf 8560262142083443769480))) (node (node (lf 3691175943) (lf 48934106587207) (lf 3195173) (lf 3691175943)) (node (lf 58827026554891) (lf 123709890977997) (lf 3391851) (lf 58827026554891)) (node (lf 1532058) (lf 136355549880520) (lf 138548935098396) (lf 1532058)) (node (lf 7315628109) (lf 68727329415253) (lf 136355548954736) (lf 7315628109))) (node (node (lf 3959644179) (lf 66526426882073) (lf 3211577) (lf 3959644179)) (node (lf 62125695688745) (lf 8265136760400524181660) (lf 3375485) (lf 62125695688745)) (node (lf 12617973936) (lf 68726792478797) (lf 119858981978166) (lf 12617973936)) (node (lf 6510223437) (lf 13872528070710125068344) (lf 6510223437) (lf 6510223437))))) (node (node (node (node (lf 4765048839) (lf 6510223377) (lf 136905574121656) (lf 4765048839)) (node (lf 85232590957988797898440714) (lf 119311441764505) (lf 3506491) (lf 85232590957988797898440714)) (node (lf 16174686383) (lf 15101321431) (lf 3359103) (lf 16174686383)) (node (lf 178126521466952) (lf 139104396091627) (lf 133053121708086) (lf 178126521466952))) (node (node (lf 3154239499) (lf 63228026216531) (lf 139104060407996) (lf 3154239499)) (node (lf 237593) (lf 51133398278219) (lf 3162451) (lf 237593)) (node (lf 1396146674501828630) (lf 194621209362531) (lf 131951059927056) (lf 1396146674501828630)) (node (lf 5973286983) (lf 13577380161132188991568) (lf 131955757547606) (lf 5973286983))) (node (node (lf 117108525703317) (lf 7852433491) (lf 3449251) (lf 117108525703317)) (node (lf 3288670247) (lf 68725987057755) (lf 3490145) (lf 3288670247)) (node (lf 136351858475160) (lf 66527500754985) (lf 1277980) (lf 136351858475160)) (node (lf 6107521035) (lf 1666395641519816786) (lf 138553498501216) (lf 6107521035))) (node (node (lf 14362542231) (lf 1540278906820018198) (lf 3359023) (lf 14362542231)) (node (lf 26941189349415) (lf 139103053766861) (lf 3457393) (lf 26941189349415)) (node (lf 68723570810909) (lf 1630362445917274154) (lf 1785946) (lf 68723570810909)) (node (lf 15906513101) (lf 136905641320661) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13422952585) (lf 132506252353741) (lf 68727329366109) (lf 13422952585)) (node (lf 1286173) (lf 136903762043081) (lf 3350935) (lf 1286173)) (node (lf 63225610018867) (lf 53332555800657) (lf 3473791) (lf 63225610018867)) (node (lf 14228750536) (lf 131957302051020) (lf 119859250413626) (lf 14228750536))) (node (node (lf 385039) (lf 12470404365078758055954) (lf 8658067577) (lf 385039)) (node (lf 794649) (lf 1558296054712582170) (lf 3473751) (lf 794649)) (node (lf 12349530262) (lf 1612345848116297766) (lf 1245208) (lf 12349530262)) (node (lf 14027399367) (lf 132507192074449) (lf 123159932829786) (lf 14027399367))) (node (node (lf 47830433718291) (lf 14832804051) (lf 3383707) (lf 47830433718291)) (node (lf 7046832169) (lf 51133398229021) (lf 3342691) (lf 7046832169)) (node (lf 1414163272303001642) (lf 13282196226605859799080) (lf 119857237147676) (lf 1414163272303001642)) (node (lf 14631403723) (lf 16376553682) (lf 136354877866086) (lf 14631403723))) (node (node (lf 119309428007061) (lf 999917878962077846) (lf 3506479) (lf 119309428007061)) (node (lf 1360113478899384334) (lf 123709890928797) (lf 3424627) (lf 1360113478899384334)) (node (lf 12685107357) (lf 130857723322570) (lf 1966192) (lf 12685107357)) (node (lf 5436432399) (lf 138555110105300) (lf 5436432399) (lf 5436432399)))) (node (node (node (lf 5033385995) (lf 123709085524113) (lf 14020102025498287898684) (lf 5033385995)) (node (lf 990895282651873428) (lf 123709622493337) (lf 3293509) (lf 990895282651873428)) (node (lf 63225610002451) (lf 123709890961617) (lf 85771570872336) (lf 63225610002451)) (node (lf 6912925767) (lf 16175194343) (lf 131953878499386) (lf 6912925767))) (node (node (lf 792713258540826760) (lf 133605361361107) (lf 8658034785) (lf 792713258540826760)) (node (lf 160532187676712) (lf 122610245001371) (lf 3391835) (lf 160532187676712)) (node (lf 66524279136309) (lf 15973810407) (lf 117657945423896) (lf 66524279136309)) (node (lf 14027399305) (lf 132506789224625) (lf 133055537627226) (lf 14027399305))) (node (node (lf 47832447000599) (lf 16443482325) (lf 3490079) (lf 47832447000599)) (node (lf 58827831877675) (lf 68725987057693) (lf 3178857) (lf 58827831877675)) (node (lf 1540283) (lf 136905372803273) (lf 131951865233436) (lf 1540283)) (node (lf 6241755211) (lf 68727597867123) (lf 136355146301546) (lf 6241755211))) (node (node (lf 3959660571) (lf 66526963769431) (lf 3424567) (lf 3959660571)) (node (lf 130853696299150) (lf 139103053717661) (lf 3449251) (lf 130853696299150)) (node (lf 138551150198940) (lf 1941613) (lf 136351119769646) (lf 138551150198940)) (node (lf 183623811121166) (lf 66528305946681) (lf 183623811121166) (lf 183623811121166)))) (node (node (node (lf 25839664226311) (lf 1728595) (lf 139104127525053) (lf 25839664226311)) (node (lf 221199) (lf 136904298930329) (lf 3440975) (lf 221199)) (node (lf 4094107701) (lf 123709958062288) (lf 119856431841296) (lf 4094107701)) (node (lf 127008023060679) (lf 16040911023) (lf 119861129461846) (lf 127008023060679))) (node (node (lf 5570224147) (lf 133055538430163) (lf 3227907) (lf 5570224147)) (node (lf 56628540203047) (lf 999920078253801626) (lf 3539291) (lf 56628540203047)) (node (lf 11511025036863824265240) (lf 1908841) (lf 128653061865496) (lf 11511025036863824265240)) (node (lf 1663051) (lf 1085498367650955440) (lf 128657893703776) (lf 1663051))) (node (node (lf 5838659591) (lf 48934106587159) (lf 3309861) (lf 5838659591)) (node (lf 10994736874783114616842) (lf 139103322218715) (lf 3457387) (lf 10994736874783114616842)) (node (lf 1548349) (lf 1925227) (lf 1425454) (lf 1548349)) (node (lf 14027432139) (lf 68727597867093) (lf 138554572243056) (lf 14027432139))) (node (node (lf 6107127827) (lf 66526963769429) (lf 3359035) (lf 6107127827)) (node (lf 62125695688721) (lf 9298167940976811344028) (lf 3391869) (lf 62125695688721)) (node (lf 1540280) (lf 68726792478765) (lf 123157516910646) (lf 1540280)) (node (lf 7583965261) (lf 13872528070709319761976) (lf 7583965261) (lf 7583965261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ca2f3c23904d5 0x6cc0c745e9840a 0x17b604285908bd7 0x119a148c291031d) (w 0xd041fc44678a12 0x16c404285928bdf 0x113c28384288be3 0x17ce2848506889f)) (q (w 0x11fa2fac429098a 0x1124269447f8a12 0x13d22fbc33309a7 0x17e621485f38be6) (w 0x13922fdc1df0bd5 0x10a41d685070a12 0x116622684588a0f 0xe1424a84f309c5))) (q (q (w 0x2fc0754385830e 0x119e23384e489c7 0x17f62da82c90aad 0x112c2ffc5110851) (w 0x1134289460188ae 0x36c07646038852 0x3f41a583a88c0b 0x6bc0d9826e8c0f)) (q (w 0x18261c383b884df 0xc6c18e824d0bf5 0x182e18282bf057a 0x61c26084f30929) (w 0xa4c20542d985b2 0x130626484c6892b 0x4aa263c4e90941 0x85418f414d829a)))) (q (q (q (w 0x128e26484a28c1b 0x111c23b460f88de 0x12d628484b488ef 0x1202243c44b090d) (w 0x184e22a86118a02 0x13f2243c4870979 0x111424c4615896a 0x10a230bc461030e)) (q (w 0x180c23d450d8a1a 0xbc4176818e8c07 0xa1e14382908c33 0x12b2148c44908d9) (w 0x113427544ad89ee 0x13a428744eb875a 0x3bc236c42908da 0x187622684708c37))) (q (q (w 0x127a259c4b301de 0xb9c0c7461f895a 0x188e28084fe8c43 0x61a225c44b08ad) (w 0x111423044578926 0xf942044445816e 0x1896183842c88c3 0x126a313c3e507a1)) (q (w 0x1426262849b8a12 0x12ac314c501096d 0x17441a885de8957 0x18b626883308c57) (w 0x18b2317c3e50809 0x10bc2e24447888e 0x10e42e2462d8866 0x10dc2c44631886a))))) (q (q (q (q (w 0x50409646338afe 0x964049804a8c6b 0x24e1a083308097 0x18de2de84370b9d) (w 0x18e62c980770aa5 0x1772288c4c90a21 0x18ee31885c1086e 0x18f60d981b9077d)) (q (w 0x13ba224c44909cd 0x18fe24184ef89ee 0x16c2320c3770775 0x10ea321c57d017e) (w 0x422d864589f2 0x35406e8647816e 0x13b628084ec8c93 0x2325c0db01e1))) (q (q (w 0xf2a21dc43d0876 0x1404234443d87ae 0x166c06d85768c9b 0x113622684888aef) (w 0x13f2244c0bf0665 0xb5c208447f88fe 0x19461bb84128c9f 0x1882329c38706d9)) (q (w 0x9541f542e385c6 0x6f619f81bc8c43 0x54226fc4e909bd 0x36c1b34655822a) (w 0x196628084dc8caf 0xf54211465b88ea 0xed41c7465d86ee 0x19861bb84268cbf)))) (q (q (q (w 0x3b2331c44d029d 0x193426e446788ce 0x19361bb83b889bb 0x124c253c4f9094d) (w 0x199e1ea83fc8ccb 0xeaa334c379082d 0x13dc268466b86f2 0x13de16e818e89a3)) (q (w 0x63a336c35b0771 0xa240c7466f84aa 0xa6c0c74671850a 0x19d6127818e8ce7) (w 0x13da33bc3ed0809 0xd64202467985b6 0x19f626f83668cf7 0x19fe242829101d9))) (q (q (w 0x60a238c4eb08e1 0x191424944eb81f2 0x191a249c1870002 0xfba322c10d0226) (w 0x93c18d4681883a 0x8540c7426d84da 0xc7c0f2831a8d07 0x6240c682a30d0b)) (q (w 0x9541c784208d0f 0x17ec18d4689831e 0x185c05b468b863a 0xc740d9831a8c2f) (w 0x1a3e12a84208d1b 0xc02348c1b5063d 0xafa17fc2ff031a 0xf3a173c2e7039a)))))) (q (q (q (q (q (w 0xb7c212430184ae 0x1a561cd836c8d27 0xc7222ac50108a9 0x17cc1fe46978422) (w 0x1a661eb85f38852 0xaac34dc6290a15 0x10cc163869d8852 0x7040e384928d3f)) (q (w 0x6d40d7833a8d43 0x1a8e0e882ba8677 0xc52352c1eb0721 0x142610281f50a12) (w 0xefa353c37906c5 0x115425b46a986a2 0x12de215868a88ab 0x88611482210925))) (q (q (w 0x13a4287c50f0851 0xa7414b818e89d3 0x19ce14a86728d17 0xaba341c20f0d05) (w 0xee2355c1c500f2 0x2a429646a58d4a 0x4401e46ad8a2a 0x1abe16382ae8023)) (q (w 0x49a358c38b06d5 0x13a425046038c06 0xe9a359c1f90943 0x5d40bf46b5840a) (w 0x1ae628584288d6f 0x1af627f86bb8a02 0x144425846bf8826 0x1b0613285118852)))) (q (q (q (w 0x5bc0bf46c3832e 0x13fc280850a8d8b 0x140635e841089ff 0x1b0224cc499030d) (w 0x1324258450b80c2 0x10a427f84168963 0x1b1e0cb850a89ff 0x10a40aa844d0a25)) (q (w 0x68e0d1826a8d93 0x13fa23dc49108f5 0x4cc0c144ff82ca 0x1b36138831a8d97) (w 0x139a367c47b0255 0x13a61d384e789d2 0xc62368c28b0cf5 0x17e42f746d38516))) (q (q (w 0x1b560cb82608bdf 0x4f436bc5f907fd 0x1b6e1ca842c8db3 0xc8236ec3410659) (w 0xe6c21646df83f6 0x1b8e03081268dc3 0x1202372c35d0669 0x1aee0a984818d76)) (q (w 0x1012373c3510809 0x17d418a46e984a2 0x1bae1f284208beb 0x552376c28b0345) (w 0xb7415d46ef810a 0x7ec18e46f1839a 0x1bd604282ae8de7 0x61a37bc1430259))))) (q (q (q (q (w 0x38c1c24497892e 0x61e332818681c7 0x12f21c2c2990811 0xe5433644bd8992) (w 0x199614281a28993 0xdb2240c48102a1 0x1a6c15646f98856 0x1bee03d869b8852)) (q (w 0x7ca0acc16f02b1 0x65c2f446fd832e 0x1c06182842c8dff 0x1b4a340c2570d01) (w 0x10d430346d3860e 0x142621c85088c0f 0x2220c4410001 0x10fc00044438886))) (q (q (w 0x2622880088003 0x2da21fc45b016d 0x117c05b445188ba 0x10a62898428816f) (w 0x132a004c4910011 0x13ec228445b89f2 0x6279800088a3 0x125a220c4c30881)) (q (w 0x123c232445d8986 0x1196247848c88bf 0x197a221c48f0885 0x5c40ab448d83ce) (w 0x12460bc812c891f 0x125e13d827508b9 0xac413380a303f1 0x143c31484ad098e)))) (q (q (q (w 0x1bf2261c6b90a1a 0x132e28784c7038a 0xac224ec6290939 0x12f4279c085038a) (w 0x18a435c44f98bfe 0x144e0e2869c89f7 0x185a32fc1eb0779 0x105234ec345068e)) (q (w 0x139c1d546fd8d7a 0x13e610f84f889cf 0xf4a180c24f0601 0x10b2128c3d104a2) (w 0xe441dc4703872e 0x1c1e27d82ae8e0b 0x1ec20b8615055d 0x1b9a384c16505a2))) (q (q (w 0xb44355470b87ce 0x1c3e10f83ce8e1b 0x1c461268255079d 0x1c4e1938443099d) (w 0x1a5a38ac4a103e9 0x4f42f9471785e6 0x1c6e0b884268e33 0xaea273c37909cd)) (q (w 0x8b4350471d83be 0x1bb618386ec845b 0xdb238fc0f90d95 0x89c34d47218726) (w 0x1c96183831a8e47 0x3e4393c13302f9 0x1cae25882628e53 0x664396c1930d41))))))) (q (q (q (q (q (q (w 0x136622e84d88e5f 0x185a26dc44309b5 0x60a398c3830702 0x57c0bf47338216) (w 0x1cde1bc83a68e6b 0x1ce603c82d10559 0x5fa39dc4ef0971 0x3e40c0473d8282)) (q (w 0x1d0639a84148e7f 0xdaa1f5c3eb0841 0x5d4213474383c2 0xfa411a83ce8e8b) (w 0x61e0c382308e8f 0xd32118c2050be9 0xd362f983f901a2 0xbde17b82f9031d))) (q (q (w 0x94c3474749884e 0x14023a5c3eb0d1f 0x3341fd474d87ae 0x9aa066c34b075a) (w 0xd4c19a474f847e 0x6023a8c19f072e 0x6d41dd47538212 0x4cc39a4755877a)) (q (w 0x76c0eb81f28eaf 0xf1c022822e83b7 0x133419247598792 0x1d7608481828eb7) (w 0x9aa304c3950c11 0xe54329475f833e 0x1d8e0df81f48ec3 0x6c619e81b1066d)))) (q (q (q (w 0x18260d981b90c11 0xc140c6823d0de1 0x1d9e341831c8ecb 0xf4211ec23d0575) (w 0x87c1e9476987aa 0x1a823b6c5130ed7 0x57c0ab476f80be 0x5fc02580728ee3)) (q (w 0x1ce1c083a68097 0xa1418d477383fe 0x1d3a3bac3070ece 0x1c123bbc18b035e) (w 0x1c160c4839706a6 0x19023bcc38d07d5 0xb940c7464181f2 0x7ac1c942e585d2))) (q (q (w 0xf5420342e986d6 0xe4e0a2804a86d7 0x99a3bdc21f0575 0x63a115c22b00b6) (w 0x60a14cc2a10532 0x95c33b477d828a 0x1b9e1a886e70eff 0x17ae12981e50bd5)) (q (w 0x102a3c0c14502fd 0xd4419b4783828a 0x118a3c3c3970f0b 0x73435844638882) (w 0x1e260da86768d63 0x13bc1e3478b8316 0x17ec18e43c78a1a 0xcfc19a478d847a))))) (q (q (q (q (w 0x8b6112822c866b 0x144628882270da9 0x1cda3c7c4ef0a19 0x3e40c24737840a) (w 0x1e4611c83d2830b 0xc7a3c9c23b079d 0x1a442024795835e 0x1e5e1c4818e8d23)) (q (w 0x292172c2e5057d 0xe2c1f54799810a 0xf5c20a43eb831e 0x1e760c582fc8f37) (w 0xf8e22e84f107c5 0xf8a278c0850e0d 0x105c20881230496 0x1824347818e8497))) (q (q (w 0x115405243e3870e 0x18260f0867488ab 0xfe233ac42b0f09 0x6343bc468f89ea) (w 0x1de611382628e0f 0x54a3cfc22704c1 0xb7411e47a1890e 0xfaa3d1c6730516)) (q (w 0xa6c30c43eb8c32 0xee23d2c31f063a 0xc723d3c18f03d6 0x95c1f647a985be) (w 0x9541f647ab8812 0x8141d643ed880e 0xf841ef87308f5b 0x1ec603d82ac8f5f)))) (q (q (q (w 0xaba3d9c165082d 0xd2c39847b5838a 0x20422147b78692 0xbbc0c747b980fa) (w 0x2240ad47bb85e6 0x1ef608380f482b7 0xda227bc25309ed 0x78c0e747bf838a)) (q (w 0x423e0c37506da 0x63a008c03d0376 0xe6c38883370372 0x10602086488377) (w 0x1012388c2e30579 0xd6433b477f8efe 0x11c623880ee8cef 0x119e33580db08cd))) (q (q (w 0x16fa3e1c37f0825 0xd9a3e2c59101b6 0x2ec32344dd89ba 0x3fc28e40bb8182) (w 0x1f2608a83ca8f8f 0xc923e5c1150249 0x8dc38847cd817e 0x5840a747cf831e)) (q (w 0x18f43cb47d1821a 0xdb40f183748fa7 0x170405585568fab 0x1f660cb81f68faf) (w 0x3c23edc2090759 0x2fc30d47dd88da 0x6e60dc83588c37 0x14e23efc06104c5)))))) (q (q (q (q (q (w 0x2bc2a247e1815e 0x165c03b85568fc7 0x1f9e10281f48fcb 0x1c8235ac4390d69) (w 0x111c24f47218faa 0x10a2223c1970dfe 0x12740fa449f8cc6 0xf4412883ee893b)) (q (w 0x198e1cc80f487df 0xeec1df81e70721 0x6860d881a08723 0x8ea37fc1910679) (w 0xe7421647e9849e 0xb1c164855c8fd7 0x16e414185388fdb 0xefe34183be8fdf))) (q (q (w 0x1fc622284cf064d 0x7d20f9c1c503e5 0x7a404d47f3838a 0x1f0204dc2f3063a) (w 0x78c33841e9873a 0x153c16b85ba8feb 0x1a1418147f78fda 0xf9421147f98636)) (q (w 0x71c0e082208ff7 0x1ffe0f5838e8ffb 0xc0a387c3d50e1d 0x1092400c1890316) (w 0x1b32401c4230ffe 0x85c0c746cd8586 0xb8c17e48058422 0x95c17b81e50c32)))) (q (q (q (w 0x62c341870485c7 0x108c17184268e0b 0x108e0e2871485c7 0xd6a38ac3050d45) (w 0xd6e1de83c1072e 0x1ed2403c6830631 0x63a404c6b90c52 0xde427442198432)) (q (w 0x36c1b244e98862 0x203630780ee9017 0x18b42e384370bc9 0xc8c2fb850e901f) (w 0xcc60cb83308bef 0x20460c5818d0439 0x1832409c4e5074d 0x1f4a40ac1890d16))) (q (q (w 0x102c1c8840704aa 0x1f4e1cf842c8723 0xeaa40bc1450d89 0x8c427282c30cc2) (w 0x292330c205089e 0xb843054819805e 0x2076338831e9037 0x207e34188050215)) (q (w 0x15822f3c3090bcd 0x10c433548218282 0x1e6e217879a8cd7 0x1dda334c4310cd1) (w 0x10e439b47778366 0x17be21a85ee8e6f 0x8c234cc42f0d31 0x10d406642318872))))) (q (q (q (q (w 0x1e8e14a87a2819b 0x1dca378c3050de1 0xc143d147738862 0x119e21884668f47) (w 0x1572330c4390cc1 0xcba411c5c70156 0x133c19448258646 0x20a60cb85d0904f)) (q (w 0xd7619b81b106b9 0x4fa415c1bf0fcd 0x15ca09fc45108fa 0x68419e44518286) (w 0x16a41eb85ac8343 0x20b618282be88fb 0x19c2031c063025d 0xf5c2b8412f85e6))) (q (q (w 0x16e2417c5730aea 0x742418c55b05a2 0x95c33b41d183be 0x20ce1a083fa8cef) (w 0xf3a41ac39d01e9 0x12c413348378472 0x20ee13e87789073 0x102e0da81b30815)) (q (w 0x1e6a41ec27d0bdd 0x105235ec42f0d7a 0x13f441fc2ad0e1e 0x21062ff844f097a) (w 0x1942421c1fb03ed 0x9ec1fc484589fa 0x211e21787310f6e 0xf2a424c115024d)))) (q (q (q (w 0x50c1f7478f8f1e 0x213603b854e9097 0x137606d84dd0c09 0x3c419981f106d1) (w 0x121414884d309be 0xc8c05f80db029e 0xe542af856b0ada 0x213e08a8399072e)) (q (w 0xcbc1e4833f06d5 0xc8c05f84d309de 0x53c2b584850906 0xdae08a80db0f0a) (w 0xdac428c7bd0abd 0x57c42786530ada 0x189c2b881710ac6 0x4b42b0436b82fe))) (q (q (w 0x1dc2aa436b86d6 0x101e1f284068ca7 0x2132427c1c50b5d 0x196c092484d810a) (w 0x45419180bf1016 0x214e1cb83368cb7 0xd3c0ec824709b1 0xf341e481a9019e)) (q (w 0x3ac197833306d2 0xa4419180db0cb6 0x13b423c84df09a6 0x2fc08a812508ea) (w 0x33c3b0856c819f 0x189c2b8848f0ac6 0x4cc1f883a30ad6 0x1e1c1b581430ac2)))))))) (q (q (q (q (q (q (q (w 0xdae083866283b3 0x7660ec84758abe 0x136603080510a6d 0x196e2bc80db0b05) (w 0x2d62a380b50a31 0x136429980530af5 0x2fc028853c89b3 0x2b4057852090ab)) (q (w 0x215e05f87ca8a43 0x7d233fc67f02a5 0xd9a307c0ed0c1e 0x181242cc377037e) (w 0x2176148885b805e 0x217e2c480bf0b9d 0x179e0d781b30bcd 0x7e2430c4310a1d))) (q (q (w 0x4a2431c197005e 0x48405b486580c2 0xbc3cc48678192 0x9e01384408f33) (w 0x21a618480610b41 0x17223e4c2270f91 0x3bc3028583017e 0x21b61bc880a90d7)) (q (w 0x139a437c1050301 0xaba438c4310412 0xb4c22e47a18f42 0x1ce105807290e7) (w 0x113c27282050cd5 0xb5416984988417 0x21ce16a88728cd7 0x1fc61eb83e10fe1)))) (q (q (q (w 0x111243ac3490931 0x126443bc13b026e 0x21ee040843a90f3 0x201243ec29f0811) (w 0xc7c43fc31b05de 0x220e38b868b1103 0x22161e982510475 0x20fa443c1070301)) (q (w 0x10b241fc6230c52 0x184c05248898732 0x10ea445c1530c27 0x19741d4443b80ba) (w 0xa5418d465d87f6 0xa5c402488d8ece 0x1092447c31b063a 0x454240489187ca))) (q (q (w 0x18f40f5818e8903 0x4ec323463d877a 0x1b22449c05900ba 0x4aa44ac07d0226) (w 0x225e07880a38146 0x225c05e80b90c8d 0x1b240a7808102c6 0x11ec30e87d1112a)) (q (w 0x21ea3e8c429089a 0x184c0aa487b80fa 0x10ee02c843a8c27 0x105244ac2810629) (w 0x36c24f4899858e 0x1b3e3678428893f 0x19ca44dc0fd0f5d 0x227618e831f05e6))))) (q (q (q (q (w 0x2dc19283db0791 0x3e407743db899a 0x20ae4158374913f 0x1eb2013c02b004d) (w 0x9c266402b8872 0x1ffc44847ad864e 0xbc07847fb8ff6 0x18f6129863c8fff)) (q (w 0xc6a300c6010149 0x51443e48918c32 0xb1c042883e90fb 0x22860e287a0907f) (w 0x862451c1c50de9 0x36c0a742138426 0x229619183cc8433 0x6e623081b9080d))) (q (q (w 0xda2453c3410a0d 0x17ba454c6b90cb2 0xc72366c6bd0d9a 0x71432b48ab85c2) (w 0x22b6339831a8caf 0x1862457c31d0422 0x22c63d288af042e 0x22ce17786831139)) (q (w 0xeea33fc0db0cfd 0x114c04343918722 0x65c24440018002 0xa6614c8408810f) (w 0x157a1ddc2270e71 0x10c42e04453805e 0x1bf616386fc8913 0x4ac23c82910ffd)))) (q (q (q (w 0x2fc0cb85f6916b 0x22e601781f6916f 0x1f62045c08b02b9 0x1f22406c0bf101a) (w 0x1aea31fc6550c7e 0x52c07648bb81b6 0x22fe03f8492917b 0x1e1621587850ad5)) (q (w 0x175a460c1150ae1 0x1bfc0fc48c38aee 0x68237fc42b109e 0x10ac3e048c58856) (w 0x231e0cb86dc8f83 0xab244ac2011129 0xcc2116c2af045a 0x36c3df4331817e))) (q (q (w 0x106c1c582989193 0x2fc06d87fe8533 0x2336214861d1197 0xd3a19ec42b0679) (w 0x80406080cb09b6 0x8ac2fb832d0392 0xc8c0cb88630fb2 0x12b428784d3098e)) (q (w 0x88c24940cb8a1a 0x7240e182010182 0x1f6411585f704c2 0x131c0cb827710c6) (w 0x30628684ad0a1e 0x1aaa100c0db0ddd 0x274156422b8592 0xac21a7c2270ef2)))))) (q (q (q (q (q (w 0x10420e5c0830396 0x1ec0a944db8c2a 0x158c2b6854701b6 0x15b446082008c2b) (w 0x802377c5610ac6 0x15842b68863822a 0x232c2ea48c18ac6 0x16662cc85870b9a)) (q (w 0x187435c86111182 0x5c40bf48c18852 0x23062af88c11197 0x158c467c02f10d5) (w 0x234e0c188d181f2 0x21ac46ac0ab0a95 0x60c0ba80f9005e 0x157c214861d02fe))) (q (q (w 0xc242d048d79196 0x170c2de85af116e 0x230446b85bf0afe 0x113410048c18abe) (w 0xc8c0e2836909c2 0x235e08a80db09c3 0x22d246cc4390b0a 0x236e184856500c2)) (q (w 0x36c08a88d90b6a 0x10e42c280bf0b2e 0x176c2e585d31196 0x138246cc43903b2) (w 0x16e2270c633022a 0x15dc08a84e111b6 0x232c21b86330b36 0x18dc42f85d70bc2)))) (q (q (q (w 0x23042af843711b2 0x16bc43488b489c3 0x22d6465859090d3 0x45443488d70afd) (w 0x22d42bf80bf01b6 0x13842df85c30b7a 0x215c2e444e18abe 0xda2434c5950b06)) (q (w 0x141a381c50c92 0xcbc08b810f0b36 0x17dc09287cb0252 0x14342688477017e) (w 0x1619186b90cb2 0xc8c00288c90af1 0x1602002c6b90cb2 0x21a4002859310c6))) (q (q (w 0x184428684770b32 0x16214861d0d72 0x184092c3090ac9 0x1f2c094858f10c7) (w 0x3042b248b5817e 0x15f42c4802f0612 0x1842b240c1916a 0x16c44318848916b)) (q (w 0x21a406085930b02 0x11dc30e80050b32 0x215a002c50d0852 0x170c2de859108ee) (w 0x16002850d0afe 0x175c2f080cf0b35 0x30421b85688183 0x1431986310c6e))))) (q (q (q (q (w 0x13840998145091e 0xbc30d40c18abe 0x13860c180f9019f 0x45418488b50255) (w 0x1592318c5950b66 0x15f401783090196 0xc8c4368369038a 0x15e42c1858b01b6)) (q (w 0xfc435c865909c2 0x32e214861d0b32 0x173408a8735093d 0x13862c985810b92) (w 0xf5c31887350df9 0x143423b85d70bb2 0xda415483cc8b93 0x13bc06d81150d92))) (q (q (w 0xf3635c86590a1a 0x8b41b480410791 0x71409b83f5058e 0xf342cd859d0336) (w 0x1ae432c862909de 0xcbc06885f70352 0x2fc28684d10646 0x3c405186c88083)) (q (w 0x143423b80db022a 0x492051c4290c3a 0x104051858f116e 0x1ffa020c0bf0b92) (w 0x72408d81190176 0xd941b483c906fe 0x162c06d832307ae 0x1042bc85830b12)))) (q (q (q (w 0x1ae432c850d09de 0x142cc84290c3a 0x10a430e84e10196 0x28e05585548083) (w 0x28a05dc3ed0f05 0x143426880bf104a 0xc24386857c8197 0xc8c19681970af6)) (q (w 0x32c2c1858b0a92 0x1ae4314850d09a2 0x32c05585528197 0xc2438685b68197) (w 0x134431483310b52 0x178c2ac850d0d72 0x32c2c385cd0baa 0x157c40b80bb067e))) (q (q (w 0xdf4115855c8233 0x89406e84430932 0xabc1b483630086 0x18a40cd81c50a26) (w 0x1fb419186b90cb2 0x2fc2fb86c501bb 0x169c320861a8393 0x16b41a0802f0c9e)) (q (w 0x10ac2d5854d08fa 0x45c324422d867e 0xbc1e4816701e2 0x1fdc1a383d7082a) (w 0xc242dc85bb0a9e 0x13f445b819b045a 0x187428684ef089e 0x2fc2fb83230852))))))) (q (q (q (q (q (q (w 0x17dc0d481c902cf 0x10520cdc6c5017e 0x15241eb82d70ee2 0x4640cd85890b16) (w 0x28c22784fd0196 0x157c06080410d8a 0xf5c16b87408197 0x32c2e785d10aa6)) (q (w 0x1b1408c844f09fa 0x32e2af80c10082 0x18a4362870d0ab1 0x9dc363419b8d72) (w 0x66c2db83090b52 0x17842e685d50bc6 0x10408c80cb0b0e 0x55a020c0c10abe))) (q (q (w 0x6a406e40cb82de 0x134405f832f0bee 0x32c0b383230a1a 0x143426880bf065e) (w 0x514002856d0646 0x157c06080410266 0x172a06ec0411042 0x1f9c28081fb0c9a)) (q (w 0xbc0e282c70846 0xcfc2d183090b62 0xf5c34c83fb04ee 0x15b406e85cf0ba2) (w 0x113c28784f5098e 0x4cc0a280c10856 0x16a206ec55f0082 0x1ed42db830900c2)))) (q (q (q (w 0x156416b815d00ea 0x11dc31481290196 0x178c05f850d0d72 0x3742c385cd0baa) (w 0x1040998145000a 0x1542002c0c10abe 0xf3438685910196 0x1ae418486290b5e)) (q (w 0x171c45b83230b42 0x16fc2bf85c30b7a 0x16060855f000a 0x1062c588d70b39) (w 0x45402088db0b75 0x162c05f859d01b6 0x10440b88228083 0x10cc2e885e30bb2))) (q (q (w 0x227c0c14041901e 0xcbc26a861d005e 0x2fc19180bb067e 0x16fc2bf85c30b7a) (w 0x1440781450082 0x1bba002c55f0182 0x64419e40418c22 0x157c0e2802f03f2)) (q (w 0x142b6850f098e 0x30618481a08177 0x181206ec42b0b66 0x57c08cc02f0e7e) (w 0x36c08a814f02cf 0x187435c86110abe 0x2ec06e85630852 0x3042be40dd800a))))) (q (q (q (q (w 0x2ec002842b01ba 0x2314184808a8177 0x2ee00280bb0196 0x10635c80410abd) (w 0x10ac02080c10b6d 0x1562020c0bb000a 0x2ec02080cb0156 0x7642eb40418ad2)) (q (w 0x1e8205dc5d90ba6 0x17f42cb807b01b6 0x1e8206ec2a50aae 0x156c2bb807b0592) (w 0x157c06e81d90b36 0x3e442d859a81bb 0x5fc0c08291028a 0x2ec3778175090a))) (q (q (w 0x66e21c84370866 0x45425f844d02a9 0x156c2bb80850456 0x57c3c085890b36) (w 0x157c0e2819b01ba 0x10e421b84330176 0x51424a40dd8082 0xc2c06e880f0c56)) (q (w 0x10cc002832b054a 0x184a06ec0410872 0x159403086b70fca 0xc2401780db022a) (w 0x7642c285b50b2e 0x3042dc419b828a 0x2ec2af842b0336 0x37421c84370866)))) (q (q (q (w 0x177a06ec0050082 0x10cc21c880f0cea 0x176c0ec85e08337 0x10e421b819b01ba) (w 0x1bfa06ec041000a 0xbc1008485098e 0x3042d741a9854a 0x170c08a842b0352)) (q (w 0x10c433a85c08183 0x16420d4c5c7101e 0x3742df857f0182 0x66a060c0050abe) (w 0x140608041091e 0x37424781a881bb 0x1600280410182 0x118420382a106b1))) (q (q (w 0x1852020c14503b2 0x9dc2f940c182be 0x5d4468818081bb 0x60408480b48337) (w 0x18740cd80c18182 0x6a635c84290c22 0x153a0cdc46d0335 0x21942c441c98156)) (q (w 0x143423b80dd10be 0x159418481c881bb 0x4cc1e883d501ba 0x66c214861d11a6) (w 0x166a06ec1a90082 0x233c2c985971066 0x60409983d501f2 0x13d40ba86b707a2)))))) (q (q (q (q (q (w 0x157c214861d089e 0x1f9c2ab419b8082 0x18a40e2802f0456 0x6a628784c70d72) (w 0x9dc099866707a1 0x3c407c885f0306 0x235406d802f10d6 0x187422784f50abe)) (q (w 0x72418485650852 0x1040cd80a30352 0x3762af800501ba 0x3740cdc4370ae5) (w 0x1d22020c0050082 0x60419b83530766 0x72206ec42b02ea 0x184446283090182))) (q (q (w 0x10406e855f0d72 0x72418488c48183 0x5d42af80a30352 0xd7206ec0c10082) (w 0x10ac06e817f028a 0xd72020c0c10082 0x7642b940c18856 0x374313863a81bb)) (q (w 0x123c0028041086e 0x158406787848083 0x33e3be80f90abe 0x14067804107dd) (w 0x3762198574819f 0x15ba067c041019e 0x6a62b685750416 0x6a2105c0b10a39)))) (q (q (q (w 0x104067877d01f2 0x10e421985de8353 0x6a41f780048457 0x1602080cf0456) (w 0x1062cb80db0ba5 0x15a2067c1250115 0x165a002c635000a 0xe1c37c41258f8e)) (q (w 0x186c429856a8353 0x1be4219822d8766 0x3e42af85610aea 0x6a40c1855f005e) (w 0x15c2150c569000a 0x18ec1e880770902 0x1be414c841b0a8e 0x1adc0af85610ac6))) (q (q (w 0xa66150800502fe 0xa84002842b0e41 0x113c42242998532 0xfbc2ba86f9105e) (w 0x203c0c0815f028a 0x1414c81a9028a 0x1584116836c8593 0x10ac01782c901f2)) (q (w 0x5140d4880f0abe 0x15920d4c0050532 0x2fc1a08309088e 0x15ac2b787c1037e) (w 0x15cc2b480c106ea 0x157c0a2842b0ac2 0x30600282990352 0x22c1ba82b702b9))))) (q (q (q (q (w 0x10ac084818102de 0x8b60b781808353 0x8b414cc0b50ad1 0x56c3e042b78352) (w 0xa840bc8569016a 0x30400281a9056e 0x10ac24787208353 0x18d40d480c1000a)) (q (w 0x306057852e800b 0x6a605780ab0a59 0x15ba150c1970b95 0x2bc28a42b78212) (w 0x1a642b842c98162 0x26412c804885af 0x2142dd4095812a 0xb5c2b940998b3a))) (q (q (w 0x36c2ec42598aea 0xd0436b42d78b3a 0x113c20788128617 0x8141a085ef0462) (w 0xcde05885188663 0x1e62a580790b1d 0x14ba19ec0851141 0xd4e057812d0282)) (q (w 0x1402031c14100c5 0x1c0c2a0435986f2 0xdf6362854686c7 0x17ba1d9c6690b69) (w 0x195c2aa43cd87ae 0xc2c2b743ed8a9e 0xdd21fac56b0ae6 0x10c403944078736)))) (q (q (q (w 0x108e21b889480e7 0x1e2a223c4331131 0x10c427341b38366 0x11b6219883e88c3) (w 0x1474012820703e9 0x11f61bc85be840f 0xdca24ac4c70fb1 0x1ec2ae44e1839e)) (q (w 0x166c11386fa89cf 0x17ca2acc5b91062 0x20bc2b9856504fa 0x15642f245778a5e) (w 0x2b42a145598ab6 0x14c41d457b8a52 0x15c429785730aca 0x160e28684ad0ace))) (q (q (w 0x161e28f80ad0a71 0x151a28bc0ad0a2d 0x5bc2ccc52f014e 0x168e0a087328b43) (w 0xeec2b245a781ca 0xdf42b385710aea 0x160c0a086b90c52 0x15de09985768777)) (q (w 0x223a2d3c5a70b05 0x1ec22d4c6bd0586 0x16742ae888f0586 0x16ea2d5c2270b52) (w 0x220c0af85ab0b52 0x15622d5c6b90c52 0x169c2b285ab1106 0x160c0a0817f0ad2))))))))) (q (q (q (q (q (q (q (q (w 0xeee2b883530776 0x6022acc3530ad1 0x29c2ab410b8216 0x14bc13e85648b07) (w 0x169e0bf813304b2 0x15d22d0c5730b42 0x57c39985730b52 0x16842b8814102fe)) (q (w 0x56a2d4c0e50ab2 0xd2416c415b82de 0x9040bb856f011e 0x1a3413882a307f2) (w 0x104c16181dd0636 0x13f427a83d70d7a 0x7762ba815f089e 0x169a151c5770305))) (q (q (w 0xeec152835303ba 0x15c42b985a90ab2 0x2014345831e83bb 0xb6644782db05ba) (w 0xeec07285590b46 0x29c28b41dd83ba 0xdb42b642db8d5a 0xec41da802f0c0a)) (q (w 0x158c07c82e1063a 0x159c41d8570876b 0x15942978053076a 0x15ec0ee810905b6) (w 0x12b41a985690212 0x168428782910a1a 0x8f2029c2a303ba 0x7ec01782970ec6)))) (q (q (q (w 0x131c18e831b0ace 0x1af428782c305a2 0x151c2b885750ae6 0x1d9a151c15f0d8a) (w 0x5da168c31b052e 0x5fc1a985690546 0x15b21ddc0530282 0xd840df83b106de)) (q (w 0xf1c35d82b1063a 0x89c04282c306ee 0x20bc2b386bd0826 0xed42b885630aea) (w 0x13f40af83bb0aca 0xa4435c8629089e 0xd4c2b482a30a1e 0x14c0a0817f0306))) (q (q (w 0x14e37b857303ba 0x9943bc81970b61 0x107c37983aa83bb 0x1d2c18d42a386ee) (w 0xd821b7c2df06c3 0x159c11387b10586 0x139431482a306de 0x15bc2a3844f0d72)) (q (w 0x15642b285630ae2 0x60c0b8817501f2 0x151a151c05302fe 0xf54053842505ea) (w 0x1594297827d0be6 0x188421243618ae6 0xd842b443b58636 0xa8c1a981330282))))) (q (q (q (q (w 0x64249436180a6 0x13c02a86bb059e 0x20ec03d87b10562 0x18a428684ad044e) (w 0x1b841fa40198d72 0x642b3836f071e 0x1b5c2f9834907b2 0x158c2a3868704fa)) (q (w 0x15a42b8856f0a5e 0x5c40ba85730aca 0x4cc0a0836102be 0x6602983530546) (w 0x89c24786fb0ac5 0xb7c17a85670a8e 0xd4c2b483b50586 0xb7c305404f8ae2))) (q (q (w 0x1aec03a807b0ace 0x158c2a3856d01b6 0x57c0b881750ec2 0x642b48565009e) (w 0x6637b805306a6 0x7ec230404f9096 0x15610487d880a7 0x119a151c04f02fd)) (q (w 0x124415142cf8412 0xa8c02781828547 0x169413e853e809f 0x13c24785628547) (w 0xe3e42e850e86c3 0xe3c2eb82a30be5 0x5fc0a0813306c2 0x60440183d501f2)))) (q (q (q (w 0x182c2b342a3809e 0xf4403a807b0d02 0x15b42a380db0d76 0x57c0ba85630ad2) (w 0x13c1a9848f0546 0xbb43c942a38032 0x22121b0c4250d26 0xd841f4881f0f52)) (q (w 0x641a981810ad2 0xdca1b0c0e5009e 0xf4420d8681096e 0xa8c1b0856904a2) (w 0x13c00c842d06a6 0x221416f87668547 0x13c151856904a2 0x157a00cc01906a6))) (q (q (w 0xd72027c42d073e 0x9dc2c84251873e 0x1fac2af42a38b1a 0x15ac13b85ee86bb) (w 0x15bc2b48573105e 0x642af82510aca 0x15cc417883c86c3 0x15942b5852f0ade)) (q (w 0xe3e00c855f04a2 0x15ac41786cd0ae1 0x9441b0856f0aea 0x5fc0af80190abe) (w 0x11d42b9838f0282 0x1502128c3ef0032 0x29c2a843618b06 0xd042b5438f8a76)))))) (q (q (q (q (q (w 0x13d42b7882f07f6 0x11440968133089e 0x15021dac3ef025a 0x1ed21ddc527015a) (w 0x226c1d343d980f6 0xfd61a083fb075a 0x68a20dc1650d79 0x114611c86f10ce2)) (q (w 0xb3a233c07b1081 0x8e415d42cf81fe 0xb0c1ac85748923 0x15b42b482710636) (w 0xd4c12c856f105e 0x4b409983b50dc2 0x2014338826c876b 0xfbc1da42118422))) (q (q (w 0xed63af818e84db 0x68a010c021059d 0xc8c1e3860d043e 0x15c4417856b04e2) (w 0x4b409982590ada 0x94436d83530ad2 0x946136870304da 0x94212cc1770ea5)) (q (w 0x9b6247825187de 0xd0427284f50cb9 0x15bc2b58573089e 0x6040bf80f90266) (w 0x18c2cc42cf84a2 0x9441678175096f 0x231a167c55f0032 0x9dc2b445178646)))) (q (q (q (w 0x166a2bbc5650ae6 0x41405a42a38546 0x4cc0bf818302ea 0x15bc2b585730616) (w 0x15ee12882cf0ad2 0x4cc09645778aee 0x3e428345838616 0x14bc0fd81410306)) (q (w 0x160c138827d063e 0x15cc2b583410aee 0x14ba283c56f0aca 0x15a42b9828300c6) (w 0x8fa031c5070af6 0x9ac18d82df05da 0x1b7436b819104e2 0x15c409683230266))) (q (q (w 0x143426883410ada 0xa0e3b485ee825b 0xbd42b383d90a8d 0x9c418d87910586) (w 0x17fc25e812d0506 0x15ac2b685630ae6 0xb3c28387eb04da 0x18e2b7806304a2)) (q (w 0xddc1b781c50acd 0x15c4191880b06d2 0x1b6c2b680db0ad6 0x54c3c8884c825b) (w 0x3e40c0815f02ea 0x1964096802f0c0a 0x10a435c861d089a 0x15642b6856301b6))))) (q (q (q (q (w 0x9442af80190db6 0x18c444806304da 0x604246842680c7 0x4b617a8175063a) (w 0x15642af8019096e 0x1f4c12880630dc2 0xbac15e401980c6 0x54e11388a480c7)) (q (w 0xbea136c2530345 0x75434e42bd8602 0xf841ef83150d5e 0x17cc36b84c50c52) (w 0x756163844f0d72 0x3c2167c1b30439 0x79c3a543698c3a 0xba21b7c28b0ce2))) (q (q (w 0x19ea1ecc3d30c12 0x8dc35144b78cee 0x8d43764507831a 0x177a11ac28b0e16) (w 0x16ea2bbc435085e 0x16ea2bdc5d90f6a 0xecc2d944e789ce 0x10bc21885dc8767)) (q (w 0x163604282ac8b07 0xc7a2d0c0851011 0x169617785a38d06 0x14ea2d3c4fb0b19) (w 0x15a2164c2c90a42 0x87c2c64521866e 0x1ec0b287a08b53 0x14b436c85488b57)))) (q (q (q (w 0x7142d545ad8ab6 0x14e436c857c8b6f 0x170e2d685b70b72 0x10bc2dc85b70ab5) (w 0xde427f45c38b86 0x13fe2c185b50a9e 0xd9c3da814b0cd1 0x113c26f84bd09fa)) (q (w 0xde421888610bfe 0x228c2da4367838a 0x7ac18083028b93 0x86c28f45cd8d2a) (w 0x36c19e45d5863e 0x156c21786b8867b 0x1ed406d86290b56 0x21022d5c085038a))) (q (q (w 0x15542eb8165085e 0x1fe22d5c0850b56 0xb0c40085ab046a 0x16ae18388890abe) (w 0x16ac2a780a90ba9 0x59c19e45ab860e 0x12fc30e88890abe 0x17642dd84e70f6a)) (q (w 0x1b6c18382c30b56 0xc1c2d24167860e 0x62c17d416782ce 0x2fc3ee45ab8312) (w 0x1a540f582bc8bab 0x17860f2865e8bb7 0x14922f1c8090b7d 0x18a40af87b50ea6))))))) (q (q (q (q (q (q (w 0x21416186b91082 0x21416185e30162 0x17de10f85a68bc7 0x15a22fec1670bc5) (w 0x59c2fe86098866 0x7940f584c88bfb 0x16ac309c2bd0c17 0x17f60b385fd0bb6)) (q (w 0x1d4c0bf81450591 0x59c161884102be 0x59c30485fd010a 0x2c43a9851e8bfb) (w 0x1856466857c8c13 0x4241e0877d0021 0x460f681eb03ca 0x15ea2fec5fd0acd))) (q (q (w 0x13ee40782c309f6 0x16ac27d85db0c25 0x59c2fe85bb010a 0x44058852a89f7) (w 0x171c27d830105f6 0x15520b3c1670bfa 0x119a27dc55706ce 0x16a4135446782ca)) (q (w 0x201410e857b835e 0x13ec17782f3063e 0xb0c35c862908ce 0x17f618381670b06) (w 0x37a1b3c3670b91 0x117c36480a5005e 0x61c24c8045007e 0x9fc0e381c102c6)))) (q (q (q (w 0x21437a858d08da 0x174c2eb82310846 0x18a426083670b7e 0x10a435c85ff08b2) (w 0x17f42c183c304b6 0x1a9a022c1670586 0xd0430b87f10386 0x58c27484610202)) (q (w 0x85c1d981fb0a3e 0xf841ef831f034a 0xd643dd86590c46 0xb0c18384ff0d72) (w 0x16cc2dc85b50b06 0xd641f984e881bf 0x4062d782050462 0x16d42dc85b301be))) (q (q (w 0x59c2c182c3008a 0x37e10b831e808b 0x17340c3c5f70345 0x59c2c182c31002) (w 0x1b820d2c307008a 0x15ec3dd41c1860e 0x69418f86b90c52 0x59c2c183070586)) (q (w 0xb0c2d481a2834b 0x176c35c86290b56 0x59c2c18045034a 0xabc0df82e8834b) (w 0x160c35c86290586 0x1140d2842b010a 0x7042ed41a582ce 0x68c12787f887e7))))) (q (q (q (q (w 0xd7222fc3071002 0x7ec28f83ad01fe 0x117c3dd831f042e 0xfcc2d88341060e) (w 0x16d422784e50b72 0x47c1fd435d82ce 0x31c3d78731082a 0x115c22d8329065e)) (q (w 0x1ad421183ad04fe 0xd742d782050662 0x139427a84d10ee6 0x113c28686230982) (w 0xf0c16186b90bfe 0xfcc2d8834106be 0x59c2da8583008a 0x16da022c1a50b72))) (q (q (w 0x5242e985570082 0x1cdc0c88334834b 0x140c24d844903e6 0xca6334820509fa) (w 0xcc61bc84db0f69 0x294026826f063d 0xd540cf8338866b 0xc1c18087f8833f)) (q (w 0x67e0cf87ba86ab 0x15ba1aec04506aa 0xf54042856d0662 0xd742ed83d10663) (w 0x22721aec1670586 0x1b442028801036a 0x51403243f3860e 0xc7c205826f0286)))) (q (q (q (w 0x11418383550f76 0x1be4198867a80cb 0xc040c781eb030e 0xb0c1ae80650b56) (w 0x692032c04502ce 0x1f4c2af819f0b9a 0x170418380450586 0x59c03284330862)) (q (w 0x20140a283ba8287 0xd543dd831f0816 0xc1c0a183f304ae 0x19421984310b82) (w 0x1162b3804502ce 0x1792032c5a10bb1 0x1142ba41438aee 0x160c23384fa808b))) (q (q (w 0xcfc35241678e06 0x6427f85c3072e 0x16e42d9842f01b6 0x9c416185cd02ce) (w 0x157c146828b062e 0xfb20b3c0450fa6 0x1a742af855506fe 0xf841ef88890992)) (q (w 0x4f41a083fd0aae 0x15242d6865909ea 0x113c2ad85530a5a 0x61e00c84670d72) (w 0x230c2ad85b70bad 0x160c21788890992 0x16ca0c3c149030e 0x16d430b84c906fe)))))) (q (q (q (q (q (w 0xf841ef8347068a 0x1ecc20a83ff0616 0x15f431184f5027a 0x59400c86b9089e) (w 0x14e42a785b1085e 0x74c0f581870b72 0xa24097867102ce 0xb0c18b828b051a)) (q (w 0x17020b3c04504e2 0xb0c278418788fa 0xb220d2c5bf038a 0x170414982578022) (w 0x16bc0d284310c5a 0x178a0d2c25305f6 0x1140b381a50866 0x18a41b385d28663))) (q (q (w 0xd1621986b90462 0x9c40b381a50662 0xd6a198c2c3008a 0x16d4058851f0212) (w 0x9c416183310462 0xbec0f581e50b56 0x1140b381a504a6 0xb0c12b83448663)) (q (w 0x69412982fb04e2 0xcc414987e10526 0x6960228167034a 0x1ae4314876b0b19) (w 0xcc640785af04af 0x7bc0ea88930149 0x1bd40b08163038e 0x172c2c2808508da)))) (q (q (q (w 0x1ae431482310bba 0x17fc26083150896 0x75411885b483ab 0x203c00c83310992) (w 0x9430d41d584e2 0xd160b385688663 0xd1e11880af0a81 0xb0c13882930db6)) (q (w 0x7ac2ed81d5068a 0x59c2d582fb03ca 0x694161804504a6 0x59c13483d282cf) (w 0x7143534167808a 0x14e405785ae834b 0x11414583ee83ab 0x8c426485de84d3))) (q (q (w 0x1942dd43458bb6 0x9c4161880f068a 0x59c2e385ab0bd6 0x94c13482fb03d6) (w 0xa4c3f14065808a 0x59c13485c700ca 0x1ec42aa4045808a 0x19635c86290a26)) (q (w 0x6442ab85e90aa1 0x87c3da826b00f6 0x17fc03286290946 0x1d52032c1c50d72) (w 0xbf20b3c387072a 0x9a634a81eb0e8e 0x15421a2c1890f39 0x38c1d6435d8df6))))) (q (q (q (q (w 0x8c41a0827f0d6a 0x155c2a98423040a 0x139425e87b10ab6 0x38e22785ff098a) (w 0x16fa1b3c60d0689 0x16d21c3c63b00ca 0x16c21ddc5b9086a 0x12f42c685b30c2a)) (q (w 0x66c2b443ed8bfe 0x151c055856887e7 0xd6c084829887ff 0x1a0420c82e30c32) (w 0xd9e1b3804507a2 0x18ec1c380650145 0x28e0e485ae80cb 0x114161861900ca))) (q (q (w 0x2a428f406586ce 0x151c05485188393 0xd1418f880506cf 0x1141e883e900ca) (w 0x230c21b85be80cb 0xe1e0a4855f01b6 0xfa62dc84370b5d 0x3c423486290b1a)) (q (w 0x18cc01780bf070e 0x1d442af83ed0c6e 0x18ec2d340f19112 0x21bc08c855e87db) (w 0x10a430e80b10a3e 0x18ec1f685af0b66 0xb0c1e9821f01e2 0x19417b82f50d02)))) (q (q (q (w 0x1152078c3d1008a 0xfa408cc58d010a 0x13401783d3043e 0x18ec444855f0262) (w 0x19417a80f10032 0x9aa032c0450586 0x7242a740f18f2a 0x37c078821f0b4e)) (q (w 0x12fc22c833481e3 0x2141e9821f0b1a 0x186401780f10776 0x1b6c3f5855f0586) (w 0xd72078c04500ca 0x74c051863b01c6 0x68c10f824f05fa 0x1b6c078834504d2))) (q (q (w 0x1941af840d0586 0xfb42b340e3808a 0xbd43b083d3043e 0x11403282c301c6) (w 0x38e0d4838e80cb 0x3c6032830707fd 0x95a0d4c175110d 0x21541b441c98586)) (q (w 0x46417b8751097e 0xe1c017821f0b1a 0x6a42af800507a6 0x11416181c90c66) (w 0x4660788065060e 0xc1c08c86090b5d 0x114078817500ca 0x6a643782c88233)))))))) (q (q (q (q (q (q (q (w 0x147a0e4c63b04ad 0x1fbc058800510de 0x7242d785b50462 0x19418382c30232) (w 0x46602280f102ea 0xf4212bc33f0d69 0x114215836d0832 0xb2208cc0650232)) (q (w 0x106417b87550212 0x46439e830707a2 0x19407881750856 0xb0c0e44269808a) (w 0x7540328269060e 0x46407881750e7a 0x189c0228065060e 0xa2430c4065808a))) (q (q (w 0x114032856901e3 0x1d4c20e83ce8233 0x18a42c680b5043e 0x11408c82c30d72) (w 0x155a05ac1190336 0xb0c05a80ab0462 0x2d608c806504e2 0xc340ba87530591)) (q (w 0xa1c02280b50232 0x19405a804505f2 0x2d417c8287068e 0x11403282710586) (w 0x3c405140b58232 0x28e0228065016a 0x28c17c828703a9 0x2d4022806501e2)))) (q (q (q (w 0xa4c14580e28147 0xa3c17b80650146 0x11602280650146 0x144a032c5130aa9) (w 0x1992051c3590e1e 0x19205ac307049e 0x19635c86290e72 0xa341ad810905b5)) (q (w 0xc0c0f281eb0ff2 0xc1c4008703016a 0x160c0a1411985fe 0x157435585d88287) (w 0x66c3b580648337 0x4640a186b90c52 0x80c27440658586 0xecc0b486170692))) (q (q (w 0x13f41f083df0c0e 0x113c1ac81d309ca 0x16d42af830306f2 0xb0c1cb87d30602) (w 0x16e421785b30a9e 0x46617f83070b76 0xbc30d80f906b5 0x9442be88890abe)) (q (w 0x16c42dd85b9085e 0x2d418181eb03ca 0xc1c21680650232 0x21ba0b4c80105fe) (w 0x8241d9851f02be 0xd0422784e909fa 0x16c40b485b50742 0x16e42d9842f0232))))) (q (q (q (q (w 0xb0c21680650b76 0xdca032c2ff060e 0x2d418181e103d6 0x1942e682ff1002) (w 0xde4218850080cb 0x1941458354816b 0xa2c2d2406585fe 0x178415e4119860e)) (q (w 0x22240838399060e 0x166c217876c82d3 0x11416185950b3a 0x168a0cdc0650196) (w 0x81a0e4c3070516 0xbec21980110942 0x157c0e281c90b22 0xb220eac5950b3a))) (q (q (w 0x46417d8011102e 0x1140b4830103aa 0x163a008c0650336 0x19402280110196) (w 0xc7c07c80528023 0x5bc183812f0302 0x16cc2da85b90202 0x50c0cd85bb0b1e)) (q (w 0x4403280450586 0x57c437820a80a7 0x95a080c39f0652 0x126c138878309ca) (w 0x2bc3f385090a6a 0xde4080855f005e 0x16742cb8591038a 0x67c16180cb0b2a)))) (q (q (q (w 0x16bc40b87e08203 0x14c0cf81010b1e 0x4060088065008a 0x10c42ca82c30145) (w 0x114065859d0b2e 0x1a42051c01100ca 0xa2c3dd835907aa 0x10c42d982c3060e)) (q (w 0x28c2dd80110b6a 0x92a08cc06500a6 0x8c427486230686 0x8141bc84310d72) (w 0x46417d85af03a6 0xfc418083c30586 0x442da85b30b76 0x40402980a30b62))) (q (q (w 0x4418387ea8023 0x18942d583d880a7 0x28e008839d02d2 0x147409283310b25) (w 0x37c30681c10af2 0xc1c09787bb0032 0x166c217801100ca 0x4062af80450b3a)) (q (w 0x1408cc0af0a69 0x164412782530346 0x9fc07d8878825f 0x81411888a707ea) (w 0x7940f584c90b2e 0x108c09782fb03a6 0x113c26084e509ea 0x164c1a985790bfe)))))) (q (q (q (q (q (w 0x4042d585db0b22 0x166c21780a30abe 0x4402282c30b3a 0x406127826c8147) (w 0x28e03280cb0145 0x2272097c0450ac5 0x14c0b78181103e 0x1941778307025e)) (q (w 0xe541b840538146 0x2520b4c1e103d6 0x1d40af817f028a 0x87c1ea82ad082a) (w 0x18a431181a30cf6 0x165c11886b904e2 0x16742c8843302d2 0x7b403280450586))) (q (q (w 0x16ac2ed810105f6 0x11600880a300a6 0x25611584890b8d 0x11603280cb0089) (w 0x1d0a029c0530579 0x10ac008805303d6 0x11c2008c567008a 0x42022c209004a)) (q (w 0xaaa008c12f091e 0x8fa029c1c5093a 0x19600881a30202 0x28e0a8847f0f35) (w 0x19fa032c67900c9 0xc143b340cb80f6 0x992097c28b0f26 0x5a602b80bf0966)))) (q (q (q (w 0x157c37b80250ac2 0x4240838519032e 0x3e42b2856b0a5e 0xa7c1458271077e) (w 0xc741d881828337 0x10043c3819b0856 0x2212097c12f0806 0x201c369819b860a)) (q (w 0xc82097c12f0d06 0x10b20cfc12f052a 0xebc0c582350336 0xa541f3819f080a) (w 0x722097c571025e 0xc14306419f8316 0x67e2b8819f110a 0x4bc0d1c0111109))) (q (q (w 0x19e40d141c98ae2 0x67e2b8812f033e 0x13da0d1c8850ae1 0x67c0e481d58536) (w 0xebc18f412f825e 0xc140ec81d50efe 0x1a8a0cfc12f0786 0xc640c683af0dd2)) (q (w 0x7261828395100e 0x72414a828b0f19 0xc1409783c3033e 0x940b4419f8e02) (w 0x10c42ba4169832e 0x8c02a41c98ade 0x7b616f877683c3 0x80e0e280db0c1d))))) (q (q (q (q (w 0x124a103c63d063d 0x1aa2021c2450086 0x9dc2fa420b872e 0xa7406f422b886e) (w 0x8fe06d86c8846b 0xac2122c0e10889 0xbd418d424b844e 0x95e08a812a84a3)) (q (w 0x2242134c07b0c7d 0x89c133426b8c1a 0x6560ca832c84db 0x22fa0b9c17302ad) (w 0xb3416582b10396 0x144c0cc81930c52 0x72e0e284c30d72 0xa3e18286c50115))) (q (q (w 0x15b40e5c2270395 0x22142b88721052b 0x15bc2188565081a 0x7c4133429d8ace) (w 0x143a0f8c2b1014a 0x1eec16842ad8cfa 0x10c435f42bd902a 0x8d430c42c986f2)) (q (w 0x1a340c742ef911e 0xab217bc6970a0e 0xad411d42ad838a 0xfdc3e4423b849e) (w 0x11ec03087df1092 0x12e427784ad097e 0x93438a424f844e 0x1d2a15ac18f0cf2)))) (q (q (q (w 0x85433c42f981e2 0xbee25e824a842b 0xbf62da80850b2d 0x1b2217fc4d3010d) (w 0x90c1194301822a 0x42a181c26504ce 0x14f2085c2ed100a 0x22b2186c5bd015e)) (q (w 0x9b2194c7bb0e2e 0x12c40ee426d832e 0xe1c21b8590865b 0x1a0c1dc43359186) (w 0xd1610481f68687 0x15ca1a3c1050305 0x15d21a9c56f086a 0xfca1aac573085e))) (q (q (w 0xdbc3c6435983b2 0x95618d87a904aa 0x1ea21aec3090921 0x5c41aa435f860a) (w 0x4060c5810086d3 0x20720c4c1890c15 0xc1c108418b860e 0xdb618384508423)) (q (w 0x1d32185c4350615 0xc5c1b74371885e 0x196183806486df 0x1f0a17bc30505ed) (w 0x1fd4416437382c6 0xd5217cc2df05f2 0x1564182801905be 0xc6c36d82b4870f))))))) (q (q (q (q (q (q (w 0x50c3b3818d0d1a 0x156418283870032 0x9341f18714831b 0xd7c1828767041e) (w 0x6418d8353041f 0xe1c2ac8305031a 0x16e421785ba831b 0x14ac2178528856b)) (q (w 0xbc23a8352870f 0x8e0118518871f 0x10ac1d7c10501e9 0x114c011838f0032) (w 0xc1c0338130871f 0x1b6c19e856c80cf 0xc741b482c30ac6 0x156410d80670032))) (q (q (w 0x159c0a0875302be 0x11d40c681090306 0x166c217859c80cf 0x139c217855a8263) (w 0x5da19ec2b500f6 0x166439e8141051e 0xa3e1aa85590032 0x3e42b180cb0ad9)) (q (w 0x60c0af81710ec2 0x2cc29740cb82fe 0x159c2a380cb0282 0xe3c0c6828f0a32) (w 0x1aea065c47500ce 0x5060af817506aa 0xa3e39e80ad0a5d 0x146423a80db0282)))) (q (q (q (w 0x620a0c0cb00ce 0x6343b083550f82 0x15b40428140871f 0x6342b38563071e) (w 0x5040b7828e8283 0x19e03380cb0a32 0x6421583070539 0x156424783530aea)) (q (w 0x2212065c067031a 0x5062ac8307031a 0x17fc0e282fb0ae1 0x159c2b680850282) (w 0xd4c2b287c10ac6 0x19c0c68559060e 0xd4c00c40cb8196 0x166a00cc0670196))) (q (q (w 0x62033c597086a 0x10c42ab40198dee 0x128402a40cb8aba 0x50618487c080ab) (w 0x159c0e2876b0d3d 0xc1c2b4856d0aea 0x13e20a0c3090282 0x158c2b983d3086e)) (q (w 0xc1c2b685670ad2 0x5041e883e50612 0x33a0c6c3090f82 0x96c0a0818d02e6) (w 0x2360468096819f 0x25e33682890631 0x1e9a0a0c0610b01 0x165a0b9c2530bd6))))) (q (q (q (q (w 0x65c0a0418d840a 0x206a0a0c26304c2 0x85c19442538112 0x19c443f425b913a) (w 0x19ba130c7170316 0x94617a82510d1a 0xd441cb81730dcd 0xa3e17a836682e7)) (q (w 0x155203cc84d00f1 0x66a14ec5250152 0x29c2a5419b860e 0x54c39d84f285f7) (w 0x6842b58115044e 0x15842b185670ada 0x159421585710f82 0xc140cd8019060e))) (q (q (w 0xa4016822082a7 0xc2605385488343 0xc941e343298a66 0x54e247815286a3) (w 0x155c2ad85ef0aa5 0x167c28b85b0871f 0x15221d8c5b90b66 0xcca1d9c13d0032)) (q (w 0x1ec2061c19d0186 0xcce11387790956 0xcba1d9c3b30a59 0x164a197c0d10192) (w 0x138a1dcc5950646 0x93c2c643bb81b6 0xb1c115424f844e 0x10dc21980ba877f)))) (q (q (q (w 0xbbe0a982ee8177 0x131418a83a506e1 0x58c2a543d9889e 0x104c08f844506fa) (w 0xdf60688133074a 0x104c1d5811f0489 0x1edc08d83da848b 0xdf412283790706)) (q (w 0x3441a4866b10e6 0xb4c1eb85ef07f2 0x113c27e84f509ca 0x46e21a850d09de) (w 0xdf600c88770a91 0x19ac06682450706 0x13f408d8281061e 0x10d422784e509ea))) (q (q (w 0x58c1be411b87ae 0x1a642ad42458a96 0x49c01f822e86fb 0x6408e8549087a) (w 0xb2423080e1088a 0x11ec2778759064a 0x20cc1a584290a1a 0x129c22784f507f6)) (q (w 0x19ac4398457099a 0xdf413b8281061e 0x1fb416982d50236 0x156c1eb840d086a) (w 0x4741ed403f8aa2 0xfec419834b0f6e 0x46e1c183d7086a 0x47c122814902d5)))))) (q (q (q (q (w 0x126422e84650236 0xdc427783830702 0x2d421a850d0d7a 0x113c27a811b87ae) (w 0x156c21a827f0502 0x1a3a093c03f0aa2 0xfc093844f07b2 0x156c1eb84350aa2)) (q (w 0x1bc414383b4807f 0x88c2a7854d060a 0xc941e3821f044a 0x1edc2228241099e) (w 0x1af41b8811f0706 0xf5c05a8555086a 0xff41fc80d10766 0x17e41eb85ef086a))) (q (q (w 0xfc21a83a3071e 0xeb2068c55b07ae 0x6ac1fd81278e52 0x5260af84350692) (w 0xc941a081271065 0x7ec066843f08b6 0xc1c08e8435063e 0x90c2a6878f078e)) (q (w 0xe0c0a4811b04ea 0xdc427284f502be 0x344138844f0d7a 0x156c1eb8435016a) (w 0x1d942a740d1807e 0xde43db85550596 0xeac0af81848237 0x4cc09b811b0826)))) (q (q (q (w 0xa340fd869907f2 0xc6c18e82710d16 0x13d427282c30786 0xf5c21a844f09fa) (w 0x1d6a08dc0190a92 0x99c1e38497032e 0xb340e582270ef2 0xc1c2a7854d00c2)) (q (w 0x642a4811b060a 0x12c4068803f07ae 0x46e2ad84350bfe 0x9f413887250a99) (w 0x46c1d9852d0d32 0x344161803f0ab6 0x181427187ac807f 0x175419340d181b6))) (w 0x10fc05b845b004e 0x21b406880fb01fa 0xd181b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(2,123160269013145),(4,130868802688602808906743815),(8,133605495619799),(12,183),(16,4612194984013112664081),(17,1179663),(19,222654258888719),(21,1657386792259428400),(31,9150287690829002579996),(32,8855491099955487432747),(33,28110587807869520008265734),(34,38689795660229544629288977),(37,995414277253963912),(39,15503966254),(41,3948017612972844777486),(42,4722875446258225520654),(49,9335052420824926757018),(50,8486515705333084250312),(51,1117024661466521658),(57,13577366650333038387277),(60,119859250954267),(67,13208332681419566800943),(69,14631264412),(70,8117549280517546025108),(73,13208413754460270542886),(74,138554573062273),(75,41210956519377665922304170012649906384),(76,1135026965348057115),(77,8302034744999134077076),(81,309521584070553912365539541018),(90,563013732679901276),(91,222104838832168),(93,1053913238821748833),(96,1245281),(97,13208332681419566800903),(101,1135039057962737692),(102,113652604392412726822567977),(103,16309280983),(104,4036845963303466798325424248478827722582646802),(110,16912490593),(111,1013431976446206097),(113,15033663640),(120,1139534415615697111),(128,1035949974918717653),(133,76473413541212102105465006),(140,102264782725178),(146,8855274904080005603375),(150,1139539363686498461),(151,136905372737650),(152,1135043458022514746),(159,2103172047373022330904),(160,12618608874393092939858),(161,138555110064257),(166,93693927983656080322551830),(169,16980386015),(172,12550643866),(173,14698373277),(179,1139543212648112304),(180,255042247670801051667463872529),(185,76171514204273961841959112),(195,8855491120847081283680),(196,9150670557278187004109),(197,123709488234700),(198,1080966171660525626),(202,13208337187768711700553),(205,16309297375),(207,136905372737755),(208,3357699280217553043471),(209,14631485554),(210,13356005721448725102683),(212,123157920211096),(216,15973802185),(217,1135044011537080521),(220,9335174031211019157688),(221,1094503917571219660),(222,7969930299079226622057),(224,129208120254679),(228,16913399937),(229,4722929496052166516823),(232,15705186507),(234,1121520017106231513),(236,16980582641),(237,183624683593798),(238,103371644061172647422779414),(240,1504264404861640721),(244,15772369071),(246,626470808192523857961066045641),(248,856757880895007686586844528662),(249,1504261105521393734),(256,11585037213481465954351),(257,32342123342433154566053902),(259,72846562295392470304424112),(261,1121528813870252208),(263,9335137992517053276377),(264,1013428127685329041),(265,132505379938449),(266,1085491220087267537),(268,11585037196439035723823),(272,27506272503542194532073478),(277,544988887400505424),(278,12550799517),(280,62128917282904),(282,1013431975439179921),(285,121510397894811),(286,73148203431966121018425546),(287,4722848400468722704410),(293,12765664862997775466522),(295,36574249208860685067837495),(296,9335156006915696853149),(297,123709756498077),(298,76473598085216232762212571),(299,11437499272096353927190),(300,1135039609732038801),(301,1121520017172832401),(304,1013431976378736785),(308,287236849089221411937397956637),(309,1139543211977195736),(310,12618090917005437362198),(311,999917328803635350),(321,1094441237488656472),(327,139103322218640),(328,3481903),(330,8633652755975568580695),(332,15033663632),(334,128653330612330),(336,1080990361923018823),(337,9150593984536695742522),(342,576520133112717354),(346,1135043460169998426),(347,11879456880),(350,1085491220153868441),(356,563013732679901244),(359,76171514204273410609610896),(360,1085491220154384537),(363,9298212957725321977899),(364,1013431976647139473),(365,10470228112),(369,1139540462124204220),(370,8191340768109532520602),(371,9335110969269954388122),(372,9298240007917839032522),(375,139103321661585),(379,8966171585845470650513),(380,626472622208456088110457610394),(381,102265050841113),(382,1080983769819512859),(383,15680196387296646717487),(384,4722884429266077171738),(385,846853145309220564801958363154),(388,100066027552793),(389,544997684231733304),(390,126458870825062),(404,100066028355638),(406,129665780637790831972638742),(407,1612345298024603689),(408,4722830383871055749137),(409,284754017687192385712879280150),(410,74962034901242087692312619),(411,1179745),(413,130857387565257),(414,76171477202652687275352091),(417,8892402629997261234388),(418,1504264402646474766),(419,12349464721),(422,7627077366491404415415201427030088),(423,104584701487576381735501911),(424,106994657924858337414660178),(425,16644964481),(426,16913465473),(428,139104395985025),(429,9150670557826466250928),(430,1094495670428688586),(431,139103322202320),(432,131951865561200),(433,1040453569914732568),(435,1278096),(436,136352126951553),(437,1974447),(438,73450914547254989904601288),(439,9335142496116479287505),(441,114852675792886373519155245),(450,1121530461929537689),(451,1135043455203942416),(456,76171514199768713013952688),(457,1121517817746890888),(471,15973343377),(472,7261716727097430492021553269448794),(476,8634112156672665083962),(477,91277847448039477437923375),(479,4612231007314721300560),(483,576524531696156754),(486,4612231017211802476632),(501,76473708765686172778922184),(503,16913465587),(505,16644833409),(511,1835164),(515,15772475594),(517,136903225057464),(525,4612231017210392829981),(532,3539072),(541,213858702778378),(542,13651153631026661179442),(543,213308745809960),(544,222652312666118),(545,224851335921670),(547,14020088509750865256508),(548,3481969),(549,3514655),(550,3547451),(551,3383424),(553,1425423),(555,213310893555784),(556,3547423),(558,222656742391880),(561,162179173138438),(570,1974318),(571,3449143),(573,3547447),(576,4722884429816101527578),(579,2842939),(582,130307833077937),(583,2072763),(585,3099395317538511470598),(586,1914086472320417806),(587,1824024375511933004),(591,4722848401019082522671),(593,3514703),(598,3449175),(600,3514711),(602,3383643),(603,623997044361407791259945992392),(606,3514715),(609,4722776358269995270214),(611,3481935),(613,4722848424660730306640),(616,3449191),(617,3481959),(620,117659959230487),(622,32644945066125572801159182),(623,3481963),(624,129758144446668),(625,11142297321521979711530),(629,1507377),(630,3416435),(631,3449203),(640,576529479565672540),(645,576509136654090295),(646,3440768),(647,3473536),(648,4722884453457749278807),(656,1835152),(707,119856969154650),(710,1558296054712647739),(716,1278104),(746,4722830383870988599310),(755,1094495120404390089),(758,1008908577555570715),(759,544999334170386520),(760,1035947773545725979),(761,576527280542253112),(765,119311240405195),(767,3506304),(768,70370489188366),(769,576491542320398358),(770,11142315338119512449038),(771,13577348635934796931113),(774,1085491220154351817),(776,3416379),(780,139103322218696),(781,4722830383871055749134),(782,3547439),(783,2810191),(785,3416445),(786,15973753047),(787,16980582643),(788,3416411),(791,1139547611231748312),(796,1035930179346415643),(797,136355549806721),(801,8486484158686758821927),(802,17833685210871661313736710),(803,1918659564040838266886),(804,32340684347767820887670790),(805,11142315338119445266446),(808,14020592919508079771708),(809,1053928081825685531),(810,11585073225236054728730),(812,3416427),(813,8633913996085943459883),(816,9334899240155896021040),(817,16174678191),(824,123709622509772),(825,136904298930380),(828,123709890977992),(832,136355885326525),(833,132506252378321),(834,123709958062285),(835,9150598492536249622680),(836,76473413581743949532987592),(837,123709622419609),(838,123709958095049),(843,1013431976714674321),(844,563016481593032760),(845,576511335945879578),(848,3357685765020355543046),(855,12765709902292852490266),(856,1139541563380818125),(857,70373710807054),(860,3408000),(862,563016481593065532),(864,576509136654090262),(865,576517383058546710),(869,1441849),(871,576490992228941846),(874,1540287703315832914),(875,576527279736946744),(877,16175161566),(879,123709823844433),(880,15772475614),(881,1396163716999209010),(882,9150666055327894012102),(885,1139547611231781084),(888,1058469622188753101),(897,16175128798),(898,9298244509318174744777),(899,9335169527061703000269),(900,38690238400125353480118301),(904,9335052420824927109274),(905,4206317070394803175430),(907,1013431975707648145),(908,4722911482202137485337),(909,139104060407995),(910,8191345281055680241869),(911,466993),(912,138554573177067),(913,4722884447410435317786),(915,12617908281),(917,1932092624492707862),(918,27506272508045244336586758),(919,3357699280767241740306),(928,14020354228727829135452),(930,139104060407965),(935,73148203422957272563351750),(939,499769),(942,16174743697),(944,16980517099),(947,1085491220154384596),(951,27506272508045244403736594),(952,1531965),(953,1657393389933232205),(954,132506252443863),(955,8929224050653896777929),(956,12618090910408166268950),(957,999920078253801555),(958,16711549081),(960,16711647385),(961,136904768684185),(963,16712081639),(964,76171514204260216671445193),(967,576524531696025650),(968,16309248215),(971,1085497818096500936),(972,1288079525166833686),(973,14020088512500852293692),(975,12618090910408166268998),(977,9187568543526937108682),(978,1139547610023706832),(981,9298280542512569057464),(983,37783396502006285545832488),(986,1558304301117038618),(988,224854087524358),(989,123709890822301),(990,16175186095),(991,1630361895557619754),(992,15772410074),(994,8634085135073625366571),(997,11437499272096421175334),(998,13060772240176380764199),(999,76473524208164645633589402),(1000,38690238179429178918953002),(1001,15503966383),(1002,15973834957),(1003,131956428996720),(1004,1504258906229702670),(1005,13577380161131920097297),(1007,1540279456911474743),(1011,1504264404458881038),(1012,121510666354899),(1013,15772401839),(1016,37783396502000237560561704),(1017,1504261105521393678),(1021,9335174031211019190460),(1022,3357699280217485934598),(1025,1139544862251368636),(1026,123709286916241),(1029,13355929156955920621615),(1030,31133049948863736691679246),(1031,138555109933185),(1032,131955691233424),(1034,1085491220154228889),(1036,157233317101590),(1037,123709756252314),(1040,12416393270),(1041,138553498763388),(1043,224308023345251),(1044,1135033558256771143),(1045,12323497027149495017486),(1050,15772025007),(1051,134156727836887),(1052,1932092074401251350),(1053,103367622207080622914215958),(1057,183632468164622),(1059,62476251402708055010567876863376916520),(1060,11437499272096421175318),(1063,1008926170479853643),(1064,16175185966),(1065,16175136999),(1068,1630433370859986986),(1075,1819518574713471015),(1079,12617900177),(1080,563012083009323025),(1082,15053088161831360036940),(1083,1842038771873669164),(1085,213858971246598),(1086,136905574064281),(1088,1013431976445845649),(1089,1013431972486389905),(1093,2213875024314650247182),(1094,1121528813467713756),(1099,767614100285683728870908674075),(1108,576519582752784426),(1109,1013431976647590045),(1111,1121520017173348497),(1112,1139547610023706769),(1113,9187564039927511097501),(1116,183623811121199),(1117,4722848401019082498074),(1118,91276150149420264703877134),(1121,9150639005139001606187),(1122,15503974614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2498365,get4 s2498365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2498365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4208dc28b063d 0x110435084cd07ba 0xb4208ec1c7038a 0x49e18288150cf2) (w 0xc720a4c2470465 0x16c0f8416b840e 0x4f418541858452 0x2fc07f804483e3)) (q (w 0x1a5c299855f0a2a 0xdb400880190fd6 0x10d43388289060e 0x14f414585430682) (w 0xfac1e68544808b 0x9c402285430ae2 0xa2c29e82850512 0x6241c48096808b))) (q (q (w 0x1142a083950d06 0xa14338828b060e 0x21dc43a40458382 0x2d42f983f90596) (w 0x69415680d50fe2 0x13941bc860709ea 0x10d428784df089e 0x145407f8870812f)) (q (w 0x25c29c86790d2e 0x25e00c853303a6 0x14fc04b848f0a89 0xe5c2a185410a62) (w 0x9c4183842d0fa6 0x114338828b0512 0xe5c1a140978656 0x104c19f854106ee)))) (q (q (q (w 0x15c205ac3f90592 0x2d41ea83d7106e 0xa2c2a1828504e2 0x14fc22784fd09ea) (w 0x12404d40b5808a 0x2d40af81650a5a 0x14d41428671060e 0x8e43884049812e)) (q (w 0xa24145830705f2 0x109c0f1835c816b 0x22ec180815f0ae2 0x1f4c299853101b6) (w 0x151405a80750032 0x14fc33883070092 0x19e402280970a6a 0x10d41b140498512))) (q (q (w 0xa2c2a183070092 0x82407f82028093 0x14c401287030a82 0x14d4022853f0fa6) (w 0x14540248539012e 0x186433883070d2e 0x131c0f940b58512 0x824372850f0322)) (q (w 0x15c206ac3a3086a 0x1eec008852d0836 0x150c14487750586 0x12404b85350516) (w 0x35207fc0b50a8a 0x1454010855f073e 0xde4384852d04c2 0x151421780ff0a82))))) (q (q (q (q (w 0x12429c81c5016a 0xa2418380970a6a 0x11429f828b0a86 0x150c13882828043) (w 0x1504010853d0516 0x18641b7831c8093 0xc1c2f783d70a8a 0x150c2a0828904e2)) (q (w 0x14f402485710516 0x186438340498042 0x454088813e812f 0x13bc1b9832f0792) (w 0x113c28684fd09a2 0x1514217869907ae 0x14f42b88323012e 0xb0c3ba40978a86))) (q (q (w 0x150c2178740816b 0x1242f98133016a 0x10bc22784fd04e2 0x1dd205ac28b0a86) (w 0x3fe41b80d58022 0x25c2a280b507aa 0x14fc01080490a6a 0xa2c1448671008a)) (q (w 0x18643ba404584e2 0x1160248289008a 0xa2430c838d0e35 0x11602280490ce2) (w 0x3e408383310a61 0x194204bc0190a66 0x25c0be83c102be 0xfe43ae833f0a2a)))) (q (q (q (w 0x17cc27a84fd0266 0x8429e8271089e 0x10bc14280490d06 0xa2c2a180450a8a) (w 0xf5c07f85708043 0x1142a2802107aa 0x8614585430092 0x11600885e70cf1)) (q (w 0xc1c16781ed0439 0x7f418a404983ca 0x36c3e84097858a 0x43408980d0816b) (w 0x2d430e84df022a 0x1502068c4290a1e 0x10dc21c854303b2 0x446060853a81ff))) (q (q (w 0x3fe21980ff0a89 0x10b209fc11f087d 0x10e42bf416582a6 0x3fc29d417d8b0a) (w 0x16d421c85ae81ff 0x150402b85848313 0x10421c87c4834b 0x1062af833503b2)) (q (w 0x1dd205dc4390175 0x3c60a9826b01e2 0xb7c0a9820f04d5 0x164421982d68383) (w 0x15b406d80e50082 0x74e17a82fa8083 0x4a405f87030b25 0x15c3f984a508f6)))))) (q (q (q (q (q (w 0x147429a8025027a 0x1d9c0fd821b052e 0x15940a9826b063a 0x3c60e0858f01e2) (w 0xbc434581d30a69 0x230c033826b01e2 0x6432d815301ca 0x14a033c56d01b6)) (q (w 0x942b88565044e 0x6bc28e862f0e9e 0xc5c2c78805036a 0xb0c16f82ed0c32) (w 0x1de2029c1fb02a6 0x8f42c787f30c3e 0x14d437580570ae2 0x17ec01281e70aca))) (q (q (w 0x874138828b053e 0x1a3418d851d1022 0x1e940fd8053115e 0x6432d806703b2) (w 0x123c0a9856d01b6 0x19e059855c80a7 0x19c21780b30ab5 0x7ac1ad8109070e)) (q (w 0x19c4341877505e6 0x8414482850286 0x86029828b051a 0x4a4033c2ff08f1) (w 0x15ac05f832301e3 0x14bc2b0878700ae 0x72414f8019025e 0x15942b6813306aa)))) (q (q (q (w 0x15aa0a1c0530042 0x14bc28c878702d2 0xa7c0e4875d0ac2 0x64010856504e2) (w 0x50c0c180f900a6 0x3c2010c05306aa 0x14bc19180bf00ae 0x4cc0a285610ad6)) (q (w 0x1b7c40640f18032 0x14642b580250f56 0x60c3ae80f90ac2 0x4bc1e1801901e2) (w 0x14c2b683550f0e 0x1140b941438042 0xda40ab416980ca 0xc6c306816902e7))) (q (q (w 0x50c2b28307063e 0x149a010c02100a6 0x16120a1c52b0862 0x6be00c858b0862) (w 0x8602980210391 0x30c0ce800909a9 0x192428e801f0016 0x4d409c81170eba)) (q (w 0x19c094812b0266 0x2605f80db00ae 0xc8401281fb1019 0x1d7407c87ab0a3a) (w 0x14d43be8145053e 0x4c409783c30012 0x5a2004c0db0b26 0xa2c3ba831f0c1a))))) (q (q (q (q (w 0xee40048565060e 0x10c42cb812f0f0e 0x8432d82d70262 0x15b406d801900a6) (w 0x2e06e85688013 0x123c407401f83b2 0x123c04a4021803e 0x2600480410042)) (q (w 0x1622010c0bb0b7d 0x1512020c58b085e 0x14429740538862 0x174421885ca80cf) (w 0x10600c8040812b 0x11dc271871f0f95 0x53c24284830522 0x15c205dc0bf022a))) (q (q (w 0x10405d80c387de 0x2ec2b040dd8012 0x2400c80dd025e 0x2ee2b1815f0016) (w 0x60c0b7814505b5 0x2ee05d83690176 0x3762e8842f0b9d 0x2ec09ac7870ad5)) (q (w 0xc1c08d40bb86aa 0x82c0c180f10aca 0x86c1aa856d025e 0x2ee0c080bb0016) (w 0x158206ac0d50ac9 0x3c600c8135017e 0xc8c0cf87bf0acd 0x3ac2348659025e)))) (q (q (q (w 0x1e1c078856d0ad6 0x2405d800b01f2 0x176421785d681d7 0x46e075817281e3) (w 0xc8c0cb80d50ae1 0xa940e287bf03f2 0x7ec3ec856481ab 0x15c2097c31d0eea)) (q (w 0x87c191813587a6 0x9c42b286d5010e 0x85416e831f0316 0x35415a8305025e) (w 0x12b426884a3004a 0x11a4235846f0cb2 0x2c07c80dd09c6 0x4241c380410012))) (q (q (w 0x21e07580f10176 0x1eec15a833d0f69 0x29206ac2c30cf2 0x106020808500c2) (w 0xc1418e83b710a5 0x1dd42b28041056a 0x11bc314844b01aa 0x3e401280ed08d2)) (q (w 0x2ec08483870012 0x3ac08d813101e2 0x2e00580870e0a 0x4241b3404186b2) (w 0x21e21382f50302 0x13740e281c10acd 0x15b428c8563004a 0xddc07c8109091e))))))) (q (q (q (q (q (q (w 0x6040058041010e 0x144177852e810f 0x1dc054888b0a32 0x6405dc561005e) (w 0x5c40ba85470ac6 0x2c004808702be 0x10e42c8400b8082 0x10e42a840418b2e)) (q (w 0x62403180878aae 0x1d410f820100ee 0x10408a81550796 0x18ec0be87fb0ae2) (w 0xf5421580190042 0x13b4308800b1006 0x2407c80ed08d2 0xd4a010c181091e))) (q (q (w 0x2c0bf8599028a 0x862158021025a 0x84031c00b0391 0x356322814e8043) (w 0x640d2805700a5 0x107418d4053835e 0x376215887d053e 0x121414884eb01d9)) (q (w 0x2c1a940eb8012 0x454313857081e3 0x5f402080eb029e 0x64078814501ba) (w 0x5c40af800b0012 0x15a2020c02100c6 0x3fa06ec56f0872 0x5d40058087014e)))) (q (q (q (w 0x106020802100c6 0x1042b180bb0a8d 0x5c40af80090032 0xbc010806302ea) (w 0x22c2004c153085a 0x2a42a4402182a6 0x2c00480dc8083 0x50a004c00b0392)) (q (w 0x1143c4400b8166 0xc6c18f810100ca 0x18e183828b0dc2 0xa6c171817505b5) (w 0x7240a987a50042 0x21c34284e0810f 0x21e0e481530012 0x19cc18d841f0215))) (q (q (w 0x2407280870716 0x21e0e481530f4a 0xc6c40885fb0f45 0x189c16f835f0042) (w 0x125425740b3860a 0x65c0a18265004a 0xc74457827103f6 0x37c00540258636)) (q (w 0xb8433c80cb0536 0x18c2b28053004a 0xc1437080b3012a 0x1b6a005c009010e) (w 0x22012c19f0f82 0x2a029c19f0f82 0x2e2978009004a 0x96084821b02d5))))) (q (q (q (q (w 0x22031c00b06a5 0xd5403180098ec2 0x241aa400b8016 0x14c0e4400986a6) (w 0x3a029c00902a6 0xc7c0258035036e 0xa7c3be80530636 0x260058009028a)) (q (w 0xfcc00480dd003e 0x41c1a940098012 0x2e004855f0302 0x3e29780ad0a31) (w 0x157c0058781020a 0x157a005c1810012 0x92a00fc009106a 0x159403d8655090e))) (q (q (w 0x18942b38571037e 0x374059862706ea 0xd4c2a385610ac6 0x641ce801f020e) (w 0x5d40af80090abe 0x37200fc00b02e2 0x242af810702ca 0x159c1348564806b)) (q (w 0x1a141ea82550516 0x123410e86190842 0x6e43d285710816 0x3740a98035073e) (w 0x4140bc83530a8e 0x57c004855f020e 0x7e00f800b02ea 0x157c010803101e5)))) (q (q (q (w 0xd4a018c01f0012 0xc4004855f0cc6 0xc61f9801f803e 0x7c01881d901b9) (w 0x5c42b180190ac2 0xf442b8400b8016 0x7240048474803f 0x2e36180098016)) (q (w 0x159a018c3071189 0x15943e08575052a 0x15c40a98307060a 0x17fa01ac0090336) (w 0xfc2ab404b8012 0x89c1eb83c6807f 0xe0428040538012 0xac2031c009059a))) (q (q (w 0x61203dc083038e 0x1cbc0fa408380fe 0x45407486ce810f 0x15c204ac0090602) (w 0x241fc40b3879e 0x32e11b85708177 0x104206ec009074d 0x2420b40e58012)) (q (w 0x3ae00483a881d3 0xeb2078c3e70ae1 0x2430140f38012 0x406004850a81ff) (w 0x113a085c0090985 0x241a6411b8012 0x4c60048428825f 0x1ae209cc0090a19)))))) (q (q (q (q (q (w 0x2428741438012 0x5961e1823c82ab 0x1dda0b5c3c30365 0x2428841718786) (w 0x5e63c8857082e7 0x15c20bec7cf0ae1 0x243ed41858376 0x66e00486b28313)) (q (w 0x186a0cec009093d 0x2424041a58012 0x6ce00486d6835f 0x1752008c0110ae1) (w 0x2434d41b58012 0x6ee1e184b68373 0x15c20e4c0090e45 0x2418041d385ee))) (q (q (w 0x72e00481ca83b3 0x132a0f1c0091151 0x2430041e58012 0x7ae00486c083cf) (w 0x1520f6c0090f1d 0x2411f40558012 0x7d6004871883e7 0x22ea067c0cf0ae1)) (q (w 0x2408e41f98012 0x1160228570823b 0x25a024c3c30091 0x2405a40978012) (w 0x2600480d0816b 0x3fa068c0350635 0x12c402541fd822a 0x80e0b985808403)))) (q (q (q (w 0x146a103c11503e5 0x9340b2420b85de 0x64419c41658576 0x8061008778841f) (w 0x8560ba882102fd 0x2bc2bf82f50611 0x82c2bf42238a66 0x88c105c0ab0152)) (q (w 0x89410a8548844b 0x82c2a442238446 0x856194820b842a 0x1c5c0ba82510849) (w 0x854057857f02a6 0x82e111820b0a66 0x54c345806f0135 0x14cc2bf80d102fe))) (q (q (w 0x88c05680b102ea 0x146c020820b0a36 0xbc0f340418416 0x26e183826080df) (w 0xc2a008c2e10021 0x2540f3417f84ee 0x2140d4855f012b 0xbac2d7859102ea)) (q (w 0x93c2ad41a985ea 0x14e2105c54f0a96 0x82c05385350666 0x85c06f87a504e2) (w 0x104033815305b6 0x123c2b280e30032 0x38c16f82c30c32 0x82c402818a8417))))) (q (q (q (q (w 0xb6c07182ed05e2 0x2bc0ab81a881c7 0x640ba804100a2 0xa62020c52f01c6) (w 0xbbc0204051851e 0x3f4077404180a2 0x28421d843f0172 0x5b407080ec80a3)) (q (w 0xf22071c14b023e 0x34c077c32510ce 0x122c071814f033a 0x2fc05e8441099a) (w 0x4ac040809f00fa 0x187408a809501fe 0x13bc098844d08f6 0x1f341e440e38272))) (q (q (w 0x133408f81230f96 0x34c06c844100a2 0x2740f981af03b2 0x13bc071805d00b2) (w 0x4c409c861d08f6 0x6b40ca4059822a 0xd14104808680bb 0x47e18288aa81c7)) (q (w 0x1fa2091c8390095 0x1bc2af414b8566 0x21e04381f68317 0xe6c3ea81cf080d) (w 0x67610983bc832b 0x124a00fc3d5003d 0xaac158801303b6 0x9ec13a86a10336)))) (q (q (q (w 0xc1416c4013844e 0x2a42e085270353 0x6b62ab83610156 0x21a0e7c15f029d) (w 0x7ec043c04b0946 0x116022831a8413 0x872105c2c30391 0x1a1420580f1100a)) (q (w 0xa7c0a2887d063e 0xa34022831e8427 0x54c1354045819e 0x4b60a9812c819f) (w 0x1caa10ac8b31119 0x7d407f804b078a 0x54209ec13d00ae 0x60a00ac14f002a))) (q (q (w 0x7d60848151828e 0x66a0a8c10702a1 0xc1c2b4419b832e 0x89608283368447) (w 0x3d2117c1150145 0xc1c00282250856 0x3d611180c10446 0x4540d7875701fd)) (q (w 0x58406c80508447 0x4c40d781d90c3a 0x642b08059012a 0x1440b181ae80a3) (w 0x14600c856100b2 0x191a0b0c21f0371 0x1eea06cc0d301b2 0xc7c00882e102e2)))))))) (q (q (q (q (q (q (q (w 0x5ac0b480488023 0x58e0bb886e8093 0x4d204dc09b0b31 0x26c007416983fa) (w 0x15a2007c0c10ad2 0x4418d409b8182 0x1572008c0f5051a 0x1dc428e403f807e)) (q (w 0x14a4295841b0d7a 0x12401f80a98152 0xc6c02082c3063e 0x3c00880f5051a) (w 0x3d438180648023 0xa3418d8011102a 0x3c02280f5001e 0x1060d4808a8023))) (q (q (w 0x10403c806f009d 0x84402680650352 0x8d4146831f0636 0x220c007801101ea) (w 0x4600780f50022 0xec00d826f031d 0x11c036806b006e 0xcc0bd80f5011a)) (q (w 0x3c2ba817510de 0x159c16385688037 0x6e16180110036 0x4cc0a286990ae5) (w 0x15a40bc83110306 0x6c0c081750aea 0x212200dc011001e 0x141404e847b0d96)))) (q (q (q (w 0x1df42b9879b0146 0x15d42b18179022a 0x1584007815f02ea 0xce0c0801b0032) (w 0x15cc0b0822f0269 0x158c0428183028a 0x195400f8446806f 0x12fc25a844d09fa)) (q (w 0x7e2b180850b1a 0x5d42b380370ae9 0x6c019818102be 0x8b400780190ac2) (w 0x6941cd856a8037 0x10342b6809f0e42 0x5e402c800900a2 0x3e404780190ac2))) (q (q (w 0x112401540338ac6 0x87c19f858d0976 0x30c09a82930f06 0xae2ba82c701f2) (w 0x87c0dc83110cc1 0x214028802b026a 0xadc2b480330ace 0x4404781570ac6)) (q (w 0x157c08480f9001e 0x4d2007c01b020a 0xb1c028801f043e 0x15a40198567010a) (w 0x5d42ba8563056e 0x157c007815f02de 0x158400d8109020a 0xffc04780110032))))) (q (q (q (q (w 0x3e00885210022 0x7dc07981910379 0xe401e801d01f2 0xc4c07080e88023) (w 0x117406e80eb016e 0x6e1ef80730f5e 0x834115840f01b9 0x4ec09b80bb0036)) (q (w 0x6cc31184e509ea 0x6e13b81430236 0x3d42b282790ad1 0x68a00fc0350222) (w 0x80c2be402b81ea 0x110c413805c8067 0x12b40ee40378ffa 0xce019813900ae))) (q (q (w 0xc1401980310135 0x642b2801f0136 0xc140d1403181ea 0xc607a80310136) (w 0xac43cf82cb0e59 0x27425884bd069e 0x804025805b00be 0x3d429b801f044e)) (q (w 0xc140a985450a72 0xc1401580310136 0x118c062401f8136 0xc62f685ae8057) (w 0xc82019c06104ad 0x48c138809d0416 0x89c02584b10f3e 0x1e408e824a8073)))) (q (q (q (w 0x89c258844b0106 0x148201dc04b097a 0x14215803d875e 0x1e440c4005803e) (w 0x6e1a0801a803f 0x173c2eb820503c9 0x12020c5b90bba 0x1e642c94005806a)) (q (w 0x242d940358b62 0x11e0028702808b 0xefa024c0050fd5 0x1c2026c6af03de) (w 0x6643cf404f80d2 0xc9426684970882 0x14c031808300f6 0x12c425e83d70396))) (q (q (w 0x4c4025859d08b2 0x166c28e853505de 0x1242af4051844e 0xba40a5813480a7) (w 0x32c09a40578736 0x63c19d831880b3 0xe6c16f86b1030a 0x143e9405b800a)) (q (w 0x592031c55f00bb 0xb8418e831b03a2 0xdfc1b24065800a 0x59c0be406981ae) (w 0x4a035c00505ce 0x65c041826d00be 0x12c4251844b02e6 0x822009c04b097a)))))) (q (q (q (q (q (w 0x5cc01c82490142 0x65c0e4826d0106 0x112c2b285cf0b72 0x3c02584bd0962) (w 0x2c13d82208073 0x66c050802d0052 0xa600785650562 0x1b54091827b0edd)) (q (w 0xb341658029054e 0x12f422584b10106 0x3c2b281970096 0x7140ed8028805b) (w 0x3c2b281970f6a 0x884001809280db 0x97c13d825d014a 0x66c15482668007))) (q (q (w 0xdc3ec4071832e 0x2c0e380a100be 0x12c25e84a300da 0x1594114813909a2) (w 0x71c0018037801e 0x139400785650ee6 0x13441a0844b0236 0x12f415781b90272)) (q (w 0xdc01440038096 0x9dc00980970daa 0x46c262800f0aca 0xa602584bd0962) (w 0xaa01bc2e9057d 0x37c33c402b8192 0xeba02fc0050636 0xac095406d873e)))) (q (q (q (w 0xae08a884900fa 0x16442e381871015 0x1ee078838480e7 0x20e06d871303c5) (w 0x1482046c6050ad9 0x3b2047c183020a 0x24e098861d01b2 0x3e407381cf02f5)) (q (w 0xc9409083c8812f 0x133c04b86050126 0xcc05e80b90f72 0x13bc30e844d0266) (w 0x3fc04f807d08ee 0x45403781390262 0x642b080610656 0x10a049c00f0aca))) (q (q (w 0x64c0cc87df03ae 0x12c25881010462 0xf540f64043802e 0x5140008409022e) (w 0x9c4151825d0332 0x1f9c00b80431172 0x464037804b0946 0xbc2c882050156)) (q (w 0x158403080930b2e 0x600785650032 0x45407f8133011d 0x159400c856100c2) (w 0x1b428e4017801e 0x5e00b85910162 0x80403f8273010d 0x1bc0178591031a))))) (q (q (q (q (w 0x158403080930002 0x600785650032 0x600080170abd 0x6a4138813d0a69) (w 0x1584007856500be 0xcfc10740178032 0x49428e8189068a 0x165c000801700db)) (q (w 0x46c2728093005e 0x14200bc04b0946 0x20ec03f827501c6 0x12c400b858f0402) (w 0xcac037804b0946 0x159400c856100c2 0xbc2cb8001001e 0x22ba00bc0930b36))) (q (q (w 0x146002805f03aa 0x1e2036c06d0b2d 0x128c036825b00a2 0x1bc08d804b09ca) (w 0x184049802f002e 0x3c2b280190ac2 0xc7a00bc0050002 0x1c0f582711086)) (q (w 0x27c04080330056 0x4e411184a308ee 0x3c2b280610096 0x1e00280190ac2) (w 0x1418e868d0439 0x419580068057 0x3ba000c563002e 0x1ee40698441099e)))) (q (q (q (w 0x86400a814f00fa 0x4e42778115035e 0x1e05e8131089a 0x1c04a809f1179) (w 0x23c2af8007812e 0x187422681330066 0x4e409880ff08ee 0x454007856500c2)) (q (w 0x158c19580190ac2 0x113430e8006802b 0x18407f81330262 0x4e423b8033022a) (w 0x642b0800f0aca 0xe5c1958851000f 0x86c08f40178002 0x2b4053851d0a96))) (q (q (w 0xea036c1270a6a 0x33c3dd859d0332 0x9c40d3860d0636 0x18419582010246) (w 0x163c11380190ac2 0x5c000801500da 0x6002800f0aca 0x35443d813f0dc5)) (q (w 0x31c07d80bd0c8a 0x27c04080ed0c96 0x113430e813908ee 0x36c00785650262) (w 0xbf40228098802b 0x4cc3714017810a 0x3ec05e817b0c8a 0x192c0ba80f901fa))))))) (q (q (q (q (q (q (w 0x20417e8017011a 0x187409c8477013e 0x158400785650262 0x115a01dc56d0032) (w 0x64c3ef81c304e6 0xc9c181821f00e6 0x6fc26784a90582 0x2f4041887b0f72)) (q (w 0x27c040807d0c96 0x12c42b6806100ea 0x1964098861d0096 0xa9400785650286) (w 0x112c0308819000a 0x11600785650096 0xafc17580150fad 0x192c05e8083037e))) (q (q (w 0x1d404f808100fa 0x1b600281310c3a 0x18419580451032 0x112c2b6855f0002) (w 0x158400785650096 0x5c40c40458032 0x1594025844b00c2 0xec03c4017801e)) (q (w 0x112c02288190077 0x642b080610096 0x1162af800f0aca 0x63a01bc005006d) (w 0xdc0e680738362 0x18440c839b00ea 0x1594025844b0abe 0x1ac40394037801e)))) (q (q (q (w 0x1641cd8561006e 0xde00c8001008a 0x27c17e882b0061 0x112c25188190736) (w 0x642b080610096 0x1142af800f0aca 0x158c023805d006e 0x6b400a829c8063)) (q (w 0x1840c580751036 0x562af800f0aca 0x15d440c80090ca5 0x74c16f82e1035a) (w 0x157c0008061002a 0x1594018804b0896 0x5600c8561001e 0x5400b812d003d))) (q (q (w 0x1842af804b0896 0x6400785650ac2 0xdd200ac05d0062 0x15c18e802b03be) (w 0xe6c02c805b0352 0xdd200bc005032a 0x65440d81350572 0x1a1c0c240378736)) (q (w 0xdc16d805100be 0x3c00a8195002e 0x1c0c00280310002 0x1d12000c563000a) (w 0x2fc019401585d6 0x3c2b28561000e 0x1e09c84770032 0xafa004c0090ba1))))) (q (q (q (q (w 0x14175801510b2 0x2600485ca802b 0x4a200bc0db036a 0xeec05f80f90e4e) (w 0x7e40af80090063 0x4e423b8017013e 0x642b081310c3a 0x27c0da806c8013)) (q (w 0x184004881901b6 0x1594025844b0ac2 0x15b4000801902f2 0x5b200bc55f000e) (w 0xc9c055880b06f6 0x133424585bd0b96 0x196420680270062 0x44c0af84770c3a))) (q (q (w 0x50c00481e7021a 0x7cc0fc81390262 0x15942b0803b00c2 0x157c0038017001e) (w 0x262b680010032 0x5e04781450a5d 0x15bc099817f0ae5 0x2bc2b5808f002e)) (q (w 0x242b4800f0aca 0x9e02480098002 0x1f9a003c0070abd 0x172c2e782770086) (w 0x102c04880108063 0xb94138804f001a 0x1f9c0df8043057e 0x18e42918145040a)))) (q (q (q (w 0x15842b285cb061a 0x128c08d84e50162 0x400c800f0096 0x36002809f00ea) (w 0x4605f814d0369 0x15842b2800d0061 0x64007804b0946 0x27c008809f0002)) (q (w 0x157c2b0856500c2 0x3c013813908ee 0x184037400d8032 0x9c2af800d0063) (w 0x642b0800f0aca 0x18404f8010801b 0x1bc013c00f0aca 0x4e423b80490abe))) (q (q (w 0x4004800d0b7a 0x1584007856500c2 0xe7401e400d8032 0x27c2f880110abe) (w 0x15842b280610012 0x3c09c8477001a 0x1592006c0010032 0x157a008c00f0036)) (q (w 0x2400680490062 0x642b0800f0aca 0x2d400a85d08013 0x225c32180bf0c72) (w 0x81c08a8075010a 0x4e423b80db0032 0x50c32c81310c3a 0x22006c55f0002)))))) (q (q (q (q (q (w 0x15842b6800d06d6 0x1ef4003400d8032 0x1e004800d072a 0x133c081832700d1) (w 0x21ec3dc85d108e6 0x17c405c80bd002a 0x9c076864b0c72 0x36c2b08075013e)) (q (w 0x4c430e813908ee 0x400c81430cb2 0x157c025844b1032 0x241d1856d06d6) (w 0x1584007856500c2 0x3600380b10032 0x1e5a00ac3950f79 0x1ec1c8819d06ae))) (q (q (w 0x6e0848395028a 0x135c2548149025d 0x6640c9887b0f72 0x404131807d010a) (w 0x1ac00d85cf04ee 0xc342f885230212 0x13d42588477004e 0xe8c08d804b0272)) (q (w 0x1584007856500c2 0x542af80b10032 0x24003800d0002 0xc42b2400780ea) (w 0x6400dc561001e 0x3400a855f000e 0x1e2b185690012 0x784138805f0a39)))) (q (q (q (w 0x1c2c985970016 0x128c2b0856500c2 0x400c800f0096 0xc6c17083668013) (w 0xb8416d400d800a 0x87c378802b0d16 0xebc006827104c6 0x15842b28061000e)) (q (w 0x64007804b0962 0x9c40d8552802b 0xbc0f3807500ee 0x15842b28061000e) (w 0x3c098847b0012 0x52004c0010032 0x56004855f073a 0x67c093801902a1))) (q (q (w 0x140124031800e 0x79c03a881a804b 0x157c012802f05b6 0x541ca81270062) (w 0x3c2b28061000e 0xd200ac0190ac2 0x18444082710016 0x96002804b0896)) (q (w 0x17c403880270b1d 0x4c40f384b108f6 0x1242af802f0096 0x15940308001002a) (w 0x5600c8561001e 0x87c1d7871d0055 0xc6c18e82710fbe 0x9e002804b0962))))) (q (q (q (q (w 0xb6c006c68b0019 0xb7417082df02c6 0x3c2b28561004e 0x157a013c019000e) (w 0x502004c0270012 0xc6c1388135043e 0x12c25882e100ca 0x1c00c80150002)) (q (w 0x9e002800f0aca 0x1a1c16f868d0d11 0x6a402f805102c6 0x5400483a1000e) (w 0x14013800f0002 0x77c3bd81408013 0xc6c18e802b04e2 0x3200ac0050032))) (q (q (w 0x2416d801505ba 0x12c40078565004e 0x2600080070096 0x9c16d81c104b1) (w 0x260038009024e 0x165c29a81f10b35 0x4cc0b4400d8b26 0x5040068347043e)) (q (w 0x220401282710abe 0x12c4004888304b6 0x159403080010096 0x1c00c8561001e) (w 0x8c02a400d800a 0x3428c856b0ade 0x36000800f0aca 0x1840f3816308a5)))) (q (q (q (w 0x158400780790aca 0x51c1a340258032 0x84177801f0abe 0x184025844b004a) (w 0x3c004800d0aca 0x8c00380190ac2 0x15942b0806103ce 0x640068079001e)) (q (w 0x640fa400d8012 0x7e0028215057a 0x159404f80710be1 0x41c07b4021801e) (w 0x74017855f0732 0x161c010801d83ce 0x19c00f804b0962 0x640008561057a))) (q (q (w 0x140068009000e 0x1584030801c8003 0x3400c800f0aca 0x6004800100f2) (w 0x1a5a003c005063d 0x141094009800a 0x360f4855e800b 0x157a00ec86f0abd)) (q (w 0x5c2af401f868e 0x860078564802f 0x12a011c16b0375 0x56c0004025865a) (w 0x5e0578016804f 0x15a2015c15d0001 0x224000402f802e 0xce0b780008063))))))))) (q (q (q (q (w 0x201ac1570001 0x56400040378116 0xf612980008077 0x154a000c48f0001) (w 0x1f5c411855b0022 0x15a400080270156 0x11d400c802f0ac2 0xbe01d83fe804f)) (q (w 0x89c00683b10b69 0x4402685b08077 0x18408081e71052 0x8413b804b097a) (w 0x172c01485b48023 0x1d400680410022 0x9c2b080010042 0x4c001400d805e))) (q (q (w 0x8400085c7005a 0x17042e285bd0b5e 0x9c0178075001a 0x7fc0d04003802e) (w 0x2c0cd810b0356 0x16fc427819703ca 0x16bc010806100a6 0xc2bf85c10b7a)) (q (w 0xe00c8475004e 0x2e00f81a9028d 0x2c05482c30029 0x12c2588031007e) (w 0xc00084750042 0x43c423400b8056 0xb0c0fd80e5019a 0x34400383d7087a)))) (q (q (q (w 0x9c413a82a11052 0xe401d80250246 0x11d400080610016 0x1584010800f0006) (w 0x46c27e84f509ca 0x4e4277815509a6 0x2ca005c02b00ea 0x74c00e823b0d02)) (q (w 0x5411d8134801b 0x11d4010804b0962 0x3c029800b001a 0xd2005c02b0006) (w 0x2e00580370066 0x6dc10b839305b5 0xf400380d10cf2 0x19e400482da801b))) (q (q (w 0x3414d829f0ce6 0x40114009807a 0x2c23a80d1000e 0x136401240018006) (w 0x40048271053e 0x3c01080030016 0x14400282da8003 0x3c0d14005807a)) (q (w 0x11d40008003000a 0x6c03180190016 0xc802b00ea 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h96 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90) u114 114)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u50 := (R u81 Z4003 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have good : Claims4 f s2498365 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u39 Z2016 39),Z3111,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z632 15),Z2240,Z3591,(R u15 Z632 15)⟩,⟨Z1201,Z2379,Z3875,Z1201⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2767,Z4044,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u15 Z308 15),Z2065,(R (R Z3224 u125 125) u128 128),(R u15 Z308 15)⟩,⟨(R u16 (R u15 Z729 15) 16),Z2269,Z3684,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u18 Z1303 18),(R (R Z2487 u80 80) u128 128),Z3909,(R u18 Z1303 18)⟩,⟨(R (R (R Z1794 u67 67) u97 97) u103 103),(R Z2855 u103 103),Z4115,(R (R (R Z1794 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u1 Z423 1),Z2117,Z3325,(R u1 Z423 1)⟩,⟨Z936,(R Z2328 u125 125),Z3745,Z936⟩,⟨(R u96 Z1426 96),Z2652,Z3936,(R u96 Z1426 96)⟩,⟨(R u39 Z1854 39),(R Z2911 u128 128),Z4137,(R u39 Z1854 39)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2191 u47 47) u59 59),Z3496,(R u15 Z531 15)⟩,⟨(R u18 Z1087 18),Z2359,Z3809,(R u18 Z1087 18)⟩,⟨Z1507,Z2707,(R u81 Z3984 81),Z1507⟩,⟨(R u98 Z1936 98),Z2978,Z4165,(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨Z113,(R u39 Z2021 39),(R (R Z3120 u123 123) u128 128),Z113⟩,⟨Z654,Z2254,Z3596,Z654⟩,⟨(R u96 Z1228 96),(R u127 Z2420 127),Z3881,(R u96 Z1228 96)⟩,⟨(R u98 Z1735 98),Z2782,Z4048,(R u98 Z1735 98)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z2077,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2294,Z3706,(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3916,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 Z1802 34),(R Z2881 u55 55),Z4121,(R u34 Z1802 34)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u34 Z2128 34),Z3335,(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨(R u18 Z972 18),Z2333,Z3763,(R u18 Z972 18)⟩,⟨Z1447,Z2664,Z3944,Z1447⟩,⟨(R u39 Z1868 39),(R (R Z2934 u59 59) u61 61),Z4153,(R u39 Z1868 39)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z2197,Z3538,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨Z1141,Z2364,Z3830,Z1141⟩,⟨Z1520,(R (R Z2726 u55 55) u61 61),(R u81 Z4000 81),Z1520⟩,⟨(R u98 Z1944 98),Z2997,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z2052,(R Z3198 u61 61),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨Z715,Z2258,Z3620,Z715⟩,⟨Z1242,(R u16 Z2448 16),Z3885,Z1242⟩,⟨Z1746,(R (R Z2804 u86 86) u114 114),Z4056,Z1746⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),(R Z2088 u33 33),(R u63 Z3266 63),(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R Z2302 u47 47) u61 61),Z3722,(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3922,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z2895,Z4127,(R u98 Z1828 98)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z2151 98),Z3349,(R u15 Z518 15)⟩,⟨(R u18 Z985 18),Z2339,Z3787,(R u18 Z985 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2678,Z3952,(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R (R Z1901 u69 69) u97 97) u103 103),(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125),Z4157,(R (R (R Z1901 u69 69) u97 97) u103 103)⟩⟩,⟨⟨(R Z614 u80 80),Z2223,Z3543,(R Z614 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2369,Z3848,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1530 96),(R (R Z2750 u85 85) u125 125),(R u81 Z4012 81),(R u96 Z1530 96)⟩,⟨(R u39 Z1971 39),Z3071,(R u39 Z1971 39),(R u39 Z1971 39)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2056,Z3220,(R u1 Z213 1)⟩,⟨(R Z721 u80 80),Z2265,Z3641,(R Z721 u80 80)⟩,⟨Z1254,(R Z2482 u128 128),(R u81 Z3899 81),Z1254⟩,⟨(R u39 Z1764 39),(R u127 Z2841 127),Z4062,(R u39 Z1764 39)⟩⟩,⟨⟨(R Z401 u80 80),Z2102,(R u63 Z3272 63),(R Z401 u80 80)⟩,⟨Z922,Z2320,Z3737,Z922⟩,⟨Z1402,(R (R (R Z2644 u83 83) u113 113) u123 123),Z3930,Z1402⟩,⟨(R u98 Z1839 98),(R Z2906 u128 128),Z4131,(R u98 Z1839 98)⟩⟩,⟨⟨(R u15 Z524 15),(R u98 Z2161 98),Z3467,(R u15 Z524 15)⟩,⟨Z1037,Z2351,Z3799,Z1037⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R Z2696 u84 84) u114 114),Z3958,(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1911 34),Z2968,Z4161,(R u34 Z1911 34)⟩⟩,⟨⟨(R u15 Z622 15),Z2230,Z3577,(R u15 Z622 15)⟩,⟨Z1182,Z2375,Z3866,Z1182⟩,⟨(R u96 Z1643 96),Z2755,Z4034,(R u96 Z1643 96)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3092 u59 59),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u39 Z2017 39),Z3113,(R u1 Z100 1)⟩,⟨(R u15 Z633 15),Z2242,Z3593,(R u15 Z633 15)⟩,⟨(R Z1208 u32 32),Z2380,Z3877,(R Z1208 u32 32)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2768,Z4045,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z2067,(R (R Z3225 u125 125) u128 128),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z735 15),Z2273,Z3686,(R u15 Z735 15)⟩,⟨(R u18 Z1306 18),Z2499,Z3912,(R u18 Z1306 18)⟩,⟨(R (R (R Z1795 u67 67) u97 97) u103 103),Z2859,Z4118,(R (R (R Z1795 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z2119 34),Z3327,(R u1 Z424 1)⟩,⟨Z937,Z2329,Z3756,Z937⟩,⟨(R u96 Z1427 96),Z2653,Z3938,(R u96 Z1427 96)⟩,⟨(R u39 Z1855 39),Z2912,Z4138,(R u39 Z1855 39)⟩⟩,⟨⟨Z548,(R (R Z2193 u47 47) u59 59),Z3505,Z548⟩,⟨(R u18 Z1089 18),Z2361,Z3813,(R u18 Z1089 18)⟩,⟨Z1509,(R (R Z2721 u55 55) u61 61),(R u81 Z3986 81),Z1509⟩,⟨(R u98 Z1937 98),(R Z2989 u50 50),Z4166,(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨Z146,Z2025,(R (R Z3122 u123 123) u128 128),Z146⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z2255,Z3603,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2430 u79 79) u103 103),Z3882,(R (R Z1231 u84 84) u86 86)⟩,⟨(R u98 Z1736 98),Z2787,Z4049,(R u98 Z1736 98)⟩⟩,⟨⟨(R u15 Z317 15),Z2080,(R u127 Z3260 127),(R u15 Z317 15)⟩,⟨(R u16 (R u15 Z781 15) 16),(R (R Z2297 u47 47) u61 61),Z3718,(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2594,Z3917,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 Z1810 34),(R Z2883 u55 55),Z4122,(R u34 Z1810 34)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u90 90),(R u34 Z2131 34),Z3337,(R (R (R Z510 u66 66) u73 73) u90 90)⟩,⟨(R u18 Z974 18),Z2335,Z3765,(R u18 Z974 18)⟩,⟨Z1455,Z2665,Z3945,Z1455⟩,⟨Z1872,(R (R Z2935 u59 59) u61 61),Z4154,Z1872⟩⟩,⟨⟨Z594,(R Z2217 u123 123),Z3539,Z594⟩,⟨(R (R Z1151 u31 31) u55 55),Z2365,Z3832,(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1521 u32 32),(R (R Z2747 u113 113) u125 125),(R u81 Z4006 81),(R Z1521 u32 32)⟩,⟨(R u98 Z1948 98),(R (R Z3015 u90 90) u114 114),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2053,(R Z3199 u61 61),(R u1 Z205 1)⟩,⟨Z716,Z2259,Z3632,Z716⟩,⟨Z1247,(R u16 Z2450 16),Z3886,Z1247⟩,⟨(R u39 Z1751 39),(R (R Z2805 u86 86) u114 114),Z4059,(R u39 Z1751 39)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),(R Z2089 u33 33),(R u63 Z3267 63),(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u16 Z788 16),Z2307,Z3724,(R u16 Z788 16)⟩,⟨Z1394,(R (R Z2620 u55 55) u59 59),Z3923,Z1394⟩,⟨(R u98 Z1836 98),Z2898,Z4128,(R u98 Z1836 98)⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z2154 98),Z3445,(R u15 Z519 15)⟩,⟨Z1025,Z2341,Z3789,Z1025⟩,⟨(R (R Z1471 u31 31) u61 61),Z2679,Z3955,(R (R Z1471 u31 31) u61 61)⟩,⟨Z1905,(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125),Z4158,Z1905⟩⟩,⟨⟨(R Z617 u80 80),Z2224,Z3545,(R Z617 u80 80)⟩,⟨(R (R (R Z1176 u83 83) u85 85) u95 95),Z2370,Z3854,(R (R (R Z1176 u83 83) u85 85) u95 95)⟩,⟨Z1536,(R (R (R Z2751 u85 85) u113 113) u125 125),(R u81 Z4014 81),Z1536⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3085,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z288,Z2057,Z3221,Z288⟩,⟨(R Z723 u80 80),Z2266,Z3680,(R Z723 u80 80)⟩,⟨(R u18 Z1290 18),(R (R Z2484 u80 80) u128 128),Z3901,(R u18 Z1290 18)⟩,⟨(R u39 Z1765 39),(R u127 Z2843 127),Z4063,(R u39 Z1765 39)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2112 u73 73) u97 97),Z3317,(R Z404 u80 80)⟩,⟨Z924,(R Z2323 u125 125),Z3738,Z924⟩,⟨Z1403,(R (R Z2645 u83 83) u123 123),Z3931,Z1403⟩,⟨(R u98 Z1841 98),(R Z2907 u128 128),Z4132,(R u98 Z1841 98)⟩⟩,⟨⟨(R u15 Z525 15),Z2170,Z3488,(R u15 Z525 15)⟩,⟨Z1038,Z2356,Z3800,Z1038⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z3959,(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨(R u34 Z1916 34),Z2969,Z4162,(R u34 Z1916 34)⟩⟩,⟨⟨Z628,Z2231,Z3579,Z628⟩,⟨Z1186,Z2376,Z3868,Z1186⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2757,Z4039,(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2011,(R Z3093 u59 59),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u39 Z2019 39),(R (R Z3118 u123 123) u128 128),(R u1 Z103 1)⟩,⟨(R u15 Z634 15),Z2250,Z3594,(R u15 Z634 15)⟩,⟨(R u96 Z1216 96),(R u127 Z2411 127),Z3879,(R u96 Z1216 96)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2778 u50 50),Z4046,(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u39 Z310 39),Z2070,(R (R Z3226 u125 125) u128 128),(R u39 Z310 39)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2276,Z3688,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3913,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1799,Z2871,Z4119,Z1799⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z2122 34),Z3328,(R u1 Z426 1)⟩,⟨(R Z940 u17 17),Z2331,Z3758,(R Z940 u17 17)⟩,⟨(R u96 Z1439 96),Z2655,Z3939,(R u96 Z1439 96)⟩,⟨(R u39 Z1866 39),Z2922,Z4139,(R u39 Z1866 39)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z2195 u47 47) u59 59),Z3525,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1129,Z2362,Z3826,Z1129⟩,⟨Z1510,(R (R Z2722 u55 55) u61 61),(R u81 Z3996 81),Z1510⟩,⟨(R u98 Z1942 98),Z2992,Z4167,(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨Z185,Z2028,Z3177,Z185⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z2256,Z3604,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨Z1236,Z2435,Z3883,Z1236⟩,⟨(R u98 Z1739 98),Z2793,Z4054,(R u98 Z1739 98)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z2083,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z2299 u47 47) u61 61),Z3719,(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3918,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R u34 Z1811 34),(R Z2884 u55 55),Z4123,(R u34 Z1811 34)⟩⟩,⟨⟨Z512,(R u98 Z2145 98),Z3339,Z512⟩,⟨(R u18 Z981 18),Z2337,Z3773,(R u18 Z981 18)⟩,⟨Z1464,(R Z2670 u50 50),Z3950,Z1464⟩,⟨Z1886,(R (R Z2938 u59 59) u61 61),Z4155,Z1886⟩⟩,⟨⟨Z605,(R Z2219 u123 123),Z3540,Z605⟩,⟨(R (R Z1153 u31 31) u55 55),Z2367,Z3835,(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1526 u32 32),(R (R (R Z2748 u85 85) u113 113) u125 125),(R u81 Z4008 81),(R Z1526 u32 32)⟩,⟨(R u98 Z1949 98),(R (R Z3016 u90 90) u114 114),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2054,(R Z3200 u61 61),(R u1 Z211 1)⟩,⟨(R Z718 u80 80),Z2261,Z3635,(R Z718 u80 80)⟩,⟨Z1248,(R Z2456 u47 47),Z3895,Z1248⟩,⟨Z1754,(R u127 Z2834 127),Z4060,Z1754⟩⟩,⟨⟨Z398,Z2093,(R u63 Z3269 63),Z398⟩,⟨(R u16 Z792 16),Z2309,Z3733,(R u16 Z792 16)⟩,⟨Z1397,(R (R Z2641 u113 113) u123 123),Z3924,Z1397⟩,⟨(R u98 Z1837 98),Z2901,Z4129,(R u98 Z1837 98)⟩⟩,⟨⟨Z521,(R u98 Z2157 98),Z3462,Z521⟩,⟨Z1027,Z2343,Z3792,Z1027⟩,⟨(R (R Z1473 u31 31) u61 61),Z2681,Z3956,(R (R Z1473 u31 31) u61 61)⟩,⟨(R u34 Z1906 34),Z2965,Z4159,(R u34 Z1906 34)⟩⟩,⟨⟨Z618,Z2226,Z3574,Z618⟩,⟨(R (R (R Z1177 u83 83) u85 85) u95 95),Z2371,Z3858,(R (R (R Z1177 u83 83) u85 85) u95 95)⟩,⟨(R u96 Z1542 96),(R (R (R Z2752 u85 85) u113 113) u125 125),(R u81 Z4016 81),(R u96 Z1542 96)⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3086,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z300,(R Z2060 u103 103),Z3222,Z300⟩,⟨(R u16 (R u15 Z725 15) 16),Z2267,Z3682,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u18 Z1293 18),(R (R Z2485 u80 80) u128 128),Z3902,(R u18 Z1293 18)⟩,⟨Z1766,(R u127 Z2847 127),Z4064,Z1766⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2114 u73 73) u97 97),Z3318,(R Z405 u80 80)⟩,⟨Z934,(R Z2325 u125 125),Z3739,Z934⟩,⟨Z1404,(R (R (R Z2646 u83 83) u113 113) u123 123),Z3934,Z1404⟩,⟨Z1850,(R Z2909 u128 128),Z4135,Z1850⟩⟩,⟨⟨(R u15 Z529 15),Z2172,Z3489,(R u15 Z529 15)⟩,⟨Z1039,Z2357,Z3803,Z1039⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z3960,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1922 34),Z2971,Z4163,(R u34 Z1922 34)⟩⟩,⟨⟨(R u15 Z630 15),Z2233,Z3582,(R u15 Z630 15)⟩,⟨Z1189,Z2377,Z3873,Z1189⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2761,Z4040,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u39 Z2013 39),(R Z3094 u59 59),(R u39 Z2013 39),(R u39 Z2013 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R u39 Z2020 39),(R (R Z3119 u123 123) u128 128),(R u1 Z104 1)⟩,⟨Z643,Z2253,Z3595,Z643⟩,⟨(R u96 Z1217 96),(R u127 Z2414 127),Z3880,(R u96 Z1217 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,Z4047,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u15 Z314 15),Z2076,(R (R Z3227 u125 125) u128 128),(R u15 Z314 15)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2281,Z3697,(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3914,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 Z1801 34),(R Z2880 u55 55),Z4120,(R u34 Z1801 34)⟩⟩,⟨⟨Z498,(R u34 Z2125 34),Z3333,Z498⟩,⟨(R u18 Z971 18),Z2332,Z3762,(R u18 Z971 18)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2656,(R u81 Z3942 81),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u39 Z1867 39),(R (R Z2933 u59 59) u61 61),Z4140,(R u39 Z1867 39)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z2196 u47 47) u59 59),Z3536,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1130,Z2363,Z3829,Z1130⟩,⟨Z1519,(R (R Z2724 u55 55) u61 61),(R u81 Z3998 81),Z1519⟩,⟨(R u98 Z1943 98),Z2994,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z2051,Z3194,(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z671,Z2257,Z3613,Z671⟩,⟨Z1239,Z2446,Z3884,Z1239⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2802 u86 86) u114 114),Z4055,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z2086 u33 33),(R u63 Z3265 63),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u16 (R u15 Z784 15) 16),(R (R Z2300 u47 47) u61 61),Z3721,(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z2616 u55 55) u59 59),(R u81 Z3921 81),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z2891,Z4124,(R u98 Z1826 98)⟩⟩,⟨⟨Z516,(R u98 Z2148 98),Z3341,Z516⟩,⟨(R u18 Z983 18),Z2338,Z3774,(R u18 Z983 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2673 u50 50),Z3951,(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R (R Z1900 u69 69) u97 97) u103 103),(R (R (R Z2959 u113 113) u123 123) u125 125),Z4156,(R (R (R Z1900 u69 69) u97 97) u103 103)⟩⟩,⟨⟨Z607,(R Z2221 u123 123),Z3542,Z607⟩,⟨(R (R Z1154 u31 31) u55 55),Z2368,Z3837,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 Z1529 96),(R (R Z2749 u85 85) u113 113),(R u81 Z4010 81),(R u96 Z1529 96)⟩,⟨(R u39 Z1962 39),(R (R Z3017 u90 90) u114 114),(R u39 Z1962 39),(R u39 Z1962 39)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2055,(R Z3201 u61 61),(R u1 Z212 1)⟩,⟨(R Z720 u80 80),Z2262,Z3639,(R Z720 u80 80)⟩,⟨Z1251,Z2472,Z3896,Z1251⟩,⟨(R u39 Z1763 39),(R u127 Z2837 127),Z4061,(R u39 Z1763 39)⟩⟩,⟨⟨(R Z400 u80 80),Z2096,(R u63 Z3270 63),(R Z400 u80 80)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2317,Z3735,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1398,(R (R (R Z2642 u83 83) u113 113) u123 123),Z3929,Z1398⟩,⟨(R u98 Z1838 98),Z2904,Z4130,(R u98 Z1838 98)⟩⟩,⟨⟨Z522,(R u98 Z2160 98),Z3465,Z522⟩,⟨Z1032,Z2345,Z3793,Z1032⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z2690,Z3957,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1910 34),Z2966,Z4160,(R u34 Z1910 34)⟩⟩,⟨⟨(R u15 Z621 15),Z2229,Z3575,(R u15 Z621 15)⟩,⟨(R (R Z1179 u85 85) u95 95),Z2374,Z3861,(R (R Z1179 u85 85) u95 95)⟩,⟨(R (R Z1551 u86 86) u90 90),Z2753,Z4032,(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3087,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨Z306,Z2064,Z3223,Z306⟩,⟨(R u16 (R u15 Z726 15) 16),Z2268,Z3683,(R u16 (R u15 Z726 15) 16)⟩,⟨(R u18 Z1299 18),(R (R Z2486 u80 80) u128 128),Z3908,(R u18 Z1299 18)⟩,⟨Z1780,(R u127 Z2850 127),Z4114,Z1780⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2115 u73 73) u97 97),Z3321,(R u1 Z421 1)⟩,⟨Z935,(R Z2326 u125 125),Z3741,Z935⟩,⟨(R Z1415 u32 32),Z2647,Z3935,(R Z1415 u32 32)⟩,⟨Z1852,(R Z2910 u128 128),Z4136,Z1852⟩⟩,⟨⟨(R u15 Z530 15),Z2174,Z3495,(R u15 Z530 15)⟩,⟨(R Z1046 u17 17),Z2358,Z3806,(R Z1046 u17 17)⟩,⟨Z1500,Z2700,(R u81 Z3982 81),Z1500⟩,⟨(R u98 Z1932 98),Z2977,Z4164,(R u98 Z1932 98)⟩⟩,⟨⟨(R u15 Z631 15),Z2235,Z3589,(R u15 Z631 15)⟩,⟨Z1192,Z2378,Z3874,Z1192⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2762,Z4041,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R u39 Z2014 39),(R Z3096 u59 59),(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
