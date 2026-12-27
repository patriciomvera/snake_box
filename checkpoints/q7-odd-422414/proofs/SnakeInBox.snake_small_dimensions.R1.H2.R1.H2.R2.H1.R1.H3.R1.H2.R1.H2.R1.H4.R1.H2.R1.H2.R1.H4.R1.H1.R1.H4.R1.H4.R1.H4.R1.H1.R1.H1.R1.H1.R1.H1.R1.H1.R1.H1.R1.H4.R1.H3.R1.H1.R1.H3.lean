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
private def s2576589 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 194621209362531) (lf 138553095848026) (lf 141838208024582)) (node (lf 127005875364007) (lf 68727597867123) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136297) (lf 3473723) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241853525) (lf 102264782405656) (lf 6241853525) (lf 6241853525))) (node (node (lf 3691192343) (lf 16108036326) (lf 136355548954736) (lf 3691192343)) (node (lf 4094042157) (lf 14020102025498824900668) (lf 4094042157) (lf 4094042157)) (node (lf 102816351084699) (lf 3440987) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 123155772080156) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 3959660571) (lf 68727060930637) (lf 3959660571) (lf 3959660571)) (node (lf 62125695688749) (lf 3187075) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617973936) (lf 3309941) (lf 12617973936) (lf 12617973936)) (node (lf 14765744282) (lf 138550679928886) (lf 14765744282) (lf 14765744282))) (node (node (lf 157231907782670) (lf 13577380161131920359472) (lf 157231907782670) (lf 157231907782670)) (node (lf 133603213631667) (lf 3178789) (lf 133603213631667) (lf 133603213631667)) (node (lf 183623811153934) (lf 83572547584016) (lf 183623811153934) (lf 183623811153934)) (node (lf 138553499295900) (lf 1982578) (lf 138553499295900) (lf 138553499295900)))) (node (node (node (lf 5033517067) (lf 1612345848116297766) (lf 133055940280416) (lf 5033517067)) (node (lf 3825541159) (lf 16980582645) (lf 3825541159) (lf 3825541159)) (node (lf 12416639129) (lf 3178821) (lf 12416639129) (lf 12416639129)) (node (lf 1540279456911376406) (lf 123155503644696) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 5838659591) (lf 1630362445917470762) (lf 138555109113976) (lf 5838659591)) (node (lf 25841409253391) (lf 139104597278908) (lf 25841409253391) (lf 25841409253391)) (node (lf 1548349) (lf 3375457) (lf 1548349) (lf 1548349)) (node (lf 136354006220952) (lf 133051376877596) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 6107127827) (lf 16913375466) (lf 6107127827) (lf 6107127827)) (node (lf 11879702673) (lf 3350935) (lf 11879702673) (lf 11879702673)) (node (lf 178126521466952) (lf 3449251) (lf 178126521466952) (lf 178126521466952)) (node (lf 53332555816989) (lf 123157785346106) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 204817) (lf 1085498367919390896) (lf 204817) (lf 204817)) (node (lf 2007219) (lf 3408175) (lf 2007219) (lf 2007219)) (node (lf 7583965261) (lf 1179664) (lf 7583965261) (lf 7583965261)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)))) (node (node (node (lf 3154255887) (lf 130857454854310) (lf 131956831289446) (lf 3154255887)) (node (lf 58827831877675) (lf 13872528070710125199416) (lf 58827831877675) (lf 58827831877675)) (node (lf 2039993) (lf 3490127) (lf 2039993) (lf 2039993)) (node (lf 1777753) (lf 133051108442136) (lf 1777753) (lf 1777753))) (node (node (lf 14362542231) (lf 15973843179) (lf 14362542231) (lf 14362542231)) (node (lf 1360112928808026126) (lf 1949918) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12685107357) (lf 3424615) (lf 12685107357) (lf 12685107357)) (node (lf 1558296054712647706) (lf 136351119769646) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 85232590957988797898440714) (lf 16175194287) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 131953275027600) (lf 3547567) (lf 131953275027600) (lf 131953275027600)) (node (lf 6107537483) (lf 3416479) (lf 6107537483) (lf 6107537483)) (node (lf 68725987057749) (lf 136351925076026) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 6509764625) (lf 1666395641519816786) (lf 6509764625) (lf 6509764625)) (node (lf 2007229) (lf 3522863) (lf 2007229) (lf 2007229)) (node (lf 7583965201) (lf 128652524994576) (lf 7583965201) (lf 7583965201)) (node (lf 12987084341976316444752) (lf 136353804124246) (lf 12987084341976316444752) (lf 12987084341976316444752)))) (node (node (node (lf 122887) (lf 66528037642343) (lf 131957099724906) (lf 122887)) (node (lf 12483674283) (lf 136905573990584) (lf 12483674283) (lf 12483674283)) (node (lf 1414163272303001626) (lf 3424599) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 66526963769431) (lf 102265050841116) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 828746454143238280) (lf 15973834922) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1071953480082866342) (lf 8658034801) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 2072765) (lf 3457393) (lf 2072765) (lf 2072765)) (node (lf 14899970267) (lf 119858981978166) (lf 14899970267) (lf 14899970267))) (node (node (lf 121508719730843) (lf 1974385) (lf 121508719730843) (lf 121508719730843)) (node (lf 63225610002451) (lf 3440927) (lf 63225610002451) (lf 63225610002451)) (node (lf 12175328519691929477130) (lf 3441023) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 139103322218715) (lf 1835104) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 30239724199943) (lf 16376553650) (lf 30239724199943) (lf 30239724199943)) (node (lf 1396146124410372118) (lf 3506487) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 50033618214931) (lf 138548129792016) (lf 50033618214931) (lf 50033618214931)) (node (lf 123709958095056) (lf 128657491050586) (lf 123709958095056) (lf 123709958095056))))) (node (node (node (node (lf 4765048839) (lf 194621209395299) (lf 126458870415456) (lf 4765048839)) (node (lf 12215238823) (lf 1675405039932162132) (lf 12215238823) (lf 12215238823)) (node (lf 66524279136281) (lf 3522875) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587207) (lf 1245208) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 5838675991) (lf 16644964585) (lf 138554572243056) (lf 5838675991)) (node (lf 1433647) (lf 14020102025498824769596) (lf 1433647) (lf 1433647)) (node (lf 103366643826858) (lf 3490139) (lf 103366643826858) (lf 103366643826858)) (node (lf 136904298930391) (lf 126454307012636) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 6107144219) (lf 68727060930605) (lf 6107144219) (lf 6107144219)) (node (lf 62125695688745) (lf 3227907) (lf 62125695688745) (lf 62125695688745)) (node (lf 1540280) (lf 3252619) (lf 1540280) (lf 1540280)) (node (lf 14899962010) (lf 1523770) (lf 14899962010) (lf 14899962010))) (node (node (lf 237593) (lf 132507192107185) (lf 237593) (lf 237593)) (node (lf 1515699) (lf 3326245) (lf 1515699) (lf 1515699)) (node (lf 183623811121166) (lf 85771570872336) (lf 183623811121166) (lf 183623811121166)) (node (lf 15101321435) (lf 2031736) (lf 15101321435) (lf 15101321435)))) (node (node (node (lf 1171471) (lf 1612345848116068390) (lf 136354475212896) (lf 1171471)) (node (lf 7046897705) (lf 66528306077785) (lf 7046897705) (lf 7046897705)) (node (lf 12416639129) (lf 3342661) (lf 12416639129) (lf 12416639129)) (node (lf 1540278906820018198) (lf 126454038577176) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 5838921751) (lf 1630362445917274154) (lf 5838921751) (lf 5838921751)) (node (lf 1360113478899417126) (lf 139104060407996) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 68723570860077) (lf 3514795) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398278171) (lf 136349911810076) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 3959644171) (lf 16913400045) (lf 3959644171) (lf 3959644171)) (node (lf 16174686383) (lf 3449251) (lf 16174686383) (lf 16174686383)) (node (lf 5839069255) (lf 3187075) (lf 5839069255) (lf 5839069255)) (node (lf 68725718605909) (lf 126456320278586) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 794649) (lf 1990771) (lf 794649) (lf 794649)) (node (lf 1548473) (lf 3440943) (lf 1548473) (lf 1548473)) (node (lf 7583965257) (lf 119856431841296) (lf 7583965257) (lf 7583965257)) (node (lf 6510321753) (lf 126458199326806) (lf 6510321753) (lf 6510321753)))) (node (node (node (lf 3154239499) (lf 15571148966) (lf 133056342933606) (lf 3154239499)) (node (lf 32438747488267) (lf 13872528070710125068344) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711622809) (lf 3293523) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 136349643374616) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1253401) (lf 130857723322538) (lf 1253401) (lf 1253401)) (node (lf 97318524510375) (lf 8658067577) (lf 97318524510375) (lf 97318524510375)) (node (lf 16980091067) (lf 3391851) (lf 16980091067) (lf 16980091067)) (node (lf 1558296054712582170) (lf 138550143057966) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 120409073885339) (lf 16040943847) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466419) (lf 3383707) (lf 1466419) (lf 1466419)) (node (lf 7181393995) (lf 3359103) (lf 7181393995) (lf 7181393995)) (node (lf 68725987057741) (lf 138550948364346) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 19596148776) (lf 1666395641519685682) (lf 19596148776) (lf 19596148776)) (node (lf 1499191) (lf 3178801) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 131951059927056) (lf 132506252353681) (lf 132506252353681)) (node (lf 123710025179345) (lf 138552827412566) (lf 123710025179345) (lf 123710025179345)))) (node (node (node (lf 385039) (lf 66528037642313) (lf 133056611369066) (lf 385039)) (node (lf 15704899755) (lf 136904768684216) (lf 15704899755) (lf 15704899755)) (node (lf 1414163272302936090) (lf 3490135) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332287348761) (lf 1277980) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 972878684850667668) (lf 1941613) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1071953480082866318) (lf 8658034785) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16980091037) (lf 3482023) (lf 16980091037) (lf 16980091037)) (node (lf 122060556427418) (lf 123157516910646) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 221207) (lf 13577380161132188991568) (lf 221207) (lf 221207)) (node (lf 12550856883) (lf 3473695) (lf 12550856883) (lf 12550856883)) (node (lf 6241755211) (lf 3473791) (lf 6241755211) (lf 6241755211)) (node (lf 123709890977949) (lf 1884262) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 56628540203047) (lf 16376553650) (lf 56628540203047) (lf 56628540203047)) (node (lf 101167352135846) (lf 3522871) (lf 101167352135846) (lf 101167352135846)) (node (lf 12470512453668838203410) (lf 85772107743256) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 123709958062288) (lf 131956025983066) (lf 123709958062288) (lf 123709958062288))))) (node (node (node (node (lf 1179785) (lf 1892455) (lf 128657893703776) (lf 1179785)) (node (lf 15436464295) (lf 16712114419) (lf 15436464295) (lf 15436464295)) (node (lf 1405154423445192728) (lf 3350935) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1540279456911474758) (lf 117657945423896) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 47832447000599) (lf 1925227) (lf 136355683172466) (lf 47832447000599)) (node (lf 26941189349415) (lf 14020102025498287898684) (lf 26941189349415) (lf 26941189349415)) (node (lf 103366643826842) (lf 3539291) (lf 103366643826842) (lf 103366643826842)) (node (lf 123709622509721) (lf 128653330300956) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 50031738724379) (lf 139104396091627) (lf 50031738724379) (lf 50031738724379)) (node (lf 62125695688721) (lf 3293443) (lf 62125695688721) (lf 62125695688721)) (node (lf 1540272) (lf 3375481) (lf 1540272) (lf 1540272)) (node (lf 1810525) (lf 117660227125306) (lf 1810525) (lf 1810525))) (node (node (lf 237585) (lf 132507057856689) (lf 237585) (lf 237585)) (node (lf 1548467) (lf 3309863) (lf 1548467) (lf 1548467)) (node (lf 183623408467982) (lf 100065222246416) (lf 183623408467982) (lf 183623408467982)) (node (lf 15101321431) (lf 2064508) (lf 15101321431) (lf 15101321431)))) (node (node (node (lf 3154255887) (lf 15973810407) (lf 138553498501216) (lf 3154255887)) (node (lf 1400875) (lf 66528306077753) (lf 1400875) (lf 1400875)) (node (lf 16711622839) (lf 3162443) (lf 16711622839) (lf 16711622839)) (node (lf 14899937495) (lf 128653061865496) (lf 14899937495) (lf 14899937495))) (node (node (lf 118209782161559) (lf 1630361895557480490) (lf 118209782161559) (lf 118209782161559)) (node (lf 1360113478899417102) (lf 3129472) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 68723570860061) (lf 3309923) (lf 68723570860061) (lf 68723570860061)) (node (lf 50033349713947) (lf 138548935098396) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 6107127819) (lf 16175194347) (lf 6107127819) (lf 6107127819)) (node (lf 132503030849681) (lf 3482023) (lf 132503030849681) (lf 132503030849681)) (node (lf 6912925767) (lf 3375485) (lf 6912925767) (lf 6912925767)) (node (lf 68725718605901) (lf 131953878499386) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 794641) (lf 64329148424243) (lf 794641) (lf 794641)) (node (lf 2007225) (lf 3457327) (lf 2007225) (lf 2007225)) (node (lf 7584096337) (lf 123154966773776) (lf 7584096337) (lf 7584096337)) (node (lf 6510321745) (lf 128657222615126) (lf 6510321745) (lf 6510321745)))) (node (node (node (lf 122891) (lf 15973802150) (lf 136354877866086) (lf 122891)) (node (lf 58827831894059) (lf 13872528070709319761976) (lf 58827831894059) (lf 58827831894059)) (node (lf 32439015923739) (lf 3342675) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 138548666662936) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 5972893719) (lf 130857723322538) (lf 5972893719) (lf 5972893719)) (node (lf 131403519221927) (lf 8658067569) (lf 131403519221927) (lf 131403519221927)) (node (lf 16980091067) (lf 3457387) (lf 16980091067) (lf 16980091067)) (node (lf 1558295504352788506) (lf 1490998) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 12483526811) (lf 16040943791) (lf 12483526811) (lf 12483526811)) (node (lf 32439284424723) (lf 3244315) (lf 32439284424723) (lf 32439284424723)) (node (lf 6107521035) (lf 3383707) (lf 6107521035) (lf 6107521035)) (node (lf 68725987057693) (lf 1753174) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1368103) (lf 1666395090623021106) (lf 1368103) (lf 1368103)) (node (lf 1396146674501828630) (lf 3408183) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 50033618231379) (lf 133050571571216) (lf 50033618231379) (lf 50033618231379)) (node (lf 1013431976714764496) (lf 123159932829786) (lf 1013431976714764496) (lf 1013431976714764496)))) (node (node (node (lf 5570256915) (lf 66528037642281) (lf 136355146301546) (lf 5570256915)) (node (lf 15704998059) (lf 2072701) (lf 15704998059) (lf 15704998059)) (node (lf 1414162721943142426) (lf 3359067) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882073) (lf 117658213859356) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 972878684850651272) (lf 68727060930667) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1071953480082833550) (lf 8657969249) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12685090993) (lf 3391859) (lf 12685090993) (lf 12685090993)) (node (lf 122060556427418) (lf 133053121708086) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 221199) (lf 13577380161132188991536) (lf 221199) (lf 221199)) (node (lf 16308953267) (lf 3490079) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 3506559) (lf 5033746447) (lf 5033746447)) (node (lf 139103053766813) (lf 1917034) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 56628540137479) (lf 1990834) (lf 56628540137479) (lf 56628540137479)) (node (lf 101167352135830) (lf 3178809) (lf 101167352135830) (lf 101167352135830)) (node (lf 5973385299) (lf 95667712540696) (lf 5973385299) (lf 5973385299)) (node (lf 123709823844560) (lf 133055537627226) (lf 123709823844560) (lf 123709823844560))))) (node (node (node (node (lf 5033385995) (lf 1612345848116297798) (lf 131956428636256) (lf 5033385995)) (node (lf 15436529831) (lf 16980549875) (lf 15436529831) (lf 15436529831)) (node (lf 1515703) (lf 3547567) (lf 1515703) (lf 1515703)) (node (lf 1540279456911474710) (lf 119856968712216) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 5838659603) (lf 59930565173291) (lf 138554706460786) (lf 5838659603)) (node (lf 26941189316623) (lf 139104597409980) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366643761306) (lf 3318163) (lf 103366643761306) (lf 103366643761306)) (node (lf 136904298930329) (lf 131951865233436) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 3959644179) (lf 16108069098) (lf 3959644179) (lf 3959644179)) (node (lf 11216124826914660876304) (lf 3326211) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1507504) (lf 3424633) (lf 1507504) (lf 1507504)) (node (lf 68725987057755) (lf 119859250413626) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 794653) (lf 132507057660081) (lf 794653) (lf 794653)) (node (lf 1466517) (lf 3359023) (lf 1466517) (lf 1466517)) (node (lf 1712209) (lf 102264245534736) (lf 1712209) (lf 1712209)) (node (lf 14967070935) (lf 119861129461846) (lf 14967070935) (lf 14967070935)))) (node (node (node (lf 139279) (lf 130857454854310) (lf 128658296356966) (lf 139279)) (node (lf 32438747504683) (lf 13872528070710125199448) (lf 32438747504683) (lf 32438747504683)) (node (lf 1515673) (lf 3457359) (lf 1515673) (lf 1515673)) (node (lf 14899929238) (lf 131951596797976) (lf 14899929238) (lf 14899929238))) (node (node (lf 12215058583) (lf 131407546245291) (lf 12215058583) (lf 12215058583)) (node (lf 1360113478899384334) (lf 1958111) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1548475) (lf 3342691) (lf 1548475) (lf 1548475)) (node (lf 1558296054712647754) (lf 1425454) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 6107389979) (lf 16175194343) (lf 6107389979) (lf 6107389979)) (node (lf 16174686353) (lf 3514795) (lf 16174686353) (lf 16174686353)) (node (lf 5839052807) (lf 3391869) (lf 5839052807) (lf 5839052807)) (node (lf 68725718605853) (lf 133053390143546) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1946361873) (lf 63228563054643) (lf 1946361873) (lf 1946361873)) (node (lf 1548437) (lf 3506479) (lf 1548437) (lf 1548437)) (node (lf 6510223377) (lf 126453501706256) (lf 6510223377) (lf 6510223377)) (node (lf 6510288977) (lf 133055269191766) (lf 6510288977) (lf 6510288977)))) (node (node (node (lf 3154239495) (lf 1908841) (lf 138553901154406) (lf 3154239495)) (node (lf 129205167055019) (lf 136905574121656) (lf 129205167055019) (lf 129205167055019)) (node (lf 1414163272303001642) (lf 3359063) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 48934106603545) (lf 100066027552796) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 5973155865) (lf 15839617194) (lf 5973155865) (lf 5973155865)) (node (lf 792729753094504590) (lf 8658067553) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1548445) (lf 3375473) (lf 1548445) (lf 1548445)) (node (lf 122610379350171) (lf 117659958689846) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1286173) (lf 16040911023) (lf 1286173) (lf 1286173)) (node (lf 63225878470707) (lf 3408159) (lf 63225878470707) (lf 63225878470707)) (node (lf 58829979607051) (lf 3408255) (lf 58829979607051) (lf 58829979607051)) (node (lf 68725718556701) (lf 1785946) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 30239724216359) (lf 1999091) (lf 30239724216359) (lf 30239724216359)) (node (lf 1396146674501730326) (lf 3424567) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 63228026216531) (lf 136349106503696) (lf 63228026216531) (lf 63228026216531)) (node (lf 123709958095064) (lf 126458467762266) (lf 123709958095064) (lf 123709958095064)))) (node (node (node (lf 1237015) (lf 136905372803303) (lf 133057014022256) (lf 1237015)) (node (lf 128655344124075) (lf 14020102025498824900700) (lf 128655344124075) (lf 128655344124075)) (node (lf 103916399583387) (lf 3391835) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 119857237147676) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1269787) (lf 68726792478765) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 3162371) (lf 1450033) (lf 1450033)) (node (lf 12617973936) (lf 3424627) (lf 12617973936) (lf 12617973936)) (node (lf 122060556427418) (lf 136351656640566) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 1812127759) (lf 13577380161132188794928) (lf 1812127759) (lf 1812127759)) (node (lf 16308986035) (lf 3522847) (lf 16308986035) (lf 16308986035)) (node (lf 183623811153990) (lf 3539327) (lf 183623811153990) (lf 183623811153990)) (node (lf 139103322218653) (lf 1966192) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10847144907794660253702) (lf 2007157) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1515577) (lf 3391803) (lf 1515577) (lf 1515577)) (node (lf 6241820755) (lf 100065759117336) (lf 6241820755) (lf 6241820755)) (node (lf 63229100089443) (lf 136354072559706) (lf 63229100089443) (lf 63229100089443))))))
set_option maxRecDepth 65536 in
private def p2576589 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbae198834905d5 0x10ae20182190815 0xf221a3c349068d 0xd54173442d809e) (w 0x10be10c828e85cf 0x10c61fb804f0795 0xb4e16983530559 0xca4219c35506a5)) (q (w 0x10cc1a24435855a 0xcda21bc2ad0867 0xab4130835306aa 0xb7e16882de86a7) (w 0xcda21cc07b0155 0xd74156443b85ce 0x10fe16e82cf087b 0x110615682d106bd))) (q (q (w 0xb6e176833b05b5 0x972221c0950159 0x8c2222c0c3043a 0xcec1874447848a) (w 0x45608a80f88893 0xbda188c32b0621 0xd5418e42cb8596 0xc761a882fe85ef)) (q (w 0xc2a17bc2f70699 0x112e17181490592 0xbea1acc3590559 0xb3417644418882) (w 0xc661a48318889b 0xc5e1a28355062d 0xab4176833b06b5 0xbc21aac0af05db)))) (q (q (q (w 0xd441a742f185a2 0xb3e16782dc889f 0xb8a16ec3090291 0x502164c0730592) (w 0xc7417a42e38196 0xc7e1a8831e88a3 0x114e15b82b30815 0x115615c82bd0815)) (q (w 0x69c22bc0f10531 0x116e08584598286 0x2d422ec0e501f5 0x1176040845c816b) (w 0x117e1e580410745 0x10821aec32b06b9 0x115622a84070576 0x36e09780db0245))) (q (q (w 0xfd2166c2cd0671 0x11861d0840d039e 0x118e09680950235 0xfda19fc349067d) (w 0x492232c3b900f6 0xafa233c0e301d6 0x417084698696 0xd4419e42e180e6)) (q (w 0x11ae04a80b0867b 0xafe16082bf0001 0xc0a160c35105d1 0x8ec11942d185a2) (w 0xaa2181c08d05d3 0xcd2236c27f0252 0x35c08c43358676 0x11c61a8833288df))))) (q (q (q (q (w 0x45a133c267048d 0x10ec056447385a2 0xb0616083328877 0xa92186c34b0619) (w 0x8f412f4333847a 0xcc61a483308697 0xa6a1a4c19d0525 0xcd4115429b842e)) (q (w 0xc0422680ac88eb 0x11de05f81468603 0x11e60a380eb0289 0x52400084690611) (w 0x11a607281428613 0x354170447b81c6 0x1ce225807288fb 0xa4e15684330525))) (q (q (w 0xc7c1ab44338502 0x11fe15681af0897 0x5460a881550611 0x5560bc81750611) (w 0xcec1adc35b0559 0x54c02181b28677 0xd84032837a8367 0x9dc074827c8903)) (q (w 0x110622080f481d3 0x594187c33b061d 0xd5e1ab82ac8907 0xd3e1a7835186a2) (w 0x624156835d0635 0x1216098814286bb 0x522243c34f053d 0xac1ae41498616)))) (q (q (q (w 0xc6e195831a8617 0xab408e82d106bd 0x122e08781468913 0x46217dc30705f5) (w 0xbec07c4307825a 0xce619d8338891b 0x10dc217433b84b6 0x21604280fa885f)) (q (w 0xa52247c1110531 0x10de0818295886e 0x81a248c24d0561 0x26411c42078432) (w 0x124e12982b08133 0x83224ac02b01e9 0xd4417f44978446 0x8521a8c11b05ff))) (q (q (w 0x10d40f844998106 0x476027811c8937 0xc8a22bc4570285 0xbfc08c43238656) (w 0xab422581b08657 0x49224ec0450897 0x5340af449f8262 0x111615c844482bf)) (q (w 0x222ec13d08b9 0xb1c00042c5858a 0x61618000858f 0x2156c35f0559) (w 0xc9c18940018686 0xb1619382c48587 0x2d2163c305058d 0x17c0b240b5827a)))))) (q (q (q (q (q (w 0xc6422481b50316 0xd5c1ac835b063e 0x11240a9815e827b 0x114183415f86b6) (w 0x13c0a981b4860b 0xc4e0a9847e860f 0xac2193c33904bd 0x52c1844343849e)) (q (w 0x73c0d9435f829e 0x11fe163832e8367 0x4dc250c10f0285 0x129608182928947) (w 0x6c2193c23d064d 0x4b402282a305ee 0xc1413681b085ef 0x5dc22543058546))) (q (q (w 0x129e18d81868897 0x53c254c14b02a1 0x12b601181868957 0x50a17bc1cf05ed) (w 0x90403944af826e 0x3440a340738486 0x90e094814281a3 0xc1212dc23d04b5)) (q (w 0x6c2182c1cf008a 0x492258c043039e 0xc82259c03f01a6 0x42c0a144b5867e) (w 0x12e613f8276896f 0x128224dc16d0935 0x33c0a244bb8276 0x12fe1438278897b)))) (q (q (q (w 0xa82260c0ff0485 0x50a050c25f0142 0x79c15844c38272 0x131e07f84ae898b) (w 0x49a264c0cf028d 0x92c11841278266 0x133605f84788997 0x45a267c0e101f5)) (q (w 0x64c0f844d1811a 0x44c0a344d383a2 0xb9616282e489ab 0x9c61ac833f04e1) (w 0x96a19fc33f06b1 0x4b4182425b82da 0x135e14082a2860b 0x50a26cc10d0285))) (q (q (w 0x61a26dc0ed01e2 0x5dc0c244dd82ee 0x137e06980fa830b 0xaa2270c1110281) (w 0x4442614287850e 0x1396076814289c7 0x44422b44e78552 0x13ae078829689d3)) (q (w 0x2f214dc29b04c1 0x87403944ed8192 0x12c16340738436 0x134162421d808e) (w 0x54c11642c78092 0xa7e145829e89df 0x2ba278c0c50159 0x25421d44f380ea))))) (q (q (q (q (w 0x35c139443b8696 0x13de17880aa89eb 0x137a27cc24d0131 0xb44055811700ea) (w 0x1ec20140ab85e2 0x13ee11e82a089bf 0x98227ec14d02c5 0xbb405844ff82e2)) (q (w 0x140603d835485db 0x61a26fc4df0775 0x1ac1c345038056 0x141e03583948a0b) (w 0x14261e68041074d 0x582285c0410741 0x92c119450d82da 0x92e23982ac8467))) (q (q (w 0x21a239c0c906e9 0x2de05d80b704ae 0x48a287c0ed04f1 0x954158451181d6) (w 0x144607185108a27 0x7260e381c90759 0x1456164832f0401 0x100228bc15302c1)) (q (w 0x7260e4839f03aa 0x7561bc828106e9 0x50a28cc12f0285 0x8e228dc12f0a22) (w 0x9fc13d4239812e 0x7260e484608a3b 0xa5a123c247054d 0x86412e42218442)))) (q (q (q (w 0x6f602981bc88c3 0xcee15a823d0675 0x13fa28fc0950451 0xaec2144521866e) (w 0xe02229c453081a 0xdfa291c3d1033a 0xf8a1dfc3bf033a 0xe22292c383033a)) (q (w 0x102a293c199033a 0x66e29383930336 0x6861f481a10709 0xfc2294c14d0415) (w 0xac20cdc19b0342 0xaf4187452b84ae 0x113400480ac8a5b 0x71c186835b02b2))) (q (q (w 0x10d426981f105ba 0xce415e825f0482 0x14b40b081630296 0x5b4193816d057a) (w 0x56600d80608013 0xd2a0d0c5270341 0xacc26b4241856a 0xc3615a833285bb)) (q (w 0x10ba12dc2bd04b5 0xacc21943338572 0xd2e15e849a8673 0x10da004c2b50011) (w 0xad421d442f8566 0x103403383ac8867 0x4442758142886b 0x10ee0ff8208886f))))))) (q (q (q (q (q (q (w 0x3f224dc09d0171 0x20411044d381ca 0x83e111820e8443 0x135e20b82190851) (w 0x1092275c12d05b9 0x1072293c4130432 0xfa2296c40f0432 0x14be20483f509ba)) (q (w 0x14c61f7828107e5 0x3f2299c09b01b5 0x3842874535805a 0x13fe10c84fe8a6f) (w 0x14e61d581cf07fd 0x4bc06d80b30281 0x14ee01184dc81b7 0x62a1dfc3bf076d))) (q (q (w 0x67426e453d8636 0xacc1a782dc8a7f 0xd3428e82a28a83 0x59c0b1451d85a6) (w 0x3d606b80f48a87 0xe7a139c33f04e5 0x7fc1fb433f8082 0xcfe027833e8a8b)) (q (w 0x151e10f824f0419 0x152601580210709 0x15241bf8023076d 0x1a4035836c876f) (w 0xc06180811a8a93 0xab22a5c01b0885 0xad41ad44f789ee 0x153e00d81648a9b)))) (q (q (q (w 0x2ba2a8c02b01ed 0xc6c29745538036 0x79c01583e88a5f 0x13d60bb84f48aab) (w 0x5840a68153081d 0x8f428f455782c6 0x156606481448a3f 0x156e15a8171064d)) (q (w 0x522120c16d0481 0x7c20a4c1d303a2 0x40416441d3853e 0x7c619a82288203) (w 0xa6214fc04b057d 0x7c42a642bf834e 0x32c0a242c9847a 0x157e12882b08abb))) (q (q (w 0x123a2b0c2b50559 0x1401c448f850a 0xcaa01cc0eb01de 0xbc42a9456381ae) (w 0x3542444553855a 0x17c07c4565808e 0x1dc170405f8162 0x12c095805f00f2)) (q (w 0xbc42b28489022e 0x159615682d105f6 0x116214fc047053d 0x4440a144598226) (w 0x92e04a824a8acf 0x9f2246c48d0559 0x10fc030456981a6 0x15ae09c84a0887f))))) (q (q (q (q (w 0x21215fc113057d 0x7fc164456d81ba 0x3b407582a68593 0x9d60ff82748adf) (w 0x8b61ab84710459 0x64414d457183fe 0x3ac07d429b866e 0x25418040fb81ca)) (q (w 0x87c06580848603 0xb54028421f821a 0x2f41d740018002 0x2fc0058075014e) (w 0x29e00d83ae80a3 0x49216ac2b5080d 0x58a0dbc2ab036e 0x34c19545738036))) (q (q (w 0xf9c01583b88657 0x15de02483088aeb 0x42608480dd0a69 0x13da103c14d040d) (w 0xa6c1a5457980ea 0x134214dc16d05a6 0x14f417c44d18252 0x47604a811c85f3)) (q (w 0x5dc26e805b0361 0x1340ab81b48af7 0x47606b811c82af 0x10ea2bec0670731) (w 0xac1ea443b80f6 0x160603383a48aff 0x160e03384a30749 0x4a40a080bf0a95)))) (q (q (q (w 0x43c0a0c0d70496 0xbc42c184a30afa 0xe5a2a5c3af055a 0x152e2a584a300ce) (w 0x5060a080ff01e9 0x12822c1c1310941 0x152e2a58585825e 0xbc400d84cd0885)) (q (w 0x152c20d83cf055a 0x19c1d44443875e 0x110e2a584430b06 0x50208ec11d0811) (w 0xf2408e83f50aaa 0xd5c18e83590596 0xebc20282ad05e2 0x161422184090776))) (q (q (w 0xaec27183e2823b 0xadc1f24141823a 0xf6408e81410777 0x506033839e823b) (w 0x1026033806d06c5 0x9e2221c139048d 0x152e072827981e2 0x33c2aac4a30811)) (q (w 0x1042314583828e 0xf4421483ab08c7 0xaf415b84228b0f 0x4742a584a08b13) (w 0x162e2a58142823b 0x160a2c6c10b028d 0x164608e858f8216 0x10d403082410a11)))))) (q (q (q (q (q (w 0xbbc17382cf066e 0x7c2c0801b015e 0x128c07d807509a6 0xebc0a18147017e) (w 0x16442b5811d0216 0x128c28542418b0a 0x51c09480bf0602 0x13241b680110286)) (q (w 0x14cc1e442e78216 0xb9e20283af05ce 0x4a420680ab0ac1 0x25408581430ad6) (w 0x10141e4858d017e 0xebc08e82e7080e 0x1941b6411d8482 0x4762c2811c8483))) (q (q (w 0x128c173c0650741 0x13242c182ef86da 0xd2c0cc83aa8603 0x2214dc3a70536) (w 0x19c1d3829b03d6 0x128c2c4801b086a 0xebc0a380bf07aa 0x109a004c4c30602)) (q (w 0x8ec15283c10ac6 0x13c1a8808d046a 0x15f4169834d055e 0x3940e4827b0282) (w 0x50c09484a301e2 0x47400481e70b12 0x8ca004c4c30602 0xab417880ad011a)))) (q (q (q (w 0x101c15a801b055e 0xc042618009081a 0xebc08e8147017e 0x9041d04009821e) (w 0x5060988144823b 0x2608785190011 0x42c264858f05dd 0x11342a641c98012)) (q (w 0x19c1d3801b015e 0x8ce05f83af086a 0x2be05782db00c1 0xf241d0801b0082) (w 0x1d407e801f0466 0x4e425180fb01ca 0xebc0e480090216 0x240858147017e))) (q (q (w 0x1464004810b0286 0x472004c0090216 0x41c0a1411d8812 0x1ac033837a8393) (w 0x2411ac1370467 0x9060e481e90146 0xa6e1ca80630759 0xb6e036806b06c1)) (q (w 0xfcc1f885310545 0xc601880fc8547 0x107a177c5870839 0xc0621084230672) (w 0x4621a8c2190529 0x8d40a14119809e 0x3ec04a8578846b 0x8d425183a50732))))) (q (q (q (q (w 0x19c0a18147017e 0xf1a11ac2410926 0xbba120c3990086 0x8ec11b42ef85fe) (w 0x14d4073803a846f 0x28c2b6402d805a 0x39e23480848077 0x118211ac2350146)) (q (w 0xbfe1b88373047a 0xa0427d43c186f2 0x104420b8413081e 0x8d60838234878f) (w 0x8d2204c23d090d 0x104e1198107090a 0x8d4209810b0a31 0x4600884f0846b))) (q (q (w 0xf6c1f1835107bd 0x104e15c846086a3 0x36a0e9c2bb03a5 0xad419340db820e) (w 0x109e08384c2864f 0x75c14780730541 0xd5c2a08347089e 0x75e140812d06b2)) (q (w 0x7ea1a3c1070a31 0x148c1e244618352 0xe740e7854088d3 0xfcc1f883e7026e) (w 0x1141d644858252 0xf440bb849c8987 0xeac21483ff0a72 0x8c297843c893b)))) (q (q (q (w 0xfa61f4819b0712 0x134e14a833909ad 0xe1a26bc0690729 0xea2278c36b00d2) (w 0xd8a27dc39100c6 0x1941d6450980d2 0x1941d4450b86f2 0x42c068452f86ea)) (q (w 0x135e26b837881a3 0x15040e281a903ed 0x6a609b81290536 0x12140d481370939) (w 0x121409b84fa890b 0x8d41f483470392 0x15040e7839a87d3 0x128c09483d707ca))) (q (q (w 0xfa4085814307c6 0x18c1d343e987c2 0xce426383a0890b 0x101c1e4819b03ae) (w 0x75e11a840b081a 0xd1c0eb81a90391 0x18c09b83aa8353 0x6a60d483930392)) (q (w 0xea40ebc1370391 0x6a60d4839100c6 0x71409b80550375 0xf94094834d05ba) (w 0x50c1a382d307d2 0xf841f181a90216 0x120403185088353 0x6a4067813707d3)))))))) (q (q (q (q (q (q (q (w 0xb9a24ec4790392 0x50c264836d026e 0x53c14f42e78216 0xf5417e806102c6) (w 0x4140b3801b0786 0xa3c0e2808b03f2 0x14bc14085410672 0x1401e81910a16)) (q (w 0x3cc0778039003e 0xb4c1a284c90066 0x10f4167835b0892 0x4a411a82e7025e) (w 0x6a424e810b0286 0xeaa019c49d0946 0xe61bb813700ca 0x42c26481430066))) (q (q (w 0x212019c1a9093a 0x25420280e50926 0x4bc1e482ad0156 0x2fc09482350146) (w 0xcc26c810d028e 0x43422d8030820b 0xcc26c810501ca 0x3c410f82968063)) (q (w 0x982019c10d01ca 0xf6c0b38333051a 0x1184292835107be 0xb4c19b83d507c6) (w 0xc62138030820b 0x8f428f84450a29 0x87e0b884fc8353 0x9e2146c1710865)))) (q (q (q (w 0xc601881c901ba 0xa5206ec0630701 0x83a0d0c1a10856 0xf2213cc08104ae) (w 0x149a14bc3c50332 0xe2a14ac29509a6 0x75217ec3eb033a 0x86419982d30a42)) (q (w 0xe44275839483ab 0x4b4151433386f6 0xccc0ce83f3073a 0x9840b381f5038a) (w 0x8641698337069a 0x157c1d741f58322 0x11740e442618062 0x11e4064811c8667))) (q (q (w 0xebc1e2c1d706a3 0x71416e43eb8062 0x7d40fb841f0846 0x18c1d141f58322) (w 0x120424281d505bb 0xc41d783330192 0x148c15143f3817e 0x6440fb81c503ea)) (q (w 0xfac1f982fd069e 0x41c0a18129017e 0xc41a383af0666 0xe4c037837683eb) (w 0xebc06481f50756 0x41c0a181370062 0xe9c032837280df 0x1401e41d583aa))))) (q (q (q (q (w 0xe8c032836e800b 0x3bc002819103aa 0x42c0a180c9017e 0xc41d78333026e) (w 0xe4037810b0286 0x324037810b0286 0xc02002c031075e 0x18c1d54039852a)) (q (w 0x1423c403d8726 0x1be0658478800b 0xc400280ef875e 0x14dc06d84ce800b) (w 0x3fc0d040db875e 0x97405f81470816 0xcdc202842b047a 0x75c11941a185a6))) (q (q (w 0x141c20641a18342 0xc41d785130342 0x75606484788343 0xe3c203807106e6) (w 0x1c601883af0342 0x1c40a380bf0209 0x12141c74071820e 0x20412b849a820b)) (q (w 0x2d415841a18666 0x1c408581470286 0x36c1d785130342 0x212002c0050062) (w 0xac4070853704a2 0x1613080048063 0x1c61c480630741 0x13fc08240b5846a)))) (q (q (q (w 0x4a409b83c70782 0xb4c19b834d0286 0x36e07380c9017e 0x108420e855b06ed) (w 0x2fc06480db0852 0x39425040db81ce 0x140a380db0a6a 0x11dc20940db820e)) (q (w 0x42426b40e1847a 0xe32073c1470192 0x32408482ff00d2 0x39c0708147017e) (w 0xb4c19b803b075e 0x2aa01dc0db000a 0x38604a81a90256 0x4241b780690715))) (q (q (w 0x2fc07083af0192 0xb3419a814704d6 0xf2c207854d055a 0xd1c002803b082e) (w 0x254055403b81b6 0xdcc034838e8157 0x2aa070c0c90212 0x2fc07083af0486)) (q (w 0x51c1e682ad0832 0x36c1a380050076 0x12e4150403b820e 0xd340eb83ab025a) (w 0x107411e83d105a6 0x36c01d84290842 0x144c042403b868e 0xee01d814301ca)))))) (q (q (q (q (q (w 0xea042c0630729 0x7142a0403b820e 0x36e062828c8157 0x3ec03a8553075d) (w 0x41c0a18147017e 0x37606e839881c3 0xee01d852b01c1 0xb608581a50059)) (q (w 0x1032006c00d01b5 0x106a06dc3b3046a 0x3861d483cf08c6 0xe2403181d70741) (w 0x39e01d823505ce 0x5cc09480ab03f1 0xebc07083e9097a 0x124415682d1005a))) (q (q (w 0xebc00280e70076 0x39c016829b068e 0x2ae0eb8005075e 0xd1c0eb849105dd) (w 0x2ae01d80ab0762 0x92a070c0bf09e5 0xe84202812d0ad2 0xebc11a83c901b6)) (q (w 0x39e067847881b7 0x124406d802d07d2 0x14055803b0062 0x157c01d834303ae) (w 0xf42002c4270076 0x1941b3402d852e 0x51413382aa8063 0xee0ef813b03f2)))) (q (q (q (w 0x13ba055c17704e9 0x23411b40db83fe 0x3d4228846e8213 0xae415984228217) (w 0x68626184008257 0x6a615982b50841 0x2c00d84ed075d 0x7de02781b083eb)) (q (w 0x7e616d85490711 0x147211ac1370acd 0x1ec17642378656 0x92e036836a8487) (w 0x4b60968045046d 0xd2c204828b0675 0x4ac214423782da 0x97625183948257))) (q (q (w 0xda2130c0e30285 0x8cc038426780ca 0x9d62ac81f880e3 0xa2e09d84bd03f1) (w 0xe0a146c06b0725 0x6a4095429580c6 0xe3403183a48257 0xa6e0948558852f)) (q (w 0x121a150c063070d 0xe02151c23d056a 0xb5420642db80d6 0x128c1c342d58b12) (w 0x4cc12342e780d6 0x15c0d384fa8267 0x115c08984fa834f 0xea20d3c057034e))))) (q (q (q (q (w 0xeba0d3c1a7046a 0xa1413b40bb8176 0x1540e141a7834e 0xb7616e838a850b) (w 0xbb60a9855707d9 0xbbe1fb84fd07cd 0x760bf801d0611 0x12220bfc2cf00c1)) (q (w 0xc5c1a442fd812a 0x3e217fc53f0502 0x6341ea430181ae 0xf7412682308613) (w 0xcae0ce84ac862f 0x582096c1cf0259 0x55c2bb42ed85da 0xc7c0e681cb036a))) (q (q (w 0xd5c189814f0296 0x4f60bb8153027a 0x10720abc1e507aa 0xedc1c681110a7e) (w 0x4dc25181d70286 0xc7c18d84b1074a 0xfb40bb8357087a 0x5641d741cd83ca)) (q (w 0x48c0928097007e 0x13741df80f508d2 0xedc07f811101c6 0x79409b84a30286) (w 0xeac17f837a8247 0x49607f8111021e 0x4bc1cc80d70231 0xac09281430252)))) (q (q (q (w 0x62a08cc123072e 0x48e0da806102ba 0xe6407e804f003e 0x75c0a1812f01ca) (w 0x5dc2588119020e 0x4960f283d48233 0xc6c165811907a9 0xd6418e831f059e)) (q (w 0x7340f28357087a 0x424152411982ae 0x161409483cf0236 0x18c20d8391096e) (w 0xea402181cf0366 0x11cc1d7410983ae 0x184032801b08f2 0x84a08dc02b0086))) (q (q (w 0x6742178039042e 0x4442a8842500ea 0x128c0a1839101fe 0xef408d83a9026e) (w 0x113c16782cb0212 0x10f41ac831d063e 0xa7408c83ef06ae 0x4c42ac403983ca)) (q (w 0x46623a835a8213 0x46208dc289048d 0x13741dc411982a6 0x57614082f682af) (w 0xfea0d9c13b09cd 0x1d41aa41cd827a 0x84e06b8488839f 0x6240c5817d02f5))))))) (q (q (q (q (q (q (w 0x5f6122831682f7 0x132a11cc2550471 0x1ac1c5429d855e 0x39c0fc42f78806) (w 0x1382073c3c50012 0x109c09542ff825e 0x41c07d8142862f 0x576159815c81f7)) (q (w 0x4aa11bc2bb046d 0x109c22942bb8222 0x2d2073c0e7000a 0xf141d781d70012) (w 0x2d60738455000a 0x39e1f182b307c9 0x109c05a81e3000a 0xffc15984008667))) (q (q (w 0xde415983768693 0xbb617682ee869f 0xc5a143c139050d 0xe2177c01b01de) (w 0x3c1b583790b16 0x141998107084e 0x6c07780b505de 0xf4a01cc0a703aa)) (q (w 0xeaa177c3d10566 0xd2402281a10566 0x3ec05f81ce808b 0x3bc01c80eb028e) (w 0x1d405740eb8392 0xe407d80fd003e 0x3bc23c80bf020e 0xbbc02281c901ca)))) (q (q (q (w 0x109c19980eb068e 0x13c0bf404583ae 0x13c40348367087a 0x42011c1a90046) (w 0x11341c6825f0606 0x3142a6800d059a 0xd841c7838102e2 0xfda006c1a90046)) (q (w 0x3440064011843e 0x794157803907aa 0xccc1a38045016a 0x11413c400d8146) (w 0xdac00883fa8047 0x4b4018401187ce 0xc61ad84490022 0xe9c1b1821f0745))) (q (q (w 0xc4224839d015f 0x79401c802306b6 0xccc1a380450352 0x2d400683af03ae) (w 0xd9c18283748047 0x441ea80af00ca 0xc7418f844f0892 0x3ea008c35706b6)) (q (w 0x8c00880318102 0xccc00683af03ae 0x2d40f283470072 0x360ea80450352) (w 0xe423c80e101f5 0x6a4008c35b089a 0x3600683af008a 0x109c022812b0021))))) (q (q (q (q (w 0xeac15c83a68023 0x440ea83ae8047 0x34213850a8023 0x12006c1d70022) (w 0x16022800d062e 0x14206845b0109 0x3621382b5057a 0x3ec0788221014d)) (q (w 0xb5422d81048023 0x1402b800d084e 0xeb415a83a6801b 0x36006842703ae) (w 0x1426c810d0021 0x3c411083af06aa 0x2fc26c80fb00ea 0x34002810d028e))) (q (q (w 0x4618782ec801b 0x43426c8033028d 0x6e2002c00d000a 0x3614281c300b2) (w 0xce00484a306a1 0xe60fc84a30239 0xf32022c2f901f1 0x9fc151405782da)) (q (w 0x206133839a80b3 0xe62042c1390ab1 0xfc021804f08ce 0x29e0ef839a8087) (w 0xdf2057c33f0481 0xcac1f4801b010a 0xc8416f831900c2 0xf540e281b1064a)))) (q (q (q (w 0x77c2b58005076e 0x5dc27d408583ca 0x77c2b583d5010a 0x10c088803d03ca) (w 0x77c2b581390286 0x50c07680e304f6 0xa841cf40438272 0x77c2b58043010b)) (q (w 0x81c1ff404383c6 0x6c05d40b587ee 0xa1a05dc2af0016 0x12d418340c58086) (w 0x78c04281770156 0x35c2b581e507aa 0x2ae2b580c509f6 0xabc055821505b9))) (q (q (w 0x2ae2b582970ad6 0x3461bf8063072d 0x2ae2b580050156 0xc74237846d09e9) (w 0xae421240e1867a 0x91420f8289087a 0x38409c82ab0552 0xfa2075c2d7059e)) (q (w 0x3ee057806103ea 0x40c154828907fd 0xff423780f50252 0x2ac06880eb070e) (w 0x31405783d50086 0xb6416582d7063a 0x79400283b701f6 0x37415781e30ad6)))))) (q (q (q (q (q (w 0x15ac06e40ab8ad6 0x38417a80f881bb 0x2bc02184fb01ae 0xedc1ea80c503c6) (w 0x1d42b581e5000a 0x78c04280dd0156 0x142b580d10ad6 0x21402181b2810b)) (q (w 0x10c09a84e6810b 0x15141fc4043810a 0x2161f383fd016a 0x9ca055c02b087d) (w 0x3160bb844b0966 0x822068c1110a31 0x105a045c08b0112 0x3761158571047a))) (q (q (w 0x10941ff853b0725 0x67c1a540e187e2 0x28408040eb83a2 0xd2c075814900e6) (w 0x86c1a6833702da 0x2861698345051e 0xc9c28b80bf0175 0x72c0ba831281d7)) (q (w 0x3f60f1800881f7 0x4060a681990311 0x4160bc80270245 0x41e0988261093d) (w 0x15042b181ab04e5 0x1592086c28101ae 0x7740d94123812a 0x67c03981d2825b)))) (q (q (q (w 0xce414881ef03d6 0xd341a283290502 0xac2039c2b705a6 0x6741ff41498086) (w 0x6240c58177070e 0xf0c046851a82e3 0xf7a0bac3dd012a 0xe4a0bcc3e5056a)) (q (w 0xdb20bfc3950566 0x10ea0c4c379056e 0x50a0cfc43905d6 0xadc1d041a18576) (w 0x33c01c41a9875a 0x8d403841ab828a 0x6a20d9c4530363 0x33c0c4813700ca))) (q (q (w 0x6ac0d98113028e 0x143c1f0418988a6 0x6ae00283b48353 0x69c0cf8217086d) (w 0x151c0d583dd07b6 0x5d423c8189017e 0x67e13e83e08313 0x8a20c4c18901cd)) (q (w 0x1ec0ff80b10582 0x69e26d82a68163 0x6ce0c4847b097d 0x20c10880b107b5) (w 0x28c00283b507ba 0x8ec00d83e102ea 0x51413282630366 0x10c0ec81b88163))))) (q (q (q (q (w 0x2c40d3818882eb 0x91a058c1890272 0x6820c4c0b109ca 0x5e20c4c1890162) (w 0x2c60c481390162 0x6261ea81a30611 0x1120d0c20d07b5 0x624012814d02ee)) (q (w 0x5d406b807b07ae 0x94c0bc83e107b6 0x26427c827d055e 0x2c405183c308f6) (w 0xe0c0688005076a 0x33c034834e808b 0x1140bf812b08f2 0x8e031802280d3))) (q (q (w 0x111a051c2b9071d 0x1a405880d1849a 0xf8c15c83de80d3 0xf7a022c04500d2) (w 0xf8c07382b902fa 0x28c1c94069844a 0x1a603480b08147 0x1a2073c0e907c1)) (q (w 0xf62022c04508b2 0x1a602284e30776 0x115405880d108a5 0x1152022c04500d2) (w 0x1a602283af0aba 0xec01140b18292 0x15ac051804304aa 0xebc0a280cb00d2)))) (q (q (q (w 0x4e427180b1008a 0x8c037812a8047 0x51a01dc045075e 0x1141d780cb0222) (w 0x8e01181790076 0x7f40e2805904ed 0x46404680eb02ce 0x8c1ad8449047a)) (q (w 0x11611a82328077 0xd4a02cc0c909a9 0x8c21e40698046 0x10640e684228147) (w 0x7cc27440b18046 0x3c02780aa81a3 0xf5c1b483c3076a 0x79400281e307aa))) (q (q (w 0xec1f040ab8046 0x7941ea81f3027a 0x8e41b840e98046 0xebc037837301d2) (w 0x10c1bc80ab0036 0x61a074c1e306d6 0x6b40248151032a 0x58421f814b029e)) (q (w 0xc6418880e902c6 0xddc0b38359087a 0xac0f1836b01a2 0x8c0f283d506ca) (w 0x3ae01583b481d3 0x61c0a8819507c5 0x10fc18c81ad0092 0x8c0a7814b06b2))))))))) (q (q (q (q (q (q (q (q (w 0x10f4188816101d6 0x62c011816707aa 0xc440308161035a 0xd6421e8319059e) (w 0x344074800f01d6 0x8c0b381e507aa 0x3ae021829c80c3 0x19401f8107073d)) (q (w 0x15d401181e3087e 0x2ac0f1800f00c2 0x18600280e903ca 0xcb416282c70209) (w 0x2ec04681190406 0x2ae01180150032 0x7940f1829d0021 0x1840b981670086))) (q (q (w 0x57c20c40e98046 0x2fc12f829d0822 0xb4c19b81670156 0xc8c16783590632) (w 0x1840b9843d01d2 0x1042055c0230086 0x10c0af84170076 0x1840b981f302ce)) (q (w 0x14b420c403b8046 0x8c411d80aa820f 0x83401d81070157 0x5cc06882af042e) (w 0x2aa08cc26b00c2 0x82a055c26b055e 0x1a40a6833100a2 0x4420c840f06b2)))) (q (q (q (w 0x78c157803b0156 0x1840b9816703ca 0xabc24b80230232 0x46030817301a2) (w 0x2ae19d829d07f1 0x10c2008167042e 0x78c030817307f6 0xfdc10c80aa8233)) (q (w 0x10041fd8119041a 0x78c157801107fe 0x5cc06881670086 0x5cc075401180c2) (w 0x14a420740ab80c2 0x54c06e40eb820e 0x14403440dd8046 0x21406e810701d6))) (q (q (w 0x59c0f282af01d2 0xcd41ac833101a2 0xf8405580b106b6 0x78c021806102e6) (w 0x23424b80518046 0x1840b980d1055e 0x3441578496810b 0x14b206ec06102e6)) (q (w 0x2fc12f8069044e 0x37407480510176 0xcdc05580b1010a 0x78c00883e105a6) (w 0x5cc06881670086 0x7941ea802300c2 0x5dc14082708023 0x105420b83e10046))))) (q (q (q (q (w 0x57c111820d0076 0x5cc0688167055e 0x10c092801100c2 0xee01180ab07ba) (w 0xfec08c820d0169 0xabc1ac83310076 0x1840b980d103c6 0x4601181250022)) (q (w 0x58201dc0490209 0x6c2b980518956 0x1a6076844280c3 0x84c06b80a90919) (w 0x37c1f040858046 0x2ae13d83e08153 0xa92058c02304bd 0x8c22040b58046))) (q (q (w 0x346011830a8177 0xa4a06ec02305a5 0x8c15640df8046 0x3ae011835881d3) (w 0xd6a082c02306ad 0x8c18941078046 0x49601184828233 0x1402095c02309ed)) (q (w 0x8c2b141398046 0x54601182428293 0x84a0b0c48f07c1 0x8c09e41738046) (w 0x5e6011822c827b 0x57a0bec54b07c1 0x8c21f415f8046 0x626011835c82ff)))) (q (q (q (w 0xbf20c5c02304e5 0x8c25241958046 0x31601180c48347 0x282070c26b01c1) (w 0x8c07d40a18046 0x436011810c81f7 0x3aa011c0230245 0x69e07c81238596)) (q (w 0x7c20d6c0dd0699 0x28a0d9c10703fe 0x35c0ca41c98636 0x7362638338832b) (w 0x5fa0e7c1c909b9 0x34c05541d18036 0x756033839a83a7 0x122c03841d787b2))) (q (q (w 0x12ec067c11d019e 0x47414580ce823b 0x476117820e819f 0x5fa04cc2530131) (w 0x13c13a83af010a 0x7741fa83c90276 0xa54053408583be 0x47409940a780e2)) (q (w 0x15bc076807509be 0x144417d80f70ace 0x2140a180e901fe 0xed4067802100d6) (w 0x1409d8275075e 0x15ac1c180a703be 0x29e13f81d2810b 0x68208ec4a9035d)))))) (q (q (q (q (q (w 0x115a099c2af0446 0x6b418641a18322 0x6be0278148835b 0x6f60f181db0379) (w 0x15602a81db0371 0x28a0c3c1c9030d 0x32401c41c98a7a 0x58a0efc14703b3)) (q (w 0x94c24c405180a2 0x7860f081b882c7 0x45a0f7c06d06e5 0x134409f41178252) (w 0xc4402840b98172 0x29c05d40518146 0x97421a40a781be 0x79420680df80d6))) (q (q (w 0x28c13684a683e3 0x40c01281a30176 0x7ce0a683d48347 0xf5a0fac09702c5) (w 0xf540c781e7009e 0xb2c07c801f0056 0x35c046817301d6 0x95c10a80750786)) (q (w 0x81c0b1809e840f 0x26404f416381e6 0x39c0b183b50062 0x151c0fa811a8063) (w 0x20c1074099826a 0x20e04b8253088e 0x125c2af8043019d 0x264041809b04ae)))) (q (q (q (w 0x26a041c031000a 0xb8a04bc25304ae 0x15441ef80ff025e 0x3ac19b82cb04b6) (w 0xf7410b807501ba 0x83410a83d507b2 0x79c0f181f50932 0x141da80310562)) (q (w 0x4ca04cc08307ca 0x26e102806f05fe 0x3e204fc0a9033d 0xb2c137818f003e) (w 0x464075817907aa 0x26c0a9809f027a 0x8541ee80750166 0xc404681f50932))) (q (q (w 0xf640e38005076a 0x20c1f2809907ae 0x6340d2802e8137 0xf54054c1e5031e) (w 0x7d41ee813d0167 0x2641eb808307ca 0x26c0188005013e 0x63c2bf4031812e)) (q (w 0xabc03d80f9003e 0x54200fc0eb0596 0xc41ed808d0036 0x6e2041c1ab075e) (w 0xf940a983d7010a 0xf7c0ff82c902f2 0x20c11c825107ba 0xc41ed808d01ce))))) (q (q (q (q (w 0x95404e4085855e 0x35c00f4097810a 0xebc0738005076a 0xf6c04283c3012e) (w 0x21c05e401f8062 0xc400f80050192 0x2c00783690106 0x67c11d81b2810b)) (q (w 0x70408f8121036e 0x70a043c08d0372 0xa1202ac1e300aa 0x27204bc1b903ba) (w 0x13f40b683df088e 0xf6c04b81e707aa 0xf64042801f0062 0xa6c05a409780aa))) (q (q (w 0x8ec0f680dd069a 0xf7c1b480cd04d2 0x13f40b3816d02de 0x28c18881e707aa) (w 0xf8c11b83dc8133 0x12f42b383df0996 0x6e400681c50072 0xc4404b83e50132)) (q (w 0x20c04283db0146 0x1541ec8031003e 0x9a40668368801b 0xf5427e816702de) (w 0x14c0f04039898a 0xe41ef40558386 0x79c1ea84fd02da 0x8e41ed824900aa)))) (q (q (q (w 0x7740eb403983d2 0x2140f48039010e 0x28c188823907ba 0xf6c00f8083001a) (w 0x1564040401f8062 0x6f40f181c3023e 0x20c006801f07b2 0x7e0a68124801b)) (q (w 0x39c02781730355 0x36c07340398786 0xf5c046823907ba 0x20c0068107066a) (w 0xf5c01c803107b6 0xf22006c08d001a 0x50c01f804f08ce 0xebc00d813702fe))) (q (q (w 0x13c08540318192 0x51c09483c901fe 0x8401881450282 0xe240fc8005076a) (w 0x76423c402180e2 0xfd401980208063 0x860f281e701ce 0x2423c80c90aa9)) (q (w 0x7c2004c02103ca 0x4a409d8381021a 0x1c407382750212 0xed40fc81e70a0a) (w 0x794022828d000a 0xe02019c0210012 0xe60948131035e 0x2c40f882e900d1))))))) (q (q (q (q (q (q (w 0x2b40b68073011a 0x50c05f838f01fe 0x6c01c8145097a 0xbc419b8033075e) (w 0x1c415780e901ba 0x141da81f90a0a 0x11414681e701ce 0x24010806b03ca)) (q (w 0x52426080ba8013 0x38c055402181ae 0x24c170403381da 0x137c0d34039811e) (w 0x24017818e808b 0x6940c6402f800a 0xba02ac02f0012 0x52405540698946))) (q (q (w 0x7541d083c90082 0x1540948005076a 0x50c03480f101ca 0x43c28c802f021e) (w 0x4440d0402f805e 0x1a6004819b00ab 0x5dc01d814f0239 0x65c01a83ff02e2)) (q (w 0x3142344073833a 0x5dc0fb82810252 0xe4c1c383950a82 0x7f40e2804300e6) (w 0xc6c16781910022 0x1a40f180a30646 0x4602a800907aa 0xefc05d84db03a5)))) (q (q (q (w 0xdc01a8011000a 0x6440b040358012 0x461c180350022 0x3841db81a302ad) (w 0x102a01ac0a30636 0xed40d18037851a 0x2400883d5000a 0x1a608180a680ab)) (q (w 0x9402a8011006e 0x2400283d5076a 0x440028034806f 0x241ea803703c6) (w 0xedc03483b4806b 0xf401984ae806f 0x1401b4033806a 0x4400480350066))) (q (q (w 0x10c09680708067 0xde0508338806b 0xd403881cd0729 0xedc0e7838703c6) (w 0xe4c00483850022 0x50a01ac0050066 0x29c07f803d82fa 0xd41bf83930022)) (q (w 0x2400283b70066 0xd6088803c8067 0xe7a01ec1b10065 0x78c0198063046a) (w 0xed40128011039e 0xf4004800507aa 0x12a2012c033006a 0x15ec0da81850396))))) (q (q (q (q (w 0xa402d831b0646 0x5dc0e780a3004e 0xe1c00483850022 0xf40f18043072a) (w 0x1fa008c0e7004a 0x10b41fa402585ca 0xa60158300804f 0x42019c4a30021)) (q (w 0x5dc0ae40358b0a 0xde41b5837706ce 0x3c415f839b00ca 0xf5423c84a10192) (w 0x4402181e30012 0xc60188033006a 0xebc25180af03a1 0xac008803101fa))) (q (q (w 0x2400283d5076a 0x80a004c0110b0a 0x1340aa403188fe 0x440be84a08067) (w 0x461a180098012 0x124201ac0090a25 0x24295403d8012 0x8fc1144043875e)) (q (w 0x5a40aa40558122 0x224012405b82d6 0x35c07a804701f2 0xbc401c80ac804b) (w 0x45c09f403981d2 0x1dc01c80bf014a 0xb4407f802900f2 0x2ec02e80470596)))) (q (q (q (w 0x35c0e880eb01d2 0xf5400283b50056 0x56c00e4039805e 0xd2c0a5814f0a06) (w 0x1c051831b01a2 0x36413f818a803b 0x53c08980010532 0x15cc0c8802d0306)) (q (w 0xc442868007003a 0x19c16d81d10146 0xf3400d83c902da 0x141da802b0072) (w 0x77a000c02f07aa 0x35c05d800781fe 0xf5400283b50056 0xa0401b4063805e))) (q (q (w 0xb416d856b07a6 0x18c1e683c907a2 0xb600283b5005e 0x73c024819300a1) (w 0x74400d83c900ae 0xed401580390002 0x601783d5000a 0xebc016811103bd)) (q (w 0xe41e140018002 0x6442a181fa805b 0xa401280030312 0xc44165805d0096) (w 0xac05180eb0042 0x141da802f07aa 0xb400082050012 0x128c16d40018786)))))) (q (q (q (q (q (w 0x2e2001c3c90afa 0x1d401c83af0196 0xb2c16880ff0052 0xac07580e90176) (w 0xed406b802f07aa 0x41278025800a 0x92c01340018786 0xfc0e14029809e)) (q (w 0xb3c01581590012 0x1d405c402d8146 0xb2c05d80f901fe 0xde07482d101d6) (w 0x143403081930039 0x28c0bf83110092 0x4073401d8056 0x12e0ee81be8003))) (q (q (w 0x30423e40518012 0xe407340578186 0x12c22f4061875e 0x12e004803f0002) (w 0x417b84a308bd 0xac00380f480c7 0x141da802f07aa 0x19e01781f2800f)) (q (w 0x6641a082830545 0x34416181eb0326 0xf54015806702f6 0x13c051831b076a) (w 0x3ac1658007008e 0x1082003c005005e 0xe3c0f780590202 0x1ac1ee80df000e)))) (q (q (q (w 0xf54015806107b2 0xbc051831b076a 0xfda003c063000a 0x12e02780010096) (w 0x87418a814d02f5 0x154407a804b00fa 0x11c00381df01fe 0xf540158061009e)) (q (w 0xb2c051831b076a 0x1e002802f01d6 0x6a2010c02b0041 0x77c07f849501a6) (w 0x141da802f07aa 0x1c01080eb0596 0xbc1ea8005076a 0x11e01a800780c2))) (q (q (w 0x12e03d811502a1 0xeba02cc02b03a1 0xbc1ea8047005a 0x12a016c005076a) (w 0xbc1ea802b00ba 0xdc0648028808f 0xe41d782550042 0xf54015800701ae)) (q (w 0x14017802d076a 0x13c17380ae8043 0x1641d74029805a 0xf540038029006a) (w 0xa600283b5005e 0xc4047808b08f9 0x15c06a80f70256 0x11426f80170026))))) (q (q (q (q (w 0xb2c1988035075e 0x9c075802102fe 0xb40148403080e 0xac0008007044a) (w 0x141da802f07aa 0x8c0288416800f 0x17c232807b08be 0x65406b803f009e)) (q (w 0x3ac1658095000a 0xebc00080e905e2 0x94406580368027 0xbc1ea802b000e) (w 0xf740098005076a 0x4e00283b501ae 0x1c009824d0049 0x31c10080548027))) (q (q (w 0x87420b82f3065e 0x1dc03c8051053e 0x2b4235845f0862 0xed401f805d008e) (w 0xbc407582cb012a 0x14082847101d2 0x28c16781590002 0x9641ee806f075e)) (q (w 0xbc1ea802b000e 0x4c0368005076a 0x4c03784f88027 0x1641ea4013800e) (w 0x5e00283b5005e 0x1bc1d78123008d 0x100c00283b5000e 0xeba000c0010026)))) (q (q (q (w 0x1c000806f002e 0x76c0dd40018006 0x13c02083d70736 0x2da001c009007e) (w 0x3c1d783690192 0x2c006800502b2 0xbc1ea802b02fe 0xed405182cf0006)) (q (w 0x600280010786 0x6e2001c0090385 0x15641d740058012 0x2611c83ae800f) (w 0x2005c02f07a9 0x49c000400f80a6 0x2600480008027 0xd7a000c1bd0001))) (q (q (w 0x3c0eb401782d2 0x94c265400f8006 0x2c015817e8043 0x6c0d58003007e) (w 0x2a011c0430007 0xf640d5816d003a 0x6c01183d707be 0x360068012803b)) (q (w 0x145c07d80170a9d 0xf9401083dd02a6 0xfc024804d001a 0xac051817f0622) (w 0xf7c07980a907aa 0x6c00e81ab07ae 0x6040c3400d8046 0x53c1af80330232)))))))) (q (q (q (w 0x594026816b02d2 0xac0a9817f0a2e 0xc6c167803b0622 0x10a009c0a30646) (w 0x133409c400d801a 0x341ed801b0356 0xf5c0af800a802f 0xf7c1ec816d001e)) (q (w 0x241ee800d07b6 0x4a4003400f802e 0x71403281ad06d2 0x5d4002839b07ca) (w 0x600483dd0002 0x722002c0130015 0xac0a6815f00b6 0x1400a80190166))) (q (w 0xf5c00483dd01e6 0x5c00781ab0002 0x600683db07be 0x54c00f83db0022) (w 0x6c005800307ae 0x3bc000803d07ba 0x2 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576589 : (runProg 5 (evenMask 217) (s2576589,get4 s2576589 0) p2576589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h96 h97 h114 h123 h125 h128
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4132,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z961,Z2966,Z961,Z961⟩,⟨Z1403,Z3594,Z1403,Z1403⟩,⟨(R u34 Z2128 34),Z3924,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z2696 u84 84) u100 100) u114 114),Z4163,(R u15 Z518 15)⟩,⟨(R u18 Z1087 18),(R Z3199 u61 61),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1490,Z3737,Z1490,Z1490⟩,⟨Z2242,Z3952,Z2242,Z2242⟩⟩,⟨⟨(R u15 Z621 15),Z2767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1186,Z3318,Z1186,Z1186⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3848,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2327 u101 101) u105 105) u125 125),Z4049,(R (R (R Z2327 u101 101) u105 105) u125 125),(R (R (R Z2327 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z2884 u55 55),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1274,Z3488,Z1274,Z1274⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3895,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,⟨(R (R Z2381 u102 102) u106 106),(R u97 Z4098 97),(R (R Z2381 u102 102) u106 106),(R (R Z2381 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2616 u55 55) u59 59),Z4138,(R u1 Z213 1)⟩,⟨(R u18 Z972 18),(R u90 Z3004 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u90 Z1423 90),Z3632,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2195 u47 47) u59 59),Z3931,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z2722 u55 55) u61 61),Z4167,(R u15 Z530 15)⟩,⟨Z1141,(R (R Z3226 u125 125) u128 128),Z1141,Z1141⟩,⟨Z1500,Z3758,Z1500,Z1500⟩,⟨(R (R Z2273 u100 100) u106 106),Z3958,(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z2804 u86 86) u102 102) u114 114),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u96 Z1216 96),Z3328,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3861,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2333,Z4056,Z2333,Z2333⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z2909 u128 128),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3538,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u39 Z2014 39),(R u97 Z3905 97),(R u39 Z2014 39),(R u39 Z2014 39)⟩,⟨Z2435,Z4115,Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z2643 u99 99) u113 113),Z4154,(R u39 Z310 39)⟩,⟨Z1032,(R Z3093 u59 59),Z1032,Z1032⟩,⟨(R u96 (R u90 Z1433 90) 96),Z3686,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2223,Z3937,Z2223,Z2223⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z2747 u101 101) u113 113) u125 125),(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1529 96),Z3787,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4032,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨Z643,(R u127 Z2841 127),Z643,Z643⟩,⟨(R (R Z1231 u84 84) u86 86),Z3339,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u39 Z1854 39),Z3875,(R u39 Z1854 39),(R u39 Z1854 39)⟩,⟨Z2341,Z4063,Z2341,Z2341⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z2933 u59 59) u61 61),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3543,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u39 Z2021 39),Z3913,(R u39 Z2021 39),(R u39 Z2021 39)⟩,⟨(R Z2456 u47 47),Z4122,(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z2652,Z4158,(R u39 (R u15 Z318 15) 39)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z3120 u123 123) u128 128),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3719,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2229,Z3945,Z2229,Z2229⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z2752 u101 101) u113 113) u125 125),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1177 u95 95),(R u63 Z3269 63),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z3829,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R (R (R Z2323 u101 101) u105 105) u125 125),Z4040,(R (R (R Z2323 u101 101) u105 105) u125 125),(R (R (R Z2323 u101 101) u105 105) u125 125)⟩⟩,⟨⟨Z707,Z2859,Z707,Z707⟩,⟨Z1251,Z3463,Z1251,Z1251⟩,⟨(R Z1877 u33 33),Z3883,(R Z1877 u33 33),(R Z1877 u33 33)⟩,⟨Z2358,(R u97 Z4086 97),Z2358,Z2358⟩⟩,⟨⟨Z934,(R (R (R Z2960 u113 113) u123 123) u125 125),Z934,Z934⟩,⟨(R (R Z1367 u31 31) u59 59),Z3578,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z2077,Z3917,Z2077,Z2077⟩,⟨(R (R Z2485 u80 80) u128 128),Z4128,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4135,(R u1 Z104 1)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z2989 u26 26) u50 50),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z1404,Z3596,Z1404,Z1404⟩,⟨Z2172,(R u97 Z3927 97),Z2172,Z2172⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z2699 u84 84) u100 100) u114 114),Z4164,(R u15 Z519 15)⟩,⟨Z1129,(R Z3200 u61 61),Z1129,Z1129⟩,⟨(R (R Z1495 u95 95) u125 125),Z3739,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2255,Z3955,Z2255,Z2255⟩⟩,⟨⟨(R u15 Z622 15),Z2768,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1189,Z3321,Z1189,Z1189⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3854,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R (R (R Z2328 u101 101) u105 105) u125 125),(R u97 Z4052 97),(R (R (R Z2328 u101 101) u105 105) u125 125),(R (R (R Z2328 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z2889,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3496,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3896,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,⟨(R u127 Z2411 127),(R u97 Z4100 97),(R u127 Z2411 127),(R u127 Z2411 127)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2619 u55 55) u59 59),Z4139,Z300⟩,⟨(R u18 Z985 18),Z3085,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u96 Z1426 96),Z3641,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2196 u47 47) u59 59),Z3934,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2724 u55 55) u61 61),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z3227 u125 125) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1509,Z3763,Z1509,Z1509⟩,⟨Z2283,Z3959,Z2283,Z2283⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z2805 u86 86) u102 102) u114 114),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 Z1217 96),Z3333,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u39 Z1751 39),Z3866,(R u39 Z1751 39),(R u39 Z1751 39)⟩,⟨Z2335,Z4059,Z2335,Z2335⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z2912,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3539,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u39 Z2017 39),Z3908,(R u39 Z2017 39),(R u39 Z2017 39)⟩,⟨(R u16 Z2448 16),Z4118,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R (R Z2644 u99 99) u113 113) u123 123),Z4155,(R u15 Z314 15)⟩,⟨Z1037,(R Z3094 u59 59),Z1037,Z1037⟩,⟨(R u96 Z1439 96),Z3704,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2224,Z3938,Z2224,Z2224⟩⟩,⟨⟨Z565,(R (R Z2748 u113 113) u125 125),Z565,Z565⟩,⟨Z1156,(R u63 Z3265 63),Z1156,Z1156⟩,⟨(R u96 Z1530 96),Z3803,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2300 u47 47) u61 61),Z4033,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z654,(R u127 Z2843 127),Z654,Z654⟩,⟨Z1235,Z3341,Z1235,Z1235⟩,⟨(R u39 Z1866 39),Z3880,(R u39 Z1866 39),(R u39 Z1866 39)⟩,⟨Z2343,Z4064,Z2343,Z2343⟩⟩,⟨⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R Z2935 u59 59) u61 61),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1341,Z3545,Z1341,Z1341⟩,⟨Z2057,Z3914,Z2057,Z2057⟩,⟨Z2466,Z4123,Z2466,Z2466⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z2664,Z4159,(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z3122 u123 123) u128 128),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3722,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2230,(R u97 Z3948 97),Z2230,Z2230⟩⟩,⟨⟨(R Z614 u80 80),Z2753,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1179 u95 95),(R u63 Z3270 63),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u96 Z1542 96),Z3830,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R (R Z2324 u101 101) u105 105),Z4041,(R (R Z2324 u101 101) u105 105),(R (R Z2324 u101 101) u105 105)⟩⟩,⟨⟨(R u16 (R u15 Z725 15) 16),(R Z2880 u55 55),(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,⟨(R u90 Z1262 90),Z3464,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u34 Z1910 34),Z3884,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨Z2359,(R u97 Z4092 97),Z2359,Z2359⟩⟩,⟨⟨Z935,(R (R (R Z2961 u105 105) u123 123) u125 125),Z935,Z935⟩,⟨(R (R Z1389 u95 95) u123 123),Z3579,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2089 u33 33),Z3918,(R Z2089 u33 33),(R Z2089 u33 33)⟩,⟨(R (R Z2486 u80 80) u128 128),Z4129,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100),Z2594,Z4136,(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u90 Z2995 90),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R (R Z1415 u26 26) u32 32),Z3613,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R Z2191 u47 47) u59 59),Z3929,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨Z522,Z2700,Z4165,Z522⟩,⟨Z1130,(R Z3201 u61 61),Z1130,Z1130⟩,⟨(R (R Z1496 u95 95) u125 125),Z3741,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2256,Z3956,Z2256,Z2256⟩⟩,⟨⟨Z628,Z2781,Z628,Z628⟩,⟨Z1192,Z3325,Z1192,Z1192⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3858,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨Z2329,Z4054,Z2329,Z2329⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z2898,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3505,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z3901,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩,⟨(R u127 Z2414 127),(R u97 Z4102 97),(R u127 Z2414 127),(R u127 Z2414 127)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z2641 u99 99) u113 113) u123 123),Z4140,(R u15 Z308 15)⟩,⟨Z1023,Z3086,Z1023,Z1023⟩,⟨(R u96 Z1427 96),Z3661,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2217 u99 99) u105 105) u123 123),Z3935,(R (R (R Z2217 u99 99) u105 105) u123 123),(R (R (R Z2217 u99 99) u105 105) u123 123)⟩⟩,⟨⟨Z548,(R (R Z2726 u55 55) u61 61),Z548,Z548⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1510,Z3773,Z1510,Z1510⟩,⟨Z2294,Z3960,Z2294,Z2294⟩⟩,⟨⟨(R u15 Z633 15),(R u127 Z2834 127),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1218,Z3335,Z1218,Z1218⟩,⟨(R u39 Z1763 39),Z3873,(R u39 Z1763 39),(R u39 Z1763 39)⟩,⟨Z2337,Z4061,Z2337,Z2337⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z2922,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3540,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u39 Z2019 39),Z3909,(R u39 Z2019 39),(R u39 Z2019 39)⟩,⟨(R u16 Z2450 16),Z4119,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z2646 u99 99) u113 113) u123 123),Z4156,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1038,(R Z3096 u59 59),Z1038,Z1038⟩,⟨Z1464,Z3706,Z1464,Z1464⟩,⟨Z2226,Z3939,Z2226,Z2226⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z2750 u101 101) u125 125),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1162,(R u63 Z3266 63),Z1162,Z1162⟩,⟨(R u90 Z1533 90),Z3806,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2302 u47 47) u61 61),(R u97 Z4037 97),(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u127 Z2847 127),(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨Z1247,Z3445,Z1247,Z1247⟩,⟨(R u39 Z1867 39),Z3881,(R u39 Z1867 39),(R u39 Z1867 39)⟩,⟨Z2345,(R u97 Z4082 97),Z2345,Z2345⟩⟩,⟨⟨Z917,(R (R Z2938 u59 59) u61 61),Z917,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),Z3574,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z2065,Z3915,Z2065,Z2065⟩,⟨(R Z2482 u128 128),Z4124,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z2665,Z4160,(R u1 Z424 1)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z3177,(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3733,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2233,Z3950,Z2233,Z2233⟩⟩,⟨⟨(R Z617 u80 80),Z2755,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1180 u95 95),(R u63 Z3272 63),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u96 Z1643 96),Z3835,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2325 u105 105) u125 125),Z4047,(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z726 15) 16),(R Z2881 u55 55),(R u16 (R u15 Z726 15) 16),(R u16 (R u15 Z726 15) 16)⟩,⟨(R u90 Z1265 90),Z3465,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u39 Z1971 39),Z3885,(R u39 Z1971 39),(R u39 Z1971 39)⟩,⟨Z2365,(R u97 Z4094 97),Z2365,Z2365⟩⟩,⟨⟨Z937,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z937,Z937⟩,⟨(R (R Z1390 u95 95) u123 123),Z3581,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 Z2119 34),Z3922,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R (R Z2487 u80 80) u128 128),Z4130,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R (R Z2615 u55 55) u59 59),Z4137,(R u1 Z212 1)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u90 Z2998 90),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z3620,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R Z2193 u47 47) u59 59),Z3930,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z525 15),Z2707,Z4166,(R u15 Z525 15)⟩,⟨Z1135,(R (R Z3225 u125 125) u128 128),Z1135,Z1135⟩,⟨(R (R Z1497 u95 95) u125 125),Z3756,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2268,Z3957,Z2268,Z2268⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z2802 u86 86) u102 102) u114 114),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1208 u32 32),Z3327,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3860,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨Z2332,Z4055,Z2332,Z2332⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z2901,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3536,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2011,Z3902,Z2011,Z2011⟩,⟨(R u127 Z2420 127),Z4114,(R u127 Z2420 127),(R u127 Z2420 127)⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z2642 u113 113) u123 123),Z4153,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1025,(R Z3092 u59 59),Z1025,Z1025⟩,⟨(R u96 (R u90 Z1432 90) 96),Z3684,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R (R (R Z2222 u99 99) u105 105) u123 123),Z3936,(R (R (R Z2222 u99 99) u105 105) u123 123),(R (R (R Z2222 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z2730,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 Z3260 127),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z3774,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2297 u47 47) u61 61),(R u97 Z4021 97),(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z634 15),(R u127 Z2837 127),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1228 96),Z3337,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u39 Z1764 39),Z3874,(R u39 Z1764 39),(R u39 Z1764 39)⟩,⟨Z2339,Z4062,Z2339,Z2339⟩⟩,⟨⟨(R u16 Z788 16),Z2932,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z3542,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u39 Z2020 39),Z3912,(R u39 Z2020 39),(R u39 Z2020 39)⟩,⟨(R u16 Z2453 16),Z4121,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),Z2647,Z4157,(R u15 Z317 15)⟩,⟨Z1064,(R (R Z3119 u123 123) u128 128),Z1064,Z1064⟩,⟨(R (R Z1469 u31 31) u61 61),Z3716,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2227,Z3944,Z2227,Z2227⟩⟩,⟨⟨(R u16 Z584 16),(R (R (R Z2751 u101 101) u113 113) u125 125),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1176 u95 95),(R u63 Z3267 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z3826,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨Z2306,Z4039,Z2306,Z2306⟩⟩,⟨⟨Z671,(R u127 Z2850 127),Z671,Z671⟩,⟨Z1248,Z3462,Z1248,Z1248⟩,⟨Z1872,Z3882,Z1872,Z1872⟩,⟨Z2348,(R u97 Z4084 97),Z2348,Z2348⟩⟩,⟨⟨Z922,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z922,Z922⟩,⟨(R (R Z1366 u31 31) u59 59),Z3575,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z2076,Z3916,Z2076,Z2076⟩,⟨(R (R Z2484 u80 80) u128 128),Z4127,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨Z512,Z2678,Z4162,Z512⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z3198 u61 61),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1481,Z3735,Z1481,Z1481⟩,⟨Z2235,Z3951,Z2235,Z2235⟩⟩,⟨⟨Z618,Z2762,Z618,Z618⟩,⟨Z1182,Z3317,Z1182,Z1182⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3837,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R (R Z2326 u101 101) u125 125),Z4048,(R (R Z2326 u101 101) u125 125),(R (R Z2326 u101 101) u125 125)⟩⟩,⟨⟨(R u15 Z735 15),(R Z2883 u55 55),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u90 Z1268 90),Z3467,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3886,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,⟨Z2371,(R u97 Z4096 97),Z2371,Z2371⟩⟩,⟨⟨(R Z940 u17 17),Z2965,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1394,Z3591,Z1394,Z1394⟩,⟨(R u34 Z2122 34),Z3923,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2499,Z4131,Z2499,Z2499⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576589 ok2576589)
