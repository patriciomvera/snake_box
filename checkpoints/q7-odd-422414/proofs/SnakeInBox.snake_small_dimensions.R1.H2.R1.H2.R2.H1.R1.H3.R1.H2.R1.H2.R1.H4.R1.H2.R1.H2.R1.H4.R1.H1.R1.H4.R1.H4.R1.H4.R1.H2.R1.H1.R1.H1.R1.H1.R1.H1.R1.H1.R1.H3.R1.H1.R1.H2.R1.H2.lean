import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2573743 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354072559706) (lf 141838208024582) (lf 141838208024582)) (lf 837765199746654346) (lf 14832836821) (lf 16980541660)) (node (lf 3154255887) (lf 8855301943827497320616) (lf 68725718556701) (lf 3424567)) (node (lf 963870386017198214) (lf 1116992775226982552) (lf 66528037642281) (lf 3482023)) (node (lf 10805780625) (lf 15638012103) (lf 8657969257) (lf 119857237147676))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 119311441748119) (lf 3260675)) (node (lf 792713258540826760) (lf 133603213615283) (lf 139103053717661) (lf 3547567)) (node (lf 50029725442059) (lf 102816283967642) (lf 1925227) (lf 3219847)) (node (lf 56628003266567) (lf 128656552321162) (lf 134706483585203) (lf 102266795671606))) (node (node (lf 900812294115631238) (lf 1071953480082833550) (lf 119311441764505) (lf 3490077)) (node (lf 14161207443) (lf 12148170901) (lf 14899970208) (lf 3408215)) (node (lf 981886983818403986) (lf 1581121) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 1035923583082487942) (lf 7583899665) (lf 139104933028083) (lf 131953878499386))) (node (node (lf 11476885643) (lf 91882494582086001678942224) (lf 12765570287955625001034) (lf 3326247)) (node (lf 3691192343) (lf 16711606453) (lf 1612345298024710182) (lf 3457383)) (node (lf 990878240020267148) (lf 1468220762355195910) (lf 139104396091565) (lf 105563317338136)) (node (lf 58827026571307) (lf 133605092909203) (lf 1693423836756607064) (lf 1917034)))) (node (node (node (node (lf 9799024774) (lf 133056342933606) (lf 9799024774) (lf 9799024774)) (lf 3288703019) (lf 14832803989) (lf 25636634718)) (node (lf 96216999387275) (lf 63225610018867) (lf 16980353243) (lf 3359035)) (node (lf 1261056275853262868) (lf 33539064487963) (lf 132506789404873) (lf 3424627)) (node (lf 368681) (lf 1044953874296258696) (lf 1085498367919587504) (lf 133051376877596))) (node (node (lf 13355901063) (lf 1360113478899417126) (lf 8191327264458147414166) (lf 3449251)) (node (lf 1204243) (lf 133602945163411) (lf 6376087639) (lf 3293509)) (node (lf 3959644171) (lf 35738222026781) (lf 1630362445917274154) (lf 3441021)) (node (lf 10847144912192706764806) (lf 7315497035) (lf 134156727763122) (lf 119858981978166))) (node (node (lf 2885804043) (lf 26941189365777) (lf 136903762043081) (lf 3440927)) (node (lf 7748434236364146507923) (lf 1499191) (lf 63229100089443) (lf 3359067)) (node (lf 10478020865789331144716) (lf 175930450911280) (lf 68726792478797) (lf 1179664)) (node (lf 7046766631) (lf 63227623530515) (lf 139104664576181) (lf 1572928))) (node (node (lf 42333143965709) (lf 132503030849705) (lf 122610379350227) (lf 3359023)) (node (lf 5838659603) (lf 12282306713) (lf 131407143526567) (lf 3359083)) (node (lf 1288081172219478030) (lf 127008023044231) (lf 1135037413930401964) (lf 126454038577176)) (node (lf 10994520702001000833034) (lf 1089990970819895442) (lf 16712114393) (lf 2064508)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 48934106587159) (lf 8658067569)) (node (lf 95667176464518) (lf 63225878470707) (lf 139103053766861) (lf 3277117)) (node (lf 14563877001) (lf 1414163272303001626) (lf 136905372803273) (lf 3342709)) (node (lf 1482925) (lf 58829979607051) (lf 1990771) (lf 105564793733166))) (node (node (lf 40133852274697) (lf 97318524510375) (lf 999917328870719638) (lf 3383707)) (node (lf 3422773267) (lf 1089971177462849682) (lf 1827031) (lf 3342663)) (node (lf 120407060603027) (lf 68723570860077) (lf 131407546245291) (lf 3383707)) (node (lf 100616656707719) (lf 7315628109) (lf 2007157) (lf 136351656640566))) (node (node (lf 5033517067) (lf 62125695688745) (lf 14564368537) (lf 3178789)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 15705358563) (lf 3539291)) (node (lf 121506840682651) (lf 178126521466952) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 11342766217) (lf 120410953392339) (lf 1135043461982863540) (lf 128655746220096))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 122610245066955) (lf 3506479)) (node (lf 118207768879251) (lf 16711688373) (lf 1044962122311188646) (lf 3539307)) (node (lf 1288081172219478030) (lf 126458200121478) (lf 16175194287) (lf 136349643374616)) (node (lf 129204361732267) (lf 7852433491) (lf 68727329366077) (lf 131955757547606)))) (node (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 12617996333166656798742) (lf 8657969217)) (node (lf 3288473615) (lf 11289920815357093109778) (lf 14832803997) (lf 3440961)) (node (lf 1946378251) (lf 102816283967642) (lf 1117024664621465768) (lf 3449251)) (node (lf 56628003282983) (lf 120410282221707) (lf 1666395641519685682) (lf 131953073193006))) (node (node (lf 92919001391241) (lf 131403384971407) (lf 66526426865689) (lf 3227925)) (node (lf 12013707411) (lf 7852171315) (lf 14832836769) (lf 3244369)) (node (lf 120409073868947) (lf 68723839311917) (lf 131407411962027) (lf 3506559)) (node (lf 127005338427527) (lf 15906611405) (lf 68727329415221) (lf 117660227125306))) (node (node (lf 13624254603) (lf 35737416572945) (lf 9150562459341049888920) (lf 3309861)) (node (lf 954862087519273109) (lf 100617327796375) (lf 57731273482279) (lf 3309923)) (node (lf 121506840682637) (lf 14228750536) (lf 139104127639757) (lf 138548129792016)) (node (lf 1384585) (lf 120410819158163) (lf 2039929) (lf 138551351017536))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 999920078253801626) (lf 3277107)) (node (lf 118209782145171) (lf 16711688345) (lf 66528037642343) (lf 3285391)) (node (lf 106113677893777) (lf 7047028807) (lf 1080995317913796782) (lf 102265050841116)) (node (lf 102816082649227) (lf 14564368595) (lf 14020102025498287898684) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 1053937981860438154) (lf 16443449557) (lf 16980476124)) (node (lf 3154239499) (lf 8855234388183685070992) (lf 68725718491165) (lf 3473719)) (node (lf 963870385950048390) (lf 1116998272785121432) (lf 13282196222757367775272) (lf 3539313)) (node (lf 12953329817) (lf 13490512009) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (lf 11208351879) (lf 26941189349415) (lf 122609976631447) (lf 3293443)) (node (lf 792721505079378060) (lf 133602810945683) (lf 139103053652125) (lf 3178821)) (node (lf 50031738724379) (lf 102816283967642) (lf 59930564976683) (lf 3375485)) (node (lf 56628540137479) (lf 1679437) (lf 133605898215603) (lf 105565330604086))) (node (node (lf 900812294652502150) (lf 1071952929991475342) (lf 14564384969) (lf 3522845)) (node (lf 12013756563) (lf 16443154611) (lf 14899937440) (lf 3424599)) (node (lf 981886983818403978) (lf 1441222253865304112) (lf 1071985919098699946) (lf 100065222246416)) (node (lf 1035927981128999046) (lf 184723054329872) (lf 136905641320661) (lf 133053390143546))) (node (node (lf 13624369291) (lf 106114751783085) (lf 12765570287955625000986) (lf 3162411)) (node (lf 5838675991) (lf 12953510057) (lf 128108608643271) (lf 3178857)) (node (lf 990879889489035404) (lf 1468229558448218118) (lf 132507057627309) (lf 1245208)) (node (lf 32438747488267) (lf 133605361344659) (lf 1693423836756508760) (lf 1966192)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 16443416725) (lf 1958111)) (node (lf 96216999387271) (lf 63225878454323) (lf 14832853149) (lf 3391803)) (node (lf 1261056275853262856) (lf 33539064422427) (lf 132506789404841) (lf 3506547)) (node (lf 160532187676712) (lf 1663051) (lf 132507124990128) (lf 136349911810076))) (node (node (lf 13356032135) (lf 1360113478899417102) (lf 999917878962176150) (lf 3482023)) (node (lf 1812127763) (lf 133603213598867) (lf 778331) (lf 3342661)) (node (lf 6107127819) (lf 68723839311931) (lf 1630361895557480490) (lf 3473789)) (node (lf 100617059377319) (lf 5167996941) (lf 1099011914909499570) (lf 126456051843126))) (node (node (lf 5033287691) (lf 62125695688749) (lf 119311441666201) (lf 3473695)) (node (lf 15944596496403) (lf 170427993702438) (lf 194620672491619) (lf 3391835)) (node (lf 10478164980977407000588) (lf 12953460897) (lf 68727060930637) (lf 117657408552976)) (node (lf 7046832169) (lf 63228026216531) (lf 134706483601589) (lf 117660629778496))) (node (node (lf 9887797121270329483274) (lf 106114751783057) (lf 121510733439179) (lf 3408175)) (node (lf 3691175943) (lf 16711606441) (lf 1071984270166999238) (lf 3391851)) (node (lf 157236471218198) (lf 126458200129735) (lf 1135039063399170220) (lf 128653061865496)) (node (lf 10994736881380184383498) (lf 1089990970954113170) (lf 16712016089) (lf 119861129461846)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 47834326425623) (lf 8658067521)) (node (lf 95667109314694) (lf 63225610002451) (lf 121510733389981) (lf 3350935)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 136905372803241) (lf 3252619)) (node (lf 12081004712) (lf 1486237360156401674) (lf 64329148424243) (lf 1425454))) (node (node (lf 84122371432583) (lf 131403519221931) (lf 1777753) (lf 3244301)) (node (lf 5570256915) (lf 1089973376486105234) (lf 14967070935) (lf 3162443)) (node (lf 102814874558603) (lf 68723570860061) (lf 130307900334283) (lf 3408255)) (node (lf 127004935774343) (lf 14832738507) (lf 68727597867123) (lf 138550679928886))) (node (node (lf 9597722763) (lf 35737416622097) (lf 16711885001) (lf 3195173)) (node (lf 117108525703317) (lf 12282388647) (lf 16242229475) (lf 3318163)) (node (lf 86322065875085) (lf 1679561) (lf 139104396091627) (lf 131951059927056)) (node (lf 15637749927) (lf 133605092925651) (lf 1117027414004367540) (lf 131954281152576))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 122610245066907) (lf 3522863)) (node (lf 100615582834823) (lf 16711590041) (lf 1071984270166769830) (lf 3178861)) (node (lf 88521223381137) (lf 1646665) (lf 16040943847) (lf 138548666662936)) (node (lf 102815948431499) (lf 7852466261) (lf 14020102025498824900700) (lf 133055269191766)))) (node (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 12617996332616565440534) (lf 3162371)) (node (lf 88520417992845) (lf 102816619602099) (lf 16980353229) (lf 3473729)) (node (lf 3959660571) (lf 12550815914) (lf 1080992019110232232) (lf 3473785)) (node (lf 56628540153895) (lf 129206375243915) (lf 1666395090623021106) (lf 133052584837166))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 66526426767385) (lf 3375385)) (node (lf 14161191059) (lf 4094074901) (lf 14899970264) (lf 3293523)) (node (lf 120409073868939) (lf 68723839311901) (lf 1071986469458690250) (lf 3539327)) (node (lf 127005875298439) (lf 15906480269) (lf 68727597867093) (lf 119859250413626))) (node (node (lf 10403045515) (lf 62126769446953) (lf 1794139) (lf 3326245)) (node (lf 1237015) (lf 100617260679318) (lf 1612345848116297798) (lf 3342691)) (node (lf 720662262378037388) (lf 1630279) (lf 139104127639725) (lf 85772107743256)) (node (lf 1908905) (lf 133604958691475) (lf 66528306077785) (lf 1753174))) (node (node (lf 1171471) (lf 132503030800529) (lf 999919527894007962) (lf 3309875)) (node (lf 118209782145159) (lf 16711491737) (lf 66527500755017) (lf 3375473)) (node (lf 10805813393) (lf 729161) (lf 1974385) (lf 105563585773596)) (node (lf 129205167055019) (lf 14832804051) (lf 139104664527069) (lf 128657491050586))))) (node (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 1053944578930204810) (lf 14564368533) (lf 139104597410012)) (node (lf 3154239495) (lf 1466419) (lf 14832853205) (lf 3506487)) (node (lf 1253401) (lf 1531963) (lf 13282196226605859799080) (lf 3359091)) (node (lf 12953329809) (lf 15638143177) (lf 132507057856689) (lf 128653330300956))) (node (node (lf 13355835527) (lf 26941189349391) (lf 118211661586583) (lf 3326211)) (node (lf 792721505079378056) (lf 102816619585683) (lf 9298154428528259072156) (lf 3195205)) (node (lf 3959644179) (lf 35738222026805) (lf 1630362445917470794) (lf 3391869)) (node (lf 10846928735012546469894) (lf 630859) (lf 134156727894226) (lf 1490998))) (node (node (lf 900812294652559497) (lf 1450033) (lf 16711885015) (lf 3359007)) (node (lf 14161240211) (lf 1482901) (lf 14765719712) (lf 3490135)) (node (lf 981886983751221386) (lf 175930450911292) (lf 1941613) (lf 102264245534736)) (node (lf 1384489) (lf 1728595) (lf 136905641320629) (lf 136351925076026))) (node (node (lf 13624500363) (lf 132503030849709) (lf 12765570287955624935450) (lf 3244331)) (node (lf 47832447000599) (lf 12953510041) (lf 128108608413863) (lf 3309929)) (node (lf 1812127759) (lf 127008023060679) (lf 139104127393965) (lf 117657945423896)) (node (lf 58827831894059) (lf 981902380739747986) (lf 136905641238745) (lf 1982578)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 9003002018649834406036) (lf 1949918)) (node (lf 79174434898054) (lf 63225475784723) (lf 139103053766869) (lf 3506491)) (node (lf 10805780631) (lf 32439015923739) (lf 136904835915977) (lf 3539315)) (node (lf 1417385) (lf 58829979623499) (lf 132507124957360) (lf 138548935098396))) (node (node (lf 7305658333200028598407) (lf 1360113478899384334) (lf 972895731106496662) (lf 3514795)) (node (lf 3422740499) (lf 837769598330101906) (lf 778327) (lf 3162439)) (node (lf 6107389979) (lf 33539064504349) (lf 131407546245347) (lf 3539325)) (node (lf 96218610196615) (lf 761933) (lf 1099011914909499570) (lf 128655075131446))) (node (node (lf 2885902347) (lf 35737416622121) (lf 136903762043033) (lf 3490079)) (node (lf 46731190542357) (lf 170427993702422) (lf 194621209362531) (lf 3440987)) (node (lf 10478164998020038606868) (lf 12953452704) (lf 68727060930605) (lf 119856431841296)) (node (lf 11879653543) (lf 50033618214931) (lf 139104933028053) (lf 119859653066816))) (node (node (lf 95117487743115) (lf 132504104607919) (lf 121510733439131) (lf 3440943)) (node (lf 5838659591) (lf 16711606425) (lf 1071984270166999206) (lf 3441003)) (node (lf 157236471218190) (lf 117661167575174) (lf 16175194347) (lf 131951596797976)) (node (lf 102816082665643) (lf 5973385299) (lf 136905574121688) (lf 126458199326806)))) (node (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 12617996333166656897094) (lf 8658034801)) (node (lf 1187857) (lf 11289668611578937106450) (lf 139103053766813) (lf 3375425)) (node (lf 1269787) (lf 1414162721943142426) (lf 132506789159081) (lf 3375481)) (node (lf 1368103) (lf 1486246156249423882) (lf 1666395641519816786) (lf 126455514972206))) (node (node (lf 92918464454791) (lf 131403519221927) (lf 66526426882133) (lf 3244303)) (node (lf 5570453523) (lf 1482805) (lf 14967087321) (lf 3342667)) (node (lf 120407060603019) (lf 35738221977629) (lf 130307900334251) (lf 3441023)) (node (lf 100617059360903) (lf 15906480331) (lf 66528306159701) (lf 105565599039546))) (node (node (lf 10403029131) (lf 62126769446959) (lf 14564270233) (lf 3227941)) (node (lf 954862087250813074) (lf 12282388631) (lf 16242262243) (lf 3514795)) (node (lf 121506572230805) (lf 1745097) (lf 132507057873101) (lf 133050571571216)) (node (lf 1450153) (lf 118211795902611) (lf 1135041812513849524) (lf 133053792796736))) (node (node (lf 918820095555379338) (lf 132503030833297) (lf 999920078253867210) (lf 3211569)) (node (lf 118207768879239) (lf 12953395353) (lf 1071983720075411622) (lf 3244397)) (node (lf 106113677893785) (lf 598087) (lf 16040943791) (lf 95667980976156)) (node (lf 129205167038635) (lf 7852499029) (lf 14020102025498824900668) (lf 136353804124246)))) (node (node (node (node (lf 11208302727) (lf 136355683172466) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 122610110882003) (lf 3187075)) (node (lf 97316511015053) (lf 133602945179827) (lf 14832738461) (lf 3506497)) (node (lf 6107144219) (lf 12550815898) (lf 1117020816129196200) (lf 3539321)) (node (lf 30239724199943) (lf 129207314768011) (lf 134706483716307) (lf 136351119769646))) (node (node (lf 110512261243017) (lf 1071953480082866342) (lf 14564384981) (lf 3424537)) (node (lf 10403111059) (lf 7852236853) (lf 122060556402848) (lf 3342675)) (node (lf 837755303000948874) (lf 68723570810909) (lf 1071986469458690218) (lf 83572547584016)) (node (lf 819750800968704134) (lf 1062970472097464460) (lf 68727597867061) (lf 126456320278586))) (node (node (lf 11476787339) (lf 62125695639569) (lf 51133398278219) (lf 3162407)) (node (lf 1677910035) (lf 12953510069) (lf 1612345848116297766) (lf 3359079)) (node (lf 990879889489084564) (lf 56630687899719) (lf 130307900154029) (lf 100065759117336)) (node (lf 1400875) (lf 133605361377491) (lf 13872528070710125199448) (lf 1785946))) (node (node (lf 1140973579) (lf 132504104607889) (lf 1810525) (lf 3359031)) (node (lf 819738705199775878) (lf 864791196094234776) (lf 66527500754985) (lf 3441009)) (node (lf 12953329821) (lf 860233) (lf 62129722695729) (lf 1277980)) (node (lf 129204361715851) (lf 16443416787) (lf 139104597410012) (lf 131956025983066))))) (node (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 16443482325) (lf 1056863)) (node (lf 9961448974183116652550) (lf 32439284441139) (lf 14832853197) (lf 3522871)) (node (lf 48929945346069) (lf 33539064487979) (lf 136905372803303) (lf 3391859)) (node (lf 864779649611399312) (lf 15638012041) (lf 132507124990184) (lf 131951865233436))) (node (node (lf 11208417415) (lf 26941189316623) (lf 999917878962176198) (lf 3350935)) (node (lf 792721505079361672) (lf 133603213631667) (lf 1826911) (lf 3227973)) (node (lf 6107127827) (lf 35738222026797) (lf 1630362445917470762) (lf 3416479)) (node (lf 10847144907794660253702) (lf 6241755211) (lf 134156727894194) (lf 117659958689846))) (node (node (lf 1006739467) (lf 35737416622125) (lf 14564384921) (lf 3408159)) (node (lf 14161436819) (lf 2007221) (lf 1859683) (lf 3539287)) (node (lf 51131384569883) (lf 1441222253865304112) (lf 68727060930667) (lf 105562780467216)) (node (lf 3288670247) (lf 50033618231379) (lf 139104664576213) (lf 138550948364346))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 12765570287405265141786) (lf 3309867)) (node (lf 3691175955) (lf 16711688375) (lf 131407143526599) (lf 3342697)) (node (lf 157231907782670) (lf 118210990497927) (lf 1080994218401956012) (lf 119856968712216)) (node (lf 58827026554891) (lf 1089988771796639890) (lf 16712114409) (lf 2031736)))) (node (node (node (node (lf 2617368583) (lf 131957099724906) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 1761367) (lf 8658067577)) (node (lf 95667176464522) (lf 32439284424723) (lf 121510733455517) (lf 3522875)) (node (lf 14563877013) (lf 1414163272303001642) (lf 136904835915945) (lf 3277173)) (node (lf 1482921) (lf 58829040082955) (lf 132506990739632) (lf 100067235512366))) (node (node (lf 13745036271623) (lf 1360112928808026126) (lf 999917878962077846) (lf 3547567)) (node (lf 5570224147) (lf 1089973376620331187) (lf 1827035) (lf 3211591)) (node (lf 102814874558611) (lf 68723570860085) (lf 131407546245323) (lf 3359103)) (node (lf 127005338443943) (lf 893005) (lf 133605831098546) (lf 131953610063926))) (node (node (lf 5033385995) (lf 26941189333009) (lf 16711885013) (lf 3522847)) (node (lf 10182981059645284720658) (lf 170427993604118) (lf 133606435250403) (lf 3490139)) (node (lf 10478164998020038606860) (lf 696397) (lf 13429734148749316948012) (lf 126453501706256)) (node (lf 1384615) (lf 12470404365078758055954) (lf 139104933028021) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 121510733373595) (lf 3457327)) (node (lf 5838921751) (lf 12953493657) (lf 8781695141208057757862) (lf 3457387)) (node (lf 157236471185422) (lf 126457260597382) (lf 16175194343) (lf 133051108442136)) (node (lf 96218878664843) (lf 6241820755) (lf 2072701) (lf 128657222615126)))) (node (node (node (node (lf 4765048839) (lf 133057014022256) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 12617996333166656897046) (lf 8658034753)) (node (lf 26939175854093) (lf 11289920813158069854226) (lf 16980353237) (lf 3408193)) (node (lf 1946378259) (lf 102816351084699) (lf 136904835670185) (lf 3424633)) (node (lf 30239724216359) (lf 129207314784459) (lf 1666395641519816754) (lf 128654538260526))) (node (node (lf 110511187370119) (lf 131403384971431) (lf 66526426882073) (lf 3178773)) (node (lf 10403094675) (lf 4094074931) (lf 14967087265) (lf 3178833)) (node (lf 120409073885339) (lf 68723839311925) (lf 130307900137643) (lf 3473791)) (node (lf 127005875364007) (lf 13758980237) (lf 66528306159669) (lf 1523770))) (node (node (lf 11476770955) (lf 62125695688721) (lf 16711884953) (lf 3260709)) (node (lf 954862087519248530) (lf 12282290327) (lf 1892455) (lf 3162467)) (node (lf 121506572230797) (lf 1745101) (lf 132507057873069) (lf 136349106503696)) (node (lf 15637815465) (lf 133605361361107) (lf 1135043461982617780) (lf 136352327729216))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 999920078253867162) (lf 3162419)) (node (lf 118209782161559) (lf 16711688361) (lf 1908841) (lf 3342701)) (node (lf 10805813401) (lf 5973286983) (lf 16040911023) (lf 100066027552796)) (node (lf 129204227498123) (lf 6241820693) (lf 14020102025498824769596) (lf 138552827412566)))) (node (node (node (node (lf 13355786375) (lf 138554706460786) (lf 13355786375) (lf 13355786375)) (lf 1062946280693907596) (lf 119311441748167) (lf 3227907)) (node (lf 720655664502898824) (lf 102816485367955) (lf 16980353181) (lf 3522881)) (node (lf 50029725442067) (lf 12550750362) (lf 1117024664621220008) (lf 3187075)) (node (lf 56628540203047) (lf 119860459298954) (lf 134706483716275) (lf 138550143057966))) (node (node (lf 756688309946753158) (lf 1071953480082866318) (lf 136903762043093) (lf 3375389)) (node (lf 12013723795) (lf 1482931) (lf 122060556402848) (lf 3359063)) (node (lf 981870491076804746) (lf 95509714816837451367415836) (lf 1071986469458493610) (lf 85771570872336)) (node (lf 1035927981531660455) (lf 7583932433) (lf 13724936103172250435636) (lf 128655343566906))) (node (node (lf 13624270987) (lf 62126769446929) (lf 51133398212635) (lf 3211559)) (node (lf 1677910023) (lf 12282405017) (lf 1612345848116068390) (lf 3424615)) (node (lf 990879889489084556) (lf 56630687883271) (lf 139104396091597) (lf 102264782405656)) (node (lf 32438747504683) (lf 120410953375891) (lf 1693423836756607080) (lf 1884262))) (node (node (lf 1140973575) (lf 7084346957107568115856) (lf 68725718605853) (lf 3408183)) (node (lf 963870386017198226) (lf 1116998272919437480) (lf 66528037642313) (lf 3457393)) (node (lf 106113677861009) (lf 14564270279) (lf 7584194609) (lf 117658213859356)) (node (lf 129205167022219) (lf 14295916693) (lf 16980541676) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e42411c3dd084d 0x1d1a3c8c25704be 0x1d063c8874104aa 0x191236ec7310db9) (w 0x209634a87918e62 0x1cc434a482782d6 0x20ae096816a9053 0xd2434fc62f0d3d)) (q (w 0xd24316869c905b 0x45418e469d8c9a 0x20c638c8716905f 0x1c5e38b87190df9) (w 0xd62419c4cf09d5 0x1cc4334444b8896 0x177241ac7150cd3 0x1cbc304483789f2))) (q (q (w 0x1cc438a48398c62 0x20f6398872e9077 0x1962344c7310d11 0xd440c586a90da6) (w 0x210631586e0907f 0x73c16d484389c2 0x20f641e8714908b 0x212641b88478c12)) (q (w 0x147a41dc83b0cf9 0x18bc327484b83a6 0x21360fd82428c9f 0xc7a427c19f0451) (w 0xa9c18d485183ba 0x215612a834890a7 0x18b439cc7390c11 0x1c0432548578c9a)))) (q (q (q (w 0xca43c348598cde 0xd14194878090b7 0x217e0ca82da90bb 0x8aa430c12d02d9) (w 0xaac004486383ca 0x19de38f867690cb 0xa5e0c582970ca2 0x175a433c32b0685)) (q (w 0xcbc2fa4869858e 0x160a435c60f0b7a 0x10a436c2510a02 0x1c5c2c14043803a) (w 0x151c27c87178bc6 0x17c29f486f8c1e 0x21640b64871847e 0x21d615f82ac90e7))) (q (q (w 0x1a5243bc2170bfd 0x154c2c348798d12 0x18cc389863890f7 0x18e625784c08c67) (w 0x16a243ec7130d4d 0x154c29d487f8b82 0xd1c412816e9103 0x221617781929107)) (q (w 0x17b2443c4550985 0x18c439148898a22 0x18a631486808c63 0x1a5a322c6310c89) (w 0x22340c7250e4e 0x1b22098c131026a 0x1c9c34546978e62 0x1eea446c6471117))))) (q (q (q (q (w 0x4cc00441318262 0x4c6098888f825e 0x1aaa448c6970e45 0x1cd430448938c4e) (w 0x126c24b83588e6b 0x180c10d834c912b 0x221617a8884912f 0x19ba225c4410895)) (q (w 0x1a6c11688998c56 0x50c00381408d37 0x50e25687da8283 0x1a1233ec7310cf9) (w 0x226e32682cf0c5a 0x1924361c7190d85 0x1c5439886be913b 0x227e31486488d7f))) (q (q (w 0x182433787010e6d 0x19ca451c22d1143 0x1b1c11686738c5e 0x229e131834c914b) (w 0xd62454c1b705b5 0x1c9c39248ab8922 0x18b6316864c915b 0xd42326c2630325)) (q (w 0xbd40c948af8d46 0x62c313865a9163 0x2402d82428c4f 0xc7c18d80c305a6) (w 0x12c4306465b83da 0x1936133864c9167 0x22d618e80610635 0x8f245bc1f90011)))) (q (q (q (w 0x7ec29f48b983f6 0x22f6445867e9177 0x14f245fc5c10b4d 0x1c9c36548c1899e) (w 0x1f5a462c6c11187 0x17b2463c6130c1e 0x18643eb48c98b82 0x141c3f648cb8c2a)) (q (w 0x19341a648cd8fe2 0x2346139834c919f 0x19bc315864b02dd 0x6dc2bb84f28cdf) (w 0x23560db824291a7 0x235e40483cb0ff1 0x236619583290f19 0x18241a388290e5d))) (q (q (w 0x1ef419487828e5f 0x137e27c84de91b7 0x35a46ec69d02dd 0x2de05b840902aa) (w 0x8b20aac2c101ad 0x46c3c142c18cde 0x215c0b748df8f7a 0x238e14d831a91c3)) (q (w 0x1bfa472c3850b19 0x1cc437446ff8c56 0x239e27b858c8dd3 0x23a619981e50625) (w 0x23ae0c681910601 0xd22476c2530691 0x1a6e30382530d36 0x1c12384c7190e11)))))) (q (q (q (q (q (w 0x76c2c647318e62 0x23c6317870c91df 0x6fa479c1d504fd 0x1a041a248f5839e) (w 0x1c9c33f48f78bee 0xa1418d48f98e0e 0x1c1247ec1dd11f7 0x1c542f146318c62)) (q (w 0x23fe15f831c8e0b 0x186a480c1d50325 0x432889038e3e 0x7840f389058316) (w 0x1c1e3938706920f 0x8ba484c7310e29 0x186c000490b83ca 0x16cc2cc461b8c3a))) (q (q (w 0xb3c41d85e28c3b 0x1a2c393866a9077 0x1a2e43c83128cd7 0x21e63e281e50f39) (w 0x1a3a486c2910629 0x16cc2fb462f8c5e 0x243e0cf84e08d1f 0x1c8a488c32b0f91)) (q (w 0x18ac34146898d12 0x18403185428c57 0x17402f85429227 0x1c1627c870480bf) (w 0x14f248ac4f90bc5 0x16c430049178aa6 0x246e2a985fc9233 0x22aa48ec8350bc5)))) (q (q (q (w 0x22ae23a848d891a 0x10a248fc4030ba5 0x1802214c44b01e2 0x11b418f49218586) (w 0x249609c84769247 0x1b82377c7010ddd 0x1c9c375462b8c56 0x14aa375c67f0dc3)) (q (w 0x151430147018992 0x24a62848586924f 0x1632495c19f0595 0x101c301492d848a) (w 0x1ace38f86b2925f 0x12ea498c5b30fd1 0x13dc2f149338912 0x1e641298752926b))) (q (q (w 0x24e61108255126f 0x245249bc741126d 0x151c2fc49158c0e 0xfe41fd84ba9277) (w 0x24fe1ee847a927b 0x1b7a4a0c4b90855 0x121c25d46df8e32 0x121c1ac494386b2)) (q (w 0x251e2438474928b 0xd624a4c3330ef5 0x23c42cd494b8802 0x2f421548f18d0e) (w 0x25064a08476929b 0x161c2c581d70a39 0x10f42218358929f 0x254e229835892a3))))) (q (q (q (q (w 0xb6a4aac9090bc1 0x6341814957850a 0x256e4a884ba92b3 0xfec1ac495d894e) (w 0x17b416385d492bf 0x258e242894492c3 0x1f424b2c4370bc1 0xb324b3c7cf0992)) (q (w 0x129c25d48bd917a 0x13dc2d885ec92d3 0x1bec39185830be6 0xafc17e496b8c0e) (w 0x17b40ed851a92db 0x25c626c858292df 0xb6c4b9c1cf0381 0x243414888bc92eb))) (q (q (w 0x644141834c917b 0x240c351490d831e 0xbc351c3510002 0x42c06680cb0062) (w 0x15d4268402f8212 0x75418040318aee 0x131c2d340cb869a 0x42615382da819b)) (q (w 0xd4c1ab84590985 0x240e15383228217 0x1e4a4bbc4030bf9 0xdb24bcc74904a6) (w 0xf74215497b86fe 0x25fe20385a492fb 0x17b24c0c4890c01 0xdfc215498383b6)))) (q (q (q (w 0x2043a149858862 0x23023c7c78f130f 0x3ec00448c18ae6 0xecc23b498981f2) (w 0x38c0b5498b88f6 0xa9c2d7498d895a 0x26463938646931f 0x17824c9c1850981)) (q (w 0x16cc41ec609107a 0x265e4618732932b 0xc4a4ccc4cf0b49 0x1114215499b911a) (w 0x11d403183a0933b 0x227c0b7499f88ee 0xcec1a249a1859a 0x16842e949a38c26))) (q (q (w 0xee42b449a58586 0x26a62a38524934f 0x1b2a4d5c5070b19 0x21f435c46cb9322) (w 0x130235cc3c306a2 0xf1c351487d8c16 0x11441ac4991879a 0x91447349ad88aa)) (q (w 0x26be1a485e311cf 0x269a4a9c44f12a5 0x26c62c685870436 0x169a4d9c11b02d5) (w 0x215c0b549b5854e 0x26e644f82cc936f 0x13b24ddc1ff1205 0x10cc26249bd8a16))))))) (q (q (q (q (q (q (w 0x27063998608937f 0x8024e1c7250e4e 0x270c2f949c5842e 0x1c943938732938f) (w 0x1aae35583508e4b 0x26f2393c1d90149 0x6ce0c9856b0366 0x17e2362c6d50d89)) (q (w 0x130a392c6090e4a 0x1c10047338302 0x2726317873a937b 0x1a1a4e5c609062a) (w 0xb3439d86878d42 0x273e07289cd8c12 0x274621380290855 0x2824e9c27911dd))) (q (q (w 0x10cc25d4035806a 0x27441b7842693ab 0x2766219842693af 0x18224edc4450975) (w 0x3bc0b547378e6e 0x277e1dc84ba93bb 0x136a423c8470bc5 0x15cc30649e189f2)) (q (w 0x27960e784ec93c7 0xa742d349e78a1e 0x1a9c1a849e98b8a 0x27ae07782cc8d4f) (w 0x27b6276802b06d9 0x212c27a49ef89d6 0x141c2f6484b89d6 0x27ce2e085fc93e3)))) (q (q (q (w 0xc524fac44513ad 0xe5c4a349f7825a 0x27e60968464928f 0x175a354c6a906a1) (w 0x27ee2d285af0586 0x19861a888930cc1 0x136c27081c90a09 0x224e2b6860c8393)) (q (w 0x11ea367c6d50d9d 0x272430449fd8276 0x1b2641486c89393 0x1032414c56d129d) (w 0x10f44eb40d381a6 0x14ec032839e881b 0x272418849ff8a7a 0x171c24b85fc9393))) (q (q (w 0x280e21984c29403 0x118a502c11508c5 0x130a4cbc609132e 0x12ea503c4c10802) (w 0x141c2c34a09895e 0x283630584ba9417 0x552021c1d10085 0x12cc49f41558172)) (q (w 0x24de1a08936927f 0x20da4edc4b113b5 0x12ac41548378c2a 0x21b630a886c9057) (w 0x2502507c4990975 0x188c00049418966 0x189631280008c47 0x230fc61f0001))))) (q (q (q (q (w 0x19440c540018c42 0x1946329818a8c43 0x62a329c6550315 0x19640c546558cae) (w 0xd4635283508317 0x18f2304c73b0c11 0x1b54320463d8e32 0x190e35086428c83)) (q (w 0x1ab232bc71f0dad 0x1c7c32e46598e3e 0x198e38f86628cbb 0xd42328c7210ca1) (w 0x1c4c30f43518e42 0x194e38986528c3f 0x2350c7130d4d 0x1be432a40018df2))) (q (q (w 0x1a9636986ba8cab 0x1aa2311c6d30c45 0x1a4c31246a78da6 0x1a4e1fe89a48c4b) (w 0x1832354c4ad13b9 0x14742c646ad895e 0x15a410d818d0d77 0x1b5616a88748da7)) (q (w 0x263200ec01d0381 0x127426041c1825a 0x1be623e84c08daf 0x2702389c3290689) (w 0xee42c547199186 0xf9406385a68e3f 0x13ec27e883e8e43 0x269603082028e77)))) (q (q (q (w 0x25d600280c112e9 0x1a524eec0c50639 0x1b2c0b64a119072 0x2856311867a9427) (w 0x263250bc2790325 0x286e39c8a198c5a 0x1aa250bc273142d 0x157c4a74a1d823a)) (q (w 0x25fe1fd897e943f 0x28862d383fd0b5d 0x15a2511c56f0c19 0x28962c3858d0436) (w 0x17e2513c5c313e1 0x3041f246458c8a 0x28ae0bd84c09453 0x28441a44a2d893a))) (q (q (w 0x28c61e285a8945f 0x2632519c19509e5 0xa140664a35823a 0x1c962a38724819b) (w 0xc7251bc5071361 0x121c4ed4a39854e 0x28f61b484309477 0x118a51fc44f144d)) (q (w 0x231420b4a419122 0xf2c21b80e308c6 0x268e50889a29487 0x64a4fac4b113e9) (w 0xd12522c2f105ee 0x29042fb4a119422 0x291e41283449483 0x1662524c5570b15)))))) (q (q (q (q (q (w 0x85c2b54a4b850a 0x10ba527c543149b 0x8c0044a5181b6 0x1b9635386e494a7) (w 0x20fa52ac4b10975 0x165a52bc54d0a96 0x38c4704a59850a 0x29762e6860094b7)) (q (w 0x118a52fc3c50855 0x25d2530c11d08fe 0xa1418e4975818e 0x1b32532c11514c7) (w 0x18943584a678e12 0x1284251835894d3 0x171c1e980d294d7 0x29b631386f681a7))) (q (q (w 0x17ca4bbc40112ed 0x3041f44a6f8a8e 0x153a538c42f084e 0x9f41a6454f8dea) (w 0x29d61b284ea94e7 0x20ca53bc3810b0d 0x133c4fd48338ae6 0x29ee267853a94f3)) (q (w 0xf4c2d24a7d8ae6 0x17242d34a7f8b8e 0x2a0e1da83a09503 0x14ea542c1790699) (w 0x21ea543c555072e 0x3ec51e487b8ada 0xec41d385249513 0x149631386e6874f)))) (q (q (q (w 0x1832545c365084d 0xa144e64a8d8966 0x29be2d98a6e951f 0x2a4609d839d08f1) (w 0x2a4e27a838109d9 0x133c53d83b313fd 0x2a5e1b4842e952b 0x109a54cc36706b1)) (q (w 0xe1443d4a7794ee 0x15b42a98a771537 0x2a762ce85fe94ef 0x7fc54fc133063d) (w 0x2a8e34a83489543 0xf9a54eca9d13fd 0x12f2552c479018a 0xcac39744bd8866))) (q (q (w 0x2aa606389dc954f 0x84c4d24aab87ce 0x195c2664aad863a 0x295c12d8342955f) (w 0x17e42fb85bd0b76 0x16b629a85ac8687 0x1302558c1f5063d 0x110c2614ab38962)) (q (w 0xd541b28a70956b 0x2ae625884c2956f 0xd4c2b785091449 0x2af606d8a5e9577) (w 0x11e255fc55f0c05 0x1c0628ac18742 0x134a561c99f07ce 0x15b443d89ff0a12))))) (q (q (q (q (w 0x55418e4ac58aa6 0x14014813f0226 0xec1c483710006 0x246441e402986aa) (w 0x124c247835886e3 0x150c1dc8a4c891f 0xd9c21744938a76 0x2b1e01581bc949b)) (q (w 0x13aa564c55f0bf9 0xaca563c4ed158e 0x28da159c2db057e 0x15542c34a378ade) (w 0x2b3628883589597 0x10fe224843f06b1 0x2a5a224c50d14e9 0xdfc4f74a7581f6))) (q (q (w 0x101c4b04acf89d6 0xd54288896095a3 0x2b564af89d695a7 0xd12552caa508e9) (w 0xb5c0de4ad78656 0x10bc2788027039e 0x2b6e2ad860295b3 0x180a56ec5cf0c01)) (q (w 0x30c1584adf8ab2 0x14c4570c31b063e 0x2b962b984d295c7 0x2b9e39a87090b29) (w 0xc72574c1d50b19 0x7542c44aeb8536 0x2bb62a9856d0a26 0x12ea577c21304fd)))) (q (q (q (w 0xecc4ed4af188fa 0xa9c0fa831a95e7 0x2bde4f38ac695eb 0x11d257cc0e102d5) (w 0x27ca57dc3b9076a 0x36c21844918922 0x12cc57d843e95fb 0x124621f849107ba)) (q (w 0x17fa19bc3370689 0x15842ff4aff8b82 0xd642af89f29603 0x1c8639085a49607) (w 0x5b2582c5790c19 0x194433a4b07822a 0x17344b7426184c2 0x1acc1ca467586aa))) (q (q (w 0xae42df4395915e 0x17fa359c5950b36 0x9d42c54b098ab6 0xbb457b4b0b8aae) (w 0x297652e835895ef 0x105c20a801506c5 0x2b7e56f835886c7 0x1aba098c13108ed)) (q (w 0x66c26e435186a2 0x3bc0b7419b89fa 0x2c362d887208d5f 0x10aa52fca5f08c5) (w 0x1692587c3e101f2 0xb542d54b118b86 0x2a6c4bb83589627 0x138c51249778aa6)))))))) (q (q (q (q (q (q (q (w 0x253c1da86d2962b 0x257e1d9895e8da7 0x212a33cc6790529 0x64a58bc4eb070a) (w 0xd5c2b34b198ac2 0x2c761e584169637 0x1c1258fc8650639 0x225456f47059072)) (q (w 0x2c862fd872095bf 0x1304591c4531129 0x3844d04b258986 0x2ca62fd85ec964f) (w 0x17fa595c5c90c01 0x18bc1894b2d8b92 0x161c2f285fc965f 0x86c2ff45fd8abe))) (q (q (w 0x16f42dd8a569663 0x2cd609184629667 0x212a59bc59f0a81 0x7e418f4b39899e) (w 0x2cf6223842e9677 0x2259fc1fb0645 0x133c2a14b4180c2 0x2d1619d87b29687)) (q (w 0x8fa5a3c3330bf1 0x140452b4b4983ba 0x9343104a5789fe 0x1a2c4334b4b848e) (w 0x12641ac468b8656 0xebc2a84867893a 0x2d3e1928344969b 0x2d46123824d0315)))) (q (q (q (w 0x127424d8b450eed 0x100c1fc85a4968b 0x2d56045824096a7 0x2d4a5abc1fb063d) (w 0xfe41f24b59899e 0x2516200894496b7 0x13b25aecacb12a5 0xfe45144b5f835e)) (q (w 0x2d86150831a9453 0x150c29e83b5073d 0x2d96138834c96c7 0x180a5b3c2ab0639) (w 0x74c0e14b698436 0x29ec2678a4e96d7 0xa842e285a6949f 0x2db6012842e94f7))) (q (q (w 0x2dbe18f80c30635 0x2dc608e84ab02d9 0xccc47486891275 0x2dce253860c8d13) (w 0x149a568cad10bd9 0xb0c1584b758a8a 0x165447c82ce96ef 0x138247cc5ed0b62)) (q (w 0x162a315c2cf0c56 0x24242ca4b7984ca 0xb0c1564909906e 0xdba5bdc5af0b4a) (w 0x10c42158b7d86fe 0x16ba5c0c3df16ff 0xb0c2d74b8387ba 0x24125c2c3dd0b4a))))) (q (q (q (q (w 0xab42d74b878416 0x6f25c4c3dd170a 0x2e2e27584f503a6 0x14ea335c66b0625) (w 0xd624e2c543138a 0x25cc1594b8d86ca 0x6840cc8904971f 0x2e4e26485949723)) (q (w 0x16625cac2570e89 0xd441b04b978522 0x2e66383859886a3 0xb2a5cdc6730451) (w 0xe042174b9d8522 0x945be4b9f870a 0x13d25bec4310856 0x10ba5d0c023004a))) (q (q (w 0x10dc41b4ba386ca 0xa1c197830e974b 0x2e9e2b28602865f 0x17d24abc19512ad) (w 0x13242cb4ba98a8e 0x2eb62e089b49757 0x17fa5d7c5110b0d 0x11c43064bb18ab2)) (q (w 0x248c300452f8a5e 0x183423486009247 0x21d42ff89230a62 0x31c5d8843f0e42) (w 0x2d4c2e085a70b4a 0xafc58481929247 0x17042d389231306 0x14f41da85429247)))) (q (q (q (w 0x19be337822e9763 0x50a5d9c0810e91 0xdac0164bb5888a 0x2ede22b844501fe) (w 0x228a450c8a1045d 0x3bc20b48a3833e 0x2eee30c88549773 0x1b0c34a8bb90f96)) (q (w 0x1e940b686490f22 0x2ede5db807b0fc6 0x11e25dec071014d 0x2efe2578397090e) (w 0x64c17b81d9176d 0xc5c00485410aba 0xe5c5df8a91022a 0x23d43c98953128a))) (q (q (w 0x114c257860d0aea 0x2ed415f8433078a 0xf742d380c710ea 0x24ac3c94bb58b4a) (w 0x2ed422287209257 0x46c3be4bb596a6 0x46c3c34bb78f6e 0x12bc3904bc18f82)) (q (w 0x2d4c2d289e3083a 0x7544724bb5976a 0x29ec0fa819306b2 0x2a1c23888750a86) (w 0x224c2b6841d0e42 0x16940638b53176a 0x155c29e441d8b4e 0x18c1cf44718ada)))))) (q (q (q (q (q (w 0xf5c2a18bb5863e 0x64c0fa8bb106b2 0x31c43a8983057e 0x2f0e2d2841d0b4e) (w 0x1c825e2c0ef1341 0x2ed2297c5a50a5e 0x2f0c1aa852f07ba 0x7d45d885430a7a)) (q (w 0x260c15f819310ea 0x169c2d280c7083a 0x130c0a884a48a5f 0x21d418f8bb58976) (w 0xf741aa83531246 0x7d4238857312de 0x260c15f819310ea 0x10742d385a5018e))) (q (q (w 0x1f225e1c52f0c16 0x11b425d4bc784aa 0xd545e18721063e 0x14bc305857312de) (w 0xafc0c981f508e2 0x31c20e898310ea 0x199a20ec5a70b4a 0x70a297c1e90c46)) (q (w 0x2f0e11f823b0aee 0x8fc11e805b14a5 0x7b4529c31f16de 0x11b41fd83e89793) (w 0x17fc20385d29797 0x64a5e7c603179b 0x3cc16d4bd183da 0x15c45bc4bd3836a)))) (q (q (q (w 0x169c510886897ab 0x2f662b8823c97af 0xbfa5edc2170b15 0x2f760e782bf05a6) (w 0x13d25efca9306d9 0x73c11e4be1899e 0x2f3456d4be383aa 0xfec1f24bcd8ab6)) (q (w 0x24be49785d297cb 0x80c1dc85710acd 0x2f9e43b86010bfe 0x14f25f4c56117a9) (w 0x2fae2ba81f10ab6 0xc6a5f6c1ed063d 0x73c11d4bef857e 0x24bc2e84bf183aa))) (q (q (w 0x276c46484a48ba3 0x2fce5cf851c925f 0x2fd621585e90b49 0x1b6e31386db0999) (w 0x1b5c5fbc9510985 0x2fee1f08b7e97f3 0xe825f8cbf11785 0xb6a5fec47b1316)) (q (w 0x15d45b14bff836a 0x300e2b984f29803 0xc72602c5e70b1d 0x1f92603c8ff0562) (w 0x16cc4084c099262 0x1d642d987549817 0x15b42b784d0981b 0x304626487aa981f))))) (q (q (q (q (w 0x159a609c23317dd 0x17fc0fd8c158772 0x73c1204c178c02 0x30060fd8c009833) (w 0x28c2426c5751099 0xd542524a318b62 0x3142d44c1b86a6 0x30543004c1d96ce)) (q (w 0x307e1638c158bfe 0x308625784b107c9 0x308e21589d101f9 0x9020d6c1ad16a9) (w 0x2d563058021004e 0x8f2612c1f108e1 0x309e30582170436 0x30a6120805d0409))) (q (q (w 0x7540e7818d17c6 0x30ae27c858297c7 0x6142614c2d84aa 0x129c2188142985f) (w 0x2cf62588b3c9863 0x24a2619c5530c05 0x14442c749298ade 0x141c2b78588986b)) (q (w 0x30de257899e8b13 0x147261cc0630279 0x30ee2c5858f0ade 0xdba61ec5130b19) (w 0x30fe1f48a71000a 0x76c620c3850a3d 0x7942934c438bd6 0xe141bf8832988b)))) (q (q (q (w 0xdb400283e4988f 0x312e1698a929893 0x31362aa850906b1 0x130a627c50d06b1) (w 0x210c39b4c518306 0x10dc3af48438992 0x10dc3ae4c538f8a 0x15dc46a4c558f62)) (q (w 0x315e31885f491ab 0x3166213838113ad 0x183262dc05d0479 0x7f44384c5d8aea) (w 0x316e62d824090e3 0x180c02a83bb00ed 0x130a62fc15d02c6 0x74c1204c61935a))) (q (q (w 0x15dc3064c6383ae 0x319e139819298cb 0x31a613882770325 0x3182635c48b0c71) (w 0x215c5b84c6d893a 0x31c6221894498df 0x2f2a514c4211451 0x12cc4114bcb818a)) (q (w 0x2a1e2b68a869047 0x282a45dc5751175 0x12ac4fc4a0b8ade 0x1a3e307868e93f3) (w 0x2ee249dc6111275 0x12a458e4bb9895a 0x2ffe07d8bfe963b 0x2982069c44101a5))))))) (q (q (q (q (q (q (w 0x12ac43044418956 0x2986307833690c3 0x2f32357c4ad0d5d 0x18546164bcd8322) (w 0x21c62ba8870985b 0x2d72521c4a91485 0x18443444b5d8ada 0x212630a88488d13)) (q (w 0x23da4cac60f1329 0x15b456548f78c26 0xcde30983369597 0x286a639c5710c19) (w 0x185c4d74a1b895a 0x23c0018090935f 0x3fc0028100811f 0x3fe25789468123))) (q (q (w 0x3072069c4a101a5 0x185453741018556 0x1a2e309868a928f 0x2a52527c573149d) (w 0xd4c5624a6f8ae6 0x2b162b98b38952b 0x24ba553c613154d 0x85c2b3492f888a)) (q (w 0x187c31a80869673 0x28842eb85a6810f 0x30760da82b28c6b 0x4f600180050279) (w 0x31d63e3833b11ed 0x27b641984cf13d9 0x2daa63bc4c909b9 0x812272c02b09ca)))) (q (q (q (w 0x2dae11e8c5b042e 0xb8c63cc2dd0325 0x15a61a9856898f7 0x162a63ec36f085d) (w 0x15c42c54b6b96d6 0x15a62b4851c98ff 0x32062768a930a3d 0x320e40684f91041)) (q (w 0x14f429d80650401 0x69632f81a48403 0x352281c5250a05 0x2abc293440b8816) (w 0xd744c845258c42 0x14f45d8856a86bb 0x202427c881c8cbf 0x321616e864c955f))) (q (q (w 0x1fda5efcbdf09e9 0xc02643c7f30b66 0x15842c54c8991de 0x32361fe842a9917) (w 0x4fa647c4b70c19 0x12c46394c91817a 0x110444885f69927 0x325625784789123)) (q (w 0xc7264bc2d30635 0x269418e4c99817a 0x238e0c888e31937 0x162a64ec4890c05) (w 0xa9c5eb4c9f8ada 0x328e2b086029943 0x1632652c4b11445 0x17445804ca78a2a))))) (q (q (q (q (w 0x12744a845d18ac2 0x47423f8a429953 0x325e64b823a9487 0x64a655c3c10d4d) (w 0xff42ea4cad8536 0x206c2d988168bab 0x1e2c23f8800995f 0x195632a86909963)) (q (w 0x4fa348c9530975 0x32ce5b7831f00c6 0x1e9a65ac0e31639 0x16846114cb798aa) (w 0x32ee27c85de9973 0x32f60fd857514a5 0x169265fc0c50b5d 0xf744e84cc187ba))) (q (q (w 0x46408b86249987 0x27f61ce89fc822f 0x2b9629f8ae50a81 0x307a18cc12f0631) (w 0x2f2c3004c1f8322 0xdfc4a54cc58d26 0x2c721bfc42b0862 0x2ce42ff494b886e)) (q (w 0x147c1808353058e 0x11b41f24cc783b6 0x2f3c58d85d29993 0x11bc6594b1b982a) (w 0x33362ba85429997 0x333e58d821b179d 0x197e32f821b0a79 0x1a3a2b4c5690b19)))) (q (q (q (w 0x17da347c60f1386 0x1c8c518c4631462 0x334639c88390d9e 0x9e4669c50b0b19) (w 0x10dc072883a99ab 0x335e14882cc9077 0x64a62bcc570b2d 0x2dba66cc2e105d6)) (q (w 0xb8c0c94cdb83da 0x1f7c0cf87a499bb 0x338608d878099bf 0x218a671c16d10c2) (w 0x1c243244ce58ce6 0x79408d878499cf 0x191c445830f0622 0x4b4670431199c6))) (q (q (w 0xbdc1788b1899c3 0x311437582ca99d3 0x1bae14884c9033e 0x1b92675c56f158d) (w 0x72c28283a907e2 0x14ac2cd859706f2 0x1bac11484dd09c2 0x210444c84c903ca)) (q (w 0x19fc38386830dde 0x19fe0cf82910596 0x33aa372c56d122d 0x3843b246eb8a0e) (w 0x30142ff491781de 0x30166748a4504e6 0x33a63d081e50f59 0x58c0ae805500ed)))))) (q (q (q (q (q (w 0x33ae08e877880ef 0x33b63af80e30f71 0x245c3ae80e30f4d 0x245e0cf8b9c8ebb) (w 0x384040819f0581 0x33be3af87450f7a 0x202a5cdcb9b0c11 0x1822678c7b1033e)) (q (w 0x15bc2764ce599ca 0x262c1bf847699e7 0x2a3267ac4b307ba 0x127c25d4cf78062) (w 0x33ee308873699f3 0x2e1a67ec0ef059d 0x2e1e11682290092 0x33267fc11b15f1))) (q (q (w 0x177c16584dd0b62 0x33641886290dbe 0xd1a680c2a11501 0xeec2b54d0384aa) (w 0x3c407a80089a0b 0xbcc17080fc9a0f 0x1102684c0070006 0x20c3114d0b8d96)) (q (w 0x94c04088dc9a1b 0x2e5e1e58b9691bb 0x1d0649c87410fa5 0x2062687c1d50501) (w 0x3112688c6190c2e 0x1c1564d138a8e 0x614135834c9a2b 0x34660f988529a2f)))) (q (q (q (w 0xcec23f86131121 0xbcc17d81929123 0x347615385a89a37 0x256268fc0bf0855) (w 0x2040b649598322 0x6a2691c12d1a43 0x3e114822b001e 0xc6a009c013034d)) (q (w 0x4bc00441a783f2 0x177c2f88582825f 0x17c637785268353 0x153a692c1290c35) (w 0x31342c5454f8ca6 0x313608d877e8ca7 0x64a597cb2f0c11 0x2de2693c26904ca))) (q (q (w 0x28841f24b798aae 0x148c2324d298b5e 0x16c452045238bf2 0x230c5184a41878a) (w 0x1ec5a44a31915a 0x34ae0ba834c9693 0x18e2696c07b0481 0x1da31cc48b02fa)) (q (w 0xbbc3264077858a 0x122c2604d2f9a56 0x1426284858c9a63 0x2a12699c0eb0c35) (w 0x8640ad426b84d6 0x34d61c3858c950b 0xd6269bc9ad0989 0x5dc2604ca7994e))))) (q (q (q (q (w 0xfc42df4d39893e 0x16fe32e862087e3 0x13121fbc3f7019d 0x12bc23b465d82ee) (w 0x34f6288858c9a77 0x1802202c40502c5 0xa444e44d3f8b82 0x350e16386009a83)) (q (w 0x14126a2c6151975 0x351e26e84e106f2 0x162c47283b906b1 0x49414789ca9a93) (w 0x8bc0b282d09a97 0x6740cb89049a9b 0xc3c09483311a9a 0x19cc1978d4b1396))) (q (q (w 0x4a6304862f0d0e 0x1884092c1251a49 0xcbe0738d32861f 0x64a198c2731491) (w 0x36c167490585e2 0x34964a984c29493 0x327a699c4c1093a 0xfc42cd4c9f8aa6)) (q (w 0x16dc2cb43f18b2e 0x132e36c818b0996 0xab2686c0851a19 0x343436c4d4b818e) (w 0x34340c546d9899a 0x35262008d489a9b 0x13c26a7c6230995 0x8aa6a8cc0309aa)))) (q (q (q (w 0x133c5ef485990b2 0x84c10d853e97bf 0x16342b18acc9aa7 0xb1c2ff4acd8b16) (w 0x355e264859a9aab 0xc1e1838b4d0a4d 0x2d360c885cf1829 0x2a026acc1d710f5)) (q (w 0x29b42a84d5b853a 0x313662687b894db 0x327a6aec2550e5d 0x1bdc2a84d5f848a) (w 0x311429586270752 0x358e2b08a0a9ac3 0x189c6b2c6e71a8d 0x35a62538a229acf))) (q (q (w 0x2d42578caf11275 0x14541ac4d6b9a1a 0x35be30b8cba9adb 0x12ea54aca951129) (w 0x35ce4c08d71923e 0x13026bac49f0c05 0x19ac4314d778302 0x16cc3c6466b83ca)) (q (w 0x285414c4d798f12 0x2146428822a942b 0xc7a6bdc3cb0b31 0x7e454f4d7d916e) (w 0x35fe109831e953f 0x64a44fc89f19f9 0x32b418d4d8197da 0x36163118b509b07))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a6c3c217063d 0x2c450a4d898482 0x362e0cf8792942b 0x1aa26c6c2590691) (w 0xcfa6c7c0ef1372 0x19ec14c433f8caa 0x20444142998d4e 0x220e19d877c8cab)) (q (w 0x1e4a45bc8b70f25 0x168c20e4d9197da 0x9d45664d938b42 0x365e04088e09b2b) (w 0x19526ccc02512f5 0x1a54476465584a6 0x103c3ae4d9b9072 0x367e0fa84709b3b))) (q (q (w 0x1aaa6d0c5c10e41 0x260c0c94da3822e 0x2043a94da58b82 0x36a604087569b4f) (w 0x64a6d5c69f11d9 0xc6a6d6c2e905be 0x14dc5414c9b9936 0x361c5e74a8380ca)) (q (w 0x63418e8193054e 0x1e1c19d881a9b5f 0x36ce30d86f29b63 0x1e4c3e48d9b0e91) (w 0x36de305858a9b6b 0x26da6dcc64f16e1 0xa144e44dbb976e 0x18b411288609393)))) (q (q (q (w 0xcac39c8aa7165e 0x2edc0b64dbd825a 0x8aa6dfc6090c9e 0x18b45b8430b8616) (w 0x370e3438cfc9b83 0x37165a5832f059d 0x371e0018005027d 0x21561a288551b61)) (q (w 0x372618e8aa110c9 0x20826e5c2c30325 0x5126e6c78b0676 0x2e9a6e7c003000a) (w 0x21e440944a38946 0x3746194873e90f3 0x374e30b8255145d 0x36f2585c60b1615))) (q (q (w 0x18646ae4dbd8c26 0x182c0ed89e49abb 0x2a3e06d8a8e93cb 0xbfa5b1c60b16c5) (w 0x2bd46d64dd583aa 0x1f842a387e29baf 0x28e03d80a29bb3 0x21d200ec1d10039)) (q (w 0x7462d285a7018e 0x376e2d28d4b0b4d 0x2f326eec55f1415 0xa141684dd79bae) (w 0xd4c5624ddf8636 0x105c1ae84189bc3 0x27de0f289f686bb 0x119e095839108cd))))) (q (q (q (q (w 0x75c6f1c2130325 0x37960cf8c7683af 0x1f826f3c5d10325 0x2ecc4314de98992) (w 0x37b608d816c9bd7 0x2b826f7c5d1199d 0x36e43684df183ba 0x319e633834c9b73)) (q (w 0x37ce3df8d230ea1 0x204a6facd230e91 0x37de402880f1976 0x1ef43e08cbb0f89) (w 0x37ee0c88c149bf3 0x23a26fec59d0859 0x20843c58dff8236 0x2dc43ee4e018f8a))) (q (q (w 0x1edc43187e09c07 0x1f040f2880e9c0b 0x2e565ca87c09c0f 0x38263f182570e91) (w 0x1de2705cb710ef9 0x9c40c94e039c06 0x1d1408d873e9c1b 0x1fea707cbc104ae)) (q (w 0x182c1984df39be6 0x6442e48c148663 0x1d2c0408c6e9c23 0x327a637c77f0fd6) (w 0x22d409f4e1384f2 0x36c4d948b5863a 0x385e6cb874a9c2b 0xd34138827718f1)))) (q (q (q (w 0x1d8c0718dba9c33 0x5e45b24e1b8fb6 0x1d8c5db898c82f3 0x387e040816e9c3b) (w 0x387a710c1790325 0x20439e4e1f81c6 0x1d2a711c16d131a 0x41c0a64e259a42)) (q (w 0x389e08e877c820f 0x17da714cdd90fd1 0x17de3fb87f5190e 0x56c0af840901a9) (w 0x17460c885d081ab 0x8062b685530401 0x31e2715c0210211 0x2edc0b54e2d8ba2))) (q (q (w 0x38c65a989fa9c5f 0x139c43484031045 0x38ce1ee8bd70b52 0x21a41ab8407133d) (w 0x2a161a58a849c6b 0x134271bcaf518f5 0xb9c6508e3989d2 0x1a243be4e3b8212)) (q (w 0x380670088128d13 0x37d63db8df50fb9 0x205a71ec9950fe5 0x205271fc81b132a) (w 0x2e3a720c7c703ca 0x390e4ba82b30056 0x238a722c42b085e 0x38fc40c48e38536)))))) (q (q (q (q (q (w 0x391e139858e9c7f 0x303c6ad81930ac2 0x18342b78c0517e6 0x5442368dc69c93) (w 0x379e6028de69c97 0x1f72726c2dd05c6 0x5ac727c7b7025a 0x2cc65988c149ca3)) (q (w 0x3942729c52d0c05 0xff44cf485790ae 0x180430185d30aca 0x247c64685d287fb) (w 0x14e46ad8cdc991b 0x3946429857915ea 0x180c1a68e4b0011 0x32341bf86009c97))) (q (q (w 0x39565e68c7a991b 0x328272bc60d0af2 0x3147254e5989a2 0x263c18e8213042e) (w 0x392e1538d1910a6 0x389272dc21b0505 0x4743dd4c4d989a 0x2046f64e5d8ef2)) (q (w 0x203c6578baa9bdb 0x151c6054e5f902e 0x20142d98ba89817 0x2026403880d1012) (w 0x1e025d4cbb31b7d 0x271a6dfc9b31056 0x21cc1154e618a8e 0x398e49d87fc90e7)))) (q (q (q (w 0x399616d84e917ad 0x330a682c21d1a09 0x8843a04cc38966 0x2d0e2b98b428e83) (w 0x119a6cec2c91b39 0x30142e844678956 0x27b62b989ec9ccf 0x30aa64cc0bf1931)) (q (w 0x6446d74c2b8c2a 0x39a624b86009b5f 0xc7a256c4ad1789 0x12a41ae4bc59996) (w 0xd0e30c834286bb 0x348a254c5c71cd1 0x185c4764ccb8956 0x28be30b8a2e91db))) (q (q (w 0x348e40c8e5f100d 0xf9c1fd83571581 0x32bc4b243e797fa 0x2b063b688190fe2) (w 0x80a72fc2170325 0xcf414a4e698426 0x20452d87729cd7 0x1d4a736cc0d0b66)) (q (w 0x296a70fc76d1c3e 0x1cfc3ad8a5b8102 0x251c0a385f49cdf 0x296c3b54e718a8e) (w 0x39c43f44e738ea2 0x387c7118e6f1ce6 0x1824391864f1cda 0x296c3b44e739072))))) (q (q (q (q (w 0x387c42489e30e9e 0x39cc3048e6d0c9e 0x1d5452d876e9ce7 0x1fda739ce731ceb) (w 0x1fd271ece731c7a 0x296e3ab877114b6 0xc8c6294e3d9c7a 0x77408a811b050a)) (q (w 0x10441158e230b32 0x238444c864f0e12 0x95c39b86090e6a 0x1db439e85b30102) (w 0x10dc3ad876f0ee6 0xefc6d18e248647 0x182470b864f01be 0x1d2c3f884390876))) (q (q (w 0x38f419187650efe 0x39b441e432394b6 0xc746294da39cea 0x388c14281150236) (w 0x104431687090b32 0x16cc47087390e6a 0x1dcc21b873d0102 0x368c21b875b0ede)) (q (w 0x166473585f69b47 0x1aac33d83cf0906 0x46c08b86230d7a 0x10ec7128b710232) (w 0x18b439187090872 0x1cd44ca80df01ba 0x20447087391072 0x321c3bf87f30e96)))) (q (q (q (w 0xb246d187650fee 0x5f40c2818314b6 0x20451c87448bef 0x1aae39c862d02de) (w 0x46c3558a3919d9 0x39bc3168e23022a 0x5f40c281830e72 0x10dc3b946ab8bee)) (q (w 0x183471b8e3a8d7b 0x238431680db189a 0x1aac3a580810e72 0x17de0c2817d0bee) (w 0x1aae18f82e31cbd 0x12246b94da3979e 0x33b46cb87449ae7 0x31347118e6f0236))) (q (q (w 0x1aaa626c7390c5a 0x1ce43168e23022a 0x31bc16e8bcf05ba 0x5f42fb82dd1ae6) (w 0x60c6268183030a 0xb6a355c17d030a 0x4fc05e8e4b1c72 0x80c10b86030912)) (q (w 0xa9c429831d00c2 0x11d41548c3898df 0x3132676c5af08ee 0x35ce306822118de) (w 0x224c4f18e511899 0x5f40c281831ae6 0x17dc11086ab0c1a 0x1aae07189b28bef))))))) (q (q (q (q (q (q (w 0x3136283856f1259 0x19aa2fbc2e70bed 0x234463c466b8666 0xd326cbc2e31ae7) (w 0xe7c5724e17848a 0x1eec23f87789c47 0x38e621b883c9c4b 0x320a18cc2a50631)) (q (w 0x1dca71ec847132a 0x1dba735c995131a 0x20f46438e6b131a 0x129418c80d5022a) (w 0x130c2608a070866 0x1ce431682dd0216 0x126420284be8217 0x84c0858a5a880b))) (q (q (w 0xb8c11082830432 0x252a085c5f7069a 0x38340854a0781c6 0x17dc16e82e3069a) (w 0x39ae0408b708217 0x2652085c2e50215 0x7044014e6f9406 0x39ce73787730f8e)) (q (w 0x1d2c3dc8ccb0fd5 0x1f0c0e087fe8e97 0x296c3a58e730ede 0xb8c16e819304e2) (w 0x18b408585f7069a 0xc8a085c2e50e72 0xa0c109831f026e 0x17dc110834d05c6)))) (q (q (q (w 0xb942fb8e190216 0x1dcc73689648383 0x20e438a8e6f0fee 0x17dc70c85f714b6) (w 0x26cc69887888647 0x1dbc3f987c301c6 0x18b408585f70646 0x42e17281c10e72)) (q (w 0xb9c08585f71b2d 0x1ce43168ce28217 0x64c5e68b308383 0xd3426084970ba6) (w 0x17dc08582dd05c6 0xc8e1718c668217 0xb9c2fb82dd0216 0x214c1098c7a8217))) (q (q (w 0x3c1d286608ba7 0x3e2a381e50a52 0x140427f83bf107d 0x178c294c5bd0b76) (w 0x1f04629874512ca 0x1ee43af87c50f8e 0x3a330c8390e2a 0x140427c84ff0b76)) (q (w 0x1b84423883d1906 0x1d2e39b88991382 0x25c468947f39406 0x1fcc410880b0a8e) (w 0x20e437d81e51736 0x1c123f9c9c10dc2 0x204c3b58805086e 0x151c61547f38fe6))))) (q (q (q (q (w 0x1fdc3fa87ed0fde 0x1fce41c86fb0fe6 0x344c436886b0db5 0x2043ac46db8a8e) (w 0x20e439186fb0db6 0x218c26b89c10dc2 0x218c6d487371132 0x211a41fc7371132)) (q (w 0x1dac21b89650a52 0x204c40a87ef0ea2 0x1c5416487f3107e 0x387c3f845299072) (w 0x1ce431686610a52 0x211c27c87de8a53 0x198421b87da8cc3 0x278c3f187e70ec6))) (q (q (w 0x31e410382710a52 0xb942e982450b22 0x42c17185f7069a 0x14a62fb82e31ae6) (w 0x2d1c0c584830d4d 0x1fbc21b876a8ba7 0x1fce11085788fdf 0xb744298de30699)) (q (w 0x1f1471c875e907f 0xd3459885b10f72 0xb9408582e3107e 0x37aa085c5f70a52) (w 0x20f2435c7371132 0x9c443588130fde 0xb8c16e810b0326 0x2cc42d8824505ca)))) (q (q (q (w 0x42e29485f7069a 0x21ae3c181230ff1 0x1f9c3ef8ba50ec5 0x32ec3f6486d8fc6) (w 0x1c5443687f50fe2 0xa0c58485b11072 0xd341728e0d0442 0x42c4f185f705ba)) (q (w 0xb7419182e30a52 0x15d445c410b8bee 0xa9400443238356 0x17de26489088a53) (w 0x21b60db85771901 0x19e245cc1fb1b05 0x38f455746798002 0x10dc3b44909908e))) (q (q (w 0x16cc3b949718fda 0x177c64384370ede 0x2b04484897109f2 0x1f9c0c188390e2a) (w 0x203419988088edf 0x1af635e87f69013 0x278c26a886d0f25 0x1dbe171810b0ede)) (q (w 0x296e3b686ab0f0d 0x2d1a2b4c5690b15 0x34d40204ac1915a 0x10dc199875a8083) (w 0xccc3dc4ba598a6 0x1e4a3dccba50efe 0x1dbc5d2c10b18e6 0x314e642834c8edf)))))) (q (q (q (q (q (w 0x42c3b78c878f26 0x14f62ba853c8edf 0x1e4a643c10b190d 0x242471f4ccb8216) (w 0x34c6136834c9213 0xc46504d358f26 0x2bc26b9c60d0f26 0x1fbc35e84330f72)) (q (w 0x1aac3c146bd8e0a 0x1ee63f687bd0ed2 0x1fb63f88a5b0f81 0x1dc43e286ab0f15) (w 0x1ee43f686bd0fea 0x20e439c87230c5a 0x1e4c62e82e502fa 0x31943b7810b1ae6))) (q (q (w 0x1c12355c10b0f26 0x1aac64346bd9406 0x1dbe4498e588d57 0x2422355cba50d55) (w 0x1fb61a587b99406 0x13042618c711001 0x1ce4040862d16e2 0x1fb43c58e190eae)) (q (w 0x177a3f6c6ab0696 0x160c37e87ef9062 0x1e5c27c85470b66 0x1e743cf87950f36) (w 0x2fe43f647958f32 0x1aac122834b0f2a 0x204738816c8f2b 0x176c402874f0f06)))) (q (q (q (w 0x177a3cbcaaf09f2 0x1bec3cb85831816 0x18b441c87230e2a 0x5c1a847978e72) (w 0x10e41df89e109ba 0x320c3ac84c90876 0x207c40a880d0ee6 0x1e5e39a86df0f2e)) (q (w 0x2045738abd11c1 0x203c40387530992 0x32ea3ccc817195e 0x1e5c12b874f181a) (w 0x242438a84330f32 0x103c0be81851072 0x45c35a83928f2f 0x26a41df81e70342))) (q (q (w 0x8ac116816d16e2 0x20437088990c5a 0x270439b873904ae 0x614264878b0eae) (w 0x2064405881302fa 0x1aac3cb881d1042 0xe4e3c98795069a 0x2ecc1418b071561)) (q (w 0xb8c70c87390c5a 0x64a35ac3930696 0x18b40b681151562 0xd340c28bb30e72) (w 0xe4c16e82e30d6a 0x238c31a43938f26 0x1d3a35ac2a709a2 0x1ad23cac80704ae))))) (q (q (q (q (w 0x315a1c9c3931c6e 0x2323cbc5b30992 0xc6c02d82d516da 0x325c0c281ed063e) (w 0x10cc355864d069a 0xb8c0c981ed1212 0x29423ccc39305ba 0x37c30f479b86b6)) (q (w 0x19940b6816f0156 0x325c02881e900f6 0x81c0f689a90a4e 0x32140c984c90a8e) (w 0x206440587711026 0xb8c3cc881d1042 0x270432786e105ba 0xe4c11083050c12))) (q (q (w 0xe4c62e84d11942 0x20243c1405185ca 0x16d41a841e98f7a 0x16d60be84c28727) (w 0x5f457883331af1 0x16cc40887c30986 0x177c48484330e46 0x10ba30fc8390e2a)) (q (w 0x16d41ad8d791c2a 0x20543e384c913c2 0x13e42ef861f103e 0x1c54304864f0d56) (w 0x10cc39a86df1072 0x7a230fc0511212 0x10cc41c87230b6a 0x152424189c683d3)))) (q (q (q (w 0xa2c2da873b0f0e 0x348c3e085df0872 0x206c657880f0eda 0x81c0f4861f102e) (w 0x1c5438384330326 0x14441c89c11212 0x1f9c17182e505ba 0x16c46608e2483d3)) (q (w 0x3302241c5f50bf2 0x17d43fc861f8b62 0x19961998b4708fe 0x10ec21c8189001d) (w 0x20143b4874b0db6 0x1b8435e880d0f7a 0x270433986fb0e46 0x19343c986091072))) (q (q (w 0x7a42c880510592 0xd2c12282e505ba 0xf14589842a8313 0x16c466087bb0882) (w 0x1bf434b88310bbe 0x21bc61584330df6 0x17ca21dc54709f2 0x32aa240c5bb0902)) (q (w 0xcf436dc18b077e 0x1204241843b04ba 0x6140be87450ef2 0xb740c982070a8e) (w 0x1344355834d05c6 0xcf6028818903d2 0x6143a2825d0db5 0x16ec2de84330986)))))))) (q (q (q (q (q (q (q (w 0x20c42c185df0bc6 0xcf439587290dfe 0xb740288193040e 0x9762a384f905c6) (w 0x1e0439f809910c1 0x2bc40c2817d0666 0x16c4660834d0866 0x1c5439185830bbe)) (q (w 0x20e438286ff0c9e 0x151c12e8cfb0c12 0x6240f484d10d56 0x11fc083409989f2) (w 0x1e140968dbf0666 0x330426187fb02fa 0x1c5421985df0b62 0x20e4382864f0c86))) (q (q (w 0x2643df876b0c12 0x7a402884d10d56 0x2663f484f905ca 0x19943c1817d0699) (w 0x20142a388390e46 0x1aac04c880d0f7a 0x6240f4805109a2 0x187c65840998fc6)) (q (w 0x1e2c1998b470bea 0x344c26c8b9a820f 0x98c2c1879310f2 0x64c0be834d048a) (w 0x1c8c08382dd05c6 0x33ec41c86ff0dde 0x204c2a387c50d56 0x26440588211032)))) (q (q (q (w 0x26602884d103d2 0x1d3a083c5b30fc9 0x177c27c88df1a42 0x18243278185020e) (w 0x1e4a083c8390e2a 0x264083818998ba 0x1fa43dc87e300a2 0xf7408a8940820f)) (q (w 0x2384671816d01b6 0x182432781851766 0x1af43de41e98f6e 0x16f459985d284bb) (w 0x20f428084ff0b76 0x280c41c8723108e 0x1af43c18193040e 0xb8c16e81e904ba))) (q (q (w 0x41c62e87930d56 0x1fa43f180510132 0x1440be8bf880a3 0x1cfa028c7e70d56) (w 0x1d543a88c0d1ce2 0x26412b88508133 0x193c391816d022a 0x2ecc30488390ce6)) (q (w 0x1e4c3f481850133 0x41e3f1805113c6 0x135408382e310d9 0x2ea2083c05113c6) (w 0x31940838793030a 0x3464004410780a2 0x238c07d80f90326 0x18342bb8e3b05c6))))) (q (q (q (q (w 0xf7423a41e993c6 0x1fec23f8a3084bb 0x46c18888e9050a 0x338c323888b0666) (w 0x20443943118efa 0x46c0c2875904ae 0x206c3e3878d1c82 0x16942738430867b)) (q (w 0xf747198e3505aa 0x18345d983110877 0x1e4c0c287b713c6 0x1aac028810703d2) (w 0x7a44f18793067a 0x31943558051020e 0x280c71f410780a2 0xcf404c87e8867b))) (q (q (w 0x14408389e30f26 0x12065b281928133 0xb8c16e81070132 0x41c70c8ba88133) (w 0x1eda04cc0990f26 0xc463f48bb30622 0x10ee4f1843b1519 0x1e4c21d8e190621)) (q (w 0x1aac04c89e303d2 0x144632810700a2 0xfa454480088133 0x35409b8133080a) (w 0xa0c10c82130632 0xd3417182dd05ca 0xb741718e2102fa 0x26402886ab03d2)))) (q (q (q (w 0xc342808d4e820f 0x5b42ef81e303be 0x37c06e88630456 0x19cc32787150e0e) (w 0x182441c89c111c2 0x5f404c41df8b66 0x20440ef876a83c7 0x385c5d987b719ca)) (q (w 0x95c67241df8f26 0x77c40a87c70eb2 0x1e4c26b8bb3067a 0x14408381e305ca) (w 0x31ea083c05113c6 0x264083817982f2 0x25445d18358820f 0x77e5eb82d50dae))) (q (q (w 0xb542d48a290985 0x10c42d18e6483d3 0x21a40ef84e703d2 0x10ec1418219080a) (w 0xd620efc60d05c6 0x77c1a641e99516 0x41c0bc80510d56 0x144632809903c6)) (q (w 0x397c2c740518fce 0x36c08a8bf3063e 0xd2c5d988e102da 0x1ce431682dd05c6) (w 0x61402886ab0f26 0x391204cc0511b2e 0x26542198e2f01b6 0x2042083c7390c5a)))))) (q (q (q (q (q (w 0x41c3c487c31bfe 0x5f43c986090c5e 0x1e346f68758820f 0x5f40c281070f8e) (w 0x224c3c987390c5a 0x365c04c80510d56 0x16e414a409980a2 0xf14264859b15ce)) (q (w 0x224c33d89411026 0x46c08c88010c46 0x36c06e80df022a 0x1c1c470816d16e2) (w 0x1ce44e080810c5a 0x6143c587710eae 0x1aac164817d0306 0x20746cb882100a2))) (q (q (w 0x14404c880b0f3a 0x1d1204cc0511446 0x41e3dd87791cd6 0x18b40838bb319c5) (w 0x5e60c281198e72 0x33b40efc97f13f5 0x224c268817907ba 0x1443b787930d56)) (q (w 0x1446cb817d0132 0x14463980511446 0xb546628c8c80a3 0x6342b28e5f0636) (w 0x238c6d18b1b179e 0x1446658e550133 0x78c728860c83c7 0xb8c71641e380a2)))) (q (q (q (w 0x1847258202861b 0xa9c42984d1063a 0x1440f1830d1126 0xc3657d860283c7) (w 0x5f409f848907f9 0x397c66d8c9700b6 0xb8c5e781931b46 0x78c028834b05ba)) (q (w 0x22e413383228623 0xb746674319979a 0x78c18c8311069a 0x2fa463c431180a2) (w 0x7b466e431985c6 0xa9c42984d11502 0x78c18c831118ba 0x395c02841e380a2))) (q (q (w 0xf742448cec8623 0xc8e2448e530633 0x2c140be81850232 0x18340f187930216) (w 0x46219ec0510622 0x1e4c08583231c1a 0xc8e24f84c08233 0xb74306834d0232)) (q (w 0xc4419e82e3160a 0x8f208cc05103c6 0x29a41b043119852 0x10161df88ae867b) (w 0x78c0c1817d1c35 0x4644538cdc8877 0x1f9a21dc43b05ba 0x255c27044838cc2))))) (q (q (q (q (w 0x10bc1e2835b0b36 0x78c3db45d38856 0x137c063885e8c3f 0x10bc49e835b07d2) (w 0x24cc6df80db0856 0x1ce439a862d0dbe 0x120c219817d0c3e 0x174a30fc0510876)) (q (w 0x26dc38386df01b6 0x132408d89c10e6a 0x207440987c50f16 0x31740f187df0c3e) (w 0x10cc0be81190876 0x21dc60a45d38906 0xd2c349823b0c3f 0xd6c26f819505b6))) (q (q (w 0x36c03d842b085e 0x18b436f8dbf19c6 0x10cc3db87390e6a 0x1f7c3f3805118ba) (w 0x5f424185d30632 0x10ec62e84d103c6 0x46462980510232 0x338c08341198fc6)) (q (w 0x2ecc0be87390c5a 0x5f47268319030a 0x144085889309a2 0x365c0f187930232) (w 0x42e08c8c730232 0x20fa04cc0991995 0xb741a68ccf05c6 0x183463780988233)))) (q (q (q (w 0x5f4028810b13c6 0x5b4707822a8133 0x1ce4304862d0ce6 0x1f843c98bb303ca) (w 0x42c4f187b703c7 0x26604c818502fa 0x139c03189890861 0x122418c847708ea)) (q (w 0x2d940f1431987ba 0xb8c3db83230326 0x278c04c811905ba 0x42c63280510216) (w 0x29a04cc10b1446 0x2f1c114410b80de 0x134457586348233 0x4220f1c2a71376))) (q (q (w 0x7fc18f443192e6 0x31c159443b8276 0x1a7c5dd45d385b6 0x198605e80088c87) (w 0x31f20adc17302b5 0xfe61f4835507f2 0x26da332c1dd16e9 0xf2c6ab467b9c4e)) (q (w 0x1f5442187d08d27 0x2c743f246ab8f9e 0xfe61fc8b7e8d7b 0x16ba36dca1f06b1) (w 0x80237ec2a912ea 0x1c0440a42018ba2 0x1c06406881f1c82 0x22395c975171d))))))) (q (q (q (q (q (q (w 0x15c45c741e383c6 0x1d5603088528e97 0xba3b5c0c3197d 0x11b44ed476f8746) (w 0xf441b389428f13 0x3ec222842b085e 0x1f723ccc4a70286 0x1e663cc84ab8956)) (q (w 0x175a191c17d0645 0x110c4a88945061a 0x330c5c28cc1087a 0x50c3cc84a707ba) (w 0x1e7e2538b048f3b 0xed464a8cc517fe 0x12244ae860315f6 0x1e740a18799094e))) (q (q (w 0xf4454c47b989a2 0x129c4a889d1085e 0x32bc4aa8d228f87 0x30245d547ed8c0e) (w 0x1c5439887e10fca 0x2ffc14287ed122a 0x1e643f384330f3e 0x7545e847ed8fbe)) (q (w 0x12ea3f8c2410486 0x1ee43e184870fda 0x1e740a180fb094e 0xd2c2c747b989a2) (w 0x4f464a83b50fdb 0x1f0c24384c102fa 0x1e640d88bf30f72 0x3ec268879d0566)))) (q (q (q (w 0x20260a184a7000a 0x1edc2d981e51021 0x20c411487010bc2 0x1a5434c86690dd2) (w 0xed42c782450692 0x1d22380c6070716 0x4f40bd8bb30d36 0x12ec2198701192a)) (q (w 0x1f2425384870982 0x121c55f87e71012 0x2fcc0ca87b90f86 0x13443ce82b30362) (w 0x1e6425380fb000a 0x64a34dc7930286 0xd2c1718c3b0ac6 0x1e5a380c8e306a6))) (q (q (w 0x1f943f4877d0676 0xed464a81370fc2 0x76c0ea858f0a8a 0xb6c142829b0606) (w 0x1f242438abf0c0e 0x80c5f747978fce 0x1e5c0d889590606 0x1e64001869b0e02)) (q (w 0x111c3ef84d10f3a 0x1f0c24384c10976 0x1ee4253814301f6 0x1a6e25387b918e6) (w 0x13d4278856f1885 0x29d41b483dd09aa 0x129c34d81bb1512 0x3fc3e144f58286))))) (q (q (q (q (w 0x5f436b469b87ba 0x247411646d7894e 0x2ecc21986d70e82 0x1e4c0ca842f09f2) (w 0x28b43ef87e30fce 0x3fc09e82b31c86 0x181c25387c3177e 0x13d434d8799000a)) (q (w 0x2b9209ec14301f6 0xc5c0c9855d8aba 0x1b5e16d82dd05c6 0x31e22aec1f50ab9) (w 0x15745df86d70362 0x50c07d869b072e 0x10cc38b46d789ea 0xc5c572854513be))) (q (q (w 0x1c0630384a705b6 0x7742f188350451 0x64c2178bef0866 0x1c040ca81b10056) (w 0x157436b87c904aa 0x1f8c3f3879309f2 0x1f0c5df83970fbe 0x1e6430384a7027a)) (q (w 0x50c07d84f50d36 0xacc0fd8bb0827b 0x4f40da85750f86 0x13d434d84d3000a) (w 0x2dca09ec14301f6 0x13d409e855d8ada 0x300c4498c42827b 0x4f40dd8a7506d2)))) (q (q (q (w 0x12ac253814309ea 0x13d663a8778827b 0x129c2d782d516fd 0x23da34dc3dd027a) (w 0x1f2427ac4f511b2 0x16a42d8886905ce 0x11f449f813513fa 0x11d424484850fd2)) (q (w 0x4f45878009073a 0x1a6c26880ff12a2 0xb540a184a707ba 0x134407f89510856) (w 0x50c25383dd0d36 0xaa41f085ae8daf 0x1c5e6e887448e03 0x2236bc6d70955))) (q (q (w 0x3e45c04797827a 0x4f425387970f33 0x27623cbc4ab0286 0x2e4c2ee835b078a) (w 0x1b74398883113c2 0x181c25387230e52 0x25423cec4f90992 0x12242538421061a)) (q (w 0x159c0c883fc8f73 0xff624484a70c06 0x122425387b90975 0xb740c347c38286) (w 0x8d402181930142 0x2dcc39585d30356 0x129c24484c1027a 0x111c09d805b026a)))))) (q (q (q (q (q (w 0x15941dd89df192a 0xff430183530732 0x129c3e18b7f0912 0x50c36b8797027a) (w 0x10e0a1848913b6 0x16e28c803f0711 0x11d209ac79d128d 0x10844a882358732)) (q (w 0x50c4b483fd894e 0x16cc2fb44218f2e 0x159621984450fce 0x10845bf83c512d2) (w 0x1f8c0a1813d094e 0x1b5c3f280430fd2 0x4d2210c7df0fc2 0x18c45c941358b66))) (q (q (w 0x19a2fbc6070be6 0x2240c9806d03de 0x1e7c17381871a12 0x130c5e5846b01ee) (w 0x2b4462c8b9f0a2e 0xd644a8848b094e 0x1f9c2428797090e 0x1f94210847d026a)) (q (w 0x10c3f487e10dae 0x10e0a187df0fc6 0x184572855912b5 0x1b5c2538489192a) (w 0x50c3cb8043073a 0x1cac1fe84ba80cf 0x11d464a8061199a 0x134c09e84a71522)))) (q (q (q (w 0x1e5c02186d7073a 0x1fbc394406d8286 0x7be27c86070be6 0x109402d82e3030d) (w 0x1843e4847b030a 0x7bc2a28ae509ea 0x11f43f187df0986 0x121c1ac89510916)) (q (w 0x10ec5c780f7090a 0x124c2ba8007094e 0x4f4269839d00da 0x1b5c3f287e70b66) (w 0x1e5c02180670fd2 0xa04050405b8286 0x15c02e81f703df 0x160c321870280bb))) (q (q (w 0x95402e8ae50a8a 0x130c17387c9030e 0x2b4427b8517070e 0x10ec5c780f700b6) (w 0x25441ac85750f26 0x121c242848b0926 0xe743f1806700da 0x4f430384a70086)) (q (w 0x1c0a186d709a6 0x2602021c4ab0f2e 0xd1202dc191123e 0x4ec23c405d8e2e) (w 0x25445c780678732 0x1e6400484bb07fa 0x1a6c2b8813d094e 0x50c2558043181e))))) (q (q (q (q (w 0x23a4446816680db 0x59e3be87b7176e 0x13d43e481851766 0x129c3cc874b01b6) (w 0x1f842b88793027a 0x1f943f485b30ada 0x12ac0218c0f0d36 0x9ec47941f78286)) (q (w 0x64c28a82e30b1e 0x7cc4d3831d0536 0x1f9c0fb813b063e 0x25441ac84c315a6) (w 0x122424384850916 0x303c34d806d08fa 0x24021856d0ae2 0x129c0a184ab0f32))) (q (q (w 0xdba021cb73027a 0x11fc5a3406d8702 0x7de3ee877d0f6e 0x4e406183191cc9) (w 0x11d4031800901f2 0x4f425383dd08ee 0x31ea140c1430086 0x5f414084bb00b6)) (q (w 0x1eda18cc4a70982 0x2edc3be8e090cd6 0xe663f48bb30fc2 0x19c00483df1249) (w 0xc641cc43fd894e 0x1e4c2b9817d030a 0xff426080430aee 0x50c25384bb12a2)))) (q (q (q (w 0x4c41404319827a 0x16ec3f2800f07ba 0x13fc4c087e90b66 0x17842f185b10a02) (w 0x1a6433486e91062 0x1f2412a83490d2a 0x129c25d84330632 0x135c09e82c90c0e)) (q (w 0x1f9c3f1845b0286 0x15cc3f085770f26 0xc741cc400f8086 0x2eec3e44131830a) (w 0x1cc430e82850262 0x251c39687230d3e 0x109c3f283c51796 0x12e41ac83651046))) (q (q (w 0x1f8c0a18043094e 0x1214243847d0fc2 0x4c624487e90916 0xf7420f84d51095) (w 0x3e0078b72827b 0x1e4a11ac235133d 0x15dc2b984c30262 0x121c4a88043094e)) (q (w 0x9542c141318286 0x3c0988b728503 0x208c568400f8fce 0x12141ac83650a1a) (w 0x11144ed8489090e 0x3e0a18043001e 0x12aa098cdd903ed 0x35a4021400f801e)))))))))) (q (q (q (q (q (w 0xe7423a400f801e 0x3c3d24043933e 0x1edc0708cd683ef 0x110c425836907fa) (w 0x178438e868712a2 0x7dc0a184470ec6 0x1f9c2d986070866 0x13dc0ca84f08633)) (q (w 0x160c11683690843 0x2ecc1cc825707fa 0x1f240be81850e92 0xc642bb87931776) (w 0x1c6c34f86730dfe 0x16cc2a385e10e3a 0x254421986070fd2 0x1f8c3f087e70286))) (q (q (w 0x79407088bc8633 0x331418d439983ee 0xe643db80670406 0x4f408a85770f26) (w 0x180c1da8afb08f2 0x13546b4831900b6 0x110c26087e50fc2 0x12ec223876312a2)) (q (w 0x16e0a189db094e 0x16542638a87162d 0x16cc2f087150e62 0x3fc3f483c5083e) (w 0x181c02d857315be 0x110c21e84330fca 0x1f9c25384bb12a2 0x1e4a02dc14313b6)))) (q (q (q (w 0x2c2958571120e 0x11d41fe838b0da6 0xa4414983c50f6e 0x66c5d58b930512) (w 0x1c5436e86e90e62 0x2afc3f485b30bc2 0x254422184330c0e 0x276c3f384a70976)) (q (w 0x1f8426481f70286 0xd42005c7df0fca 0x4d42b2837507de 0x5c4a883a3081e) (w 0x1c5436e84dd13c2 0x13e40a18433122a 0x4f63f287e10992 0xf145c983750725))) (q (q (w 0x4f43f487b91862 0x278426e835b002e 0x245438a86dd0e62 0x132400587e309f2) (w 0x10cc20787e50fc2 0x129c25d89510746 0x1f7c0a189db0fce 0x384167400b80b6)) (q (w 0x18342ba8793033e 0x1f8c48a871d0d0e 0x1f7c269800b150e 0x111c4a8876300b6) (w 0x7dc25384bb0866 0x2e0a189db0fce 0x3fc23b80430cc1 0x50c25389d10856))))) (q (q (q (w 0x16e06d82cc8087 0x11dc21580bd1845 0x12aa09ec00f094e 0x36c51e400b8016) (w 0xa1406182cd0012 0x20c42f085b10b52 0x129c37886ed0d0e 0xc660fb84330c0e)) (q (w 0xc644d48d690fc5 0x11dc23a80630716 0xc66253800b07ba 0x4f421580f10011) (w 0x131c26883191986 0x1fa44cf835713f6 0x11d403187e10fce 0x129c00583dd08ee))) (w 0x13d8286 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,16242147423),(7,1499231),(9,10847144907794660253719),(14,126455515504777),(20,315820256229609858803340839610314967425169),(23,693273021171880193123770572810),(24,16040878255),(26,6494015102006911402119),(32,72846562074686396581355654),(33,8670960626972531245151),(40,76171477220687430374391902),(45,170434436194354),(46,96720928460606469227159568),(47,1071985919098216587),(51,8191345281055344517259),(54,128108541304966),(59,66498447165632779398652048),(67,1697181528371671154694),(71,11678122127),(72,117659959230615),(76,9150584965792367902814),(81,792721505079361551),(91,121508115734677),(101,9150454355355659141272),(102,1042418960044743255793500348454),(105,9335146994218279608473),(106,54407565547911714012545164),(127,129207314825421),(128,134156727574675),(131,86446239720617425618026543),(132,1094477526070509718),(133,6494033124652764766344),(139,224852074258438),(140,11142698173774585741350),(146,213858971246598),(148,316950432457173936011221524522),(151,842259452384067718),(152,940906974040124000153705119869),(154,4361027586369179789662458217226332),(158,9298276034514828091487),(160,119859250954395),(161,1753183),(170,116560246309013),(173,5792971277609987088524),(179,56220806559240034451636238),(188,539800194662136166444155256879),(196,15772401710),(197,222104838832168),(205,13208413748962376736809),(210,14462490573459618586630),(211,102816284008587),(212,7627097173532180577970737516093488),(214,8781442908838773792903),(217,5111756551216299013700069774164103),(224,8043483048054287196174),(228,891425031574052344718489616454),(232,1099011914909302966),(235,128105185681579),(239,9298276039463033086162),(241,5111781311830436381587432015020166),(244,69823657410009293121011916),(247,4868253726446106077655088279683208),(251,778294),(256,626472622208528154501192302766),(282,8634076146574324023435),(302,8966117539901095993546),(304,33851841631294956146851856),(309,106114617417873),(320,111225898279994892218802223),(331,34456378341592113233592338),(332,282275719203508000156018958354),(345,8929061901822569136274),(352,3468204084480583057422),(387,60487216347533177735584826015986638892),(389,91276150149420264703877134),(390,9335052421375286984909),(391,2176950012070290743302),(392,71939720181063231424790694),(401,139103120662685),(407,213858702778378),(408,1085496717779411117),(411,175930249584693),(414,3173164278885084381190),(415,37478951172067865624117276),(417,7708107968796173888456230609363004),(430,6936839127603273488371326264623110),(433,846849518089057878094811643976),(440,9335043363591919747160),(447,8191349782456284315798),(458,3911088087781599674378),(467,1630361895557636173),(499,599233709365912283561411625098),(504,921139219441970303187357696050),(507,10183021592041931055122),(508,599232500440088165882096926854),(514,1747458783464456209),(517,1103480874954039442),(518,8486502191235465887944),(526,9187577560622870315190),(528,1040455772024938535),(532,67103316034431699526033555),(536,73450729886136376067539078),(543,136903762043084),(544,1558314196654506013),(548,9187550532427432255689),(549,119311441690777),(563,1558304301049856011),(568,1085496717980573866),(576,869293695404605585),(577,9150620958850561065048),(582,139103053766856),(583,121510733349021),(584,9335174031209609765079),(585,76171182144862937690120394),(593,139101979648157),(596,16980533461),(597,1785951),(598,47832447205390),(606,122060555944025),(613,8195009592078595304595239553302568),(623,13208413754460270542886),(626,128106460790951),(641,36271648864101102147436584),(644,1085498367583789232),(657,517286689427102108695301729244003095109658),(658,7342514559495806952394095774220328),(660,842273747645841542),(663,17531121683048928624328710),(670,1062978719843737770),(679,33853944816841031007174696),(686,16175161439),(692,5111781311226268831380319266767016),(708,1121528814205984944),(726,73753441181594520896553131),(730,122060287778973),(735,162181455118376),(744,1139547061408899245),(745,8929174493463661822102),(746,1135041812513841332),(760,1914089222441812010),(763,2535588437306175303799484397092946),(766,76473745654672369502593229),(772,28992077918),(781,213856219643910),(782,13651153631026661179442),(783,1139544862251368619),(784,213308745809960),(785,222652312666118),(786,224851335921670),(787,224853617901608),(788,3449143),(789,3800470670434248212502),(790,3514655),(791,3547451),(793,2269453),(794,9298276039463032750258),(796,14698422429),(798,3449113),(800,3514653),(802,10589007627788311298108),(806,106114953126063),(807,3547423),(808,216057524879400),(809,72846562340434514563203248),(810,38689094508320955268513809),(811,3187043),(812,3187015),(813,8781492452833124262022),(814,120960775856281),(815,76171182144862937689759914),(816,85222285721734),(817,3186987),(818,1630433368712503394),(823,3468199578132176617486),(825,3547439),(826,9335174029561080512725),(827,3186995),(828,17531416866987303042629638),(829,702631916922953750),(830,3383607),(831,297140370178357800864439525423),(832,3121473),(835,3547447),(836,386275075358347699330218319898),(837,4611978784841981575194),(839,4612231017210527318076),(840,136904097628364),(841,111829881547431942942285874),(843,3383643),(846,157788509052976),(847,3547457),(848,218258695880776),(849,3099395317538511470598),(850,3318099),(851,222656742391880),(852,157236001693722),(853,4908922549542408554641803662852134),(854,1949915),(855,157236001693710),(857,921139219441970303187357958226),(858,623996742166819354150025224366),(860,46184589230096),(861,74962293218733705410248872),(862,12618662867560842321942),(863,3088727),(865,3449175),(866,3514711),(868,2842945),(869,2842911),(871,3514715),(874,102266595106962),(876,4206317070396749398031),(877,76473708761184222754537672),(878,3383655),(879,3449191),(880,3416427),(882,1139543212648317098),(885,75264524642109965081100456),(887,3481963),(892,14899478621),(894,8966153571994233585811),(895,3481969),(896,1094498968694874259),(898,4722911480553876996184),(899,3416435),(900,3449203),(905,1441222253865295901),(908,23287824478),(911,1085498366912733360),(912,9003105606939157643476),(914,38690238422652149052440636),(915,792726453888360590),(919,576512433712496688),(920,3383667),(921,122060287451281),(922,28186771550),(923,28455207006),(924,28723642462),(925,36573880323514957748928556),(928,1080969473349263407),(938,1094477526070419595),(942,117659959230487),(949,133605830647955),(951,693308382694825778796159967242),(964,1121516718168629403),(967,819750799357165583),(968,3383583),(970,8855473062466562695215),(973,999917878961037335),(1014,1085497268139204769),(1016,8781492451183856763022),(1017,1080995317913796655),(1041,1094495120471548102),(1042,2629919),(1043,176477924704278),(1044,9150670557828278436040),(1045,157236270161942),(1046,238052857880624),(1047,12550815771),(1048,3449209),(1049,1094503917638443206),(1051,13872496542763753201752),(1052,27717009502),(1053,38690090808156164995727385),(1054,576527280542302296),(1056,3481959),(1057,38689869460746878073749542),(1058,100617260703894),(1059,576527279736995928),(1060,4464634545523806421080),(1061,74962256325246109491986630),(1062,1058448728514674830),(1063,11142297321521979711530),(1065,133603213631658),(1066,96723363809133164656861231),(1067,981886981938855958),(1068,1292559484488859662),(1069,8855139778499468304443),(1070,96722109052218387995303995),(1072,157236270161934),(1073,11142315338119512449038),(1074,1094477525801844870),(1075,14832697501),(1076,138555110105300),(1077,8486484144393913065499),(1078,74962256293718160435437736),(1080,1062978716488294539),(1081,3468204084480851525646),(1082,102266796662930),(1083,139104596893867),(1085,139104396075240),(1086,16040820896),(1087,1139547611231568050),(1088,9335137999664885547210),(1089,85770296107069),(1090,12953419929),(1091,122059280875673),(1092,1121530463808848073),(1093,3416379),(1094,2580767),(1095,102814874558598),(1096,4612208486017445404701),(1097,16175161566),(1098,16980353224),(1099,1139531664957218976),(1100,3481903),(1101,157783609884694),(1102,2810143),(1103,157785757507622),(1104,4722789847075960176654),(1105,38689426680315922522431502),(1106,1544761063621574670),(1107,106114617548960),(1108,1040432131183337622),(1109,9335052420824927125704),(1110,3416445),(1111,213310893555784),(1112,106114953085081),(1113,1949911),(1114,981887535050621074),(1115,842267148361449518),(1117,1062978718233223343),(1119,1139547611231699122),(1120,1094504467595583658),(1121,3416411),(1122,2842967),(1123,136352327803005),(1124,1139547611231748312),(1125,136352327802993),(1126,9187528005075795230806),(1127,106114953109664),(1128,132504104575136),(1129,1044962120432017583),(1130,1040432130981970062),(1131,8929260079443331440723),(1132,1134992872366907451),(1133,8486340029205837258813),(1134,4722789856971900239889),(1136,70375052591118),(1137,1053945129424298158),(1138,1085498366644265136),(1139,132507123916849),(1140,94905289007684416478355482),(1141,136351657074840),(1142,1441218405574500369),(1143,132507124498601),(1144,1400682712608161842),(1146,126456052433063),(1148,5050894460773731803735194545209366),(1149,12550750259),(1150,12549775403),(1151,12550840474),(1152,12081045676),(1153,1094477526070542490),(1154,136902151078056),(1155,32340684347767820887670790),(1156,5111781311528574055189794104524888),(1157,11142315338119445266446),(1158,8855306449626147848336),(1159,13208332681418425950255),(1160,105561505374267),(1161,1071985919098314891),(1163,11437499296285878313007),(1164,16980344949),(1165,1139544862318485724),(1168,139102986346675),(1169,9335174031210683580598),(1171,16980344941),(1172,132506990731465),(1173,1396211548909133874),(1174,132507124957233),(1175,616567590367932118753854718108),(1176,138546586230899),(1178,1693481561586868312),(1179,1080959577744744497),(1180,1080943079768596527),(1181,14020088508102268911676),(1182,14899912915),(1186,121510733488328),(1187,114852565094406983399596124),(1188,7084252354570109820987),(1189,103367622207080622914215958),(1190,8191327264458147061907),(1191,9150670558927857172680),(1192,14564384972),(1193,16711885004),(1196,136352328163480),(1197,122060556394700),(1199,121510196502728),(1200,9298280542513307254996),(1201,14832853192),(1202,13872528070710125060121),(1203,8634112159971199967296),(1205,8356969316130658788217708012601392),(1206,864791196027125912),(1207,9187577558973267247304),(1208,8486466127797655748697),(1211,1139543212648243404),(1212,95667175825457),(1213,119311374540934),(1214,8966117539351138853014),(1215,133605831188693),(1216,16980541659),(1217,136905573990569),(1218,999917328870744214),(1219,819734300642893839),(1220,118209782145162),(1221,999919527894032538),(1222,157236001456153),(1223,1094498968359362743),(1224,27506272503542194532073478),(1225,122060556214417),(1226,563016481593081944),(1227,4722789871818260496410),(1228,1099011915513651410),(1229,1292566082363932698),(1230,1121518367436062870),(1231,8634076146574324023500),(1232,423368604898213902),(1233,576529478088925213),(1234,1053937981860438171),(1235,1135037413930541228),(1236,13356005721448725102666),(1237,1121528814340202672),(1238,14564294809),(1239,113650834045480676736303169),(1240,9298244511517399384285),(1241,1288081174434127894),(1242,1099011914909311159),(1243,70375052623894),(1244,157783609982998),(1246,837765199746654355),(1247,14765260889),(1248,27918336094),(1249,25569525854),(1250,71939757254709658328088714),(1251,4722929496601989464156),(1252,6604510890821396422682),(1253,4722789853673566847002),(1254,576512433041326102),(1255,4722789869067065245721),(1256,999917878962176135),(1257,132507124637865),(1258,14899970137),(1259,8486502191785355919560),(1261,16711909591),(1262,116011027546259),(1263,130307027828941),(1264,13208413754460270772294),(1265,15772475614),(1266,127008761438377),(1267,1121527164602957993),(1268,1121529913046130869),(1269,170430141227058),(1270,8966176093294126874824),(1271,8781695141208057888968),(1272,1121530463808970968),(1273,1139547611231781084),(1274,1121522765482574024),(1275,11585037213481465954351),(1276,1558296054712582203),(1277,9298276039463033012434),(1278,8670969634171383144587),(1279,8781713157805590659276),(1280,139104530301141),(1282,12765845008632473411666),(1283,12618117945200271351833),(1284,14765744344),(1285,136905372827879),(1286,16040820952),(1287,122060287942813),(1288,70375052943420),(1289,190771575865358),(1290,34456525915544701768908806),(1291,132504104632497),(1292,235851082842137),(1293,70374582861849),(1294,1288079527045947421),(1296,133605831123122),(1297,16175128798),(1298,9298244511517399384268),(1299,9187573055923462799573),(1301,122060555919505),(1302,122059549286545),(1303,66526762246192),(1304,69290938346567771454956415572857290778),(1305,1071984270166769703),(1306,1288079527045734425),(1307,9298280541963685781725),(1308,133603213631642),(1309,136903896260813),(1311,1121529914053157077),(1312,4969712802281476021418593589100570),(1313,37783396492986990186438681),(1314,16711688364),(1315,157788509052988),(1316,170434436194342),(1317,1666430276203339858),(1318,8191327264457543041159),(1319,76171292834334579537576138),(1321,1071959527463968938),(1322,14765719767),(1323,37783396483989687744757812),(1324,1666430276203339874),(1326,1139547609688015048),(1327,7018263433530847710261102024286234),(1328,1441220608355999797),(1329,12550619187),(1330,12549775387),(1331,3039579),(1333,139103053611165),(1334,37480832969660159670714408),(1335,8966180598543021744346),(1336,73148203422957272563351750),(1337,132504104468625),(1339,76473450479736795956920521),(1340,76171477315286115515269330),(1341,1121529913046163637),(1342,1094504467595583690),(1343,1139544311555875029),(1345,15906463915),(1346,7121240444704224657556),(1348,8523395679382683443335),(1350,15973703895),(1351,806227355017920567),(1353,1071983720075436198),(1354,9335142504913780318426),(1355,8523395679932774531207),(1357,1139543212648243401),(1358,626471110903657165626373988556),(1359,102816082534539),(1360,129205166907531),(1361,226507985788976),(1362,73148203431966121018425546),(1363,563001634830377008),(1364,14161502355),(1365,1089988771796639931),(1366,8633918497494803005611),(1369,14765711520),(1370,122060220735648),(1371,73148535482366097423524041),(1372,14497276064),(1373,1135039612953878729),(1375,139104395952333),(1376,126035239624317294332043293),(1377,599233709365916789913845137612),(1378,74962367014719950362837190),(1379,71939646596776408078729384),(1380,1139544862318362829),(1381,132506923630797),(1382,9187564047073665220781),(1383,8781695141208057913558),(1384,9298280542513307295960),(1385,9298280542513911234761),(1386,69521425977624183921279176),(1387,1441222257891876923),(1388,574474002033427431583712329902),(1389,139103993299117),(1390,139104932823221),(1392,1089973926376145066),(1393,73148830697834615089316020),(1394,1090000867967975594),(1395,4722888963654916227154),(1396,132507124957353),(1397,102816619602074),(1398,1139547611097555113),(1399,7084346957107501006992),(1401,136903627743435),(1402,1094503914618151085),(1403,75264413966151874183020697),(1404,1288081174165667865),(1405,1067475172176052429),(1406,999917328870719511),(1407,139104933011692),(1408,139104597450925),(1409,76473745663681218024734920),(1412,139104597401773),(1413,1085496717779247249),(1414,8966135553199758278773),(1415,8966117537701804040339),(1416,1121529913046376658),(1418,623994626362167588364314312903),(1420,1139543212782157992),(1421,76473708765688922161709228),(1422,12618090910408166268950),(1423,1094477524124123270),(1424,626471110866718633786099810516),(1425,139104932831449),(1426,139104932839584),(1427,423368604898238478),(1428,9335174027911947329752),(1429,139104530170037),(1430,139104530301109),(1431,4722789854223926640666),(1432,1139544862251368625),(1434,104575551798932480008347677),(1435,74055672631994578025996458),(1436,1080994218401956011),(1437,102816082509963),(1438,118210788794518),(1439,1058448728716075162),(1440,94018647244934),(1441,1094503917571096746),(1442,8154384218563153469494),(1444,1071953480081825807),(1445,1747432393037717551),(1446,1139547611030438069),(1447,1441222253865295925),(1448,1819489987075645487),(1449,133605831155925),(1450,1004399485672153223),(1451,129205167055002),(1452,1094503917571219669),(1453,981904030141407378),(1454,1121528814138884313),(1455,8781695141208057569449),(1456,133603213615274),(1457,8670987650769452613770),(1458,106114483224721),(1459,133603213394067),(1460,139102986313901),(1461,72846562335905072721289382),(1463,12550750355),(1464,157236269916174),(1465,1949791),(1467,1103514961828012178),(1468,1085498367852011693),(1469,8966135548799832473746),(1470,8486502191235264069775),(1471,8486502191235264069766),(1473,1094498968963571890),(1474,1094498968963571893),(1475,6125438744705404038538038238920710),(1476,73450582456316567458594962),(1477,71939609680754869359984774),(1478,1040449725651321031),(1480,31131758528153741401669642),(1481,13651113095330943262802),(1482,8855274904080005603375),(1483,111829918476942290041921591),(1484,1878064824006098994),(1485,4722789847626051567654),(1486,1396179110363324454),(1487,1049460773398061206),(1488,1071983720074961031),(1491,139102986543277),(1493,13651113095330943262770),(1494,9335174031210079281335),(1495,1121528814340243657),(1496,1071985919098724522),(1497,9664061455),(1498,76170517971993845298725019),(1499,12483526683),(1500,1540279456911474743),(1501,175929444278319),(1502,7563957791726800871560),(1504,1080966175620202523),(1505,55012618834602977764950150),(1506,995407130629849244),(1508,1071959527463968941),(1511,1139547061408858292),(1512,842272098110234792),(1513,824256600088977543),(1514,132506990272685),(1515,1135043461848514738),(1516,1085464278964977830),(1517,1085498363892572331),(1518,136352328212647),(1519,73451025250240728497700998),(1520,8966189605742276296870),(1521,1071985366658310313),(1522,995415378779332754),(1523,9335151511013455913098),(1524,139104395583661),(1525,1139539913509036205),(1526,102816082665626),(1527,12550840490),(1528,6715407572583371096198),(1530,75264598406566064974086294),(1531,122060220760224),(1533,73450730043779953600913542),(1534,8634076146023963771018),(1535,968374537145409671),(1536,8670987648018593210506),(1538,139104932995265),(1539,1089973926375932050),(1540,138554706436213),(1543,16175194339),(1544,8486321992267675230262),(1545,1076463127426900143),(1546,1139544862251368620),(1547,76473561182699992212930731),(1548,1071953480082858126),(1549,1135028616763613340),(1550,73146875099735434166681735),(1551,139104328958133),(1552,122609775304850),(1553,67103352950441142543122578),(1554,1085496717980590253),(1555,1067475718978773158),(1557,13577348635934797389872),(1558,111225640025577860217970735),(1559,122060287778961),(1561,139104396075228),(1562,1121528814205739184),(1563,1053963273782313164),(1564,914332989407846546),(1565,9150670557825929183400),(1566,1121528814339752105),(1567,4908912643605202259445476209877192),(1568,1117024664621359272),(1570,13355929156955920621615),(1571,1094503917571219657),(1572,8043744303020015943879),(1573,8781690634857973473459),(1574,136905372786737),(1575,1121524415823773900),(1576,122060287778969),(1578,9150404799260976144438),(1580,8597218688323234226386),(1581,1071953480082833547),(1582,15772401839),(1583,76472675432724834878128272),(1584,122059482202265),(1585,1071984816164249742),(1586,15503966383),(1587,1085473625149341856),(1588,106114953126033),(1589,14698152093),(1590,999920624049823897),(1592,121510733488343),(1593,16175055023),(1595,13208386729564038815782),(1596,106115154411688),(1597,12953510060),(1599,132506990280879),(1600,74962256325246109491724454),(1604,74962293218707315789004952),(1605,1139543212849234093),(1607,15973720225),(1608,981870491076845706),(1609,16174997679),(1610,120960977551514),(1612,12550594707),(1613,1053945129088696492),(1614,16980476123),(1615,139104396075184),(1616,9298276039463032807607),(1617,139104395952301),(1618,16175128791),(1619,8892402616801242251433),(1620,121510599254173),(1622,842273747646120104),(1625,981896331747737756),(1626,12618090910408166268953),(1627,9150548930945954291766),(1628,4969792058857104899106426718453906),(1629,13872528070710125273191),(1630,129205167063215),(1632,1099011914909573335),(1633,1094495120471548039),(1635,626472622134709651906497962136),(1636,8154424767462272884882),(1638,1058470170803429546),(1639,76473708765688922161709233),(1640,4929066279031579845472555744329754),(1641,1085498367583584425),(1642,1085498367583723689),(1643,1396179110363324438),(1644,16711606444),(1645,102816082665619),(1646,106115154477228),(1647,126456051392551),(1648,119857236893723),(1649,10552519480648845975566),(1651,3039519),(1652,8633913996085943459883),(1653,837755298705260571),(1655,4665414768478992589989521761108015),(1656,9150620988537844391975),(1657,1085495069049110694),(1658,1094495120403939478),(1659,124809268355247),(1660,139103120851101),(1662,170430141227046),(1663,10551960980966120595481),(1664,1139544311555645621),(1665,11806492730053185994799),(1666,138554573168781),(1667,118207768879242),(1669,1292601818639646749),(1670,222654258888719),(1671,1080969475564880044),(1672,136355549028417),(1673,109412398870107956040917039),(1674,837769598330101899),(1675,12953444497),(1677,16711516313),(1678,1099011913835569335),(1679,8191327264458147258515),(1682,136904097497248),(1683,132503232192687),(1684,8966135553199758000274),(1685,106114684526745),(1686,1071953480082833423),(1687,106114617417881),(1688,132504104591520),(1689,136904097136797),(1690,132504104468526),(1691,120959970574489),(1692,139103120367769),(1693,120960977617050),(1694,1121528814339956912),(1695,139104933011676),(1696,38689869402176441069002778),(1697,16980345013),(1698,1693419988130340967),(1699,891425031574052344718489354278),(1700,1085498366912831664),(1701,950361788171845811),(1702,1918673077040220094479),(1704,1089998668676251814),(1705,1071985917487882413),(1706,16980476085),(1708,1139543212647915689),(1709,1139544311555612853),(1710,508958439301939247),(1711,139104396075057),(1712,492749472607348385689250130003689879191592),(1713,1139547611097522349),(1714,1010267275345448851108805279782),(1715,7261399777570449922909246547361830),(1717,2398310943704054120463),(1718,1085495617529675945),(1719,13872496542763753201729),(1720,9150688575524450304180),(1722,16980476061),(1723,122060555886737),(1725,13651113095329869389874),(1726,842269347921674374),(1727,102816216883354),(1728,842272098110210202),(1730,19646963250823611354791942),(1731,130304678666394),(1732,1071953479478657070),(1733,95664424280103),(1734,1441222253865148433),(1735,47832447205402),(1736,102815948292142),(1737,9187573052623585460403),(1738,9187564047073665196177),(1739,132504104657056),(1740,119311374540943),(1741,576512433712390161),(1742,83568722632727),(1743,1085496717980688557),(1744,76473745663672971553325268),(1746,9335174031209408135340),(1747,1080943082922696719),(1749,1950129011758063633),(1750,12282331289),(1751,9335169496821240537242),(1752,9298239962829606625341),(1753,200662080110598),(1754,864786795631476830),(1755,132506990665904),(1756,190771374563342),(1757,837755301188583446),(1758,4612109406824502353967),(1759,10552519480648845975574),(1760,235851351302158),(1761,238050106335270),(1762,767542471430880570391409246218),(1763,119857237680263),(1764,8966176068550148702342),(1765,134702188298408),(1766,9298275991627162460221),(1767,119859250946183),(1769,544997683627565103),(1770,1116998272919437489),(1771,76473708734134584289370265),(1772,131957099831405),(1773,9003105606937009897652),(1774,1139547611097522381),(1775,11437823592292419944470),(1776,74962367014719950362878150),(1777,98967926169768),(1778,108203104088588605979025455),(1779,9335142504910961410216),(1780,128650578813027),(1783,76473708765685620002922669),(1784,1089973926376144939),(1785,708172432675303137889026293807),(1786,10552519497144876122159),(1787,931005871798913197878790750314),(1788,931005871798895159291025457210),(1789,1139544862251368629),(1790,74055672591451736891768982),(1792,777502516148493539412450148399),(1793,10552519497145681133582),(1794,11142887365091176865806),(1795,8855491099955487432747),(1796,131951059410991),(1797,157240632500238),(1800,1139544312495554741),(1801,1139543212648046761),(1806,1288131758479573079),(1809,73148720008353628869181578),(1811,10469728283),(1812,138554573144173),(1813,8965959893569615552647),(1816,9298276039463033053394),(1819,1094503915020837047),(1824,9298212957725321977899),(1827,1085497268139204781),(1828,5132051341428937266602425405735062),(1831,14631256091),(1837,8855504605810728960144),(1838,981886983817609243),(1839,130304208887976),(1840,38690238436166247341867100),(1841,940906973449409311594649436220),(1843,1139543762806513837),(1844,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573743,get4 s2573743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f418cc30d133d 0x50c253800b07ba 0xd460ee831a827b 0x4f609e89db0285) (w 0xf7407f89510085 0x12ac0a1813d0016 0xb3c21085de8017 0x1cb439486871062)) (q (w 0x1f8c217894701b6 0x181c2538abb06ca 0x1f840fb800b08fa 0x362a021c7e90b66) (w 0xd6c512862b0ae2 0xdfc2138c5901b6 0x25440fb8489094e 0x4f63ef800b090e))) (q (q (w 0x1f241c9c1851765 0x1e4c1a4819f045a 0x28942c78571048a 0x19cc38a85df09ee) (w 0x1c3439885450d3e 0x4f41e28b930bee 0x11f430381350fc6 0x121c4a884c303ee)) (q (w 0x12243f485b3094e 0x1f843ef84c90016 0x12141ac84890086 0x10e005848712a2) (w 0x1edc14888f119ad 0x11b406d84c9180e 0x2e7c3ef83c507be 0x1f9c4b0850d18b2)))) (q (q (q (w 0x1f9400784a70086 0xd643f084d503ee 0x12242438951090a 0x129c4f140438016) (w 0xb3c3cd84de826b 0x2dcc2ba8793033e 0x1c7438a86870dba 0x15743f184f90bbe)) (q (w 0x181c25381350fbe 0x10c243895103ee 0x2c24487e90b66 0xe4c08c41358fca) (w 0x4f60fb819f045e 0x15143a4825712d5 0x7743e48541030a 0x226434a813d1776))) (q (q (w 0x67c16786830cfa 0x36c24985750f26 0x2e7c3ef84d308d6 0x25843f1850d18b2) (w 0x130c09a87e715a6 0x1fa40fb847d094e 0x121c1ac89510912 0x10e021800b090a)) (q (w 0x2e0c05f810d1845 0x2ad44a8837f001e 0xf74242848706b2 0x1e4a007c4a70016) (w 0x131c315819f19ee 0x129c1bf80db001e 0xd943ef835b03ee 0x121c1ac89511046))))) (q (q (q (q (w 0x10c1ee800b090a 0x257c249400b8286 0x12aa007c97f13f6 0x23b439f400b8016) (w 0x4d610c80788087 0x208a09ec33b1275 0x25b42d34143971a 0x141c56741f79306)) (q (w 0x33cc0e68c3c8733 0x27d21fec6eb0a0e 0x10862228a2707a6 0x10961fd84070b55) (w 0x35a21dc5a10839 0x27fa06bc113058a 0x2c41c445b8aa6 0x1854307881a88f3))) (q (q (w 0x124e73187fa88f7 0x222c18983330ef9 0x2c6708dbf0c8e 0x183c3088818894f) (w 0x13c630887e28957 0x2c25589c30262 0x13d600588568263 0x1456005812d08c5)) (q (w 0x13d228bc82b0d96 0x2e7c28880db118e 0x15760be89b110ce 0x109c06d83c50a2d) (w 0x219c1c08b9f1006 0x11f426189b10aba 0x159600587388abb 0x124a2d5c00b154d)))) (q (q (q (w 0xd22249c7cd0656 0x272466845f78d92 0x25fc25246078016 0x18ae53784cf0772) (w 0xf1421580db094d 0x79434686cf166a 0x1f84639879311d2 0x1fa43ee877d19c2)) (q (w 0x224c23e800b0962 0x25e434544a78962 0x1f843e4812d03ca 0x5ec3c987e90fba) (w 0x15742b884c302fa 0x209a2aec4b1060a 0x18c6005834501c2 0x129c25888930ab9))) (q (q (w 0x15762e289f0894f 0x2842321c00b1b79 0x67c45046698016 0x1c6428a466b8016) (w 0x1a364eb83c50d07 0x1c7a34dc3b91051 0x181a364c3b31aa6 0x1b4e23e812d1222)) (q (w 0x124a36bc4a70956 0x12ac23e86d71386 0x4c2249c00b094e 0x4c618284b10b6a) (w 0x1b7619981230c0d 0x4c624984a70261 0x11f460d862b0d19 0x12c409884a70956)))))) (q (q (q (q (q (w 0xf8415641318016 0x12c42da81308927 0x17b2098c7dd0dae 0x1a3624c849d189e) (w 0x1a263f186890fc1 0x25ba36ac0bf0da9 0x306c09689f51482 0x1f4a36bc00b08fa)) (q (w 0x1b4c374c6110c26 0x1a243c946d3894e 0x4b4258847d18ca 0x12c42da84a70c56) (w 0xbc424946898da6 0x124e17385a50b4e 0xb9c375c0e10eed 0x60c1e285170eb6))) (q (q (w 0x1b5c26189d70666 0x1a24258847d1836 0x16d425381310da6 0x1a0a098c6d30962) (w 0x13c409846838016 0x1122098c7dd094e 0x130a224cad90aee 0x11ec41044a782f6)) (q (w 0x4c609887e88d13 0x1f9c3be860f0db9 0x11f42228ca90fba 0x193c43041318262) (w 0x4c609887e88da7 0x270406d88c314bd 0xc143ee8ce109ea 0x145c3ee46d78016)))) (q (q (q (w 0x127c23e86d68ddb 0x185c3f346d78262 0x1f4a386c7c90e07 0x1b5a38bc8cb1a22) (w 0x17ec2c346d78e1a 0x2dec05f85ae8e33 0x9145a4471b8856 0x226c0b5471f8626)) (q (w 0x12c436b47298016 0x1cae06d85168daf 0x293236dc56d0db5 0x154c414472d81f6) (w 0x169c16a81f68e63 0x2e7c2688b25021a 0x17042f688950a1a 0x1d2e09886d70e73))) (q (q (w 0xca430c8a471365 0x145c3e687810ffa 0x22542888b9f01b6 0x2c2e085ed08fa) (w 0x1cac3ee4797878a 0xf143cb8a6b173e 0x11f43a589e318b2 0x4c436b85c10bda)) (q (w 0x108c36a887e8daf 0x1b5625886d68847 0xc5236bc8950261 0x193c3178df303ca) (w 0xc1409684630da2 0x223418a472b8016 0x1fec0f28ce119c6 0x130c0c28bb30e56))))) (q (q (q (q (w 0x169c2d28285078a 0x31cc3c98a2309a2 0xc5600586d508fa 0x10ac2d480f10559) (w 0x1f9c30a87e28e57 0x204c30a880e8e97 0x200430a87fc8f2f 0x1cac05f80fc8f33)) (q (w 0x1cae21589d10b52 0xf143a586830fb9 0x37ec182872b0d07 0x1e6e0f484d08e57) (w 0x1cac3cec74b0131 0x1b54098847d062a 0x127c09843158016 0x76c2c74315862a))) (q (q (w 0x284c231472b9876 0x1e7e0058bb3025a 0x7940cf80e10cdd 0x1fec3fc87a90ece) (w 0x2ecc38d83c50f3e 0x288c0c2818309a2 0x31cc3c9847d0986 0x1e7e00583050daa)) (q (w 0x163c62c83c50dd9 0x392406d819304e6 0x11f43cf8a2305c6 0xc542e485fb0daa) (w 0x2c6dd46ed8262 0x1a0c3cd871a8f3f 0x1b5c3ce8353060a 0x171c36a847d0dda)))) (q (q (q (w 0xc560058131062a 0x2c18281790985 0x10bc0138b8a82f3 0x15cc26783651526) (w 0x202c30a8806804f 0x67c2c087ae8d07 0x192436f84e109b6 0x36c1ad84c702e2)) (q (w 0xc1421584270e36 0x1b4c36841718016 0x1a0c0b883c50a2a 0x2ecc0bc8799025a) (w 0x11f444a8027185e 0xc544498c5d0f26 0xd620b8c1310daa 0x154c2b68a9d14ee))) (q (q (w 0x4c424f817082f3 0x264449874a82e3 0x2c36a831502e2 0xc56070872882e3) (w 0x13860ba88a71161 0x10b20b8c4b102e1 0xd641fd84270846 0x13441dc850d09c6)) (q (w 0xbc40c98b0915fe 0x17042f689830926 0x4c418286d502e2 0x108e221889482e3) (w 0x1f4a098c13102e2 0x2c397417190b6 0x138e375875a8927 0x230c231811d0cf6))))))) (q (q (q (q (q (q (w 0x1f6228ac00b1382 0x160646388210c2e 0x1454369c8691369 0x288c4eb84d1078a) (w 0x12c43db858108fa 0xb2a28ac1311836 0xa143e48b4519be 0x1a1c2318115063a)) (q (w 0x11f44e086091186 0x10c3c546d58016 0x182434f864f16e2 0x15c43c98bb30f92) (w 0x14540c08a23129e 0x306c25284c30772 0x10e00585810962 0x109c4eb8c0f1629))) (q (q (w 0x10c1ab83fb12fe 0x1f22021c4b11836 0x1b54304869f068a 0x15c41e287930da6) (w 0x288c268894f13f6 0x100425283b90f6e 0x12c460d81310086 0x1f42021c00b0b02)) (q (w 0x19a43ec87d30e4a 0x373228ac00b0b02 0x1b4e0058db11ba6 0x1e4c23e85150f92) (w 0x10e02184b118ca 0x27044618e2708c5 0x27ec1e285158016 0x11f42c0804309a2)))) (q (q (q (w 0x1b5644187e88087 0x109c4eb84e71165 0x10c1fd897f087a 0x2b52021c4b11836) (w 0x1a6e258869b12a2 0x130a051c0a302d9 0x4c43db46d7888e 0x10361fd840c8dd7)) (q (w 0x1b4c1a246ed8962 0x182434f85810f92 0x22ec3c9800b0b02 0x1a6c25283b90766) (w 0x10c31586ed0dd6 0x16044d140439836 0x10c3e687811006 0x2c6ae40438016))) (q (q (w 0x1c6e220877c8da7 0x1c9600589c11186 0x183c3c58db90881 0x6143f48bb30e4a) (w 0x1e6e39287e88e5f 0x1ec467880e10581 0x1e6c3f4860f0ee2 0x91413e8bb30016)) (q (w 0x1cbc26184470e56 0x12944fd83b9078a 0x303c3c986b50dda 0x183460d8c731446) (w 0x1cbe25880430dd6 0x10f421384e703bd 0x1a220efc4b107f6 0x2c33d443d8956))))) (q (q (q (q (w 0x27ec2738afd0957 0x10f43f48725078a 0x77e258860d03be 0x27ec33dc3c50f35) (w 0x10f40ef84d10dda 0x77e3ee8c1b0e5e 0xf143af844713ad 0x230c327846315f2)) (q (w 0x1e8408e89c10c12 0x12c421e80510ef2 0x16ec14c46898016 0xb3c27d82b9015a) (w 0x67c423892b107a 0x10cc40c88070f5e 0xa6600586090d0e 0xa6415cc00b0905))) (q (q (w 0xa6621988bb0b22 0x2ecc4708b7109c5 0x182432781850306 0x2be2241c00b087a) (w 0x1e343b987b3023a 0x120c26184470532 0xe8c09886090c9e 0xecc1dc88bb0f26)) (q (w 0x12c421e8051094a 0x4c423e86890016 0x10c60d869b0dda 0x10e3ee81df0c56) (w 0x1f32028c67b13e9 0x14440187811346 0x306c0218a370016 0x1fa430987c880a3)))) (q (q (q (w 0x200c30987cc83bf 0x1460ef80508533 0x1f1c3bc8d0b020d 0x138c0b744838f76) (w 0x1c6c368864f16e2 0x5ba33dc00b0fd2 0x1d9c0cf80e11136 0xb9c33d87f90f52)) (q (w 0x6140c187931766 0x27d41e2805118e6 0x12c460d84c3146e 0x1460058043088a) (w 0x376436a86451c15 0x1fa45d986e90f92 0x1b5408e86308c8b 0x1f243be87630f4a))) (q (q (w 0x4fa318c7e90dd2 0xa9c587831d0eaa 0x1edc32281810c62 0x4c423e8c650f26) (w 0x10c22280510962 0x1e4c3408d028c63 0xa64632833b027a 0x1e043e687fb0ffa)) (q (w 0x12c423e86311006 0x22d43db413d80a2 0xf84222896f0b42 0x306c098813d13ea) (w 0x140a09ec0510086 0x17cc2c182bd0782 0x22b437f81970a46 0x192c16081e11186)))))) (q (q (q (q (q (w 0x47407088730c8e 0x1e9470487491c16 0x1f846ec87e30ec6 0x18440058bb30efa) (w 0x17643f482e70fc6 0x31943c987dd09ae 0xa660c181850962 0x37643f186110be5)) (q (w 0x1c6c34b8723057b 0x18444e345038fd2 0x200c3fd87fd0a8e 0x27d42d883c50a06) (w 0x130c09e829912de 0x12c460d847d00a2 0x1460058043088a 0x1d0a09ec4b11126))) (q (q (w 0xc7214cc74f033e 0x1f1a281c1ff027e 0x1eec3bc87b51122 0x120a291c1310a06) (w 0x1e4c29181850a06 0x167429d85410aea 0x4f44b785b10b42 0x257c25284c30772)) (q (w 0x27d437683c507c2 0x10c22280510c56 0x10e0988c1b0962 0x308a028c2a117a1) (w 0x15bc669413d9a3e 0x140e54f8b1e8907 0xc7207ac0f5152d 0x6b4028c31f00a2)))) (q (q (q (w 0x55c05141ad8a06 0x140a051c00b022a 0x3ec0844157911e 0x18409745038376) (w 0x36d2097c8531472 0x130c0bd800b0b02 0x324c02184b11952 0x2d9c65c831c8a47)) (q (w 0x2ed42f681771472 0x111443385110986 0x1bac2c0c4b1093a 0x13444bf80430a46) (w 0x1b5c1804523994a 0xd3413c8bd7057e 0x134435a84b102fa 0x148c64986eb194a))) (q (q (w 0x11142da45238086 0x16043db45f38962 0x4c451b84d112fe 0x2812291c0430a46) (w 0x27042c0c31d1186 0x12c4632462b8016 0x1f9c6e987e28c63 0x1e4c322c00b0f92)) (q (w 0x1122318c5230c62 0x1674433850d06ca 0x1274222868d03d2 0x149a224c4b10932) (w 0x19ee3f487e11bb2 0x18c2340c1cf09e5 0x130a224c0430892 0x10c0be84b11952))))) (q (q (q (q (w 0x2d9452244498892 0x18ac547842e8c63 0x1e94654886706ce 0x2c258843d08fa) (w 0xf143db81571942 0x1124268897f13f6 0x55e09880430a46 0x37643f18c2d0fbd)) (q (w 0x1bec3f487c90fce 0x10f40ab87931072 0x55e00585230892 0x18342bc8c130c99) (w 0x12c40ab817d069a 0x10c29184490f6e 0x2e7a0abc7dd0262 0x169c2f6828500b6))) (q (q (w 0x271c39a85b10c52 0x240a02dc00b0f4a 0x24447857903f2 0x16c39687010c1a) (w 0x13443f48dd90dd2 0x1edc258844510ce 0x148c22481570262 0x15e202dc47d0086)) (q (w 0x5f4306834d0c9a 0x1edc53d84b100b6 0x55c09880430a46 0x294a02dc44909a2) (w 0x15d44594131848a 0x224c02d415780b6 0x32a401343678962 0x12c42b984cf001e)))) (q (q (q (w 0x95427c81a88893 0x1fa43f187df0686 0x1bec34a89c1115a 0x2c21e88390e2a) (w 0x219c1b9847d0fce 0xd9c22487930f92 0x16d4021805b02ae 0x55e02184b11952)) (q (w 0x2c3c396888f03c5 0x55c4f18ca910ce 0x1bac02d80430962 0x6a65d9822a82af) (w 0x34720f1c53910a5 0x308a1a1c3fb080e 0x2d9c18e85390876 0x11140a88177063e))) (q (q (w 0x12c469984b10c1a 0x10c02d81570dd6 0x1cb409786ea80b7 0x12c4222886700b6) (w 0x1602021c1570086 0x67c3d7405b8016 0x9e44824157900e 0x101e2b686c886cf)) (q (w 0x95406686990691 0x9e62380268877 0xb3c224c0e10ec5 0x18243a486870302) (w 0x1e4c5118cdf1b36 0x1e942588c930986 0x374c3c945238016 0x1a8a2c0c00b18ca)))))))) (q (q (q (q (q (q (q (w 0x1184090811f071a 0xfcc2d283c508c6 0x3342ef81a30b62 0x13443ef870509f2) (w 0x270441888c30b02 0xdcc29187e30e6a 0x1c343d288950846 0x1f243f3877d0fc2)) (q (w 0x10c258847d0fba 0x2c39a40cd8016 0x4860058a2e823f 0xd62230c13d0b5d) (w 0x12c424d8c65004e 0x9e02184cf14fe 0x125c24d84b102f1 0x337c21d41798086))) (q (q (w 0x1f8c3ef84f90f4a 0x1e4c38b87c90fce 0x9c0bc84b118ba 0x4c41a440cd819a) (w 0x10c24f80cc8263 0x7e46e38008819b 0xf842d0831b063a 0x10ee4758c1482f3)) (q (w 0x32a291c8950085 0x371c18e4581921a 0x314421d80fd0b42 0x288c0f4842f07c2) (w 0xd4c4a8835506ca 0x1d8c08e83148b6b 0x1f743be87a519be 0x130c3c98183062b)))) (q (q (q (w 0x16d41a989511926 0x10ec0bc84608c57 0x5e40c188ce82f3 0x1344680862b0af2) (w 0x148c1a989510b6a 0x10c06686eb0c1a 0xc6c2cf85fe82f3 0x265a291c5390a5a)) (q (w 0xc543c9452d8016 0x32cc2a0431598ba 0xd341418e5b03ea 0x30bc18a818305ea) (w 0x224c62e80270846 0x33430681790a46 0x10c24f80430dd6 0x111439c40cd8962))) (q (q (w 0x5e62588043019a 0x3f429a8dc70641 0x364c592810d15fe 0x17b462c8b9f07c2) (w 0x17043758445112a 0x3340bc8923004e 0x2c040c940278086 0x9e258802682f3)) (q (w 0x22546e380fd173d 0x397c18f8b6f0962 0x17b44c182f105f2 0x9c2ff83b9087e) (w 0x10c06685c10dd6 0x2d02013c043093e 0x108c51c88530e5a 0x3052066c701112a))))) (q (q (q (q (w 0x10bc2ce80f712b2 0x2254211836503d2 0x126c06684d1181e 0x9c30683430086) (w 0x1d5451c40f78dd6 0x140c0f4c00901fb 0x3de25880f68507 0x10c06681e31165)) (q (w 0x12c401386eb01ee 0x139c4c48dfc81ef 0x2f9c066842309a2 0x3f430682a70636) (w 0x12c401386eb0086 0x9c07b86eb1c6e 0x34741f08282819b 0x2bd466c40f78b82))) (q (q (w 0x1bac5d680f709a2 0x9e0218027019a 0x9c4eb840d187d 0x33660487e68087) (w 0x5ba07bc00b02d5 0x2c20a416b8016 0x5b6005816c82df 0x11920b4c00b02d1)) (q (w 0x2c23142838016 0xd0e0058418862b 0x105a206c00b0835 0x2c47044158016) (w 0xb0600582c0882f 0x265220cc00b1341 0x2c4e6441b8016 0x118e00589ce887f)))) (q (q (q (w 0x1822232c00b1079 0x2c4e044e78016 0x148e00587368a07 0x26da29cc00b1395) (w 0x2c1b145418016 0x16760058b3486c7 0x2b9a2dac00b1085 0x2c42446098016)) (q (w 0x19360058af88c57 0x338a344c00b138d 0x2c677468d8016 0x1a3e005868e8d2f) (w 0x28c234cc00b19fd 0x2c094469b8016 0x1ad60058b9a8253 0x2cba364c00b1145))) (q (q (w 0x2c32a46e98016 0x1bae00588dc8cab 0x3502376c00b164d 0x2c38247018016) (w 0x1c5e00588728e0b 0x3982392c00b1211 0x2c6fa472d8016 0x19be005866e8e5f)) (q (w 0x36fa0e0c00b0381 0x2c42347358016 0x26600580988e6f 0x1aaa39cc00b1b35) (w 0x2c1b846ab8016 0xdc65f781928017 0x254a3aacdc10ac9 0x67c16045fd8bfa)))))) (q (q (q (q (q (w 0x1e7632780f68f37 0x25b23dcc9630085 0x16345228cd903aa 0x158c2aa84d10a0e) (w 0x2c0c0ef47c3981e 0x15c29f47ef88a6 0xb4004839b077a 0xa8c0df808f0122)) (q (w 0x9cc0228193053a 0xdac3f7827d04da 0x282c2c384d10a26 0x254c60787c30b16) (w 0x114c22285a90b4a 0x337c116404588ae 0x2ecc20a86c70ce6 0x1e9c3cd88cc80af))) (q (q (w 0x1e4c5d9875d00ae 0x15ec13e826d05ce 0x91422b84450866 0x1fdc30987ca80af) (w 0x162c02b81de837f 0x303c2688b5d0aaa 0x29140ef405792a6 0x254c02b8a0b0ac6)) (q (w 0x1141e284531606 0x11142b7839880af 0x15c35687208737 0x158c2c743bd888a) (w 0x5aa3e1c34b148a 0xb4363807b0c9e 0x7643ae8091082a 0x243e181bf05fa)))) (q (q (q (w 0x23d4260895300ce 0x10cc2f582bf10ea 0x11141b584af08ae 0x77a033c57108a6) (w 0xe6c1de806705ce 0x15c2d38721018e 0x2c0c2228045078a 0x1a5c3d0404588a6)) (q (w 0x67c452834280af 0x158c723406781ca 0x1162f48044837f 0x162a1cdc34b1a79) (w 0xe6c1ac85550696 0x2b321dec56d098a 0x17140c9469784e6 0x15740c947c38e42))) (q (q (w 0x1a5c3e184d10abb 0xbdc25d89db095e 0x1145068045077a 0x17044448b02877b) (w 0x17b42e289008d2f 0x34f45d785110436 0xef434b81de8fdf 0x363c3d24045808a)) (q (w 0x1d9437687a6877b 0x4543c98bb3077a 0x744142831f14a6 0x64c2ab84d10b4e) (w 0xd2c0c2858b1cbe 0x77c17882f905ce 0x12ec262860b1a7e 0x10842e18983147e))))) (q (q (q (q (w 0x1f940228355089e 0x7544d3858e808b 0x641c443bd831a 0x254c3f74421804a) (w 0x12243908c0f112a 0x155e2e084970936 0x1a5e2f685111129 0x155e2e08557088a)) (q (w 0xe6c1ee8c0f08c1 0x12c42f98ab5125e 0xb9c17c835506a6 0x12b43d2439b8a22) (w 0xa145d984618fb6 0x59c3f044ad8b5e 0x12b42d0831b0fd2 0x1d742c78bb31cbe))) (q (q (w 0xd2c3c9856d181e 0x130c6178c730c1a 0xbe417b84af0916 0x14442f685c505ce) (w 0x1142ab81df0736 0x5f446841678fca 0x59c60d81930737 0x14442f685c505ee)) (q (w 0x1f94022855703be 0x64c64788d082cf 0x155c0ef82f105ee 0x6fa256c7e5008a) (w 0x1f0c1cd84a50bce 0x25fc4b180270e42 0xbdc0b384ad181e 0x1f94022855703be)))) (q (q (q (w 0x303c2f4872082cf 0x111422787e50c1a 0x6fe0228167096a 0x6fc252c4531289) (w 0x258a022c04502ce 0x164460284a515a6 0x17ac3f64167808a 0x2a9456183b50982)) (q (w 0x59c504844f088a 0x12bc02285910ada 0x8c0e141678d5a 0x8fc5ed8a44837f) (w 0x30f44d581c30046 0x8f45ed89048387 0x1c6a0e1cc3d0386 0x12963f487dd0796))) (q (q (w 0x59c3ee44ad8fb6 0x3dc4158cea8aaf 0x191c46184a48bd7 0x1140b38c050bd6) (w 0xb9c3ae44a582fa 0x60c2078557094a 0x12ea2abc7db094b 0x276a2f9c4b10086)) (q (w 0x27c42f946ad87f6 0x10ac56982f10baa 0x30142ab84b1088a 0x155e022859102ce) (w 0x3041f586ad07d1 0x155c022859102ce 0x2b4c511836e8183 0x301425889d1084e))))))) (q (q (q (q (q (q (w 0x12943ed80450b22 0xdbc22287da86df 0x276a060c0c1094a 0x12c40b38ca50086) (w 0x3014022859115a6 0x337c3374043888a 0x77472f85891766 0xbc41a58ae10eba)) (q (w 0xb9c0c2879305ee 0x1142c880c10086 0x15c40e140438306 0x10e173804304da) (w 0x2912060c2f115c1 0x1fa2060c0c103da 0x32cc666416789e2 0xb1c17e41c383f6))) (q (q (w 0x301457482fc86df 0x12244ed43eb858e 0x129643384c4884f 0x1b5a2abc4451571) (w 0x2e7c28d45898962 0x1ab608d816c8bab 0x2043b2c85902d5 0xfbc05986a28f4f)) (q (w 0x1f0e2b789aa8d47 0x139a3f6ca0b0436 0x1fde0b487ef8c9e 0x1fda3fcc4790e45) (w 0x31b426047f780f6 0x203e23c86949013 0x2a408c1e50a71 0x60469b400b8c2e)))) (q (q (q (w 0x207e5e28ae4902f 0x2592411c3c51a39 0x16cc3ec46bf8d7e 0x252c2d986be904f) (w 0x116622c89de8d7f 0x14b2411c5b11045 0x2a7c0e1482b8796 0x37220e1c4af1802)) (q (w 0x46c6c74835911e 0xa446c748398522 0xbac1f585ec907b 0x12d42fe43eb8a26) (w 0x1b6a1f5c60b07d6 0xd4c1ab8acb0a16 0x1b6e6b6887a8bfb 0x20fe3e486190fc5))) (q (q (w 0x204a1f5c2fb07d5 0x2b740c948438992 0x180c5d78894908f 0x17ec34b48498c16) (w 0x15841f58953108e 0x1f2438188490abe 0x1fa43e486190fc6 0x154234bc7c90c26)) (q (w 0xecc1cf47039b66 0x21265f78ae0908f 0x21465cb8a670b39 0x2b0a42bc9530e19) (w 0x126c55f48598912 0x20fc0ef885710b7 0x127c0bd84be90af 0x217e62c85ec897f))))) (q (q (q (q (w 0xc52430c0270975 0xa1408a859914ce 0x17ec494889490df 0x122454a48738976) (w 0x21ee28389ee90f3 0x1352441cb290b1d 0x23242b789e715da 0x215c25d48898a26)) (q (w 0x346c0c3488d8d2e 0x220c24f826f04ca 0x130c44688950a22 0x1c340ef869710ae) (w 0x84c570426f907e 0x173c33f81930f6e 0x9bc3c985ed03aa 0x1f2430c86170f4a))) (q (q (w 0x1f8444a85111106 0x1142c8888d10f2 0x77c41f88570e1a 0x9d40c340458fbe) (w 0xbac170819305da 0x130c441849f008a 0x223444a85110d2e 0x77c42b883f0e1a)) (q (w 0x11443989f0808b 0x77c42b870d107e 0x1fb40c940458d2e 0x77e4f885cf1112) (w 0x5b2137c4791545 0x17ac3dd467f8102 0xb840bc46978e6a 0x1ce43a4417985d6)))) (q (q (q (w 0x15b46128d950f26 0x9340cc86b48e1b 0x311429583a914da 0x66628186e103ca) (w 0xa2c0cc8be90f25 0x1c343f084c90b2e 0x15ec2f7811f0e12 0x9945e44199840e)) (q (w 0x179c441428b8ae2 0x180c39c874904ea 0x1edc14587930ac2 0x170426987e50332) (w 0x1f7c0bc85b10b9a 0x5e617582e10326 0x6662b084070c05 0x1140ef81790f91))) (q (q (w 0x165c384811e82f3 0x1c361768762880f 0x36c209842d0fb5 0x13dc26d843f06b6) (w 0xf1408f86df0bda 0xa442cb859b0b62 0x1e9408f87090fbe 0x1cd602281df02f2)) (q (w 0x1234288892d04dd 0x149a288c7c9008a 0x1b8430185451be2 0x173c39a87b70a06) (w 0x149e3f28179008a 0xa2c0c985130e31 0x2924216428b8b9e 0x1e4c66f85b506b6)))))) (q (q (q (q (q (w 0x18a43ef87db0516 0xf1439a87b7023e 0x77c02285b10c12 0x149c3f281790f4a) (w 0x1f745d7848c8517 0x16c4304828b0796 0x149c2fd87e5008a 0x440258d848517)) (q (w 0x19ac29582290b6a 0x2b843c981dd19be 0xa4c144828b0ae2 0x1f7c2d885cf0b2e) (w 0x140c370811f0e12 0x1e9402285231132 0x1edc0ef81790f92 0x17fa145c7e50e6a))) (q (q (w 0x1e4c2b881310cca 0x17b427b84dd19be 0x1f9439a87b70516 0x1b8408f86df0fbe) (w 0x1f2423c86950a06 0xa2e02281df02f2 0x17040fb8b011a35 0x132414541f782f2)) (q (w 0x148426881f70fca 0x211a0fbc1df0fbe 0x14ec032891b0a22 0x1f84372856d0aa6) (w 0x2ebc1ac428b83ee 0xa2c2e686030766 0x1f842b685530a76 0x2bfc269428b83ee)))) (q (q (q (w 0x7dc3f085530516 0xa1423041df83be 0xa2e13787c883ef 0x344c62289270fd1) (w 0x118666f8cfc885b 0x6540db8cfd0f49 0xec08884a48a23 0x2c82088c06f014e)) (q (w 0x12c42578a6f092e 0x28d43b144a5899e 0x127c44a877d0052 0x1f6c25787dd096a) (w 0x76c28c40298962 0x1d2c3f784b70052 0x28c0d6402989ae 0x1f2412a86d50f26))) (q (q (w 0x17e434480cd069a 0x1fa423e82450afe 0x140c45685650c5a 0xf944348d1c8147) (w 0x20d43c9800519be 0x131c26988bb09ba 0x126455089ff108e 0x12c4257860b093a)) (q (w 0x20c1ca41ad89ae 0x7743c983750456 0x131c29f88bb09b6 0xf1c141800f0716) (w 0x1c6c60d811d0fca 0x11f43ed877d095a 0x1b7c2b286cf09f2 0xebc2a28899023e))))) (q (q (q (q (w 0x1bfc6158dd90a8e 0x1f8c3a587dd0a46 0x37640d687e90fce 0x1bfc0518c2b0a8a) (w 0x1fa408f85230dbe 0x1f8c30584f90052 0x1d2c25887e7095e 0x292c02d400f896e)) (q (w 0xa63f280cd0796 0x2ee408a8a390f49 0x27ac3d2405b862a 0x34741c5c285035b) (w 0x176c02d83c50b52 0x376415e85830b62 0x1d2c3f387db0fc6 0x25fc586868880b7))) (q (q (w 0x16c53784cf0a8a 0x1c2445686ff0052 0x28c36286cf0c52 0x159408f85030a46) (w 0x1f6c3ee87e30fd2 0x1ae2014c47d0e96 0x1b3c1e38283071a 0x12943f085650a5a)) (q (w 0xdcc08e882b0fca 0xa424f88950efa 0x1f74305800f0fbe 0x1d2c25887db095e) (w 0x3e25b847d012a 0x22543be86dd0fd1 0xe9435c837310ce 0x14b414187e5078e)))) (q (q (q (w 0x159409686cf1056 0x1f7423e800f0f6e 0x1d2c25887db095e 0x36b43d2400f812a) (w 0x38c07787630053 0xdec1be87368147 0xa1423142bd8fce 0x100c68e85a90f4a)) (q (w 0x1df43db817b098a 0x18b43678a3513f2 0xf2c3f283c50aca 0x12bc3ee84b10fb6) (w 0xae45198cfc86fb 0x1f9c3b184370f4a 0x13141c28a390573 0xd6c08a87b702f6))) (q (q (w 0xd0c14189f90efa 0x1b143678629146a 0x182c2b2811f0c5a 0x1f9c21b84af0fba) (w 0x12c43ed876301c6 0x205c3b1837d06b2 0x1ae41d183a5075a 0xf2c1e387e5057a)) (q (w 0x12c43ed84af0fba 0x38c20a42bd812a 0xfd4296437d886e 0x186c1b1812b0c56) (w 0x1ae41e186b70cb2 0x5bc07480ed06ea 0x13141d18433082a 0xdf43b18181102e))))))))) (q (q (q (q (q (q (q (q (w 0x3c15e85650d8a 0x12bc3ee87e3012a 0x1d2c25887e70fb6 0x25603e816c801f) (w 0x14b41fa88af0c36 0x1d241e083bf0fba 0x18b420a80ed01d2 0x1fa46d780a282df)) (q (w 0x1edc30d88af0b76 0x5bc08a812d0256 0xf041df87e70fba 0x3a45dc87a50e92) (w 0x12bc232841501da 0x159425887db0fce 0xaf6362856482df 0x97c137416f82de))) (q (q (w 0x13140c183638f92 0x5be3a4816f0866 0x1f9a1bac49f0a29 0xeb612f83958242) (w 0x2ecc38d84e10f25 0x1fa42b284170d9e 0xb943d280ef06ea 0x1f741d687c905de)) (q (w 0x12c423e87490fb6 0x11820b7c16f095e 0x91402d87931332 0x34ac69785d70f4a) (w 0x1b1423e82ef05ca 0x47c31485650d9e 0x148c37f8503115a 0x1f941e284990fd2)))) (q (q (q (w 0x1d2c007816f0796 0x1f7425887db0fc6 0xd8c3a4405b895e 0x1e9450e877c86c7) (w 0x18b41b182e500b6 0x1f8c3a5800f0aca 0x12bc3ee84b10fb6 0x1e94077854080b7)) (q (w 0x12c43ed82e506eb 0x1f7424f877d023a 0x3c02d8363095e 0x33a02dc7e30e96) (w 0x1a40a5814f0576 0x1f430d89910c6e 0xdcc5b884f5001a 0xf1c24f88950efa))) (q (q (w 0x11f425887db079a 0x19043ee87b7025a 0x1a625785650c5a 0x16a40778285087d) (w 0xbbc17285d70f4a 0x1df419584990f92 0x1a43f486dd0c0e 0x11f402d87b7025a)) (q (w 0xf2c3f283c50e92 0x1d2c007876302de 0x1f7425887db0fc6 0x366446a405b895e) (w 0x10b40ee879311a6 0xba43f0867b0a3e 0x1e944f087df14f2 0x131c27a80ef0826))))) (q (q (q (q (w 0x131422a845113f6 0x1f941e287e702ee 0x3c3b1816f0796 0x1edc02d87db0fc6) (w 0x1b8408f86df0fba 0x12c43a584af0a06 0x1df423f86dc80d3 0xf2c3f287e900d2)) (q (w 0x1d2c007876302de 0x1f7425887db0fc6 0x1012034c7b7095e 0x104430d85e309fe) (w 0x2dc427a800d00fa 0x1f6c1e683c70e92 0x159431687dd0962 0x52e257811f1062))) (q (q (w 0x128c27a80ef0051 0x1df40bb84c5135a 0x5bc3f380690296 0x1f8c3a5800f0ec6) (w 0x16c25784b10fb6 0x1a612f81208053 0x52e44287490f92 0x52c039810f02c5)) (q (w 0x1f9c0bb84c5135a 0x2f4c66d800880e7 0x2ecc1538793034e 0x3bc0518b710f4a) (w 0x4742b285410c5a 0x16c01480730efa 0x1d8c0b783cb0fca 0x1f6c25787dd0fc6)))) (q (q (q (w 0x3e007874b0962 0xd6c51c89350571 0x4544a583430fca 0x150436288310c52) (w 0x38c27a8565023e 0x182c0078105086e 0x1f6c25787dd0fc6 0x3e3a584b10fce)) (q (w 0x1d8a014c4cf0385 0xb9c17680451436 0x16c41e87a480b7 0x3c25887db0fca) (w 0x12bc3ee87b7025a 0x2cc425b834c80e7 0x64c2e08b091a7e 0x184417b82f10fd2))) (q (q (w 0x28e00787e3008a 0x9c43c98bb3082d 0x52e1a6810584c6 0x1fa4199847f0d35) (w 0x34fc3be8647050a 0x12dc0be86a91b1e 0xbe43d2875d0296 0x3c25887db05ce)) (q (w 0x12bc3ee87b7025a 0x1fa20a5c0730146 0x1e920b7cad71a7e 0x69e354898d0e1a) (w 0xca43f4849f0ef9 0x1a541a28ad702de 0x1f240b7c1a70f22 0x3c25887db0296)))))) (q (q (q (q (q (w 0x12bc3ee87b7025a 0x1f220a5c0730146 0x28c0a5816f148a 0x4b400784b10fb6) (w 0x1cc25787dd0f6e 0xbc4082819280e7 0x1df40be834d05ee 0x12bc3ee80e3146a)) (q (w 0x41600784b10fb6 0x41608282f90ec5 0x7b43c9414b801e 0xa1466f831b02df) (w 0x1e94077843f19fa 0x139c34382ed1a36 0xc720d3c4b10fb6 0x263408a8a390716))) (q (q (w 0x193c34381a70ec6 0x1f6c039800f09ce 0x180a0e1c0a30962 0x84c10b834d096e) (w 0xb9c17881931092 0x11430887e905ee 0xd7c12f80868573 0x2eec1a4812b024e)) (q (w 0x38c4c6840d02d6 0xaec0d387628577 0x193c34f84af0fba 0x1f7c2b286c509ce) (w 0x1d8a0d3c4b10fb6 0x115c58e82bb81c6 0x69c3e443338866 0xae4273864f0296)))) (q (q (q (w 0x1f8c0e187e50796 0x12c43ed84af0fba 0x23e20d3c073001e 0x13ac6a884c7032a) (w 0x131c27641c38c16 0x1c1c67e8595032a 0x103436386c10d0e 0x16c407781c306b6)) (q (w 0x115c17685ed0f4a 0x1f6c3f283cb0c16 0x70e25787dd0962 0x13ac1ad82bd0819) (w 0x18221b1c7db0c16 0x1f942d88363098e 0x17b415e833286c7 0x70c3b180e306c6))) (q (q (w 0x1f8c3f282b90796 0x12c43ed84af0fba 0x70e0d38073001e 0x1e9468e810116b5) (w 0x40621987db1772 0x3474142843f0f49 0xaf408083c50b52 0x115c2f4876301c6)) (q (w 0x1cc25887db095e 0x4060e180a3001e 0x1b844d4845f1319 0x139c281872d0c9e) (w 0x1f6c25787dd0fc6 0x17b42d880a30962 0x3c08088c90fd2 0x69c26787e1098e))))) (q (q (q (q (w 0x20bc4c642b98386 0xd4433d42bd8c9e 0x1b1420643338de2 0x13cc4d4835b08ba) (w 0x159439681950dc2 0x1e940778cfd0a06 0x1a1c15c876305da 0x133c2cf87e10666)) (q (w 0x1f743f1860b098e 0x1cc25887db095e 0x17b42d880a3034e 0x70c08088c90fd2) (w 0x1a1c27342b9801e 0x12c43ed8af70a22 0x13b40e180a3001e 0xcce0d3860b0572))) (q (q (w 0xb243f7814b05f9 0x69c15c89e50146 0x3c08085ed0b8a 0x34a2051c3330386) (w 0x406153898f1552 0x70c15c80a30f4a 0x28e03984b1095e 0x52e18f891316c5)) (q (w 0x64a0d3c7f90be9 0x143c44a8a5d174e 0x70e051800f0a1a 0x9ba15cc0450ac9) (w 0x1f243c982fd84aa 0xbc40fd80450667 0x1f8c584819317de 0xbc40fd833286a3)))) (q (q (q (w 0x1e92199c7e317de 0xa1408a89eb00b6 0x47c314831b063e 0x1844199819303ea) (w 0x1f6c2f383510fd2 0x76c258800f0fc6 0x1e4a199c0730146 0x1fa40f68dd90502)) (q (w 0x346c17981c30636 0x1f6c3f182bd0ec6 0x13dc039800f0962 0x1f22140c3330146) (w 0x18b437d8281020a 0x15942738479050a 0x1f6c077800f087e 0x70c3f441058962))) (q (q (w 0x414022861105e2 0x2b82082c00f0fc6 0xbc43f4819310ee 0x26a20e1c0450c22) (w 0x1c3c45786b3071a 0xfcc1af80010c36 0x1b1423386bd081a 0xa4c46186e10e0e)) (q (w 0x10fc28185650c12 0x1f941e584c90386 0x146c1aa83730e42 0x3bc08287df09a2) (w 0x1f6c3ee87e30f4a 0x76c03985d90962 0x12bc051800f0bce 0x3642000c3330fc2))))))) (q (q (q (q (q (q (w 0x16c137811504aa 0x64c17387c9008a 0x28c0ed800105c2 0x1f8c3ed800f00e6) (w 0x2e6428140018962 0x193202dc3cb001f 0x378c18f4073823a 0x41631682b88147)) (q (w 0x2940a980210225 0x3da019c033014e 0x23fc0c94153904a 0x7b41318a528387) (w 0xcce1b785ec8503 0x69a1a8c6ef0a45 0xf920d3c5470c22 0x16bc51080c508e6))) (q (q (w 0x32f21b1c2a1063a 0x6fc11e436f8436 0x31c15841bf847e 0xe2e22a8732818f) (w 0xbf21c6cd77112a 0x5fc5b242fd8c32 0x21221d7c885075b 0xefe109821b15fe)) (q (w 0x4c60fd85750261 0x17fa1e0c04508f1 0x16c46b743c38a8a 0xfce6aa8bce879b) (w 0x20221fac5091129 0x11e438a440582ee 0xe6c03b80ca8827 0x154c4d2407782fa)))) (q (q (q (w 0x10b66aa8bef11fe 0xc742d7876b1991 0x11b406283e488a3 0x7ec26843fb87f6) (w 0x15b464d44558636 0x5b222ec2a10322 0x21743e6445f80f6 0x1c544d74461808a)) (q (w 0x2c743d444638d2a 0x11ce0ea8de288cf 0x12e41c444a3869a 0x35242604389912a) (w 0x16cc34444a58986 0xe941c8899089af 0xe962678b628723 0x11d623a8c3908ed))) (q (q (w 0x13862ad8b371611 0x12c44ed84450f71 0x13b6122826e89d7 0x150227fcc1f1635) (w 0x1142814509808a 0xd461a8852a8a23 0x144e3c089f90ef1 0xa0a230c4610f75)) (q (w 0x230c2308513023a 0x118627385030d3e 0x8a2289c2910a71 0x14c45f3451584aa) (w 0x17842c984148a33 0x193432488310d86 0x146e21b80e11b1e 0x62a0efc97703bd))))) (q (q (q (q (w 0xddc1b04527864a 0x14e02980788a5b 0x327a29cc3ff02c1 0x4fc18f45479ab2) (w 0x16ee04087168aff 0x15d411f81cd1099 0x151c0c945cd83f6 0xb0604082c08a8f)) (q (w 0x11403d80db082d 0x101e26484068b9f 0x22edcca30001 0x6a21f5c19307d6) (w 0x1a4c3ed41a98e82 0x1f743f287e10fbe 0x28410a82028bc7 0x181e24d8ba6842b))) (q (q (w 0x1952320c2550fc5 0x20343c1874f0676 0x1fea32ac0450f9e 0x1e12332c7ff1756) (w 0xf2c33246899756 0x7fc40f46658b32 0x1ace0f9821e8d37 0x14f235bc5b7120d)) (q (w 0x2a34013453d83f6 0x11a439046b98c16 0x1ab2234c97f0b4a 0x28d43e546bd8c5a) (w 0x21543e687610ef6 0x11e42b286950c5a 0x292360c0450f26 0x73c0e146d582f6)))) (q (q (q (w 0x1b7617380988387 0xc460c981ab0621 0x145a378c5c11661 0x1d2c36e451781c6) (w 0x2d340c946dd85ce 0x16ee08d85ba8df7 0x180c05480271a51 0x16443068297181e)) (q (w 0xb8c0c985611cce 0xc4c14282dd056e 0x7944fb8249049e 0x1b7416487e11c0a) (w 0x191c4458bb70e92 0x1df4356864b1132 0x6145d987b702fa 0x180a054c7dd0f26))) (q (q (w 0x122416e82e31632 0x365c36e88930152 0x183c3f340a98dba 0xb9c04cc099052f) (w 0x1b7463980a90fd2 0x183c56086468153 0xb9c17287e71c3a 0x1fa423f858b0a8a)) (q (w 0x12bc3ee87b70c16 0xe6c3be84b10fb6 0x2a43058c8b0152 0x31e2172c2dd19ba) (w 0x4172827304f2 0x436e40a98152 0x1b76244813e85cb 0xfcc3018a390dfa)))))) (q (q (q (q (q (w 0x1f6a1f9c1f3042e 0xb9237ec76301c6 0xb7617182dd1bce 0xb9c16e80990fd1) (w 0x1df452187628133 0xb94468839b0306 0x1f9430588b30fb6 0x12bc3ee82e70fce)) (q (w 0x31ec04c82dd0fd2 0x9cc5ed88528133 0xb9430582e318f2 0x326a16ec0a90132) (w 0x18d4191831b07e6 0x288c6398c0f11c6 0xa9c16e860d1126 0x2a417282e70132))) (q (q (w 0x114423680268133 0x263c2b086031472 0x163a054c2a71442 0x179c42982171bc6) (w 0x303c05486350b4e 0x31cc153818d08ba 0x224c6398c9b0c1a 0x8c71540a9854e)) (q (w 0xc4274843085bb 0x326416d8a390ed6 0x1342171c2a7000a 0xb6c30684e903c6) (w 0x2bd42bc41e3854e 0x73c30681bb0326 0xa9c2d382c705b6 0x183417180a903d2)))) (q (q (q (w 0x8dc42940a983c6 0x183415382db0152 0x36c04c85088153 0x2a60548a39022a) (w 0x1f320f1c69d1319 0x1f3c3e587d50d26 0x101c3ea41e98fa2 0x8de02287d10f9e)) (q (w 0x2b82172c2690905 0x239425d42e78322 0x12244ad439b86b2 0x2ce4173856687e7) (w 0x10c616380ca880f 0x169212ec4b304b9 0x10c022445d8b82 0x11a635c84688087))) (q (q (w 0x2b5a241c56f19a9 0x186468144e98c26 0x184e52280448a13 0x363230cc57716bd) (w 0xdbc29e46178c2e 0xef60ed83bc86df 0x2fda349c60f0d7d 0x15bc1fa46b98962)) (q (w 0xce0b9803287eb 0x77a216c1910859 0x184439641df980a 0x1c3e2b88b6a8d7f) (w 0xfca212c42508a1 0x2a8434d43f38962 0x11ee23d872488a3 0xd1a230c04508c1))))) (q (q (q (q (w 0x10f21a0c341008a 0x185438246138c26 0x1aae02286aa8d37 0x135a22dc56d08b5) (w 0x1e5c6fb44d78c1e 0xff62b783fc8e0b 0x216238cc26d0f25 0x5cc088471b895e)) (q (w 0x5ce2ec847a8223 0x330a23dc4471985 0xd6c2064725889a 0x1cce27c883a8e5b) (w 0xc7430083fb0b51 0x1ee6047802c8e6b 0x128a3e5c2451a59 0x266a0bac2ef02ea))) (q (q (w 0x1d4a3eac6ad0236 0x1d5a3f7c7570c2a 0x1f1a3fcc7590c1e 0x16723fdc7c50c1e) (w 0x140c1e5847d1186 0x1e2c30a87869013 0x1f0430a87c4903f 0x6ae0d58792904b)) (q (w 0x20be3c686110f0d 0x211a41ac1f516c5 0x199446b446f88de 0x1a32332c00f0e0e) (w 0x1732082c7b7020a 0x24840c945cd80be 0x17362e68c009077 0x30940c9850b0c31)))) (q (q (q (w 0xe9468a86348c33 0x21b40f8836f17d6 0xdbe26786190326 0x186618a86cb02d9) (w 0x161a365c56b13fd 0x2ec42aa858b03ae 0x1d9c07087a883af 0x52e305814a8b0f)) (q (w 0x14ea1d2c1f10749 0xede30583bb076e 0x5121ddc68d1c05 0x38433741459226) (w 0xf8415585ae8d1b 0x1f7432187e88557 0x994387483d8f6e 0x14003808c907f))) (q (q (w 0x215e070816a90ab 0x1e9242cc3490f91 0xcec3e3485d8892 0x1b8a436c8d90ef2) (w 0x397c2a146598cb2 0x27a420e453b8a76 0x198423b45438b8a 0xf744e8839d0856)) (q (w 0x14ea1cec4b104ba 0x2ee43d245c58a86 0x1ae651686b88cc3 0x2ef440b8499194d) (w 0x125c62740398072 0x13243ef44998936 0x86c2f385fe90e7 0x223657f87e49107)))))))) (q (q (q (q (q (q (w 0xf2c42848918436 0x1f743db877d0f4a 0x11f418285ed0b62 0x220c5b48489093e) (w 0x20e43d445ed8132 0x220e462840c90a3 0x124a2f6c5ed1121 0x1f24450c329048a)) (q (w 0xa4400748a3808a 0x228c3c087770796 0x16c45b48489093e 0x228e022821b0bfe) (w 0x1e041e585170eb5 0x2da4244849f08fa 0x1f3228bc8a305da 0x11428b880904de))) (q (q (w 0x122444882450bda 0x1140f1451796d2 0x1d9c18f81150f9a 0x122410982450f76) (w 0x78e04c82ed16d2 0xd246bd88fb0f69 0x1b44366869f0e12 0x78c1e5811d062a)) (q (w 0x16c423e8213048a 0x11410d8b690bfe 0xf2c43741e38132 0x1de43c0831f0636) (w 0x127c23e821303c6 0x2da42ff85b10912 0xb9c3bc41e38436 0x4742fb83148bdb)))) (q (q (q (w 0x193c08345f788fa 0x9c4131879309ce 0x122412285f70f6a 0x2bfc2f683cb077e) (w 0x84c5b4849f0436 0x20430c410783c6 0x98c3a28793023a 0x11f4083804504e2)) (q (w 0x2bfc2f683cb077e 0x84c5b4849f0436 0xb9c3dd410783c6 0x224428b81e3020e) (w 0x122410d8aff0426 0xa2a083c7db16d2 0x130c1a581e3808a 0x41e12281070962))) (q (q (w 0x12240c88027179d 0x84e0838b690436 0x1f7210dc183112d 0x1584029428b895e) (w 0x14e2c580a5014e 0x228bc2c50225 0x127c305809d00a6 0x28a029c4b70936)) (q (w 0x474096877911fe 0x216204ec1d5022a 0x12dc02980a7048a 0x14e1e08695008a) (w 0x64c06b82df0205 0x86409a8003000e 0x14c04f80a503aa 0x126c24b849f0962))))) (q (q (q (q (w 0x2dc2029c4b5096e 0x1a7407b40a38d3a 0x9940c9851701b6 0x28c5d9879304d2) (w 0x12dc08e80010f92 0x9141458045096a 0x28e24f877d00a6 0x145c0aa80b70639)) (q (w 0x162c00040a58226 0x8fc0e78193042e 0x2de162860b0482 0x127c2578bb30209) (w 0x40c05b87928207 0x1e8c38987a0816f 0x65416b8cfd0eee 0x1bac02e4103808a))) (q (q (w 0x40c12087930f92 0x19243c886290d2a 0x2dc08980db0bd6 0x12dc258860b0fb6) (w 0x14c1458045096a 0x64a02ec0a3093e 0x16342b0842d03b6 0x182c1a489390b16)) (q (w 0x1f244078793008a 0x32440e140b7808a 0x8fc0f681f9014a 0x28c02e80b70482) (w 0x12dc24b84af0c16 0x17624f8053096a 0x17442a85cf01ad 0x125c25b84b500a6)))) (q (q (q (w 0x22842c64053893e 0x127c305877d0002 0x1edc0298387008a 0x2da02ec7c9112a) (w 0x64c66d8b6f15de 0xf401b80090076 0x28e029805d112a 0x10405b81310c3d)) (q (w 0x11e434a8349048a 0x240518b6f058e 0xf402e80450c16 0x14c44a80370076) (w 0x28e15f88b48083 0x214c6eb8def016d 0xec30582ed0cb6 0x225401e8193006e))) (q (q (w 0xbfa01bc05300ba 0x7cc01b82e71192 0x10400380a30326 0x17425a849f095e) (w 0x14c44a8387007a 0x234400040378f92 0xdc1778193096e 0x1fba01bc03705ea)) (q (w 0x397201dcb6511a2 0x41c065403d99c2 0x10604c8191069a 0x14e18a879d0da1) (w 0xdc04c875d08fa 0xf2c3f2405d8962 0x27425887db00ba 0x28e24f84b7069a)))))) (q (q (q (q (q (w 0x28c2d483c500b9 0xafc1a6849f013a 0xdf202ec4b7058e 0x1cd41e28697113a) (w 0x10b204ec7db0b52 0x45428d879904da 0x1ffc42887bb063a 0x1ea44008767013a)) (q (w 0xafc163805d0f02 0x1d743ed834d05e2 0x127c25b80370132 0x32a02ec4b1095e) (w 0x17404c819305ee 0x12dc25a80370082 0xa2c24f84aa8083 0x12c437e8041008a))) (q (q (w 0x17044c14037806e 0x1df419487c88083 0x70438f834680bb 0x139c317869f0652) (w 0x1e4c0f287e0813b 0x17404e85530626 0x1edc3be80010f92 0x11430584e70c5e)) (q (w 0xdc30184af007a 0x28e21b8462813b 0x23aa052c1e50dd1 0x2de01b80990436) (w 0x35e0ed858d0001 0x170405b81930c16 0x40e01b809d1656 0x64c08182790001)))) (q (q (q (w 0x170401b8b2b016e 0x254c02040b7813a 0xdc05b86008083 0x1f9441c87a4816f) (w 0x12c43ed877d0f6e 0x27605b809d0132 0x2de324862919ad 0x18b43d280990571)) (q (w 0x3dc2578e4e8207 0x12c43ed82bb0206 0x41604c80ca8207 0xdc595817d1a7e) (w 0x4c601b85da8227 0x20c43b189650fcd 0x4d648c8045023e 0xd0c287835b0d01))) (q (q (w 0x260c6ed843309a2 0x159436281350b82 0x1146ce82c90c16 0x27cc2ac8040826b) (w 0x17f40004041806e 0xdc59581930082 0x154c50086da8083 0x4d4020800102ab)) (q (w 0x2cac08981310326 0x1f6c081809d006e 0xa443f240418962 0x40c6ce8045087e) (w 0x10602084b10fb6 0x1040be84310c01 0x40c164809d006e 0x18042f484c48207))))) (w 0x40c020803702fa 0x205a020c7b7013a 0xdc0b18c5f00e2 0x1c604e804102ee)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966303),(5,1139531660124684353),(7,576524531696025650),(9,10847144907794660253719),(14,126455515504777),(19,133605495619799),(20,8966176092743833968815),(23,693273021171880193123770572810),(24,16040878255),(25,65288488220254285113467015),(26,6494015102006911402119),(27,16980369629),(28,596759036515835473191528243345),(29,9150454350406514384912),(30,119859250954267),(32,139103187714200),(33,136905372213377),(34,1572993),(40,1094477525533655194),(41,414381199000289302),(43,569508639837186475852587991087),(45,4722888963654446407730),(46,105563585749051),(47,1071985919098216587),(51,2089306092919755649107823954173966),(52,66528037314577),(54,128108541304966),(56,1139533313754890388),(57,1288079524898250777),(59,5030634335302997038112891980677264),(67,1697181528371671154694),(71,11678122127),(72,117659959230615),(74,157231907741707),(76,1581239),(78,139103187714204),(81,124528251822873570605277209),(82,4722848401019082498074),(84,133605562474679),(91,1292596318933803030),(96,9187568525932603293871),(99,1089987120515678387),(101,9150454355355659141272),(102,138555110080629),(105,9335146994218279608473),(106,54407565547911714012545164),(107,130856850423977),(122,8523395679932774555783),(123,19193348118),(126,133603213631627),(127,129207314825421),(128,8966135553199758074039),(130,1116998822540869784),(131,1139547609419358381),(132,1094477526070509718),(133,6494033124652764766344),(136,792728652710355089),(139,224852074258438),(140,11142698173774585741350),(143,3440768),(144,8120705072),(146,213858971246598),(148,38690238179429178918953002),(151,1094477526070435974),(158,67103352950441142543343768),(160,119859250954395),(161,73450766923757856256327884),(162,71939757254718454420955282),(165,8670987650769452753066),(169,21542158358),(170,9335147008513407549609),(171,8855473083357954695207),(173,5792971277609987088524),(179,16913399937),(180,157231907782670),(181,19193315342),(182,19193348110),(183,102815948431406),(184,8855301932278463569979),(185,9298249016216269037656),(186,106114348982425),(188,9335174030109896605879),(196,15772401710),(197,222104838832168),(204,1139543212648145069),(205,13208413748962376736809),(210,14462490573459618586630),(211,563013732679901244),(212,11142914389993918423082),(213,100616656707630),(214,170436516831282),(217,5111756551216299013700069774164103),(223,71939572589096243238879400),(225,102815881289882),(228,891425031574052344718489616454),(232,1099011914909302966),(235,8892402629447102603444),(239,1139547611097555148),(241,1572912),(244,7505090787060779112545626662371378),(247,4868253726446106077655088279683208),(251,117659959451662),(256,626472622208528154501192302766),(265,1139529467410391213),(266,579409137541858145247805128840),(282,8634076146574324023435),(283,73148646198845036336513074),(302,1094495670428688586),(304,33851841631294956146851856),(309,106114617417873),(311,8590467120),(320,1071962826737049773),(321,1558296054712582170),(331,16644055165),(332,8486322008206566809616),(341,1094498968694907027),(345,8929061901822569136274),(348,3506368),(350,1950161454934712345),(352,216198623187353617),(366,1094477526070321287),(369,1094506113641406611),(370,132506654728361),(371,1089973926376087722),(382,7583834159),(387,60487216347533177735584826015986638892),(389,91276150149420264703877134),(390,9335052421375286984909),(391,2176950012070290743302),(392,589330187723301519778324537516),(394,1558296054712647706),(396,9335106465670394241234),(401,139103120662685),(407,213858702778378),(408,1085496717779411117),(409,75264192533143952200892568),(411,175930249584693),(414,3173164278885084381190),(415,37478951172067865624117276),(416,175926223011888),(417,1540279456911376406),(424,576519582752784426),(430,6936839127603273488371326264623110),(433,8966135555948537143477),(435,1121528811319861420),(439,5030639291597622262496612872216744),(440,102815881314472),(442,100064148774938),(446,1540297598853333017),(447,8191349782456284315798),(452,9335097457919906816136),(453,122059280818321),(454,139103120334993),(456,32342123373971547909324806),(457,106113676992527),(458,16643530800),(460,75264524673637914204905686),(461,72846562281880571306672304),(462,8966176086696251818199),(466,601709892007997357694217724042),(467,1630361895557636173),(470,106114483167377),(471,12953264273),(475,1058470172212961421),(477,1288149352678916110),(478,1135039612953796777),(479,9335174000420800831661),(481,16980541549),(486,13873054991866326212673),(499,599233709365912283561411625098),(501,1139547609889145004),(504,921139219441970303187357696050),(505,139102919516364),(506,1139543212379840688),(507,10183021592041931055122),(508,599232500440088165882096926854),(509,121510397894811),(510,9187564043226314096814),(514,14899454105),(515,73148867591322213893497014),(517,1103480874954039442),(518,1540278906820018198),(521,3088512),(522,1540279456911474710),(523,8590114830),(524,30239925387278),(525,68727597850712),(526,9187577560622870315190),(528,1044953874295808135),(529,139103053750487),(530,8966135554849025515698),(531,139104932815063),(532,67103316034431699526033555),(534,1139543209426722990),(541,76473708774696121416466584),(542,138555110064257),(543,70372435574806),(544,1558314196654506013),(548,10200997911),(549,119311441690777),(552,8929287110394931273867),(554,1035952721415782575),(556,614089896531679038737856659608),(557,9335137998015014060236),(558,1139547611231699154),(559,19194306586),(560,8043645209530870759498),(562,70376865300568),(563,846816880043501910492797386774),(564,1099011914909606109),(567,121509659238538),(568,1085496717980573866),(569,12081045675),(570,67103500542408130997485714),(572,3383424),(573,1094495120403931271),(576,869293695404605585),(577,132506654875817),(582,139103053766856),(583,121510733349021),(584,9335174031209609765079),(585,70373106745392),(588,1139547610560651485),(593,106114953076896),(594,1085498366979604640),(595,122060287484049),(596,16980533461),(598,12766281925974237085811),(606,122060555944025),(607,1139532766012219537),(613,8195009592078595304595239553302568),(619,563016481593196636),(623,13208413754460270542886),(624,76473524266702093262626986),(625,819740904289173527),(626,128106460790951),(627,3539072),(628,175930249584699),(629,136904634458312),(630,11879317569),(632,16107184253),(634,119859250724886),(639,9335169527061636006060),(641,3408000),(644,1441214007528095791),(648,3408064),(649,4722884429266077171738),(650,11142342363015744405542),(651,7969808679346279465096),(652,9335151511013657239690),(657,3473536),(658,7342514559495806952394095774220328),(659,14905261979072161218600),(660,842273747645841542),(662,1468222412562161670),(663,17531121683048928624328710),(668,8117526775161846710412),(669,8781708649256550039720),(670,1062978719843836079),(672,8590147606),(673,1121529913650462901),(675,1139543212647940268),(679,33853944816841031007174696),(683,16711868576),(686,75264598474125007253766312),(690,3506304),(692,5111781311226268831380319266767016),(703,8043622682736641327242),(704,614090802155988457352766619792),(707,981884784526180375),(708,14429716633),(718,12765561280206010277917),(725,68723839295536),(726,73753441181594520896553131),(730,4722884455657577693222),(733,2176931999321182937105),(735,162181455118376),(738,75264598460616408066244776),(742,71939757254718454488228009),(744,1139547061408899245),(745,8929174493463661822102),(746,72544146395566073649102998),(749,139103187992749),(753,111834567592453645356679218),(757,1288131758479073302),(760,1914089222441812010),(761,1035947775559917768),(766,9335169526511544410281),(771,16980222125),(772,576524531696156754),(777,138554572636289),(779,1441218405574451217),(781,213856219643910),(782,13651153631026661179442),(784,213308745809960),(785,222652312666118),(786,224851335921670),(787,224853617901608),(788,3449143),(789,544999334170386520),(790,3514655),(792,136902150979729),(793,2269453),(794,9298276039463032750258),(796,14698422429),(798,3449113),(800,131945757810735),(801,562999985562935343),(802,136355549544495),(806,157233853972505),(807,3547423),(808,216057524879400),(809,72846562340434514563203248),(810,623991300118711864744724520982),(811,3187043),(812,2957639),(814,120960775856281),(815,76171182144862937689759914),(816,1540331134025130066),(817,3186987),(818,69290918202838283242896288751320490034),(820,8590467132),(821,4722830383870988599310),(823,211692274780913678),(825,3547439),(826,9335174029561080512725),(827,3186995),(828,17531416866987303042629638),(829,13356577748428912345130),(830,3383607),(831,157233317101585),(833,1117024664419311718),(835,3547447),(836,916146356987535491015058538524),(837,4611978784841981575194),(838,2029353540382831616014),(839,563016481593065532),(840,136904097628364),(841,37783396492986990186405910),(843,1288149352678916118),(844,1288061932712206361),(845,66528037625944),(847,3547457),(848,218258695880776),(849,28110587807869520008265734),(850,3318099),(851,222656742391880),(852,157236001693722),(853,73148646198845033249505318),(854,157234122432526),(855,157236001693710),(857,8707705472689860870283),(858,576487143736950822),(859,2454461274771610029127131088437254),(860,999917325514940561),(861,74962293218733705410248872),(862,235849203818510),(863,563013732679901276),(864,623994323392752828322057257112),(865,3449175),(866,3514711),(868,4722830383871055749134),(869,623994324130717185557264957612),(871,3514715),(873,62126769537071),(874,792719855811936392),(875,122060220399769),(876,4206317070396749398031),(878,9335047882586992033930),(879,3449191),(880,3416427),(882,1139543212648317098),(884,576493741612023834),(886,30239925411854),(887,3481963),(888,9335174031211019190449),(892,14899478621),(893,9335174029561348587688),(895,3481969),(896,4722884429816101527578),(897,307042983687456023622700843014),(898,113648177709828271225340010),(899,3416435),(900,3449203),(902,16711606296),(903,8892384588107202551974),(905,1441222253865295901),(907,216198623455821838),(908,132504104607790),(909,76473487368719694414119116),(912,9003105606939157643476),(914,9187573043827760636039),(915,792726453888360590),(916,30239120113686),(917,1117025214578360496),(918,1540340479806816278),(919,1288149352678817839),(920,9335169526511544615112),(921,316949224232528772159135596569),(922,9335151513211137122482),(923,70376865202264),(924,70373106638865),(925,36573880323514957748928556),(928,1080969473349263407),(933,16644964481),(938,70374851321870),(942,117659959230487),(946,216198623455789070),(949,133605830647955),(951,693308382694825778796159967242),(964,1121516718168629403),(967,819750799357165583),(970,8855473062466562695215),(971,1117024664687747178),(972,1117024663614005338),(973,3800277003555106373646),(975,102265051414550),(979,216198623455789073),(988,59848248285541806252294279),(993,136905372786864),(997,1071952929722081295),(1002,270248416054059022),(1014,136905372786861),(1015,1117024658647949328),(1016,8781492451183856763022),(1017,1080995317913796655),(1019,78623671533590),(1020,1135043455203942416),(1021,1135043458022514746),(1032,4722848400468722704410),(1039,1117024659453255708),(1041,1094477526070108243),(1042,1117024661466521658),(1043,9298023770806375309376),(1044,9150670557828278436040),(1045,4722884447410435317786),(1046,238052857880624),(1047,1135039057962737692),(1048,3449209),(1049,1094503917638443206),(1050,71032730835103356953141386),(1051,13872496542763753201752),(1053,1139531664017686696),(1054,1135026965347573807),(1055,8892384588107135426726),(1056,3481959),(1057,9150638968851158327395),(1058,100617260703894),(1059,121510666264714),(1060,133053457809578),(1061,74962256325246109491986630),(1062,1058448728514674830),(1063,11142297321521979711530),(1065,133603213631658),(1066,9866182799),(1067,157233853964302),(1069,16980517069),(1070,12215058455),(1071,75264635318068610969821394),(1072,1094496769873215703),(1073,11142315338119512449038),(1074,1094477525801844870),(1075,14832697501),(1076,138555110105300),(1077,8486484144393913065499),(1078,1135009371148263485),(1080,1062978716488294539),(1081,126451555590243),(1082,102266796662930),(1083,139104596893867),(1084,1139543762806857949),(1085,75264524673637914204881096),(1086,16040820896),(1087,1139547611231568050),(1088,9335137999664885547210),(1089,1562796904956870678),(1090,12953419929),(1091,122059280875673),(1092,9335174030110903435433),(1093,3416379),(1094,139104932954226),(1095,102814874558598),(1097,16175161566),(1098,16980353224),(1100,3481903),(1101,157783609884694),(1103,157785757507622),(1107,106114617548960),(1108,1040432131183337622),(1109,9335052420824927125704),(1113,1949911),(1114,981887535050621074),(1115,842267148361449518),(1119,1139547611231699122),(1120,1094504467595583658),(1121,3416411),(1122,2842967),(1124,1139547611231748312),(1128,132504104575136),(1133,8486340029205837258813),(1139,132507123916849),(1141,136351657074840),(1142,1441218405574500369),(1143,132507124498601),(1150,12549775403),(1151,12550840474),(1152,12081045676),(1154,136902151078056),(1155,32340684347767820887670790),(1157,11142315338119445266446),(1159,13208332681418425950255),(1161,1071985919098314891),(1163,11437499296285878313007),(1164,16980344949),(1168,139102986346675),(1176,138546586230899),(1179,1080959577744744497),(1180,1080943079768596527),(1182,14899912915),(1188,7084252354570109820987),(1190,8191327264458147061907),(1191,9150670558927857172680),(1192,14564384972),(1193,16711885004),(1196,136352328163480),(1200,9298280542513307254996),(1201,14832853192),(1202,13872528070710125060121),(1203,8634112159971199967296),(1208,8486466127797655748697),(1211,1139543212648243404),(1213,119311374540934),(1214,8966117539351138853014),(1215,133605831188693),(1216,16980541659),(1218,999917328870744214),(1219,819734300642893839),(1221,999919527894032538),(1222,157236001456153),(1225,122060556214417),(1228,1099011915513651410),(1230,1121518367436062870),(1238,14564294809),(1242,1099011914909311159),(1244,157783609982998),(1246,837765199746654355),(1247,14765260889),(1250,71939757254709658328088714),(1256,999917878962176135),(1257,132507124637865),(1258,14899970137),(1261,16711909591),(1262,116011027546259),(1263,130307027828941),(1265,15772475614),(1267,1121527164602957993),(1269,170430141227058),(1270,8966176093294126874824),(1271,8781695141208057888968),(1277,9298276039463033012434),(1278,8670969634171383144587),(1279,8781713157805590659276),(1283,12618117945200271351833),(1287,122060287942813),(1290,34456525915544701768908806),(1291,132504104632497),(1292,235851082842137),(1296,133605831123122),(1297,16175128798),(1301,122060555919505),(1306,1288079527045734425),(1307,9298280541963685781725),(1308,133603213631642),(1309,136903896260813),(1311,1121529914053157077),(1314,16711688364),(1319,76171292834334579537576138),(1321,1071959527463968938),(1322,14765719767),(1323,37783396483989687744757812),(1324,1666430276203339874),(1328,1441220608355999797),(1329,12550619187),(1330,12549775387),(1334,37480832969660159670714408),(1335,8966180598543021744346),(1336,73148203422957272563351750),(1337,132504104468625),(1340,76171477315286115515269330),(1341,1121529913046163637),(1342,1094504467595583690),(1345,15906463915),(1346,7121240444704224657556),(1348,8523395679382683443335),(1353,1071983720075436198),(1357,1139543212648243401),(1365,1089988771796639931),(1366,8633918497494803005611),(1369,14765711520),(1371,73148535482366097423524041),(1372,14497276064),(1373,1135039612953878729),(1375,139104395952333),(1378,74962367014719950362837190),(1379,71939646596776408078729384),(1380,1139544862318362829),(1381,132506923630797),(1384,9298280542513307295960),(1385,9298280542513911234761),(1389,139103993299117),(1390,139104932823221),(1392,1089973926376145066),(1393,73148830697834615089316020),(1397,102816619602074),(1401,136903627743435),(1405,1067475172176052429),(1407,139104933011692),(1412,139104597401773),(1413,1085496717779247249),(1416,1121529913046376658),(1421,76473708765688922161709228),(1422,12618090910408166268950),(1425,139104932831449),(1426,139104932839584),(1430,139104530301109),(1432,1139544862251368625),(1437,102816082509963),(1438,118210788794518),(1439,1058448728716075162),(1441,1094503917571096746),(1445,1747432393037717551),(1446,1139547611030438069),(1447,1441222253865295925),(1448,1819489987075645487),(1449,133605831155925),(1450,1004399485672153223),(1451,129205167055002),(1452,1094503917571219669),(1456,133603213615274),(1457,8670987650769452613770),(1458,106114483224721),(1459,133603213394067),(1463,12550750355),(1464,157236269916174),(1467,1103514961828012178),(1468,1085498367852011693),(1469,8966135548799832473746),(1470,8486502191235264069775),(1471,8486502191235264069766),(1473,1094498968963571890),(1474,1094498968963571893),(1475,6125438744705404038538038238920710),(1476,73450582456316567458594962),(1477,71939609680754869359984774),(1480,31131758528153741401669642),(1482,8855274904080005603375),(1486,1396179110363324454),(1488,1071983720074961031),(1493,13651113095330943262770),(1496,1071985919098724522),(1497,9664061455),(1501,175929444278319),(1504,1080966175620202523),(1505,55012618834602977764950150),(1506,995407130629849244),(1511,1139547061408858292),(1514,132506990272685),(1516,1085464278964977830),(1518,136352328212647),(1519,73451025250240728497700998),(1520,8966189605742276296870),(1521,1071985366658310313),(1522,995415378779332754),(1524,139104395583661),(1526,102816082665626),(1527,12550840490),(1528,6715407572583371096198),(1530,75264598406566064974086294),(1533,73450730043779953600913542),(1534,8634076146023963771018),(1535,968374537145409671),(1536,8670987648018593210506),(1538,139104932995265),(1539,1089973926375932050),(1543,16175194339),(1544,8486321992267675230262),(1546,1139544862251368620),(1547,76473561182699992212930731),(1548,1071953480082858126),(1549,1135028616763613340),(1550,73146875099735434166681735),(1552,122609775304850),(1554,1085496717980590253),(1555,1067475718978773158),(1559,122060287778961),(1561,139104396075228),(1562,1121528814205739184),(1563,1053963273782313164),(1566,1121528814339752105),(1568,1117024664621359272),(1570,13355929156955920621615),(1571,1094503917571219657),(1572,8043744303020015943879),(1573,8781690634857973473459),(1574,136905372786737),(1578,9150404799260976144438),(1580,8597218688323234226386),(1581,1071953480082833547),(1582,15772401839),(1584,122059482202265),(1585,1071984816164249742),(1586,15503966383),(1587,1085473625149341856),(1588,106114953126033),(1589,14698152093),(1592,121510733488343),(1593,16175055023),(1595,13208386729564038815782),(1599,132506990280879),(1600,74962256325246109491724454),(1604,74962293218707315789004952),(1609,16174997679),(1610,120960977551514),(1613,1053945129088696492),(1614,16980476123),(1615,139104396075184),(1616,9298276039463032807607),(1619,8892402616801242251433),(1622,842273747646120104),(1626,12618090910408166268953),(1627,9150548930945954291766),(1629,13872528070710125273191),(1630,129205167063215),(1632,1099011914909573335),(1633,1094495120471548039),(1635,626472622134709651906497962136),(1639,76473708765688922161709233),(1643,1396179110363324438),(1644,16711606444),(1645,102816082665619),(1647,126456051392551),(1651,3039519),(1652,8633913996085943459883),(1656,9150620988537844391975),(1658,1094495120403939478),(1660,139103120851101),(1662,170430141227046),(1664,1139544311555645621),(1666,138554573168781),(1667,118207768879242),(1670,222654258888719),(1671,1080969475564880044),(1673,109412398870107956040917039),(1675,12953444497),(1677,16711516313),(1682,136904097497248),(1683,132503232192687),(1684,8966135553199758000274),(1688,132504104591520),(1689,136904097136797),(1690,132504104468526),(1692,139103120367769),(1693,120960977617050),(1695,139104933011676),(1697,16980345013),(1698,1693419988130340967),(1699,891425031574052344718489354278),(1700,1085498366912831664),(1701,950361788171845811),(1702,1918673077040220094479),(1705,1071985917487882413),(1706,16980476085),(1709,1139544311555612853),(1711,139104396075057),(1712,492749472607348385689250130003689879191592),(1713,1139547611097522349),(1714,1010267275345448851108805279782),(1715,7261399777570449922909246547361830),(1717,2398310943704054120463),(1720,9150688575524450304180),(1722,16980476061),(1723,122060555886737),(1726,842269347921674374),(1727,102816216883354),(1728,842272098110210202),(1731,130304678666394),(1732,1071953479478657070),(1737,9187573052623585460403),(1743,1085496717980688557),(1744,76473745663672971553325268),(1746,9335174031209408135340),(1747,1080943082922696719),(1749,1950129011758063633),(1750,12282331289),(1755,132506990665904),(1761,238050106335270),(1762,767542471430880570391409246218),(1763,119857237680263),(1765,134702188298408),(1767,119859250946183),(1770,1116998272919437489),(1774,1139547611097522381),(1775,11437823592292419944470),(1776,74962367014719950362878150),(1777,98967926169768),(1778,108203104088588605979025455),(1780,128650578813027),(1788,931005871798895159291025457210),(1789,1139544862251368629),(1792,777502516148493539412450148399),(1795,8855491099955487432747),(1796,131951059410991),(1800,1139544312495554741),(1801,1139543212648046761),(1806,1288131758479573079),(1809,73148720008353628869181578),(1812,138554573144173),(1816,9298276039463033053394),(1824,9298212957725321977899),(1831,14631256091),(1839,130304208887976),(1843,1139543762806513837),(1844,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573743 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4081c10f0989 0x2740208177031a 0x40c0b1410f806e 0x180c0878193043a) (w 0xdc04e804102ee 0x64406880708207 0x106081809d0082 0xfaa038cc630f25)) (q (w 0xc0204ec03715ba 0x9b442a82c71832 0x182c64d88b51a2e 0x20ea081c099095e) (w 0x43e01b860b13a6 0x264081826b00ed 0x10408788851936 0x180404e8001157e))) (q (q (w 0x3bc3fb4077806e 0x73c3ed87a50482 0xb1c0c9826905d2 0x1aa43d241038c16) (w 0x326c08a8102821f 0xdc3008041063a 0x12c40008077008a 0x1f7402d87e48083)) (q (w 0x104142805b8fb6 0x11401b86010b62 0x10625884af00ee 0x1fac40089650ecd) (w 0x281c3b14103808a 0x40c3ed87e50fce 0x159438a86c50082 0x16c403b804508f2)))) (q (q (q (w 0x27425780370c02 0xdc0008c330962 0x157c13c8ca68083 0x171c301860b0002) (w 0x10430085c90326 0x167c0a54077806e 0x9141ca41138636 0x42af8ca70263)) (q (w 0x64c3e485c70c06 0x182c01b86010b92 0x176c04e804100ee 0x181c3488037806e) (w 0x18040c880371ae2 0x7d42288e228083 0x10424486070ab6 0x254c08386b280ef))) (q (q (w 0xc7c09f860700aa 0x18342bc8cdb03da 0x127c0c88037179e 0x15603b80410912) (w 0x15043ed80db06fd 0x4543ee87e51056 0x85c5b7831f07d2 0x264022803700aa)) (q (w 0x122424b847d0c0e 0x254455b40558082 0xa142d8805a80ef 0x45418f831d10ee) (w 0x225403b87db1056 0x181c01b87dd0fca 0x3a02dc48908fa 0x1de1e5882b14ca))))) (q (q (q (q (w 0x264022805b00a9 0x30d444a40558082 0x17442b08953020e 0x106303804100aa) (w 0x85c301849f0db9 0x214c07e8a3905c6 0x10601b80410c1a 0x167202acc410985)) (q (w 0x16e1e58b1d118a 0x27600284b117f5 0x10fa07ec59115a5 0x1ef2083c54114ca) (w 0x1eb209ac7bf0992 0x794427414b9822 0x70601b84ba82c7 0x2f820f9c6e70a09))) (q (q (w 0x199c0f5421b8ae6 0xa2e4328b3e84d7 0xd6215dc38b12c5 0x852162cb59188e) (w 0x199428142159cd2 0xb6c0ed8cac85af 0xb8e49b826e85bf 0x20744008cb50ee1)) (q (w 0x1b1420a42ff8fea 0xd1e0028c1c8627 0x6d40f6826517b1 0xe2e01b838c86ff) (w 0x2742045c08b0f25 0xadc265438d9c62 0x177c65d850114ae 0x1a9c2a685b30c2a)))) (q (q (q (w 0x1a3c26b87090a96 0x16cc35f8615023e 0x16cc30a85e0872b 0xf063c586150826) (w 0x36ac436853d0ee9 0x6040c1873f0ef6 0x182425884c70986 0x10e41f6877f0eb6)) (q (w 0x15141bd8395086a 0x139c34784d70e2a 0x1e141e0843308f2 0x16cc2f786150d7e) (w 0x1a43bd437b8f16 0x1be40c081830e7e 0x1e2c1bd857b0002 0x10dc52a877e80d3))) (q (q (w 0x10cc1bd847d0eb6 0x1a63c580690836 0x794431884f0db1 0x343433584cc86f7) (w 0x944310818b0cae 0x794689837b0496 0x9464ee88b48497 0x2aca1bdc0370985)) (q (w 0x13021bdc37b0846 0xdc5924395806e 0xfae14e8d288783 0x5ac07b807f0249) (w 0x104e0bd86b880ff 0xc3a218c49f0729 0x197c65e430f969e 0xc7a21ac1fb0aea)))))) (q (q (q (q (q (w 0x95c3d3417582ea 0x11464498c9a8873 0x9ba160c0e10581 0x2a0c3014463849a) (w 0x150418482cc8957 0xc26273868701c2 0x183225ac0370645 0x10417344b7806e)) (q (w 0xafc45444c783da 0x14060c18c608997 0x1f22282c4370015 0x15cc5ef450f8132) (w 0xa341e4859a8a37 0x1bcc37a861b0d42 0x72c2be855114da 0xde402580110422))) (q (q (w 0x19cc63b822f0d6a 0x1c1c291884109ce 0x13241a883a90a06 0xa3604c843a8023) (w 0x1e4a1e4c5b3034d 0x1224013453d8ae2 0x153625884bb0a97 0x126669f84991191)) (q (w 0x2b744ef8ae3080d 0x154604c86031a7e 0x36940e88b0909a1 0xbc404c84990b82) (w 0x86e10d87e48af3 0x92a094c1e50251 0x1bbc1488287051e 0x139c29181290ce6)))) (q (q (q (w 0x92e5c187e48253 0x22cc39a82c71911 0xc5c1408a450132 0xd4c22c428794a6) (w 0x68c1c844598ace 0x41c3cc86830506 0xd0c2068cb70e52 0xe2444a835b06e6)) (q (w 0x11643018c9d08fa 0x331c01b8c650e0a 0x7642e385b114a6 0xa1c60a82c70602) (w 0xa0452287db197a 0x1b0c41886471186 0x4541a681690c92 0x22cc04c875d00f6))) (q (q (w 0x41c0fb831c820f 0x41e459809900f6 0xc5c0c985c90e69 0x9020b4c1c3039e) (w 0x294c4598169020e 0x7dc18d41078502 0xdaa0b4c07b0472 0x180c016856706a6)) (q (w 0xc5c3b584250012 0x185465d89708347 0x1c541a187e70fc6 0x27ac342867d0d8a) (w 0x2643ae87db0f4a 0xa14432802d06b6 0x26404881a3063a 0x30542e085b1110a))))) (q (q (q (q (w 0x34040c981d9039e 0x73c0b4823b03f2 0x34042b88cbd0326 0xb604c85770062) (w 0x5a669f83fb08b9 0x5a40d1c18311d5 0xc401681ed063e 0x41a016c34d0132)) (q (w 0xb60168281110a 0x64c5b085c9182d 0xb4136826704c6 0x1f6c21b87e6805b) (w 0x5a63a58540820f 0x13fc0e7c03718e5 0x264060884903f6 0x7b417341f7805a))) (q (q (w 0xb604c802d03ee 0x7de3fe84390e99 0xe241ad88830629 0x11f408a8dc7007e) (w 0x1b1439642818912 0x166401f870b0712 0xc746038285000a 0x1d740fb83cb0502)) (q (w 0x5f40c284890f26 0x180c5e785e705f2 0x21dc10b84a30b62 0x1f9473382e703ba) (w 0x64401680990fb6 0x1704475403f831a 0x5a20fbc09910ee 0x13420b4c75d0b82)))) (q (q (q (w 0x5a421d845d0932 0xf9408a80990972 0x7dc18f8b6f0952 0xefc0654169807e) (w 0xa060c88099069a 0xa1e04c8d3f11d5 0x5a601f828102d2 0x5440b48bc509c1)) (q (w 0xc6c14082870912 0xfe01f81f7063e 0x54630380370a01 0x54401f8c0511d5) (w 0x546522803f8132 0x10620b4c0990b01 0x1d3a0fbc76511fa 0x1d5c3f782990e66))) (q (q (w 0xa1e6d380810e7a 0x18a467e41f783ee 0x5ac3ca8649033e 0x7de04c828703ee) (w 0x17742c185b10785 0x192432588310dfe 0x5ac27c861504ae 0x1ec43a187af0f56)) (q (w 0x1d740fb8c550f1e 0x54401687db0f26 0x2643d241f78132 0x7743148dde850f) (w 0x67c0b5866f0c92 0xa1422842e79766 0x1d3c3b480810dda 0xdc01f828705ce))))))) (q (q (q (q (q (q (w 0x1d74016879303ee 0x14c430641f78132 0xb1c6aa8bef182a 0x7dc0c28a730196) (w 0x54401f8099006e 0x1db407287ae83ef 0x1d7420c828685cf 0x61404c87931766)) (q (w 0x326a18ac285005a 0xdc016803f13c6 0x30ba18ac31503ee 0x371c0de84ef12f6) (w 0x39a429a816903ee 0x2fbc47f80610a32 0x2604300849f1aaa 0x75401b8055058e))) (q (q (w 0x264065842d069a 0x22140a8802d062a 0x152c69f403f807e 0x26401f8b4d15c2) (w 0x1860f287b680ab 0x111c10941518fc2 0x7540c9828102d3 0xc6c1a688490542)) (q (w 0x11404c8151007e 0x9e41b8415183ba 0x254455983b90e56 0x1114221843d11a2) (w 0x6f60a881dd008a 0x23445f783bd0325 0x1120fbc045087a 0x1b0c1ae4213942e)))) (q (q (q (w 0x19c116835f0cda 0x2034040819f01ca 0x2643d987db0eb2 0x28dc0b34067808a) (w 0xa060ee815103ee 0xbc167867d0c75 0x1d4c1738157105e 0x11404c87af0eda)) (q (w 0x79c1d1849d0426 0x115c3ed84330fc2 0x7740a881bd03ee 0x10041ac804518d2) (w 0x7740a881f708a6 0x254c1d18066805f 0x64c3b9880316ca 0x79c140802f0c22))) (q (q (w 0xbdc22b84330fc2 0x5440de81f7008a 0x114c4b1824503ba 0xd340ee815103ee) (w 0x1140fb82f1008a 0x1632017c15103ba 0x64c13c81db10fa 0x19e022843d11a2)) (q (w 0x13020decc670089 0x19c17b81bd0002 0x544022802f17de 0xa5c3f4402f83ba) (w 0x163430584c280cf 0x6f6022827903b6 0x6f402288d106e1 0x1f6a0dec02f03ba))))) (q (q (q (q (w 0x18443a941f79572 0xa2448342138eb2 0x65c0ce82798526 0x1eba0cbc2cf059a) (w 0x11404c87b30c22 0xb3450c86848503 0x7dc3b980e5052f 0x11421e82f90502)) (q (w 0x1db41738296862b 0x45414283150c22 0xa0418f82f90636 0xbc0de843d03ee) (w 0x5440ee80450132 0x112017c7e100c2 0xbc4022406180aa 0x203412b879a82a3))) (q (q (w 0x6f627880811036 0x1860ee806102cd 0x2643d786150f61 0x1843a541f7808a) (w 0x10cc3b7895280c3 0x18a40cb87e50af2 0x2040b586490c7a 0x1de43a28e4101c2)) (q (w 0x5f40c286110ebe 0x33a470388250306 0x794022809900c2 0x18601787e103ce) (w 0xb3c0cf8a230f79 0xdc0b586490c52 0x10c3a287fb0102 0x1f840f28045030a)))) (q (q (q (w 0x1dc20cbc061005e 0x60c14bc7730c1e 0x60c3b142e7808a 0x4544dc80f6862b) (w 0x65c18d831f050a 0x2544430419783ba 0x21242c7855f07e6 0xd2c5f7830103b6)) (q (w 0x183c3d9803f006e 0x2640c180430f62 0x11404c87a1008a 0xc5607083148687) (w 0xbc0308343032e 0x1140ee87e103ca 0x11415f8a16805f 0x1ecc30787b080c3))) (q (q (w 0x1fe43d380e1032f 0x11404c804305ce 0x18a422482cc8687 0xd2e040822b0cda) (w 0xa1430982710426 0xbc17c8281048a 0x9c6030843d008a 0x26437882f1055d)) (q (w 0x16ec3f742af808a 0x1140be8185103e 0xec2dd881e86bb 0x30c05c8193150a) (w 0xd7443a82bf03aa 0x11404c82af104a 0x9c40308245005e 0x32c0b488848077)))))) (q (q (q (q (q (w 0x2e6022803f0132 0x61422487a70fdd 0x1140fb80b90306 0x31c09e40b9848a) (w 0x1bc417c84450187 0xfc59882c30172 0xbc02280990076 0xee138803700c2)) (q (w 0x12e472f80550af1 0x15617b8d3f15fe 0x20412b86ed0ed9 0x1bb43d240618696) (w 0x60c0c28bb30ec6 0xa140228099069a 0x1bb40cb403b8076 0x2643fc82e70102))) (q (q (w 0x84a05cc045030a 0x2e4021828100c2 0x1860228183030a 0x2e60228099032d) (w 0x1a32065c4891a75 0x2e43fc819f0102 0x202a0b4c04305ce 0x1f520cbc80d0c1e)) (q (w 0x5a40cb42718102 0x120c1a681850086 0x2052140c02f008a 0x3804148860f0a4a) (w 0x326c05c802f0ff6 0x92401d82210a8a 0x191c370888b049e 0x20405c80e102d6)))) (q (q (q (w 0x65c15a856f0b16 0x1fe40b4830100c2 0x10c173834311d6 0xd340c1817d030a) (w 0xa0401780450132 0x5a6070875e80c3 0x114030827306cd 0x65e143804480c3)) (q (w 0x19a124c5af0fc9 0xfd466f406180c2 0x3843b2866f048a 0x2643d28c2f1766) (w 0x126c02285010ec6 0x17ec2d3424f806e 0x9ce6a4858f181e 0x91413e85bb0e91))) (q (q (w 0x1edc02d87e504e6 0xe143ed803f01ca 0x1d8c12784330846 0x14043d287dd0efa) (w 0xbc0228099112a 0x126c23e80370076 0x16e030849f0912 0x3843378a2319bd)) (q (w 0x60c0c287631766 0xbc04c87a5072a 0x18402d8037008a 0x186459803e80b7) (w 0x60c180424f808a 0x9ce0228099069a 0x3114295838f14d9 0x67c0ce84cd0c46))))) (q (q (q (q (w 0x8bc32b80b7051e 0x62c31080e10dda 0x192c3b686e11132 0x83c19682570c8e) (w 0x1fbc13885bb0d5a 0x20941918185103e 0xbd464d81f70f2e 0x8840c681c505ee)) (q (w 0x182c02d803b005e 0x9c6022834d0bde 0xc7445a82511299 0x17a4128c60b007e) (w 0x85c43b88eb193a 0xc8c04c831b1936 0x1c5a140c60b008a 0x16c017803d1c12))) (q (q (w 0xa1e2f484ba807b 0x12244c082c704e6 0xc8c01e428f8c16 0xa0414781850c16) (w 0xec022834d0306 0xc6a01ec22104e2 0x215c3ad4271955a 0x26440f877705f2)) (q (w 0xbe40b44281808a 0x11404c88250f42 0x8ac35e867082d3 0x5ac0b4802f048a) (w 0x19c4316805b0502 0x9c401782450456 0xc8c110803b007a 0x16c0b3860b008a)))) (q (q (q (w 0xa6412b8156805f 0x1d2a01dc22f0456 0xbdc022403d80b6 0x16c37d4157807a) (w 0x16c0b38157007a 0x1145b28bb2807b 0xbc01e80450726 0x2c8c2bc402f896e)) (q (w 0xbc0b3403d9a7e 0xf040b3402f80b6 0xbc198890480b7 0x16c449804505ee) (w 0x339c34c405b805e 0x278c01741578b2e 0x84c07081bc82d3 0x94401380c2837b))) (q (q (w 0x22cc0a885510912 0x5f404c803f088a 0x30e02d8043008a 0x11404c8b9500ad) (w 0xa445d986ec80af 0x1d8c0de80c300ae 0x1140c2804302d2 0x30c01e87e500b6)) (q (w 0x10c3b18169037a 0x65c022805b030a 0xf602d80430002 0xf402bc03700cd) (w 0x9f416087f880b7 0x1141a68245087a 0x30e01e80b9052e 0x204070889b02d5)))))))) (q (q (q (q (q (q (q (w 0x30c0c287f902a3 0xf402280b9052e 0x30e30a876c8173 0x154c6198b2d10f1) (w 0xc4a05cc0b9005e 0xf43a54169878a 0x16c4f140b98172 0x29bc3f24197805e)) (q (w 0x16c449802e837b 0x67c4f186828427 0xbc02d80b903ee 0xf4180803d0426) (w 0x224a05cc0450132 0xf4017843d00b6 0x30e061877080b7 0x2e40c781050089))) (q (q (w 0x5443f74105807a 0x1a0c0cf8105030a 0x65c01e804503ee 0x2e402d8e130186) (w 0xf60178045007a 0xbc02dc03713c5 0x41628080448173 0x41205cc0b900cd)) (q (w 0x60c443851d1596 0x1d2c17a80b9005e 0xbe402b8045007a 0x1f92017c045007a) (w 0x15c43a5403d90fe 0xbc3c9824f00af 0xbc02b87928173 0x9cc62e8be280af)))) (q (q (q (w 0x2e40178793006e 0x1e4a02bcd4300ae 0x2cb2082c02f039e 0x220a8c2c70b5a) (w 0x3640ed80c90842 0x24444a815104e6 0x316c11e88b3040a 0x12e404c88eb0482)) (q (w 0x11f402983c5092e 0xa1408e8729032a 0x209414887e50282 0x1cc3248629059a) (w 0x207c02b84890f32 0x60c06180e102fa 0x1140178793069a 0x16ba048c10503ee))) (q (q (w 0xa443f280910062 0x11f402983c5104a 0x18a41668285023a 0x12243cc80730c92) (w 0x3840be881f00ae 0x1e4c1a681830186 0x4140fb8045005e 0xb412888b280a7)) (q (w 0x18a4166828500a6 0x1e6407080730c92 0x4140fb80c3103e 0x5f402b84b90912) (w 0xbc3c9834d0306 0x13240ab402d808a 0x207c2d887e50522 0xc8c59887971c22))))) (q (q (q (q (w 0xdc2bb85750d06 0x64c17780c303ee 0x2e4412826304ce 0xbc3c9802d04da) (w 0xb601b860d008a 0xbdc0c98c051699 0xbc3c9802d04c6 0x301402a4053808a)) (q (w 0x156022802d05e2 0x11242f580b70f6d 0x15406087e505f2 0xd340be802d0132) (w 0x114017879300a6 0x14e02280990f4a 0x1eec3b380b70d31 0x2643d487810b0e))) (q (q (w 0xa1c4c04057808a 0x3043f280570912 0x14c04c88a700aa 0x1e4c191802d05f2) (w 0x64c01b8045005e 0xb46028b4d05ee 0x29140164053808a 0xecc03a402d808a)) (q (w 0x14fc30181590136 0x156c11f821f10e2 0xb4453826303e2 0xbc3c980530aea) (w 0x18d43f2402d808a 0x156016806680a7 0x112016c02d02cd 0xbe01787931a62)))) (q (q (q (w 0xba022c1d10fc9 0xb601680550086 0x105a017c09d0fc9 0x1560778043805a) (w 0x1f043e981710925 0x1fb42ae4057805a 0x33c319806a80cf 0xf1c1088047012e)) (q (w 0x53c0a685f9066e 0xcec23f84410926 0x11e4391863f0d2a 0x28d45b885031186) (w 0x150407485650c5a 0xa0a023c02d023a 0x18fc461814f0756 0xcec23c8503008e))) (q (q (w 0x1df4016847f023a 0x12c43ed87e90fba 0x11e25780370f92 0x212c4ff85851785) (w 0xd541ab81fd00be 0xb0c15187210012 0x6bc267860b06de 0x17e258851b09ca)) (q (w 0x133c3058de10d95 0x367c285819280d7 0x1ce26784b106c6 0x1d625781f50225) (w 0x1c741be882312c9 0x1f9415382bd0d8e 0x24601680e30d26 0x25e53c85cb1331)))))) (q (q (q (q (q (w 0x150a04dc8c10fc9 0xf743f2409d899e 0x2e614e87e4816f 0x1f92060c2a10fc9) (w 0x16943f240c38546 0x33e2d487e48193 0x1f9206cc4cf0fc9 0x164426a410590ca)) (q (w 0x4762d187e48227 0xac20a0c02d0691 0x16441f4414d8b22 0x55e2e087e482a3) (w 0x177a0acc02d0bb9 0xf4c3f24167805a 0x73e1eb87e4832f 0x1f920e8c3db0fc9))) (q (q (w 0xf843f241db87c6 0x7de2d087e483e3 0x1f92102c02d0be9 0x170c3f24213854e) (w 0x8ae15487e4843f 0x134a11ec02d0689 0x16444b0423f8b22 0x95e4fd87e4849f)) (q (w 0x1f92131c02d087d 0x12a43f241098212 0x9b653c87e484cf 0x1f92138c59114e1) (w 0x20cc3f24273947e 0xa06016847884fb 0x1f92141c02d08c9 0xb427340d381a6)))) (q (q (q (w 0x47e016811e850f 0x1592147c02d0a05 0xb42914297805a 0xa864bf87e4853b) (w 0x1502151ca210fc9 0x29f43f242a7805a 0xabe24887e48553 0x1f92158c7210fc9)) (q (w 0x2d4c3f242bd958a 0xb9e5c487e48583 0xaca180cb850fc9 0x10743f242b38b22) (w 0xcb652787e48647 0x2b42198ca7b0fc9 0x2fd43f243378b22 0xd0e01685b48677))) (q (q (w 0x18221a2cb670fc9 0x22fc3f24349805a 0xd364f687e48697 0x1f921aeccc30fc9) (w 0x16442e8435f9982 0xdae4da87e486cf 0x2f3a1b7c8530fc9 0x164458d43738b22)) (q (w 0xe262c88cce870b 0x1f921c7cb7b0fc9 0xb4249439199ea 0xe5669f87e48727) (w 0x1f921d1cd5b0fc9 0x2d0c3f243ab9a52 0xefe01686b4877b 0x1ba21e0c02d0d91))))) (q (q (q (q (w 0x164457043c3805a 0xf4e0168df8878f 0x5ca1ebc02d0e01 0x164473341738b22) (w 0xf76016873687b7 0x1aaa1f0c02d0f3d 0x164410043e38b22 0xfa62c885d28403)) (q (w 0x1f921f9c59107f1 0x1dac3f243f59942 0x9e01387e487f3 0x1f921fdc02d0cd5) (w 0x4bc3f2425d84ba 0x14602887e4825f 0x13d20a1c1430fc9 0x364c3f24401805a))) (q (q (w 0x3362c880cc881b 0x20b220bc5911555 0xb44154419805a 0xf9e2c883e6883b) (w 0x9ba210c5910e35 0x36843f2426f805a 0x109622e87e48847 0x2dda216c8c90fc9)) (q (w 0xb438944398b22 0xd8e1b187e48877 0x144a014c0290fc9 0xb43aa443d805a) (w 0xd460168350887f 0x101a221ca390fc9 0x2a43f244078b22 0x7a62c881e88153)))) (q (q (q (w 0x178a228c4690fc9 0x164411b44598b22 0x117639287e4846f 0x1f92007c02d001d) (w 0x2c443f242dd85ba 0xe961d287e488cb 0x1f921bac02d06e9 0x5543f2439d873a)) (q (w 0x11a6016866882ab 0x1f9223cc02d1021 0xb403b42ab8556 0x11fe2e287e480ef) (w 0x118a241c02d09d9 0xb439c4463805a 0xfae1f587e48923 0x1f92052c02d0149))) (q (q (w 0xb417142c5858a 0x164401682d685c7 0xbfe2c882fe85af 0x1f921a3c591068d) (w 0xa2c3f2447b88f6 0x124e4be87e48517 0xc3a24bc02d1b55 0x1644063430f805a)) (q (w 0xe361c687e4818f 0xc22080c1010fc9 0x16442634309805a 0x4601680108937) (w 0x1f9224ec54d0fc9 0xb409444998932 0x4a62c884fe805b 0x1f92033c0670fc9))))))) (q (q (q (q (q (q (w 0x1ac3f2405f80be 0x1ce03987e480d7 0x1f9203ac0750fc9 0x2743f24097812e) (w 0xaee15d8d76813b 0x5420b8c1710f81 0xd146be44a3927a 0x12a61488262868b)) (q (w 0x12de14e84c90be1 0x12e63df83430f79 0x8da260c4f918ed 0x1e8a263c7a30522) (w 0x13363e787d11bca 0x2c74267c6c3023d 0x135614280ce89a7 0x972270c32b08d1))) (q (q (w 0xdc69c44e5872e 0x13b621a8ac689cf 0xa72277c4910e85 0x158464e44f19082) (w 0x13fe2b08d7489eb 0x68a280c3cb001d 0x68e16488d1180a 0x359a1ebc32907ad)) (q (w 0x142e0cf8503849a 0x6342b881ed037d 0x6fc2858792837f 0xb242bd826f0906) (w 0xa2408f86df040e 0x1edc2ff85b10b2e 0x7b608f87090ac2 0x7b20ccc19908b5)))) (q (q (q (w 0x8fc0cc85d91bd2 0x1f7c0d187c909ea 0xf5c3e741ed86ce 0x10ea103c86b0f06) (w 0x7b41ebc2870d3e 0x17fc2d884c688b7 0x48c21e81dd0dca 0x1584164845b0f9a)) (q (w 0x7b411f84f50346 0x16c40cc86888247 0x81c09185610bfe 0x7b4148811f0e12) (w 0x13d40d184ff047e 0x48c6b183668247 0x163c24187c88247 0x20c43f3816709ee))) (q (q (w 0x22342ff85b1023e 0x48e0d181230ac2 0x4e16680130595 0x922085c2750215) (w 0x2fc1c840bb8176 0x2fe173824b07f2 0x13520ccc0db054d 0x222419941a38b62)) (q (w 0x21ec1cc80fc83db 0x21b44a487d8840f 0xb9e219815884eb 0x10a07dc0fb068d) (w 0xbf43da43338102 0x21b43da43478f82 0x11ac5f2427584ea 0x162c2aa856886cf))))) (q (q (q (q (w 0x75a1ccc58b0ac6 0x23bc2b441d78ada 0x10541e2803c887b 0xa5c13186c5050a) (w 0x357c0a0403d81ca 0x116e01389da882b 0x12bc2448a9b0975 0x120e134824088d7)) (q (w 0xb843e187ed1201 0x5043e5816a85c3 0xab2263c69f0c9e 0x1d61618dcb00ea) (w 0xaf41cf80731389 0x1d4158835506ae 0x15cc30684b10756 0x6ec13e81d301b2))) (q (q (w 0xc002821b0372 0x12ec03a83aa8373 0x17941ac8af30766 0xc8c286847f043e) (w 0x74c06c85730372 0x86c0dd800504fa 0x3646328b8a80eb 0x12c40dcc0750ae6)) (q (w 0xeac206805e855b 0x1aa02fc0d9071e 0x30c04e82a30ca6 0xe945b181930462) (w 0xdc014805f000e 0x15cc5c582ad0372 0x86c13e81d301b2 0x2ec0b0402980ea)))) (q (q (q (w 0x241db822b07f2 0x4044e2839f108e 0xd9c29c405f8962 0x5dc205406b9842) (w 0x175a04ec15f02c2 0x27415088670a1a 0x14ec02c806b0192 0x17c003891307d6)) (q (w 0x15cc2588037008e 0x1d413e81d301b2 0x86c01481b70132 0x312c1ac402993c6) (w 0x16606c85731762 0x17e01b85fb0975 0x9b44f3806709d9 0xf9402c838f00be))) (q (q (w 0xe7c15880070756 0x26c1ac838106ca 0x15cc5d882c5077a 0x11a02cc02901b2) (w 0x2640a2860d02c2 0x10341ff836b1a0a 0x119410f849903a2 0x2ec4162809b04e6)) (q (w 0x16415082a30ae6 0x147c1a6405f81b2 0xdb2033c56b031a 0xef40cb839f0006) (w 0xd5401485731762 0xdb2035c0d900b2 0x26c23881b314aa 0xa42b98bb1058a)))))) (q (q (q (q (q (w 0x36402c82a106aa 0x1d602f806b012e 0x147c16c84ed071d 0x634258842b1902) (w 0x26c03a856b00ce 0xd542b98bb1058a 0x17c06c80590546 0x1c1cf405f80d6)) (q (w 0x15cc5d883bd00be 0x16415081c101b2 0x3642b98bb1058a 0x17e20f8c4880b3) (w 0x9b44ed85e50699 0xa406c805f0192 0x179c1a6405f80b6 0x19e06c89db0562))) (q (q (w 0x31241b481f10011 0x6f41a9806704da 0xa406c857313fe 0x164154806500b6) (w 0x1941ab89fe80cb 0x2712032c0d90ae6 0xac2c280730482 0xdb41a680031742)) (q (w 0xa42b984bb0962 0x16c1ab832d06aa 0xa8402c80650a6e 0x3122015c0d90582) (w 0x17c033826d14aa 0x16c01483590772 0x26f202fc02b00ca 0x372c56383ab0202)))) (q (q (q (w 0x163415881cd0462 0x2a4c1c08365065a 0xa406c857306a6 0x19410b853700b6) (w 0xa602f802b00b2 0xae2bb81af0905 0x181202cc4b10825 0x1f6a02fc4030942)) (q (w 0x18b4032c763131a 0x97c1374067852e 0x1ce490814c80d7 0x7543058c3d0001) (w 0x25e12d814080eb 0x2dc1ce80ff12a1 0x27617e87e28137 0xa1c13782271b85))) (q (q (w 0x56205dc0ef0086 0x30e27d84db06ee 0x2de2064c1ff0dc9 0x4545ab40d98c16) (w 0x89435640ff8d52 0xa5c02b83c30c5a 0x15e0b887870f82 0xaea017c0bd005d)) (q (w 0x35ac1df40bd895e 0x51614e88991216 0x10aa0b0c44714a9 0x68c131419781e2) (w 0x12c44ce41a38506 0x6ce01b84be835f 0x124a0dcc4b106c5 0x2640bc41bd8966))))) (q (q (q (q (w 0x706258833a82f3 0x10020e6c5750b99 0x124439f41d1860a 0x87e18583408437) (w 0x18b434f867302da 0xf0a115c2b9050e 0x2dc23b42318236 0x9ce15580be84db)) (q (w 0x12c4268811d1511 0x9f62788c76823b 0xc4a151c1150331 0xa0c13182970b26) (w 0x20fc04742a981ca 0xc0c0bb80010216 0x11c16d82bf0032 0x63404c80210046))) (q (q (w 0x6428380008033 0x9430584d109e6 0x5ec06a40198046 0x206ac06f004b) (w 0x1f2413782450e1e 0x1142085c0d5011e 0x56c0af840910d2 0x2f54000415b80de)) (q (w 0xbb40ad808f184e 0xdc00c810b02ee 0xb6c15f84af1b9e 0x8401182b3008e) (w 0x354a00cc099000a 0x1bc088815f108e 0x5dc257860b0006 0x23c06c80008217)))) (q (q (q (w 0x373c181810b011f 0x63402382db057e 0x840118019095e 0x354047410b8132) (w 0x373c00c810b05da 0x11c16d82bf095e 0x26400280210046 0x64c0ea80d68033)) (q (w 0x8416d82bf0032 0x20f200cc60b0046 0x2643e48037095e 0x1f2434587e8811f) (w 0x90c12081dd048a 0x4b40478793036a 0x12bc30580990fba 0x663db8019006e))) (q (q (w 0x23e0c8800501a9 0xdc3f389310a01 0xbb407982db050a 0xb843f340d58376) (w 0x1fa400087630122 0x1f6c00c803701aa 0x35625787dd0962 0x2bac08a81530281)) (q (w 0x182c5aa87f1048a 0x42406d82dd0a1e 0x35e06a80190376 0x8544ac87c305c5) (w 0x3cc06b82031cd2 0xb74014836f0036 0x6ec28780d50212 0x6425780030132))))))))) (q (q (q (q (q (q (q (q (w 0x454531845881ab 0x40408f8709054e 0x2443f340d789a2 0x1fa43ed87dd0ec6) (w 0x8fc5b181f519b2 0xc06d80f301ae 0xd5461080ce8123 0x7546f18829058e)) (q (w 0x10a067c0991a1e 0x336406786d51766 0x11c1b781f50a6a 0x35c04882130202) (w 0x26406d801b0042 0x12c42578037000a 0x6e06a82210032 0x91408c858b0fc5))) (q (q (w 0x14d414383bf0ce6 0xdbc0ca84d103ba 0x182c04c81090202 0x35400c84b1095e) (w 0x8c0f740918036 0x33e04c801d0362 0xba4053817b0d81 0xb6c6878cad03b2)) (q (w 0xedc4a781a9019e 0x182c04c89ff06a6 0x6c1108019006e 0x77425882870ce6) (w 0x354048823f16c6 0x92053c003095e 0x163436081a91a0a 0x32b418b81d505d2)))) (q (q (q (w 0x26416d82df0536 0x6401b860b000a 0xa1c339801b0442 0x960ee84af0962) (w 0x4fc12286d51765 0x8c0e18229045e 0x29c0128195003a 0x140018b6303ba)) (q (w 0x19cc11f82210032 0x3542578091050e 0x29e3208140804b 0x2114142843d03d2) (w 0x94101837103aa 0xdc30580030132 0x1a5400d82210032 0x12c408f87090502))) (q (q (w 0x96257809101aa 0xb6c142826f03d1 0x47c38480990036 0x35425780910962) (w 0xe1c01987b8819f 0x14744d6813f0702 0x162c2c683991b0e 0xdc30580050006)) (q (w 0x33a019c18d095e 0x88400c80330c82 0x2640f4802512b2 0x1c2400d82db050a) (w 0x12c42578091023e 0x9140a0403381aa 0xa140f48033019f 0x1a5400d809905b6))))) (q (q (q (q (w 0x24408f87090502 0xce06a84af0962 0x2ecc09f817b013d 0x39a410c822d063e) (w 0x640028003048a 0x12bc14386730442 0x2ecc36a857e813f 0xc114822d03ba)) (q (w 0xa1c3398019000a 0x8746db40d7895e 0x2ecc3e480a10c82 0x7745ee831a81e7) (w 0x27c06b80f3045e 0xcc0ca801d0046 0x19cc11080190132 0x20d401280d5050e))) (q (q (w 0x642578003004a 0x9606a8091047e 0xc00e80230429 0xc5c04786c0803b) (w 0x6a400e82db05da 0x77473482170b16 0x88401b860b0132 0x12c414386730036)) (q (w 0x8fc0128cd9106a 0x12bc00c80d50122 0x454033401b8006 0x9425882ed063e) (w 0x200dc01b0032 0x6400d879306fe 0xb6c151831c803b 0x182c1208269195a)))) (q (q (q (w 0xa6c6934023836a 0x8c01082db087a 0x182c00e8cd90002 0x6d406a8019006e) (w 0xb7200ec01b0f26 0x74600884d047e 0x35400d8793036a 0xe00184af0032)) (q (w 0x12da00ccbc100ad 0x12c043401b8022 0x1f3409687b4803b 0x8e25889928043) (w 0x963c680690f0d 0x90a019c48f09c9 0xd62025c24108e6 0x54202bc4b1130a))) (q (q (w 0x8ec3c94067818a 0x21e09382a680d3 0x13e026804f06a1 0x98a047c4b10fb5) (w 0x14342464091850a 0x41a04fc395085a 0x393c4c640d58962 0x23c25782970c5a)) (q (w 0x3ce01b87e881af 0x406010841d0f99 0x162a083c4af0801 0x23fc0c98d871afe) (w 0x182c15381150002 0x35c03a808f01c6 0x3563b180d500eb 0xbfc3ae82a908cd)))))) (q (q (q (q (q (w 0x68a06bc2970d8a 0x40a085c29702d2 0x26440187150b66 0xdc06b84d30502) (w 0x354257808f0fce 0x35e04780e30962 0x182c14080a30001 0x1f9c3d280990f92)) (q (w 0x42c3f340a3811e 0x23c05180e501ae 0x1d8c03a876301aa 0x6dc30584c680eb) (w 0x45447f8d80811f 0x28e14b862d01ee 0xb5a06ac265037d 0x28a06bc5b1050a))) (q (q (w 0x28e03a80ef05f6 0x132c06d808f050d 0x143c17280d90326 0x12443a4408f8002) (w 0x23e04787930f92 0x1d40478b0b1b59 0x244c59f408f8002 0x182c60081cd195a)) (q (w 0x13843f440d9895e 0x3643db87c901cb 0x23c11f8037184a 0x64c13d8038811f) (w 0x1edc585888f15d6 0x12440bb86430e92 0x1f2425687dd0fd2 0x1d4305808f0f26)))) (q (q (q (w 0xa5c3678003006e 0xe600084b1095e 0x219c0bb89bf02b1 0x1d425680cd0fce) (w 0x1b3c2588037095e 0x13dc14082970e2a 0x182c55d820713de 0xe408980370962)) (q (w 0x165417680cc811f 0x1f743f083cb0992 0xdc03a84b10fb6 0x1f7c1478707095e) (w 0xe60008039011e 0x219c07e80cd00ed 0x41c21984c508fa 0x1f74077817709a6))) (q (q (w 0xdc03a87a5095a 0x1f6c25782970d9e 0xe600084b10072 0x1d403bc2f518cd) (w 0x1da047c2ef0002 0x401c80750306 0xe601c807505de 0x14601c818f00a1)) (q (w 0xe40dc80c108a9 0x1f6c02a87a480ef 0x4e2df801280ab 0x1f2206cc89f0d5d) (w 0x3ce07987b709c2 0x12c43ed80ef020d 0x3ce07980990f4a 0xe01c8003025d))))) (q (q (q (q (w 0x1440c9802b0001 0xa9c03d811517da 0x1f6c3d280ef0086 0x11c07984b10006) (w 0x1e9405d87c88003 0x1e4c015c0030fb6 0x11c07984b10002 0x134404880528003)) (q (w 0x3bc14b862d01fe 0x12c400187db0f4a 0x4079804700ee 0x1f6c0518039006e) (w 0x3cc02380030f4a 0xac02340018962 0x43c984b101e6 0x40c1808e8003))) (q (q (w 0xe511800180ea 0x31ca015c00118b9 0x1643ed40378002 0x11e0bd84a48073) (w 0x278a01bc0370f25 0x13a43f440518002 0x185c193852680b3 0x1e4a03ac623047a)) (q (w 0x5ec2184077813a 0x2463ab878b011f 0x1d22051c00118c9 0x430640f38716) (w 0xae015879281fb 0x1da07fc05d0725 0x1e4a081c0030146 0x40c3e440a38146)))) (q (q (q (w 0x41e00084ba8207 0x5ac5d98d770ec5 0x4945a5410b8002 0xc62088c16d043e) (w 0x4960008489016e 0x12142438c710285 0x4b61948230824f 0x59a072c0e50f6d)) (q (w 0x2e440a2412f8e2a 0x4b467c878a8287 0x216c0ee89770002 0xfc2096c23f0dca) (w 0x189c37b8711060e 0x47c3848325064e 0x5460e3827c828b 0x11a413781450396))) (q (q (w 0x204c28886e10992 0x40c405857b025a 0x242096c8210f8a 0x1a543e2806b0876) (w 0x208409688190502 0x180c23588468123 0x22040fe85530e62 0x40c11f82010dca)) (q (w 0x254311412d8ada 0x1fc06f80dd061e 0x1fe0c5862104c2 0x2563ac8433094d) (w 0x427e825907ba 0x12440238758828b 0x9bc122814500fe 0xc9419384050ee6))))))) (q (q (q (q (q (q (w 0x1a543e3857b04ea 0x414b862d0502 0x335a0a2c469008f 0x51440641538892) (w 0x244081856d025a 0x516273877c825b 0x5420adc38b0e7d 0x1e0c3ad807f09fa)) (q (w 0xd5435d41518f0a 0x42b882450736 0xc440c78c7f0abe 0x54c0a8849f0f4a) (w 0x18b414086950af6 0x91408f8629052e 0x2fa42b8822104de 0x7946b04145828a))) (q (q (w 0x1e143c181518992 0x6360008a2a82d3 0x6343a881510e9d 0x94c1268169093e) (w 0xc9c13781450f26 0x15ec0488329064a 0x40c28886e1025a 0x35820a2c4690f6e)) (q (w 0x15c43c98e4108c6 0x15ec1928327008e 0x144437088150f8e 0x203440a84c908d2) (w 0x244081812d028a 0x37400e8460808f 0xeec23e875f01be 0x18041c581b30d2e)))) (q (q (q (w 0x16c421987451302 0xd1c1e9869b00d6 0xa5c31682810e2a 0x1ef404880470f82) (w 0x141401c401d8206 0x1da4035849f0e9e 0x62201cc8070f06 0x37600081711776)) (q (w 0x1db427e893900fd 0x10cc6a281670366 0x127c300800b0b62 0x1c5434a803901ba) (w 0xca414b862d0502 0xe61378327064a 0x3760b8806b02b5 0x127c0bb84bd0015))) (q (q (w 0x4194803901ba 0x1e1c12f815a8073 0x24401c846881bf 0xe600e8103008e) (w 0x194426d80170349 0x2eec12d84c10992 0x5c446d878509f2 0x1d4c12c807e802f)) (q (w 0x1fe3b6808f1272 0x1a6a047c08f0e9d 0x1fc035808f13aa 0x1a540a98017093e) (w 0x18a414b862d0502 0xc94194811f0dbe 0x5e000826f064e 0xca400b84e701b9))))) (q (q (q (q (w 0x24400e803908d2 0x25200bc103008e 0x206c13a817300d6 0x40c04884690002) (w 0x1f1200bc047002e 0x76140869509d2 0x1c5413788e702cd 0x15b400b82810b66)) (q (w 0x5a01cc017003a 0xe9c26b401d803a 0xce41f6873b0a92 0x2984234841b02ce) (w 0xd2434a87150dc2 0x1efc09a82810a22 0xb9a023c5b30f7a 0x42c784bb09ee))) (q (q (w 0x91423e82050a8a 0x16ac34787150e46 0x11c19585b30502 0x5c0818039003a) (w 0xa0427c812e803b 0x13842d987bd0f82 0x5c081801d0fce 0x760008892802f)) (q (w 0x55200bc0170f91 0xf3430040398bfa 0x2fc20a84d0808f 0x1d6c1c5821a80ff) (w 0x1014248873c811f 0xdc000808f031a 0x2dc3ed837d0912 0x45400b80cb078a)))) (q (q (q (w 0x1fa414b86c50236 0x23e72787b70fce 0x46c3ad80df01fd 0x31ac0bb87628123) (w 0x2dc3ed837d0122 0x45406583c5002e 0x1edc3f382970d8a 0x23e3f4808f1c9e)) (q (w 0x6d45ff80b90095 0x9c619404b8aea 0xc9c05681428123 0x29423c8083064a) (w 0x1f7c3f0816d03ca 0x25614b82a70c5a 0x1cbc052c38b00c9 0x25404882970c5a))) (q (q (w 0x2460008c730f26 0x2563b4838b0e9d 0x24608180170121 0x1f7a03ac07d00e9) (w 0xa0438a87e3008e 0x1f9c0488103004e 0x11e00b808f0f6e 0x5b4032807501e5)) (q (w 0x18b407680e900fb 0xa0414b82a70d2a 0x1edc3f380470fb6 0x2a023c7e9011e) (w 0x6f44c28433091a 0x2ecc0528001016e 0x18b406d87e702da 0x31cc3c98297054e)))))) (q (q (q (q (q (w 0x122404d400b8002 0x1ec02580768123 0x2dfc14b862d02da 0x415380db016e) (w 0x1dc18683a080ef 0x26144558063091a 0xa9c06d8391016e 0x1f43f340638002)) (q (w 0x5b400682810d2a 0x1f6c07482970c5a 0x1fa4153800b00c6 0x23c00b81030f6e) (w 0x10cc34d400b808e 0x1f6c03f81bd0f82 0x1f143de87a101de 0x18e06d80170206))) (q (q (w 0x97402b839709a1 0x125406980b7017e 0x3843c587db0ee2 0x36c3d883d701de) (w 0x1d41c5874280ef 0x1f6c3ae86a901d2 0x14cc02f805680eb 0x12344558475072e)) (q (w 0x6f44c2802f09a2 0x405b80bf0722 0x11c031807700ea 0x36c1408695002e) (w 0xa5c316816d001a 0x23c081800b054e 0x1344019844a805f 0x2dc05f81bd130a)))) (q (q (q (w 0x3843c687db0ee6 0x1f1c3d983d701de 0x2c15380db005e 0x11c04780170206) (w 0x13843db400b8002 0x9ba005c00b002f 0x1a545308d0d16a2 0x2c3e4402f8502)) (q (w 0xce1ca87e88017 0x1c32023c2af013d 0x205202bc04301c6 0x24642cb405f89c2) (w 0x418a84c280c7 0x1de07784a880eb 0x1d603a84470891 0xcf203eccdf059d))) (q (q (w 0x1fe07780eb01ce 0x10c168808504f1 0xb3a047c11f0c52 0x188c135409b833e) (w 0xfec1e0804d0412 0x27e07380eb02ca 0x1f6a04dc6870135 0x3bc22483150dae)) (q (w 0x29604c87a50002 0xa9c08d86390ef9 0x2963db80a503a2 0x65a008c011121d) (w 0x3d205cc00107be 0x24c45d540bf8002 0x217a069c7df0fce 0x4462240dd8002))))) (q (q (q (q (w 0xd2c6a584248023 0x3b6000842e81bf 0x10aa079c0010985 0x421440f58002) (w 0x46e000898a81ff 0x2742096c001141d 0x4138412f8002 0x51600089de8287)) (q (w 0x2df20a8c00115f5 0x45bf41538002 0x56e0008c5882ab 0x27f20b2c00117f9) (w 0x46bb41678002 0x5c60008d3282d3 0x8d20b9c00107e5 0x409e41898002))) (q (q (w 0x63600083e6827b 0x10120cbc0010ba9 0x405441a38002 0x696000838c8153) (w 0x128a0d4c0011a49 0x413641b18002 0x6ce21b82a88003 0x1e4a0dbc45701e5)) (q (w 0x7ec3c941b98aea 0x6d60da87928377 0x9fa0dfc2210405 0x7e43c941c38442) (w 0x74611c8792839b 0x1e4a049c2210125 0x8cc3c940898112 0xc6018879283ab)))) (q (q (q (w 0x1e4a0eccb3b0f25 0x30043c941e997e2 0x7e65ff879283df 0x1e4a0fdc22107f9) (w 0x88464d41fd9926 0x80e14587928403 0x1e4a103c4350f25 0x3543c942098936)) (q (w 0x8561a2879281ab 0x1e4a07dc0fb0f25 0x294005404b8096 0x86605287c88017) (w 0xac3f1821b85fa 0x87e0528346843b 0x8720b8c17b02e1 0xc2411e417b803a))) (q (q (w 0x87614086950ee6 0xc9c19281c70025 0x1a1c234826f173a 0x1f842648291050e) (w 0x18c0bd80a512ce 0xa4408f87090912 0x138410e40138f6e 0x37403b87da80c7)) (q (w 0x166c1e2806308ae 0x17c43985970b62 0xa4408f87090f92 0x1edc0bd80a50016) (w 0x97c1c940138026 0x1de22280dc80bf 0x47c384829108b1 0xf142d8800b00ee)))))))) (q (q (q (q (q (q (q (w 0x1f84439859b0b2e 0x1edc08f87090522 0x87c009c17b0026 0x58c2be8c4480ef) (w 0x1f4c3e88967099a 0x201a06ec2c90f9e 0x37448b816385fa 0x1a1c33980a500ee)) (q (w 0x1b8408f86df050e 0x4e009817b051e 0x4e00980a50205 0x5ec1648b4d01bd) (w 0xc407e40778026 0x1e3206ec00b00ee 0xf5c0d180df89c2 0x18c06e82190f6e))) (q (q (w 0x3763db821901ba 0x42a0e3c027020d 0x1f6c44a875d007a 0x10cc222845308ae) (w 0xb2403b84d10932 0x5ec15c862d0026 0x4e00580dd014a 0x1f4c3e8802d0fb1)) (q (w 0x37c0d18062805b 0x294009802d07ae 0x4e0bd80dd0f6e 0x4a016c289067d) (w 0x934016403d806e 0x11a413782cb041e 0x213a016c2870d0e 0x140a031c1e1048e)))) (q (q (q (w 0x11a4137802d066a 0x17bc009857b026a 0x47c36f819f0bb2 0x2c143867300c6) (w 0x1efc05287b50f7a 0x55c022402d82f6 0xb24268802d008b 0x9ba016c00b02f6)) (q (w 0x1ed401e802d189a 0xb60058013014a 0x259c0f2819f0021 0x1b8436f87d10f9e) (w 0x442008c11f051e 0x9bc0ce8325044e 0xa0434a8b9d08d2 0xa1c343864f0ce6))) (q (q (w 0x17bc016803d0022 0x134402280a502f6 0x46005817b0592 0x37744a98d1b03d9) (w 0xb2405280110a0e 0x4600580130246 0x4e3eb8827046d 0x86400b80110fd1)) (q (w 0x4740fc40118f4a 0x5540a981c10096 0x109c1274017816e 0x11140d7819707a2) (w 0xf61eb8784805b 0x36c4ed848b07c1 0x2c00882eb005a 0xd0c24f803c805b))))) (q (q (q (q (w 0xac4ed83e30972 0xf54127835b032a 0x65c0b980ed07d2 0x111417580a5035e) (w 0xb4005801101f6 0x6c40ad824e807b 0x1162228697025a 0x1144ed849f0d2d)) (q (w 0x193c01e80db01f2 0xb40058011050e 0x2f470e402d8fbe 0xa1c327803d82e2) (w 0x12e0358748808b 0xb43ed8219008a 0x5a43b040458016 0x84080898d08fa))) (q (q (w 0xe2c3ad4021814a 0x38c23482750652 0x193c05281710d2e 0x193c3ed8021050e) (w 0x114005802d050e 0x8402587c88043 0x863f180a50f6e 0x2943a4805d00bd)) (q (w 0x5c16a824a805b 0x1f6a00bc0fd0062 0xf6143864f007a 0xb4270848b0065) (w 0x5c10c803d0f6e 0x1f8c01080110016 0x5c010845a802f 0x3941338422805b)))) (q (q (q (w 0x134400b802d0432 0x5e010800b0056 0x2ecc10c822b0f6d 0x5c05281710e82) (w 0x17436940218016 0x8400c82190f6e 0x86c0518017014a 0x6040db40178fc6)) (q (w 0x8601b80168033 0xb600582ed0021 0x5c3db817900b1 0x441408695088a) (w 0x1d22008c00b0432 0x86470e849102e2 0x2c05282b90c5a 0xb401080110fb6))) (q (q (w 0x2a008c3050017 0x5bc094401780c2 0x10e460a40218016 0x1bbc264867a805b) (w 0x1f84019c7df053a 0x2a022c1dd007b 0xa6c005404b863e 0x17614f800a80b3)) (q (w 0x2a02fc0c10015 0x7fc005406183ea 0x1ae0dd800a80c7 0x2a03bc1050015) (w 0x4e400540a58276 0x37609b800a8183 0x2a06fc3170015 0xc6c00540e38266)))))) (q (q (q (q (q (w 0x3b6190800a81cb 0x7aa07cc31d0015 0x4414a40fb8022 0x416109800a8203) (w 0x2a085c16f0015 0xa940054111839a 0x4b647f800a823b 0x2a084c1090015)) (q (w 0xcc4005413396de 0x4de0ec800a826b 0x2a09cc0110a5d 0x59c005413b83de) (w 0x5561b7800a82a7 0x2a0abc0111429 0x105c005415b87ea 0x5a61e3800a82cf))) (q (q (w 0x2a0b7c2010015 0x101c005417b8886 0x2a6054800a8303 0x2a0cbcd9f0015) (w 0xaac00540418082 0x6be101800a833b 0x2a0dbc0110cf1 0xfc00541bb840e)) (q (w 0x706104800a807f 0x2a0e6c2510015 0x5d400541d9916e 0x35606a800a82eb) (w 0x2a0f2c2150015 0x32400541eb8a52 0x46008809e8017 0x2b4057814b0b35)))) (q (q (q (w 0x76c124409f81ce 0x22064c1d900ee 0x52e05b8273034a 0x1c543ef8d450fcd) (w 0x6220d2c5b10502 0x2dc0a585d70542 0x1f6a0a5c30106be 0x76e08a818986ea)) (q (w 0x117a0f6c38900d1 0x4a0f7c2870c9e 0x1a40f682450282 0x4e140869503de) (w 0x15a20a0c10b19b1 0x202a0f6c53d0e32 0x1741c241ef9086 0x8fc0dd803280bb))) (q (q (w 0x77411f81bb0fc2 0x30540d287e28067 0xf20d2c10b00d6 0x8603581dd0042) (w 0x6e60dc89130275 0x4ee0dc81370275 0x19e07a867500cd 0x7220dcc44d0ec5)) (q (w 0x6ee197807f0dc6 0x1b9a09dc23f0275 0xf7c0b24117822e 0x4dc025806b03b2) (w 0x10840a286028393 0xdc01e41f58912 0x1b14330843303ea 0x59414b83c507b2))))) (q (q (q (q (w 0x4dc0ee806b03b2 0x59602581c90fb6 0x72624484ab1929 0x6340e481fd0079) (w 0x1402581dd00d6 0x34ea0b2c13702ca 0x6ba0c6c485039e 0x4bc12b84d102a6)) (q (w 0x2dc00080cb18e2 0x444064412f831a 0xa1c34381ac8193 0x3e40c6c2850fb6) (w 0x4be0b2812f035b 0x76401b805d01f1 0x3e202ec10b0276 0x1740028037005a))) (q (q (w 0xb6085812f0276 0x18b40b5843f0b0d 0xb4022405d852e 0x1c20d7c12f0276) (w 0x7b40c2858d011a 0x1c629e8d350e32 0x16342b481d31b11 0x14f421e408d8a7a)) (q (w 0x6bc03887c9019e 0x1a5401681110216 0x1c6097813b0502 0x138a022c13b0089) (w 0xa5c316816b00ba 0x60c0be808d00f6 0x3e202ecd350e32 0x15a40c7816b829a)))) (q (q (q (w 0x14f402e81e3048a 0xb40388005008a 0x12c097813b0216 0x1160c683aa805b) (w 0x98a02ec28501f1 0xa143d281610892 0x4bc016802701f2 0x1ac268804480e3)) (q (w 0xb40f28071000a 0x7ba016c04b025e 0xf1421985950506 0x16c40c08151028a) (w 0x1c242448c150c06 0x1f22022c03d023e 0x1ec04687190262 0x1c614b862d02da))) (q (q (w 0x42c0ee80370089 0x4a401e408d80d6 0x1f24098858c8253 0x31407f831500da) (w 0x371c09f885b06f6 0x4a40d1853d00e2 0xa9c3ed87a50892 0xa5c316808d021e)) (q (w 0x774035810b0222 0x392035c02d022a 0x1ac060848900e6 0xf243d7406d805a) (w 0x1ce3d887ad0f66 0x53c0a4864d07ed 0x18dc105820d00e6 0x114024861b0272))))))) (q (q (w 0x340b48191056a 0x4540b682a7013e 0xa5c31682810c7e 0x1ac015811f0e12) (w 0xb406e806d004a 0x9406a8070804b 0xb408a802b00da 0x4cc0d880f4804b)) (q (w 0x1f6c06d8449088e 0x45408787a5054e 0xa5c316806b005a 0xed461b4025804a) (w 0x52c244860304ba 0xac26881db016e 0x22c02d004a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990912328974418034),(1,1974503),(5,1139543212648317067),(7,63779392602162),(8,3911173644627768205335),(9,2765619114574625676816366092174725404011380762),(11,16980492481),(12,16711360657),(13,307043890308155370335036063782),(14,1974507),(16,9150666050925820272686),(17,120960709042321),(18,1117019163639832622),(19,121510666362994),(20,129208120197234),(21,1925166),(22,1117019163640152110),(23,4612230989719581900815),(24,16040878126),(25,9298240003515496685614),(26,6494015102006911402119),(27,1974318),(28,9335169526511544115314),(29,747788327763868571996120236046),(30,9298240005718479364138),(31,16980295873),(32,16980041901),(33,180238),(34,1117019166123409454),(35,9335174024612539981938),(37,1392794),(39,58830448975883),(40,1925351),(41,9298276030114096889970),(42,14362787854),(43,136901479292942),(44,12282405043),(45,16980467943),(46,1261619),(47,12148170866),(48,15772000427),(49,15771984011),(50,157244525314074),(51,42041886280970013881882146140840968307),(52,792727004046802990),(58,118210452447255),(59,98415552807026),(62,11438017253673466716182),(63,324298209524637706),(67,6107086867),(68,79724190720046),(69,79724190687278),(71,284758549830665695489943715862),(72,1139539913039601778),(73,78624343506991),(74,1139537156407230480),(75,175929444278313),(76,1581239),(77,1950115267191627798),(78,16106659887),(79,111834272426507672301527059),(81,1892398),(82,14698111115),(83,175937967104047),(84,1499250),(91,120410953375858),(92,986407080079597715),(93,47833118335023),(94,14698094737),(95,1040450275608043655),(97,113652235457531251960594505),(99,950359589014364275),(100,8338914703652349165614),(101,139102919475354),(102,138555109056627),(103,21476286529),(105,111834936590385507417808946),(107,74055340563570306096980055),(108,47832447107086),(111,12013887643),(113,10537361547),(114,1458346),(118,11946770586),(121,1769632),(122,118761685926038),(123,19193348118),(124,1458330),(125,1342130966025822218),(126,238),(128,1378131176279400466),(129,1892544),(130,12282388594),(131,1802456),(132,100616455241842),(133,11611234350),(136,11476754478),(137,15705333875),(139,198463795191814),(140,11142698173774585741350),(141,120410617782426),(142,12282388627),(143,420),(144,8120705072),(145,139104395567159),(146,1139539363283787890),(147,1040453024656056434),(150,1482906),(154,136904365744242),(155,10335903790),(158,7969961829223347151000),(160,136901479981102),(161,8043753311868605218931),(165,623996741834741925980799418482),(166,819754100241612915),(169,129207314825355),(170,12282314866),(171,4206091864025759563782),(172,1693419988130267224),(173,1135043460707311730),(177,1080990361251749935),(178,8486488662290681716782),(179,117661972979827),(180,100067639115891),(181,819754098563891315),(182,19193348110),(183,128654807236655),(184,16711393425),(185,69521278376613707965841523),(186,106113409433753),(188,1139547611097399479),(189,12282183794),(196,14362787866),(197,222104838832168),(203,132506923581613),(204,1237018),(205,13208413748962376736809),(206,124259243548786),(209,1286297),(210,9335169525961452773422),(211,563013732679901244),(212,16711778464),(213,100616656707630),(214,14362787994),(217,544998782669348889),(218,100616522227758),(219,1992482575180009390086),(220,136903762042904),(221,7261399777570449922920242401697802),(222,986407080079573106),(223,1053936882281431087),(224,139099831689262),(225,7084346956007787855919),(227,119861264703602),(230,76473376616196007441875100),(232,131403116306478),(234,131403519189038),(235,1085496717980836020),(236,94018043166766),(239,1139547611097555148),(244,6715407569832712912942),(245,100617327558790),(248,118211661160562),(249,15053083657681976754216),(251,134704335839346),(253,9187564043226314096687),(258,1711436585663037500),(283,70730646814484620961644594),(287,15436898419),(292,124258908258418),(293,1017933926738837618),(305,3691397142),(311,532528),(318,517972787999858726),(320,413),(321,8121122904),(323,432),(326,76473708774696121416556696),(331,428),(332,8486322008206566809616),(334,424),(339,213014),(382,7583834159),(407,213858702778378),(409,3154296849),(411,9298280537015010918515),(417,517972787932479526),(420,63779392733266),(424,58830449360938),(430,986407080079450226),(441,1139547061005746291),(450,76473708756678420748140659),(453,16979796113),(456,986406526230118514),(458,139104932823154),(465,1139534962821079154),(470,106114483167377),(471,12953264273),(479,26391433527334),(480,463901001410535438),(493,1139543209829310579),(509,463901001343385614),(524,29058670640),(536,16979853469),(544,1558314196654506013),(548,10200997911),(557,136903829151858),(558,9187464955233519591538),(567,121509659238538),(573,986406526162886770),(576,869293695404605585),(584,4362461201),(587,238048629874705),(590,139102718189682),(598,12766281925974237085811),(602,16980123805),(603,517973337956999210),(614,7261682063566002567025611843829807),(615,343),(619,563016481593196636),(623,13208413754460270542886),(629,136904634458312),(631,819734301381148719),(644,1441214007528095791),(647,1499200),(648,3408064),(650,11142342363015744405542),(651,7969808679346279465096),(662,1468222412562161670),(675,1139543212647940268),(679,33853944816841031007174696),(683,16711868576),(708,14429716633),(761,1035947775559917768),(782,13651153631026661179442),(785,222652312666118),(786,224851335921670),(788,3449143),(789,544999334170386520),(790,3514655),(792,136902150979729),(802,136355549544495),(807,3547423),(810,623991300118711864744724520982),(812,2957639),(814,120960775856281),(816,1540331134025130066),(817,3186987),(825,3547439),(826,9335174029561080512725),(827,3186995),(830,3383607),(831,157233317101585),(835,3547447),(839,563016481593065532),(847,3547457),(849,28110587807869520008265734),(850,3318099),(852,157236001693722),(859,2454461274771610029127131088437254),(871,3514715),(879,3449191),(897,307042983687456023622700843014),(900,3449203),(915,792726453888360590),(928,1080969473349263407),(964,1121516718168629403),(1014,136905372786861),(1017,1080995317913796655),(1051,13872496542763753201752),(1056,3481959),(1063,11142297321521979711530),(1070,12215058455),(1088,9335137999664885547210),(1090,12953419929),(1098,16980353224),(1100,3481903),(1113,1949911),(1121,3416411),(1142,1441218405574500369),(1155,32340684347767820887670790),(1159,13208332681418425950255),(1192,14564384972),(1193,16711885004),(1203,8634112159971199967296),(1219,819734300642893839),(1261,16711909591),(1291,132504104632497),(1309,136903896260813),(1314,16711688364),(1324,1666430276203339874),(1328,1441220608355999797),(1380,1139544862318362829),(1389,139103993299117),(1438,118210788794518),(1445,1747432393037717551),(1448,1819489987075645487),(1475,6125438744705404038538038238920710),(1480,31131758528153741401669642),(1497,9664061455),(1501,175929444278319),(1546,1139544862251368620),(1549,1135028616763613340),(1595,13208386729564038815782),(1615,139104396075184),(1647,126456051392551),(1656,9150620988537844391975),(1667,118207768879242),(1670,222654258888719),(1677,16711516313),(1699,891425031574052344718489354278),(1702,1918673077040220094479),(1714,1010267275345448851108805279782),(1761,238050106335270),(1762,767542471430880570391409246218),(1763,119857237680263),(1770,1116998272919437489),(1778,108203104088588605979025455),(1789,1139544862251368629),(1812,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573743 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7c218851700a5 0x11242238b3d02ee 0x7643d282a701b6 0x44408a819d027e) (w 0x1344012818901be 0xac0168115008a 0x371c6ea81e8803f 0x111c072805f0cba)) (q (w 0x1ec3d280750892 0xa5c31682a702da 0x9c00f802d022a 0x4540c48025008a) (w 0x42c522401f805a 0x622012c04b003e 0x9400f81150aae 0x60c42e82a6805b))) (q (q (w 0x960128115005a 0x622016c44506b9 0x1f6a022c11508b6 0x12621984450cc2) (w 0x111406d878901e9 0x7c08a8189054e 0x2840c3405382ca 0xe0c24f80791a36)) (q (w 0x13ac4ed855706a6 0x19d40e881d50286 0x17e0e0844501fa 0x1f6c07c80d71829) (w 0x94015801f00be 0x12c09b81c100a6 0xcdc1c0814280bf 0x111427589db06aa)))) (q (q (q (w 0x1b60ee804a80d7 0xf6015805f007a 0x454222819900cd 0x454029801f0312) (w 0x1ac0c4405f807a 0x7c01e811500be 0x4f201ec03700a6 0xe4412581a9021a)) (q (w 0x14e2228a3b016e 0x7540c980790069 0xc408581110192 0x22c03b40358096) (w 0xd607c80350112 0x61c025810b1a35 0x3cc2458487006a 0xc409a8025020e))) (q (q (w 0x9600f803d01fa 0x46c1e284cf0091 0x9600f802512a6 0x92403b802d0311) (w 0xc408a810708da 0xf401280a501fa 0x11140c4402d803e 0x7c0128115005a)) (q (w 0x9422d81ac804b 0x94022801f007a 0xd2200fc01f007a 0x1f743f084c90796) (w 0xe1408240258fbe 0xac00f80f900b2 0x7c0bd80330216 0x50400f402d8096))))) (q (q (q (q (w 0xdc016804b0063 0x5b400682a6805b 0x56a006c2970c5a 0x134400f81a50042) (w 0xe12010c0370056 0xac01080e500b2 0x422019c01f0082 0x6ac0c940358332)) (q (w 0x10401983a3006a 0x7c016811509a2 0x8407240338056 0x2640da8012806b) (w 0x1a7c06780688027 0x18b40b6807b050e 0x5cc256403d852e 0x4c0f580a501c6))) (q (q (w 0x8408a82a701b6 0x47402c82970d9e 0xcc01a8285005a 0x7c0aa801f0056) (w 0x4e01880370042 0x294004402181ca 0x26401e87c88057 0xb4c0168013022a)) (q (w 0x4e0518021003e 0xa7444c8bb30075 0x24c0c28726803f 0x7c13b816b000a) (w 0x4c03180610326 0x4c07e87f303ba 0x1914009400582d2 0xdcc10b8384803f)))) (q (q (q (w 0xb666f85148043 0x46021801102d9 0x4a002c0050f91 0xa7444c806d005a) (w 0xb2a002c7e3000a 0x1c0df402d8512 0xf6c50b814d193e 0x151a003c04b01f2)) (q (w 0xc6002823f032e 0x241c14485b7046d 0x6c047809f01d6 0x13340cf84fd0686) (w 0x1f3c3eb87a30fa2 0x47c384829d1082 0x10c07080948067 0x67c4768121044e))) (q (q (w 0x4c140869519e2 0xb2c1498d0c806b 0x6c1a1403796a2 0xfec01b884e8077) (w 0x18a4016829d1132 0x9344834037823e 0xf04008809f01d6 0x1c2414b862d0086)) (q (w 0xf608f8629005a 0xf601e822504dd 0x34341174037806e 0xa4c5a880eb120e) (w 0xb2c09081c5059e 0xdc40588050326 0x22640918035005a 0x4c08f8629053a)))))) (q (q (q (q (q (w 0x17bc01880330f4a 0xc60098005000e 0x1b8a019c1d703bd 0x23c0f38d47065e) (w 0x243c0c9801b038a 0x1f444b3819f0246 0x17bc2bd87cf0f46 0x1f8200dc29d1082)) (q (w 0x67c01e819f0076 0x1c0a01ac5ef0fbe 0x12dc1a881a10752 0xde14e8899045e) (w 0xcc00d80350f49 0x4c00380310bb2 0x12003c005047e 0x18b4008401b803a))) (q (q (w 0x37140904011852e 0x47c31487c9005a 0x66c0c540318106 0x79c0f084c90c46) (w 0xfec008809f01d6 0x1c2414e88410086 0x47c314819f005a 0xefc1088d4c8067)) (q (w 0xa4c0cd8907096e 0x2143f080d30992 0xa74420802d0066 0x67c08f87090c52) (w 0x18946b240338026 0x27c07581cb03ce 0x1c2402183c107f6 0x21040cf84dd023e)))) (q (q (q (w 0xcc3f34035853a 0xec435140338fbe 0x6dc15b868f040a 0x541a1403d816a) (w 0x5b4027803d0342 0x1c8c14b862d0086 0x30c08f87090b2e 0xa0438a829d1082)) (q (w 0x6c01987a4807b 0x1741684007800e 0x67c45987db01de 0x4c2b6811f0c52) (w 0xd200dc0050fbe 0xb3a008c0110992 0x37941a183790376 0x4404187e10992))) (q (q (w 0x21042ec857b033e 0x4c08f8629053a 0x14003801b0fbe 0x72c31281f2800b) (w 0x9f4116801506f2 0x143d240078686 0xb0c6fd4005825a 0x1fa008c19102de)) (q (w 0xddc03f401b86f2 0x3343f3862b09be 0x1f7c0cf82f10fc6 0x20c153829d1082) (w 0x7414b862d02da 0x1e940098005022a 0xd617b84808067 0x1f9c41b852d09bd))))) (q (q (q (q (w 0x18943588035019a 0x1f8c3a4876302fe 0x38407387df033e 0x1c5400680330d52) (w 0xa9c14e88410502 0x18b40b680830cfe 0x1408a801d052e 0x1f3a019c7a50026)) (q (w 0x25c5c3403582c6 0x1f8c016850904aa 0x39c01a819f0f92 0x1408a82a7001a) (w 0x226414086950066 0x7408f8629053a 0x180a006c7a50026 0x154c005888108de))) (q (q (w 0x3ea005c23f0ada 0x1f2408c85090416 0x1d8c6868667075e 0x20c66f87e30e92) (w 0x384073867f02da 0xa9c31686951132 0x2c14b8281053a 0x148400281150026)) (q (w 0xd0a005c7a5001a 0x67c3f08de50036 0xa9c14e88410fbe 0xa5c316816d0106) (w 0x4c00281150016 0x29c3e440058f4a 0x2e00982810d2a 0x1f9c01882270241)))) (q (q (q (w 0x89c167400d8f92 0x2c0fd800c8037 0x2e08980050026 0x3dc142811501f1) (w 0xebc3b180e1059a 0xa1c5d9864f0d0e 0x3d2005c0130016 0x3e401080c70372)) (q (w 0x1f6c08a80110096 0x36c07080ef02da 0x4c14380430c9e 0x1e94002800b0006) (w 0x12005c00500a2 0xbe43e4401180a2 0x3843f1876305fa 0x18c2010c0130086))) (q (q (w 0xbf43e4802d830a 0x4c0108bb30fc6 0x51c0ba877c8043 0x1f243b184d7040a) (w 0x1fa471480cd0fce 0x10c0b680e1022a 0xa0439182970c5a 0x2eca018c013013a)) (q (w 0x135c23e800d0046 0xc43f487e71c52 0x4c008800b0042 0x1bc06881928047) (w 0xbd43be815f02ba 0x1d8c08a814702fe 0x8c3ed81b30d52 0x1f9c26b820508fa))))))) (q (q (q (q (q (q (w 0x343f48e29019a 0x2c01080311766 0xa0439182970c5a 0x1400180110026) (w 0xbf43e440058f4a 0x1f8c00980050132 0x3628780048017 0x2a008c03d0691)) (q (w 0x16c401240218006 0x225456481150196 0x254c3ed806502ce 0x11142298457089e) (w 0x7414b862d02f2 0x8e010800b000a 0x351c1bc865906c1 0x214113834318ee))) (q (q (w 0x16e452c40258992 0x1c0ca8b9105b6 0x5b406d80ab009e 0x91c12680250086) (w 0x19cc14b862d0992 0x47c38486df050e 0x351c08b8064800f 0x12b40428227017a)) (q (w 0x1c3be840f00ae 0x1d241378171049a 0x132431686cf0dbe 0x1fa414b811f0922) (w 0x8c3ef87c90fc2 0x4c2ec801d0042 0x2c2bd80050132 0x8e07d822e800f)))) (q (q (q (w 0xbc05980b10c39 0x47c38482a70086 0x2b4057800e804b 0x7600e800a801f) (w 0xa1400a86b70b2d 0x77411180ed0686 0x13c123824d006e 0x5b420c81150156)) (q (w 0xa5c31682870086 0x56264811f0e12 0x9bc11282270075 0x1f7c3f387e1002a) (w 0x4c005857b003a 0x5600680070042 0xd3c1f7854f09ad 0x19dc080861d079e))) (q (q (w 0x9345a88b4b0d4a 0x1a7c5308419048e 0x2e443318022803b 0x19cc20c82471696) (w 0x104426c81588047 0x8bc080861d0b2e 0x4ac0268677003a 0x5b420c80231696)) (q (w 0x1c5433982970c5a 0x298408f87090502 0x9400782870d3e 0x742648010803b) (w 0x3c01740118b66 0x1f9c0668011004a 0x3400a85ef0fbe 0xb2400980070042))))) (q (q (q (q (w 0x16005857b000a 0x2a2003c0e9010d 0x26c143400b800a 0x1e943ef80e1001b) (w 0x11a007c0130ec6 0x40c0074011800a 0x7600687de802b 0x116a00ac00b0029)) (q (w 0x49c0004021800a 0x25440834001800a 0x24401386030ab2 0x8e0028015007e) (w 0x141ca8011004d 0x96092803e8023 0x2640e681f70279 0x1f9a018c017007e))) (q (q (w 0x16c401884330506 0x5c2b78011051a 0x54012803f096a 0x157c4a84011800a) (w 0x4430087f30062 0x12d401280270c06 0x4c00b803f0046 0x4a008c015000a)) (q (w 0x1440708017803a 0x5404c87a50ec6 0x10c0168bb2803b 0x1d8c00a801301c2) (w 0x8e00a80990f4a 0x55c2de82b7034d 0x10c15380850106 0x1f843f487e304c6)))) (q (q (q (w 0x7400884490fce 0x1400180230026 0x3c00a80990f4a 0x4a007c0150132) (w 0x54c683400d801a 0x3c22680b7037a 0x54c0044011800a 0x5607780168013)) (q (w 0x125c3a140178fb6 0x1f3c077800c803b 0x19f403e40238f46 0x362012cbbb0d2a) (w 0x4c3ef819f1766 0x1e9400780bd00a2 0x5a008c0110fb6 0x1e9400880510042))) (q (q (w 0xe40e1858a8023 0x14009856d0aa6 0x1f8a013c00f0716 0x1e940778013004a) (w 0x2b6c02d8023004e 0x1404884890fb6 0x4400f40258022 0x2e400440038006)) (q (w 0x1423d8447016e 0x67c06c4009801e 0x68c05e8bb30caa 0x1e94009800f01de) (w 0x9400180090fb6 0x1422381c68007 0xa400b8009801e 0xe3d280050006)))))) (q (q (q (q (w 0x3c0f880f101e9 0x2c0014011800a 0x5e05d80128007 0x10c3f3801b0241) (w 0x4c3e4811f0c52 0x7e05d87da8037 0xcca012c0a500a5 0x1f6c3d1874701de)) (q (w 0x1f6c077801a804f 0x14223849c8037 0x1f24009801f001e 0xe2c00987c909de) (w 0x5c00e401f801e 0xa1c00987db004e 0x6600c800e803b 0x64c3f6874104dd))) (q (q (w 0xbcc17d87c90032 0x2014c00f0026 0x111c05f80110056 0x2f40074001801e) (w 0x71c0008011803a 0x6c0078447000a 0x17ca000c7a50052 0x41c0de81a31836)) (q (w 0x1f3c013800d01b6 0x4c000801f0f46 0x64002800f08ae 0x92c01280768037) (w 0x76002800f08ba 0x743ed801509dd 0xc009800109a2 0x56010801b0032)))) (q (q (q (w 0x2044c382991b85 0xa1c00a87db00aa 0x5600980010032 0x7c002814b0021) (w 0x400a800309a2 0x11040d1877a8007 0x36c22380f5078a 0x8c3e6800d0fb6)) (q (w 0x3c3d187cf0fb2 0x260018008800b 0x1ea43d98007005d 0x1f6c02a80170f62) (w 0x230c00180050012 0x4c00080150a22 0x2214000c00b003e 0xeb40074003801e))) (q (w 0x152001c0030002 0xc2c480131766 0x400780990306 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2573743 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1070 u81 81),(R u98 Z2154 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z308 15),Z1230,Z2348,Z3575⟩,⟨(R Z563 u79 79),(R u92 Z1444 92),Z2665,Z3830⟩,⟨(R u112 Z821 112),(R u98 Z1828 98),(R u40 Z2876 40),Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2200,Z3323⟩,⟨(R Z402 u104 104),Z1268,Z2374,Z3620⟩,⟨Z627,(R (R Z1498 u94 94) u125 125),Z2700,Z3868⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),Z2948,Z4034⟩⟩,⟨⟨(R Z190 u66 66),(R Z1180 u95 95),Z2253,Z3456⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3718⟩,⟨(R Z667 u79 79),Z1606,(R Z2751 u125 125),Z3900⟩,⟨(R Z966 u81 81),(R u40 Z2030 40),Z2992,Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1205,(R Z2297 u61 61),Z3506⟩,⟨(R u15 Z518 15),(R u92 Z1424 92),(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R Z722 u94 94),(R (R Z1768 u33 33) u39 39),Z2794,Z3925⟩,⟨Z1027,Z2106,(R (R Z3094 u28 28) u59 59),(R (R Z4109 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4155,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1077 18),(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z329,Z1239,(R u112 Z2358 112),Z3589⟩,⟨(R (R Z588 u16 16) u28 28),Z1453,Z2679,Z3837⟩,⟨(R u18 Z890 18),(R Z1850 u104 104),(R Z2907 u128 128),Z3958⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1151 u31 31) u55 55),Z2218,Z3333⟩,⟨Z406,Z1277,(R u63 Z2394 63),Z3639⟩,⟨(R u15 Z632 15),Z1503,(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨(R Z941 u17 17),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R u1 Z206 1),Z1185,Z2257,Z3463⟩,⟨Z455,Z1341,Z2499,Z3733⟩,⟨(R Z692 u16 16),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2761,(R (R Z3906 u39 39) u103 103)⟩,⟨(R u18 Z974 18),Z2074,Z2998,(R (R Z4067 u39 39) u103 103)⟩⟩,⟨⟨Z262,Z1215,Z2303,Z3536⟩,⟨(R u15 Z525 15),(R u92 Z1428 92),Z2633,Z3801⟩,⟨(R (R u15 Z746 15) u16 16),Z1792,(R Z2804 u114 114),Z3934⟩,⟨(R Z1044 u17 17),(R Z2115 u97 97),(R u92 Z3113 92),(R (R Z4113 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),Z2174,(R u63 Z3266 63)⟩,⟨(R (R Z351 u79 79) u103 103),Z1248,Z2363,Z3602⟩,⟨(R u92 Z611 92),(R (R Z1470 u31 31) u61 61),Z2690,Z3849⟩,⟨(R u82 Z910 82),Z1872,Z2912,Z4019⟩⟩,⟨⟨Z159,Z1156,(R Z2222 u123 123),Z3341⟩,⟨(R u1 Z423 1),(R Z1285 u81 81),(R u127 (R u112 Z2414 112) 127),Z3651⟩,⟨Z651,Z1509,Z2730,Z3881⟩,⟨Z951,(R u34 Z1922 34),Z2965,Z4048⟩⟩,⟨⟨(R u1 Z213 1),Z1189,(R u112 Z2262 112),Z3488⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3741⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2779 u50 50),Z3913⟩,⟨(R u82 Z999 82),Z2091,(R Z3013 u114 114),Z4074⟩⟩,⟨⟨Z288,Z1222,Z2313,Z3542⟩,⟨Z542,(R u92 Z1433 92),(R Z2644 u123 123),Z3809⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1798 u97 97) u103 103),(R u127 Z2841 127),Z3938⟩,⟨Z1053,(R u34 Z2125 34),Z3195,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),(R Z2195 u59 59),(R u63 Z3273 63)⟩,⟨(R u40 Z363 40),(R Z1260 u17 17),(R u112 Z2368 112),Z3616⟩,⟨(R u15 Z620 15),(R (R Z1494 u94 94) u95 95),(R Z2695 u114 114),Z3861⟩,⟨Z924,Z1887,(R (R Z2935 u59 59) u61 61),Z4030⟩⟩,⟨⟨Z184,Z1171,Z2239,Z3415⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),(R u112 Z2474 112),Z3691⟩,⟨Z663,Z1515,Z2739,Z3885⟩,⟨Z962,(R u98 Z1948 98),Z2972,Z4054⟩⟩,⟨⟨(R u65 Z227 65),Z1199,Z2273,Z3495⟩,⟨(R Z511 u66 66),Z1381,Z2598,Z3773⟩,⟨Z712,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z3917⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2097,Z3071,Z4078⟩⟩,⟨⟨(R Z298 u66 66),Z1226,(R Z2326 u125 125),Z3559⟩,⟨Z554,(R u92 Z1439 92),Z2652,Z3823⟩,⟨Z817,(R u34 Z1802 34),(R Z2855 u103 103),Z3945⟩,⟨Z1063,(R u98 Z2145 98),(R Z3201 u61 61),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u81 81),(R u98 Z2157 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z314 15),Z1231,Z2349,Z3577⟩,⟨(R Z564 u79 79),(R u92 Z1446 92),(R Z2671 u50 50),Z3832⟩,⟨(R u112 Z822 112),(R u98 Z1829 98),(R Z2881 u55 55),Z3955⟩⟩,⟨⟨(R u65 Z126 65),Z1130,Z2209,Z3325⟩,⟨(R Z403 u104 104),Z1271,Z2375,Z3632⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),Z2710,Z3873⟩,⟨Z937,Z1905,Z2958,Z4035⟩⟩,⟨⟨(R Z191 u66 66),(R Z1181 u95 95),(R u112 Z2254 112),Z3458⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3719⟩,⟨(R Z668 u79 79),(R (R Z1628 u28 28) u31 31),(R Z2752 u125 125),Z3901⟩,⟨(R Z967 u81 81),(R (R u40 (R Z2033 u39 39) 40) u48 48),Z2994,Z4062⟩⟩,⟨⟨(R u65 Z238 65),Z1210,(R Z2299 u61 61),Z3517⟩,⟨(R u15 Z519 15),(R u92 Z1425 92),Z2623,Z3793⟩,⟨(R Z723 u94 94),(R (R Z1769 u33 33) u39 39),Z2795,(R (R Z3928 u39 39) u103 103)⟩,⟨Z1037,Z2109,(R (R Z3096 u28 28) u59 59),(R (R Z4110 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R u18 Z1081 18),(R u98 Z2163 98),(R u127 Z3260 127)⟩,⟨Z332,Z1242,(R u112 Z2359 112),Z3591⟩,⟨(R (R Z590 u16 16) u28 28),Z1455,Z2680,Z3840⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,(R (R Z2909 u104 104) u128 128),Z3959⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1153 u31 31) u55 55),(R Z2219 u123 123),Z3335⟩,⟨(R u1 Z417 1),Z1280,(R u63 (R u15 Z2398 15) 63),Z3641⟩,⟨(R u15 Z633 15),Z1504,(R (R Z2726 u55 55) u61 61),Z3877⟩,⟨Z948,(R u34 Z1912 34),(R Z2962 u123 123),Z4044⟩⟩,⟨⟨(R u1 Z207 1),Z1186,Z2258,Z3464⟩,⟨Z460,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3735⟩,⟨(R Z693 u16 16),(R u92 Z1649 92),Z2767,Z3907⟩,⟨(R u18 Z983 18),Z2076,Z3001,Z4068⟩⟩,⟨⟨(R Z270 u2 2),Z1216,Z2307,Z3538⟩,⟨(R u15 Z529 15),(R u92 Z1429 92),(R Z2641 u123 123),Z3803⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R Z1793 u97 97) u103 103),(R Z2805 u114 114),Z3935⟩,⟨(R Z1048 u17 17),(R Z2116 u97 97),(R u92 Z3117 92),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z2185,(R u63 Z3268 63)⟩,⟨(R (R Z352 u79 79) u103 103),Z1251,Z2364,Z3613⟩,⟨Z613,(R (R Z1471 u31 31) u61 61),Z2691,Z3854⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1874 u33 33) u39 39),Z2922,(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨Z172,Z1159,Z2223,Z3375⟩,⟨(R u1 Z424 1),(R Z1286 u81 81),(R u127 Z2420 127),Z3661⟩,⟨Z652,Z1510,Z2732,Z3882⟩,⟨Z953,(R u98 Z1936 98),Z2966,Z4049⟩⟩,⟨⟨(R u65 Z221 65),Z1190,(R u112 Z2266 112),Z3489⟩,⟨Z498,(R u92 Z1369 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨Z702,(R u98 Z1735 98),Z2781,Z3914⟩,⟨(R u82 Z1000 82),Z2093,(R Z3015 u114 114),Z4075⟩⟩,⟨⟨Z293,Z1223,Z2315,Z3543⟩,⟨Z546,(R u92 Z1436 92),(R Z2645 u123 123),Z3810⟩,⟨Z814,Z1799,(R u127 Z2843 127),Z3939⟩,⟨Z1057,(R u34 Z2131 34),(R Z3198 u61 61),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1115 82),(R Z2196 u59 59),Z3317⟩,⟨Z381,Z1262,(R u112 Z2369 112),Z3617⟩,⟨(R u15 Z621 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2696 u114 114),Z3862⟩,⟨Z926,Z1888,(R (R Z2938 u59 59) u61 61),Z4031⟩⟩,⟨⟨Z185,(R Z1176 u95 95),Z2243,Z3432⟩,⟨(R u65 Z441 65),(R u18 Z1305 18),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3704⟩,⟨Z664,Z1516,(R Z2747 u125 125),Z3886⟩,⟨Z963,(R u98 Z1950 98),Z2977,Z4055⟩⟩,⟨⟨(R u65 Z231 65),Z1200,Z2276,Z3496⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R Z718 u94 94),Z1746,Z2788,Z3918⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2100,Z3085,(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨Z300,Z1227,(R Z2328 u125 125),Z3560⟩,⟨Z558,(R u92 Z1440 92),Z2655,Z3826⟩,⟨(R u112 Z818 112),(R u40 (R u34 Z1810 34) 40),Z2859,Z3946⟩,⟨Z1064,(R u98 Z2148 98),Z3220,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u81 81),(R u98 Z2158 98),(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 Z317 15),Z1235,(R u112 Z2356 112),Z3578⟩,⟨Z565,Z1447,(R Z2673 u50 50),Z3833⟩,⟨(R u112 Z823 112),(R u98 Z1839 98),Z2898,Z3956⟩⟩,⟨⟨(R u65 Z127 65),Z1132,Z2211,Z3327⟩,⟨(R Z404 u104 104),Z1273,Z2380,Z3633⟩,⟨(R u15 Z630 15),Z1501,(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R Z938 u17 17),(R u40 (R u34 Z1906 34) 40),(R (R Z2959 u123 123) u125 125),(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨(R Z193 u66 66),Z1182,(R u112 Z2255 112),Z3460⟩,⟨(R u65 Z450 65),(R u92 (R u82 Z1328 82) 92),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3722⟩,⟨(R Z670 u79 79),(R (R (R Z1629 u16 16) u28 28) u31 31),Z2753,Z3902⟩,⟨Z970,Z2064,Z2995,Z4063⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R Z2300 u61 61),Z3521⟩,⟨Z522,(R u92 Z1426 92),Z2630,Z3799⟩,⟨(R u15 Z735 15),Z1780,Z2799,Z3929⟩,⟨Z1038,(R Z2112 u97 97),Z3111,(R (R Z4111 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),Z2166,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),Z1245,Z2361,Z3595⟩,⟨(R u92 Z597 92),Z1464,Z2681,Z3841⟩,⟨(R u82 Z906 82),Z1860,(R (R Z2910 u104 104) u128 128),Z3960⟩⟩,⟨⟨Z139,(R (R Z1154 u31 31) u55 55),(R Z2220 u123 123),Z3337⟩,⟨(R u1 Z420 1),(R Z1282 u81 81),(R u63 (R u15 Z2401 15) 63),Z3642⟩,⟨(R u15 Z634 15),Z1506,Z2727,Z3879⟩,⟨Z949,(R u40 (R u34 Z1916 34) 40),(R Z2963 u125 125),Z4045⟩⟩,⟨⟨(R u1 Z211 1),Z1187,Z2259,Z3465⟩,⟨Z472,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3737⟩,⟨(R Z694 u16 16),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2768,Z3908⟩,⟨(R u82 Z997 82),Z2077,Z3003,Z4069⟩⟩,⟨⟨Z276,Z1217,Z2309,Z3539⟩,⟨(R u15 Z530 15),(R u92 Z1430 92),(R Z2642 u123 123),Z3805⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1794 u97 97) u103 103),(R u127 Z2834 127),Z3936⟩,⟨Z1051,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R Z2191 u59 59),(R u63 Z3269 63)⟩,⟨Z353,(R Z1256 u17 17),Z2365,Z3614⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2692,Z3858⟩,⟨Z917,(R (R Z1875 u33 33) u39 39),(R (R Z2933 u59 59) u61 61),Z4028⟩⟩,⟨⟨Z173,Z1162,Z2226,Z3385⟩,⟨(R u1 Z426 1),Z1288,(R u112 Z2462 112),Z3670⟩,⟨Z653,Z1512,Z2733,Z3883⟩,⟨Z960,(R u98 Z1937 98),Z2968,Z4050⟩⟩,⟨⟨(R u65 Z225 65),Z1191,(R u112 Z2267 112),Z3491⟩,⟨(R Z509 u66 66),(R u92 Z1370 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩,⟨Z704,(R u98 Z1736 98),Z2782,Z3915⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2094,(R Z3016 u114 114),Z4076⟩⟩,⟨⟨(R Z295 u66 66),Z1224,(R Z2323 u125 125),Z3546⟩,⟨Z547,(R u92 Z1437 92),(R Z2646 u123 123),Z3813⟩,⟨Z815,(R u40 (R u34 Z1800 34) 40),(R u127 Z2847 127),Z3943⟩,⟨Z1058,(R u34 Z2134 34),(R Z3199 u61 61),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z2197,Z3318⟩,⟨Z382,Z1265,(R u112 Z2370 112),Z3618⟩,⟨(R u15 Z622 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2697 u114 114),Z3864⟩,⟨Z934,Z1898,Z2946,Z4032⟩⟩,⟨⟨Z187,(R Z1177 u95 95),(R u112 Z2250 112),Z3434⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R u112 (R Z2483 u104 104) 112),Z3706⟩,⟨(R Z665 u79 79),Z1519,(R Z2748 u125 125),Z3895⟩,⟨(R Z964 u81 81),(R Z1955 u104 104),Z2978,Z4059⟩⟩,⟨⟨(R u65 Z232 65),Z1201,Z2281,Z3498⟩,⟨(R u15 Z513 15),(R u92 Z1421 92),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R Z720 u94 94),Z1754,Z2789,Z3923⟩,⟨Z1023,Z2102,(R Z3092 u59 59),(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨(R u15 Z302 15),Z1228,Z2329,Z3572⟩,⟨(R Z559 u79 79),(R u92 Z1441 92),Z2656,Z3828⟩,⟨(R u112 Z819 112),(R u40 (R u34 Z1811 34) 40),Z2872,(R (R Z3949 u39 39) u103 103)⟩,⟨Z1065,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R u98 Z2160 98),(R u63 Z3235 63)⟩,⟨(R Z323 u39 39),Z1236,(R u112 Z2357 112),Z3579⟩,⟨Z569,Z1452,Z2678,Z3835⟩,⟨(R Z824 u79 79),(R u98 Z1841 98),(R (R Z2906 u104 104) u128 128),Z3957⟩⟩,⟨⟨(R u65 Z128 65),Z1135,(R Z2217 u123 123),Z3328⟩,⟨(R Z405 u104 104),Z1274,Z2382,Z3635⟩,⟨(R u15 Z631 15),Z1502,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R Z940 u17 17),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u1 Z195 1),Z1184,(R u112 Z2256 112),Z3462⟩,⟨(R u65 Z452 65),(R u92 (R u82 Z1329 82) 92),Z2488,Z3724⟩,⟨Z681,(R (R Z1630 u16 16) u31 31),Z2755,Z3903⟩,⟨(R u18 Z971 18),Z2065,Z2997,Z4064⟩⟩,⟨⟨Z244,Z1213,(R Z2302 u61 61),Z3524⟩,⟨(R u15 Z524 15),(R u92 Z1427 92),Z2632,Z3800⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1781,(R Z2802 u114 114),Z3930⟩,⟨Z1039,(R Z2114 u97 97),(R u92 Z3112 92),(R (R Z4112 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4158,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2170,(R u63 Z3265 63)⟩,⟨(R (R Z350 u79 79) u103 103),Z1247,Z2362,Z3596⟩,⟨(R u92 Z607 92),(R (R Z1469 u31 31) u61 61),Z2682,Z3847⟩,⟨(R u82 Z907 82),Z1862,(R (R Z2911 u104 104) u128 128),Z4017⟩⟩,⟨⟨Z146,(R (R Z1155 u31 31) u55 55),(R Z2221 u123 123),Z3339⟩,⟨(R u1 Z421 1),(R Z1283 u81 81),(R u127 (R u112 Z2411 112) 127),Z3644⟩,⟨Z650,Z1507,Z2729,Z3880⟩,⟨Z950,(R u40 (R u34 Z1917 34) 40),(R (R Z2964 u123 123) u125 125),Z4046⟩⟩,⟨⟨(R u1 Z212 1),Z1188,(R u112 Z2261 112),Z3467⟩,⟨(R Z483 u2 2),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2525,Z3739⟩,⟨(R Z695 u16 16),(R u34 Z1723 34),(R Z2776 u50 50),Z3912⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2086 u33 33),Z3004,Z4073⟩⟩,⟨⟨Z287,Z1218,Z2311,Z3540⟩,⟨(R u15 Z531 15),(R u92 Z1432 92),Z2643,Z3806⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R Z1795 u97 97) u103 103),(R u127 Z2837 127),Z3937⟩,⟨Z1052,(R u34 Z2122 34),Z3177,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R Z2193 u59 59),(R u63 Z3271 63)⟩,⟨Z356,(R Z1259 u17 17),(R u112 Z2367 112),Z3615⟩,⟨(R u15 Z619 15),Z1490,Z2693,Z3860⟩,⟨Z922,Z1886,(R (R Z2934 u59 59) u61 61),Z4029⟩⟩,⟨⟨Z176,Z1168,Z2233,Z3412⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),(R u112 Z2465 112),Z3689⟩,⟨Z654,Z1513,Z2736,Z3884⟩,⟨Z961,(R u98 Z1938 98),Z2969,(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1192,(R u112 Z2268 112),Z3493⟩,⟨(R Z510 u66 66),(R u92 Z1375 92),Z2594,Z3765⟩,⟨Z706,(R u98 Z1739 98),Z2783,Z3916⟩,⟨(R u82 Z1009 82),Z2096,(R Z3017 u114 114),Z4077⟩⟩,⟨⟨(R Z296 u66 66),Z1225,(R Z2325 u125 125),Z3553⟩,⟨Z548,(R u92 Z1438 92),Z2647,Z3817⟩,⟨(R u112 Z816 112),(R u34 Z1801 34),(R u127 Z2850 127),Z3944⟩,⟨Z1059,(R u34 Z2135 34),(R Z3200 u61 61),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1126 u94 94),Z2198,Z3321⟩,⟨(R Z401 u104 104),Z1267,(R u112 Z2371 112),Z3619⟩,⟨Z625,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2699 u114 114),Z3866⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),Z2947,Z4033⟩⟩,⟨⟨(R Z188 u66 66),(R Z1179 u95 95),Z2252,Z3451⟩,⟨(R u65 Z446 65),(R u92 (R u82 Z1316 82) 92),(R (R u112 Z2484 112) u128 128),Z3716⟩,⟨(R Z666 u79 79),Z1525,(R Z2750 u125 125),Z3896⟩,⟨(R Z965 u81 81),(R u40 Z2027 40),(R Z2991 u50 50),Z4060⟩⟩,⟨⟨(R u65 Z233 65),Z1202,Z2285,Z3500⟩,⟨(R u15 Z517 15),(R u92 Z1423 92),(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R Z721 u94 94),Z1766,Z2793,Z3924⟩,⟨Z1025,Z2103,(R (R Z3093 u28 28) u59 59),(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨(R u15 Z305 15),Z1229,Z2339,Z3574⟩,⟨(R Z561 u79 79),(R u92 Z1442 92),Z2664,Z3829⟩,⟨Z820,(R u98 Z1827 98),(R u40 Z2875 40),Z3950⟩,⟨Z1069,(R u98 Z2152 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
