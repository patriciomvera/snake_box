import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704809578) (lf 155655) (lf 155655)) (lf 1941677) (lf 48934106587207) (lf 66528306077785)) (node (node (lf 79174434898054) (lf 16644595832) (lf 79174434898054) (lf 79174434898054)) (lf 1515701) (lf 68725718491165) (lf 3178789)) (node (lf 31337759301641) (lf 1135009372759752860) (lf 1044962122311188646) (lf 3490139)) (node (lf 1466531) (lf 129206375243915) (lf 9298240007367613317292) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 26941189365777) (lf 999917878962077846) (lf 1121530463204868280)) (node (node (lf 5570207763) (lf 131956025983066) (lf 5570207763) (lf 5570207763)) (lf 828762948696850582) (lf 14967070935) (lf 3162419)) (node (lf 3959660571) (lf 1646787) (lf 136905372803273) (lf 3309929)) (node (lf 56628540137479) (lf 614415) (lf 132507192107241) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 131953610063926) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 14564384921) (lf 1949918)) (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 12416639129) (lf 133606435250403) (lf 3350935)) (node (lf 120409073868939) (lf 6912794631) (lf 130307900334251) (lf 3424627)) (node (lf 89464347826477860678582280) (lf 63228026216531) (lf 134706483716307) (lf 102265050841116))) (node (node (node (lf 15944059559947) (lf 14362001475) (lf 15944059559947) (lf 15944059559947)) (lf 133603213631667) (lf 121510733439179) (lf 3424519)) (node (lf 5838659591) (lf 102816351084699) (lf 56631493189671) (lf 3244369)) (node (lf 88521223381137) (lf 14564270279) (lf 68727060930637) (lf 3383707)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 68727597867061) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 1540279456911474758) (lf 13872528070710125199448)) (node (node (lf 1187857) (lf 14362124374) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 14832853197) (lf 3326245)) (node (lf 10330573028832560988180) (lf 12416589985) (lf 66528037642343) (lf 3514795)) (node (lf 1482915) (lf 1679437) (lf 16040943847) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 133052584837166) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 48934106603545) (lf 14020102025498824900700)) (node (node (lf 3422773267) (lf 15435874405) (lf 3422773267) (lf 3422773267)) (lf 100617260679318) (lf 14832836769) (lf 3408183)) (node (lf 3959644179) (lf 1745097) (lf 1117024664621449416) (lf 3457387)) (node (lf 127005875364007) (lf 925773) (lf 1085498367919587504) (lf 10201374744))) (node (node (node (lf 109961364504713) (lf 12482797626) (lf 109961364504713) (lf 109961364504713)) (lf 32439284424723) (lf 14564368537) (lf 1729453183732744304)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711622837) (lf 1876069) (lf 3227973)) (node (lf 1279038238836817932) (lf 118210990497927) (lf 129207851638955) (lf 3375481)) (node (lf 58827831877675) (lf 102157552558725185994768402) (lf 134156727894226) (lf 119857237147676))) (node (node (node (lf 1140973579) (lf 1876035) (lf 1140973579) (lf 1140973579)) (lf 8929061901273753084066) (lf 999920078253867210) (lf 3375377)) (node (lf 100615582834823) (lf 1532061) (lf 1612345298024710182) (lf 3342675)) (node (lf 1319069) (lf 14564270217) (lf 132507057873101) (lf 3506559)) (node (lf 8633913990596238000266) (lf 6241820755) (lf 136905641320629) (lf 1335363)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 122610110882003) (lf 136905641238745)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 16980353237) (lf 3522857)) (node (lf 6789122479188201341064) (lf 614467) (lf 66527500754985) (lf 3408231)) (node (lf 125356406571170) (lf 893005) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 66526426865689) (lf 1711436585663037532)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 14899970208) (lf 3522871)) (node (lf 6107389979) (lf 1876181) (lf 58830516477995) (lf 3285391)) (node (lf 1035927981531652258) (lf 925713) (lf 1990771) (lf 131951596797976))) (node (node (node (lf 5033385995) (lf 12483076154) (lf 5033385995) (lf 5033385995)) (lf 92484965266054652776169490) (lf 16711884953) (lf 3293443)) (node (node (lf 1677910023) (lf 138554169589866) (lf 1677910023) (lf 1677910023)) (lf 1531963) (lf 958565) (lf 3162439)) (node (lf 10805813403) (lf 1035937878814244998) (lf 1062978719843958954) (lf 3187075)) (node (lf 58827831861259) (lf 133605361361107) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 139279) (lf 15436636262) (lf 139279) (lf 139279)) (lf 3825639475) (lf 999919527894007962) (lf 3391773)) (node (lf 118209782145159) (lf 16980074669) (lf 131407277777095) (lf 3473751)) (node (lf 1319057) (lf 7181279307) (lf 130307900154029) (lf 83572547584016)) (node (lf 7315234859) (lf 14832804051) (lf 139104933028053) (lf 14630469667)))) (node (node (node (node (lf 873787397950750854) (lf 13087653934) (lf 873787397950750854) (lf 873787397950750854)) (lf 1071953480082866318) (lf 999917878962176198) (lf 136905574121688)) (node (node (lf 792721505079378056) (lf 14630559834) (lf 792721505079378056) (lf 792721505079378056)) (lf 1396146124410372118) (lf 16980353181) (lf 3457327)) (node (lf 7969822190145161560200) (lf 1663171) (lf 108807751488355205353373736) (lf 3539303)) (node (lf 56628540153895) (lf 15906611405) (lf 8657969257) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686289) (lf 136903762043093) (lf 16980484317)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 66524279021593) (lf 63229100089443) (lf 3440955)) (node (lf 102814874558603) (lf 6912811079) (lf 1630361895557480490) (lf 3457393)) (node (lf 7046766631) (lf 1728595) (lf 1666395641519816786) (lf 10469269532))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 133602945179827) (lf 1558296054712647754) (lf 3482023)) (node (node (lf 47832447000599) (lf 136355683172466) (lf 47832447000599) (lf 47832447000599)) (lf 1414162721943142426) (lf 2007269) (lf 3440975)) (node (lf 19193348118) (lf 7047028807) (lf 62129722712141) (lf 3416479)) (node (lf 129205167038635) (lf 133605092909203) (lf 66528306159669) (lf 138548935098396))) (node (node (node (lf 3154239495) (lf 16107724912) (lf 3154239495) (lf 3154239495)) (lf 11363716797751741530132) (lf 68725718605901) (lf 3440927)) (node (lf 963870386017198214) (lf 1417373) (lf 131407143526567) (lf 3359067)) (node (lf 417827) (lf 58829979607051) (lf 139104127393965) (lf 95667175669776)) (node (lf 15906218155) (lf 16443482325) (lf 9298262528114529304756) (lf 1876131))))) (node (node (node (node (node (lf 155659) (lf 16107044899) (lf 155659) (lf 155659)) (lf 15906218125) (lf 48934106587159) (lf 70926621024345)) (node (node (lf 95667176464522) (lf 16912449603) (lf 95667176464522) (lf 95667176464522)) (lf 16443187381) (lf 12839492372788973043788) (lf 3195173)) (node (lf 48929945346057) (lf 1515697) (lf 1071984270166769830) (lf 3539291)) (node (lf 1859747) (lf 129207314768011) (lf 16175194347) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 62125695688749) (lf 999917328870719638) (lf 2072701)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 101167352135846) (lf 14967087321) (lf 3277107)) (node (lf 6107144219) (lf 1679555) (lf 9150666052579048063176) (lf 3342697)) (node (lf 88858040197222780681601030) (lf 581647) (lf 132507192074417) (lf 13087473688))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 32439284441139) (lf 136903762043081) (lf 8658067577)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 16711622839) (lf 8634112179769926238370) (lf 3547567)) (node (lf 837755303000948874) (lf 56630687883271) (lf 130307900137643) (lf 3506547)) (node (lf 1400875) (lf 50033618214931) (lf 134706483716275) (lf 10469531676))) (node (node (node (lf 24740957921293) (lf 14362894422) (lf 24740957921293) (lf 24740957921293)) (lf 133602945163411) (lf 121510733439131) (lf 3522823)) (node (lf 5838921751) (lf 102816283967642) (lf 1612345848116297798) (lf 3162451)) (node (lf 10805813401) (lf 15638012103) (lf 68727060930605) (lf 3408255)) (node (lf 129205167022219) (lf 8929206034056095482002) (lf 112434676543674628493180980) (lf 12482723875)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 1360113478899417102) (lf 1540279456911474710) (lf 13872528070710125199416)) (node (node (lf 3288473615) (lf 15369683030) (lf 3288473615) (lf 3288473615)) (lf 31339772796967) (lf 16980353243) (lf 3211559)) (node (lf 10330573028832560988168) (lf 12349472928) (lf 62129454243913) (lf 3162467)) (node (lf 1482925) (lf 630859) (lf 16040943791) (lf 128652524994576))) (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 66526426882121) (lf 1711438235534524524)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 14899970264) (lf 3424567)) (node (lf 6107127827) (lf 1876169) (lf 1925227) (lf 3539307)) (node (lf 127005338427527) (lf 630801) (lf 132507124990128) (lf 15369175064))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 136903762026649) (lf 3162371)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 827491) (lf 3260741)) (node (lf 10478164980977407000588) (lf 127008023044231) (lf 1071986469458690250) (lf 3408249)) (node (lf 32438747488267) (lf 102158438002440724053245970) (lf 134156727894194) (lf 10469810204))) (node (node (node (lf 25839664226311) (lf 1597541) (lf 25839664226311) (lf 25839664226311)) (lf 8929043885775664726162) (lf 8191345281055680184474) (lf 3490065)) (node (lf 118207768879239) (lf 2072763) (lf 131407277777123) (lf 3359063)) (node (lf 10805780625) (lf 15638012041) (lf 132507057873069) (lf 3539327)) (node (lf 8633913991695749628042) (lf 6241853525) (lf 139104664576213) (lf 1597603)))) (node (node (node (node (lf 1597579) (lf 100067235512366) (lf 1597579) (lf 1597579)) (lf 131403519221927) (lf 119311441748167) (lf 136905641238713)) (node (node (lf 720655664502898824) (lf 133055269191766) (lf 720655664502898824) (lf 720655664502898824)) (lf 1396146674501828646) (lf 14832803997) (lf 3309867)) (node (lf 7969714099905612644488) (lf 680003) (lf 66528037642313) (lf 3424615)) (node (lf 1368103) (lf 7315628109) (lf 7584194665) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 66526426767385) (lf 139104664527069)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 14899937440) (lf 3211577)) (node (lf 50031738707987) (lf 1026937276964864194) (lf 1630362445917470794) (lf 3375473)) (node (lf 1035923583015338118) (lf 7583932433) (lf 64329148555347) (lf 133051108442136))) (node (node (node (lf 80396297311661228071944203) (lf 15369453626) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 92487031301390908245950482) (lf 9150562459341049888920) (lf 3326211)) (node (node (lf 3691192343) (lf 133057014022256) (lf 3691192343) (lf 3691192343)) (lf 172627285393450) (lf 1876195) (lf 3162443)) (node (lf 1812127759) (lf 1646665) (lf 1071985919098699946) (lf 3219847)) (node (lf 90068884532266470469812234) (lf 120410819158163) (lf 2007157) (lf 131951865233436))) (node (node (node (lf 3154255887) (lf 15704342595) (lf 3154255887) (lf 3154255887)) (lf 3557187605) (lf 1810525) (lf 3522845)) (node (lf 819738705199775878) (lf 16980074653) (lf 131407277777063) (lf 3490135)) (node (lf 1335331) (lf 7181393995) (lf 139104396091597) (lf 85771570872336)) (node (lf 11879686315) (lf 16443416787) (lf 139104933028021) (lf 14631067738)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 1071953480082833550) (lf 8191327264458147414166) (lf 136905574121656)) (node (node (lf 792721505079361672) (lf 15369715802) (lf 792721505079361672) (lf 792721505079361672)) (lf 101717107957927) (lf 9298154428528259072156) (lf 3506479)) (node (lf 1269787) (lf 1728707) (lf 136905372803303) (lf 3178857)) (node (lf 30239724199943) (lf 14832738445) (lf 7584161841) (lf 95667712540696))) (node (node (node (lf 13745036271623) (lf 15369420854) (lf 13745036271623) (lf 13745036271623)) (lf 16174686381) (lf 119311441764505) (lf 139104597410012)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 11511025036863824265240) (lf 106993846205060452603936802) (lf 3473723)) (node (lf 120407060603019) (lf 56630687899719) (lf 131407546245347) (lf 3482023)) (node (lf 3825606697) (lf 50033618231379) (lf 1666395641519816754) (lf 10940022812))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 133603213615283) (lf 1558296054712647706) (lf 3514795)) (node (node (lf 3691175955) (lf 138554706460786) (lf 3691175955) (lf 3691175955)) (lf 12550824107) (lf 1892455) (lf 3457359)) (node (lf 19193348110) (lf 729161) (lf 62129722712109) (lf 3441021)) (node (lf 129204227498123) (lf 133605361344659) (lf 68727329415253) (lf 11677319203))) (node (node (node (lf 122887) (lf 16241279043) (lf 122887) (lf 122887)) (lf 12416622771) (lf 51133398229021) (lf 3473695)) (node (lf 963870385950048390) (lf 2072749) (lf 127008828350631) (lf 3391835)) (node (lf 811043) (lf 99740291233316286277107722) (lf 9298240007368016167116) (lf 100065222246416)) (node (lf 1450157) (lf 14832803989) (lf 9298276040562678857908) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 48934106488855) (lf 70926621024313)) (node (node (lf 95667176464518) (lf 16913031292) (lf 95667176464518) (lf 95667176464518)) (lf 1482901) (lf 12839492372788570325020) (lf 3227941)) (node (lf 10330428896601853558792) (lf 1515681) (lf 1071983720075411622) (lf 3244381)) (node (lf 10773348927599370633250) (lf 981896882577490058) (lf 16175194343) (lf 119856431841296))) (node (node (node (lf 79187223900077411688054791) (lf 128654538260526) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189333009) (lf 1777753) (lf 70926889558125)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 101167352135830) (lf 14967087265) (lf 3309875)) (node (lf 50029725442059) (lf 1745091) (lf 1080992019110461640) (lf 3391851)) (node (lf 88859811084653856798556166) (lf 5033746447) (lf 132507057856689) (lf 117657945423896))) (node (node (node (lf 109960827576454) (lf 136351656640566) (lf 109960827576454) (lf 109960827576454)) (lf 63225610018867) (lf 136903762043033) (lf 8658067569)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297241) (lf 8929260084949279064226) (lf 3178821)) (node (lf 981870491076804746) (lf 98531217821732469624815622) (lf 131407411962059) (lf 3178869)) (node (lf 32438747504683) (lf 63227757748243) (lf 134706483585203) (lf 13087506460))) (node (node (node (lf 918828892453707914) (lf 14630469699) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213598867) (lf 121510733373595) (lf 3391755)) (node (lf 100615582834835) (lf 1532085) (lf 1612345848116297766) (lf 3277139)) (node (lf 10805813393) (lf 13490512009) (lf 110016824881924623227781164) (lf 3441023)) (node (lf 6862972516324592599178) (lf 1744981) (lf 139104933028083) (lf 12483584058)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 1360113478899384334) (lf 1540279456911376406) (lf 13872528070710125068344)) (node (node (lf 1140957193) (lf 126458199326806) (lf 1140957193) (lf 1140957193)) (lf 31339772796951) (lf 14832853149) (lf 3309863)) (node (lf 101715631349911) (lf 1597507) (lf 62129454243881) (lf 3309923)) (node (lf 1876141) (lf 6241755211) (lf 16040911023) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 138550143057966) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 48934106505241) (lf 1711438235534524508)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 31339772813337) (lf 122060556402848) (lf 3473719)) (node (lf 3959644171) (lf 1745101) (lf 59930565173291) (lf 3244397)) (node (lf 127005875298439) (lf 925769) (lf 132507124957360) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 63225610002451) (lf 16711885001) (lf 3187075)) (node (node (lf 1677910035) (lf 133056611369066) (lf 1677910035) (lf 1677910035)) (lf 16711622809) (lf 860261) (lf 3293509)) (node (lf 1279072873654468628) (lf 1035945575462789314) (lf 1071986469458690218) (lf 3424633)) (node (lf 58827831894059) (lf 102158438020455122562727954) (lf 134156727763122) (lf 15369207836))) (node (node (node (lf 1140973575) (lf 1876163) (lf 1140973575) (lf 1140973575)) (lf 8929061900174174208146) (lf 999920078253867162) (lf 3424531)) (node (lf 118209782161559) (lf 16980074677) (lf 128108608643271) (lf 3408215)) (node (lf 10805780625) (lf 1663051) (lf 139104127639757) (lf 3277185)) (node (lf 1417261) (lf 7852499029) (lf 139104664576181) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 119311441748119) (lf 136905641107641)) (node (node (lf 792713258540826760) (lf 136353804124246) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501828630) (lf 16980353229) (lf 3408175)) (node (lf 7969822190145161576596) (lf 811075) (lf 66528037642281) (lf 3457383)) (node (lf 30239724216359) (lf 14832738507) (lf 8657969261) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 16174686383) (lf 12691900403601495457864) (lf 16980549869)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 14765719712) (lf 3359035)) (node (lf 50031738707979) (lf 1630279) (lf 1630362445917470762) (lf 3408241)) (node (lf 1035927981061849222) (lf 7583899665) (lf 64329148424243) (lf 136349643374616))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 92487031319405306755432466) (lf 1794139) (lf 3350935)) (node (node (lf 5838675991) (lf 136355548954736) (lf 5838675991) (lf 5838675991)) (lf 172627285393434) (lf 1908965) (lf 3244363)) (node (lf 157231907782670) (lf 598087) (lf 1941613) (lf 3375485)) (node (lf 102816082665643) (lf 133605361377491) (lf 68727597867123) (lf 133051376877596))) (node (node (node (lf 3154239499) (lf 15705071722) (lf 3154239499) (lf 3154239499)) (lf 7852171315) (lf 68725718605909) (lf 3359007)) (node (lf 963853893275631750) (lf 1482909) (lf 128108608413863) (lf 3539287)) (node (lf 319523) (lf 6107521035) (lf 139104396091565) (lf 9663963152)) (node (lf 1417387) (lf 14832836821) (lf 136905641074869) (lf 1876003)))) (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 1071952929991475342) (lf 999917878962176150) (lf 136905573990584)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 1827035) (lf 3522863)) (node (lf 1946378259) (lf 1859779) (lf 132506789404873) (lf 3211625)) (node (lf 56628540203047) (lf 1062970472097464460) (lf 8657969201) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 16174686353) (lf 14564384969) (lf 3129472)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639157) (lf 106994141352965631956762658) (lf 3506491)) (node (lf 120409073885339) (lf 6912925767) (lf 131407546245323) (lf 3359091)) (node (lf 7046832169) (lf 47834460741651) (lf 1666395641519685682) (lf 95667980976156))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 133602810945683) (lf 1558296054712582170) (lf 3547567)) (node (node (lf 5838659603) (lf 138555109113976) (lf 5838659603) (lf 5838659603)) (lf 12550824091) (lf 57731273482311) (lf 3490127)) (node (lf 19193315342) (lf 860233) (lf 68726792478797) (lf 3539325)) (node (lf 102816082649227) (lf 8043744303020015894674) (lf 68727329415221) (lf 11678277678))) (node (node (node (lf 385039) (lf 16241942642) (lf 385039) (lf 385039)) (lf 1482931) (lf 68725718605853) (lf 3490079)) (node (lf 1253401) (lf 2072733) (lf 1071984270166999238) (lf 3440987)) (node (lf 1368227) (lf 129207314784459) (lf 8855504637150434525356) (lf 102264245534736)) (node (lf 15906250925) (lf 16443416725) (lf 2039929) (lf 15436374118))))) (node (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 47834326425623) (lf 66527500640313)) (node (node (lf 95667109314694) (lf 119861129461846) (lf 95667109314694) (lf 95667109314694)) (lf 2007221) (lf 14832853205) (lf 3309861)) (node (lf 10330573011789929414664) (lf 1450145) (lf 1908841) (lf 3318163)) (node (lf 1417379) (lf 1053954476615417994) (lf 16175194287) (lf 15369109520))) (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 62125695688745) (lf 66526426882133) (lf 70926889492573)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 101167352037526) (lf 14967054497) (lf 3522869)) (node (lf 50031738724379) (lf 1679561) (lf 1117020816129425608) (lf 3441003)) (node (lf 88859811120682653817520134) (lf 183623408467982) (lf 132507124990184) (lf 119856968712216))) (node (node (node (lf 109961364447366) (lf 138550679928886) (lf 109961364447366) (lf 109961364447366)) (lf 63225878454323) (lf 16711885013) (lf 8658034801)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 12416622745) (lf 8929278099347788546210) (lf 3195205)) (node (lf 1286173) (lf 127008023060679) (lf 131407411962027) (lf 3252619)) (node (lf 58827026571307) (lf 63228026183699) (lf 133605898215603) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 14631329882) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 122610245066955) (lf 3457291)) (node (lf 118207768879251) (lf 1532077) (lf 1612345848116068390) (lf 3293523)) (node (lf 10805813393) (lf 15638143177) (lf 139104396091627) (lf 3473791)) (node (lf 8633859947400709554314) (lf 5973385299) (lf 136905641320661) (lf 1597475)))) (node (node (node (node (lf 1204363) (lf 16912449571) (lf 1204363) (lf 1204363)) (lf 1360112928808026126) (lf 1540278906820018198) (lf 13872528070709319761976)) (node (node (lf 10035244958226898321416) (lf 128657222615126) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 31339772698647) (lf 139103053766861) (lf 3326247)) (node (lf 101715094462601) (lf 581699) (lf 66527500755017) (lf 3342691)) (node (lf 1876149) (lf 761933) (lf 1080995317913796782) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 11879702701) (lf 66526426882073) (lf 1711438235534458972)) (node (node (lf 82814444134824463330082835) (lf 15705350250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524279136309) (lf 122060556402848) (lf 3506487)) (node (lf 6107127819) (lf 1876173) (lf 59930564976683) (lf 3309933)) (node (lf 819750800901554310) (lf 598033) (lf 132506990739632) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 119859250413626) (lf 2885902347) (lf 2885902347)) (lf 63225878437907) (lf 14564270233) (lf 3195139)) (node (node (lf 47830433718291) (lf 136355146301546) (lf 47830433718291) (lf 47830433718291)) (lf 1116994424628740248) (lf 893029) (lf 3342661)) (node (lf 1279072873654468620) (lf 963880284776317062) (lf 1071986469458493610) (lf 3449251)) (node (lf 58827026554891) (lf 133605092925651) (lf 1099011914909499570) (lf 126454307012636))) (node (node (node (lf 3154255887) (lf 15435874371) (lf 3154255887) (lf 3154255887)) (lf 1482805) (lf 999920078253801626) (lf 3424537)) (node (lf 118209782145171) (lf 12550774941) (lf 128108608643239) (lf 3424599)) (node (lf 1319065) (lf 6107537483) (lf 139104127639725) (lf 3309953)) (node (lf 3288703019) (lf 14564368595) (lf 134706483601589) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (lf 1071953480082866342) (lf 122609976631495) (lf 136904835801273)) (node (node (lf 792721505079378060) (lf 138552827412566) (lf 792721505079378060) (lf 792721505079378060)) (lf 1396146674501730326) (lf 14832738461) (lf 3440943)) (node (lf 7969822190145161576584) (lf 1630403) (lf 108807456308923179341512744) (lf 3506535)) (node (lf 56628003282983) (lf 15906480331) (lf 7584194609) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 14564384981) (lf 16980549853)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 66524279119897) (lf 1859683) (lf 3391803)) (node (lf 120407060603027) (lf 5839069255) (lf 1630362445917274154) (lf 3441009)) (node (lf 3825541159) (lf 1513271052548505616) (lf 63228563054643) (lf 138548666662936))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 51133398278171) (lf 3449251)) (node (node (lf 47830433718279) (lf 138554572243056) (lf 47830433718279) (lf 47830433718279)) (lf 172627285327898) (lf 1941733) (lf 3293515)) (node (lf 157231907782670) (lf 5973286983) (lf 68727060930667) (lf 3391869)) (node (lf 129204361732267) (lf 120410953375891) (lf 66528306159701) (lf 136349911810076))) (node (node (node (lf 122891) (lf 16107044931) (lf 122891) (lf 122891)) (lf 7852204085) (lf 51133398294557) (lf 3408159)) (node (lf 963870386017198226) (lf 2072757) (lf 131407143526599) (lf 3277145)) (node (lf 352291) (lf 7181262859) (lf 132507057627309) (lf 10939924496)) (node (lf 11611234445) (lf 16443449557) (lf 9150688575524852891828) (lf 1335397)))) (node (node (node (node (lf 2617368583) (lf 11677769774) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 972895731106496662) (lf 136904768684216)) (node (node (lf 3422724115) (lf 128657491050586) (lf 3422724115) (lf 3422724115)) (lf 100617327796375) (lf 1827031) (lf 3244337)) (node (lf 1946378251) (lf 11953940565911115726914) (lf 136904835915977) (lf 3228009)) (node (lf 56628003266567) (lf 614471) (lf 13577380161132188991536) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 128655075131446) (lf 40133852274697) (lf 40133852274697)) (lf 1080961229026328720) (lf 16711885015) (lf 1958111)) (node (node (lf 15944596496403) (lf 16913309820) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3522875)) (node (lf 120409073868947) (lf 5839052807) (lf 130307900334283) (lf 3391859)) (node (lf 7046897705) (lf 63228026200147) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 1558295504352788506) (lf 3383707)) (node (lf 3691175943) (lf 12550758555) (lf 57731273482279) (lf 3539279)) (node (lf 157231907782670) (lf 7047159881) (lf 68726792478765) (lf 3359103)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 68727597867093) (lf 12214255651))) (node (node (node (lf 96216999387275) (lf 16643981379) (lf 96216999387275) (lf 96216999387275)) (lf 16443154611) (lf 68725718556701) (lf 3522847)) (node (lf 48929945346069) (lf 16979959965) (lf 1071984270166999206) (lf 3473755)) (node (lf 1400995) (lf 120410282221707) (lf 9298226494919463764140) (lf 9664225296)) (node (lf 1417357) (lf 1761367) (lf 70926621122665) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138a46fc3d50831 0x1392470c30f062a 0x82a471c17502f6 0x1d8433a48e580de) (w 0x239e3a786968ceb 0x4c40ac48e98e26 0x1c4c3a7867891d7 0x23be3a7874c91db)) (q (w 0x1cde3a6874f0e6d 0x1d22478c4c109f9 0x182233ac15d0cea 0x4c442a48f38a12) (w 0x1d7c31e48f5913a 0x1d843af48f78cbe 0x1ad63b086b491f3 0x61436687070d0d))) (q (q (w 0x196438a48fb863e 0x1d2247fc4e911fb 0x240631e88f991f2 0xc742a5490391e6) (w 0x197433f49058632 0x19ae384866a920f 0x18f2484c19d0411 0x19f432d890b8ed2)) (q (w 0x1a6439d867a921b 0x244619a8408921f 0xaa2489c0cb0549 0x4c40ad49158326) (w 0x24660e6820a922f 0x246e0c082650031 0x94c34087510d41 0xa0c2fd46a1830a)))) (q (q (q (w 0x190c2f0862a923b 0x89c28a859e923f 0x248e487815a9243 0x169a492c27b04cd) (w 0x127425849278ace 0x24ae222861e9253 0x12ca496c2c70321 0x1fbc00c492f889e)) (q (w 0x197c3aa493190c6 0x24ce39d86da8cbf 0x114431049358ece 0x135426c88bb059a) (w 0x24de38486dc8c43 0x1be232bc6570d55 0x196c35e46f98ec2 0x24ee3ac86b69273))) (q (q (w 0x24e4380493d8cee 0x219c3f980189273 0x24fe37c87548fe7 0x250640888850031) (w 0x1f9642587e50031 0x250e18581fb0601 0x18f24a2c6550d9d 0x125425849478eca)) (q (w 0x12cc22784490666 0x125424883329293 0x25360d482169297 0x1a624a7c48b1251) (w 0x5c0a149518cb2 0x1fe400c49538026 0xc6c23447f98666 0x133c29949558632))))) (q (q (q (q (w 0x196c35749578996 0x256e33e829712b3 0x257626b84d90c75 0x19e44afc74f0ddd) (w 0x1baa4b1c40d12c3 0x195c33c49658ec2 0x19f44ac829892cf 0x197437a49698496)) (q (w 0x20cc3f0801892d7 0x25b639d87668fc3 0x8344b7c63d0d32 0x1a7632e869c92e3) (w 0x1b624b9c6f5041a 0x1d643ab46d992be 0x196e32d867c92eb 0x20b44bbc22f0321))) (q (q (w 0x55a4bcc8bf1022 0x1fbc0c8497b92c6 0x1b1418f47ef9116 0x22fc408819092fb) (w 0x61432a86889023 0x1a262f2861c8cab 0x6424bfc49f0c81 0x187426c89818bd2)) (q (w 0x13642e5498382fa 0xc5c18d8422930b 0x26260ef854e930f 0xb544c5c93b0d51) (w 0x17942e5498d8532 0x2646260854c931f 0x1bb44c9c7590df5 0x12aa4cbc45b132b)))) (q (q (q (w 0x8d446b49999296 0x179430c499b905a 0x267e499867a933b 0x2686448851b1119) (w 0x25ae358896b0819 0x1aaa4d1c8fd0de1 0xa1c0c846ab91ce 0x1ec2473c1fb0c3a)) (q (w 0xa8a4d2c7b70c8a 0x239c4d3c17d0302 0xc2c2fe84510c42 0x572473c2c102de) (w 0x1a6634c86590cf6 0x84c4d4c27d0545 0x5724d5c9a712ee 0x26be40d89ad92c6))) (q (q (w 0x269c0d489a912ed 0x23141e0889c92ef 0xc5c18e8504934f 0x26c628484e69353) (w 0x26ce3ee88190031 0x26d626984d90b91 0x169a4dbc6990419 0x5f40d949b98aee)) (q (w 0x215409087ce9377 0x1da63848768937b 0x24340ae49bf8cfa 0x135426c861a9383) (w 0x27161b385ac9387 0x153a39cc6590e71 0x16b24e3c1f50402 0x73416b49c98a0e)))))) (q (q (q (q (q (w 0x27360c582ce9397 0x1ae44e7c74f0e81 0x15402b809093a3 0x274e2aa85aa8123) (w 0x106e18b831b0835 0x275641b819d1139 0xc0232fc65f0e79 0x1d24307473d8502)) (q (w 0x276626b857e93af 0x83a3a5c9750e95 0x1d4432546ab8d56 0x614002868113b7) (w 0x277e0e381cf13bb 0x83a4f0c7590e7d 0x15542d349e3839a 0x279e1b4804493cb))) (q (q (w 0x192e326864b0009 0x18aa326c9750e69 0x7cc0f447358ba6 0x27ae3ac869493d3) (w 0x5f40d846b78d6e 0x21740e6882a8363 0x197632e86be93db 0x13a235fc5d50c59)) (q (w 0x134c26249ef833a 0x1ad43aa44c58306 0x196632c86ac8d6b 0x27c602d805d0aa5) (w 0x154a4f9c5550c55 0x275a4fac05700b2 0x142430749d78a12 0x27e62b3854c93ef)))) (q (q (q (w 0x18ea4c5c98b0525 0x27ac39f49fb8ace 0x27f609f846c8e7f 0x1aec4ffc73b0e51) (w 0x7d40fd82189403 0x196632c87149407 0x14da502c24b05a9 0x280416b4a07839a)) (q (w 0x1d643924a018a6e 0x1d043a787269413 0xb4a3a0c5b90a66 0x27ac3924a0b8cba) (w 0x27ae0ce82928e4b 0x283618c831b08e1 0x1b14371c7510dc5 0x1b4e3a886d2941f))) (q (q (w 0x26a508c48b0955 0x155c3174a1386d2 0x285e1f784aa942b 0x28661f783f10955) (w 0xf542384a1b8666 0x287e254841c943b 0x12aa510c74f0e25 0x12241994a238912)) (q (w 0x289e2448468944b 0x11b2514c3f50665 0x149c2d34a1f943e 0x10dc21e83329457) (w 0x28be2268332945b 0x12aa518c2410551 0xfc41994a33945a 0x187c14185f8946b))))) (q (q (q (q (w 0x121c5124a378c32 0x28ee217860c9473 0x19662738659052d 0x14da51ec5250c31) (w 0x137c2cf4a3f93fe 0x29064dd82a889bf 0x1e663d187990031 0xc2a521c21f0615)) (q (w 0x276c3624a458502 0xec362c31f000a 0x42c06180bf007e 0x9f4133403f8212) (w 0x16342c584c28213 0x90c12489dc93b7 0x18dc14385fa948f 0xbac174849a9493))) (q (q (w 0x186426c8a369497 0x293e25b85ca949b 0x29463c283b11141 0x186a529c2610551) (w 0x9841714a558a0e 0xaf40d982a294af 0x296e0fd830a94b3 0x130a52ec3f70c75)) (q (w 0xd841a744c389a6 0x29861ea841c94bf 0x11b4531c3f90b91 0xd8420e4a6587a2) (w 0x16244c84a678846 0x29a611982189323 0x29ae07780f10031 0x29b6238839508d9)))) (q (q (q (w 0x29be05b82dd0285 0x1742538c0d502b1 0x1d6433b4a7384c2 0x29de49e815a94eb) (w 0x5c42584a7985aa 0x18f447c860c94f7 0x1d8a53ec5d511f3 0x18f422c8a7f9326)) (q (w 0xf415c810a9503 0xdbc1ba86c4807b 0x2a0e26085c88217 0x29c4542c93d05ad) (w 0x10fc20e4a878242 0x11a402e83869513 0x259c0ae4a8b88da 0x8040c84a8d852a))) (q (q (w 0x2a3e30e863b0502 0x18222bfc3990afd 0xb8a548c5070ba6 0x155c29945498a92) (w 0x2a5628d85ac9527 0x29d437d4a978c7e 0x4c422e88eb14eb 0x2a6e31f84b09533)) (q (w 0x37454ec3bb0d89 0x2a7254fc40d0812 0x11241994a9d8786 0x111c5174aa1889e) (w 0xdcc091845c945f 0x2a96184861e9547 0x16b42d381fd0afd 0x1ca439d86fe8aff))))))) (q (q (q (q (q (q (w 0xdcc29c84590e53 0x2aa60908158954f 0x26c04b8027008d 0x18f44df815a9557) (w 0x1d0a556c07d137f 0x2abe38085b90e12 0x17ea558c2610b95 0x64430f8ab38ade)) (q (w 0x174413f81af0536 0xd8c1ee84ff0b92 0x15341a78a5f0652 0x14a252fc4c10c7e) (w 0x179c0c88ab58ad6 0x187455a4ab78bde 0xfbc12c829b0322 0xccc55b85c90b96))) (q (q (w 0x206424f83dc956b 0x9fc55981909573 0x147c55c85c90ba2 0x14140d78ab50652) (w 0x206441087dd09fa 0x297a559c4c10c7e 0xe0c1c08ab3093e 0x20843ee85530a9a)) (q (w 0x3c260863f1032 0x78c2f7826694bf 0x130452f85c90ba2 0x1e6a559c00f0fba) (w 0x32c069841f0876 0x2ad612085cc8877 0x256614a89590de5 0x5b408a83fb0969)))) (q (q (q (w 0x271c4964ab98892 0x174c55a492d8c7e 0x1d24357860d052a 0x1bac37987610e12) (w 0x206c19e842f081a 0x2acc41180d3093e 0x1bae409879b056a 0x2ae255ac90d02b1)) (q (w 0x16b4413492d925a 0x11255cc63f0762 0x24b641087dd125a 0x5644b3c9670529) (w 0x1ef42e681230482 0x44c15580c707fa 0x159c41640c7822e 0x2af603889c09577))) (q (q (w 0x24b4063816d0ef2 0x3c07d80e30892 0x206c40e86eb1026 0x15ac0c840c7893e) (w 0x187451e827b0dd7 0x186c1558294925b 0x1abc38b84e30a0e 0x204c20686f30e12)) (q (w 0x3643cd4abf8482 0x206c19e8abf0896 0x12dc49684250872 0x1f742f385c90b9a) (w 0x2afe41188131042 0x191c3218abb104d 0x2aec24e80c69577 0x31e5598abf1056))))) (q (q (q (q (w 0x2ace205896102b9 0x179c21c892d0b99 0x258e4b18158957f 0x2a74085838f08b9) (w 0x179c5418abe9583 0x78e0f18a56957f 0x17240ed85ef0321 0x20843ee84c114be)) (q (w 0x1734517892c83b7 0x20843ee8ac38bce 0x76c562c819065a 0x13a428881a2958f) (w 0x1c3434684bf09c6 0x37400286510e0e 0x19fc389815901c2 0x1dac3b286c30e9e))) (q (q (w 0x127440e863d0262 0x16c440f87db102e 0xcf440a804b0a56 0x78c563882b1036) (w 0x76c411849f0512 0x271c0c84ac7818e 0x9842e68ac98bde 0x1c1c3464acb8c7e)) (q (w 0x140dc81a30ca2 0x38406e84e909c6 0x19f43a788eb0e26 0x242c31e87090eca) (w 0x127440e8acb102a 0x20843ee87db102e 0x154c25b82890096 0x206c19e863f00b6)))) (q (q (q (w 0x127c56381db1046 0x2b0c415404b818e 0x76c02580c79576 0xcb440c88210fba) (w 0x76e3b1863c8097 0x18ac346c7570eb2 0x20ac4168abb1587 0x17242e985e70bd6)) (q (w 0x12e2aa804b0a7e 0x1bca29fc0671381 0x10343b4c63d0ed2 0x364565c33d158f) (w 0x208c212844b0f36 0x173440d84c1125a 0x20842f38abf0b92 0x1504171444b8fba))) (q (q (w 0x46c2a0c91b0ba2 0x24344758159102a 0x12841a8881d0876 0x23aa21dc8190096) (w 0x10ac5604abf921a 0x1034207807700f6 0x19fc37d86ef02be 0x1d9436187590e9e)) (q (w 0x38c098876b0ec6 0xcf424e881d0c7a 0x1f6c40b8541102a 0x6404e83e5103e) (w 0x208c41587dd1032 0x11e454e409d9036 0x1dc03d842b0c52 0x57c206840f0eaa)))))) (q (q (q (q (q (w 0x1d7c33e86f30ec2 0x38c485863d0e12 0x20b419e849d103a 0x2dc2e685d30bd6) (w 0x10ec40d809d0236 0x207c3ed88171046 0x206402580190aaa 0x276225882b0fba)) (q (w 0x154c48d81f903c9 0x31a21dc63f0ba2 0xcb440c88210fba 0x29ac1a8841e818f) (w 0x10bc379840c883f 0x394485879b0e12 0x6413180bd0196 0x2902072c7dd1032))) (q (q (w 0x206c19e80e50162 0x179c1fe882b083e 0x204c13185cd07ee 0x130441180c7013a) (w 0x206402580190876 0x12741c2409d8fba 0x12c196809d1032 0x27617987bc8097)) (q (w 0x1d8a072c68d0c51 0xc7a179c7570eb2 0x1bac41343fd8d9e 0x10ee0718ac6883f) (w 0x107e2718509083d 0x112e41087dd1591 0x173425b8259083d 0x1d3c389844b0b92)))) (q (q (q (w 0x20843ee863d0eca 0x80c2498064883f 0x5b40208093096a 0xe9c03380710ef2) (w 0x10bc1e1879b0216 0x103420784250856 0x242c38486dd0de6 0x207420f881301c6)) (q (w 0x127c40d833d093a 0x1f6c40b8ac51056 0x18fc1f2832d103e 0x208c025801b000e) (w 0xcb440c83848083 0x12c0038041093a 0x107e01b84fe8083 0x13042e48ab709fa))) (q (q (w 0x112c06380408897 0x20843ee863f0096 0x18f44b687148083 0x31e284804b89c6) (w 0x1bac51e444b904e 0x19f629d86408a83 0x1c2437946cf8b92 0x38403d815e8dbb)) (q (w 0x18f4179862e8dd7 0x1bce23e87bc85e7 0x1c561fb83f90955 0x1daa3abc16d0965) (w 0x18f416c896d8cba 0x1ac636186b094d7 0x2ade31e82950ed6 0x1ef2560c0d9056a))))) (q (q (q (q (w 0xd420e4ac58246 0xfdc2554ac78832 0x2b3602087149593 0x1b3a33ec67d0ba1) (w 0xc2a020c041159a 0x1d3c37e4acd8556 0x1094255474d8e9a 0x20845178a3c959f)) (q (w 0xd4420c4ad19032 0x10fc51e4ad3958e 0x2b5e21f84aa95ab 0x1d3c37780d50819) (w 0x2b663cd863d0eca 0x206c2128451067a 0x9fc2fd8ad70956 0x2b6e41686451042))) (q (q (w 0x1b3a56ec41d1035 0xe64411882715b6 0x2064199856d0ad2 0x26ea367c0411042) (w 0x2b6e15182a50066 0x103a33ec6cf0cf9 0x1bbc314815908ae 0x1b0c3a787550cfe)) (q (w 0x1d7c3b587650ec2 0x29aa22bc0e30c7a 0x204c13088150262 0x154c2e981c308ae) (w 0x2b6233fc2410b92 0x208451e842508a2 0x2b663b3863c8d9f 0x170c36780c71055)))) (q (q (q (w 0x209c322867f096e 0x247456d40c79046 0x174c22b88131302 0x206c19e80c70b9a) (w 0x1f7433e863f093e 0x19142b883970aaa 0x208c2b6882d104e 0x206402083330ad2)) (q (w 0x127423440c79042 0xe641cb80c7103a 0x208440c80410666 0x174413f8190818f) (w 0x15c406384c10b92 0x20843ee80410666 0x38c0ac40419032 0x19f61cc84aa818f))) (q (q (w 0xfcc51e467f8666 0x183a367c333145e 0x2b7e15a89819202 0x2b861d88a7b0ef1) (w 0x2b82571c3b10ef1 0x286a572c8270732 0x10457288211032 0x2b942b48a1a95cb)) (q (w 0x286e02088191042 0x12dc572c50909c5 0x109451e85cb1056 0x1c4c31584090ba6) (w 0x1d843a787550dde 0x2ec31e875f0eca 0xcb42b683dd105a 0xee42aa88191042)))))))) (q (q (q (q (q (q (q (w 0xcf424e88270082 0x208c50d849f1036 0x12d40b6877895cf 0xc1c25a4ab99572) (w 0x1024217879b1572 0xfc441585230ed2 0x2b9c19986cf07de 0x1041dc88191042)) (q (w 0x286c24f881b067a 0x15b436745239046 0x2aec322882b105a 0x206441088270a46) (w 0x257c20545238082 0x2ae625b804a8d9f 0x186449685070b96 0x2b9e3b48408925b))) (q (q (w 0x42c1d3815308bd 0x1b6c20780e101ba 0x1d3c39d86fb0dde 0x1d8c3b287670eb2) (w 0x1d9e0b784b48db7 0x2b9c21586db0c79 0x205c19e892d1056 0xee440f87dd0fb6)) (q (w 0x20741f983ef07ca 0xccc1e7881b07a2 0x208440c85230ad2 0x1502496c8230082) (w 0x2aec415861d0592 0xccc1f783f3125a 0x20843ee85230ad2 0xa92291c0411032)))) (q (q (q (w 0x16243204541816a 0xccc2b88190925b 0x154a55dc3f30bd2 0x9642e54ae983ca) (w 0xfc45474aeb8bd2 0x15b42f2833307de 0x1b26364831e951f 0x130405d8abb0b95)) (q (w 0xe140038a5e9577 0xcb42c081f90aa6 0x115424f8abb07ba 0x2a3c29185890982) (w 0x1f7441088190082 0x127440e4a5f9436 0x286e50d8a5f151f 0x13f427f8037069d))) (q (q (w 0x13f255dc50714bf 0x104c33f4aed8a52 0x20644108417079e 0x14a452f44178082) (w 0x286c5768819082e 0x208429184c10b12 0x19fe28d8618882f 0x141250dc38515d1)) (q (w 0x286c003834f035e 0x13040c8825904b6 0xf3c1f985cb0b12 0x15ac2b4833307a2) (w 0x206441087dd082e 0x10629184c10082 0xad420bc16f0f35 0x179431d45239026))))) (q (q (q (q (w 0x2ba621f8ad29437 0x4c416c4aef9032 0x2bce16282a695e3 0x286a577c49f15dd) (w 0x2084322882d1296 0x5c42594af59032 0x10ec57cc42515ef 0xec43bc8823067a)) (q (w 0xdf45134afb904e 0x286a57ec81d144f 0x117257fc82d092a 0x38454f810b025e) (w 0x102420683c30776 0x1bbc3b187590df6 0x1de457c87650e9e 0x1f6c40b83b1075a))) (q (q (w 0xcf44138389103e 0x209c57a863d1046 0x59c3bc4a9f8082 0x2c061d884b115f3) (w 0x2a7c239847d0f7a 0x208440c8333104e 0xccc57e8aef1036 0xccc57f88211032)) (q (w 0x2a7e02088211032 0x115a57ec4b709c5 0x1c3425f84e30b26 0xeb418f86cd0e0e) (w 0x1bbc389840f0776 0x1d9451e874f0ba6 0x38c21d863d084a 0x1e6a22bc33d0a56)))) (q (q (q (w 0x2c162068b0381aa 0x1172583c42508a2 0xdb440a8b098262 0x2c2e31f854b14e6) (w 0x2c2c25b859309c5 0x1d54409833d0c52 0x1d6437d875f0ec2 0x1d943a787130ec6)) (q (w 0xec457c84b49617 0x11cc23e87bd15f3 0x28f42e98b0b161b 0x1d943a786ef160e) (w 0x205c19e84570c7a 0xe242d8881f0fb6 0x206c41088190666 0x1044138af515de))) (q (q (w 0x2a7c5478a9f1046 0x2064199804115fe 0x1b3418f44579042 0x2bbe25b85c8953f) (w 0x1c4c47984e30ba6 0x1d943b0874f0e92 0x2bfe28486470ebe 0x17242e8827f0bf5)) (q (w 0x2bfe57f863c9617 0x2c464158b0f8c8e 0x1a3a589c823104e 0x68c4a2c31f128a) (w 0x183c27285df0572 0x1d3c3a4871311e6 0x18f43af87650ec2 0x207c3ed881715be)))))) (q (q (q (q (q (w 0x12dc41585090c8e 0xd0441086231616 0x208c4138b130672 0x2b4c21284410f36) (w 0x208440c83330712 0xcf4025475f88ae 0x209c41585090c8e 0x188c58584b71046)) (q (w 0x1d7c40d882108ae 0x1d8648086088ebf 0x18ec2e98ad3084a 0x208440c80411296) (w 0x115c41585090c8e 0x1d7c4168823104e 0xcf45678b109203 0x20b4480881b1296))) (q (q (w 0x208440c88230ebe 0x12a3afc82708ae 0x1b34383870d097e 0x2c3c2158427063e) (w 0x207c3ed8817067a 0x191c1c4852b0b62 0x208c413882b0a12 0x115c3af849f1036)) (q (w 0x12e41088190666 0x138c27481b90a31 0x115e2c186408373 0x17a4366c27d0b99) (w 0x1f742d5823b0322 0x160c41080410ebf 0x27440a49018096 0x28aa04ec1310246)))) (q (q (q (w 0x160c41080411202 0x7cc2d5404b8096 0x2c3e24e86409203 0x283c18f4b118b06) (w 0x1c02589c3cd141f 0x115c51e47018e12 0xcb440c8821145e 0x11c2384c04b0bce)) (q (w 0x25b431e4b158282 0x2406480854e92db 0x2b4431f88210ebd 0x10438485e7065a) (w 0x240c41347098096 0x2b462c18a2a8ebf 0x208a58bc44b1045 0x1c54025475f8ebe))) (q (q (w 0x2c6e21b804a9633 0x160c413833d15fd 0x206c32084251046 0x2bfe384882b1636) (w 0x208c40d833d0895 0x160c2e484b71056 0x2c64384881915a6 0x2b4a225c64115fe)) (q (w 0x17c1c24aff886e 0xb5258cc54d0a96 0x2b944134b1b92da 0x124431d4b1d9046) (w 0x190c41685eb163f 0x208c19e8b169643 0x2c6425b8a2b162f 0x20ac40c8821093a))))) (q (q (q (q (w 0x112c196881b0c7e 0x12c384882b1642 0x2c84225849f0082 0x10402587091056) (w 0x112e21284b28097 0x1c2631e8a7f08b5 0xfd42594a7f824e 0x252c31d4b218962)) (q (w 0xb6c0fa81e49647 0x2c9e24e84aa964b 0x16242a5805f1649 0x12c4c884c10ba2) (w 0x169a025c7dd0082 0x18fc50c4b298a36 0x48c22d4b2b8096 0x18f43b187590df6))) (q (q (w 0x2cb60c984e48ec7 0x204a597c63f0955 0x24d431e4b31854a 0x2cce212875e926b) (w 0x2bea0d9c1b30551 0x6cc40985830c7e 0xf7400480b50176 0x12c40c87dd1656)) (q (w 0x11cc3b141b39036 0x1de23eec4970f7a 0x56c0388afb82e2 0x1bec3ac86771657) (w 0x1ef4091845b0df7 0x11cc1dc8762966b 0xf3c19984970f7a 0x20740d988211032)))) (q (q (q (w 0x1c40ad41b38096 0x2b8259cc123166f 0x160c0d988270c7e 0x288c2128ae68367) (w 0x206c1998ae1867a 0x20840d983d507a2 0x208c02583b91032 0x191c41541b38c7e)) (q (w 0x209c0d98ae795ea 0x1de20d9c0410b06 0xb0c30e4af580e2 0x1042e38b189677) (w 0x2cf602588190366 0x1c4c204835f09c5 0x1b6c3b2874f0dde 0x172c25b833d0c7a))) (q (q (w 0xccc1f283f3167a 0x208440f87db102e 0x206c02583b91032 0x13121f2c81d1046) (w 0x60c26144c5863a 0x9b60c0826c8987 0xf720d7c17d035d 0x13642fb43dd8636)) (q (w 0x17e626c85f88bef 0xd32263c183098d 0xc5c1a7434d862e 0x9ae0c0826a869f) (w 0x7921f0c31b07c1 0x5fc0f441e582fe 0x79e0bf81e683d3 0xf7a1c2c3190709))))))) (q (q (q (q (q (q (w 0xc6c1f143df8636 0x6d60be81b487c7 0x9a21a8c31706a1 0x60413342698302) (w 0x1b6e26c891c84cf 0x7aa2fdc4d90bf5 0x135c2be41eb82fe 0xe1e18c83868afb)) (q (w 0x14a2377c4d50a49 0x135c2c0452989aa 0x15ee26b857a8b03 0x2492293c4d50a4d) (w 0x128450e47138302 0x24760bf89e88ecb 0x2922492c18313b5 0x127c56b49db87f2))) (q (q (w 0x28760c08b2493d3 0x145a479c64711e5 0x13442f14517899a 0xd1618783448bc7) (w 0x74a1bdc31106f5 0x133428c41d382ee 0x9560bc82548a33 0x942129c17904a5)) (q (w 0x5d40d1425182f2 0x159626785648347 0xf221e6c3130799 0xc4c1e543c98626) (w 0x69e0ba81a68797 0x12f20d2c1750349 0x5ec25d44bd82f6 0x12fe0bd84be8977)))) (q (q (q (w 0x422490c6471241 0x5e435041098302 0x25de18189768d43 0x287a524c18914b1) (w 0x5dc4ef4a1f8942 0x42e188810a93bf 0x64252cc3131539 0x1944002400b8016)) (q (w 0x194e32980048ca3 0x92002c64f0009 0x198c012464f8cc2 0x19863338052804b) (w 0x2ba029c66500a5 0x1a040c240af8cda 0x199634181848cc7 0x612333c6850309))) (q (q (w 0x1a440e041858d0e 0x9e635382788383 0xc7a336c6c7063d 0x1dac31e431f8d96) (w 0x1a063b686488c7b 0x19c2324c76f0c91 0x1d6402946718eb2 0x19be3a7866e80a7)) (q (w 0x2ba327c74f0c9d 0x1cec33040af8e9e 0x19ce36186728cc3 0x702012c6c30049) (w 0x1b0c13c41c18d86 0x1a0e3a8870a84f3 0x12342c7510da1 0x1d4c33240058ea6))))) (q (q (q (q (w 0x19b63a9866c8ccb 0x199a343c7470e3d 0x1d1c36446678e8e 0xc7e398831e8d23) (w 0x1b9a353c7070dad 0x1c1c32846c38e0e 0x1b1e3838a9e8ca3 0x194a347c6c10d1d)) (q (w 0x5f400c46538d82 0x6260c4801882fb 0x620c1c1830031 0x5fc00c417382e6) (w 0x6060c0801882ff 0x620c3c1870031 0x1fdc00c46c18fd2 0x1b2e3fe80188d93))) (q (q (w 0x62368c8090031 0x1eec00c46d7900a 0x1c1e40680188dcf 0x62385c8010031) (w 0x440c840198eee 0x5600a81908023 0x12f20c8c7eb0321 0xc5425d44bd862a)) (q (w 0x12fe18a84be8977 0x12ea25ec4cb0979 0x132c25f44bb8996 0x1c7e18e84c2897f) (w 0x2492263c4d3098d 0x13644ed473189a6 0x60e18e81828e77 0x1b020b9c7e702e5)))) (q (q (q (w 0x21ac364430d861a 0x64643681908d83 0x1b42364c8710d95 0x21e436b46cb90fa) (w 0x1b5e3e286e68da3 0x1c2a373c8810e0d 0x1e0400c470790ea 0x1c2e18189aa8033)) (q (w 0x138a3a3c4d70015 0x12dc06c840f1346 0x2c643cd8813067a 0x187428382cd0586) (w 0xf94321882b0c32 0xf441f783b90366 0x20b441183cf1036 0x12c19983f31646))) (q (q (w 0xf9641088190082 0x18644158a2b1639 0x102427184250a0e 0x12dc4a3895f1442) (w 0xee402088210b96 0x1d3e411804b0366 0x1b1a3a8c1b30c81 0xe9a3a9c42b084e)) (q (w 0x1d6622f840f02a6 0x2b644c9895f1266 0xdb43b5c1db128e 0x1043a785c10a96) (w 0x2ec40e81b30772 0x12c1f2832d07ba 0x1d4424f881b067a 0x17a400a474f9046)))))) (q (q (q (q (q (w 0x12dc2a685cb03e6 0x103c37888fd09c6 0x26ec154881301c6 0x16ac51585a70a0e) (w 0xcf43a78ae7104e 0xf7400480b50176 0x20843a8849f1036 0x208c02583b90082)) (q (w 0x2c3c0d983e5065a 0xd2c1ee41b38366 0x6ca1f2c0bb0302 0x7d400a474f925a) (w 0x14140d782a50506 0x2d405d834f0b96 0xe1419683dd0012 0x17c3a7849f093a))) (q (q (w 0x13044c885890a96 0x2084020804b0366 0x1d3e09382d48367 0x6cc40c84c30b91) (w 0x208419987150ea3 0x20841998a191032 0x2b242e447159032 0x4400581808edb)) (q (w 0x1e6c0988a708edf 0x125c258877782c6 0x196c49d874f0f7a 0x12c23ddc90b03b6) (w 0x1d3c3de87e9892e 0x12c23f5c1db1276 0x34c55b47f788e6 0x98440982b50ffb)))) (q (q (q (w 0x1fac40a48018482 0x12cc220879b1002 0x2ec1ee8241103a 0x1f7425547eb865a) (w 0x148c3fe47dd8772 0xdcc22f47fd9026 0x2054402c1311003 0x242c38087fd04c2)) (q (w 0x1f74220879b0482 0x172c05d83dd0fd6 0x6cc41288190986 0xee440e8715065a) (w 0x49c3de47dd8ea2 0x1fae239849708b6 0x76a3eec7dd1055 0xdcc54047fd9326))) (q (q (w 0xee425584731013 0x204a406c1b3104a 0x1b7420580d91482 0x2405a80bb1216) (w 0x114440d83dd0f36 0xee44068425087e 0x1c5419687dd0ea2 0xe642d54751903a)) (q (w 0x209c2b98b228fbb 0x20643218647105a 0x1c4546480d9042 0x1e6c40980d3124b) (w 0x5c40b782c30ef2 0x187415584b30482 0x130c2e5880d1056 0x1c543a881b31032))))) (q (q (q (q (w 0xf7405d85ca9347 0x20ac4d1843f1357 0x130c3a885c9101a 0x6cc38a832d1032) (w 0x2c2c24a84aa8ea3 0x2064261832d1042 0x16ba4d1c1b30e2a 0x182428389db860e)) (q (w 0x2ccc2b988f70e92 0x208458584950962 0x1c5419688190986 0x109441585d30366) (w 0x23ea4d1c7511346 0x18b2540c50f0a22 0x2a76239868d8d1a 0x268c2f2882d0ba6))) (q (q (w 0x14ca54fc4ab0ea2 0x29640c283790abe 0x684270833b0d8e 0x10341dd81b7055a) (w 0x3642058ab70532 0x1b7435882611026 0x242c31e88151412 0x206c3cd87bb03b6)) (q (w 0x2a7c212843f08a2 0x205c40f85d10482 0x208c40c84c30fb6 0x209440e87150712) (w 0x268c2f2882d0366 0x11cc316433b8ea2 0x2405a8a4089c3 0x268e0fa81e68f77)))) (q (q (q (w 0x3c05c8a9f85c6 0x252c54e882c95af 0x12ac2e988211032 0xa942914b258ea2) (w 0x23dc3a4860d0556 0x109456b83dd082a 0x1714196873b0962 0x174c592882b0676)) (q (w 0x2cce38a81b30ea2 0xee40ed89931009 0x209440e8b33102a 0x204a599c33b0366) (w 0x1b7420580d90f76 0x206c1ee879b1216 0x1094599843f08a2 0xcec1dc85c5164a))) (q (q (w 0xcee3a88715065a 0x2054098807114f1 0x17443bc824105d6 0x190c416849514f6) (w 0x1c5440c84c31056 0x29d45384b258366 0x5bc3cd81231546 0x125c3de84730966)) (q (w 0x12a452d876e9667 0x208440c8b330c2a 0x34c03889ae9667 0x5bc3bc84250f36) (w 0x2ccc2588a7b0956 0x994574881b067a 0x209453985d11026 0x6cc40c84c31046))))))))) (q (q (q (q (q (q (q (q (w 0x2b72599c7150bd2 0x2b765548a710196 0xb5c22e852f0c61 0x2cf649d899312ea) (w 0x12cc0b78add0f35 0x1854254894295bb 0x49c59e867715ba 0x209423984970f7a)) (q (w 0x2b7640a882d0ba6 0x29c423e8b3d0ced 0x5a43cd87bd0262 0x27a4258881b02de) (w 0x20b4599881515ba 0x209459285e90bca 0x2b762e987150366 0x117c592ca7502b5))) (q (q (w 0x2054098837300e2 0x125453d877905d6 0x2cce4158643105a 0x1de409180711649) (w 0x125c0b884590f7a 0x27a41b984b308e6 0xcb456b83dd087e 0x2cfe1dc8825103a)) (q (w 0x94c5a0c6510d49 0x27c13980d301a2 0x5bc0a6879b1532 0x49c3ed88170966) (w 0xf7452d8014813f 0x27c21f86150952 0xb5c31881d10a5e 0x19cc32e87550e9e)))) (q (q (q (w 0x1ef438186f9024e 0x208423984970fd6 0x174c412881d065a 0x102a04fc82d0772) (w 0x35423e8b3d0dda 0x10943cd87bd0262 0x12ac40d816f02d2 0x205404f89e90962)) (q (w 0x17a42f2882d167e 0x2b741dc85c51666 0x16c43a885d30676 0x207438a81b3104a) (w 0xb740a88142813f 0x29c2139c5d1016e 0x12c219dc90b0cb6 0x29b4234837f04e6))) (q (q (w 0x1d4624488190986 0x10223f5c12105a9 0xee45704a99867a 0x1d4441183d51036) (w 0x1d460d98715013e 0x1da456ec0d50815 0x11a41bf82728ed3 0x5bc22983d514da)) (q (w 0x206426184b10956 0x27c244832d0366 0x8ec00542738e2a 0x60457388270b5e) (w 0x17a4308837f072e 0x17242e88469016e 0x2b86410881914da 0x354599c07102b9))))) (q (q (q (q (w 0x241c53d8779167b 0x2b841dc8add0dea 0x1094228881b0f36 0x1d4413984ab13d2) (w 0x12240d988190986 0xe9a04fc715013e 0x48c06342738db2 0x209c2b98a2a8db3)) (q (w 0x1d461f88a628e2b 0x298e2e583f30ba1 0xfdc0388afb0969 0xee449985c9074e) (w 0xdcc3a8876b15b2 0x2a8c3de4ae1867a 0x127440e8473092e 0x20ac579879a95f7))) (q (q (w 0x204c06580d50326 0x10ec20684e70c12 0x1ec52c835b06ba 0x17241d385d300ee) (w 0x1d2449988fd0dba 0x23dc56c890b0772 0x2b8419983890ed6 0x130c3ed881f1042)) (q (w 0x206c19e83731032 0x127440e8823093e 0x2b860d98825013e 0x179c41686431055) (w 0x24e416a4af38bd6 0xbac04e881508be 0x249259fc643105a 0x5c4409877901c6)))) (q (q (q (w 0x187425a82ab0586 0xee41f78b3f1056 0x298c1208af30b92 0x130c41083330ea2) (w 0x127c40d83731032 0x209404f849d103a 0x2bd2492cae10366 0x16ac57ac3a7047a)) (q (w 0x2b9c37f88271266 0xdcc31f839915f6 0x6cc412849d103a 0x27c24f881b067a) (w 0x2cfe57089251046 0x17f432387151615 0x56a38ac32d1042 0x48c5a1c3a7133e))) (q (q (w 0x5a43bc87bd00e2 0x24cc57a4b4582e2 0x2c1c30886f10b5a 0x19144138b45096a) (w 0x1c5441585e5105a 0x18fc40c84c30b92 0x209424e881d06e6 0x127c40d833d0366)) (q (w 0x2b844928823013e 0x265422f4715967e 0x20540718131081e 0x2ec3dd8ad71026) (w 0xcb438a83b907ba 0x20741b9833d124a 0x27c24f849d1036 0x27e0d988251046)))))) (q (q (q (q (q (w 0x209c38ac5850c81 0x27fc570ca93124b 0x12dc416837315b2 0x12443a88825103a) (w 0x2b844164af5890e 0x27fc2998555163e 0x2b241b984b715b2 0x2bd44128a8b103a)) (q (w 0x27c40c88210666 0x7f44ec4ac98366 0x2b62570c5a70b5a 0x20944138a9313fe) (w 0x2bd4564876c960f 0x27c40c88210666 0x8042be476d8366 0x285c3b6457d963e))) (q (q (w 0x2064410833315ea 0x194a3b6c1b3013e 0x2b260ae80e101ba 0x1b1257ac5e70cfd) (w 0x2a8a59fc33f066e 0x124c3de8b478ffa 0x11f45514b4988e6 0x2d2c0b487bc9697)) (q (w 0x2d240ed8993096a 0x207440c88210666 0x6cc412876d093a 0x14cc1dc8aee9693) (w 0x76c4c98a0908be 0x17ac58f809d0aaa 0x20841998b49105a 0x127440e83731032)))) (q (q (q (w 0x17ae0d988250eda 0x2054577c13105a9 0x2b0449d881304c2 0x1e6c415824103b6) (w 0x112451783f70b9a 0x206c40e85eb07de 0xccc3b6849f093a 0x2b8a2f5c8211032)) (q (w 0x1bec551476d82e2 0x1ef423984b30246 0x20942f584ab092e 0x1ff457d46fb8366) (w 0x2c7e23e8b4695f7 0xf7255dc4b71575 0x2bec4124b49816a 0x2d3606a8abc95f7))) (q (q (w 0x59c3cd8b4f8ef2 0x12d458f87bd02c6 0x1bec24f881b15f6 0x1bee0d988250bd6) (w 0x2c7c3de84971601 0x1c3a57dc825104e 0x59c2584b018ca6 0x17aa5a9c49716a3)) (q (w 0x18aa57dc1b315f6 0xee4488464d8c9a 0xee419a876a9223 0x2c1c25b8b0b15da) (w 0xdcc40d86231042 0xf742e44b55904a 0x4ac3284b57802a 0x1dc03d8a710e1a))))) (q (q (q (q (w 0x2c1c4e0865b097a 0xdcc3ed88171216 0x11443cd80d5104a 0x18fc24f881b16aa) (w 0x27c26d85b115f6 0x1bec0d985eb065a 0x1ba632986e895f7 0x2d5657d8715013d)) (q (w 0x4400a800b1365 0x2d661dc85cc9367 0x4c416a845f0482 0xba417a88150bf6) (w 0x2d6e0ed893b1326 0x1c4395890702b9 0x12dc3bc80d50a66 0x297c11e879b0aaa))) (q (q (w 0x146c54b84510b4e 0xdcc40d881916b6 0x188c37d8b1f0f7a 0x2d5424f85eb065a) (w 0x209404f8afb0b0a 0xcdc52c46fb8366 0x102c206807b00ee 0x5bc2584afb82ba)) (q (w 0x186c2758b5696ab 0x179418282f70c82 0x2d5e15a88f889d7 0x29ec3bc83b11249) (w 0x20b404f849516b7 0x23ea5aec5eb0df6 0xb5c1f482710392 0x117c0df851305aa)))) (q (q (q (w 0x23e4304881508ba 0x2c8c2e982eb013a 0x205c40f88211032 0x20ac1b983890fb6) (w 0x1d240ed89931276 0x17ac37d882d11ee 0x297a5afc1b3104a 0x155429984b70a52)) (q (w 0x27c40c842516be 0x76c50483730c7e 0x6cc4128b5d093e 0x48c5384b5f904e) (w 0x5a43cd87bd16c3 0x2a442d34b6382de 0x10945af85731646 0x208440c8b63096a))) (q (q (w 0x20ac40d863f092a 0x242c47b87490cb6 0x2d7437d882d093e 0x9045274a918bd6) (w 0x24ec50482d50a66 0xbac40a8a710cee 0x12d4228879b149f 0x20941b9849f1036)) (q (w 0x179404e85550366 0x12545488a1b16ba 0x2d7e37d882d0bd6 0x129c5b2c3050c39) (w 0x2d7454885e516be 0xbca37dc6fb105a 0x209441382f38aae 0x2d763fe845c9523))))))) (q (q (q (q (q (q (w 0x1b3a5afc51b0afd 0x27a367c679085e 0x2d6e24e848916b6 0x169a5b3c3b90815) (w 0x2d6c40e4b698b0a 0x11b22f5c5eb0df6 0x1bee205811b0772 0x196c36e80d514e2)) (q (w 0x109424e8b5b9216 0x1e6c24e84890956 0x12244f44b6b88a2 0xbac008814296db) (w 0x20aa0a8c15105ee 0x1914321882715ea 0x2dbe1fa8491105a 0x209c2be857b15cd))) (q (q (w 0x20841998af30366 0x2bd22bdc5eb1032 0x1c542bd4af5888e 0x2bd4415457b813e) (w 0x2dc63228643104e 0x293c3cd8aa10ecd 0x127c40d8373013a 0x2c8c2aa88250af6)) (q (w 0x20b45798b6f0366 0x2064410833316e2 0x20722bdc09f0bd6 0x15f42c2857b161e) (w 0xccc5798b71105a 0x27c0d988211032 0x2d7c415457b8bd6 0x20b441386430b0a)))) (q (q (q (w 0x20641cc894b15ce 0x15ec04f81b31042 0x191c492457d8bd6 0x11bc1ed815095e7) (w 0xe5c2bc84eb08d2 0x20843228ae7105a 0x2bcc415843f065a 0x15f4255809f0962)) (q (w 0x27c49285eb0af6 0x17b417d89b282a3 0x2084321880d105a 0x1d9a275c5eb0af6) (w 0x274527879b08a2 0x2b9c41685550bca 0x206c2be85eb0c8a 0x127440e8373093e))) (q (q (w 0x20ac0d9882502a2 0x35457d45eb89d6 0x12d421284510f36 0x1c9c483895f16c6) (w 0x155425b85330e56 0x209c28d85a714be 0xdcc275882b0bd6 0x127c24e881b103a)) (q (w 0x207c40c81510c7e 0x27c0d988250fb6 0x5462be857b0712 0x155c2dc865f0c51) (w 0x42a0d9c5d50972 0x1d3447944eb878e 0x15ee1e0842f08b6 0x15ec2becad31035))))) (q (q (q (q (w 0x11cc0b7879b0246 0x124c3de83f107ea 0x20a42ea8487103a 0xccc248882d02a2) (w 0x209c41188191042 0x208419983f50966 0x1554314457b9032 0x1be458c87550bd7)) (q (w 0x48c0d9845b104a 0x18fc24f881b0782 0x124c3de84730af6 0x20a42ea8487103a) (w 0x20841998491105a 0x209c0a884c51032 0x24fc22d41b39046 0xf0409186290af7))) (q (q (w 0x127c515881b0aaa 0x20ac2ea88210c7e 0x102a32fc1511052 0x10bc06a845b132a) (w 0x1e6c091857d0782 0x54441483f102de 0x124c3de865f0966 0x121c40e8491105a)) (q (w 0xfd441581b308e6 0x6ce40c88210666 0x209c2bec76d0965 0x155c58c88248cbf) (w 0x16e431484b70aaa 0x1bf437c89cf0eaa 0x206c1e0812308b6 0x11cc32f863f093e)))) (q (q (q (w 0x207424987bd07ea 0x20a441585d5090e 0xccc248882d02a2 0x1c9e41388191042) (w 0x18a425b85551631 0x1be44e787550b72 0x1d8a37cc45b0dfa 0x127c40d872b8782)) (q (w 0x6cc39387150e9b 0x207424987bd08e6 0x20644108333090e 0x28f20d9c1511052) (w 0x208419983f907ea 0xcea393c1b31032 0x5bc3cd87638246 0x1902406c7bd0ecf))) (q (q (w 0x203440d841909e2 0x1c9c30c874d0966 0xfe41f883f508e6 0x121c40e84930f7a) (w 0x20a440c88210666 0x1c5a393c1b302a2 0xcf427184590e02 0x127c574474d86e6)) (q (w 0x20a4395881b101b 0x20741f8847302a2 0x19fc24987bd090e 0xccc1fc83f50e4e) (w 0x6ce0d988191042 0x1c9e41082c91365 0x48c5388a7508b5 0x2b32492c16f0f36)))))) (q (q (q (q (q (w 0x15ec316493f843e 0x116a4cac1270af7 0x293e316874f0b6a 0x18b2566c56b0b55) (w 0x6cc2554ae78b6a 0x42c215840895d3 0x56c06e80e1074a 0x242c36e865b156a)) (q (w 0x2bce0ed899308be 0x160257dc96102ad 0x208a5b7c55303f2 0x6cc25a4b7195da) (w 0x2dd64c9845e96e7 0xf045b180d50d9d 0x244a367c16f0f36 0x10943b44b778482))) (q (q (w 0x16e25bdc79b16f3 0x1c825bec4b70ba6 0x3545594b7f8d8e 0x2aec3044b81885e) (w 0xf045bc4abb8b72 0x2de60a888291036 0x1e6a5c1cb7503b5 0x2dcc21b844916f2)) (q (w 0x2de640c88210666 0x48c5c2c071137d 0x2e260b487bd170f 0x206c5c5c49f0955) (w 0x54441481b30d9e 0x14cc4ff86f0971b 0xdcc19e84b90812 0x1b3c40d4b8f8782)))) (q (q (q (w 0xccc5bc8b8d086e 0x20a441588191042 0x12745744b7982a2 0xcf4038897a971b) (w 0xcd419e8b7092f7 0x155c5614b719042 0x2de45c6881c9723 0x25ec38a8822971b)) (q (w 0x5bc3cd842f01aa 0x1e6c0388b809727 0x1d7a5cbc16f172b 0x209a5ccc5d5125a) (w 0xcea5cdc9290eda 0xcee24e846d0236 0x12c40b88b930ef1 0x1274236811b093a))) (q (q (w 0x206c19d879a9727 0x2e3421b83ef0892 0x20841998b79103a 0x2cda224c1b31032) (w 0x1de43de8b798242 0x241c5c6c17102d2 0x11f44ca4b9d8c7a 0x158c2b088fa932b)) (q (w 0xc2c0fd823e8ac7 0x11242238b72847f 0x2dce40c88210666 0x2084199844715d1) (w 0x2d8a574c4491032 0x27025cfc63d120e 0x2e7c40d4ba181aa 0x20745b98ae9093e))))) (q (q (q (q (w 0x112422381b3164e 0x6ce40c88210666 0x1872224c3b90839 0x49c5274ae98ba6) (w 0x17542bd4a4f88fa 0x252c3de882d0246 0x208440c8473092e 0x54441483c10366)) (q (w 0x48c23e845a8af7 0x206c2bd84b496e7 0x15ee41584b3093e 0x1de23ddc0bb0f75) (w 0x5c44838b399672 0x264c5514ba38c7a 0x1ef25d2c1db104a 0x20740d984971746))) (q (q (w 0x58c5ca87789747 0x11f459a4b9582ce 0x11dc22d4b358f7a 0x48c0ed8af31326) (w 0x17de14385f695e7 0x2e9e5ca8af30f79 0x12ac24f881b0782 0x20ac3ed881f1746)) (q (w 0x20742bd81511052 0x2e8e4e786fc8af7 0x108a557caaf08b1 0x17543464ba9866a) (w 0x12c45d6c4731757 0x2aea5d7c1511052 0x1d7c4a389cf11de 0x141c3b0475f9032)))) (q (q (q (w 0x1d862ea85690b4e 0x23bc19e8abb1045 0xdcc4a3876b139e 0xf043af8761104a) (w 0x2ebc31f849f1036 0x175421281b31032 0x1d7e41581511052 0x18fc4af8b710811)) (q (w 0x15cc26384b1128e 0x12540a888190ada 0x17dc31d47618366 0x206c1e087608bef) (w 0x54441484b1093e 0xcb42fb81b3092a 0x20b40d9849502a2 0x15ec212881d0ebe))) (q (q (w 0x1d861ca854a8ebf 0xf2a4d9c8211365 0xee440443cb941e 0x2aee1dc8458941f) (w 0x2dc62a5836d08b1 0x12c26085890772 0x29761fa8a5c975f 0x155c3144bb18bee)) (q (w 0x106405a83e09767 0x141c4f24bb58842 0x2ede1a384fc93cb 0x23c25dcc3271631) (w 0x2ee45d748f18b12 0x115440c85890982 0x2ee611e85ac975f 0xe9a5ddc4c11615)))))))) (q (q (q (q (q (q (q (w 0x7619f840d003a 0x16245dec4c10a95 0x183c13b85e2977f 0x17b42e545e38c12) (w 0x2eec48888f09783 0xc9c194851d15c2 0x29c1e649118b0a 0x178a5e1c409081a)) (q (w 0x1a0c27e87450a0e 0x178e25b8823097a 0x1b940258353063d 0x207c2048bc30772) (w 0x26ca3a2c829102e 0xa345984bc385ea 0xaac06585bd0482 0x15a41be854a851b))) (q (q (w 0x2f1611e830a9663 0x14ca493c583124d 0x1cb21c6c393071a 0xa3420546878d0e) (w 0x1cb61a38418851b 0x20845dd83290095 0x2f262508640978f 0x1d925d9c5d51765)) (q (w 0xe0c237413b8276 0xc9c2c04bcb8282 0x2ef42a9804103f2 0x13fa020c5890982) (w 0x2b6a5e6c50506c6 0xa1c2fd4bcf8db6 0x2ef41ca8b1897a3 0x9f41354bd38982)))) (q (q (q (w 0xd9c4934bd585c6 0x11bc05c83de97af 0x12241be8a2717b3 0x2e6a5edc49d065a) (w 0x2e6e415881b1726 0x1de25d6cbad1055 0x20ac4948171172e 0x2e6c5cbc3b91036)) (q (w 0x2e6e4168829175a 0x12c2256c4250959 0x206c40e83c1172a 0x1da43cd4bad9056) (w 0x103a3b4c425089e 0x93c085833d01c2 0x16e42de845f0976 0x76c4af89cf1326))) (q (q (w 0x11d4363870d128e 0xd4c09886f908f2 0x2eb431f875f064e 0x1f6c40b881f1032) (w 0x26543de8b950a56 0x20741e0882d0baa 0x2e6c54e882b1036 0x20ac41688290baa)) (q (w 0x12745ce84b0849f 0x20a42ea84e10977 0x1be60ed89751056 0x1be440e83c11009) (w 0x93c41281db1326 0x205441688291036 0x1be65c684b0849f 0x26561b38b8d0965))))) (q (q (q (q (w 0x25d431785550b4e 0x160c31e81db120e 0x2b825cdc151093a 0xb4a4cac327132a) (w 0x172c27182410a5a 0x208c261833d0a22 0xff432a89950b0a 0x15742e985e10bbe)) (q (w 0x25d4317862d0abe 0x76c483865d1442 0x2e6c412863d128e 0x1f6c40b881f1032) (w 0x5441a9881b1056 0x93c25d8473093a 0x2c5a296c815105a 0x1b1c38684bf125a))) (q (q (w 0x18bc31685610bbe 0x2a4429581db12ea 0x12ec239852d104e 0x20ac40b881f093a) (w 0x16c440a881b105a 0x12ee127815106a6 0x6bc2e582830549 0x15ac05a80bb002a)) (q (w 0x23c458c83dd006e 0x13045e3851d179a 0xca419388211032 0x113c58242838b06) (w 0x2e3425a452d884a 0xdd43758a58932b 0x1bae22e845b06de 0x264c296899508e6)))) (q (q (q (w 0x251c0ed890712be 0xa0c411833d0c7a 0x206c3ed881f0262 0x12ec40e8353102a) (w 0x2c2a4cac24f02a2 0x12cc21289110986 0x126c40487770772 0x205440d86f908e6)) (q (w 0x206425d881d064e 0x93c0a883291042 0x251c4af863d120e 0x2c2a37cc995104a) (w 0x130c22f87778772 0x18fc570851d0262 0xdcc0ed89930df2 0x208440c8995104a))) (q (q (w 0x5441948327102a 0x1be625d881d049e 0x1045e3836d1575 0x11641b78752932b) (w 0x1c3458583b90812 0x2c5c19e84b7097e 0x208429589951046 0x206c4158817103e)) (q (w 0x93c0a883290b62 0x251c4af84bb103a 0x2a4437c81db1326 0xf723a9c6f9105a) (w 0x1045e38385001e 0x20ac29584bf162e 0xca419385b11036 0x11d4363870d0df2)))))) (q (q (q (q (q (w 0x1d4c23c8817103e 0xd4c25d881d105a 0x1dda020c24f02a2 0xdcc549845f096e) (w 0x282402088250262 0x1be441381db1326 0x54419484bb103a 0x20b44108815049e)) (q (w 0x12ac0b784528083 0x2e5c5c9424f8962 0x12c225dc81b1056 0x12ea37cc82b0d9e) (w 0x20ac41485d509c2 0x12ee0ed8975105a 0xf0440484730df1 0x115c41284bb103a))) (q (q (w 0x15ea25dc8291036 0x1be624e875f094e 0xf044158b951669 0x38408547539036) (w 0x1d4c54e84b481c3 0x20741e086f90ed2 0x20a42ea84bb093a 0x12ee40d882d1056)) (q (w 0xcf458583b90811 0x109448888230986 0xca440d88211032 0x102421784168ed3) (w 0x130c19e8b0b0772 0x1da425987151046 0x206422b894712be 0xca440d882b1042)))) (q (q (q (w 0x173220bc4bb02a2 0x204c1dc8261179e 0x1da640d843b0812 0x103c22c812b01c1) (w 0x17ac2d3477788b6 0x12dc27185070c02 0x109c3bb83b91616 0x2d8c25a84730ed2)) (q (w 0x28844c989750a5a 0x251c0ed890712be 0x2084411833d0c7a 0x20b441587db103e) (w 0xd4c19480411036 0x207431f84bb02a2 0x2b822f5c417093a 0x12742f5851d0506))) (q (q (w 0x54419384170c7e 0x122412742838976 0x1d7a127c1b3065a 0x20b4127881d0ea6) (w 0x2e64412424f9052 0x12cc23984251766 0x105e41688270962 0x1e6c14683b90675)) (q (w 0x12ac212844f14fa 0x17544a389cf12be 0x1e6c2178b988677 0x11cc5d9882502de) (w 0x25d441384170676 0x2b5a19dc82d03b6 0x206a20bc3df0176 0x20aa19dc8290676))))) (q (q (q (q (w 0x29f225dc81b0d9e 0x273c4af8425051a 0x12c2146c5d5128e 0xcec40e84bb09c2) (w 0xa0c0ed8975049e 0x20ac41688290baa 0xcee0b88b4e849f 0x138622784bb8f36)) (q (w 0x54425884ab1036 0xea43a245eb849e 0x2a442c48823067a 0x109434685df0c82) (w 0x206c416882b0966 0xa0c413894712be 0x1154239824f0b62 0x5bc25d46cf8bd6))) (q (q (w 0x208a25dc81b0d9e 0xba402046cf91e2 0xc9c19485eb0936 0x93e25d824f02a2) (w 0x20b41e0828d0969 0x42c549428d903a 0xeec1e18825096e 0x208c20588f109fa)) (q (w 0x1e6c19e833f01aa 0x113c1b083670a5a 0xd4c3ed881f084a 0x20ac1468829096a) (w 0x251c4af881b105a 0xa0c41381db1412 0x127440e86f90c7e 0x12740208a4b049e)))) (q (q (q (w 0x93c37c8329064e 0x93c24e881d16c6 0x10640d863d120e 0x12ca127c49f0961) (w 0x127c3af8283887a 0xca41a38bb4851b 0x54421e8b8a8977 0x1d1624f84b28bd7)) (q (w 0x2b823a9c151087a 0x1d7e19385850a3a 0x2c72224c0cb0891 0x106425b8335068e) (w 0x20ac41083d51616 0x288c2bd47698652 0xee42de457b8366 0x46c120846d1223))) (q (q (w 0xaac2918b37054a 0x29f44e7865b0196 0x127c4a3890b1382 0x20ac41688290baa) (w 0x148e020824f00e2 0x1de42918b891039 0x15ec212824f14f6 0xa32291c041093e)) (q (w 0x15ec29184890952 0xa36020849f0366 0x12aa291c2411221 0xa3421e857b953a) (w 0x20a42ea8041093e 0x1d4c146c82b105a 0x115c3b447538082 0x130c0ae86791442))))))) (q (q (q (q (w 0x106420e83470196 0x17ac24d83d51616 0x5a40b8877900e2 0xc9c194843d0ea6) (w 0x10424f828d02a2 0x12ca020c8211032 0xa0c40d428d97ae 0x122c3de881d0e56)) (q (w 0x12c4239894b0932 0x20a402088211032 0x46c32d8b2a8bd7 0x17dc1cb846f1216) (w 0x1cae19685eb0082 0x2ce23a9c5730bed 0x196c0b487bd02e2 0x6cc395881d1216))) (q (q (w 0xe1c237472b8bd6 0x2a2c1ef800f0172 0x17ac27084aa87bf 0x12aa270c81b0e56) (w 0x1cac2708769887a 0x2c6428e84c489c3 0x1cae2b38583124e 0x12643de8473168d)) (q (w 0x104270848b103a 0xf1c068810a9223 0x116c22e8159077e 0x207c0b6879b0246) (w 0x196c3808ae30fb6 0x209439588271216 0xd4c3de881d1222 0x252c24a84990916)))) (q (q (w 0x20642f584e108e6 0xf1e41480411042 0x10942278b030815 0x1264562845a89c3) (w 0x1c0427084b508e6 0x10437c890b0dba 0x207424f881b0782 0x2e9c41483c7093a)) (w 0x127440d881d0782 0x207c41483c7093e 0x1e3c82b0fb6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,657604719695413264),(14,12619077197077225750535),(18,130868802688602808906743815),(30,84629271881429188815798289),(31,3122240455364105195389349438561857214248787978),(32,1135043457217200174),(37,8966176081197418266670),(41,126033247002113479417102347),(72,6494024117452704669832),(78,1139506369343635483),(79,1094501166711423022),(87,127242468005662085500534803),(99,157236001693722),(112,2028466291749552949036881277018130),(114,576529479565672540),(132,102266796662930),(133,247615514018863101733507317766),(157,8966104026352293486731),(168,133604085973038),(185,80273610948643),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873793445264703622),(196,873797843311214726),(200,13087703212),(209,10846928735012546469894),(210,10847144907794660253702),(211,10847144912192706764806),(215,100067236438150),(216,126456052433063),(217,918844286824349742),(218,126456052375686),(220,7302553858654636807934968194465862),(224,130870057148278909912268808),(233,10994736881380184383498),(237,3408000),(241,8966176068551893532811),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(287,1080965077316927632),(295,14765711520),(296,11289668611578937106450),(297,11289920813158069854226),(298,11289920815357093109778),(307,837769598330101906),(308,1089973376620331187),(309,1089971177462849682),(310,1089973376486105234),(313,188571210792974),(316,15975402816179129434132),(321,122060220735648),(326,9335137998014745485472),(377,576529479364337756),(390,80273610948675),(399,14794739153262386675778),(413,6420192087565513637913),(418,12027736550504451858438),(422,126458200129735),(423,117661167575174),(424,126457260597382),(445,12175328519691929477130),(450,119860459298954),(451,128656552321162),(454,1630361895557636173),(483,1117025760172834862),(484,12470404365078758055954),(485,2312442308819152052944432278290450),(486,12470512453668838203410),(494,981902380739747986),(495,4908922547125590342974219367317698),(496,1089990970819895442),(497,1089990970954113170),(498,571994192429384540482069487754),(510,15052993570294320398402),(523,73148646126798443791212718),(525,999917878962053270),(527,8781695141208057766023),(541,576509136654090295),(548,999917878961135639),(549,14899478617),(555,16175161566),(598,122060555944025),(605,73148535482366097423524041),(606,194621209362531),(607,194621209395299),(609,128658297348290),(610,16242229475),(611,133056612294850),(623,911162558709718156508953706535),(624,103371164369297972835008558),(629,2332724719933960997886116241883142),(651,13282160193960348811304),(652,13282196226605859799080),(657,1666447872617250931),(659,136355080093896),(660,136355549880520),(662,103371164369297972834910254),(671,9597616150),(672,950360688727310483),(676,8670992143371883397274),(689,20771479616325677961960456857401491490),(690,13429788193594314162220),(701,999917873123008628),(702,999917876209917998),(703,76171219038350535756120285),(704,1135039063399170220),(753,34347942535487391628687496273904391992810331078702),(763,9335169527061367455956),(764,1135041812513849524),(765,1135043461982617780),(784,15369183352),(798,3539072),(804,1819525176280154224),(805,14351864145614343323654),(806,1661898639633449068),(807,127242025229758921382625287),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,3449143),(812,31435871654542306642804758),(813,3514655),(814,3547451),(815,1080985970856542254),(816,128451098641342737766514699),(817,14315123789751604543522),(818,14499591230488700059682),(819,14647165183078376472610),(821,3514641),(822,14499591248083033849922),(823,3449113),(824,3416349),(825,3547421),(826,25300221966),(830,130307027828941),(831,1121530463808970968),(832,1801510777770672240),(833,3187043),(834,3187015),(835,2990441),(836,1139547611231617208),(838,70377133736028),(839,3350823),(840,14647165200672710262850),(844,20334166030),(846,3547439),(848,282280554095039643588122443794),(851,3318091),(853,1400645325454360590),(856,3547447),(858,3121467),(859,2580783),(863,14020102025499160502364),(864,80273610948709),(865,3318099),(866,2028448957264014187361744988487686),(867,14942313105852063088706),(868,1035908187906162790),(869,1089951383434608754),(870,134156727763125),(871,73450914556247342731542574),(872,1080944184179867760),(873,3187019),(875,702641815480746012),(876,1288079527045947421),(877,1135043461982617785),(878,3514711),(881,3187027),(883,1116972981198831736),(884,12507189738243388162054),(885,7018421854792489305353682847809562),(887,131957033582792),(889,6420169567918512365614),(893,846818090371742449085144326166),(896,3514715),(899,1053922586415644778),(900,576511335945879578),(901,1076485667549487279),(905,837771247731761298),(906,16175128798),(911,15705358563),(914,2973999),(915,1121498023719174190),(916,2974043),(917,626470808782878213464921809090),(918,8523395679932775022793),(920,131406874820783),(922,1711502557166149740),(923,3088753),(924,3481969),(925,16645005533),(926,1135009373095297180),(927,3039535),(928,35063092006408789468790858),(930,14497276064),(931,130304208896135),(933,3121529),(934,264950604278852041718247383122),(935,1414180314733232157),(936,133605831188693),(937,76473708765689470978261197),(939,122060287451281),(940,856757882665895117662961877062),(943,1135039612953878729),(944,8781713157805590683853),(945,576510785921196057),(946,1094495120404332698),(947,52594213581338889496674333),(948,122060556394697),(949,4722776358269995270214),(950,95668317069358),(951,8412589094907325808786),(955,471007622343867407425545154851793451663394),(972,684627416971264024),(989,1035943925054292115),(1006,1085498366912733360),(1008,819735405792378934),(1010,837749804301860922),(1012,122059549311133),(1013,172627285393437),(1015,117659825176662),(1017,981864992377716826),(1019,14899478621),(1020,64080595611984007657504902),(1022,2842752),(1024,1558304301049856026),(1026,1558304301049856059),(1028,576519582350270546),(1030,9187514494833246404802),(1032,138550546104444),(1135,8966117539351138853062),(1136,196819561537603),(1137,196819561537571),(1138,1360113478899417105),(1139,16711606425),(1140,2941231),(1141,157236270161942),(1142,2941215),(1143,3449209),(1144,1094503917638443206),(1145,13872496542763753201752),(1146,1035947773545725979),(1147,3383424),(1148,576527280542253112),(1149,2028448957264014187371642338213922),(1150,3481959),(1151,1914086473058533414),(1152,8892402629997462372525),(1153,4722911482203815600216),(1154,130857723322563),(1155,3547423),(1156,11142297321521979711530),(1157,3506304),(1158,2351232),(1159,2482463),(1161,101167352135703),(1162,100617260548135),(1163,157236270161934),(1164,11142315338119512449038),(1165,8965991420966902775942),(1166,1053944579265749130),(1167,1711436585998581813),(1168,13577348635934796931113),(1169,20334198798),(1170,430851796330162609452084477981),(1171,139104396075240),(1172,14765744288),(1173,1121523864993988761),(1174,15772475614),(1175,122059280875673),(1176,963850593868234838),(1177,3481935),(1178,2744448),(1179,3514703),(1180,2842939),(1181,3416379),(1182,2580767),(1183,10737885233),(1184,1134987379708313724),(1185,9297996783847455588508),(1186,10884029409635961733186),(1187,3440768),(1188,9335079444070884704409),(1189,1139536064882999490),(1190,8781690611216795689130),(1191,16980336800),(1192,3481903),(1193,107214867234971),(1194,122060556427459),(1195,199018786103370),(1196,1544765462205054998),(1197,1292563883072208918),(1198,16980418780),(1199,3449175),(1200,2810143),(1201,396364600662245398),(1202,3383639),(1203,1292563883072307222),(1204,10588949044705714552854),(1205,1400667868462891030),(1206,2580608),(1207,2482304),(1208,576487143736918030),(1209,1544761063621574670),(1210,3416445),(1211,1040456870530523311),(1212,1135006074023149614),(1213,3800425643781877055505),(1214,14315123807345938333762),(1215,1949911),(1216,576527279736946744),(1217,9187573042176412975271),(1218,133606032556210),(1219,122060220686486),(1220,8781713157803979792559),(1221,1418664672638681126),(1222,2176963526167573512214),(1223,1139547611231699122),(1224,1094504467595583658),(1225,3416411),(1227,1544785255830536218),(1228,9335079444072361427138),(1229,1135004421198839854),(1230,1139547611231748312),(1231,2744607),(1232,9187528005075795230806),(1233,128654538793098),(1234,1135039057694302232),(1235,8929260079443331440723),(1236,130857387450534),(1237,73753441132045579415355603),(1238,396364600662212622),(1239,64683951212675564973506574),(1240,13208413754460270542886),(1241,98967724851246),(1242,16309330130),(1243,216198623187353614),(1244,1085498367650930861),(1245,126455515504774),(1246,1035930179346415643),(1247,8590147598),(1248,8590114830),(1249,16711983288),(1250,1085498366644265136),(1251,130857655943341),(1252,132507124498537),(1253,1414189110826229786),(1254,1116994424628682904),(1255,3449203),(1256,3039547),(1257,132507124498541),(1258,8486484158686758821927),(1259,124524082331787358871683128),(1260,1135037413930401964),(1261,132506990739617),(1262,2028404384168011861222355525255174),(1263,2170465435547780508135207559380998),(1264,3416435),(1265,11142315338119445266446),(1266,132507123949673),(1267,119306676412550),(1268,16711909591),(1269,11437445227251558137903),(1270,9150422825756194070571),(1271,13208332681418425950255),(1272,1071985919098314891),(1273,1711498159119638644),(1274,1071985919098216587),(1275,113643749955255696299327544),(1276,9335137999664885547178),(1277,1139544862318485724),(1278,8191345281055680061587),(1279,3481963),(1280,3984978645767281786906),(1281,130853629173902),(1282,1414193508872806426),(1283,13355929156954310008879),(1284,3416427),(1285,238048227246122),(1286,122060489121946),(1287,950329897300754523),(1288,139103120875736),(1289,8006792248282808721548),(1290,14020102025498623565916),(1291,122060556378323),(1292,14899912915),(1293,1139547611231781084),(1294,98417969029258),(1295,8080642293664194969750),(1296,3449191),(1298,8412710713539956375746),(1299,1058467972921311437),(1300,8412710712439907877058),(1301,74962293218737005958824136),(1302,1026940026482163906),(1303,1121521666105114818),(1304,100616455241779),(1305,8412715217689540919490),(1306,8412710709141372993730),(1307,76171514204269013838266580),(1308,1026942225773822146),(1309,113643749955257344492765209),(1310,75264635363109006095352008),(1311,1914089222441615402),(1312,8486326530506415587462),(1313,12349341745),(1314,12148146336),(1315,16616688732438838669006218255830958086),(1316,8486326532155951661190),(1318,9298280542513307254996),(1319,7708172398800220013494626989596701),(1320,131956026245210),(1321,1094477526070509718),(1322,136905573728361),(1323,1094477526070542490),(1324,2028466291749516060052333485178886),(1325,12349448352),(1326,139104060383445),(1327,71939646596776410226426050),(1328,8966117539351138853014),(1329,133605831123122),(1330,8966135555399117086874),(1331,999917328870744214),(1332,1071952929991303310),(1333,576493191252230170),(1334,999919527894032538),(1335,98416760938634),(1336,157236001456153),(1337,1094498968359362743),(1338,2842911),(1339,21139505166),(1340,32438948675598),(1341,14899970193),(1342,4722929499351238246456),(1343,4722780864068645773341),(1344,20106703344301110340738612848971055138),(1345,1099011915513651410),(1346,157783878352922),(1347,391845605993062425),(1348,1121518367436062870),(1349,70730351792736862400512194),(1350,252231819058135054),(1351,122607224176686),(1353,13356005721448725102666),(1354,1121528814340202672),(1355,1121528813870375088),(1356,1540287703315832914),(1357,16040820896),(1359,8633918497494601515146),(1360,1026940025743884441),(1361,1558304301117038621),(1362,1121523865061040289),(1363,3948044635120968810538),(1364,157234122432534),(1365,7379490350989369811084),(1366,8590319642),(1367,35063091961364546388115530),(1368,1099011914909311159),(1369,396364601467518990),(1370,8590147606),(1371,576491542320398358),(1372,1022387491137445958),(1374,8590114833),(1375,70374851567638),(1376,4722911466257004249113),(1377,70377133736044),(1378,783712103176716315),(1379,999917878962176135),(1380,123623216985055448723996682),(1381,576517383058546710),(1382,1085498367852019885),(1383,14899970137),(1384,74962293209729256948269256),(1385,69521425955105635693035714),(1386,75264635363109006095343816),(1388,3473536),(1389,1035929081647349934),(1390,1540279456911474713),(1391,4722911475605067718681),(1392,9298244511517399384268),(1394,13208413754460270772294),(1395,114852675792885822756905011),(1396,136903694680181),(1397,1121529913046130869),(1398,614090803816416130059610947782),(1399,172629432950834),(1400,1414180314733232170),(1401,316949223752859383048970715165),(1402,1121529914053157077),(1403,14899937425),(1404,8117540265619763372078),(1405,188567989174286),(1406,1612413468148555846),(1407,69521425950600936554037442),(1408,13097485548602093813766),(1411,594281947437473454887581335598),(1412,1558296054712582203),(1413,76171477315282266889027794),(1414,65288414289139708428247086),(1415,1949915),(1416,16175161563),(1417,2312442310028077872559061452996626),(1418,8191340772507713495179),(1419,594280738511653838059383480366),(1420,71939794188743398680789186),(1421,70372704010266),(1423,576529478961553437),(1424,14899912864),(1425,9335151509363786055874),(1426,23286988814),(1427,14765744344),(1428,1121528814340243687),(1430,1612380482799722594),(1431,16040820952),(1432,8892402629447102718157),(1433,19193315345),(1435,19193348113),(1437,136905573990583),(1438,157236001447953),(1439,2028456387322249135360833805762570),(1440,11326598117525976858630),(1441,40686628061198),(1442,6420192067223676305454),(1444,981902380739747991),(1445,1558314197728321565),(1446,70374582853649),(1448,122060555919505),(1449,122059549286545),(1450,14899970201),(1451,4722911482202137485337),(1452,134156727500883),(1453,67103500542363044443512857),(1454,576511335945814042),(1455,623997044324505298112966590685),(1456,1288079527045734425),(1457,10552321325013819645998),(1458,136905573990561),(1459,1540347076943732758),(1460,132506990739687),(1461,616560336259553539426737643566),(1462,136903896260813),(1463,623994324130726197704858894538),(1464,856726446979671893620418109522),(1465,1558314196654506013),(1466,1878051077896093722),(1467,101167351095319),(1468,157234122432529),(1469,65590645865648801595408430),(1470,1666466567536140370),(1471,13318999627365622546498),(1472,544983389170769934),(1473,576510785586020378),(1474,8590147601),(1475,70374851321873),(1477,14765719767),(1479,34760602292582301121052759),(1480,576529479565713515),(1487,6420192087565782409262),(1488,70374582853646),(1489,3039579),(1490,70728580490904793589858333),(1492,999917328870326343),(1493,576529479901274204),(1495,7018315433057865028904292325220398),(1496,9335169527061367455961),(1497,940873120095347694268727517276),(1498,73148203422957272563351750),(1499,8781695141208057897161),(1500,132507124957329),(1501,623996742166823858302160109778),(1502,8966189606292300816586),(1503,1094504467595583690),(1504,1139544311555596466),(1505,95669055627310),(1506,132503500488849),(1508,15973703895),(1509,8670969634721742938251),(1510,1071983720075436198),(1512,138555110105300),(1513,601710798886883559748635672770),(1514,8929066404872709161106),(1515,1139543212648243401),(1516,599230082514666463382942146762),(1517,1090000317138518221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef4239828d1749 0x12c4245881d0932 0xa3602083c702a2 0xad406b868f0345) (w 0x139c206870f0572 0x142419e84bf0c1e 0x14ac4788823162e 0x257c1e385b11056)) (q (w 0x209c4a388ef1442 0xea40928a588347 0xdcc404801d08ba 0x206c3cd81a3104a) (w 0x10f4227836106ce 0x264c49984b3084a 0x251c0ed8ad912be 0x11cc1a987db103e))) (q (q (w 0x122c40e84990f7a 0x1041e381510962 0xa8a092c28d104e 0xcfc57e428d84c2) (w 0x42c2a585071046 0xdb42b38927175e 0x117441283bb0786 0x1ef40918aa308b6)) (q (w 0x1f6c40f84730932 0x127c40d863f06a6 0x17ae0a8849d103a 0x15541b985e30a65) (w 0x169c41283bb067a 0xd9c5eb84e10a5a 0x17ac25a842506c2 0x288447789931412)))) (q (q (q (w 0x20ac4a381db12be 0x206c31f85b10c46 0x49424e881d093e 0x17ae02083c702a2) (w 0x2964097807702bd 0x42c41285330ab2 0xcf419f81a30bc6 0x1e6c1dd83c3080e)) (q (w 0xd841b384e10a5a 0x1f6c40f8425089e 0x16c402086231056 0x18fc1e3815106a6) (w 0x257c24e881d1036 0x76c504894711de 0x17ac413890b0cb6 0x1baa0d1c125093e))) (q (q (w 0x11cc24c87bd0246 0x264c32d81a3096a 0x1f6c40f81db1216 0xf1c0a883530082) (w 0x127440e849f1036 0x206c5cf8125824a 0x68e24e881d093e 0x10f440d833b0249)) (q (w 0x68c255844f0f36 0x11720d1c3c702a2 0xeec1e18ab501c2 0x76c4c98af30246) (w 0xd4c41587db103e 0x207424c87bd08e6 0xf1c0a881a30916 0x112422d40e18082))))) (q (q (q (q (w 0x76c4c98123156a 0x1ef425484a508e6 0x68c245881d0932 0x38440d8041024a) (w 0x13f401b81ae8083 0x9ec13640e189fe 0x2d7a092c2a9054e 0x15a42d341a38b0a)) (q (w 0xcee29083328553 0xf1e22184390665 0x297a21cc51f176d 0xc2a221c4fd06c2) (w 0xfe451b44e1859a 0x156628d867f0a5b 0x178e1948521146d 0x28da2f5ca3515a5))) (q (q (w 0x2f64234468f8a3e 0x1be6166861e8dd7 0x24462f982bf0c35 0x249e36387210371) (w 0x20724cac5890989 0x178c32f4a23964e 0x288c24481b3093a 0x197e4108041103a)) (q (w 0x288e4a389cf0b71 0x207424e8a110cbd 0x20845b58a2e8cbf 0x10fc40d881d1032) (w 0x26ca32fc0410cbe 0x17e2525c5a70ad6 0x17cc4d94a91850e 0x16ac4fd81f3153b)))) (q (q (q (w 0x152c58c854d072a 0x2aee40c85670b06 0x2dc42398b630969 0x1314485865b0e02) (w 0xcb42b48a370a36 0x20842c185e30366 0x197c41483c10082 0xca419681b295af)) (q (w 0xe643b684b495c7 0xeb41cf87768edb 0xf0422c87db103e 0x152c25b85b90bb6) (w 0x16241e0845906da 0x1c0434781b30eda 0x1b744a389cf161a 0x209c57188211216))) (q (q (w 0x197c020882d15ae 0xeb4085468f9052 0x12ca085c6290bb6 0x15542a5863f16c6) (w 0x139c05180210216 0x208c262833d081e 0x116c22c836d0d1e 0x1b743808a21161a)) (q (w 0x242c4a387550cb6 0x28dc413850711ee 0x1f6c40f882115ae 0xf044168ae30082) (w 0x152a010c65f1052 0x146c2b48395098a 0x6cc24f85830956 0x11cc255410b86c6)))))) (q (q (q (q (q (w 0x1dde1ca89e88d1f 0x42c413876d0a95 0x6cc2c484ed0eee 0x2ed44108a3706c6) (w 0x206c24f8ae308aa 0x1bbc32f80410042 0x28dc5da83630216 0x2084010881b093e)) (q (w 0x2b8c020865f08aa 0x7d425b854c8043 0x18ec2e98a9d0b72 0x20640d9894b0ada) (w 0x2c62085c5891042 0x16e42b781b3896e 0x147c30c85d3153a 0x251c4e7810b064e))) (q (q (w 0x10422a88190b12 0x197c41483c10042 0x1e6c06c88128217 0x17cc30e82cb057e) (w 0x49c1b6845e8597 0x7d43de88150aa2 0x26cc2b782ff05e2 0x1c0420783c10596)) (q (w 0x131419e890b0dba 0x197c1e0810b1046 0x42e01080411052 0xd8c165c94b13d1) (w 0x2ed401088211032 0x2b8c32f8455093e 0x86020810b1036 0x127c17fc3050965)))) (q (q (q (w 0x104085881b0c3e 0x12ec4cc40218042 0x1db62c285ac8217 0x10e23edc5751365) (w 0x18a221cc4bb0c7e 0x1d5458688090b66 0xdcc41488f7160e 0x209441385570cbe)) (q (w 0x208451b851b0042 0x16ce4168ae30082 0xcf440d849f1769 0x141c5264999866a) (w 0x251c510899909c6 0x11542d988230972 0x197c01088251052 0x2b122d9cae30082))) (q (q (w 0xf0422f8a3795f2 0x8441283731052 0x20842d9894b0cbe 0x27a440d4a9d9032) (w 0x1044858701153a 0x206441085b31296 0x10428d851f104e 0x17cc3ed8b68953b)) (q (w 0x11cc51b4ac58c32 0x1c041e0880908be 0x20a44858ac5104e 0x197c1b985b3153a) (w 0x28de0208021104a 0x28dc40d84390595 0x206426384551042 0x1042d9865f0042))))) (q (q (q (q (w 0x6e434385648597 0xd741c8859303e2 0x282427185330a72 0x26644a381db1442) (w 0x188c16588230972 0x20941b98ae30b66 0x1042fe881f0042 0x86414865f08aa)) (q (w 0x2dea165c3bf09d5 0x10fc40d83c108a2 0x197c41480210082 0x12c1b184188043) (w 0x10e61ed85d08097 0x562275c0f11375 0x32c21145b381a6 0x17a412d85cc8cbf))) (q (q (w 0x207e1cf84e28d0f 0x1b3e19a833d0d9d 0x17224ccc5831495 0x138c25b89ab9356) (w 0x126a51bc81b067a 0x127c4f484b302ce 0x251c5108a371497 0x141c1938ae308aa)) (q (w 0x544226851f1046 0xec43bc80410042 0x2a7624e8af6946f 0xec43bc8a37103a) (w 0x1040108151089a 0x28dc2e9868c946f 0x98456d468d905a 0x18fc0d984e2946f)))) (q (q (q (w 0x1b3c5d784b31046 0x155c2c9882516c6 0x1c0451086290aaa 0x242c4a387550cb6) (w 0x2074525881b11ee 0x20b41938ae31032 0x113434686190ba6 0x1de4020802102a2)) (q (w 0xec43bc8a9d0762 0x1040108151089a 0x1a3618485ae8367 0x23dc3aa86290aaa) (w 0x2664570863f0966 0x186430f85d30bd2 0xc9c0d988270a42 0x1040108151089a))) (q (q (w 0x113458641b3905a 0x207401081510082 0x2b82314c1b3105a 0x186431f85e91332) (w 0x113419385210956 0x2c9c31446cf82a2 0x6cc23986cf104e 0x1040108151089a)) (q (w 0x6cc2f28b3a8367 0x1040108151089a 0x19042a382e28c53 0x172c08d8127102a) (w 0x2adc380824108b6 0x32c31488131216 0xd8c02584210772 0x12643de861d0556))))))) (q (q (q (q (q (q (w 0x1864255848b103a 0x840a8844d0bca 0x206a025c1b30082 0x1ef4259804b0ece) (w 0x12ac245881d0932 0x1040108151089a 0x163c320404b8366 0x186428f85210096)) (q (w 0x54422681b30bca 0x26aa025c0410042 0x127440d833d1572 0x208c2838ae3093e) (w 0x6cc2f286190a3e 0x1040108151089a 0x12ac239804a8367 0x840a8844d0366))) (q (q (w 0x174c30d40218082 0x12e08d815a8083 0x138a0d9c1f903c9 0x17d430e45478972) (w 0x56c08f8ac88beb 0xccc2b685f68c53 0xbec17b89b28d9f 0x14440cc84e48ecf)) (q (w 0x2666071815c902b 0x28a2525c02f035d 0x179c2e44a9d872a 0x2f5c52e83329573) (w 0x38c4754a5d8ace 0x2b2610085aa958b 0x9941714ad78476 0x2bce53a815e95c7)))) (q (q (q (w 0x28d257cc13108ba 0x1b743a14a35872a 0x1d4e19687528e87 0x102257ec3c10815) (w 0x27942994b038782 0xf0455949e589c6 0x23dc4eb4ab381aa 0x24e649c82d693af)) (q (w 0xa8a367c94b0d9d 0x252c3a94b058482 0x2c362f9861c960f 0x1c9c4d985f30c35) (w 0xf044924b178476 0x206c5c78824924b 0x1094517843f0ad2 0x191441388211032))) (q (q (w 0x2c662aa86431056 0x12cc258844d1295 0x2cae0388ab2963b 0x2aba546c0d31519) (w 0x2e3c25c86250c4e 0x54440d88290782 0x20ac212844d087e 0x2d2a313c3730c86)) (q (w 0x2ce60918b35964a 0x1de43de8b4780e2 0x189c259817102d2 0x16142c18823104a) (w 0x189e0108645104e 0x20a40b88b2b0ef1 0x11440a8881b0f36 0x206458e844d087e))))) (q (q (q (q (w 0x1094313882d1042 0x28b40a887529657 0x2d1419e881b087a 0x209c41088190962) (w 0x2d16010882b0c8e 0xf043a685ff155d 0x26ca2ffc3730972 0x17b431985af0476)) (q (w 0x206c2ff88291356 0x12444a5843d06ce 0x130c1b98b4508e6 0x16142c18823104a) (w 0x2cac4158647104e 0x189c41688211032 0x130e40e80210c82 0x2c5c2d7457d8afa))) (q (q (w 0x209c29086190c66 0x2064410894b0afa 0x189c41684c30956 0x2a8a2bec81d0c82) (w 0x1c42f6c123164a 0x160c3bc88250bff 0x20ac323882702e2 0x11cc24c87bd0afa)) (q (w 0x20b426184b30956 0x1904010881d0c4e 0x5a449287bc8987 0x169c308863a8afb) (w 0x146c27e46278ae6 0xcd419e88230b0a 0x1de403880d5135e 0x206c5ed879b098e)))) (q (q (q (w 0x11440a8848914f6 0x20ac2268a2f087e 0x20643228643104e 0x20b23a6c4251042) (w 0x130c3a687678ece 0x25d4318474d8042 0x34c2aa815d0cee 0xb0c18488130b5e)) (q (w 0x1c430c861f0ba6 0x5c40b787790f36 0x190c413882b0a42 0x122441683330c8a) (w 0x12cc239848b090e 0x8441088190956 0x29c2261c74d0986 0x276322882d013a))) (q (q (w 0x185c185823b1785 0x131c22188228c63 0x18c42d382a91632 0x20845178b730f7a) (w 0x209c37689931032 0x102c37a8907013a 0x11340a888290782 0x11443cd80d5084a)) (q (w 0x18fc253849f1036 0x20b2318c0210986 0x27441386310c4e 0xf0420586f5120e) (w 0x5443cd882901aa 0x20642268a2f08a2 0x206c25184251042 0x130c010863f093e)))))) (q (q (q (q (q (w 0x20ac3218766813b 0x2a3c010809d0c63 0x19143b3409d8986 0x1bcc2be47678042) (w 0x27c41484b502d2 0x209c04e851b0a42 0x207424f881b0ece 0x16b22bec4c3093a)) (q (w 0x187c39386f38476 0xfe454848198c7e 0x2b5c39348218c3a 0x14842be809f1042) (w 0x18fc41688190a36 0x1d9c413809d0986 0x1b7438087588afb 0x12e42718717126e))) (q (q (w 0x2aec1e0882506e6 0x27c262833d1052 0x141c28d85211046 0x127440e849f1036) (w 0x130c3b388270afa 0x17cc3ed85a68e2f 0x209c2be87170c32 0x274261863f0ece)) (q (w 0x17e2010c0210c62 0x186a04ec61b07ee 0x12fc27144c3850e 0x17842ef85628afb) (w 0x1c5e14281148c63 0x2bb2393c12708b5 0xec442047598982 0x1f6e22084208ecf)))) (q (q (q (w 0xb8a40cc3b10ef5 0x13042a9492583be 0x144c28a8562935f 0x2aee1b98836951f) (w 0x194258bc0a90d41 0xcca58cc12b025e 0x1592249c4970926 0x9f417145658722)) (q (w 0x5400887e09657 0x8cc04c4b459076 0x2d7e11a8216969f 0x17225a2c00b1689) (w 0x13045b1c3f707de 0x2c0c1e0899696d3 0x28961fa8a24932f 0x247610d891d0439))) (q (q (w 0x28ba581c0d51359 0xfbc5a44b6b8552 0x15341cb838487df 0x20ec5a24b498aa6) (w 0x2dc617c82f5168b 0x2dee04d836b1555 0x2dbe5de84c116dd 0x10e25c4c3670665)) (q (w 0x2e3641987e11236 0x2e3e12d85e90b95 0x2e4e17382e51689 0x56a5cac8191081) (w 0x1ad450a4b978246 0x64c10646b59396 0x14b629686189733 0x16aa5cdc69d1731))))) (q (q (q (q (w 0x1a741054b9d8462 0x2e960598180973f 0x17442e4827f04cd 0x2eb62af862a974f) (w 0x108c20e836106a1 0x17425dbc3d7175f 0x9fc2e84bbd87aa 0x17425e1c3d50b92)) (q (w 0x2f1e1ea8bc304ce 0xa9a5e7c1dd17a9 0x5f410e4bd78352 0x6bc2824bd982fe) (w 0x2f7635b82d697b7 0xb4a4c5c98b05a9 0x6cc2a546b78d6e 0x1c9429b41b38aa6))) (q (q (w 0x2f7e1a383328e4b 0x1df25f0c9bb0249 0x92c2de4be38452 0x2f9e4e188ba97cb) (w 0x8225f4c9e10b79 0x92c1494beb8d3a 0xc5426589dc97db 0x2fc62c181b297df)) (q (w 0x83a5f9c6371521 0xc428246b78d6e 0x64c5824bf5805e 0x1a7432e820905a6) (w 0x1d2e3a5862a960b 0x28c25fbc51b09fd 0x155c3154a318326 0x18403189dc97f3)))) (q (q (q (w 0x2ff605f814c97f7 0x2ac25ffc4b90b75 0x14842d34c018bca 0x63c5c4861a9807) (w 0x99a5c4c2670e26 0xe5413e855105b6 0x1542602c56d0c76 0x301e31d846105b6)) (q (w 0x30262a9863f08dd 0x302e29e84670c81 0xb6c31c82dd1811 0x186c3898c071816) (w 0xccc1e383671356 0x172405d8c050636 0x30165b185e50b96 0x30140c782eb04cd))) (q (q (w 0x17942e585c90176 0x1354178876e980b 0x187430c871304f6 0x172418d80bb180a) (w 0x154a602c5e50b96 0x1df2603c54d072e 0x1a641074c098762 0x104424e89aa8d33)) (q (w 0x3036244846e9817 0x27024b7c96f041d 0x6744b84c0f80fa 0x304e21f89aa9823) (w 0x1bba60ac33d1605 0xdf46064c1786ce 0x25ac14c4c0d893a 0x222c0ce833d01b2)))))))) (q (q (q (q (q (q (q (w 0x306641d88ab0f56 0x6042a885710015 0xdf46068bcb05c2 0x27c60c8a2f144a) (w 0x127422886410b16 0x109418d8241089a 0x305c30d871304f6 0x17241ea85cb0176)) (q (w 0x1d364f5874c813f 0x27e5b1809f1825 0x27ae42c81210fa5 0x2d8c2e48c0b1259) (w 0x135c3b7409f813e 0x152c2a98b8f03b2 0x26ac59884671712 0x27c22b85830822))) (q (q (w 0x172405d831b16c6 0x15ac2a6409f8b96 0x8042a644118b06 0x1dbc38981d908cf) (w 0x186426a861d04f6 0x172418d80bb013e 0x126c4f44b898b96 0xca41938c0505de)) (q (w 0x10442c48a3d07aa 0x9ec3b7871303b2 0x172418d80bb0c3a 0x27c30c84d50b96) (w 0xcf41d342ef9712 0x11842554bcb9186 0x302e483815a88c3 0x26ac23082010aa1)))) (q (q (q (w 0x162451e832905de 0x7642088b890c7e 0x1c4c13d84d50ede 0xc6c04f861d0c32) (w 0x27e2e585c90176 0x217213dca0b0c79 0xbbe3cf882f11ce 0x22dc008800b0d95)) (q (w 0x1b2e117800a88c3 0x7a2505c22f0edd 0x304e10b8b8983ea 0x214c008800b0fc9) (w 0x8542c681b49833 0xec442c4c1b8432 0x5fc0be8216983b 0x307e0c880110016))) (q (q (w 0x307a60cc0151831 0x161c5ce4c1f802a 0x172c53186da973b 0x308e2c382169843) (w 0x16aa612c5870b59 0x2f341a74c2783f2 0x30ae26085049853 0x2e72616c3350a09)) (q (w 0x15bc2a64c2f8aea 0x172a618c58b03ae 0x267424d4c338e62 0x302442c4c3593d2) (w 0x195438784bc986f 0x30ee51684b29873 0xf645d747e98fd2 0x11c45368386987b))))) (q (q (q (q (w 0x30fe164800a870f 0x140a620c58b1691 0x175446645038b12 0x1e4c2ea878e9887) (w 0x311e2ea88a2988b 0x31262c185850e3d 0x2962625c4b91079 0x3102626c37506de)) (q (w 0x77c2a94c4183be 0x2d662e98b58989f 0x1dcc628c3b10fa5 0xc9c194849a98a7) (w 0x1e1a62bc4b118ab 0x315425a4c598762 0x12b623984ac98b7 0x317620e8ac701e5))) (q (q (w 0x317e01680330435 0x1492630c1d70821 0x149630d861d06ce 0x18fc0fc81fd042d) (w 0x3196284859e98c7 0x44e0b580430225 0x27ea3edc49f0fb5 0x1740a149fb850e)) (q (w 0x16bc2c285268287 0x18fc2d64c678b56 0xdcc22e4c698956 0x25360e1894c98d7) (w 0xf845da800906a1 0x31be0e6853498db 0x31c61b3836111e1 0x31ce1a7800907b9)))) (q (q (q (w 0xcca63ac2a704cd 0x12ca28ec5690a3a 0xb0c1514c7782de 0x12e447f8ad898f3) (w 0x2d760938b5c91ff 0x31ee42e842f0f3d 0x1b9a63ec3c10e4d 0x187a63fc799085e)) (q (w 0x2ec1364c818586 0x32161b988d09907 0x2b4a109c2130c81 0x1392643c41906c6) (w 0x15c10b47118e22 0xa8c059826c80af 0x84c1514c89854e 0x322e2c586408427))) (q (q (w 0x12ca02bc0570435 0x1d0c2df4c8d9542 0x19023a1c3c115fa 0x8ec5a24c8f8b1a) (w 0x324e09087be9923 0x323264ac48d1251 0x10f45124c97892e 0x131e18e84c69933)) (q (w 0xfba398c31d0e61 0xfe45f943ef882a 0x237e25088de882b 0x2622598c5831661) (w 0x161459449898b16 0x2a7618c8a9c9653 0x1dba51ac31b1469 0x190c35f476f802a)))))) (q (q (q (q (q (w 0x28563228a148d7f 0x178a1f2c31b07c9 0x5ec5f745e38656 0x147626b851c97df) (w 0x2c2a545c9551515 0xc4c1e54b0b936a 0x2dae2c18b6a8797 0x149235ac6450d69)) (q (w 0x191c48145259386 0x29f63218a7c9207 0x158a154c5830551 0xc843954563899e) (w 0x2a3e2668a8e8e57 0x2a02267c4cf0c61 0x161c3204631899a 0xf7e4aa83de9503))) (q (q (w 0x20e04180070109 0x21607b800901f1 0x152c2a6805f0709 0x3e624e8a2681ef) (w 0x2eca3b7c1910edd 0x16245b74a278c8e 0x2ece0078bce96df 0x2f4a5e7c5831599)) (q (w 0xc9c3954bd38b12 0x1d662c487588e57 0x30625f9c43f1869 0x17ec2e54c1990a6) (w 0x8dc2d645fb94c6 0x130420f834e986b 0x12e4272441f91e2 0xdc27a81b49937)))) (q (q (q (w 0x15c0fc81e889eb 0xaf460f4c9d842e 0x32865178b3a993f 0x2762651c0f50549) (w 0xcf427349d9864e 0x329e26b80f6994b 0x32ae2698ca9865e 0x26ea656c2bd1365)) (q (w 0x16a24ddc26d0012 0x23222d4c4d509ae 0x32742d54caf867a 0x32ce2c385aa9963) (w 0x149a016c02d054d 0x6a429249d993b2 0x440c8817c996b 0x13fc5e68528996f))) (q (q (w 0x32ee1d887889973 0xaea65ec3b10f21 0x237265fc6650d66 0x792660c8c90a12) (w 0x330e2a6854b00be 0x2efc02f81f303c9 0x13e42e54cc59322 0x186c13f82a4998f)) (q (w 0x332e12c82a29993 0x33362a68c070b01 0x333e462850911b1 0x1b225ecc01517b1) (w 0x8bc3658011002a 0x4400a86e68d97 0x1412668c8bb0016 0x133c3174c299852))))) (q (q (q (q (w 0x225a66ac62d19a7 0x14e266bc8930baa 0x15d42d54cd986e6 0x337624e8c8e99b7) (w 0x11a66fc0b101e5 0x12742374ce186d6 0xb9c1728c1e99c7 0x339e2c185aa99cb)) (q (w 0x14e2674c2611841 0x127c38a47298e52 0xadc060827899d7 0x33b624b8a2c84f3) (w 0xe0c60685810aa1 0x158e1da8562981b 0x327e2698731193d 0x22ec45b85d5117d))) (q (q (w 0x25042ea846099df 0x2c00880150dce 0xec43c74cef99de 0x1b1a679c8d319e3) (w 0x540c14cf5876a 0x33de269800b0022 0x5f267cc2570edd 0xfcc2fc4cfb802a)) (q (w 0x33f61d8879287e7 0x33fe46b85d511a5 0x34063eb847d1149 0x2b92681c5d51089) (w 0x14243054d058972 0x342605c85d09a0f 0x53405f80c117f5 0xf542e44d0b829e)))) (q (q (q (w 0x343e1ea8ac69a1b 0x344608f811d0ca5 0x344e0288061029d 0x2c5268ac6dd081d) (w 0x8dc10c4d178706 0x26542a842378b0e 0xcc15249958a9e 0xa9268cc261051a)) (q (w 0x34760198d1b99f2 0x108c4c383611451 0x10bc57e4a29883a 0xb6017802c9a3f) (w 0x16b2690c58b0aa5 0x3bc15249d993b2 0x34960d482a29a47 0x2eaa693c42f1205))) (q (q (w 0x2d643164bab8c86 0x1c043aa8b5988b6 0x3202694c90b11ee 0x5bc185409d813a) (w 0x34b612582949a57 0x34be30d82c919ed 0xe9a698c2bf19ed 0x1d92699c90b126e)) (q (w 0x1e6202dc05b00be 0x2c3d58011002a 0x2c38347998f56 0x34d645780150022) (w 0x34de00a800b02fd 0x34e61618cf70bf5 0x245c69dc1210f91 0x1c9448c4d3d82b6))))))) (q (q (q (q (q (q (w 0x146c0704725839a 0x16ec39f82089a7f 0x13a41d285388e7f 0x254447e89ff041e) (w 0x6740e682d30d76 0x26cc3648d350972 0x92c2c385850b06 0x16ec28380409a83)) (q (w 0x67447e89cf09ca 0x1b2435d86b90972 0x8140e68d3f05a6 0x26ca020c24b0512) (w 0x27e469a804116be 0x5fc1758c191a82 0x33dc3b7898f08c2 0x54008800b02fa))) (q (q (w 0xbec0c885fd17ce 0xa8c5a2404185ee 0x54005817d0082 0x17f45f380110ede) (w 0x10617b82fb0322 0x2d7e26a84d70b4d 0x1f4269fc9cf0cf1 0xb4c16a81cd0242)) (q (w 0x350669e86771276 0x28026a1c5e50c35 0x2dfc28c4a01839a 0x34ee0988d3a96ff) (w 0x135430985211645 0xbec18181910b5e 0x12d2591c0410592 0x18643198c690612)))) (q (q (q (w 0x64426b8573145e 0x1041648b230aea 0x351618284b498d3 0x28bc63485211296) (w 0x135c2ba85730322 0x10602082c91646 0x27e2591c58501c1 0x146c59149f98b06)) (q (w 0x351e2d48c1e98d3 0x34c3d24d498b0e 0x67432c4d4b81c6 0x20bc0e6883e8cb3) (w 0xbc0f482189a9b 0x48c3e04d4f800e 0x1e7c06a884c9aa3 0x1e7406a88349aa7))) (q (q (w 0x243c48b4d559a96 0x4400c4d578416 0x5400586c89ab3 0x35764558d5b8022) (w 0x26da230c01508c1 0x34c0378d5f833a 0x35863cf877d10aa 0x2aca6b1c06f0f15)) (q (w 0x90456d4d65885e 0x2fae5f5863c9acf 0x35a6422819d118d 0x11b227fc58509fd) (w 0x12841ea8a6d1452 0xd8c1b388de9ad7 0x237c2768c869adb 0x35b41998a9d0ea2))))) (q (q (q (q (w 0x11b45368a0d0eca 0x2b6254ec3d50942 0x1f41d34c878c8a 0xa5a6b8c33d1adf) (w 0x4842d94d7381c6 0x6dc13b81849aeb 0x1f44db4d7789a2 0x35ee03e815c9af3)) (q (w 0x19426beca7516e5 0xf045f24d7f80ea 0x136426a861897cb 0x360e2ab8c6e9b03) (w 0x2c2a6c2c00f04cd 0x361e18e831b064a 0x10726c4c2610b99 0x24e422e4d8b8166))) (q (q (w 0x318e0d48c629273 0x4c46c6c06f02b5 0x36461c185529b1f 0x364e2ea85e11871) (w 0x69a6cac51307f9 0x69e104820b003e 0x365e15982af0ca9 0xa8a6ccc36d1611)) (q (w 0xf6c4fe4d9b99f2 0x367e4ff85349b3b 0x4c46d0c96d05ad 0x4b43254da3910e) (w 0x190424e8da2825b 0x369628d861a9b47 0x27026d3c4510c39 0x14742d54da98196)))) (q (q (q (w 0x36ae09087c68a3b 0x367e2ab8d9f190d 0x6d26d6c63109c9 0x308c10c8daf805e) (w 0x36ce5a98c8c9b63 0x36d644381311635 0xf726dbc5d317f1 0x11726dcc5d114c6)) (q (w 0x1fba297c62f0a5e 0xdcc5c14dbb948a 0x174444786450772 0x161c398858b1122) (w 0x1e0a5c1c1310c82 0x245c59b806714d2 0x18f46d189070386 0xec43c14a698262))) (q (q (w 0x25d44c98b589b47 0x36f617c87ee96b3 0x8cc5228a030fdd 0x3554033878302de) (w 0x4c44758917166e 0x18fc5344dbf8c7e 0x2a5c6d74a699706 0x224411a8219042e)) (q (w 0x29a43218645112a 0x19dc49d82d70386 0x2e0c31f81311b7e 0x36dc4474a69910e) (w 0x161c2c58c331122 0xbd46de4a9790c6 0x12340b489289707 0x36f609087c71b6f)))))) (q (q (q (q (q (w 0x76c4ba8a970c81 0x19145408890952f 0x2134534849d152e 0x2a5e0b784e094d3) (w 0x196c11a88eb1aaa 0x191435e88951122 0x4c46da82d50c86 0x36d641a824b110e)) (q (w 0x22443228dbd1635 0x20d46da824b046a 0x22526dfc84d1126 0x5643218d55152e) (w 0xb5435e865b1636 0x36d41258dbf1b7a 0x2a5e4268893106a 0x12c26dac7f71429))) (q (q (w 0x29a454b4dbf891a 0x2a5e49e815e94d3 0x36f44434dc185ae 0x1ce46434dbd8262) (w 0x3716164861c9b87 0x37c3254dc78bd2 0x7d40048c1a9b93 0x9f41808267045e)) (q (w 0x196c311815b00ce 0x1f1c09082d50d7a 0x29a4120884d1706 0x44401489e694d3) (w 0x4461408285022a 0x12d208aca751545 0x127423649e782da 0x373629085ac9b97)))) (q (q (q (w 0x1fba6e7c24b1635 0x225c6e8c2f705f6 0x241c59b4a6994d2 0x375649d8a049ba7) (w 0x223444889a10ed9 0x28061b98a008edb 0x264404f85550e69 0x13a41ac85188e6b)) (q (w 0xe64199435989ca 0x1cd228cc5ab138a 0x2dec2d747358982 0x4b6094812c9baf) (w 0x26fa6eccb6b0c3d 0x376e6de807d0c86 0x22526e4c0db1b91 0x29a444b881b1bb6))) (q (q (w 0x6743b64ddb909a 0x1f4105820f043e 0x24ec4a881db0c8a 0x36f441a82d70d76) (w 0x1c3425f84e49bbb 0x1be432885071bbf 0x37c148888d08a2 0x28840af87351aaa)) (q (w 0x23dc4a3865b0eaa 0x20d43f688611216 0xd6239ac88f0b62 0x19543878723097e) (w 0x83410f82250eda 0x17f42d887ed1112 0x66c0ca8a468edb 0x57a6f0c1c50396))))) (q (q (q (q (w 0x1c6433189071b92 0x2224430876d044a 0x36ea3b6c20d0fda 0x1e0c0b885ab0ad6) (w 0x3784106821f0eda 0x1cd432288910b06 0x222443082430492 0x70c6de88350fda)) (q (w 0x73444781c50396 0x36ee11d8acc8edb 0xb346d385e90fde 0x196c2c1815f1aaa) (w 0xb5432286bd1122 0x26826e4cdbd1636 0x1be432885071bbe 0x57c6aa80df08a2))) (q (q (w 0x1a6c3228a210cb6 0x37843b687350d2e 0x22244308dc90492 0x36f42d888350fda) (w 0x73444781cb0386 0x213444b8ddb1bba 0x206c03e8a691036 0x36f453c473594d2)) (q (w 0x20d403e88930496 0x29a442687351036 0x9ee0e6827a8e6b 0x1db6106893f052d) (w 0x122440dca2f0965 0x125c40d4a699252 0x1fdc35f4a798962 0x159c6734dbd8eaa)))) (q (q (q (w 0x376e2608c049b93 0x14626bfc0791afd 0x5bc4a4451987ea 0x3776486815e9293) (w 0x369a39acdd10e69 0x1f40aa4da7859a 0x377e0b88b1c82ab 0x30a26f1c90f0415)) (q (w 0x15dc19d4de58982 0xb4a19dc5ab0b5a 0x96456d4de7839a 0x37ae06588ea9bd3) (w 0xa8c02b8c5f1749 0x367a5ebc1a917ae 0x2ddc16a4d9f8972 0x37b625c85be96ef))) (q (q (w 0x305e3448c171a85 0x17cc37783670c39 0x9645e049119222 0x350e6d5884c9783) (w 0x36ae0ed8a090a71 0xa8a1acc72306b1 0x240a391c27d0502 0x2ab26f7cbab095a)) (q (w 0x1f448b4df18262 0x37d63478a149be7 0x1fda503c373140d 0x28bc2574df782da) (w 0x37ee0b684b09bf3 0x2f760e68bdd1231 0x44613e81110541 0xb0c28d823515b5))))))))) (q (q (q (q (q (q (q (q (w 0x1f542ea87d88543 0x2d065a082549bfb 0x26626ffc0711331 0x1bc4db4e0180fa) (w 0xc3c189840e9c07 0x5e40548b409c0b 0x2e7e5cf863c9683 0x95636386a504a9)) (q (w 0x1f42703c3c10e11 0xcf44f74e098982 0x17142e3809e93df 0x383603789c09c17) (w 0x33e2707c36b0089 0xf045b94e1185ce 0xf045f486769c27 0x1f40104e15972e))) (q (q (w 0x386620a861c9c2f 0x35ea70dc1d90821 0x4469b4e1d81aa 0x34441fe4d378322) (w 0x5400881449c3f 0x388e03787909c43 0x1532230c8b708c1 0x389631f8cf71a6e)) (q (w 0x44713c17d0545 0x32c6074e298016 0x1f4c09188a09c57 0x34dc71082e29c5b) (w 0x2e6e5cd82a69c43 0x2ad2717c907172d 0x32c5cd4e318242 0x2aa25cdc9c10c7a)))) (q (q (q (w 0x2ddc55449139226 0x38d61208b1a9c67 0x2e6a71bc07d1735 0x4844df4e3980de) (w 0x134426686089c77 0x221c07188369c7b 0x390609586c49c7f 0x390e18e831709f9)) (q (w 0x512722ccf915b5 0x38820a2c0070012 0x546ac4e218ede 0x9fc3b74d598016) (w 0x3926098882e9c8f 0x38a2725c5f10c39 0x6047134e298ede 0x27b64f688ce9c4f))) (q (q (w 0x39360bb8175041d 0x393e18783111685 0xeda355c6ab0531 0x245a1dbc6910dc2) (w 0x241c6f946e18cb6 0x394e0c98c289ca3 0x2faa5a4c63f1691 0xb2c22d4e558326)) (q (w 0x272427342cb88ba 0x18724e4c19d067a 0x6746524e578bd2 0x272610f89c8994b) (w 0x396600980170d91 0x1b5a72dc2870c39 0x3976008800b002a 0x215272fc33d0f9d))))) (q (q (q (q (w 0x543684e61867a 0x16fa731c0110016 0x23ea732c24b0782 0x399e44c87f110ca) (w 0x200c458887711f5 0x336e0fd8cda9cd3 0x18fc2a681f51985 0x4c18c8bf09cd7)) (q (w 0x34543574bf1863a 0x39be2f4861a9cdb 0x30b2738c3270eb1 0x274416c4c2d8326) (w 0x7345784e738b7e 0x7343948b0895e3 0x4bc1bc845e8e53 0x39d60f98d3686f3))) (q (q (w 0x56a73bc19d1935 0x38bc3814e798242 0x39ee03e8b969c5f 0x39f63b780151b71) (w 0x363e42b8d8f0f15 0x34f273fc07d1cf1 0xbdc67b4e8180fa 0xbdc6684e8385f6)) (q (w 0x1dbc6dc4e8585f6 0x9f414385ca9d0f 0x3a2e09089ca9d13 0x25a746c85d0fae) (w 0x3a3e004800f010e 0x3a4642c81cd1195 0x38a2749c91710bd 0x82714c191002a)))) (q (q (q (w 0x5ac5e24e959736 0x8403e8e949d2f 0x1ade0e686b69d2b 0x20ba5f1cbe310b1) (w 0x9c04d4c939926 0x271c04b8059010e 0x33f446b4e9983fe 0x18fc6548e209d37)) (q (w 0x32a469b4e9d99ee 0x32a667b863f1692 0x243e106890f02bd 0x1dca74fc07d0242) (w 0x8a4750c77d0242 0x12e47394ea393d6 0x363e6c7889e9ce7 0x2aa26ddc63f1b75))) (q (q (w 0x38343c14ea58196 0x3aa615e8cd09d4f 0x3a1e00a8cf71d0d 0x54008800b0fe5) (w 0x398e4598e629d57 0x2172756c9eb1569 0x3aaa757c8a50262 0xafc5864eab9136)) (q (w 0x35663c38d58961b 0x3ac64d781f9177d 0x572759ce1d0f6d 0x64c6654eb580de) (w 0x8e411e8e629997 0x3ad606a8eb49d6f 0x56c538806f0ee1 0x3aee6c687829d73)))))) (q (q (q (q (q (w 0x225a07fc0ff0299 0x39ec3ec4eb39d66 0x225c5b087d89cf7 0x29f42304ebd8f6e) (w 0x3b063918c889d7f 0x225c44a8cd70c59 0x56c53a8c6a9d87 0xa940d680f49d8b)) (q (w 0x1dba763cadb0546 0xbd42304ec997ce 0x257c37d4ecb85f2 0x2d6a37dc947156a) (w 0xbe469a4b5b88e6 0x59452d4ecd8fa2 0xbe417a8eaa9d9f 0x3b4e3b7898e9da3))) (q (q (w 0x3b1c27c8aeb0029 0x9841468a3705ce 0x28de32082c31386 0x330a559c06f1565) (w 0x2eba76ac5830ace 0x2ebe1538423006e 0x13dc36d83f711bd 0x3b5e1ea8c210b9a)) (q (w 0x1b6c19683f91515 0x3a4e74988a687f3 0x3b6615e876f1a71 0x229a27dc4fb0845) (w 0x32da76dc85f0262 0x1df265bcecf05ea 0x56403787850262 0xaf469c4ecf82ba)))) (q (q (q (w 0x33a427c871e9a73 0x9841528a530586 0x204475f8cd089f3 0x3a3674688ce94a7) (w 0x33261618cc90139 0x3afe46b8a7d11a5 0x3b766fe88f30f9d 0x3b7e42f81cd11a1)) (q (w 0x1a74107804f02b5 0x1d4485863d0cb6 0x49401b8be080eb 0x49620e84210f76) (w 0xb0c4e182e71c89 0xb94279809c8f77 0x2352279c2c30c82 0x8ec2d74be19d7e))) (q (q (w 0x1dbc0058a409c8b 0x6440058cfa9483 0x1bc5ee4cfb8022 0x216446589eb0f1a) (w 0x3b8617c8e629d7f 0x5f463c4ee385ea 0x73472a4ee5802a 0x3ba66a18eba9dcf)) (q (w 0x1f04775c123109d 0x34d410f8ee69ddb 0x1bc4df4ee79832 0x3bbe28d8c80937f) (w 0x26524b6c96d1d19 0x9f456d49958aaa 0x3bce0378e789de3 0x37a652d8de90601))))) (q (q (q (q (w 0x26ee56d89bb1911 0x1e2c3c6855718c9 0x9ec60c4ef58f26 0x2b6c12082591a6a) (w 0x33fc5ff4ef7840a 0x310a77cc8d31196 0x17545fc4c438aae 0x230c46488c51182)) (q (w 0x3bf611d8bce9df7 0x3bfe55488eb0f91 0x392780c0cb1c19 0x248c1054f038aae) (w 0x3c163e68e5c9247 0x39725ffcbff1155 0xba43e682e505ce 0x3c1e50a88a09cbb))) (q (q (w 0x1f42784c5d51205 0x1b42503c7c9140e 0x1b9e36486e713ae 0x1f5c46c8a4f1149) (w 0x1e3a785c85d11ba 0x12846874f0d80e6 0x2a7626a8a9c9a1f 0x26ba6bbc1751aed)) (q (w 0x162475849af8b12 0x1b2e45586ca9d63 0x2f5a20fc589083d 0x191c6324bd78b1a) (w 0x384626a8e1098cb 0x4426c9c17b1b25 0x5e46f041118502 0x5860b08db29bc3)))) (q (q (q (w 0xcea523c179148d 0xb0c04e433b831a 0x364e2688d92813b 0x2ffa28cc5a90a31) (w 0x1dbc69a846119de 0x13cc6cd4bff8482 0x235477c88c289e7 0x224467f8a3a9b37)) (q (w 0x34da6d9c7b111aa 0x14ec38f4ef983f2 0x7ce0f981e68a77 0xc141528c83175d) (w 0x177c15c85629907 0x1824307859f0bc2 0x1a946bf815c8ac7 0x9c415282510196))) (q (q (w 0x288c2dd83c50482 0x273c31e89070512 0x1eda1e2c2ab128e 0x31142ea806f1742) (w 0x1ec475a878c9aff 0x2e860378ba09e1f 0x1eba788c7730f2a 0x3aca789c78b1742)) (q (w 0x35fc7878f1317f2 0x23dc31e8755120e 0x1e245d087ac9d67 0x3c3c481892d1e2b) (w 0x3c5e31e8d7f120e 0x3aca78cc07d1605 0x2e843d94eb39e2e 0x3ace7598f178f1e))))))) (q (q (q (q (q (q (w 0xadc15c8bfb011d 0x19a408080d1019a 0x8a447b8ea714fa 0x224c3c1889100de) (w 0x1fb444488610f8e 0x19a675987a5112e 0x1e443da8ba11129 0x31ea334c6691743)) (q (w 0x46c090824105c6 0x82c75c85bd0386 0x254448389cf0806 0x2b6431e89471382) (w 0x1dc42ea806f0452 0x1e543d987b70f62 0x387c75d4403885e 0x3a9c48380d10766))) (q (q (w 0x224421884330c7a 0x222443087c70f06 0x19a420187a50fda 0x5e41e244039742) (w 0x273c51185bb0626 0x54c10643c5928e 0xcd42d6840d043e 0x161427f84fd0326)) (q (w 0x131c78984b91e2a 0x251c4af8ad912a2 0x115c31e89071d72 0x3c4475c8121078a) (w 0x241c47c86090a0e 0x23dc31e8d7f0e92 0x2eaa1e2cf170806 0x196c31483fd0902)))) (q (q (q (w 0x1e8421584271216 0x1dc403787970f52 0x1e543d987b7085e 0x27721e2c3c5085e) (w 0x23c75d8221023e 0x404335865b17f6 0xadc15c80d1019a 0x1fb453e89c11216)) (q (w 0x1e0c03788611112 0xff42408ec2811f 0x10c42198ebb1a22 0x23c068865b0eaa) (w 0x1bc4e0890b11ee 0x21843e388930f06 0x1e9444b87ed1112 0x5bc5d0808f878a))) (q (q (w 0x2b6a080c16902e2 0x1cec37d42b99a72 0xee43c2877d1b12 0x196c0ae840b00de) (w 0xa921e2c90b0dba 0x354c1308427860a 0x10bc3b8442b8196 0x5741e2806f0f22)) (q (w 0x3ae409181210856 0x5bc4858f110cb6 0xf16080816902e2 0x162413082e70571) (w 0x10bc3db42b98c82 0x190415c84f88857 0x270432d80cb1dd2 0x1e0c03782051216))))) (q (q (q (q (w 0x5c40b48101078a 0xae624589aa8203 0x1df2080c2eb0201 0xf160908d531c1a) (w 0x196c7748eb91e22 0x5bc08084339216 0x3ae2080c16902e2 0x242c788865b078a)) (q (w 0x11a41318142878b 0x1ec227cc5d108da 0x29d439344ff8762 0x19a606a8aa88c53) (w 0xf1408082050f75 0x404473817102d2 0x270c17384f28cd7 0xf1433581010586))) (q (q (w 0x404473817102d2 0xa947088cc8878b 0x270432d80cb1dd2 0xf143c1806f1216) (w 0x5c40b481010586 0x239c0b4843305d6 0x10ca1e2c1710202 0xf1451b817102d2)) (q (w 0x406102810111ce 0x1e2a1e2c31b0b91 0x73474884338452 0x19dc49d82d709e7) (w 0x12cc59084528cd7 0x29f237dcc5708a7 0x2eaa256cbab095a 0x221c5c187c708fa)))) (q (q (q (w 0x1f623d2c897112a 0x11f43e04a37824e 0xf0453f4cc9909e 0x29fe4528d0110ba) (w 0x33443f7842f11f1 0x1b9a688c79919de 0x1fdc5d546e798fe 0x1f5c53f88dc98ff)) (q (w 0x16bc1b3845294ff 0x33026bfc2010966 0x229a706c98114fa 0x35468f4e119d7a) (w 0x224c5b087d49c3f 0x1bc5cb4ea78f66 0x1e4c45387d91d67 0x204470987ee9d73))) (q (q (w 0x264c72e8eab08c2 0x397617282e703b6 0x344275dc205047d 0xbe475d8d118556) (w 0x100e080840305ea 0xbd47688e1f0f31 0x1bee4a3895f0df6 0xc2c70882ab0959)) (q (w 0x196c37d823905f2 0xbe466846fb9216 0x29fc70fc2f51c23 0x3a9a37dc7a50df6) (w 0x100c37d88a31d96 0x3974080890b0cb6 0x1bee0988bdc8807 0x100c08082c11d75)))))) (q (q (q (q (q (w 0x2eac2398a7a9d4f 0x37ec23987269d77 0xf0475d885f0fb2 0x37de6fb8baa9d77) (w 0x204275dcebb114e 0x3aec17a8ebd98fe 0x29fa75dc1db1326 0x3aec45d888102c2)) (q (w 0xc2c0fd8ea70f4a 0x397420181010582 0x1a8c1d6831e8f4b 0xeec056856104a6) (w 0x11cc1378b730c5e 0x5846fd84610faa 0x228c0988b1b19e6 0x224c42d88db11a6))) (q (q (w 0x21ec45b887d116a 0xa2418581fb0f4a 0x100c1608e5d0202 0x76c4c988f70eaa) (w 0x2eac2178b5a84a7 0xb943cc88110fde 0xb94668440385ce 0x94c201856185ce)) (q (w 0xb9c17284608807 0x2042201c4030d47 0xb9c11f8cd11bee 0x12c23d2c2c105ca) (w 0x1e942304a7f944a 0x81420182e705ca 0x2aa43ec44038202 0x217c40880d505ea)))) (q (q (q (w 0x7ec63f88970f6e 0x1f623d2c90b0cb6 0x225c3db885f0cd2 0x344425682f916b7) (w 0x1e94522830b0556 0x404201890b0cb6 0x1e9617a8cd0895b 0x2aa46fbce1f0fad)) (q (w 0x22543da885d01aa 0x100c485865b095a 0x2aa46df87d4895b 0x1ecc449885b01aa) (w 0x196c1298101095a 0x8fa201c4031216 0x122464644ad8582 0x22fc4428e1f9bf6))) (q (q (w 0x94c10284ad1b7a 0x36f6080840311ee 0x22ec4408e1f0959 0x94c08082051b7a) (w 0x387c67984ad8806 0x100c25688b710fa 0x1182129c2530202 0x3546df8ed11a3e)) (q (w 0x23c5c182f50f32 0x94c11e81fb0202 0x251c4af823d1742 0x35fc688408f84a6) (w 0x4040478a450616 0x31fc668408f84a6 0x100e17284611022 0x12b64428a7f1d71))))) (q (q (q (q (w 0x31fc42d8aa90fa9 0x3a40228119095a 0x63c14281110196 0x196c4978e970602) (w 0xc2c0fd84031216 0x404129808f0582 0xbd475e8460808b 0xb0418581fb008a)) (q (w 0x442022c101011e 0x11466887911e02 0xb0474b830b03f6 0x1161298101011e) (w 0x3b2400580111dc9 0x270c2fe82e50322 0x32da047c1fb0586 0xc04644800b002a))) (q (q (w 0xe6c043809281d3 0x5c0078ca114f6 0x186c67089c31d8e 0x2b6c0d682c311ce) (w 0x3a413e82870e46 0x7ec4e18205047e 0x404161830b011e 0xa8430d4093808a)) (q (w 0x3a6161827d050e 0x3a404e851b1375 0xb0c185808f0126 0x1160808205008a) (w 0x2272049c6390961 0x103457e8119867a 0x242c32d8d3c84a7 0xe6e5d884ae850b)))) (q (q (q (w 0x11cc1cd44038916 0x100c75583c10e4e 0x3c140ed89930126 0xbf46e88c1908c2) (w 0x11417b82eb05f6 0x33ec64440938202 0x270c17582fb0737 0x11417b80930586)) (q (w 0xe2c18a8944808b 0x7346c18537034e 0x22ac76c40938aae 0x177c0498d35125a) (w 0x133428a85090a26 0x260447c895113fe 0x1e6460c842f190e 0x204466887ef1cc6))) (q (q (w 0xaf415580450512 0xecc47d41a78582 0x17842ef85150a26 0x1df451d8563095b) (w 0x21243f1885918f6 0x1e7c42e885f10a2 0x23dc3a48733109a 0x144c2ef8092928b)) (q (w 0x38f466085150a12 0x23dc3a4898111f2 0x2b644a881db1412 0x137c6c140938896) (w 0x24c46e88c70aae 0x23dc39981cd17d6 0x275a049c1db1412 0x233c3d788c1085e)))))))) (q (q (q (q (q (q (q (w 0x155c63240938126 0x2254446888f09bf 0x23dc3998093112e 0x247c2658c388127) (w 0x29fe2ab8d831242 0x1ccc53f806f0f25 0x76c50488f70eaa 0x2b644a8891909b6)) (q (w 0x388c0e68beb02ea 0x2e8656c89511232 0x10bc51d84ad1301 0x1ffc43987af115a) (w 0x233c468888f0f16 0x1d2414480931742 0x3c3c44844ad91ee 0x242c32d8945095a))) (q (q (w 0x26042848cba895b 0x2e861d88770928b 0x2e844a2842f1b45 0x1bc3c34945997a) (w 0x216413d88ca97d7 0x31fe66386409873 0x964143872315b6 0xa1c63f87229943)) (q (w 0x38144304c7f84b2 0x12c42398cd4996f 0xc0c71b4cc786a6 0xb9c69c4cd5843e) (w 0x354c6074ce184c2 0x33541858ce10582 0x29fa6d1c0450202 0x2aaa53fc27b02f2)))) (q (q (q (w 0x10bc4c08515198e 0x223c3ff88730f5e 0x23dc3aa873314fe 0x24c26d81db1412) (w 0x1edc54387d88127 0x25b253fc8971dbe 0x16c414484ad0126 0x29fc0ff81ed0556)) (q (w 0x33846d181a705f2 0x335418582c1008a 0x27ac16b40938202 0x69c17c80931d22) (w 0x33846d181db1276 0x1140808cd50616 0x2a426586a08127 0x73416b8d83123e))) (q (q (w 0x18ba256c55704f6 0x2a3c363891f8902 0x177c4c081850a26 0x1ebc51d842f0bc2) (w 0x1ffc43988ad1d9a 0x1d543a484ad111e 0x76c504893b11ee 0x334417c896c94ff)) (q (w 0x9d458b4dbd99c2 0x1edc51d827b05ae 0x22f444b88d11dbe 0x89c1118dbd14fe) (w 0xaac52285b10512 0x24ec47b87490582 0x4041858ce103b6 0x6f43504a7f808a))))) (q (q (q (q (w 0x10bc2f080a91302 0x1ec451d82d703da 0x22c47488c391cc6 0x29fc46a88d71122) (w 0x76c3a4893b0126 0x16c41448da311ee 0x338416082ab148a 0x1140808cd50616)) (q (w 0x12cc5098aaa8127 0x69c0ff89450153 0xc2c67082c10556 0x24c496810119aa) (w 0x7fc05441a7808a 0x114e66384528d43 0x22aa3bac77f0eea 0x1e6476c842f13ae))) (q (q (w 0x1b1a4a2c2c10556 0x18bc509c1850902 0x2914350894494ff 0x114a4a2c30b0582) (w 0x1dd44a287ed10c2 0xc2c16088f70eaa 0x2044350879288a7 0xc2c1608a4508a6)) (q (w 0x3344350879088a7 0x69c114822708a6 0x335418582c1148a 0x114049892d0202) (w 0xf341ba8b5c834f 0x35c36184810c96 0x6143318e69019e 0x17842ef840d0812)))) (q (q (q (w 0x23e44af85110a1e 0xcf44a387d31302 0x230c0f682f9085e 0x22c442c8e630f62) (w 0x235c44888771006 0x24c49681a711aa 0xc2c15582c119c2 0x16c40808cd5148a)) (q (w 0x328469a4093808a 0x81431e8b05039a 0xc2c0fd821f008a 0x368c04984570202) (w 0x9ec1208d38819f 0x115c6bf82bd1a6a 0x368c0498101008a 0x24e06783030582))) (q (q (w 0x33e447842f0f5d 0x1b9a06bc2050b1d 0x1fbc0058011002a 0xcc415c895c834f) (w 0x1cec54d422789b2 0x3a0c113876f0b96 0xbdc022864105f6 0x82022c1010126)) (q (w 0x40632080938b1a 0x9ee632873711e5 0x2bea15cc74b11e5 0x175413d44538246) (w 0x163465c427b8aae 0x137c36546c38352 0x26047068cce8dcf 0x223421787ac8e6f)))))) (q (q (q (q (q (w 0x2154217827a8e97 0x213442f885b10b2 0x1eda13dc8570f3e 0x240c2ab8cd70cd2) (w 0x310c468477598ca 0x3bec63289030eea 0x10ac44b47759dba 0x1d2c63285570857)) (q (w 0x29c23bac775019e 0x1fb644887b113d6 0x1d243aa865b0eea 0x9ec47b890b0e66) (w 0x1dd606a8e3084f7 0xcf420649458fae 0x1754479874912ca 0x216442a8d53085e))) (q (q (w 0x1e7c426885f10b6 0xec4622496590ba 0x2e143c44a719206 0x2bee5388a9b937a) (w 0x1ec44f580d512f5 0x2bec46188910f1a 0x1ecc35f87b695f7 0x2c5c2178ec2962f)) (q (w 0x23dc3aa84ab08e6 0x2bee57d8b17884a 0x2bec44a89450f69 0x77c666494592ca) (w 0x35724b2c58b05ce 0x18ac3ad88ef11e6 0x398c3cc8557085e 0x34d43f78cef1022)))) (q (q (q (w 0xae23adc2e505ce 0x21542ab8c7b0baa 0x213442f885b10b2 0x19a415d42b990ae) (w 0x9dc11586650d66 0x3b740dd8cd7188a 0x1d2439b89031c7a 0x238c485865b11ee)) (q (w 0x8ae4a38a210a12 0x2aa425c840515c9 0xaee21787950f66 0xaec66b8bf9112d) (w 0x23dc3aa822b019e 0x242c32d89471442 0x1ec433487d28457 0x196c77d822b1122))) (q (q (w 0xae447b890b0eaa 0x2172115c75b04f6 0x1ed406a85611c62 0x8ae11588950fae) (w 0xb9417389651365 0x8ae262822b128a 0x6a42c689a917ad 0x5c4115802104f7)) (q (w 0xc14183816902de 0x16aa15cc0450512 0x2a0401042bb93b2 0xae4332c045080b) (w 0x18ac23e8dfc8573 0x1ace3158c470c5e 0x1edc65780711605 0x23ce21788970f26))))) (q (q (q (q (w 0x251636184d312ed 0x34424d4c58b0a99 0x11401049b38582 0x155c3268c6493b3) (w 0x131436589651a6a 0x7ec1728e63043e 0x27642b08cef191e 0x1140fd82e512f2)) (q (w 0x323c4b2875a93b3 0xb046568c9f19a2 0x2764522830b05ce 0x8aa3adc2b9008a) (w 0x844a282890466 0x33bc693422b808a 0x1b2c3cc8e6319a2 0x8bc11582f51706))) (q (q (w 0x8ae0228021128a 0x2ad24ecca711d59 0x12cc21289d9137a 0x8cc18081110196) (w 0x37bc23049d9845e 0x3b8c4bc86cb19de 0x251411789d905ea 0x8ac022875b0042)) (q (w 0x32c71849d98572 0x334417a81110fae 0x8ac07e89d905de 0xae41448233045e) (w 0x446022875b0042 0x2c5c115c73717c1 0x26a46da88ce85df 0x237446a88f70eaa)))) (q (q (q (w 0x26cc10081f505de 0x29140228021098a 0x44418582c10556 0x1140108c8f0572) (w 0x161c5228d468223 0x32ca177c021046a 0xbbc11d80210402 0x44602282b90222)) (q (w 0x1cc415cc2e50bf5 0x1cde32082610042 0x3c12109c2590425 0x30643f787990eea) (w 0x10946fa42138426 0x275c067842b0eb7 0x1eb433487ce8857 0x1f5a3bac88d10aa))) (q (q (w 0x22543da885d0cd2 0x158c045815c9367 0x27663cf877d1aa6 0x27043b9808b0ac5) (w 0x1d2439980d50cd2 0x29c6485865b11ee 0x350c2b1808b02b5 0x1d243998a710f06)) (q (w 0x158e485865b11ee 0x155c0ad808b18c9 0x1dc43ca87af0242 0x1d2439989d90ac6) (w 0x2384485865b11ee 0x251c510850911c6 0x22c3ad80ce8117 0x1dd43f68b5b1366))))))) (q (q (q (q (q (w 0x1d5432d816902e2 0x8464588f71216 0x5bc08880450e6e 0x22e0228021191e) (w 0x22ac2b1c2f9034d 0xc2c11782129367 0x11439b80210116 0x7b450942138222)) (q (w 0x1f3c26781a70c5e 0x177c3fd886f1156 0x275c28a85130bc2 0xaac15e860f0c1a) (w 0x1d543a48e3d0426 0x1fdc31749d991ee 0x1d2a509c8cf0aae 0x84c4ec82ab0856))) (q (q (w 0x1d540458c8b1426 0x1d2e022802111ee 0x232410982ab0855 0x1d54645874b11ba) (w 0x10ae022802111ee 0x8bc17a86e71a69 0x26ca373c30b043e 0x275a3a5c2bd0556)) (q (w 0xaac3a589b38896 0x1ccc02280210dce 0x8bc3d2474b91ee 0xaf42b149d98616) (w 0x22ec4ec85638556 0xc2c17a89789427 0x330421789810556 0x284c3a588970f6e)))) (q (q (q (w 0x1140108c8b0856 0x157448f442b8116 0x17842ef81ed0c62 0xaf451d81a70c1e) (w 0x1d243e982130556 0x21dc40188f70eaa 0x232c46188d71166 0x10bc02280211916)) (q (w 0x10ac44888d50f62 0x8bc17a8e62834f 0x69c2b182138616 0x114010842b1166) (w 0x15c60941a78116 0x10ae4a281a90b1a 0xc2c0c7870b0c81 0x1ce437345638582))) (q (q (w 0x398c6688301190e 0xc2c117856312f2 0x22c21581a70582 0x11439b80211916) (w 0x161c56d408b8222 0x1c7c320826119d2 0x1994045411188ae 0x69e0d48cb08117)) (q (w 0x167c2ab8d631735 0x1e422b1c8f70e66 0x38e43c646659c72 0x1c2e71c87888dcf) (w 0x19943858e391de9 0x19960b888f70e66 0x34d2385cb2d0545 0x23dc3998c650aae))))) (q (q (q (q (w 0x87c75b86e68e6f 0x1b9c39b88108dcf 0xb9c1728efb043e 0x1cde2b088f70eaa) (w 0x1cda3a5c44b0455 0x19342cf47378606 0x209428485570baa 0x20ac41688231052)) (q (w 0x193610f8737104e 0x1cde6228bf90f15 0xa92412c2290f26 0x1e34120806f1b52) (w 0x19940b888251b36 0x76c4f088f70eaa 0x5c41148790904b 0x1996332882511aa))) (q (q (w 0x14243008bf91181 0x167c621860a8c03 0x1d543a487330c02 0x27022cfccfd11ee) (w 0x12e40378a230892 0x33fc46588c30f1a 0x3114683444991a6 0x11242cf82290f12)) (q (w 0x23dc1158749084a 0x32f2224c2ab02e2 0x199422488d502e2 0x33bc5c844498116) (w 0xb9c73188111a6a 0x843268449148a 0x347443486508893 0x30343498e270036)))) (q (q (q (w 0xf840bb81ef03a6 0x97c50c820f00ea 0x46c051819305b6 0xa9c1528987175e) (w 0x254432d80cb02b6 0xb4456c890b1382 0x38dc03e852b098a 0x1d6045844905ce)) (q (w 0x290430585091155 0xb9c7318cd119de 0x1d2432d815d0196 0xaf403e88f71216) (w 0x1d601080750556 0x1126130871f0571 0x1c422cfc07d1bb9 0x208c23e850916b2))) (q (w 0x2074413882b105a 0x46c0a0859f0f7a 0x17ec0f18139096e 0x29240be81930196) (w 0x34641468d23054a 0x361c22482e71a72 0x1d6045807504c2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,657604719695413264),(14,12619077197077225750535),(16,1425454),(18,130868802688602808906743815),(22,101167351849095),(30,84629271881429188815798289),(31,3122240455364105195389349438561857214248787978),(32,16980582641),(34,9150584977337239994415),(37,19194404878),(41,126033247002113479417102347),(43,1071953480082833547),(45,1094495120404078731),(58,5111781310923742174504648061599872),(65,11678122127),(66,117659959230615),(69,9298276027917355376768),(71,136901748514993),(72,6494024117452704669832),(73,16040910894),(78,9298280542513306984628),(79,9187577560622870315190),(84,8191147090232590082188),(87,127242468005662085500534803),(99,157236001693722),(103,8634040080387332194393),(107,1080995317913796655),(112,8781695141208057626798),(114,576529479565672540),(116,1121528810648805553),(123,8781713157805590659276),(124,129207314825421),(127,85837127794384545461248023),(128,15503966254),(132,102266796662930),(133,5132048862526765539273130687258818),(136,623996742166850879349765660855),(137,7969898747490334834833),(138,1292591923102179357),(140,1035947767103152199),(146,4908912643605128467949636879237270),(150,14351864159359312551942),(157,8966104026352293486731),(161,914332989407846546),(162,119857237680263),(168,133604085973038),(170,157233317101590),(176,8412715203391997026449),(185,80273610948643),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873793445264703622),(196,873797843311214726),(200,13087703212),(209,76171514199766513923948765),(210,10847144907794660253702),(211,596759038655937023214129381551),(215,100067236438150),(216,126456052433063),(217,71939757254709658328088714),(218,126456052375686),(220,7302553858654636807934968194465862),(224,130870057148278909912268808),(233,10994736881380184383498),(237,3408000),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(249,1053939631262097546),(265,8855265913930027081840),(275,1139544311757291734),(277,5111781311528574055189794104475704),(283,1085463728873414798),(287,1080965077316927632),(295,14765711520),(296,11289668611578937106450),(297,103371644061172647422779414),(298,18943527388892315203066625550404968466),(307,837769598330101906),(308,1089973376620331187),(309,1089971177462849682),(310,1089973376486105234),(313,188571210792974),(316,130870684607796143062229017),(317,1040432681274704047),(321,122060220735648),(322,981870489264152590),(336,9187564044322940010673),(340,132506923630797),(348,9298276039463032807602),(349,623996742093050394455605379244),(357,7017998479299053705291418459914246),(375,132502695182382),(377,576529479364337756),(383,14899937465),(390,80273610948675),(399,14794739153262386675778),(413,75264524673627466696622253),(418,12027736550504451858438),(422,126458200129735),(423,117661167575174),(424,126457260597382),(428,1010267275345448851108805279782),(444,1558304301049856011),(445,12175328519691929477130),(450,119860459298954),(451,8634076146023963771018),(454,1630361895557636173),(461,73148424639753374668325036),(475,33853612676368513775452176),(482,134156727894211),(483,9187505488733838868674),(484,12470404365078758055954),(485,282280555275775397087943393298),(486,12470512453668838203410),(494,981902380739747986),(495,599233709365916789913845137612),(496,1089990970819895442),(497,1089990970954113170),(498,69823509818040105039192202),(503,119861331779735),(505,1135041812513841332),(508,623996742240606326048964624569),(510,15052993570294320398402),(513,76473708765686722333466784),(514,16175054894),(520,1085496717980573866),(522,16443654365),(523,73148646126798443791212718),(525,999917878962053270),(527,8966176093294126874824),(531,100617260638358),(533,74962256307231708298010799),(537,8633724806971932418095),(540,1094498968963268755),(541,576509136654090295),(545,71939646596776410427867330),(549,14899478617),(553,1544784701913481230),(555,16175161566),(560,133052987965554),(563,1071985919098462378),(585,1026942224498704541),(598,284382828535036324957046521122858672395448500097482792),(605,73148535482366097423524041),(606,194621209362531),(607,194621209395299),(609,136904768422069),(610,16242229475),(611,16242262243),(615,2535600817311215543840439949131810),(623,111225787635561995961163824),(624,136901010129049),(629,8486470648443270652055),(633,594281947880267333963476230187),(634,128106460790951),(636,4929185149688613447311567464358044),(637,69823841904471627846181014),(639,131951596077073),(641,1058473471284658342),(651,13282160193960348811304),(652,8892402621749917139120),(654,596759038692839543301761155248),(657,1666447872617250931),(658,1121530463741853880),(659,136355080093896),(660,136355549880520),(662,76171514204269013838307544),(663,7708172342585058639872490431930394),(669,131407546204387),(671,9597616150),(672,950360688727310483),(675,13208386729564038815814),(676,8670992143371883397274),(684,623997044361412295409798979800),(688,16644530296),(689,38883651293205441620679165023258804271),(690,1639378441600868396),(701,999917873123008628),(702,108211921663782136115421254),(703,76171219038350535756120285),(704,1135039063399170220),(719,70371898507286),(724,132507124932784),(729,157233853972505),(753,9298280542513911234761),(757,4665518776601335753301451318296770),(758,481935743770664974),(762,1121515068766748853),(763,9335169527061367455956),(764,1135041812513849524),(765,9298276039463032750258),(767,481935743770664977),(784,15369183352),(787,76473745654672369502593229),(788,10588845479508283187229),(792,2454431560583041301546289728946210),(798,3539072),(804,1819525176280154224),(805,14351864145614343323654),(807,127242025229758921382625287),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,3449143),(812,31435871654542306642878486),(813,3514655),(814,3547451),(815,999917328870719511),(816,128451098641342737766514699),(817,14315123789751604543522),(819,14647165183078376472610),(820,1288077326143430681),(821,5821645838195909679006824595316762),(822,14499591248083033849922),(823,3449113),(824,3416349),(825,3547421),(826,25300221966),(830,130307027828941),(831,1121530463808970968),(832,1801510777770672240),(833,3187043),(834,3187015),(835,1121529911972421813),(836,1139547611231617208),(838,1085497268139139233),(839,14899937373),(840,14647165200672710262850),(844,211692274780913678),(846,3547439),(848,8191147097379952590993),(849,16241877106),(851,3318091),(853,16624574905800796888285198),(856,3547447),(857,7707939644315490162491626085097580),(858,37783101309053561691562010),(859,3947868971642804027406),(863,1711436585998639196),(864,80273610948709),(865,9150666051479267631279),(866,2028448957264014187361744988487686),(867,14942313105852063088706),(868,1035908187906162790),(869,1035926882221416550),(870,134156727763125),(871,626472622208501129054197973186),(872,1080944184179867760),(873,3187019),(875,702641815480746012),(876,1288079527045947421),(877,1135043461982617785),(878,3514711),(880,235851351547918),(881,3187027),(883,594266836197003881119608602671),(884,12507189738243388162054),(885,73148203431966121018425546),(887,131957033582792),(889,132507124957357),(892,136904768684185),(893,3948013091778749390862),(896,3514715),(899,1053922586415644778),(900,576511335945879578),(901,108205650081585031575036002),(905,837771247731761298),(906,16175128798),(907,7969822201690503454870),(911,15705358563),(913,12282405030),(914,32644945066125572801159182),(915,12765561280206010277917),(916,32342381650910975959195695),(917,9335142504913780293833),(918,8523395679932775022793),(920,16040878255),(922,117660227911766),(923,63143441566237330671688001636789002256),(924,3481969),(925,16645005533),(926,1135009373095297180),(927,287236849347309189185243791398),(928,35063092006408789468790858),(929,34760233285634986286137366),(930,14497276064),(931,130304208896135),(933,41875712504042078660538153111999422520),(934,767589927746594993310368456754),(935,1414180314733232157),(936,133605831188693),(937,9335169527061703000269),(939,122060287451281),(940,614091710584585833374241325254),(941,14020525363863596392537),(943,1135039612953878729),(944,8781713157805590683853),(945,576510785921196057),(946,1094495120404332698),(947,131953609588753),(948,122060556394697),(949,4722776358269995270214),(950,767614104159522502347782799374),(951,125356406628524),(954,86446682568592477694132326),(955,136903627743435),(972,98967590469656),(978,136350985855096),(989,1121522763603304622),(1005,118210788794518),(1006,1085498366912733360),(1008,819735405792378934),(1010,837749804301860922),(1012,8412715214939352203421),(1013,172627285393437),(1014,86447051503473951885164656),(1015,117659825176662),(1017,981864992377716826),(1019,14899478621),(1020,64080595611984007657504902),(1022,2842752),(1024,1558304301049856026),(1026,1558304301049856059),(1028,576519582350270546),(1030,9187514494833246404802),(1032,138550546104444),(1034,13208413748962376736809),(1036,100065222729782),(1037,9187505491481879658656),(1039,1612345848116297803),(1040,9298280542512569057464),(1135,1094495120471548102),(1136,196819561537603),(1137,196819561537571),(1138,1360113478899417105),(1139,16711606425),(1140,2941231),(1141,157236270161942),(1142,2941215),(1143,3449209),(1144,1094503917638443206),(1145,5111736737221432029928753654849561),(1146,1035947773545725979),(1147,3383424),(1148,576527280542253112),(1149,2028448957264014187371642338213922),(1150,3481959),(1151,4722884455657577693222),(1152,8892402629997462372525),(1153,544999334170386520),(1154,130857723322563),(1155,3547423),(1156,11142297321521979711530),(1157,3506304),(1158,2351232),(1159,1771099121151069306894),(1160,76473745650164369412513973),(1161,10552366373110559498269),(1162,100617260548135),(1163,157236270161934),(1164,11142315338119512449038),(1165,8965991420966902775942),(1166,71939720181062681064751242),(1168,13577348635934796931113),(1169,216198623455821838),(1170,1058448728716075162),(1171,487304290122605574901487301315249060757570),(1172,14765744288),(1173,1121523864993988761),(1174,15772475614),(1175,122059280875673),(1176,963850593868234838),(1177,3481935),(1178,2744448),(1179,3514703),(1180,3394610777814538207258),(1181,3416379),(1182,2580767),(1183,10737885233),(1184,1134987379708313724),(1185,9297996783847455588508),(1187,3440768),(1188,1139536064950059161),(1189,1139536064882999490),(1190,8781690611216795689003),(1191,16980336800),(1192,3481903),(1193,107214867234971),(1194,122060556427459),(1195,199018786103370),(1196,1544765462205054998),(1197,1292563883072208918),(1198,16980418780),(1199,3449175),(1200,2810143),(1201,396364600662245398),(1202,9298240006267967332527),(1203,1292563883072307222),(1204,10588949044705714552854),(1205,1400667868462891030),(1206,74962034730088806090735663),(1207,576486593645559822),(1208,576487143736918030),(1209,1544761063621574670),(1210,3416445),(1211,1040456870530523311),(1212,1135006074023149614),(1213,3800425643781877055505),(1214,14315123807345938333762),(1215,1949911),(1216,576527279736946744),(1217,9187573042176412975271),(1218,133606032556210),(1219,122060220686486),(1220,1062978718233223343),(1221,2176968032516785356826),(1222,2176963526167573512214),(1223,1139547611231699122),(1224,1094504467595583658),(1225,3416411),(1226,1090000315997306989),(1227,34760011924706101771681818),(1228,157236001693710),(1229,1135004421198839854),(1230,1139547611231748312),(1231,2744607),(1232,9187528005075795230806),(1233,128654538793098),(1234,1135039057694302232),(1235,8929260079443331440723),(1236,1062978719843737770),(1237,9003105606939157643476),(1238,396364600662212622),(1239,1094503917571096746),(1240,13208413754460270542886),(1241,67101286523242786593759288),(1242,16309330130),(1243,216198623187353614),(1244,1085498367650930861),(1245,73148498426729669506531502),(1246,1035930179346415643),(1247,70371898507281),(1248,8590114830),(1249,16711983288),(1250,1085498366644265136),(1251,130857655943341),(1252,886437914690078155915361919023),(1253,1414189110826229786),(1254,1116994424628682904),(1255,3449203),(1256,3039547),(1257,132507124498541),(1258,8486484158686758821927),(1259,4722911480553876947000),(1260,9150413819109379907704),(1261,132506990739617),(1262,2028404384168011861222355525255174),(1263,2170465435547780508135207559380998),(1264,3416435),(1265,11142315338119445266446),(1266,7343118714436594789648017815846982),(1267,120960775823505),(1268,16711909591),(1269,1080966175620202523),(1270,9150639005139001606187),(1271,13208332681419566800943),(1272,1071985919098314891),(1273,1711498159119638644),(1274,1071985919098216587),(1275,113643749955255696299327544),(1276,1139543212648317098),(1277,1139543212648267957),(1278,8191345281055680061587),(1279,3481963),(1280,3984978655113130663962),(1281,130853629173902),(1282,1414193508872806426),(1283,896339318646545811890508259356),(1284,3416427),(1285,68915929865480813361356946),(1286,122060489121946),(1287,950329897300754523),(1288,139103120875736),(1290,1711436585461702748),(1291,122060556378323),(1292,14899912915),(1293,1139547611231781084),(1294,98417969029258),(1295,8080642293664194969750),(1296,3449191),(1297,576524531696156754),(1298,8412710713540291920066),(1299,114852565094406983399596124),(1300,68916963067816319242567830),(1301,74962293218737005958824136),(1302,1026940026482163906),(1303,1121521666105114818),(1304,100615380688935),(1305,8412715217689540919490),(1306,1026942225236975816),(1307,9297861642867312123931),(1308,1026942225773822146),(1310,75264635363109006095352008),(1311,1914089222441615402),(1313,12349341745),(1314,12148146336),(1315,2028404386284037923462673126735878),(1317,100067236438159),(1318,9298280542513307254996),(1319,7708172398800220013494626989596701),(1320,131956026245210),(1321,76171477310752275357696056),(1322,136905573728361),(1323,1094477526070542490),(1324,2028466291749516060052333485178886),(1325,12349448352),(1326,76473450479740094625972418),(1327,71939646596776410226426050),(1328,8966117539351138853014),(1329,133605831123122),(1330,8966135555399117086874),(1331,999917328870744214),(1332,9187505491482886291616),(1333,576493191252230170),(1334,999919527894032538),(1335,98416760938634),(1337,1094498968359362743),(1338,2842911),(1339,21139505166),(1340,9187505491481208291485),(1341,14899970193),(1342,563016481593032760),(1343,34712091304460780334079857213819620096498221727773),(1344,16175055023),(1345,1099011915513651410),(1346,157783878352922),(1347,391845605993062425),(1348,1121518367436062870),(1349,8634076146574324023500),(1350,252231819058159630),(1351,2535600816102142132265419658395682),(1352,138554908754132),(1353,13356005721448725102666),(1354,1121528814340202672),(1355,173174826385422),(1356,1540287703315832914),(1357,8486340029208656347238),(1358,1094502817254269082),(1359,8633918497494601515146),(1360,1026940025743884441),(1361,1558304301117038621),(1362,1121523865061040289),(1363,3948044635120968810538),(1364,157234122432534),(1365,7379490350989369811084),(1366,8590319642),(1367,35063091961364546388115530),(1368,1099011914909311159),(1369,34759975017706603029930001),(1370,8590147606),(1371,576491542320398358),(1372,1121529913046376658),(1373,981884781506158646),(1374,8590114833),(1375,70374851567638),(1376,4722911466257004249113),(1377,70377133736044),(1378,1288079527045980215),(1379,999917878962176135),(1380,132507124498605),(1381,576517383058546710),(1382,1085498367852019885),(1383,14899970137),(1384,74962293209729256948269256),(1385,69521425955105635693035714),(1386,75264635363109006095343816),(1387,16175186093),(1388,3473536),(1389,1035929081647349934),(1390,1540279456911474713),(1391,4722911475605067718681),(1392,9298244511517399384268),(1393,1094477525197996179),(1394,13208413754460270772294),(1395,114852675792885822756905011),(1396,136903694680181),(1397,1121529913046130869),(1398,614090803816416130059610947782),(1399,172629432950834),(1400,11585037213481465954351),(1401,190767012429838),(1402,1121529914053157077),(1403,14899937425),(1404,3394610777814538043406),(1406,12618090910408166268950),(1407,69521425950600936554037442),(1408,13097485548602093813766),(1409,396364600662237198),(1410,130873009199293903900368938),(1411,626472622208528150651492434114),(1412,1558296054712582203),(1413,9298276039463033012434),(1414,1139547609419407541),(1415,1949915),(1416,16175161563),(1417,2312442310028077872559061452996626),(1418,8191340772507713495179),(1420,14942272563556993163270),(1421,70372704010266),(1422,9335174022963473694880),(1423,576529478961553437),(1424,14899912864),(1425,8892375605650314936494),(1426,23286988814),(1427,14765744344),(1428,136905372827879),(1429,102816485294234),(1431,16040820952),(1432,1085496717980950733),(1433,19193315345),(1434,4612167953617241980942),(1435,19193348113),(1436,563008783400542222),(1437,136905573990583),(1438,157236001447953),(1439,2028456387322249135360833805762570),(1440,282270278373146871828672757766),(1441,40686628061198),(1442,100067639132214),(1443,563008783400542225),(1444,8670987650769452613770),(1445,1558314197728321565),(1446,70374582853649),(1447,788217905452007560),(1448,122060555919505),(1449,122059549286545),(1450,14899970201),(1451,4722911482202137485337),(1452,1032515441575166157706788298778),(1455,16175186149),(1456,1288079527045734425),(1457,133605831155925),(1458,136905573990561),(1459,1540347076943732758),(1460,1094503917571219669),(1461,75264524660127665212825794),(1462,136903896260813),(1463,76171292834334579537576138),(1464,12215099446),(1465,1558314196654506013),(1466,1878051077896093722),(1467,11585384041230308163607),(1468,157234122432529),(1469,8596975459854200217740),(1470,1666466567536140370),(1471,2434166482744992868098160277864488),(1472,544983389170769934),(1473,14362583126),(1474,8590147601),(1475,70374851321873),(1476,128655344099466),(1477,14765719767),(1478,601707171482019217629267410998),(1479,1121529913046163637),(1481,12550848566),(1482,131953610326070),(1483,157236269916174),(1484,1360178899908419598),(1485,6789226048228889583630),(1486,132506990272685),(1487,576487143736950798),(1488,83572548313112),(1489,3039579),(1490,873796744135131270),(1491,8966135548799832473746),(1492,999917328870326343),(1493,68727597850716),(1494,14020102025498824892461),(1495,69521425950599285541626006),(1496,9335169527061367455961),(1497,8929066404873044705419),(1498,73148203422957272563351750),(1499,69521425968616430548181126),(1500,132507124957329),(1501,623996742166823858302160109778),(1502,1094498968963571890),(1503,1094504467595583690),(1504,1139544311555612853),(1505,1094498968963571893),(1506,132503500488849),(1507,73450582456316567458594962),(1508,15973703895),(1509,100954161410866409458188302),(1510,1071983720075436198),(1511,132506923172013),(1512,138555110105300),(1513,73450951463264434129682626),(1514,8929066404872709161106),(1516,4827778044966555561705352538964102),(1517,71939609680754869359984774),(1518,3947868970543292301326),(1519,69823878766432928203858114),(1520,76171477310785256679997496),(1521,8855274904080005603375),(1522,111829918476942290041921591),(1523,15369437304),(1524,1878064824006098994),(1525,125903745441807),(1526,11437499272096421175334),(1527,29922832695026112912244742),(1528,1085496715900305582),(1529,616567590367932118753854718108),(1530,1071983720074961031),(1531,9187564047074940698790),(1532,14020102025498824941675),(1533,16616688715103144019930474951534026758),(1534,10478164980977407041555),(1535,7505115550093247982726485112152236),(1536,9335174031210079281335),(1537,1121528814340243657),(1538,9335174031210683580598),(1539,1071985919098724522),(1540,102264245985338),(1541,29058351118),(1543,8590319638),(1544,4722830383871055749134),(1546,463919145969459214),(1547,9335174031211019157688),(1548,102266662387770),(1549,6715407572583371096198),(1550,131953878056977),(1551,8781677098768646135980),(1552,9298276039463032791218),(1553,1085464278964977830),(1554,132506721845423),(1555,1085498363892572331),(1556,8781690634858845749382),(1557,8966189605742276296870),(1558,1071983720074371111),(1559,139104395583661),(1560,1139539913509036205),(1561,9003105614084372316335),(1562,1085498367650685073),(1563,131953878761530),(1565,8412715214940023570592),(1566,73450730043779953600913542),(1567,1121521663957368967),(1568,8670987648018593210506),(1572,16175194339),(1573,8486321992267675230262),(1574,247615514129579596624601300998),(1575,8781708649256550097071),(1576,131951864545297),(1577,131951865495580),(1578,1135028616763613340),(1579,9298158932127147884700),(1580,15369109617),(1581,9298140916629126774940),(1582,67103352950441142543122578),(1583,1071953480082710663),(1584,1085496717980590253),(1585,8744797145060078903469),(1586,13577348635934797389872),(1587,1117025214578360496),(1588,9187564043226314096814),(1589,1558304301117038618),(1590,4908912643605202259445476209877192),(1591,13355929156955920621615),(1592,1094503917571219657),(1593,8043744303020015943879),(1594,56221839824645732097507474),(1595,14899937433),(1596,136901480038566),(1597,9150422813659485626426),(1598,104576326562183576145059869),(1599,1094501717943705781),(1600,136904768684215),(1601,4908912643605091443855450797514902),(1602,1135035757280059467),(1603,28455182449),(1604,8929061902373466046630),(1605,15772401839),(1606,8412715208892038250649),(1607,15503966383),(1608,1085467577835462710),(1609,837769596718465051),(1610,14698152093),(1611,68916963067804771014647961),(1612,8412710713540292042946),(1613,13208386729564038815782),(1614,71939831077705953421156518),(1617,64684320575458384507191430),(1618,13208337187767973240879),(1619,8781708650907428405452),(1620,8670974137219241312394),(1621,130857656164570),(1623,1135033558256771143),(1626,75264635363083714307678375),(1627,188030850195478),(1628,9150666055327894225062),(1629,126453501796454),(1630,136349106503793),(1631,247605237042488134778759692312),(1632,9298276032309361516649),(1633,71939794188743396533059756),(1634,73450951463264431780536494),(1636,8043618171438351753274),(1637,1094475876803190823),(1638,76171182144862937689718954),(1640,136351522848888),(1641,517250467903359840429511331488498450759714),(1644,1630361895557619754),(1645,139104396099757),(1646,15503941807),(1647,819740354534367366),(1649,120960977551514),(1650,1071982068190544047),(1651,132506990764208),(1653,16175128791),(1654,8412710712440646025373),(1655,9298276038910189863029),(1656,133050571571313),(1657,133057014268018),(1658,122407908650548009623896081),(1659,15235186860),(1660,1026923531660058796),(1661,125356406571175),(1662,138548129792113),(1663,9298249016208954138736),(1664,9150566931049000927325),(1665,9150404784419448447030),(1666,108203325485551235583762502),(1668,1094498966211616915),(1669,386577386038278509654456906192164514570246),(1670,1099011914909573335),(1671,1094495120471548039),(1673,10478165006266375741451),(1674,1932092074401251350),(1675,8670969634171383144587),(1677,8412557571909225906326),(1678,68915671629080378624761991),(1679,103367622207080622914215958),(1680,1058470170803429546),(1682,1040432681274720431),(1684,73448811159008440918695962),(1685,12349472921),(1686,11437499272096421175318),(1687,1121530463204958380),(1688,1121521114201645228),(1689,70373710807054),(1690,128654941454442),(1691,125356406571179),(1693,119857236893723),(1694,1288149350664855566),(1695,3039519),(1696,70730203930465924903460878),(1697,963872585308356635),(1698,14765719737),(1700,1085466478055383212),(1701,117657945169943),(1702,8633913996085943459883),(1703,589330187723269991831885373575),(1704,837755298705260571),(1705,963872585039691799),(1706,117659959230487),(1707,3357573160184586780686),(1708,98967590404112),(1709,1035953270701785190),(1710,126455918198886),(1711,3800277003555106373646),(1712,569508638730345755353794609199),(1714,4464630029828476837902),(1715,1035929081647317043),(1716,9150620988537844391975),(1717,8966144560948835467414),(1718,1094502817254269129),(1719,183623408468015),(1720,1504258906229653551),(1721,1396163716999208998),(1722,1288061932712206361),(1723,1819518574713471015),(1724,26391433494550),(1725,19193520150),(1726,1292601818639646749),(1728,16711983320),(1729,109412398870107956040917039),(1730,837769598330101899),(1731,138555110088899),(1732,1099011913835569335),(1733,8191327264458147258515),(1734,157233317101585),(1735,86446830160559465074343983),(1736,8781708649257690808459),(1737,37783396502000237560561704),(1738,1010195646232350740450671951938),(1739,123617129618052973334986786),(1740,1558357077675171899),(1741,7505115550093248009750285254524978),(1742,8966117539901095764115),(1743,4612203994514123972650),(1744,70372703944730),(1746,1121530463808970936),(1747,16712106137),(1749,576519582752784426),(1750,487304456093550977346198510397108112375842),(1751,126456052375695),(1752,72846562317888475188551850),(1753,62478827583202574600462077227852234808),(1755,1794205),(1756,8966135553199758000274),(1757,132506923557037),(1760,265735469504053262),(1761,24764194929),(1762,136905573990581),(1763,136905506881717),(1764,139104396075184),(1765,120960977617050),(1766,1121528814339956912),(1767,576523978181894170),(1768,16980295766),(1769,29058351121),(1770,1878064270491967514),(1771,72846488287705704233574540),(1772,75264524660127665212637368),(1773,9335174031210683621558),(1774,70370489188366),(1775,9335174022963473694865),(1776,247607957310063223079140941863),(1777,1292559484488859662),(1778,73451025250240728497700998),(1779,1414189110826254383),(1780,5111768928499411287047854225621148),(1781,157240296955963),(1782,13651108587333000773682),(1783,549693739087724444983891992679),(1784,70374851567663),(1785,157236270161967),(1786,14020525413892180811883),(1787,16643981340),(1788,75264044986228354928099488),(1789,122060555886737),(1790,9298248970029465772060),(1791,157236001693713),(1792,157236001693743),(1793,216198623187353617),(1795,4722884447410435317786),(1796,8966158076141804273692),(1797,9187573052623585460403),(1798,5111781307897664034773888894959672),(1799,128102769434758),(1800,136351522726008),(1801,12765709912188457246749),(1802,35063091929836597465554958),(1803,1425423),(1804,1121529362955043000),(1805,1085496717980688557),(1806,157236001628185),(1808,8412697185146740506780),(1810,8707921674062632747180),(1811,7158165463545855164550),(1812,1026921882392625324),(1813,10134487087),(1814,1080983767806246939),(1815,190771374563342),(1817,94911229206121492787732506),(1818,98414881103898),(1821,70372703838222),(1823,981902378725490711),(1824,16617195854582279560451134473835200518),(1825,130857454854339),(1826,132506990739629),(1827,134705476690092),(1828,837769592356388891),(1829,1139547609419653304),(1830,166029410197518),(1831,4496506894),(1832,238050374803503),(1833,8781690634858845487143),(1834,752171509736661034),(1835,1121529912375050421),(1836,126456924520550),(1837,136903694680245),(1839,1035913682041233436),(1840,1035930174715650106),(1841,131953476337776),(1842,111829881506892948957519927),(1843,539769061058762446553242501160),(1844,594245071879327059109264850984),(1845,8707921672963121168558),(1846,1400667318371532822),(1847,1121529913448792245),(1848,614091710584585833374241366214),(1849,284758551601710761349782781978),(1850,125356406612139),(1851,108203104088588605979025455),(1852,157234122432526),(1853,10552672603038190100527),(1854,73450656274819710834868396),(1855,157234122579997),(1856,1288149350664855599),(1857,2072803),(1858,16980574328),(1859,8966144560399012757676),(1860,16309305525),(1861,1414189110826229789),(1862,94909827478753528008081455),(1863,6494037628251721048204),(1864,8855491099955487432747),(1865,10552672637127211581454),(1866,828762948428103728),(1868,71939757029514282924245137),(1869,138554572406908),(1870,71032620132103873658978460),(1871,2176931999320914501654),(1872,837755302261776400),(1873,72542412068313880431288347),(1874,157240296693789),(1876,1116994424695783544),(1877,119858848432218),(1879,1117012566838542363),(1880,1094503917571096749),(1881,1288079524361379857),(1882,1288077325338091537),(1883,98967925956720),(1884,86447494243329625943932975),(1887,594281947880321423892476723247),(1888,1089973376754573478),(1890,481935743770640398),(1892,828761299496566904),(1893,16241631346),(1895,10552519497144875737110),(1896,14631018586),(1897,76473745663674071601545388),(1898,76473450479738993033724076),(1899,5111781311830768621158937694511282),(1900,9298253513215807250604),(1901,1135026965348057115),(1903,9298212957725321977899),(1904,131953476214896),(1907,579412160077795147148105351215),(1909,981886977240703003),(1910,981886983817609243),(1911,1121528813870317751),(1912,1035929081647374510),(1913,1288061932175335441),(1915,4929204959145839116387380645330991),(1916,130307430187179),(1917,7707939644316302170567715534610534),(1918,16175161517),(1919,1288149350664855574),(1921,4722929496602325114972),(1922,98967590502428),(1923,114856808282398597606768730),(1924,4612231017211802476632),(1925,517286693199944774364586859855298941681784),(1926,1089950282311655439),(1932,396364600662417433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x398a09cc3b10f15 0x87c3658d3509be 0xa3629f821483c7 0x34d47318cef17f1) (w 0xb9c47b875505ca 0x6040ee828c8893 0x95c50580cb01e2 0x64c15182a704be)) (q (w 0x232466084b909ca 0x22fc44288d711a2 0x11244a38a2111b6 0x78a078c0750116) (w 0x14246ae41e3845e 0x95e7318cef0c16 0xaac47b874905ce 0x3c62b080f1057a))) (q (q (w 0x1c7c07882610571 0x3a5203ac0751916 0x370c0f140f1843e 0x8bc10289791cc6) (w 0x2ec5d484e683c7 0x32241368193053e 0xe8c4e0428d84fa 0xa8c065819309ce)) (q (w 0x2884284828d054a 0x64c6d642b9928e 0x91c51182a307d2 0x15742af84b90482) (w 0x366c42c8bab0c56 0x200c43b8cff1196 0x288477d82b911a6 0x76c4a3875513c2)))) (q (q (q (w 0xa3438542b991ee 0x330425c89471442 0x236c46b88d11192 0x143428588fa8747) (w 0x724760819309ca 0x14d42ee85db071a 0x23f44ff862b0c5e 0x321c2ab84b90eaa)) (q (w 0x231c42e88cf11ee 0x202c43f88b911aa 0x1d41d182b911b2 0xaac3a542b98116) (w 0x11260b484b28747 0x1d542ea8df51199 0x1d24305822b084a 0x3a9421044df91ee))) (q (q (w 0x2b9422483351bfa 0x236c468885f0972 0x22c284860b09be 0x23dc3a4863d120e) (w 0x8ac21289471442 0x137e15c82ab00ea 0x14fe47b87551df5 0x1f4c2ae848101c9)) (q (w 0x10c412384490c62 0x1ec46cd88590c16 0x21dc46b8cff1196 0x14fc26f88d31006) (w 0x2784212825703da 0x23dc0ed822b0e92 0xb0415e82ab00ea 0x177447d42578572))))) (q (q (q (q (w 0x18bc315838d07da 0x21fc405850d0a16 0x7b425c85571172 0x321c4ff88f70eaa) (w 0x23f44ff8533103e 0x334464385570972 0x237446a88c7119e 0xae415e825711b2)) (q (w 0x174c6868cc884af 0x2f8a15cc62b0c5e 0xc2c25682b902ca 0x3194490821f0446) (w 0x1e4a111c5b10aae 0x87c114830b02e2 0xae642f8edf160a 0x5c421981710ac5))) (q (q (w 0xc2c0fd8ef6871b 0xa2415c8223071a 0x18f432e85090e3e 0x282447b87550e66) (w 0xed4116422383b6 0x199c0c2869f0d8e 0x37d421289d70376 0xfb41c7830103da)) (q (w 0x18ac2f084d1142a 0x37d2116c1690aae 0x96415285cf07de 0x18ac2e98d0d045a) (w 0x155c632821f0616 0x37ac453422d8116 0x78c12c8bc3054a 0x2dda15cc85f0e3e)))) (q (q (q (w 0x19744838aa90242 0x5a43ec438d8c7a 0x217c15c830b071a 0x227a15cc63d120e) (w 0x9645e182a51bd6 0xe3e42b871f03c6 0xc2c1c681690fa1 0xae41168857071e)) (q (w 0x238447182230042 0x241c39987551442 0x142431e88f7128e 0x95c03a871f0116) (w 0x8b60e68b048447 0x2f0c1528deb1139 0x8b401086cb04b2 0x1f3a15cc907043e))) (q (q (w 0x343444e847d02d2 0xc2c50a862b0ba6 0x18f447b87550572 0x232442a88c10aae) (w 0x1d438f808b0446 0x174c686422384ae 0x11f4315889d0573 0x8b4010438f8c5e)) (q (w 0x21544de8e32845b 0x37ac45043b58f9e 0x78c12c8bc3054a 0x1f4a0f1c8590e3e) (w 0x78c11643ed82d2 0x18f448388cb043e 0x27ac71941e390b2 0x18f432e89070fa6)))))) (q (q (q (q (q (w 0xc2c0b4843190b2 0x1d4045822303c6 0x9045de41e384ae 0xece1d98cf48447) (w 0x23dc4eb87550eb5 0x3fa219c1e30556 0x1f440988eff08fa 0x3434259889f02d2)) (q (w 0x1d24212860b0ba6 0x23dc4eb89070ce6 0x10cc42b87af0c7a 0x95c03a871f0116) (w 0x14240f182c10556 0x10ce038879281ff 0x343425981711d26 0x1d24212860b0ba6))) (q (q (w 0x18f447b89d7120e 0x1c7c045850901fe 0x78c155825700ea 0x1f3c17c8d5a81ff) (w 0x155c47b8755071e 0x3fc46488ab1182 0xaf412b871f0116 0xf541fc40ff83c6)) (q (w 0x14bc6d0438f9a1a 0xe3c450847d024e 0x23dc3aa88cb11ae 0x1f4a1c7c1db1326) (w 0x2164731838f05f2 0x22c0f182bd01fe 0x3fe12b80750e3e 0x18bc31582b91a01)))) (q (q (q (w 0x276410f822c83c7 0x217431e81690616 0xae615e8e10845b 0x23dc3aa81e3045a) (w 0x235446785570116 0x1c7c12b80ff11ba 0x322c56d40ff80ea 0xc2c0fd830104fa)) (q (w 0x322c1468ada83c7 0xed464388fd0a12 0x22c31e89070cba 0x3fa116c07501fe) (w 0x1e320f1c07503c6 0x95e0b889eb166e 0x8b41c7c63d120e 0x30220f1c07503c6))) (q (q (w 0x322c6f4422d82e2 0x2e6c751815a876b 0x18f4483848180fa 0x322c01083b502e2) (w 0x78e07f807503c6 0x241c510828d1225 0x23243ec863d128e 0x5c467e428d90be)) (q (w 0x330414683b5095b 0x1d404581e311ae 0x175467841e381fe 0x26f46c68788851b) (w 0x5c4146860b0a12 0x23dc3a4863d120e 0xed66458020851b 0x1d415580ff051a))))) (q (q (q (q (w 0xe8c03a838f03c6 0x2de43c9428d83c6 0x109448384b302e2 0x1f6446d8e0d0c7a) (w 0x1d414688d710be 0x287a146c1e30556 0x56c06583d50236 0x241c03e89c11a7a)) (q (w 0x29fa1c7c22d0c7a 0x144c2ef85e1099e 0x1d544c088f90a2a 0x35740f6844b11ee) (w 0x1fec43788a90f9e 0x28b456943a39366 0xe8a26fc3d501f2 0x78c15e82ab071e))) (q (q (w 0xa3464580210116 0x1d3a1c7c07501fe 0x11f40938d290482 0x95c14184df1142) (w 0x1f4c31e89070cba 0x361c1c788b310b2 0x1d407f828d0116 0x232425689b2851b)) (q (w 0x78c155828d11ae 0x33bc6f78d5c83c7 0x5a417c82f508c2 0xbd44dd428d83c6) (w 0x1d40b48213071f 0xaac0b4874a8427 0x84e0f1828d0426 0xbe4146c2f51021)))) (q (q (q (w 0x1542109c1e30426 0x28b4269889b1b32 0x12c4239848d092e 0x31940e185550966) (w 0x76c39c8b051326 0xc2c10f8c870c7a 0xbd40108c191aba 0xc2c52d82f50dce)) (q (w 0x1fa21d1c02102d2 0xaac6c389b31156 0xaf477081690116 0x22c6c381e30746) (w 0x1d407f82131916 0x5a452d828c8747 0x125e17c8ed8851b 0x84c1d188bf051a))) (q (q (w 0x39fc01041e383c6 0x3fc3eb86410b16 0x1d442e863d120e 0x27641c740ff83c6) (w 0x3fc0b482138572 0x1e9203ac1e300ea 0x3fc24b816914b6 0x1d60f188bb00ea)) (q (w 0x346c3c382291735 0x1f460780cb05ce 0x3fe182802102e2 0xee42de8241084d) (w 0x2cdc08d8e2d143e 0x303c48389e10196 0x5c43c6863d03b6 0x3fc4698cff104e))))))) (q (q (q (q (q (q (w 0x24b426386c30116 0xec439b40ff80ea 0x2e120f1c8f70eaa 0x1f643c9828d8242) (w 0x24b40f1c1e310be 0xae607f807502e2 0x5c44f589bf0f19 0x3fc15c8c8f0042)) (q (w 0xb9c67b40ff80ea 0xae613082e50bf6 0x18f448384810041 0xf5423443a382e2) (w 0x227c23e8b58884f 0x4846a089cb0482 0x120669e86771276 0x12043e88557140d))) (q (q (w 0x120669e86771412 0xe8e07f82b90745 0x1af43c6865b1b19 0x232c4f589cb02e2) (w 0x1bc491449790b2 0x5c43c982290a17 0x217c3ec8edf0242 0x13dc211450d91ae)) (q (w 0x3b5c1fc829d0b92 0x1f4240829d87aa 0x5c4604892d0c82 0x3fc15c80210746) (w 0x24b424b808b00ea 0x1d407f82b90042 0xae449680210a1a 0x1d4647807501fe)))) (q (q (q (w 0x3fc078830a81ff 0xe8e2258be081e3 0x12bc2398f031021 0x398c6778d35084a) (w 0x1d449682e714a6 0x3c415e82ab01fe 0x78e0f183a287f3 0xe8e090807d17b9)) (q (w 0x8e47828d351832 0x1a8439e4497843e 0x8416082bd092e 0xaac07f81e3092f) (w 0x1d449683f901e2 0x7ec63f830081e3 0x120460441e38616 0x34f21fcc07d1d7e))) (q (q (w 0xfe45f18ea30cd6 0x2f221fcce9b00fa 0xfe214ec92d053a 0x840f1829d092e) (w 0x22c078892d0572 0x1d464780ff00ea 0x3fe2258a5281e3 0x3c20f1c2e901e1)) (q (w 0x3b9c76042b982d2 0x3fa1fcc30b05ea 0xfe407fc2ab057a 0xbe40f180210572) (w 0xfe603a892d01e2 0x217c76f8d57114d 0x3b4437d8d348903 0x1cb4199449785f2))))) (q (q (q (q (w 0xaf424b8c088a1b 0x22c11f829d00fa 0x14be0108075125a 0x14fe2ab81311401) (w 0x2f8c114878b0f0a 0x22c11f829d0a5e 0x14be0108075125a 0x14bc3c982290901)) (q (w 0x22c11f829d00fa 0x3b840108075125a 0x338a240c23f057a 0x2f741b6848d0236) (w 0x155c03e8725092e 0x3adc60c88111a6a 0xbe418582f5043e 0x34d429f8eaa892f))) (q (q (w 0xa7460c8e631022 0x120417c8497057a 0x8415c83f9125a 0x3c403a808b03c6) (w 0x27b2078c075191e 0x8a40378923125a 0x5c43eb87910242 0x158442e88d502d2)) (q (w 0x78e07880751056 0x37dc09087f70d69 0x217441588d5119e 0x78c49688dd0ac2) (w 0x1d464780f100ea 0xa942918bae80eb 0x278403e89c10196 0x9e2078c5d503b6)))) (q (q (q (w 0x8944ef41e38bc2 0x23343c780d103c6 0x21ec45a87b30faa 0x9040c9820f01e2) (w 0x32c05182a5054e 0x1f45cd89c102b6 0x1a74485865b02de 0x22c22b80210c7a)) (q (w 0x942078c30500ea 0xee42df8a230bb2 0x47c3288a1f0d4a 0x32c05180d10236) (w 0x12e403789c102b6 0x236c3db87931d72 0x220c46888c90fb2 0x196c4f080f1101e))) (q (q (w 0x5bc010890b03b6 0x22c22b82d10512 0x28e0b8816900ea 0x3fc56d82e517fd) (w 0x28c17381db13c2 0x26ea051c07508ae 0x492078cadb04fa 0x29f42128d7b0196)) (q (w 0x496010890b0cb6 0x1f5442d8e8b1199 0x3c4155812503c7 0x496010863d0cba) (w 0x3bcc3c9427982d2 0x5c413c885f0fb2 0x84485865b02d2 0x28c03a808b08ae)))))) (q (q (q (q (q (w 0x1d422b812484f3 0x1f62092c0a30116 0x196c092885f1cfe 0x49605180211216) (w 0xbe405180ff071d 0x942051c279024a 0x12e42df8a230bba 0x1a9450f88cf0772)) (q (w 0x47c452865108ae 0x334068811b0242 0x27040ad8b970196 0x76c037865b13c2) (w 0x1f5c3da87911216 0xa240b4816f02e2 0x21fc40580750116 0x115c4b640cd91ba))) (q (q (w 0x236406685610426 0x1d405188c71056 0x33610f8b988147 0x28e03a87150145) (w 0x12cc258823d0a31 0x1f04759877c81ff 0x196c7408125909e 0x2c2a109c1711216)) (q (w 0xf5427c82518ea2 0x115c38f821304f3 0x1d408880210116 0x272a109c1690146) (w 0x3b3c0928d3d02a6 0x18f432d865d1b1e 0x80439e429d9216 0xa7411e830b18ce)))) (q (q (q (w 0x84c13c80210506 0x1d408884570e3e 0x17ea109c08b0146 0x18f432e8af10482) (w 0xa764da876e84f3 0x9e475583d5177a 0xbe417a8c191a6a 0x44438f80210426)) (q (w 0x1d404580a308ae 0x19dc49d89ca8117 0x1c5404540a38262 0x1d603a8a8100ea) (w 0x1244255408b85d6 0x1147158c828223 0x84e17b808b0042 0x9e6782807d1c75))) (q (q (w 0xbec17e82f71832 0xae6045802100ea 0x2bc21c7c48b09f1 0xf541c743f98482) (w 0x120665d88c2871f 0x125e03e8285186d 0x1e6227cc4990961 0x37447828c190cd2)) (q (w 0x5bc0b482fb05ee 0x22c03a890b0cb6 0x114e2298d1e8a47 0x11cc2458c7d1d55) (w 0x1c0417e84b11e0a 0x14be60c84611216 0x544eb82ab1c4d 0x14bc113800b0022))))) (q (q (q (q (w 0xbdc67b87ef0322 0x33446ae844b05f6 0x148c17b82fb1cc6 0x13a2225c08b00ea) (w 0xee419a85bf1462 0x1dba291c41d0842 0xf545de89b505f6 0xbec60c452f9782)) (q (w 0x11840c98c9a8a7f 0xbdc2aecc891a6a 0x275c51082ab05f6 0x1d46458509128e) (w 0xae40b881691536 0xa343c845638116 0x22c2b1885d0fae 0x2c6a2b1c17102d2))) (q (q (w 0x172c2dec2411a76 0x32f460489030ba6 0x22c2b1838f1976 0xae42258c8b0e3e) (w 0x158e0b8816900ea 0x2452116c08b0459 0xcd41f089b10176 0x32c20e84211432)) (q (w 0x196c5108a111dfe 0x5a4116890b128e 0x1d42258563084a 0x28840658522845b) (w 0x76c4a38ab513c2 0x21743eb84b90242 0x2a6c11688d9119e 0xae42258c8b0116)))) (q (q (q (w 0x158c212817102d2 0x64c18282a6845b 0x32c21083351362 0x251c32d8a211dfe) (w 0x32f42128c091216 0x158c116838f1976 0x1c7c045816902e2 0x1d415c844b1916)) (q (w 0x122c24883e0845b 0x108420c84af01de 0x2b944c08335084a 0x11842ae84b90556) (w 0x251c51085091a6a 0x343417e85bc8a47 0x157648185d30b96 0x3aac782812718d5))) (q (q (w 0x12bc29784730932 0x1c04291855d084a 0x34d460c8cd11216 0x8b417b82fb1aba) (w 0x112c645871f0116 0x95a116c0750572 0xbec731425782d2 0x1d411682b985ee)) (q (w 0x196c69e8124845b 0x5c403e81691216 0x1c7c0b48213071e 0x8b403a804508ae) (w 0x3aaa109c08b0042 0x14e42aa840306e6 0x357423084b918de 0x100e22b8d35039a)))))))) (q (q (q (q (q (q (q (w 0xbf416b838f1a75 0x76c32e8a090806 0x34d460c81cd0c7a 0x1c7c10982f705f6) (w 0x1d4010804508ae 0x8b4540822d0116 0x28e0518df2808b 0x1a740ad8ea30415)) (q (w 0x734485863d0cb6 0x1e2a109c02100fa 0x30dc10987d1051a 0x5c40b48045125a) (w 0xbec13c408b8116 0x8417b853f09f2 0x323c03a808b05d6 0x1160228715008a))) (q (q (w 0x3642045c0d50f61 0x252109c58b03c2 0x98c21c409586ca 0x98e1e08dec845b) (w 0x2bf4206833d1189 0x27e40fa8ed484f3 0xd9605d8540851b 0x33621c7c0b71a11)) (q (w 0xe2401f44038972 0x112e0b484f88873 0x3602077c0ef176d 0xc5c20c44f9887e) (w 0x50423745238636 0x2744502446f86fe 0x14fe0e189948a5f 0x148a086c10d18b9)))) (q (q (q (w 0x8ec69b4541887e 0x237c2918bde8abb 0x20fc4e5882e8ac7 0x176628d84428b7b) (w 0x1cf22edc5e516c9 0xcca2eec30b139a 0x2e9a300c8b310f2 0x193618e831b002e)) (q (w 0x235a332c56701ed 0x229a333c6470c86 0x229a335c8d118d6 0x3c1c44f4673946e) (w 0x190c32288d48d3f 0x270403887848d4b 0x4c422d46b5957e 0x23ac373ca750d97))) (q (q (w 0x1c2e0698abc8df7 0x1c461b981311271 0x1efa392c1271271 0x1cb63eb879515be) (w 0x20da39bc3730e49 0x1cdc45287a715be 0x1cdc3eb474b8e5a 0x1d2e3a58643114a)) (q (w 0x1d6e35282f31141 0x2afa3d2c64505e5 0x38d469447bd81a6 0xe643a8849a8fd3) (w 0x1c42407cbd30982 0x24f469e4711839a 0x207669d807d1396 0x1c943eb864303b5))))) (q (q (q (q (w 0xdcc63581cd1326 0x190c3f4481f8262 0x207e098881f119e 0xee422d8e510e05) (w 0x207c6c081a315a6 0x842398c550262 0x227a40fc49f1502 0x8440f8823903a)) (q (w 0x8240fc49f1502 0x23444538a810e22 0x115c24f8473103e 0x127c2244711893e) (w 0x20962698ca6903f 0x19fa388c81f0e21 0x6744b7482b8bd2 0x245c1d08b08905b))) (q (q (w 0x18f40ed89071326 0x16140d343a188e6 0xee43fe86ca834f 0x1b9e3738df28ffb) (w 0x1ff456948838772 0x23861cc8ad08ffb 0x238e3e987a50fa1 0x1fa2286c9b50a19)) (q (w 0x112447147e9824e 0x1c4435284730fd2 0x11cc3ad48fb893e 0x23ee38888fb113e) (w 0x11cc62a880f0ff9 0x127c47d87110d4a 0x63c26985fa8ffb 0x244e1ec826691f7)))) (q (q (q (w 0x1ff624f84490ff9 0x1f246ba8c770f4d 0x11441b8449093e 0x1a9431e8907093e) (w 0x1cda3fec7fd0e22 0xb4446587d31d22 0x247e6c08a3c922b 0x13b630c84ed0b91)) (q (w 0x12dc32e83f90b95 0xdcc63587290e06 0xb2448943f98262 0x2cec30e85c90b96) (w 0x248e0b48a788e53 0x127c6c08ad518aa 0x25b606987be928b 0x8440f880f1229))) (q (q (w 0x191424f8473191e 0x18a248ac7110742 0x1f4c40682570772 0xb442398c550966) (w 0x2454224849f0e22 0x1ff41d08645093e 0x203c411802084af 0x127c12b881f191e)) (q (w 0x1d7469d8dd28743 0x12cc0b8862d0f0a 0x174c224849f08e6 0x191424f83a1128a) (w 0x1ff438882571142 0xe860b384b284af 0x241c25981711d71 0x203c339866b0e06)))))) (q (q (q (q (q (w 0x207c647802108e6 0x2cdc3c9462984ae 0x12cc3818171120e 0x19cc56983b90e4e) (w 0x229c2398c550fb2 0x1c9e33388dc8e23 0x18a412b84490e21 0x1fa44714257893e)) (q (w 0x15fa314c7150d4a 0x1d6c3a585850a0e 0x227c32181cd008a 0x126c1978629114a) (w 0xfd42128473101e 0x323c0108441087e 0x11413343f584ae 0x23ec1ec86430aff))) (q (q (w 0x18a60c789b51176 0x843e8855f140d 0x177c5408ad10c62 0x142430687d30bc2) (w 0x1cb45048749056a 0x1ee43e187950f7e 0x76c47b87d70f9e 0x233a306c0450fd2)) (q (w 0x2b444f687d70e6e 0x183435286431502 0x157c44f460d85a2 0x143c4508e6715a2) (w 0x275c2f085df0a22 0xad4317862d0c1e 0x23dc41b89750e92 0x2274321804503b6)))) (q (q (q (w 0xe6430688a50f4e 0x33b451683f50712 0x10fc220843d0c52 0x95c21282d108e6) (w 0x157e1b98a9287eb 0xfd612b84a307e9 0x2a040108edf05ad 0x76a306c67305a2)) (q (w 0x264c32e860d0cce 0x19cc46e866b0e06 0x275c15a88468c1b 0x232433388d7008a) (w 0x1edc306880f11c2 0x10f46768a2d11ba 0x11cc24f843f0882 0xfd445f8257084a))) (q (q (w 0x1c7c5078b0a84af 0x2cc2e843f591a2 0x562306c41d174e 0xfe4465462992b6) (w 0x73449c466b9142 0x22bc388c12706e6 0xb62396c89b0f9a 0x241c32e8d8f039a)) (q (w 0xb44098845b0e06 0x34f449e82d88e97 0x1d2c44f81cd1a76 0xee4259817100fa) (w 0x1c7c2e585c90482 0x11cc54080210e2a 0x172c1ec857e85b3 0x134c4da88bb0c8e))))) (q (q (q (q (w 0x12444a58601031e 0x39c133457f892a 0x15fa3a5c41d0b9a 0x1d6e12b82d905a2) (w 0x232a3aec1cd154d 0x22823fec8cf0c8e 0x172240fc8a50c8e 0x190438f8c331226)) (q (w 0x2cc0794823991e 0x107456385cd0e96 0x167e69d859e8e97 0x191c3fe83f91149) (w 0xd1c21080cb0b3e 0xf6413385cb0e3e 0x208c010866b0e96 0x1c7a1fcc2f705a2))) (q (q (w 0xc9c2e4850d8a1a 0x1d74010459f8652 0x19ae2e58c33096e 0x1974335824105a9) (w 0x207c09886cb0e06 0x19043fe859f0772 0xb643ad83f9008a 0x95c24c825708e6)) (q (w 0x4c4592845a85b3 0x167e069869887f3 0x183216cc73b05b1 0x1364199450d8a1a) (w 0x15fe24884950afe 0xb442598171092d 0x10840198bda892f 0x16242608347179a)))) (q (q (q (w 0x231c32388c28067 0x6742cc88408cd7 0x19e451084e909c6 0x32c19a84b702be) (w 0xb4420e84190c1a 0x16641dc83f88b33 0x125c40f81310cd6 0x11cc2bf803300fa)) (q (w 0x115c1688c8b0042 0x95c24c825705b2 0x1814301803e8067 0x67c0cb8d0a87f3) (w 0x1ec43c683f909ce 0x235445888030fa6 0xfe63238cbc832f 0x19c43378a21032e))) (q (q (w 0x19dc33c836f06ea 0x1f40af8af91c9e 0x32c07683350262 0x2bdc441841d0832) (w 0x115c40f866b0932 0x840198045125a 0x95c23982d91916 0x3a0c3944033893e)) (q (w 0x95c16880330bca 0x3b621e894a8067 0x57e2c1882514b9 0x2a04010872d01d9) (w 0x128c12b803308e6 0x65e12b84990066 0xb6624f843d0afd 0x95c01982d1032e))))))) (q (q (q (q (q (q (w 0x12540af82d8832f 0x95c01982d1032e 0x65e0698dc082bf 0xce019843f02bd) (w 0xc8c19286370935 0x361c24f854082bf 0x17240af849904af 0xce019831d0636)) (q (w 0x39ea0afc96d0f29 0xb663ec88d1022a 0x17aa192c8090fa1 0x32ac24f88e1145a) (w 0x110425944978b06 0x15fe1f88afe8a83 0x2dcc1924599893e 0x2dca192c1db1326))) (q (q (w 0x190c3eb85eb9c5e 0xee416c807d064a 0x31240a885991616 0x31542398a810e2a) (w 0x942301c49f0c82 0xfc421b841909ee 0x1a943934605893e 0x1f6455188d08c1b)) (q (w 0x13dc32f8c0e8d97 0x1b2c19283b91616 0x181430681db1326 0x31542398c8f02a2) (w 0xfd2302c49f0c82 0x166458583b9064a 0x180c30686050e3e 0x1a7a1facc5508e6)))) (q (q (q (w 0x1614301c8f70eaa 0x229c452864308e6 0x304410f8c668c0b 0x20dc540815100fa) (w 0x229c452864300ea 0x166424d8399113a 0x127c32083f50c0a 0x2294321860318aa)) (q (w 0xfd623983f5114e 0xee43cf844115a5 0x264c483845b0b66 0x20bc09181db0c7a) (w 0x127c30680750f82 0x2942ef82548c07 0x23e414b850f04ea 0xad40ce89810e9a))) (q (q (w 0x21dc3d888c31082 0x1ac421288d51162 0x145466942558c7a 0x23e443787fb0a26) (w 0x23dc3aa89d71302 0x154416d85ca8a27 0x296c39d82e519ee 0x95423985130556)) (q (w 0x95621289890b62 0x1f44e08b9702bd 0x183431e890702de 0x145609185b28a27) (w 0x18163da87d7108a 0x1f643db8515108d 0x12cc220860504aa 0xcc31e89070a26))))) (q (q (q (q (w 0x262462a81510712 0x1d424d83950732 0x11cc301849f0c1a 0x315424b85990066) (w 0x183a12ac3f5101e 0x1e9c15a80d30cea 0x5c425984250882 0x14240a8807d14a2)) (q (w 0x227445088371312 0xe5412a884f114a 0x183424d80750732 0xfd440784970b32) (w 0x1d624f8c550066 0x217c3e08d7d0249 0x2dcc3e84255909e 0x5721fac45906e6))) (q (q (w 0x1c0c4838b9702be 0x3aaa0afc2d907ea 0x2e3c3dd815f05ce 0x5bc0a8807d04aa) (w 0x1c7c1dc8a8102e2 0x11cc25981a3101a 0x360424f8c550066 0x2cd20afc075087e)) (q (w 0x17b20d1c8cb1c5a 0x68c09c83f580fa 0x294416c8c5300fa 0x5c424f8c8f02a2) (w 0xb6603881a28273 0xc9432287d30f1a 0x191407243259d36 0x227c45084978aae)))) (q (q (q (w 0x174c1dc8325114e 0x5c409c891f101a 0x3154239815f0966 0x4e603a843f093e) (w 0x1dea0afc49f08ae 0x34da192c789033a 0x5440b8825503b2 0x17042a585510b16)) (q (w 0xe640af891f0bd2 0xee451a849b0966 0x4e4407880d0b32 0x127c03a843f1b02) (w 0x317203ac03318aa 0x10fc22441399b16 0x127c647415f893e 0x16660698d7a8a27))) (q (q (w 0x12ca2e0c8410f62 0x180e24f816919da 0x25fa302c1dd02fd 0x180c03a460f8b16) (w 0x1d4174803310a6 0x127c5408c1c80eb 0x180c09280208c07 0x1c0c4838af70efa)) (q (w 0x215c1dc837308b2 0x127c42784730a1a 0x3b424c8491092a 0x1c43be412590a6) (w 0x180e24f84568a1b 0xcc3be84571839 0x127c076812515ee 0x496019885300ea)))))) (q (q (q (q (q (w 0x49209cc1390ba1 0x3b4a092c07505d6 0xfd4010465f99ee 0x216424c8a810f82) (w 0x217423980450c8e 0x191c42c43f5893e 0x127c42e8457008a 0x1d442783f510ae)) (q (w 0x1d41758033024a 0x1a241f782a487eb 0x9846c482f11a62 0x2cea178c5e51802) (w 0x1794178885301da 0xcc03a812507ea 0x95c31b85c88067 0xce019831d0636))) (q (q (w 0xcc569857f18d9 0x1a40368a5880eb 0xcf41b983a70756 0x1b63138a2e80d3) (w 0x7f430c85f308c1 0x11346e68c030a42 0x18741408460824b 0x15cc2ba83330be2)) (q (w 0x118212bc87d116e 0x16ac31d81fb050e 0x22dc43e894b04ae 0xbc606a896284af) (w 0x4944a5806d04ad 0x3762036c87d116e 0x13f42d684c70612 0x25ec19a88c50a36)))) (q (q (q (w 0x1c443e88b71606 0x1ecc06a81710f1e 0x2c9c451412582de 0x10044628b730ab2) (w 0x109446d88b7067a 0x178c1a7850284af 0x193c46281930a36 0x12fc00d803b0372)) (q (w 0x16445a58c4d119a 0x236c40388b50bfa 0x103c51083ff00e2 0x2b821f7c95f01aa) (w 0x12241bd85210a56 0x127423480031472 0x1b4c1f788a3079a 0x25f438e86e50d06))) (q (q (w 0xee41d5866d063e 0x95c1d3840f06da 0x22dc212842d0852 0x1c443d88b510fa) (w 0x1ecc06a81710f1e 0xe4af806d02de 0x4940918b0f1145 0x19ec4c989330006)) (q (w 0x3540ae86770cf2 0x1e3c038816f0f66 0x28e403a400382e2 0x27a42f18559024b) (w 0x22dc449849f087e 0x1b4001825790fa 0x23147868c148007 0x8f411a8b291052))))) (q (q (q (q (w 0x114428c83990f66 0x12cc2588425145e 0x1b412b887d116e 0x114417887b287df) (w 0x15ac64e43f5884a 0x18a42d580210326 0x355411d82e70cb2 0xb3428384611086)) (q (w 0x14b415582c90586 0xcf41fa84b51042 0x1b412b83ff116e 0x187c5b588cc84af) (w 0x118403882c91d8a 0x146c5dc86f30f1e 0x11f40918257118a 0x22dc1f7849d1146))) (q (q (w 0xc03688db10fa 0xc76587d48007 0x1b616485f48007 0x83c34a893b03c5) (w 0x210c42d819d039a 0xc2c23082c305ce 0x160c4668a451d96 0x20a403e8585118a)) (q (w 0x2cda12bc0030b0e 0x78c09086bd0cb6 0x12ba1f7c7d510b6 0x5bc16684511042) (w 0xfbc11e878e87eb 0x20a42c18ecb04ae 0x95e35180030b0e 0x5c40b483ef0f1d)))) (q (q (q (w 0x20a42c186a304ae 0x186a001c0030b0e 0x49c5ee4257882a 0xf1618e83c487df) (w 0x286c2f285730666 0x146c697441592ba 0x10b62bb85690e3e 0xe041ce80550a9d)) (q (w 0x20c04280390306 0x1dbc12c825d0362 0x8f411a823b0092 0x16ac594871f069a) (w 0x17245178c49085a 0x113421f89b50b9a 0x1eb202ac3c508a2 0xdb41d3833d1c3a))) (q (q (w 0x24cc10581c30a9e 0x1bd4378869d120e 0x26821c0c07d0816 0x35541c088351abe) (w 0x8d4150815100fa 0x113421f84250b22 0x15a42d5821f08a2 0x28bc624871f16d6)) (q (w 0x15dc69742a189a6 0x28bc1508b290a36 0xee41e284d30b8e 0x16142ec42a180aa) (w 0x2c3c4d54381887e 0x1a32216c43f0542 0x15dc2d7450389ae 0x11bc0c08309187e))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c2588503145e 0x102a237c49d0c2e 0xb9c133450392b2 0x11bc13e8ec904cf) (w 0x241c70e446f8bfa 0x9ce13984088aeb 0x15fe483833d0ee9 0x64c35b833d1181)) (q (w 0x102c0658d53054e 0x9ce139857f0dea 0x223c6a18a771bcd 0xe741b68273109a) (w 0x5a43b7807d03fe 0x186c51784b10b42 0x2ac412c82c31386 0x160c2c3815108de))) (q (q (w 0x2ec24e8381085a 0xa842e589ab0482 0x10941e280550772 0x1562268451087e) (w 0x1aaa12ccd61105d 0x33dc22142a1833a 0x15430885e9087e 0x390c51789b90b0a)) (q (w 0x15430884d90b0a 0x6744b9840c854f 0x1cc3f0838181b2 0x5f419e815118f2) (w 0x1dbc11e82350032 0x35743cc80150022 0x15dc10f87ef0016 0x109451785ad0b4e)))) (q (q (q (w 0x5f6228844d087e 0x5f60be832315c1 0x39641cec33d1e31 0x109400688630f46) (w 0x110e2bb8e44885b 0x17a43cc839d1ab9 0x17a422187ef0886 0x10b4517858702a2)) (q (w 0xa9c0be858702a2 0x1054228843f084a 0x18442f484d9089a 0x15742d6415180aa) (w 0x2dac18e83190aa6 0x17a430881510b06 0x1dba02ac05509b2 0x3dc2e885e90ad6))) (q (q (w 0xc7418d8323078a 0x148455241518b06 0x395c712417d9b9a 0x15a42d5823b0612) (w 0x12740a8817d0666 0x36042c184b50956 0xa9e11d833a82a3 0xc8e4d585e91cf9)) (q (w 0xc8c38f882b19ed 0x12ac4f4849d054e 0x17a456b8190854f 0x5446c082a7078a) (w 0x15602a8b2f00aa 0x7f430c85e91d0d 0x36046e68c030a42 0x35ec4cf8d7082a3))))) (q (q (q (q (w 0xcee2b58900854f 0x111c2f38d450c39 0x103a02ac00300aa 0x28bc0a8439d92c2) (w 0x26ac2698c491296 0xf1424884950916 0x14844a541518bca 0x54421f8d810c32)) (q (w 0x4e20a8c5e5078a 0x2fcc0be83d51892 0xc9c24f815f0506 0x148464086f90652) (w 0x187c24e82fe82bf 0xbe4743417d8a42 0x17a46c0817d18aa 0x5440af85210c32))) (q (q (w 0x3a1a0afc00300aa 0x2b3438f417d92fe 0x5f411d8af50ea2 0x1540018d811b8e) (w 0xa0c17c849a8507 0x36040be823b0fba 0xc02a81511b8e 0xb9c4a94151961e)) (q (w 0x123451c8a0d0322 0x1f020becdc71b02 0xa0e42788570bda 0xb5c37381cd113d) (w 0x19dc2e8893b0772 0x350469d8d3d0482 0xbe4173807d0506 0x840be80330646)))) (q (q (q (w 0x160c62485870ea2 0x36040af81510c7e 0x546001805508e6 0x17a430a8a5b1cf9) (w 0x190462489ab09b2 0x12a421f84470006 0x57e02a81510946 0x1dba0bec4a30c81)) (q (w 0x17442f4861514b6 0x1134512831b078a 0x36428142ff8952 0xb0c1dc82411922) (w 0x1eac2e585af0556 0x135c4e189b51116 0xbfc0c784d909aa 0x11440af817d1892))) (q (q (w 0x1540a88425087e 0x2fac1c040038006 0xcf441d821f047a 0x222c3d5809d0b5e) (w 0x63c26a84d71156 0x8042d740558082 0x27611d8a5b0c2e 0xb2452285a304ad)) (q (w 0x154512809d0322 0x109421f844d0952 0x127402083f50b0a 0x161c01080030b62) (w 0x138c4768e1c80ab 0x1e8c72c833d0972 0x34291886310ea 0x14b42f18a390a0e)))))) (q (q (q (q (q (w 0x16142c180551b02 0x16c424e804107ea 0x1562c380210006 0x1eec56d824104e5) (w 0x2760108d55080e 0x5462de8a051cc1 0xb9c172833d1ab9 0x46c5378adb02a2)) (q (w 0x257c20583b914da 0x57433b86791276 0x3c204ec021013a 0x2744d640f18f76) (w 0x2762d880f11aaa 0x24c439a841713f9 0x6c40428039013a 0x1f44ed861701e2))) (q (q (w 0x12c402481690106 0xdb41cb837f14f6 0x1134375834d07be 0x2c9c2128447087e) (w 0x161c1fa802100aa 0xc2d885830b0a 0x12aa01cc49d0082 0xe458740499472)) (q (w 0xcf403983808073 0x12624e804880ab 0x26ea041c33d1359 0x3bbc59d8adb04fe) (w 0x2a1c3e740858586 0x33946a7409d90aa 0x6d40178219184e 0x7a2017ca950b52)))) (q (q (q (w 0x15c10b8c2719ca 0x1eb2017c5a9005e 0x129c30e4057813a 0xc041438457013b) (w 0x77c020830b02d2 0xb2460f40f1805e 0x5440788db082a3 0x36c2078ca950b52)) (q (w 0x2a5401780f103ae 0x3c670c84aa805f 0xcf41e0839d02b9 0x35546ae8eab0fde) (w 0x1bea0afc7bb05ce 0xf040bec0d508fa 0x204478287991832 0x109404241b19d56))) (q (q (w 0x7a620784091aaa 0x4c40f48c0b0de9 0x16c402083c104aa 0x15ac2a741e9840a) (w 0x2d0c44f81c306da 0x213c40e8121150e 0x7a60f487c90f4e 0x21543e789a702f9)) (q (w 0x32bc19e87ad113a 0x1f402085b103d2 0x1cd20bec0410362 0x1f40af817d1376) (w 0x328a0afc5b1040a 0xb4040800f04da 0x307c173802f1406 0x5a40af8021046a))))) (q (q (q (q (w 0xe44e1817102de 0x274540402d8b62 0x24f45cb415f850e 0x221c3e3884d0e9e) (w 0xb60af802c82fb 0x16c477780850b0e 0x94a042c2c30006 0x21421284a70e2a)) (q (w 0x24ec4af8a05106e 0x19a406a86770cf2 0x34ec1ff87c90f4e 0xe40b4816f0006) (w 0x214253871482bf 0x5644758d508363 0x19fc5be84fc83d3 0x2bf42078425066a))) (q (q (w 0x19dc33c89e112be 0x146c0d88d5503d2 0x5a40b783ff0b0a 0x1f3a129c0030782) (w 0xf04657833d16e6 0x19e44c9895f081e 0xf0412981e90cee 0x94e0b480030082)) (q (w 0x57e01c815f109d 0x904381865d0e9d 0x1e543db82a516e6 0x35546a980d50586) (w 0x57c1e082530196 0xc0b7816907fe 0x1bc202415f8082 0xa94253824102fa)))) (q (q (q (w 0x1e0c39a82c3010a 0x57c01c817102d2 0x95603a84aa84a7 0x127c291861f0a36) (w 0x95e21f80410bc6 0x95624f852304a9 0x952136c3f113d1 0x95c16483f30cfe)) (q (w 0x127c21f841d0bc6 0x16c401c804104a6 0x9b41f042538006 0x16c401c80b507c6) (w 0xd4212ac2530006 0x2b1c20c85e30e2a 0xc2d88041093e 0x95c042873484af))) (q (q (w 0x6c46b3408582be 0x10fc39a817d0586 0x5a4102807d010a 0xb2042c15f0072) (w 0xc2d88ec10352 0x8d42c3802f0586 0x127c21f8418805b 0x3b040d48351005a)) (q (w 0x317c6e6802f0586 0x21401082350b0e 0x95412980030b62 0x33ac03a89e8805b) (w 0x178c24f85230072 0x10fc02080030b62 0x3d41728014805f 0x33e41528c791a3a))))))) (q (q (q (q (q (q (w 0x21616182e71386 0x3c1436c83c11af9 0x2e4c3f78eab1022 0xe4020816905ca) (w 0x5bc001802f010a 0x2042016c02d05ce 0xb24017ce630c8a 0x57e4e18ce4810b)) (q (w 0x1f4c44883c10bd5 0x57a0bec6451142 0xb9c175802d010a 0xec4175879282bf) (w 0x249a0d8c64502e2 0xeac1d784291442 0xcf40ae8b030cf2 0x224446180710972))) (q (q (w 0x22c446587b10f1a 0x162c67981b110ee 0x5c42fe815f0b1a 0x57e0b78d55005a) (w 0x228458a8a6f08e1 0xee4034836d0ba2 0x257c499840f1796 0x57433c867b075e)) (q (w 0x22444618071067a 0x200c45888cb0f1a 0x179467e40699aaa 0x257c20783b90b92) (w 0x232419e86450cf2 0xbac3c988971666 0x16342c580690c8a 0x5c40b4863f0e62)))) (q (q (q (w 0x57c0b78d55005a 0xb9c4c1821680d3 0x22820d8c1df060a 0x19143e9878d05b2) (w 0x176c0d88e9b04a7 0x1a4320849d094e 0xb40b8816902be 0x241c5994069860e)) (q (w 0x6c621f874482bf 0x12ca12ac49f0a81 0x128407742578a32 0x9b66f1815c81df) (w 0x3c07a427380de 0x2ac36240f5800e 0x161454a42d987d2 0xd3659481fd05ff))) (q (q (w 0x16ba1bfcde1052d 0x378410643818c72 0xf8e64b84b087c3 0x2392023c369008d) (w 0x7fc04d43698452 0x48c5798b4a8137 0x6a428243f580e2 0x105e1ce8156882b)) (q (w 0x257c14c8c2d081d 0x31aa216c63f0cae 0xf0422f446f8e02 0x126e2f98dc48923) (w 0x2f9204dc1fb0135 0x74452c45198a5e 0x24ec4c982d708be 0x19dc19f833708f6))))) (q (q (q (q (w 0x1c459b8b431d8a 0x233a290c3730246 0x336c668452d8972 0x1c43c6452f8c7e) (w 0x126e24d8e628abb 0xee425b85c911a5 0x257c22f853315fa 0x19e41b989931412)) (q (w 0x3545b088cb0cee 0x114451787b10ada 0x2284100849b084a 0x224443c88b3093a) (w 0x398a24dc555093e 0x2543c6456d8af2 0x56c59b84fd00ce 0x1c0c46189070a3e))) (q (q (w 0xdcc3a0845f0972 0x7f410188cb098e 0x15b43008e630ade 0x17c42f288d30782) (w 0x155424d85d30be6 0x224424e88a10c7e 0xb1408b4095893e 0x21043c6816d0086)) (q (w 0x1b6459b80cb0f62 0x279a021c15916c2 0x10c3d8878d1296 0x21e44598b61166e) (w 0x12dc2a588ca8087 0x117c2dc836d06e6 0x1ec20fec99313c2 0x19dc5b0804308a2)))) (q (q (q (w 0x179446983c103fa 0x2c5ec40438ba6 0x92c39f41fd8022 0x122c1ef4203833a) (w 0xf7e24a8752858b 0xa6224ac24b0a05 0x148c431449b8496 0x15b601984aa8a07)) (q (w 0x15e643a85831209 0x622bfce4314bd 0x3b1200cc013002e 0xf0420745a18d1e) (w 0x3bfc0f4884e8b47 0x171e2178adc8b4f 0x422e5c47d0fd1 0x2d2402c8a031d12))) (q (q (w 0x127431f84c1135e 0x113437745d983be 0x21d455186d68bcb 0x76a2f5c00d0026) (w 0xde472045ed97d2 0x264c23c847508be 0x76c404833f066e 0x1b321bcc3730ed6)) (q (w 0x75c2334479850e 0x2c7c69a44678c7e 0xba47558e9d1e0a 0xf0445b45f1893a) (w 0x209445789ab06f2 0xcc426487f510d2 0xde22f9c4d9065e 0x5cc360830d0782)))))) (q (q (q (q (q (w 0x2c2308ccd0e0e 0x3a1c69b80150022 0x191467b87ef0c46 0x17cc0b9ceab1cc6) (w 0x3aac3f78cf70c8a 0x132c511430d9cc6 0x5ec29c44cb89a2 0xc3c1bc44d182ee)) (q (w 0x13441e0876b0996 0x132e1b981db1412 0x1f04268c24b15dd 0x17ce17a87bf05ca) (w 0x5bc3b98b3d0f29 0xe9420745f582e2 0x32c1d2c45f02ae 0x9f43e082a50262))) (q (q (w 0x17cc15e82f505ca 0x21322f9c3c116e6 0xbd43e38a4f05ca 0x196c36e85f3093e) (w 0x242c49d899312ea 0x127424f830d03b6 0x14fc31745f38c7e 0xdb4172885b05ae)) (q (w 0x11f45a5845d119a 0x25d417a87d50246 0x17cc0ed893b1326 0x18fc24e849f061a) (w 0x1f3c7048e888a7f 0x1ee43e5833d06f2 0x76c4c98b73081e 0x127c48586dd196e)))) (q (q (q (w 0xde41dc847886f3 0x17ce0b78a5a86f3 0x322300ca3f15b1 0xa0426140c987f6) (w 0x130e1648e6e87f7 0x1fba30ac3350a01 0x2b0a30bc2e505ce 0x85a30dc5570c8a)) (q (w 0x1cd2313c2191b5e 0x2ec13546178c2e 0x196622787568c73 0xf8a33acdfb1296) (w 0x161c6d8416382c6 0x18061b9860087c7 0x200233fc2350041 0x1a3641b883f0782))) (q (q (w 0x1efa347c1230b41 0x5c40b4877b16f2 0x1b160768bb08d83 0x211432389f71079) (w 0x3962ea80e48d97 0x398a2aec1710ab9 0x8cc522809703fe 0x1c403e878d104e)) (q (w 0x13a22aec55d00ce 0x230c41384bf033e 0x25f42c4858b0d06 0xe2c1dd8c4d0ffa) (w 0x264c1d3845b18d6 0x1bc4376893311fa 0x200c43b840d132e 0x73c66c46cd9162))))) (q (q (q (q (w 0x1a0e341864b097a 0x14dc25e81cf1601 0x1a0c4be83910a66 0x102c57e83bb0786) (w 0x232c41389ff12be 0x16242c686ff0dfa 0xcf41cf88c308ba 0x122c40f86cd067e)) (q (w 0x10f422688910c1a 0x22c4401887706a6 0x1b3621284730aba 0xeec1e1868312f9) (w 0x27fc4af840b15fa 0x1bfc37e88cb104e 0x230c22e85890b1a 0xcfc1aa833d073e))) (q (q (w 0x1b4e458880310ee 0x19441ae870d0af9 0xf0c1b98375189a 0x126453c860c86bb) (w 0x15f625888b310f2 0x113e227808b0d99 0x183422882f10f61 0x22cc43c844f1296)) (q (w 0x113430646cd884a 0x22cc43c848b1472 0x114404586d28daf 0x252c199860d0712) (w 0x22cc43c844f0d9a 0x38b4450842508e6 0x3b4306408b8dae 0x113e4598879087e)))) (q (q (q (w 0x15f4227808b1121 0x18fc25884b31642 0x2284716845c8117 0x18322bec4730916) (w 0x271c73146cd8572 0xe7c17884251b8e 0x234c4c9845d06da 0x2d840be81a30cee)) (q (w 0x11f471683ff0f62 0x5ca369c7d31142 0xb346d385f3050e 0xffc459849d0da6) (w 0x157436682b911ae 0xcf45e988c28be7 0x5f40d18b0311a6 0x28bc45087b10732))) (q (q (w 0x12cc36b842508a2 0xae446b85f30962 0x157445988790fa6 0x5ca0bec6cd07fe) (w 0x12741ff82f505f2 0x22cc43c8a7911ae 0x5ce366817d05fa 0x127c258844f0965)) (q (w 0x5f40b9889082fb 0x13045a4408b8116 0x526046814882e7 0x11b20bec19f09cd) (w 0x52a0a1c4690286 0x1b1c15cc0c307d2 0x102c581838906aa 0x22442128a2f01aa)))))))) (q (q (q (q (q (w 0x15f432489e90956 0x21e445888770c46 0x17f40b787b11166 0x5c43c680610d9a) (w 0x257c33b89930ce2 0x1f4c08f815b0cf2 0x113e045855d02d2 0x2f2c0e7858d104d)) (q (w 0x11f445080f91196 0x35420583b9029e 0x12ac4488425145e 0x19c4459887913d2) (w 0x257c030867700a6 0x56c33d89330cf2 0x53a029c63f023e 0x113c46b805308e6))) (q (q (w 0x1b340b787b10c7e 0x1840ad86770ce2 0x47c2ae81710f1a 0x14e04581690fa6) (w 0x117407ccb0f1141 0x11a423e80f888d3 0x3e60b487d3023e 0x224445080430c75)) (q (w 0x113c4f4849d012a 0x14c07c88d70afa 0x47c0ad86771326 0x22c0b487d30aba) (w 0xd5458140438d9a 0x23415c405386b6 0x30c21481070816 0x35402983ab0d8e)))) (q (q (q (w 0x19242be89e91122 0x1e34458887711ae 0x1ec40b487d302e2 0x19c436685fd02de) (w 0x257c33786771326 0x22c2ae815b0cf2 0x109406a8106812b 0x3e64f484ab1122)) (q (w 0x47e23f80c30299 0x5bc3d881690fa6 0x15740ad86770ce2 0x194c1a088c286ab) (w 0x41c30f80bf0a3e 0x228404682ab1472 0x32c22e814f007e 0x27a421f842108e6))) (q (q (w 0x200c4488435093e 0x5c43c688b310f2 0x5bc3d881690fa6 0x264c33880430bfa) (w 0x56c33c866f0cee 0xcd418f86f707fa 0x1b3404a83551686 0x157404588b110ee)) (q (w 0x127451c80f886b7 0x2dcc30f88a10a3e 0x41421284010556 0x3544598879020e) (w 0x2f2c32580bf0292 0x25f45a1835b067e 0x1e34458880310ee 0x1ec40b487d302e2))))) (q (q (q (q (w 0x264c338804302de 0x24cc33c866f0cee 0xd542ae815b0cf6 0x10e04586cd012a) (w 0x11cc51c845d1141 0xd4c029889113d2 0x19dc4c988b310f2 0xeac021405382b6)) (q (w 0x5c43c6855d00a6 0x1b34045816f0f62 0xb9c1728e628087 0x10c04ac9eb00a7) (w 0x252021c08b02d2 0x105a04ac08b02d2 0x1d941dc889101aa 0x10a458940f988e2))) (q (q (w 0x41606a82f1082e 0x35b438f8c810271 0x118c08288910ac6 0xdec1cf852b01f2) (w 0x22cc458887708aa 0xc9c1c5836d0f62 0x3e62d883530652 0x11340b485db18a9)) (q (w 0x4145fe80f8820b 0x5bc3d881690fa6 0x15740ad86770ce2 0x3e622684ab08e6) (w 0x141c28f85471185 0x122c1bd8a4d073e 0x1134194838b08aa 0xc7c340410591a6)))) (q (w 0x315422d8623077e 0x3e446981051142 0x17f40b488b110ee 0x19dc4c980430716) (w 0x2540ad86791442 0x11cc1a9808b0aba 0x3e6366844d0956 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16712081522),(2,14499438098204019736582),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,107212048482320),(14,12619077197077225750535),(16,1425454),(18,130868802688602808906743815),(22,16712081569),(23,1135039059573702785),(25,133605495619799),(28,16712081627),(30,84629271881429188815798289),(31,3122240455364105195389349438561857214248787978),(32,16980582641),(33,131950053294154),(34,136354341511296),(35,119307213283462),(36,1026941126060867778),(37,19194404878),(41,16107659376),(42,255042247670801051667463872529),(43,69520097519281709098131498),(45,1094495120404078731),(52,75263528319747411435331713),(54,136903694917813),(58,569519521608706322432867762370),(65,463919145969434638),(66,9298280541410641150081),(69,131952133808240),(71,136901748514993),(72,6494024117452704669832),(73,16040910894),(74,131950053294107),(77,95118494408840),(78,1121530462600626337),(79,9187577560622870315190),(81,58829979476015),(84,8191147090232590082188),(87,127242468005662085500534803),(99,157236001693722),(100,995394484165582994),(102,1360184405452513294),(103,8634040080387332194393),(107,1080995317913796655),(112,8781695141208057626798),(114,4722929499351238410332),(116,1121528810648805553),(118,9335079443522672844994),(119,8486488680434569994374),(120,1121529363022151864),(122,117657945956491),(123,8781713157805590659276),(124,99745235555271914350837770),(127,8892402622298129170577),(128,15503966254),(132,102266796662930),(133,5132048862526765539273130687258818),(134,4503229787095153388458319786729618),(136,139103120851157),(137,7969898747490334834833),(138,1292591923102179357),(140,1035947767103152199),(143,10478313630551637180441),(146,569521335034342743322931036354),(150,14351864159359312551942),(157,8966104026352293486731),(161,67103500542408130997485714),(162,119857237680263),(168,75264413948112183550664876),(170,157233317101590),(175,29058318353),(176,8412715203391997026449),(177,1026942773851562137),(185,73450914551757489952866442),(190,13208337187766832324615),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873793445264703622),(196,873797843311214726),(200,13087703212),(203,2176963521768721686542),(209,4868357726706999575875812679983118),(210,10847144907794660253702),(211,72846414748441684632535215),(215,100067236438150),(216,16711868576),(217,71939757254709658328088714),(218,126456052375686),(220,7302553858654636807934968194465862),(224,130870057148278909912268808),(233,10994736881380184383498),(237,3408000),(241,94909606117824643493412911),(242,837765199746654346),(243,1053937981860438154),(244,1288131758479073302),(245,1053944579064422538),(249,1053939631262097546),(254,71939498856165342952390798),(257,2353044271366085089298874074783786),(265,1058470171944280203),(273,1094498968963571763),(275,1139544311757291734),(277,5111781311528574055189794104475704),(278,1094498968963309715),(283,1085463728873414798),(287,1080965077316927632),(295,14765711520),(296,9298276039463033086162),(297,72544183234974736890994813),(298,14429716633),(299,72846562281881119854297248),(300,569508639837186475852587991087),(305,111829881547431942942285874),(307,819754100241834130),(308,1089973376620331187),(309,1089971177462849682),(310,216198623455789070),(313,216198623455789073),(316,103372086837060417840930838),(317,1040432681274704047),(321,70730204065627242857185294),(322,981870489264152590),(326,9335137998015013798062),(334,1094490170253009068),(336,31131869222130632009891854),(339,463918595341410326),(340,132506923630797),(348,85836869512945915763302412),(349,623996742093050394455605379244),(354,626470808524565250188259262668),(357,7017998479299053705291418459914246),(364,16617236416925606785221221818539524102),(375,132502695182382),(376,396364600662245401),(377,576529479364337756),(383,136905372786864),(390,72544330808959214820884605),(399,14794739153262386675778),(401,616567590220394196610598994092),(402,8486322008206566809616),(413,1085498367852232877),(418,12027736550504451858438),(422,136905372786861),(423,117661167575174),(424,126457260597382),(428,1010267275345448851108805279782),(430,3991988576412136402296774249317109133478215686),(434,116010826260627),(436,1360149213027319825),(444,4929177709654526490864232495243286),(445,12175328519691929477130),(447,51509613241051774149857492653679403030),(448,1139543212446949552),(450,119860459298954),(451,8634076146023963771018),(454,828762945340530717),(455,133605830647955),(461,73148424639753374668325036),(462,1292580927314640918),(464,122060287484049),(465,481917598943272989),(466,856757880895007686586844528662),(473,14942371661443848749073),(474,15772401710),(475,33853612676368513775452176),(482,16376553667),(483,9187505488733838868674),(484,12470404365078758055954),(485,282280555275775397087943393298),(486,12470512453668838203410),(494,981902380739747986),(495,1139547061408899277),(496,50180385245266858240042181398203031566),(497,8892366571509669814442),(498,69823509818040105039192202),(502,131952200777756),(503,32342123247851515010064398),(505,1135041812513841332),(506,4612167953617241948177),(508,136349106577521),(509,16712007861),(510,15052993570294320398402),(513,13355960682153648021546),(514,16175054894),(520,1085496717980573866),(522,8781690634857772146863),(523,3210102802479558344718),(525,999917878962053270),(527,8966176093294126874824),(531,8966117539901095993546),(533,74962256307231708298010799),(534,8539466439748039542110470267093014),(536,72542412194436117655715952),(537,138548129792015),(540,3122383375952297372136621685297776514333548554),(541,576509136654090295),(545,132506722082989),(548,14899937437),(549,16980361373),(553,299616249482075197641676996622),(555,16175161566),(560,133052987965554),(563,1058470172212715693),(567,1932103070188789786),(572,16309174453),(576,131956831551590),(584,12765664862997775466522),(585,1026942224498704541),(586,284752808613771781502900035606),(587,563013732679901276),(589,11437499272096353927190),(598,138549270642801),(605,73148535482366097423524041),(606,194621209362531),(607,194621209395299),(609,136905507012789),(610,16242229475),(611,16242262243),(613,4722929496052166516823),(615,2535600817311215543840439949131810),(616,1414193511020322871),(623,4929207435027467384806701981565122),(624,136901010129049),(629,8486470648443270652055),(630,75264635376620353927921863),(633,594281947880267333963476230187),(634,128106460790951),(636,16711983319),(637,69823841904471627846181014),(639,131951596077073),(641,122060287795286),(645,216198623455821841),(646,102264245534735),(649,15503909039),(650,1288079524898250777),(651,13282160193960348811304),(652,35063091929836598069747738),(654,596759038692839543301761155248),(656,264949394910261011578374823953),(657,122060287959235),(658,1121530463741853880),(659,136355080093896),(660,136355549880520),(662,9150638968851158327395),(663,9335169526510738899064),(669,131407546204387),(671,73148867528237729149067355),(672,122060220399769),(676,8670992143371883397274),(684,623997044361412295409798979800),(686,16107044879),(687,13356005721448725102683),(688,16644530296),(689,4929197530902468817515855537144012),(690,1639378441600868396),(694,1094496769873215703),(698,238050106269721),(700,132506990436458),(701,999917873123008628),(703,8781695141208057888968),(704,1135039063399170220),(716,157233854144537),(719,2029353540382831616014),(720,8191327205076532150286),(721,12618090910408099020822),(723,1288149352678916118),(724,132507124932784),(729,157233853972505),(734,94909310753744476157894682),(736,10552618574138192035887),(739,1540297598853333017),(741,8965694149300729634845),(748,73450914551760239067619503),(750,623996740063656312877886963864),(753,9298280542513911234761),(754,1121528264248836313),(757,104580717351179618725101659),(758,576524531696025650),(760,8228090128972368576637),(762,1288118014583693340),(763,9335169527061367455956),(764,1135041812513849524),(765,9298276039463032750258),(767,481935743770664977),(768,576520133112717354),(769,16175161559),(770,7158178969948368552070),(774,138555110064257),(775,15772344495),(778,1044962122310926407),(779,14362787926),(781,68727262290027),(784,15369183352),(787,8781686107067412504746),(788,252231818252861462),(792,2454431560583041301546289728946210),(796,1089987120515678387),(798,3539072),(804,1819525176280154224),(805,14351864145614343323654),(806,133603750527158),(807,127242025229758921382625287),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,3449143),(812,122059280818321),(813,3514655),(814,3547451),(815,9335174031210213441708),(816,128451098641342737766514699),(817,14315123789751604543522),(818,76473450493254742402875596),(819,138554572284025),(820,1288077326143430681),(821,1117024664419311718),(822,14499591248083033849922),(823,3449113),(824,3416349),(825,9298140883638609731611),(826,9335079444070884647057),(830,130307027828941),(831,16174686254),(832,1801510777770672240),(833,529539512808249161407923290999999386763270),(834,3187015),(835,1121529911972421813),(836,1139547611231617208),(838,856725237389530740534217719834),(839,8191327205076532174862),(840,14647165200672710262850),(844,211692274780913678),(846,3547439),(847,114856808354507320143347802),(848,8191147097379952590993),(849,16241877106),(850,136355549028477),(851,3318091),(853,16624574905800796888285198),(856,3547447),(857,7707939644315490162491626085097580),(858,981863892194385942),(859,3947868971642804027406),(863,1711436585998639196),(864,1288129559791099958),(865,9150666051479267631279),(866,626472622208505632654161010882),(867,14942313105852063088706),(868,1035908187906162790),(869,931005871429744064899861381174),(870,136355549028464),(871,626472622208501129054197973186),(872,1080944184179867760),(877,1135043461982617785),(878,3514711),(880,235851351547918),(881,3187027),(884,12507189738243388162054),(885,73148203431966121018425546),(887,131957033582792),(889,132507124957357),(893,414381199000559638),(896,3514715),(899,1053922586415644778),(900,576511335945879578),(901,70372435370001),(904,3948017612971301003293),(906,16175128798),(907,7969822201690503454870),(911,15705358563),(913,12282405030),(914,3394610777814538207261),(917,9335142504913780293833),(920,16040878255),(923,3948017612971300962333),(924,3481969),(925,16645005533),(926,1135009373095297180),(929,34760233285634986286137366),(930,14497276064),(931,130304208896135),(936,133605831188693),(937,9335169527061703000269),(940,614091710584585833374241325254),(943,1135039612953878729),(944,8781713157805590683853),(945,576510785921196057),(946,1094495120404332698),(947,131953609588753),(948,122060556394697),(949,4722776358269995270214),(950,767614104159522502347782799374),(951,125356406628524),(954,86446682568592477694132326),(955,136903627743435),(972,98967590469656),(978,68727060914268),(990,576510784042360857),(1005,118210788794518),(1008,819735405792378934),(1010,837749804301860922),(1013,172627285393437),(1014,86447051503473951885164656),(1015,117659825176662),(1017,981864992377716826),(1019,14899478621),(1020,64080595611984007657504902),(1022,1117024664687747178),(1026,1558304301049856059),(1028,576519582350270546),(1032,138550546104444),(1034,13208413748962376736809),(1036,100065222729782),(1037,9187505491481879658656),(1040,9298280542512569057464),(1045,9187573055923462799541),(1046,4722830383870988599310),(1135,1094495120471548102),(1136,614091105937186065674684440776),(1139,16711606425),(1140,2941231),(1143,3449209),(1144,1094503917638443206),(1145,5111736737221432029928753654849561),(1146,1035947773545725979),(1147,3383424),(1148,576527280542253112),(1150,3481959),(1151,4722884455657577693222),(1153,544999334170386520),(1155,3547423),(1156,11142297321521979711530),(1157,3506304),(1158,2351232),(1159,1771099121151069306894),(1160,76473745650164369412513973),(1163,157236270161934),(1164,11142315338119512449038),(1165,8965991420966902775942),(1166,71939720181062681064751242),(1168,13577348635934796931113),(1169,1121521666440577181),(1170,1058448728716075162),(1172,14765744288),(1173,1121523864993988761),(1174,15772475614),(1175,122059280875673),(1176,963850593868234838),(1177,3481935),(1178,2744448),(1179,3514703),(1181,3416379),(1182,2580767),(1183,10737885233),(1184,1134987379708313724),(1185,9297996783847455588508),(1187,3440768),(1188,1139536064950059161),(1189,1139536064882999490),(1190,8781690611216795689003),(1191,16980336800),(1192,3481903),(1193,107214867234971),(1194,122060556427459),(1195,199018786103370),(1198,16980418780),(1199,3449175),(1202,9298240006267967332527),(1203,1292563883072307222),(1204,10588949044705714552854),(1205,1400667868462891030),(1208,576487143736918030),(1210,3416445),(1211,1040456870530523311),(1213,3800425643781877055505),(1214,14315123807345938333762),(1215,1949911),(1216,576527279736946744),(1217,9187573042176412975271),(1218,133606032556210),(1219,122060220686486),(1221,2176968032516785356826),(1222,2176963526167573512214),(1223,1139547611231699122),(1224,1094504467595583658),(1225,3416411),(1228,157236001693710),(1229,1135004421198839854),(1230,1139547611231748312),(1231,2744607),(1233,128654538793098),(1234,1135039057694302232),(1236,1062978719843737770),(1237,9003105606939157643476),(1239,1094503917571096746),(1242,16309330130),(1243,216198623187353614),(1245,73148498426729669506531502),(1248,8590114830),(1249,16711983288),(1250,1085498366644265136),(1251,130857655943341),(1252,886437914690078155915361919023),(1253,1414189110826229786),(1255,3449203),(1257,132507124498541),(1258,8486484158686758821927),(1259,4722911480553876947000),(1262,2028404384168011861222355525255174),(1263,2170465435547780508135207559380998),(1264,3416435),(1265,11142315338119445266446),(1266,7343118714436594789648017815846982),(1268,16711909591),(1269,1080966175620202523),(1270,9150639005139001606187),(1271,13208332681419566800943),(1272,1071985919098314891),(1273,1711498159119638644),(1274,1071985919098216587),(1277,1139543212648267957),(1279,3481963),(1281,130853629173902),(1282,1414193508872806426),(1284,3416427),(1286,122060489121946),(1288,139103120875736),(1290,1711436585461702748),(1291,122060556378323),(1293,1139547611231781084),(1294,98417969029258),(1296,3449191),(1299,114852565094406983399596124),(1300,68916963067816319242567830),(1301,74962293218737005958824136),(1302,1026940026482163906),(1303,1121521666105114818),(1305,8412715217689540919490),(1308,1026942225773822146),(1313,12349341745),(1314,12148146336),(1315,2028404386284037923462673126735878),(1317,100067236438159),(1319,7708172398800220013494626989596701),(1320,131956026245210),(1322,136905573728361),(1323,1094477526070542490),(1324,2028466291749516060052333485178886),(1325,12349448352),(1328,8966117539351138853014),(1329,133605831123122),(1330,8966135555399117086874),(1331,999917328870744214),(1332,9187505491482886291616),(1333,576493191252230170),(1334,999919527894032538),(1335,98416760938634),(1337,1094498968359362743),(1340,9187505491481208291485),(1341,14899970193),(1342,563016481593032760),(1344,16175055023),(1345,1099011915513651410),(1346,157783878352922),(1347,391845605993062425),(1348,1121518367436062870),(1349,8634076146574324023500),(1350,252231819058159630),(1351,2535600816102142132265419658395682),(1352,138554908754132),(1355,173174826385422),(1356,1540287703315832914),(1358,1094502817254269082),(1359,8633918497494601515146),(1360,1026940025743884441),(1361,1558304301117038621),(1363,3948044635120968810538),(1364,157234122432534),(1365,7379490350989369811084),(1366,8590319642),(1367,35063091961364546388115530),(1368,1099011914909311159),(1369,34759975017706603029930001),(1370,8590147606),(1371,576491542320398358),(1372,1121529913046376658),(1373,981884781506158646),(1374,8590114833),(1375,70374851567638),(1376,4722911466257004249113),(1378,1288079527045980215),(1379,999917878962176135),(1380,132507124498605),(1381,576517383058546710),(1383,14899970137),(1387,16175186093),(1388,3473536),(1389,1035929081647349934),(1393,1094477525197996179),(1394,13208413754460270772294),(1395,114852675792885822756905011),(1396,136903694680181),(1397,1121529913046130869),(1398,614090803816416130059610947782),(1400,11585037213481465954351),(1403,14899937425),(1406,12618090910408166268950),(1409,396364600662237198),(1411,626472622208528150651492434114),(1413,9298276039463033012434),(1414,1139547609419407541),(1415,1949915),(1416,16175161563),(1420,14942272563556993163270),(1421,70372704010266),(1422,9335174022963473694880),(1425,8892375605650314936494),(1427,14765744344),(1429,102816485294234),(1432,1085496717980950733),(1433,19193315345),(1435,19193348113),(1436,563008783400542222),(1437,136905573990583),(1439,2028456387322249135360833805762570),(1440,282270278373146871828672757766),(1441,40686628061198),(1442,100067639132214),(1443,563008783400542225),(1444,8670987650769452613770),(1445,1558314197728321565),(1446,70374582853649),(1447,788217905452007560),(1448,122060555919505),(1449,122059549286545),(1450,14899970201),(1451,4722911482202137485337),(1455,16175186149),(1457,133605831155925),(1458,136905573990561),(1459,1540347076943732758),(1460,1094503917571219669),(1462,136903896260813),(1463,76171292834334579537576138),(1464,12215099446),(1465,1558314196654506013),(1466,1878051077896093722),(1469,8596975459854200217740),(1471,2434166482744992868098160277864488),(1472,544983389170769934),(1473,14362583126),(1474,8590147601),(1475,70374851321873),(1476,128655344099466),(1477,14765719767),(1478,601707171482019217629267410998),(1481,12550848566),(1482,131953610326070),(1483,157236269916174),(1486,132506990272685),(1487,576487143736950798),(1488,83572548313112),(1489,3039579),(1490,873796744135131270),(1491,8966135548799832473746),(1493,68727597850716),(1494,14020102025498824892461),(1497,8929066404873044705419),(1498,73148203422957272563351750),(1500,132507124957329),(1501,623996742166823858302160109778),(1502,1094498968963571890),(1503,1094504467595583690),(1504,1139544311555612853),(1505,1094498968963571893),(1506,132503500488849),(1507,73450582456316567458594962),(1508,15973703895),(1510,1071983720075436198),(1511,132506923172013),(1512,138555110105300),(1513,73450951463264434129682626),(1514,8929066404872709161106),(1517,71939609680754869359984774),(1521,8855274904080005603375),(1522,111829918476942290041921591),(1523,15369437304),(1526,11437499272096421175334),(1527,29922832695026112912244742),(1528,1085496715900305582),(1530,1071983720074961031),(1531,9187564047074940698790),(1533,16616688715103144019930474951534026758),(1538,9335174031210683580598),(1539,1071985919098724522),(1540,102264245985338),(1543,8590319638),(1544,4722830383871055749134),(1547,9335174031211019157688),(1548,102266662387770),(1549,6715407572583371096198),(1551,8781677098768646135980),(1552,9298276039463032791218),(1553,1085464278964977830),(1554,132506721845423),(1555,1085498363892572331),(1556,8781690634858845749382),(1557,8966189605742276296870),(1559,139104395583661),(1560,1139539913509036205),(1561,9003105614084372316335),(1562,1085498367650685073),(1565,8412715214940023570592),(1566,73450730043779953600913542),(1568,8670987648018593210506),(1572,16175194339),(1573,8486321992267675230262),(1574,247615514129579596624601300998),(1575,8781708649256550097071),(1576,131951864545297),(1577,131951865495580),(1579,9298158932127147884700),(1580,15369109617),(1581,9298140916629126774940),(1582,67103352950441142543122578),(1584,1085496717980590253),(1585,8744797145060078903469),(1587,1117025214578360496),(1588,9187564043226314096814),(1589,1558304301117038618),(1591,13355929156955920621615),(1592,1094503917571219657),(1593,8043744303020015943879),(1594,56221839824645732097507474),(1597,9150422813659485626426),(1602,1135035757280059467),(1605,15772401839),(1606,8412715208892038250649),(1607,15503966383),(1608,1085467577835462710),(1609,837769596718465051),(1610,14698152093),(1612,8412710713540292042946),(1613,13208386729564038815782),(1618,13208337187767973240879),(1620,8670974137219241312394),(1621,130857656164570),(1626,75264635363083714307678375),(1627,188030850195478),(1628,9150666055327894225062),(1631,247605237042488134778759692312),(1633,71939794188743396533059756),(1634,73450951463264431780536494),(1636,8043618171438351753274),(1637,1094475876803190823),(1640,136351522848888),(1644,1630361895557619754),(1646,15503941807),(1647,819740354534367366),(1650,1071982068190544047),(1651,132506990764208),(1655,9298276038910189863029),(1657,133057014268018),(1659,15235186860),(1661,125356406571175),(1662,138548129792113),(1664,9150566931049000927325),(1665,9150404784419448447030),(1666,108203325485551235583762502),(1670,1099011914909573335),(1671,1094495120471548039),(1673,10478165006266375741451),(1674,1932092074401251350),(1675,8670969634171383144587),(1679,103367622207080622914215958),(1680,1058470170803429546),(1682,1040432681274720431),(1685,12349472921),(1686,11437499272096421175318),(1689,70373710807054),(1690,128654941454442),(1691,125356406571179),(1693,119857236893723),(1694,1288149350664855566),(1695,3039519),(1697,963872585308356635),(1700,1085466478055383212),(1701,117657945169943),(1702,8633913996085943459883),(1705,963872585039691799),(1706,117659959230487),(1708,98967590404112),(1710,126455918198886),(1711,3800277003555106373646),(1714,4464630029828476837902),(1716,9150620988537844391975),(1717,8966144560948835467414),(1718,1094502817254269129),(1719,183623408468015),(1720,1504258906229653551),(1721,1396163716999208998),(1722,1288061932712206361),(1723,1819518574713471015),(1724,26391433494550),(1725,19193520150),(1728,16711983320),(1729,109412398870107956040917039),(1730,837769598330101899),(1737,37783396502000237560561704),(1738,1010195646232350740450671951938),(1739,123617129618052973334986786),(1742,8966117539901095764115),(1743,4612203994514123972650),(1744,70372703944730),(1746,1121530463808970936),(1747,16712106137),(1749,576519582752784426),(1752,72846562317888475188551850),(1753,62478827583202574600462077227852234808),(1755,1794205),(1756,8966135553199758000274),(1757,132506923557037),(1760,265735469504053262),(1763,136905506881717),(1764,139104396075184),(1765,120960977617050),(1766,1121528814339956912),(1767,576523978181894170),(1770,1878064270491967514),(1771,72846488287705704233574540),(1773,9335174031210683621558),(1774,70370489188366),(1775,9335174022963473694865),(1776,247607957310063223079140941863),(1778,73451025250240728497700998),(1784,70374851567663),(1788,75264044986228354928099488),(1789,122060555886737),(1791,157236001693713),(1792,157236001693743),(1793,216198623187353617),(1795,4722884447410435317786),(1797,9187573052623585460403),(1799,128102769434758),(1801,12765709912188457246749),(1802,35063091929836597465554958),(1803,1425423),(1805,1085496717980688557),(1806,157236001628185),(1808,8412697185146740506780),(1812,1026921882392625324),(1823,981902378725490711),(1827,134705476690092),(1828,837769592356388891),(1829,1139547609419653304),(1830,166029410197518),(1831,4496506894),(1833,8781690634858845487143),(1834,752171509736661034),(1837,136903694680245),(1839,1035913682041233436),(1841,131953476337776),(1842,111829881506892948957519927),(1843,539769061058762446553242501160),(1844,594245071879327059109264850984),(1845,8707921672963121168558),(1846,1400667318371532822),(1848,614091710584585833374241366214),(1849,284758551601710761349782781978),(1850,125356406612139),(1851,108203104088588605979025455),(1852,157234122432526),(1857,2072803),(1858,16980574328),(1859,8966144560399012757676),(1860,16309305525),(1862,94909827478753528008081455),(1863,6494037628251721048204),(1864,8855491099955487432747),(1868,71939757029514282924245137),(1871,2176931999320914501654),(1872,837755302261776400),(1876,1116994424695783544),(1877,119858848432218),(1879,1117012566838542363),(1880,1094503917571096749),(1882,1288077325338091537),(1890,481935743770640398),(1892,828761299496566904),(1898,76473450479738993033724076),(1901,1135026965348057115),(1903,9298212957725321977899),(1909,981886977240703003),(1910,981886983817609243),(1912,1035929081647374510),(1916,130307430187179),(1918,16175161517),(1922,98967590502428),(1924,4612231017211802476632),(1925,517286693199944774364586859855298941681784),(1926,1089950282311655439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc5b781b91185 0x1a0438e870d0c46 0xc7c33686c711a6 0x105c46584290782) (w 0xe7c1b980d505e2 0x127424f88a11122 0x21dc193835301f2 0x17f40b787b11162)) (q (w 0x10c1c5836d0d9a 0x2540ad86791442 0x94a07cc08b0aba 0x6e425f852b0092) (w 0x1b1c340871d0e1a 0x1094214831f0cda 0x21e4458887705e2 0x10fc09241059166))) (q (q (w 0x224409cc49f13d2 0x22cc43c85b1020a 0x6e2082c8c30bfa 0x19b41bd871d0972) (w 0xbc420b84290782 0x234c09c889101aa 0x21dc1d7839f020a 0x5a445988791162)) (q (w 0x5bc3d881710f1a 0x10c1c586cd0bfa 0x2540ad86791442 0x230c07c808b0aba) (w 0xf9c0468106820b 0x394a046c0c30572 0x193c46985890982 0xf040d1801b0076)))) (q (q (q (w 0x22c4401845514b2 0x30e44880d50fa6 0x1a0406180491141 0x105c2128429063e) (w 0x21dc44880d505e2 0x19e445988791162 0x304734404982b6 0xfc0838063036e)) (q (w 0xc7c37b8435029e 0xefc068803b0c9e 0xcc22d88d30596 0x27a42398a391142) (w 0xebc1cf804907fe 0x200c43b80f9020a 0x1e3445988791162 0x1ec40b487d302e2))) (q (q (w 0xe2c36685fd02de 0x19dc4c986710086 0x2540ad86790cde 0x1a42024c08b0aba) (w 0x22c443b83af023e 0x56c33b86710fa6 0x1b5435386490aba 0x1ec40b481710f1a)) (q (w 0xe2c36685fd02de 0x30604580950086 0x12ac061c4731a25 0x19dc33882f1084a) (w 0x346450849d02b6 0x34444880c313d1 0x5bc3d88375073e 0x56c33b86710d9a))))) (q (q (q (q (w 0x124021855d012a 0x1e340b487d30182 0x1242021c08b02e2 0x64c4b840498e02) (w 0x3061728e20812b 0x30e450813110b1 0xc2a068c24b14d5 0x1faa047c2c3011e)) (q (w 0x2a5c16a40f9927a 0x21ca083c121020b 0x47e18883150a66 0x190c469800311b1) (w 0xe744cc41398c8a 0x159c2bc414981c6 0x6e62c58c4e829f 0x37e20d1c1a31141))) (q (q (w 0x94e2498b5302ce 0x2fda165c33d0b45 0x111c725431f8b0a 0x35ec4cf8d6e86ab) (w 0xdee0ef89a886b7 0x38a21cec6e11215 0xefe2fe82c317ce 0x68a200c4c51985)) (q (w 0x68e46b87d300fa 0x13641b283230db5 0x2ac45398db914c6 0xa0469b436584c2) (w 0x10d6119830a8853 0x28bc30f444f82e2 0x3e607c8aa888c7 0x1dcc3ca8eb50f8d)))) (q (q (q (w 0x398c3238cd088d3 0x157617b82fb0a8f 0xf0437d45798c1a 0xc245e78cd08afb) (w 0x1fac12082a3057a 0x39e433b893b1d1a 0x21743c887d700de 0xa8e0b481710c86)) (q (w 0x33442d1c6431021 0x11a673c84688bb7 0x354a2f9c13911b5 0x142a234c15d08d2) (w 0x168c2b0450b8242 0x1bc6b245a385ca 0x1e4c3db88a7112e 0x33dc4c2466d91ba))) (q (q (w 0x98452b81f50852 0xc6c53944298502 0xa92340c17f0306 0x28ca214c2610852) (w 0x309401046a78916 0x1b5626b8ef88da7 0x2ef41ea84fb0e3d 0x109e250842689f7)) (q (w 0x3ba247c48f0ea5 0x134c11340ef8012 0x13ce16884f2844f 0xcea36bc47d0e6d) (w 0x8041bd433b8b06 0x1b6617585a286f7 0x238236dcb5f1455 0x6440fe46e1864e)))))) (q (q (q (q (q (w 0x1b9624f8c3a83fb 0x36ca2f5c0170bd5 0x35422946e78c1a 0x1d6291807488a7) (w 0x1a9a16cc31305b1 0x190c35946a7893e 0x49629181248d67 0x8aa26fc49f09bd)) (q (w 0xe7c1ae422b8cce 0x216042860c86bb 0x1b821cfc64713ad 0x160c33246e1865e) (w 0x39632180e48ccb 0x158a15fc2bf1221 0x127416245638942 0x49624f8124858b))) (q (q (w 0x272a115c5fd0455 0x1c40a446f78262 0x5a425746f9867a 0x2a2c50b82c48df7) (w 0x1a9c2fe848f0916 0x123c245895512ba 0x48454247138bfa 0x1c9e03e871d9cf2)) (q (w 0x82394cef11285 0x23cc44b472d8e4e 0x217c76f872c8e6b 0x190c24687d90042) (w 0x1cb624e80450916 0x1cd632187350f6d 0x1cb417282e71021 0x1274022848b0c86)))) (q (q (q (w 0x1c9a39bc5610e5b 0x1f5c39b885d13da 0x2a0424680210e5a 0x1274022848b0c1a) (w 0x5bc0b887348e4f 0x183422b87268e5b 0x1c9e24e80450916 0x1c419e8acf1605)) (q (w 0x4841dc8e728e6b 0x27b40a185f30482 0xb945e18adb10ba 0x5a43eb8cd1057a) (w 0x233c540889501de 0x231c39a84570e3e 0x5bc3da81710f22 0x11430687150e4e))) (q (q (w 0x10f42938443093a 0x220445d84ab145a 0x1e444638735112a 0x1c9c0b787b502e2) (w 0x1274022860d0e2a 0x3be24e87270962 0x1cde24e87270961 0x1cfe10f89191335)) (q (w 0x127402287150c19 0x31bc25c85f28e83 0x319c1cb8555084e 0x22fc3968a2d087a) (w 0x1d0459388c9110a 0x190c42f87270c1a 0x12c424e804501de 0x1c9c4a889ff0e7e))))) (q (q (q (q (w 0x190c42f860d0b22 0xe5e24e804501de 0x16441cb873f0da5 0x2544396843d0a4e) (w 0x1f64090815b0cf6 0x1e4c038885f02d2 0x1d0459384b102e2 0x3bc32187270c1a)) (q (w 0x23421cbc49d008a 0x10f429383970552 0x22fc258872d145a 0x1d045938643110a) (w 0x114393860d01de 0x110c2ed4397893a 0x28b421e852705ca 0x2c9c1cb84b10e5a))) (q (q (w 0x190c45f88850e82 0x1274022860d01de 0xe5e17580ef8e4e 0x1e321fcc3f90d99) (w 0x112221c7910c8e 0x1b4e0b8849d07f2 0x50c545822d0ea5 0x8b639a88948287)) (q (w 0x1ed43c888c70d4e 0x25544ae8713091e 0x1b4c588871502de 0x127439380ef02e2) (w 0x1e4411688c6891f 0xcf43d6422d8f6a 0x2132353c5c70812 0x1a9c4478d431396)))) (q (q (q (w 0x19e449d895f045a 0x109403e84690cee 0xf545408b270042 0x1c7c0a183b9091e) (w 0xe5c36987151622 0x3bc0b7816902e2 0x3be39b8727093a 0x161c61782f7183d)) (q (w 0x17d43e34143846a 0x1dca116c49f02d2 0xe5e3b887830ec6 0x221c3d38b4d0f09) (w 0x8b65cb822c88d3 0xe5c038848f921a 0x5a40b780ef08d2 0xe5e022849f02e2))) (q (q (w 0x225445280d507e9 0x1ed43eb8791119e 0x318c2b5872d11ba 0x5c40b4816f01de) (w 0x18fc11a85ab093e 0x4e21fac3970c1a 0x105c1dc83c108f2 0x48c038833d0bb6)) (q (w 0x231c44a88a501aa 0x23743da87d70f22 0x5a40b780ef0e5a 0xfd41cb849f02e2) (w 0x9ec15e85da8273 0x183411a83f50272 0x190c4f64139872e 0x7942f98b490cda))))))) (q (q (q (q (q (q (w 0x32c07a86991d12 0x1c8c152819309de 0x176c15e86d904fa 0x5c40b780ef0b5a) (w 0x1f424f863f0c1a 0x3d61cb81390042 0x35e40c982e50545 0x190c3da889501aa)) (q (w 0x8424f860d02de 0x35e213dc3970272 0x19b406a85f31996 0x38a413d87b7112e) (w 0x5bc077821f0612 0x18345af849f02e2 0xe5c09c80210c7e 0xf040be835c84f7))) (q (q (w 0x19e420b8b431442 0x35470e8123067a 0x1f5c4638895114a 0x21fc40588b90f6a) (w 0x16b407a85070e5a 0x5a40b780ef04f6 0x1f424f863f0c1a 0x3d61cb81390042)) (q (w 0x1f5c4528b4b119d 0x2b5c07a413991ba 0x3d61cb860d0c7e 0x1cb40bec5850b55) (w 0x34042ff88ce84f7 0x23743eb8791114a 0x8ec100827a8547 0x5c41cb82a30c1a)))) (q (q (q (w 0x319a13dc0ef02d2 0x634516843d0aee 0x48c03885a104f6 0x229c3ec879311a2) (w 0x3bc1518643110a 0x8ec07a817102d2 0x225a13dc3970c1a 0x23743db87d908a6)) (q (w 0x229432188a68613 0x8ec5e7827a86bb 0x1b1a13dc3970c1a 0x13aa1fac47b08ee) (w 0x1c8c15287151502 0x18342ed82bd04fa 0x9ee13d80f5072e 0x11a63c986430f21))) (q (q (w 0x5a432184570545 0xe5c07780f50c1a 0x1c5439642a382e2 0x3d413d82a311ba) (w 0x215207ac3970c1a 0x19dc49d88c10dee 0x1ebc06782f084f7 0xa8e6b8833d06e6)) (q (w 0xa8c4268af1111d 0x29cc010824104f6 0x31242c385850ba2 0x19dc49d81230c82) (w 0x9ee5cb867b1266 0x10bc06a871504f1 0xee413d88930f66 0x9ee5cb867912be))))) (q (q (q (q (w 0xdcc4478b810f5d 0x19dc4c9827b08be 0x397a13dc123172e 0x10bc3208b030b0a) (w 0x462151c7c70f2a 0x10bc3208b030b0a 0xa8c13d88870f4e 0x14cc0f885648233)) (q (w 0x1c3439784bd0a72 0x2361d5808d0d8e 0x18c24180a10295 0x25f473387050c96) (w 0x226443287f10d22 0xae41de8bfa80c7 0xdc401f82b700c6 0x1fc4323808d06ee))) (q (q (w 0x35401e889910ca 0xbac427403d885e 0x2824337803d1a76 0xcfc33b86790ce2) (w 0x2c0c0ae8337067a 0x227c21780d51702 0x221c3d387c90f0a 0x5c40b4816f01de)) (q (w 0xeda01ec0f50c46 0x2a8c23d8957011a 0x28244c9867106e6 0x393c33c866f0cee) (w 0x19fc0d3403f8246 0xbac42b81cb0042 0xeac52c80610cc2 0x22b43c588c1189a)))) (q (q (q (w 0xcf419f803f0ffe 0x171c58183bb066e 0x191c311842f01aa 0x48c33c895f0cf6) (w 0x8433f894c807f 0x1eb403086830cc2 0xcfc1e18a5912fa 0x11ec23b83af067a)) (q (w 0xdcc5518b4308be 0x1e5c3d787a90ee2 0x28244c9867b007e 0xfe0918e4f0cee) (w 0x21340a18af10041 0xd1426d871f14e6 0xf2c3428001015a 0x11dc1d783b912fa))) (q (q (w 0x2a8c5a1845f08f6 0x2224449888f06e6 0x48c727803f0f06 0x24ec252895d0c7e) (w 0xf411686771326 0x5a40b880f50232 0x3b12000c0ef02de 0x1a440978705090a)) (q (w 0x7419b83ab14b2 0x10bc1b983bb1606 0x1dcc3ca87d11702 0x1f0c3dc87cb0f8e) (w 0x19ec4af89330002 0x3bc08c822d0cf2 0x188c0b8816902de 0x191c366803d01ea)))))) (q (q (q (q (q (w 0xfe41838dc88003 0x400ec0f502e2 0x2f0417d8eaa8003 0x228445186411892) (w 0xf624f80f501de 0x10f401fc30718cd 0x127c07780330956 0x1b1434740618002)) (q (w 0x18446687d510fa 0xf424f80f502d2 0x1682030c6470002 0x1f5443e8123145a) (w 0xf12031c49f119a 0xcc2558a2d0c6a 0x3bc030857300c6 0xf424f80f502d2))) (q (q (w 0x18ea01ec6470002 0x136426b88b70066 0x3bc07a8001007a 0x600e86470d9a) (w 0x3aac78284530f31 0xbec17b801d8fde 0x5a40b780ef093e 0x26ea01ec00101ea)) (q (w 0x2a0417b82eb060a 0x42d8871501ea 0x632386cd007a 0xfd201ec17107f1) (w 0x1860918ec5075e 0x160c32082f70a5d 0x16443248061119e 0x1f5c3c888a5007a)))) (q (q (q (w 0x3bc000887f1172 0x3d4311817102d2 0x8b406a87a68003 0x243401ec16f02ba) (w 0x186000804501de 0x3bc030848f110d 0x60008045093e 0x110a00ec01d08c1)) (q (w 0x1de43c383970286 0x3d4000807d00e2 0x280c177400182e2 0x1f401085790b0e) (w 0x3562030c0670002 0xde429f406380e2 0x1c43c287830f26 0xbdc13e82a50196))) (q (q (w 0x3bc03182bd05ea 0xbbc0308045093e 0x403e80211406 0x184022863f00ce) (w 0x286217839e811b 0x1fbc0d487ab1156 0xb0475482ef1cc6 0x291410d8c1f0556)) (q (w 0x814119844f1406 0x11424f863f00ce 0x385c000808d00c2 0x7fc1008dd680c3) (w 0x319c31f8c56811b 0x80417d82f90b56 0x190c42f40ad8476 0x190c3eb40f590ba))))) (q (q (q (q (w 0x4661ae81270ce6 0x50e00080ef0159 0xc2c391821f0129 0xbbc030873d0602) (w 0x720a5c0010286 0xb942b08cf706ca 0x50c03080ef0296 0x20420a5c045093e)) (q (w 0x1c8a0d3c2e50be2 0x87c0d38301012a 0x1140a582c10616 0x40a182ef00c2) (w 0x32c0c9890e812b 0xaf40308723054a 0xbbc0008a45043e 0x3d408c85db04fa))) (q (q (w 0x2540a180010b46 0xfbc69a409581de 0xbac146821f1832 0x52e67b82050616) (w 0x3b5469a81cd150d 0x69e67b82051832 0x73424f87f70e49 0x69c69a87ef06e6)) (q (w 0x1e641758c191daa 0x33dc782814b0582 0x3bc04a82f71d56 0x50c177820500c2) (w 0x176c6d040958002 0xbd417781cd05fa 0x52e0a18001012a 0x69e6548cab0021)))) (q (q (q (w 0x160c76a85db008a 0x33dc177820501de 0x40a1809505ea 0x34d4098814a845b) (w 0xbd47558c19045a 0xba40a180ef012a 0x127c1864095812a 0x151c40880450c7e)) (q (w 0xb9c04a80ef05d6 0xbe4186414385ca 0x18fc04a80ef05ea 0x1304361414b893e) (w 0x8b60a180950856 0x242c32d8b9714a1 0x254352806118a6 0x33a13dc14b01de))) (q (q (w 0x119c359822b0aae 0x264c49d84c51e16 0x188c35281db12ea 0xe141938aaa8457) (w 0x8ac2fd871f138e 0xa6c485865b0fda 0x280c10b807f0352 0x7fc15582c103ea)) (q (w 0x113c0a58a450602 0x1a9424f863f0466 0x3bc0a18623012a 0x3a620d4c00104f6) (w 0x4394422b8472 0x11c62d428d8286 0x26c04b8aab004e 0xb04186823903fe)))))))) (q (q (q (q (q (q (q (w 0x254077828d057a 0x9ec311849f0c7e 0x1c8a013c1a90002 0x1840008a45019a) (w 0x215c2e587d0808f 0x364c6c140cd913e 0x285430d89211992 0x1fb474680cd0aae)) (q (w 0xc3416081ed0456 0x9c26d80471286 0x25d439c89510cb6 0x2b64485893b1412) (w 0x1a9424f863f03b6 0x9ec0778623012a 0x50c0d480210002 0x186c06740278296))) (q (q (w 0x1b9c0f185d514fa 0xc3415582c10456 0x23bc78580471286 0x24ec4c9897512a2) (w 0x9c0ed8ad9128e 0x9ec0d480210296 0x407786230d4a 0x127c31f8143012a)) (q (w 0xdb44e38300804f 0x264c4a8845f008e 0x76c56c8d3b0782 0x229c44b88db11a2) (w 0x50c04a860d10be 0x127c07780270c7e 0x33e31f81a6819b 0xbec69a414b85f6)))) (q (q (q (w 0x3bc06682f70296 0x250c1608308819b 0x407788a711b6 0x9c24f814300c2) (w 0xf041b98b748297 0x3aac3f781db1a76 0xbec2a384611832 0x3bc0a180950296)) (q (w 0x3b7c72a41a7893e 0xbdc391821f0c1a 0x14ac0d381a9948a 0x50c04a8001019a) (w 0x40d440cd804e 0x69e0a18027012a 0x23440ed893b0ded 0x6a6306885f114e))) (q (q (w 0x48c0ab840708bd 0xdcc37b884d0f82 0x368213dc373074e 0x9ec4278d3b039a) (w 0x127c0a1806101de 0x24cc0ed89931276 0x9ee485865b15b2 0x1ebc16082fb1c51)) (q (w 0x215c3e8888f0cd2 0x69c485865b04f6 0x50c01381a9044e 0x33424f80ef012a) (w 0x3bc17d8e86834f 0x69a0d4c49f044e 0x3baa0d3c0950af2 0xfe4485427b9a76))))) (q (q (q (q (w 0x18413d815b0cb6 0x31440778143012a 0x3b6c5c2427b812a 0x110c142877c851b) (w 0x25403080ef04f6 0x11c743427b8286 0x127c31e869d0456 0x18fc0778cab040a)) (q (w 0x9ec00080950af2 0x1eda023c0cd034e 0x237446b88970142 0x25411681a91192) (w 0xb041558027093e 0x41198a45089e 0xbec00e8e848143 0x291416080a10296))) (q (q (w 0x1840778233089e 0x40238021093e 0x151c1428c188003 0x184077814b05f6) (w 0x217a00ec143012a 0x7417b860d050a 0x50c04a806101de 0xa343c9401d804e)) (q (w 0x3bc17b80478c1a 0x40138143012a 0x2861138e8680c3 0x74030804705f6) (w 0x50c04a80ef0002 0x1182000c027093e 0x6a448583730092 0x3aac4088d350262)))) (q (q (q (w 0xbe45c180cf1832 0x9c00082f50af2 0x50c04a80ef093e 0x2164323885c8003) (w 0x42bc8044803b 0x19142564001812a 0xb0c52d82fb004f 0x2c346ac40458002)) (q (w 0xec43b88b03084a 0xcf40b8800111ce 0xbdc60b839a808f 0x17f45f38047011e) (w 0x11e26d80010586 0x23c4a182870a49 0x136c0228047004e 0x9e0a380010586))) (q (q (w 0x83434d865b0cd1 0x25dc39180210326 0xc2c42f8943043e 0xb0c2fe8be7011e) (w 0x1edc25681470002 0x191400088c911ce 0xefc0004027804e 0x9c023c2f7008b)) (q (w 0x296c25682fb004f 0x191400082c3004e 0x33f417d8046804f 0x2cea024c64502e2) (w 0x225c4a1843f050e 0x11c000808f0586 0xb0c013804914b6 0x9e32281470002)))))) (q (q (q (q (q (w 0x3492024c1710865 0x18c01082bf04fa 0x4161817100fa 0x385a030c04905f6) (w 0x2563918287196a 0x18452d80471286 0x18632280010586 0x18404782eb0091)) (q (w 0x51c0008645004e 0x19143e940278086 0x11417a80498fb2 0x41618a5b008e) (w 0x11c3ec4061804e 0x184322802702d2 0x9c0b487d905f6 0x1841f6864500c2))) (q (q (w 0x191467e4027804e 0x7ec04a8044808f 0x25c400082c30616 0x64c1438cb50042) (w 0x87c0fd80450e46 0x9c00082c30616 0xec41c6877280c3 0x1840b881690586)) (q (w 0x5c46048001004e 0x4161843100c2 0x9e0308169004e 0x9c17282e70089) (w 0x1861178190804f 0x112047c1711789 0xb0c18581fb01d2 0x2022c0270002)))) (q (q (q (w 0x60138045005a 0x33a013c5e709d9 0x36142fd404598c2 0x75c1bd8c3102e6) (w 0x130402280cf0d86 0x2562c080f6808b 0x301c2b48e750b55 0x1e9c0698836819b)) (q (w 0x3be1b9835a81d3 0x50e69d8a851a79 0x5ca0a3c2b51149 0x75c313414b83ae) (w 0x34f4776815a82e7 0xf6413285d0834f 0x75e09187be8353 0x1992115cc85114d))) (q (q (w 0x80450d40cd819a 0x2f607380bc845b 0x9ee2a586d50aa5 0x12d42a5839501ed) (w 0x1b6a146c4b30c7e 0x39b414c42a38ed2 0xade071883c854b 0x4ea15cc0010c2d)) (q (w 0x2bac04f413b8706 0x60c2e842bd8bd2 0x10742368ba50162 0x109c1ea8ac70706) (w 0xaf413d42bf893e 0x102419e82b68583 0x2d4c37242b78816 0xbbe30885ce8587))))) (q (q (q (q (w 0x140a178c43f0249 0x210a186c863093e 0xcf468243378002 0x1f343e2894a868b) (w 0x9ec2f543658932 0x222c703846084f7 0x127c0c7818d044e 0x3ec0648112844f)) (q (w 0xbec00a8d590016 0x3b1469a40c98002 0xbec06780631d56 0x127424f80c90112) (w 0xbdc251849908e6 0x34ec77640899296 0x89a07dc2eb0193 0x2d7c44d8d810a8e))) (q (q (w 0x18fc07d8089031a 0x128c24c8473093a 0x264c13d408985ee 0x20cc09180c70cee) (w 0xc7418c88670f8a 0x11cc24e863f0112 0x430b82f70932 0xbdc0504089893e)) (q (w 0x28624f849d05f6 0xbac230857d1831 0xbec17b8eab0142 0x127c00086171aaa) (w 0x2260448473093a 0x169a07dc51f1295 0x10b435c41138cb6 0x89e0718a050496)))) (q (q (q (w 0x38c32d8b370ef5 0x19da13dcab51216 0x5c467943719baa 0x98c5d1880486ef) (w 0x30a4364824b0782 0x2d1460c8eab1a6a 0x33c00880150016 0xbec2308cfb19ee)) (q (w 0x2244ae863f05ee 0x284000849f0572 0x25a45544089893a 0x98e72488368143) (w 0x56a044c2eb0111 0x35ec0718e3f03ae 0x1221bcc07d0c2e 0x684274438d805a))) (q (q (w 0x1d9401943958686 0x2424f8c3c872f 0xe2c1c885328737 0x6fc0db84e48717) (w 0x3604140865e8723 0x12e442a43ab8d12 0x312c41f43af90ae 0xef604484aa876f)) (q (w 0x251c2988a2113dd 0xcf449a83a7105a 0xf162c48c2a877f 0x4c40e9c69303a5) (w 0x37740f7812f1632 0x24921e5c82d1822 0x196451c43ed9236 0x8b611683aa87df))))))) (q (q (q (q (q (q (w 0x160c2b387610cc9 0x2da463883328757 0x101e4ff89e487eb 0x22344628ab30f59) (w 0x102a204c789113a 0x2d4214442b8dba 0x9845398db90172 0x2e60448674816b)) (q (w 0x98632180030fad 0x93a214c0890965 0x1252214c42901da 0x224258442d8782) (w 0x33ec67b831e8863 0x10ce0598108863f 0x52177c2ef09f9 0x1062221c2f505f2))) (q (q (w 0x127c1e38333004e 0x10562c68414804f 0xf8a229c30719c9 0x33421f1c587184e) (w 0xdc448b445f948a 0x59c16144678262 0xb0e037869882cf 0x9ca23bcf0d173d)) (q (w 0x24b4462447981a6 0x19e432b8299033a 0x442180d30b66 0x16cc15a896688f7) (w 0x8a4139448381a6 0x123e0698e02890b 0x1e3c11480d31d3d 0x1256000884302e2)))) (q (q (q (w 0x17cc17b82fb08c1 0x228c6f8885a88c3 0x118623086a31052 0x12744978a390961) (w 0x21f4256c16f0947 0x24a423044bd916e 0x704081829689d7 0x133c54781951302)) (q (w 0x87c31685e10bbe 0x12341a985dd0c5e 0x234c27584731472 0x1ac446d887b100e) (w 0x17cc0ed89750c7a 0xad445b887d129e 0x1ecc000884311b2 0x20a43518461097a))) (q (q (w 0x2b041bf84768207 0x224c10f823d01b2 0x122424686e50bba 0x18f435888b510f6) (w 0x21f442d894f0be6 0x210c46c82b5116e 0x40c25887b30002 0x1a8c23084bd093a)) (q (w 0x127453441039052 0x21f445b81030383 0x11ec466410388c2 0x8a41b489191bc2) (w 0x210c45a887b092a 0x2544090878f0002 0x1f5424e8e790cf6 0xd4e0b88f0d02d2))))) (q (q (q (q (w 0x19ec4a883e10a15 0x115c46943699cf2 0x19dc49d835303c6 0x5a478687d51cf2) (w 0x12f43d9810302e2 0x1a8c42d8829093a 0x181c5bf410388c2 0x40a0dfc1bf06be)) (q (w 0x5c404c41e39916 0xd4e044844a8133 0x19021f0c0891915 0x3741d2444b8112) (w 0xba442d40dd8786 0x228c09181310faa 0x31c19b43a5893a 0x224c485865b074a))) (q (q (w 0xe96044849f0be6 0xe9464741e383c6 0xc29343c38206 0x8d42c385ad0786) (w 0x17cc17944618206 0x22dc239894b11b6 0x118446988cd10fa 0x12c4230837685e7)) (q (w 0xaea179c3a505e6 0x161c11a8dcd07c6 0x2bdc385878e86ef 0xad41cf842507c7) (w 0x11861e188c5074a 0x1eca23bc16f1919 0xbcc193847707c6 0xf8e45b887d074a)))) (q (q (q (w 0xddc469846111b1 0x1ecc08183c30512 0xe94179832708ee 0xf8a1bbc8b710fa) (w 0xbcc1938377145e 0x228a1bbc8b710fa 0x126424587d50a2a 0xe9419384770f66)) (q (w 0x1e3a1f1c8b710fa 0x10f40b88d55157a 0x11dc14484ab0962 0x21f41d282f3064e) (w 0x241c1bb83e3116e 0x14521bbc2f30c7a 0x8d44e24115822a 0x236432388d30b0e))) (q (q (w 0x21f445b84b3163a 0x40e2f983a50206 0x109421e82791125 0x11cc33c84ab12be) (w 0x23341e181150a2a 0x1ecc06981690faa 0x21f41d2832708ee 0x10f41624115916e)) (q (w 0x454451848b0956 0xca419383a50206 0x78c17983770be6 0xc9c2b986da8207) (w 0x40e0818336822b 0x37920f1c49d08e1 0x10945ab42798b12 0x372c23986be85e7)))))) (q (q (q (q (q (w 0x5642e3811b0772 0x242c3aa89070dba 0xbcc41b88f70c7a 0x29ec5d042f38002) (w 0x127c26f8033066f 0xdde3d587a3087a 0x40c3678f090f6d 0xddc3da87a30f56)) (q (w 0x1eb421b843d084a 0x15a41514377887e 0xddc3d885830dc2 0x1e8c516843f093e) (w 0x127c49642a38f56 0x3652151c2a306ef 0x23e430484751b2e 0x18040e38d93092e))) (q (q (w 0x155c49087490abe 0x2b644ff88f70e66 0x28e419b43a58c8e 0x1e843cb83a50f4e) (w 0xe243d187ab0f52 0xcda1d2c0010f3a 0x1eac1d287b71296 0x1ec43cd87af0f46)) (q (w 0x323c32085850f6a 0x1e8c51682a309b6 0x109421f843d0f56 0x2d1c3ca4337893e) (w 0xe9653d81690ee2 0x29ea1e1c5d50c35 0x174c3b88d0d0066 0x109424f89030762)))) (q (q (q (w 0x10fc3da82a30e3e 0xf8e3d883370f5a 0x240c2ea82eb0f6d 0x10fc3da87b1084a) (w 0xcdc3d683e30206 0x156c0e48534886f 0x2b9419c83fd0caa 0x9dc1c885d713fe)) (q (w 0x26044818ad91442 0x12e421b879f128e 0x191c28483e30206 0x1ea43d087970f62) (w 0x1e8c5168389084a 0x1eb415187af0f56 0x72621f87b5066e 0x16ec1258247197d))) (q (q (w 0x28844e78bad0722 0x175447b89470eaa 0x2c1c3db864314fa 0x1ea43cb81030972) (w 0x1ed43d687a30f56 0x9de2c38020848f 0x11fc12781690f29 0x190c316433988e6)) (q (w 0xabc31843918f6a 0x41c8879d0672 0x1e5c47c8609175a 0x1e8c51683890f42) (w 0x1d543a484250f56 0xa8c3d7864311ee 0x10fc3da83370f5a 0xcc1d2824e8673))))) (q (q (q (q (w 0x174c1c4cd0d0f4e 0x1c7c24f87b70672 0xcdc0e4879f048e 0x1e8c51682a30f5e) (w 0x109421f843d0f56 0x50c11186b68673 0x5a43ce807d033a 0x161c3cd81cd0002)) (q (w 0xce44a58115049e 0x10f4212879f048e 0xa8c38f87af145a 0x72421f83370f5a) (w 0x45617587ab0f46 0x8d43cd80731821 0x50e000879d043e 0x1dc40a189f30b5d))) (q (q (w 0xaac304808f0a0e 0x23dc47c87490eaa 0x72419b87ad084a 0x1ed408a87b70c86) (w 0xe240814143887e 0x1edc0a185d30baa 0x1ebc19b871f022a 0x127c21f87b50546)) (q (w 0x40c686856c822b 0x45424f85d30baa 0x15ea0a1c71f0f6a 0x1ed43218115093e) (w 0x50e30187b70286 0xe3c1cb41c993d2 0x19041b680f31892 0x1c436f83a70002)))) (q (q (q (w 0x237c19a8d0f02be 0x127c08a8a610196 0x5c43b8415f8066 0x4942f184b302be) (w 0x45424f87ab0392 0x237c01941258286 0x28e4496875e8287 0x10641f88143176a)) (q (w 0x1dc20a1c49f0956 0x1ed43218171170e 0x1e543d380330ab2 0x50c1a384931472) (w 0x127c3d584ab0966 0x1e8c08a81250f6e 0x12ac2458032824b 0x50e08a8125093e))) (q (q (w 0x19042c380ef0f35 0x2ed419a87a70196 0x50c4a5872b0f5e 0x45424f84ab0916) (w 0x3be09287a30f56 0x7c413a85d70c61 0x14cc2df87b50716 0x27fc4e7861909c6)) (q (w 0x1bfc37e85d311fa 0xee422c8aaf154e 0x12e41b980ef083a 0xcd41b1872b0f5e) (w 0x40c3d08797176a 0x1e9c4a584730f5a 0x45424f84ab0916 0x50c09287a30f56))))))))) (q (q (q (q (q (q (q (q (w 0x45424f81250222 0x45424f8a1081df 0x127c0854111824a 0x45409287a30f56) (w 0x3be0a1811101de 0x3ee11680fb1339 0x2bda077c0ef09fd 0x1dc2085c115093e)) (q (w 0x197a077c10b01de 0x40a085cdc705f6 0x2ef40814111878a 0x496038877a822b) (w 0x6e20a1c0710f21 0x2a020afc31d0632 0x36442041b98112 0x6ec10641c98f62))) (q (q (w 0x19e432b81951ae6 0x120a0ddc67b12a2 0x7c609082b506fe 0x5dc331812d0209) (w 0x66c0ca8207038a 0x73443988ad1bc2 0x401082d11a9a 0x16c40208820820b)) (q (w 0x12d422882cd0006 0x105a096c02d08a2 0xf0419e813100fa 0x424f86171aaa) (w 0x263406c8616840f 0x1f4462b812705e2 0x67410384b114f2 0x227c63487af1182)))) (q (q (q (w 0x92c0e084c7025a 0x104001802d0b62 0x21d4000883f040a 0x7c2096c8cb115e) (w 0x35d406986790cae 0x441f81690fa2 0xa5a0f8c873115a 0x67419e820792d6)) (q (w 0x185c06c87151182 0x7c42598429084a 0x21d4000883f056a 0x1eba0f8c089115e) (w 0x3b7c04481f11292 0x215c09689ed0c86 0x232c4578875040a 0xb9c1728d3483e3))) (q (q (w 0xab408241f183e2 0x34c1b489b7151a 0x1f443c584f300fa 0x5bc0b481710f5e) (w 0x22b4000883f040a 0x2344175885710e6 0x2c740f885910c8a 0x19143fe88d10112)) (q (w 0x21d445781f10b22 0x122c24c8282820b 0x8f41c041f188e6 0x1df403981f08447) (w 0x10c44a583670446 0x212c044801d0966 0x2c7408281cd10a6 0x4140e6884b10a6))))) (q (q (q (q (w 0x93a0f8c2eb0112 0x190c44042238066 0x63c2ed422d910a 0x9d617386d8848f) (w 0xb9c2ed42a3887e 0x1ab447e89ee85e3 0x12e41b3c2970673 0x31a406c8d5d033a)) (q (w 0xb9c67b8799168a 0x114410280010006 0xe06173802e86ff 0x41415582f106fe) (w 0x4151861705ca 0x1546ae42f183e2 0x33dc3cc8d5918d2 0x1144017808f1922))) (q (q (w 0x185c1728425040a 0x296c0f880010546 0x176c178830b043e 0x7c417282f114b6) (w 0xa8e31f84b280ab 0x12e40ce80d906cd 0xb345a28d5d0f32 0xb2600082ab0592)) (q (w 0xb24178c8210969 0x31a400185b105ce 0x9d400185b1098e 0x7c408282050002) (w 0x1d1430b436780aa 0x15602a800106ce 0x1e321b3c2e50701 0x277a1bfc7930c8a)))) (q (q (q (w 0x66c1c4c24d048a 0xe2e14b8295032a 0x442386451081 0x7c402a83668723) (w 0xd0c012871880ab 0x1df4035803b072a 0xac4126808f13be 0xa5c14c82ab055a)) (q (w 0x212442880d90672 0xbc2012c19d039a 0x943cf82cd08a2 0x215407a80030b62) (w 0x6c430b4025839a 0x31a41d7802500d7 0x216400185b1098e 0x353476f80f50c8a))) (q (q (w 0x81400081f100aa 0x21e2012c105039a 0x10a02ac8850c8a 0x191445e408f8c8a) (w 0x34c07741f19162 0x357a19ccd550563 0x1bc46b88c90452 0x11c021408f811e)) (q (w 0x940b882eb008f 0x210432388448687 0xfa41d943958002 0x2fc08e80af029a) (w 0x2a34156818513be 0x65433c81c702ee 0x19dc33889b70336 0x2be03780d302ba)))))) (q (q (q (q (q (w 0x42c2128439145d 0x2bc145838b0206 0x26dc33c866f0cae 0x3b7c069806f02ba) (w 0x1e7c3e0877d17c6 0x5bc0b481710c8a 0x214c4248e91003a 0xd0c6a688511096)) (q (w 0x73c0e681770002 0x215200ec025020a 0x195c14b819d0e2a 0xad4044815d0cf2) (w 0x1df44f680f500de 0x5bc0b8802d0f3e 0x9408281cd040a 0xb436c40af803a))) (q (q (w 0x94057801d05ce 0xc3c1888d6e815f 0x1edc32187b4817f 0x3ba08ec16f0217) (w 0xbac423414d82de 0x401688450c86 0x532145c001105e 0x2bc071861701a6)) (q (w 0x734012801d0516 0x39da00ec001020a 0x2954012c90911d2 0x41626c8e46815f) (w 0xa2e42386431089 0x474234827301a6 0x1eda139c001005a 0x170c26342ad8c8a)))) (q (q (q (w 0x2f8a1a1cc691b4a 0xce4083c26d020e 0x5bc0b48171071a 0xe2e1c8860d0002) (w 0x2a625984510151 0xe9646486451185 0x2ec02489b50885 0x9040008109020e)) (q (w 0x424083c38b1d1e 0x38c01782e703fe 0x90410280010c2e 0xe2e03e839104fa) (w 0x10842e284f10c31 0x10ca1d7c43f1512 0x401783af05ce 0xe2e1c5860d04fa))) (q (q (w 0x41c5838104d1 0x1bc1bf438184fa 0x5c41d7c6ab0717 0x21430b830b01c6) (w 0x18e417380b31512 0x904000826904d6 0xece1c8860d04fa 0x34ac0b88339075d)) (q (w 0x417380850616 0x5c405443af8722 0xc0403781ff06fe 0x185c07189230d56) (w 0x2cc05d8a89136a 0x6741d983af0212 0xe4402a8381074a 0x90400e80010c1a))))) (q (q (q (q (w 0xa721c0c64104fa 0xa7608482690176 0x41c082eb05f6 0xbac14e438184fa) (w 0x7ec13e829d8002 0x355413643af8702 0xba136c00100de 0x9f41c081fb075e)) (q (w 0xc0c0fd8ec88703 0x41c13443af84fa 0xbc17381ff0212 0xe44071807d075e) (w 0x127c04486170cce 0x7410280010702 0x18a2083c27d0482 0xce4155819d0246))) (q (q (w 0x2e4c7828d5d1d56 0xb9c270830b0072 0x131c1348c6905d2 0x401680030b62) (w 0xe06083827d040a 0xfdc09c872d095d 0x2c2c1cd83870e76 0x1c7c2d5863f0b92)) (q (w 0x1af4380817d001e 0x2cc05b80bb05a6 0xbe4084826901ea 0x42ed82e70402) (w 0x41c13e8241003a 0x4145417d8702 0xd0c0578d5c8517 0x176c69a81050006)))) (q (q (q (w 0x87c18181fb1922 0x74102800102fa 0x372a057c10704fa 0xa8402b41078916) (w 0x2bc17d829c80af 0x24fc5f640af84fa 0x1ae44a886571212 0x67412582d30d76)) (q (w 0x98613087d882fb 0xa760908a851ae9 0xa2c0be8c210205 0x136c38f80af003a) (w 0x1efc36b88368543 0x20cc4238b710382 0xc096817d1076 0x164400e80010542))) (q (q (w 0x1cc141417d860a 0x70460c82f91992 0x212c42f88530efa 0xc14140817d01ea) (w 0x674037859e82fb 0xb408e828b08d2 0xa0c0be830a8507 0xce4161417d803a)) (q (w 0x2e4c6ac819d0002 0xb941738001059a 0x74141817d0616 0x5f60be82e70db2) (w 0xa0e4648643118d 0x9d46ae8cf718d1 0xa8600082e705ca 0x3572161c02d1489))))))) (q (q (q (q (q (q (w 0xb0c36b87cf05f2 0x21c446081c1113a 0x31a445588c910aa 0xb400185b1098e) (w 0x5f4150801d0002 0x2b2422f42c3840a 0x190c0be82830b0a 0x4840cb43438586)) (q (w 0x4743eb819780de 0x74321834302d2 0xb0c07a84690516 0xd0e102817d0542) (w 0x5a408e81970fb1 0x1bc38e41978516 0x176c25180ac8703 0x8b40008a450bba))) (q (q (w 0x176a0cbc0f5032e 0xd0c0cb82f505f2 0x11a414185850b52 0x8140be82a10586) (w 0xb24035417d803a 0x34d400182ff0616 0x1ae0b880010bb6 0x149a0cbc1711489)) (q (w 0x16bc1b5858509c2 0x804046809b0b56 0x5f40cb817100d6 0xbd428587ce80d7) (w 0x87c11d8d5d10aa 0x131c634801d00d6 0x81400080030b62 0x8ec6ae82e5011b)))) (q (q (q (w 0x16c42638c69064a 0x8f410280010006 0x142c3df409b80d6 0x324417282f5105e) (w 0x87c192809b033a 0x31a400e806b047a 0x400185b1098e 0x2aec29c409b840a)) (q (w 0x20cc41f83b70382 0x5f600180011076 0x34d409682e510ad 0xb9466c8eaa825b) (w 0x189410141978072 0x65c1fd88111832 0x12e401285350a0e 0x82434a8a090006))) (q (q (w 0x1e24150808c804b 0x28240be812d004a 0x31a404d82090d2a 0x400185b1098e) (w 0x9cc11d8591040a 0x74035823d043e 0x234432188ce804b 0x1ac11d86d8811b)) (q (w 0x88c30b409b804a 0xe9c25c833d0206 0x422a837319b2 0x5f62e88102825b) (w 0x2a644f783b90972 0x12cc37284250c2e 0xd7424e84b10912 0x288449b8073025a))))) (q (q (q (q (w 0x1a5c34d8a0912be 0x1c7c14189090d2a 0x87c13980af0002 0x91c145822d003a) (w 0x1ac11e84690476 0x31aa096c025011a 0x28e4249835d0232 0x55a0cbc22d08e6)) (q (w 0x80e145813101c6 0x185c101892906b9 0x264c32d8197049e 0x1cc10586950d36) (w 0x7410f82730002 0x8f4234823b048e 0x26c07a808d00d6 0x96096875f004a))) (q (q (w 0x356406980b90f31 0x1f409083811b82 0x45a2895d0322 0x3aaa035cf051832) (w 0x1ac239848b0e22 0xbdc69a8c191e0a 0x7417582fd05f6 0x2552012c02500d7)) (q (w 0x232a046c0890916 0x11a04dc8d10c8a 0x16540454047804a 0xce434c408b8a6e) (w 0x941c8801d0002 0x10e0128042825b 0x8aa0cbc2e5005d 0x22c51c83730d3e)))) (q (q (q (w 0x28244ba84730a3e 0xbc34a8a7b07f6 0xc0c0fd820b1386 0x183431f801d043e) (w 0x940b8809b00aa 0x80e32288a08117 0x22c18586a10109 0x6741d2804702e2)) (q (w 0x11e01283910c7e 0xee425b85b702f9 0x11e023812c8117 0x40e480d90559) (w 0x1144151412d8722 0x94306804702de 0x25442ce820a808f 0x40c12582d30d76))) (q (q (w 0x398c7418b45131e 0x2bc00e80011832 0xbdc17d82eb004a 0xbec17b8547008e) (w 0x2c72023c025008e 0x7fc05440af9386 0x11e03e80468153 0x72630b843f0a05)) (q (w 0x151a0ffc0891bbd 0x68a104c18f031a 0x1904136849d0452 0xdfc023801d12fe) (w 0x1ac0b7817102d2 0x24f42d94047804a 0x27ac42c87b11396 0x1edc14e885e8347)))))) (q (q (q (q (q (w 0xb9c02481a30c8a 0x2914270802f05f2 0x26c1c8860d003a 0x68e023802500d6) (w 0x9403583a30135 0x217a105c1a3043e 0x94035820b06ce 0x82c1b388588447)) (q (w 0x9403582230c8a 0x88e166823e8417 0x8e4115c2f5005d 0x11e411187b68473) (w 0x10c322823906fe 0x68c10f820b0092 0xe44306801d040a 0x76023802500d6))) (q (q (w 0x960c7818d005d 0x217a021cdc71041 0xa92023c8590c8a 0x72406c833d0782) (w 0x234125819d10ce 0x162402a810310e2 0x6cc5f885d10c7e 0x74102884b0212)) (q (w 0x5c009831b063a 0x1ae00088330632 0x1ac17382e50321 0x80c453406b8f46) (w 0x7143288d768213 0x2f940cd81350266 0x278414c82d505a6 0x5ec18a86b10cba)))) (q (q (q (w 0x2bf43a186f50dda 0x1462099c24b085a 0x4cc212813115d2 0x24ec26841358722) (w 0x4d415582950d52 0x4d609683910496 0x1b744f7808b081d 0x1ab4357824111fa)) (q (w 0x67419e8297131a 0x7d41008991074a 0xe4415580850262 0x42409a8103025a) (w 0x1304377408b803a 0x130c6e382bd089a 0x40c0458a5b005e 0x22e084801d026a))) (q (q (w 0x22c096c367008d 0x22e00081b10c2e 0x460284d31639 0x1ac58e41358112) (w 0x270a0bdc08b0112 0x92c093898b0556 0xd941758c19033a 0x20ec4ae889b1156)) (q (w 0x5ec0c7832b031a 0x22449681350206 0x1ac00e80010116 0x94245863a8117) (w 0x127453484d909ae 0x1002035c06b0116 0xb941fd851b0b4a 0x8146dd80cf148a))))) (q (q (q (q (w 0x16c401c801d0b06 0x1ac22b80038006 0xda416a4039803a 0x19dc3cf893b0242) (w 0x1bc114899905d6 0x1e543d889a50c2e 0x1e843d480ef0ee2 0x5a40b880010f3a)) (q (w 0x72035c039005a 0x34c047408b925a 0x2f8c12c408f86fe 0x18dc5b241358002) (w 0xa9c240417b8952 0x16c4262855106da 0x70c02b419b803a 0x286c081824b0336))) (q (q (w 0x185c03e8135011e 0x102202bc0011aaa 0x1bac5b284250106 0x14ec29e8635180a) (w 0x430b8d5500ae 0x7403e82eb02d2 0x23c0bd830506aa 0x5c4016806b0116)) (q (w 0x23c0bd89e90072 0x5c4016806b0116 0x45ca86410072 0x15e01c802d02e2) (w 0x914126833f17dd 0x38540a485b906ea 0x40c0f683c10922 0xccc03685e7019e)))) (q (q (q (w 0x27430f85d30a3e 0x129c012839100aa 0x5a402481090246 0xf433b89e11326) (w 0x185c0168089093a 0xe2041c001093e 0x1304735408b860a 0x62c2b882e70bf2)) (q (w 0x4d6196801d040a 0x4d40a4c287005d 0x6ec045809d0106 0xe441c5808f007a) (w 0x127c044849d0c2e 0x5c4016806b00ae 0xe600e80010072 0x741938569007d))) (q (q (w 0x33a01fc0890c1a 0x130407b856b1d12 0x1f5a02bc63f003a 0xf041848d1f16e6) (w 0x183401f805680d7 0x18a201fc089093a 0xdbc6b4897b037e 0x48c5b9845d0776)) (q (w 0x237445c87d71a02 0x16441ae828b0002 0x329439682830c1a 0x1ac081803f0506) (w 0x264c4af8a21196e 0xf423486770cf2 0x185c08e817102d2 0xa2c000849f1aaa)))))))) (q (q (q (q (q (w 0x22403e849d06ba 0x10bc103403d8072 0xfe32187b7056a 0x1a7447e89c90419) (w 0x1ae0ce86f50de2 0x12dc2e481050ba1 0x35c44f7836d0676 0xee42ba86df0e32)) (q (w 0xfc3da806b081e 0xa2c00e819d067a 0xa3201fc07d0c1a 0x127421280570ad2) (w 0x2eea041c01d0982 0x102c02b83b9065a 0x424f86170dea 0x127465580890c1a))) (q (q (w 0x1db2045c01d0c7e 0x22a047c69d0d62 0xa2c306808f0106 0x36e2041c08900fa) (w 0x1c0048b49143a 0x1304041819304f2 0x185c102803f0506 0x1274000849f1aaa)) (q (w 0x22401e801d0c7e 0xb3c52d403f8072 0x3d2041c0010bb6 0xa2c04182e508ce) (w 0xfc081803d00fa 0xe4044849d06ba 0x8f42478468807b 0x291401fc21f0c1a)))) (q (q (q (w 0x22e01c828b0216 0x28e201fc03f0515 0xf1204ec0331ada 0x6bc3278283066a) (w 0x12fc00d803b09ca 0x72c1258a470206 0x16b428382e501ea 0x21fc45c86550e1e)) (q (w 0x288414c8297056a 0x1a6433c81770cae 0xfc0ae82250442 0x11a4247806f01a6) (w 0x42c2c1808b02e2 0x814000860d0516 0x9bc01c801d0a56 0x53c43c401b85ee))) (q (q (w 0x14ac440822d0c8e 0xfe5e981028077 0x1be01e84570039 0xe540ce892d0cd5) (w 0x1bc00e803d0036 0xe42ae401b8072 0x33dc1758ed4807b 0x3722037c01d040a)) (q (w 0x7401e806f0476 0x3bf42ed403d8036 0x7400d803d0c1a 0x2e41fc401b8072) (w 0xec00d82090c1a 0x2244964039803a 0x40a045c01d007b 0xb9407a8cc50266))))) (q (q (q (w 0x109405685ab019e 0x160c00d816f040a 0x38c1ae8039003a 0x55a056c08b0516) (w 0x38c0988e651a7e 0x2d5405684b4823b 0x128c000824f0c2e 0x7401d801b02de)) (q (w 0xf0412a8616815b 0x281435e870108b6 0x291408c8cc50206 0xa2c102800105ea) (w 0x128c1ae827501ea 0x22c00e803b02de 0x176c00d80ad08e6 0x8ec67340ad8116))) (q (q (w 0x2b601c801d015a 0x72099c18d048d 0x4cc23b413586ee 0x47425b8226829f) (w 0x176c07a82f50232 0xd741e0828b04ea 0x53c03e80570206 0x128c00081350c2e)) (w 0x4cc05685690ad6 0x6c0b7801d0076 0x2bc08b0072 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,9187564038823837966383),(2,14499438098204019736582),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,107212048482320),(13,10201604143),(14,15704530991),(16,1425454),(18,138554573103233),(19,5050921699992237396808295236829378),(22,16712081569),(23,1135039059573702785),(25,133605495619799),(28,136355549028399),(29,136355214024833),(30,16980467943),(31,71335294367430789385699442),(32,16980582641),(33,9298280530967361159349),(34,614091710400100373839918563503),(35,1135039059976003642),(36,1135039057962737692),(37,19194404878),(41,16107659376),(42,138554572824705),(43,136354945048623),(45,1094495120404078731),(48,107214464753839),(49,98967590404111),(52,75263528319747411435331713),(53,849299713511516747668388175886),(54,136903694917813),(55,9335137967774819688495),(58,69521425977625283500105928),(65,9298276004823987060865),(66,1135039059909247105),(68,2072799),(70,16980336835),(71,130872123179111015797407758),(72,6494024117452704669832),(73,16040910894),(74,623994324130717185557264957612),(76,96766755192968),(77,1135039063197229162),(78,8966167083895177797826),(79,9187577560622870315190),(80,4243016879570331869206),(81,58829979476015),(84,9187478444593267343505),(87,9335174019663059681440),(90,8966135553199758074039),(92,1139536063070675089),(94,64987511238522682488291475),(95,22414909487),(96,1026940574358667420),(97,1080983769819512859),(99,157236001693722),(100,119859250954267),(102,626470506440742850864405495988),(103,1058468522609770668),(104,4722884429266077171738),(107,1080995317913796655),(110,104584702257691367991099411),(112,8781695141208057626798),(114,563016481593196636),(116,981884784526180375),(118,9335079443522672844994),(119,14429650968),(120,1121529363022151864),(122,1135043458022514746),(123,8781713157805590659276),(124,32438948700182),(125,76473745663675721003499714),(127,8892402622298129170577),(128,15503966254),(129,1982578),(130,16443138220),(131,139102919475354),(132,1135039062123487322),(133,1135043455740813336),(134,4503229787095153388458319786729618),(136,1058472919313989746),(137,1932164099392897046),(138,1017933926738837618),(143,199027308986435),(146,100065222246415),(150,138554572283962),(156,104581381672699938305441912),(157,8966176086146227085451),(161,136349106503695),(162,119857237680263),(163,9150566894760553275417),(164,1135041812379304065),(165,601709892007997357694217724042),(166,14429724696),(167,76171477220693478426747009),(168,75264413948112183550664876),(170,157233317101590),(175,129205704024239),(176,8412715203391997026449),(177,1026942773851562137),(179,8412715214939352178833),(185,71939757272713061050212525),(190,124258908258418),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873793445264703622),(196,873797843311214726),(200,13087703212),(203,1135039060043464833),(210,10847144907794660253702),(211,1288149352678916110),(212,1094498968694907027),(215,100067236438150),(216,16711868576),(217,71939757254709658328088714),(218,126456052375686),(220,16980517039),(224,1121521666239250592),(233,14905446625006609326090),(235,819740900195745819),(237,3408000),(241,120410617757850),(242,837765199746654346),(243,1053937981860438154),(244,1288131758479073302),(245,1053944579064422538),(248,138554572284005),(249,1053939631262097546),(254,8781677098768579002510),(255,1139547610224803985),(265,1058470171944280203),(277,1135039059036708993),(283,1085463728873414798),(296,9298276039463033086162),(297,75264044986217359140429969),(298,14429716633),(299,72846562281881119854297248),(304,9298244466430375247900),(305,981886985562406939),(307,819754100241834130),(308,1089973376620331187),(309,1089971177462849682),(314,16644530305),(315,16175194158),(316,8966176092743229816966),(317,819734305609277466),(321,1135043460975304806),(322,981870489264152590),(325,138555109154870),(340,132506923630797),(344,118207700983831),(347,12618608874393092939858),(348,1753174),(349,623996742093050394455605379244),(350,1121529913650462901),(351,73450914502215694894686402),(352,9187573054274463875274),(354,76473487368719694414119116),(357,12618090917005437362198),(364,2028471242300489109506482273075206),(375,5050921702107968311141783144284338),(376,9298280542512233250976),(377,36057905843616694573881031557210382358),(383,136905372786864),(390,14497112150),(399,9187564043226448298156),(401,616567590220394196610598994092),(411,1040450825363849240),(412,100065759125527),(418,108203325485551235583762519),(422,136905372786861),(423,117661167575174),(424,126457260597382),(425,2072733),(428,1010267275345448851108805279782),(429,40686628233238),(430,1135043460169998426),(440,1292596318933803034),(444,10552519512540589555759),(445,1058470169796796589),(447,1135039057157431312),(450,119860459298954),(451,8634076146023963771018),(452,19109822904843713564198842739080888326),(454,9298280497977985343516),(455,133605830647955),(456,138554572283958),(458,136355549028406),(459,1094496219915960474),(461,1094501167717859475),(462,70374851567630),(463,544997684231733304),(464,122060287484049),(466,1135039062928793702),(469,9335137998015014084826),(474,15772401710),(475,8634112154473641828406),(478,16980345048),(479,38689574294818501500985358),(481,563016481593237611),(482,1094503917571063974),(483,9187505488733838868674),(484,12470404365078758055954),(485,174242186223778157641141144502577655824390),(486,12470512453668838203410),(494,981902380739747986),(495,1139547061408899277),(496,16980467887),(498,69823509818040105039192202),(502,601709890642776143012215996550),(503,68916963067818517191663761),(505,1135041812513841332),(506,73450914551760238665105602),(509,16712007861),(513,13355960682153648021546),(514,16175054894),(515,8620910519466650026356694646865990),(520,1085496717980573866),(522,1040455772025577647),(523,3210102802479558344718),(525,999917878962053270),(527,8966176093294126874824),(531,1094495670428688586),(533,1932092624492707862),(538,101166815117457),(541,576509136654090295),(548,14899937437),(549,2072814),(551,12349464721),(553,1071982068190535841),(555,16175161566),(561,9187523509178924023992),(564,1135043455203942416),(567,1932103070188789786),(578,508932599234871313),(589,11437499272096353927190),(593,1026941124584145049),(598,125359023997081),(605,73148535482366097423524041),(609,136905507012789),(610,16242229475),(613,4722929496052166516823),(623,601709891971126388097375862978),(624,136901010129049),(634,128106460790951),(636,16711983319),(637,601709589444483044662576472214),(641,122060287795286),(646,102264245534735),(649,15503909039),(651,13282160193960348811304),(654,596759038692839543301761155248),(656,264949394910261011578374823953),(657,122060287959235),(659,136355080093896),(660,136355549880520),(662,9150638968851158327395),(672,122060220399769),(676,8670992143371883397274),(686,139104865878145),(689,601708682971479263127449272524),(703,8781695141208057888968),(716,157233854144537),(723,1288149352678916118),(724,132507124932784),(734,94909310753744476157894682),(736,10552618574138192035887),(741,8965694149300729634845),(748,73450914551760239067619503),(749,1135043457620213889),(750,623996740063656312877886963864),(754,1121528264248836313),(758,576524531696025650),(763,9335169527061367455956),(765,9298276039463032750258),(768,576520133112717354),(770,7158178969948368552070),(774,138555110064257),(775,15772344495),(778,1044962122310926407),(779,14362787926),(784,15369183352),(787,8781686107067412504746),(788,252231818252861462),(796,1089987120515678387),(798,3539072),(806,133603750527158),(808,14942159955973048975366),(809,15089733908562725388294),(811,3449143),(812,122059280818321),(813,3514655),(814,3547451),(830,130307027828941),(831,16174686254),(832,73449143448125039587704966),(835,1121529911972421813),(838,856725237389530740534217719834),(846,3547439),(856,3547447),(858,981863892194385942),(863,1711436585998639196),(864,1288129559791099958),(868,1035908187906162790),(869,931005871429744064899861381174),(872,1080944184179867760),(878,3514711),(881,3187027),(882,1026938926232256672),(884,12507189738243388162054),(887,131957033582792),(889,132507124957357),(892,463918595878346769),(893,122060556402845),(896,3514715),(899,1053922586415644778),(900,576511335945879578),(906,16175128798),(907,7969822201690503454870),(911,15705358563),(920,16040878255),(931,130304208896135),(936,133605831188693),(940,614091710584585833374241325254),(946,1094495120404332698),(947,131953609588753),(949,4722776358269995270214),(951,125356406628524),(954,86446682568592477694132326),(955,136903627743435),(978,68727060914268),(990,576510784042360857),(1005,118210788794518),(1008,819735405792378934),(1010,837749804301860922),(1015,117659825176662),(1017,981864992377716826),(1019,14899478621),(1020,64080595611984007657504902),(1026,1558304301049856059),(1028,576519582350270546),(1032,138550546104444),(1034,13208413748962376736809),(1036,100065222729782),(1037,9187505491481879658656),(1045,9187573055923462799541),(1046,4722830383870988599310),(1135,1094495120471548102),(1144,1094503917638443206),(1146,1035947773545725979),(1147,3383424),(1150,3481959),(1151,4722884455657577693222),(1155,3547423),(1157,3506304),(1158,2351232),(1165,8965991420966902775942),(1166,71939720181062681064751242),(1173,1121523864993988761),(1174,15772475614),(1175,122059280875673),(1176,963850593868234838),(1177,3481935),(1179,3514703),(1181,3416379),(1184,1134987379708313724),(1187,3440768),(1189,1139536064882999490),(1191,16980336800),(1192,3481903),(1193,107214867234971),(1194,122060556427459),(1198,16980418780),(1199,3449175),(1202,9298240006267967332527),(1210,3416445),(1215,1949911),(1217,9187573042176412975271),(1219,122060220686486),(1224,1094504467595583658),(1225,3416411),(1228,157236001693710),(1233,128654538793098),(1234,1135039057694302232),(1237,9003105606939157643476),(1239,1094503917571096746),(1248,8590114830),(1255,3449203),(1257,132507124498541),(1258,8486484158686758821927),(1262,2028404384168011861222355525255174),(1263,2170465435547780508135207559380998),(1265,11142315338119445266446),(1268,16711909591),(1269,1080966175620202523),(1271,13208332681419566800943),(1272,1071985919098314891),(1274,1071985919098216587),(1277,1139543212648267957),(1279,3481963),(1281,130853629173902),(1282,1414193508872806426),(1284,3416427),(1286,122060489121946),(1296,3449191),(1299,114852565094406983399596124),(1300,68916963067816319242567830),(1302,1026940026482163906),(1303,1121521666105114818),(1308,1026942225773822146),(1313,12349341745),(1314,12148146336),(1317,100067236438159),(1319,7708172398800220013494626989596701),(1324,2028466291749516060052333485178886),(1325,12349448352),(1328,8966117539351138853014),(1329,133605831123122),(1330,8966135555399117086874),(1331,999917328870744214),(1334,999919527894032538),(1335,98416760938634),(1340,9187505491481208291485),(1341,14899970193),(1342,563016481593032760),(1344,16175055023),(1345,1099011915513651410),(1346,157783878352922),(1347,391845605993062425),(1352,138554908754132),(1358,1094502817254269082),(1359,8633918497494601515146),(1360,1026940025743884441),(1364,157234122432534),(1366,8590319642),(1370,8590147606),(1371,576491542320398358),(1372,1121529913046376658),(1375,70374851567638),(1378,1288079527045980215),(1379,999917878962176135),(1381,576517383058546710),(1388,3473536),(1393,1094477525197996179),(1395,114852675792885822756905011),(1398,614090803816416130059610947782),(1403,14899937425),(1406,12618090910408166268950),(1409,396364600662237198),(1413,9298276039463033012434),(1415,1949915),(1420,14942272563556993163270),(1421,70372704010266),(1425,8892375605650314936494),(1429,102816485294234),(1432,1085496717980950733),(1433,19193315345),(1436,563008783400542222),(1439,2028456387322249135360833805762570),(1440,282270278373146871828672757766),(1441,40686628061198),(1442,100067639132214),(1444,8670987650769452613770),(1445,1558314197728321565),(1447,788217905452007560),(1448,122060555919505),(1451,4722911482202137485337),(1457,133605831155925),(1459,1540347076943732758),(1462,136903896260813),(1463,76171292834334579537576138),(1464,12215099446),(1469,8596975459854200217740),(1474,8590147601),(1476,128655344099466),(1477,14765719767),(1478,601707171482019217629267410998),(1481,12550848566),(1482,131953610326070),(1483,157236269916174),(1486,132506990272685),(1490,873796744135131270),(1491,8966135548799832473746),(1493,68727597850716),(1497,8929066404873044705419),(1500,132507124957329),(1501,623996742166823858302160109778),(1502,1094498968963571890),(1503,1094504467595583690),(1507,73450582456316567458594962),(1508,15973703895),(1510,1071983720075436198),(1512,138555110105300),(1514,8929066404872709161106),(1517,71939609680754869359984774),(1523,15369437304),(1526,11437499272096421175334),(1528,1085496715900305582),(1530,1071983720074961031),(1539,1071985919098724522),(1543,8590319638),(1544,4722830383871055749134),(1548,102266662387770),(1549,6715407572583371096198),(1551,8781677098768646135980),(1553,1085464278964977830),(1561,9003105614084372316335),(1562,1085498367650685073),(1568,8670987648018593210506),(1572,16175194339),(1580,15369109617),(1582,67103352950441142543122578),(1584,1085496717980590253),(1589,1558304301117038618),(1593,8043744303020015943879),(1594,56221839824645732097507474),(1597,9150422813659485626426),(1605,15772401839),(1607,15503966383),(1608,1085467577835462710),(1609,837769596718465051),(1610,14698152093),(1612,8412710713540292042946),(1613,13208386729564038815782),(1618,13208337187767973240879),(1621,130857656164570),(1627,188030850195478),(1628,9150666055327894225062),(1646,15503941807),(1647,819740354534367366),(1650,1071982068190544047),(1655,9298276038910189863029),(1661,125356406571175),(1665,9150404784419448447030),(1670,1099011914909573335),(1671,1094495120471548039),(1674,1932092074401251350),(1675,8670969634171383144587),(1679,103367622207080622914215958),(1680,1058470170803429546),(1686,11437499272096421175318),(1689,70373710807054),(1690,128654941454442),(1691,125356406571179),(1700,1085466478055383212),(1701,117657945169943),(1702,8633913996085943459883),(1706,117659959230487),(1708,98967590404112),(1710,126455918198886),(1717,8966144560948835467414),(1719,183623408468015),(1720,1504258906229653551),(1722,1288061932712206361),(1725,19193520150),(1728,16711983320),(1742,8966117539901095764115),(1743,4612203994514123972650),(1747,16712106137),(1749,576519582752784426),(1752,72846562317888475188551850),(1755,1794205),(1756,8966135553199758000274),(1760,265735469504053262),(1763,136905506881717),(1765,120960977617050),(1767,576523978181894170),(1773,9335174031210683621558),(1774,70370489188366),(1789,122060555886737),(1791,157236001693713),(1792,157236001693743),(1797,9187573052623585460403),(1799,128102769434758),(1801,12765709912188457246749),(1805,1085496717980688557),(1808,8412697185146740506780),(1823,981902378725490711),(1830,166029410197518),(1831,4496506894),(1837,136903694680245),(1848,614091710584585833374241366214),(1850,125356406612139),(1851,108203104088588605979025455),(1852,157234122432526),(1859,8966144560399012757676),(1860,16309305525),(1872,837755302261776400),(1877,119858848432218),(1879,1117012566838542363),(1880,1094503917571096749),(1922,98967590502428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc0a782f700dd 0x5bc49785270552 0x15c00e85830076 0x12d201dc01b0072) (w 0x109425b810304a2 0x10344f783b90782 0x4c40358719082e 0x67407a807d011e)) (q (w 0x9d41ae833d01c6 0x127430b828b0506 0x15c01d849f0112 0x7400080390b06) (w 0x369a00ec01b02de 0x296c04480030292 0x6c0b7801d059a 0x74228816f0966))) (q (q (w 0x4841b840038036 0xc0dc80208037 0xe61588d4a803b 0xee00183e10041) (w 0x2ba00dc01b1ae9 0xc0c030855d0112 0xc0108235060e 0x904619405785ee)) (q (w 0x197450282d50206 0x3aac0938c6b0e06 0x3c1423986370916 0xec69a819105fa) (w 0xbec17b80030042 0x7fc04082148077 0x34dc67d80110016 0xc010803b12ba)))) (q (q (q (w 0xbdc17d819100ae 0x35242ae403b8896 0xbdc17d80030042 0x206201dc0570076) (w 0x74420839503fe 0x401d883b1066 0xbec17b82eb1832 0xee2fd8102803b)) (q (w 0x183411a8a450105 0x15e0018021003a 0x18600e82010bb5 0x982035ccdd0271) (w 0x370416981210496 0x19dc49d81690c1a 0x5c4234807102ba 0x15c00e828b0072))) (q (q (w 0x40c4d7806a80df 0xa5c02c824b056a 0x6ac0c980810532 0x70c3138c230432) (w 0x417280f500de 0x843068587046a 0x264c0b4810b0006 0x57433c86570cee)) (q (w 0xe40b8846900e2 0x18402b801d0516 0x18342c382350b56 0x15e00e80030042) (w 0x29142ed80611739 0x183411a805702de 0x15e0018021003a 0x8d42c380011b61))))) (q (q (q (q (w 0x15c17f80030042 0x1660018021046a 0x6840e88e4f13b9 0x19c1d2809b0332) (w 0x90c124858d0b16 0xb5c16a8217042a 0x18a449d819302ea 0x11c6ba81210cee)) (q (w 0x7b417c82e70092 0xaac04289a50072 0xc010830b09c2 0x1640f8839100ae) (w 0x2ef430b4061803a 0xee440286f90212 0xb5408182410ba2 0xe34000812106e2))) (q (q (w 0x1cc41d2805702d2 0x264c49d858b0136 0xc0108b330cee 0x5c41bf83910072) (w 0x7402c806102de 0x189c00e8059025a 0x1ae00180210002 0x8044c885210135)) (q (w 0x5a41c681f11306 0x4240bc817106fe 0x40c4bf861719ba 0x9422980470496) (w 0x195c14b82ab0532 0x864033815d0cf2 0xe440b780390326 0x15c00e805900c2)))) (q (q (q (w 0x1ac2c682170002 0xbba037c0030042 0x13bc037842516ce 0x185c120895f09ea) (w 0x11c125810312fe 0x195c14c802508a6 0x864033815d0cf2 0xe440b780390326)) (q (w 0x1ac2c68057042e 0x16403080030042 0x1902037c001003a 0xaac037861f094e) (w 0x57433c8657052e 0x85c10c819300ce 0x5bc01c806b0b1a 0x15c001802100c2))) (q (q (w 0x18600e80590722 0x15a035c0a1008d 0x74117802f07f6 0xc010806100b2) (w 0xb94035804880df 0x8bc017839105ea 0x3554001802100c2 0x7402c8451087e)) (q (w 0xc8a035c00100ae 0x111c035810319ba 0x1641178025087e 0x1840018021003a) (w 0x15c0c9806f09de 0x18740368a9080d7 0xbc042806b1b8e 0x18402c801d045e)))))) (q (q (q (q (q (w 0x1ae02b80030042 0x16400e822f032d 0x1b6001802100c2 0x16400e822f0455) (w 0x1be001802100c2 0x87403383711cf1 0x4841c8858d00d6 0x1b4023806f0092)) (q (w 0x8400e80590206 0x5dc290406d8006 0x26c3438047150e 0xcd420583c50772) (w 0x185c33c8b0312be 0x10fc5cb89a50072 0x371c0848da7084a 0x19c0368cdd0bd2))) (q (q (w 0x42c6806b043a 0xbc0f8839100ae 0xdfc0378049045e 0xc01080610466) (w 0x371a035c01d00b2 0xbc02b84c30bca 0x18402c801d045e 0x1b603580030042)) (q (w 0x1bbc11783fb005d 0x18402b801d089a 0x16403580030042 0xbc18382f0805f) (w 0x184117808500da 0x74001802100b2 0x396c73a402f80ae 0x21401280570616)))) (q (q (q (w 0x16600e802f03ea 0x371c023801b0205 0x741c8805705ca 0xc044f480688037) (w 0x5a41c689a50036 0x15c000805902de 0xc010802f03ea 0x2740784059803a)) (q (w 0x6c18080690c3e 0x5a41c684a5134a 0xc010800102de 0x214012805500ae) (w 0x16400e802f03ea 0xc2c0218e748037 0x7d404280590036 0x74012802f00ae))) (q (q (w 0xc2c0fa81508037 0x8d42d4802f00ae 0xb400180210b0e 0x6e00d802d80ae) (w 0x10e0248a87008d 0x84185816900d2 0x185c01781c30006 0x6c22889a50002)) (q (w 0x212023c01d00ae 0x10a023c04703ea 0xbc0e182f505ca 0x11444d280010c2e) (w 0x34dc00e80570036 0xb421f80468087 0x6c0178057003a 0x8bc021802e805b))))) (q (q (q (q (w 0x15c00d843f004a 0xc010802d046a 0x6e4868003803a 0x12741c3401d818e) (w 0xb65718102804b 0x2702017c39b0205 0x1d5457340438006 0xc47b8b1b0e12)) (q (w 0x20ac18f404788fa 0xc5564049869a 0x3dc2d28c1a80ab 0xcb40f089f515da) (w 0x9744d581890652 0x18fc655804504fe 0x127c13c84f50982 0x32ac7388094808b))) (q (q (w 0x3a1a02bc4c10c7e 0x130424f8e891c36 0x18611984e080b3 0x204475584cb1a69) (w 0xc044849d019e 0x134c26c89aa80d3 0x372035c49f093a 0x17bc541406d8256)) (q (w 0x2644081406f9776 0x20e26082bc8103 0x40a042c3d50205 0x974081408b84b6) (w 0x2562e48102811f 0x40a04dc5cd0205 0x246c081409d8982 0x2b62d8826a8143)))) (q (q (q (w 0x182a057c0030c11 0xf3c08140dd8006 0x3d61e8810281e3 0x40a084c3db0205) (w 0xc315410b87b2 0x476001862c8233 0x40a093c5b104d1 0x994081412b8bce)) (q (w 0x4ce3b28102825b 0x40a09ac5b10989 0x2c2c081413994ca 0x53e0018ab68293) (w 0x40a0a8c0030875 0x16c42fb41579776 0x5e6478810282ef 0x23da0bdc0030ed5))) (q (q (w 0xc31e41978006 0x66e00189468333 0x242a0d0c00303b5 0xc56c41a38006) (w 0x6ee00188088373 0x40a0dfc7510205 0xc55a41c594c6 0x72e0018a4e8393)) (q (w 0x12ea0e8cbbf0205 0x237c08141db8b62 0x7b64d5810283c3 0x40a0f8c7590205) (w 0x2f1c08141f596c6 0x27e04f81028403 0x2eca101cb6f0205 0x2e3408142058b62))))))) (q (q (q (q (q (q (w 0x82600188fe840f 0x40a105cc330205 0x343c0814217883e 0x88668681028433) (w 0x40a111c5b119dd 0x16c0814225974e 0x89e0018b1a80b7 0x40a115ca9d0205)) (q (w 0xc699422d9ad6 0x8ee6dc81028473 0x40a11fcddb0205 0x36740814243935e) (w 0x9260018b84848f 0x303a126c0031821 0x3ac4081424f8006 0x9660018dce84a3))) (q (q (w 0x40a12dc0030509 0xc317425d89be 0x9960018abe84c3 0x40a134c38f0205) (w 0xc41640338066 0x9b6213810284d7 0x40a137c5630205 0xc2e542738c9a)) (q (w 0xc35a42758206 0xa0e705810284f3 0xb12142c5b107bd 0x3a1c08142878b62) (w 0xa362d883f28517 0x34214ac5d90205 0xc3de40d18006 0xa860018aca853b)))) (q (q (q (w 0x36aa151c0030995 0xc30042a58006 0xaa60018ddc854f 0x2f52156c6810205) (w 0x13ec08142b18b62 0xb1600185ec8587 0x40a164cab90205 0xc13d414b8296)) (q (w 0xafe15f810284f7 0x40a16ac3970205 0xc5ab42bd857a 0xbbe001839c85af) (w 0x40a09dc13b0205 0xb0408141a98352 0xbc61fa81028583 0x40a17bc0030795))) (q (q (w 0xc1df4027804e 0xbfe1f6810285f7 0x18e2181ca610205 0x2d408143058b62) (w 0xe00182f2816b 0x40a07dc0fb0205 0x11408140498092 0x15e02b8102808b)) (q (w 0x40a02cc0590205 0x1bc081406b80d6 0x20e041810280df 0x68a081c3ef1bf5) (w 0x11bc0d141138226 0x174c08e42f388fa 0xc260b78038860f 0x3b6419883b01d9))))) (q (q (q (q (w 0x21140768bab108d 0x127c2588473087e 0x20bc0d1865b0d82 0xa143b340ed9726) (w 0x114455080b90ef6 0xa166aa88331076 0xa1218fc4511aa9 0x2aa4417428581da)) (q (w 0x1efc0d1865b05d6 0x46c0e44285850a 0x122420583b91b96 0x20dc41d8833145e) (w 0x10940d186dd15fa 0x3b418f80ed0c2e 0x11f42518836863f 0x5bc419883b0d7e))) (q (q (w 0x1d543df8d550647 0xc7c42280ed032e 0x1e72192c285108e 0xc7c4228d030006) (w 0x68c36e832515fa 0x185c2128285108e 0xc7c422832301da 0xa1442381970eaa)) (q (w 0x164c42040038f7e 0xbd408c830b1922 0x1d243aa80af02d2 0x175453e81970556) (w 0x1dea076c003084a 0x20dc24e82531666 0x68c32d86dd15fa 0x113422886171aaa)))) (q (q (q (w 0x20ec0768845087e 0x3b600184251066 0xc0768353108d 0x3b64af819a8007) (w 0x9d4417425395fa 0x355412742758f7e 0xc7e4b280e0850b 0x932191c8fd0371)) (q (w 0x754313407380e6 0x48c02a43258b0e 0x9a4059822c8677 0x28b2059c201022a) (w 0x214536883b1066 0x43440d4201893e 0x804245814908c6 0x8ac09c846d14da))) (q (q (w 0x4b4042849f1066 0x20ec38f80b3022a 0x28b416e8a6c821b 0x4e608a8085093e) (w 0x9bc3f08d170219 0x8b453683c70432 0x4b4042849f1066 0x43641d80b3022a)) (q (w 0x50410381390431 0x20ec0598833025b 0x43424581488273 0x43609c8085037e) (w 0x2cc086812d08d9 0x21424f883b1066 0xd2c12e871e8167 0x20ec41984230692)))))) (q (q (q (q (q (w 0x4360598085093e 0x46c08680cb0391 0x43624f808508da 0x19c03e891d1025) (w 0xd441618b4309ee 0xd841fb833306fa 0x108c181809b066a 0x1f8412380b1016e)) (q (w 0xdb408d805d021a 0x20ec419826d08da 0x1760598085093e 0x174419883b1931) (w 0x9842458846816f 0x2aa42aa867712ea 0x16c41787bf0a9e 0x2c43f08d170276))) (q (q (w 0x86402e847308ca 0x127c05b83030196 0x25d408e405b810a 0xbfc4178aa90cee) (w 0x1efc423835b1026 0x26c2e98b710916 0x4cc1b68383174a 0x11cc042883300b6)) (q (w 0x78419a821900ba 0x127c05b83030196 0x1c7c1a38a3880b7 0x20ec05b81e10166) (w 0x16e02d883300ba 0x2c462e81031031 0x210438f854505aa 0xc0c02d8c4909ee)))) (q (q (q (w 0x2cc02e80b703c2 0x20ec419849f010a 0x20ec41984ac80b7 0x49a02ec05b1aaa) (w 0x13542bf40b384fa 0xad453e40b78656 0x4762128252821b 0x2572093cd150345)) (q (w 0x1624070412d8916 0x222a099c4d509a6 0x8a403941398442 0x13e406c87ee80e7) (w 0x63c15582cf052e 0x1eac000883b031a 0x329464d81388277 0x20ec0ce84d909a6))) (q (q (w 0x185420641e18002 0x1fbc21280d90326 0x13e46c087ab0276 0x63c45d8be70c42) (w 0x20ec26a818d09a6 0x1fdc072413b8002 0x13e411081711176 0x1cc44585971ab2)) (q (w 0x160c1b688b31ae2 0x134c24e854d0aa2 0x6e449984d709b2 0x357413581c3049a) (w 0x63c0c6807d0266 0x396000883b0042 0xbdc06587db0071 0x21a43fa83350682))))) (q (q (q (q (w 0x14ac010807d1076 0x63400081331aba 0x357419e888b031e 0x63c0c680010266) (w 0x166c2d788b28403 0x288426b84d509ce 0x93410f819d0336 0x4010807d1076)) (q (w 0x4b40728810840f 0x357410382011136 0x40c6818f0266 0x88c1c485ba81cb) (w 0x784110851109ba 0x63426c84d3031e 0x288441d88690992 0xd04000819b139e))) (q (q (w 0x1f32099c4f91176 0x4cc44d8b4b05d2 0x222c42982eb1022 0xbec135820713c6) (w 0x63403e883b033a 0x264c0cc869d031e 0x22bc00080210342 0x2646ac413381ca)) (q (w 0xa4106821f0452 0x1f40c981af1496 0x66434e818f031a 0x22ac59188b30042) (w 0x426984d50266 0x289c0a881388053 0x12cc4088473084a 0x226c0b8812d0962)))) (q (q (q (w 0x35bc1d883731ab2 0x18fc0148501066a 0x2c8c070813b1166 0x39445781331156) (w 0x1d54358895f1266 0x65c0cc819b0372 0x20ec26a84d909a6 0x4010818f031a)) (q (w 0x26624f8c8f0053 0xac62c8b4f0051 0x26419583510062 0x1fc0488c1a8063) (w 0x39c075810f0ff2 0x113c11982cf0fb6 0xcbc195803118b2 0xa4000886d0662))) (q (q (w 0xa2018c18f09f2 0xe4021407f9502 0x441d803102de 0xc624f807f1166) (w 0x24624f8c8b0051 0xcac0968c8f00e9 0x204203ac49f0052 0x12bc23980750f4a)) (q (w 0x22cc0c6818f0882 0x244457849f00fe 0xb3c227806280eb 0x40c6818f00ea) (w 0x1d601884f90052 0xc403a817100c5 0x2da018c18d031e 0xc401484d30b1a)))))))) (q (q (q (q (q (q (q (w 0x12cc21281508053 0x22cc1d88d5902e2 0x357419e883b00fe 0x63c0c687ef0052) (w 0x1aa014c0310002 0xc43f7833100d2 0xa6014818f031a 0xc64a9848d12a9)) (q (w 0x2b2035c0ed0815 0xac454f81e70316 0x1fe4f581c880eb 0xcca048c02902cd) (w 0xa44a540998052 0x2de0148aec815b 0x52072c02902ad 0xa400840158052))) (q (q (w 0x2e014800a8023 0x7c2073c029078d 0xa43b740eb8052 0x43e0148c1e81db) (w 0x28a2096c02919c9 0xa411641338052 0x4ee0148a788273 0x38820a8c02902c1)) (q (w 0xa469b41578052 0x59e014825c82c3 0x28e20c5c02904dd 0xa40fe418d8052) (w 0x6be014828a831f 0xa520b1c02902c5 0xa406041e18052 0x7c601486e48183)))) (q (q (q (w 0x33ea05cc0290171 0xa423141fd8052 0x33601480cc8403 0x9a103c02905e1) (w 0xa425140278052 0x70601481c08443 0x7fa07dc02901f5 0xa408141ff8052)) (q (w 0x16601480588207 0x122037c02900dd 0xa464c40498052 0x88e522810e8053) (w 0xf9c05586e90799 0x1ec19e82a1024e 0x2ae02181c9009a 0x8a643080e3196d))) (q (q (w 0x2fe0d18937017d 0x2fc40b82350259 0x734152412d8b0a 0x212418a83110042) (w 0x28244e9811e839b 0x8d42c2852b0342 0x88a096c12d039a 0x5ec43241a185f2)) (q (w 0xc3c24f849d10c2 0x21ca0bdc3130622 0x4b60bd812d08ae 0x1c42838c350efd) (w 0x24cc47e83a709c6 0xc3c0718cb70de2 0x21bc43083150622 0x160c4bf8583025a))))) (q (q (q (q (w 0x67419184e882f7 0xc3c0bd81cd902e 0x5ee096886f062a 0x66c0dc8a21080d) (w 0x21bc18a8311061e 0x161c0bd8873025a 0xc3c096886f039a 0x2fc40b412d862a)) (q (w 0x47c3078228817f 0x28844ff84e30b26 0xc3c0cd81b912be 0x21dc43780bf062a) (w 0x144c114411f825a 0x68c36e80bf023e 0x2fc0008830817f 0x47e2c48bda817f))) (q (q (w 0x4b613f82670209 0x3ac1c280590365 0x4b40f68329065a 0x1624320849f0476) (w 0x4440d581ad013a 0x8ea075c0070012 0x4ac04c8777025a 0x3ac04f851f0582)) (q (w 0x240bc809d0b12 0x3ae08881ad001a 0x162404e8c8f17b5 0x4b624f812b81d6) (w 0x89411d82830089 0x15a022c273013a 0x23c04181c50a3a 0x52c5a480cf0422)))) (q (q (q (w 0x7841398045001e 0x2f6c096812b0112 0x4440bc809d0b12 0x392022c00101d6) (w 0xa6c08282010ade 0x301c04c8bcd0102 0x12aa02bc09d0b12 0xc7a041c0890c66)) (q (w 0x89404180e50092 0x3c11d83dd00ae 0xd8c1a3838503da 0x81c12180810132) (w 0xc5c04e8589180e 0x41414049808a 0x27402481c50592 0x20e294821680af))) (q (q (w 0x3c41c28007069d 0x1142c48c070486 0x23e04e80490652 0x10443a38b8b069d) (w 0x162460382070102 0x6fc1948045062e 0x23c037809d0092 0xc7c112406f80ae)) (q (w 0x107465c8529053e 0x81c0378083093e 0x11418b8589180e 0x27402481c50652) (w 0xe1202bc08f00ae 0x301c1218057001e 0x6fc1de809d0b12 0x162460382070092)))))) (q (q (q (q (q (w 0x1260228317013a 0x85a02bc41318e5 0x25407289e90c22 0xf4022809d00ae) (w 0xd43098c7480af 0xb9c0be8009006e 0x7b4639834f042e 0x27415e89e9035e)) (q (w 0x42c0c44035808a 0xf94639803b0696 0xfc193803501ca 0xc5c04e858901ee) (w 0x74402f803d008a 0xcb407b403f8092 0xfe04e8589007e 0x169402c821b0365))) (q (q (w 0x85c0038bf5006e 0x1624255849f069e 0xcb41018329008a 0x12401f8543007a) (w 0x16604e81f5037e 0xd40728b8b18e5 0xc5c04c839900ae 0x16401f803d008a)) (q (w 0x2d400781e4806b 0x84408280e10476 0xd1c10185ad03da 0x16241938bcd06c6) (w 0x150c01e8045013a 0x164024803f03f2 0x127c0484035806a 0xfe5428158807b)))) (q (q (q (w 0x322a022c24f0041 0xd5c0574049893a 0x27ea02bc50f09c6 0x5ac03040598756) (w 0x16602c80cc80bf 0x962030c0bf167d 0x210409f88590236 0x2c4017406f8002)) (q (w 0xbc00e8890805f 0x1bc00088410236 0x1be24e8102805f 0x196c73c807d0201) (w 0x1f4c09f88590346 0x2102017c02f026e 0x22440e480e30002 0xbe08d802f0942))) (q (q (w 0xcd41ad80490041 0x32c0148419070e 0xdb400780170272 0x424017846d08e2) (w 0x25d4183809a8093 0x2aa407c86770482 0x41c3e988d701c6 0xbc2368473091a)) (q (w 0x12444888590212 0x5f2024c0011082 0x5c00480a10a92 0xbc08484710092) (w 0x323c54f4083801e 0x284041817d0e3e 0x42402480170012 0x12624e800f005e))))) (q (q (q (q (w 0x11b2041c0010166 0x5c5d28a6d0266 0xbc24e8009001e 0x196c700408f8176) (w 0x210401080918346 0xe1c645889104be 0x127401780bb001e 0x1fa007c08f0106)) (q (w 0x442080e31b6e 0x8203fc89100a6 0xaac0b285c1086a 0x2ccc0a787d30f1a) (w 0x196c3d880d31aea 0x20e420824b0346 0x2f406289eb044d 0x4420824b0106))) (q (q (w 0x1240298859005e 0x3e03f83d7001e 0x1942017c0bf13bd 0x2fc3294049817e) (w 0x1605f800480a7 0x2d0203fc0bf1631 0x2fc0554083817e 0x127c0a68540811f)) (q (w 0x1284181409581fa 0x26e00086c08133 0x1772055c58b02e5 0x68418040af8002) (w 0x11b2058c233148a 0x46c02a40b3810a 0x68c2da842a816b 0xad406c82d7029e)))) (q (q (q (w 0x2f613288a48177 0x5fa05fc1df023d 0x4c43f940c584e6 0x38c15c89870942) (w 0x66c32b82990196 0x1f9412581c301a2 0x5fc18b85050326 0x6ca066c1830b1a)) (q (w 0x334067c1eb0b12 0x3360bf83190306 0x3344198415019d 0x5fc18c83170306) (w 0x7ac12881e4819b 0x60c06680c5082a 0x3160bf8319062e 0x312066c0550041))) (q (q (w 0x7540fe40cf85da 0x34618b8bdb0a0a 0x2fc068858d1345 0x40bf83170306) (w 0x5f2067c0cf018a 0x22e18d80d10116 0x148c068c44101e5 0x366498849f130e)) (q (w 0xc5c05f87070546 0x2c3c3f980cf1282 0x5fc06280010116 0x5b404b408b8306) (w 0x21c0aa87810672 0x68c08d865b0762 0x1d601087e100ea 0xb841c382a70fe5))))))) (q (q (q (q (q (q (w 0x7dc2ab807502fa 0x1c1c0f381f30da2 0x18fc2c4858d0b0a 0x406789410116) (w 0xc6c0c181c3018a 0x38c498407582fe 0x67414c80cb130e 0x21e0cd86570c7e)) (q (w 0x60c18d82db02f9 0x1f4135408b82fe 0x8403a86c90386 0x2fe0008832812f) (w 0x219a04bc17f012e 0xa944428373011a 0x1c1c36884b91b3e 0x22c04b815f0b0e))) (q (q (w 0x1d4364817f0386 0x22c2c58b888117 0x33e0008272818b 0x43f0824b010d) (w 0x1f940628021019e 0x1d4364817f0116 0x56c08d8a0c810f 0x8cc0da821a8117)) (q (w 0x1c43c080670002 0x5fc03a8087012e 0x12740188a0c810f 0x196c24e808a8063) (w 0x22e0bf80870346 0x362062c33d0471 0xdcc20180c5055a 0x21c0e1815f0e0e)))) (q (q (q (w 0x22c0dc89ff0fe6 0x1d4364817f012e 0x1d417787e480eb 0x1d6043808b0fe6) (w 0x217a043c0d3049d 0xe7a045c85d021a 0x2a40574097856a 0xa04119849f0602)) (q (w 0x29ea054c03d089e 0xac70740cf893e 0xae24f81170842 0x93206cc2150041) (w 0xca40c540e19486 0xa92013c0e7004e 0x82028c04f00a2 0x35405e40e583aa))) (q (q (w 0x75c0e440bd885e 0x2aa06acb71106e 0x1df2055c001045e 0x38c24d40e79666) (w 0x20f46ff878881d7 0x3de118832481e3 0xde403e899916e1 0x211c562885e81f3)) (q (w 0x127407c40fd914e 0x1efa07cc49f0c2e 0x40e5b888371c26 0x1a32082cb710f7d) (w 0x6c07c410b818e 0xbd417c818e81f3 0x38c4cc85a700ce 0x196c38080fd0206))))) (q (q (q (q (w 0x430b863f0346 0x40e24e8089093e 0x408180f90041 0x185c173806881f3) (w 0x3e4172849f0002 0xbd417c81ae80d3 0x17207cc069093e 0x9d471f405d81c6)) (q (w 0x1a406485a7018e 0xae40d1865b01fa 0x12740448001093e 0x302034c49d01f2) (w 0x1a424e82e905ce 0x2260978a5880d3 0x322a060c0690e29 0x1a454040f980d2))) (q (q (w 0x40e01e82b881fb 0x24b207ec0fd0041 0x40c0f4410d80d2 0x2e43cf80391a3e) (w 0x1a464741039096 0x2062aa80808223 0x190208bc0550769 0x3e4010411f80d2)) (q (w 0x4ae20a802081f3 0xae2088c1110041 0x1a4255412d8272 0x1224014818a8267) (w 0x49473c4137890e 0x1662c180588273 0x2d420a5c0391a59 0x110415c414d80d2)))) (q (q (q (w 0x596034845682ab 0x4b606580e30259 0x101208bc069022d 0x299c0b3416d849e) (w 0x29620b9c069010a 0x3ca0bcc3ad0752 0x5c4c38523088a 0x51a079c069001a)) (q (w 0x110419b814b053a 0x169a0a3c19b0cae 0x52e25786fb0612 0xffc0ed8503015a) (w 0x40c3be40ad80d2 0xe442e884f1666 0x196c0568441028e 0x12ca056c1a30dba))) (q (q (w 0x169a081c0690612 0x5ee03481030892 0x11040a3808b066d 0x68c32d817b084a) (w 0xaac227408b815a 0x66c32b82791a5a 0x1df408e83a0815b 0x8459980ad109e)) (q (w 0xae40718d7b0b4e 0x1a40d1865b0116 0x47657b81248117 0x22c5b88003034e) (w 0x1a400081a30cb6 0x51e034814a8117 0xa7413c88670079 0xcdc2cc81008297)))))) (q (q (q (q (q (w 0x68c32d81470882 0x5fe034808b0066 0x2c605882790ef9 0x68c32d8d7b0201) (w 0x62615c80e30307 0x4020bfc06902fe 0x20dc417883f0146 0x22c01a817f0147)) (q (w 0x632045c0690002 0xe43ed84af068e 0xffc28180cb0612 0x1a40c1410180d2) (w 0x22c080c10102ff 0x110401c817e8307 0x93c0d2417f8306 0x7c0db80050d16))) (q (q (w 0x13409480eb02ea 0x66c02181c90cae 0x16071824b029e 0x1bc3cf8c7b0175) (w 0x38c02180710efa 0xae4002885d1096 0x1604584db02fe 0x1efc32d811d1cf1)) (q (w 0x2dc4001882f0346 0x160348001000a 0x21409b80b51b95 0x1466e80210062) (w 0x1a457b40058116 0x2ee0b78220803f 0x8400280910571 0x152002c08b19ba)))) (q (q (q (w 0x20bc5b887bf0242 0x22c66e8021000a 0x10fc0bd40058002 0x2b4425813a8117) (w 0x169c6bd81690042 0x196c04582b901c6 0x3ae03480050346 0x4940e581ff108d)) (q (w 0x96c3aa87010cba 0x20cc0cb81a30332 0x45b887bf106e 0x1400080eb105e) (w 0x163450180b081d7 0xbf40b480211666 0x26642d38d7b00ce 0x196c04582b901c6))) (q (q (w 0xd405180050346 0xd6034800101d6 0x9e0428b6d004d 0x174c0e180810231) (w 0x27402e809f007e 0x25d449d81210b7a 0x1efc03e8e790cee 0x3554242403f905e)) (q (w 0x11443bd88411a9a 0x3ec0ff8041047e 0x2445b8803f108e 0xc401080270572) (w 0xd4002800119ba 0x1421f8100804f 0x160348189006a 0x7c09082490ef5))))) (q (q (q (q (w 0x2dc4001882f0f7e 0x160008027000a 0xc741908317016d 0x40c2208038804f) (w 0x29ec226818c806b 0x24aa01fc069003e 0xb3402f84450056 0xaac0b580e08057)) (q (w 0x2fb43c2815301d2 0x30c4ea80730532 0x84000813111ea 0x92c002819b0cae) (w 0x1e240968b328083 0x20a02fc11b11ea 0x1e414c829704e2 0x74a026c04d033a))) (q (q (w 0x93402781ef0092 0x36c06f815304d6 0x1560108055009f 0x1ac40ac804d02b9) (w 0x150415c404d920e 0x1e607180390612 0x2ac60c82c70e2d 0x110418480cb000a)) (q (w 0x20bc01c80e30572 0x1f8c29580550002 0x4417800510aa 0x2ac140810e80ab) (w 0x1df42c5844f0466 0x1541278b330042 0x20600281a30cb6 0x25a03cc06900f1)))) (q (q (q (w 0x23d475787a7017a 0x20e0e482650186 0x4e2045c2550571 0xc5b887bf003e) (w 0x196c040800100f2 0x5cc15c40918346 0x176065803100ba 0x196c0198441028d)) (q (w 0x38c01c81a30572 0x27613181168067 0x4048805d0066 0x70c1694091800a) (w 0x92c14c8193043a 0x66432e819b0cae 0x41404fc04300ce 0x72401081210b16))) (q (q (w 0x23a051c001049e 0x325402f80ab8f72 0x196c22a816f00de 0x17e00281c90346) (w 0x17c6db80ab0ee9 0x4842c58bc90572 0x68c0e480210cb6 0xc422a8005049e)) (q (w 0x48408b405f8146 0x402f8b710f7e 0x98c056804080bf 0x24402f80010392) (w 0x23c15c40418102 0x23d443387f1007a 0x72413282790192 0x17c020808f800a))))))))) (q (q (q (q (q (q (q (w 0x172020c0810122 0x2ee202ec0050002 0x1df4032817116f6 0x8d463082131b6e) (w 0x21c021802100e2 0x160c417879f0072 0x2cc400080310176 0x1960208005026a)) (q (w 0xe40f8801b0135 0x17c05d80011aaa 0x1409a8b3100ca 0x10200dc0410062) (w 0x1a400d805d02da 0x1df405482b88037 0x2ccc165816902c6 0x196c36e80210b4e))) (q (q (w 0x213c0d18055049e 0x1409a805910aa 0xc603480410036 0x254077814b0225) (w 0x156018801b006a 0xae4071809f0089 0xc4020858300aa 0x1efc0238846808b)) (q (w 0x1145b8883704c6 0x4d402c80010062 0xc6020801b000a 0x219c419813104b1) (w 0x6c00080311096 0x8d412b814c8063 0x2ccc01081690efa 0xcc32d804d0b4e)))) (q (q (q (w 0x1442a81a30332 0xcc047404580d2 0x6c0208583008a 0x6c04e40318062) (w 0x348200dc0010062 0x5c18c8bf100ea 0x6c18e800d0026 0x1a407f401b8082)) (q (w 0xfc11980ae8063 0x3a840b8894f00de 0x163c0e4804300e2 0x36dc002801b023e) (w 0x109415586ca8067 0x49400f803f089e 0x20bc42087bf1cf2 0x196c6db803300f2))) (q (q (w 0x40cb87490346 0x1400d811f0b1e 0xfe11a80ae8067 0x1f401c8c9302b5) (w 0x253c01f8021049e 0x196c01980bb0382 0xce6db80010346 0x196c0e48b331d41)) (q (w 0x1b04417403f8346 0xcc0b8803f0612 0x36dc00081a30cb6 0x1e7c04b885c8067) (w 0xfe041885510b2 0x10601c80e302a9 0xae46aa8425007d 0xf40a8813b0742))))) (q (q (q (q (w 0x45b881690066 0x22a002c069000a 0x2dc401fc03901c6 0x39a022c1690002) (w 0xcc002804504f2 0x722002c1a30cb6 0xcc00280c9007e 0x11cc0678d54807f)) (q (w 0x1c044238c6b0172 0x35400081a305e6 0xfc41f88370f7e 0x14064801b0002) (w 0x104259401b8066 0xfc5ca40458392 0x72200dc0010036 0x5c45ca803f8612))) (q (q (w 0x1406480010036 0xa0416740058066 0x58c000823d0616 0x6e03481690276) (w 0x6c02182790a19 0x45b881630072 0x6e03480050066 0x1401885870199)) (q (w 0x16019801b0192 0xcc00d80c90089 0x494177403180d2 0xc4022c82f106e) (w 0x160198001000a 0x140b8803f0089 0x4019801b0192 0x1f14246846a800b)))) (q (q (q (w 0x46c098812110ce 0x6e03483190636 0x32c020841b0571 0x68c32d81c9018e) (w 0x20cc034884b0036 0x1082002c001000a 0x1a4211401b80d2 0xce034841c8063)) (q (w 0x261a01fc06912a9 0x1a420d404180d2 0x11e0348ac6808b 0x3172026c0690cf9) (w 0x1a468b405580d2 0x176034852280b3 0x2ca02fc0690cb1 0x162c010406580d2))) (q (q (w 0x1e60ef802080d3 0x82040c1dd0041 0x31040104083840a 0x22e1058020810f) (w 0x82047c2370041 0xbfc010409186f6 0x25e0af8020812b 0x8204dc6050041)) (q (w 0xac010409d81ee 0xae0378d548043 0x1204fc2d10009 0xc1401240a385d6) (w 0x1459582e30106 0x2ae17280048153 0x12056c1d90009 0x284002407980f2)))))) (q (q (q (q (q (w 0x2be0a080048143 0x12058c13f0009 0xba400240b3827a 0x2f61718004816f) (w 0x12061c0e50009 0xb9c00240818102 0x33616d80048193 0x12067c2df0009)) (q (w 0x20c002402d805a 0x21e04380048107 0x1202cc0590009 0x24400240d582ae) (w 0x38615880048123 0x12072ce1b0009 0x25400240e78352 0x3a65958004812b))) (q (q (w 0x1204bc0970009 0x274002409b8136 0x13e04f804e800b 0x29405383b70b7d) (w 0x4240be409d81b6 0x16e204fc09b0142 0x2861db88471a06 0x29613b867f0575)) (q (w 0x22a053c52d118d 0x21a045c0cd17a2 0x6a034c06913e2 0x20c0434037806e) (w 0x92034c13500d2 0x21e03c809b07ae 0x38407480910029 0x21e04180870152)))) (q (q (q (w 0x122c143804d02ed 0x50c1a2878a809b 0x7c4cc80f10762 0x6e447e81a30cb6) (w 0x13405080fd001e 0x1b744e782b7084a 0x68c0cd83b907a6 0x20c03c809b004a)) (q (w 0x3e09a80870c2e 0x3e00780f90151 0x38406180ab0015 0x372a004c00f0012) (w 0x252005c48701ea 0x11c0a4871f00b2 0x21403281070052 0x20404f400f8016))) (q (q (w 0x3a406480108053 0xa405e802d0302 0x4600480f90e3e 0x68c21286dd056d) (w 0x941dc848b0266 0x94045811e804b 0x1c00786170016 0x1e00480f90022)) (q (w 0x3a4004c0c901d9 0x582003c007017a 0x52005c0c30156 0x2c06480e101d2) (w 0x28c066803a801f 0x1e438f800f0156 0x38fc0918104801f 0x185c021815b1332))))) (q (q (q (q (w 0x211a008c1a30cb6 0x5641f87bf1696 0x3a405b80c901a9 0x20dc5b88014804b) (w 0x3c0038024802b 0x5141a8801a800f 0x3e220803d00be 0x18a00dc0cf000d)) (q (w 0xe403780258156 0xf0c420402982b6 0xb6422883f108e 0x61c0fd803701b1) (w 0xe401486170882 0x56c033802d018e 0x2bc08d81c90196 0x3e40d1865b0162))) (q (q (w 0x6e00380a30036 0x28c00d80050149 0x324012400581f2 0x185c0658039001e) (w 0x42c00a81c902b6 0x1c0432d80070236 0x28c00280690346 0x2cc5378114800b)) (q (w 0xac0e4400f815e 0x185c08d801b84f6 0x6e00d8616804b 0x3e438f800f0049) (w 0x52002c007000a 0x7240638d550172 0x68c380865b04f6 0xd400a400f8c2e)))) (q (q (q (w 0x68c38081c90146 0x3e400280070236 0x46c07c8005001e 0x2405e4005800e) (w 0x26055800b000f 0x1408d81b10035 0xe4092400b8012 0x68c32d81c902b6)) (q (w 0x46c005817102de 0xc24010400b8012 0x72400780cb0072 0x28c0d18701002a) (w 0x2400580f90236 0x160888001000a 0x47c06b80ad02c1 0x56a003c007000a))) (q (q (w 0x1a004c043009e 0x3934004400b82ca 0x6e44a881a30cb6 0x91415782928013) (w 0x20542668184801f 0x71c25c8e770092 0x2404e80df039e 0x25440218e4d04d6)) (q (w 0x3c4e781b911fa 0x1f40cd8657033a 0x14c1ac4015800a 0x27406f81bd039e) (w 0x273c021824d04d6 0x23f40ce84e50336 0x233c03e801b8372 0x164400a880b014e))))))) (q (q (q (q (q (w 0x1fc1e44015800a 0x145c38d87210dc6 0x37416283e706be 0x654147829114fa) (w 0x37c2ea81970e92 0xacc0de80dc8043 0x3c106820f005e 0x56c04e80df0042)) (q (w 0x68c32d80431332 0x6e44a881970e92 0x1fec0cd89cf0cae 0x1f42ea88c11152) (w 0x1400a88c71192 0xe4c16c400f8b22 0x82200acbab0232 0x14400a819f0046))) (q (q (w 0x68c32d804302b6 0x6e447e80570eaa 0x20fc03e81970e92 0x211c1db88451a06) (w 0x1f7c41c883d0142 0x2c0cd89cf001e 0x2e0518007000a 0x14295807d0011)) (q (w 0x4d400380e51aba 0x2425c801a801f 0x1f40dc89511c9a 0x2600285fd0b22) (w 0xcc14682cd0c39 0x34c30b87ad088a 0x196c02189990196 0x1403e80090346)))) (q (q (q (w 0x1c00580a3001e 0x1c0648b44800f 0x1e00280b50156 0x196c4cc80350c2d) (w 0x1403e80430346 0xc00f88188013 0x2400380c11082 0x93c00240038002)) (q (w 0x20da004cd55000f 0x2e5b887bf0676 0x39a007c339049d 0x15466f82d50a8a) (w 0x404c8219057e 0x1a00ac003010a 0x10f400a400781a6 0x56001897f02ce))) (q (q (w 0x3bc00a80070015 0x240868001000a 0x400740078002 0x16c1424009800a) (w 0x2dc43df8b39106e 0x2403e8847107e 0x1400380a30002 0x1e05d80038006)) (q (w 0x14003807d0021 0xc000816f04aa 0x2001c31d0003 0xc6c0004005801a) (w 0x2618b8000800f 0x2005c0130001 0xc64000400d802e 0x4e3f38000801f))))) (q (q (q (q (w 0x1d200ac86b0001 0x5e0058005001a 0x3c00380b503c5 0x24c07980268037) (w 0x2400180010256 0x7c00e8862803f 0x46c00d812b1066 0xc004800103c6)) (q (w 0x172001c007001e 0x14006803101a2 0x4400480070002 0xc03e80bf0512) (w 0xfac03540038002 0xcfc03080890376 0xe9c09783ad0752 0x24dc07183730552))) (q (q (w 0x1c0436e865b00da 0x4600a80130346 0x642001c0030221 0x87c0b880c9148a) (w 0x4039824d0032 0x1b4403e80bf000a 0x2c000800310e2 0x1e9200ec00d000a)) (q (w 0x23401f888508e6 0x7e000809710ea 0x32c19c84410089 0xa2400888630086) (w 0x34418640118002 0x1400688630082 0x5e409340218002 0x1ec01080e3067a)))) (q (q (q (w 0x21d4144801100ee 0x5400f8867012e 0x7405f80010026 0x400188710da2) (w 0xe002800b001a 0xc2005c08f0031 0x218c127800d8196 0x460008009000e)) (q (w 0x1c431800d0085 0x2a004c0010012 0x4001806700e2 0x78a002c017000a) (w 0x1e003800f0096 0x31443880c10005 0x4400d886706e6 0xc0b2887500fa))) (q (q (w 0x14004400b8002 0x44443840098016 0x1c4338373018a 0x1400481a30cb6) (w 0xc0b288750016 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h84 h94 h95 h96 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2172,Z3085⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4100,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u94 (R u82 Z1325 82) 94),Z2349,Z3488⟩,⟨Z573,(R u94 Z1551 94),(R Z2644 u123 123),Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,Z2805,Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1185,(R Z2221 u123 123),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4129,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1388 u95 95),(R u127 Z2420 127),Z3553⟩,⟨(R u15 Z621 15),(R u98 Z1730 98),Z2690,Z3799⟩,⟨Z937,(R u40 (R u39 Z1962 39) 40),Z2886,Z3926⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,Z1235,(R u112 Z2256 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,(R u96 Z1426 96),Z2525,Z3613⟩,⟨Z664,(R u39 Z1765 39),Z2733,Z3837⟩,⟨Z995,Z2076,Z2946,Z3945⟩⟩,⟨⟨⟨Z249,Z4081,Z249,Z249⟩,Z1274,Z2307,Z3343⟩,⟨(R u15 Z530 15),Z1490,Z2610,Z3691⟩,⟨Z814,(R u98 Z1827 98),Z2767,Z3881⟩,⟨Z1065,Z2115,Z2978,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),(R Z3092 u59 59)⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,Z1341,(R u112 Z2357 112),Z3496⟩,⟨(R Z588 u16 16),(R u96 Z1649 96),Z2652,Z3763⟩,⟨(R u82 Z903 82),Z1905,(R u127 Z2843 127),Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,Z2227,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4141,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2474 112),Z3574⟩,⟨(R u15 Z630 15),(R u98 Z1736 98),(R Z2699 u84 84),Z3806⟩,⟨Z961,(R u40 (R u39 Z2014 39) 40),(R Z2907 u128 128),Z3932⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4051,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1247,(R u112 Z2262 112),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u96 Z1433 96),Z2541,Z3635⟩,⟨(R (R Z692 u16 16) u30 30),Z1781,Z2745,Z3858⟩,⟨Z1032,Z2086,(R (R Z2959 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4088,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1283,(R Z2323 u125 125),Z3392⟩,⟨Z546,(R u96 (R u94 Z1529 94) 96),(R (R Z2620 u55 55) u59 59),Z3706⟩,⟨(R u112 (R u96 Z819 96) 112),(R u98 Z1840 98),Z2782,Z3885⟩,⟨Z1074,(R u34 Z2122 34),Z2995,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4016,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,Z2197,Z3111⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,Z1355,(R u112 Z2367 112),Z3515⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z2656,Z3786⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u40 (R u34 Z1917 34) 40),Z2859,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2239,(R (R Z3202 u30 30) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3579⟩,⟨(R u15 Z634 15),(R u98 Z1742 98),Z2719,Z3823⟩,⟨(R Z965 u84 84),(R u40 (R u39 Z2021 39) 40),Z2912,Z3936⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4057,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1256,(R u112 Z2268 112),Z3325⟩,⟨⟨(R u15 Z517 15),Z4161,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1447,(R u34 (R u18 Z2561 18) 34),Z3642⟩,⟨(R u94 Z700 94),(R Z1795 u103 103),(R Z2751 u125 125),Z3866⟩,⟨Z1043,Z2096,(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4092,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u18 Z1290 18),(R Z2328 u125 125),Z3452⟩,⟨Z558,(R u94 Z1535 94),Z2626,Z3721⟩,⟨(R u112 (R u96 Z823 96) 112),(R u39 Z1855 39),Z2789,Z3895⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3003,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4021,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1179 u95 95),(R Z2217 u123 123),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4125,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2371 112),Z3540⟩,⟨Z617,(R u98 (R u65 Z1692 65) 98),Z2673,Z3792⟩,⟨Z926,(R u98 Z1948 98),(R u40 Z2876 40),Z3921⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,(R u96 Z1222 96),Z2252,(R u94 Z3223 94)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1414,Z2499,Z3593⟩,⟨Z652,(R u39 Z1752 39),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨(R u18 Z974 18),Z2064,(R (R Z2933 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1265,(R (R Z2297 u47 47) u61 61),Z3335⟩,⟨⟨Z522,Z4165,Z522,Z522⟩,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3683⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1802 34),Z2756,Z3875⟩,⟨Z1058,Z2106,Z2969,Z3960⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4096,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1311 u30 30),Z2337,Z3463⟩,⟨(R Z563 u79 79),(R u96 (R u94 Z1540 94) 96),Z2633,Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,Z2799,Z3900⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3016,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4009,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1121 82),Z2174,Z3088⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4101,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u82 Z1329 82),(R Z2350 u48 48),Z3489⟩,⟨Z574,(R u96 (R u94 Z1643 94) 96),(R Z2645 u123 123),Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R u127 Z2834 127),Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1186,(R Z2222 u123 123),Z3177⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2462 112),Z3559⟩,⟨(R u15 Z622 15),(R u98 Z1731 98),Z2694,Z3800⟩,⟨Z938,(R u40 (R u39 Z1965 39) 40),Z2892,Z3927⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,Z1236,Z2257,(R u63 Z3265 63)⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,(R u96 Z1427 96),Z2537,Z3620⟩,⟨(R Z665 u79 79),Z1766,Z2736,Z3840⟩,⟨Z1023,Z2077,Z2947,Z3947⟩⟩,⟨⟨⟨Z261,Z4082,Z261,Z261⟩,Z1277,Z2309,Z3349⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨(R u112 Z816 112),(R u98 Z1828 98),Z2768,Z3882⟩,⟨Z1069,Z2116,Z2990,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),(R Z3093 u59 59)⟩,⟨⟨(R u40 Z363 40),Z4117,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1343,(R u112 Z2358 112),Z3500⟩,⟨(R Z590 u16 16),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2653,Z3765⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1906 34) 40),(R u127 Z2847 127),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,Z2231,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3575⟩,⟨(R u15 Z631 15),(R u98 Z1737 98),Z2700,Z3809⟩,⟨Z962,(R u40 (R u39 Z2015 39) 40),(R (R Z2909 u104 104) u128 128),Z3933⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,Z1248,Z2265,Z3317⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1436,(R u34 (R u18 Z2551 18) 34),Z3637⟩,⟨(R Z693 u16 16),Z1792,(R Z2747 u125 125),Z3859⟩,⟨Z1037,Z2088,(R (R Z2960 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z306,Z4089,Z306,Z306⟩,Z1285,Z2324,Z3397⟩,⟨Z547,(R u96 (R u94 Z1530 94) 96),Z2621,Z3716⟩,⟨(R u96 Z820 96),(R u98 Z1841 98),Z2783,Z3886⟩,⟨Z1075,(R u34 Z2128 34),Z2997,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4017,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1162,Z2198,Z3112⟩,⟨⟨(R Z401 u104 104),Z4121,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1363 u31 31) u59 59),(R u112 Z2368 112),Z3524⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2664,Z3787⟩,⟨Z917,(R u34 Z1922 34),(R u40 Z2871 40),Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1216 96),Z2243,Z3220⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3582⟩,⟨Z637,(R u98 (R Z1745 u66 66) 98),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R Z966 u84 84),(R u40 Z2027 40),Z2920,Z3937⟩⟩,⟨⟨⟨Z218,Z4058,Z218,Z218⟩,Z1259,Z2273,Z3327⟩,⟨⟨(R u15 Z518 15),Z4162,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3661⟩,⟨(R u15 Z735 15),Z1799,(R Z2752 u125 125),Z3868⟩,⟨Z1048,Z2097,Z2965,Z3957⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4093,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1296 18),Z2329,Z3458⟩,⟨(R Z559 u79 79),(R u94 Z1536 94),Z2627,Z3722⟩,⟨Z830,(R u39 Z1866 39),Z2793,Z3896⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3004,Z3998⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R Z1180 u95 95),Z2218,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z405 u104 104),Z4126,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1369,Z2380,Z3542⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z2678,Z3793⟩,⟨Z934,(R u98 Z1949 98),(R u40 Z2878 40),Z3922⟩⟩,⟨⟨⟨Z146,Z4043,Z146,Z146⟩,(R u96 Z1223 96),Z2253,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1415 u32 32),Z2511,Z3594⟩,⟨Z653,Z1754,Z2727,Z3830⟩,⟨(R u18 Z981 18),Z2065,(R (R Z2934 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1268,(R (R Z2299 u47 47) u61 61),Z3337⟩,⟨⟨(R u15 Z524 15),Z4166,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u94 Z1478 94),Z2594,Z3684⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u40 (R u34 Z1810 34) 40),Z2757,Z3876⟩,⟨Z1059,Z2109,Z2971,Z3981⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4097,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u82 Z1316 82),Z2338,Z3464⟩,⟨(R Z564 u79 79),(R u96 (R u94 Z1541 94) 96),Z2636,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,Z2800,Z3901⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2161 98),Z3017,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,Z2179,Z3089⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4102,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u94 (R u82 Z1331 82) 94),(R Z2355 u48 48),Z3491⟩,⟨(R Z586 u16 16),(R u96 (R u94 Z1644 94) 96),(R Z2646 u123 123),Z3745⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u103 103),(R u127 Z2837 127),Z3908⟩⟩,⟨⟨⟨Z113,Z4029,Z113,Z113⟩,Z1188,Z2223,Z3188⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2465 112),Z3560⟩,⟨Z627,(R u98 Z1732 98),(R Z2696 u84 84),Z3803⟩,⟨Z940,(R u39 Z1971 39),Z2898,Z3929⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4048,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1239,Z2259,(R u63 Z3266 63)⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1430,Z2538,Z3632⟩,⟨(R Z666 u79 79),Z1770,Z2738,Z3842⟩,⟨Z1025,Z2080,Z2948,Z3948⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4083,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1280,Z2311,Z3363⟩,⟨Z541,(R u96 (R u94 Z1527 94) 96),(R (R Z2616 u55 55) u59 59),Z3703⟩,⟨(R u96 Z817 96),(R u98 Z1829 98),Z2779,Z3883⟩,⟨Z1070,Z2117,Z2992,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),(R Z3094 u59 59)⟩,⟨⟨(R u40 Z366 40),Z4118,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1344,(R u112 Z2359 112),Z3505⟩,⟨Z597,Z1659,Z2654,Z3773⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R u127 Z2850 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1203 u32 32),Z2232,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1397,(R u112 (R Z2483 u104 104) 112),Z3577⟩,⟨(R u15 Z632 15),(R u98 Z1739 98),Z2707,Z3813⟩,⟨Z963,(R u40 (R u39 Z2017 39) 40),(R (R Z2910 u104 104) u128 128),Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1251,(R u112 Z2266 112),Z3318⟩,⟨⟨(R u15 Z513 15),Z4159,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u96 Z1439 96),(R u34 (R u18 Z2557 18) 34),Z3639⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1793 u103 103),(R Z2748 u125 125),Z3860⟩,⟨Z1038,Z2089,(R (R Z2961 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4090,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1286,(R Z2325 u125 125),Z3405⟩,⟨Z548,(R u94 Z1533 94),Z2623,Z3718⟩,⟨(R u112 Z821 112),Z1852,Z2787,Z3890⟩,⟨Z1076,(R u34 Z2134 34),Z2998,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1176 u95 95),Z2200,Z3113⟩,⟨⟨(R Z402 u104 104),Z4122,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1364 u31 31) u59 59),(R u112 Z2369 112),Z3538⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2665,Z3789⟩,⟨Z922,(R u98 Z1936 98),(R u40 Z2873 40),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1217 96),(R Z2244 u48 48),(R u94 Z3221 94)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3589⟩,⟨Z638,Z1746,(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨(R Z967 u84 84),(R u40 Z2030 40),Z2922,Z3938⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1260,Z2276,Z3328⟩,⟨⟨(R u15 Z519 15),Z4163,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3665⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u40 (R u34 Z1800 34) 40),Z2753,Z3873⟩,⟨Z1051,Z2102,Z2966,Z3958⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4094,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1297 18),Z2335,Z3460⟩,⟨(R Z560 u79 79),(R u96 (R u94 Z1538 94) 96),Z2630,Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1867 39),Z2794,Z3898⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 Z2154 98),Z3007,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1181 u95 95),(R Z2219 u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1370,(R u127 (R u112 Z2411 112) 127),Z3543⟩,⟨(R u15 Z619 15),(R u98 (R u65 Z1695 65) 98),Z2679,Z3794⟩,⟨Z935,(R Z1955 u104 104),(R u40 Z2879 40),Z3923⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,(R u96 Z1228 96),(R u112 Z2254 112),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R u96 Z1421 96),Z2512,Z3595⟩,⟨Z654,(R u39 Z1763 39),Z2729,Z3833⟩,⟨(R u18 Z983 18),Z2068,(R (R Z2935 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1271,(R (R Z2300 u47 47) u61 61),Z3339⟩,⟨⟨(R u15 Z525 15),Z4167,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u94 Z1479 94),Z2597,Z3686⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u40 (R u34 Z1811 34) 40),Z2761,Z3879⟩,⟨Z1063,Z2112,Z2972,Z3982⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z4098,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u94 (R u82 Z1319 82) 94),Z2339,Z3465⟩,⟨Z565,(R u96 (R u94 Z1542 94) 96),(R Z2641 u123 123),Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),Z1886,Z2802,Z3902⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),Z3071,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2185,Z3091⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4114,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u94 (R u82 Z1332 82) 94),(R u112 Z2356 112),Z3495⟩,⟨(R Z587 u16 16),(R u96 (R u94 Z1646 94) 96),Z2647,Z3756⟩,⟨(R u82 Z902 82),(R Z1901 u103 103),(R u127 Z2841 127),Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1189,Z2226,Z3191⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2468 112),Z3570⟩,⟨Z628,(R u98 Z1735 98),(R Z2697 u84 84),Z3805⟩,⟨Z941,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2906 u104 104) u128 128),Z3930⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4049,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1242,(R u112 Z2261 112),(R u63 Z3269 63)⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,(R u96 Z1432 96),Z2539,Z3633⟩,⟨Z671,Z1780,Z2739,Z3854⟩,⟨Z1027,Z2083,Z2958,Z3950⟩⟩,⟨⟨⟨Z300,Z4084,Z300,Z300⟩,Z1282,Z2313,Z3366⟩,⟨Z542,(R u96 (R u94 Z1528 94) 96),(R (R Z2619 u55 55) u59 59),Z3704⟩,⟨(R u112 Z818 112),(R u98 Z1839 98),Z2781,Z3884⟩,⟨Z1072,(R u34 Z2119 34),Z2994,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4015,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),(R Z3096 u59 59)⟩,⟨⟨(R Z374 u16 16),Z4119,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1349,Z2363,Z3506⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),Z2655,Z3774⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1916 34) 40),(R Z2855 u103 103),Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1210 96),Z2233,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z429,Z4144,Z429,Z429⟩,Z1398,(R (R u112 Z2484 112) u128 128),Z3578⟩,⟨(R u15 Z633 15),(R u98 Z1740 98),Z2710,Z3816⟩,⟨(R Z964 u84 84),(R u40 (R u39 Z2018 39) 40),(R (R Z2911 u104 104) u128 128),Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4055,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1254,(R u112 Z2267 112),Z3319⟩,⟨⟨Z516,Z4160,Z516,Z516⟩,(R Z1444 u84 84),(R u34 (R u18 Z2560 18) 34),Z3641⟩,⟨(R (R Z695 u16 16) u30 30),(R Z1794 u103 103),(R Z2750 u125 125),Z3861⟩,⟨Z1039,Z2093,(R Z2962 u123 123),Z3955⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4091,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1288,(R Z2326 u125 125),Z3434⟩,⟨Z554,(R u94 Z1534 94),Z2624,Z3719⟩,⟨(R u112 (R u96 Z822 96) 112),(R u39 Z1854 39),Z2788,Z3891⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3001,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1177 u95 95),Z2207,Z3117⟩,⟨⟨(R Z403 u104 104),Z4123,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2370 112),Z3539⟩,⟨Z616,(R u98 (R u65 Z1689 65) 98),Z2670,Z3791⟩,⟨Z924,(R u98 Z1937 98),(R u40 Z2875 40),Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R u112 Z2250 112),(R u94 Z3222 94)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1410,Z2488,Z3591⟩,⟨Z651,(R u39 Z1751 39),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨(R u18 Z972 18),(R (R u40 Z2037 40) u48 48),Z2932,Z3939⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,Z2283,Z3333⟩,⟨⟨Z521,Z4164,Z521,Z521⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3668⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1801 34),Z2755,Z3874⟩,⟨Z1053,Z2103,Z2968,Z3959⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4095,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u18 Z1303 18),Z2336,Z3462⟩,⟨(R Z561 u79 79),(R u96 (R u94 Z1539 94) 96),Z2632,Z3729⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1868 39),Z2795,Z3899⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3015,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R Z2220 u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1381,(R u127 (R u112 Z2414 112) 127),Z3547⟩,⟨(R u15 Z620 15),(R u34 (R Z1729 u2 2) 34),Z2681,Z3795⟩,⟨Z936,(R u40 (R u39 Z1959 39) 40),(R Z2881 u55 55),Z3924⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R Z1231 u84 84),(R u112 Z2255 112),(R u127 Z3260 127)⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,Z1424,Z2513,Z3596⟩,⟨Z663,(R u39 Z1764 39),Z2732,Z3835⟩,⟨(R u18 Z985 18),Z2070,(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,(R (R Z2302 u47 47) u61 61),Z3341⟩,⟨(R u15 Z529 15),(R u94 Z1481 94),Z2598,Z3688⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1813 34),Z2762,Z3880⟩,⟨Z1064,Z2114,Z2977,Z3983⟩⟩,⟨⟨⟨Z329,Z4099,Z329,Z329⟩,(R u82 Z1323 82),Z2348,Z3467⟩,⟨Z569,(R u94 Z1546 94),(R Z2642 u123 123),Z3738⟩,⟨(R u82 (R u65 Z862 65) 82),Z1887,Z2804,Z3904⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2170,Z3082,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
