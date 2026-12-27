import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2088324 : Store4 := (node (node (node (node (node (lf 155655) (lf 102266796662930) (lf 16712016103) (lf 83572547584016)) (node (lf 79724123619464) (lf 68723570860061) (lf 66528306159701) (lf 11677581358)) (node (lf 102814874558603) (lf 129206375243915) (lf 3547567) (lf 16643981398)) (node (lf 1044936280432230536) (lf 16711885013) (lf 3490135) (lf 1044936280432230536))) (node (node (lf 11208351879) (lf 101717107957911) (lf 130307900137643) (lf 10200834072)) (node (lf 14161240211) (lf 1581121) (lf 66528306077785) (lf 12214640694)) (node (lf 990878240020267148) (lf 1062970472097464460) (lf 3244331) (lf 133056342933606)) (node (lf 3288703019) (lf 68725718605853) (lf 3309923) (lf 3288703019))) (node (node (lf 5033517067) (lf 12953526455) (lf 139104396091597) (lf 10469269532)) (node (lf 5838921751) (lf 811075) (lf 1121530463204868280) (lf 138550948364346)) (node (lf 4362280977) (lf 63228026200147) (lf 3522871) (lf 4362280977)) (node (lf 96768768655502) (lf 106994141352965631956762658) (lf 3285391) (lf 96768768655502))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 1990771) (lf 11677319203)) (node (lf 972861642219094152) (lf 5973286983) (lf 3129472) (lf 16643981379)) (node (lf 15503646887) (lf 16443482325) (lf 3227973) (lf 15503646887)) (node (lf 16174817457) (lf 1612345848116068390) (lf 3408249) (lf 16174817457)))) (node (node (node (lf 1204363) (lf 4094074931) (lf 16175145161) (lf 102264245534736)) (node (lf 1204243) (lf 68723570810909) (lf 68727597867093) (lf 126455514972206)) (node (lf 102264984453258) (lf 630859) (lf 3440927) (lf 15704342618)) (node (lf 32438747488267) (lf 14564270233) (lf 3391835) (lf 32438747488267))) (node (node (lf 13356032135) (lf 828762948696850582) (lf 129207784521898) (lf 105563317338136)) (node (lf 117108525703317) (lf 4362543153) (lf 13872528070710125199448) (lf 133053121708086)) (node (lf 990895282651824268) (lf 43435743043599) (lf 3440943) (lf 133056611369066)) (node (lf 1433647) (lf 14832803997) (lf 3457383) (lf 1433647))) (node (node (lf 13624254603) (lf 16711622839) (lf 1974385) (lf 105563585773596)) (node (lf 100065692762246) (lf 1745101) (lf 68726792364093) (lf 12885639232)) (node (lf 811043) (lf 102158438002440724053245970) (lf 3391803) (lf 811043)) (node (lf 62125695688749) (lf 16242229475) (lf 3482023) (lf 62125695688749))) (node (node (lf 5301723147) (lf 102816351084699) (lf 1666395641519816754) (lf 704547)) (node (lf 1269787) (lf 7047159881) (lf 8658034801) (lf 15435874382)) (node (lf 127005338427527) (lf 47834326425623) (lf 3162439) (lf 127005338427527)) (node (lf 32439284441139) (lf 127558852591782) (lf 3219847) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 1499191) (lf 59930565173323) (lf 9664413712)) (node (lf 10134659219) (lf 106115557187741) (lf 139104933028083) (lf 136351119769646)) (node (lf 86322065875085) (lf 893005) (lf 3178789) (lf 16912449626)) (node (lf 90068884478223274941366282) (lf 50033349713947) (lf 3539291) (lf 90068884478223274941366282))) (node (node (lf 110511187435657) (lf 35737953558581) (lf 62129722712109) (lf 10201284632)) (node (lf 3691192343) (lf 106115490054320) (lf 136905641238745) (lf 12482887738)) (node (lf 1812127759) (lf 7583948817) (lf 3162419) (lf 136355548954736)) (node (lf 1360113478899417126) (lf 139103053717661) (lf 3260777) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 136902151184537) (lf 7584161841) (lf 10469720092)) (node (lf 5973155865) (lf 56630687899719) (lf 14020102025498287898684) (lf 131954281152576)) (node (lf 56628540203047) (lf 6241853525) (lf 3522875) (lf 56628540203047)) (node (lf 62126769446957) (lf 893029) (lf 3506547) (lf 62126769446957))) (node (node (lf 96216999387275) (lf 102816283967642) (lf 134706483716275) (lf 16107044899)) (node (lf 3959644179) (lf 1044953874296258696) (lf 3187075) (lf 16643981390)) (node (lf 1368201) (lf 1540278906820018198) (lf 3490127) (lf 1368201)) (node (lf 63225878470707) (lf 66527500755017) (lf 3539325) (lf 63225878470707)))) (node (node (node (lf 9597689991) (lf 1396146674501828646) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 10403111059) (lf 105565801365660) (lf 136355885498580) (lf 12214362166)) (node (lf 121506572181645) (lf 13758980237) (lf 3309861) (lf 16241279077)) (node (lf 129205167022219) (lf 1558295504352788506) (lf 3318163) (lf 129205167022219))) (node (node (lf 2885804043) (lf 66524279136281) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 3691175955) (lf 106115490054320) (lf 136905574121688) (lf 128655343566906)) (node (lf 532509) (lf 1513271052548505616) (lf 3408183) (lf 138555109113976)) (node (lf 97318524510375) (lf 1802456) (lf 3391851) (lf 97318524510375))) (node (node (lf 112710479093899) (lf 33539064487963) (lf 132506990739632) (lf 131951865233436)) (node (lf 119307280490633) (lf 13423403142) (lf 139104597410012) (lf 639043)) (node (lf 12282355879) (lf 14832804051) (lf 3375425) (lf 12282355879)) (node (lf 16174686383) (lf 57731273482279) (lf 3309941) (lf 16174686383))) (node (node (lf 1187857) (lf 35738222026781) (lf 134156727763122) (lf 100067235512366)) (node (lf 6107389979) (lf 58829979639883) (lf 3350935) (lf 15435874390)) (node (lf 1908913) (lf 66526426882121) (lf 3359063) (lf 1908913)) (node (lf 102816619585683) (lf 136905372803303) (lf 3441023) (lf 102816619585683))))) (node (node (node (node (lf 9518817198302440800262) (lf 133053122240658) (lf 15638257865) (lf 85771570872336)) (node (lf 96766755192972) (lf 68723839311925) (lf 66528306159669) (lf 11677646894)) (node (lf 85772310036618) (lf 13691871370) (lf 3383707) (lf 16912449622)) (node (lf 1400875) (lf 14564368537) (lf 3539287) (lf 1400875))) (node (node (lf 13355835527) (lf 100617327796375) (lf 129758144512202) (lf 95667712540696)) (node (lf 14161436819) (lf 35738222010417) (lf 66528306077753) (lf 126456051843126)) (node (lf 990895282651873428) (lf 5302214727) (lf 3326251) (lf 136354877866086)) (node (lf 4094009387) (lf 12839352759550854397980) (lf 3342691) (lf 4094009387))) (node (node (lf 9597722763) (lf 106115288719513) (lf 131957302051020) (lf 95667980976156)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 2072701) (lf 12885450816)) (node (lf 319523) (lf 63228026216531) (lf 3178809) (lf 319523)) (node (lf 96218677297294) (lf 106994141370980030466244642) (lf 3375473) (lf 96218677297294))) (node (node (lf 3154255887) (lf 1414163272302936090) (lf 64329148555315) (lf 12214255651)) (node (lf 972878684850667668) (lf 7047028807) (lf 8658067577) (lf 704590)) (node (lf 15503515783) (lf 14832803989) (lf 3260741) (lf 15503515783)) (node (lf 16174686353) (lf 1612345298024710182) (lf 3424633) (lf 16174686353)))) (node (node (node (lf 9799024774) (lf 7852171315) (lf 16712016073) (lf 105562780467216)) (node (lf 1812127763) (lf 68723570745373) (lf 68727597867061) (lf 128654538260526)) (node (lf 1286173) (lf 6241755211) (lf 3473695) (lf 16107044954)) (node (lf 58827831894059) (lf 16711884953) (lf 3440987) (lf 58827831894059))) (node (node (lf 84122371432583) (lf 101167352037526) (lf 1941613) (lf 10201096216)) (node (lf 116558434312338) (lf 8657575993) (lf 13872528070710125199416) (lf 136351656640566)) (node (lf 221207) (lf 1504245711217672206) (lf 3457327) (lf 136355146301546)) (node (lf 26941189349415) (lf 16980353229) (lf 3506535) (lf 26941189349415))) (node (node (lf 10403045515) (lf 136901614297241) (lf 7584194665) (lf 10469531676)) (node (lf 1253401) (lf 14228750536) (lf 14020102025498824900700) (lf 12885729344)) (node (lf 1315106070263595042) (lf 14228807826) (lf 3440955) (lf 1315106070263595042)) (node (lf 35737416622097) (lf 16242262243) (lf 3359091) (lf 35737416622097))) (node (node (lf 3154239495) (lf 103366643826858) (lf 1666395641519685682) (lf 737315)) (node (lf 3959660571) (lf 14564270279) (lf 8658034753) (lf 15704342606)) (node (lf 127005875298439) (lf 1540279456911474758) (lf 3162443) (lf 127005875298439)) (node (lf 63225610018867) (lf 127008761233574) (lf 3375485) (lf 63225610018867)))) (node (node (node (lf 2617434119) (lf 31339772796967) (lf 59930564976683) (lf 126453501706256)) (node (lf 10403094675) (lf 139101174472891) (lf 136905641320661) (lf 138550143057966)) (node (lf 121506572230805) (lf 7315628109) (lf 3195173) (lf 15435874405)) (node (lf 102816082649227) (lf 1558296054712647754) (lf 3178845) (lf 102816082649227))) (node (node (lf 13490069641) (lf 66524279136309) (lf 68726792478765) (lf 10201374744)) (node (lf 5838675991) (lf 12953551032) (lf 136905641238713) (lf 12482953274)) (node (lf 157231907782670) (lf 7583932433) (lf 3277107) (lf 138554572243056)) (node (lf 1360113478899417102) (lf 139103053652125) (lf 3309929) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 16711622809) (lf 13577380161132188991536) (lf 10469810204)) (node (lf 119307280507029) (lf 56630687948871) (lf 139104664527069) (lf 133053792796736)) (node (lf 56628003266567) (lf 7852466261) (lf 3309885) (lf 56628003266567)) (node (lf 62126769446929) (lf 958565) (lf 3539315) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 1548349) (lf 133605898215603) (lf 16241279011)) (node (lf 6107127827) (lf 1663051) (lf 3227907) (lf 16912449614)) (node (lf 1908903) (lf 1777753) (lf 3178833) (lf 1908903)) (node (lf 63225878437907) (lf 66528037642313) (lf 3359103) (lf 63225878437907)))) (node (node (node (lf 10134560903) (lf 1396146674501828630) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 12013723795) (lf 138551351550138) (lf 138554908754132) (lf 12214452278)) (node (lf 121508719730837) (lf 15906611405) (lf 3326245) (lf 16643981413)) (node (lf 102266259726474) (lf 1810525) (lf 3514795) (lf 102266259726474))) (node (node (lf 5033287691) (lf 66524816023605) (lf 139104396091627) (lf 133051108442136)) (node (lf 5838659603) (lf 581699) (lf 136905574121656) (lf 131953878499386)) (node (lf 204817) (lf 1728595) (lf 3424567) (lf 204817)) (node (lf 792729753094504590) (lf 1859683) (lf 3441003) (lf 792729753094504590))) (node (node (lf 112710479126669) (lf 33539064422427) (lf 16175169712) (lf 133051376877596)) (node (lf 119309428007061) (lf 15436669062) (lf 139104597409980) (lf 704579)) (node (lf 11745419399) (lf 16443416787) (lf 3522881) (lf 11745419399)) (node (lf 106114751783057) (lf 56631493189671) (lf 3342709) (lf 106114751783057))) (node (node (lf 79724190736521) (lf 68723839311931) (lf 133605831098546) (lf 102266258800686)) (node (lf 50031738707979) (lf 50033081278475) (lf 3449251) (lf 15704342614)) (node (lf 1515657) (lf 48934106505241) (lf 3408215) (lf 1515657)) (node (lf 133603213631667) (lf 132506789404873) (lf 3473791) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 133053390676114) (lf 136905372803273) (lf 95667175669776)) (node (lf 96766755192968) (lf 68723839311917) (lf 68727329415253) (lf 11677679662)) (node (lf 102265051635858) (lf 15705137290) (lf 3244315) (lf 827482)) (node (lf 32438747504683) (lf 136903762026649) (lf 3178841) (lf 32438747504683))) (node (node (lf 11208417415) (lf 101167352135846) (lf 129758144512170) (lf 100065759117336)) (node (lf 7748434236364146507923) (lf 4362575929) (lf 66528305946681) (lf 128655075131446)) (node (lf 990895282651873420) (lf 5302214671) (lf 3359023) (lf 138553901154406)) (node (lf 4094042157) (lf 12839492372788570325020) (lf 3359079) (lf 4094042157))) (node (node (lf 10403029131) (lf 136902151184567) (lf 138554371817676) (lf 100066027552796)) (node (lf 100615582834823) (lf 1679561) (lf 68727329366077) (lf 12885540928)) (node (lf 352291) (lf 50033618214931) (lf 3211577) (lf 352291)) (node (lf 1450033) (lf 133606435250403) (lf 3408241) (lf 1450033))) (node (node (lf 5301739535) (lf 1414162721943142426) (lf 64329148424243) (lf 12885426211)) (node (lf 972878684850667656) (lf 729161) (lf 8658067569) (lf 737358)) (node (lf 100617059360903) (lf 16443416725) (lf 3293509) (lf 100617059360903)) (node (lf 132504104607889) (lf 127558852821190) (lf 3449251) (lf 132504104607889)))) (node (node (node (lf 1105927) (lf 4094107701) (lf 1117024664621465800) (lf 9664315408)) (node (lf 5570256915) (lf 95507501207548606221221916) (lf 112434528969722038816768052) (lf 131953073193006)) (node (lf 6241361947) (lf 7315497035) (lf 3490079) (lf 16241279066)) (node (lf 58827026554891) (lf 136903761928345) (lf 3473755) (lf 58827026554891))) (node (node (lf 9731907719) (lf 100617260679318) (lf 68727060930667) (lf 10201186328)) (node (lf 116558702747794) (lf 11806492703664571351088) (lf 13872528070710125068344) (lf 138550679928886)) (node (lf 221199) (lf 7583948877) (lf 3506479) (lf 138554169589866)) (node (lf 26941189316623) (lf 14832738461) (lf 3539303) (lf 26941189316623))) (node (node (lf 11476787339) (lf 12953526425) (lf 62129722695729) (lf 10469621788)) (node (lf 3825410071) (lf 1630279) (lf 14020102025498824900668) (lf 126456722931776)) (node (lf 1368103) (lf 1744981) (lf 3473723) (lf 1368103)) (node (lf 62126769446959) (lf 827491) (lf 3391859) (lf 62126769446959))) (node (node (lf 5301723143) (lf 103366643826842) (lf 1666395090623021106) (lf 15435874339)) (node (lf 6107144219) (lf 15638012103) (lf 8657969217) (lf 16107044942)) (node (lf 1450151) (lf 1540279456911474710) (lf 3342667) (lf 1450151)) (node (lf 63225878454323) (lf 1908841) (lf 3391869) (lf 63225878454323)))) (node (node (node (lf 4764917767) (lf 31339772796951) (lf 58830516477995) (lf 128652524994576)) (node (lf 12013707411) (lf 139100906021021) (lf 139104664576213) (lf 102266795671606)) (node (lf 103914386186381) (lf 14832738507) (lf 3227941) (lf 15704342629)) (node (lf 129205167055019) (lf 1558296054712647706) (lf 3244381) (lf 129205167055019))) (node (node (lf 13490135177) (lf 35737953558553) (lf 68727060930637) (lf 126454038577176)) (node (lf 47830433718279) (lf 12953551024) (lf 136905641107641) (lf 12482986042)) (node (lf 237593) (lf 7583899665) (lf 3309875) (lf 136355683172466)) (node (lf 1360113478899384334) (lf 1135028616360984732) (lf 3342697) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 1531963) (lf 132507057856689) (lf 126454307012636)) (node (lf 119307280507017) (lf 47834057990151) (lf 139104664527037) (lf 136352327729216)) (node (lf 10846928735012479320070) (lf 7852499029) (lf 3326269) (lf 10846928735012479320070)) (node (lf 12953460911) (lf 1892455) (lf 3178869) (lf 12953460911))) (node (node (lf 79174434898054) (lf 35738222026805) (lf 134156727894226) (lf 16643981347)) (node (lf 3959644171) (lf 50033081294923) (lf 3293443) (lf 737366)) (node (lf 1515697) (lf 66526426882133) (lf 3244369) (lf 1515697)) (node (lf 92484965266054652776169490) (lf 13282160193960349040712) (lf 3383707) (lf 92484965266054652776169490)))) (node (node (node (lf 13355786375) (lf 1396146674501730326) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 14161207443) (lf 138551150198940) (lf 138555110105300) (lf 12214517814)) (node (lf 121508719730829) (lf 14832738445) (lf 3211559) (lf 128658296356966)) (node (lf 128654538793098) (lf 68725718605909) (lf 3162467) (lf 128654538793098))) (node (node (lf 2885902347) (lf 66524816023577) (lf 132507057873101) (lf 136349643374616)) (node (lf 3691175943) (lf 614467) (lf 136905573990584) (lf 133053390143546)) (node (lf 532505) (lf 50033618231379) (lf 3473719) (lf 532505)) (node (lf 96768768688294) (lf 63229100089443) (lf 3457387) (lf 96768768688294))) (node (node (lf 112159850864778) (lf 32439015923739) (lf 16175136944) (lf 136349911810076)) (node (lf 119309428007049) (lf 1646665) (lf 139104597278908) (lf 737347)) (node (lf 15503581351) (lf 14832836821) (lf 3547567) (lf 15503581351)) (node (lf 132503030849681) (lf 1612345848116297798) (lf 3252619) (lf 132503030849681))) (node (node (lf 97316511015053) (lf 68723570860085) (lf 2007157) (lf 105564793733166)) (node (lf 85232590957988797898440714) (lf 58829979607051) (lf 3482023) (lf 16107044950)) (node (lf 1908921) (lf 66526426882073) (lf 3424599) (lf 1908921)) (node (lf 133602945163411) (lf 16175145191) (lf 3506559) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 3825639475) (lf 16712081641) (lf 100065222246416)) (node (lf 96766755176584) (lf 68723839311901) (lf 68727329415221) (lf 11677769774)) (node (lf 102265051635850) (lf 1679437) (lf 3408159) (lf 15435874394)) (node (lf 58827831877675) (lf 16711885001) (lf 3359067) (lf 58827831877675))) (node (node (lf 13355901063) (lf 101167352135830) (lf 129758144315562) (lf 102264782405656)) (node (lf 86321931657363) (lf 4362575921) (lf 66527500640313) (lf 131953610063926)) (node (lf 8117414155484147122316) (lf 5302181903) (lf 3408175) (lf 131957099724906)) (node (lf 7315365933) (lf 16980353237) (lf 3424615) (lf 7315365933))) (node (node (lf 11476770955) (lf 12416639129) (lf 138554573168844) (lf 102265050841116)) (node (lf 83573018345606) (lf 1745097) (lf 68727329235005) (lf 12885606464)) (node (lf 417827) (lf 63227757748243) (lf 3359035) (lf 417827)) (node (lf 35737416622125) (lf 15705358563) (lf 3457393) (lf 35737416622125))) (node (node (lf 3154239499) (lf 103916399648939) (lf 1666395641519816786) (lf 639011)) (node (lf 972878684850651272) (lf 860233) (lf 8658067521) (lf 827470)) (node (lf 127005875364007) (lf 48934106587159) (lf 3342661) (lf 127005875364007)) (node (lf 1466419) (lf 127558852821158) (lf 3187075) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 7852204085) (lf 1925227) (lf 9664380944)) (node (lf 5570453523) (lf 95509714830349899516968988) (lf 112434676543674628493180980) (lf 133052584837166)) (node (lf 6241624093) (lf 761933) (lf 3522847) (lf 16643981402)) (node (lf 58827831861259) (lf 1117012018828214424) (lf 3490139) (lf 58827831861259))) (node (node (lf 10268844169) (lf 1515577) (lf 62129722712141) (lf 10201251864)) (node (lf 1237015) (lf 106115557171377) (lf 13872528070709319761976) (lf 105565599039546)) (node (lf 188431) (lf 7583948873) (lf 3522863) (lf 133057014022256)) (node (lf 25841409253391) (lf 16980353181) (lf 3178857) (lf 25841409253391))) (node (node (lf 13624270987) (lf 16711688377) (lf 7584194609) (lf 10469687324)) (node (lf 5972893719) (lf 47834058006599) (lf 14020102025498824769596) (lf 128655746220096)) (node (lf 30239724199943) (lf 6241820755) (lf 3506491) (lf 30239724199943)) (node (lf 62125695688721) (lf 860261) (lf 3424627) (lf 62125695688721))) (node (node (lf 5301985295) (lf 103366643761306) (lf 134706483716307) (lf 15704342563)) (node (lf 50031738724379) (lf 15638143177) (lf 3162371) (lf 16241279054)) (node (lf 1515687) (lf 1540279456911376406) (lf 3457359) (lf 1515687)) (node (lf 32439284424723) (lf 66528037642343) (lf 3416479) (lf 32439284424723)))) (node (node (node (lf 4765048839) (lf 30239992635415) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 14161191059) (lf 139101174472861) (lf 139104933028053) (lf 105565330604086)) (node (lf 121506572230797) (lf 15906480331) (lf 3260709) (lf 16107044965)) (node (lf 129204361715851) (lf 1558296054712582170) (lf 3342685) (lf 129204361715851))) (node (node (lf 1138699) (lf 66524816023607) (lf 68727060930605) (lf 128653061865496)) (node (lf 47832447000599) (lf 12953518256) (lf 136904835801273) (lf 126456320278586)) (node (lf 237585) (lf 1513252360850833424) (lf 3359031) (lf 138554706460786)) (node (lf 1360112928808026126) (lf 1810649) (lf 3359083) (lf 1360112928808026126))) (node (node (lf 86321394720907) (lf 33539064487979) (lf 16175169768) (lf 128653330300956)) (node (lf 119309428007063) (lf 98531217785703672605851654) (lf 139104664395965) (lf 138551351017536)) (node (lf 10847144912192639614982) (lf 14564368595) (lf 3350935) (lf 10847144912192639614982)) (node (lf 11879702673) (lf 57731273482311) (lf 3277173) (lf 11879702673))) (node (node (lf 95667109314694) (lf 35738222026797) (lf 134156727894194) (lf 16912449571)) (node (lf 6107127819) (lf 58829979623499) (lf 3326211) (lf 827478)) (node (lf 1450121) (lf 48934106603545) (lf 3162451) (lf 1450121)) (node (lf 92487031301390908245950482) (lf 13282196226605860028488) (lf 3408255) (lf 92487031301390908245950482)))) (node (node (node (lf 10134610055) (lf 1396146124410372118) (lf 130307900334251) (lf 85772107743256)) (node (lf 12013756563) (lf 138551351550108) (lf 2039929) (lf 12214550582)) (node (lf 846763051944411276) (lf 15906480269) (lf 3326247) (lf 131956831289446)) (node (lf 128655344099466) (lf 68725718605901) (lf 3260771) (lf 128655344099466))) (node (node (lf 5033385995) (lf 11511056563710617616408) (lf 139104127639757) (lf 138548666662936)) (node (lf 5838659591) (lf 680003) (lf 136904768684216) (lf 136351925076026)) (node (lf 532497) (lf 63227757764691) (lf 3506487) (lf 532497)) (node (lf 96768768688270) (lf 106993846205060452603936802) (lf 3342701) (lf 96768768688270))) (node (node (lf 112160656171146) (lf 1414163272303001642) (lf 132506990739632) (lf 138548935098396)) (node (lf 828746454143238280) (lf 598087) (lf 139104060407996) (lf 16241279043)) (node (lf 12282290311) (lf 16443449557) (lf 3178821) (lf 12282290311)) (node (lf 12953460881) (lf 1612345848116297766) (lf 3375481) (lf 12953460881))) (node (node (lf 792713258540826760) (lf 68723570860077) (lf 68727597867123) (lf 11677491246)) (node (lf 102814874558611) (lf 99740291179273090748661770) (lf 3514795) (lf 16241279062)) (node (lf 1908873) (lf 12691900403601361141784) (lf 3473751) (lf 1908873)) (node (lf 133603213598867) (lf 136904835915977) (lf 3539327) (lf 133603213598867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74e0e781d30cf9 0x74c30281cd0c15 0x1cee03181b283a7 0x14a22d2c5f50b49) (w 0x17d42ac473d8bca 0x156e280855a8e7f 0x178a3a0c0e904d9 0xf141f245e38bca)) (q (w 0x1d162fa85248e87 0x13823a3c3ef0951 0x17ca3a4c5030be6 0x16942ef474b8bea) (w 0x1d361f7874707ba 0x14622a3c5f50a8d 0xb0c0a585650b32 0x1d4627e85a88e9f))) (q (q (w 0x8b43a9c16f044d 0x1d2e3a585de8eab 0x1d663a3875789c2 0x143a292c73f0a49) (w 0x6540e1473f8a02 0x1d760a881b08eb7 0x1d7e06281650455 0x13823b0c1fb04d5)) (q (w 0x143427f87638bfa 0x1d9e0c581b28ecb 0x14c23b4c1ff0015 0x52c0fb85110bce) (w 0x14c611b821883ef 0x1d023b5c27b0559 0x10ec22b474184e6 0x15862ee85608edb)))) (q (q (q (w 0x16561d182c30b2a 0x1b023b7c16707cd 0x1aba3b8c6d70522 0x1dc63b88297052a) (w 0x15ba281c5030bd5 0x78415b47738b92 0x1dde2cd85708eeb 0x2a27dc4fb0a75)) (q (w 0x161a3bcc0ff0202 0x17bc2a445878bea 0xaca3bec5070ef7 0x17e4270429d853a) (w 0xeac1d382ca8eff 0x1e0e27e852a8f03 0x41608380090209 0x14fa083c5f50a6d))) (q (q (w 0x17942be453789fe 0x15e23c3c5090f0b 0x14223c4c5df0bea 0x17242fd478b89f6) (w 0x14ae270852b0f1b 0x1404297478f836a 0x1a7411b87008a5f 0x59c11647918d8e)) (q (w 0x1e562f785ec8f27 0xb0a27fc4ff0a19 0x13e428d47978abe 0x12c0e144f98296) (w 0x1e6624884bc8a37 0x5cc25f479b8716 0x9b4028826a8f3b 0x1e860ca81bc8f3f))))) (q (q (q (q (w 0x14e23d1c195084d 0x87c13087a58ef6 0x1ea624884768f4f 0x16223d5c3c50849) (w 0x1ebe2bd87ad8bde 0x1b523d8c3c508f5 0x1b523d9c4e709c6 0x1be23dac4e909da)) (q (w 0xfa23dbc6fd07f2 0x15fa3dcc15d07fa 0x1cf429d47bb8ea2 0x1cf60bc84be8a77) (w 0x1ef612182b70716 0x2441b1811b0159 0x1f060b383e88f7f 0x1f0e39083430e0d))) (q (q (w 0x1f1613d82790cbd 0x1f1e36483430da5 0x1f2632182870d25 0x9ba3e5c3ef07c1) (w 0x6fa28dc1930a36 0x5cc22e47cd8326 0x17f62cd85fc8f9f 0x1f4606181f9044d)) (q (w 0x171a3e9c2ef08b9 0x17d42db44fd89fa 0x171e1f6845c8b6f 0x152c3eac5e50b9d) (w 0x1f6621584588faf 0x172a3edc17d08b9 0x177c25745038a06 0x17863ca85e08b97)))) (q (q (q (w 0x13ba3eec53b036d 0xc28887df8bce 0xfb425547e18296 0x17362f785cc8fc7) (w 0x115a3f2c18b036d 0x8dc36747e78856 0x13bc00147e98e56 0x1e542e244ef89e2)) (q (w 0x171623e84cc89e3 0x149a3f5c47f08d5 0x15262a487ed8bde 0x1fbe11a82370c79) (w 0x1fc635f818b0d21 0x1fce33c82370cf9 0x15423fac151036d 0x11fc26745018a02))) (q (q (w 0x1fde0a883e28aa3 0x1fe602880530851 0x1fee026804f0851 0x10922e5c3ef0b95) (w 0x11f423447fd8876 0x20063d282188fff 0x1262401c43b09b1 0x1e9412f480586be)) (q (w 0x16f62e485bc900f 0x7c413048098a9a 0x20360c5841a9017 0x202620d880904c5) (w 0x16ea407c5ef0b71 0x119c20b85cf0bca 0x173e280825e8b77 0x16e2408c3fb08ad)))))) (q (q (q (q (q (w 0x179c2bb45b98fda 0xfb41ee45778abe 0x15ae2f3856a8fdb 0x1372409c47f0de5) (w 0x72c30b48158526 0x6a40e681cb8d1a 0x72e0e981ca902f 0x1b5240cc42d09a1)) (q (w 0xcc4368481b8472 0x207e2f285a6903b 0x1b44410c3310c15 0x115c0bc845a9047) (w 0x14ee29d81b0904b 0xb2a413c3870595 0x126c25c482986b2 0x20b61be84ac9057))) (q (q (w 0x20be25c817d0979 0x157a418c5bd0835 0x157e16180030fbe 0x1f7e0f481ef0fc1) (w 0xed2419c4d70939 0xaca41ac2930522 0x20e615a883782ea 0x20ee30883310e15)) (q (w 0x9c241ec1fb0459 0xcc437e483f83f6 0x210e1af84d89083 0xb62422c0330595) (w 0xd8423a484785d6 0x212e0fd847a9093 0x1d2e270874b0959 0x1eb42fb484d88fe)))) (q (q (q (w 0x21462708393109f 0x214e17a82fb0abd 0x111242ac3c508e9 0x11f425448578636) (w 0x10b420b485987da 0x21761fc845c90b7 0xcdc16185610ae9 0xd1419e855e8ac3)) (q (w 0xe241c182ca8aeb 0x171e0e285c690bf 0xe5a413c381104d 0x115a430c2f901da) (w 0x4dc30f485790ae 0x135422348638c02 0x8040b6826f08ba 0xf9c23a847b02c2))) (q (q (w 0xb6416382ed0696 0xfaa432c3c5084a 0x21a61f2886782e6 0x14c432886b878a) (w 0x241e284290602 0x11ec0cc820090cb 0x219600483c510ca 0x1602436c1e708f1)) (q (w 0x11f443645378a6e 0x177c29f84ad0436 0x15e42c085f50b36 0x1a0c169837d06de) (w 0x8e443286890162 0x1a322bcc6790c46 0x5fc0bb833108ba 0x21b6340802f0c0a))))) (q (q (q (q (w 0x190a437c78b0435 0x934054867d0272 0x1a4a438c0e501c2 0x21b443848738876) (w 0x15e400480c90706 0x8bc10d45798d02 0x16ac1ee83ed0976 0xdbc2c0859b0a7e)) (q (w 0x188a436c1e70cf2 0xb4c4368385016e 0xeec41783730d06 0x19e4249847508f2) (w 0x21cc346486d8d12 0x15e4438c4e909c6 0x2194340886d0d22 0x214c18783968af3))) (q (q (w 0xde41a288658aea 0x4cc1b7837100da 0x21ce0cc883e90db 0x58443ac3fd07cd) (w 0xf1423a8495088e 0x77c15b48778592 0x21ee413882e90f3 0x21fe164887d8926)) (q (w 0xf0c42983f107b9 0xcac27a85990b42 0x2fc05d812f0006 0x15bc436888185a6) (w 0x143c2c4857d0b4e 0x15742f785e50b92 0x17fc2fb85f90bf6 0x1a4434284e101f2)))) (q (q (q (w 0x19ec34082d310fe 0x1a1c330867f10e6 0xdc1a6840f08c2 0x15e443b86890d06) (w 0x220e14b82b290db 0x784442c241056d 0x125414f8447110f 0x1de40fd847904d6)) (q (w 0xdcc1dc429f8592 0x169c440836f1113 0x17e42b885810bca 0x1d8c27083a90b36) (w 0x1a4414f8685020a 0x14434082d310fe 0x198433f868310da 0xd3420784610d0e))) (q (q (w 0x15e443b8689006e 0x21c443e8690806f 0xde1648037053f 0x17bc2bcc5f709c1) (w 0x49c321486d8bda 0x132c26683a104e6 0x13842fe8580824f 0x9c243bc36f0bfb)) (q (w 0x21f63b4847b083e 0x1a4036837910c9 0x15f4099836f06e2 0x17bc2f2850f0b12) (w 0x17fc2fb85f90aba 0x1a1427080c101f2 0x21f433d868105a6 0xd3434386610cfe))))))) (q (q (q (q (q (q (w 0x1a24348800b0112 0xe7c2ba40898d06 0x1a403683790996 0x4cc1b783710bd6) (w 0x17cc28685810bea 0x3043b184e10b36 0x1a4c34082d30d0a 0x27c23c847d092a)) (q (w 0x1a24341808901d2 0x10ac34386610cfe 0x21fc34880370016 0x10a43b4819a8113) (w 0xb2414f450d88f6 0xdf42c0836e853f 0x30c3b186230b36 0x2c0fe80a5015e))) (q (q (w 0x29404c8754814b 0x1a44341868105a6 0x7f423c849306ca 0x1a2414f80890cf2) (w 0xdc005850d078a 0xde01b82c90606 0x132a044c2950c85 0x91c11540a590da)) (q (w 0xaca287c15f0a1b 0x17bc2fb48658522 0x159c16145ed8bda 0x21f60bd82b68acf) (w 0x188a440c0c110ed 0xdbc05780b30a1e 0x13842fc85e50afa 0x143e062850e9117)))) (q (q (q (w 0x222e445837d0c46 0x2041dc83a900bd 0x18403286050056 0xd1431188530656) (w 0xdc41b9837906fa 0x166c2b8858106de 0x222c33c80c10ec6 0x1a0434182d30d0a)) (q (w 0x198433f887f0d22 0x141a682c90d0e 0x15c63448037001a 0x58e223816310e9) (w 0xb241e28475092a 0x222c14f85709117 0x1e342d44037806e 0x15c61ee829f89c2))) (q (q (w 0x222e346878d87de 0x4ca2c0c59b0b01 0x223e05f888d80da 0x17b627085ed09a1) (w 0x66a448c1990ed1 0x17fa449c2010012 0x138413288958a02 0x15062ae8540912f)) (q (w 0x1576270821b0bfe 0x190a44cc0b70472 0x17242bf489b81da 0x5f415b489d86de) (w 0x87a450c45d113f 0x2cc1b748a38a82 0x13842fc85e50afa 0x222444048a58c46))))) (q (q (q (q (w 0x19ec07c8896914f 0x60c453867903f6 0x2292454c1e70852 0x229641783730716) (w 0x1a42455c5fb09c1 0xeec23888a50f1a 0x1a2434684e51152 0x16a644e85a88f1b)) (q (w 0x1e7405783e306e6 0x9241128227029a 0xeec4538679093a 0xb4c3c6847908f6) (w 0xc6c18b86810d06 0x10fc349868d09ca 0xdc165843d0d12 0x2244449478d8d0a))) (q (q (w 0xf941f3802902c2 0x11ec214849d0802 0x10fc3c683c508ea 0xde01b82cb062e) (w 0xb2c413835b105d 0x22463ab84ae8f1b 0xeec449c3ef07b9 0xdcc41784770d22)) (q (w 0x169c093836b08fa 0x17d42f285eb0afa 0x25c27085f30bf2 0xd2c34980a10146) (w 0xb2421f831b063e 0x1a3401b833b0856 0x1a0c34082d30d0a 0x5d411541278d12)))) (q (q (q (w 0xd5c1ac83b8913b 0x49e01b81270596 0x1a44349843f0f19 0x1a34093887109ca) (w 0xeec2b84127806e 0x229612082248f1b 0xe62454c5fd06d5 0x2ec429832b0262)) (q (w 0x15f42b78371017e 0x17bc2f285c90b12 0x15be2fb85f90bf6 0x1a44454837909c2) (w 0x19fc34082d3105e 0xd3419d86870cc2 0x1a0c342835b06ae 0xdc093843d0596))) (q (q (w 0x20bc34845c98d12 0xd5c1ad85c910e2 0xdc093843d0596 0x172604e8226824f) (w 0x10041f3816f097d 0x21c60b083e68bf7 0xb62454c0c10435 0xf94014c3e70052)) (q (w 0x98a457c3ed115b 0x99c10048b181f2 0x58c23b842909ba 0xb241ad83590606) (w 0x1c013822b0696 0xb640b9817d000a 0xf144348037115a 0xfe425c4037824e)))))) (q (q (q (q (q (w 0x22ce1fe88ac824f 0x99245ac49109b1 0x92c11548b781f2 0x1a4c3c088b49173) (w 0x11f426548bb89ca 0xf741b9844b105e 0x17cc2fa85eb1102 0x13842fc85e50b4e)) (q (w 0x22fe1dd83dc917b 0xf0c45e839b114d 0xb0c2b285990b42 0x15f41b8833d065e) (w 0x30427085f90bca 0x188a453c2d3081e 0x23061b788bd8166 0xe5a461c3730716))) (q (q (w 0xbcc33d88c581f2 0xf72463c4231096 0x132c46383bb0896 0x17d42f5867905a6) (w 0x17dc2f785890be6 0x231e2fc85e50b4e 0x231c464c39b0771 0x15f4461882f08fa)) (q (w 0x229c27085f90bca 0x198433f868105a6 0xb2c18384610d0e 0xdc34688bb0d06) (w 0x22d2453c6850d12 0xdc45386930756 0x159416148a78596 0x11f41dd8474918f)))) (q (q (q (w 0x177c2d3874707ba 0x17cc2fc85f50bca 0x11d22f9c3ef09d2 0x17cc27045f5893a) (w 0x1d5c25445f389d2 0x16841e185709197 0xdd416185650b32 0x1a0416985f306f2)) (q (w 0x118434386610cfe 0xfbc2748307081e 0x1a0c344868d0d22 0x115a2b2c2cb114e) (w 0x22433d4571880e 0x2092044c0f901da 0xb0a2b2c565006e 0x166c2c745778aee))) (q (q (w 0x166e43f85648b1f 0x1a322f9c89509c1 0x222c344487f8eb2 0x21fe43f86889117) (w 0x108c44ac0550605 0x17cc13048a7884a 0x1a24449868c8be7 0x233e1d384d8919b)) (q (w 0x138c34988d1892a 0x222e169888a91a7 0xeec41286890d02 0xb243418691114e) (w 0x15942cd869111a6 0x9cc1584565806e 0x138442783948b37 0x234e148826c909f))))) (q (q (q (q (w 0x66a46ac78109b1 0xb2444a48d784ce 0x236625883b8912b 0xc5426f85f5115a) (w 0x235c23a88950596 0xf1423d842300aa 0x159601b85650f56 0x115a44ac3ed0951)) (q (w 0x3b41ca48db87f2 0x13842fb85ef0b12 0x17be11386788b13 0x8922fbc78906d5) (w 0x1a4246ec227004a 0x181245dc8bb09d2 0x11cc45348df80ca 0xf72470c565006e))) (q (q (w 0x15f42d3836b05d2 0x13842b785f90bca 0x11dc1dd868105a6 0xb2c1a6835b11c2) (w 0xcec34386610cfe 0x1a1434486830aca 0x15f604a80ac8adf 0x20ca0e5c2a10395)) (q (w 0x5140c845a786c2 0x179627487468323 0x123a1fac3cf07e9 0xaf417f448f87a6) (w 0xfde1e783f685ff 0x7d2246c3d30919 0x50c0aa41f5828e 0x10e61e8843882ab)))) (q (q (q (w 0x55a1a4c2bf0691 0xaec16b41578286 0xf060a483c085af 0xf0a1dfc149077d) (w 0x13a43a643c38292 0x7de0a381f68bf3 0x15d23a3c2bd10a5 0x13d40014575857e)) (q (w 0x13de27b800289eb 0x52a001c4f30005 0x144c0a544f38a22 0x144e28a814a8a23) (w 0x52a28ac5170295 0x158c161414b8a32 0x13862ff84e08587 0x15a228bc5e70b39))) (q (q (w 0x17a428845198bce 0xe2ee80028a23 0x167a289c5dd0a25 0x17042d845638b82) (w 0x14562e085148ad3 0x13d2161c5c10585 0x166446344f58b32 0x147e2ab851e8b33)) (q (w 0x1552291c5570a45 0x155c27b45558aae 0xf0616083c089ef 0xf0a1dfc2c1077d) (w 0xf341e043c38582 0xefe1e683be8783 0x1daa1e1c3cd0785 0x1eec1ee455789ce)))))))) (q (q (q (q (q (q (q (w 0xb4c1dd80b706e2 0x1a0445386230cf2 0x12f41f68251048a 0x139c348867d0972) (w 0xd5c19d856f09c6 0x235434986890d06 0xdc2b282cb06b6 0x1a4441288cc8adf)) (q (w 0xf741b983ed0972 0x1dfc3c2881f06d6 0xcec01b84770776 0x16622cec6890aca) (w 0x19e22cfc37906ea 0x4c419542298452 0x1dcc2d8c39906e2 0x1dfc45587ad0f0a))) (q (q (w 0x17dc2f245c18af2 0x108c17985c08bbb 0xcec01b859d08de 0xb241a580a30d0a) (w 0x1a0416985650ade 0x1a32237c6890d06 0xdc23788bb104a 0x15be051834a88df)) (q (w 0xd2c00382d910cd 0x15445683030592 0x11bc1e287ab0846 0x12aa237c0370aca) (w 0x177c22984cd0546 0x15e43a484fd0f2a 0x1eb42bc42a39156 0x179617c88508b3b)))) (q (q (q (w 0x179e1a580a308ed 0x1d3a2f4c2e50e9d 0x1440ce43f187e2 0x17fe04e87548bef) (w 0x2843a6c19d04e1 0x1d242ac476b8012 0x133c3a083948f77 0x15e42f587ad0e83)) (q (w 0x96c20d48338e92 0x12b43c4836c84b7 0x214607582608f13 0x17f4429c0b306d9) (w 0x231e2cf814a90cf 0x1a34466c4411049 0x21261ac884891c3 0xd6e23b835b08f5))) (q (q (w 0xcec23a835f0771 0xb4c17c88490b82 0xeb4430864291c7 0x239634286810736) (w 0x188a473c76b0695 0x2cc0a686911172 0xf842548679015e 0xb94173888106de)) (q (w 0x11f4034806d0aea 0x1d442c084750656 0x1d8c19d85df0ee6 0xc1c2e087491156) (w 0x198434388e30596 0x1a0416982f9078e 0x1a2c34286890d06 0x138c34848b988de))))) (q (q (q (q (w 0x238e24a84930d26 0x238c23a83570771 0x11bc1e382cb1092 0x79446f48e99172) (w 0x116c33e88df8656 0x163434684e70ee6 0x1e0447288bb0d26 0x1a2c34282f90636)) (q (w 0x1a0c34082d308de 0x163645c88e90d12 0x127c27488e10be9 0x1dcc46f48e18592) (w 0x230c258857f08ba 0x139c346867d0772 0x1a44248869309ca 0xbe41e3847511c2))) (q (q (w 0xb4c237868b0d0a 0x23a434486830d02 0xe622c6c58d1172 0x30407c83710f5e) (w 0x17fc3b586790cf6 0x163419d834b0146 0xbe416988e90592 0x1a2434186810d0a)) (q (w 0x115a2c6c46f0d16 0x16f445545ff888a 0x1a2c346885b1173 0x238622188ce91bf) (w 0x21a2474c28509f1 0x124c09348eb859a 0xb54167855e91db 0x23c62ce886091df)))) (q (q (q (w 0x23ce1cd83a90c86 0xee247ac3a110c1 0x1a1434082cb11e6 0xe5a479c46f0d16) (w 0x3e413086930992 0x7ec215867b119e 0x1eb44078679082e 0x79c2bc88990ef6)) (q (w 0x11e431186910776 0xe0c413835f08ea 0x1a1417c88f306ae 0x1a2c16586830d02) (w 0x167447248cf88de 0x23c61d088f091cb 0x1a2a479c3bb115d 0x11bc46783b911ca))) (q (q (w 0x17de2fb826c91cb 0x13dc2d148f784d6 0x67247dc3c111f3 0x13c426648fd809a) (w 0xcec16685c089e3 0x237c1dd85f510d2 0x1a2c17c86830986 0x22b41dd88de91ff)) (q (w 0xc9c46144b7896e 0x1d8c27f85810266 0x3e41c586230166 0x12dc15982910cf6) (w 0x1a2c478864305f2 0x233c164868111fe 0x1a0c472846f0b1a 0x12de09e867c864f)))))) (q (q (q (q (q (w 0x23fc1c58623064e 0x233c164858d0d02 0xaca193c8e508de 0xcec23c48c3849a) (w 0x9841cc81e711bf 0xa4433d849d01f2 0x1dec3d688c304e6 0x181247fc38f0af2)) (q (w 0x79431189018276 0xbe447f885d0716 0x239434088f10c86 0xc9c46782c90986) (w 0xc9e237868b0b1a 0xfb4478c14d07d1 0x2204257821d059a 0x1fce33c87f30182))) (q (q (w 0x11e247fc2cf0ae9 0x7ec4738903893a 0x79c19d890291cf 0x3e413d82610732) (w 0x13ec3f988e70cf6 0x1dfc3bd87ad0bbe 0x130c34885790e92 0x188a473c67d0d06)) (q (w 0x239c1c58905827a 0x1a0417c83270cfa 0xb242c688e506e6 0xc9e237868b119e) (w 0x81c0c3c1870e9d 0xfcc1308263069e 0x12a433d83970732 0x9cc14980890e96)))) (q (q (q (w 0x1a1c46a84df08fa 0xeac18386610cfe 0x1eb43bd869105f2 0x1a4c3a485df0af2) (w 0x1a2c34088cf064e 0x143c33c420788de 0x21a416688471102 0x81c21584170776)) (q (w 0xb242c68373071e 0x15e440782f90d06 0x11bc3458681119e 0x216422b42078d1a) (w 0xdcc103844111aa 0x177c34883ab0772 0x233c19386930e92 0x52c2188416840f))) (q (q (w 0xd3c45685990776 0xe6411d83ed07e6 0x2243a584a9072e 0x1a1c46a84df08fa) (w 0xc1c2c686610cfe 0x1eb434882f90756 0x1d242ef8579101e 0x1a0446783270d26)) (q (w 0x81c33e846f0d16 0x21a428788468113 0x22421584170776 0x16341b9838f0fe6) (w 0x1a4417c86830592 0x1d242ef8579101e 0x1a2c340877f09f6 0x1a34103846f119e))))) (q (q (q (q (w 0xc9c34983ab0772 0xc9c34988cd119e 0x4d43214089919e 0x188c25b8207852e) (w 0x124426e83b90716 0x1a4c46783ab0112 0x10b42f64089864e 0x215a193c68b0d1a)) (q (w 0x8bc2cd44b787f2 0x22604486848b37 0x138c34688ed0d21 0xd741d3869309ca) (w 0x215e1c088ec8fe7 0x1394271868d0d22 0x233e42f83b890b3 0x13ac33e82070c46))) (q (q (w 0x11bc47088570d22 0x1a4c47187f309ba 0x163404482cb10b2 0x138c25b86908fe7) (w 0x1e0445d86930d1a 0x1fcc2c6846f0636 0xff422b446f8112 0x13a4349868d0882)) (q (w 0x2243f9858d09c6 0x215e1c583b8896f 0x124426e82070c46 0x139427686930cfa) (w 0x12dc348846f0112 0xe2c09d8622840f 0x19f40f286050772 0x115c220869309ce)))) (q (q (q (w 0x81c34683f910ba 0x1fcc2c684b70d22 0x132a044c46f0112 0x1ebc1b642078856) (w 0xd0c1be80b3072a 0x12de21588a688df 0x17ac23384cb0776 0xe542c585870faa)) (q (w 0x1e2605b87888f5f 0x16223f9c22f0565 0x190c1cd86830686 0x1a3c16586850752) (w 0x104426545898112 0x10463ca839308ce 0x11aa42cc465099d 0x20cc2e6885d83ce))) (q (q (w 0x21a434448338af2 0x16262c483b89177 0x219a471c0210015 0x239e31188e586e6) (w 0x1d1a3c4c2390f11 0x16642d948ed859e 0x119c47984a88b67 0x1a0c1a188e491e7)) (q (w 0xe0c31180890d1e 0xefa2c4c2cb0b12 0x16f42bf48e591f2 0xb4c1de836b082e) (w 0x22ea47cc34305f2 0x1a1245dc2cd05a6 0x10d43a745898b12 0x9cc159474f886e))))))) (q (q (q (q (q (q (w 0x24260748122920f 0x125c485c44309b1 0x243e16983dc921b 0x9cc3e488c30cf9) (w 0x188c2c385eb099e 0x3b423f846f072a 0xeb43c086430d26 0x1a3c1a185890736)) (q (w 0xe841ca446f8112 0x11bc1dc458781da 0x11be34286910d06 0x1f2607481e704d9) (w 0x2aa488c2430565 0x244e09481250126 0x1dfc3ea85e311e5 0xfb4465487f90fe))) (q (q (w 0x232e23f843d08ae 0x178c16988f30d11 0xbe43bf85c10faa 0xd0c43f88cb0d16) (w 0xdcc34085890d06 0x1a44044868f08fe 0x1e1445d836a90ff 0x22421f83cb0efe)) (q (w 0x126426c48bb8b12 0x1a0c1a188ba9197 0xb2446580890d1e 0x1a4c2c483ab0112) (w 0xdcc342868110fe 0x15dc1a4446f88de 0x15de036855e8693 0xec61d883b30595)))) (q (q (q (w 0xe4a1d9c33b0725 0xcec43fc42305e6 0x210a45dc565078a 0xe62421c8cb06ba) (w 0x10b426548f381f2 0x245e0f282b4922b 0xf1445d82c5114d 0x24660f2845c9177)) (q (w 0xcaa48dc3c50be9 0x247616a836f001e 0x123a48fc3c50845 0x83e25484af041e) (w 0x83a490c1610455 0x145c1f285d507da 0x17561dd86890782 0x17ba1fac3f50951))) (q (q (w 0x2bc23581e7042a 0x16841df45ef845e 0x249618c80809247 0x249e189830b082d) (w 0x2022f7c5ef06d9 0xb1c2b249298096 0xbc0c045659236 0xdc16284469257)) (q (w 0xbb41f34037923e 0x135c136492d87d6 0xc54453492f88f2 0x24ce1e2891f1263) (w 0x1db249ac20304e1 0x79c10d493785de 0x24ee080826e9273 0x219c311493d8332))))) (q (q (q (q (w 0xdc2433c3730712 0x7cc3a382d3017e 0x119c2358399077e 0x15e43c287d50f5a) (w 0xe742cc85a10efe 0xb7407c87af073e 0x19fc343846f058a 0x1a4c23f840f0cc2)) (q (w 0x1a4434186850686 0xbe447947af8d1e 0x1eb4342834311e7 0x1a0c3d7868b0af2) (w 0x12aa3d7c67b0d1e 0x222c344493f889a 0x25060b6845c9117 0x250e1e283fb125a))) (q (q (w 0x23061b983891181 0xbd417d888f0ae9 0xe6c447c397072a 0x1e143d688c10772) (w 0x13843bf85790e7e 0x3e44a1868905a6 0x19ec34186610d0e 0x1ebc044868505ba)) (q (w 0x251e1e385f4928b 0xe644a4c33b0be9 0x17fc1fd80f9078e 0x1a2c17c85790f5a) (w 0xb1c162867b128a 0x251634287af0112 0xdc2b282f30765 0xe4c17a859e8767)))) (q (q (q (w 0x16842fa833b06d6 0x222c16983bb0786 0x1a1c20783b30d12 0x118434186910cfe) (w 0x1a143d78089058e 0x15e43d6877f0f0a 0x96c1cb494b928a 0x1a2c19382f9085a)) (q (w 0x1a1433d86931296 0x1a342bc880f0f5a 0x241a5425b928a 0x222c01b85650606) (w 0x1a0c348840f0786 0x251416382c508c2 0x1a1c1ce85990b42 0x1a4c12d839f0cfe))) (q (q (w 0x1ebc04482dd0d0a 0x96e1dd8948806f 0x3e417c885b0732 0x1eb440780370d16) (w 0x1a144a2868d0af2 0x19ec3d78089058e 0xe6c41940378d26 0x159605f8746864f)) (q (w 0x11bc43383270771 0x1a3c23f86850686 0xdc34186930d22 0x19ee169836a864f) (w 0xcec33fc1fb1205 0x1a0c440836b0cf2 0xe4c07985648f5f 0x115a2b2c39506e2)))))) (q (q (q (q (q (w 0xf741f684a1040e 0x159419d85f50776 0xee41cd87af06ea 0x207c3d687951182) (w 0xb4c3bf85790f0a 0x1a4433086870d12 0xb1c01b86830d26 0x1a14193808905ba)) (q (w 0xfec4a185fe840f 0xc9c04482c5040e 0xc9e051876a840f 0x1e141b985ef1099) (w 0x17be23f877f0faa 0x1d3a3b5c7430d11 0x1344267848b0912 0x179412d885a8f5f))) (q (q (w 0x96e2bc880f05f2 0xeec433c447114d 0x96c34583b31116 0xee41c489049207) (w 0x20ca482c67d08de 0x1a3a419c47f0686 0x24141cd88331206 0xdc34186930d22)) (q (w 0x81c34685790f5a 0x11bc16382c50d0a 0xd0c2f783b89207 0x216a2f7c6850d26) (w 0xd1434583bb0e8e 0xdb43a183e5067a 0xb4c16a80b30d12 0xbac17788c10c46)))) (q (q (q (w 0x198434383730712 0x17bc34783b905ba 0x1e1434186930d22 0x1a342bc880f0efe) (w 0x17be342846f040e 0xfbc1dd84b708a5 0x1a2c1d986891116 0xad434781c504b6)) (q (w 0x17bc1cd88351066 0x1a0c34986911206 0x13f42bc87ad006e 0x1a14103868d1156) (w 0xde23782c7058a 0xacc07287bf01cd 0xb141fd85fe840f 0xece22088ca84b7))) (q (q (w 0xdcc1c488bd06d9 0xebc44d8394896f 0x163c25b83b90736 0xdc23787630b02) (w 0x1a3c34286830686 0x2d428f815488df 0xf841b785a30472 0xfbc16983c3095e)) (q (w 0x103c3a186891116 0x1e1423784610d22 0x1a343bf85e3103e 0x5560fd8224816b) (w 0xfb434482d5117d 0x1db445d87470846 0xcf41a282f30876 0x21841ca83970d16))))) (q (q (q (q (w 0xe6c1d7864301da 0x1a0c16e86610d0e 0x105a28fc0890d0a 0xb4c21582f90baa) (w 0x230422b868b067a 0xbac1778937096e 0x203c28f83b906e6 0x1e1440f85e30f5a)) (q (w 0x130c348877f0af2 0x224342868308c2 0x4ca28fc03708de 0x15d407b85ef80d2) (w 0x1d1c3458417085e 0xb4c16a80b50baa 0x188c19e834506d2 0xbac17784b71182))) (q (q (w 0x198434383730712 0x118401b84c30d22 0x1a0c237808905ba 0x1dfc2f187850d0a) (w 0x1d8c27f8579101e 0x223a05ac51f0d1a 0xe6c1d7864301da 0x1eb427f80b50772)) (q (w 0x198434385790ec6 0x11bc04482dd006e 0x2b201bc6850d06 0x24607280e70122) (w 0xd2c070857d125d 0x1400380270206 0xb1c01882f105b6 0x108c18d8446816b)))) (q (q (q (w 0x12de290819088df 0x115a28fc2050459 0x2ec1b845d5887a 0xbac45645ff868e) (w 0xe1416542eb87ca 0x1a42bb4385871a 0x15de1b0882a871b 0x20aa3dfc3f9024e)) (q (w 0x20aa419c2c7080a 0x944159486187fe 0x223e12884be9117 0x9ac137809f0405) (w 0x1dfc3ea84669137 0xb4c1de87ec917b 0x23060ba845c917f 0x17ea481c1f90459))) (q (q (w 0x241623e84670776 0x1004497c249097d 0x11640ba84be926f 0x3924a1c43b080e) (w 0x232443f4945805e 0xfe41e487630b1e 0x1624164843d1056 0x1a3c1a180371066)) (q (w 0xb242c4487f8d0a 0xc6c1dc4949858e 0xcbc19185649297 0xd0c1c986610d0e) (w 0x108c1dd8467090a 0x252c1a1839305e6 0x23242c788610b12 0x1d8c2c0877f0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c43f868d1292 0xc8e3478685006e 0x12142b2c32f0e8d 0x10ac21148618996) (w 0xf84045801310c2 0x1a241e482d306e2 0xe541c982f30646 0x16042c7881f1192)) (q (w 0x1d243b1877f0bd6 0x21fc415868d07da 0x252401b86610d0e 0x1a1434783430d26) (w 0x241426c40138d06 0xc8e2c48781087e 0x12e22c4c3bb114d 0x1f5419183ff120a))) (q (q (w 0xd0c00980370efe 0x19e2009c6850d1e 0x8a2191c623016e 0x12cc23581e7042e) (w 0x20bc0a680af08fa 0x8a61f683e10686 0x12fc12482530645 0x207c3ea83710452)) (q (w 0xb4c3b1877f0b02 0x1a141a180130d12 0x4e34180370d1e 0x1792114c7810771) (w 0x1a1434783431192 0x4e34180130d16 0x19ea191c027108d 0xe2c47346618686)))) (q (q (q (w 0x4c01b86830686 0x1982009c6850d1e 0x1f543bf46618bfa 0x1a1e0fd826c8cf3) (w 0x1daa430c75107b9 0x11d23b5c2cd05a6 0x102c04445e78bce 0xf7243fc0370026)) (q (w 0x1dac45d86890b12 0x10ac216844b0d16 0x17ac2c7881f0996 0x1a0c3a487630efe) (w 0x11f434982c50d0a 0x2241c3887f0972 0x12fa2c4c0370026 0x21fe202876b9182))) (q (q (w 0x2241c385890d1a 0x23222c4c0370026 0x4c0448037070e 0x1e342f345898b12) (w 0xfb44a4868305a6 0x124425c83ff0d12 0x4c04483870b12 0x4ac1ca4013806e)) (q (w 0x1e5c2b582fe806f 0x162648682ca8ad7 0xdb41b5801505ad 0xb2c21f88ca85af) (w 0x239e0e884f89177 0x1232482c2450565 0x179a486c5990bb2 0x12c42f3494988fa))))) (q (q (q (q (w 0x253e0ff8270929b 0x12da414c3151051 0x16642ec44b78006 0x25462c085d08bb3) (w 0x110a1d9c2c90765 0xd0c1b649538592 0x255e1a1836a92ab 0x172a4acc76904d9)) (q (w 0x1e0445d45cb8e92 0x256e26985e69177 0x1a2a009c0130d01 0x209c21e868311f2) (w 0x1a44272868d06e6 0x13624aec42b09c6 0x5e415b495f887e 0x258e280826292c3))) (q (q (w 0x110422b84b109b1 0x259e12784be92cb 0x93c15b81df1201 0x1a22480c4ed0cfa) (w 0x17544ae83cb05d6 0x209c340840708ae 0x22434789010d1a 0x4c1c58623070e)) (q (w 0x25744b2869292bb 0xe2c31189010d1a 0x188e00983b7104e 0x2244218455113d) (w 0x78422e445585de 0x19f43468455113f 0x138c27584e90d26 0x4c1db86230d22)))) (q (q (q (w 0x93c4b044558d0a 0x259c00984ed0cfa 0x4c276867d08aa 0x240622a83b88c47) (w 0x12f44aec3610935 0x1014480858d049e 0x139c33e896707f2 0x1a3422a80130d26)) (q (w 0x163c2d849618c46 0xf742d587770b02 0xd0c34582f9077a 0x1634169868f1286) (w 0xfb41fc84050d12 0x258434286830d02 0x1dac22a86230d1a 0x163622a86230d1a))) (q (q (w 0x11541dc84090f01 0x13a434684e30d26 0x1156009858d0d22 0x246432181370c09) (w 0x1a3422a8901075e 0x13ac27486930cfa 0x4c2c6869109c6 0x11561af849a8027)) (q (w 0xc6402e458d8976 0x16c619886a68b57 0x1aaa302c1830365 0x6541384623847a) (w 0x1a161e284288c87 0x1d3a344c7bb0aad 0x71c279468b87e6 0x3cc07b84f48d1b)))))) (q (q (q (q (q (w 0xeb41d482ca8d23 0x71e0e3814a8d27 0x24061af835708e9 0x240248cc0730381) (w 0xd5c1a54943878a 0x25a60cf81c292c3 0xf9a2eac5d5104d 0xc5c181496b82ba)) (q (w 0x83a4b6c429084a 0x93415b420f8bb2 0x9b24b7c1df0bb3 0x3fc091497183fe) (w 0x5dc0414973852a 0x24c09449758102 0x5fc0434093824a 0x25e6223891e92ef))) (q (q (w 0x250c17582ef0595 0x5740de4943878a 0x9bc04f826a92f7 0x25fe139826292fb) (w 0x11a22bbc5770971 0x14bc0d9498183e2 0x261604d800a9307 0x13324c3c20108f5)) (q (w 0x59c11544338866 0x15262a482629313 0x106a400c80104c1 0x25fc26f45b98b72) (w 0x262e0a987e092ff 0x11aa4c6c1cf0c11 0x13c4229498f83e2 0x12fc25e83ed08fa)))) (q (q (q (w 0x11ae2e6846a89e3 0x8624c8c52f0361 0x14940d8499383e2 0xb041e687e08a4b) (w 0x15640838218932b 0x266626b849a932f 0x266e010802307d5 0x97a2f0c5e10999)) (q (w 0x179a4cec1e904fa 0x20bc480899f8922 0xc5c21449a18922 0x18c3064317884a) (w 0x268e042806380de 0x1e3a295c52b036d 0x3041b6478f82a2 0x269e02d8086934b))) (q (q (w 0x12ea4d4c9010bcd 0x13b439949ab82ea 0x26a64d4882e935b 0x1bb438f82d30655) (w 0xc5c2238424935f 0x173e2e784e09363 0x1bc36249b384f6 0x18640ed86d2936b)) (q (w 0x26e619886ba936f 0x6fc0de804b11c5 0x1262471c26f12fa 0x26ee26f84db06c2) (w 0x12722f0c5e10955 0xb624dec47706b6 0xf141f549bf925a 0x1b3416986c69383))))) (q (q (q (q (w 0x27161e283e69387 0x271e0ba816f0379 0x11624e4c3590695 0x204c37749cb8876) (w 0x2736169869a9027 0x273e17d82f50ae9 0x18e24e8c31b0885 0x6544b649d38662)) (q (w 0x237e23e88de93ab 0x180c4ebc3310cb1 0xb1416383b493b3 0x277612782b693b7) (w 0x274626d89d109b9 0x24624efc2930569 0x1cc0dd49e182b6 0xab20adc1d702b6))) (q (q (w 0x940e041bb932e 0x278e4c28997803e 0x12ea4f2c22b044a 0xd7c3ce49e782e6) (w 0x17a24f3c9e70936 0x132c0d2820d061e 0x17a62728453099a 0x27a60e0804d033d)) (q (w 0x27ae0ba816f138e 0x7344f6c3ef08a5 0x5bc0b682b893df 0x11661fc84588573) (w 0x10624f8c2f9072d 0x10041f349f38316 0xf9c0bc81c093eb 0xb64003834a93ef)))) (q (q (q (w 0x1e261be878893f3 0x27ee21e83fb0595 0x189a4fec2450449 0x18924ffc6bf06fa) (w 0x12fa500c6ab06fa 0x7544424a03848a 0x281e17c872c940b 0x6f2281c5030999)) (q (w 0x26c1024a09809a 0x702505c22b044a 0xc7c02e4a099412 0x48c09484df008a) (w 0x25544a8846c941b 0x5cc0e049518686 0x5741e34a0f82f2 0x9bc0c989849423))) (q (q (w 0x148c2b64a1384da 0x15b61b089988a47 0x15422d5c0490b55 0x139440c455189c6) (w 0x26560a489949033 0xd224ccc4e913dd 0xf4c4864349857e 0x15ae15e856a921b)) (q (w 0x21323acc4e90eb1 0xf443a7484d89c6 0x1a2e1e7868a8e9f 0xfc24c5c1431315) (w 0x138c15143f1879e 0x13c627284f08547 0x26ca05ac0b513b5 0xf1401449b389ce))))))) (q (q (q (q (q (q (w 0x27a40de40298e86 0x285616983e093df 0x1c9250bc5a30785 0x8aa50cc6f305a6) (w 0xcc430d4a1b803e 0x14442a2823e943b 0x108c02a819a8a8b 0x5b45054055884a)) (q (w 0x26fe4df83ea943f 0x1c0a510c2f90731 0x1072511c6ff08fe 0xc7c02f4a2585f2) (w 0x28a604c826c944f 0x5544de8161078d 0xd0c2334a2b83f6 0x28be204845c945b))) (q (q (w 0x1bba518c28b0295 0x180a519c6190662 0x6e41584a358662 0x28de23f86aa8373) (w 0x1a7251cc0b312a9 0xef44494a019402 0x28f61f784aa9477 0x9c251fc0a108f5)) (q (w 0x89a520c2270132 0x290e0fd8155004a 0x2552522c27304d5 0x254c24c4a4786fa) (w 0x286a4a9c9d11376 0x7ec24d49bb8042 0x286e0fc8a4093a3 0x1d6a520c1f904d5)))) (q (q (q (w 0x59c1124a498ff6 0x29360b089be9497 0x293e271886d0aa1 0x237e1ca88df099d) (w 0x1d8c3a4858f0bd6 0x16362c68a0294a3 0x784501c3fd08b9 0x12ec22a84be94a7)) (q (w 0x295e127840114ab 0x12ea103c177040d 0x7c410d4a59849e 0x7c4281846894b7) (w 0xcaa281c4e704f6 0x1eba52ec7630eee 0x297e27185790f2a 0x8aa193c32708f1))) (q (q (w 0x298e1238a6182b2 0x299637481510d35 0x1d9a533c0eb0ca1 0x117a2dcc18b0b72) (w 0xacc20384bb09aa 0x124425d4a6983c2 0x20260c5880894d7 0x299a2d9c5b307ed)) (q (w 0x101446a4a6781f2 0xabc22f84b314db 0x12cc26d445f94d2 0x117e534845f08ae) (w 0x12e4269c4d30771 0x29a622f8441104e 0x209c53484050451 0x18ba202c45f0882))))) (q (q (q (q (w 0x99222fc0c10162 0x6fa3d2c21b0f4a 0x67e0028021033e 0x117c31280b30d39) (w 0x26464c884e094d3 0x22aa537c1f10e69 0x1bc1954a7189ca 0x87253ac2d314e7)) (q (w 0x5b40e14a778182 0x149629282ac94f3 0x29ee04581ef043d 0x97c130803d0321) (w 0x29fe18f844694fb 0xec24b3c40112cd 0x19c27a43b19022 0x263e1a1898e9023))) (q (q (w 0x205e40b81d30da1 0x1d9c35281510e39 0x139c3444a81836a 0x13b427587308d13) (w 0x2a1621689f29507 0x2a1e32783ad10bd 0xad2544c13d0c69 0x7ec23c4a8b83b6)) (q (w 0xa0e14188e8951b 0x23a60b580c50455 0x13e2547c4611415 0x3fc0054a918466) (w 0x114c25184cc81ff 0x12ac26284529527 0x2a5e49682ca952b 0x260637f8a231301)))) (q (q (q (w 0x1bd214fc29f07bd 0x3e437a4a9985f2 0x1ebc18785669537 0x122c24482e111ce) (w 0x178c44984ab095e 0x15e43bf87510f2a 0x2a761f7827b14e2 0x1f3254fc197037d)) (q (w 0x266c4df47cd80e2 0x2a860b281c09337 0x54437c83c510e9 0x3d42774875829a) (w 0x1bd43bd88b09547 0x139c553c579154b 0x2aa60c186c704f6 0x1aca555c3f90975))) (q (q (w 0x10f422d4aa99552 0x2abe1c584bc955b 0x42c0908a8701c5 0x27d60ae89f49563) (w 0x3ac3274ab3878a 0x1bf43db845c956b 0x258e4b184e0956f 0x133255cc1390c9d)) (q (w 0x7142ab486d90da 0x13342f8855b08ba 0x11dc1ad847d13f6 0x139c3d583c50856) (w 0xfc41ef49fb84f6 0x5340f4839f073a 0x3e40de85f314a2 0x1bd43a881c50342)))))) (q (q (q (q (q (w 0xeec4558689154e 0x1c0433486db08ee 0x139c13d89fb0df2 0x13341f687d887e3) (w 0x177c2f581c50956 0xfc423e87490d12 0xfc6380827b09ce 0x1be42738a9d0d11)) (q (w 0x1bf44de83bb078a 0x1b6c380879107e2 0x130c34e86690dee 0xe2c41743f18d8e) (w 0x12fa3ecc13d0c5e 0xe6c42b49fb880e 0x17ac09e84cf0c5e 0x139c3ec847d0e92))) (q (q (w 0x1bec36383f104f6 0x17c42a0899287e3 0x1784266850307b2 0x130c38087911446) (w 0x1bfc363827b09ce 0x139c3a443d98d3a 0x17ac46484d08a07 0x9ec27388270a06)) (q (w 0x109421583d90856 0x1b1c37c83c9062e 0x17cc095855c87b3 0x1b1c13d84e70a07) (w 0x178634e86ff03e2 0x148423487d714f9 0x10dc21285130776 0x1d242f584cd0856)))) (q (q (q (w 0x12fc25e87b708fa 0x8c411a862f0716 0xf542f0822f0f22 0x139c33486f707b2) (w 0x7c437d86c704f6 0x6a41f8869d0dfe 0xfc61b988c887b3 0x11dc23e874b099e)) (q (w 0x23ca289c7490bd6 0x1b8c23d86f50676 0xf1c27385790f5a 0xd22290c6c7081e) (w 0xcac05c834985be 0xe7c1ce821d0732 0x18407c82f9118a 0x6f40df86f5029a))) (q (q (w 0x1dcc3d681c50dc6 0x22ac2bc86890a82 0x118427386f709c2 0x2a6442d45e18d3a) (w 0x168c2db83c10dc6 0x13c426688e70bd6 0x12fc23e87b7085a 0x8d4317838b097a)) (q (w 0x178411787910462 0x1bdc230852107aa 0x9ec273869d0cd2 0x17ca1ecc3d90d8e) (w 0x9ec27384f19536 0x1a7436386ff03e2 0xf663598aa907b2 0xd6e23d835b0695))))) (q (q (q (q (w 0x104e2688413072d 0x148637e83310c1d 0x16de3ca87ad11bd 0x6f22f0c9e912f5) (w 0x7542ec45f1829a 0x98c3be81328fb3 0x237e3ec83d88efb 0x7040c180610ef9)) (q (w 0x29a40b78a9b037a 0x9cc15b86b311be 0xf661ec81d5056a 0x18ba46fc3fb08b9) (w 0x2f427749e9827a 0xf640f384f094fb 0x1acc363827b09ce 0x2a760ea82b49533))) (q (q (w 0x1a743ec8a690435 0x2a6c130854b09f6 0x2a7415b8273045e 0xf640f386b303aa) (w 0x11f43f143d99532 0x183c19886e28fc7 0x29c0644a998dfa 0xd40cf80e501ce)) (q (w 0xb2c4f789eb0fa6 0x137c24a84410876 0x67e1ec870309ba 0x124438088890e95) (w 0xf6438184dd08fa 0x1c0c26e84910f22 0x1b1c37e84ed07b2 0x63e0c782628fa7)))) (q (q (q (w 0x1104517ca2f0595 0x13ac42b8700953b 0x101c1c284be9553 0x21ea55dc2530882) (w 0x1c0424888b50882 0xbe417d84b690f7 0xd3c1878348896f 0x12dc46283990656)) (q (w 0x163c28082630342 0x4bc3b184e10eee 0x7bc0f880f9017a 0x6fc0c189628343) (w 0xab40d0813300c2 0x1bdc36d87490ab2 0x3e437181a90cd2 0x183c34e81d70dea))) (q (q (w 0x1e6c3c841a1827e 0x13fc0d04349845e 0x21ec37e41a18ec6 0xd240d084eb09da) (w 0x1a7435981f10dfe 0x193c1d7813d0c5e 0x1b1c1ec87030272 0x684281869c8343)) (q (w 0x215c3c841a18d66 0x75c0cf87d2869f 0xd3c55481a104e6 0x183c09c864f075e) (w 0x1b1c09e862f027e 0x183a0cfc3d90e06 0x264a0d0c13f03ae 0x225c2a081830be2)))))))) (q (q (q (q (q (q (q (w 0x1bfc0f881a109c2 0x3e41a78aa9033e 0x18bc32783af0dea 0x1a74359813d0272) (w 0x67e36383d90e06 0x17ca0d0c49109b9 0x7540cf434f83e2 0x17c609a864e896f)) (q (w 0x1c0c2ec862f052e 0xad40cf84b707b2 0x18ba0cfc19f096e 0x102c26043d9826a) (w 0x1e041c384d7049e 0x13060c484ee896f 0x13c427f82150265 0x9ec27386890ec6))) (q (q (w 0x202226bc6f501f2 0x10ac2e2468985f2 0x13022e2c7ab1352 0x4cc131868d017a) (w 0x13fc28081e903de 0x1d8c27084f109ae 0x139c33486f70db6 0x1bc37a80f904f6)) (q (w 0x1c0c363869d0dc6 0x13060cf86b30d06 0xf7c1f182e307ed 0x7bc53d85f287ef) (w 0x171226bc4e10a82 0x201c10c45c5878a 0x4cc05e87e08d1b 0x1f8212ec1e904ba)))) (q (q (q (w 0x87c10c80bd0466 0x13fc0a884d704ba 0x62427085410ec6 0x7bc44b425d830a) (w 0x4c410f479b81e2 0x53c4ca47d3836e 0x97c07a827f0fa6 0x14bc4ce879b112e)) (q (w 0x3d627085010a82 0x17ac266842b0849 0x2f44ca479b8e92 0x15040a8821f0172) (w 0x168a403c1f109c2 0x9f440383bf09f2 0x19a437b840f0f36 0x6140c481830776))) (q (q (w 0x1bea07ac1f101ea 0x85c099479b8316 0x3c45514807836e 0x9fc0a784f301e3) (w 0x225c12f899d0fa6 0x138428085410a5e 0x138c55386b28fa7 0x1f7a43dc7030e02)) (q (w 0x201c033899380d6 0x138444b84ff0a5e 0x19a437b86db0ec6 0x2a6c0cf86830d3a) (w 0x21ec13f870109c6 0x144a43dc6b30e06 0x4cc37c8215078a 0x19a437b86db04ba))))) (q (q (q (q (w 0x1d8c27f818b0df6 0x264c27185f303ce 0x19a437b86db0be6 0x6140c48a9b0d3a) (w 0x2e453e421589c6 0x4cc0d7821e84bb 0x9f412b84f304ba 0x138427f8541042a)) (q (w 0x19a437b86db0ec6 0x6242718a9b0d3a 0x1a0c380887b030a 0x856359819f0e06) (w 0x6dc0e28151156d 0x1bc371427d8366 0x15e4272827d0a27 0x21ee2a6877b0f06))) (q (q (w 0x138427f852f100d 0x222c53448078ec6 0x14b427f81331327 0x1a7440384e504fa) (w 0x99413182730a26 0x201e54d869d10f6 0x21ee2d083c307bd 0xe2c44784f507da)) (q (w 0x29a405e82170df2 0x17ac40f81330b8a 0x1d8c3a4877f09fe 0x118434e86690db6) (w 0xf0c1fb45c58df6 0x2adc27c85a30b6a 0x19a437b81b5038a 0x1f7a1fbc49f08c2)))) (q (q (q (w 0x16d60c28189029e 0x13cc39f825d0265 0x1bdc36d83f70b5a 0x171427285b50cd2) (w 0x1bdc36d81e903de 0x60c54d869d0cd2 0xfde0c581850312 0x29a41c58407111d)) (q (w 0x153c37e84ff0266 0x2a6c2f9826109ca 0xfb443d87b68b5b 0x2f41c5888f09ea) (w 0x207c27f813314d2 0x1714294852d09ca 0x16b40f785b507ee 0x1a7433486f70db6))) (q (q (w 0x6240c18a9b08c2 0x21d437e43f78316 0x13ec3b1821f09ca 0x264c099850909fe) (w 0x1a741fb827304ae 0x201c0c586fb1536 0x1acc38184c1042a 0x1a0c289819f0d06)) (q (w 0x138c3e94215833e 0x1c0c33486f70db6 0x9f21fbc6ff03e2 0x144c34e854d0f06) (w 0x1a740f88a9b04ca 0x9f427287d284fb 0x1bdc36d83f70e02 0x1bfc0f887030cd2)))))) (q (q (q (q (q (w 0x1f544c0427d8d3a 0x138c37f877f01ea 0x126a07aca230e06 0x9440718aaf06ca) (w 0x4cc0578a690716 0x126e3f98a5a87ef 0x984139869d1326 0x141c284877b09f6)) (q (w 0x1bfc0f88a9b07ee 0x1a7407a87010a26 0x1a0c13e818b0df6 0x13040cf86b3042a) (w 0x8560c585ce81eb 0x116a13ec517077d 0x73437e83f78876 0x272c37e44c1838a))) (q (q (w 0x73422c86fc8a5b 0x10640d8842b038a 0xeec1e286fb0316 0x1384407852f1342) (w 0xf9a22cc6f90af2 0x15361e284770fc6 0x1bd229dc53b0a61 0xa5c55a40fb81f6)) (q (w 0x4c410e822f0562 0x98c0d881b7038a 0x14b22d6c1510563 0xf840e283ed07de) (w 0x560078015036a 0x1bf40da81c51395 0xf8c1f683ef0022 0x2a442d183c307be)))) (q (q (q (w 0x6143ef8015043a 0x1b6c37d85ad0312 0x14b60a886690dee 0x1f82158c18b0561) (w 0x6240c28233002a 0x1b6c12f8219043e 0x16b60a886690dee 0x1bec2d681f10a59)) (q (w 0x14bc2a0881f0562 0x13843bf84d70ef6 0x1bf2158c1510af2 0x10ac21884df0762) (w 0x1f7c2d083c113e6 0x2ad414b80fb09ea 0x16d42a682630df6 0x1b6c0f381ef0426))) (q (q (w 0x1be423086690dee 0x1bf21d8c14f029a 0x1ff421583ed08a6 0x10c61e287ab07ce) (w 0x52c1df848308d1 0x7140da44838b42 0x14b600787de89af 0x6c2035c06b1021)) (q (w 0x8022d6c1a5030a 0xec1cc45c58146 0x11ec19d87df0dea 0x19a437b86db078a) (w 0x3c0f387630b1e 0x6dc34e8541043a 0x1384297819f0d06 0x1ac2d0400f8d66))))) (q (q (q (q (w 0xec47d45cf8782 0x69c3b3841b13e6 0x11f449f41a7834a 0xec26d84390ece) (w 0x27cc20e842b061a 0x13e428b85bf0782 0x1bec0d387df09e6 0x7bc12b82130a9a)) (q (w 0x1bdc36d81e703d2 0x1be413984c30cd2 0x69e230814f029a 0x225a109c22f120d) (w 0x10c437d430d9536 0xc340c1818b0356 0x15e440786f9034e 0x1dfc2f184e10a5e))) (q (q (w 0x69e0a687490b86 0x16943ef80150439 0x6240c28745020e 0x130415685250ab2) (w 0x19a437b86db0df6 0x1aa00ac15109d6 0x872083c6690db6 0x1dec27d82630256)) (q (w 0x41c3fa85270a52 0x540c58525038e 0x19a437b81e903de 0x1e6a00ac15109d6) (w 0x540dd868d0982 0x266200ac15109d6 0x6c437e87450b86 0x6ae21584c10876)))) (q (q (q (w 0x6dc10e803b0a59 0x203c29785410836 0x6ac37d857909c2 0x1b6c12b84df0856) (w 0x54427586690dee 0x193c1d7827704e6 0x138200ac01504f2 0x6ee29881ab8a82)) (q (w 0x562758151002a 0x1bf20e3c7bb0559 0x71c0e281cd1406 0x1e4400a86f909d6) (w 0x1a0c07a87010d8e 0x71e359869d033e 0xb2c496814d001d 0x9dc27583c5087e))) (q (q (w 0x5437c825704b2 0x67c34187010f22 0xebc26e849509be 0x9cc36382790c9e) (w 0x1a740f886ff038e 0x27ca007c0f50d66 0x13cc28b83c11172 0x137c215800f0df6)) (q (w 0x13ac33486f703e2 0x1a0c3808791002a 0x9dc139869d033e 0x9e432783af04ea) (w 0x3d436386b3038e 0xf1424a8a96801f 0x1bfc33c846884b3 0x13cc28b83bf04b2))))))) (q (q (q (q (q (w 0x19a437b853b029a 0x11f437d86f909d6 0x97612e84f284b3 0x9640c481ab0436) (w 0x130426f84dd087e 0x19a437b86db0df6 0x561d7801509d6 0x13d20ddc4eb0375)) (q (w 0x157444b808b01f6 0x53c0a586690db6 0x3c00a818b0376 0x9dc13c82750c9e) (w 0x1e4427581c704e6 0x1acc33486f70d8e 0x3d40cf86830d3a 0x2a94293400f8e02))) (q (q (w 0x98c098821c802b 0x15e4270877b0a82 0x724083814a8117 0x6c40e283f70dfa) (w 0x19a437b8015036e 0x153207dc1ef03d2 0x5340a886f90eae 0x135415c41078dfe)) (q (w 0xf142a687ab08ee 0x1dfc15885e30df2 0xfda098c69d0dfe 0x60c09841bb83c2) (w 0x79c37d810701f6 0x6da07dc69d03e2 0x22e0c580150116 0x1dec40785e30761)))) (q (q (q (w 0x7c437f85790efe 0x1a7407d808b02a2 0x3ee28981b68117 0x1df200ac18b002a) (w 0x85c3718a9b00de 0x6ec37d818b002a 0x1a7404584e90dfa 0x138429780fa802b)) (q (w 0x3ee0a881a68117 0x5412b86ff0116 0xa3a045c69d03e2 0x6dc09a806b0aa6) (w 0x87429e87830b5a 0x19a436d862f14d2 0x230c15084c30d3a 0xebc2f8410784e6))) (q (q (w 0xb2c1fd889e8263 0x137c26e8441092a 0x41c0a886f90262 0x13a437e88c30c5e) (w 0x5413982570116 0x1bfc0f781e90e02 0x2a6200ac69d03e2 0x8bc15b81e103be)) (q (w 0x41e3b281328117 0x1a0c359808b0029 0x5600780f5033e 0xfa400e803505b1) (w 0x78412683fd0302 0x15e427486fd14d2 0x54427d86f90436 0x1a342a5877b029a))))) (q (q (q (w 0x13c2098c69d04be 0x1bec0dd86fd09d2 0x22e04581310316 0x22c34e80fb0431) (w 0x29a43d240fb8356 0x1bec0c5869d1536 0x13a437e81bb1186 0x1fcc045827301f6)) (q (w 0x1a0c359808b04e6 0x3c38080f5033e 0x544241408b802a 0x6240c2821909ea) (w 0x150405e80b90316 0x13842ae88970b9a 0x7842ec40b98af2 0x3ee10d8a69017b))) (w 0x1bf4405854b09f6 0x1bfc54d80b909d2 0x1b6c37b86690d3a 0x1318e02))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(7,1116998273187889238),(9,1425454),(10,1116994974383783987),(20,1094503917638443208),(27,1558296054712647703),(42,1062978719843827886),(49,9664061455),(53,14942159963120948363279),(68,133604085973038),(69,1117026310734397526),(72,7969948304129068834952),(73,990895282651816076),(82,576529479565672540),(90,40380006460514086019698896116248682641),(92,1427412408481230459069051990586687121787207706),(94,16174817433),(120,14351864159359312551942),(122,138550948839510),(125,93700643220072076442787890),(127,842259452384067718),(130,12483526811),(131,70370489188366),(147,1121530463808970968),(152,41210976690356340226320094937049612335),(165,1819509228529090594),(170,1094477526137757862),(171,1324114369164140550),(173,96218677125255),(177,9298226493270062104711),(195,17780452892580513814275794922415415330),(199,11585037196439035527179),(200,10994736874783114616842),(207,102266796630102),(208,1139547611231649980),(220,7121289990348647784615),(229,1080959577744744497),(233,864786795631353905),(250,11289668611578937106450),(251,34458075451054643992690706),(259,8154433764214355402905),(263,4192714342501109059612010883309064809450373186),(265,12952510521),(266,4722848401019082522671),(276,16980312264),(301,1135039612953878729),(302,247607957162475755841419141130),(318,213862125977699),(321,15089999657227778498594),(334,1135013221453201564),(335,576517933821083686),(337,37783396497502685851615297),(353,14794739153262386675778),(363,846849518089030855946956030024),(373,127558852821209),(383,12175328513094859710474),(395,129207784546474),(401,14564253847),(403,73753441168057331587858579),(420,76473524073036312423874617),(423,4722884429816101527578),(429,133605830836370),(450,136903761952921),(454,2028448958170856153064497570005007),(473,9335169527061703000269),(479,194620672491619),(480,194621209362531),(481,194621209395299),(492,10201251869),(504,761945),(506,7627077366491404415415201427030088),(507,139104396075184),(514,139104932995265),(520,567652471836961082712777695863899983405138),(521,63145347830456800377835441619514777626),(537,114852675792886373519163437),(554,138554908754137),(556,42041886288366822228964079224291188774),(559,10200997911),(565,1878064824006098994),(567,9298240006267967611082),(577,67133518578307852735244229908848017442),(582,13724918087124272185396),(583,13724936101522781667380),(589,93698872310086168750776342),(603,1139547609755033789),(617,139104664527064),(619,1360184397399375886),(624,3539072),(631,14351864145614343323654),(633,1747451634491162658),(634,14942159955973048975366),(635,15089733908562725388294),(636,1842027226665943074),(637,3449143),(638,3481969),(639,3514655),(640,3547451),(641,4722636731286639009842),(646,100616455266454),(647,12282175623),(648,1769969632628015138),(649,5771747343),(650,1805998429646979106),(651,3187043),(652,3187015),(653,846779546028261515),(655,8929061901822569136274),(656,131951059714127),(657,2711851),(661,576486593645559822),(663,3547439),(667,2810167),(672,3547447),(674,247607352773361936419642425368),(675,3383611),(676,1364623676401860634),(680,14020088512500852293692),(682,3350845),(683,11806479192865622130736),(685,3547457),(686,576491542320398358),(687,2028448957264014187361744988487686),(688,30226244894692669781458960),(689,3285347),(690,2292159900726657639023820679561222),(691,15052993570294320398402),(692,3285353),(693,262473514573395310948597170186),(694,134706416558269),(695,14228807859),(696,16712081644),(698,2028466291749516060052333485178886),(699,9298280542513307295960),(700,3408000),(702,116560246309013),(704,3514711),(707,1558314196654506013),(708,76473745650166570851860680),(710,76171514204269011489194167),(711,3514715),(714,247616118703174372530829410332),(716,14942313105852063088706),(717,106114683740217),(718,2842752),(719,122408203798455938494070850),(723,136355885326525),(724,1616840650576674838),(725,13624279181),(728,1080963971429089297),(729,297139463225707137219013705794),(730,2028404386284037923464322595741730),(731,8458366497383761163934009743867930),(732,32644945066125572801159182),(733,35063092006408789468790858),(734,3481963),(736,38688983926947801589170246),(738,116010960470195),(739,16174096433),(740,950360688727310483),(741,4722911480553876947000),(742,3416435),(743,282281160218219465731658104847),(746,1121528814138884313),(748,12953452697),(750,299616552525258930575983132742),(752,8634116660276386717862),(753,3449209),(754,4722848418613416312911),(755,134156727894228),(756,34714767393885933500583382057903757640672481845282),(758,576529479028670524),(759,1288072925882269707),(761,576493741612089370),(762,9298276039463033012434),(763,8633923006042299809963),(764,36574286196931022469922886),(765,136904701657304),(766,2809984),(767,1540294300318351379),(770,1360181098931675150),(785,9150404751430072582169),(801,1058448728716075162),(816,38689869442725882091987023),(829,12618036865563303231567),(831,76171477315273469722058935),(834,1094503917571096746),(835,1094478076094898330),(836,267427390608980069483643527194),(837,2535600816102142132265419658395682),(840,14942272563556993163270),(841,14832697501),(925,1360113478899417105),(926,136903694680241),(927,3547423),(928,63145347976549744055532091523723911250),(929,1094503917638443206),(931,2028466290842674116885172300431366),(932,3383424),(933,576527280542253112),(934,8633918497494601515146),(935,309519165997517732023196090402),(936,3481959),(937,100617260687510),(938,12282380438),(939,3088512),(940,544999334170386520),(941,1058448728514674830),(942,11142297321521979711530),(943,828762948495417479),(944,1094478076094898346),(945,3506304),(946,2351232),(947,11142315338119512449038),(948,1094477525801844870),(949,136905372795096),(950,139104396075240),(951,1044962122311065775),(952,851266649557827642),(953,3481935),(954,16174817464),(955,3514703),(956,102814874558598),(957,3416379),(958,2213875024314650247182),(959,3440768),(960,16980353224),(961,3481903),(962,3449175),(963,2810143),(964,38690090862199362336251929),(965,2547999),(966,1022387491137445958),(967,4722830383871055749134),(968,1116998272918667321),(969,1040432131183337622),(970,3416445),(971,14315123807345938333762),(972,1139547611231617208),(974,136903694680231),(975,103366643826827),(976,1058448728581857446),(977,1062978718233223343),(979,18136064257745605194104854),(980,1139547611231699122),(981,1094504467595583658),(982,3416411),(983,517250467903359839220105896527952827875362),(984,1094503917571162290),(985,136352327803005),(986,136352327802993),(987,1121524407836917846),(988,132506654916783),(990,136902151168153),(991,76171514204273961841959128),(992,1044962120432017583),(993,1089997560506671187),(994,1134992872366907451),(995,1089976668779077696),(996,103366642786331),(997,13208413754460270542886),(998,842269899086766219),(999,16174678183),(1000,842274297670213779),(1001,21270183481367067735327128900281384994),(1002,3449203),(1003,3039547),(1004,12953444505),(1005,16174751920),(1006,1400645325454360590),(1010,11142315338119445266446),(1011,16175136877),(1012,9150639008432972570679),(1013,13651153631026661179442),(1014,1612416766616289350),(1015,1116976274834137143),(1016,9150422825756194070571),(1019,13208332681418425950255),(1020,129207784136843),(1021,129207784038539),(1022,1139543212648317098),(1023,1666466560019808306),(1024,18136064262251954405949466),(1025,1139544862318485724),(1026,136355885498585),(1028,32644945066126123295170586),(1029,11585073225236054728730),(1030,13355929156954310008879),(1031,3416427),(1033,1135040155125456974),(1034,1139544860908855483),(1035,8855301942176215605295),(1036,14020088508102268911676),(1037,9150449786876590481433),(1038,1080969468987310097),(1039,3449191),(1040,864770300876283968),(1041,1080969473349509184),(1042,1974508),(1043,16711885004),(1044,121510196502728),(1045,9298280542513307254996),(1046,113643749955257344492765209),(1047,16712106200),(1048,1914089222441615402),(1049,9298280542513911234761),(1050,8154415755863763951803),(1051,12953551025),(1052,1581244),(1053,131951059746895),(1054,1094477526070509718),(1055,1094477526070542490),(1056,131947167342609),(1057,9335169527061367455961),(1058,116561923940489),(1059,14564253830),(1060,133605831188693),(1061,1094498968359362743),(1062,563016481593032760),(1063,576511335945879578),(1064,1414163272303001629),(1065,1540279456911474713),(1066,1099011915513651410),(1067,16711909529),(1068,940873120095320660024565923891),(1069,13356005721448725102666),(1070,1666430276203339858),(1071,14564294809),(1072,1914087023150121030),(1073,85772108693528),(1074,106115422945437),(1075,1135039063265132748),(1076,15503999174),(1077,133606435250374),(1078,576529479565672508),(1079,1292563883072307222),(1080,127558852821175),(1081,8966176068551893532811),(1083,576509136654090262),(1084,12953518225),(1086,12953452681),(1087,136905372664009),(1088,576509136654090295),(1089,139101174431901),(1090,12953510064),(1091,16174817463),(1092,1802329),(1093,136902151209113),(1094,1288072925882269703),(1095,1121523865061171353),(1096,576527279736946744),(1097,13208413754460270772294),(1098,13873000952519625441368),(1099,576493191252230170),(1100,4722911466257004249113),(1101,1089974476467519658),(1102,100617193570454),(1104,16174817456),(1105,1950088878576943126),(1106,106115154460838),(1107,129758144512204),(1108,1396163716999209010),(1109,3473536),(1110,127558852821192),(1111,127008761249897),(1112,1414180314800414762),(1113,132506655146184),(1114,1139547611231781084),(1115,1414180314733232170),(1116,2973824),(1117,9335169527061300281544),(1118,576524531696156754),(1119,108207457556220447719874639),(1120,16175136953),(1122,1558296054712582203),(1123,2454419176951518759556780883542050),(1124,1769565),(1125,9335169527061367455956),(1126,16980517069),(1127,14765621401),(1128,139104530301141),(1129,869297544366366874),(1130,139104597409992),(1131,851278747542053002),(1132,136905641238748),(1133,136905372827879),(1134,101167352135815),(1135,132506654941360),(1136,9335151511563212071116),(1137,846779546095444138),(1138,262474119589653374185372729350),(1139,123616834470152191827386402),(1140,1040432681274515591),(1141,15503999047),(1142,16617195862012337906097615151594356742),(1143,16617114724944771795730637837180223498),(1144,127558852591655),(1145,12765628834200420999227),(1146,12765709907790410670109),(1147,1053945679448522926),(1148,284758853980834210783664201807),(1150,128654538793103),(1151,16617195862012035674647215093927985158),(1152,133605831155925),(1153,842273746773524627),(1154,136902151209143),(1156,990895282651824155),(1157,9335151511563212128460),(1158,297140974714950986839901093940),(1159,13208337187768711700559),(1160,106115490046105),(1161,8117522258917835604108),(1162,114852675792886373922201692),(1163,132504104698001),(1164,792729752825897095),(1165,76171477315286115515269330),(1166,103375480398456633684475911),(1167,1094504467595583690),(1168,127005942538390),(1169,222108463186019),(1170,923349533773119624),(1171,1630361895557636173),(1172,698137666231820424),(1173,8560118009300832690321),(1174,127008761258150),(1175,136904768684215),(1176,1062978719844114635),(1177,1094504467595583709),(1178,8929066404872709161106),(1179,136904701575351),(1180,1396214294534086678),(1181,846779545692643467),(1182,1058449279075721355),(1184,16175136935),(1185,1094503917571219660),(1186,972878684850667665),(1187,76171477315285565692346578),(1188,133605831114869),(1189,15906570445),(1190,9187573051525080752340),(1191,1094477525197996179),(1192,34760233285634986286137366),(1193,9335169527061636006076),(1194,12618090910408166268950),(1195,12618090910408166268998),(1196,8965964399367460831366),(1197,9335147006313780453588),(1198,138554908754141),(1199,1139544861915709645),(1200,14564352146),(1201,576493741612023834),(1202,9335174030110165246157),(1203,136904701575361),(1204,8633913992245169733770),(1205,127558852821167),(1206,129207784259722),(1207,12953264273),(1208,1094478076094660755),(1209,9335043396029929128083),(1210,9731948684),(1211,128104916983948),(1212,76171292834334579537576138),(1213,127005405601962),(1214,103366643761299),(1215,94910011955220149545811994),(1217,1950085030084952078),(1218,98416425255046),(1219,8966135548799832473746),(1220,1040432681274695830),(1221,2089335797133173826439968242941962),(1222,6862837375892594237487),(1223,111829918476942290041921591),(1224,576487143736950822),(1227,96768768532615),(1229,127008760971407),(1230,11585118260682304167978),(1231,1139547611231699156),(1233,792711608869969935),(1234,1540279456911474743),(1235,923334691171475592),(1236,136905574211810),(1237,136905574121649),(1238,1135039056150757441),(1239,100954161410866409458188302),(1240,1135039063265132714),(1241,562985691509047338),(1242,105557411618831),(1243,8929021365024385925136),(1244,1080966170452377617),(1245,101167351849095),(1246,1135043461848514738),(1247,127008760971398),(1248,1094503917571063974),(1249,1035933472713662528),(1250,1094503917638443174),(1251,12416573610),(1252,14832787602),(1254,819711762869313590),(1255,2028466291749516073564784185065478),(1256,9298262511619103187123),(1257,1080947478754426897),(1258,1058470169796796554),(1259,1080949677777715217),(1260,1080949682140209180),(1261,138553297805468),(1262,16711688368),(1263,139101174456496),(1264,96768768483463),(1265,806241102067851402),(1266,6789226074625692450954),(1267,1135044011536875687),(1268,10201251905),(1269,128655344214191),(1270,111225898316026438285582384),(1271,1053944579198673062),(1272,12765628834750780792858),(1273,13355929156955920621615),(1274,136904701657263),(1275,1040455770481934478),(1276,116562394153159),(1277,136905372663992),(1278,1121502422369714342),(1279,9150422813659485626426),(1280,1116992773347287094),(1281,16175128752),(1282,12953510063),(1283,9298212923638247186507),(1284,96768768655499),(1285,1089973376754573478),(1286,9335043396579684941968),(1287,15637799054),(1288,128658095595687),(1289,6936818041062713122950),(1290,13208337187767973437478),(1291,224308023345251),(1292,1135033558256771143),(1293,842274297670353043),(1294,1116971880479072335),(1295,1089973376754573489),(1296,12765628834200420999194),(1298,13355924648408021327914),(1299,130302598029450),(1300,846779546229465235),(1301,76171477315285562806436023),(1302,13651113095330339184727),(1303,132505379897520),(1304,122106119917489475364864029),(1305,133050571571313),(1306,702640714290946076),(1307,9150404784419448447030),(1308,12618090910408166268953),(1309,108203325485551235583762502),(1310,113643749955257346237980728),(1311,1094498966211616915),(1312,846779546565165203),(1313,1094477526137757831),(1314,102816283967549),(1315,103367622207080622914215958),(1316,8670987630975357599883),(1317,1040432681274720431),(1318,127008761110662),(1319,563016481593065532),(1320,601692661014597148005957599258),(1321,16175128769),(1322,1135044011537268920),(1323,1135044011537260737),(1324,136905574121665),(1325,11437499272096421175318),(1326,576504187979350030),(1327,2535600816101810032318700660949026),(1328,101167352111254),(1329,100617059246230),(1330,1035927975088218151),(1331,10469466139),(1332,12215058455),(1333,1139547611231748280),(1334,9335174031760842129641),(1335,9150674997644418801715),(1336,28455182449),(1337,1504245711217672239),(1338,12322888959833657655343),(1339,1396163716999208998),(1340,97318524502158),(1343,138554573168781),(1344,747786514375139103323181146126),(1345,136355549028417),(1346,109412398870107956040917039),(1347,995414824928854044),(1348,126454038577217),(1349,106115489980561),(1350,1099011913835569335),(1351,837770698042949747),(1352,123617129618052973334986786),(1353,63145794043468081231188187460934246448),(1354,62481180045575623294736281731837919280),(1357,5771845659),(1358,1139543212782420144),(1359,1058442681200525451),(1360,824255500577259655),(1365,1121530463808970936),(1366,132506923409584),(1367,136905573728409),(1368,455609390477726123276819857494),(1369,1121529913650503855),(1372,10469687361),(1373,1139547611097571481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088324,get4 s2088324 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088324 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c0c0c3bb0ffd 0x62c37d843b0ffa 0x1dec2e682650306 0x69c29c80fa834f) (w 0x13a437e813104e6 0x1bdc36d8a9b0172 0x1bfc380869d0cd2 0x61412e40b98d06)) (q (w 0x1b6c44b81070312 0x1b8c03786690dee 0x13a405e86fc81f7 0x18bc1198a9b01f6) (w 0x22c05c87010472 0x1a74359800f002a 0x3e07a819f0d06 0x12e41f6829f08b1))) (q (q (w 0x564f484910716 0x9e40d083af0c9d 0x16d44b1408b84e6 0x19a437b86db002a) (w 0xeec0458a9b0d3a 0x29b200ac1e70f52 0x12441c584b91576 0x13b437e89e90173)) (q (w 0xd243174015802a 0x4c6363869d046a 0x73431780b90df9 0x29a20d3c2ad027a) (w 0x13b410d86fd0172 0x151c27d8559034e 0x4c400a82610a96 0x1b1c34e8a9b0116)))) (q (q (q (w 0x22e0f88502802b 0x7c437a80f901f5 0x22e34e808b04ea 0x1edc1f38181024d) (w 0x5340a887d50df2 0x2a6c40588010a96 0x2e637e81f10716 0x193c093c3af0771)) (q (w 0x27a41c580b904f2 0x22e34e808b09da 0x1a7437f81f101f5 0x22c11882ab1536) (w 0x1a7435980150dfe 0x3c07a819f0d06 0x94455740158d8e 0x10041e385e68117))) (q (q (w 0xe1c1c088d5087e 0x93c3cc8a6b104e 0x5400780f50922 0x1be41c589668173) (w 0x200452d815114d2 0x202c2a584fb03e2 0xee207dc69d1536 0x4c61c5888b096e)) (q (w 0x18bc09a88830c9d 0x3ee07d822f0262 0x14fc27f85130265 0x9cc4458a690936) (w 0x1bfc34e8a9b01f6 0x1acc00780150172 0x3e07a819f0d06 0x278a00ac2f91189))))) (q (q (q (q (w 0x59c4c482251412 0x3d650489e48173 0x29aa07dc3bd08d9 0x5c27a413182f2) (w 0x6060be8870802f 0x23120cfc4090595 0xbe440641a78736 0x6ee0ac8a0a8357)) (q (w 0x71e0ee897708b9 0x1d9a10bc43d1049 0x1bec10cc18b0a92 0x71c341806f042e) (w 0x1c0c13d885f00b6 0x193c3598a9b0dc6 0x183c09e862f0272 0x17b2119c6c7027e))) (q (q (w 0x78c128c45b0856 0x183c11983b90736 0x1c0c13d84e7027e 0x1a0a119c6c70d66) (w 0x10f40e386fb0d12 0x1bd4359885f00b6 0x9420e3c45b0856 0x18bc0e383b90736)) (q (w 0x4fc09e864f0c1e 0x71454d86e30272 0x1c0c273827b0466 0x217a0e3c6c70d66) (w 0xebc119c3b9119a 0x4e409e864f0c5e 0x2a0e3c6c7038e 0x1c41138ab1013e)))) (q (q (q (w 0x37401580d501b2 0x16c0eb80870106 0x3c128c3b910be 0x4fc30781390c9e) (w 0x95e363813d0c5e 0x12c12cc29b0249 0x5d44ba89bb00ee 0x1dc0258ab084bb)) (q (w 0x37401580d501b2 0x16c12e80870106 0x3c12b83b910be 0x4fc30781390c9e) (w 0x376363813d0c5e 0x1bdc36d8a5f0e01 0x95e381827b0cd2 0x92c12ec40b097d))) (q (q (w 0x71c37e86b304ae 0xea416582dd0736 0x18bc06e83b7075a 0x1b1c09c864f027a) (w 0x91c07340dd801e 0x143c180807684af 0x16c21f89750642 0x1dec215897e84bf)) (q (w 0x1d9c17c85270b72 0x1bc12f86fb0316 0xee4128885f0d06 0x193c35986e3001e) (w 0x18bc09f860f0272 0x1a0c0e686c7027a 0x193c307862f04a2 0x1bd409c813f027a)))))) (q (q (q (q (q (w 0x1b1c00786b31536 0x71e06e81c70dfa 0x3740e383af1571 0x3c12080dd8d8e) (w 0x19120e3c0dd10f2 0x59407a4251846e 0x9d60c9893a84bf 0x3f213bc2cd07d1)) (q (w 0x26fa001c0030a0a 0xafc1b840fd82ce 0x70400942798576 0x714030814d035a) (w 0xa3e16987f6835b 0xfa214fc0ed0c05 0xd844e842ab8802 0x1fbc31186248563))) (q (q (w 0x1fbc40d86288573 0xe33580028603 0xc360eb81590381 0xd260ac889d0381) (w 0xec6398843b0e55 0x181a1fdc247044d 0x26d220dc61b046e 0xd942be4431839a)) (q (w 0x1964076870a8873 0x78c3e7822a88b3 0x79c2f9449b848e 0x13060b08a0a896f) (w 0xf3e1e983cf0951 0x1a7a278c2f90c29 0x157a281c6f50182 0x1814137450581e6)))) (q (q (q (w 0x14960bc80848a27 0x149e00280070205 0x1da2294c02f0101 0x39a296c26d127a) (w 0x1c08444398872 0x3e434a4531800a 0x14f602d81208a77 0x12fc3cc81731415)) (q (w 0x15260b8822a8a8f 0x24822a5c7f10e55 0x91c4a2454d848e 0x16960fd83fa8aa7) (w 0x16b60a28143036d 0x144a2dcc2e71219 0x87a289c273054e 0xf1452645bf8fba))) (q (q (w 0x181601780de8be3 0x27ea18ec31d0101 0x54450a462384a6 0xd741b180e08cd3) (w 0xf8e16983e286bb 0x19e6375842d0dd9 0x1972344c02f010d 0x8dc378425184a2)) (q (w 0xd0c236468d8d36 0x11da3cdc1f10e8b 0x17c223bc4750b8a 0x152407245c58a1e) (w 0x19222f8c2470a93 0x135c04247a58ee2 0x157e19f855e89af 0x25523d4c18b116d))))) (q (q (q (q (w 0xe6201bc343006e 0xaca3dbc0f705fa 0x5b41f347bb8526 0x1f3e12682b702f2) (w 0x1f7635d818b0e4d 0xada3efc06f0365 0x1bc35847e18486 0xadc0b6822a8fc7)) (q (w 0x1fc64c686ba8fdf 0xad23f9c3310c39 0x30c00547f58522 0x24e23fbc22711ba) (w 0x1e7c08147fd8182 0x90c3ba479f84da 0x1ffe0ef89dc8eeb 0x5b40bc81550b19))) (q (q (w 0x19e426848018482 0xd8c05548078de6 0x20f21b1c11f024a 0x3e4388480d803e) (w 0x3e430448118d82 0x62c396481b8c22 0x3b435a48758d82 0x279c505487b8c8e)) (q (w 0x227e21680a49117 0x22de0b0817907cd 0x1932461c8190e15 0x6ae32886570356) (w 0x28a240bc1a9102d 0x13a44f648fb8136 0x7fe0ff8326920f 0x151a193c1470b69)))) (q (q (q (w 0x1b7400145478492 0x1636122858c8007 0x1eba107c3cf041d 0x125447045b589da) (w 0x22160ef88848f5f 0x10463d685cd0821 0x17de0fd85f70ec1 0x62c3ee81cf0c29)) (q (w 0x23864ff86b28fbb 0x2436308813b0c61 0x24e631d81350cb5 0x197a49dc13b0c05) (w 0x196a49fc61d026e 0x18624a2c619026e 0x19624b3c63b0276 0x4d449d497f826a))) (q (q (w 0x5e42c6486390c6 0x255416987068b1b 0x4d4313493b86de 0x1bec1be86369303) (w 0x264e0fc800a931b 0x265637c837d0c69 0x18e24ccc09d018d 0xcc430949a192fe)) (q (w 0x27460c182629397 0x17a24f1c1350c7d 0x4ec30b45e98e9e 0x2146140885093cb) (w 0x7d24c0c9810c8d 0x40ab4487890e 0x51c28881f70a3a 0xf341e889f28003))))))) (q (q (q (q (q (q (w 0x6dc0d282090002 0x62c3b387a904c6 0x55e14989528003 0x284a0d2c1df10c5) (w 0x28220fbc0c70132 0x1c454f451182b2 0x6c421881b68a3b 0x7ec3a9883c8863)) (q (w 0x279e1b084788f53 0x1d4e0fc87531205 0x1b12481c0a701bd 0x27a636786c91442) (w 0x27b60a3814908d9 0xb2a07dc34301f5 0x76428849f3919a 0x27ee11e882c8a23))) (q (q (w 0x1b12051c0a30b91 0x27c51f45c99386 0xd1e1a3855e93ff 0x18b22afc2f914e9) (w 0x5d40e04a23827a 0x28fe0be822a9453 0x2356162843f11a9 0x1302526ca950559)) (q (w 0x1f5c4054a5f8302 0x60c52284cc8faf 0x17d4414846e948b 0x17c04048299092) (w 0x29ee1fc82ea94db 0x229a056c0ad01c1 0xb044724a7d8876 0x239618086968583)))) (q (q (q (w 0x2a5e27484e30e65 0x1cb437989f10e21 0x230e46187089533 0x2a6e31c83310c01) (w 0x2a7e27184e50e61 0x2a8e09f81390c05 0x18a2552c0f90729 0x195a553c649026a)) (q (w 0x4f430f4aa98272 0x1b2413d88c29563 0x5600a870a9187 0x277225bc4b714a1) (w 0x5442954ab583c2 0x2ade2ce8aa48a57 0x3be14080ef096d 0x2aee27284e70da1))) (q (q (w 0x2af6127873d13b9 0x2ac254bca970e71 0x7544ee4ab18272 0x5600a8726957f) (w 0x183242dc2f910b5 0x1b22560c6c5027e 0x1b42561c70f09d6 0x7023dac7b51506)) (q (w 0x77446f4a8383ba 0x1bc427486ec91bf 0x28762748a1c958b 0x1ecc39c84eb0dad) (w 0x2a9e5588aa68f67 0x2ac632f81390dad 0x18b254bca9f152d 0x2b263268ac7826a))))) (q (q (q (q (w 0x1ba434d82390b95 0x1b22565c6f10c5a 0x1932566c71109ce 0x161c32b4acf8b0e) (w 0x2b461c98acf05f2 0x19e437684e50995 0x2b56037852a95a7 0x26d4366852b0d2d)) (q (w 0xeb412d82ca95af 0x9d44ac4ad98752 0x279e1ac89e692b3 0x3fa0b4c1691231) (w 0x24663b0868700a2 0x1bcc37586790831 0x2b760ae82aa95b7 0x3fe13a80ff12b1))) (q (q (w 0x18c24acc16f07d1 0x26b436b4adf827a 0x18c0d949ad9576 0xd641b08a8c95c3) (w 0x1eb43ca874086b3 0x1c7c56a86a68e83 0x2b8e09c869695ab 0x2b9632881390d91)) (q (w 0x1aba098c1750261 0x1bc2573c6470272 0x7c0e148139026 0x2ba60fc82230016) (w 0x21fa4b2c965104d 0x125c4174aeb870e 0x25942b884410596 0x1b4a4b2caeb0f02)))) (q (q (q (w 0x259439b84e7156a 0x2bb60df801295d7 0xb2a447c38b111d 0x2aaa577c8b50882) (w 0x10f41e383f91182 0x2bc62c0836e9183 0x1b341ee80b70b51 0x16a62e486290d2e)) (q (w 0x15c20a0c1410c39 0x230623a88271182 0x2bce38184e70d8d 0x15fc50c88610e49) (w 0x29a42d4836d09ce 0x101c2ea45a995e6 0xbe45664861878e 0xdb42bf85bd082e))) (q (q (w 0x1b1434b857f816e 0x1bca566c6290d9e 0x1cb431f86ad0afe 0x9245798acd09ce) (w 0x2aac1e2842b14b2 0xeec43088db07f2 0xe1c577838b06e6 0x15fe2f388c10676)) (q (w 0x139c31f81e30281 0x18a409d860a8283 0x5040f081e30e5b 0xe1c577838b08ba) (w 0x5061dc857f0962 0x2bac0a083810771 0xed4249882e8283 0x15fc18d85708aff)))))) (q (q (q (q (q (w 0x2bac1db887f0d26 0x1e1c1b845718282 0x8c00c82f08aff 0x1e04413887e8033) (w 0x5060a085710756 0x2b3a3c3c1730379 0x1b8c37986e50686 0xb4c2c3865490c3)) (q (w 0x21fe1a188611432 0x6ea460c6930771 0x2406348db82ea 0x91c4954a59800a) (w 0xdba495c16107fa 0x4740434aab859a 0x2bae0748132959b 0x8740a5808f002d))) (q (q (w 0x1504105836d06de 0x1d8c270874b0b02 0x4ca00bc4e90aba 0x17ac2da408f89fe) (w 0x2bbe273827b0e92 0x34c06a89290241 0x48406c808681ab 0x73c39d492980b6)) (q (w 0x1cee4aa86c8839f 0x2082579c7ad0731 0x59c1f5482180e2 0x2bde1a1884e95eb) (w 0x2be645383ab09bd 0x4ca296c7790a59 0x26ac22e457f8afe 0xf944e149ab880e)))) (q (q (q (w 0xe143114afb859a 0x2bfe203876a95fb 0x25943b584551355 0x1dae0a0840708c2) (w 0x26b409a81270c91 0x27ac33e41278ed6 0x100417c880914d6 0xa541e386cf01f2)) (q (w 0x10ac21f82730ee2 0x22d424881a10bce 0x3e44f44b018d92 0x136426e843f0ee2) (w 0x22c43b84b038d92 0xc5c57c818304e6 0x1b341de86cf087e 0x12c423383bb05d6))) (q (q (w 0x1eb42e68b0308fa 0x25542c1857b0a02 0x192458086d30686 0xedc4138381026a) (w 0x26b455d812706e6 0x1b2436380b30ed6 0x102c11441278d8a 0x188c25f89ad0453)) (q (w 0x49c314838b04a6 0x67e0cf876c824f 0xbae07c80ed0f49 0x5dc0ba8091154d) (w 0xe9c3c0840908ba 0x1ed43d983b9075e 0x217c396457b824e 0x115c22e844103c6))))) (q (q (q (q (w 0x15ec09387b50f66 0x23e448086d28ed7 0xfdc21586cf078e 0x5e4366882513e6) (w 0xdcc3b583fd0812 0x49c3d987b50af6 0x49e36286c90d8e 0x182a2bdc3430731)) (q (w 0x22cc391476b826e 0x12642dd82c7077a 0x11f423083430796 0x1db637882f90e02) (w 0x11740f1813f0c35 0x1cd424a82cb0812 0x25941d8870f0eda 0x13b427584410876))) (q (q (w 0x1db626e84df0856 0xef438f84011159 0xf2c16282f90b76 0x1bb421584430e4e) (w 0x16ee37e872f0686 0x94c3b8c13d0c71 0x209c165840b097e 0x68424b85bb087e)) (q (w 0x11f43b687b50e16 0x49c27684df09ba 0x1f5c4c745bb875e 0x1dc61c587708edb) (w 0x1cbc3b686a70a8e 0x1aec07c847d0922 0x1dc4417476d8e16 0x49c27687b50eda)))) (q (q (q (w 0x29bc3d3476d81ba 0x284435584770182 0x7644f7814d02b2 0x1bc417c88090026) (w 0x10ac07c89ab0762 0x1dc64b286be8763 0x1dc41d889651585 0x374276880309b2)) (q (w 0xec609384eb0eda 0x2092311c38b0c45 0xa543b683b109aa 0xec61d785bb04e6) (w 0x13ac2ddc1390cb9 0x13ae1d8812712ca 0x13ac3b6c1390cb1 0xec609384ed0762))) (q (q (w 0x49c27381390cbd 0x20cc46044eb8762 0x1e9609e863e8ee3 0x118427587710716) (w 0x1ecc27687330ae2 0x49e09384e70762 0x4a1d8c3150605 0xae447244eb8386)) (q (w 0x13b609e86d08573 0xe521fcc3f91159 0xd0c1b845718686 0x9240ac80f48ee3) (w 0x8f415b86c48f4f 0x1b8c1be8891045e 0xb4616883dc8f67 0x29da3daca6514ed)))))))) (q (q (q (q (q (q (q (w 0x5340b3869b0d1a 0x200e061854c8faf 0x5c255820b118d 0x1a6c34680c10aba) (w 0xbf43d9862d1006 0x106420e844d085e 0x64c0ca800b0dd6 0x199c36c86e70306)) (q (w 0x203c2f186f10dca 0x26fc1dd81d10af2 0x1b8c3bf84fb0fae 0x7140e6868102d2) (w 0x3e41538262802f 0x6f40c180170d62 0x1b940e686810fae 0x1dfc27d81c50dc6))) (q (q (w 0x1bca00bc5790ef6 0x10ac23e84c509b6 0xe9c4ad41d184e6 0x2b1a131c3c51266) (w 0xebc3c0864d016a 0x5f404840b5876e 0x4d405a862d02fe 0xebc32683a7076e)) (q (w 0x19340768af70dde 0x2b1437186e5075e 0x1b1205ac3d50736 0x134413982b5054e) (w 0x1bcc1cd81c5089e 0x19fa17ec5790f2a 0x4c0038a650696 0xf243d183df0a5a)))) (q (q (q (w 0x24f445383b10776 0xec61ea83ad0752 0xb7c0d980670ad5 0x1e8c1ee81830026) (w 0x20a417983bb084e 0x3b4377833d072e 0x19344308acf13b6 0xfbc1cd86e30dce)) (q (w 0x1dfc40f87630b1e 0x10b4188842b0f06 0x22ac27e89070cf2 0x1bc43768ac50dca) (w 0x16d436240678de6 0xec416e8273106a 0x19c1d683a90d26 0xbf4483842b0cf2))) (q (q (w 0x22ac40f879509fa 0x2d4379877f0af2 0x199c36c86e707de 0xe6c56286f10dda) (w 0x1bbc215893280cf 0x1bc4527880709a2 0x2d6379839b158a 0x204c1a1885d0e81)) (q (w 0x1a6a188c6f30dde 0xe544d280e90d0e 0x79c454869a8763 0xec419d8479151a) (w 0x114c23e84a10946 0x1b8c376867915a6 0x2921d8cac50de2 0xf1421588491292))))) (q (q (q (q (w 0x9cc18883b11266 0x1f543ca84fd016a 0xbf42c0858f09f6 0x1d8c3bf85791156) (w 0x1b8c37286ed0de6 0x158205ac39b158a 0x163c19e839705ee 0x98c3758763109e)) (q (w 0xb740768af70dde 0x2d41d787810c9a 0x1b6437380670dd2 0x1e456286e30dca) (w 0x3bc37940678736 0xb7434987810c9a 0x1bbc19e83090ac2 0x163c57b884f072e))) (q (q (w 0x19c358876301f2 0x1b9436c86e70736 0x19e03c8ac50dc6 0xacc22980170d89) (w 0x1f2c13981d10dd2 0x79c0a686b10be6 0x11f4113822b151a 0x1a6c1b784a9015e)) (q (w 0x178c40f84fd045e 0x22ac44888810b02 0x1bc41c887630efe 0x1b8c1a186ef0676) (w 0x137437940178dca 0x23142f984c704e6 0x2a340f386b101f2 0x12a4057847d044e)))) (q (q (q (w 0x178c117869b06de 0x224444085810b1e 0x1bbc19d87630efe 0x2d637286e30686) (w 0x30431685a50d35 0x1b120e8c0af0166 0x5c05a42638d1a 0x1bc417282e705be)) (q (w 0x1a6c0f38898802f 0xee41af8a8d08f2 0x1d8c2c788c50d62 0x1b8c1a186ef0676) (w 0x23c453b40b58dca 0xdf434d8acb0472 0x127217bc6f10c5a 0xbdc5468687052a))) (q (q (w 0x3a435883b905de 0xe5c462864d059a 0x163c27d813506de 0x1b943b1877f0b02) (w 0x18b405986f106fa 0x18b405a82cb0dc6 0xc1c184830f119e 0xcf437780170ac2)) (q (w 0x1b64373833b0686 0x1e437886e30dca 0x2d61be8852802f 0x3dc3ac8355109d) (w 0x15cc28c84ef05ae 0x2fc16f8561066e 0xdcc1b6836b0176 0x18b446783b9060e)))))) (q (q (q (q (q (w 0x5c3b18581016a 0x1b64373807900ce 0x1b8c37286ed0cce 0x1a0200bcac50de2) (w 0x1040e78ac1140a 0xe641aa879709de 0x199c36c86e7109e 0x183419a83330dca)) (q (w 0x2fc05d89a50d36 0x22ac3c1858f06da 0x12040e886ee80cf 0x3dc35884ef0f2e) (w 0x1b64373806701f2 0xccc37886e50cce 0x2fc05d860d066a 0x18c0da406786da))) (q (q (w 0x8ac00980b5829a 0x1ba411784511312 0x178c3ac874b0952 0x19c45587830efe) (w 0x2bc4d2869b0de2 0x17f43b186e306da 0x2adc35840679112 0x81c15b41cf8dca)) (q (w 0x81e1db824303a3 0x193416bc24d10c9 0xe6c0e78ac1026e 0x1ed2033c60d00ce) (w 0x7141d8801310aa 0x1f6424e869b045e 0x81c43287f50522 0x1d8c2c785810736)))) (q (q (q (w 0x15e43ca877f09f6 0xea437988ab09fa 0x19c1a186ef0676 0x1b8c3768ac5002e) (w 0x4dc32641cf8dca 0x183456081cf040f 0x4dc30641cf802e 0xebc17bc64d05df)) (q (w 0x81a0e7c017039e 0x79c2ae4207875e 0x1a6c11784790182 0x1b1448882b3093a) (w 0x1934139827b0752 0x81c37980ef096e 0xe6c0e786b101f2 0xd0c377833b0c1a))) (q (q (w 0x2b1400b862d00ce 0x73e37286e30dda 0x2b0403187d90d01 0x1b9435880f90266) (w 0x1ba2103c76309fe 0xda434d88930a9a 0xeec10380af0182 0x1bc41dc83830bea)) (q (w 0x19c1a186ef0676 0x1b8c37680170c5a 0x1dfc40f86e5039e 0xe840774067958a) (w 0x4c0e980b481df 0x91c531822b1106 0x81c05780c10d36 0x1e0c03382ef0c9a))))) (q (q (q (q (w 0x2b1400b862d1156 0x2b02033c6e30dda 0x18b403382f705ae 0x5c306813b002e) (w 0x25541f88aa4802f 0x19e1a185810b1e 0x60c1dd899b0385 0x87c132846d029a)) (q (w 0x19c29f854f0ba2 0x1b9407c834303e2 0x27da05ac6e30182 0x148c0c841cf9336) (w 0x68c020830b05fe 0x9941308aa50732 0x174c2e885010b1e 0x292a020c0f908da))) (q (q (w 0x7c434d41918492 0x103c02081e70322 0x1bbc1a183bb0796 0x1a6a020c1a90dc6) (w 0x1c013851f016a 0x1b9402083eb137e 0x10637786b1002e 0xb8418584150ad5)) (q (w 0x9943cd803906a2 0x26941b88aa50732 0x163c3bd85cd0266 0x14fc29c84ff0b02) (w 0x1a6c06081f1043e 0x1b9c020814d02ce 0x1bbc1a186b101f2 0x15aa020c6e50dc6)))) (q (q (q (w 0xd44170830b077a 0xe64132879b0072 0x4cc4d28371154a 0x16042c7877b0b9a) (w 0x87c29f853909fe 0xd0c07c80c103e2 0x2d651186c48073 0x1a6a0c8c2450496)) (q (w 0x1b9c0a6803902b2 0x1ba437186e50d62 0x263c03385d08347 0x19e37186e50d62) (w 0x254403083db0afd 0x12f425d8373141e 0x3e400b806708fa 0x1ba401c81f10686))) (q (q (w 0x1b9c37286e30d62 0x1b8c505869b0182 0x10637780410346 0x15740d1c24f024d) (w 0x64434d80c103e2 0x5c02081d3845e 0x10637186ef0d62 0x1b9c34d8a650071)) (q (w 0xadc05a40398dd2 0x222c0b685470716 0x5c01c81911416 0x1b8c37786e50d62) (w 0x130401cc0410026 0x11f420084ba8083 0x10434d80c100ce 0xe437780170dc6))))))) (q (q (q (q (q (q (w 0x5c37186ef03a6 0x4ec30640398d62 0x4f412786c48083 0x19e00b82530c5a) (w 0x10603388790081 0x18b20c8c38b1579 0x74e00b81910082 0x81e0e9813d0d89)) (q (w 0x1bcc13d88c9096d 0x18b4557838b0922 0x1ac407c8017040e 0x49c03380390dca) (w 0x12fa01cc1d30d8a 0x4f4316838b04a6 0x74e12782b280cf 0x5c020888f0c59))) (q (q (w 0x81c03386c4840f 0xa4c0e94067802e 0x2554059862c83a7 0x17f4103c3730716) (w 0xbbe5228ada84cb 0x1b1217bc58106e1 0x2cc2ae82350082 0x100403340418dc6)) (q (w 0xadc09342fd802e 0x79c34d804102f2 0x12c401c8479151a 0x5c1c5862d00ce) (w 0x10042d487628083 0x4d432689730522 0x28c04b826d0b02 0x258423980a106da)))) (q (q (q (w 0xfb401c80410676 0xedc1b983bb00ce 0x5c1c5862d0166 0x1e5417740418dc6) (w 0x139433c8579101e 0x2baa051c6ed0de6 0x1a043ad864300c2 0x55434d8a650182)) (q (w 0x1cfc40f83df029a 0xf1437484e10efe 0x11c437984e50146 0x10425e879908fa) (w 0xeec1f680170dda 0x106371803900ce 0x18a051c3811299 0x14ac297843110f2))) (q (q (w 0x1ba4270869b14ca 0x1e74009840102aa 0x1bcc2728183032a 0x1bb44d880a30f32) (w 0x10405187990072 0x227a177c01700ce 0x1bac27282ff9192 0x1e6423e86f305de)) (q (w 0x1bb402080a3097a 0xbfa020c067002e 0x160410384bd08fa 0x1bb437984e50ec6) (w 0x1b8c02086ef002e 0x49a051c6eb0dca 0x1ba41de88bd0f76 0xd0c01c847d05fa))))) (q (q (q (q (w 0x1b9437180410dde 0x1d8a177c0a30dd6 0x20542c082fd824e 0xbbc25e83b7040e) (w 0x1b9401c80170146 0xe637180410dde 0x12f41db895f104d 0x28c25882288147)) (q (w 0x5c46c8066840f 0x10401c820712ba 0x12f2114c01700ce 0x1bcc272822904ca) (w 0x19c00b86ed040e 0x1b8c02086ef0dca 0x4e432640178072 0x19c0be80168073))) (q (q (w 0x4cc1b4832a802f 0x11ac2bc40418eee 0xe643db8504840f 0xb3c3d6839f073a) (w 0x17042bc85e505aa 0xf3445e422985f2 0x52420e426587a6 0xaec11442ef828a)) (q (w 0xbbc1a185c104ca 0x8a617c8579101e 0xdc2132c06f0265 0xbbe1cc81330652) (w 0xadc1598291143d 0x77c09b860e85ff 0xbfe15b82ff0c9e 0x27543bc894f0791)))) (q (q (q (w 0x25ec28e815b0016 0x56e0e3819503ae 0xc261158323097d 0xc46039802b0109) (w 0x2c017817d1205 0x1de422e82751426 0x1b1c55c81dd0622 0x65422242759516)) (q (w 0x5cc04381bd063e 0x4e43278295005e 0x116c13a85d90d8e 0x3a13ac1dd08ba) (w 0x77413a80dd0fc2 0x4f445086c684eb 0x9d613a862f03ba 0xa44327824d07b1))) (q (q (w 0x79448b8311856e 0x4f436341e5838e 0x4e4363432383ca 0x1a220f2c1e50667) (w 0x1a4c467433580ae 0x21418f8031066f 0xcd403b43b18106 0xc7c42f43d98762)) (q (w 0xac00f808701ca 0x193c22d83b107b2 0xc8c31787db03ca 0xad20f2c1e304ea) (w 0x71e0e381df0622 0x1ec07042758666 0x22aa03dca13023e 0x271c0c1811f9062)))))) (q (q (q (q (q (w 0x1c0c017842d01ce 0x79437e807b052a 0x193c0e380dd024e 0x14f442f407b84ea) (w 0xbe403d4311876e 0x1bd403b815b0df6 0x4f4317800b014e 0x71c36382750c9e)) (q (w 0x233c1d6853c80f7 0x23ec070415b814e 0x56c349811d0062 0x2c053831101ba) (w 0x9d4327813d0c5e 0x1ec4ba81c70d8e 0x193c00580a70622 0x18bc0f2801704ea))) (q (q (w 0x1ee0e386c7027a 0xc419a817501cd 0x18bc18881210d26 0x9d43278057027a) (w 0x1be20adc1c70d8e 0x1c043c883e90b96 0x3541c588470456 0x9bc08d83b906e6)) (q (w 0x5dc0ba8081009a 0x56c19a816d02f2 0x79437e807b00ae 0x9d432780dd024e) (w 0x71c363813d0c5e 0x1a743c786f8809b 0x1ee0bc89bb07d2 0x18409383b901b6)))) (q (q (q (w 0x21c0e280210046 0xac04080730d06 0x71c363813d0c5e 0x5d407240d5809a) (w 0x21c00f80d5150e 0x18bc026802b0102 0x9d40e386c7027a 0x16c08c88ce81ab)) (q (w 0x18bc13a864f01aa 0x3560e386c7027a 0x7c08dc1750109 0x35418880e701c2) (w 0x4f4317804d0056 0x9d432781c70d8e 0x7c0ba80de809b 0x233c02d8081010e))) (q (q (w 0x1b1c09e862f0056 0x9d4327804d0ef2 0x20206ac1c701ba 0x2a1c08b80e1003e) (w 0x4f4317802b01aa 0x193c02687790d8e 0x3560e380dd04ea 0x71406d807b0d05)) (q (w 0x18403980230042 0x44c04080870772 0x18bc01580d50222 0x49c0268779027a) (w 0x193c0e386c701ba 0x5d4432404d84ea 0x3c3ba884080f7 0x193c31785d900f6))))) (q (q (q (q (w 0x183c37181370276 0x4fc363400f809a 0x3e026860f001e 0x21b2026c02305b1) (w 0x1d2a03dc42d09ca 0xa4441c40d58472 0x44617c811e81bb 0x4ca089c7c713d1)) (q (w 0xd0c510411f8a06 0x1aa434f869b0d4a 0x296c252898e82b7 0x16442a080c1134a) (w 0xd0c2c587d50f0a 0x6dc3ee87f0838f 0x255434f41e5836a 0xc46169887684eb))) (q (q (w 0x292191c27b0bd9 0xa5c41c433388fe 0x25fc1d8c127066b 0x25bc30b43d9952e) (w 0xf7438f43df826e 0xf641ef863887e3 0x49c54b83b10cb2 0x27943ff812687b3)) (q (w 0x64431c43df87b2 0xf6609383d907be 0x1b421efc37d0e95 0x6e452044158eda) (w 0x10be2c7857a8373 0x113630b813f0da1 0x6f4227c07103aa 0x11ae0ac81930386)))) (q (q (q (w 0x28a4039813f0c2d 0x1b4423581f90016 0x8b40ac8a61140a 0x904276446b82b2) (w 0x894239c2470c72 0x113c57444a382b2 0x128c11181c3037a 0x99c251444f88d6)) (q (w 0x13b431c44a3889e 0x2c06181f6896f 0x7de2358193003e 0x26140ea80c5096d) (w 0x11cc0c981c1044a 0x113c25181f708d6 0x30c0dc84b683ef 0x128c0fb81650016))) (q (q (w 0x113c23584730326 0x7de114870a8373 0x1072227c1270af1 0x4e4367441d9172) (w 0x140c1b7446b8cae 0xb8c2ba447392ae 0x224444089a5029e 0x191c0aa82510c8a)) (q (w 0x5343b185810272 0x1dfc2f183cf0286 0x4cc06086968947 0x192435780ed02aa) (w 0x4e4251865c8983 0x1d9c0a6818d0982 0x14bc39f81b50366 0x1b520c6c12709c2))))))))) (q (q (q (q (q (q (q (q (w 0x63423544a38b76 0x1306572800f031b 0x131e38580f90d75 0x11a226dc8a309c1) (w 0x7c444b446988fe 0x91440082b689db 0x14660ec897a8a0b 0x113c0998291053d)) (q (w 0xa7e2e985cd0e7e 0x185423683bb1491 0x18741a18229053e 0x2a8c14a86110c1e) (w 0x146c0e1860d00c2 0x79c30581270326 0x8ac05781550c32 0x180214fc159044a))) (q (q (w 0x2c3af851b827a 0x182c11281f9053e 0x91c28d429f82b2 0xa7e502829f0c16) (w 0x2dc1b7853714b5 0xd54246451d86fa 0x17ac13d8323099a 0x50439a448d8e92)) (q (w 0x50627284e30e5e 0x21c021c04300bd 0x5b43ad4523810a 0x27520dfc195037e) (w 0x75c038897b0792 0x22ea29bc1bf032a 0x31a29cc3830712 0xcc4033453d955e)))) (q (q (q (w 0x5e40ec829f0372 0x264c4dd825f061a 0x209c12e40678442 0x242212ec221058a) (w 0x1bc5538133052a 0x49c3b1801309fe 0x97e2c482c90156 0x99c21282ab0791)) (q (w 0x125c165843f09be 0x5c3dd825f0146 0x2bc0fc878112ca 0x88401380c50446) (w 0x205c570425f83f6 0x60c29780850557 0x101c1e4896d09c2 0x7ec52a81790802))) (q (q (w 0x138229fc013024e 0x26ec29f45479306 0x19c12e825f0036 0x97c28282211326) (w 0x14fe4c9806704ba 0x1bac37480fb0dc5 0x24ea2a7c6e50dde 0x157c38645619112)) (q (w 0x1a4c2b087210e52 0x1ddc2a78aa7001e 0x1d8c00985cd0f0a 0x1414093844f0efe) (w 0x97c29f83cb07d6 0x88c05781fb03ce 0x19c4c98027018a 0xb4c3b8406784ba))))) (q (q (q (q (w 0x97609e86d68447 0x1b4c12fc73b0d8d 0x14fe14a8aa687d7 0x14f2063c385018d) (w 0x19c002838588aa 0x8840fd896503f2 0x12f415883b888ab 0xac6110896508aa)) (q (w 0x115630983110c1d 0x157e18887c306d9 0x1f542a78561801e 0x153e093877f0f0a) (w 0x1b922b5caf105f9 0x5fc048457f9276 0x2abc1c58497097e 0xc7c2214497954e))) (q (q (w 0xebc08084df024a 0xac40338497127a 0xee2158c2210566 0x1a4c0928059018e) (w 0x10e202cc0050202 0x1645538aaf0716 0xac452a840b02fe 0xacc03381f903f6)) (q (w 0x73436b40598442 0x15b429e40c78e66 0xe1402c83b9000a 0x7ec0fc8067000a) (w 0xa5424b40678442 0x88402c80670526 0x19e42485e680b3 0x282a110c47d0e95)))) (q (q (q (w 0x12fa098c16d0262 0xada158c24b0716 0xa4c28241db83b6 0x5b415b4385920a) (w 0x125e14b89048873 0x5a0a0c1410e6d 0x1641154505910e 0x14f6010880c80b3)) (q (w 0x280a01cc0390d89 0x164112458983b2 0x162e0af824900b3 0x160e2c1873f0265) (w 0x1646551876b0c91 0x24aa2d2c2c90f5d 0x8e428e45a983c6 0x14e61c585388a3b))) (q (q (w 0xd1a2ddc4e5113d 0x13a454a4347857e 0x174e20088708ba3 0x172a0d1c1a3152d) (w 0x138c19945cb89d2 0xc8e27383228667 0x2271c12715ad 0xb141c7400181f2)) (q (w 0x17b64ac8a6a89cf 0xf62219c27f0865 0x13a430b45fd943a 0xf6c51246678c36) (w 0x18c502801287b7 0x19fe1be85ca8cf3 0x197233cc8850cf1 0x1a061a180ed0fd6)))))) (q (q (q (q (q (w 0x1a0430881370ca1 0x24fc4a2813305fe 0x15e43b185cd09fe 0x89411581e7015e) (w 0xa4c1488155152e 0x90444282b30872 0x23a120c8870cf2 0x18243b1808f81f2)) (q (w 0x2a7c059890d0276 0xcc426342ff9536 0x1a064dc8a9f0be6 0x13fc340881b0265) (w 0x8ac0f380af0ec6 0x90c1398439114a 0x19e429082ff1222 0x14141208887153e))) (q (q (w 0x10e609b860885ff 0x6da17fc88505fd 0x60c5800107b6 0x3b409983690731) (w 0xbe400086b30c8e 0x1962000c2f90656 0x275a1edc65d09d2 0x14144438681826e)) (q (w 0x218c12187ee8d07 0x1d8c27f8133015e 0x1844333860301da 0x221444386790d06) (w 0x90c05787ee8c07 0x4ec27f863f0266 0x2a5c30e88110ec6 0x9044438679066a)))) (q (q (q (w 0x906442860305fe 0x4c612082450261 0x139412087bd13c5 0xe1409882b68487) (w 0x90412282430263 0x90c3de89a08487 0x2762121c2410216 0x90c2828497110a)) (q (w 0x13943f942438482 0x90c442850507b2 0x1bf4188871e8487 0xdcc18889ca85ff) (w 0xbfc44285210a0a 0x5e425d84710ba6 0x8ac057858d13fa 0xdcc12282b702da))) (q (q (w 0x14141218241157a 0x90c12281308487 0x6fa098c8870482 0x2a9a120c9d50ff6) (w 0x1fe413742438246 0x204454c424592da 0x414022812885ff 0xa6c09141058212)) (q (w 0x189c11e86be870b 0x141614a80fe892f 0x14864b5817912f5 0x1ac2182c3050641) (w 0x108a2c6c6e501f2 0x42218cc31f0632 0x5b444e45d38ff2 0x90e08282428c07))))) (q (q (q (q (w 0x1d2084c04b0211 0x1c42333c0070012 0x8dc3984679940e 0x29f2341c6a70da2) (w 0xd7c24e4687842e 0x1a2617c841686bf 0x1e1a346c1d713c1 0x1a7622d845d083e)) (q (w 0x1bb2359c7571479 0x28442f046e780de 0x1c860ea85e1878e 0x1f1432382870d81) (w 0x4160828122850f 0x108a39dc20d1461 0x1e4a3a0c3b91262 0xeec1e4846d03ce))) (q (q (w 0x304351476b88c2 0x1dd601a80908ee3 0xdac4d289cd0ee1 0xc44362477186da) (w 0x24623c3c1270d9a 0x14fa3c8c2951486 0xc4c2ca453f8526 0xc1602d83048627)) (q (w 0x28ba3ccc47d0b75 0xbc4d388cf0752 0x1e761258aae8f37 0x1e023d7c1830851) (w 0xebc126885f0eea 0x28ea3bac3ab074e 0x23ec3cf47b385a6 0xeac1d780428f3f)))) (q (q (q (w 0x10c0ba80868087 0xe9c1d780910236 0x10e1d78591076e 0xebc2c880310f01) (w 0x299c43d40438086 0x185409b86568237 0x10e3ba80428f03 0x148e0ef88450a45)) (q (w 0xe9c1d5804310c6 0xebc0218aa7075e 0xe9e248882e8087 0x19141d5c2470375) (w 0xebe328865b131e 0x1b4c4c783ab0d2d 0x1f541d781390d92 0x17c21d5c1270efe))) (q (q (w 0x44c34b83af8a72 0x6ac1d786448be3 0x2bc06085f10272 0xeac009806f0266) (w 0x13fc26f842b0236 0x22ac2de87630b1e 0x137423e8ae7024e 0x6ae021800f154e)) (q (w 0xe21d5c5390771 0x44a0d5c2990356 0x102089c1270b3a 0xb4c449404189fe) (w 0x1676383870f075f 0x2bb22f8c13904a1 0x4a3bac06100de 0x7140ba81d7031a))))))) (q (q (q (q (q (q (w 0xc7c1dc808706e6 0x233c0178307087e 0x2a9c0078ae50b22 0x10c14c81a109be) (w 0xc7c294418d8356 0x1840218591119e 0x10c14c84df031a 0x1104467418d954e)) (q (w 0x6ae0c589628343 0x63441b82b50319 0x4cc06080008533 0x14042de8781023e) (w 0x13fc3bb858f0a5e 0x17f43b184e11156 0x6037811b001e 0x185c30d87590c25))) (q (q (w 0x44e286810a53 0x4c431809106e6 0x77c0b6817702f2 0x118409882af03aa) (w 0x1540ae81ce8123 0x139c29141cf878a 0x1764157c8630772 0x135441280170122)) (q (w 0x11f424884950532 0xe9a048c043031a 0x2402f4299904e 0x11e40bd8201010e) (w 0x218c1ab81df10f2 0x10fc1dc885f055e 0x634048813109b2 0x25bc00043578086)))) (q (q (q (w 0x4c23085a5055e 0x4c423b83570e42 0x294c021818d0122 0x4c423b8357078e) (w 0x2772000c18d0122 0x244000808b034a 0x17645634001831a 0x4326801703c2)) (q (w 0x166c4054001831a 0x13ec283877b14b6 0x291c355408b8a12 0x1e14098808b0d3e) (w 0xca4099408b8a12 0x22c0e3851d0732 0x196c32e86450686 0x22e09881350ca2))) (q (q (w 0x71c47983f70c6d 0x189431e863b0686 0x46c007808b0c62 0x2b240988a690002) (w 0x26040c684050bb2 0x2602045c18d0bb2 0x2262048c18d0bb2 0xf6c32e864503e2)) (q (w 0x4c400789dd026a 0xabe2ec8938834b 0x13a4552810f069d 0x189431e8343038e) (w 0x694318861f0c72 0x22c04882af13ba 0x46c0c681310bb2 0x191a045c00f0002))))) (q (q (q (q (w 0xeac1e540918872 0x1a8a087c0430f9e 0x7b40f986a11316 0x28cc4d741a59016) (w 0x2a0421482f3034a 0x9e40da810f0792 0x1e143c1877304c2 0x60c0c281890ef6)) (q (w 0x1df428385090a16 0x24415982730266 0x1bc0e2817510c6 0x78400b81d50026) (w 0x46c000808b03be 0x43e007818d0262 0x30407285390d49 0x24410c810f015e))) (q (q (w 0x1bc43182b304e6 0x5d40bb8013002e 0x7140ea81df03c2 0x634098800f0116) (w 0x1912000c0010236 0x4c417e408b826a 0x41d887628123 0x4f4364410f89fe)) (q (w 0x61607c869f0262 0x182c0c6c30d0025 0x6960308697136a 0xa5c15a81df0c0d) (w 0x4cc09d81a50262 0x43c0c2c185027a 0x634300410f8002 0x4cc09f806100de)))) (q (q (q (w 0x4c4314863101f2 0x4c40938765031b 0x43e087862d0c4a 0x19840d2c3bf1179) (w 0x16841d2835506a2 0xbec27784f50b26 0x23cc1cc8aa505ea 0x3e41a180910b1e)) (q (w 0x1884315863b024e 0x2ec098862d0c62 0x43c53480bf0166 0x3c000810b0986) (w 0x3c05981848123 0x1254055410f8002 0x98413984dd0486 0x2bc3aa81e703fa))) (q (q (w 0x189407c8131031a 0x1404087862d0c62 0x2443b184e109fe 0x419a81270086) (w 0x18dc416872a8123 0x1b418785748157 0x4cc4f882e900d2 0x3e447984ab0e96)) (q (w 0x18b431886330c7a 0x1dfc2f1876309fe 0x20b409e86d4821f 0x113c3d680ab021e) (w 0x15740a3877f0bc6 0x2ae093845f0602 0x175c48583070585 0xd4c1f4848f07fa)))))) (q (q (q (q (q (w 0xdc41b682cd05c2 0x11dc23c83c70676 0x53405583d308fa 0x157410e81e703d2) (w 0x118410884c30602 0x160413c84e10a82 0x2ae22f81270ec6 0xdbc20082cd0bd9)) (q (w 0x20bc23b8373078e 0x1d8c2c080ab0922 0x2ae093845f0422 0x10c45a843f0531) (w 0xc443a58722821f 0x63609e863c830b 0x28f431c41c78daa 0x6140e3837d132a))) (q (q (w 0xc04093877f0bc6 0x10fc00b847d039e 0x3c22f88cd11aa 0x6160008335021e) (w 0xf7c31c86b30c69 0x756093800f038e 0x67e21d88d1033d 0x4f436885cb0d99)) (q (w 0x207c44941f386fa 0x18d410cc77f05a6 0x11dc1dd81f30c72 0xc0409381d508fa) (w 0x71c0c2819f002e 0x10c10880ab021e 0x3c0488001066a 0x43c4a183b8821f)))) (q (q (q (w 0x10c19a80ab030a 0x2ae00780910002 0x43e31d813d0da5 0x616093855d03e2) (w 0x2ac048845f0602 0xee20cfc001066a 0xa5c15984dd096a 0x8bc0c241d58086)) (q (w 0x8d431d41f388be 0x18c411a86c88487 0x8d44c7810e846b 0x117c22781850b9a) (w 0x2ac048800f08fa 0x9e6000819f03aa 0x8d41f589550485 0xdcc3b181850b02))) (q (q (w 0x49c13c81f3097a 0x117c055819f03aa 0x246000800f0122 0x244313813d0d5d) (w 0x220a048c001066a 0x2ae0008091049a 0x26402e802f01c1 0x41409181290012)) (q (w 0x126440282c90152 0x48e02d88ce820b 0x2440218129141a 0x36c1dc41298002) (w 0x4a602180910252 0x5342a5889507d1 0x14bc2f181b50556 0x14c416c84e10efe))))) (q (q (q (q (w 0xc7c1dc812506e6 0x49c2218817058a 0x68403181a908fa 0x24426e84df0156) (w 0x4920c2c0010086 0xe2416c831f0a62 0x7641dc83e90886 0x4c0ae89ef02f2)) (q (w 0x137c0008091030a 0x17144c341858086 0x29c1a58185078a 0x12540008091141a) (w 0xee20c2c04309ba 0x7920cfca6301a6 0x34c220822b029a 0xee4031809110be))) (q (q (w 0xf1c4c3819f0026 0x125450680a70696 0x49c0c284e10a5e 0x137408281290156) (w 0x10c000809109be 0x1740238428830b 0x11e2e981250b56 0x4c3ba88170369)) (q (w 0x8940a6815902da 0x14c402e812482b3 0x56407280c9000a 0x107c42f82cb006a) (w 0x10fc00b804708e2 0x138429781850876 0x29c24a80ab024e 0x13740828129141a)))) (q (q (q (w 0x10c000809109be 0x4940498108808f 0x233c18f808100bb 0x10c26f8047005e) (w 0xfa2023c0010122 0x5e40b6804d809a 0x179c0408087078e 0x233c16282c9063e)) (q (w 0x244017804309aa 0x20402783208127 0x24c467805b060a 0x24401780010086) (w 0x19b40c485748127 0xb3c2ce86b70e26 0x26bc53a87710366 0x1604297881f0656))) (q (q (w 0x1d8c270877f0eee 0x1dc1dd800d0a1e 0xdcc030801300aa 0xbcc02781c503ae) (w 0xc8404383b90102 0x10fc02d8017039e 0x3c0218307119a 0xbc05581270002)) (q (w 0x10c46740558122 0x24c02a88ce820b 0x186a02ac0910086 0x24e19886130432) (w 0x24c29483bb1291 0xdcc1c1844d0662 0x24e093800f0772 0x2bc060854d0d2d)))))))) (q (q (q (q (q (q (w 0x1d8c09f84ff0266 0x1aba094c12701f2 0x4fc3644159827e 0x3c03281590252) (w 0x3042a6860680cb 0x29e40094129815e 0x4cc030806f0eea 0x13fc4b181830252)) (q (w 0x1824308876301f2 0x24c093800f00ca 0x2ac0488043002e 0x244021823280cb) (w 0x9cc02a80650127 0x4fc3034047808e 0x4fc30840558d2e 0x10c1d540658d92))) (q (q (w 0x56a094c0470122 0x56605780c10eaa 0x81404f80950241 0x157c47588768243) (w 0x1a7a0adc7630b02 0x1d5406081590a76 0xdcc090815b015e 0x232c485831f0772)) (q (w 0x49c00080430932 0x113c3d68093002e 0x4a41e5800f0156 0xe0c1dc4001808e) (w 0x215c04880430002 0xee2000c0910086 0x14fc26e40478086 0xe2c0008043096a)))) (q (q (q (w 0x28c20083c68123 0x24e248899f14d6 0x3c53485810abd 0x10040b980590ec6) (w 0x18ec33086348147 0x158400780b30c62 0xe0404987630b02 0x74c09383730716)) (q (w 0xf2a055c0910002 0x2ac4568827087e 0xe0404980a3070e 0x49c1b9838b0122) (w 0x137a048c00103a6 0x402180910a7e 0x11c4b280170716 0x6e4198829e8123))) (q (q (w 0x8c005804b126a 0x5744bd817907d2 0x9040df83c90cce 0x9ba049c1950a6e) (w 0xfa2051c04b0a7e 0x26ec01180ab82fa 0x233c0b080a300ee 0x109c214843f0792)) (q (w 0x1ddc021832b05e6 0x5c049806105fa 0xfa41e441218002 0x26ec0af896d02fa) (w 0x233c0514129800a 0x1dc0278427087e 0x10c09082cd0252 0x28e00080170126))))) (q (q (q (q (w 0x22ec52c82c90209 0x2440be84031242 0x10c42383b8820b 0x41450d800a8243) (w 0x40b083e902fa 0xce0198080820b 0xa54094c9750b21 0x10a43fc804904de)) (q (w 0x48408283c912da 0x1842024c0010146 0x214519860f0e8a 0x9c3aa860303ce) (w 0x21440b4105803a 0xfb40bc817f08a6 0x10ac198810507d2 0x49c00b8303084e))) (q (q (w 0xeec0af844f0b9a 0x416002896d0792 0x41416282c91175 0x24c00980a30092) (w 0x1d242e18001002e 0x24d2024c091024e 0x4a2051c0070a4e 0x24d408180450096)) (q (w 0x4024889b052a 0xb2402f8974808b 0xca02fc001052a 0x17c46588bb144e) (w 0x414a80910086 0x11400480770b22 0x12444d82950146 0xce00080170126)))) (q (q (q (w 0x1b4409e83ab0c71 0x226a019c0430066 0x401981310526 0x2b5445784aa8067) (w 0x11609387310d06 0x266c4df801d0a49 0x1f7a00ec869115a 0x742718049839a)) (q (w 0x5c0228431029a 0x14bc15587490bbe 0x1592022c12709c2 0x1b342ff8a7302a6) (w 0x1b4c36486cb15f6 0x103402481430d8e 0x5c218814d003a 0xaac3b185810eee))) (q (q (w 0x7609384e10a5e 0x4f431c802f04ad 0xd34022801d0da2 0x12644028365058e) (w 0x137c26e841f08fa 0x10c04980130556 0xcc0c18001002e 0x24409384e10a5e)) (q (w 0x2a9c1fd8696803b 0xbac09980af0182 0x3c02486c9136a 0x7414a8267082a) (w 0x138400984ff0a5e 0x24c26181270ec6 0xcc0c18001002e 0x741498838803b)))))) (q (q (q (q (q (w 0x233c31c401d8002 0x1c2c08887268067 0x2b94088846a808b 0x12c03b4049824e) (w 0x60c0eb80a304e2 0x124040808707f6 0x56c215831f015e 0x11c1b9884310be)) (q (w 0x3c5538591005e 0x44a982950796 0x5c00e81270086 0x2bc2a740478122) (w 0x5d40bc80df115a 0x16441e5802f010e 0xb2418f838f0afa 0xdcc4218443058a))) (q (q (w 0x10c0008953052a 0x11c0f38091003a 0x740ab80430772 0x185200ec0910002) (w 0x4fc56080650222 0x137440283b8808f 0x18c2024c0910086 0x1bd4364870f13f6)) (q (w 0x233c553404b824e 0xa4c049c29500bf 0x741d980010092 0x24a00ec0910086) (w 0x12600082930086 0x2ac0aa4093919a 0x266c49240a382c2 0xa448f83c502e6)))) (q (q (q (w 0x8bc2604103858a 0x19643a581cd020b 0x40c03781390946 0x16440178307024e) (w 0x1d6432a4121954e 0x4e4094c6590cba 0xb1400b80890242 0x1d2c40182508113)) (q (w 0x4e4251800b0252 0x2240eb87cd0d1a 0x2a9c2c883b906e6 0x49c14a801d0122) (w 0x11f404980010526 0x15d2044c04309b2 0x12a402083f300d2 0x163c2f1891d13d2))) (q (q (w 0x1d8c3bf87770b02 0x1b2409386cf05f2 0x11ea090c6650d96 0xcec1dd842504ce) (w 0x270c36685dd0bf2 0xee41b981210206 0xc1c5538591005e 0x21ac2e441038d8e)) (q (w 0x6fc0094121859a 0x40a094c061136a 0x1b2436a86d105d6 0x130c26c847d0112) (w 0x10c14a801d0122 0x24c00b80010526 0x22ac2de84168113 0x49c36486cf05f2))))) (q (q (w 0x16f43448aa88207 0x40c57281539156 0x10fc26a85e70776 0x7416480890856) (w 0x41498127052a 0x1260248093002e 0xb342e484030e85 0x1d8420f884a8113)) (q (w 0x40e3b988aa8127 0x273c3c488cf0c51 0x24c34b81030656 0x49c003800d0696) (w 0x199436586c90d8e 0x24e16582dd0d8a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072762),(1,27202970889757340920266758),(7,86),(9,1425454),(10,104580938887724695827374139),(11,1966158),(12,1044953874295808135),(14,2072818),(20,1094503917638443208),(25,1080984870539100184),(27,104584701487576381735501911),(28,12886179918),(32,129660504260980009196535822),(33,2072797),(34,72544182829626578755510314),(35,70729244645768833521950762),(36,2072765),(37,13873068541700488462426),(38,1044962120566096015),(42,105565331259446),(44,1121499123901980838),(46,8117414171427267010700),(47,120959970836636),(49,9664061455),(50,12886081626),(51,134156727894237),(53,14942159963120948363279),(61,563013732679901244),(68,8966176076249078227008),(69,100066027552793),(71,1932094271880609806),(72,2072825),(73,1489763031644582920270841155521129810510521173760813826062),(81,1094501716333125815),(82,576529479565672540),(85,127006882078886),(86,65289816381322892860866696),(90,12886147150),(92,1040432681274704047),(94,16174817433),(99,9298239982621621100591),(106,4722911482202137485337),(110,12953542813),(119,8965694149300729634845),(120,14351864159359312551942),(122,828762948562706598),(125,111829881547431942942285874),(126,1040455771018879110),(127,8965964399368870273158),(130,337600488032502185956237463173409823645710),(131,70370489188366),(132,102264984453263),(135,133053793108082),(136,4722852930459380867114),(137,8929278079547182940186),(141,12483526683),(143,1288129555026100238),(144,1094503914952777792),(145,990878239953133709),(147,1572993),(148,1058451478098214927),(152,1581239),(160,138554706501746),(165,1819509228529090594),(169,579403091215375864702182219841),(170,1094477526137757862),(177,9298226493270062104711),(180,1040428282691068039),(192,127008761127095),(195,17780452892580513814275794922415415330),(198,136349643374657),(199,11585037196439035527179),(200,16711688345),(209,138554572742785),(210,106994657924858337414660178),(211,1558366973212573755),(213,4722848401019082498074),(214,3288653839),(220,1080966727188471920),(221,1089973376754573487),(223,129205167054990),(227,136352327991416),(229,1080959577744744497),(232,995414277858197657),(237,106115221545105),(250,11289668611578937106450),(251,594249909095414194049538252879),(255,9003105611335123452051),(259,576524531696025650),(263,511805950012342414503419243233543486767170),(265,12952510521),(266,4722848401019082522671),(267,16175161549),(272,1103452285570842680),(273,103367400792108542871592982),(276,38690238431659348105814095),(288,129207784399023),(290,1058470169864003754),(300,76170444067907463783071884),(301,1135039612953878729),(302,138551351017497),(303,12618437700773613142038),(305,1116998272918601785),(306,1288072927291588630),(314,103369872709855966212309014),(315,127558852329543),(318,213862125977699),(321,15089999657227778498594),(323,1135009371148263485),(327,108202661326189092844003375),(334,1135013221453201564),(337,37783396497502685851615297),(341,11142914389993918423082),(344,136904768413849),(348,1116998272919207993),(352,32040297801453765893636102),(360,13208337187768711700553),(363,106115422724249),(375,7018560560291902968519433935601686),(379,1932092074401251350),(382,3506368),(383,12766281934768450797660),(388,9187523493234663153830),(390,100617059180686),(392,4722830402015615115286),(393,269901155141203033518137425948),(395,129207784546474),(396,129207784546445),(398,995408227322675336),(401,563009333223759931),(403,247607957310063223079140941863),(409,563016481593196636),(410,16980123805),(411,112163609092249),(419,2332724718724998253256490438705158),(420,100617059221646),(428,1094496219781619895),(429,133605830836370),(430,995412625906122888),(431,138555110105305),(433,6936682921528885657740),(450,76170444067907463783071892),(454,2028448958170856153064497570005007),(471,108203325476538538166771791),(479,194620672491619),(480,194621209362531),(481,194621209395299),(487,1693423836756484184),(492,16107184240),(497,13208332681419566997542),(501,12618662923086179336214),(504,108207716328554185647472710),(506,7627077366491404415415201427030088),(508,1121528813870399688),(520,8458081755156015649691427482067026),(521,63145347830456800377835441619514777626),(525,9150404794861318774800),(526,576519582752784426),(535,15827824379233561034778),(536,11142698173774585741350),(537,114852675792886373519155245),(550,131954281414768),(551,3408064),(554,69518547866643542013296656),(556,131951865233435),(564,13651153631026661310514),(565,128655746629738),(567,9298240006267967611082),(569,12618392664777339625542),(577,67133518578307852735244229908848017442),(579,757657087291571744494617780242),(582,7545373322991838050063339166851124),(587,9150422813657874776121),(589,1085468125779116177),(593,136352328024184),(603,131954281480304),(611,131953878499355),(617,139104664527064),(619,91279249576271795492012046),(621,576490992228941846),(624,3539072),(629,93469629595694),(630,4722884429266077171738),(631,14351864145614343323654),(632,8633724794875492786192),(633,1747451634491162658),(634,14942159955973048975366),(635,15089733908562725388294),(636,1842027226665943074),(637,3449143),(638,3481969),(639,3514655),(640,3547451),(641,12214550551),(642,9335146978822566682758),(646,100616455266454),(647,12282175623),(648,132503433502859),(649,91280799156778150899605518),(650,1805998429646979106),(651,3187043),(652,132506654728362),(653,83572547919888),(655,8929061901822569136274),(656,127008761045162),(661,4722830383870988599310),(662,8966176069101917806726),(663,3547439),(664,12483518599),(667,1090000314990715025),(670,1094477526070321287),(672,3547447),(674,247607352773361936419642425368),(675,576487143736950798),(676,972878686863958166),(678,127005875183766),(680,14020088512500852293692),(681,972878135094853777),(682,3350845),(683,11806479192865622130736),(685,3547457),(686,576491542320398358),(689,3285347),(691,15052993570294320398402),(692,3285353),(693,864739512805802006),(694,134706416558269),(695,14228807859),(696,12765664863547799822362),(698,2028466291749516060052333485178886),(699,9298280542513307295960),(700,3408000),(701,12765664862997775466522),(703,103371643597288141908271126),(704,3514711),(705,188567989174286),(707,1558314196654506013),(708,16175128751),(709,136901748514951),(710,12482887707),(711,3514715),(712,12886179984),(714,247616118703174372530829410332),(716,14942313105852063088706),(719,122408203798455938494070850),(723,136355885326525),(724,1085494516071473297),(726,166029410197518),(728,1080963971429089297),(729,297139463225707137219013705794),(730,517249969361711970492114158092102511591458),(731,8458366497383761163934009743867930),(732,297140974715045566830390820916),(733,563013732679901276),(734,3481963),(735,16624574905800796888285198),(736,38688983926947801589170246),(739,16174096433),(740,126456722677824),(741,544997684231733304),(742,3416435),(743,282281160218219465731658104847),(744,7627097172625338603273428251639856),(746,1121528814138884313),(748,12953452697),(752,1053967119858139311),(753,3449209),(754,4722848418613416312911),(755,134156727894228),(756,284383374490713567236697926273087931102226820224155682),(759,1288072925882269707),(760,1116992773615525945),(761,576493741612089370),(762,9298276039463033012434),(763,8966171565502290649262),(765,136904701657304),(769,12282372246),(770,828746454143238289),(785,16712081561),(801,1058448728716075162),(816,38689869442725882091987023),(820,108202698242195238399959087),(828,1135035757279961163),(829,12618036865563303231567),(831,4464621029226292117529),(834,1094503917571096746),(835,139104396075234),(837,2535600816102142132265419658395682),(838,11745239175),(840,14942272563556993163270),(841,14832697501),(846,1085496718047707311),(883,131948911910927),(918,105563317993536),(925,122106119917489475700408349),(926,136903694680241),(927,3547423),(928,129758144512216),(929,1094503917638443206),(931,2028466290842674116885172300431366),(932,3383424),(933,576527280542253112),(934,8633918497494601515146),(935,309519165997517732023196090402),(936,3481959),(937,102816619348115),(938,12282380438),(939,3088512),(940,544999334170386520),(941,1058448728514674830),(942,11142297321521979711530),(943,828762948495417479),(944,1094478076094898346),(945,3506304),(946,2351232),(947,11142315338119512449038),(948,1094477525801844870),(949,111834013960417611940257874),(950,131951865233473),(951,1044962122311065775),(952,12618608874393092939858),(953,3481935),(955,3514703),(956,102814874558598),(957,3416379),(959,3440768),(961,3481903),(962,3449175),(963,8486367013419199496214),(965,2547999),(966,1022387491137445958),(967,4722830383871055749134),(968,9335146978823170875549),(969,1040432131183337622),(970,3416445),(971,14315123807345938333762),(972,1103450635766685788),(973,1085464277756878993),(974,136905573720217),(975,846779546229506199),(976,1058448728581857446),(977,1062978718233223343),(978,138548666662977),(979,136901480022191),(980,133603213631638),(981,1094504467595583658),(982,3416411),(983,129207784521771),(984,1094503917571162290),(985,886401642377635721902182555727),(988,132506654916783),(991,76171514204273961841959128),(992,1044962120432017583),(996,103366642786331),(997,13208413754460270542886),(1000,842274297670213779),(1001,21270183481367067735327128900281384994),(1002,3449203),(1004,12953444505),(1005,16174751920),(1009,102258474082319),(1010,11142315338119445266446),(1011,16175136877),(1012,9150639008432972570679),(1013,13651153631026661179442),(1014,1612416766616289350),(1019,828762948696744074),(1022,1396214296614469687),(1029,11585073225236054728730),(1031,3416427),(1032,138550948364315),(1033,1135043461780512846),(1035,1080969473349263407),(1036,14020088508102268911676),(1038,1080969468987310097),(1039,3449191),(1040,58034896346019169085022272),(1041,1080969473349509184),(1042,1974508),(1043,16711885004),(1045,9298280542513307254996),(1047,16712106200),(1049,9298280542513911234761),(1051,12953551025),(1052,1581244),(1053,131951059746895),(1054,1094477526070509718),(1055,1094477526070542490),(1058,116561923940489),(1059,14564253830),(1060,133605831188693),(1061,1094498968359362743),(1062,563016481593032760),(1063,576511335945879578),(1064,1414199006430904349),(1066,1099011915513651410),(1068,940873120095320660024565923891),(1069,109412398870107956041179215),(1071,14564294809),(1072,1558384020005216334),(1073,10470228112),(1074,106115422945437),(1075,1135039063265132748),(1076,15503999174),(1079,1292563883072307222),(1081,8966176068551893532811),(1082,9298212957725321977899),(1083,576509136654090262),(1084,12953518225),(1086,12953452681),(1087,856730677998323770544490209351),(1088,576509136654090295),(1092,1802329),(1094,1288072925882269703),(1096,576527279736946744),(1097,13208413754460270772294),(1099,576493191252230170),(1107,129758144512204),(1108,1396163716999209010),(1109,3473536),(1110,127558852821192),(1115,127008761110705),(1118,576524531696156754),(1119,108207457556220447719874639),(1120,14497153181),(1121,940906974040006873023993561147),(1122,1558296054712582203),(1124,1769565),(1127,14765621401),(1129,869297544366366874),(1131,851278747542053002),(1133,1089973376687415471),(1134,101167352135815),(1135,1085494517279613073),(1136,1116994972370542650),(1137,846779546095444138),(1139,123616834470152191827386402),(1140,1040432681274515591),(1142,16617195862012337906097615151594356742),(1143,16617114724944771795730637837180223498),(1146,12765709907790410670109),(1147,1053945679448522926),(1150,128654538793103),(1151,16617195862012035674647215093927985158),(1152,133605831155925),(1155,13577348635934797389872),(1158,10201727066),(1159,13208337187768711700559),(1161,8117522258917835604108),(1162,114852675792886373922201692),(1164,8965964399369407144070),(1165,76171477315286115515269330),(1166,103375480398456633684475911),(1169,222108463186019),(1171,1630361895557636173),(1172,544759209075239204665674637457),(1174,127008761258150),(1175,136904768684215),(1177,1094504467595583709),(1179,136904701575351),(1180,133051377188978),(1181,103371643597287042329468950),(1184,16175136935),(1185,1094503917571219660),(1187,76171477315285565692346578),(1189,15906570445),(1191,1094477525197996179),(1192,34760233285634986286137366),(1194,12618090910408166268950),(1195,12618090910408166268998),(1201,576493741612023834),(1203,133051108687986),(1204,8633913992245169733770),(1206,129207784259722),(1207,12953264273),(1208,1094478076094660755),(1210,9731948684),(1211,128104916983948),(1212,76171292834334579537576138),(1214,103366643761299),(1222,1053925883809448025),(1224,576487143736950822),(1226,1035911485299933273),(1227,96768768532615),(1228,116008678514822),(1230,11585118260682304167978),(1233,792711608869969935),(1234,1540279456911474743),(1236,136905574211810),(1239,100954161410866409458188302),(1240,1135039063265132714),(1241,562985691509047338),(1242,105557411618831),(1243,8929021365024385925136),(1245,101167351849095),(1246,1135043461848514738),(1247,127008760971398),(1248,1094503917571063974),(1249,1035933472713662528),(1250,1094503917638443174),(1251,12416573610),(1252,14832787602),(1255,2028466291749516073564784185065478),(1256,1414224295265525786),(1257,1080947478754426897),(1258,1058470169796796554),(1261,138553297805468),(1263,139101174456496),(1267,133605495578802),(1269,128655344214191),(1270,203417369329699),(1272,12765628834750780792858),(1274,136904701657263),(1276,116562394153159),(1279,133605830647955),(1280,1116992773347287094),(1284,96768768655499),(1285,1089973376754573478),(1289,6936818041062713122950),(1290,13208337187767973437478),(1291,224308023345251),(1292,1135033558256771143),(1297,10201186369),(1298,13355924648408021327914),(1300,101716570980494),(1301,76171477315285562806436023),(1302,13651113095330339184727),(1303,132505379897520),(1306,702640714290946076),(1307,9150404784419448447030),(1308,12618090910408166268953),(1310,113643749955257346237980728),(1311,128105386918038),(1313,1094477526137757831),(1317,1040432681274720431),(1318,511845830827585578781057061702583154311216),(1319,563016481593065532),(1320,601692661014597148005957599258),(1323,1135044011537260737),(1325,11437499272096421175318),(1326,576504187979350030),(1327,1089998118584795319),(1329,100617059246230),(1332,12215058455),(1333,1139547611231748280),(1334,7526974223339490459784),(1336,28455182449),(1338,12322888959833657655343),(1339,1396163716999208998),(1341,1121528813870399705),(1343,138554573168781),(1345,1085463728604979342),(1346,109412398870107956040917039),(1348,126454038577217),(1350,1099011913835569335),(1351,837770698042949747),(1352,123617129618052973334986786),(1353,63145794043468081231188187460934246448),(1355,138555110064257),(1358,1139543212782420144),(1359,136355549028477),(1360,824255500577259655),(1362,1558296054712647739),(1363,12886179992),(1365,1540340479873966102),(1366,132506923409584),(1367,136905573728409),(1368,138551351279740),(1369,1121529913650503855),(1370,16712081601),(1374,16711876801),(1375,16711688367),(1376,12886081614),(1382,8154312157676755361928),(1384,104580717175522187203534930),(1388,9298244509318174711965),(1390,136904701427887),(1391,10201284673),(1393,105565330522141),(1394,12886179930),(1399,20771641885506027784754795814830170146),(1401,1878051077896093722),(1402,1040455772025577647),(1403,4722884447410435317786),(1406,136905372565657),(1407,16712081624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088324 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224049852d00bd 0x137c21f81290596 0x12426e849508fa 0x1b54021801d0002) (w 0x26d427540898122 0x87c083814d00c2 0x1a5c0f380e90182 0x15043b0826b04de)) (q (w 0x1b3c08884e10306 0x1b1c36486c50112 0x10ac00e8001024e 0x226021804909be) (w 0x277a049c33510c5 0x24a081c00103be 0x12408188370bb2 0x7ec3cf87548127))) (q (q (w 0xcc0e685468207 0x5c093806f027a 0x10fc0c181950026 0x137c04980890876) (w 0xce02180010092 0xcc13584710489 0x10c02484dd0002 0x1045794033803a)) (q (w 0x1bc17c844f05fa 0x47c11b886e82af 0x55c387869f0a06 0x4ca08fc00f00de) (w 0x8dc06088a90f16 0x47c39586a500de 0x304083411f801e 0x184007812700aa)))) (q (q (q (w 0x238c0eb816d0386 0x79c00b811f0026 0x56613780e904d6 0x764009811f1581) (w 0x5642208a2f03c6 0x9ac13781e701d2 0x1374044849509be 0x24c01980430092)) (q (w 0x2460008091003a 0xcc430a81110c21 0x764022c017008a 0x125454e84de8223) (w 0x74021804909ba 0x10ac0888045023f 0x23dc048818309be 0x10c00080490066))) (q (q (w 0x1c22022c093024e 0x5c1dd841902a6 0x1414005811f13fe 0x203c022868d03ae) (w 0x9a402888f7089e 0x22409384df0856 0x24c01980430092 0x2440c18001003a)) (q (w 0x64c346800a808b 0x110c18f897480a3 0x4440f1811e8223 0x10c26f805111fa) (w 0x744b880910066 0x1160008049008a 0x60c0228127008d 0x22426f842b0122))))) (q (q (q (q (w 0x24c01980430092 0x24640ba89968087 0x1d542fb81030f22 0x124019804303f6) (w 0x1c1a00ec001003a 0x1c3c38486f50f66 0x2bdc3e482068067 0x8a437e40438686)) (q (w 0x1bb4397870b0e4e 0x11609380c7039a 0x20ca023c24b11d1 0x270c52e404988c2) (w 0x1da43214051824e 0x1b3c17c80508113 0xc9c4b140518d92 0x4fc30a40918be6))) (q (q (w 0x1c6451686f68127 0x40e1e983cd0e0a 0x1cd43878a390c79 0x16041b641118e02) (w 0xd6c04e87a8823f 0x1d4a0a9c1fb1096 0x249c2ca40998132 0x195c1dd891510b6)) (q (w 0xfb432a89c507ce 0x12ac51e837906ea 0x178c32586530e96 0x239c52641598efe) (w 0xde4250832d0ace 0x122423c833b134a 0x5340ac847d0916 0x15042f18785043a)))) (q (q (q (w 0x13843bf87950ab6 0x194c3248127089e 0x79c060864b0c82 0x13f4227880f1152) (w 0x49c27085411156 0x1d2c1a884ca82b3 0xab414185670912 0xfcc3a485eb0ab2)) (q (w 0x56e3a485c308a6 0x5fe11d84a70bd1 0x19240988a910c89 0x194c323828704fe) (w 0x120a0c2c4c30c82 0x12ac51e868b0412 0x62621b847f09d2 0x8340c282550519))) (q (q (w 0x16642aa818902fe 0x1f5421b84350ace 0x293c19985c30bd6 0x190432987490efe) (w 0x11fc2dd84e90c96 0x22f41a0865082ff 0x1a2c27c85a3077e 0x293c199820d086e)) (q (w 0x13a432586410ca6 0x12b4254847f0b76 0x1d5c23f875909d2 0x193a0c2c65d09d2) (w 0x177c172817f06ea 0x197427481850e92 0xe741cf856682ff 0xa8c1f982830ca2)))))) (q (q (q (q (q (w 0x192c32086530992 0xb34434887e830b 0xeec21182f30b82 0x19443278343117a) (w 0x1d8c2c78449002e 0x195c215865d09d2 0x130c0c2807b099a 0x5fc27487490bd6)) (q (w 0x248a0c2c65d08fe 0xdc445e859f05a6 0xe7c114834312aa 0x5c328864f0182) (w 0x61432481310c8a 0x11fc224864b0ca6 0x13a43b1858102fe 0x1d742e7417f8cba))) (q (q (w 0xf020c2c18b0ece 0x52c28b806b0a56 0x2a140c281c909e6 0x12140d2406b8316) (w 0xbe427a87470b42 0x2894337414b85f6 0x12320c2c1450292 0x239c23181898bb6)) (q (w 0x10b44ce84191366 0x13842808a710b7a 0x6220c9c27b00f6 0x4ac10d418991ce) (w 0x150411881e90be6 0xe8a0cfc27b09c2 0x7c4405885101f2 0x140447381890b2e)))) (q (q (q (w 0xc8c187827b09c2 0x16e42294189833e 0x10644d9819308c6 0x29c42de84fd133a) (w 0x1ec1aa84e10a02 0x10b4191830f04f6 0x64c17381868327 0x29c427e8453061e)) (q (w 0xc8c13d807b06aa 0x1b8433a8189085a 0xd542248a9f0e36 0x10b4191827b00f6) (w 0x2a7c0cf86bf0e56 0x27c20c3c6bf0892 0x16842cc8691073a 0x19cc16a82d30782))) (q (q (w 0xe320c4c7190dbe 0x1704195833d068a 0x216c196832f0312 0x19cc00b86ff05f2) (w 0x163c3bb87190dbe 0x50445585bd0ec6 0x17920c4c7370e5e 0x1cd20c9c39d067a)) (q (w 0x6544d8419f895e 0x69606e865a8343 0x18120e4c619026e 0x37449c41cf849a) (w 0x26c04a81c9039e 0x186204dc1310406 0x6960d2813712de 0x740748141020d))))) (q (q (q (q (w 0x1aa4058893911a6 0x1bbc037863b0262 0x26e0d2809b0d1e 0x604d80010281) (w 0x1572058c0c10dfd 0x6d419380910426 0x696270852f0366 0x9cc11780910439)) (q (w 0x6940e282b5056e 0x1aa2048c4e10a82 0x242058c1310162 0x1aa438c86df00de) (w 0x1af407c80b10262 0x26c34786ef0e1a 0x24608780018002 0xee41b9838b033d))) (q (q (w 0x10ac1f684d10736 0xa9c397845b08ba 0x178c34781c5039a 0x49c2bc87950efe) (w 0x1b4c048801d0e6e 0x143c354409b8002 0x4040f3800b1152 0x60c289826b12fa)) (q (w 0x155c0d982730d7a 0x1bc32d809b055a 0x1bbc39b86ff0272 0x244369868f003a) (w 0x22ac3c1877f09f6 0x409387490ab2 0x129c55583e88137 0xe742da40b187da)))) (q (q (q (w 0x2c4229832f0e9e 0x8ac05789b10792 0x19cc11d82370d52 0x160436987190dbe) (w 0x15e43ca84fd0ec6 0x6cc0c18737045e 0x1a3c03781b5029a 0x409388ab0f06)) (q (w 0x232426740b18e5e 0x1cd41c58aaf08fa 0x1e540c487290162 0xa9411781270af2) (w 0x4369809b0552 0x1cdc37780910e1a 0x1e6a04dc6ff003a 0x186404d80b183c6))) (q (q (w 0x1b4c09c813f0cb6 0x39a000c0010122 0x129c2d940918232 0xc1c222409b85d2) (w 0xb3c22d84f70ace 0x64c19581dd05aa 0x19cc39482f90312 0x1cdc00087190dbe)) (q (w 0x1dcc37f86ef0e1a 0x14dc00e81411156 0x3cc07b812d0d7a 0x1864386800101f2) (w 0xdcc46040e7827e 0x15d443b82dd0203 0xec17a832900da 0x39c1ca83970266))))))) (q (q (q (q (q (q (w 0x1c6433981390cb6 0x1eb437f86ef0e1a 0x5043b184ff0af2 0x5bc0e0410f803a) (w 0x436989b703b6 0xb9443b407980f2 0xe741cf8567059e 0x1a427b8079021e)) (q (w 0x19cc030812f00da 0x1c3439b87190dbe 0x740a086ff0dde 0x1aa4531800080db) (w 0x2bc05980c10c76 0x13fc37f806d0266 0x1b600e81410ec6 0x259c09f87d90da5))) (q (q (w 0xbba000c0010c32 0x1b403cc3450176 0x1bfc377870d0002 0x15e43d6877f0f0a) (w 0x740a0876309fe 0x1af406e86d28003 0x3b407c80e70cb6 0x292a000c70d0002)) (q (w 0x5d40de406d938e 0x2a073c19502ce 0x1b1407389bb1042 0x1b440b3875b03f2) (w 0x1b409881950a32 0x3e42c140e7832a 0x1b52087c6c907d6 0x4c4363837d0492)))) (q (q (q (w 0x5043d8810e8283 0x2bc52580e70d5e 0x2c0618629013a 0x4c43c9806d032e) (w 0x292c0b38a2900c2 0x1b541be889080db 0x18a436383ed0492 0x1b401380c507d2)) (q (w 0x49c3c98a4b045e 0x1b22013c1670262 0x282c0c083bb12a2 0x79c07381670262) (w 0x1b1c0598001004e 0x24dc36a40278262 0x1b1c013837306fa 0x39c46d40278262))) (q (q (w 0x2e2036c1310cfa 0x9c314806d048e 0x2e2013c1310cfa 0x59c4e2817902fa) (w 0x9e098867d004e 0x1b601383cb14bd 0x28fc50988b7132d 0x59c036826704d2)) (q (w 0x19f401383cb0ede 0x604525406d8262 0x19f401383cb00da 0x19f41e585210262) (w 0x1d2036c131004e 0x5f43e080230a22 0x2e203ac1310cfa 0x4c433e807503b2))))) (q (q (q (q (w 0x4c430586c5103a 0x1b4419886c480eb 0x7040ec81310c16 0x4c433e816700ea) (w 0x4c40eb867c80eb 0xdf411040e780ea 0x9244f586d5151a 0x27406186c70c52)) (q (w 0x8bc00581fd0f26 0x39c05c8a0902d2 0x59c013806d00ea 0x9e09881270cfa) (w 0x15aa036c0f90265 0xdcc06a407586fa 0x17d2045c1310116 0x1ea05cc4c30f1a))) (q (q (w 0x1e3c31a40c388fe 0xef442d40e78c4a 0x4ce4e08000821f 0x1aa0a0c18b0fa5) (w 0x16f40f881e903de 0x138445581410a5e 0x18c41be870e80d7 0x5061b783710686)) (q (w 0x49c54b81e10fb5 0x1874272861682d3 0x6064de800082df 0x49c15b8ab502d1) (w 0x5a600e812703c2 0x68c43c418987b2 0x64431f418b824e 0x13940c5816f0276)))) (q (q (q (w 0x7454b81270312 0xcec08f412782d2 0x5be037806c82d3 0x18f20c4c1270ec9) (w 0x253c000418b8bb2 0x4ec0c586d48323 0x1b220c5c61b027e 0x192400e86d701de)) (q (w 0x17ac42c40ef824e 0x49c3a485f3109e 0xa0407586c90742 0x4324801d0dae) (w 0x5cc02c40eb81de 0x64e12582b101df 0x1a5c0608129020d 0x1eb447a86cf0326))) (q (q (w 0x2ac457280ed0af2 0x3ac362801d0d5e 0x49c0078aa70c92 0xe6c3cc80668253) (w 0x16f442d83bb0772 0x19520cac1271156 0xeec1e283ed121e 0x67e1c589a90972)) (q (w 0xeec009828f0c89 0x1d043d181930caa 0xc6c18a82871266 0xee41cd83b5099e) (w 0x195c0cf847d0926 0x1d2440f85eb032a 0x745588ae50efe 0x4a409c876d0c9a)))))) (q (q (q (q (q (w 0x49c0078aa70716 0xd7400f8a6c8253 0xc720c9c02b0592 0x64c05683b5003e) (w 0x56432240ad8056 0x128c09c876d0be2 0x5c00e8ab10252 0x1db40ca865682b3)) (q (w 0x1b3a0c9c0170272 0x1eb40c9864911ea 0x2b9400e8ab10af2 0xee20c9c127002e) (w 0x164400e800b015a 0x154c2c840ad954e 0xc941cb419f954e 0x3b41d080c1020e))) (q (q (w 0x3c0ac86490d2e 0x2ac42bc87ad002e 0x4a0d1c127003a 0x65c08d81a584ca) (w 0x252c22341978332 0x67c0578197084e 0x1d8c27f8193002e 0x49c57281a3003a)) (q (w 0x46c4648396832f 0x65c179805310e6 0x2b942bc87ad0346 0x68a029c1270326) (w 0x2944139826d0132 0x3b41d086af0ed2 0x74558864901d6 0x14c056800715ca)))) (q (q (q (w 0xebc32a4099824e 0x207c4de83bb078a 0x64c0ac877f03fa 0x2b404c81390eda) (w 0x128c00e803900a6 0x14e093800f0252 0xa943a584c502b5 0x2a4a04cc127054e)) (q (w 0x49c156823b0e9e 0x239c245874a815b 0xe742b380ad0552 0x17ac19780990b6a) (w 0x19343a485590b86 0x1db4320864b0ca6 0x1a5a04cc1270272 0x1b3c54681211102))) (q (q (w 0x1b44267881908fa 0xec2ba40ad824e 0x220408382df0022 0x11f454686970182) (w 0x49c19d86cb0cca 0x29434584a88023 0xe5c05682890022 0xcf42f185eb0f5a)) (q (w 0x1dfc3a485790676 0x3b41d086af109e 0x199436180eb0da2 0xc1c57280990c92) (w 0x128c00e885f1562 0x2a9c0298373001e 0x1912008c1270252 0x279c1ac81e71152))))) (q (q (q (q (w 0x13441658287054a 0x197c412842b0636 0x276c093839b0272 0x1dfc27d87490bd6) (w 0x49c008801d001e 0x247447f832a8077 0x27c417c812d01ee 0x1e1401c846b15a2)) (q (w 0x1eb445587730efe 0x412029c1270af2 0xfb4009889100de 0x116c22b81c503ba) (w 0x2a9c31184a30072 0xee41b9805f060e 0x49c00885910076 0xcec34883988133))) (q (q (w 0xeec1e085f50b42 0x247404c842b082e 0xf5410b846b05f2 0xe4325864108c2) (w 0x1dcc3bf87850c46 0x15e43d688ab0b7a 0xb2409c801d15ca 0xec1dc837300be)) (q (w 0x49c5538011001e 0x10f419d89468133 0x26432a88250cf6 0x17c1dc82c906e6) (w 0x3c3bf87850076 0x4e43118039003a 0xee0938aa70022 0x14a02fc31b1049)))) (q (q (q (w 0xe843658665042e 0xdcc183801d1562 0x3c324805f0772 0x14e008803b15ca) (w 0x22041ee809b1151 0x1a5c36685c903ce 0xbd442a84790776 0xd8442483590d9e)) (q (w 0x233c1da88f5072e 0x207c3d6833b067a 0x15e4427805309f6 0x3b41d080390efe) (w 0x1abc5588ae5001e 0x1b0c36580eb003a 0x44224803b0c92 0x1b32008c127154e))) (q (q (w 0x1b3a01dc613027e 0x1cca029c615027e 0x17e093872703ee 0x1b5a04cc13f0a35) (w 0x29630e809b827e 0x16fa056c1950001 0x3ae0a281470286 0x49c1a1847f1179)) (q (w 0x3e413d8260820b 0x3dc17d83988243 0x1e607980788253 0x136a0a2c13f0c25) (w 0x49c27681f1035e 0x56e3d5800082b3 0x20c9c4750001 0xf14000419588f2)))))))) (q (q (q (q (q (q (q (w 0x67e23083ca832f 0x12b20d1c1270559 0x49c25441af824e 0x73e09384aa8393) (w 0x13320e9c12709a1 0x49c26741d5824e 0x7960fd800083b7 0xf220f4c4930001)) (q (w 0x118441541ef88c2 0x7ce2fa800083e3 0x20fbc1270ab9 0x49c44041f9907a) (w 0x7f648d800083f7 0x1702101c7430001 0x49c3a44205824e 0x836093874a8413))) (q (q (w 0x1382109c12707e9 0x49c3bf4219824e 0x87e0938578843b 0x22aa110c1270ec5) (w 0x49c44b4225824e 0x8ce42480008463 0x211ac4610f7d 0x49c33042438bce)) (q (w 0x9464808000848b 0x212bc4610a3d 0x49c107426192f2 0x99e2308576841f) (w 0x22f2135c4610ad9 0xa4000426f824e 0x9e652180008053 0x213fc7610001)))) (q (q (q (w 0x28ac000415582aa 0xa1e2308a568503 0x2146ca8d0001 0x49c2f9429394d6) (w 0x7fe0ff8000852b 0x104a14bc12714b9 0x49c10a4299824e 0x49c2db8000842b)) (q (w 0xa8e3428000853f 0x2642156cab30001 0x49c1e742af824e 0xb2e093878e8587) (w 0x104216fc12712c5 0x11840dd42e5824e 0x3fe07f80008377 0x213a175c9190001))) (q (q (w 0x118440942ef824e 0xc060938af685eb 0xc42182c83f0001 0x49c114430f824e) (w 0xc46093841c8453 0x21da083c127020d 0x49c22a4315824e 0x19e03380008637)) (q (w 0x81a18ec7a90001 0x14f40004207824e 0xc960938432863f 0x44a051c0a30001) (w 0x1184022411388c2 0x35609380d4808b 0x6aa021c1270085 0x250c00041ab824e))))) (q (q (q (q (w 0x40e2308102864f 0x2088c4610221 0x49c0a540898112 0x54e0a980008297) (w 0x2e2045c1270115 0x205cc001024e 0x49c073433593ce 0x1ae093806a81cf)) (q (w 0x182a000c0110001 0x8242ac40118836 0xd061c58a68824f 0xd36110858104e9) (w 0xd061a0800f06e6 0xd3e2a883a10d3d 0xd3c144828b0a89 0x198c35080b30272))) (q (q (w 0x3c10485eb0c8a 0x1ab41a086ab109a 0xae2144c373003a 0x213451b86250116) (w 0x7435683410d56 0x1cec1a7408b86e6 0x22c42f83070b32 0xc541b682e3067e)) (q (w 0x28dc42681c90512 0x17ac2c083410d56 0x1ab410482210bbe 0x1a84322800f003a) (w 0x22e1b986990cc6 0x1e5c1a380f10bdd 0xdb417182d5067e 0x8842c084ff062a)))) (q (q (q (w 0xa2e2c084728513 0x15142a1832504f9 0x1fac13781ed047e 0xa24145836905a6) (w 0xa84432869b0d2a 0x88434c86630d42 0x8743ea85eb045e 0x11fc10485df0392)) (q (w 0x3c0658373109a 0x7b642f83070116 0x13bc078818f077d 0x10dc10940f18a2e) (w 0x75407885af09e6 0xa1406140f184f6 0x15a428a83bf0426 0x3c40fa85330ac6))) (q (q (w 0xb8c3f5826f07ae 0x1a6433186a106d2 0x140410e87d50bd6 0x8242ef81c90432) (w 0xdcc426823b08fe 0x3a061c0bb017e 0xa0c52740f188e6 0xdb419f85670b2a)) (q (w 0x3c417180c312aa 0x3c18381ed0d2e 0x1a6433186a110be 0x8842c0808b0216) (w 0x11fc10485df0392 0xc4c0ea408b86e6 0x1a9a061c47f0aa2 0x75415b81e10896)))))) (q (q (q (q (q (w 0x22c15c82b304e6 0x8bc2ef85eb0392 0x127c23f884d0412 0x4ec303408b86e6) (w 0x3c534834c81e3 0xdcc04586ab0716 0x22c00e86ac8117 0x25543c2821c8117)) (q (w 0x7b6117884c831f 0x4dc312896f0c0d 0x19145718645026a 0x217c04883b88427) (w 0x1ab41a580b88123 0x4641dc40b9803a 0xc434981228233 0x16c0ba80908247))) (q (q (w 0x8ee0178081010a 0x10ac2e189070d45 0xc8410486ab07d2 0xedc42f838b108e) (w 0x2402780c901ca 0x75c0b686a700ee 0x5d403e81e302f2 0x1a52027c02f038a)) (q (w 0x38416e8a1315de 0x45c349811d0d56 0x1dc12981190736 0x244353885f119e) (w 0x21c3cd805b00ae 0x1a6433186a1009e 0x1a5c017801d0d5a 0x13e109823b12de)))) (q (q (q (w 0x16c42f811901c1 0xb4c1f780b880fb 0x22c1c586a30d56 0x39435383e90152) (w 0x5d40f1817901be 0x84003807d010e 0x8ec027801f0046 0x3c34d8213005e)) (q (w 0x15405e85b0805f 0xbe34d802f0c0e 0x1a5a027c0a10695 0xbc312813d10fa) (w 0x22e0f3819480ab 0xa4434a808f0441 0x84c15a8a690d3e 0x4f434b408f805e))) (q (q (w 0x214030808f0143 0x156017862500aa 0x189402a81df0141 0xbc31280f1005e) (w 0x1560ba873c805f 0x41a047c343040d 0x11f404540a182b2 0x2a617382d08117)) (q (w 0x63a05cc8ed0725 0xbdc11040df86e6 0x3c609381a281c3 0x45e1fc8a7b0091) (w 0x46616383ff03e1 0x7ea093c3730391 0x1b4360415986e6 0x13fc2f581d50e22))))) (q (q (q (q (w 0x41a036c2210412 0x1ff413641a380c6 0x1b720f8c273054a 0xaec36c86db040a) (w 0x90a102c2bf057a 0x5cc101420784a2 0x17ec0fe41338266 0x90c004834b09a6)) (q (w 0xc9c151815b0606 0xb620b9c197062e 0x4cc18b815b02c6 0x740cb8173058e) (w 0x7f4258802882b7 0x4cc0cb89f90326 0x65c2fd4163803a 0x15bc0c0416382c6))) (q (q (w 0x229c162816303fa 0x229a0b9c01d032e 0x5ce0cb81730592 0x98416383fd0051) (w 0x5cc210801d0592 0x27e40fe402982b6 0xa400e813302c6 0xbb44a082608053)) (q (w 0x4cc0cb82c5125a 0x56c0b98421003a 0x211c2fd40298052 0x241a581f310d2) (w 0xa40ce4009800a 0xae2004c00902ba 0xf9415980e307fe 0x38453b82cd045e)))) (q (q (q (w 0xbc10c80c10a82 0x12cc45640e38d26 0x44ed829d093a 0x76c17f413380ce) (w 0x38c2c7879504e6 0x5841cd8221043e 0x53400481910266 0x13c0038097137e)) (q (w 0x8cc19d834b013a 0x19c23e800f076e 0x17ec0f940098052 0x261db82330012) (w 0x7e403f80af0345 0x57c0ba817b0026 0x1de418f8279138e 0x13e074827f022a))) (q (q (w 0x88203fc1130d8d 0x18dc31882f9085e 0x1fc05a800f027a 0x25e0dc86ba80ff) (w 0x2760cc815f0015 0x38e20385d515fd 0x1a4a089cadf0d91 0xe2c25f83b90816)) (q (w 0xe2c55e82530002 0xadc0ef890c822b 0x4ce08a8113049e 0xfa44d783310635) (w 0xb3416a82cf0e8e 0xdb41b78345067a 0x87411287850ee6 0x3ac148806d07a2))))))) (q (q (q (q (q (q (w 0x5c534886300c6 0x4c14984bb08fa 0xdcc0b6817904e6 0x77c1598abf005e) (w 0x93c55a8abd056e 0x1b600781330262 0x1b3204cc0990e59 0x16c1878081009a)) (q (w 0xdcc00788270166 0x26405a813d070e 0x1540bc817702da 0xb341f48a88809b) (w 0x16401781fb0596 0x1bc02d89130536 0xe040268629104e 0x1540bc8373076e))) (q (q (w 0x3c0e2816d02ea 0x13604c80b5003a 0x1641f481cd01cd 0x117414d88470c72) (w 0x244c0b8802d02f6 0x209c02d808712ee 0x18a400e83b70702 0x8c02b807680b3)) (q (w 0x102c1788085010e 0x7a41d68693108a 0x16403bc82f0772 0xfa202cc00100de) (w 0x25dc0b8802d108e 0xc3c02d86cd010e 0x4f403b8373104e 0x2d4000800f0166)))) (q (q (q (w 0x26402680590132 0x1b40008013016a 0x1361878a88805b 0x18414d87a100a2) (w 0x21c041891302e2 0x209c3d3805b14d2 0x75c346884715ba 0xedc1c08099016a)) (q (w 0x3c1b9801d0002 0x178202cc02d00da 0x47415689f501fe 0x102c178808705b6) (w 0xeb4349868d108a 0x41dc80550132 0xb402c882f03d2 0xfa2016c11500da))) (q (q (w 0x100412481610612 0x5241f1866c80ab 0x8a439240598286 0x1ba438386f9003a) (w 0x3bc497406d8e3a 0x81447740778492 0x20c444836a8107 0x19b41cd839d073e)) (q (w 0x13fc2c080790e26 0x39e110858f0252 0x10ac07183330e45 0x39c1c982f30846) (w 0x1be41a182210b1e 0x7bc34387250e0e 0x74c139812481c7 0x108c2378a7f0856))))) (q (q (q (q (w 0x39e26181ef01c6 0x56203ec12300f9 0xe741cf83b90106 0xba41f840ef8736) (w 0x273c1e1802903f6 0xe5c4f880150652 0x13dc2d180ef154a 0x131c083888d00d2)) (q (w 0x1c2c38b86710d76 0x163c10c873f0182 0x81411287510442 0x1a61cd8300802b) (w 0x13da077c20509e9 0x814277411d840a 0x49610285b48247 0x83a099c2050d15))) (q (q (w 0x8140a54143840a 0x1ae102806a8293 0xc12061c2050185 0x22c0fb404f809e) (w 0x1a741e3408b841a 0x5660b582568297 0xa20adc0b3061d 0x4541404161831e)) (q (w 0x13c0aa87d1013a 0x4f4000863f048e 0x47a04ec1310dae 0x3540fb822108ca) (w 0x86a06ac239016e 0x45611b81af08ca 0x26e35681310135 0x13fc13280af0935)))) (q (q (q (w 0x1b5c09e863f0442 0x1bcc04e88110262 0x276108809b0c3a 0x409e879b0c7d) (w 0x187404e801303ba 0x4c436b82110136 0x9ec2e886be8137 0x82407885c30bbe)) (q (w 0x1b3c07c8156813b 0x19a08fc6af0d92 0x27443a4067893a 0x63454481b307de) (w 0xc0c2138051039a 0x66c1b1805b14fe 0x12dc04c868d0026 0x117400b82250f06))) (q (q (w 0x5f4287802d07d2 0x8bc000829b02ea 0x8c00f89bb04ae 0x1409880610042) (w 0x8e298801d000e 0xdf447081210c7d 0x6340898a890b96 0x1dec09884b7001e)) (q (w 0x1f40404051843e 0xfbc2e8863e80c3 0x3c40c68a89027a 0x27610485df0b86) (w 0x7140e68aa10025 0x19fc36a409d813a 0x12dc04e86cd0c52 0x3c117850f0262)))))) (q (q (q (q (q (w 0x72a04ec01d0046 0x1bc0da81c5010a 0x4c115814d02e2 0x3c600b875f018a) (w 0x4f431f81210c61 0x3c4028849702af 0x1dec11287830046 0x23740f3801d043e)) (q (w 0x70c0d24051813a 0x8c41158183015e 0x1b243e580f9029a 0x1abc36686d10daa) (w 0x23740f380511386 0x89427f8751013a 0x5c01181310442 0x564057816e80a3))) (q (q (w 0x47c110802909fe 0x1abc01386c9013b 0x5c00780070262 0x21d400940f180a2) (w 0x79c4b482310242 0x140ac822d0052 0x3e40b58023000e 0x58e00e821f0ef6)) (q (w 0x4c13d89d10385 0x2bc06282650c7e 0x13fc3bd813d02c6 0x8c00e8221043e) (w 0x5c0b9c0f902d6 0x189a028c0f100a2 0x1440bbc13d0a1e 0x143c089405181e2)))) (q (q (q (w 0x2d2028c13100a2 0x58a078c13102e6 0x1b12078c0f1018a 0x1c0988027013a) (w 0x1aba04ec0f1001e 0x276098809d02ee 0xa40f382150e11 0x18c40628159045a)) (q (w 0x9ec0b58007027a 0x7438881310d92 0x2a0c03240f18d6a 0x274078801302b3) (w 0x144011813102d6 0x4c40b28158813b 0x6d42e383e081e3 0x18c4062850d029a))) (q (q (w 0x3c4009806f027a 0xb4c11287830ea2 0x4c436486e50e0e 0x183450a814481e3) (w 0x51622e808507da 0x204511807d0071 0x7140da806300de 0x5340b88025028a)) (q (w 0xac0304063827e 0xe456080c50057 0x48201cc1311446 0x8b404d806183ce) (w 0xe40b780af04ae 0x144078800700c6 0xbf427f800f0046 0x8943a887830262))))) (q (q (q (q (w 0x7404e821f0ef6 0x2cc28786288073 0x13fc01c86c502de 0x274078813105fa) (w 0xe6007802300a2 0x18e0b281d90381 0x14401180390026 0x191c01586088073)) (q (w 0x189c0628139027e 0x4c401c86af027a 0xe2c2a4402b8046 0xe6015824b018a) (w 0x2d404c806f09ad 0x8c11287830262 0x189a028c039029a 0x5c4028407d827a))) (q (q (w 0x79c0ab40518026 0x1dec03e8051045a 0xd2401c801d043e 0x92454740238046) (w 0x8c012802b005a 0xee44e781a68047 0x3841b9837b0b1e 0x1724366830f0442)) (q (w 0x1b2436286cb0cca 0x624132402b8166 0x3e4059802b004e 0x1abc36286c90c52) (w 0x4c400780390046 0xa43a64023801a 0xe7c1c9402b83ca 0x3841bb88ed0106)))) (q (q (q (w 0x3dc015834304be 0x14059826501d2 0x1b2c3328023001a 0x16042c780790352) (w 0x1b2411084ff0d8e 0x1b14013801d0dae 0x79c047402b8262 0x1b5411681f908fe)) (q (w 0xac3148047018a 0x4c436b86c70d92 0xae0b58023003a 0x11b433a82290581) (w 0x1f5423f80790252 0x23c27f85810b1e 0xe61a18221043a 0x11b2023c0c50a99))) (q (q (w 0x14d41df8467090e 0x188408e80ef0b46 0x4f411480790252 0x163c2c084ff0686) (w 0x84410e87d50442 0xf540118255001a 0x7401580470f4a 0x3c01580471446)) (q (w 0x4f42878630801b 0x28a2006c02b001a 0x8c0b58155063e 0xa4027819d001a) (w 0x14098800d0002 0x88c089400d8046 0x1604015c00f016a 0xf1c0a9806d0442))))))))) (q (q (q (q (q (q (q (q (w 0x2a2436640478262 0x4c411085810056 0x262015c0af018a 0xac0aa8175010a) (w 0x6c012801f018a 0x6e00680230262 0x10c40db845b0dcd 0x864157852f038a)) (q (w 0x5341e38183083e 0x7e40a98001009e 0x6c00680230262 0x5d40bd8086803f) (w 0x2094155815f0456 0x6c09888a70632 0x25b40c182190a5e 0x14006801f03de))) (q (q (w 0x2a9c53f8362804b 0x9a4301850f08ba 0x4c41168a3f11ae 0x8c00e8007000a) (w 0x268a003c01b0352 0x840d881b7038a 0x94003814d02e2 0x7bc002896d0306)) (q (w 0x3400f82190a5e 0x11c095807e800f 0x8c09880070a1e 0x14a003c01f001a) (w 0x2bc11681e701f6 0x6e0b281310446 0x7e381810f0df5 0x7c00d80730619)))) (q (q (q (w 0x95400b80970066 0x160403680070026 0x8942de87510442 0xf1c0a9821d0faa) (w 0x8c2c5801d001a 0x26ec0ec87da8037 0x1c009801b00c6 0x1d6c0f7831e8037)) (q (w 0x4c0b2801b13aa 0x14011800d000e 0x1e1cd8332800b 0xa5a006c0c901c9) (w 0x3e4357401b85a6 0x5fc32c401f8d92 0x9cc41c40218cbe 0x4dc30d861d149e))) (q (q (w 0x2843f181068047 0xae02b8258804b 0x11e19884f10655 0x15c04081090055) (w 0x8f401382b88057 0x4609f801080a3 0x14e0b6817907d1 0xfe01e803f0621)) (q (w 0x1e402bc2d50171 0x1bc433a81410686 0xdf41bb80cf0e1e 0x9cc02188e080c7) (w 0x293c1a18aa508fe 0x18c31e86310c7e 0xdcc1dc839b003a 0x8842c7858109fe))))) (q (q (q (q (w 0x3c10f85cd0206 0x7c18086c88087 0x18e007839b157a 0x1ce021837300ed) (w 0x1de136826b105d 0x3a41808abd0225 0xbc0fb81e700ee 0x3c09e806300e6)) (q (w 0x10c1b983b90736 0x39a031c0d1019e 0xbcc11186930232 0x3a4095861f0c6e) (w 0x15c42c382290726 0x18c431f862d0686 0x163c2f5804300c6 0x7411082090b02))) (q (q (w 0xdcc1dc839b001e 0x18e05686b88087 0x1ce00e86c10d76 0x1e419d805701c1) (w 0x13fc2c0858f032a 0x7dc110849d03ce 0x4c432e8a010752 0x1bc433a81c7026a)) (q (w 0x10c00e870f0e36 0x33c1b983b90736 0x3c1bb837d01a2 0x15c021802c80af) (w 0x273c1b3888c80af 0x1de07c88c5154a 0x169c18e89990519 0x4c4002800105d6)))) (q (q (q (w 0x163c03b88e10086 0x18f41bc822109fe 0x18cc31086310c5a 0xdcc1dc839b00ae) (w 0x2b6430f407d801e 0xeec42d88f50c72 0x10c0148009131a 0x18fc31883730772)) (q (w 0x203c110858f0c5a 0x2600e8057043e 0x79c03fc49d0329 0x415c83a903ee) (w 0x28041b983b90086 0x265416980e10676 0x3c31e862d0012 0x7402b807d14d2))) (q (q (w 0xacc13981da8103 0x1fa042c22f094a 0x2140fb81e7066a 0xb4c070833b0102) (w 0x28045348009132a 0x18f410485eb00fa 0xee41cd800f0086 0x18b400e863f06e6)) (q (w 0x26021802d00ae 0x44453480d504e9 0x1c3a021c2210b02 0x914351405792aa) (w 0x22a03ec69b0d3e 0x8e403fc22102d2 0x177c23f804a8103 0x63c10481310e22)))))) (q (q (q (q (q (w 0x56c391404b8086 0x4c402140858de2 0x23e0078009038e 0x97402580cd1099) (w 0x3c00e80090262 0x3c0048043011e 0x2d402687868087 0xa409880b30097)) (q (w 0x136004800f0086 0x2065348081005d 0x10c0148085009a 0x2aa026c009001e) (w 0x21e41178a77029a 0x1504166813b0c36 0x4c4355821903f6 0x240078085038e))) (q (q (w 0x144140811e810b 0x214117823d0572 0x3c02580b50086 0x146004801d009a) (w 0x1d408f82cd0145 0x1d6007813d004e 0x14403a807f005d 0x21402180b50096)) (q (w 0x2cc004804d001e 0x4c4040404b801e 0x3c02180850096 0x58431a40438012) (w 0xe2025c631061e 0x9140f6822703ce 0x18fc317863d0012 0x285c05440398086)))) (q (q (q (w 0x6c17d89cf023a 0x160440f867b025e 0xa431a8221043a 0x29a405d80bf0072) (w 0x74316804b015e 0x188431980090c62 0xe6021840f0c5e 0x13ec3c2811506d9)) (q (w 0x8a4316404b8bc6 0xe431b862f0c62 0x10c00e863f0086 0x1460d68a76809b) (w 0xa340ca80610c4d 0x7543f3863880c3 0x72415283ed00f6 0x18fc3148009041a))) (q (q (w 0x18dc10485eb0bbe 0xe4021801d0c7a 0x189415c81f680eb 0xcec0ca806103ce) (w 0x134314800906da 0x8842c086310c7e 0x74317821f0ef6 0x18603a847d0086)) (q (w 0x4ac09780410731 0xbe4110858f00c2 0x18dc3178631016a 0x5a01cc0430072) (w 0x77c0f0860113a6 0x2403f822f056e 0x134312862f0c7a 0xe40988a690086))))) (q (q (q (q (w 0x24059818e8073 0xe40168113001e 0x1e140c7857e8083 0x10e03e821d016e) (w 0x7402082870071 0x4c400780090086 0x10601c802d0082 0xe644ab839d11d9)) (q (w 0x4ac2c0858f006e 0x63c11080bb017e 0x188431980090686 0x7431f86310c5e) (w 0xe401680410c5a 0xde0f880c28013 0x97c3c2804b00ad 0x2bf400440398f0a))) (q (q (w 0x2412381ba8083 0x12e00e81a10087 0x1bc434988890391 0x13600e886105ea) (w 0x119c23e879d05e9 0x1b943758343077a 0x15e00e80090dc6 0x1b1c36482290d9d)) (q (w 0x1bc0da8045018e 0x4c10c852f008b 0x1864df814d02ce 0x1c4435680c10445) (w 0x4ac03483b880eb 0x16044ab80e106e6 0xe92034c3430442 0x2a94240857b0616)))) (q (q (q (w 0x1e740fa873901f2 0x11b4233847d0416 0x164c2d08535077e 0xb4c16a812301de) (w 0x1e4085812900d2 0x1bcc55886770686 0x163c2c084ff0e22 0x84410f85cd0442)) (q (w 0xe4c1cf833880f7 0x163c09181490ae6 0xe74041407d8442 0x16b40a48393073e) (w 0x1624040c01300de 0x1a409482d5059e 0x160427f834300f2 0x86429782210b1e))) (q (q (w 0x3c10f85cd0206 0x16a4032408387aa 0x3c207807b0106 0x10a041c009003a) (w 0xa9c0e940438482 0x60c46781b30736 0x108c214842b087a 0x4c0378a7505e6)) (q (w 0xb4c03486c90086 0x17ac04181ef01c6 0x14bc11087770412 0x3c207807b0432) (w 0x2182021c009003a 0x163c0218ac10162 0x10e004801d0442 0x63c091858506fd))))))) (q (q (q (q (q (q (w 0x119c0578147090a 0xeec3b5810508da 0x173400480cb0096 0xb3c0408343043e) (w 0x1e4034812905aa 0x163c2c084ff0686 0x40c10c852f0442 0x5c007821f0b9a)) (q (w 0x91c0eb80f48103 0x2a3a041c00902ce 0x21635a8557045e 0x1540f384690e1d) (w 0xeec042877904e2 0x6cc0a68183137e 0x4c03781cd036a 0x2b94032870b0106))) (q (q (w 0x15641ea80810d92 0x14bc10f85cd0412 0x103c03d80050432 0x5c004801d001e) (w 0xb4c04040558086 0x20600b800f00d2 0x73417987af0365 0x1b24383870b14ea)) (q (w 0x12c009806f0102 0x10c00b805503de 0x74004840f00f6 0x86429782210eee) (w 0x37c1dc4043801e 0xe4c2bd839b0256 0x1c4437986790686 0x1f2025c2210b1e)))) (q (q (q (w 0xb5416786cf027e 0x8a403c812905a6 0x163c2c084ff030a 0xd0c10f880f0442) (w 0x45c1f6804c80ab 0x15c37483e504b6 0x8242ef844900aa 0x173408182210b1e)) (q (w 0x10c025819f043e 0x3c03482cd003a 0x5340228012809b 0xb4c38e89bf15ea) (w 0xb3402680170452 0x1410c852f00d2 0x3c021804b033e 0x11fc0934045803a))) (q (q (w 0x1a4c38783ed0772 0x7412d8117115a 0x78c22e404d833e 0xb4c1de83dd07da) (w 0x8242ef804d00da 0x1b94384821d103e 0x67c0028060809b 0x2b94032804d0dca)) (q (w 0x10c00e804b008a 0x1fb41584055801e 0x1b401982d3077a 0x1b94026805f00aa) (w 0x11457280650e12 0x7400480430096 0xce007821d103e 0xe4c233835311d9))))) (q (q (q (q (w 0xee42d0839b077e 0x4a416a837301de 0xd0c034818f00f2 0x1c44379867700ea) (w 0x8842c7858109fe 0xbc060821f0b9a 0x88c16a81488087 0x63c17082210b02)) (q (w 0x87c2e6834313da 0x1bc40208016808b 0x16340f883ad149e 0x3cc02286c510c2) (w 0xe6c180839301d2 0x1a40c783730772 0x1504110858f0686 0x10c01780c10432))) (q (q (w 0x17340818033081e 0x10600e800f043e 0x77446f8aad066d 0x8d41dc40558012) (w 0xde401b40578716 0x8dc1ba8a5b0d6a 0x3a402b870f0072 0x2402a801304ca)) (q (w 0x13fc10485eb043a 0x30410c85410442 0xcc2078043005e 0x3c10f85cd0206) (w 0x1b940328ae5003a 0xde02086c90272 0x10ac02483330e1d 0xee43a0839b0d26)))) (q (q (q (w 0xdc0f7893b06e6 0xbc06082210b02 0x40c019840f0086 0x74007821f0b9a) (w 0xde02086e515ca 0x241c581191181 0x4cc0034055803a 0x22a40e783b903d6)) (q (w 0x8dc23f837506e6 0x177c10e870f0072 0x30410c85410412 0x219a003c66b0d92) (w 0x1541dc81ef075a 0xdc38580070716 0x103c021804115ca 0x1734081801d0012))) (q (q (w 0xcc017800f043e 0xb9402482f4806f 0x11400b86eb0d26 0x2b44180839301e6) (w 0x63c1b983b90736 0x8842c7834300d2 0x12c10f85cd0206 0x99a01cc01d001e)) (q (w 0x1541dc806d117e 0x13402f80070716 0x2b9403287090dca 0x30401b804b0072) (w 0x740048033005e 0x1e007821d103e 0x22019c00501f9 0xe600380378fb2)))))) (q (q (q (q (q (w 0x1c020c0bd0011 0x53c1a380e08087 0xb34196832f007a 0x71402981b3036a) (w 0x5c03780eb0bb2 0x9410c852f098e 0x1734081802f0182 0xe40098043043e)) (q (w 0x1c098800f0012 0x1c2403586b4804b 0x840868022807b 0xa1c126887905ae) (w 0x10400b806f020e 0x7401780c1004a 0x3c00480390026 0x742010c0070262))) (q (q (w 0x24ec1b983b9049a 0x8842c0802f0182 0x240108043002e 0x1e0038131001e) (w 0x1782010c7790111 0x47c362402383ae 0x91c1404025801e 0xa400e8009005a)) (q (w 0x91c3fb4039800e 0x79402783c70332 0x10e003800902a6 0x10a022c1d90295) (w 0xa401140398072 0xee2011c033000e 0xe6c525879301ae 0x1eb43ca829903ce)))) (q (q (q (w 0x9ec22782df052a 0x294304809301f2 0x74004802300ca 0x9c09f80070052) (w 0xf4409240238352 0x5413d8323030e 0x1c0c2807900e6 0x3c110858109fe)) (q (w 0x1ad2013c01d05fe 0x2b436740339186 0xcc03c8027002a 0x1a4c17f82dd04b6) (w 0xa4000839b076e 0x113c3ca880f0f5a 0xbc110858109fe 0x5600e800f000e))) (q (q (w 0x80404a809f0709 0xd7c1b6833b032a 0x400e83b906e6 0x5a013c00f000e) (w 0x9c349801504b6 0x160406080290002 0x3c003802f0442 0x56003802d003a)) (q (w 0x53430487e50125 0x364005822b0056 0xe1405380db01a6 0x14004826501d2) (w 0x14bc27f806f027e 0x4c01282210432 0x400a80290046 0x2e1dc801d000e))))) (q (q (q (q (w 0x2e00580af0a99 0x4004825b0d26 0x740038029002a 0x5bc03184c6804f) (w 0x273a015c00704ca 0x27c41cb82ef0e2a 0xac09580bf0087 0x1a4c17f82dd0066)) (q (w 0x4007839b076e 0x1e543d680070052 0x16b411084ff089e 0x1bc00e82190a5e) (w 0x2c00a80230026 0x2e00a8009004e 0x1bcc375827b0355 0x9400586b10b1a))) (q (q (w 0x4c0038029003a 0x1cca005c0150046 0x286439c87251126 0x217a00ac00f003a) (w 0xbc2011c009042e 0x9600480350812 0x4fc30983af0c35 0x9e0078823089a)) (q (w 0x5e41238091010d 0x94013803105e2 0x1a4c24e82430776 0x241db83a9075a) (w 0x87440f80070002 0x2c00282db003a 0xa6c02e8974800b 0x81c1dd802700b6)))) (q (q (q (w 0xee442f802306be 0x1c0008009000a 0x74005821d103e 0x1c1d48066800b) (w 0xd7c1034025803a 0x1c019c0250772 0xe6c14f4035803a 0x48413d83b903ce)) (q (w 0x1ac42c686f30046 0x1436280170dca 0x1c0008035078e 0x74005844f0ef6) (w 0x442ab8608800b 0x1dc3c34011827e 0x29400886cb0d5e 0x1eb40e281dd00ca))) (q (q (w 0x156c11084ff089e 0x1401780c10432 0x3c10e881f00b2 0x1a4c16e839b0016) (w 0x52c0038001003a 0x5f404840118016 0x75c16d808705e2 0x4401380310d1a)) (q (w 0x207c00480250776 0xeb41db800b043a 0x4600380010d26 0x8e383816f0d6d) (w 0x54416582a914ed 0x1bc132801f0046 0x22a00fc00f0182 0xc3c19d8723046e)))))))) (q (q (q (q (w 0xee41b987710f0e 0x13fc00f80130022 0x8642a082210b02 0x1401780c10016) (w 0x155a005c00f000e 0x1bcc131810700a2 0x156c36286b10b1a 0x30400e82190a82)) (q (w 0x2c0078005005e 0x1ee2002c007005a 0xee41b981fb059a 0x74014825b0d26) (w 0x40028039005e 0x10a005c00f000e 0x100c13b4011911a 0x4b4023815d003f))) (q (q (w 0x19422681850022 0x203c3d680290182 0x8843bb84ff089e 0x40028039005e) (w 0x4616e800f000e 0x1a340eb8acd01fd 0xe6c34980110062 0x1c00280010012)) (q (w 0x50c42d87e88023 0x113419e818b00fe 0x203c01480c100ca 0x269410485df089e) (w 0x217c18382210b02 0x2443483bb059e 0x5741f483ed00a6 0xee41b981fb059a)))) (q (q (q (w 0xe4017800b0022 0x1c0078001000a 0x6f40ca82691252 0xcec0ae805306be) (w 0x217c0fd89a5059a 0x2c00883b906e6 0x7411085810012 0x40028039005e)) (q (w 0x1c6a005c00f000e 0x3dc2ba40118586 0x1c2401f8002804b 0x7cc1dd8011004a) (w 0xb3c16a833b011a 0xe0c0fd89a5060e 0xa4004837310be 0x8242ef82210b02))) (q (q (w 0xe0078007003a 0x6d4023814d003d 0x1ddc0328817089a 0x96c10c852f0442) (w 0x460038029003a 0x7dc00c822f0019 0x6540f384030476 0xc424e81ff1392)) (q (w 0xee41d486930022 0x1bc07582650006 0x42c004800b0026 0x13fc01480c104aa) (w 0xe4017801d0442 0x3c0038001000a 0x17 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12886179954),(1,5030609575590904671722217790472219),(2,1573050),(3,115),(4,152),(5,136354945564751),(7,86),(9,1425454),(10,13208985781440458227810),(11,1966158),(13,463918595677175822),(14,253),(16,71031291772859287101030514),(17,86446682442445503471149078),(18,2028466291749516060052333485318150),(19,886440030384621472694265462863),(20,15772475506),(21,47524769207036846099781803780010795030),(22,2039922),(23,1490998),(25,1135043460707098738),(26,16644849821),(27,1581231),(28,12550856861),(29,126456723275878),(30,4746544398732206318193183795044386),(32,1974465),(34,132506588045487),(50,12886081626),(63,36574212297355938035589142),(88,132501688492177),(110,12953542813),(112,47834259308566),(117,247723820377620494),(128,13423059033),(131,1745010702),(141,12483526683),(146,63140865400599605772963154063910207522),(152,1581239),(183,10551947481162623344662),(223,129205167054990),(248,93698650796019504145473591),(253,48384350666807),(268,432),(270,420),(272,428),(288,129207784399023),(301,1135039612953878729),(305,1116998272918601785),(306,1288072927291588630),(327,108202661326189092844003375),(391,463919145969901590),(551,3408064),(556,131951865233435),(611,131953878499355),(639,3514655),(663,3547439),(672,3547447),(704,3514711),(726,166029410197518),(820,108202698242195238399959087),(838,11745239175),(841,14832697501),(952,12618608874393092939858),(970,3416445),(1004,12953444505),(1032,138550948364315),(1039,3449191),(1053,131951059746895),(1071,14564294809),(1075,1135039063265132748),(1207,12953264273),(1306,702640714290946076),(1376,12886081614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088324 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x98c12d810100fd 0xa400580170de2 0x1401c802f0182 0x1c00e800f0002) (w 0x87440f80268017 0x1c4010400d8016 0x11400681bf0d1a 0x1c00082410776)) (q (w 0xca006c00b000a 0x400e800d078e 0x6a006c00b000e 0xb4c07081070722) (w 0xbc06080650076 0x1c00080050072 0x22008c06f001e 0x7c409240198162))) (q (q (w 0x1c8c38986cd0e3e 0x207c0748015051e 0x87408387950a82 0x3ac005844f0432) (w 0x304006801300de 0x1401c802f001e 0xb741dd80070002 0xe6c1d6869310ce)) (q (w 0x4400c801d0772 0x4005800d0026 0x943b84011800e 0xb3c16a87130e0e) (w 0x41c0fd830f0b02 0xc1c00780c10442 0x24008837310be 0x3c060806f01d6)))) (q (q (q (w 0x40028039005e 0x2c0068013000e 0x5c00c8ac0800b 0x2c01a83c7000a) (w 0x1c01680070002 0x4a002c0410003 0x2408d82650fb2 0x3c060822109fe)) (q (w 0x5c0008131005e 0x1c1401e400b800a 0x864297806f0b5a 0x4c13284c71022) (w 0x13fc0038029006e 0x3c060801d0442 0x5c0008131005e 0x5bc001400d800a))) (q (q (w 0x16b4408800d0056 0xdc009806f04ca 0x1c014800b0216 0x864297822109fe) (w 0xbc00780c1003a 0x1400b80010262 0x2e01b80008007 0x9940da8451098d)) (q (w 0x8c0a8866900de 0x5c001800b0026 0x88427f80c1000a 0x87440f82190a5e) (w 0x3c0008131005e 0x20ec0768a348007 0x30400b810708b2 0x4098802f001e))))) (q (w 0xdc009806f12de 0x40048041002e 0xb4000800301ba 0xe) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h84 h90 h95 h97 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have good : Claims4 f s2088324 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1282 u81 81) u90 90),(R u84 Z2682 84),Z3895⟩,⟨(R (R Z401 u80 80) u104 104),Z1510,Z2968,(R Z4022 u103 103)⟩,⟨Z652,Z1888,Z3339,(R Z4122 u107 107)⟩,⟨(R u84 Z1021 84),(R u112 Z2261 112),Z3722,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z126 65),Z1370,Z2736,Z3920⟩,⟨(R u65 Z450 65),Z1606,Z3085,Z4042⟩,⟨(R Z719 u80 80),(R Z1955 u104 104),Z3521,Z4155⟩,⟨(R u18 Z1077 18),Z2339,Z3773,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1425 84),Z2793,Z3941⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1669 1) 34),(R Z3123 u128 128),Z4064⟩,⟨(R u16 Z794 16),Z2070,Z3579,(R u16 Z794 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2512,Z3823,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),Z2912,Z3981⟩,⟨(R Z613 u80 80),(R u34 Z1801 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4099⟩,⟨(R u84 Z952 84),(R u98 Z2160 98),Z3635,(R u84 Z952 84)⟩,⟨(R u84 Z1226 84),(R (R Z2619 u55 55) u59 59),Z3859,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1293 18),(R u84 Z2692 84),Z3902⟩,⟨Z406,Z1519,Z2977,Z4028⟩,⟨(R (R Z670 u79 79) u109 109),(R u40 (R u34 Z1906 34) 40),Z3463,(R Z4128 u109 109)⟩,⟨Z1037,(R u112 Z2267 112),Z3735,Z1037⟩⟩,⟨⟨(R u65 Z130 65),(R Z1391 u123 123),(R (R Z2752 u119 119) u125 125),Z3925⟩,⟨Z498,(R u16 Z1623 16),(R Z3092 u59 59),Z4047⟩,⟨(R Z723 u80 80),Z1971,Z3539,Z4159⟩,⟨Z1129,(R u112 Z2368 112),Z3789,Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1429 84),Z2859,Z3946⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1739 98),Z3197,(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2088,Z3591,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1186,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3830,Z1186⟩⟩,⟨⟨(R u15 Z315 15),Z1490,(R (R Z2934 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨Z618,(R u34 Z1813 34),(R u63 Z3269 63),(R Z4108 u103 103)⟩,⟨Z962,Z2185,Z3642,Z962⟩,⟨Z1236,(R (R Z2645 u119 119) u123 123),Z3868,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1341,Z2706,(R Z3908 u109 109)⟩,⟨(R u65 Z434 65),Z1529,Z2992,Z4032⟩,⟨Z702,(R u40 (R u34 Z1917 34) 40),Z3488,(R Z4132 u109 109)⟩,⟨Z1046,Z2294,Z3741,Z1046⟩⟩,⟨⟨Z185,Z1395,Z2757,(R Z3930 u109 109)⟩,⟨(R u15 Z518 15),(R (R Z1654 u95 95) u128 128),Z3111,(R Z4053 u103 103)⟩,⟨(R u15 Z735 15),(R u40 Z2021 40),Z3553,Z4163⟩,⟨(R (R Z1151 u31 31) u55 55),Z2374,Z3797,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1439,(R u40 Z2878 40),(R Z3951 u109 109)⟩,⟨(R u16 Z584 16),Z1754,(R Z3201 u61 61),Z4075⟩,⟨Z935,(R u34 Z2128 34),Z3596,Z935⟩,⟨Z1197,(R u34 (R u18 Z2560 18) 34),Z3840,Z1197⟩⟩,⟨⟨Z329,(R (R Z1499 u95 95) u125 125),Z2947,Z4009⟩,⟨(R u15 Z630 15),(R Z1850 u104 104),Z3318,(R Z4112 u103 103)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2196 u47 47) u59 59),Z3686,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1248,Z2655,Z3879,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1363 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u65 Z443 65),(R (R Z1547 u86 86) u90 90),(R (R Z3015 u90 90) u114 114),Z4036⟩,⟨Z715,(R u98 Z1938 98),Z3495,Z4147⟩,⟨Z1069,(R (R Z2302 u47 47) u61 61),Z3756,Z1069⟩⟩,⟨⟨(R u1 Z206 1),Z1404,Z2779,Z3936⟩,⟨(R u15 Z524 15),(R (R Z1658 u80 80) u128 128),(R (R Z3118 u123 123) u128 128),Z4060⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R u40 Z2037 40) u48 48),Z3574,Z4167⟩,⟨Z1156,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3803,Z1156⟩⟩,⟨⟨Z282,Z1453,(R (R Z2907 u119 119) u128 128),Z3957⟩,⟨Z606,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3224 u125 125) u128 128),(R Z4079 u103 103)⟩,⟨(R u84 Z948 84),(R u98 Z2148 98),Z3614,(R u84 Z948 84)⟩,⟨(R u84 Z1215 84),Z2598,Z3848,(R u84 Z1215 84)⟩⟩,⟨⟨Z353,Z1503,(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u15 Z634 15),Z1866,Z3328,(R Z4118 u107 107)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2231,Z3716,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1273,Z2678,Z3883,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1285 u81 81) u90 90),(R u84 Z2683 84),Z3896⟩,⟨(R (R Z403 u80 80) u104 104),Z1513,Z2969,(R Z4023 u107 107)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3341,(R Z4123 u107 107)⟩,⟨Z1023,(R u112 Z2262 112),Z3724,Z1023⟩⟩,⟨⟨(R u65 Z127 65),Z1381,(R (R Z2747 u119 119) u125 125),Z3922⟩,⟨(R u65 Z452 65),Z1617,Z3086,Z4044⟩,⟨(R Z720 u80 80),(R u40 Z1959 40),Z3525,Z4156⟩,⟨(R u18 Z1081 18),(R Z2351 u48 48),Z3774,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1426,(R (R Z2802 u86 86) u114 114),Z3943⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),Z3177,Z4065⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3581,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2513,Z3826,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1471 u31 31) u61 61),Z2921,Z3983⟩,⟨(R Z614 u80 80),(R u34 Z1802 34),(R u63 Z3265 63),(R (R Z4103 u103 103) u107 107)⟩,⟨(R u84 Z953 84),(R u98 Z2161 98),Z3637,(R u84 Z953 84)⟩,⟨(R u84 Z1227 84),(R (R Z2620 u55 55) u59 59),Z3860,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1297 18),(R u84 Z2693 84),Z3903⟩,⟨(R u1 Z417 1),Z1520,Z2978,Z4029⟩,⟨Z671,(R u34 Z1910 34),Z3464,(R Z4129 u109 109)⟩,⟨Z1038,(R u112 Z2268 112),Z3737,Z1038⟩⟩,⟨⟨Z172,(R (R Z1392 u95 95) u123 123),Z2753,Z3926⟩,⟨(R (R Z509 u66 66) u90 90),(R u16 Z1625 16),(R Z3093 u59 59),Z4048⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R Z1984 u47 47) u55 55),Z3540,Z4160⟩,⟨Z1130,(R u112 Z2369 112),Z3791,Z1130⟩⟩,⟨⟨(R u65 Z231 65),Z1430,(R u40 Z2871 40),Z3947⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3198 u61 61),Z4071⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3593,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1190,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3833,Z1190⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1495 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R Z3997 u109 109)⟩,⟨(R u15 Z621 15),(R u98 Z1827 98),(R u63 Z3271 63),(R Z4109 u103 103)⟩,⟨Z963,(R (R Z2191 u47 47) u59 59),Z3661,Z963⟩,⟨Z1239,(R (R Z2646 u119 119) u123 123),Z3873,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1343,Z2710,Z3912⟩,⟨(R u65 Z437 65),Z1530,Z2994,Z4033⟩,⟨Z704,(R u34 Z1922 34),Z3489,Z4141⟩,⟨Z1063,(R (R Z2297 u47 47) u61 61),Z3742,Z1063⟩⟩,⟨⟨(R u84 Z186 84),Z1398,Z2762,Z3932⟩,⟨(R u15 Z519 15),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3112,(R Z4054 u107 107)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u40 Z2027 40),Z3559,Z4164⟩,⟨(R (R Z1153 u31 31) u55 55),Z2375,Z3799,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1440 84),(R Z2881 u55 55),Z3953⟩,⟨Z595,Z1763,Z3220,Z4076⟩,⟨Z936,(R u34 Z2131 34),Z3603,Z936⟩,⟨Z1202,(R u34 (R u18 Z2561 18) 34),Z3841,Z1202⟩⟩,⟨⟨Z332,Z1500,Z2958,Z4011⟩,⟨(R u15 Z631 15),Z1852,Z3321,(R Z4113 u103 103)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2223,Z3689,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1254,Z2664,Z3880,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1364 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u65 Z446 65),(R (R Z1548 u86 86) u90 90),(R (R Z3016 u90 90) u114 114),(R Z4038 u103 103)⟩,⟨Z716,(R u98 Z1948 98),Z3496,Z4149⟩,⟨(R (R Z1070 u81 81) u86 86),Z2329,Z3763,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z207 1),Z1407,Z2781,Z3937⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),Z4061⟩,⟨(R u16 (R u15 Z782 15) 16),Z2064,Z3575,(R u16 (R u15 Z782 15) 16)⟩,⟨(R Z1176 u95 95),Z2488,Z3805,(R Z1176 u95 95)⟩⟩,⟨⟨Z288,Z1455,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3958⟩,⟨Z607,(R (R (R Z1798 u97 97) u103 103) u107 107),(R (R Z3225 u125 125) u128 128),(R Z4081 u107 107)⟩,⟨(R u84 Z949 84),(R u98 Z2151 98),Z3619,(R u84 Z949 84)⟩,⟨Z1216,Z2610,Z3849,Z1216⟩⟩,⟨⟨Z380,Z1504,(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨Z638,Z1867,Z3333,(R Z4119 u107 107)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2232,Z3718,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1274,Z2679,Z3884,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1286 u81 81) u90 90),Z2690,Z3900⟩,⟨(R (R Z404 u80 80) u104 104),Z1515,Z2971,(R Z4024 u109 109)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1904 u97 97) u103 103) u109 109),Z3445,(R Z4125 u109 109)⟩,⟨Z1025,Z2265,Z3725,Z1025⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z3923⟩,⟨Z455,(R u16 Z1618 16),Z3087,Z4045⟩,⟨(R Z721 u80 80),(R u40 Z1962 40),Z3536,Z4157⟩,⟨(R u18 Z1087 18),(R Z2355 u48 48),Z3784,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1427,(R (R Z2804 u86 86) u114 114),Z3944⟩,⟨Z546,(R u98 Z1735 98),Z3195,(R Z4067 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2077,Z3582,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,Z2525,Z3827,Z1182⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1473 u31 31) u61 61),Z2922,Z3987⟩,⟨(R Z616 u80 80),(R u40 (R u34 Z1810 34) 40),(R u63 Z3266 63),(R (R Z4104 u103 103) u109 109)⟩,⟨Z960,(R u98 Z2163 98),Z3639,Z960⟩,⟨Z1228,(R (R Z2641 u119 119) u123 123),Z3861,Z1228⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1299 18),(R Z2694 u114 114),(R Z3906 u103 103)⟩,⟨(R u1 Z424 1),Z1521,Z2989,Z4030⟩,⟨(R u16 Z675 16),(R u34 Z1911 34),Z3465,(R Z4130 u109 109)⟩,⟨Z1039,Z2269,Z3738,Z1039⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1393 u95 95) u123 123),Z2755,(R Z3928 u103 103)⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1628 u31 31),(R Z3094 u59 59),Z4049⟩,⟨(R u16 (R u15 Z726 15) 16),(R u40 Z2014 40),Z3542,Z4161⟩,⟨Z1135,(R u112 Z2370 112),Z3792,Z1135⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1437 84),Z2872,(R Z3949 u103 103)⟩,⟨(R u16 Z571 16),Z1746,(R Z3199 u61 61),Z4073⟩,⟨Z917,Z2117,Z3594,Z917⟩,⟨Z1191,(R u34 (R u18 Z2551 18) 34),Z3835,Z1191⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1496 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨(R u15 Z622 15),(R u98 Z1828 98),(R u63 Z3273 63),(R Z4110 u103 103)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2193 u47 47) u59 59),Z3670,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1242,Z2647,Z3874,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1344,Z2719,Z3913⟩,⟨(R u65 Z440 65),Z1536,Z2997,Z4034⟩,⟨Z705,(R u98 Z1936 98),Z3491,Z4143⟩,⟨Z1064,(R (R Z2299 u47 47) u61 61),Z3745,Z1064⟩⟩,⟨⟨(R u84 Z187 84),Z1400,Z2767,Z3934⟩,⟨Z521,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3113,(R Z4055 u109 109)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u40 Z2030 40),Z3560,Z4165⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2380 u109 109),Z3800,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2898,Z3955⟩,⟨Z600,Z1764,Z3221,Z4077⟩,⟨(R Z938 u20 20),(R u34 Z2134 34),Z3604,(R Z938 u20 20)⟩,⟨(R u84 Z1213 84),Z2594,Z3842,(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1501,(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R u15 Z632 15),Z1854,Z3325,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2226,Z3691,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1256,(R Z2670 u20 20),Z3881,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1366 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u65 Z447 65),(R (R Z1551 u86 86) u90 90),(R (R Z3017 u90 90) u114 114),(R Z4039 u107 107)⟩,⟨Z717,(R u98 Z1949 98),Z3500,Z4153⟩,⟨(R (R Z1072 u81 81) u86 86),Z2335,Z3765,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z211 1),Z1413,Z2782,Z3938⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),Z4062⟩,⟨(R u16 (R u15 Z783 15) 16),Z2065,Z3577,(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,Z3806,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1464,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3959⟩,⟨Z611,Z1799,(R (R Z3226 u125 125) u128 128),(R Z4083 u109 109)⟩,⟨(R u84 Z950 84),(R u98 Z2154 98),Z3620,(R u84 Z950 84)⟩,⟨Z1218,(R (R Z2615 u55 55) u59 59),Z3854,Z1218⟩⟩,⟨⟨Z382,Z1507,Z2965,Z4019⟩,⟨Z643,Z1872,Z3335,(R Z4120 u107 107)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2233,Z3719,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1277,(R u84 Z2680 84),Z3885,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1290 18),(R u84 Z2691 84),Z3901⟩,⟨(R (R Z405 u80 80) u104 104),Z1516,Z2972,Z4026⟩,⟨(R (R Z668 u79 79) u109 109),Z1905,Z3462,(R Z4127 u109 109)⟩,⟨Z1032,(R u112 Z2266 112),Z3733,Z1032⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z3924⟩,⟨Z486,(R u16 Z1620 16),Z3091,Z4046⟩,⟨Z722,(R u40 Z1965 40),Z3538,Z4158⟩,⟨(R u18 Z1094 18),(R u112 Z2367 112),Z3787,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u84 Z1428 84),(R (R Z2805 u86 86) u114 114),Z3945⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1736 98),Z3196,(R Z4068 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2080,Z3589,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1184,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3829,Z1184⟩⟩,⟨⟨(R u15 Z314 15),Z1478,(R (R Z2933 u59 59) u61 61),(R Z3993 u103 103)⟩,⟨(R Z617 u80 80),(R u40 (R u34 Z1811 34) 40),(R u63 Z3268 63),(R Z4106 u103 103)⟩,⟨Z961,Z2174,Z3641,Z961⟩,⟨Z1235,(R (R Z2642 u119 119) u123 123),Z3866,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1303 18),Z2700,(R Z3907 u107 107)⟩,⟨(R u1 Z426 1),Z1526,Z2990,Z4031⟩,⟨(R u16 Z687 16),(R u40 (R u34 Z1916 34) 40),Z3467,(R Z4131 u109 109)⟩,⟨Z1043,(R Z2273 u107 107),Z3739,Z1043⟩⟩,⟨⟨(R u84 Z184 84),Z1394,Z2756,(R Z3929 u107 107)⟩,⟨Z512,Z1643,(R Z3096 u59 59),Z4050⟩,⟨(R u16 (R u15 Z729 15) 16),(R u40 Z2017 40),Z3543,Z4162⟩,⟨Z1141,(R u112 Z2371 112),Z3793,Z1141⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1438 84),(R u40 Z2875 40),(R Z3950 u107 107)⟩,⟨(R u16 Z572 16),Z1751,(R Z3200 u61 61),Z4074⟩,⟨Z934,(R u34 Z2122 34),Z3595,Z934⟩,⟨Z1192,(R u34 (R u18 Z2557 18) 34),Z3837,Z1192⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1497 u95 95) u125 125),Z2946,Z4007⟩,⟨Z628,(R u98 Z1839 98),Z3317,(R Z4111 u103 103)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2195 u47 47) u59 59),Z3684,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1247,Z2652,Z3875,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1355,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u65 Z441 65),Z1542,Z3003,Z4035⟩,⟨Z706,(R u98 Z1937 98),Z3493,Z4145⟩,⟨Z1065,(R (R Z2300 u47 47) u61 61),Z3749,Z1065⟩⟩,⟨⟨Z194,Z1401,Z2768,Z3935⟩,⟨Z522,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3117,Z4059⟩,⟨(R u16 (R u15 Z779 15) 16),(R (R u40 Z2033 40) u48 48),Z3572,Z4166⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 (R u111 Z2462 111) 112),Z3801,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1452,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3956⟩,⟨Z601,Z1769,Z3222,Z4078⟩,⟨(R Z941 u20 20),(R u98 Z2145 98),Z3613,(R Z941 u20 20)⟩,⟨(R u84 Z1214 84),Z2597,Z3847,(R u84 Z1214 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1502,(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨(R u15 Z633 15),Z1860,Z3327,(R Z4116 u107 107)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2227,Z3697,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1259,(R Z2673 u20 20),Z3882,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1367 u31 31) u59 59),Z2733,Z3918⟩,⟨(R u65 Z449 65),(R (R Z1552 u86 86) u90 90),Z3071,(R Z4040 u109 109)⟩,⟨(R Z718 u80 80),(R u98 Z1950 98),Z3506,Z4154⟩,⟨(R (R Z1074 u81 81) u86 86),Z2337,Z3771,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1415 u20 20),Z2787,Z3939⟩,⟨(R u15 Z530 15),(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),Z4063⟩,⟨(R u16 (R u15 Z785 15) 16),Z2067,Z3578,(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2511,Z3817,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1469 u31 31) u61 61),(R (R Z2911 u104 104) u128 128),Z3960⟩,⟨(R Z612 u80 80),(R u40 (R u34 Z1800 34) 40),(R (R Z3227 u125 125) u128 128),Z4097⟩,⟨(R u84 Z951 84),(R u98 Z2157 98),Z3632,(R u84 Z951 84)⟩,⟨(R u84 Z1225 84),(R (R Z2616 u55 55) u59 59),Z3858,(R u84 Z1225 84)⟩⟩,⟨⟨(R Z400 u80 80),Z1509,Z2966,Z4020⟩,⟨Z650,Z1875,Z3337,(R Z4121 u107 107)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2249 u48 48),Z3721,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1280,Z2681,Z3886,Z1280⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
