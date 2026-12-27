import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351925076026) (lf 90119) (lf 90119)) (lf 26941189349391) (lf 13758980237) (lf 68727597867123)) (node (node (lf 3154239495) (lf 133056342933606) (lf 3154239495) (lf 3154239495)) (lf 7852236853) (lf 9003002018649834406036) (lf 3350935)) (node (lf 102814874558611) (lf 103916399648939) (lf 139103053766869) (lf 3277173)) (node (lf 100617059360903) (lf 1679555) (lf 9150634525732254580904) (lf 12483584058))) (node (node (node (lf 4764852231) (lf 14630469699) (lf 4764852231) (lf 4764852231)) (lf 35737416622097) (lf 663569) (lf 9298276040563618513076)) (node (lf 5570256915) (lf 101167352135846) (lf 8120901717) (lf 3309863)) (node (lf 12684861595) (lf 68723570860077) (lf 753744) (lf 9664503824)) (node (lf 12416589993) (lf 98531217821732469624815622) (lf 15772442795) (lf 1966115))) (node (node (node (lf 2885804043) (lf 16913031292) (lf 2885804043) (lf 2885804043)) (lf 132504104607913) (lf 102157552558725185994768402) (lf 136905574121688)) (node (lf 204807) (lf 35737953443865) (lf 1117012018962432152) (lf 3178821)) (node (lf 352291) (lf 139100906021037) (lf 1876195) (lf 117657945423896)) (node (lf 96218878664843) (lf 13490512009) (lf 9298240007368016167116) (lf 15369355310))) (node (node (node (lf 86321394720907) (lf 136354072559706) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 5973385299) (lf 139104664395965)) (node (lf 1269787) (lf 136901614280857) (lf 990912328639266970) (lf 3293533)) (node (lf 1876141) (lf 4362534960) (lf 15504007367) (lf 13087506460)) (node (lf 7315267629) (lf 129206375243915) (lf 1085497268139327664) (lf 128655075131446)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 26391433527310) (lf 8707854109071898132620) (lf 68727597867061)) (node (node (lf 96216999387275) (lf 133056611369066) (lf 96216999387275) (lf 96216999387275)) (lf 16443154611) (lf 5973401671) (lf 3211543)) (node (lf 120409073885339) (lf 103366643826842) (lf 139103053766813) (lf 3187075)) (node (lf 1384489) (lf 1876169) (lf 59930564976683) (lf 1335363))) (node (node (node (lf 13355786375) (lf 1876163) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 132505178546321) (lf 2039929)) (node (lf 14161191059) (lf 12349530278) (lf 8120901657) (lf 3309867)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 106993846205060452603936802) (lf 16107307024)) (node (lf 1400875) (lf 1035937878814244998) (lf 68726792478797) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 133605092925651) (lf 136904768684216)) (node (lf 450579) (lf 94300641405253634983526424) (lf 51133398278171) (lf 3293509)) (node (lf 1400995) (lf 139101174472877) (lf 1892455) (lf 126454038577176)) (node (lf 102816082649227) (lf 14564270217) (lf 1974503) (lf 133052584837166))) (node (node (node (lf 112710479126669) (lf 15704342629) (lf 112710479126669) (lf 112710479126669)) (lf 133603213631667) (lf 7852466261) (lf 139104597278908)) (node (lf 6107144219) (lf 136901614182553) (lf 6241869901) (lf 3309923)) (node (lf 30239724216359) (lf 581699) (lf 1908841) (lf 15369207836)) (node (lf 12684992683) (lf 1053962173196812426) (lf 63779392733234) (lf 138550679928886)))) (node (node (node (node (lf 1597579) (lf 126456722931776) (lf 1597579) (lf 1597579)) (lf 11879702699) (lf 5033746447) (lf 112434676557187076642734132)) (node (node (lf 44533509398543) (lf 16644964472) (lf 44533509398543) (lf 44533509398543)) (lf 16443154581) (lf 118761685926086) (lf 3195173)) (node (lf 981870491076804746) (lf 1548349) (lf 995415378645057692) (lf 10939924496)) (node (lf 7046766631) (lf 1026937276964864194) (lf 59380809154602) (lf 14630469667))) (node (node (node (lf 84122371432583) (lf 15705071722) (lf 84122371432583) (lf 84122371432583)) (lf 97318524493969) (lf 50033618231379) (lf 66527500640313)) (node (lf 945853788618653843) (lf 66524279136309) (lf 136903762043081) (lf 3277107)) (node (lf 12953297049) (lf 95509714830349899516968988) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 32438747488267) (lf 7047028807) (lf 139104396091627) (lf 100067235512366))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 63225475784723) (lf 133605092909203) (lf 68727329366077)) (node (lf 712711) (lf 106115288719529) (lf 50583642390554) (lf 3342667)) (node (lf 827445) (lf 7084401006900703232156) (lf 57181517660230) (lf 136349643374616)) (node (lf 8633859947400709554314) (lf 7181279307) (lf 1892527) (lf 105565330604086))) (node (node (node (lf 1140973579) (lf 16241279077) (lf 1140973579) (lf 1140973579)) (lf 8929043885775664726162) (lf 14832804051) (lf 3162371)) (node (lf 3959644179) (lf 33539064487979) (lf 68725718605901) (lf 3309929)) (node (lf 56628540203047) (lf 1630403) (lf 13282196222757233557544) (lf 133051376877596)) (node (lf 11879686285) (lf 7315497035) (lf 134706483716275) (lf 117660227125306)))) (node (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 4966629390) (lf 139104664576213)) (node (node (lf 221203) (lf 138555109113976) (lf 221203) (lf 221203)) (lf 3825655847) (lf 5973401685) (lf 3326245)) (node (lf 1286173) (lf 68723839311931) (lf 6241853521) (lf 105562780467216)) (node (lf 11879653543) (lf 56630687899719) (lf 15906726059) (lf 15435874339))) (node (node (node (lf 900812294115631238) (lf 16241942642) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 63228026216531) (lf 66527433523256)) (node (lf 117108525703317) (lf 66524279136297) (lf 136903761928345) (lf 3178813)) (node (lf 12886179992) (lf 139101174472891) (lf 827491) (lf 100065759117336)) (node (lf 90067113590792198824411146) (lf 3837319128084159971336) (lf 139104396091597) (lf 13087653934))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (lf 63225878437907) (lf 8929188018558074372242) (lf 68727262117948)) (node (lf 1253401) (lf 136901614297257) (lf 120960977617098) (lf 3342675)) (node (lf 1417385) (lf 35738222010417) (lf 128108608643271) (lf 95667980976156)) (node (lf 4094009387) (lf 58829979607051) (lf 16175177905) (lf 119858981978166))) (node (node (node (lf 3154255887) (lf 16912449637) (lf 3154255887) (lf 3154255887)) (lf 4094074931) (lf 16443449557) (lf 3260675)) (node (lf 6107389979) (lf 32989308665898) (lf 8389369933) (lf 3309933)) (node (lf 88859811120682653817520134) (lf 696397) (lf 136905372803273) (lf 11678277678)) (node (lf 15906218125) (lf 7315496973) (lf 134156727894194) (lf 126456320278586))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189316623) (lf 14832771277) (lf 66528306159701)) (node (node (lf 122887) (lf 136354877866086) (lf 122887) (lf 122887)) (lf 12416622771) (lf 1761367) (lf 3178765)) (node (lf 120407060603027) (lf 103916399648923) (lf 121510733455517) (lf 3309941)) (node (lf 127005875364007) (lf 1745091) (lf 1925227) (lf 12885426211))) (node (node (node (lf 319495) (lf 14631329882) (lf 319495) (lf 319495)) (lf 35737416572945) (lf 5436448785) (lf 9150688575524852891828)) (node (lf 5570453523) (lf 101167352135846) (lf 5973385241) (lf 3326247)) (node (lf 14832345243) (lf 68723570860061) (lf 720976) (lf 15369109520)) (node (lf 15637815465) (lf 127008023060679) (lf 129207851638955) (lf 1966243))) (node (node (node (lf 5033287691) (lf 119861129461846) (lf 5033287691) (lf 5033287691)) (lf 132503030800529) (lf 102158438002440724053245970) (lf 136905574121656)) (node (lf 450585) (lf 66524816023593) (lf 1117012018828214424) (lf 3195205)) (node (lf 417827) (lf 139100906021021) (lf 1908965) (lf 119856968712216)) (node (lf 102815948431499) (lf 14564335817) (lf 8855504637150434525356) (lf 126455514972206))) (node (node (node (lf 95117487743115) (lf 138553095848026) (lf 95117487743115) (lf 95117487743115)) (lf 133602945179827) (lf 6241820755) (lf 139104127525053)) (node (lf 1946378259) (lf 106115288604825) (lf 120410617757850) (lf 3342685)) (node (lf 1876149) (lf 12953526449) (lf 15504007335) (lf 117658213859356)) (node (lf 7315365933) (lf 129207314768011) (lf 1990771) (lf 16107618358)))) (node (node (node (node (lf 1597575) (lf 119859653066816) (lf 1597575) (lf 1597575)) (lf 26391433494542) (lf 5436432455) (lf 66528305913909)) (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 12685090997) (lf 48384350765126) (lf 3244315)) (node (lf 120409073868947) (lf 103366643761306) (lf 139103053717661) (lf 3219847)) (node (lf 3288670247) (lf 1745101) (lf 58830516477995) (lf 1597603))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 97318524526737) (lf 131955422757064) (lf 66528306077785)) (node (lf 12013756563) (lf 12282380454) (lf 103972048106303450790821912) (lf 3178801)) (node (lf 221199) (lf 68723839311917) (lf 106994141352965631956762658) (lf 133050571571216)) (node (lf 32438747504683) (lf 1646665) (lf 68726792478765) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 128657222615126) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 133605361361107) (lf 1121530463204868280)) (node (lf 712723) (lf 106115288719541) (lf 51133398212635) (lf 3342661)) (node (lf 1466531) (lf 139101174472861) (lf 57731273482311) (lf 128653061865496)) (node (lf 129205167055019) (lf 15638012041) (lf 1974447) (lf 136351119769646))) (node (node (node (lf 112711552966797) (lf 15705350250) (lf 112711552966797) (lf 112711552966797)) (lf 133602945163411) (lf 7852499029) (lf 139104060407996)) (node (lf 32437539397651) (lf 9150418326558640242840) (lf 8389369947) (lf 3342691)) (node (lf 56628003282983) (lf 614467) (lf 66527500755017) (lf 126454307012636)) (node (lf 11611234445) (lf 1679437) (lf 63779392602162) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 5369315398) (lf 139104933028083)) (node (node (lf 14026940557) (lf 16913399932) (lf 14026940557) (lf 14026940557)) (lf 1499191) (lf 14497276102) (lf 3227941)) (node (lf 981886983818403986) (lf 35738222026805) (lf 1135028616763703452) (lf 95667175669776)) (node (lf 3825606697) (lf 1630279) (lf 58830449360938) (lf 14631067738))) (node (node (node (lf 92919001391241) (lf 1966147) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 63227757764691) (lf 66528238960728)) (node (lf 46732801187861) (lf 35737953558569) (lf 119311441666201) (lf 3309875)) (node (lf 12953297041) (lf 106115557187765) (lf 8929260084949279064226) (lf 10200834072)) (node (lf 58827831894059) (lf 5973352521) (lf 132507057873101) (lf 102266258800686))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 133605361344659) (lf 68727329235005)) (node (lf 712759) (lf 106115288719513) (lf 50033282596890) (lf 3162451)) (node (lf 10773348927599370633250) (lf 9298010295745849426076) (lf 57181517660198) (lf 138548666662936)) (node (lf 8633913991695749628042) (lf 7181393995) (lf 131957100691630) (lf 12214362166))) (node (node (node (lf 1140973575) (lf 16242221170) (lf 1140973575) (lf 1140973575)) (lf 8929061900174174208146) (lf 16443416787) (lf 3187075)) (node (lf 6107127827) (lf 33539064487963) (lf 68725718605853) (lf 3342697)) (node (lf 56628003266567) (lf 1663171) (lf 136905372803303) (lf 136349911810076)) (node (lf 15906250925) (lf 6241787981) (lf 134706483585203) (lf 119859250413626)))) (node (node (node (node (lf 1006706695) (lf 138551351017536) (lf 1006706695) (lf 1006706695)) (lf 35737416622125) (lf 1712209) (lf 139104664576181)) (node (lf 417811) (lf 3691405351) (lf 5973401673) (lf 3162407)) (node (lf 414364153013288980) (lf 33539064504349) (lf 6174736464) (lf 13087408144)) (node (lf 12416524455) (lf 6912925767) (lf 130307900334283) (lf 15436374118))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607917) (lf 50033618214931) (lf 136905641238745)) (node (lf 954862087250813074) (lf 66524279136281) (lf 1117012018962530504) (lf 3277117)) (node (lf 12886179984) (lf 103916399665309) (lf 860261) (lf 102264782405656)) (node (lf 90068884478223274941366282) (lf 14027399367) (lf 139104396091565) (lf 117659421818926))) (node (node (node (lf 13624500363) (lf 128657491050586) (lf 13624500363) (lf 13624500363)) (lf 92484965266054652776169490) (lf 8929206032956583854226) (lf 68726725247036)) (node (lf 14563877013) (lf 136901614297241) (lf 990912328639266970) (lf 3211609)) (node (lf 1482921) (lf 35738154893360) (lf 128108608643239) (lf 100066027552796)) (node (lf 7315234859) (lf 99740291233316286277107722) (lf 16175145169) (lf 12214640694))) (node (node (node (lf 3154239499) (lf 16913309820) (lf 3154239499) (lf 3154239499)) (lf 7852171315) (lf 14564368533) (lf 3285391)) (node (lf 50031738707987) (lf 32989308665882) (lf 6241755165) (lf 3342701)) (node (lf 100617059377319) (lf 827477) (lf 136905372803241) (lf 12214255651)) (node (lf 8707709976289488486540) (lf 14027432139) (lf 134156727763122) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 12885450816) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 15906611405) (lf 66528306159669)) (node (node (lf 3154239495) (lf 138553901154406) (lf 3154239495) (lf 3154239495)) (lf 12685058227) (lf 48934106587207) (lf 3277077)) (node (lf 102814874558603) (lf 103916399583387) (lf 139103053766861) (lf 3342709)) (node (lf 127005875298439) (lf 1679561) (lf 59930565173323) (lf 12886237248))) (node (node (node (lf 581639) (lf 1876035) (lf 581639) (lf 581639)) (lf 11215841098488869093392) (lf 5436416017) (lf 9298262528114529304756)) (node (lf 10403094675) (lf 12349530290) (lf 8120901705) (lf 3162411)) (node (lf 121508719730843) (lf 35738221977629) (lf 1859683) (lf 126453501706256)) (node (lf 15637881001) (lf 118210990497927) (lf 1062978719843958954) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 132504104607889) (lf 102158438020455122562727954) (lf 136905573990584)) (node (lf 712729) (lf 66524816023577) (lf 1794139) (lf 3227973)) (node (lf 811043) (lf 139101174472885) (lf 1941733) (lf 10201374744)) (node (lf 129205167038635) (lf 15638077641) (lf 9298226494919463764140) (lf 128654538260526))) (node (node (node (lf 95118293049483) (lf 15435874405) (lf 95118293049483) (lf 95118293049483)) (lf 133603213615283) (lf 7852433491) (lf 139104597410012)) (node (lf 1946378251) (lf 136902151184553) (lf 1810525) (lf 3318163)) (node (lf 1026919682631073954) (lf 106115490054320) (lf 15503777959) (lf 119857237147676)) (node (lf 7315234829) (lf 981896882577490058) (lf 64329148424243) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 25841342136334) (lf 5436432399) (lf 112434528969722038816768052)) (node (node (lf 95667109314694) (lf 138554169589866) (lf 95667109314694) (lf 95667109314694)) (lf 16443187381) (lf 118761685926086) (lf 3326235)) (node (lf 120409073868939) (lf 846779546229620890) (lf 139103053652125) (lf 83572547584016)) (node (lf 3825541159) (lf 1876173) (lf 59380809351242) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 114912656949392) (lf 66528306077753)) (node (lf 14161240211) (lf 1515577) (lf 136903762043093) (lf 3211569)) (node (lf 213006) (lf 68723839311901) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 58827026571307) (lf 5436416071) (lf 13429720636300764741676) (lf 16912449571))) (node (node (node (lf 11476770955) (lf 16107880534) (lf 11476770955) (lf 11476770955)) (lf 63225610018867) (lf 133605361377491) (lf 2072701)) (node (lf 5838921747) (lf 101717107974297) (lf 50583642456138) (lf 3211591)) (node (lf 1859747) (lf 139100905971869) (lf 57731273482279) (lf 16107372568)) (node (lf 129205167022219) (lf 1663051) (lf 1925351) (lf 138550143057966))) (node (node (node (lf 918828892453707914) (lf 1966181) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213598867) (lf 7852433429) (lf 1139544861982818492)) (node (lf 32437539397643) (lf 9150449853405299277976) (lf 6241869853) (lf 3178857)) (node (lf 56628540153895) (lf 680003) (lf 66527500754985) (lf 128653330300956)) (node (lf 15906218155) (lf 5436448843) (lf 63228495937586) (lf 12482797626)))) (node (node (node (node (lf 1597587) (lf 16107700288) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 5369315342) (lf 136905641320661)) (node (node (lf 7674638247921714299016) (lf 136355683172466) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 14430126278) (lf 3260709)) (node (lf 981886983818403978) (lf 35738222026797) (lf 1135028616763637916) (lf 100065222246416)) (node (lf 7046832169) (lf 5839069255) (lf 15906726115) (lf 1876003))) (node (node (node (lf 110511187435657) (lf 1966275) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 63228026200147) (lf 66528238960696)) (node (lf 10182981059645284720658) (lf 35737953558553) (lf 136903762043033) (lf 3326259)) (node (lf 12953264273) (lf 106115557187757) (lf 8929278099347788546210) (lf 10939990040)) (node (lf 58827026554891) (lf 7047094345) (lf 139104127639757) (lf 105564793733166))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 8929206034056162730178) (lf 68727262249052)) (node (lf 5838921735) (lf 136902151184567) (lf 121510733439179) (lf 3277139)) (node (lf 1384611) (lf 9298023808193998979228) (lf 57181517430822) (lf 10469269532)) (node (lf 1417261) (lf 6107521035) (lf 16175177961) (lf 13087719478))) (node (node (node (lf 3154255887) (lf 16643981413) (lf 3154255887) (lf 3154255887)) (lf 1482805) (lf 14295916693) (lf 3195139)) (node (lf 3959644171) (lf 33539064422427) (lf 8389369941) (lf 3178861)) (node (lf 56628540137479) (lf 1728707) (lf 136904835915977) (lf 138548935098396)) (node (lf 12684992653) (lf 7315529805) (lf 133605898215603) (lf 12483076154)))) (node (node (node (node (lf 122887) (lf 14362001475) (lf 122887) (lf 122887)) (lf 26941189365777) (lf 663629) (lf 139104933028053)) (node (lf 679955) (lf 30790016974886) (lf 8120901719) (lf 3211559)) (node (lf 414364153013288972) (lf 68723570860085) (lf 6174736464) (lf 117657408552976)) (node (lf 11342766217) (lf 5839052807) (lf 130307900137643) (lf 15704342563))) (node (node (node (lf 1138699) (lf 16644595832) (lf 1138699) (lf 1138699)) (lf 132503030833297) (lf 63227757748243) (lf 136905641238713)) (node (lf 954862087519248530) (lf 35737953542169) (lf 977398781112287384) (lf 3309885)) (node (lf 1335331) (lf 139100906021045) (lf 893029) (lf 105563317338136)) (node (lf 90068884532266470469812234) (lf 14564270279) (lf 132507057627309) (lf 119858445107246))) (node (node (node (lf 7453250302387237781643) (lf 16107913306) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031301390908245950482) (lf 8929206034056095482002) (lf 139104664527069)) (node (lf 14564139161) (lf 106115288703129) (lf 120960977617050) (lf 3178845)) (node (lf 1876137) (lf 4362567736) (lf 15638257831) (lf 102265050841116)) (node (lf 4094042157) (lf 129207314784459) (lf 16175145137) (lf 15369420854))) (node (node (node (lf 122891) (lf 128658296356966) (lf 122891) (lf 122891)) (lf 4094107701) (lf 16443482325) (lf 3293443)) (node (lf 50031738707979) (lf 32989308600346) (lf 8389369885) (lf 3285391)) (node (lf 100616656707719) (lf 11953940565911115726914) (lf 136904835670185) (lf 12215148598)) (node (lf 1433647) (lf 14832738507) (lf 133605831098546) (lf 16107651130))))) (node (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 26391433527334) (lf 14832738445) (lf 68727329415221)) (node (node (lf 385039) (lf 16108044394) (lf 385039) (lf 385039)) (lf 12148170901) (lf 5973401683) (lf 3162391)) (node (lf 120407060603019) (lf 103366643826858) (lf 121510733389981) (lf 3252619)) (node (lf 8486285992611741450374) (lf 1745097) (lf 59930565173291) (lf 1597475))) (node (node (node (lf 11208302727) (lf 1597541) (lf 11208302727) (lf 11208302727)) (lf 11215908654132547092496) (lf 132505178579089) (lf 9298276040562678857908)) (node (lf 12013707411) (lf 101167352135846) (lf 5973286937) (lf 3244331)) (node (lf 14832607389) (lf 68723839311925) (lf 63229100089443) (lf 128652524994576)) (node (lf 15637749897) (lf 127008023044231) (lf 1941613) (lf 16241680498))) (node (node (node (lf 5033385995) (lf 15369683030) (lf 5033385995) (lf 5033385995)) (lf 8855234388183685070992) (lf 120410953392339) (lf 1121530463204868280)) (node (lf 5838921753) (lf 94298575369917379513745432) (lf 51133398278219) (lf 3260741)) (node (lf 1368227) (lf 106115557073053) (lf 2007269) (lf 15369175064)) (node (lf 129204227498123) (lf 15638143177) (lf 1974507) (lf 16107552814))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 102816619585683) (lf 6241853525) (lf 139104597409980)) (node (lf 3959660571) (lf 136902151184537) (lf 6241869909) (lf 3162467)) (node (lf 1368103) (lf 1597507) (lf 1044962122311188646) (lf 10469810204)) (node (lf 11879686315) (lf 1053954476615417994) (lf 63779392733266) (lf 136351656640566)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 5436399631) (lf 112434676543674628493180980)) (node (node (lf 1187857) (lf 16242311282) (lf 1187857) (lf 1187857)) (lf 16443220149) (lf 14497276114) (lf 3178789)) (node (lf 837755303000948874) (lf 102816283967642) (lf 1135028616763703500) (lf 85771570872336)) (node (lf 2751782921) (lf 1876181) (lf 59380809351210) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 15704342595) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 1728595) (lf 66528305946681)) (node (lf 14161436819) (lf 35737953558581) (lf 119311441764505) (lf 3162419)) (node (lf 10537345169) (lf 95509714816837451367415836) (lf 133606435250403) (lf 138548129792016)) (node (lf 58827831877675) (lf 5973286983) (lf 13429788191944442740780) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 120410953375891) (lf 68727329366109)) (node (lf 450567) (lf 136901614297269) (lf 50583642456090) (lf 3244363)) (node (lf 434221) (lf 139100905906333) (lf 56631493189671) (lf 133051108442136)) (node (lf 8633913991695816810658) (lf 6107537483) (lf 1925295) (lf 102266795671606))) (node (node (node (lf 1171471) (lf 1966309) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 14564368595) (lf 1139544861982818492)) (node (lf 50031738724379) (lf 1531963) (lf 68725718605909) (lf 3211625)) (node (lf 30239724199943) (lf 811075) (lf 13282128667113555558440) (lf 16107405340)) (node (lf 12685025453) (lf 6241755211) (lf 134706483716307) (lf 13087752250)))) (node (node (node (node (lf 873787397950750854) (lf 133053792796736) (lf 873787397950750854) (lf 873787397950750854)) (lf 792729753094504590) (lf 5369282574) (lf 136905641320629)) (node (node (lf 1204243) (lf 138554706460786) (lf 1204243) (lf 1204243)) (lf 3825655859) (lf 1777753) (lf 3309861)) (node (lf 981886983751221386) (lf 35738222026781) (lf 1135028616360984732) (lf 102264245534736)) (node (lf 7046897705) (lf 6912811079) (lf 15906726091) (lf 1335397))) (node (node (node (lf 110512261243017) (lf 16241279043) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 63227623530515) (lf 66528238829624)) (node (lf 86321931657363) (lf 66524816023607) (lf 136903762026649) (lf 3211577)) (node (lf 10470228112) (lf 106115557187741) (lf 1876069) (lf 95667712540696)) (node (lf 58827831861259) (lf 7047159881) (lf 139104127639725) (lf 11677491246))) (node (node (node (lf 11476885643) (lf 15369715802) (lf 11476885643) (lf 11476885643)) (lf 63225610002451) (lf 8043744303020015894674) (lf 68727262249020)) (node (lf 10256777044238889271302) (lf 101717107875993) (lf 121510733439131) (lf 3293523)) (node (lf 1417379) (lf 1581121) (lf 56631426072614) (lf 10940022812)) (node (lf 3288703019) (lf 7181262859) (lf 16175177937) (lf 117659958689846))) (node (node (node (lf 139279) (lf 16644874360) (lf 139279) (lf 139279)) (lf 3825639475) (lf 14832836821) (lf 3227907)) (node (lf 6107127819) (lf 32439015923739) (lf 6241820701) (lf 3244397)) (node (lf 88858040197222780681601030) (lf 1859779) (lf 136904835915945) (lf 11677319203)) (node (lf 15906349229) (lf 7315628109) (lf 134156727894226) (lf 15369453626)))) (node (node (node (node (lf 2617368583) (lf 14362894422) (lf 2617368583) (lf 2617368583)) (lf 35737416622121) (lf 663625) (lf 139104933028021)) (node (lf 3422773267) (lf 101717107957927) (lf 5973401625) (lf 3260711)) (node (lf 414364153013239820) (lf 33539064438813) (lf 753752) (lf 119856431841296)) (node (lf 15637749927) (lf 6912794631) (lf 15772442827) (lf 15704809578))) (node (node (node (lf 1812062219) (lf 16912449603) (lf 1812062219) (lf 1812062219)) (lf 106114751733905) (lf 63228026183699) (lf 136905641107641)) (node (lf 204819) (lf 66524816023605) (lf 1117012018962530456) (lf 3350935)) (node (lf 319523) (lf 103916399599773) (lf 958565) (lf 13087473688)) (node (lf 102816082665643) (lf 15638012103) (lf 139104127393965) (lf 11677769774))) (node (node (node (lf 9887797121270329483274) (lf 133055537627226) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 92487031319405306755432466) (lf 1744981) (lf 139104664527037)) (node (lf 972878684850651272) (lf 136902151184565) (lf 120960977551514) (lf 3244381)) (node (lf 1482925) (lf 4362567728) (lf 128108608413863) (lf 105563585773596)) (node (lf 3288702989) (lf 120410282221707) (lf 132507057856721) (lf 126456051843126))) (node (node (node (lf 3154239499) (lf 16108011622) (lf 3154239499) (lf 3154239499)) (lf 7852204085) (lf 16443416725) (lf 3326211)) (node (lf 85232590957988797898440714) (lf 32438948806682) (lf 105181121517887267174711324) (lf 3178869)) (node (lf 127005875314855) (lf 1646787) (lf 8855486620552901755048) (lf 12482723875)) (node (lf 26941189349415) (lf 15906480331) (lf 2007157) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4244dc44d0919 0x1d4104489d8786 0x22862548748913f 0x2244451c4a90e99) (w 0x22864508882914b 0x130a453c0e10611 0x12cc1c848a98786 0x1b2437286969157)) (q (w 0xa92456c37d02a6 0xab415248af8336 0x22ce22684d89163 0x1d2a45ac3fb1139) (w 0x3e409648b7825e 0x22ee0b882069173 0x1dba45ec269060d 0x1dba45fc85d09da))) (q (q (w 0x5fc3f148c1862e 0x6cc10448c390fe 0x231e24e8522918b 0x23260a5826d002d) (w 0x1a3c357c7090d5d 0xa72465c15304ba 0xc641ad48cd856e 0x23461468626919f)) (q (w 0x234e304831d0cad 0x23561dd83c30925 0x235e01783a3030d 0x229a46cc5650925) (w 0xa0c13748a78622 0x7a40f6866691b7 0x237e18c835c91bb 0x17ea470c4b50c91)))) (q (q (q (w 0xb740b248e38c26 0x207c3c7801691cb 0x208c3c9801691cf 0x1ebc42080168f27) (w 0x201c3c2801691d3 0x1fbc3c080168f0b 0x239617188e48f03 0x44a455c4af1155)) (q (w 0x43a089c115001a 0x136208ac011002a 0xbea475c37306ea 0x151c33248ed8492) (w 0x1df400b48ef8a8a 0xadc428477d8faa 0xaaa478c8090fae 0x14141c848f38306))) (q (q (w 0x1f5c24e87e691eb 0x23e625a864491ef 0x54c35b870b0d21 0x23f616d82a491f7) (w 0xce443d87af11c9 0x19ec35848ff866a 0x59233dc69504be 0xdf23c7c8470f1e)) (q (w 0x52c18349018d82 0x151c33349038292 0x240c47289058a8a 0x21ec3d7816491cb) (w 0xb7417188e50f5f 0x54c34086989207 0x1a6630986448d03 0xcd41b281e7060d))))) (q (q (q (q (w 0x24262a385f8920f 0xce4184490b8a82 0x243e02b8306921b 0xaaa488c44f091d) (w 0x1252489c1470296 0x17e248ac37106ea 0x92418449178c26 0x246e30986409233)) (q (w 0x247642685731091 0x216202ec11300b9 0x1dd248fc8810872 0xd7a490c319062e) (w 0xc5c3ff4923865a 0xcb43e649258ee2 0x23ec16449278eb2 0x1ee400b42c990ea))) (q (q (w 0x244c00b47798ef2 0xa1c05e48fb922a 0x15042a385f69227 0x61e0a381869253) (w 0x24ae3fc80e70ed5 0x24b61998261060d 0x24be2a185470c85 0x1f2a498c2670549)) (q (w 0xbf2499c7bb093a 0x24de19189358366 0x24e60ac815f05d5 0x216249dc22106c1) (w 0x171249ec7d902e2 0xa2c184493f8a8a 0x7a40e849418506 0x19c24a1c309061e)))) (q (q (q (w 0xc34789458e12 0x6b40da894782a6 0x252e30186369293 0x204a4a6c1b30419) (w 0x8224a7c88b056e 0x19c400149518442 0x17fc32b46718ce6 0x254e30085ea8ce7)) (q (w 0x1d424aac31106b9 0x1f2a4abc2b5056e 0x19624acc8010366 0x5c42ab495b8c02) (w 0x5342a0853292bb 0x257e27e86548a67 0x19924b0c2b706c1 0xc4433449638bfe))) (q (q (w 0x16c433249658bfe 0x201c15b883c92cf 0x23d628088f4900f 0x113c271496989b2) (w 0x11e4311496b8216 0x25be144866892db 0x258e2f385a712c5 0x19a24b8c4d70615)) (q (w 0x13724b9c4e50bfe 0xa3c31149758216 0xbea4bbc66b0cca 0x6cc2c8497984aa) (w 0x25f6239845892f7 0x19aa4bfc5270b25 0x5c414e49818b4e 0x261623e866a9307)))))) (q (q (q (q (q (w 0x261e1b9837509c5 0x1b04369c7090da5 0xc3c0a489429313 0x262e19c86689287) (w 0x20624c6c2210e51 0x1134271498f8576 0x22be45781869323 0xe424c9c02f0929)) (q (w 0xbc249499588ee 0x26661de848e932f 0xe424cdc3fd09b9 0x13724cec4790792) (w 0xaaa4cfc39108ee 0x56417649a18492 0x1924146862485db 0x149c40949a38c82))) (q (q (w 0x258c2c649a59022 0x15a42ff864092c7 0x19140d2857e934f 0x22bc15549a98c82) (w 0x1cfc39a80169357 0xc4a286c08e6b 0x173c29846c186fa 0x94c4a349458ba2)) (q (w 0xa3c31349ad8496 0x55400b49af8cc2 0x19042a389a282ab 0x26ce29285f89363) (w 0xc3a4dac2690555 0xcd418549b784d2 0x26ee10c85e09373 0x1d8a4dec4790cc9)))) (q (q (q (w 0x19024dfc84301de 0x150429849c18afa 0x144c1c585148a63 0x1456226848e8a27) (w 0x270e28283dd09bd 0x17da4e2c8ab0925 0x112c26e89c788fa 0x19040d286449393)) (q (w 0x26664cc84949397 0x27363d880750e29 0x25233dc67b02a5 0x22b24e7c403080e) (w 0xb0c23683f903ca 0x47432c865b057e 0x138a08dc35d0236 0x9a42fe411d9336))) (q (q (w 0xfe6300863683cb 0x1b02236c4eb0999 0x46a4cdc3cf07aa 0xf9a08dc32d01d2) (w 0x274626e84d900b2 0x188a4e9c32d06b9 0x17124eac2890be6 0xbdc2f645c5880a)) (q (w 0x168c18749d78b26 0xa41e0803a8b47 0x276607c84d08783 0x276e21d84310d81) (w 0x27761e980e909a1 0xc1a4efc3d30b25 0x4b24f0c289051e 0x13ac26849e380ee))))) (q (q (q (q (w 0x279e043812c93cb 0x147a4f4c2690bf1 0x7344db49eb89da 0x27be20f852293db) (w 0x147a4f8c4a90a3d 0x6640c349f389ca 0x27de27e851e93eb 0x13b43e683430eb1)) (q (w 0xb5c15449f989d6 0x13ac28f49fb82fa 0x1b2e365837c93fb 0x190a4ffc4eb0a41) (w 0xb6c3224a018af6 0x281612083649407 0x147a503c497091d 0x3e417f4a09892e))) (q (q (w 0x283616d87369417 0xa8a507c5c70f8d 0x98c2fc4a1185a2 0x28343d84a138c2e) (w 0x1b16362837c941b 0x190250ac28f0611 0xb541544a178ae6 0x286e1f085a49433)) (q (w 0xa9250ec6130cc9 0x13945044a1f8c7e 0x288e0cf857e9443 0x1dc3894a258c92) (w 0x28a60628736944f 0x189a364c6c906f9 0x28ae2fb85fd0512 0x15c2516c9930551)))) (q (q (q (w 0x28be2a885570322 0xdf2518c0770829 0x11dc26c49899312 0x28d608684e29467) (w 0x1f3205cc0b90901 0x120627284eb0cca 0xc2251bc4e50a41 0x6941b24a39866e)) (q (w 0x28ee1cd8412834b 0x105a51ec31905f1 0xd8251fc4930726 0xbf43d94a41856a) (w 0x291616a86449487 0x244a299c3770a65 0x53429840a7814e 0x9ce0a582728a63))) (q (q (w 0x188a22bc37508ad 0x151c31246238a8e 0x14d60a685348c4b 0x116a138c14b04e1) (w 0x5240e7445b86ea 0x7460a481d0839f 0x11521f2c37307c9 0xdd422c445586ea)) (q (w 0x11761ba845c88b3 0x18821d4c3710751 0x52c13746218a8e 0x23462a388d084df) (w 0x74a313c5470c4d 0x15142e141d38292 0xf9e1b983e68b87 0x22d21f4c37307d1))))))) (q (q (q (q (q (q (w 0x150c2bf48b586e6 0x17062a285c08aff 0x236a2c0c5430b01 0x151c4ce48db8296) (w 0x25f61ba897c9227 0x25124b6c54712d9 0x151c4ea4945829a 0x26be23e89ae933b)) (q (w 0x235a0ddc1410375 0x14ec2b748d7828e 0x183e29f860e8adf 0xf6a1d0c3690741) (w 0x5040de43db86d6 0x15c629d8570837b 0x1832308c53f0c21 0x50c12f460d8a7e))) (q (q (w 0x9760a1825c84bf 0x5da12dc14304b5 0x14f42d74177827e 0x16b629e85ac8b5f) (w 0x1102222c36d0889 0xdb4221444186da 0x6e60a081b88887 0x14aa0bcc13f02f1)) (q (w 0x514294452b828a 0x14b60a2852c8a53 0x232a47fc8ff1205 0x1ea416448cb8286) (w 0x240e0a089488593 0x276a4a4c36b1335 0x19f4001499b86da 0x19fe33f80028cfb)))) (q (q (q (w 0xa33ac6750005 0x19e400146778cee 0x19e634781528007 0x54a347c69102a5) (w 0x1a540a946918d26 0x54e34b81528d27 0xdf234ac6c306f9 0x1c24373437d8d8e)) (q (w 0x1a1e38486868d2f 0x1a9234dc7090d35 0x1c2c33a46a58e12 0x1a3e385868e8ceb) (w 0x19da34ac70b0d29 0x1c1c34846778e0e 0x1b0e38386c48d23 0xa34fc6fd0d3d))) (q (q (w 0x1bf434940038dfa 0xdf637e837c8d27 0x1b82362c6e50dad 0x1b9433e46c78dca) (w 0x1b2637286c88cfb 0x1a8a346c6bf0d19 0x1afc35a46a38d7e 0x19fe35f867e8d6b)) (q (w 0x5a0a3c147002d 0x4f400b414d829a 0x5260a48016827b 0x5a0a5c14b002d) (w 0x1e2400b415782ae 0x1b5e3cb80168d7f 0x5a370c79b002d 0x1e8c00b46e58f4e))))) (q (q (q (q (w 0x1bf63ab80168dcf 0x5a383c7ab002d 0x1c4400b47098f3e 0x260048164802f) (w 0x592007c00f02c9 0x1e2c0b240138026 0x14ae1b7852a82cb 0x14b2294c36f0a51)) (q (w 0x14e4295452d86de 0x14a629c85288a57 0x14c2296c5390a59 0x150429a470b86ee) (w 0x1c462a089448a6b 0x26ba3abc4731339 0xddc0a647898a8e 0x4f63c3813c829b))) (q (q (w 0x1b5a35fc3670d7d 0x20a40b246d7904e 0x1b8641686e082cb 0x1b9a372c8390dc9) (w 0x1d8437e46e7906a 0x1c1e41e87068dfb 0x5a384c8310e11 0xce447240178e36)) (q (w 0x134c09584188e37 0x1e2e1e98a3a8f0f 0x52a3cbc027030d 0x134a3cdc00f0012) (w 0x1e8e07c879f87a6 0x13323d3c31706b9 0x2bc2fc47ab87a6 0x15b4456482988ae)))) (q (q (q (w 0x15c0e848e58ad6 0x267600389aa928b 0xc244d7c0570221 0x34056894293ab) (w 0x196445384ce93b7 0x28ee21787a2914f 0xbea523c1670551 0x292e18b8a4981ce)) (q (w 0x271a526c39b0915 0x11cc2fe49c788e2 0x7dc2e14a4f8bf2 0x32c33f4a518cd2) (w 0xcac3404a5381a2 0x295e27989dc94ab 0x2966295867f0dd5 0xd7a52dc1950d01))) (q (q (w 0x243bc4a5d8432 0x17ea52fc00f0026 0x16fc4a24a61885e 0x19ac531c309060e) (w 0x26ce12489b294cb 0x19aa533c2491161 0xffc3354a698672 0x29b6228849494d7)) (q (w 0x105a537c3a70929 0x2522039c073073e 0x133c2688a71887e 0x179c2c2865494e7) (w 0x179432c4a75899a 0x29de15683648bcb 0x179a53cc2490549 0x3a40964a7b8bfe)))))) (q (q (q (q (q (w 0x16b436486f894fb 0x1bbc2b74a7f83c6 0x111c2474a818d1e 0x2a1607089e29507) (w 0x1992543c39b082d 0x2a2630e8a5194a2 0x2832545c0e109bd 0x1992506c0c501a6)) (q (w 0x10bc2474a8d8c3a 0x2a462ff8644951f 0x133a549c31906bd 0x267254ac0e909e6) (w 0xa3c335499d815e 0x2a661478622952f 0x125248cc0e11231 0x2a643354a9b805a))) (q (q (w 0x1b341d04a998cca 0x16340ed85ae953b 0x297e3e08a5e953f 0x19aa550c9890885) (w 0xe824fcc4e513f2 0x20c36043a18042 0x18cc0cb856e9547 0x149c2c64aa58c6e)) (q (w 0x169c2d887c507a6 0x2aa61ae87b4954f 0x2aae285850d0721 0x2e630c84490171) (w 0x26f2556c6810df5 0x8f452f49bd88ee 0x2ac64de8a98955f 0xe82559c9d709a5)))) (q (q (q (w 0x1a5420a84130d9a 0x12321d0c4a50a32 0x29ca366c393085e 0x1d64074812d003a) (w 0x14842108713025e 0x16b2539c7770f7e 0x29cc39b45ad8dee 0x1f2c25284a10952)) (q (w 0xf4c1d04a738a3e 0x1efc2d88aa70f8a 0x1f3427384e90f6e 0x22e255ac49d09d6) (w 0x4bc3d9871300ee 0x1d6427587cd13f2 0x1f2c254873709da 0x1f1c53987cb156a))) (q (q (w 0x2ade2e487c2956b 0x123a553c7cd154e 0x19944de8ab988e6 0x178c3e08aa712ee) (w 0xe6c55b4aa78f9a 0x1eec21c848b1577 0x29cc27584e5154e 0x110a539cab50f8e)) (q (w 0x13441be80f30daa 0xf4c3d58521083a 0x1f12553c7b70f7e 0x12742508aa70b8e) (w 0x1f2c53987c7094a 0x9141b087b4954f 0xe9c2494ab58432 0x2a9e553851e957b))))) (q (q (q (q (w 0x2afe1ce801d0831 0x2b0604e80f309a5 0x10541cf80410cfe 0xf4c2c883a10826) (w 0x169c3e385b10f8a 0x127427587cd0eee 0x1efc25286cb0a32 0x2b0e27384e90f6e)) (q (w 0xbf417c80fb04b9 0xafc15b815303ae 0x297c0c4835d06be 0xd2c1a687b30f6a) (w 0x19ac4fc8311069e 0x1d6427287771586 0x29cc27587cd09da 0x12941be86b10d92))) (q (q (w 0x13a43db87bf0f96 0x183a561caa709ce 0x17da562c63904fe 0x17243e34ac78892) (w 0x2b1e30c8ac69593 0x2aa2562cac50c65 0x183c33482810696 0x2b2e3e686370bfe)) (q (w 0xb14566c12f0e6d 0x1c4c56581330f6a 0x2b142a584130842 0xe441d5837d0e02) (w 0x14c41e9858d158e 0x169c2d885b90f8a 0x1edc3df87c10f72 0x139c27484e50f92)))) (q (q (q (w 0x13ac3e684ed0eb2 0x106c4dd4acb8f86 0x15a4291835f159f 0xd2c2ff87b50c66) (w 0x2b2c33584810622 0x13943e587c71592 0x13ac3e684ed0eb2 0x29ce5618a73154e)) (q (w 0x1f12565cab70f8d 0x2b462d385b10b22 0x19ac4fc83111485 0x107c4cd804115a2) (w 0x132455f84130832 0x2b2c1cd848b098e 0x1efc53987bb0f8e 0x1f3427484e50eee))) (q (q (w 0x13265618aa709d6 0x10624cdc61b0bf1 0x1b2c33f83d700fa 0x344291841f083a) (w 0x1edc3df85b10f8a 0xa640bb4a438eee 0x155431c818f0036 0x107c2b583b9082e)) (q (w 0x1edc3df869f06fa 0x1ed40988a288037 0x9f436481530656 0x18cc32b81970ad6) (w 0x1b54222860107f2 0x13f427c87590036 0x1efc2d38a430f9a 0x27423187770f6e)))))))) (q (q (q (q (q (q (q (w 0x104a0c7c39b0916 0x27421dcc3f307de 0x2a641c5869f8b8e 0x5dc2ab4a298f72) (w 0xf3429382b7157e 0x91426c87c50f6a 0x10842f087130b8e 0x122c21787cb0836)) (q (w 0x290e3dd839b1266 0x104c021801d0cfd 0x2745218a73882e 0x1eec1cd89330916) (w 0x1b2c34e87b70eee 0x65c2b4856b0d2a 0x1f3430083f90c66 0x1b5422285e31452))) (q (q (w 0x2740c783b90036 0xe6c245842f08c6 0x1ef43e587b70f7e 0x24cc3dd84e50992) (w 0xca416181528037 0x297c1af836104ea 0x86412282430f6a 0x11120c7c7770f7e)) (q (w 0x1b62521c48b013a 0x122c04e844514e6 0x2a9e1ff83e6888b 0x2a62561c41f0d91) (w 0x28a6514866508e6 0x2a9634a86ef1549 0x290a00dc01b156d 0x8f40c749899312)))) (q (q (q (w 0x2b4614b825a831f 0x13fa569c1330f69 0x17da36fc6c30dbe 0x6c3e34ad5885e) (w 0x179c05184408037 0x41c3bc4ad78bd2 0x2b6626c84df089e 0x195c56dc1e106bd)) (q (w 0x2b4c15f81530656 0x1ddc3df84210e26 0xf6a569c4fd0eb2 0x2b7620b84130086) (w 0x2b4c56b854b0a4e 0x1b2448086cf0da6 0x18cc2b6856b0d86 0x1edc3df83f90c02))) (q (q (w 0x2b322a5c4f509f2 0x4b403e867f017e 0x1edc3df841f0d96 0x1d6427a84f90eee) (w 0x1c4c291801909fa 0x164081877913c6 0x113426c84dd01c2 0x1de627e875909ca)) (q (w 0x1efc20f854b1549 0x180427a84f90f6e 0x1f2c3bc87c90a46 0x6c24184c90f7a) (w 0x2b36206812c8a97 0xf3426f80e10a46 0x17243e185270b1a 0x28a42d385b10f8a))))) (q (q (q (q (w 0x1ef42a587cd09ca 0x28a63e385e30992 0x27442dc818f0bc1 0x1c0c56285690b8e) (w 0x1efc3dc86df0d92 0x1f343de84e50f6e 0xe1409784c2831f 0x13dc3ac85c713a2)) (q (w 0x1f1c389818f08be 0x106c20f841d0842 0x139424787cb0f72 0x148c3de87c9089a) (w 0x132400d854b1452 0xf3455e8ad8831f 0x1edc3df87c30742 0x139424b84a10906))) (q (q (w 0x152e1c984928743 0x14641d0852715ba 0x1edc3df86c30d9e 0x1ef424b84a50942) (w 0x2b5c27e875909f2 0x13e430089010da6 0x129424187b70f7e 0x152c2a843a18942)) (q (w 0x10bc2f3862b1453 0x2a642dc89d115a7 0x125c3e587b91506 0x2a0e3e285270bc6) (w 0x2b661fb83ef0b19 0x283c3e38a830f79 0x13941d087cd1596 0x1f2c0c784c90036)))) (q (q (q (w 0x63c24b85150f92 0x147c26487bd0036 0x63e20e85208037 0x149c24b8ad3140d) (w 0x171c3e285c90f86 0x1f2c00d89330f92 0x1ef449984970a2a 0x6e3e3801b0992)) (q (w 0x10521d0c0a701bd 0xd040e844c9879a 0xce41854933861e 0x19a42f98308940f) (w 0x2b2e08483089507 0x9c2569c07d0d81 0xc3c1858adf850a 0x186c13285f895c3))) (q (q (w 0x2b96082830a95c7 0x2b422c4ae7839a 0x10bc2454ae989be 0x2bb6317865895d7) (w 0x276a08dc4f30235 0x71418549db815e 0x10bc2f54aef866a 0x2bc2579c4dd15e3)) (q (w 0xf3426f4af18492 0x2bde2dc8a9895eb 0x2b457cc3e709bd 0x2bee4e88459001a) (w 0xd7257ec2690545 0x14824b2c63712ca 0xab41ae4aff89fa 0x141c28183909603)))))) (q (q (q (q (q (w 0x2c1620d85209607 0x1a9e34886a70375 0xd92583c3a50925 0x193c2c64b0985aa) (w 0x19641568a908c9f 0x2c2e24f87369523 0x258a586c5b90cc9 0x137426f842f079a)) (q (w 0xaa4141827292c7 0x12c42494b0f8556 0x125c3224b118746 0x2c4e1ae851f055a) (w 0x19741568ab50bc1 0x1c4c2bc86410c92 0x106c21084970f8e 0x6c27285210a3e))) (q (q (w 0x10745694ab591ea 0x104c20c8433083e 0xe6c55f80cb0916 0x12c4256839095a7) (w 0x13d424c851a962b 0x12e425b8390962f 0x126403e8aa29633 0xe6c0658ad30832)) (q (w 0x1482551c41d083e 0x100c44e4ad389f2 0x15e44d1489d88ee 0x39c17e4b1b870e) (w 0x2c7e3128644963b 0x297a574cae909b1 0xb9c3244b218516 0x2c962af82a89647)))) (q (q (q (w 0x40c26e4b278926 0xe2c239869e9653 0x1f043dc89a30c82 0xe6c24987ba8d3f) (w 0x1a7c2b485510726 0x2b243e185270036 0x2b5a34fc7c50f92 0x28bc1cd840b0c9e)) (q (w 0x240437886d30c9f 0x107c20e84f50d92 0x125c29385230a3e 0x2b243e187c70d3e) (w 0x18a43db87bf0f9a 0x1f143de87c90036 0x2a8c209469f941e 0x28343244aa38736))) (q (q (w 0x28361cd85510ad2 0xe4c2f389a70aa1 0x1eec2478493085e 0x1f0c293801b141a) (w 0x283c3e287c70b92 0xd2c33549a78f92 0x187c1678642941b 0x5dc33e86a09657)) (q (w 0x34c1eb81910046 0x2a8c2a885570196 0x1ddc3db87bf0736 0x118c36541778a4e) (w 0x1f42f3841f0cfe 0x148c28f80c1017e 0x1efc332812d0bfe 0x1f1a0c8c7770f6e))))) (q (q (q (q (w 0x1cdc07081910b72 0x2c5425a896307d6 0x1f0c29381770f76 0x1a7c4d384971592) (w 0x1ef43e4801b0f82 0x64650787c50f72 0x11c44d185691451 0x149c0bb87bb091e)) (q (w 0x6c3e08ac90f86 0x139450487c50f92 0x1ee45078191156a 0x19aa0bbc7bd0f82) (w 0x19a20c8c5b70682 0x169234fc61f067a 0x270c2da866b060a 0x2ac13846a187ba))) (q (q (w 0x14ca4d1c3070616 0x1b42514c6a10b9a 0x2b7403e80830cfe 0x2a8e1cd80cb082e) (w 0x189255ac5270bcd 0xd3c3354add851e 0xb643244b2d8b6e 0x2aa61888aa8965f)) (q (w 0x2cc61a6834f14bd 0x2cce00d85730f8d 0x2acc0db843f0cfd 0x139c4fc86cb0f66) (w 0x1ddc3db87bf09d2 0x27e62c685a70b26 0x27f2538c43514e1 0x5dc4d38ab3892e)))) (q (q (q (w 0x2cde21c8a4c966b 0x27e24d3ca09134d 0x149c1e9839f072e 0x107c00f89f89673) (w 0x2ce420984190aae 0x149c59a87cd134e 0x1f0c50787c507a6 0x5de3e481771592)) (q (w 0xc1a4d3ca1f0bf1 0x17f24fcc269038a 0x10bc2664a1f88a6 0x2ce611e85e0966b) (w 0x2cc43ac4b3b8b7a 0x2cc627284ed0cd2 0x147a59ec1f70cd1 0xb6c39b8b3f893e))) (q (q (w 0x2d06275801b0c92 0x2d0e20283ff09b1 0x2c525a2c5051439 0xe425a1c44d1686) (w 0x127c2914b478806 0x2a2a5a4c2db0e6e 0x9a41844a8b89ca 0x125c3bc851e9697)) (q (w 0x1de60bb8ab30f7a 0x14c41cd8aeb0bed 0x2c5c2224aeb8f86 0x147c27a8988888b) (w 0xe6c222841f083a 0x1de43dd87c7156e 0x1edc3df87cd1566 0x125c0bb85e30eee))))))) (q (q (q (q (q (q (w 0x1de62178a4c888b 0x2cc433482e51551 0x190c1568a0909ca 0x111400d86131666) (w 0x16e42e94aa982ee 0x17dc21787ab0902 0x1ee458a8aa90a62 0x111400d86130f82)) (q (w 0x120650787c502ee 0x12043dd8aa915d5 0x6c30984970f72 0x12065078177088a) (w 0x2aa658a8b431689 0x2aa43dd8ac915d5 0x184c50784810f7a 0x1f043dc8497088a))) (q (q (w 0x104a222c01b02ee 0x284550841f075e 0x1eaa240c9e508c2 0x1f142988ab395aa) (w 0x1ee43e385c7156f 0x1f3456484eb02ee 0xf4c24087aa9593 0xe441f585c70f8a)) (q (w 0x2b2430a87c70af2 0x1edc3df87c10f72 0x13ac00d81770bc6 0x2a82240c7cd13fa) (w 0x146c2098461075e 0x1c4c0d08aae9593 0x2abe20d84210bc2 0x16a44f280a11592)))) (q (q (q (w 0x171c3e283d30f56 0x185c32a85a70f8e 0x120432086490bfe 0x5dc2f187b70f7e) (w 0x1f3427584450036 0xfc00f86c08903 0x10c421d841f083a 0x1eac3c589e50832)) (q (w 0x7e1cd84eb07a6 0x155400f8a0f0f89 0x15a459987c30736 0xfe3bb87b70f7e) (w 0x17f4218c2490539 0x17243e18531003e 0x19245a082ad0f62 0x1f143d5842f0f8e))) (q (q (w 0x1edc3df87b9141e 0x111400d81770eee 0x1f34240803f09d6 0x1ef42228514803f) (w 0xd7201fc177003e 0x5b4340843b864e 0xb9c16d87b50f62 0xfac0ea86cb0e6e)) (q (w 0x297c24d8499093e 0x112c141848b0722 0x17dc2fc82ad085e 0x1efc3e087b90c8a) (w 0x111400d87770f6e 0x5dc00f87bd0f9a 0x4bc58544818736 0xd943da89270a3e))))) (q (q (q (q (w 0x104c21087130bba 0x195432c85850622 0x155424085ff0c7a 0x1f0c298839b0aa2) (w 0x1f1c2b9857b0af2 0x1ee42b48a0f0f8a 0xfc3dd87cd0036 0x169c5578520807f)) (q (w 0x19242ff86170caa 0x5dc01f87c70c82 0xfe3e684450036 0xf342048427144d) (w 0x1d640358413082e 0x297c2de87cd09fa 0x120430a83910c2e 0x14c42b4839b0aaa))) (q (q (w 0x15ec2b987c30b8e 0xfc27285150f76 0x5dc222801f0f7a 0x1f0400d87c70af2) (w 0x14644c444818f72 0x1f0c1cd8481083e 0x1edc3df87c70ae6 0x1f3427c84f50bc6)) (q (w 0x6c01f85150f76 0x11140bb801f0f7a 0xa74066825e8903 0xc6419386810316) (w 0x1ed40ea836106ba 0x1ad417482e714be 0x126c24f86cb0e6e 0x1efc5a487b10a46)))) (q (q (q (w 0x185c2f187770f6e 0x120432482ad0c82 0x13d427c85150f76 0x11143de803f0f9a) (w 0x97e0bb801f0036 0xdf436a8abb1485 0x1f1c12f841f0a32 0x13d427c85150f76)) (q (w 0x178c3db87bf007e 0x111400f87bd0f9a 0xd0c288401f82ee 0xfe3098a1d0cce) (w 0x2ada12fc5bb0ccd 0x19043e385730f72 0x7c0bb84450c26 0x16e450e44818036))) (q (q (w 0x16f622588f50722 0x17dc2de84810f79 0x15cc2bc85c70a62 0x19043e087b90f8e) (w 0x5dc222801f0c26 0x7dc59044818036 0x12042728a1d0cd2 0x7c30989cb0c8a)) (q (w 0x6e00d8177088a 0x19f200fc8290bed 0xcd41b241778132 0x120613482a4888b) (w 0x1ab2298c0e10259 0x61a356c2250d1e 0x1842389c57b0ae6 0x1cde2f385ed04f6)))))) (q (q (q (q (q (w 0xe423acc5b70ccd 0x2a341c847779512 0x394529478b91ea 0x2c0c26f47b1825a) (w 0x1ee63ab866c8f6b 0x14423dfc42f0929 0x5b42a947c3870e 0xce418347c58ada)) (q (w 0x1f3613b88ca8f8f 0x183636487030c19 0x1832414c5090cd1 0x123a493c28108d2) (w 0x18542fb498988a2 0x249c32a4a0f8892 0xe2c25d49278cb6 0xa1413744bb870a))) (q (q (w 0x2a26358825a944f 0x2ca2546c1b70b25 0x11bc22d4aaf88a6 0x2aee2ff85ea956f) (w 0x190a564c38b15ed 0x1a0256ac57705b2 0xe2c2e14aeb857e 0x2c2e21c848a95ef)) (q (w 0x1b2a58bc8c90611 0x9ec590c25b0d6a 0x197632e86409653 0x1902598c61f0c89) (w 0x19a2599c665113a 0x177c3324b418c36 0x2d0e17286488bbf 0x18925a2c1f30ccd)))) (q (q (q (w 0x2d363218b4988f2 0xc2a5a7c0ef099d 0xc5c1af4b518392 0x2d56210852296a7) (w 0xc3a5abc2c50fcd 0x27dc3ad4b598396 0x2d7604f88ca96b7 0x19fa5afc2c506b9)) (q (w 0x10ea5b0c0f101ea 0x9fc32c4b63857e 0x19e25b2c32706ba 0x19f25b3c21b043e) (w 0x16ba5b4c0f301ee 0xaf41ae4b6b87ea 0x54a5b7c31316db 0xc3a5b8c21b043e))) (q (q (w 0x1df25b9c30b050a 0x2dd63ee8013001e 0xc2a5bbc4210e29 0x245ba4b798212) (w 0x11e423785f696eb 0x2df6237845696f7 0x2dfe26f80ad09b1 0x12fe25f83870981)) (q (w 0xc22260c7dd16e9 0x232450f4b7584da 0x17e250fc7d50efa 0xc1a5c0c2650c2e) (w 0x13725c1c30b0156 0x59c1054b8591ea 0x2e2612a85e8970f 0x191a5c5c5a70b1d))))) (q (q (q (q (w 0xa2413846478bfe 0x2e3e1fd842c971b 0xd724cfc11d133d 0x11c45a34b91856a) (w 0x9ba5a3c4e309be 0x2e4e2fe85f70512 0xea25cac5ab0cad 0x12542478b97877a)) (q (w 0x17f25cdc44f1733 0xa242fe4b9d889a 0x251a5cfc44d0bee 0x9bc2fe4ba183b2) (w 0x2b825d1c44d173e 0x60c1544ba58392 0x2ea60d98206974f 0xc2c187833304e1))) (q (q (w 0x2eb61d183909757 0x56c0cd82730549 0x251a5d7cb0f030e 0x14425d8c17302d6) (w 0x2ece3348667080a 0xa725dac92f10ed 0x14e44a34bb784aa 0x8ec2224bb986de)) (q (w 0xf1c1df84929777 0x2b763308adc977b 0x1254247802d172d 0x2ebc0158b0e972f) (w 0x123c1d1899e977f 0x123a4cfc915092a 0x184c2fb4bc18986 0x24ce49983089787)))) (q (q (q (w 0x28d422c847109bd 0x199c0f985c2978b 0x11c422c4bc786ca 0x92c18e82f89793) (w 0x2f362df866a9797 0x216a4d0c1671341 0x149c2f44bcf8a4e 0x2f4e30989e897a3)) (q (w 0xa142d2830104dd 0x16d4332866707fa 0x135418085a497ab 0x25c2180c6650cce) (w 0xc0c26f46638cc6 0x165c2cc86630cd2 0x7c32188db0602 0xdd41c88b15078e))) (q (q (w 0x17e42fb80af17aa 0xfa2cbcb7b0c26 0x58c2a2826f0602 0x2bc5ea8b7b0b2e) (w 0xfe30985f90bee 0x1e6c2db83410ccd 0x190446d82830a86 0x2bc01f86451396)) (q (w 0x184c2fc85f706ea 0xc0625a8138807f 0x21722cbc1710419 0x82a331c89313fa) (w 0x27f4405497182e2 0x224c4fb876e97ab 0x260e4c1801a97af 0x2f663fe80e70edd))))))))) (q (q (q (q (q (q (q (q (w 0x3845edc9e70035 0x2f7e1cd841897bb 0x19f43544be190fe 0x243724be38372) (w 0x1e6a5f2c873001e 0x1e025f3c22f0452 0x4c3fb800f0012 0x135c238845a97d3)) (q (w 0x199c23e862297d7 0x1e125f7c66b17db 0x203c004800f0026 0x17e452788d097e3) (w 0x2fd6210852097e7 0xe6c4044bf789fa 0x2b42fd4bf99022 0x16dc5f6819097f7))) (q (q (w 0xd044d14bed8682 0x2ffe238845697fb 0x170a4c2c9850c45 0x199c0e884050b96) (w 0x742600c8dd0cd2 0x19ac0f685c30b96 0x300e600838b08fa 0x135c59ecb3d0cc9)) (q (w 0x66c10b4c058eae 0x261431041a18342 0x13ac27687748c43 0x301e38885f8930b) (w 0x30263b984a90e61 0x302e43084a90e85 0x17da606cbbd0b01 0x1d72607c48f0c7e)))) (q (q (q (w 0x17445cc4c1189da 0x3056375852a9827 0x105260bc3d30825 0x11445cc4c1987a6) (w 0x138c08e83e69837 0x307e0c082aa983b 0xe141c5845b1781 0x1d9427e88629783)) (q (w 0x10843964985930a 0x1eb447288849843 0x308e29d86010c0a 0x309639786010e55) (w 0x199a613c4770cd1 0x17243854c298bb2 0x184c3334c2b8b8e 0x30be29387de985b))) (q (q (w 0x2982618c4050b85 0x2fec5ba4a618bfe 0x199c618866896eb 0x30c626b8bfe97f7) (w 0x2aac20188f50a21 0xf1c5114c3388fa 0x289261ac6430c8a 0x30d43128479070e)) (q (w 0x30de24e8636944b 0x2de261cc39b145d 0x26c5684c3b8686 0xce41b24ad184ee) (w 0x16c454b8966987b 0x199c619866a952f 0x30fe02c810e9867 0x31062f085c90b01))))) (q (q (q (q (w 0x310e30f833d0ccd 0x30f2242c485145d 0x16c43334c458482 0x31260d9858e988f) (w 0x1342625c2e50c85 0x27cc3344c4d87a6 0x31462148390989f 0xea2629c10909b9)) (q (w 0x315622d8493000e 0x19aa62bcb1516f9 0x16408b4c5989ca 0x317616a844498b7) (w 0x192262fc5270aad 0x12745da4c6185aa 0x127424f875098c7 0x319e254874098cb))) (q (q (w 0x17cc634c0af04e5 0x172c2bf4c6b8512 0x319c4284c6d878a 0xf4c4464c6598ca) (w 0x31be47d88e698cf 0x1d3a109c21306c9 0xd241b24c71893e 0x170c3374c738452)) (q (w 0x12341df864898eb 0x125c3248c6498ef 0x139426e898498f3 0x1b2c03d867e98f7) (w 0x14d61bb853498fb 0x2b72388c3770e21 0x2b45f54add88fa 0x17162a285c497d7)))) (q (q (q (w 0x2cea511c5431445 0x4c3cd4b3b884e 0x2e625780b88f37 0x2ee2257c3891635) (w 0xdd462b4b1b828a 0x2fb60af8bec9773 0x271262bc4b118ed 0x23ac4e849c58016)) (q (w 0x28ae4948a2a93a3 0x1832550c36d1541 0xdd42de460d8a7e 0x2d1e4c38b468b7b) (w 0x30d25f1c14117c5 0x4fc5d84c35925e 0x239629d88e49763 0x2bea611c6031845))) (q (q (w 0x5943cd4afb91d6 0x2e628580b88f37 0x1a825bac26d16e9 0x345d246a18a0a) (w 0x28a62828a28974b 0x105a63bc1ed0b85 0x31fe1cd842100f2 0x17e25f4c7f717d1)) (q (w 0x1eca640ca4f0c4e 0x60458747b393ce 0x14003810e9907 0x32161968658821f) (w 0xd92643c5270aa5 0xd141b24c899272 0x10843974c8b8596 0x323e210870e991b)))))) (q (q (q (q (q (w 0x1552648c2cb06c9 0xa141524c938736 0x9cc0038186992b 0x32661cd8884992f) (w 0xb1a64dc3a90925 0x17e2163c68f0d6e 0xa2415246b78ac6 0xd443344c9d8c86)) (q (w 0x3c0098706993f 0x214a650c8770012 0xea651c84f0c02 0x48c09b4ca58796) (w 0xa7e14f8306994f 0xc22654c23b18b9 0x57c4968945928a 0x9a45f94cab8666))) (q (q (w 0x32be2dd866a995b 0x32c6640817f0e15 0x97a659c4390bcd 0x21ea65ac5bb0c42) (w 0x21ee43b88730c02 0x1c1c474860117c9 0x21ec004800f0026 0xa7e14f8216996f)) (q (w 0x2400780130299 0x6a41834cb98a82 0x32f6130879a9977 0x111265fc013028d) (w 0x11cc3124cc18452 0x224c300888e9987 0x24b41078364998b 0x1a4c35d420f8666)))) (q (q (q (w 0x332630087e6998f 0x332e172822f06c9 0x17da666c0ad0bf9 0x38c33f4ccf889a) (w 0x30433f4cd181ca 0x335608484de99a7 0xc3c65e833f0615 0x8e411f8cbc99af)) (q (w 0x17e02f811e99b3 0x336e3ab8beb0cd1 0x125448a83bd1329 0x135c22b4995891e) (w 0x2fbc57b862299bb 0x337e1468af797f6 0x1922670c02b0551 0x2fba1e2c3c50786))) (q (q (w 0x138a671caf703e6 0x5fc65e4ce5879a 0x1962673c2a50552 0x3182530c4cf14c2) (w 0x33ae2bd8ce9969a 0x1922676c49d0a3d 0x15dc5a4c6431692 0xb7c65c4cef85ca)) (q (w 0x32e2625c6431896 0x742678c2cf05b2 0x16660f685d10b32 0x27a2679c33d0611) (w 0x16c4c84a15942a 0x4c39a499180ae 0x1d1c0048747001e 0x3c00487088e6b))))) (q (q (q (q (w 0x2e0a67ac86b0026 0x240a44cf7837e 0x32e46404cf98026 0x1d9267dc2d505a2) (w 0x4b445c8cfd81ce 0x5c210851c99ff 0x125c009800f0012 0x190c32484e50c3e)) (q (w 0x17742ec866b176a 0x28141b282450476 0x6cc17c40178c52 0x171c52f8cf5140b) (w 0x2fa418882550b96 0x1e6c48b8be50672 0x18a45da80131972 0x340600b83450692))) (q (q (w 0x51c68082a30981 0x3c3cd80130012 0xd240b28629176a 0x1fc2680c017068a) (w 0x2cdc3fc4d0399fe 0x340c67f87f30ffe 0x4dc25a80871a07 0x2dfc00d8391084e)) (q (w 0x178445a85cb078a 0x184c30e84970b92 0x190c32486610cbe 0x5741a58339002a) (w 0x340412080170af6 0x3416309864296ff 0x12d424b85c91a06 0xce42e5801b010e)))) (q (q (q (w 0x5c1a581370c92 0x25a2681cd010af6 0x12d41c08d0312fa 0xf145c78649085a) (w 0x574321865f0bc2 0x15ec09b8d0516fe 0x5c1a58d010482 0x1476276851c92fb)) (q (w 0x17841e284270721 0x57400b865f0c3a 0xf16680857b0482 0x34025c7c0f919f9) (w 0x125c28e4a019402 0x27443c986fd0c92 0xdd400883810836 0x197c1e285e10016))) (q (q (w 0xd2c4be8a010cc2 0x2dfc12080170b8e 0x276200bcd010af6 0x172c52f43c587a6) (w 0xb9416f85bb0a3b 0x149c624465f802e 0x25f43e38be892fb 0x52432f85c90dc2)) (q (w 0x2467a89170dca 0x594007879b0026 0x169c2d885bb1972 0x5c17282df0a8a) (w 0x25f60b88bb68cbf 0x245c5f287c717d2 0xab40a581490dc2 0x59465c82d50982))))))) (q (q (q (q (q (q (w 0x280600b82df05ca 0x236c48b897d17c9 0x130415682ef14bf 0xb7c1728cb905aa) (w 0xce43334b7f802e 0x219c5bf87f719fb 0xb7c50080090a8e 0x280632f801705ca)) (q (w 0x219c67e8a5f17d1 0xab4500800f0a8e 0x32e416a84c10cbe 0x280600b82df05ca) (w 0x25f42888ccf10e5 0x1304156834b0cca 0x219c1c68cb905aa 0x150c320838f097a))) (q (q (w 0x33f45f482e70712 0x197c50080130a8e 0x199c00b82df05ca 0x197c50080130a8e) (w 0x172400b82e505be 0x5c17282df0a3a 0x25f631e825e8a3b 0x1f5a500c5cb0035)) (q (w 0x1ce252fc7410186 0x297e52f80d3018a 0x1444099842d11aa 0x100c30e82e705aa) (w 0xd24333863d0bc2 0x197c28e823b002e 0x123c06288e696ff 0x2c1ba80150e7e)))) (q (q (q (w 0x10a40fd88f50386 0x58417381370126 0x199c31e85e10c7e 0x8ec32f80170692) (w 0x2dfe5bf85090a3a 0x10b41dd849314bd 0x440e94d018806 0x10a428881fb11ea)) (q (w 0x100c68081330126 0x18fc30e85c70bc2 0xb9c16a86670c7a 0xd2411d8161002e) (w 0x28040fe865f0a3a 0x6cc3f0401796fe 0x5c33540938f9e 0x5e32f851d0692))) (q (q (w 0x1d3a0e9c9f10e75 0x13b43c9451d93e2 0x3143f8465f8dfa 0x30c3a44b7f8e76) (w 0x243704d0182e2 0x340e433800f0026 0x16425f2c01317c9 0x220a683c5a7079a)) (q (w 0x22e2684c7e702e2 0x265426e4d0b80ea 0x226a686c44d023a 0x10621ddc3bb0786) (w 0x34461cd8d0f810e 0x82c10380411741 0x154c2ff89b29a27 0xa8a4d9c635119a))))) (q (q (q (q (w 0x15dc5a14d1585aa 0x346603d867c9a2f 0x346e31a854d176d 0x214c42188290ec5) (w 0x151c2a186409053 0x347e4c688149a3b 0x23143f0817110f9 0xe0c5154d218416)) (q (w 0x22f2691c37706ea 0x17ea692c3350386 0x57c1764d2784d2 0x34a603a812c85db) (w 0x2952695c4f50d91 0x13d43654a55864e 0x12944f74d2d89f2 0x34ae27c8d2a9a5f))) (q (q (w 0x1c72698c1850551 0xac43404d33825e 0x4044734d358572 0x34e60508aa09a6f) (w 0x34ee4278ca31711 0x110269ec45312e9 0x9ac1524d3f81f2 0x350e09987629a83)) (q (w 0x147a6a2c1310ec5 0x1a046968aed95da 0x351e5b1835d1a5e 0x110a576caed06b9) (w 0x3d43384d4988c2 0x16b634885ac9a97 0x1e3a348c0e70ec5 0x2132116c233045a)))) (q (q (q (w 0xa5c17d42338b96 0x210c07c82fa9a9b 0x354620585509a9f 0x293e2fe8a4f08ad) (w 0x13426a9cbf70ec5 0x1c722c4c65b0b12 0x319431b4d558266 0x356606786709aaf)) (q (w 0x21326adc3231491 0xab44788d050af6 0x357e0ca86349abb 0x18426b0c4ed169d) (w 0x3845794d6388ca 0x2922579cd4f05f6 0xa144b74a4984aa 0x359607e82fe9a9f))) (q (q (w 0x1e3a6b3c6130cd1 0x5c4264d698692 0x3c407a8d589ad7 0xd741af8d4d16ce) (w 0x35be18c8b009adb 0x35b66b682af06b9 0x21246b8c5c91099 0x211440e8d6c9ae7)) (q (w 0x1eec3eb8d6d8f1a 0x35d642988090632 0x1fc2339c5a70ce5 0x2c4a6bac2331aea) (w 0x15c2589c6590bfe 0x35de2a985570762 0x35e6129809905f5 0x19e4374852d0f89)))))) (q (q (q (q (q (w 0x1d8a6bdc6710cfa 0x251a6bec131163a 0x33c6bd4d7f8572 0xac46bf4d7b8496) (w 0x35e46bd829d019e 0x35ee0d581b102e2 0x35f46bd85cd1091 0x211440e80c30e82)) (q (w 0x21443dd87d70f1a 0x35526bdc5830bc6 0x5c41068d5580ea 0x4c46ba4d7d9092) (w 0xae40b4829c9aff 0x30c6bf87409b03 0x1f5c6bd83230ec6 0x1fc44298d750466))) (q (q (w 0x14ac0f08c489af7 0x2d8433886eb0cf2 0x2314106816f02d2 0x1d8c6be8549010e) (w 0xbf407880e701ea 0x178c3c68845103a 0x214c42581b31796 0x30c09887409afb)) (q (w 0xbfa6bfc3230ec6 0x35f26c1c0f104a6 0x1eec3eb8d7b1afe 0x1fc44298d750466) (w 0x35f6095820c9af7 0x35f40b781691635 0xbfc17c80f50642 0x2bca6bfcbcb1b06)))) (q (q (q (w 0x2c6a579c95b09ca 0x346c15c80c9019e 0x1a040b48bb69a37 0x346c29486eb1a6a) (w 0x21142c18af3063a 0x35fc0d581b10f1a 0x6cc4254af384aa 0x34ec12a8d7f15e6)) (q (w 0x21446bd884f1946 0x1fc411987bb0fae 0x5c46b94af390a6 0x8cc3dd8087041a) (w 0x3c46a54d1b8fae 0x34ee17b812c9a6b 0x1bb4374852d1aed 0x33c0c986710cfa))) (q (q (w 0x20741058d3b053a 0x6c40d986290f1a 0x212404381711af2 0x212c2f187d70b9a) (w 0xbd44f3452d8366 0x1eec3f88d1b0a5a 0x34d433c452d8466 0xc840b781691a37)) (q (w 0xbfc17c8bcb1afa 0x25e40738d449797 0x4b269dc0c30e82 0xc8c17a87631aaa) (w 0x213c12a8bcb1a76 0x211440e8af30a5a 0x8cc3dd87d70f1a 0x14b66ba87f110a6))))) (q (q (q (q (w 0x146a579c0c91ab1 0x13ac32c451b894a 0x1f5c6b688089a77 0x35561248a049a97) (w 0x1fc26acc5c71099 0x352e11987bb1a96 0x358e2f48d630bd9 0x1a0434b87050a52)) (q (w 0x35b615982af0cf2 0x7410f807b1359 0x2334178820d040e 0x35e618a81711aeb) (w 0x1e34422881d1ae9 0xfc42d74d75862a 0x35fe2c9858f1af7 0x1bec17885cd1096))) (q (q (w 0x1e3418a88450d02 0x11c0bb4d838626 0x212c0d9859305fe 0x1a5c2958d830b9a) (w 0x5bc0b481530cf2 0xc4c18a85e31aea 0x352c4288d791092 0x1eec296864d1012)) (q (w 0x1e343f887d70466 0x35920bbc81d108a 0x274220867d0362 0x1b142f485ed0c06) (w 0x6cc69a82fe9acb 0x19e434b8d650a52 0x2edc6c0816f02a6 0x35e40bb884f04aa)))) (q (q (q (w 0x1f5c3c68845103a 0xc4c18a82330f76 0x214440487f11a96 0x16c4426417791e2) (w 0x142c284801f0e16 0x15243098c2d1ace 0x20a423584ce9aeb 0x2742f585ff0c22)) (q (w 0x6c417a801d0cfa 0x1a04103820b0e0a 0x2edc159835902a6 0x5c46ba884f04aa) (w 0x19343c68845103a 0x1d8c18983150622 0x212a308c629062e 0x7c292852f1892))) (q (q (w 0x359c2d3850b0a12 0x14be4248613185a 0xa741ac8ba91ad9 0x26026b6c255062a) (w 0x210c2c889818a12 0x20a207ec0fd008e 0x19f407d80a11576 0x14a40d982ff01fa)) (q (w 0x1a0434b87051ac6 0x5bc0b481530cf2 0x14bc42782551ada 0x1e34422881d0c22) (w 0xc4c18a83110c9a 0x5dc31483170ec6 0x1f5c3f888091a96 0x5de29682330f76)))))))) (q (q (q (q (q (q (q (w 0x212a297cd7d05f9 0x6cc29746119ab2 0x35a2297c1710c22 0x17344254611868a) (w 0x14be2978d729053 0x54c29486050bd1 0x14bc3f84abb8dd2 0x14be11987bb0fae)) (q (w 0x207403d801d1359 0x19a26a5c78d108a 0x92417c4d6991ea 0x34660408d189adb) (w 0x7746b9c1ab040d 0x1c0c250860e9aeb 0x65433e86350c72 0x29dc00e8d4b00f6))) (q (q (w 0xbc410682070432 0x1e3440e824b04a6 0x21442f183110c9a 0xbfa6a5c1711aea) (w 0x360e0d98d799afa 0x5c46a58d591096 0xb7c172878e9a97 0x14942a985691a0a)) (q (w 0x9ba6c2c03f0b6e 0x17dc0af8d87815e 0x361438585c3122e 0x184c6168d67080a) (w 0x14b43f88d4b002e 0x1524297831102ee 0x8cc3dd87d702e2 0x35e40d88af29a97)))) (q (q (q (w 0x35e66c082b10cf2 0x20744288d75176e 0x361612a878d108a 0x5c46a5884f1ad6) (w 0x8cc3dd87d70fe2 0x352e29781770a5a 0x357a6c4c04309a5 0x10c33389ad0bfe)) (q (w 0x362e62485930b4e 0x362c2958d190dd1 0x29dc00e8d591096 0xbc410682070432) (w 0x1e34422881d04a6 0x36144288d750622 0x1eec0bb852f1a96 0x14b43f887d70466))) (q (q (w 0x1ba46bc829c8dd3 0x1e34422881d1aea 0x14bc11987bb0fae 0x2962374c7f110a2) (w 0x23142c88c490086 0x164a52cc1dd03c6 0x1bec2958c491af6 0x296433c86810d2e)) (q (w 0x94c17885cd1096 0x1e34422881d0496 0x5a40b788490c9a 0x1864334452b8bc6) (w 0x29de37d85ae8d2f 0xfc40238d758cfe 0x35e63268c490b26 0x3b607680fd0ec5))))) (q (q (q (q (w 0x296433f8c151af1 0x3b43c6881d0132 0xc7c6a240fd8622 0x1aec075833094b3) (w 0x296433c86930ce2 0x3ae15d82b10e82 0xbfc2e680fd1095 0x20a207ec5e31092)) (q (w 0x212429580fd0366 0x3d433e40fd82de 0x26410481dd1576 0x1e34422881d0256) (w 0xaee2c1825505fe 0x18dc2f584a11a7d 0x77436c86790502 0x264462867f0ce2))) (q (q (w 0x1e34422881d0256 0x212c07680eb04aa 0x211440e82ff0576 0xc441ab864d0f1a) (w 0x1a02075c84f04aa 0x14a42f586eb0c0a 0x19f455d8d65013a 0x6cc0d881ab1576)) (q (w 0x3f4427825501d6 0x2144374816f02d2 0x1fc43c68845103a 0x14b411987bb0fae) (w 0x3ae6a5852f02ee 0x3aa076c13514bd 0x3ae0bb852d1ad6 0x159a07eca051095)))) (q (q (q (w 0x29820bbc5cd0a6a 0x214a15dc4eb01f2 0x351a295c7f111be 0x207418c8a930436) (w 0x1eec161878d108a 0x14ac3f888510466 0x34ac5b8452b90a6 0x3e447682ba8a5b)) (q (w 0xb3c16c878e8577 0x159e09787408a5f 0x12ae34a86db0955 0x178235dc42718a1) (w 0x12f2339c6430ce6 0x4746358645025e 0x19cc2bc82a50722 0x1aec075881f108e))) (q (q (w 0x38407389c90ec6 0xbf43f8881f108e 0x1c7461588df055a 0x6cc10489510432) (w 0x22e442185c71096 0x14ac11987bb010e 0x21343f888530632 0x90c11e878e8ce7)) (q (w 0xbe404f87cc8db7 0x107c20946e985fa 0x1b4436583db072e 0xec469586f08f9b) (w 0x149c62f85531aee 0x23b618c8b129053 0x164c41480471761 0x93c10f821b05fa)))))) (q (q (q (q (q (w 0x6cc5028a9304b2 0x2124425852711da 0x207442685c90b8e 0x213c3148319108a) (w 0x214c3f882330f76 0x14ae40486730a56 0x19ce61a82891449 0x17b2414ca7905f5)) (q (w 0xf1c55548ed8a4e 0x254634c8d051ace 0x187c2bf83c70c89 0xd406f4a599656) (w 0x2c4e131899a9577 0x147a60ac4e50cd1 0x1ba41ae4c5188c6 0x18e4234860e9a7f))) (q (q (w 0x1d438e460f8c6a 0x2ab655685ae9a8b 0x14ba348c6910fe1 0x211c309895104be) (w 0x5ac5564d4b903e 0x31242c9820707e2 0x1d8c6a5884f0a4e 0xc4418a83170626)) (q (w 0x3ac3c6884506be 0x35963f881b30c9a 0x1a0453bc3f114ed 0x93c6b5cc490b26) (w 0x35e64278527140a 0x2fea6bdca090c91 0x12e43244d858c3e 0x1eea6c5c2db0aea)))) (q (q (q (w 0x29dc6244d8d8466 0x93c293897f0d02 0xd7c10f821b1a7e 0x1e344228849140a) (w 0x1fc40d980eb0526 0x1d0253bcd8d1ae2 0x231416280791a66 0x34d2699c7f106c2)) (q (w 0x21c106812d0046 0x20746998b671a7f 0xc4c428878d108a 0x1fc40d983170ec6) (w 0x212c3268a771b1a 0x35b448b4a779ab2 0x1bcc6bb4d338622 0x2ec46c7c6811adb))) (q (q (w 0x28141eb8259049e 0x34cc427852712fe 0x1c2c1af821f0436 0x1e34422881d1092) (w 0x1eec0d98a770c52 0x356442587f10466 0x35c418888090a56 0x210c4c08c489a67)) (q (w 0x213c293897f07a6 0x1fc40d980eb1a96 0x17542978d0492ff 0x35e43098c2d04be) (w 0x86c4bf8763062e 0x21244268d65043e 0x1934075878d108a 0x35c442587f10366))))) (q (q (q (q (w 0x29dc11987bb1a66 0x14ae29588091ab2 0x14be142828b0545 0x23124bfc0871171) (w 0xf4c4bd498180ea 0x29de0bd82a892f7 0x2312699ca470419 0xadc1ae4d4b810e)) (q (w 0x2f565ea881a9acb 0x21826b8c2b70eb5 0x37a6bcc89909d6 0x8844b04d91804e) (w 0x2b960e48ae49b27 0x3fa5adc49d16b5 0x147a345c6770d16 0x3844f34d95930a))) (q (q (w 0x36663d886ca9b2f 0x274a6cdc07d0259 0x15ec3f14d9d855a 0x88c1b04d9f8982) (w 0x273409642238566 0x368e21c84ce9b43 0x2572197ccc7065d 0xcc06f4cc78736)) (q (w 0x369e1f583909b4b 0x1b2c4f7c49b13dd 0x36ae110835e9b53 0x1cb26d0c0d31b41) (w 0x36b65fa851f093a 0x36be3b98c8f118d 0x13f444c8c8d118d 0xe26d6cdad1b5e)))) (q (q (q (w 0x108439443cb8796 0x148c24484169b5f 0x36ce24e88909b63 0x21c00d4db58a3e) (w 0x49c09183089b6f 0x11dc1e384bc9b73 0x8226ddc6450c86 0x36fe10c8dbd810e)) (q (w 0x2d5e4ab8b570e71 0x255e4ab898f0e79 0x33e24c7c7910d15 0x191267cc165001e) (w 0x7a6e0c61f05c2 0x121c267401f8c26 0x4c00781109b87 0x371e06987e29b8b))) (q (q (w 0x19aa6e4c0750e51 0x2aac1c88dcb8b72 0xfb40408c7c9b9b 0x134453e843f08c2) (w 0x148428f83b3099e 0x213c63ec0e909da 0x8f4121879a9b9f 0x1ca42d887269ba3)) (q (w 0x1dcc63e88949ba7 0x375641d88750f52 0x21a4417879d18f9 0x27aa6ebc8890eda) (w 0x370c28f4dd9893a 0x376e49488729b87 0xc1a582cb050129 0x21cc5f24945928a))))))) (q (q (q (q (q (q (w 0x37766d7852297cb 0x1c526efc341195d 0xd74110872d056e 0x25cc28f4de186be) (w 0x13dc6cc49738c6e 0x3666291851f083a 0x167602d859d154d 0x2f2553c1470545)) (q (w 0x2792052c0a508fe 0x13ac38f40bd87a6 0x21c53e49e58e5e 0x379642e876f1bc7) (w 0x27da6f3c47f014d 0x274c3b14de9892e 0x1dbc19688929bd7 0x37be02881109bdb))) (q (q (w 0x37c63b780e910b9 0x27726f9c9610fd1 0x31f44474df589da 0x20cc42e87a110da) (w 0x13dc3654df78ede 0x1eac4174df989f6 0x8326fdc36d1042 0x1a026fec141027e)) (q (w 0x36440c34dff864a 0x2e1e5c382a89b23 0x256a700c3111601 0x3e46e14e03865a) (w 0x3816073812c9b87 0x12643654e07810e 0x107c20e8a531b32 0x1dfc3d98db101ca)))) (q (q (q (w 0x6c04387f50fda 0x147c20f8df88f67 0xbfa6ccc7b10a46 0x2f640964e098366) (w 0x32be1a78cae9c17 0xaa25c3c075170d 0xeb45214e0d82fe 0xbf410088b89c1f)) (q (w 0x384607c83191526 0x822709c9f70eb9 0x385e0968e1585ea 0x386629f853b0c65) (w 0xafc161831502a5 0x2bac1ae4e1b8d92 0x148c28f841f1bf2 0x387615682a895d7))) (q (q (w 0x82c1b08e1f82ce 0x169c4bd8dd29c43 0x1fcc6f1875c9ba7 0x38960438cfe9c47) (w 0x389e42180d30fb1 0x29fa714c0f30d81 0x29fe32a865907ea 0x13a429083ed09a1)) (q (w 0x38b665e82a49c57 0x44269bc1051a6d 0x1d8a088c005000e 0x21143c688431b9e) (w 0x32f46794dcf903a 0x29546964e2f801e 0xe0428b84e09c63 0x38ce1ba838306e6))))) (q (q (q (q (w 0x45e0028007022d 0x1f3a71ac31103f5 0x52c5534e3781f2 0x25664ac888a954f) (w 0x2d9a71cc68901ad 0x98c1524e3b95e6 0x34fa166c2cd1c7b 0x385c5b3812d05ea)) (q (w 0x346269fc313010e 0x107c28d4e178196 0x134453884ce8a37 0xb8430b864494e3) (w 0x38fe0b88c928c2f 0x19f2720c39b0aad 0xcec3c74e438082 0x35c66b887729c8b))) (q (q (w 0x3c00480130df9 0x3926284866a9c8f 0x1b9a725c6f70b5d 0x393600780090026) (w 0x1e8443688331159 0x13a427386ca9c9f 0x1e5e0ce87969ca3 0x394e44684eb10b5)) (q (w 0x17dc2fc80af11b5 0x395e05683089cab 0x1b0272cc3410f35 0x107c0b98e5b8866) (w 0x317c24583d707a2 0x12746888a870196 0x6cc50543d18736 0x92413487eb1417)))) (q (q (q (w 0x1b2c2b58ac49cbb 0x385c33f84e70e06 0x1ec06589fd0a3e 0x147a70bc49d0102) (w 0x385e24e8e1709d2 0x134a72fc4ed0ebd 0x19aa1ecc0f707b2 0x79c67c4e618a22)) (q (w 0x21c0b8894c9cc7 0x399e6fa875c9ccb 0x4d40438daf1b61 0x39ae0b88c869cd3) (w 0x241457b82410f35 0xd2465a4e6d8672 0x39c6098876a9cdf 0x352a739c1310ed9))) (q (q (w 0x214a6a5c3650432 0x1c7a6a9c71d1aa6 0x1c6c61e4e7597ea 0x1fec68587269cef) (w 0x1fec703876c9cf3 0x389671287f29cf7 0x39f63fc8c7f0e2d 0x39fe1a483451971)) (q (w 0xd146504e818aee 0xd145fd4e838692 0x28dc5344e8582be 0x3a2614785f89d0f) (w 0x3a2e3fe81b3110d 0x1242746c8b91005 0x1ecc3f84491892e 0xa92748c75d1d1f)))))) (q (q (q (q (q (w 0x3a4e24b83a18742 0x14847128cff1821 0x3a56043820a9823 0x36bc6084e9782ce) (w 0xe1c1d04c11810e 0x36ce6d9884c9d33 0x356a73cce7910b5 0x8ec1b24e9b94f2)) (q (w 0x1d0c4bf873a9d3b 0x3a865c3870c9d3f 0x4c00780090f25 0xd9412281368027) (w 0x39364378e4c9d47 0x21fa752c69113cd 0x4cc6d74ea78736 0x25fc42e4ea98a46))) (q (q (w 0x215c0094eab8ffa 0x3ab625488008027 0x3abe6058e9f12fe 0x108439684a90e19) (w 0x27c2758c51f0a42 0xb3c5984eb389ca 0x3ade67c87c69d6b 0x3aee4828eb9997a)) (q (w 0x26fe3f889bf05f5 0x226275ec1330e19 0x3ac275fc7530952 0x3ab439d4ec18266) (w 0x3b0e099871e9d5b 0x3232762c4fd0ee5 0x3b1e291851f09d6 0x3b1c75f84eb1d61)))) (q (q (q (w 0x224c27e876e9d8f 0x3b1676288989d93 0x38ca765cd290e39 0x19cc1544e33822a) (w 0x3b3e452851e9d9b 0x1962768c3f917c9 0x3b4e42988511946 0x30ac1528a130f35)) (q (w 0x3b5e5da879a9dab 0x4da76cc79b122d 0xd9411c81f31c92 0x39be0af8e6e9db7) (w 0x3a8a76ec33513f1 0xb2c6558a970246 0x32f4183830919f2 0xce448280171cde))) (q (q (w 0x3b7e16882a4952f 0x356c1b283470ec5 0x1e3c42987f10476 0xe4431d8b3a9dc3) (w 0x151c62b8a0f091e 0x1e241c589d0941f 0x38cc09b8a0f0c4e 0x1e6c11d8365068e)) (q (w 0x3b84667844d0a8e 0x1c2c152824904c6 0x2e62313c5c70b92 0x138c26c8123021e) (w 0xf8c5168156941f 0x24a43cd8a0f06e6 0xbc5cc4a0f889a 0x1252516c2a9092a))))) (q (q (q (q (w 0x113459dc2a90aca 0x38ce0fe85d3109a 0x1362771c479091d 0x130c5818b7b0b3e) (w 0x123c5cc810f074a 0x348c2e68d0d092a 0x23422cfc44d1252 0x11f44e84ee39dc6)) (q (w 0x2132468c8d10716 0xa94131826b141e 0x3143138e330b9a 0x194c502462781b2) (w 0x319442586370a3e 0x194e42987f110a2 0x194c2268ee3199d 0x171c3858c810492))) (q (q (w 0xb5416582ad0b92 0x167e16a859e8ca7 0xe8c02c8a330985 0x343424a848f11f6) (w 0x17ec385826b14de 0x24a42cf88d10bee 0xb54329884d089a 0x189e06280d90c4e)) (q (w 0x1fc44258d551dbd 0x48409384dd089a 0x171c1b2831106a6 0xb440ac815b0482) (w 0x314313884d024f 0x11342e68a2c941f 0x13947674a3385a2 0x38ce59d85d29aab)))) (q (q (q (w 0x28cc22682d103fa 0x3143138127141e 0xd9411f8136824f 0x8fe0ac815b06a6) (w 0x189e421897f0fe1 0x291432184b10afd 0x4cc6ca4a0f85aa 0x15fc63084971bba)) (q (w 0xa945078c6b18ae 0x283e2e685c705aa 0x16940fb81f306c9 0xa940a58e4d038e) (w 0xd940f881289467 0x7d41b24c57868e 0x4da76fc239012a 0x3b7c2878ee598ae))) (q (q (w 0x22a41c283890f36 0xbc01384930986 0x45e08b8ce10552 0x1ebc5f484eb13b1) (w 0x26147674ce18026 0x143c6708c571dcf 0x28cc1f083cd18b6 0x17d405d81170296)) (q (w 0x348c2e382a504c6 0x45e2248451141e 0xd1c032836303f5 0x3aa20fdc14d1dce) (w 0xaac0178493092e 0x33ec2d0859503f6 0x7ee16585c717e6 0x286a1f0cd970251)))))))))) (q (q (q (q (w 0x71c1f0850f080a 0x1692032c34700ca 0x7ac03581f907ca 0x71c6aa83e0838f) (w 0x17d4726834700ca 0xb2c05d8ee703f6 0x3642288449022e 0x3143138a0f0b8e)) (q (w 0x19c7734065824e 0x10ac6ee8239012a 0xf0424b84c30716 0x2e5c24a848f074a) (w 0x3b8c2fb8cb91732 0x283c0328a2d0596 0x189c06c85c70b9a 0xfa2032c0c5024e))) (q (q (w 0xaa42048187000a 0x7dc5dc85db0a26 0x2914321834703ea 0xa9411d8c6b06ca) (w 0xb5449785c91daa 0xb54152406788a2 0x71e2ae82a8822f 0x174c08b8c6b0c86)) (q (w 0x28b2033c2d500ce 0x19c71982d50b92 0x302c5aa406785aa 0x45e7588ec713ca) (w 0x3e426741eb8266 0x26147118e2503eb 0xd1e746886283f7 0x10bc0fd80d903d5)))) (q (w 0x7f4062862700ce 0x3b9a0fdc12700ca 0x19403380d903d6 0x7f409380c50c4e) (w 0x2dec24743e18b92 0xf8438583e59456 0x7f4032806703f6 0x19606281270c4e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,139104932995265),(13,1425454),(15,76473745663672971553325268),(31,9335174031210683580598),(46,539802914745270831757384581259),(47,5435913577717680563729572114333706),(50,623995229164654229870688460825),(57,56630217678855),(73,8633913996085943459883),(82,1103480875222524053),(83,116560246309013),(92,9335146994218279608473),(94,68726658129946),(117,117660227911766),(118,117660697673873),(126,70730056041261911670931503),(135,102265051635847),(136,119857237680263),(137,119859250954395),(138,107214867234971),(139,1135043460170186896),(141,2535600812172468987102537921609757),(142,120410617782426),(147,623995230123916448551250812953),(158,80273610948643),(163,873790146729820294),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(169,14905419600110310195234),(170,873791246241448070),(171,873793445264703622),(178,107214464712872),(187,1089998668676251814),(188,10847144912192706764806),(195,1035923583082487942),(199,753741),(200,1139539913106481325),(208,833262149740863630),(210,1049444828667314345),(220,10994520702001000833034),(221,10994736874783114616842),(222,10994736881380184383498),(227,128108608290999),(231,1053944579064430763),(232,1053937981860438154),(233,837753101695549498),(242,1094498968359362743),(245,9298276025716922622104),(250,50583642456123),(263,58337570707452373950128295),(265,869298094524981415),(273,35737819226129),(278,8892294512816187367510),(281,14362730582),(287,76169447916704786996756632),(301,11289668611578937106450),(302,11289920813158069854226),(303,1139544862318100653),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(335,465521978879489530049099808910),(349,1094443435035164731),(355,2028399433919380983149711151349784),(356,614054529363309102598229131288),(358,133602945179801),(374,1116998273120706712),(384,1121515618656845980),(407,2515266397298923014271456770277404),(419,1135026965348057102),(446,14794739153262386675778),(464,65289816507440175504367752),(468,126457260597382),(476,6241755206),(477,1094495120404390089),(480,109412682498185),(482,58830046847035),(485,1049431081818857606),(488,20106906178301574456435955446829039630),(492,58829979664395),(493,12175328519691929477130),(498,9298276039463033037010),(499,128656552321162),(508,563016481593032760),(536,98410049232934),(541,68723839270965),(544,12470404365078758055954),(545,12470512451469814947858),(546,869297544769175725),(554,1089990970954121427),(555,981902380739747986),(556,1089988771796639890),(557,1089990970819895442),(558,1089990970954113170),(566,68725584314442),(576,133603213639863),(578,7301964594057559489180127000682568),(584,118211594469465),(597,2434136767347830231678982132613144),(599,9298280542513911234761),(605,136354006221005),(607,136354006220952),(608,819754099772031030),(612,13623754766),(649,138553297944732),(650,133605361385687),(653,8120926281),(654,1089954680828477532),(660,194620672491619),(661,117660630597718),(662,20771215905378286088261154794421739554),(663,103916131229862),(664,1269774),(665,16242229475),(666,16242262243),(677,14497275975),(691,963856641651556376),(695,1621353597059530792),(696,1621361843598065704),(703,1080992019110232232),(704,1117020816129196200),(708,37782879880570133077647386),(715,463901001343385614),(716,130307631440010),(718,15906463915),(719,41875611074656552438104820420984627352),(721,8670992143371883397274),(726,269902968788123804504984715298),(727,1639378441399271468),(734,626472924476876542457144828104),(736,1135039063399416012),(737,1080994218401956012),(738,1135037413930541228),(751,9335151512112900833489),(754,4612203982967640916019),(774,297140974714950986839901093940),(775,112434676561689027270869044),(776,9335016377732847435862),(779,1121529912375025817),(784,9150688575525389566132),(785,1117027414004367540),(786,1135041812513849524),(787,981902378993893423),(803,1121523865061097589),(807,269414857408880570761559150298432485500875462845014088),(809,343045006045280928545514444630195960463407),(814,9335174027911947329752),(815,8043483057952845250653),(817,138554573013080),(824,14351864145614343323654),(825,5111783787408652626005323712716967),(826,14499438098204019736582),(827,14647012050793696149510),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(835,3186967),(837,1825580289944514897476308764278790),(838,3350811),(839,14499591230488700059682),(840,963872585308356635),(841,14794739135668052885538),(842,14499591248083033849922),(843,1139544311153205436),(844,1139547611231617208),(845,3186983),(847,1139547609687875765),(848,9335110971468977643707),(849,3350823),(850,3186987),(851,2150183021712667094620374800023562),(854,247603725700719154157431570448),(855,3186995),(858,3350835),(859,1099011915244781735),(861,8892357580805304238225),(863,80273610948675),(864,2028448957264014187361744988487686),(865,14647165200672710262850),(866,3318099),(867,3318109),(868,14942313105852063088706),(869,15052993570294320398402),(870,118761684885575),(873,3187027),(875,80273610948709),(877,8892294512816187121750),(879,2515266406971510306941989988876316),(880,1035908187906162790),(882,1089951383434608754),(883,131951194357894),(884,2312442300960211771139970346336296),(894,702641815480746012),(899,1116972981198831736),(900,1053922586415644778),(901,15705358563),(904,1859759),(905,9187564044322335940742),(909,9334921798841869369497),(922,810742502202212376),(923,112434676557185976996888658),(939,136355885244595),(940,1139544861915447469),(955,5132066196407620016681475903127746),(956,116005389664343),(958,819735405792378934),(960,837749804301860922),(962,864771402066083904),(963,50033282596934),(964,136355885326525),(965,626472924218563573681246240962),(967,963869287847886934),(969,981864992377716826),(971,126455515504777),(973,1026919683100868776),(975,58829979664410),(977,58829979664443),(979,35738087784477),(981,58830046847058),(983,1135006073687965820),(984,15089828501748160110606),(985,837765194041475101),(986,68916852301775236653883546),(988,76473708738656327737770163),(991,14430027859),(993,995415378108162204),(994,544992186337779753),(995,1139516821147631786),(998,8275485592711739642850351350562826),(1027,1116999922856960055),(1044,828762940777127962),(1085,1135043461781430389),(1101,1094495120471548102),(1102,1026942225639678146),(1103,26391433527313),(1104,1117019161626460249),(1105,131951596871769),(1106,136355549216857),(1107,56523849670887885788373074),(1108,1117012018828288152),(1109,8412692696941886718105),(1110,2028448957264014187371642338213922),(1111,8486326530506415726726),(1112,12282380345),(1113,1094495670428688586),(1114,1026940026280878283),(1115,1053928634199130136),(1116,6107389966),(1117,463901001410535466),(1118,1094478076094898346),(1119,131956026343517),(1120,1080949676838461499),(1121,1080956830509482038),(1122,481917598943272974),(1123,8120885328),(1124,8965991420966902775942),(1125,282280554095039643588122443794),(1126,544971292731129894),(1127,562985691509096496),(1128,76171477324292764208873657),(1129,563016481123033141),(1130,14430118089),(1131,7933005284633293947047),(1132,127008090284199),(1133,837771247731761298),(1134,139104596893867),(1135,68723839295544),(1136,1121523864993988761),(1137,1139547611231568050),(1138,2454431560583041301546289728946210),(1139,963850593868234838),(1140,1134987379708313724),(1141,14765744323),(1142,517972787932577842),(1143,16980418780),(1144,9150548936445525671993),(1145,127005875388591),(1146,9335079443522806939842),(1147,1117010367546597430),(1148,1121530462063755417),(1149,968374534997622918),(1150,136901480038553),(1151,7121285487298574753916),(1152,14315123807345938333762),(1153,2170465435547780508135207559380998),(1154,16980418748),(1155,869297544769192109),(1156,133606032556210),(1157,16309330098),(1158,1139516821147631770),(1159,846779546229497995),(1160,120411020517523),(1161,1103501219409182857),(1162,1761475),(1163,1139547611231699122),(1164,103366642786331),(1165,1139547611231748312),(1166,1121524414682021974),(1167,8929260079443331440723),(1168,1134992872366907451),(1169,68723839205405),(1170,8929061886975671803965),(1171,20771621605574722358532351492748804162),(1172,16309330130),(1173,1035930179346415643),(1174,869297544702107818),(1175,16711983288),(1176,102816686727315),(1177,76473192009122789901680778),(1178,481918149437284378),(1179,4612167936026263920666),(1180,1116994424628682904),(1181,35737886384145),(1182,8486484158686758821927),(1183,1135037413930401964),(1184,102816753819802),(1185,8633918497494601515146),(1186,8633923006042299809964),(1187,2028404384168011861222355525255174),(1188,247615514018863101733507317766),(1189,544998782736703544),(1190,481917598876090382),(1191,9150639008432972570679),(1192,626472924476817976968210743453),(1193,563016481592983602),(1194,12684107832),(1195,1116998270905163831),(1196,9150639005139001606187),(1197,563016481593065532),(1198,463924642386993199),(1199,68727262248989),(1200,66524816007216),(1201,76472675644390716010750050),(1202,9335043359741414219832),(1203,1139544862318485724),(1204,76472970792326687528386754),(1205,986406529451647123),(1206,1117027414004408500),(1207,1139531664621740211),(1208,463901001410535438),(1209,1139514067938639928),(1210,990912328639144083),(1211,76473708765686722736128212),(1212,517946946456313882),(1213,486447589735489583),(1214,76473745654669618575777965),(1215,6107389999),(1216,481917598943272977),(1217,783682963769843762),(1218,138553096110173),(1219,14698438810),(1220,133605160050835),(1221,1139544860908855483),(1222,1080943079768596527),(1223,4421788142752551492939548494741510),(1224,1094495120404078731),(1225,118211594215559),(1226,1026942225505468620),(1227,118761685573767),(1228,14430126281),(1229,1139544311555596466),(1230,1035943925054292115),(1231,8523422703179806687386),(1232,12281339943),(1233,8929070911221921120426),(1234,8634112159971199967296),(1235,9187573047676185796786),(1236,75264635363109006095352008),(1237,1035928531555958918),(1238,16616688732438838669006218255830958086),(1239,981878737481195666),(1240,9298280542513307254996),(1241,601675432936124829964601581606),(1242,133603213631654),(1243,1094477526070542490),(1244,869297544030929050),(1245,1085497268139327537),(1246,139104060383445),(1247,65894353213216136079310898),(1248,1121530462131003561),(1249,1139539913039519898),(1250,8412683683694915035271),(1251,133605831188693),(1252,1094498968963555482),(1253,136905573990569),(1254,819750799357165583),(1255,8154384215269987958920),(1256,1053963273782313164),(1257,68723839270941),(1258,65893393987040003142942866),(1259,34760565358550211042435099),(1260,50583642390587),(1261,1053958323832209555),(1262,58830046847005),(1263,58830449500202),(1264,134702725243050),(1265,213009),(1266,1135026962529230864),(1267,385050),(1268,1099011914909311159),(1269,6107627549),(1270,8966176068551893532811),(1271,712777),(1272,8120926233),(1273,1810520),(1274,1035925232752582790),(1275,8389328925),(1276,8966176069101918019757),(1277,100616656593031),(1278,8389353560),(1279,8389353552),(1280,1974318),(1281,1121530462130856089),(1282,481918149437308975),(1283,1139516821147566234),(1284,1777756),(1285,481935191867539503),(1286,1139540462862344349),(1288,869295345343209638),(1289,1121529913046130869),(1290,73450582312183786861117594),(1291,1121530463808970968),(1292,136902151168166),(1294,1139547611231781084),(1295,601707171482019217629267410998),(1296,1810649),(1297,1080992019110232231),(1298,5111783787408652626005323712725159),(1299,851282596369686674),(1300,9335142501614171562171),(1301,9298276039463033012434),(1302,1035946125889568951),(1303,108807751447820059793752134),(1304,5369315345),(1306,986403780672577675),(1307,1810512),(1308,869297544366366874),(1309,116005658124347),(1310,562985691509047338),(1311,118761684860942),(1312,35737819283481),(1313,102158438020457321854566470),(1314,1121530462130938039),(1315,12349530151),(1316,517946946456313885),(1317,35738087735325),(1318,56630755123282),(1319,8966135553199758000274),(1320,9335151511563212128460),(1321,1842020080779804682),(1322,123617277192009961460531234),(1323,68726658129949),(1324,626472924366146514227314466984),(1325,123616539322239865447612450),(1326,11878801468),(1327,14362787992),(1328,73448811145479500027363354),(1329,626469297367214153663883133102),(1330,626468390156340608628134658222),(1331,12281389107),(1332,1139540462862344379),(1333,1139531665762771132),(1334,133605092802707),(1335,127008023134343),(1336,284756435575738605669514952710),(1337,15089796978751939297298),(1338,37783212025555049519997010),(1339,101167352111273),(1340,12349530163),(1341,134697892724818),(1342,6107144206),(1343,2535588434585796994196948690468930),(1344,259998239548003133278107533346),(1345,76473524199153047258488986),(1346,1269777),(1347,56630687957006),(1348,14757656497436332810258),(1349,120410079993883),(1350,481939041164943371),(1351,14497275987),(1352,9187451394952519974969),(1353,68723839295536),(1354,68725584314397),(1355,5132048865547788658579312725000344),(1356,9335169527061367455956),(1357,118211594018951),(1358,14462706768234112671750),(1359,110016824859400576166346795),(1360,282280555275775397087943393298),(1361,262474421489161485400729468962),(1362,2454458794962264474872131665592386),(1363,7158165463545855164550),(1364,626472924476817990714052501698),(1365,9335079443521531822237),(1366,307042076661049923723839471650),(1367,1094495670428213395),(1368,9335169527061367455961),(1369,9003105606931707560027),(1370,522480785875066962),(1371,1089990971155439762),(1372,134704671678677),(1373,7969898764532966391953),(1374,127008090284167),(1375,5839077383),(1376,6107512851),(1377,14942313105852398665794),(1378,112434676561689027271131220),(1379,1139544311555875029),(1380,9335169527061703000269),(1381,986391685037965469),(1382,5436432410),(1383,1085497268138287153),(1384,168229171830835),(1385,8389263437),(1386,1121530463137489065),(1387,102158511920029105136517204),(1388,58830449516621),(1389,59927746281517),(1390,134706416558269),(1391,1089975025887764626),(1392,8929066404872709161106),(1393,1139544311555645621),(1394,846779546028187787),(1395,1058449279075721355),(1396,8929215044004330766538),(1397,20106601895104614333310016027321712669),(1398,563016480049340476),(1399,1058452027854921882),(1400,116010490167411),(1401,1751936542622105610),(1402,120960977158219),(1403,626472622208523650349258932396),(1404,8634067138824306376842),(1405,73148646153823890047664332),(1406,1094477526137757862),(1407,8389263389),(1408,12415672380),(1409,8412710713539151020189),(1410,6493907013966452818012),(1411,118761685852295),(1412,1121502422705299632),(1413,517963990832963654),(1414,1139544862318362829),(1415,1089973376687325330),(1416,136904701567177),(1417,1139544311555612853),(1418,9187505488733838868674),(1419,73449401725068866288173190),(1420,9187505488733100589209),(1421,29922832695026112912244742),(1422,32989308600349),(1423,76171514204260216671240372),(1424,16617053857906804222975521130776256530),(1425,1121523865061171353),(1426,1049465720126505143),(1427,8597223188624259350711),(1428,19441987887311658655405553198144315410),(1429,1139547610493149365),(1430,1139539913106366621),(1431,1121523865061089449),(1432,1139547609419415733),(1433,626472924513747514806054297794),(1434,116004651491402),(1435,517970588104065111),(1436,8892393620597372199057),(1437,1040449725516939447),(1438,139104597278893),(1439,6174728217),(1440,1139544311153000629),(1441,1121523865061171369),(1442,1139544858761240749),(1443,8412701700842472407194),(1444,9298280542513306992820),(1445,1094478076094898330),(1446,76171514204269013099806900),(1447,414381199000559645),(1448,846779546028163211),(1449,35738087718941),(1450,720913),(1451,1116992773347090489),(1452,1058448728716075162),(1453,6715317473099744206902),(1454,282280554095039643588122443803),(1455,66524816048153),(1456,15089733922307694616582),(1457,68727597441077),(1458,68725651284021),(1459,117269494144196338226946082),(1460,14942272563556993163270),(1461,1639378441399312428),(1462,35738154868761),(1463,35738087759897),(1464,122105197422654854925770786),(1465,102816485294234),(1466,1099011912359174291),(1467,100065222467638),(1468,986391685037899933),(1469,133605831155925),(1470,981904030141407378),(1471,117660227665978),(1472,1121529913046163637),(1473,103366643761299),(1474,76472970792326687394119834),(1475,828762939971723281),(1476,522480785270726711),(1477,130299309342762),(1478,1103514961828012178),(1479,119857236893723),(1480,35738154885145),(1481,8966135548799832473746),(1482,563013732276863021),(1483,126458267320463),(1484,126458267320454),(1485,1035948325248065670),(1486,1094498968963571890),(1487,1094498968963571893),(1488,16616688737389691836617105506075492358),(1489,73450582456316567458594962),(1490,8929066404873044705419),(1491,127005942538415),(1492,481917598943272998),(1493,73147133372170714242826386),(1494,69823878766432928203858114),(1495,73148498426729119146459270),(1496,2089335797133173826439968242941962),(1497,9335151499467107565724),(1498,15369437304),(1499,517946396499173414),(1501,1085473625619234989),(1502,15638126793),(1503,73148498426729119146459279),(1504,74962330022141614280081554),(1505,1139547611231699154),(1506,599229175598864247485581377675),(1507,626471413208890021335142990008),(1508,1089992620221554834),(1509,2535548808413768866215935795871778),(1510,1139531665762648237),(1511,8634058074443668545626),(1512,522480785875066930),(1513,9335174031210079281335),(1514,1135026965750415424),(1515,138554572505176),(1516,131953878859803),(1517,1425434),(1518,1425563),(1519,56630687907854),(1520,1080990360245190670),(1521,163425616307353245215308726278),(1522,1089970077414260850),(1523,564559297937638673671957897362),(1524,837768498281513018),(1525,133055739748507),(1526,9335169527061300076717),(1527,9335169527061367193780),(1528,864790096045736000),(1530,753681),(1531,8388845585),(1532,1035945574924869696),(1533,9335151511563211866284),(1534,76473487157030168680571050),(1535,995415378779332754),(1536,9335151508261589835914),(1537,9335106460720444039306),(1538,76473708662090184122540187),(1539,1099011912761753775),(1540,1116978479696125980),(1541,1117012564556595289),(1542,1117020816129319080),(1543,9187573047676051800249),(1544,8855419042364403089455),(1545,118211594281094),(1546,139104597016669),(1547,58829979648070),(1548,58829979648014),(1549,1094501167717834886),(1550,1053962723422060682),(1551,100617260753031),(1552,136349106503761),(1553,5111736709112615321188628100038700),(1554,9298248963432396005392),(1555,1139544860707692732),(1556,1139544862318100657),(1557,1974499),(1558,1139547611231781052),(1559,8486321992267675230262),(1560,995413179554291858),(1561,76473265980763713637466300),(1562,9187577558973266985127),(1563,66528238821432),(1564,108807751447820059793875016),(1565,1139531114798727325),(1566,1139516821147680944),(1567,914332989407846546),(1568,74962293209714411527602344),(1569,1139547610761617589),(1570,9335137974922652352681),(1571,1139544862318485692),(1572,486447590205251631),(1573,9187577554575019221164),(1574,58830046847002),(1575,139104597016664),(1576,5906276435),(1577,990912328639144093),(1578,599232500292505206097327055048),(1580,139104060145757),(1582,9187347846252058771629),(1583,517972787932479526),(1584,1121523865061171383),(1585,125906430140503),(1586,136353804386393),(1587,1135035757280059467),(1588,1089987120784113843),(1589,134704335896755),(1590,1049465171041706152),(1591,824239005419749462),(1592,1089954680358510679),(1593,1139516820946280621),(1594,626471413208890030131974209708),(1595,1080994218401956011),(1596,1044952773643403353),(1597,1135022565288525917),(1598,34760307072599183811952669),(1599,56630687686673),(1600,9298276039463032750258),(1601,8929061901823173083271),(1602,563013731270271005),(1603,517972787999858726),(1604,74960522106096258035064984),(1605,1139516820879220912),(1606,138548129792081),(1607,85771571306524),(1608,869298094457921712),(1609,57181517570086),(1610,103916198355125),(1611,599232499111751435999570624679),(1612,1135033558256771143),(1613,1035946675981058182),(1614,1121523862913605813),(1615,626471412470831097305934168220),(1616,1116991675178483832),(1617,9298249001915302977622),(1618,1049431082355728518),(1619,121506437988496),(1620,9187564022332975931565),(1621,70729281732942006387622062),(1622,76171477315281164759933111),(1623,1139543211641249949),(1624,5111781311830583937523975525310631),(1625,522480785270988887),(1626,76473708765689468830515373),(1627,76171477310752275358351477),(1628,124806650757288),(1629,103366643826731),(1630,8412557571359201657000),(1631,564559297457987292910505246854),(1632,869297544769167533),(1633,1135041812513841332),(1634,1135040163111444597),(1635,463924643527843887),(1636,9150404784419448447030),(1637,1121502422705234089),(1638,1094498966211616915),(1639,1099011914909573335),(1640,15089733908563463725062),(1641,15089733908563195215882),(1642,990912328102273181),(1643,68915671624569631903293594),(1644,68915893003520062491336849),(1645,76473708765672976156090523),(1646,8154424767462272884882),(1647,5132063722038993922395282962063532),(1649,626472622208523650349258932401),(1650,120410617364555),(1651,8523422685585540047020),(1652,623997044361371742119478616244),(1653,5111783787408689352836095596200105),(1654,8120926295),(1655,76171514204268461733347497),(1656,1121521114201645228),(1657,1139513522210095258),(1658,1053941280395296874),(1659,846779546028318867),(1660,1026919682631098536),(1661,623995229164649726271867469996),(1662,1139544861982597307),(1663,119857236893710),(1664,1035911480870297639),(1665,1035926881885814886),(1666,1139547611231748280),(1667,130305751867434),(1668,9150620988537844391975),(1669,50031738871825),(1670,1094500068475199642),(1671,4966629423),(1672,56630687907887),(1673,136123914136696357036982884273683326713862),(1674,1121502422369714342),(1675,1121523315305357481),(1676,14942159963120948363279),(1677,2028404386283927211470834052063238),(1678,16711983320),(1679,1080969473349263407),(1680,70730646769417284110114830),(1681,138555110088899),(1682,8965986917367544127627),(1683,1099011913835569335),(1684,3154329617),(1685,14942425704639981224002),(1686,15053106169082238533698),(1687,991305),(1688,127005942538375),(1689,828762939904573454),(1690,14351864159359312551942),(1691,7896048723000072126550),(1692,282280555275775397087943393307),(1693,68727262109756),(1694,1094495670428459155),(1695,30225580753350973872005154),(1696,133603012305043),(1697,963876432860856348),(1698,963849490866233359),(1699,2535600812171546618370355108315170),(1700,12470512453119216607250),(1701,7121289990344083464239),(1702,270248417060904986),(1703,139102986346675),(1704,468430992672694347),(1705,1135024764311699542),(1706,136355549782168),(1707,9150548914451199721528),(1708,15772336214),(1709,68723436568605),(1710,626471110018015262564363714617),(1711,544999330344738857),(1712,50033282474013),(1713,112434676557185976996626482),(1714,66524816048183),(1715,1139547611231649980),(1716,76473561128674390548431036),(1717,168797834445712715574075383027014320848930),(1718,15053083652733704405030),(1719,101713214709819),(1720,9150404801458388541468),(1721,265738769448411174),(1722,2515288684753397086542147658792966),(1723,13282196221657587449894),(1724,1135043460169924701),(1725,136904768421980),(1726,25841342136347),(1727,13429788190844796633130),(1728,544965794837422121),(1729,481917599077490726),(1730,76473745650166568704188588),(1731,950361788171845811),(1732,409872647812407307),(1733,1121523314298642585),(1734,14362001454),(1735,2434144198313054525625848377425954),(1736,569517706854719654259493904532),(1737,544971292731105297),(1738,138553096110168),(1739,1269807),(1740,30226392509172155995627534),(1741,213003),(1742,101713214709789),(1743,9187527987488173162550),(1744,819750799357435930),(1745,517964540790104090),(1746,7969822195092963885201),(1747,1026937276696379469),(1748,15052993571944124743746),(1749,35738154819601),(1750,1135043456009371735),(1751,16107307089),(1752,5839126542),(1753,136355549724761),(1754,136355548725335),(1755,1425423),(1756,121508585685149),(1757,9187577548526832779416),(1758,3221610538),(1759,11878653994),(1760,1139547609419391129),(1761,50583642497083),(1762,68916815309192502525001883),(1763,16107618391),(1764,131951059394575),(1765,1139543211641512124),(1766,626470506071704371203474423965),(1767,8929206034052403609647),(1768,8892357563211104788625),(1769,76473302495884611707854864),(1770,9150675017439722037295),(1771,8929278059757248929839),(1772,66526561099805),(1773,15369650290),(1774,16107307096),(1775,1139543211641364653),(1776,9150404794861318799407),(1777,6107291677),(1778,131956026343471),(1779,134702188167317),(1780,14563647517),(1781,7895909093814806519864),(1782,1135039057962213437),(1783,981870491076804751),(1784,131956026343451),(1785,9297978736459637071920),(1786,7181393949),(1787,1090003065850003503),(1788,15052993575241854238749),(1789,128657490935875),(1790,3154403342),(1791,1012665177679282903948303024157),(1792,12685090881),(1793,4612231017210392879133),(1794,3959660558),(1795,3959808029),(1796,481917599077490714),(1797,131953878859790),(1798,127005942538409),(1799,836881924263586380632608612425),(1800,562999985562935343),(1801,837755300987207738),(1802,2250768515762013560846),(1803,20106885885987543464076385001731801103),(1804,8121000024),(1805,164713282643592123120496317047152742703138),(1806,12282282041),(1807,12281389095),(1808,824194469158313998),(1809,981886983817609263),(1810,981886983817871407),(1811,119861130215514),(1812,16617195854582279560451134473835200518),(1813,6107537434),(1814,8412557571909225906344),(1815,626466575550026989830371754123),(1816,2535548816574497813508442351271970),(1818,8707655931444491026493),(1819,837769592356388891),(1820,14462634693044667039750),(1821,2028404388097426657390965765193738),(1822,133603012305077),(1823,468430991934283823),(1824,56631426211878),(1825,122406174399872410482499590),(1826,64684505060910222651138134),(1827,8412526040113757782044),(1828,1139540462795194525),(1829,1783493629475127340),(1830,131953476337832),(1831,72538648572195291275821096),(1832,15052993575243129356354),(1833,1135035763588415581),(1834,9003105606937009922230),(1835,950362888019001491),(1836,76472970657206052846985384),(1837,156546505898354161178027518096747805097990),(1838,601696894284350849942334996527),(1839,864776896603971648),(1840,76473265935729366899589276),(1841,1026919682966642856),(1842,481941788937347119),(1843,837755299779272762),(1844,1080970023709368367),(1845,4243233079294842822703),(1846,42041866003513378390705030607846908076),(1847,9335169527061702779053),(1848,1035934027435786268),(1849,1053948425945301020),(1850,119856431857754),(1851,9334921798841265389721),(1852,8634058113479082852399),(1853,1053944577855930415),(1854,8486340022607760801839),(1855,1139535513248047272),(1856,76473745618639724662497469),(1857,9335169500120178032760),(1858,9335151511563211907253),(1859,1139540461050355792),(1860,1094498966950027442),(1861,1080992565912002603),(1863,963872586516086813),(1864,963872586516889658),(1865,64079857665638975358959705),(1866,3221610534),(1867,11207573551),(1868,65289410679070553894232200),(1869,828762945139204125),(1870,1085473625686343853),(1871,981886983549083672),(1872,55617339895230231151501336),(1873,8892199941622528704664),(1874,963872585308356655),(1875,131956831084615),(1877,131956026589231),(1878,1116994972370542650),(1879,9150566947543487029295),(1880,136349643571292),(1881,14832050201),(1882,1139547609419407541),(1883,626466575771405937512113602728),(1884,626466575771405939161515262120),(1885,626455997486016870419141066920),(1886,869281049946030096),(1887,1135043455740772441),(1888,1116998820997300316),(1889,981890832175677456),(1890,1135043456009175133),(1892,138554572505181),(1893,963849490866233370),(1894,5111783787408652626005323712749747),(1895,136355549216860),(1896,599217387022443346185119531064),(1897,76171477310770961686642748),(1899,6789212565475876470904),(1900,626472924476817994559859818664),(1901,76472638633827674608738456),(1902,8966176071850697089197),(1903,62871263891930617895567496),(1904,41875570457836004396998813919606390834),(1906,544751954745544753346541420688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a033c2d11c19 0x28b40cf81fb98d6 0x19c16882a50552 0x8fe099823e80cf) (w 0x19403382d1022e 0x49c06280d90c4e 0x200c07c886280cb 0x49e1c584c280cf)) (q (w 0xf860ad8cb11421 0x3b7424082cb19f5 0x158c38543e984d2 0xa944da82d5195a) (w 0x19603283e904d2 0x176e3d78ed11941 0x33a22fac0d91149 0x1caa507c2d5193a))) (q (q (w 0x86474a4a1b8842 0x9cc1428b091467 0x59c0fe8713000e 0x1c4c2ae86728e27) (w 0x24bc15282a9141e 0x36408b4a0f85aa 0x324410c820a822f 0xaa40b382a5050a)) (q (w 0x2ac60e4bb9810e 0x9cc770800d089e 0x31450781171772 0x1942e382a50492) (w 0x2bc59d8186822f 0xa141398ee1000e 0x92408b824506ca 0x1940fe82a50552)))) (q (q (q (w 0xfe44274117818a 0x2ee6429885118ca 0x1c05785c91731 0x176a5f9cb0f0556) (w 0x1cb22edcca10952 0x137c1fc80e113c6 0x148c2728c8d1436 0xf9c0fc80951d62)) (q (w 0x130c45483850bc2 0x124c24b846f08b6 0xbc01589930476 0x176c0028007004e) (w 0x2fcc2e48187181a 0xab416585c71772 0x19450781fd022e 0x2ee2013c0d9018a))) (q (q (w 0x2bc15685cd1732 0x2c3c15482ab000e 0x3640628065141e 0x1e6c2158ede8057) (w 0x235c261838f0716 0x23424a848f0782 0xa94139800d015e 0x224c1fc888e811b)) (q (w 0xa145198364822f 0x3b12454c2cb054a 0x4cc46bc51f022e 0xa94519c2ad1bba) (w 0x124c24b88a904e6 0x61c003802f109a 0x7f401581670b9a 0x9c0628065141e))))) (q (q (q (q (w 0xaac057899e8057 0x17d46ee4c57961e 0x17d60328a0f004e 0x59c0c288a90119) (w 0x9c0fe884d0552 0x3640628065141e 0xaac0558c569153 0x12a47624c57961e)) (q (w 0xab40998ecf11ae 0x19406c8a0f1152 0x350a454c5f5004e 0x6cc4464c5b89fa) (w 0x3a2c1034c8d9006 0x9cc14283650432 0xaa40b38187000e 0x222a658c1fd054a))) (q (q (w 0x12a460480e7126e 0x4cc46b8ead1d7e 0x22a42fa8cb1055a 0x36450780270056) (w 0x107c480402780ca 0x1e8443684f50ce2 0xae1f988931066 0x17d6587818518dd)) (q (w 0x1ec10680450259 0x2c3c0178bae9153 0x2d5438e48d7933a 0x7f45d7899d145a) (w 0x36411f8e0d018a 0x9c16882a902fa 0x2674247423f80ca 0x5f40cf8c79175e)))) (q (q (q (w 0xb4470681fd0552 0x364013823f092e 0x32a4716402780ca 0x124a11fc2d5125e) (w 0xe241c7802f0986 0x98465e878f030e 0x8fc1528bbb0552 0x7b46cb830a941f)) (q (w 0xcd4291841b0bc2 0x2ee42ed8c0d0476 0x36450782ad0596 0x9c2e4823f018a) (w 0x32aa2edc06503fa 0x336462e4a0f84c2 0x15746744bb9997a 0x31e62e682d5141e))) (q (q (w 0x7f46ee8bb91a2a 0xaa25dcc2d5125e 0x33642224c7998f2 0x37744378ca9997a) (w 0x2ee4519ca33054a 0x2ee62ed8065004e 0xa9208bc1171121 0x28cc16a892f1d9a)) (q (w 0x176c5dc802700ca 0xe1c1e38b1e8bb7 0xa941308ce90afe 0x56c67543c785aa) (w 0xf7c49f4a3385a2 0x67c13381550bc2 0xaa415284df02fa 0x23ac09685c701c2)))))) (q (q (q (q (q (w 0x106c2728985010e 0xcdc0ac85230a3e 0x556168824106ca 0x147c05f80c10055) (w 0x99c637803d0a46 0xb4415482a502fa 0x31401385db02aa 0xfb402386c08057)) (q (w 0x124c1c98419082e 0x21c05f80c1025a 0x319425384a3092e 0x21d43d4883b01b2) (w 0x9c11f817d8952 0xb5463c45db8056 0x9c032889103fa 0x2c7e2ed802b0952))) (q (q (w 0x176c58f83c702f9 0x9e015802700ca 0xac0328a3302f9 0x123c42645db804e) (w 0x19143128473092e 0x5f4168815b092e 0x19401580270bb6 0xd2474e4027818a)) (q (w 0x178446a8c328057 0x3034032c5bb0476 0x21dc428883d1942 0x25320bec0171d06) (w 0x33d40b385db810e 0x189601582a917d2 0x1e3c6ab85ff04bd 0x26aa308c0170c22)))) (q (q (q (w 0x19246ac79b0012 0x30ac58988d50692 0x172400b8c0d122a 0x199c1a5851080cb) (w 0xe342a288ef199e 0x184456380650a8e 0x7f40be8625055a 0x30ac58985c90b8e)) (q (w 0x3f607e87f080cb 0x388c7128a0b1cf5 0x92407e8a2d089a 0x113451640fd854a) (w 0xc441a580fc8c23 0x194168824106ca 0x442032c5c90b8e 0x29a4312c12309ae))) (q (q (w 0x15c0a481d10b76 0x1f1c1848375133a 0x194134833903ca 0x171c0fe85c91856) (w 0x5940048cbe80cb 0xd144b74165801e 0x26fa58fc27312df 0xc441a584dd145a)) (q (w 0x2ac0c3824106ca 0x25bc1398007133a 0x25be15282a90492 0x5c73788ef11a9) (w 0x13944b782cb05a2 0x1940fe85c90a3e 0x25be06c80c5004e 0x26fe54b82d11889))))) (q (q (q (q (w 0x3640fe806512de 0x3022032c027018a 0xd94188834b163a 0x3ab40158ca10482) (w 0x2c4c2e381fd12b2 0x5f24b7c0171856 0x30ac589896f05a2 0x1b3439b417d8b92)) (q (w 0xdf43778701145e 0x164c2c783f10d2a 0x22542e488a10a4e 0x19340fe895902fa) (w 0x21d441d8c65092e 0x5f600b85c71116 0x26fc1348d970611 0x129c254817d0672))) (q (q (w 0x3640fe80650946 0x3412032c027018a 0xd243cd417d838e 0x130c1c28389178e) (w 0x124c59d8ac718d6 0x5fc2b28563109a 0x5f415282a904c6 0x2b1c26145638b9a)) (q (w 0x123c24a83bd0ac2 0x37740998de48e6f 0x213416a8737089a 0x19406280d90ac6) (w 0x2d145fd4563804e 0x1846308884c92df 0x21723acc3490eb1 0xd2c5ec88bf099e)))) (q (q (q (w 0x1d64726819906ca 0x189c516842f18d6 0x3140fe85d30c22 0xaa42b1802700ca) (w 0x130a308c2a504c6 0x189e2478495077a 0xef408788f51659 0x123c24a8d0d11aa)) (q (w 0x245422689291732 0x16dc0998e60952f 0xe141c488d50692 0xbc6ee84930986) (w 0x174c54b82ab1356 0x31ac3ac4b2d83fa 0x3642248b2d1c9a 0x7f42e982d10596))) (q (q (w 0x184416a884d004e 0x2cb606280650ac6 0xef42db89bd0985 0x24a4247849511aa) (w 0x7f42e9884d165a 0x9c03280c501b2 0xb4416a82cb0ac6 0x236415443bd8c22)) (q (w 0x5f624b817d18ca 0x11241d18da71201 0x30439b84930ce2 0x26240ab803d017e) (w 0x1ea443a8ca1157a 0x319443b883d1076 0x5f416582d505a2 0x129c251849701b2))))))) (q (q (q (q (q (q (w 0x113475741578952 0x125c34c8c65145a 0x319454b8eae82fb 0x5f416582d505a2) (w 0xef40ab81fd0ba6 0x55e032802701b2 0x7ea0bec1c718c1 0x3144268b3b0aba)) (q (w 0x71e15482a500ca 0xd142e184710cdd 0x9cc5e0845b02be 0x31d20fdc0af18d6) (w 0x3b921dec15f068a 0x9cc3cd808d0156 0x11e423d8477077a 0x123c313838f0716))) (q (q (w 0x6141528e0d0b9a 0x25bc648408d8552 0x2bc6358273068a 0x7f415281c7011a) (w 0x1734426815701b2 0x2360628065004e 0xe240078349189d 0x17d431188d90986)) (q (w 0x71e2278447161e 0x189c2b2838f18ad 0x313a0e3c1c7092a 0x7ec15588d912da) (w 0x309a0fdc3490b9a 0x7ec247862712da 0xb440e38e4d0692 0x213404682cb05aa)))) (q (q (q (w 0x55c03280c501b2 0x125c0be408d804e 0x3a0c6a5888a82fb 0x364706817d1d5a) (w 0x22920bec4a90b9a 0x23406c817d05aa 0x2c7a046c065004e 0xa94516899d13e6)) (q (w 0x18843ac417d83fa 0x39342e983490b6e 0x5f416582d505a2 0x9ca0e3c1fd109a) (w 0x67c0c382a5000e 0x3184322861f0552 0x71c24b88a505aa 0x9c06280d903fa))) (q (q (w 0x236046815700ca 0x55e4b68ab90c45 0x15c2cc89f314d1 0xce445e82690612) (w 0x33e41688480833f 0x174c76e85a11626 0x71e19c88bd120a 0x31944c48abd0e0d)) (q (w 0x67c61684970952 0x3640fe81c70b32 0x22f4134830900ae 0x18940a4419f8672) (w 0x1940cf41c794d2 0x116a0cfc027011a 0xa9459d8edb04ce 0x25bc30e884d19ce))))) (q (q (q (q (w 0xce448282d51612 0x265433441fb8b9a 0x281c66d884d02ae 0x2fbc2df81ed060e) (w 0xce448281fb15ee 0x55e0fe85cd141e 0x7ee1528cd91bb9 0xce448282d51612)) (q (w 0x24140fd8c3c877b 0xb4475c41fb8672 0x174c5f681fb0596 0xef419c890503fa) (w 0x48c57741fb82ae 0x336465e81370322 0x2c2463081a3054a 0x64619c890505aa))) (q (q (w 0xa9415481991979 0xef619c8905187a 0xef416582d111a9 0x125c2e9819117da) (w 0x3640fe815703f6 0xce44828065018a 0x9e0cf8027011a 0x71a032ca33047d)) (q (w 0x79418481ed015a 0xce41348d25117a 0x2f6449b876e811b 0x224c3fe88870262) (w 0x9c2e4874c82af 0x6442e481568323 0x4d439341578b9a 0x71e0f98246833f)))) (q (q (q (w 0x224c3fe8d5b0edd 0x7ee152824903e7 0x1fca11fc6911d95 0x1d7223dc75d01d2) (w 0x13f4387876d1302 0x39c69445638a3e 0x200c3ba872f0acb 0x34ca2b1c2190ac6)) (q (w 0x171c3a6459980ea 0x289415445b7804e 0x2eba308c92f0beb 0x123c154802f015e) (w 0x16da310c2a50926 0x7ee2e381fb0262 0xd94312c1990551 0x189e0ad815906a6))) (q (q (w 0xe82337c02f030d 0x123c1548449033a 0x1cb42b287728d23 0x8fc24e85659002) (w 0x1cde74d8730847f 0x23561528c970551 0x6cc39b85991d79 0x9c39d87530e96)) (q (w 0x2814393459983f6 0x4c42cc47378e2e 0x22146ad876a92df 0x31ac32249818ff2) (w 0x262615284b5145a 0x1cda4decee11099 0x8ec584831118fe 0x3b5c4c489bd1cd2)))))) (q (q (q (q (q (w 0x98c2cc81fb0c52 0x25bc15282491302 0x356c3b4498182ae 0x9243cd8be90f5e) (w 0xc446d680fc9313 0x98c4c4823b06ca 0x7ec4b782a51302 0xa9412481f302ae)) (q (w 0x4d44b7862712de 0x33145e841f38b32 0xaa2131c88f110e 0x190c64882470e26) (w 0x2354144815f050a 0x55c0fe8627054a 0x8fa389c96f03e6 0x32442b184970c42))) (q (q (w 0x189c15288d5050a 0x55c0fd81fd0e26 0x166409a896f03e6 0x12d459388e082af) (w 0x10846d8865283e7 0x1c3403a8d0b0e86 0x55c169873b0266 0x55c169874d004e)) (q (w 0x59c5f941fb804e 0x1d2c6ab81b3041a 0x4cc38680750b6e 0x1d3c300873b055a) (w 0xb4c3a8875303f6 0x1d340ab82d5004e 0x7ee013815705a6 0x2984632859f0e85)))) (q (q (q (w 0x1d2c4ad874f0a3e 0x356c0738249126e 0x7ec39884fd0646 0xb5439d87530ea2) (w 0x55e013815705a6 0x1cd474f85bb1c91 0x82410c836505a2 0x1d2c58981b3010e)) (q (w 0x1cec1a585c71856 0x86444f870c83f7 0x8fe1a583650266 0xb2c1688e6f0e69) (w 0x171c3a581b3047e 0x5c013873b03f6 0x9c098874d02ae 0x7ec703873083f7))) (q (q (w 0x1d8a11fc0270e76 0x148c6d884970d22 0x39c3b48c8f1c8e 0x1ecc07e4563825a) (w 0x9041b283110eba 0x21c0fe856317d2 0x7ec09a85c70b92 0xb4c6158b130056)) (q (w 0x393207ec157047e 0x31ac2268bb30692 0xaa459d817f0892 0x112616982a5059a) (w 0x39ec12481671b05 0x3a442b1c2a50552 0x7ec0fe85cd0892 0x3f40ab823f05a6))))) (q (q (q (q (w 0x16667348ea48893 0x3f42cfc23f03f6 0x113409a8c108b6f 0x7ec2db82d3145a) (w 0x3f622480fd047e 0x112600b81350ac9 0x8fc16981fb0ac5 0x7cc74745658b9a)) (q (w 0x7f42b2875d1002 0x7ce0fd823f05a6 0x8fc0fd84490b31 0x125c0be444982ae) (w 0x7f4224817d8c42 0x7cc11f80fd05a6 0x15943fe41f382ae 0xb4c0be44498b92))) (q (q (w 0x7f407e8449047e 0x171c2cf40fd82ae 0x37e429040fd81fa 0x34bc21080730cfe) (w 0x1fe438b80e301ca 0x1dfc3fa87ed0eba 0x4d40438563025a 0xb4c0f9844901fa)) (q (w 0x258a039c1fb047e 0xb5424040e38a4e 0x3f4032874c81fb 0x3f603980270ea2) (w 0xb4c5da8bbb19cd 0x7f41698c7882af 0x12040ab889100e6 0x55e03980fd05a6)))) (q (q (q (w 0x1cc07e82d30901 0xf1c0ad85f482fb 0x1cc169892f00ca 0x148409a8c2080cb) (w 0x4c40be80651d8a 0x3a82032c15701fa 0xcdc1b281330432 0x241c1f0873481fb)) (q (w 0x1ca0abc269141e 0x55a07ec02701fa 0x3a8c767415787d2 0x55c3a7895b0622) (w 0x7f407e873109fa 0x9c3a9862900e6 0xfa438540fd80ca 0x149c3a54157995a))) (q (q (w 0x3842178aef0bce 0x125c043812d091e 0x1d3c30083f91aae 0x1cc0c8874902ae) (w 0xab43a980650c52 0x3f416582d10e6a 0x4d46a940fd804e 0x125c24e82a911b2)) (q (w 0xb4c09885c917ae 0x1c8a0abc06501fa 0x1ebc3cd876917ee 0x5f60988bbb026a) (w 0x26e40708dc90259 0x5842228ca903ce 0xa94130817d1c9a 0x5f603980fd05a6)))))))) (q (q (q (q (q (q (q (w 0x124c0ce8e990751 0x125c24e8d530552 0xb4c098813502aa 0x27ec032815700e6) (w 0x31ea032c0fd02fa 0x29c181852108ea 0x4d406f83651b5e 0xa94154819d0332)) (q (w 0xb4c0988bd7092e 0x1940be807301fa 0x3f624e884c80cb 0x48c503415597ae) (w 0x91c0e381e714d2 0x4dc61e8481137e 0x55c120874c82af 0x19461e802703fa))) (q (q (w 0x36bc743415780e6 0x30f40fe85c9038e 0x38b20bec07300ca 0x64619c89051776) (w 0x147c24b8d910551 0x29a467e8de709ca 0x64412381c7120e 0x4c461e81fd02fa)) (q (w 0x55e039806502ae 0x1cc0ab81590779 0x6a46de415780ca 0x8640ab8cd90f8e) (w 0x1cc19c8905187a 0x30ac3a6415780ca 0x281a046c73f011a 0x2345f781ed1b2e)))) (q (q (q (w 0xb4c16a82d10e6a 0x19419c81570596 0x2132013c073004e 0x1fc2032c74d093e) (w 0x127c3f840739cfa 0x69c652408d8e76 0x29614880a482af 0x32720bec0171cdd)) (q (w 0x56c6774191859e 0x7ce1308a148333 0x32d20fdc28b1929 0x14f42d6423f82be) (w 0xa46410898e848f 0x1ed21dec53d1559 0x50c4d643c7930e 0xfa64978a2487c3))) (q (q (w 0x83a222c92f0ce5 0x108420a420f8596 0x11d62108a868893 0x127e20284030bc1) (w 0x98e448826310fd 0x1164238838b15f1 0x2c2c40e4563983a 0x33e22b2c369106e)) (q (w 0x1e6c75b459983da 0x16b630188ac8b3f 0x26522dbc1e703a1 0x31a451645f597d6) (w 0xb4461e4621854a 0xc242cc81ed1cda 0xce45f78905140e 0x13641358c3e8c4f))))) (q (q (q (q (w 0x17da329c5fd09ba 0x1d453e467386ea 0x1a46395885f0ee2 0x2de2386c42f18a5) (w 0x3bc42c4713866e 0x174400d47318ed6 0x2134062874c8e7f 0x1ecc09881548f67)) (q (w 0x12743f841559122 0x1fc60018a888f6b 0x280244fc5cf0035 0x5560aa88ad804e) (w 0x2366640820f15f9 0x214a483ce131005 0x9c00d492f893a 0x25be1178e4c92c7))) (q (q (w 0x33044b782610549 0xaa40bd8e4c9303 0x33044c083650666 0x8a44b7498192c6) (w 0xab4451811692df 0x2362451c8911302 0x1c2c4518cad04d2 0x2602451c9630b9e)) (q (w 0x98a451c8a305a6 0x45a46cc2a50492 0xb4c1568981914a 0x38f44b748d991b2) (w 0x2f64414496f92c6 0x22946ee48298ffa 0x20a409889898266 0x228c4b783650622)))) (q (q (q (w 0x1134468482991b2 0x162417e48d1999e 0x234442e84f301de 0x162644388930646) (w 0x1ff42c489890edd 0x1c2c0aa882905a6 0x81a0aac8d91146 0x9c44f45898a9a)) (q (w 0x258a0aac155004f 0x5560aa88298ba2 0x28aa451c497151d 0x23462268653138e) (w 0x29da0aac8ad02a9 0x84449648d985a2 0xa82496c33919c6 0x32f46718363041e))) (q (q (w 0x24144b1822f0452 0x3772107c1550672 0x33dc63286e70116 0x189c2cc829f00a2) (w 0xb4c1688bef1d76 0x24141078c3d1922 0x83e4b181550672 0x1f1c14f8cdb172d)) (q (w 0xb445f786270b32 0x24144968c3d1922 0x173c10785cf0672 0x3aea107c15512c6) (w 0x266c10a81bf1422 0x173c13488bd0e16 0xce44b185cb041e 0x31946ee420f82aa)))))) (q (q (q (q (q (w 0xd1411a83648453 0x31cc53b8e4d0452 0x19fa114c96302aa 0x3440658df900e2) (w 0x126c0738db5025a 0x21d440087730e5a 0x3f442887a91076 0x8a409a81311bba)) (q (w 0xb4c3d940fd841e 0x1ed440040fd81fa 0x252c30288e48453 0x31cc15686390c6e) (w 0x8d46ee422f83aa 0xfcc1178e4d1916 0x21fc447851f0a46 0x23643d088331122))) (q (q (w 0x194a117c15512c6 0x36bc09988bf089a 0x8bc28f852309ca 0x3f42e7870b041e) (w 0x26842ab420f92c6 0x124c21783930bda 0x1dc396422f891e 0x3934589888e853f)) (q (w 0xe4c0b3817b18be 0xb4c2498c730552 0x1c2c43f8887114a 0x3f42e7820f092e) (w 0x20a4456815512c6 0x556098874881fb 0x61a107c527045d 0xb143a64187833a)))) (q (q (q (w 0x67607e88151302 0x320457e821513c1 0x9a43888c07195a 0x7cc64042d19a46) (w 0x7ce13489ed0e16 0xb4e13488af1369 0x6760ce82d185a2 0x137a2ccc3e30ba5)) (q (w 0xc645af462793e6 0x205444987fd0e9a 0x26aa0cec0fd033a 0x166426f465384ce) (w 0x1dbc42e84e5020a 0x224c4fb89fd0a3e 0xd7a2ccc6530dce 0x34ac52a88af96e2))) (q (q (w 0x15ac46cc51f1a5a 0x179a4b7c633125b 0x13943b7885d0e1a 0x147c4fb89fd0a4e) (w 0x223c2e7887f110e 0x16662cc8893198a 0x26062478af11355 0x206c40b88090c02)) (q (w 0x36ca4c4c49d092e 0x125c662888f1302 0x10bc55a49818b32 0x36cc2e7848f110e) (w 0x260443f8cc5111e 0x2a9a2ccc599092e 0x2606691814d195a 0x25ba168c2d10b31))))) (q (q (q (q (w 0x20cc449887f198a 0x386416182bf0f42 0x3f400d8815022e 0x25be15682a68b33) (w 0xd7c4ad824f0a59 0x331444783190bd6 0x20cc43688930ffa 0x123c21788150f42)) (q (w 0x125c24e84a50a56 0xb4407e801b0b32 0x195c56d88e48b33 0xafc27c84f50c66) (w 0x20cc3d0811712b6 0xc644478cc510fe 0x1ff407e88151126 0xc643ff498f85a2))) (q (q (w 0x266e317860106ba 0x268615580af161d 0x317c4d6c5cf110d 0x26840b3887f111e) (w 0x14ac24784930726 0x16644c78497093a 0x36ba2ccc2d101fa 0x148c4fb876f025e)) (q (w 0x393a0cec19d1126 0x233c0f083f102d6 0x18bc304865b0aaa 0x6c2368d3b0c56) (w 0xc6443f84a50942 0x15420b5c4eb0ffa 0x34ec315865b0b0a 0x5ac2e7888708da)))) (q (q (q (w 0x1ff442e831909d6 0xe4c40a889310fe 0x123c249842f089a 0x67424b849d0a56) (w 0x5ae07e82d10b32 0x27a4527866109bd 0xc24187870b00b6 0xd04717419d93da)) (q (w 0x68457e42d18616 0x4340288dc502f6 0x22f4187833d0682 0x6720d0c2690392) (w 0x16c313419d84d2 0x166616b8da48b0b 0xb4616881c31c5d 0x22020cec00d0339))) (q (q (w 0x21943b5885918fa 0x81a304c7991056 0xc2c0d48627948e 0xc2413381488c57) (w 0xdc1d0498f8616 0x26f616888f505ae 0x1b2a09dc5990275 0x19fc27484e70ad6)) (q (w 0x2fc060851f0c72 0x21b441987a110ba 0xc2a2ccc2c5007a 0xb142cc858512aa) (w 0x3f440a88a50e9a 0x4bc4c6459990fe 0xb5c6fb83430c56 0xf42315c86f05a2))))))) (q (q (q (q (q (q (w 0xf8c44383d1810e 0x20cc3d0884d178a 0x2296447800d10da 0x1dbc1af821b15d5) (w 0x16141858c3b0622 0x62443688330f42 0x161643782d10036 0x317c1a18ae7110d)) (q (w 0x37c2238393014e 0x26ac24b848f0926 0xaa40b381870b0a 0xb4c447862b114a) (w 0x6c168859905ae 0x21bc07e881502d6 0x194c373458590fe 0xb4c6fb45858b0a))) (q (q (w 0x6c082810d0b33 0x42c08085988c57 0x6c2c2862b0dce 0x166609787248b0b) (w 0x125c24e848f0a55 0x27d40c380948c57 0x2296755801a830f 0x21c106854f0831)) (q (w 0xf8c4438e8b0b26 0x80417e43e3879a 0x1dbc096831716a6 0x137c2848bd90a9f) (w 0x205400d88a507c6 0x16140b587fd01fa 0x41c2a743e390fe 0x1ff440a801b114a)))) (q (q (q (w 0x161407e83e301c2 0x147c217862a87c7 0x153e3b788bf1ac2 0xf342278d110a55) (w 0x147c27284df09ba 0x36cc227862a914b 0x1b9c07e8eab114a 0x161400d83e31b2e)) (q (w 0x397c40543e390fe 0x35a452c51f0b0b 0x29f4480801d0d0e 0x210c42287631c56) (w 0x263628484dc8d0f 0x202a4dfc343131d 0x147a4f6c8130f3e 0x38741ae49f59b66))) (q (q (w 0xc2c168831102f6 0x153c3fe49fb8392 0x19fc6d4454f90ba 0x2392507c01d0196) (w 0x2d7c5b78639062a 0x386c1b04a11858a 0x246048842506be 0x24450ac12f0e51)) (q (w 0x139c512ca110e9a 0x1e8428f85231467 0x1542523c86d1066 0xc4c0dd88e50b16) (w 0xe4c17d82ff062a 0x19fc24984d30136 0x1b24365842f0d52 0x12842528db30c56))))) (q (q (q (q (w 0x153c523ca47092e 0x3e445c8e2b003a 0x20cc3d081fd10ba 0x27ec3fe803d10da) (w 0x153e07e881510de 0x240400e809b0ce1 0xc5c27b812d05f6 0x20cc3d0876f17b2)) (q (w 0x1d32530c7fd10da 0x11ac31b82c5025e 0x34bc53081190dbe 0x147c29183f31b5e) (w 0x131401e886d1066 0x8bc29389ac94c3 0x125c6d98d0d111e 0x19344fd854f14c2))) (q (q (w 0x21fc43780fd102a 0xab40bd82a08a9f 0xcf41a0835d1c9a 0x5ac4c782670622) (w 0x5407e881507c6 0x28cc45c42a18dce 0x20cc3d0885d117e 0x147c29183f310da)) (q (w 0x113c526884c935b 0x13944d684dd085e 0x744a449ad8a3e 0x217407c88b909a6) (w 0x36cc315842f089e 0x20544d684a1094a 0x25c43687a101fa 0x153c15087fd0dce)))) (q (q (q (w 0xa8643f83e302d6 0x221c2a7c497041d 0x223c4fa85cf0a3e 0x41408681a1117e) (w 0x21fc43783e302d6 0x74523416b8542 0x20540fe8e2b1172 0x21b441987a101fa)) (q (w 0x217408987fd007a 0x75c4a341a181c2 0xbf415f82c30136 0xc5c5a9835d05f6) (w 0x740d081070ede 0xf40b587fd025a 0x1e8407e881507c6 0x38443f886d1066))) (q (q (w 0x123c6d9416b8542 0x22fc28f41a1892e 0x26b6080810b07c7 0x148c2738a250259) (w 0x21740898e2b0a3e 0x38443688330f42 0x2b40d089ad0ffa 0x21fc150816b0dce)) (q (w 0x390a512c0fd102a 0x4b4519c153003a 0xbf415f82c303ae 0x291e18b8b5306ba) (w 0x1ff451281030ede 0x25c05681a1135a 0x3f440a816b0dce 0x38443688330f42)))))) (q (q (q (q (q (w 0x4bc3a8416b8542 0xa8628487728343 0x147c4d6c8a3099d 0x5ae0b58890944b) (w 0x2002530c19d03e5 0x299c17d4a8992fe 0x4a254bc35d14cf 0x11bc64d447f88fe)) (q (w 0x188a553c45b070e 0xf443b8447f88fe 0x13b42b28e190eaa 0x18246eb849d0a3e) (w 0x1d7a556c01b1b9e 0x27ea55cc8091bb2 0x1da627689850ed2 0x1d8c08d89fb125d))) (q (q (w 0x1e3440e8847108a 0x1da428f849d094a 0x3f42e38aad1572 0xe647284aad94c2) (w 0x32c585851f0cfe 0x205c404849d01a2 0x201440687831022 0x50c0a285ec900b)) (q (w 0xe64365867f15b7 0x10e458580d10196 0x6a42d3859095cf 0x4b4185866b0996) (w 0x1e944448e170686 0x38644fe8ae7112e 0x147c27484e709ca 0x32c1d686c095d7)))) (q (q (q (w 0x1e644408b0b01a2 0x139c70c852315d6 0x2e2a575c51f09d2 0xc2c3358aef8352) (w 0x212c42985270686 0x13945758849109e 0x2bae28f89fd0aca 0x17a421f83f51641)) (q (w 0x328c1938a750caa 0x211440e8ed3125e 0x2bbc5f74a75909e 0xb441a1830b02b6) (w 0x13ac53a89fe95df 0x212c2938aef125e 0x12944248847109e 0x2014575849d0942))) (q (q (w 0xf417782930036 0x29840b580fd0b96 0x20160b58aad0b8e 0x1e4442a882107a1) (w 0xf46421885b10b2 0x179c2b580a31641 0x13d430086330bd2 0x1ef44fd886316c6)) (q (w 0x149c28f8ad907a2 0x2084177829310b6 0x127442c885710aa 0x202c42f85c71086) (w 0x5ac07e8a61100a 0x169c558822e87a3 0x1dc429383d30b1a 0x201627284ed130a))))) (q (q (q (q (w 0x125c074820f0ee1 0x375c402851f144a 0x1d7a304c01b0c12 0x1db23b4c4ed0ed2) (w 0x3a43b58771041e 0x1da428f8a25092e 0x3f42e386090b8e 0x2bba3b4c3d102d6)) (q (w 0x204c40d88058a4e 0x29864078811102e 0x88449d82ad170d 0x2bae4778aee955b) (w 0x164c36181ad1c95 0x20fc1e98d2f0b1a 0x19a2575c52715d6 0xd0c030815b08fe))) (q (q (w 0x394c393847f85a2 0x1caa577c4e510d6 0x2bc644b887308fe 0x219c442847f0e49) (w 0x2ab45778af115d6 0x139427384e914c2 0x6c28f89fd1c32 0x19344c4447f81fa)) (q (w 0x180453f4a6194c2 0x20bc729888d0a42 0x1294250854f10d2 0xd0c48288048a9f) (w 0x22de45b8726900b 0x2ab4254854f100a 0x1cac097874e8a9f 0x153c2cc88a0900b)))) (q (q (q (w 0x12a45308aad100a 0xf4407e801b08fe 0x172c0b5447f8ed2 0x25223fc47f0a9f) (w 0x171c23f40338066 0x724169447f82d6 0x11fe23f8269061e 0x217c1178ab71731)) (q (w 0x3442d852710b2 0xf4423f885910be 0x380a1e8c16b0b8e 0x16664318765130a) (w 0xf440f989fb05a5 0x3f423f880b10ae 0x212c2938a7487a3 0x127425084a51092))) (q (q (w 0x11fe4c2851f0a42 0x197e32f8ced11cd 0x11fc28f849d109d 0x197c1338933130a) (w 0x197e17782931572 0x27f23b4c65311f5 0x2c82402c81b1312 0x179c2f683ad0c0a)) (q (w 0x149c21c848b012e 0x214c44b888511d2 0x386427384e91ca6 0x147c29189fd0aca) (w 0x149c53a85209313 0x2124427884b09d6 0x127425084a5125e 0x3f414988051312))))))))) (q (q (q (q (q (q (q (q (w 0x1b8421c88ec900b 0x207c41888390492 0x20144df8933002a 0x3f43b482ef0cbe) (w 0x172c0b585c707a2 0xfe440d465f82d6 0x7741ae4805902e 0x225c41f8c2306c2)) (q (w 0x27f431c863709d2 0x742402c8050a3e 0xc3c0f485cb0b8e 0x5ac32f82690612) (w 0xb0c496465f87a2 0x18041fc8b630c66 0x1e4c2e58652925b 0xf460b583d10cbe))) (q (q (w 0xbf232fce171171 0x164c1de81e30996 0xafc16185271892 0x394c40d87ad110a) (w 0x200c6468897100a 0x201628f84e913fa 0x26261e8800d175d 0x5aa4dfcaa71731)) (q (w 0x153c4c449fb8b8e 0x139c27480909313 0x1eb441f872f068e 0x148c40d88791006) (w 0x1dfa048c9fd0a3e 0x1cbe0a0814305fe 0x298641f8e17068d 0xe6c53ac3d31a1d)))) (q (q (q (w 0x19aa55cc7fb154f 0x231418882211ba6 0x39744094aeb940a 0x1e74417865e95df) (w 0x293c1248ab91416 0x386438585e3001a 0x197e00d852b093a 0xf4c55f80fb0d81)) (q (w 0x293c12482ff13de 0x20ac3fc887d0366 0xf4006865f0f32 0x13a42738e190e16) (w 0x6c295849d0a3e 0xafc5b840fb81fa 0x1b24188835d06be 0x2e643ab8d2f0cd2))) (q (q (w 0x1fb43bf88031356 0x38644fe801b0fd6 0x147c27484e709ca 0xf4400d897f01fa) (w 0x20be28c8c168cbf 0x289255cc7fb0f56 0x25fc55c4a2581f2 0x18ac249842f0726)) (q (w 0x6c4c480fb092e 0x3ec32f80fd07a2 0x1fea07dc3d11312 0x289232fc39314ea) (w 0x125c2498393105e 0x26260978e78905f 0x3ea53ac12f0ea5 0xd8207dc16b0b96))))) (q (q (q (q (w 0x29fc364862f16e2 0x2d8c236852107da 0x2ae625284a109d6 0x3ea55fc97f0035) (w 0xeb459440fb93f6 0x10e458585ed0bce 0x2be64ce8b9895e3 0x139c2748af10a56)) (q (w 0x3f4149851f0a46 0x149c04b87ed0fea 0x8a2578c7f90ff6 0x1e045788497045e) (w 0x1ffc3fc87fb0a4e 0x2bc61ec8ae6845f 0xf4407d8abf045d 0x9ac4ce85fc845f))) (q (q (w 0x6c4bf870b0f02 0x171c1e880fb045e 0x239207dc54f02d6 0x2d8c319865703c2) (w 0x13d430083191526 0x8be291851f07e6 0x2d8c4ad84a50a59 0x2c7e18c892d1526)) (q (w 0x2dc446c86c51c1d 0x2a4c27a8b63043e 0x2c8624e85230a3e 0x18cc62483590b11) (w 0x19ac2ff85a7186e 0x6cc24e83110cd2 0xb0c10d8b5c8b13 0xd7c50282fd057e)))) (q (q (q (w 0x216c0d9858906ba 0x139459088630b8e 0x1e4442a88210a3e 0x2c9e24e85e30fe6) (w 0x2802594c12f0e3d 0x202c149852b164e 0x34ac32c4b2790b2 0x2d8c1ae8b710c5e)) (q (w 0x2cb625283191526 0x92442d8d3f1409 0x3f440589ab0b8e 0x5ac3c888551042) (w 0x172c59dc7f30036 0x3ee0b583d101f6 0x2f121e8c5c71025 0x263a5a2c05b001a))) (q (q (w 0x13943864b5196a2 0x27dc28f85e70ebe 0x205c40888130a4e 0x3ec0b585c701fa) (w 0x1c3607e88170c02 0x171c4088ab51025 0x2024247842f16bb 0x18043868497093a)) (q (w 0x5ac07e88171036 0x20dc3d28d468e1b 0x23625c3c60116f3 0x17ac1da88370f4a) (w 0x38642918b870c66 0xafc1af821f0436 0x326424548d986ba 0xc4412488d910a6)))))) (q (q (q (q (q (w 0x2e1e02d830b061e 0x1afc372892d11d1 0x276c5c386e1027a 0x137426f8e19085e) (w 0x153c00d851f09ca 0xc2a5c3c70d01f6 0x263e4c3898f168a 0x2d160b585c7170d)) (q (w 0x221444b88ed1119 0xc3c188824911b2 0x137c217805b0616 0x6c28f84e509ba) (w 0x2d1438680fb0ed2 0x5ac2e3816b0b96 0x1964296835e91b3 0x21146518b630622))) (q (q (w 0x24bc4c7878d103a 0xca476c4a5093a 0x1cac28e8b458486 0x2d1475f4b8797ca) (w 0x17ac4a98cb7184a 0x148420d8aad170e 0x138c26f842f09ca 0x134029824904c2)) (q (w 0xc2c18481c300b6 0x3ec38688d902d6 0x9242f58b78809b 0x137c217805b061e) (w 0x195c272853d09ba 0x83c44640538cb2 0x18bc0298885112e 0xd7c1ae821b043e)))) (q (q (q (w 0x23b43b4804d0622 0x125c38680fb0036 0x171c0b585cb11b2 0x38c409404d82d6) (w 0x205c28f85c709ca 0x1a043e640539022 0x17b40a2836f0a4e 0x38c688884e81c7)) (q (w 0x1dac0438d9881c7 0x38c3cc882b1092 0xf402d830f0492 0x24ca071c3cd098a) (w 0x117c07141c38296 0x16c61d842f08b2 0x1cac019874e81c7 0x5141b785ac8067))) (q (q (w 0xeac01985ed0bd6 0x88407184470722 0x9241af82190436 0x13c185830f0622) (w 0x70c168805500b6 0x276c15f82c3058a 0x23bc4b28e19085e 0x106c26e84df1592)) (q (w 0x147c29184e507e6 0x13400d8053130e 0x171c07e816b01f6 0x83c1e8405382d6) (w 0x125c40888171012 0x149c2e3884a81c7 0xafc5b386d315ae 0xc441af835d0c5e))))) (q (q (q (q (w 0x21243c6884f108a 0x128424e84c5131e 0x149c09d874a8387 0x9240538cbd0bda) (w 0x29e184823f120a 0xab43178a790bd5 0x125c053831106ba 0xb5c01a83a0814f)) (q (w 0x147450d82d111ea 0x4ee28484e510e6 0x29c43389bd1141 0x139428485210276) (w 0x138c26f842f08e2 0x12a424b898701fa 0x175c01940a78b8e 0x111c16885eb12ee))) (q (q (w 0xce26e88ef085e 0x18bc01984d5091d 0xd7c1ae82190442 0xc2c18783110492) (w 0x29c02a805b009e 0x6c07181c30ed2 0x14c24b849d0952 0x5ac02680fb01fa)) (q (w 0x14b2019c16b0b96 0x1fe44428a9316c6 0x2ad43fd404d8f32 0x196418c87f90ffe) (w 0x2c7c3fd40539336 0x50c1b785390a4e 0x2cb2053c9530bce 0x1ffc43888370f4a)))) (q (q (q (w 0xdbc29c804c81c7 0x14c07185e7014e 0x2eba029c4a51336 0x139426e80a7933a) (w 0x38e01980fb0a3e 0x14ac24b8911175d 0xcc07e80e3093a 0xce0b585cb01f6)) (q (w 0x2fe2071c1f31301 0xda4295839b009a 0x148c70c848b075a 0x6c295849d0a3e) (w 0x114c22680e30a9e 0xcc07e84dd085e 0x1e24693404d81f6 0x9a4071830908a6))) (q (q (w 0x127428a852a8277 0x4ec0e1c51f092e 0x13427280fb0066 0x26440ce404d81fa) (w 0x9a44db85c71266 0xc441108736833b 0x1d5c04386690416 0xa940b381870492)) (q (w 0xab426e801b0552 0x1540278bf912ca 0x1134295848b09be 0x137421780fd033a) (w 0x52c4b78964809f 0x13c3c28055828e 0x127429185c70836 0x1374229844d0a56))))))) (q (q (q (q (q (q (w 0xcc026819d130e 0x13e07e816b01f6 0x67402784e50385 0x3ec019804d02d6) (w 0xce0b585cb01fa 0x136071813b1a79 0x125c24e848f1b9d 0x4144c2801b0a3e)) (q (w 0x1e4c4fe88e8809f 0x38c0808d9481c7 0x210c23f884e81c7 0x38c24e8d371012) (w 0xcc07e82930ed2 0x166442f40e385de 0x13c22e86091016 0x3f4071800d020a))) (q (q (w 0x24b4431404f8066 0x202c410885910be 0x18aa071c8051c32 0x6c39780e3014e) (w 0xcc07080fd009e 0x206a027c16b0b96 0x13f44ad40a793fa 0x1b944748785065a)) (q (w 0x424085810d0dfa 0x206c27e875e81c7 0x32344fb876c81f7 0x3ec49082fd0366) (w 0x280407dc9070a3e 0x70e07081070277 0x1afc370813d045d 0x1e0437288e90f0a)))) (q (q (q (w 0x4f4081813a827b 0x4ee07180e10386 0x206c40989370ebd 0x248417e413d8fd6) (w 0x4f40298803191a 0x384315842f1402 0xa9a029c10701fa 0x1e0447487851ade)) (q (w 0x2444029814b028e 0x125c24e852b122a 0x3f402780e30276 0x3622027c03302d6) (w 0x75c46540538872 0x5ac2e3804e81c7 0x1d8c573876a809f 0x139c27685650ee2))) (q (q (w 0x4b427b8a0e8277 0x20843c887651086 0x147c29183f30276 0xf40828e19137e) (w 0x139c578413b81c2 0x239c28f84391c56 0x1b9436b86bf0dc2 0x4ec384879311f6)) (q (w 0x5ac2e3803301c2 0x139445889648277 0x40407e88a50a3e 0x13c019813b0156) (w 0x13b404e84ce8277 0x210c40e87630d0e 0x31bc08289bf027b 0x127401980e10526))))) (q (q (q (q (w 0x4ec25284a10952 0x404247813c83e7 0x38414981f3015a 0x12a424e84970066) (w 0x4ee09d84a50942 0x147c27288eb00a9 0x4343c28c6f093a 0xcc07e813b0216)) (q (w 0x172c4d5404f809e 0x4ee2e58bae80ab 0x1b840d9858905f9 0x4f638487810f0a) (w 0xcc09d80ab1355 0x13e0b585cb009e 0x13c0b5826900a9 0x83e530888483e7))) (q (q (w 0x21c0398aeb1cf1 0xab400d82a9030e 0x1441248aef12ca 0x83c09e8a4f0096) (w 0x27f4397870b0bc6 0x1394291841b01c2 0x6c70c8b270a3e 0x3332025c52b093a)) (q (w 0x1c2c02580518156 0xcc0b580fd0b96 0x242025c1f3009e 0x20fc2738a1114ea) (w 0x3ec0538803110a 0x1cbc71589fd0a3e 0x19a2039c01b01c2 0x26ac5cc87570242)))) (q (q (q (w 0x1cc28f84e50226 0x3f401981f31676 0x262474f40738096 0x124c089865f105e) (w 0x6c59d804b0066 0x1cc254849703e6 0x13a025c16b0b96 0x1afc590407385a6)) (q (w 0x23a43c087850dae 0x131407081c30e5e 0x301464f4091893a 0x41c26c80550eae) (w 0x147c272813d00b2 0x244589849d01c2 0x5ac01985e30096 0x14ac385804f01fa))) (q (q (w 0x15607e80730036 0x136446885051329 0x24a40a58059020e 0x24542268b9d03ca) (w 0x1c2c025805100aa 0x5ac2e58033009e 0x149c4ef403393f6 0x1360ce804c8097)) (q (w 0x682027c43d1cb5 0x26fc6ea8851018a 0x20644308aad0e5a 0xcc3e580fd0066) (w 0x2f141e68d1080ab 0x171c445405990a2 0x10bc12485ed0a4e 0x1c1c02c8b991356)))))) (q (q (q (q (q (w 0x16644187cb112a 0x9fc12784330bd5 0x294c16483ed0d96 0x3146888db113de) (w 0x21c43a883b0f52 0x5ac02c813a80e7 0x2a2202ac0550066 0x218402a87cb05a6)) (q (w 0x171c4ac40598066 0xd7c0c9821b0dd2 0x20ec3d48d3f06ba 0x20042f187cb10ea) (w 0xa4c02a8059009a 0xcc07e881902d6 0x194c026c16b0b96 0x1f2c4308a8900ab))) (q (q (w 0x2e6c29540598066 0x3d40c9821b00e6 0x34fc096835d06be 0xa4c02a8801010e) (w 0x206443a883b0f52 0x220c3e5804d01fa 0x15602c8033112a 0x34344418d1110a1)) (q (w 0x16422984e3079a 0xcc43b87cb00aa 0x1360b585cb009a 0x15613584510bf9) (w 0x2f1202cc2671265 0x1362039c00d021a 0xdc4246409187be 0xffc57440a786ea)))) (q (q (q (w 0xefc1d440fb8716 0x14d4536814c8227 0x4ee22789748243 0x33e2048c09113a1) (w 0x5c4466413d8476 0xe2c22589d0830f 0x1f8c0c3887e833b 0x226c0538bac830f)) (q (w 0xdd400a8b928343 0x2a405d41c386ee 0x83e4ab87d083e7 0x8be4468c4d10c5) (w 0x1d1a1b7c02d0925 0x25c21d0c7dd0186 0x1f8443e8433810e 0xf161e2885c887b))) (q (q (w 0x112e1c283870a1d 0x123c22ec42f0f55 0x107c5b2860c88ff 0x27f42908469083a) (w 0x35bc32244d59a76 0x14d620689d88a5b 0x153e27289ff1172 0x2bb44308a9106b9)) (q (w 0x13942a7880b0632 0x162673287d88acb 0x13942ccc1331ce9 0x153e2b2854f0a26) (w 0xbbc2908535068d 0x15ec597434790c6 0x153c27283468a6b 0x153e228826e868f))))) (q (q (q (q (w 0x14b632c85ff0a59 0x17da2b2cd1d1351 0x153a2d6c6410ab2 0x19142fb85f905be) (w 0x16b4246454f948a 0xd1e51083468b5b 0x1ba22ebcc0f1459 0x4c42614609856a)) (q (w 0xf161e288868ca7 0x2234385845d1455 0x197e1d289c488bb 0x148460584211651) (w 0x7d2343c4e50a3e 0x26c17d46bf951e 0x1d945c78317148e 0x1b8654784ce8daf))) (q (q (w 0x202a372c3850f85 0x21543c888610dae 0x1afe27286bf1042 0x1a1a36bc2bf0cf1) (w 0x1afe35f84e5144a 0x236c48b85590925 0x16b4228813905b6 0x1afc30986410d32)) (q (w 0x4e237ec2ef068e 0x17e422888db05b6 0x1a6437e870b091e 0xbbc1a386bf0c26) (w 0x1bf45de8aaa8dfb 0x1afc30986411a3a 0x171c2b246fd868e 0x1c1e2e686130dca)))) (q (q (q (w 0x2aac2bc8a2510b9 0x347427286fd0e0e 0xd1c35f86130c82 0x216c2c488588d7f) (w 0x6942f0458983ea 0x162400d41a59882 0x21722c4c5cb0b92 0x10bc2c486fd83ea)) (q (w 0x1afc07e84e5091e 0x123c21786fc8b13 0x16262c484e50b8e 0x123237ec1311aa9) (w 0x15d42ac839108e2 0x1d64616870b080a 0x153c16f8cb91cfe 0x1a6468e86411396))) (q (q (w 0xbbc35f85890c26 0xd1e2728a09068e 0xd82246c8c11029 0xe0c287454f96ae) (w 0x24541a345598702 0x204c4ee875e868f 0x26d44cb82d28b13 0x1dd44ee888c8d7f)) (q (w 0x1c3623f888c8e0f 0x13341e98a950ed9 0x1cde04385968e5f 0x1d1e39281710e29) (w 0x10623b2cae5162d 0x1b361e987ab0d9a 0x2ae43b4c4a11541 0x1b343ce88691116)))))))) (q (q (q (q (q (q (w 0xecc20e812d01e6 0x147c2908dfb092e 0x1e0604385e30906 0x26d23c2cb35091d) (w 0x4040a44793830a 0x1f0e45e8b4b00ae 0x11743d587811025 0x6c3858a2b085e)) (q (w 0x1c2c4e384e50b96 0xc9c5b3445d8b92 0x1dfc4b88af309aa 0x3dc40187ed0fea) (w 0x175a26ac4e5025a 0x21c26a87cf166a 0x1fac3fc801b07a6 0xd1c2f184e50ff6))) (q (q (w 0x117431485c90e16 0x11c71d44d58b96 0x1e7443487e1087a 0x10bc3d5846d099e) (w 0x125c386848f16ca 0x204a21ec51f1bf6 0x147c21e849708fe 0x172c2e484e50036)) (q (w 0x9a44d386be887b 0x11742e584d5087a 0x1a2a21ec5c90e16 0x22a409680c9019e) (w 0x208408c8171010e 0x79c2f0445d8f22 0x120419f863d060e 0x27a44d385350026)))) (q (q (q (w 0x1ef422e87d904d2 0x143c20184050b96 0x1fcc42c86871702 0x172438589c7087a) (w 0x1c9a21ec513068e 0x148424b84210d9a 0x139400d80870a3e 0x10f428985cb0266)) (q (w 0x144c272843d0b32 0x11760d4830c887b 0xc1a23fc06f0259 0x1d9446481010292) (w 0xf4c44344d595ca 0x5fc151450f8832 0x1d322ccc26919e2 0x1a1e3f185d78186))) (q (q (w 0x1592366c13105d5 0x221a386c48f0be6 0x2824247842f0f56 0x21723b2c4e5087a) (w 0x173c21ec765087a 0x11c423b848e8ecb 0x1ef62e387fc8f03 0x208621e8805868e)) (q (w 0x10f2415c2b71365 0x340414e482f8b8e 0xcec2d08c80907f 0x28aa19dc309061e) (w 0x133c183842f0b42 0x139419d80e1024a 0xcee4c1887e824b 0xcec43bc2b71121))))) (q (q (q (q (w 0x1e043f181250492 0x17344108513102a 0x4963b2882f087a 0x144c092882f0df9) (w 0x11c423e8d26824b 0x9a46dc85128677 0x224a092c821024a 0x1c3421785ff114e)) (q (w 0x1f8a289c48f0aca 0x144a37ec87f02e2 0x4942e384e51412 0x10f422585cd1042) (w 0x21fc39b87e2824b 0x10f42e3885c8897 0x10743b44125824a 0x313405085210a3e))) (q (q (w 0x20043d5851b087b 0x1fec3fa84e50906 0x1fec3858ab28a27 0x288450b87fc8e1b) (w 0x144c309870d0c26 0x1fcc09285e309ca 0x399c3f94513868e 0x144a386c3470ff6)) (q (w 0xa041974513900a 0x16262c4880a8ecb 0x13943d5842f1329 0x20864ee876e900b) (w 0x1724417c85d110e 0x228c28f489b89ca 0x1f84451c7ab1143 0x378c3b648a58fb2)))) (q (q (q (w 0x20aa454c8a3114f 0x258410c85e10ad2 0x22a4430885902e2 0x172c00d88a50b12) (w 0x1444202840309ca 0x49444d870b158e 0x273a2c4c4e5105e 0x124c1d4802906de)) (q (w 0x258410c8d1f1412 0x1f8c37284e51122 0x173c288801b0b8e 0xdbe2c485cd0f02) (w 0xdbc417c5c71029 0x30c45b436f8b12 0x172c00d89610442 0x1c7c09787428b13))) (q (q (w 0x20144b082210186 0xd0c482850d0b12 0x16262e5801b024a 0x162443088a31115) (w 0x1626289836f09ca 0x162442e8805110d 0x144c1a189050a1a 0x1eaa2c4c12506de)) (q (w 0x1f9c3ed87e1087a 0x139424185890fb2 0x241455583ab0bc6 0x4941b785130686) (w 0xc341248186887b 0x197c37381cd020a 0x30c4ca874d08a2 0x6c2e688910fc6)))))) (w 0x143421e85c70b9e 0x144c1a189051556 0xc3c12506de 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,139104932995265),(13,1425454),(15,76473745663672971553325268),(19,15772164279),(21,1139543209829400749),(25,1117019163707097209),(31,9335174031210683580598),(37,517972787932651562),(38,1117019163707261062),(39,19109680895795185690677187267669344262),(40,133605830647955),(41,4243161012349788348427),(42,1094498968694874259),(44,626468388938756412872705859722),(46,539802914745270831757384581259),(47,5435913577717680563729572114333706),(50,131955757875289),(51,1135026965348057115),(57,8929210537655118815371),(70,963872585039945786),(72,1053963273782313099),(73,8633913996085943459883),(82,134700644655253),(83,14497276099),(92,9335146994218279608473),(94,68726658129946),(113,2312442299146564760276648040136722),(117,117660227911766),(118,117660697673873),(125,8929291605748087439565),(126,16644579511),(135,102265051635847),(136,119857237680263),(137,128108541304966),(138,107214867234971),(139,9298276038914215706680),(141,2535600812172468987102537921609757),(142,120410617782426),(144,8634098661822271930502),(146,1135040711592984791),(147,1117012018358452376),(157,990912328974688403),(158,72846193216372715340259496),(163,873790146729820294),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(169,14905419600110310195234),(170,1035934027704221720),(171,128103306305670),(178,1026919682631073959),(181,1117024664419754118),(187,1089998668676251814),(188,10847144912192706764806),(190,1139543762806513837),(195,5030639287365902242457503959269441),(199,753741),(200,136904768413877),(204,9298280542513239957673),(206,1094503367077224661),(207,1053948425945301008),(208,601708682971479263127449272524),(210,614091105973980459235259416752),(220,10994520702001000833034),(221,10994736874783114616842),(222,10994736881380184383498),(225,133603750527158),(227,8855504605810728960144),(231,1053944579064430763),(232,1053937981860438154),(233,837753101695549498),(242,1094498968359362743),(245,9298276025716922622104),(249,954879131560116373),(250,50583642456123),(253,12685074613),(263,9150449851754151936057),(265,869298094524981415),(273,35737819226129),(276,1117010367815032890),(278,8892294512816187367510),(279,9298212975317508390938),(281,14362730582),(287,9335169527061702738093),(291,32947139636544433371283490),(301,11289668611578937106450),(302,11289920813158069854226),(303,1139544862318100653),(305,76171477310785264868442162),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(328,539769060099315557196938428422),(335,136349106503695),(336,9335169515515353694236),(349,1094443435035164731),(355,2028399433919380983149711151349784),(356,614054529363309102598229131288),(358,133602945179801),(360,76472970648196653763477643),(361,8966153550553756844166),(374,1116998273120706712),(384,1121515618656845980),(407,2515266397298923014271456770277404),(413,1094496219781619895),(419,1094496220117393467),(439,614091709883532988581103976604),(446,14794739153262386675778),(464,15369420952),(468,126457260597382),(476,6241755206),(477,1094495120404390089),(478,37480722140563735033741346),(480,109412682498185),(482,1080992568059854907),(483,8412701696994047139994),(485,1049431081818857606),(488,132504036917312),(492,58829979664395),(493,12175328519691929477130),(496,2028404386284037923462673126735878),(497,131956026343512),(498,9298276039463033037010),(499,128656552321162),(500,623997044361407791257462669479),(508,563016481593032760),(536,98410049232934),(537,56628540211247),(541,68723839270965),(544,12470404365078758055954),(545,12470512451469814947858),(546,623997044361407791257462661287),(548,4966195214),(549,1080990366620311594),(554,1089990970954121427),(555,981902380739747986),(556,1089988771796639890),(557,1089990970819895442),(558,846779546229489707),(566,68725584314442),(570,56630687440910),(573,981886983817609243),(575,1171482),(576,133603213639863),(578,7301964594057559489180127000682568),(582,1080969474154668091),(584,118211594469465),(591,1085495068377850032),(597,2434136767347830231678982132613144),(599,9298280542513911234761),(605,136354006221005),(607,136354006220952),(608,819754099772031030),(612,13623754766),(618,73449401725068867697614982),(647,1080992559536848910),(649,1094496220117393594),(650,133605361385687),(653,8120926281),(654,1089954680828477532),(660,194620672491619),(661,117660630597718),(662,75263601827451043970515003),(663,103916131229862),(664,1269774),(665,16242229475),(666,1121528812863414441),(677,14497275975),(679,1116992773347090480),(684,138553297944771),(689,73148646149317537614151818),(690,9187577558973267247304),(691,963856641651556376),(695,1621353597059530792),(696,1621361843598065704),(703,1080992019110232232),(704,1117020816129196200),(706,981890282352779328),(715,463901001343385614),(716,616567590331079147607972741289),(718,15906463915),(719,76472970675220451356410024),(721,8670992143371883397274),(726,75264635376620353927962834),(727,1639378441399271468),(731,1053939631262097546),(734,626472924476876542457144828104),(736,1135039063399416012),(737,1080994218401956012),(738,1135037413930541228),(747,16107372599),(749,58827831894054),(751,9335151512112900833489),(754,4612203982967640916019),(762,8929251073900928401563),(772,18943527341845757527287830577192173593),(774,297140974714950986839901093940),(775,112434676561689027270869044),(776,623997044361407791257462694068),(779,1121529912375025817),(784,73148498557335158279037108),(785,1117027414004367540),(786,101167352127657),(787,828762939971723306),(789,945861487347310681),(803,1121523865061097589),(807,269414857408880570761559150298432485500875462845014088),(809,9150562458240732897437),(814,9335174027911947329752),(815,8412683683695116361863),(817,138554573013080),(823,1035937327380496551),(824,14351864145614343323654),(825,134156727894211),(826,14499438098204019736582),(827,14647012050793696149510),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(835,16107618456),(837,1825580289944514897476308764278790),(838,3350811),(839,14499591230488700059682),(840,8929206002165761327151),(841,14794739135668052885538),(842,14499591248083033849922),(843,1139544311153205436),(844,1139547611231617208),(845,3186983),(847,1139547609687875765),(848,9335110971468977643707),(849,3350823),(850,3186987),(851,2150183021712667094620374800023562),(854,247603725700719154157431570448),(855,3186995),(858,3350835),(859,1099011915244781735),(861,8892357580805304238225),(863,73450730016758358320013486),(864,2028448957264014187361744988487686),(865,14647165200672710262850),(866,3318099),(867,3318109),(868,14942313105852063088706),(869,15052993570294320398402),(870,74960522092585459421347997),(873,3187027),(875,960678044181140015910979174434),(877,8892294512816187121750),(879,2515266406971510306941989988876316),(880,972895723186774042),(882,121510666248348),(883,131951194357894),(884,2312442300960211771139970346336296),(894,1080990366620311591),(899,9298212941232647929947),(900,1053922586415644778),(901,15705358563),(902,73450877613230597279793308),(904,1859759),(905,986394433816969373),(909,9334921798841869369497),(919,8633778856763591450706),(920,8486484144393913065499),(922,810742502202212376),(923,56628540203050),(927,1892398),(931,8486322008206566809616),(939,136355885244595),(940,1139544861915488429),(946,2515308499047396165929477815418908),(948,2454453842597238586166346861051922),(955,5132066196407620016681475903127746),(956,116005389664343),(958,819735405792378934),(960,14832820437),(962,972895723186774090),(963,50033282596934),(964,136355885326525),(965,626472924218563573681246240962),(967,963869287847886934),(969,1094501715594895495),(971,126455515504777),(973,1026919683100868776),(975,58829979664410),(977,58829979664443),(979,35738087784477),(981,58830046847058),(983,1135006073687965820),(984,15089828501748160110606),(985,16107880600),(986,963872582959571002),(988,76473708738656327737770163),(990,15772106810),(991,14430027859),(993,73449401725068868234485894),(994,544992186337779753),(995,1139516821147631786),(998,8275485592711739642850351350562826),(1016,1338782651207984607975840436797446),(1026,8412710711340395487323),(1027,1116999922856960055),(1040,1080949679657287771),(1044,15503728823),(1045,73446708122085550532780070),(1047,15772155968),(1055,8486186851839771033647),(1083,1117024653345759287),(1085,1135043461781430389),(1102,1026942225639678146),(1103,1925166),(1104,14429159507),(1107,1053928081825947695),(1109,8412692696941886718105),(1110,16174817463),(1111,122105197422659253173608482),(1113,1094495670428688586),(1114,1026940026280878283),(1116,6107389966),(1117,463901001410535466),(1118,1094478076094898346),(1119,131956026343517),(1121,1080956830509482038),(1122,481917598943272974),(1123,8120885328),(1124,8965991420966902775942),(1125,282280554095039643588122443794),(1126,544971292731129894),(1127,562985691509096496),(1129,563016481123033141),(1130,599232499111769452597506064552),(1131,73148498539327906729353390),(1134,139104596893867),(1135,68723839295544),(1136,1121523864993988761),(1137,1139547611231568050),(1138,2454431560583041301546289728946210),(1140,1134987379708313724),(1141,14765744323),(1143,16980418780),(1144,9150548936445525671993),(1145,127005875388591),(1146,9335079443522806939842),(1147,1117010367546597430),(1148,1121530462063755417),(1149,968374534997622918),(1150,136901480038553),(1151,7121285487298574753916),(1152,14315123807345938333762),(1153,2170465435547780508135207559380998),(1154,16980418748),(1156,133606032556210),(1157,16309330098),(1158,1139516821147631770),(1159,846779546229497995),(1161,1103501219409182857),(1162,1761475),(1163,1139547611231699122),(1164,103366642786331),(1165,1139547611231748312),(1166,1121524414682021974),(1167,8929260079443331440723),(1169,68723839205405),(1170,8929061886975671803965),(1171,20771621605574722358532351492748804162),(1173,1035930179346415643),(1175,1135024762164027481),(1176,102816686727315),(1177,76473192009122789901680778),(1178,481918149437284378),(1180,1116994424628682904),(1181,35737886384145),(1182,8486484158686758821927),(1183,1135037413930401964),(1184,102816753819802),(1185,8633918497494601515146),(1186,8633923006042299809964),(1187,2028404384168011861222355525255174),(1188,247615514018863101733507317766),(1189,544998782736703544),(1190,481917598876090382),(1191,9150639008432972570679),(1192,626472924476817976968210743453),(1193,563016481592983602),(1194,12684107832),(1197,563016481593065532),(1198,463924642386993199),(1199,68727262248989),(1200,66524816007216),(1201,12953510062),(1202,9335043359741414219832),(1203,1139544862318485724),(1204,76472970792326687528386754),(1205,986406529451647123),(1206,1117027414004408500),(1208,463901001410535438),(1209,1139514067938639928),(1210,990912328639144083),(1212,517946946456313882),(1213,486447589735489583),(1214,76473745654669618575777965),(1215,6107389999),(1218,138553096110173),(1219,14698438810),(1221,1139544860908855483),(1222,1139531116342124698),(1225,118211594215559),(1226,1026942225505468620),(1228,14430126281),(1231,8523422703179806687386),(1232,1089987120784138406),(1233,8929070911221921120426),(1234,8634112159971199967296),(1238,968324503527170074),(1239,981878737481195666),(1240,9298280542513307254996),(1242,133603213631654),(1243,1094477526070542490),(1244,869297544030929050),(1245,1085497268139327537),(1247,8929260079450915225734),(1248,1121530462131003561),(1249,1139539913039519898),(1251,133605831188693),(1252,1094498968963555482),(1253,136905573990569),(1254,819750799357165583),(1256,1053963273782313164),(1257,68723839270941),(1258,65893393987040003142942866),(1259,34760565358550211042435099),(1260,50583642390587),(1261,1053958323832209555),(1262,58830046847005),(1263,58830449500202),(1264,134702725243050),(1265,213009),(1266,1135026962529230864),(1267,385050),(1268,1099011914909311159),(1269,6107627549),(1270,8634058116773456642074),(1272,8120926233),(1273,1810520),(1274,136355549724764),(1275,8389328925),(1276,8966176069101918019757),(1278,8389353560),(1279,8389353552),(1280,1974318),(1281,1121530462130856089),(1282,481918149437308975),(1283,1139516821147566234),(1284,1777756),(1285,481935191867539503),(1286,1139540462862344349),(1289,1121529913046130869),(1290,131951932678160),(1292,136902151168166),(1293,133050571571281),(1294,1139547611231781084),(1295,601707171482019217629267410998),(1296,1810649),(1297,1080992019110232231),(1299,851282596369686674),(1300,9335142501614171562171),(1301,9298276039463033012434),(1303,108807751447820059793752134),(1304,5369315345),(1305,2028404384168011874736454016057359),(1306,986403780672577675),(1307,1810512),(1308,869297544366366874),(1309,116005658124347),(1310,562985691509047338),(1311,118761684860942),(1312,35737819283481),(1313,102158438020457321854566470),(1316,517946946456313885),(1317,35738087735325),(1318,56630755123282),(1319,8966135553199758000274),(1320,9335151511563212128460),(1321,1842020080779804682),(1322,123617277192009961460531234),(1323,68726658129949),(1324,626472924366146514227314466984),(1325,123616539322239865447612450),(1326,11878801468),(1327,14362787992),(1329,626469297367214153663883133102),(1330,626468390156340608628134658222),(1331,824191721117523994),(1332,1139540462862344379),(1333,1139531665762771132),(1335,127008023134343),(1336,284756435575738605669514952710),(1337,15089796978751939297298),(1339,101167352111273),(1341,134697892724818),(1342,6107144206),(1343,2535588434585796994196948690468930),(1344,259998239548003133278107533346),(1345,76473524199153047258488986),(1346,1269777),(1347,56630687957006),(1349,120410079993883),(1350,481939041164943371),(1351,14497275987),(1353,68723839295536),(1354,68725584314397),(1355,824194469963718682),(1356,9335169527061367455956),(1357,118211594018951),(1358,14462706768234112671750),(1359,110016824859400576166346795),(1360,282280555275775397087943393298),(1361,262474421489161485400729468962),(1362,2454458794962264474872131665592386),(1363,481941791085092911),(1364,626472924476817990714052501698),(1365,9335079443521531822237),(1367,1094495670428213395),(1368,9335169527061367455961),(1371,1089990971155439762),(1373,7969898764532966391953),(1374,127008090284167),(1375,11677687867),(1376,6107512851),(1377,14942313105852398665794),(1378,112434676561689027271131220),(1379,1139544311555875029),(1380,9335169527061703000269),(1381,986391685037965469),(1382,5436432410),(1383,1085497268138287153),(1384,168229171830835),(1385,8389263437),(1386,1121530463137489065),(1387,102158511920029105136517204),(1388,58830449516621),(1389,7718191139),(1390,134706416558269),(1391,1089975025887764626),(1392,8929066404872709161106),(1393,1139544311555645621),(1394,846779546028187787),(1398,563016480049340476),(1401,1751936542622105610),(1402,120960977158219),(1403,626472622208523650349258932396),(1404,8486470648443270488198),(1405,73148646153823890047664332),(1406,1094477526137757862),(1407,8389263389),(1408,12415672380),(1409,8412710713539151020189),(1410,6493907013966452818012),(1411,118761685852295),(1412,1121502422705299632),(1413,517963990832963654),(1414,1139544862318362829),(1415,1089973376687325330),(1416,136904701567177),(1417,1139544311555612853),(1418,9187505488733838868674),(1420,9187505488733100589209),(1421,29922832695026112912244742),(1422,32989308600349),(1425,1121523865061171353),(1426,1049465720126505143),(1429,1139547610493149365),(1431,1121523865061089449),(1432,1139547609419415733),(1433,626472924513747514806054297794),(1435,517970588104065111),(1436,8892393620597372199057),(1438,139104597278893),(1439,6174728217),(1440,1139544311153000629),(1441,1121523865061171369),(1443,8412701700842472407194),(1444,9298280542513306992820),(1445,1094478076094898330),(1446,76171514204269013099806900),(1447,414381199000559645),(1448,58639839069354977142194310),(1449,35738087718941),(1450,720913),(1451,1116992773347090489),(1452,1058448728716075162),(1453,6715317473099744206902),(1454,72846266998810222017527872),(1455,66524816048153),(1456,15089733922307694616582),(1457,68727597441077),(1458,68725651284021),(1459,117269494144196338226946082),(1460,14942272563556993163270),(1461,1639378441399312428),(1462,35738154868761),(1463,35738087759897),(1464,122105197422654854925770786),(1465,102816485294234),(1466,1099011912359174291),(1467,100065222467638),(1469,133605831155925),(1470,981904030141407378),(1471,117660227665978),(1472,1121529913046163637),(1473,103366643761299),(1474,76472970792326687394119834),(1476,522480785270726711),(1478,1103514961828012178),(1479,119857236893723),(1480,35738154885145),(1481,8966135548799832473746),(1482,563013732276863021),(1484,126458267320454),(1485,1035948325248065670),(1486,1094498968963571890),(1487,1094498968963571893),(1488,16616688737389691836617105506075492358),(1489,73450582456316567458594962),(1490,8929066404873044705419),(1491,127005942538415),(1492,481917598943272998),(1493,73147133372170714242826386),(1496,2089335797133173826439968242941962),(1497,9335151499467107565724),(1498,15369437304),(1499,517946396499173414),(1501,1085473625619234989),(1502,15638126793),(1503,73148498426729119146459279),(1505,1139547611231699154),(1508,1089992620221554834),(1509,2535548808413768866215935795871778),(1510,1139531665762648237),(1511,8634058074443668545626),(1512,522480785875066930),(1513,9335174031210079281335),(1514,1135026965750415424),(1516,131953878859803),(1517,1425434),(1518,1425563),(1519,56630687907854),(1520,1080990360245190670),(1521,163425616307353245215308726278),(1522,1089970077414260850),(1523,564559297937638673671957897362),(1524,837768498281513018),(1527,9335169527061367193780),(1528,864790096045736000),(1530,753681),(1532,1035945574924869696),(1533,9335151511563211866284),(1534,76473487157030168680571050),(1535,995415378779332754),(1536,9335151508261589835914),(1537,9335106460720444039306),(1545,118211594281094),(1546,139104597016669),(1547,58829979648070),(1548,58829979648014),(1549,1094501167717834886),(1550,1053962723422060682),(1551,100617260753031),(1556,1139544862318100657),(1557,1974499),(1558,1139547611231781052),(1559,8486321992267675230262),(1560,995413179554291858),(1561,76473265980763713637466300),(1562,9187577558973266985127),(1563,66528238821432),(1564,108807751447820059793875016),(1565,1139531114798727325),(1566,1139516821147680944),(1567,914332989407846546),(1568,74962293209714411527602344),(1569,1139547610761617589),(1571,1139544862318485692),(1572,486447590205251631),(1573,9187577554575019221164),(1574,58830046847002),(1576,5906276435),(1577,990912328639144093),(1578,599232500292505206097327055048),(1580,139104060145757),(1581,7896075737998752981078),(1582,9187347846252058771629),(1583,517972787932479526),(1584,1121523865061171383),(1585,125906430140503),(1586,136353804386393),(1587,1135035757280059467),(1589,134704335896755),(1590,1049465171041706152),(1591,824239005419749462),(1592,1089954680358510679),(1593,1139516820946280621),(1595,1080994218401956011),(1601,8929061901823173083271),(1602,563013731270271005),(1603,517972787999858726),(1604,74960522106096258035064984),(1605,1139516820879220912),(1606,9298212957725321977899),(1609,57181517570086),(1612,1135033558256771143),(1619,121506437988496),(1623,1139543211641249949),(1625,522480785270988887),(1628,124806650757288),(1629,103366643826731),(1630,8412557571359201657000),(1633,1135041812513841332),(1634,1135040163111444597),(1635,463924643527843887),(1636,9150404784419448447030),(1637,1121502422705234089),(1639,1099011914909573335),(1640,15089733908563463725062),(1641,15089733908563195215882),(1642,990912328102273181),(1643,68915671624569631903293594),(1646,8154424767462272884882),(1647,5132063722038993922395282962063532),(1649,626472622208523650349258932401),(1650,120410617364555),(1651,8523422685585540047020),(1654,8120926295),(1656,1121521114201645228),(1657,1139513522210095258),(1658,1053941280395296874),(1660,1026919682631098536),(1662,1139544861982597307),(1663,119857236893710),(1664,1035911480870297639),(1665,1035926881885814886),(1666,1139547611231748280),(1667,130305751867434),(1668,9150620988537844391975),(1670,1094500068475199642),(1671,4966629423),(1672,56630687907887),(1673,136123914136696357036982884273683326713862),(1675,1121523315305357481),(1676,14942159963120948363279),(1677,2028404386283927211470834052063238),(1678,16711983320),(1679,1080969473349263407),(1680,70730646769417284110114830),(1681,138555110088899),(1683,1099011913835569335),(1684,3154329617),(1685,14942425704639981224002),(1686,15053106169082238533698),(1687,991305),(1688,127005942538375),(1690,14351864159359312551942),(1692,282280555275775397087943393307),(1693,68727262109756),(1696,133603012305043),(1698,963849490866233359),(1700,12470512453119216607250),(1702,270248417060904986),(1703,139102986346675),(1704,468430992672694347),(1708,15772336214),(1710,626471110018015262564363714617),(1711,544999330344738857),(1712,50033282474013),(1713,112434676557185976996626482),(1714,66524816048183),(1715,1139547611231649980),(1716,76473561128674390548431036),(1717,168797834445712715574075383027014320848930),(1718,15053083652733704405030),(1719,101713214709819),(1720,9150404801458388541468),(1721,265738769448411174),(1722,2515288684753397086542147658792966),(1723,13282196221657587449894),(1724,1135043460169924701),(1725,136904768421980),(1726,25841342136347),(1727,13429788190844796633130),(1728,544965794837422121),(1730,76473745650166568704188588),(1731,950361788171845811),(1733,1121523314298642585),(1734,14362001454),(1735,2434144198313054525625848377425954),(1737,544971292731105297),(1739,1269807),(1741,213003),(1742,101713214709789),(1743,9187527987488173162550),(1744,819750799357435930),(1745,517964540790104090),(1749,35738154819601),(1751,16107307089),(1753,136355549724761),(1754,136355548725335),(1755,1425423),(1757,9187577548526832779416),(1759,11878653994),(1760,1139547609419391129),(1761,50583642497083),(1763,16107618391),(1765,1139543211641512124),(1766,626470506071704371203474423965),(1768,8892357563211104788625),(1773,15369650290),(1775,1139543211641364653),(1776,9150404794861318799407),(1780,14563647517),(1781,7895909093814806519864),(1782,1135039057962213437),(1783,981870491076804751),(1784,131956026343451),(1785,9297978736459637071920),(1786,7181393949),(1788,15052993575241854238749),(1790,3154403342),(1791,1012665177679282903948303024157),(1792,12685090881),(1794,3959660558),(1796,481917599077490714),(1797,131953878859790),(1800,562999985562935343),(1802,2250768515762013560846),(1804,8121000024),(1807,12281389095),(1808,824194469158313998),(1811,119861130215514),(1812,16617195854582279560451134473835200518),(1813,6107537434),(1816,2535548816574497813508442351271970),(1818,8707655931444491026493),(1819,837769592356388891),(1820,14462634693044667039750),(1823,468430991934283823),(1824,56631426211878),(1826,64684505060910222651138134),(1830,131953476337832),(1831,72538648572195291275821096),(1833,1135035763588415581),(1834,9003105606937009922230),(1835,950362888019001491),(1836,76472970657206052846985384),(1841,1026919682966642856),(1842,481941788937347119),(1845,4243233079294842822703),(1848,1035934027435786268),(1849,1053948425945301020),(1851,9334921798841265389721),(1852,8634058113479082852399),(1856,76473745618639724662497469),(1858,9335151511563211907253),(1860,1094498966950027442),(1861,1080992565912002603),(1865,64079857665638975358959705),(1867,11207573551),(1875,131956831084615),(1877,131956026589231),(1881,14832050201),(1882,1139547609419407541),(1888,1116998820997300316),(1889,981890832175677456),(1892,138554572505181),(1893,963849490866233370),(1899,6789212565475876470904),(1900,626472924476817994559859818664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc40788051025 0xdbc0c3880b0a1a 0x4440a44187824a 0x17cc3e383090392) (w 0x30f20a4c33908a2 0x130c1368be701ba 0x2ecc0a4848f0bfa 0x2414388878115c6)) (q (w 0x49428981870672 0x90411d859e81bb 0x14442018405034a 0x1c2c3c085d315c6) (w 0x5260928339120a 0x172442e8821114d 0x139406e801b0292 0x1f1a06ec513030e))) (q (q (w 0x3720a4c33913aa 0x17c467e40dd8dca 0x6962d085950f8e 0xc3622885f30291) (w 0x130c47f8dbf1879 0x6a40e2830d091e 0x2ecc20283fd0b4a 0x69456386e50a22)) (q (w 0x193406e85cf0036 0x4940c385130672 0x13940c38ec101bb 0x3760c380dd0262) (w 0x2eca09ec2410279 0x1c2c3c089171cb2 0x49406e86130a26 0x69665c8ed8830f)))) (q (q (q (w 0x16b42388bb30682 0x1a644e582e1030e 0x144c09c84b51a3a 0x61e09280dd0c26) (w 0xd0465c83011395 0x144c3c08bb3067a 0x3740c3803f0c26 0x11c42d64187824a)) (q (w 0x2c543728bb30aca 0xce467e8905080a 0x184c2898187002e 0x19020c3c12501ba) (w 0xd0c4828b15177a 0x2414555850d0c26 0x144c06e81870686 0x172401940dd824a))) (q (q (w 0x12cc0e94187960e 0x2aac3fe8801030e 0xd1c27287f70e1a 0x22f20c3c0dd024a) (w 0x27a43c48b4b135e 0x22f20e9cc2b00aa 0x4e2170cb4b00ae 0x1adc0078afd05ae)) (q (w 0xb84330833d0682 0x494241879318de 0xcec288838d04d2 0x31ba180c0dd030e) (w 0x27a460f878905c2 0x120c180870b0ba6 0x3740c381d304d2 0x4842b08b9883a7))))) (q (q (q (q (w 0x1c006845100aa 0xbb202ac0dd03a6 0x12041c881d10cbe 0x22f448282e1183e) (w 0x15428683430f86 0x4940c382690676 0xd1c3de805581ba 0x61e26186be8243)) (q (w 0xb4a0e9c34113f1 0xb3415282d70012 0x14441c685cf030e 0xcec13486e50b9a) (w 0x48402a812503a6 0x48c5a5400981ba 0x37409080090686 0x2606e80fd024a))) (q (q (w 0xcf41a085991971 0x2f4c3c9814d05c2 0x1563098d2708a2 0x1c2c0e98cf10549) (w 0x1565e9826900aa 0x144a090c5cf0e15 0x49406e800900aa 0x201c24886368013)) (q (w 0x540f2877d06e2 0x17dc2ff800b0022 0x15641e837706ea 0xdfc05386530a21) (w 0x184c02a83810706 0xdd43f785590bee 0x261a3800906ee 0x2d0a02acb01174d)))) (q (q (q (w 0x15ec1728b4d0af6 0x19ca053c01702b6 0x16e41c880dd86ee 0x4964778a1d0c26) (w 0x21240c3c0d30fbd 0x1dac19187f883a7 0x45608a8986859b 0xb4e25184a70d95)) (q (w 0x148216bc1d517c9 0x15fa170c41d09d2 0x2fc33f42e5977a 0xc060848cd685db) (w 0x28623180a10d81 0x114011818d1741 0x4b410582090132 0x1c57c430d84fa))) (q (q (w 0xd84186835e8677 0xefc51182a8861b 0x12d416d84930c92 0xdbe1e4803a868f) (w 0x1c1436583b51589 0x86c10f82bf0d02 0x147c1af896507e6 0x20dc438864d0a46)) (q (w 0xc4422f84970f4a 0xdde23c84770cd2 0x155426381ff0b21 0xeb41da848b1486) (w 0x2d9c5b886d30d92 0xd742e482bd1102 0x148c28f835f07e6 0x2c5425b884f0e9e)))))) (q (q (q (q (q (w 0x169c1888377112a 0x259c44486650cd2 0x21c441c8873111e 0xe2c24b87a5106e) (w 0xdde23b847908be 0x51a1e4c0331031 0xaa4152818104ce 0xff621c84d2828f)) (q (w 0x1ff221ec5271115 0x9543fe4481860e 0x12ce37a85ae8923 0x12de0db81af1ae9) (w 0x1ce0e8805b00e5 0x130e0f181db05f9 0x227a107cb57041d 0x16c44e844c7810e))) (q (q (w 0x315422a45138b72 0x20c22acc61d08ab 0x19742f045618b8e 0x1ce03981ce8aff) (w 0x73e26c83cd0831 0x1f3a2c4c5df0c95 0x165669087f912e2 0x13bc26983d91c51)) (q (w 0x1eac1ce839509e2 0x179a1cac3d30f0e 0x164a1cec53f0a72 0xe52278c141028a) (w 0x10e43c3839d06d2 0x39121cac3d309e2 0xcdc185439d867e 0xccc19a878e866f)))) (q (q (q (w 0x1a6458c8dba89e3 0x168658c86988b33 0xd843b182b50acd 0x9c22b3c7d71246) (w 0x26c33d45ad815e 0x177e13c867a8b63 0x199a2f8c15f1b09 0x2a02329c33d13c2)) (q (w 0x23c41b0465d832a 0x35da11bc2371012 0x3847654673852a 0x4bc6c9871c8cf7) (w 0xb4c52a835c8d6f 0x1d8c0978741056a 0x1e3442284f909fa 0x162235fc7d7103a))) (q (q (w 0x162630e86691c02 0x4bc3b18dff1bf1 0x23c46328d2f06ba 0x1afc429858910a2) (w 0x1e34422821f0436 0x207c35d87bb103a 0x125c272884d108e 0x162442846bf86ae)) (q (w 0x1afc2b3896110a6 0x211c40f86bb0fae 0x148c24b852109ca 0x1626119841b109a) (w 0x5c0be871b18c9 0x316c42946bf987a 0x162440482450d7e 0x213407585210a46))))) (q (q (q (q (w 0x35144b845898836 0xc32386c5670d7f 0x1724424471180f2 0x1c7403c89710efb) (w 0x21343eb8219048a 0x212a122c2330f76 0x3ea3c4c84f1cd6 0x268a07dc93f0b8a)) (q (w 0x210c07d815f03ee 0x163c2c681a907a6 0x212c29380eb0b4e 0x171c42785c91092) (w 0x159c38e40fb909a 0x9144b8880900f2 0x214c07d85e10432 0x172442487890ad2))) (q (q (w 0x21342e387d70f76 0x194c36d40fb8466 0x81c03c81a90e3a 0x5c410c85d912e2) (w 0x137a122c5c91092 0x210c51b85678a62 0xf3420883d30816 0x9142f085a70b1a)) (q (w 0x317c29380eb01f6 0x15a442781711096 0x1eec2e488490f12 0x8cc42685c70fae) (w 0x281c1c3851681f7 0x19ec2018b47066e 0xf4c40488430ace 0x10540d48221079a)))) (q (q (q (w 0x1c7403c85970416 0x5c407d841b0b12 0x17242e388491096 0x213442387d701d6) (w 0x25ca07dc2330f76 0xd9415682e318ca 0x3ac19c878f0482 0x916426801710a2)) (q (w 0x4d42728bf50e39 0x16ec015893914d2 0x145e426801701d6 0x262c2fd8b751861) (w 0x914132861b19e6 0x3ac07d83390a2e 0x145e1e98590848b 0x162609680cf19a1))) (q (q (w 0x17161228d5d01f5 0x3ac3eb84311289 0x5c43c785c512aa 0x171c615884915c6) (w 0x1f5c11987bb0b92 0x202407580fb109a 0x14466e4233848a 0x17822e2c3090bfa)) (q (w 0x10c42e246538d76 0x1724615884902e2 0x19ac30c87bb11e2 0x16ec12f85cb185a) (w 0x21343eb82330682 0x8ce12280eb01f6 0x11c426b80ad08ad 0x10c64e98852848b))))))) (q (q (q (q (q (q (w 0x214c4788de90c89 0x240c10644578466 0x214415880870192 0x207442281890af6) (w 0x1d8a26bc84d0fae 0x135c278839d08ae 0xa742aa8025055a 0x1eec2fc81710492)) (q (w 0x172c61588491096 0x3ec3eb85c90b8e 0xe762b480eb109a 0x195c2a985870e6d) (w 0x171c424884b02e2 0x214c3eb84d78b92 0xc442b4884d0466 0x2134500839d0bfe))) (q (q (w 0x92465d8596873b 0x17244248171053a 0x172c38e87bb00ea 0xe7442687d7026a) (w 0xd9452f82ad01d6 0x8cc21844f1873a 0x1adc3b144319012 0x10c640487d70862)) (q (w 0x24ec38e812f1bd5 0x297a2c3c23310a6 0x10c647888510862 0x13c642684f11402) (w 0x154a2c3c58714bd 0x36c09445c58a4a 0x1d040848b0300d6 0x2df415a87630722)))) (q (q (q (w 0x1914404845708de 0x9b414e82ad1776 0x207c2fc85f70492 0x15e41ce88470fae) (w 0x3ec0758b810f1e 0x135a035c84d0af6 0x1f5c2b4870d06b2 0x2474426823310a6)) (q (w 0x18f45dd88090b0e 0x2e043c7806b0bfe 0x1f5c0b88d590e16 0x15cc2bd80eb01f6) (w 0x2804278891d109a 0x72c385406b909a 0x8b41328b81060e 0x8b62e28b8081b7))) (q (q (w 0x5c411686db0d7d 0x15cc48e80db0f76 0x15a407580fb0fae 0x21340358219073a) (w 0x6a445d877c81b7 0x8ec3c78265060e 0x213407d87d70862 0x68c10c839d01d6)) (q (w 0x6a075c0db00d6 0x86406d80eb046e 0x159a035c84d00d6 0x13ac2248843079a) (w 0x1e4210852109ca 0x4bc52f40db8e3a 0x8846a2820a81d7 0x1f5c0b880eb0e3a))))) (q (q (q (q (w 0xab46bd88f081d7 0x3ac3b184fd13a6 0x1ac11988531012 0x1ac07680da80d7) (w 0x2512035c23310a6 0x57c2e38c2b1d12 0x1ac3be40db84ca 0x1e7a035cd8d109a)) (q (w 0x3ae3ec87e10872 0x27423080430d81 0x747158b4f13b2 0x147c1d980e7025a) (w 0x6bc4a340ed8a42 0x4b417e8041003a 0x126424d86ca81f7 0x3bc18b82fc845b))) (q (q (w 0x8de30086548467 0xe7621184251201 0x108e26c8c3f09b9 0x221c6d783d31461) (w 0x304c42644258e52 0x149c2f6842f0872 0x4342e7885d110e 0x22f43738249111e)) (q (w 0x60c43f8b83060e 0x10c60c0883516a2 0x2fec373828d1261 0x72c0df8cf90392) (w 0x6040bd886f0862 0xcf41a08e4c8863 0x10c60bd843108af 0x32f4726828b0549)))) (q (q (q (w 0xa92237c17b10de 0x10c444983031b3a 0xcfc3b78335102a 0x1114131433f88de) (w 0xd7415682a50492 0xcfc4db85cf0622 0x11bc19a81e9102a 0x2d4219fc4310306)) (q (w 0x11be19f8181106a 0x133c1c987bf1099 0x221c2798c5f1b46 0x41442e85cf0ede) (w 0x59c05586e7021a 0x11bc070889310fe 0x22f40c1888f0302 0x1b9a26bc431067e))) (q (q (w 0x135a080c101020a 0xcfc0df8307037e 0x22446628c84820b 0xa34167881516ea) (w 0x51c3b788930596 0x1b9c085885d09e6 0x41465e8e4d121e 0x224c0bd886f106a)) (q (w 0x4043b7833f0862 0xaa4082c18108de 0xa361ae8814828f 0xab414682d501f9) (w 0x2132146c1470622 0x21744df83d307fa 0x2d4444380e1021a 0x223c41a85d10b9e)))))) (q (q (q (q (q (w 0x4140068005136a 0x286407e428d851a 0x98a19fc1050597 0x255457b43fd99c6) (w 0x51c156881504c2 0x173c2e8833f04c6 0x10c61248105136a 0xff4070847f042d)) (q (w 0x10c40df83410616 0x26d42e885cf04c6 0xff61308249020a 0x22c1858a850e51) (w 0x8641ae82170622 0xab419f881506c2 0xff416c8e4d037e 0x99c3738261028e))) (q (q (w 0x4141558105051a 0x4161ca885c8117 0x1faa0a3cb0b1c4d 0x1ff2146c801056e) (w 0xbfa19fc85d01f2 0x2ea444443fd84aa 0x346c09644318ffe 0x33c15782b3062a)) (q (w 0x19e2237c36106be 0x4ac57982fb0626 0x1f4041847f87c2 0xd8423783150566) (w 0xbc41ae446f86be 0x135e0c58193053a 0x307226cc1310ee1 0x13c6006810b13b6)))) (q (q (q (w 0x37a279c50919a9 0xba447084590152 0xe1c1c280371632 0x2ac6f740378afa) (w 0x159e1e68a8a88b3 0x55e0ab8c6d0129 0x217c2b9cbd110b5 0x161e5e8876c8afb)) (q (w 0x15f62f584390af9 0xd7a22dc47308b5 0x1912239c8151bda 0x2d2222dcab708b6) (w 0x11122e2c2d90af6 0xb642e282a919ce 0x111613082690f36 0x33e22e2c4eb1b85))) (q (q (w 0x20d22fbc19b1282 0x187c74246198b92 0xbe01789b48c7b 0x7a42fb8cb91211) (w 0xa2c0cd8269136e 0x9a415282ab1696 0x20445e888168337 0x57c5fe41e99026)) (q (w 0x19ee2828ac88bef 0x170a35bc1350e55 0x35a235fcc770bee 0x122a36dc3870c3a) (w 0x1f4041840f009e 0x1c9a207cdf90f62 0x20c411088870ca6 0xe1c2238b848ca7))))) (q (q (q (q (w 0x17d628285f48e1b 0x1c761c88b15160d 0xc604a80310271 0x36a3a0c3431595) (w 0x1c5cd40db8b96 0x1b6e1c786da8ec7 0x16232fc3850cbd 0xe3c3864059801a)) (q (w 0x1df64828c328e1b 0x1972353c1410d4d 0x57401b465d8a76 0x170635f85c0806f) (w 0x51a050c36d0141 0xdb402741478906 0xdb60a084b6809f 0x156225bc2190ca5))) (q (q (w 0xb6415445598c76 0xe0c36d417f82fe 0xce31480328707 0xda329c3890cbd) (w 0xb3c52c403786fe 0x12de43584b686ff 0x14522acc6130ab1 0x9142fd465f896a)) (q (w 0x1afe19c83091316 0xcf61a0833d1971 0xe4433484051859 0x184c2bb8575067a) (w 0x15de29d8552867b 0x2d0236dc3211729 0x24142cf4345868a 0xb54312459f8672)))) (q (q (q (w 0x594151462581fa 0xb543148bb51dae 0x17441bf416581fa 0x592151c0fd02b6) (w 0x3f462e8b090666 0x59453b89628f13 0xb545848c8b0692 0xa8c0b2478d81fa)) (q (w 0x189407e82d518e6 0x3502151c9630f1a 0x60437380fd05aa 0x84a312c9630596) (w 0x18941f48c35051e 0xa8c16589630ba2 0x642109c0fd05aa 0xb54308815b05ca))) (q (q (w 0x2e620c8c2a301fa 0xb2e1098005089a 0x9e42e80270849 0xb9643f8a871099) (w 0x9c17282cb0321 0x9e3948daf00ee 0x258c0bd82350f11 0x9c07e82d50552)) (q (w 0x12f4459805c8323 0x2541e1889d116a 0x18c0ab8c6106de 0x18440b28615042a) (w 0x2ed461a817b051e 0x4400282a30c52 0x2c2410980890322 0xb5411a81350266)))))))) (q (q (q (q (q (q (q (w 0xd4a02ec02701fa 0x17429782170382 0x8d40448b090266 0x9c10982a301fa) (w 0x9e41489630322 0x9a02ec3111409 0x15f448f4027915a 0x353c3cd40638bd6)) (q (w 0x1d0c06187d88113 0x55e383886281fb 0xe20b2c067045d 0x135201cc0df026a) (w 0x11ec09641918686 0x2c5459741c199fe 0x85663388628427 0x2a82117c0c30fc5))) (q (q (w 0x7dc3cd423588c2 0xa3e48b8d67143a 0x2052146c28d0f9d 0x1d32151c7e310ee) (w 0x13b407642cb8262 0x1f9c061875081db 0x7dc50e42d58c6e 0xadc46f41f79ace)) (q (w 0x2e421a9c86105cb 0x4d438f436f8632 0xfa6472865c8787 0x138a212c2c106c1) (w 0xf0223dc4df1792 0x1aa1e0c095025e 0x123a26ac52b004e 0xe6c0c3452b896a)))) (q (q (q (w 0x107c696452f8916 0x19e22bec51f0a46 0x64c32d8b6503c2 0x1a9a308c35f06ba) (w 0xbe4022861583ae 0x77c08f462585f6 0x1b2c3428681016a 0x145426a40b586fa)) (q (w 0x272a08fc497093a 0x38dc3ec41df8c26 0x1a160ef81a48cb7 0x21b44198d1f0619) (w 0xd72353c8150f42 0x24642f547078546 0x34c23c4c4391b46 0x1c60d478d85b6))) (q (q (w 0x12be2f184ae8f27 0xacc5b38d730cf1 0x1fc2cb479f855e 0xfd42c641b18362) (w 0x6342a947bb87da 0xa2c0d24197832e 0x359c34c81df1a3a 0x77e2858696834b)) (q (w 0x28141038295119d 0x1912145c3190366 0x2f4c1a846979caa 0xd4658981f71ace) (w 0x1ef63fd85270ff1 0x1d3a3dfcc2f0fc1 0x1f5e3f287c38186 0x22ea402cdc700d5))))) (q (q (q (q (w 0x1bcc2b848078366 0x165c2c58cc69013 0x6f2407c39b0832 0x113454d481d8d52) (w 0x6960fb81a49043 0x277c022839f0d81 0x1eec1d6843f086a 0x1eac2938c4d0832)) (q (w 0x148221fc3d31832 0x184c2cc46c1883e 0x69e0d383ca8b33 0x134a1e5c2db0551) (w 0x1caa414c43901f2 0x1c42417c8370e22 0xcb43b547118442 0x23bc0444843910a))) (q (q (w 0x21c46598844908f 0x211629f853910aa 0x2162428c0071905 0x86471a48539c22) (w 0x66a43bc36106ba 0x9a40f28a4f015a 0x226e337849283cb 0xd7428f862f1a75)) (q (w 0xce472b8148913b 0x228e7408c4a8293 0x2f0c2fc8451144d 0x1e722fccd670c26) (w 0x22960a0814513be 0x1e943408a5516d9 0x2dbc68d48a790e2 0x139409d86909153)))) (q (q (q (w 0x213c3a781310a42 0x1f9450d80d30186 0x1f5a348c7c9004e 0x22b609a87d7804e) (w 0x30c3f246918d22 0x19e245bc0271163 0x8341048169043a 0x3945d58af30352)) (q (w 0x21c441b87a5025a 0x1d43b880270fca 0x1d3c09a81310e56 0x9c413a87c9116e) (w 0x1caa348c0270d22 0x3843e488ad1a52 0x34a435b46918d22 0x172444746b78f92))) (q (q (w 0x9c3f285971102 0xc3c0d4872b00ea 0x1adc07087c9026a 0x28e203ac7d70d22) (w 0x381426c46918212 0x1ffc04388b70e9e 0xfa203ac7c900ea 0xa040ee846b076a)) (q (w 0xd741b086370c72 0x1e9428f852307e6 0x1d440b82c5106e 0x10741f444d98952) (w 0xa040ee846b076a 0xd8431b86390a46 0x20dc3d2835d0a3a 0x1d3c2548817058a)))))) (q (q (q (q (q (w 0xfa626c874e858b 0x16ac5b884250d01 0x20dc3d2892716ca 0x1d440b87c910e2) (w 0x1a042bd82d68953 0xb0415e86491662 0xb0643887a5055a 0x2ec1f380610251)) (q (w 0x373409d8cd5070a 0xc943b881090a12 0xc445b8838304ea 0x225c160835d06c2) (w 0xb4c36488890952 0x128c253841d0b8e 0x1e9428f8521092e 0x20e44398871106e))) (q (q (w 0x1d440b874f0f92 0x2ee1f4888f112a 0x1d3c05d8b3f109d 0xd8416088968177) (w 0xb4c3648b710952 0x1f2443888370f4a 0x125c44a8075102e 0x1642160c4a70946)) (q (w 0x6cc16083ed07ea 0x14845b785c71112 0x223c05d87ff0a3e 0x1d440b874f0f92) (w 0x21c51f40bb87d2 0x31c428c884f0f92 0x1f92160c0bb092e 0x29041b084311c3e)))) (q (q (q (w 0xb5e3e48075102e 0x2f921c1c3590dd1 0x249444b8eb5195e 0x14d41c1835d11be) (w 0xbbc40b88710fca 0x2c6c02185908863 0x35dc129801d077a 0x5c414e859711be)) (q (w 0x22043778431056a 0x86c10f85c90d1e 0x225443887a505ae 0x2dbc44481b305de) (w 0x94e03a88170f92 0x237c1888dcb112d 0xe0a218c81706ba 0x86c10f8431056a))) (q (q (w 0x6cc03a881710e2 0x225a1c1c7c91112 0x2a4c18889251b9a 0x2c54258838306be) (w 0x205c41c8873095a 0xb5a218c2ef00ea 0xddc57d42d785de 0xdde03a88170f92)) (q (w 0x225c18c860911bd 0x86c10f838306ee 0x6cc129843105ae 0x222440b889510e2) (w 0x15f2129c7c900ea 0x205c4388837114e 0x205c3e4821f0436 0x84c45842d780ea))))) (q (q (q (q (w 0x16e42178a4d109e 0x2f942bd85e10a26 0xb5c44b869f1bbe 0x21cc10c85c91102) (w 0x94c3ff88951072 0x1394291841b07e6 0xab474b82a884a7 0x94c52083610fca)) (q (w 0x1d3c40b80bb0582 0x171c3e4807507d2 0x295416940bb911e 0x25f42f0425393fa) (w 0x187460a42c18b76 0xb0420d86bb0a42 0x87c1888253112e 0xd841ae8be50432))) (q (q (w 0x1e9415682cf05b2 0x20e44398871106e 0x94e03a88170f92 0x128c63884a71a71) (w 0x222428f87ab189a 0x16ec33585c709ca 0x217c170887117ca 0x324a160c74f0176)) (q (w 0x145c427857103fe 0x1a542d382130dde 0x107c44085e11b96 0x172435d84e509ce) (w 0x222430e851f0a46 0x14d42e38643092e 0x21cc43888370af6 0x86444a82e11072)))) (q (q (q (w 0x1d440b87c9043e 0x13b44bd832e8427 0x125c623851f1112 0x9d475a861f077a) (w 0x1e9418882130582 0xb1444a825310e2 0x217c3e187e505c2 0x86c44b874f0176)) (q (w 0x1d440b87c9043e 0x148c2738ac28427 0x2dc434082d30a3e 0x87c109835d057a) (w 0x21c441b87a50436 0x205c3a787c905c2 0x84e03a80bb10be 0xb063e481d90c4d))) (q (q (w 0x148c273841f0d95 0xb3e17082d30a3e 0x1f2410d82c106bd 0x84a160c075102e) (w 0xaf41b0835d14aa 0x21c416787a50d02 0xb8412982c1106e 0x1f94162889510be)) (q (w 0x205c3a780bb0f86 0x87c21240bb80ea 0x84c05d888e8427 0x1d440b874f0f92) (w 0x21c43d2882e8177 0x1d440b872b0442 0x2ee05d87c904a7 0xc9402f42c1825e))))))) (q (q (q (q (q (q (w 0x37e45b886830166 0x334433e86710d96 0x10541d68025083a 0x26410d80871a1e) (w 0x11a405a405f81ca 0x2ce5b2832d0cb2 0x2d6106858b0aad 0x1f941ae82ad1d25)) (q (w 0x2d45d88171064a 0x172401a88891102 0x2cc44b88f50b8e 0x1484360841d0816) (w 0x138c27284710a3e 0x217c02f83cd09be 0xb043b880e901ca 0x86c10f80e10132))) (q (q (w 0x1e94043830d025a 0x20e44398871106e 0x1d440b80d90f92 0x94c447808f0176) (w 0x167433540358f92 0x1d618c82fc80bf 0x23e22484cb17e9 0x85a059c4e512c9)) (q (w 0xbb416940b58352 0x223c2e580348177 0x6040c18032806b 0x60e316835c8303) (w 0x275a129c4e519d9 0x10dc2f642c1879a 0x1bdc33886c304a2 0x6542d783bd0dea)))) (q (q (q (w 0xec4021802103c2 0xfc4643820d040e 0x256a010c5270b26 0x83c1ae42518646) (w 0xb5e18c852c858b 0x2402176c077147d 0xd2191c4e709d2 0x7fc17c403f807e)) (q (w 0x2f2a1bbc255176e 0x2c540d043838366 0xd20d0c5070a06 0xaec01a43e9973a) (w 0x109666f8bfa8577 0x297a218c0770e29 0x17cc4c54437804e 0x172c4024245848a))) (q (q (w 0xb9c21b4449804e 0xd940af81ed17de 0x9c19c85f703ce 0x79c3098c8888e3) (w 0x128e19c802711ba 0x29a46b381c71911 0x71e0ac8339004e 0x9c1568c3700d5)) (q (w 0x17fc129898a894f 0x129e013806b094e 0x129c254c0d30fcd 0x129e013806b05ce) (w 0x26e407080271b41 0x4d42538c3d03ce 0x79e224802700d6 0xac11c8ca7038d))))) (q (q (q (q (w 0x128c4dc8449187a 0x2c120e3c47103ce 0x1b9408884590076 0x30b40fc84e506c6) (w 0xbac6b38123026e 0x71c4dc815902be 0x11c40f384a3060e 0x190201dc0270672)) (q (w 0xec280833d1412 0x1c2c06e84e5120a 0x9145e186130eb2 0x5640af82eb1ace) (w 0x128c18381c71372 0x9c19c847103ce 0x186c13286be8077 0x48e2e487e28223))) (q (q (w 0x371a0e3c44917b9 0x11dc01c41e7804e 0x1cc00285110dca 0x33f462385b90b6e) (w 0x2240888289050e 0x24340f38241027a 0x1c6c61e81c7140e 0x112401d84370262)) (q (w 0x9c0358339120a 0x1ce3768d768077 0xd2044c569190d 0x1b3401541118bfa) (w 0x5c013815f02b2 0x4f619c89448057 0x123a0e3c5e317dd 0x174a0a4c03b0292)))) (q (q (q (w 0x93c17d41f983fa 0xa0c1b242398636 0x9964718034848b 0xd2143cb151661) (w 0x3064430433d8d2e 0x1e4c01a43639116 0x2054246835e886f 0x179426744498ffa)) (q (w 0x414449445985f6 0x7841234105910e 0x13540f2806a88e3 0xec2da828683cb) (w 0xb7c0b1863d1886 0x11362268034850f 0xd2139c5e304e5 0x178c31144778bf6))) (q (q (w 0x129e46480348947 0x9c2265c5ef0069 0x184c01a42718bc6 0x114e229803489b3) (w 0xd2228c4510069 0x9a401a45138be6 0x9b6136803484d3 0x14ca135c26b0069)) (q (w 0x178c4b645178bc6 0x14b62f189b08a3b 0xd2299c9c90069 0x287401a45719456) (w 0x174e2f18a988b6f 0xd22f2cac70069 0x271c01a40b98172 0x17ce55480348bdf)))))) (q (q (q (q (q (w 0xd22fdc5e31451 0x2a0c01a45bd8b7a 0x18262f18ab08bfb 0xd2309c5e31591) (w 0x2abc01a461b96f6 0x188e5d180348c3f 0x2c3a313cb9f0069 0x2e0401a463d8bc6)) (q (w 0x1a0e2f18baa8c87 0x2efa347c5e31749 0x287c01a46978bc6 0x1afe2f18adc8d6f) (w 0xd2360c9170069 0x333c01a45158a2a 0x1b362f1887a8d87 0x331211fc5e3047d))) (q (q (w 0x27a401a46f78bc6 0x1cae61680348e37 0x2bda3a7cd230069 0x178c0cc47598bc6) (w 0x1dc668280348333 0xd23c9cb930069 0x343401a43bb8776 0x1f0e57180348f4b)) (q (w 0xd23e4ca130069 0x1a6401a47d79ace 0x1f964a880348d33 0x45a3ffc5e31345) (w 0x178c46a41178bc6 0x18862f18620902f 0x5f2417c5e311ad 0x178c131417d8bc6)))) (q (q (q (w 0x19ee2f1867a84c7 0x26fa41bc5e31341 0x14401a48398bc6 0x26004803480a3) (w 0xd20cec19d0069 0x178c56f484f9166 0x20ae415803490bf 0x29a0e1c1c30069)) (q (w 0x178c0bb40a78bc6 0x158e2f1856282ef 0xd222ac5e308a9 0x2f0c01a401f803e) (w 0x37606e803490e3 0xd2439c91b0069 0x178c5c64125824a 0x22062f18cc290f7))) (q (q (w 0xd22d0c5a10069 0x178c01b40db81b6 0x17062f185c0806f 0x116a444c5e31691) (w 0x178c0f4445b8bc6 0x66e0cd803483d3 0x2ada447c5e315c1 0x197c01a48958bc6)) (q (w 0x225e48580348cbf 0xd22fac5e30be9 0x178c2fb402f805e 0x11ee2f1847a8bef) (w 0xd20fbc1f70069 0x1a1401a41918322 0xd161a280348d0b 0xd2147c28f0069))))) (q (q (q (q (w 0x17e401a411f823e 0x77e0ef80348bf3 0x18a2ccc5990069 0x178c42240638bc6) (w 0x21462f18850908b 0x16b20d2c1a50069 0xf9401a45ad8bc6 0xd461a8803487cb)) (q (w 0xd2410c8210069 0x178c21241a18342 0x178e30b8034884b 0x1ff201ac1e50069) (w 0x12e455d41e5891a 0x185e2ff8658891b 0x229e118822b001d 0x2182456c5270b1d))) (q (q (w 0x317c3fc48b1893a 0xa042f548b38ff6 0x1dca45bc24f140a 0x56c1bf48bd9ac2) (w 0x1fe473587ce86ff 0x9540f448c18ff6 0x39ac3e848c98fa2 0x3822468c8111026)) (q (w 0x27dc3f448d584aa 0x23662e587e291af 0x29a246dcde90eb5 0x299246ec33914c6) (w 0x17ec34f813b04e2 0x238e3ee87d5162a 0x1f8a473c5b90fc5 0x148c1af841b1376)))) (q (q (q (w 0xc4447386650c76 0x9c446e87d111c6 0x1a7c24b813b0bf6 0x4ee3ee87d5162a) (w 0x125c09d89eb0fb1 0x235c3ad88d91442 0x1f8a09dc75b092e 0x57c4a285fb8b8e)) (q (w 0xce44c5851d0512 0x259228ec8db0fd2 0x1f543ee88ab041e 0x1a7e3e887e7092e) (w 0x1fa434f86130fc5 0x236409d851d11b6 0x19ec3ec413b9442 0x1f3c119851d8fc6))) (q (q (w 0xaf410d83bc8467 0xd745a98213115a 0xc5c3bd85c90fbe 0x24c3f083eb0f9e) (w 0x12d439c87e30036 0x24c3f4875b0466 0x8ce2fd801b0276 0x147628f84ed0a39)) (q (w 0xb12119c8d90465 0x1f543ee8b151156 0x1f3c3ad831706ae 0x236c11942c58276) (w 0xe140934233858a 0x18144728d50824f 0x22b456b858d035e 0x1b543bd87df0f7e))))))))) (q (q (q (q (q (q (q (q (w 0x160c3e987db06fa 0x125c29184830246 0x17ec3f042c58756 0x1efa162c2c50c27) (w 0x1f84528858d0b92 0x111c4b483cd0bf6 0x49c162839108f2 0x13dc3ec86090b4e)) (q (w 0x1fa427284ed09f6 0x1f743f389f70a3e 0x4ec3e784970faa 0x1f8a162c75b01b2) (w 0x125c4fb87e9002e 0xb143ad82330fa2 0x94627e82508467 0x1f9c128851d0fd1))) (q (q (w 0x8cc39c88ab096a 0x1f543ee813b0f9e 0x103a09dc75b092e 0x1f4c3bd87db1a5e) (w 0x1ac3f3852309f6 0x8ce24b875b0276 0x17243ef87bf1871 0x1f8c09d806b0fb6)) (q (w 0x107c36486f10c52 0x13dc27d87d30fb6 0x148c3f182330b8e 0x4ee504875b092e) (w 0x125c3f3820f07f1 0x3dc029812c8467 0x147c1d683230ce2 0x14e06580d10a46)))) (q (q (q (w 0x296c1b04147828e 0x60c31686cb062a 0x164a0c1c6030c0a 0x6c2a880930816) (w 0x172c3f087bf0ad2 0x17242e385e10fbe 0x125c291841b0fc6 0x27442e3842a8127)) (q (w 0x213c1dd844d07f6 0xb161ee884e84a3 0x8b41af82231bfd 0x1ea43b988190e5a) (w 0x147c24e883b10ea 0x220c043880e8777 0xa4c035888b0f96 0x33b42e485cb0b8e))) (q (q (w 0x102e272829300d6 0x584205844d1329 0x14426e440b8a0a 0x2fe4245440f8f26) (w 0xa4c0358637056e 0x10ae149806b093a 0xd743cf80850ce1 0x20044a681b1019a)) (q (w 0x222c4418d091032 0xa4c41d88750f52 0x172c00d806b0856 0x103c217844d0526) (w 0xd2418885c71856 0xa4c6ef8b3d0bfe 0x17242dd840b0cd6 0x15e459985e08817))))) (q (q (q (q (w 0x3740f7878b081f 0x7dc26c872b0a0a 0x102e2dd81610816 0x16ec0b0840f11e9) (w 0x1fba207c25f03de 0xd0420787611492 0x1424205825f0622 0x1bbc2428ad684bf)) (q (w 0x11841be86950daa 0x147c1d985e70f76 0x158441685210a4e 0x18a41b388270c32) (w 0x1c64156887686cf 0x8f473181f10c92 0x148420d84210bc2 0x15e40b0815902be))) (q (q (w 0x17fc1b388f503e3 0x58426284e504be 0x2824205817d0b76 0x10a459c425f89ca) (w 0x1384070897886cf 0x103e1ba83730fde 0x17ac070842f1709 0x6c460825512f2)) (q (w 0xa4c2b485790b96 0x171c20785ff02c2 0x19ac1888b3d0b92 0x102c12f8ddf0b76) (w 0xd7c50284b68853 0x10ae14982551192 0x10ac3f58dab0e2d 0x178435d85cb0036)))) (q (q (q (w 0x18742e3840f0852 0xc442e481ef0bfe 0x97c3358ddf167a 0x102c0be85bb02c2) (w 0x97e146835c83df 0x255411f440f8fd6 0x35c2214c40b03de 0xa4c4bc842901ce)) (q (w 0x7bc11f834f0622 0x29243af44298816 0xd3c188817d0852 0x103c20581ef047e) (w 0xd04188817d0526 0x7be20581ef047e 0x71a205c34f047d 0x3102207c15f0682))) (q (q (w 0x109e28886e5084e 0x20b43f785271711 0x7c2214c6190ac2 0x164a0f8c0170b76) (w 0x313429380e108ba 0x20b4214827107a6 0x2aac00a88230ac2 0x172433385ff03e2)) (q (w 0x1cac0b0815f0526 0x13940f7834f0b76 0x32bc2728a09195e 0x1aa205c40b03e3) (w 0x19ac2728ced0012 0x7bc1a785bb0816 0x38fc03544298526 0xa4c1b380090ad2)))))) (q (q (q (q (q (w 0xabc403832e86cf 0x1cb449d82210446 0x220c6e683671bc2 0x1ea441e88191116) (w 0x172c00d842910ea 0x7540b082930c9a 0x77c0f8811903de 0xd3c2dd840b0cd6)) (q (w 0xae01585c70b92 0x31020efc3810a21 0x11f40ef86e50efa 0x16ec0ac866b0cce) (w 0x7bc1a4823b002e 0x22f443041df8056 0x1bcc3398d6283e3 0xacc34986810e02))) (q (q (w 0x80421f4221855e 0x13942e5801b13be 0xd841ae83110cd6 0x1dfc3fd87f30442) (w 0x75432687f50fda 0x363a111c1ef0b76 0x15dc0b8823b843e 0xd842e5801b02e2)) (q (w 0xa542bb434983aa 0x50c12683490442 0xd0433385ff0bd2 0x16ec0ea864d0446) (w 0x18ec2ac848e8447 0x1ac10384b70af2 0x5c42fb87890352 0x13942ff861d0036)))) (q (q (q (w 0xd0433586670b96 0x88c29387bd10b6 0x171c31485bb0526 0x6a43ff422383de) (w 0xd04293881313be 0x88c40587eb1026 0x77c0af82930b8e 0xd743f5422383de)) (q (w 0x8fc207828d0622 0x277442c423f8b76 0x1dac1a0866b09ca 0x171c11187f910fa) (w 0xac2dd8293047e 0x25e2111c1ef03be 0x1cc43b58811062e 0x171c5e78220847f))) (q (q (w 0xadc077814110aa 0xc5c3d3897905f2 0x8fc12a81d50c9a 0x7bc01581df0446) (w 0x199c2ff88c8852b 0x3bc4bc83110b8e 0x16ec14982951016 0x3be11181ef03be)) (q (w 0x161a14ac5270ed9 0x16ec33385ff0b8e 0xadc14a82208693 0xd24188835d0b8e) (w 0x3bc3aa875f0ece 0x19341118255047e 0x7bc0ef802b03aa 0xadc31a40ef8b92))))) (q (q (q (q (w 0x147c24b833c8447 0x139426c823f9856 0x7bc5c7429583ee 0x253c1ae433d8056) (w 0x6c2e3893507a2 0xcf619e81df0b96 0x139426c82ef047d 0x3bc149833d03ee)) (q (w 0x17bc11e8426847f 0x2fd41a0866b0e32 0x16ec0ac87eb0b0a 0x297424f433d9856) (w 0x1b942f785810a22 0xd246ef825e8693 0xa4c2e48c2b067a 0x77c01581ef02b2))) (q (q (w 0x1aa11fc23f01de 0xa5212fc0090776 0xa4c11f872b0682 0x97a11fc0ef0b76) (w 0x8641f584e503aa 0x31040ef823d0526 0x199c23e85110806 0x19ac0f786e502b2)) (q (w 0x8fc188872b0056 0x1f62015c0ef0b76 0x1e92077c7cf1172 0x252028c62300a2) (w 0x10843f187151ba2 0x113424a41df8fba 0x13945048514847b 0x10040ef8522847f)))) (q (q (q (w 0x125c30d88b50722 0x208428a83a50052 0x137411e810d0d6e 0x189c028823f109e) (w 0x11343ee87d507d2 0x77c61587e283bf 0x2c6458a8a5e83bf 0x2a9211ec7d50fba)) (q (w 0x13d46648633076a 0xfcc24b87d30fb6 0x4cc5bb423f8fce 0x125c291813b04bf) (w 0xed40c18764852b 0x18e431b819503ba 0x1ce4107854f16be 0x1f440a3806b1156))) (q (q (w 0x27f427487e7052a 0x1f6428f8523047a 0x1f4c3bd87db092e 0x4ec08c87dd0faa) (w 0x18e41da86de828f 0x1f6c119820f1296 0xfcc09d81190fa6 0x1f9c24b851f0a46)) (q (w 0x1f743ea88ab04be 0x8f40a384c50276 0x2dda0a3c4970a46 0x4ec0a384bf025e) (w 0x51e11e84970a46 0xd3426082430125 0x1f8c65785b90cd6 0x1c540a3813b0a1a))))))) (q (q (q (q (q (q (w 0x24e3f4849716aa 0x1f541c58dcd0fc5 0x24c1a187dd070a 0x24e0a387e90276) (w 0x1b5456b8527047d 0x1f9c31983b506fa 0x1f4c1f587db0a46 0x27f4664851f09ea)) (q (w 0x51c25d8483092e 0x1efa0c1c0930c26 0x8ce3f185c70246 0x1f84091864f0fbd) (w 0x1bc411981830c52 0x107c1be86d51a56 0x13d43ed852313fa 0xfac04984970a3e))) (q (q (w 0x10220c1c7d3028e 0x1a40c183dd0b66 0x106c3f184210e2a 0x147c29187d909ca) (w 0x51c09d849713fa 0xab41ad40938126 0xd740708a668277 0xa741568c62828f)) (q (w 0x6c6818171149a 0x1f743c785cb0b92 0x1c6c3618249085e 0x15040b188971bb6) (w 0x60e0b0854702ba 0x6a42c984110b2d 0x25141aa8109111e 0xa4c0b8827118be)))) (q (q (q (w 0x149c00d816102c6 0x3804152423390d6 0x58c0ae8bf1128a 0x2884296423d82c2) (w 0x17a421786cd13a2 0x1f7411e82490bda 0x340c27885270466 0x171c2e585c910d6)) (q (w 0x60c2a1838f071a 0x60e0b1816102ba 0x1e5429b8087087d 0x60c42b84eb104a) (w 0x58c0b0815d0f5e 0x21aa0c1c5cb0036 0x219a0c1c1830b8e 0x2ed20c1c1830b92))) (q (q (w 0x5c414e88cd055a 0x172c00d85c91a06 0x5840b1815d17e2 0x225c38d82490fba) (w 0x60e2a385410306 0x5845f8813b102d 0x28f209dc16302ba 0x4ec119c8970492)) (q (w 0x2fc418c828b0fba 0x6cc0b0816302ba 0x2fc209dc01b0fee 0x5840b1815d0466) (w 0x2532119c7f70366 0x2dc45d8867d0106 0x164c04f824f008e 0x8cc2938a05126a))))) (q (q (q (q (w 0x340c0d9813b0436 0x6c2e385c910d6 0x60c3fb83190b96 0x20943ca85370f5e) (w 0x5840b1815d17e2 0xd7c56785208277 0x139418885450a86 0x2fc409d890511de)) (q (w 0x4ee0b0816302ba 0x21ba0c1c2db11c1 0x8644b8413b8276 0x1c8c21680790bc2) (w 0x15142a1838d0712 0x340c09d80270fba 0x58c0b0815d0b92 0x1e643785cb0f82))) (q (q (w 0x1e603c81350275 0x1e409d80270741 0x4ee497889880f3 0x1c7a0aec4d90ac9) (w 0x20020b0c71703ea 0x353c137416383e2 0x7d62bd88e083e3 0x22aa119c0790721)) (q (w 0x1e447a423d80f2 0x3e03c800e847f 0x1dda121c0791629 0x1e42f9425f80f2) (w 0xa2e03c85bc84df 0x2aaa14ac0791605 0x1e43cd433d80f2 0xd2603c89688683)))) (q (q (q (w 0x267a1adc0791709 0x1e44ca436780f2 0xe0603c87a486fb 0x33e21c4c0790fc9) (w 0x1e41e3438d80f2 0xb4603c82d0871f 0x1aea1c8c0791ba1 0x1e418043a180f2)) (q (w 0xed603c85a08603 0x11121ddc0791cc5 0x1e42fa43c780f2 0x102603c871c87a3) (w 0xa3a205c0790d09 0x1e42cc428f80f2 0x68603c81a0881f 0x142208c079114d))) (q (q (w 0xa641b0405180f2 0x106e280825e80f3 0x106404385cb0f6d 0xda6419836b06d2) (w 0x13640d28b0d0485 0x109e24b82d686d7 0x10a603e80f70259 0x10ae1b480bf19a5)) (q (w 0x203439e82cf0852 0x164a216c3690f06 0xdaa222c583134a 0x142c336436b8012) (w 0x181432e445d88f2 0x1a0223cc6390c6e 0xd9a23ec21b043e 0x137219dc33b089e)))))) (q (q (q (q (q (w 0x8ca242c4470f02 0x186c00f449f888e 0x78410f83bc803f 0x147c276885c896f) (w 0x1e43ed830c8977 0xda4043820b027e 0x21403f8670897f 0x114579407f86d2)) (q (w 0x1202042c36913ce 0x1fc10681a905e2 0x92404d827916ce 0x2244151829d12c2) (w 0x21b43d087e30dfa 0x1fe1ab87070622 0x18ca1c4c3891125 0x12062b58551075e))) (q (q (w 0x104e26685190825 0x133629d85390aa1 0x138627281a51ca5 0x4fc0a28e410f31) (w 0x10a4579832289d3 0xda4291851f083e 0xc8c1d78c1689f7 0x2a721d7c3690a32)) (q (w 0x105420c8675083e 0x17f2280c369019e 0x22fc269834301c2 0x10bc23688930f56) (w 0x21741e983a7092a 0x142e00485cd110e 0x125c43687a109f5 0x1b9a288c85d0fc6)))) (q (q (q (w 0xd7228ec10b021a 0x381229bc81503ca 0x1ff422482fd0402 0x1e9a2a0c1e50ede) (w 0x20541528543855a 0x42c3fe80ab004e 0x3812055c1030ede 0x93c0eb81931466)) (q (w 0xbec17e85370892 0x1dbc3fe886d0f42 0x2242224c36903ca 0x5b45db82b90a56) (w 0x10442686710cf2 0x1d3470280d3019e 0xff418f831b0186 0x1e8404b825505f6))) (q (q (w 0x1ff405680e110da 0x21fc081876f0216 0xc6e1b480ab0fc6 0x10dc295c0d31099) (w 0x2ae18d80ab0fc6 0x1ff470280870e7d 0x2ac081876f0216 0xd740c986e88157)) (q (w 0x22c4a1410386be 0x14ac05583808637 0xc6430b45378fc6 0x9c135881508ee) (w 0x11de3fe889308a6 0x139423b826513e9 0x9ac055838109ba 0x442132c4530a6e))))) (q (q (q (q (w 0x5400384a70b46 0x2ac22984e304ca 0x17444a1426b801a 0x129c13581110e16) (w 0x114c1328015000e 0x1dba132c00d0156 0x2f6417d426b825e 0x11de01387fd03ca)) (q (w 0x174443f8daf150d 0x11dc097872900ee 0x9aa23bc84d0492 0x6c04386a71496) (w 0x20543fe824908ee 0x13946da426b804e 0x21341358dc688ef 0x1394032851e84d7))) (q (q (w 0x9ac05780ab09ba 0x45e151811684d7 0x2ac13583671731 0x1372135c0af000e) (w 0x2bc055811d06fa 0x47603f889e815f 0x9ac42682671b8d 0x12340d340af815e)) (q (w 0x19415680df0c96 0x19628f835d092e 0x393406380370e99 0x205401383330fc6) (w 0xde426831100ca 0x19600682670635 0xc22063cbd90891 0x112a0d3c0ab015e)))) (q (q (q (w 0xcec18782678352 0x9ae0fe80ab06ce 0x1d3447e847712e9 0x213406980c50fc6) (w 0x2d6460e426b84d6 0x2ac006826b0036 0x17341e68be084d7 0x6c043884d09be)) (q (w 0x4bc1aa431b96b2 0x22420adc15902b6 0x1afc11f8253006e 0x5640ad831b09ca) (w 0x1a9c0548265000e 0x21c0f380c50e9a 0x2d6400d8015034e 0x2ac135844f109a))) (q (q (w 0x69c0fd8dc6806f 0x56e135844f109a 0x56c72681c5061d 0x371a01bc0ab006e) (w 0x113c426803700ca 0xde05780ab04d6 0x1a9a032c527110d 0x56e00d8087025e)) (q (w 0x56c47988fd02d5 0x14ac3f18027018e 0xdc04b80070f66 0x224a0adc0af04ca) (w 0x31c4c682a51ade 0x2ac04b8027102a 0x9940ad844f015e 0x1ca20d3c0370ffa)))))))) (q (q (q (q (q (q (q (w 0x31c0e2c9e3026a 0x1a1c05880b717b2 0xdc0558097034e 0x56c22780af04ca) (w 0xc4418c83888157 0xf4c54f89de815f 0x1b042ad87708163 0x56e1b48902816f)) (q (w 0x19da08dc3690235 0xda400141a786d2 0x7ee1b4867c8007 0x294a129c3690cfd) (w 0xda436f426586d2 0xa961b486c884d7 0x1b2a18dc3691201 0xda434a433b86d2))) (q (q (w 0xd9e1b4867086ab 0x29ca1bec3690ce9 0xda4493438986d2 0x112e1b4860c8893) (w 0x2da2227c3691545 0xda45b0447786d2 0x14ae1b48be2891b 0x239229bc3691761)) (q (w 0xda4668454586d2 0x153e1b48d2a8a8f 0x34b22a8c3691a25 0xda43e6455986d2) (w 0x15861b48d188ab7 0xf822b5c36915e5 0xda469a43e186d2 0x16061b48df88aef)))) (q (q (q (w 0x29fa2c2c3690d15 0xda43d8458786d2 0xc361b4830c8b33 0xdb2169c36905a5) (w 0xda407d436d86d2 0x11fe1b4847e81f7 0x11ba2c4c3690b11 0xda4255446f86d2)) (q (w 0x8b61b4822c8957 0x3b21cec3690739 0xda42be40ed86d2 0x16861b487108afb) (w 0xb3a21fc369087d 0xda445442cf86d2 0x16ce1b487f08b47 0x38c2010c3690041))) (q (q (w 0xda419145bb86d2 0x2ee1b480ba8647 0x14a1c1c3690705 0xd0c1f1405386d2) (w 0xda44f987d686d3 0xda64fe84c51126 0x8be3a68027045d 0x133a1f1c51d0701)) (q (w 0x228442e8df1117e 0x175a267c131117e 0x9c0e2c7e3038a 0x133c117451d81c2) (w 0xaaa117c51d0702 0x189c726426984d2 0x1c2c00d822b0462 0x10041ee80870062))))) (q (q (q (q (w 0x9441a48729039e 0xe9c44989e30a0a 0x8f424a89f70726 0x1dbc061874d0ca6) (w 0x20d41c080e10212 0x145424b8821045e 0x11344c982690fc6 0xcac2a2403187c6)) (q (w 0x143c0c88db6839f 0x1eac23688bf1126 0xea42e6888707a6 0xe4c018885d106a) (w 0x6462478493085e 0x221c57288bf0f55 0x359408e801b0622 0x22440b587e300fe))) (q (q (w 0x1902115c85d102a 0x7342d385a50996 0xf341e788870892 0x10bc436846d0f56) (w 0x69444984eb0c52 0xe8c1df822b06d2 0x217437381910756 0x10bc2288009045e)) (q (w 0x6460188493091e 0x6c4b8856b16cd 0x221c5b2840d0b9e 0xf541e984eb13fe) (w 0xda40ae84131126 0x217440a87a110da 0x576018887f045e 0xf4c20989650cc5)))) (q (q (q (w 0x2244151811d110e 0xbc1d287e302ba 0x10bc00481910a16 0x2054249848f0726) (w 0xbe117803110ba 0xd9c0798acd1581 0x147c20f83230852 0x1e8443680190a46)) (q (w 0xc442e802f092e 0x4040cd8510823b 0x125c01884bb0ede 0x1a0a017c11d005e) (w 0x9c1a84031804e 0x476013862a8203 0xd7a0aec1850c79 0x64609681859c2a))) (q (q (w 0x7363f589790fa1 0xee424d849904d5 0x1972115c5210a46 0xd8420f828103ba) (w 0x231c31b863906ba 0x8c622684dc845f 0x14aa128c3670635 0xf4c4ef858d03b6)) (q (w 0xcac161867884d3 0xd465b1835f06c2 0x2a321b4cbd90a81 0x153430743a587ae) (w 0x12dc38288ad0b1e 0xc6418983590d02 0x312432c85ae874f 0x18d431b854d08ce)))))) (q (q (q (q (q (w 0x1bd418d82bf0c16 0x24d404f83670a6e 0x15ac33c409f940a 0x21b43fe83130757) (w 0x11417d43bf8f42 0xc5411042f985f2 0x2a4c1af83610a4e 0x1e84436888712c2)) (q (w 0x6dc26b847e879f 0x21fc1e783fd1172 0xf5644387a110da 0xf8e19f89790ff9) (w 0x4b42b580711429 0x1e8433c833f0f42 0x1c62eb81e510da 0x261a209c3670cf1))) (q (q (w 0x1b9a224c01b1b2e 0x8445644518b92 0x12ee07b825288cf 0x1e1c24d84991291) (w 0xe6c59b84390196 0x35e16780d68997 0x45647585090229 0x942248c4910fc5)) (q (w 0xfb40218435094a 0x27646b0851f0a42 0xb3a21ac4ed025a 0x10a43bd87db0856) (w 0x10541f78520899f 0x20c53843ef883a 0x9e41ae4415825a 0x2172285c25b057a)))) (q (q (q (w 0x3e43f5450f8a1e 0xd9c19145119016 0x14ae02382528a3b 0x20c2a0c37d1c71) (w 0xc6a2d2c4291172 0x10a42b584fb0942 0xc540c586ac8b7b 0x35944b088cd0626)) (q (w 0x17be25a8dc08bc3 0xe3a0b0c9e502c1 0xa54162438f87be 0x24544cc8232858b) (w 0xd3c1a6800e8be7 0x17f625a81a48beb 0x1d32304c6810675 0x112a305c2ad11c2))) (q (q (w 0x22745b2841f08d2 0x27fc4fe8d3b08b2 0x112e715831909d6 0x39ca22cc5b50b6d) (w 0xfd42558461152a 0x27f44ff86550766 0x216c27080d910d2 0x120c34c888d0cbe)) (q (w 0x23e42ff84b50c52 0x177444343f585ce 0x13f432c831106ca 0xeea234c5ff111a) (w 0xce461e87ff0346 0x4c43b684691662 0x2c8c17388f9004e 0x17aa0d1c3f5096a))))) (q (q (q (q (w 0x1fec12a83bb951e 0x23e42ff83f50346 0x9c3f084b505ce 0x1aa46c081ba8347) (w 0xc7c2b581fb0cf2 0xff44bc82390082 0x381407380cf0192 0x1e743fd8e7304aa)) (q (w 0x222c01387e110d2 0x12842c340418346 0x27dc57f84fd094a 0x37a18fc8690c02) (w 0x128c249802905ba 0x30046018709014a 0x24340a480570216 0xc7c44683390f8e))) (q (q (w 0x1040d1888b0492 0xeea014c1310eda 0x15c60080a58bfe 0x15e19c87c7121a) (w 0x39da06fc757091d 0x10142e0802b1852 0x15c06f8cfd1316 0x223202bc0270672)) (q (w 0x1db40148057063e 0x9c3f080410262 0xf6a014c1a31116 0x67a020c1a70d9e) (w 0xa424b85230842 0x14408482308053 0x27dc2728e530eda 0xa4013888d0a3e)))) (q (q (q (w 0x4d473c40578e16 0xb8c1208c3d00a2 0x147c272834519ea 0x15c01585cb0036) (w 0x1c2c01480270fc2 0xfbc042831a8053 0x5c44f380871afa 0x21a43ce85cb0036)) (q (w 0x129443e80270fc2 0x68c44580290942 0xb842de4029910e 0xa42e4888680af) (w 0xa4069884a8053 0x1f82014c0270fc2 0xa43a580270186 0x11402385928053))) (q (q (w 0x52623b8b7081bf 0x67e06584890711 0xb420d1c1bf0035 0x15d411f41a7821a) (w 0x147a0dfc1a510e6 0x27f43a940b38166 0x14e0298b0a85bb 0x107c52186d30635)) (q (w 0x147c29183b909ea 0xc7e1ec836685c7 0x1f4096804717bd 0xee420f8a4d009e) (w 0xe6c28f852301a2 0xd16097875a809f 0x1ed43fa877f009d 0x2ac37343899002))))))) (q (q (w 0x21fc436804e8777 0x11d21ecc4e91b66 0x13521fac7150862 0x1dec02743898712) (w 0x101606987db01a6 0xc7a234c4e9009d 0x370c19180cb01a2 0x22c444587a90872)) (w 0x135424d849d0452 0xc8e1b386ec863f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,121510666362994),(7,98967590600843),(9,981883686357368922),(11,139104932995265),(13,1425454),(15,76473745587107379774406770),(16,168799163856272483143475468774585410043938),(19,1581239),(20,15705055338),(21,139104395567159),(23,131955825270898),(24,7121285479051029528691),(25,126456119214201),(26,1017933376915390550),(27,131956093706387),(28,534850550383536977367725670534),(29,139102583791803),(31,9335174026812032729202),(32,262470491963684835303855570950),(37,517972787932651562),(38,1117019163707261062),(39,4243215062696303714338),(40,8338914727845095194738),(41,4243201546949619277858),(42,1040432130981109820),(43,4464562475833059893282),(44,76473192009125538680750227),(46,851239157404942383),(47,1139531665628430507),(49,70730646931578211273465906),(50,1080992561147732067),(51,1135026965348057115),(53,14362787926),(56,4868318104768831132594633995288616),(57,14315213889785322340390),(58,562985691508981786),(60,35737819283495),(63,9150666050926558060591),(66,1751930494771355682),(68,1049401942277414950),(69,131953946189999),(70,963872585039945786),(71,50029591142414),(72,1053963273782313099),(73,119309226369078),(79,741807918094321674666328813336475081429992473750338093062),(80,2028471242300489109506482273075206),(82,1103500670390919218),(83,1121528811319795827),(85,16107921555),(87,5050914261167814278351275260616763),(88,13429788190844797018188),(89,1139477232084328504),(90,792729752825872427),(91,76473745609606683595956338),(92,9335020892325443477618),(93,30226429353103114723475462),(94,68726658129946),(99,8855301948774091218962),(107,1010243096091092210635952504838),(109,132503701987442),(110,16376160370),(111,58830448975883),(113,2312442299146564760276648040136722),(117,70730204047590304023756826),(118,450409994475814941),(119,981886985562406926),(125,2170465433734650055646644197867538),(126,119858982486106),(128,76473745587108477003858034),(129,282280554500904046405469175850),(130,9298240005717674057815),(135,102265051635847),(136,124258908258418),(137,128108541304966),(138,139102919352506),(139,76171477301751673844031576),(141,309521583517147093152097910813),(142,945858188611100761),(143,986390581096628313),(144,15436898479),(145,15503638582),(146,76473745654662473360932978),(147,136354006147224),(157,1135043459901522009),(158,76473192036149335736828076),(163,824243948322521147),(164,2028466285099280232428369197883398),(165,873796743799586950),(166,124804368777350),(169,14905419600110310195234),(170,1035934027704221720),(171,9298212975319656136796),(173,264949393471234821048244518918),(174,8523233532199616700531),(176,9298140900132626513936),(177,9150566947543755718738),(178,9298212975321669402716),(181,1117024664419754118),(187,1044962120431878259),(188,10847144912192706764806),(190,1139543209829310579),(191,136904701305001),(192,100617059360889),(193,1121523864993980569),(194,2398342468351689973774),(195,126456051843159),(199,753741),(200,292766414593712142),(203,56631425966121),(204,9298280536463375671411),(205,102816619380850),(206,1053963273782337650),(207,1842021181701095458),(208,616563963184649408843139489906),(209,102815948431406),(210,1139547609688113266),(211,9335038892432046751883),(216,463903200903553035),(220,10994520702001000833034),(221,10994736874783114616842),(222,10994736881380184383498),(223,76473745609625927599800434),(224,119859250954254),(225,107214867447922),(226,131954348834842),(227,9335169523759611019379),(230,58035302350015978734583834),(231,20771641865699893555423531057457561634),(232,1053937981860438154),(233,126458199982182),(239,986406528108871734),(242,1080969476168712253),(243,16107708503),(244,70730646814484620961644594),(245,9298276025716922622104),(247,1139543211574140983),(248,9335043395481851289746),(249,954879131560116373),(250,9187564034427402395801),(251,1139547609687761010),(252,131957100691503),(253,1823976541990764550),(263,1116998272919207993),(265,35737282355225),(266,1135035763588563019),(272,168799994745454401910723594452116347125794),(273,544999333566095415),(276,1117010367815032890),(277,37480390162240046914650140),(278,1837523629521952844),(279,36573769575498169610338338),(280,990912328974418034),(281,116561924391106),(282,282280555386464868729455443986),(283,563016481593196636),(284,517946396297633818),(285,163352651960979809514113675835368307736610),(286,977399330331181209),(287,1139532216458084546),(289,1121515618656944322),(290,869298094323687600),(291,32947139636544433371283490),(296,247613398103517339262421909510),(297,1841990940500246534),(301,11289668611578937106450),(302,11289920813158069854226),(303,626472924366164548418442690754),(305,76171477301774766809440306),(306,224855966629898),(307,1080990366621327407),(308,264948790447220592726694248454),(309,307039356319764441765379637276),(310,102816350888050),(311,76473745555581632492617842),(312,819754100241612915),(313,837768498751094899),(323,76473745650144578807226549),(325,76473745654661923538010226),(326,9150449853955188408377),(327,76473745587108476802629746),(328,539769060099315557196938428422),(330,995415927595483293),(335,136349106503695),(336,9335169515515353694236),(337,1117024661869609017),(338,1824012830304206920),(349,563012631691493435),(352,61357228578518425515024411),(354,581898015085775929732804878450),(355,2028399433919380983149711151349784),(356,614054529363309102598229131288),(357,131954348630040),(358,8486340029207381065789),(359,224307083698201),(360,9334894775043940892811),(361,1837523629521862681),(362,9150404799262788091960),(363,9187451394952520015931),(366,1134990675088703512),(368,745549),(369,37783138171015414153928774),(370,563016478237351991),(374,118761684860945),(380,32989308665867),(384,8080516178031825715357),(390,3689641575109122867214),(397,1747451636638908488),(399,614088989689740360876607438937),(401,1625818158386462726),(407,2515266397298923014271456770277404),(411,869297543829495962),(413,1837523629186318408),(414,1139532215182966941),(415,131956026589211),(416,98968060395688),(418,819739254552182812),(419,9187559539076192723097),(420,9335038905077705801922),(424,117270416733627992190091298),(425,74961444159522582003408951),(426,1769969634775760968),(429,9335038905077571535002),(433,9150639022727563444238),(435,1751918947952836614),(436,1080969476168712239),(437,76473745654661374050582642),(438,307042076919304344603996602374),(439,562985691509088281),(443,34758831188952601950822447),(446,1769933346462318598),(447,9335174029561080242357),(448,120410952908914),(449,309517352276634317415055220770),(452,9150548933142494634042),(454,98967590625448),(455,8080597252170094690443),(456,1085466478256726161),(458,563013182521303127),(462,1747451636638949393),(464,1085484072456175761),(466,58830449238027),(467,741807918094321674665165657708045963041400151310522966050),(468,126457260597382),(469,30225174866425209982042122),(471,14315155341340563955801),(474,76473745488014991617630322),(476,6241755206),(477,131956093304966),(478,37480722140563735033741346),(479,594267436305946091607237656586),(480,515043206896254627164032450700),(481,981890831907242000),(482,1080992568059854907),(483,9298280512273448853676),(484,9150620994039631102016),(485,136901479940249),(487,594281945260645031211203747888),(488,9335047917225634914419),(490,326709956828216596268502633167118781333510),(492,9150666050928705953879),(493,12175328519691929477130),(496,247605841542286926641138581510),(497,8855419042361650937911),(498,9298276030116445962354),(499,128656552321162),(500,1017933926738837618),(503,630798),(506,819734303931555894),(508,563016481593032760),(510,517946396431958042),(514,819718361012961367),(516,9187446939189165703303),(517,9335174016363585175666),(519,626472923665098192828168077426),(520,810745251450986635),(521,247603725516224686323537100806),(522,34760307077116529012391962),(525,5132066196407619976145230966096066),(529,8117553796211801292946),(530,626472622134709627167687671923),(531,9187041549244286115899),(532,745483),(533,224852409786378),(534,105563317559360),(536,100065222246415),(537,56628540211247),(538,20106906160966785616110062543908782086),(539,126458266804338),(541,68723839270965),(542,9150638968851158327395),(543,284758551601791844287768707086),(544,12470404365078758055954),(545,12470512451469814947858),(546,69520318695538267999698986),(548,14698438830),(549,562999985562935322),(550,120410953375858),(551,32040334654438657885831202),(552,127003392032902),(553,120410684416114),(554,69521278381151396816289907),(555,1139542659805175976),(556,9335174026811630264434),(557,9187460449436949430387),(558,9335115470120399896733),(563,20605366676720917908702815054700265506),(564,8486020244495101788247),(566,68725584314442),(567,3689641581156973805602),(568,32947139636544433706827810),(569,1135039060378878000),(571,1824007879146037254),(572,2454456319081743110180823825219618),(573,8080637785666051260531),(574,123616354697173141394153506),(575,16616668450029234759063359578326515718),(576,544999333499256905),(578,120410953392282),(582,1842004685469474822),(584,1080966177365057587),(591,8080642294216836841666),(595,7158178972145177116786),(596,136351656640599),(599,9298280541962477576307),(601,1747464832456163372),(603,307042075775556668590215520290),(605,15089846498554013696006),(607,100059920597039),(608,819754099772031030),(609,59927343505434),(611,1925135),(612,13623754766),(613,34760417793609769295298566),(614,6913040454),(615,100061665476633),(618,14362820694),(619,2398342472200115019817),(620,139104933027954),(628,15435751459),(632,1053962721878720659),(633,1139531115805499549),(637,450409996422144034),(640,252565762649705130188102287370),(645,92485223538487182730928146),(647,1080992568059674638),(648,981890284365807643),(649,134704335839346),(650,120411020517490),(651,15436898419),(653,8120926281),(654,247616118740013794389351546886),(660,194620672491619),(661,15089774440959975768070),(662,9298280537014675341427),(663,1035927975759634514),(664,1269774),(665,1017933926604423282),(666,1121528812863414441),(667,255045873156951779398740230154),(672,25993897523210070565928966),(673,101709188128797),(674,299613227610234533879222730786),(675,1841990941238583302),(677,14497275975),(679,1824026575273435208),(680,16616587303057544092882480982233595910),(684,1837537374155546696),(685,1010191112391569780621380780042),(688,1823983689890152463),(689,70730241085215083955568755),(690,9187577558973267247304),(691,120402764980251),(693,213858702868490),(695,1621353597059530792),(696,9298276030116244635762),(697,70730203750352729691340850),(699,1751932692922064902),(702,224308761493592),(703,626472924403049029917168238768),(704,1837523629790265373),(706,222846737750257574251306500102),(707,309520072581274047143182213192),(708,1842002486446235662),(714,70730646787499302584705038),(715,463901001343385614),(716,1842020078632280078),(718,15906463915),(719,9334921798841533825192),(720,450395700019347473),(721,2028401910403553474787407386845190),(722,27506235501955558878150674),(726,950359589014364275),(727,1639378441399271468),(728,282280554242613596177798856738),(729,143617366974359995321851920390),(733,309515236398254127075517857826),(734,36573695802026626810044450),(737,1080994218401956012),(738,68725584355387),(745,9335169523761758765171),(747,16107372599),(749,58827831894054),(751,2312442301262406305528384630046738),(752,2454419169696930729616489429876752),(753,1121515066619011186),(754,1139534964968824946),(759,1139547609352282265),(760,9335174029561348718773),(761,118211728785612),(762,1139514620849135755),(763,9334894774494520754291),(764,626472923849592661209804882034),(765,15772074038),(766,9335174018564957085810),(772,247613398103517349159771635746),(773,9187559540175703318552),(775,112434676561689027270869044),(776,117270416639048001968898082),(778,262473513392673069347169959946),(780,1892547),(783,990912325082046578),(784,69521167565563570695864435),(786,2150183024130998385228195511517224),(798,837770147146121331),(801,1121520564580032626),(803,1121523865061097589),(809,118210990121095),(813,981886985562406939),(815,1121516718168154226),(823,1035937327380496551),(828,14315123789751604543522),(829,9335169526510470668403),(832,15089887040847405711394),(838,3350811),(839,6899902034917157068915),(840,986394433817034909),(843,69520097640890996618289267),(845,3186983),(848,9335110971468977643707),(849,3350823),(850,3186987),(854,247603725700719154157431570448),(855,3186995),(858,3350835),(864,1139547610090455154),(865,1099002568590942322),(866,3318099),(867,3318109),(873,3187027),(875,960678044181140015910979174434),(877,563013732276854829),(880,972895723186774042),(883,131951194357894),(891,1135039055613829235),(894,1080990366620311591),(900,1053922586415644778),(901,15705358563),(902,9335038907827223019674),(905,986394433816969373),(917,1139547610761625714),(919,8633778856763591450706),(922,810742502202212376),(923,56628540203050),(927,1892398),(928,1139531114798792861),(931,8486322008206566809616),(935,138555109695602),(940,626472622134709627167352127603),(945,126458535796883),(948,2454453842597238586166346861051922),(952,1139547610493157490),(956,116005389664343),(962,972895723186774090),(966,1121523313090437255),(971,126455515504777),(975,7869822533871926741820353624195106),(977,58829979664443),(979,35738087784477),(981,58830046847058),(985,16107880600),(988,76473708738656327737770163),(989,58830449418317),(990,8634112156672665083962),(991,8634112154473641828406),(993,1139534963089514610),(994,544992186337779753),(995,1139516821147631786),(996,1121520564311597170),(1003,1139547609687883890),(1026,16107880630),(1027,3948067134974747607087),(1028,1837534625711849512),(1038,14905446625006609326090),(1040,986406525491798130),(1044,517963990765748283),(1045,36574212369422328770519078),(1047,69521020050158875686846579),(1051,950361788238839923),(1052,8486484176832459489395),(1055,8486186851839771033647),(1057,9298194926832661831741),(1058,119861129666661),(1059,1139531664017686696),(1063,990912328974811250),(1064,837770147750010995),(1065,69521277971263347786997807),(1071,851280397144834163),(1080,1139547610090717298),(1081,1139547610493419634),(1085,1103481976277581939),(1088,1135041810433212531),(1092,9298280537012527595635),(1095,6899902032168378056819),(1098,981904029939548275),(1101,8486475169635084075175),(1103,1925166),(1105,626472924513724994056789401772),(1106,15704219683),(1110,517973337956999210),(1111,122105197422659253173608482),(1113,70730646787462470421659686),(1115,4243233067197262110767),(1116,6107389966),(1117,463901001410535466),(1120,579425458483194323611368767535),(1121,1080956830509482038),(1122,481917598943272974),(1123,8120885328),(1124,579425458704555253046377447483),(1125,282280554095039643588122443794),(1126,544971292731129894),(1127,562985691509096496),(1128,579425458704555252495883436079),(1129,563016481123033141),(1130,4243233054552609906714),(1135,68723839295544),(1140,1134987379708313724),(1147,1117010367546597430),(1149,968374534997622918),(1150,136901480038553),(1158,1139516821147631770),(1161,1103501219409182857),(1162,1761475),(1173,1035930179346415643),(1176,102816686727315),(1177,76473192009122789901680778),(1178,481918149437284378),(1182,8486484158686758821927),(1184,102816753819802),(1186,8633923006042299809964),(1188,247615514018863101733507317766),(1189,544998782736703544),(1190,481917598876090382),(1191,9150639008432972570679),(1193,563016481592983602),(1197,563016481593065532),(1198,463924642386993199),(1199,68727262248989),(1200,66524816007216),(1203,1139544862318485724),(1205,986406529451647123),(1208,463901001410535438),(1212,517946946456313882),(1215,6107389999),(1218,138553096110173),(1219,14698438810),(1221,1139544860908855483),(1222,1139531116342124698),(1225,118211594215559),(1228,14430126281),(1234,8634112159971199967296),(1238,968324503527170074),(1248,1121530462131003561),(1249,1139539913039519898),(1254,819750799357165583),(1256,1053963273782313164),(1257,68723839270941),(1265,213009),(1267,385050),(1270,8634058116773456642074),(1272,8120926233),(1275,8389328925),(1278,8389353560),(1279,8389353552),(1280,1974318),(1281,1121530462130856089),(1282,481918149437308975),(1283,1139516821147566234),(1285,481935191867539503),(1286,1139540462862344349),(1303,108807751447820059793752134),(1306,986403780672577675),(1309,116005658124347),(1310,562985691509047338),(1312,35737819283481),(1317,35738087735325),(1318,56630755123282),(1320,9335151511563212128460),(1322,123617277192009961460531234),(1323,68726658129949),(1327,14362787992),(1332,1139540462862344379),(1333,1139531665762771132),(1335,127008023134343),(1339,101167352111273),(1341,134697892724818),(1342,6107144206),(1347,56630687957006),(1353,68723839295536),(1355,824194469963718682),(1363,481941791085092911),(1374,127008090284167),(1375,11677687867),(1376,6107512851),(1382,5436432410),(1384,168229171830835),(1385,8389263437),(1386,1121530463137489065),(1388,58830449516621),(1389,7718191139),(1398,563016480049340476),(1402,120960977158219),(1407,8389263389),(1413,517963990832963654),(1414,1139544862318362829),(1416,136904701567177),(1421,29922832695026112912244742),(1422,32989308600349),(1426,1049465720126505143),(1429,1139547610493149365),(1431,1121523865061089449),(1438,139104597278893),(1449,35738087718941),(1453,6715317473099744206902),(1454,72846266998810222017527872),(1457,68727597441077),(1458,68725651284021),(1459,117269494144196338226946082),(1461,1639378441399312428),(1463,35738087759897),(1464,122105197422654854925770786),(1465,102816485294234),(1470,981904030141407378),(1471,117660227665978),(1473,103366643761299),(1484,126458267320454),(1499,517946396499173414),(1501,1085473625619234989),(1502,15638126793),(1510,1139531665762648237),(1514,1135026965750415424),(1516,131953878859803),(1517,1425434),(1519,56630687907854),(1520,1080990360245190670),(1524,837768498281513018),(1528,864790096045736000),(1530,753681),(1533,9335151511563211866284),(1535,995415378779332754),(1548,58829979648014),(1550,1053962723422060682),(1551,100617260753031),(1565,1139531114798727325),(1566,1139516821147680944),(1569,1139547610761617589),(1572,486447590205251631),(1574,58830046847002),(1576,5906276435),(1577,990912328639144093),(1580,139104060145757),(1583,517972787932479526),(1589,134704335896755),(1593,1139516820946280621),(1603,517972787999858726),(1606,9298212957725321977899),(1612,1135033558256771143),(1636,9150404784419448447030),(1637,1121502422705234089),(1642,990912328102273181),(1650,120410617364555),(1654,8120926295),(1664,1035911480870297639),(1665,1035926881885814886),(1667,130305751867434),(1668,9150620988537844391975),(1671,4966629423),(1672,56630687907887),(1675,1121523315305357481),(1679,1080969473349263407),(1687,991305),(1700,12470512453119216607250),(1702,270248417060904986),(1703,139102986346675),(1711,544999330344738857),(1713,112434676557185976996626482),(1714,66524816048183),(1717,168797834445712715574075383027014320848930),(1718,15053083652733704405030),(1723,13282196221657587449894),(1724,1135043460169924701),(1726,25841342136347),(1727,13429788190844796633130),(1731,950361788171845811),(1733,1121523314298642585),(1735,2434144198313054525625848377425954),(1739,1269807),(1741,213003),(1743,9187527987488173162550),(1751,16107307089),(1753,136355549724761),(1761,50583642497083),(1763,16107618391),(1765,1139543211641512124),(1775,1139543211641364653),(1782,1135039057962213437),(1784,131956026343451),(1785,9297978736459637071920),(1786,7181393949),(1790,3154403342),(1794,3959660558),(1796,481917599077490714),(1797,131953878859790),(1804,8121000024),(1808,824194469158313998),(1811,119861130215514),(1813,6107537434),(1830,131953476337832),(1831,72538648572195291275821096),(1842,481941788937347119),(1845,4243233079294842822703),(1848,1035934027435786268),(1858,9335151511563211907253),(1861,1080992565912002603),(1875,131956831084615),(1877,131956026589231),(1881,14832050201),(1889,981890832175677456),(1892,138554572505181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576540 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa223ac1fb16e1 0x34c07544a381a6 0x122414f841681d7 0xa7e6d78523118e) (w 0x61a20bc0d30bf5 0x86c081418787ea 0x122670c887487eb 0x1f3c3ad80ed0fb1)) (q (w 0x1342255c7db0ef6 0x16f2268c521081a 0x20043e784e19a5e 0xeba27ec2e10fea) (w 0x222c2dac4fb0ad6 0x16de21488750fce 0x24c3f08a3b091d 0x14e405888688b7b))) (q (q (w 0x125c17645c18dea 0x180c111817885db 0x1bcc19d869d0ade 0x87c011825306fa) (w 0x2f605e87fa8447 0xc6c1e98ac106cd 0x177621487db0fc2 0x177402b856b0b81)) (q (w 0x13442db84e71a5e 0x20c21488a505c2 0x1da43d545b7825a 0x20043fd8ced0a36) (w 0xb8427589fd0fea 0x146e07c80f300ce 0x1f9c44c831912f1 0x1f6c30a45c19032)))) (q (q (q (w 0xa341fc88028bbb 0x158435945fb9002 0x9e404d860d84ba 0x8a611489fc8c27) (w 0x1cfa30ac5d1157d 0x129427d461793ce 0xcfc30b405780ae 0x1074569461b8b92)) (q (w 0x188e169857c8c3b 0x189e30e82bd0d02 0x7ec46f82bd115d 0xb2215ec3190182) (w 0x37ca315c24f0c4e 0xbb4291462d9526 0x8bc2bb86d685db 0x87c10d84891bfa))) (q (q (w 0x21c4f3819101a2 0xe3c24f463b893a 0x15f21c7c10709ba 0x192e132849f845a) (w 0x292a327c61d01ea 0x20043f3877304aa 0xbb621082ec8cbb 0x2532210c2c30d59)) (q (w 0x3c443688870446 0x6446fe83ef01ea 0x152404386171a5e 0x174400d88910ffa) (w 0x152111c5c90b9a 0x12842be40558632 0x198e30e8d2f0676 0xc6c702807d0ad5))))) (q (q (q (q (w 0x172440a466784d6 0x2242111c2230cdb 0x35343d346718b92 0x1ff2339c0e7062e) (w 0x5342b846758b92 0x19de0ce861f0122 0x19f60438e050edd 0x2440a5814d07d1)) (q (w 0x19f422685090c3e 0x52e08a844d14de 0x6c0a5863b09a9 0x173430d85490ba2) (w 0x19dc4cc82948297 0x13542268a6f0cfa 0x1d3c2e8801b0c76 0x186c2e685490296))) (q (q (w 0x172433a86710446 0x88e1c084d48297 0x1d3a30fcdc709a9 0x52c336463b822a) (w 0x33c06482528297 0x37f42bb8b668cdb 0xfd2338c12d030a 0x224c7458a930632)) (q (w 0x280233bc7fd10da 0xd9c37a467f93ce 0xcc0588ac10032 0x1ef417083d30852) (w 0x1dfc40087fb0f9e 0x214401946838fe6 0x13405688388d0b 0x134428882e809b)))) (q (q (q (w 0x2e62056c493091e 0x264c31e404d809a 0x2b40268007112a 0xeb456d851c800f) (w 0x22e4585843900f6 0x2162026c5230a3e 0x6c0268791009e 0x344422831f0b96)) (q (w 0x52c2e384d50196 0x16da003c14b000e 0x1a0c00387d90cb6 0x1e326814b0b8e) (w 0x1502026c3171639 0x37c04c84df1d66 0x172c00d89e701c2 0x1400c848307ce))) (q (q (w 0x1fe43de80330712 0x1dfc40087fb0f9e 0xe9c0b9809e815b 0x87c0d9894d1a5e) (w 0x1db43b987670436 0x3d41f78dfd0322 0x279c043892b01ce 0x2b4500809f8296)) (q (w 0x52c003867b0b8e 0x222c45b8b66862f 0x94019836710ea 0xf341f38d0f000a) (w 0x3d4078819109be 0x2b6c4f3808701c2 0x172c00d89d1085e 0x171c05683170a12)))))) (q (q (q (q (q (w 0xc5e0a580070cf6 0x1340eb89e30841 0x2d4c07387a70472 0x1f9c3ed875b013e) (w 0xbdc07d404d8ef6 0x169c1ae88ad0586 0x17fc33486650622 0x17b42f38259049e)) (q (w 0x13428489d1085e 0x1f9c3bd87e10f7e 0x2b418b87df0fb6 0x52c003867b0b8e) (w 0x1fcc3bf84fc800f 0x16da04fc293009b 0xfbc33340ad81f2 0x34bc301807717ea))) (q (q (w 0x218442c85730bc2 0xa4c056879110aa 0x399442d407784aa 0xa4c056807710b2) (w 0x63a03bc14b013e 0x54c34082a50b02 0x9e42f4409f864a 0x128404f832f0c0a)) (q (w 0x34bc05987c503ba 0x1fe43de89611aca 0x1fd43bf8801051a 0x104a0c7c2930c9a) (w 0x5b40ba83a50192 0x23342938313062a 0x1db43aa87671aca 0x954149865d0ed6)))) (q (q (q (w 0x149c44141758ce6 0xc441ae8d65129e 0x17b42f585ff0cd2 0x5d211cc9d1085e) (w 0x63c12a82390a12 0x1c2e380770cf6 0x6a003c64d0296 0x282c1fe806f016a)) (q (w 0x1de12a80f91172 0x38407382a109bd 0x63e21782c082eb 0x19e211cc0070ff9) (w 0xa3607c857710aa 0x1502150c3d909a9 0x19c407a80f116de 0x1a1400d808713ce))) (q (q (w 0x1e8414980330032 0xefa160c48310da 0xc540b689e301ea 0x12446b28bb70bc2) (w 0xb0403f87e30546 0x1e84436887f0542 0x1c0b6c8910296 0x86405a40078472)) (q (w 0x8e62388656816b 0x5b62e3816d0ff9 0x1482150c6b50cc5 0x16ec25085450f76) (w 0x1f142fd86350656 0x96c14982b71aca 0x12042f480a30542 0x1ef430085e716c6))))) (q (q (q (q (w 0x20043fd88030ff2 0x16ba150c7f50efe 0x15dc0c886f50436 0xfc4160c9e7010e) (w 0x6c6468c490b26 0x1eb401980190b96 0xc5e442888d0a4e 0x1a0403b86d90881)) (q (w 0xc540b380c908ca 0x34c2f685e90626 0x35945db87c50432 0x1fa43168255056e) (w 0x1eb44468527062e 0xa84442889910f2 0x1de0a5800702da 0x21d436d862b0bd1))) (q (q (w 0x16ac2c743178f52 0x181c164431f835e 0x1ea443a83170c4e 0xc641ae81930526) (w 0x3d41d542c99526 0xb243f385c1055e 0x2a4c1ae8193063e 0x1ea4441888b0a4e)) (q (w 0xa8403b831910ea 0xb260a5800702da 0x13e415f82c30471 0xc645498aed06ba) (w 0x104a18bc79d0473 0x281407a80f10286 0xc5c2e5801b126a 0xb0c32b853d03c2)))) (q (q (q (w 0x64549835d057e 0x1822195c3190066 0x1f7c3ed877b0902 0xafc16186db0f7e) (w 0xc5c27c84f5056e 0x180418c8aed06ba 0x1dc16486010656 0x52c003816d0542)) (q (w 0x393c293848080ef 0x13d40f0888710fe 0x2d8c576865709f2 0x237c0c988910c02) (w 0x1dc44983191526 0x5b4003814b0542 0x358c1788d7e800f 0xc5434086fb0e0a))) (q (q (w 0x7842c740778626 0x62c643416d835e 0xd741b08077032a 0x6cc6b5418b8a4e) (w 0x1dac3aa87670a4e 0x31426a41af8eda 0x3124342801a83c3 0xa840f183bc8543)) (q (w 0x1cf410789f115b2 0x65c40c87eb0f06 0x9f40a580071022 0x7641d582c68543) (w 0x65c2c688ad0092 0xfdc29042c784fa 0xb1c0f183bd0f76 0x1e0c13e82a101b2))))))) (q (q (q (q (q (q (w 0x1c4088197101a 0x2bd428842a18296 0x2322163c44501c2 0x1fac28f862f0d0a) (w 0x38426f85108593 0xc5c34281cc862f 0xf3416481cd89ca 0x1fac624858d0036)) (q (w 0x1232195c813134a 0xcec643893502e6 0xecc25086310036 0x148428f82c90f76) (w 0x20443f5880d0f06 0x130a164c813134a 0xb1e3f581db058e 0xef4302824f03d1))) (q (q (w 0xb242728ad9058e 0x204c0cb82a10656 0x1fac3c185c7134a 0x52c00388111032) (w 0x26c12780fa8543 0x47431c40fb85f6 0x54c3e2856d0fa2 0x1814217809d03f6)) (q (w 0x4b40f485ed003a 0x12417a81d905e2 0x20343c1858d115a 0x204c4d288110fd6) (w 0x128415286f88593 0x147c3dd83b316d6 0x78c62c82f18a42 0x203418882c90b4e)))) (q (q (q (w 0x78e40989a51036 0xc6c342856b0fa1 0x147c3dd83b30942 0x6c40687830a42) (w 0x163402487eb1892 0xf340e68811115a 0x1fac624858d0036 0x1d7a0e6c813134a)) (q (w 0xb1c28880e70a12 0x174a163c7eb0986 0x3e407384ff08be 0xb26272881b0fd6) (w 0x4b400e825906d9 0x1b1c16482fd05f6 0xbc456c85af0df2 0x78c0e685a7058e))) (q (q (w 0xa8440c87eb101a 0x171c409814b134a 0x1c40a80071036 0x26340c78316839b) (w 0x1444073875f0a12 0x15520c7c7eb01c2 0x153c0a9818d0a96 0x125c24e84a509aa)) (q (w 0xc842a286350c66 0x195c46984f909ea 0x1fac4068783046e 0x1c40a418d8c02) (w 0x13d42a241e38b8e 0x16a408e851f0c66 0x1b6c4088783031a 0x10bc3f5824f0c02))))) (q (q (q (q (w 0x26942f388131192 0x73430081e303d2 0x52c00387eb1032 0x4762e3833e800f) (w 0x94c688868901ad 0x172c00c801b06fa 0xf4c27e82930066 0x1fe4400877f0fea)) (q (w 0x52c3f980f301ee 0x35e08e833f0ff6 0x19c40a783130205 0x6400d81b3010e) (w 0x40e14980330b96 0x15ac25083ef0635 0x196c15b80b30256 0x1e4407a8d2f0206))) (q (q (w 0x3e42e3885b10aa 0x19c42e80f910c2 0x1c0a580d701f2 0xf3468884d480cf) (w 0x147c27284df0462 0x1fe42e5811f0036 0x1ff40a58801000e 0x2804688888281af)) (q (w 0x142411884d51122 0x22640ba8773079a 0x19c2081c0e701c2 0x2cc24482bf0256) (w 0xcc00d8019023e 0x8c40e9411d8b96 0x47e070892b0a12 0x1440a7c5c70e15)))) (q (q (q (w 0x13943bc84dc82eb 0x135424e818d99da 0x38408e811f02ea 0x15c208ec0070296) (w 0x11341188503029e 0x135409d818c823f 0x1dd444280e1023e 0x35c08180e7023a)) (q (w 0x52c003806701c2 0x11344c6876e823b 0x4ee0c082a8823f 0xafc338801b0546) (w 0x9ac2358637055a 0x1374217848b075a 0x13941f9812b01a2 0x12744638ced0912))) (q (q (w 0x39c262811f09aa 0x19c07080d70206 0x19e08e814b000e 0x224a06bc12b17bd) (w 0x88a033c11d00ce 0x19fc3fe410381a6 0x19fc448411d80ce 0x131c096411f80ce)) (q (w 0xd8405a82fe829f 0x60460f82ad0492 0x4b403780330276 0x47c0a589e70036) (w 0x1f8a05ac067023a 0x1e84436885d00ae 0x19c08f867f016a 0x110c12986d880af)))))) (q (q (q (q (q (w 0x13540ba87fc823b 0x1c0a587cf01a6 0x17cc1ee870a823f 0x2e42268051109e) (w 0x1dcc26a87510a12 0x1f9c33980d30186 0x34bc23182508173 0xfcc676852f00fa)) (q (w 0x1dec47b88c719da 0x135406980cb0fb6 0x2e4096801d02ea 0x15c05a8067023e) (w 0x17ca033c14b000e 0x108c1ee859b08ba 0x1c2c11f83490622 0x14544cc84371aca))) (q (q (w 0x45422681df00a2 0x47c05c80670c3e 0x52c05a800700ae 0x1c2c162823c80cf) (w 0x113402885151332 0x30c3ba84d50ea6 0x21043f4867301a6 0x52c05a80671006)) (q (w 0x218202bc057000e 0x200402b83190576 0x35341ae4067800e 0x6412940b58fce) (w 0x3cc05cc0330cc6 0x1fd43bf87f301ee 0x1e4442a80b8823f 0x47c07c80f501e2)))) (q (q (q (w 0x52c02b8067029e 0x196c172804c823f 0xbf416185dc82eb 0xc6431688df05ca) (w 0x160c4f3807d009a 0x19c0ba812d16c6 0x19e02b864d023e 0x146a08fc0d30f9d)) (q (w 0x4720bac7f30c9a 0x313456084d309de 0x4b400e807d07a6 0x1dfc3f987fb02ea) (w 0x120c003806700ae 0x6423a801a80cf 0xab415f80330276 0x1e4442a8a9306ba))) (q (q (w 0x3e407a80f110c2 0x47618c8a970632 0x5d602b814b00ce 0x5d408e82290fe5) (w 0x27f208ec0570296 0xd4a0bac4eb135a 0x1f620c0c65b01f2 0x35340a1809b0b4a)) (q (w 0x83c06c818105f6 0x120c033831911be 0x1f62033c11d00ae 0x135408f80d30b8a) (w 0x19e02b811d00ce 0x1614272832d0c21 0x26406884df06ce 0x131406b83cd008e))))) (q (q (q (q (w 0xe0426a80d781c2 0x1c033805701c2 0x52c3fc877f0fea 0xf94090801a81b3) (w 0x2e208ec44d010e 0x6063bf87f500fa 0x15841b38b7106a1 0x6020c6cb6300f6)) (q (w 0x4b408e84d50196 0x1c02b864d01b2 0x3660a5880100ce 0x10641f680470081) (w 0x3841c04041950e 0x4ac0688040823b 0x160c44187a90736 0x8b20c0c0f1098a))) (q (q (w 0x21d430e8a4d04ca 0x15c421788830f52 0x3840c0870b0a66 0x193408e84d501ea) (w 0x54c29f82388303 0x1ac412e8a3d03ae 0x13a4068800303f6 0xd7415f8a930326)) (q (w 0x6a0e6c2930632 0x1ac412e8a050276 0xa4c27480d10006 0xc641ae82bf055a) (w 0x135407880f5039a 0x195a09dc11d0302 0x4ea0c0c53f0a7a 0x36403380070296)))) (q (q (q (w 0x343c00d413b80ae 0x1c2c42785cf079a 0xf9408782950726 0xe045cc8999092a) (w 0x43e226863b0c9a 0x9dc0eb81811195 0xbec17e81930196 0x43c26a8a9306ba)) (q (w 0xa4c06c83190276 0x19c02b80070296 0x43e06984d481b3 0x27dc42785070eb9) (w 0x1cec24b823d07ba 0x14438580c30a2a 0x19c02b80070296 0x43c06c87cf0fde))) (q (q (w 0x353209dc0d90f9e 0xc641ae81df023a 0x47425484d4823b 0x19c02b80d90276) (w 0xeb424541cd800e 0x1374132842f0ab2 0x23dc67688c709ca 0x3d40e682e50ef6)) (q (w 0x47426a818101c2 0x19c06c813b0632 0x38a033c00700ae 0xbec17e82bf0136) (w 0x60403380b51a9a 0xc64549835d0326 0x1c02b80d90276 0x15c288814e80af)))))))) (q (q (q (q (q (q (q (w 0x2d626888b880cf 0x1f4697809d0a39 0x20343c189ed016a 0x206440588b9003a) (w 0x15c03387eb0a22 0x2e433687d080cf 0x293205ac81b0cc6 0x8c421784d5093a)) (q (w 0x1d7c05a8509131a 0x38407380f501e2 0x20443f5880d0f06 0x6c2e58814816b) (w 0x19c40c80b513ce 0x1e0a58057000e 0x217202bcdfd0619 0x242fe40678c2a))) (q (q (w 0x2e61cf8d0e816b 0x1bd435283670372 0x10a42c680b103b6 0xf4c560859305c2) (w 0x1dfc3fc87bd0ff6 0x36607c867e8163 0x38e32685c70162 0xea422f80191291)) (q (w 0x123c249878508aa 0x135406884ca823b 0x105425780f3023a 0x27fc4fe841f092e) (w 0x1dfc3fc880309d6 0x38c06c811d8fea 0x171c3fd40e3800e 0x1fe40438bdf07a6)))) (q (q (q (w 0x259c385801e8277 0x4ec6e184e5034a 0x172c00d836b09aa 0x8d206ec4d901ba) (w 0x1eac079801b1a22 0x1fec05e85cb07a6 0x27f420e841f0b8e 0x1fe440184eb13fe)) (q (w 0x38c06c80dd0fea 0xef205ec0070c36 0x2814624824f07de 0xd7c0b68a01010e) (w 0x149c0c5819700ee 0x1fcc31485c710b6 0x1de42c88550f22 0x12d400c81130925))) (q (q (w 0x189c3a185410306 0x279c10d80f501e2 0xa4c24185cb0036 0x2a4c0c988550f22) (w 0xb5a06cc7f311be 0x11a422784970a32 0x1fcc2c180d909aa 0x216430e88550f22)) (q (w 0x2534127853681b3 0xe940788087140a 0x149c18f80fb0036 0x64c06c885b0b96) (w 0x1dc18c8a9311be 0x186c42c87f3000e 0x1de05e88550f22 0xb6c1da850d1619))))) (q (q (q (q (w 0x31404387430382 0xdac2e584d50036 0x14da06cc82309b2 0x82206ec0f501e2) (w 0x6c04381b307ea 0xc6442a82930b96 0x216c3f980d910c6 0x2f400380770b8e)) (q (w 0xcec28c819e80ef 0x126c24c861d05ae 0x227a05ec2e3092e 0xb3a06cc7fd12fe) (w 0x169412987a310d2 0x20e45cc8097085e 0x22e400e807d114a 0x21443fe82930906))) (q (q (w 0x186c06c87fd157e 0xe64585409780ee 0x94c19d822d10fe 0x139c021801d0196) (w 0x370c41488b91c56 0x211456d87fd01f2 0x186c04b84d50872 0x10e03b885d00ee)) (q (w 0x25e22c82430349 0x362071c5c51125 0xb6453b40d980ee 0xf1209dc28f01f7) (w 0x1f2409d889309d6 0x2f6c00487fd0e16 0x69209dc7fd01f2 0x1394071801f803e)))) (q (q (q (w 0x1ff409d84d51b86 0x1c30d80d90e16 0x1dc42e804300ee 0x1de08e87f28087) (w 0xc4c18a84d700e1 0x1f8c1f1846f07fa 0x3e42e387a110da 0x10c2e387fd10ba)) (q (w 0x3e4225889280e3 0x187c004809701b3 0x171c42e87fd0386 0x1c6021800700e2) (w 0x1fcc058864d00ed 0xebc27d4077800e 0x1aa46b181bb0a72 0x7ec18983150e0a))) (q (q (w 0x25e4064866d0ad6 0x2294268825507fa 0x5d42de897f0852 0x22e4075801d09aa) (w 0x1dc003862901f2 0x120c06484408163 0x119436c810f0fb2 0xe942b985ed0cda)) (q (w 0x1f6442d82550a4e 0x1dc05888590f22 0x25e418a83d480ef 0x22e400e80f90b7a) (w 0x217407c80eb09aa 0x10c30d80770ffa 0x3524236407780e2 0x120c1b5880313fa)))))) (q (q (q (q (q (w 0xc36a810f0fde 0xf4c5608429019e 0x2c63bf87cf0ff6 0x1eb40b284290b69) (w 0x5d444687e910f2 0x3e438580090bf2 0x7c25140e38162 0x13542e28dc309ca)) (q (w 0x1c2c05880e3003f 0xa340ea801281c7 0xabc25a85e303ea 0x1d0c1568d4d0566) (w 0x218c18c836f11be 0x33c3c8882306d6 0x38c3f987d91c4e 0x242fc80d88027))) (q (q (w 0x7c00987fd0e16 0x217400987fd0e16 0x1c03880770026 0x18f2009c0430c36) (w 0x172400980ab0aba 0x10e2848e0a803f 0x16fc335834f1c15 0x97c595817f1c9a)) (q (w 0x1c08a8b11047e 0x6c04385cd003e 0x7e2e480130ba2 0xeea038c2951c15) (w 0xaf203bc0ab02ba 0xe3c03b40d9817e 0x1c2ba80711c16 0x17242e8801b010e)))) (q (q (q (w 0xf406c40718026 0x21b444980770e9a 0x174400d81830f42 0x4400a86e680ef) (w 0x7c03b80710016 0x172433a8013000e 0x1d340978368803f 0x21c0c280c51a3e)) (q (w 0x19d426a85cf0036 0x1c600f86170b92 0x362c28483df04bd 0x1ecc5ec847b0ac6) (w 0x1de30b80e10156 0x1e84436864f1125 0x135430b807701b3 0x1c00f80710c32))) (q (q (w 0x7e2e486750026 0x1c608a826f037d 0x19f444980550035 0x15600380710342) (w 0x172402a80910775 0x1562e6844d14de 0x154008801508a1 0xa9a02ac44d14de)) (q (w 0x12f442382db016e 0x173411f819d03ee 0x1c0df84d915aa 0xe140218a5080ef) (w 0x174400d808700ee 0x1de00385cd09b2 0xa4c2e886770035 0x1542e480770b9a))))) (q (q (q (q (w 0x18640098675003e 0x12c42bc857e803f 0x9ec1de4055847e 0xf342f385ed0b1a) (w 0x15426e84df085e 0xe842e387fb0f7a 0x1de326877f090a 0x3444068852b0459)) (q (w 0x86c03b84d5009e 0x26438b8219043e 0x168418683ef01c2 0x172c00d808713ce) (w 0x2de3fc877f0fea 0xb4c33783cb0e75 0x125c34085350926 0x1fd4272851f16ca))) (q (q (w 0x16ca071c8030efe 0x17b46878607073e 0x137c21783cd0bce 0x1fec3de80df09ba) (w 0x87c10d80e30b8e 0x279c18680e10132 0xa4c2e5801b010e 0x200c30e877f0fea)) (q (w 0x14642c340e38ff2 0x17fc5178527089e 0x126c1aa8a030dde 0xe6c24b8499011a) (w 0x187407184d5009e 0x1dfc3fc80b71006 0x1c26286290fea 0x2de495812c811b)))) (q (q (q (w 0x87c10d8313035d 0xab40c8835d0f4e 0x8fc25885790c92 0x171c00d864d0a12) (w 0x13fa071c0070b96 0x1b8c2d1851f06f6 0x124c1298541092e 0xf346878393004a)) (q (w 0x87c10d8dfd09be 0x38407380f501e2 0x38c4f3819107de 0x23414984c50906) (w 0x172c00d80870c9a 0x147c3b3822c81c7 0x2532075c4e50a12 0xf345ef887d02f2))) (q (q (w 0xdf434e80eb09be 0x34410f84e904ca 0x38407380f501e2 0x13544f3819107de) (w 0x6c04385c701c6 0x38e04682930b96 0x47622384ad091d 0x25209dc4b1095d)) (q (w 0x52e34b863d0f2e 0xa5420384030e1e 0x52c39085a2829f 0xfec68780250a82) (w 0x6c14983cd0802 0x53c26f80f101ea 0x86410f821b1bfa 0xbb40c880e101ce))))))) (q (q (q (q (q (q (w 0x172c00d808713ce 0x1d8c09d811d0466 0x38c04680070906 0x21e20a5c013003e) (w 0x147c24b822d05ae 0x219424f8884829f 0x59c41b84da82bb 0x2f7c0208c5f079a)) (q (w 0x53c272815d0736 0x32c06880e1091a 0x13a426283ef025a 0x53c065825282cb) (w 0x1f40418521083a 0xc640958a96830b 0x8b40274197910a 0x32c12984cd009f))) (q (q (w 0x6140cb839b0772 0x13a40b2808300fa 0x61657a8bde82cb 0x53e0a7815d09ca) (w 0x38c0a5816509a9 0x7c0038013011a 0x2de28480b6811b 0x16c2fa817b042d)) (q (w 0x41c03084df0252 0x16e22381f30272 0x149c59e85090ed9 0xbcc2f585ed0bfe) (w 0x3c21782ad06ba 0x381447d8b990c42 0x3ec4288763025a 0x142409c400f8b9e)))) (q (q (q (w 0x104402d809080c3 0x1bc03087290776 0x173c13988fd001e 0x21fc176876306fe) (w 0x4c00f808d0ffa 0x317a007c00710a2 0x147c44384970a96 0x65413f8e4e80b7)) (q (w 0x13d418f85e7072e 0x317c6438a9311be 0x16c44388930a4e 0x18f42e7842f02ce) (w 0x21443b183ef1732 0x8942bb86aa80b7 0x237c18f8a970326 0x224c29383191526))) (q (q (w 0x173c17687a1110e 0x7f4007805b0106 0x7c04687fd10fe 0x3042d1400f8026) (w 0x87c10d886d0e9a 0x21c4f38dfd0322 0x1c007801b068e 0x3e00f808d0ffa)) (q (w 0x344246886d009d 0x8aa02dc3ef025a 0x31c0278119083a 0x1861cd80cb10da) (w 0xc6430e8181009d 0x20c03e825300c2 0x21fc02dc0cb00b6 0x1ff400784d509d2))))) (q (q (q (q (w 0x7c00984c5011a 0x20d42e58448801f 0x21c2007c013001e 0x8b429140618242) (w 0xc640a3838080df 0x113403087fd1126 0x4c00785cb003e 0x10c26f4061800e)) (q (w 0x2f8407080d9079a 0xb6c057407d825a 0x31454b874d03ca 0x1ff403e80070256) (w 0x172c00f806109aa 0x172c41a8013001e 0x20e298838080c3 0x137c40185050769))) (q (q (w 0x2dfc07080d705b6 0x13545ef89e7079a 0x1fd43bf87f90106 0x9bc247408d810e) (w 0x21c0414091889a 0xa3c16c87708107 0x404092834d0af2 0x2dc334870b033a)) (q (w 0x612057c4d90b8e 0x1f41f780af01d6 0x344274848d029e 0x279c1f780e101ce) (w 0x21c046808309aa 0x3840d9807480fb 0xeec2e3870911d2 0x543f78987022a)))) (q (q (q (w 0x6c03e800b0022 0x3c00f800700c2 0x7d45f4400f8026 0xd8439d82ad0bde) (w 0x38403b401f9482 0x279c10f821b07de 0x172c10c801b010e 0xbb40f78717003e)) (q (w 0x88200fc1150f9e 0x186293818b02da 0x1d63a3894d0e4d 0x954061805d0e95) (w 0x24c25a82431b96 0xf3468783930926 0x1d41d0805509be 0x21c10c80e1090a))) (q (q (w 0x171c17684bf13ce 0x45400f85cb0036 0x312406882c0803f 0x21c3f087bf07de) (w 0x172c069801b0b8e 0x7c26a811f09d2 0x4c00785c90c9a 0x214039401f800e)) (q (w 0x5c42cb84bf043e 0x1ef42e5801b010e 0x1dfc3fc87cf0b8e 0xb41e040558c52) (w 0x124c034857b0226 0xb6049875b0a5a 0x156c18c84f50c21 0x17643e8869111a)))))) (q (q (q (q (q (w 0x165c034ca3d1109 0x19b42b5805d0366 0x1d41d0802d04aa 0x86407380f51bfa) (w 0x6c25f89e7010e 0x15426282ed0b96 0x245411985c707d6 0x94a016c13b023a)) (q (w 0x32c068848d1b36 0x1fa4202861d045a 0x13a406987df0fb6 0x7c01684d5023e) (w 0x3c00980070b92 0x11ba016c7fd003f 0x2bd4280405590da 0x3d407880431bfa))) (q (q (w 0x6c4f3808701c2 0x1f8c24185490ba2 0x4c00f800f005a 0x10e00f800f0c3e) (w 0x123c2b2842f14f5 0xad42b4860a80bb 0x5143cc8bb70aa6 0x1e7c5db4073827e)) (q (w 0x279c2bb886d0dfa 0x1841e74075819e 0x173c43f886d110e 0x193431480750036) (w 0x1f8c0168073000e 0x1c021800f003e 0x1f7c3bd805a80c3 0x18426a811f01a6)))) (q (q (q (w 0x3c00984c50086 0x7c3f14043803e 0x3c4209405b801e 0xbe415982af03ae) (w 0xc6446f8a3d12f2 0x1e84436889300aa 0x16c0168255019e 0x1cea00fc01f0086)) (q (w 0x77c28a84b50186 0xdbc32f874c805b 0x172401680711126 0x7c007801303be) (w 0x150c3ad402d800e 0x10e2848505081e 0xb426a85c91b8d 0x114c0f8402d801e))) (q (q (w 0x70c02188710d82 0x1fa2021c1df0f9e 0x1f6c2628043017a 0x77c26a877b0f9e) (w 0x13541cd84170e16 0x228a021c7df03be 0x13642fc87d703ee 0x4d40b04055804e)) (q (w 0x10bc3d180fd05da 0x3f202dc027091e 0x18624b84b505ba 0x1734061802900b6) (w 0x9c00480550cea 0x3b0c0e04055821e 0x174400d808712fe 0x154013804d05da))))) (q (q (q (q (w 0x4d42184055821e 0x1f3c26788b90e72 0x9c02a805b8fb2 0x1d4c07c817480ab) (w 0x17fc32282e701fa 0x184247842f0bd6 0x5c0334061804e 0x135412a80c300c2)) (q (w 0x116a030c05501a6 0x123c55e80390152 0x125c58882e71a2e 0x30c27d84d50e76) (w 0x1fd43bf87f301a6 0xf0a01cc05500c2 0x135430a80fd05da 0xe4026802701a6))) (q (q (w 0x9c02d4039804e 0x1560138122809b 0x89a01cc0390099 0x2534462816903ba) (w 0x1aac28083db140a 0x12342bb80f50da2 0x21c6fe89e707de 0xd5c12a82ed0e7e)) (q (w 0x32406984c50a92 0x8fc57a404d819e 0x16e1c983a31a1e 0x34c26a804d0ce9) (w 0x38430b404d8072 0x135402680390702 0x221201cc05501a6 0x4fc0b888650706)))) (q (q (q (w 0x1f8c12a88d51afa 0x1424506404d8366 0x38142d3875b00ab 0x9c3ef8087115a) (w 0x1bf46be40618366 0x1340d9806111aa 0x18601380390052 0x93c19881fb0d79)) (q (w 0x130c040807b0136 0x22b408c8a0b126a 0x12ac3ec865b01de 0x6cc1ab87df0ef6) (w 0x35f2033c039004e 0x95446a8a0b127a 0x134326806100ce 0xa40d98039004e))) (q (q (w 0x18601387e2809b 0x142402a8d0709bd 0x1440f384d480cf 0x9c385801b009a) (w 0x184c49a40718072 0x196c3bd80ef1c12 0x6c0268029004e 0x5d442e407380e2)) (q (w 0x34c26a80759126 0x6541f04077867e 0x4640b1860f0a76 0x1c0c21781dd0662) (w 0x1b0408882070d7a 0xa6c14b807b0ac2 0x33c0a182490496 0x382449a812d0192))))))))) (q (q (q (q (q (q (q (q (w 0x1cc03b864d067e 0x6cc01c870b06ae 0x1c400d804d0052 0x17a42328440809b) (w 0x33c00140718bda 0x34c23284410daa 0x1e8429385ed0bd2 0x3e401c825510fe)) (q (w 0x1352039c0f101ea 0x9c039805101b2 0xe403080290e16 0x5541664073867e) (w 0x1b540388527110a 0xff40a081b70006 0x1314028897904aa 0x221203bc4d5004e))) (q (q (w 0x1d203ec85902ea 0x32406780c300ee 0x1c2c03980d309aa 0x1ce01c80610052) (w 0x4c42f586c105d5 0x31ac0af815918e6 0x137c1ff85c30bfe 0x15417b842f0cd2)) (q (w 0x19c4c6834b0a12 0xe4385802717b2 0x21fa02ac33f01c2 0xc36a80710a4e) (w 0x9541fe8141036e 0x135401384c500a2 0x1d240768e7080eb 0x1de432879910b2)))) (q (q (q (w 0x358c198843500e1 0xa0435c86ff0daa 0x17a42b580030a7e 0x149c0ec8141036e) (w 0x34c4bc825507fa 0x2172041c0cf0192 0x20c00485f9015a 0x33c061807500ee)) (q (w 0x15406984d50192 0xd5c03080730c9a 0xa401c870b004e 0x1562e7804d809a) (w 0xe4c3a684b50925 0x123436883db1a1e 0x33c0618dfd07de 0x2242039c0f50256))) (q (q (w 0x6ac0c98b1b0562 0x5c42cb8971176e 0x1bac36c80710a52 0x4ac6fe848d00e6) (w 0x13142c180f501e2 0x13406984d5019e 0x279c02a801b04aa 0x6c75580550036)) (q (w 0x384081404d80aa 0x134755807393ce 0x13603080550036 0x19c44240558b96) (w 0x5c4432892b0706 0x3e46be813f127a 0x9c46a825501c2 0x2162030c0390366))))) (q (q (q (q (w 0x38409581030b2e 0xe40d9806101f2 0x6a030c01b13ce 0x2ec2a040758bb6) (w 0x19c3f4857d009e 0x3c432d848d0eb6 0x1f6c07080e701ea 0x1f7c45683f10ef6)) (q (w 0x279c01c80270366 0x1efc2c9807502e6 0x1843ef801b0366 0x1ba03ac0270072) (w 0x196427a84f9073a 0x15dc18e8a0504f6 0x99410e80d101ba 0x1c544e68595129a))) (q (q (w 0x1dec3ed87df0036 0x19c3f4813301ea 0x196c3ad81df09aa 0xe401380e101ce) (w 0x1d4030801b0366 0x9e4306812c80cf 0x19c70489350136 0x6c030877b00ea)) (q (w 0x171c013802900aa 0x994027404d809a 0x18602687fc80ab 0x1fcc3bf80b109f9) (w 0x1f3c06984d500a2 0xe401380678e16 0x3062037c04d00c2 0x21c27d843f0a32)))) (q (q (q (w 0x1f3c3fd877f0fea 0xe403780270ff2 0x16045fa4075809a 0x161412986ab044e) (w 0x37c0d68085032a 0x21c4f3859712e2 0x230445983b100ea 0x1dfc3fa835702e2)) (q (w 0x1bc3de87fb0ff2 0x1f3c06480cf0072 0x1845008027009a 0x75c0fd881c80c3) (w 0x4ac2cb8971008a 0x279c037c0c9019e 0x1842c187f90efe 0x13401387cf0072))) (q (q (w 0x257201cc061113e 0x21c2010cc490042 0x164a026c6c11b0e 0x1862f6842f19ca) (w 0x6a03acea712b9 0x7f40e840778396 0x2360e4801a810b 0x6a054c2110035)) (q (w 0x7f449940ad8d1e 0x2c6665801a815f 0x251202cc1fd00b1 0x22c00d40b783fa) (w 0x22e0fe84f08037 0x4f205ec1fd1135 0xe400340c783fa 0x296052864481b3)))))) (q (q (q (q (q (w 0x25e04b80910011 0x3340a080d50aa1 0x205206ec1711176 0x14e42f440e38072) (w 0x12d405240eb8a7e 0x33406a8366814b 0xad43a680a500d6 0x2edc3cf81b1055a)) (q (w 0x21fc3fe86fd0922 0xa4c07187a110da 0x1ac03a887e814b 0xfc0e18525012e) (w 0x36444f8293014a 0x17ac2b48646807f 0x123c1c9842f0aaa 0x7c3f540758926))) (q (q (w 0x7c07140978072 0x20423f40a58072 0x12d403a407b80f6 0xabc14b862480eb) (w 0x60446f8a930326 0xfc2c188930632 0x4a01fc7fd01c6 0xe401f80e300e6)) (q (w 0x14440ba403f814a 0x171c01f40739016 0x13ac21389fc807f 0x9f415980dc81db) (w 0x57206ec35f06c2 0x173401f40ef8c3a 0xc641bb88ce807f 0x3e61c3841a81e3)))) (q (q (q (w 0x204c4d2818f0105 0x193401f80391022 0x20e04b8039003e 0x2eda032c06510fd) (w 0x28140b8880706b2 0x6cc034809784aa 0xe4016406984aa 0xe4028807281f7)) (q (w 0x406069806a80e7 0xe4009805180a2 0x1c2c07180a50526 0x3ee07180fb007e) (w 0x93419741039402 0xd8414e81dd043e 0x86c45d410786ba 0x2441b5410f835a))) (q (q (w 0x6cc0b880208123 0x1e0c4098811134a 0xbe2010c25501d6 0x33406e836706b2) (w 0x1e7c03a806b01aa 0x5c404b879d0e96 0xab412a80eb0526 0x17543b84075856a)) (q (w 0x13414282830e56 0xa4c38580830d82 0x172406c80fb007e 0xc9c11d404d81f6) (w 0x363a041c35d06c2 0x20c15780978566 0x1fe44018171021e 0x1fd43fd87eb0f7a))))) (q (q (q (q (w 0xfc02680390efe 0x28143288c48819b 0x204c0f489a50042 0x1d4078402184aa) (w 0x84034888d10fa 0x3643148103019a 0x8601f804d0072 0x8407d829300cd)) (q (w 0x87c2d84067807e 0xd741b0829d064e 0x206c039810080d3 0x8438582930072) (w 0x1ea039c03f009a 0x22ec2cb810f043e 0x1eb443c8c8d110a 0x19c01f804d111a))) (q (q (w 0x142026c0730206 0xfc01082930e16 0x3534040828c8043 0x5c442d8791129a) (w 0x364010885301da 0x2a4c10f821b0632 0x13446f82af0206 0x860398067007e)) (q (w 0x8601085c901f5 0x69201fc38b01f1 0x393a026cb7d17fe 0xb402140518b56) (w 0xe43e880070026 0x3c07140078042 0x1e01c80a5000e 0x2804003402d8b92)))) (q (q (q (w 0x1ce340858080cf 0x3c009801f0085 0xaa2007c0210072 0xb6c25a81f5017a) (w 0xcec6288a4c8027 0x2a1c132841f045a 0xfbc07a801309aa 0x21c408800713ce)) (q (w 0x1fac3c1880d0fa2 0x19c0108039001e 0x11ac5ae401f81b2 0x15f427f841f0142) (w 0xe0436e85230a3e 0x14442bb848d0176 0x30407080f501ce 0x1c4f3842d07de))) (q (q (w 0x21c40687830fd6 0x3c00f80390e7a 0x1cf40f080d900ce 0x7c06c8039001e) (w 0xafc25b4007805a 0x7e1528b70801f 0x22144468c9918bd 0xb602688708043)) (q (w 0x30f201cc2ef000d 0xce40d184250152 0x21ec5fd4043800e 0x17dc3e38b8300cf) (w 0x10e00383390086 0x1d042848d4f0eb1 0xef203ac0070686 0xca42c983f1064a))))))) (q (q (q (q (q (q (w 0x1943e288ad1aca 0x21fc448876f110e 0x1d440a87e30f42 0x1ee203ac64d0352) (w 0x1d04284898d0b3a 0x1c084834309e6 0x227c021807480f7 0x27a03ac0070346)) (q (w 0x34bc05983290942 0xa8c0328d650f8a 0x21b443f88910ede 0x30ec40a87e30f42) (w 0x227c0218075000e 0x164c206858880eb 0x224c032866315fe 0x27e3f187a110da))) (q (q (w 0x10bc03286f70bcd 0x27c3b78109183a 0x23400388871122 0x1a046c0070352) (w 0x1284028409f8e26 0x27dc3e2824d12be 0x98c37b861d1a5e 0x1f8c43f889300ca)) (q (w 0x27c3b7889100a3 0x227c03a808d0052 0x223c0848dec813f 0xdc40a88911aca) (w 0x1d4046809f0fc6 0x18201bc007113e 0x1a44124887f0a4e 0x167a03ac0070212)))) (q (q (q (w 0x1c14383390162 0x6a403a8028811b 0x36bc09a85d680eb 0x1f8c449876f15fe) (w 0x227c0d1808d00ea 0x307203ac007006e 0x2dcc18780ad0b5a 0x3840e2408d800e)) (q (w 0x1d644f8075011a 0x1a04fc261000d 0x1dc00340a58666 0x2a6253800680ef) (w 0x1a056c10d000d 0x42400340b18216 0x3361818006817b 0x1a06ac307000d))) (q (q (w 0xc2400340d98616 0x38e1a1800681bb 0x96a073c0390379 0xe407f40ed8072) (w 0x3d60d1800681e3 0x1a07cc339000d 0x9b400340fb866a 0x40e182800681ff)) (q (w 0x1a084c931000d 0x1a84003410b9282 0x4465c18006821b 0x1a089ca69000d) (w 0x190c0034115946a 0xc60188006823b 0x1a08fca07000d 0x30f400340af815e))))) (q (q (q (q (w 0x49601c8ad08243 0x1a094cc43000d 0x30ec003412b98a6 0x4ee3e180068267) (w 0x161209ec0390521 0x2eec00341458072 0x52e1688006828f 0x1a0a7ccd5000d)) (q (w 0xc0400341559316 0x16602c800682bb 0x1a0b0c337000d 0x6c00340b7816e) (w 0x22e04580068037 0x1a06dc0db000d 0x66c0034163878e 0x5b6447800682cb))) (q (q (w 0x1a0bdc5f7000d 0xe42d94181921a 0x62e6ef8006830b 0x1a01dc03b000d) (w 0x25ac00340c7818e 0x6462798006831f 0x1a0c9c457000d 0xe4134402f805e)) (q (w 0x66e01c850a832f 0x35a003c1a7000d 0xe403740d78072 0x67601c85de80df) (w 0x1a2083c039020d 0x227c44340398072 0x644284805e80d3 0x90c4e0405f81c6)))) (q (q (q (w 0x374282823f0cc2 0xf44335419189be 0x63c13881910206 0x4a41c681010252) (w 0x22b42c985a7079a 0x6a43f1887f00ca 0x1a407a8037113e 0x14840a28acc81eb)) (q (w 0x53c03084e504ae 0x33c2628119017a 0x1862c983d7079a 0x2d945fa82b30d59) (w 0x1dbc764847313a6 0x19445685ab00c2 0x21b440a887f1126 0x1a407a87e30f42))) (q (q (w 0x1860d48075113e 0x26c04e87bf0bd9 0x194c02e40698192 0x30c035874d096a) (w 0x1f8c03286e701a6 0x18404680b1015a 0x1fa201bc89f006e 0xf9202ec7e716b6)) (q (w 0xbc4024061889a 0xd2201bc03700eb 0x26642f9823f14d6 0x280400d8036811b) (w 0x1fa466485e6806f 0x10f444140b18f7e 0x3d66b287e2817b 0x18d425087bb039d)))))) (q (q (q (q (q (w 0x19444989ff049a 0x1bdc1518263022e 0x1e8443f885d0fc6 0x7aa07ac88701ea) (w 0x2052081c76f0262 0x40a07ac89101ea 0x359440a405180a2 0xd2081c3110fc6)) (q (w 0xd63f1802f01a6 0x221c43f804b10b9 0x12e01b81a900ee 0xa402180511121) (w 0x352021c037113e 0x5ec081811100ce 0x10c44f804b1122 0xdc44f804301ea))) (q (q (w 0x227c38580348087 0x1f8a01ac0370086 0x1944438197019e 0x227c42e80f301ee) (w 0x12e06184ce8087 0x10a40328197110d 0x4b4034801d10ba 0x13200ec89f0086)) (q (w 0x1b0443880ff005e 0xd444f870b003a 0x33c0cb401d806e 0x3cc07b8065110e) (w 0x2174080889f02ea 0x7403a87e31126 0x195200eca01006e 0x14a01ac53f0a7a)))) (q (q (q (w 0x280400d4037893a 0x154425401b803a 0x313200ec42910fa 0x17c099404389da) (w 0x217c1228270809b 0x6e39f801a80a3 0x1fa43ec8a570eb5 0xb7c1b240538fc2)) (q (w 0x125c07486e080bf 0x1d6133801a80cf 0x1dbc0558a7d10b9 0x6c0b0816d010e) (w 0x1fc40a407580ea 0x71c0f6875880ef 0x356037812c8157 0x1dc00d40e9810e))) (q (q (w 0x160c074407780ea 0x1f8c3d080e881e7 0x3a62c1801b10fe 0x1a4067832502b5) (w 0x41c1b0835d043e 0x317c233810f0442 0x20540748065110e 0x21b43f1887f0dfa)) (q (w 0x1d400d864d0f42 0xa72074c0770c52 0x3ca07ac24d055e 0x25c04140f38f42) (w 0x3cc0328887021e 0x224c37e881501ea 0x1e8443687e310fe 0x18a403a801b01d2))))) (q (q (q (q (w 0x34042407580ee 0x6040be82710b8e 0x171c03a400d823e 0x93430281e880ef) (w 0x119c03480cf02b6 0x23440b8856d18be 0x1f443c1880d1026 0x18d2042c8111032)) (q (w 0x129437686050ade 0x11c059856b1636 0x169c034858f0b22 0x80c0ff81c7025a) (w 0x258443e83110436 0x5bc0b482b71aca 0x6c09f8d0902e2 0x321c29d815a812f))) (q (q (w 0x35403480cf043e 0x2ce0a080f512e2 0x76443a80bd0441 0x8041b0835f12c2) (w 0x3a639b81410166 0x33c0ad85610419 0x25840c4825716e2 0x220c43e8d03119a)) (q (w 0x3d4074879910ca 0x6c326802b012e 0xd7c007835c812f 0x169c1f881c70622) (w 0x3e32688ad0b26 0x3ce10281ff00ad 0x1814358819b0bd1 0x40e0ad80030a82)))) (q (q (q (w 0x1dec03480250736 0x15b42ab87e1036a 0x1efc3ed80f30aa6 0x1f9c3f0800f0fbe) (w 0x25c3bd87df0f7e 0x193403b80850036 0x3e00d8075001a 0x6d46bb856b0dd9)) (q (w 0x25745f884670312 0x204c4d281710056 0x20443e88783101a 0x21c05940978c9a) (w 0x7d2059c1710e6e 0x34c3a4806b05d2 0xac0598d030186 0xfc41b384b28167))) (q (q (w 0x834456859302e6 0x35dc1cf832281e7 0x86c07981ff18be 0x12fc04c80df043e) (w 0x1efc3f089e7010e 0x1934059877b0fbe 0x18a42e380970c52 0x1d400d800d001e)) (q (w 0x3e6fe80d4801b 0x25e12682b10539 0x7ec3e2853b02a5 0x6d40d685271cd6) (w 0x165c0078069019e 0x21c0b880971bfa 0x94c6b640b38036 0x1a40678195036a)))))))) (q (q (q (q (q (w 0x5c42a989710b2e 0x2f4445808701ab 0x2ce00d80b30f52 0x1bc436984770881) (w 0x11841db856f0dda 0xa6c1fc86350bd6 0x33c30081690532 0x56c15c8d5e820f)) (q (w 0x41c04b820b041a 0x4b403480cf012f 0x21f4432879901a6 0x220c44280870c02) (w 0x282059c01b0166 0x9e44ad865707ee 0x317a050c0a3030a 0x37c0508173004a))) (q (q (w 0x28624085e9025a 0x1f9c66487e1010e 0x1f7c05887e90f7e 0x1dc059877b0fb6) (w 0x352051c00d0036 0x21c6fe800f0a4e 0x35600d800f8c52 0xd74392812f1085)) (q (w 0xab417388d10b42 0x220432086450ad2 0x1ac3a484b5091e 0x1e6400d80d30186) (w 0x3403b80d510ca 0x3ec06e41078146 0x9e41ae87d101bb 0x181c2f48249024a)))) (q (q (q (w 0x1ac43ed81d50a6e 0x3ee3bd81730006 0xec40ca82531011 0x317c643820b004a) (w 0x15c21d8b708223 0x29c32487d1055a 0x3ec0fd84c11b3e 0x1a406f811102e6)) (q (w 0x1f6c3bd8629025a 0x1efc3ef80930fd2 0x41c2e380870fc2 0x1d400d800d0146) (w 0x31c1448e84801b 0x29402f407582be 0x294085836480bf 0x6d40b483aa8127))) (q (q (w 0x28e104820b035a 0x1d24072812f0ed5 0x1e6409680c30ad6 0x2940648560814b) (w 0x16845b88b670e4a 0x21c05140a59022 0x28e432879904ea 0x28c10c80930149)) (q (w 0x9d43cc886510fa 0x28e00d8077001a 0x28c03b800f0165 0x3a4042400f8036) (w 0x10cc10c809301aa 0x28c0b8800f0c9a 0x3e00d8077001a 0x6d40d680690a6d))))) (q (q (q (w 0x14da042c2090416 0x17c08887d10436 0x1f6c3bd82750c52 0x332405040a38432) (w 0x37c05187e70162 0x21c096808500d2 0x1f6c3bd82750fd2 0x28e3f087bf0fbe)) (q (w 0x1f6c13a80870109 0x155a042c7e10fbe 0x37c0fd8537004a 0x155a034c12d00d2) (w 0x1a4101820108ce 0x24c3e8821b16e2 0x28c32680850432 0x1f6c3ef87bf0fc2))) (w 0x6c03b800f0ef6 0x6c6cb800d04ea 0x1b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(3,1139531114530275467),(4,121510666362994),(6,126456857804915),(9,75264524637600318206713903),(11,139104932995265),(13,1589294),(14,4746653364354336732086266631913506),(15,2028448957264014182868043046445090),(16,76170960747844225811013670),(19,1581239),(20,15705055338),(21,139104395567159),(22,76473745587107379572523122),(23,16107888754),(24,869288196906827891),(25,126456119214201),(26,8389435484),(27,4464630034776548106274),(28,20771499876441781772478168083892322338),(29,16980295873),(31,76473745650166570784825538),(32,17614360255194815228671485333272117254),(33,58829979230234),(37,12214558745),(38,16980336797),(39,123314676815754872056545314),(40,7121262966002171396211),(41,9298212975321401229366),(42,34760417793607569533845514),(43,450395700086562830),(44,9335106444225487724591),(45,626467483425127451552891748399),(46,9298276005923229720630),(47,136902151151792),(48,9298276030116714438770),(49,70730646931578211273465906),(50,1080992568865349731),(51,968324503527170077),(53,14362787926),(55,3911173644627768262683),(56,102158474949975365736874002),(57,247616118038947453094875906077),(58,9335133493863415980079),(60,35737819283495),(61,1139547059864821917),(62,9298194960925105897498),(63,9150666050926558060591),(65,170161123969741812274840900058752649314338),(68,1049401942277414950),(69,128657558495279),(70,76472638732920062295425212),(71,50029591142414),(72,9335174030109829513330),(75,766338323979549662432526463627087088060882562851750920198),(79,12282405043),(80,11419330894642318225394079344813216123385651937294),(84,873796743262683250),(85,626472622134709627167352119411),(86,14698111115),(87,9335106441476708581423),(90,9335174017465445458034),(91,1053945678844493871),(92,56629815271431),(93,30226429353103114723475462),(94,9150639029324633497699),(99,9335106449724656681007),(102,12685041819),(107,542255519939339204547548823579),(108,12617859226),(109,16174719090),(110,106114818875546),(111,58830448975883),(113,16980091037),(115,1342130966025822218),(117,7718346802),(118,1378131176279400466),(119,15053678197705318121559),(120,10404368996933625331722),(121,1382802749978196040931287809183357161607118858),(122,517949694966931494),(124,16980123837),(126,119858982486106),(127,12013690994),(128,14362787895),(129,741813904770403621324581943200820575662383478790758154246),(130,9298240005717674057815),(132,12349530259),(134,1139539913509396685),(135,3948067138273282482221),(136,19940752678828458016747413775208005642),(137,139104060408001),(138,120410617757835),(141,309521583517147093152097910813),(142,136904365744242),(143,139101174317210),(144,139101174431920),(145,15503638582),(146,20535779379),(147,136354006147224),(149,120960977617053),(153,139102919147677),(157,139103388999794),(158,65889777709046191922167814),(162,27202085446041802861789190),(163,132504104665261),(164,2028466285099280232428369197883398),(165,1139511322314227851),(166,124804368777350),(169,14905419600110310195234),(170,139104597278913),(171,9298212975319656136796),(173,264949393471234821048244518918),(174,986388935117963421),(177,1135044007577411756),(178,12282183794),(181,1117024664419754118),(186,118205889339418),(187,1044962120431878259),(188,10847144912192706764806),(191,136904701305001),(192,139101174382746),(193,1121523864993980569),(194,16322417255883433553510406),(195,1035927979517730870),(197,139104395952301),(198,2535600812171509643803119000346630),(201,139104328589480),(204,9298280536463375671411),(206,282280554353289553171869614098),(239,986406528108871734),(244,70730646814484620961644594),(252,131957100691503),(253,1823976541990764550),(263,1116998272919207993),(265,35737282355225),(266,1135035763588563019),(278,1837523629521952844),(279,36573769575498169610338338),(281,116561924391106),(283,563016481593196636),(287,1139532216458084546),(289,1121515618656944322),(291,32947139636544433371283490),(297,1841990940500246534),(306,224855966629898),(325,76473745654661923538010226),(335,136355549151319),(357,131954348630040),(359,224307083698201),(361,1837523629521862681),(362,9150404799262788091960),(374,1761297),(390,3689641575109122867214),(397,1747451636638908488),(414,1139532215182966941),(416,98968060395688),(418,819739254552182812),(419,9187559539076192723097),(429,9335038905077571535002),(433,9150639022727563444238),(435,1751918947952836614),(448,120410952908914),(454,98967590625448),(456,1085466478256726161),(458,563013182521303127),(464,1085484072456175761),(477,131956093304966),(484,9150620994039631102016),(500,1017933926738837618),(503,630798),(516,9187446939189165703303),(517,9335174016363585175666),(533,224852409786378),(534,105563317559360),(544,12470404365078758055954),(550,120410953375858),(571,1824007879146037254),(572,2454456319081743110180823825219618),(574,123616354697173141394153506),(605,15089846498554013696006),(607,100059920597039),(612,13623754766),(615,100061665476633),(624,4464562475833328328738),(637,450409996422144034),(647,1080992568059674638),(649,134704335839346),(651,15436898419),(667,255045873156951779398740230154),(672,25993897523210070565928966),(675,1841990941238583302),(679,1824026575273435208),(685,1010191112391569780621380780042),(689,70730241085215083955568755),(691,120402764980251),(693,213858702868490),(697,70730203750352729691340850),(702,224308761493592),(704,1837523629790265373),(715,463901001343385614),(716,1842020078632280078),(720,450395700019347473),(726,950359589014364275),(754,1139534964968824946),(760,9335174029561348718773),(761,118211728785612),(779,1892378),(782,1024077),(785,1837537374155407385),(787,309515235365168893407090982937),(805,4612136426223981314058),(809,118210990121095),(815,1121516718168154226),(817,224308761665636),(828,14315123789751604543522),(838,3350811),(845,3186983),(849,3350823),(850,3186987),(855,3186995),(864,1139547610090455154),(865,1099002568590942322),(866,3318099),(883,131951194357894),(891,1135039055613829235),(901,15705358563),(902,9335038907827223019674),(919,8633778856763591450706),(922,810742502202212376),(962,972895723186774090),(966,1121523313090437255),(985,16107880600),(1026,16107880630),(1040,986406525491798130),(1045,36574212369422328770519078),(1055,8486186851839771033647),(1080,1139547610090717298),(1081,1139547610493419634),(1092,9298280537012527595635),(1098,981904029939548275),(1121,1080956830509482038),(1126,544971292731129894),(1147,1117010367546597430),(1150,136901480038553),(1161,1103501219409182857),(1182,8486484158686758821927),(1189,544998782736703544),(1193,563016481592983602),(1200,66524816007216),(1218,138553096110173),(1234,8634112159971199967296),(1249,1139539913039519898),(1257,68723839270941),(1267,385050),(1275,8389328925),(1278,8389353560),(1280,1974318),(1322,123617277192009961460531234),(1327,14362787992),(1335,127008023134343),(1363,481941791085092911),(1416,136904701567177),(1426,1049465720126505143),(1431,1121523865061089449),(1457,68727597441077),(1458,68725651284021),(1459,117269494144196338226946082),(1464,122105197422654854925770786),(1470,981904030141407378),(1502,15638126793),(1510,1139531665762648237),(1514,1135026965750415424),(1519,56630687907854),(1520,1080990360245190670),(1550,1053962723422060682),(1583,517972787932479526),(1603,517972787999858726),(1664,1035911480870297639),(1668,9150620988537844391975),(1671,4966629423),(1687,991305),(1714,66524816048183),(1724,1135043460169924701),(1739,1269807),(1751,16107307089),(1753,136355549724761),(1784,131956026343451),(1786,7181393949),(1790,3154403342),(1808,824194469158313998),(1830,131953476337832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576540 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2dc2007c0870035 0x7ec40a80f510da 0x324106820b036a 0x1a600d8dfd019e) (w 0x6c1c9805b0a1d 0x12d431c889080b7 0x5dc2498569092e 0x59c14c874d00b6)) (q (w 0x4b407080c300d2 0x1a644380d300d6 0x125c25a84fb01f9 0x2c44075848f06b6) (w 0x60405582490b5a 0x1a407c8075023e 0x37f4096806b01c2 0x1a62e4801b01a6))) (q (q (w 0x1a203ac0790415 0x32007c00d001e 0x3c034c7e30b92 0x32007c00d0b9a) (w 0xabc4e940778b9a 0xf4c2b5814516ce 0x124c1c98d0f07ae 0x21b4443874d096a)) (q (w 0x30c0648dfd00ea 0x3741c64075819e 0x82410c805f00a2 0xc604580310352) (w 0x66401882cb1be1 0x4b40708075102a 0x30c069806b1126 0x6c006800f00ee)))) (q (q (q (w 0x25a018c01b010e 0x21b444388910dee 0x3246fe85491126 0x6c09680d3019e) (w 0x3c0068031010e 0x832007c01b00ee 0xabc14c803182b6 0x17e24b878480a3)) (q (w 0x3600685c9001d 0x3e0a980cf08ed 0x4ca006c00d00d1 0x21c710406980f6) (w 0x1de5b1814880eb 0x2ef41dd8b2f000d 0x1c3412182330812 0x12ec1674079821a))) (q (q (w 0x304070807910ba 0x1e843a689e7017e 0x17341a3851710da 0x188a03cc01b001a) (w 0x1ee313835d14aa 0xfbc03a82130436 0x1e8404388930e9a 0xd1c03c881510da)) (q (w 0x3400d85cd004e 0x8cc329813880f3 0x9c034870d1386 0x94c1678540810b) (w 0x2172049c09901ee 0x38400c8093010a 0x21b43d089e702d6 0x120c00d800d0526))))) (q (q (q (q (w 0x198a042c5cd00f2 0x22441868b6308fa 0x21b40438893012f 0x1e404288150f42) (w 0x1e6006801b004e 0xfbc096804700a9 0x21c426887f17c2 0x173400d87a110da)) (q (w 0x2f34204405580f2 0x1c01f823f0776 0xfe0c985f11c9a 0x38433581ed01b1) (w 0x37d43b7812d067a 0x221c588803f10ba 0x5fc0c985f11c9a 0x1b9a01fc01b03f2))) (q (q (w 0x1e3416d81090296 0xfc30b87b301c2 0x15400681f902fe 0x1dba01fc01b010e) (w 0x11e402682bf00e6 0x125424b88950a3e 0x87c10d805b0926 0x3843d0886d061a)) (q (w 0x152400d8d2f13ce 0xaa4461800680b7 0x8bc42e82ad0ac6 0x16c4268db3006e) (w 0x1e8443682930a92 0x1644488027102a 0x1e00d89e701c2 0xc6c15f84a11295)))) (q (q (q (w 0x37c00c83670cf2 0x34bc003806502d6 0x279c10d821f0132 0xfc448830d07de) (w 0x1e840438815110e 0x6c006802710da 0x2c940c1400780aa 0x125c3a6849305b6)) (q (w 0x1874436857d05a6 0x40bc820c806f 0x13140ae80f10352 0x295401b40018526) (w 0x224c3d0886d06ba 0x6c0138815043e 0x60c2af8492806f 0x189c3a6403f896a))) (q (q (w 0xdc15682a9007e 0x21b400d821b043e 0x9c40a88930f42 0x2054436801b00ae) (w 0xf43254037804e 0x279c04580e10ac6 0x21b4426810507de 0xf644980870f42)) (q (w 0x1d3406f842b0c45 0x1941a383ef13ce 0x1e84436801b006e 0xf404b88871126) (w 0x1e840438893102a 0x34013800710da 0x179a003c0550036 0x172400340378142)))))) (q (q (q (q (q (w 0x13c2168070807b 0x94c16d82490daa 0x5cc15482ab0006 0x26406f811102ce) (w 0x20444d289e707de 0x21c3c1880d1026 0x147a001c629004e 0x151c05d855b09ee)) (q (w 0x216c026876d01ca 0x21f41f780c10126 0x160201fc8690e96 0x13e291851f083e) (w 0x1dac07285470176 0x3040498859009a 0x442026c74907de 0x149c06f80f303fe))) (q (q (w 0x13202acdfd0132 0x4c01f805510ca 0x193431482930906 0x21c2e38dfd13ce) (w 0x34400e8040807f 0x212c43e83ef0736 0x13c3b5401d8132 0x36413280e3045a)) (q (w 0x59c10681a9036a 0x3143a482db0552 0x7402a884907de 0x279c070864d0c52) (w 0x21a2020c0871bfa 0xfc020886500aa 0x18a403a89e70436 0xc043864d0b8e)))) (q (q (q (w 0x3400385c7007a 0x187403d403f8036 0x2164000876a8083 0x56434686a30b32) (w 0x21240b180ef072a 0x1043a4801311fa 0x264432888510fa 0x1d410f821b13ce)) (q (w 0x604385c71bfa 0x10644680410e95 0xc9c04180df0a6d 0x26402080550a4e) (w 0xd746fe821f0436 0x37c0608184809b 0x54443480eb0e8a 0x442027c0990a72))) (q (q (w 0xab406f82a902ce 0x13c020804d0a4e 0x279c04c86290526 0x37f403a821f0436) (w 0x22400e4041810e 0x27c0b380eb1112 0xb6c47e82a90492 0x37f400080410026)) (q (w 0x604385c713ce 0x2d9c34d81790061 0x40014013843e 0x6c01e803f0b8e) (w 0x17a000c007001a 0x202c5ea83d309d6 0x162c2f440039036 0x8c0768d0f041a))))) (q (q (q (q (w 0x2d9c00986af004a 0x76073820c8027 0x4e0438dfd0025 0x17aa011c5c7000d) (w 0x632012c09b013a 0x180c0f440318102 0x2bc1b382490636 0xfbc69780050032)) (q (w 0x206440687830792 0x37c0708099004e 0x171c40989a513ce 0xfe013801b1036) (w 0x171c40989a5006d 0x204440c803f0c02 0xa4c0438783101a 0x6c003800d004e))) (q (q (w 0x7a01fc001007a 0x15200fc6050c06 0x222c441830d0436 0x21c6fe89e710ea) (w 0x17ac00f80748083 0x3074124842f01d6 0xfbc6978005015e 0x3840438dfd0066)) (q (w 0x2162026c04113ce 0x7c03180930ae6 0x2bc12480eb061a 0xfbc69780050032) (w 0x21c6fe82930066 0x10402689e701c2 0xe7c08140058036 0x3cc0ff8c5f0042)))) (q (q (q (w 0x149c10d821f01be 0x221443c888d061a 0x37f404c8041000a 0x6c149808713ce) (w 0x401e800d0046 0x91c11b4005807e 0x254c220837908c6 0x2d9c36286af01da)) (q (w 0xc3410d821f16e2 0x7200ccb631bfa 0x86c5b385370d4a 0x18ca00ecdfd061a) (w 0x254c2f484870a9a 0x1abc00c820d01da 0x745b380f7008a 0x945b1812d061a))) (q (q (w 0x17a4092835c8033 0x7ec30383270d66 0x86c08881730a6e 0x220c05e830d01be) (w 0x21c6fe88751116 0xc3200ec9e70132 0x37f4432887d0026 0x4e4f38099010e)) (q (w 0x37f400c8527006d 0x5cc0c240198c02 0x21a40758c8701be 0x4c00c853b0a72) (w 0x26400e860116c6 0x171c04389e71bfa 0x401e803f000a 0x1c00682930036))))))) (q (q (q (q (q (q (w 0x1f6402187e08003 0x3840b240058eb6 0x6c0438001025a 0x36000802e800f) (w 0xe2009ca5f0b8e 0x4a00cc3610436 0x30c3e84013800e 0x244017401d8e7a)) (q (w 0x1724017401f8002 0x8e52f80218002 0x165c41f827902b5 0x1d2c39a818906ba) (w 0x30c06787450e92 0x4ec017802b0192 0x400980230e16 0x7c107801b010e))) (q (q (w 0x12c3ec401f803a 0xce39c802583be 0xe200fc001003e 0x12fc10d821f00a2) (w 0x1d1439987530e96 0x32406180cf1a02 0xcc00d80870002 0x74009801f0002)) (q (w 0x760038a5f0046 0x2dc2dc85130be5 0xac2f2866b0cd2 0xc4400fc0010036) (w 0xde03781748067 0x226201cc2b300a1 0x21d43d48d090032 0xba01ec0010036)))) (q (q (q (w 0xbe000803b0b8e 0x8401d403f803a 0x252020c01d0043 0x49c489806d1042) (w 0xac1c880a90742 0xfa40568137091e 0x1a422681df0d86 0xec2f280270702)) (q (w 0x400e80db002e 0xab424b82d48087 0x31c0908513091e 0x5540c585d90bfe) (w 0x5c02180090226 0x6c02081f90e16 0x74000803b004e 0x9c0114017807e))) (q (q (w 0x9041a04023803a 0x33431f814706ca 0x11341f486c3091e 0x27f201fc0db0702) (w 0x1d4c27583d300be 0x9c01f80c301fa 0x1c2c00081f9002e 0x4c014801b0046)) (q (w 0x740138a5f003a 0xfe01384ce8053 0x1f640ef80c500d5 0xa439c8027007e) (w 0xa6000801d004e 0x3f401fc3ef09c1 0x37f403087450ea2 0x1c2c0008a5f0186))))) (q (q (q (q (w 0x6c043801d004e 0x1ce40128a5e8083 0x4c00b80010082 0x7401380290046) (w 0x5e07c801e8027 0x1f8c006c00d0201 0x7e06987d0803b 0x72011c03700d5)) (q (w 0x7c0114025800e 0x1f44408880b1036 0x67200fc01b0f06 0x20ac466853b0286) (w 0x171c012402382e2 0x34c1c0806a8053 0x1062e4800c806f 0x10e000865f0025))) (q (q (w 0x15e443940458202 0x4438828b0972 0x35c4f3404b8026 0x1f7c3f1804b0fd2) (w 0x77c03581230e16 0x1143bd87db0fa2 0x11601480010036 0x1b0407f80b50059)) (q (w 0x2df2016c0130002 0x21c420580ff096a 0x474009802b0d82 0xc00f402b8002) (w 0x6404380388007 0x1cbc3c8885b127a 0x123c2178157006a 0x6c00080c9019e)))) (q (q (q (w 0x1c2c0158013096a 0x66385802b130a 0x165a00fc2151a1d 0x343c42c813d0092) (w 0xe6275808713ce 0x37f45b380470ad5 0x21c4f384bf1a1e 0x7c01c803516ca)) (q (w 0x32406784930726 0xac00d8013096a 0xc00c81190e16 0xa4385800d0056) (w 0xe08080450082 0x36009812f00a5 0x1c5200ccaa700d5 0x1f6c3bd85a1001a))) (q (q (w 0x48c385802d0036 0xa402280030fa2 0x1e0c043803e8007 0x172400e400d901a) (w 0x2064006880a803b 0xdc066808c801b 0x41f485e5089a 0x40400e80290e16)) (q (w 0x2f7c2b389e6803f 0x1f7c00d80870a3e 0x77c47b806b003a 0x7e001801f0002) (w 0x2dc424583990a9d 0xc40958057085e 0x32c272875b16c6 0x1f7c47b851f13ee)))))) (q (q (q (q (q (w 0x1f6c3e887e70fd2 0x18403580d30ef6 0x6c3858001003e 0x7e001801d0052) (w 0x7c001800d0035 0x13ec28c805e801b 0x2184043836307a6 0xae43a87a91116)) (q (w 0x6c01580331ac9 0x6c03f80010012 0xa400681010e16 0xae00f8003003a) (w 0x4b41e980b90125 0x120c3ed877b010e 0x6c3ef87d90fc2 0x1f843ec87df0032))) (q (q (w 0x74014801b0056 0xacc0074019803e 0xf4087817516ca 0x222c44c88611af2) (w 0x6c43a88830f52 0x2212007c0d300d6 0x1e6442c807d00ee 0x8c00d402b90ca)) (q (w 0x324067802b0002 0x25846b2821b043e 0x34069806b001e 0xa400d801f0032) (w 0xd12006c003003a 0x27f438a84a50236 0x1f9c3f487d90b42 0x343bd87db0fa2)))) (q (q (q (w 0x4c00d801f0032 0x84001c0070006 0x360178002800f 0x179407c844d0119) (w 0x3e001803b0002 0x1f64098808f0009 0x3c00480170e2a 0x1c006870b03f2)) (q (w 0x4d4013801b010e 0xc000803b0026 0x1c3c033851e800b 0x4d400940078e3e) (w 0x10c40240098006 0x3600185c9004e 0x29bc0a684c90229 0x22c002844d00c2))) (q (q (w 0x36bc00d80870b9a 0x3400085c90012 0x9c14f806a801f 0x24006800f0006) (w 0x4c4009400d8b92 0x34c0c3400f8006 0x9c021801780d6 0x66001800d0012)) (q (w 0x1ac00780d300b9 0x34385801900c2 0x9c00280290002 0xbb400340018006) (w 0x40048131130a 0x5c0018013000a 0xc01380250b92 0xe00580018012))))) (q (q (w 0x2002c3750001 0x44000400786e2 0x2e00a80008013 0x138a006c3730001) (w 0x3600680051b2e 0xc004800b0dcd 0x1424a881e8007 0xa002c001000e)) (q (w 0x172400140079402 0x208c1e98bdf105a 0x20c40438005001a 0x1c00080030b8e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  intro h11 h15 h31 h39 h48 h55 h56 h59 h61 h64 h79 h80 h95 h112 h119 h123 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4063,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1132,(R u98 Z1938 98),Z2966⟩,⟨⟨(R u15 Z317 15),Z4155,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1306 18),Z2166,Z3328⟩,⟨Z650,Z1478,Z2361,Z3847⟩,⟨Z960,(R u98 Z1731 98),Z2697,Z3986⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1190,(R u48 (R u39 Z2020 39) 48),Z3013⟩,⟨(R u1 Z424 1),(R (R Z1388 u75 75) u95 95),(R u48 Z2235 48),Z3505⟩,⟨(R u80 Z700 80),Z1509,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3910⟩,⟨(R u82 Z1007 82),Z1770,(R u119 Z2739 119),(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4102,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1226,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 (R u11 Z517 11) 15),Z1411,(R Z2274 u112 112),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),Z1535,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z1052,(R u98 Z1829 98),Z2800,Z4027⟩⟩,⟨⟨⟨Z275,Z4131,Z275,Z275⟩,Z1262,(R u34 Z2119 34),Z3222⟩,⟨Z618,Z1436,(R Z2327 u125 125),Z3747⟩,⟨(R u82 Z912 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u119 Z2632 119),Z3948⟩,⟨(R u18 Z1089 18),Z1888,(R Z2911 u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z1955,Z2978⟩,⟨⟨Z329,Z4159,Z329,Z329⟩,(R u82 Z1323 82),(R u11 Z2179 11),Z3424⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),Z2365,Z3866⟩,⟨Z970,(R u98 Z1737 98),Z2710,Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,Z2056,Z3071⟩,⟨(R u65 Z441 65),(R (R (R Z1392 u75 75) u95 95) u123 123),(R u48 Z2242 48),Z3524⟩,⟨Z722,Z1514,Z2511,(R Z3914 u56 56)⟩,⟨Z1023,(R Z1795 u103 103),Z2761,Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 (R u11 Z524 11) 15),Z1418,Z2283,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1541,Z2594,Z3934⟩,⟨Z1063,(R u98 Z1840 98),(R u127 (R u119 Z2837 119) 127),Z4031⟩⟩,⟨⟨⟨Z288,Z4143,Z288,Z288⟩,Z1274,(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z622 15),Z1440,(R u48 Z2331 48),Z3773⟩,⟨Z922,(R u34 (R u1 Z1663 1) 34),Z2647,Z3954⟩,⟨(R u82 Z1107 82),(R Z1904 u103 103),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4073,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u119 Z1159 119),(R u39 Z1971 39),Z2991⟩,⟨⟨Z363,(R Z4163 u56 56),Z363,Z363⟩,(R u82 Z1334 82),(R (R Z2220 u75 75) u123 123),Z3489⟩,⟨(R Z666 u79 79),Z1500,(R Z2377 u112 112),Z3899⟩,⟨(R u18 Z974 18),(R u98 (R Z1745 u66 66) 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3997⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,Z1214,Z2065,Z3091⟩,⟨(R Z455 u75 75),Z1398,Z2257,Z3559⟩,⟨(R u80 Z815 80),Z1526,Z2537,Z3918⟩,⟨Z1037,(R u34 Z1802 34),Z2781,Z4017⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1245,Z2106,Z3195⟩,⟨(R u15 (R u11 Z530 11) 15),Z1425,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3670⟩,⟨(R u18 Z898 18),Z1547,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3938⟩,⟨Z1072,(R u39 Z1855 39),(R u127 (R u119 Z2850 119) 127),Z4035⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4147,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1285,(R u98 Z2148 98),Z3317⟩,⟨(R u15 Z630 15),Z1452,Z2337,Z3799⟩,⟨Z935,(R u98 (R u65 Z1689 65) 98),(R Z2673 u56 56),Z3958⟩,⟨(R u82 Z1114 82),(R u34 Z1911 34),Z2947,Z4054⟩⟩⟩,⟨⟨⟨⟨Z88,Z4077,Z88,Z88⟩,Z1182,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2997⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4167,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u11 Z1349 11),(R u48 Z2224 48),Z3496⟩,⟨Z671,Z1504,(R u48 Z2446 48),Z3903⟩,⟨(R u82 Z997 82),Z1754,(R u119 Z2730 119),Z4005⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4098,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,Z2076,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z498,Z1403,Z2269,Z3598⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1530,(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z1044,(R Z1824 u164 164),Z2793,Z4021⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4127,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1254,Z2114,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z565,Z1429,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨(R u82 Z906 82),Z1617,Z2623,Z3943⟩,⟨(R u18 Z1081 18),Z1872,(R u119 Z2889 119),Z4040⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4151,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1293 18),(R u98 Z2157 98),Z3323⟩,⟨(R u15 Z634 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2343 48),Z3816⟩,⟨Z941,(R u34 Z1723 34),Z2690,Z3982⟩,⟨(R u82 Z1121 82),(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1135,(R u98 Z1942 98),Z2968⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4156,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u82 Z1316 82),Z2170,Z3372⟩,⟨Z651,Z1479,Z2362,Z3848⟩,⟨Z961,(R u98 Z1732 98),Z2700,Z3987⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4084,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1199,(R u48 Z2026 48),Z3015⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),(R u48 Z2236 48),Z3506⟩,⟨(R u80 Z701 80),Z1510,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3911⟩,⟨(R u82 Z1009 82),Z1780,Z2745,(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4114,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1227,Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 (R u11 Z518 11) 15),Z1412,(R Z2275 u112 112),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),Z1536,(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z1057,(R u98 Z1836 98),Z2802,Z4028⟩⟩,⟨⟨⟨Z276,Z4132,Z276,Z276⟩,Z1265,(R u34 Z2122 34),Z3223⟩,⟨(R u15 Z619 15),Z1437,(R (R Z2328 u111 111) u125 125),Z3749⟩,⟨(R u82 Z914 82),(R u80 Z1649 80),(R u119 Z2633 119),Z3950⟩,⟨(R u18 Z1094 18),Z1898,Z2912,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4069,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u39 Z1959 39),Z2981⟩,⟨⟨Z332,Z4160,Z332,Z332⟩,(R u82 Z1325 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3445⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),Z2374,Z3868⟩,⟨(R u18 Z971 18),(R u98 Z1739 98),Z2719,Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4091,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1211,(R (R Z2058 u103 103) u112 112),Z3085⟩,⟨(R u65 Z449 65),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2247,Z3545⟩,⟨(R u15 (R u11 Z735 11) 15),Z1515,Z2512,Z3915⟩,⟨Z1025,Z1799,Z2762,Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4119,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,Z2096,(R Z3123 u128 128)⟩,⟨(R u15 (R u11 Z525 11) 15),Z1421,Z2285,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),Z1542,Z2597,Z3935⟩,⟨Z1064,(R u98 Z1841 98),(R u127 (R u119 Z2841 119) 127),Z4032⟩⟩,⟨⟨⟨Z293,Z4144,Z293,Z293⟩,Z1277,(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z624,Z1444,(R u48 Z2332 48),Z3774⟩,⟨Z924,(R u34 (R u1 Z1666 1) 34),Z2655,Z3955⟩,⟨(R u82 Z1108 82),Z1905,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1162 119),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2992⟩,⟨⟨(R u80 Z394 80),(R Z4164 u56 56),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1341,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3491⟩,⟨(R Z667 u79 79),Z1501,(R Z2378 u112 112),Z3900⟩,⟨(R u18 Z981 18),Z1746,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3998⟩⟩,⟨⟨⟨Z184,(R Z4095 u56 56),Z184,Z184⟩,Z1215,Z2067,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z478,Z1399,Z2258,Z3560⟩,⟨(R u80 Z817 80),Z1527,Z2538,Z3920⟩,⟨Z1038,(R u34 Z1810 34),Z2782,Z4018⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,Z2109,Z3196⟩,⟨(R u15 (R u11 Z531 11) 15),Z1426,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),Z1551,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3939⟩,⟨Z1075,(R u39 Z1866 39),(R u119 (R Z2855 u103 103) 119),Z4036⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4148,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1286,(R u98 Z2151 98),Z3318⟩,⟨(R u15 Z631 15),Z1453,Z2339,Z3800⟩,⟨Z936,(R u98 (R u65 Z1692 65) 98),Z2678,Z3959⟩,⟨(R u82 Z1115 82),(R u34 Z1916 34),Z2948,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4078,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1184,Z2011,Z2998⟩,⟨(R u11 (R u1 Z420 1) 11),(R u11 Z1355 11),(R u48 Z2228 48),Z3498⟩,⟨(R (R Z694 u16 16) u142 142),Z1506,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3905⟩,⟨(R u82 Z998 82),(R u39 Z1763 39),Z2732,Z4006⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1223,Z2077,Z3111⟩,⟨(R Z509 u66 66),Z1404,(R Z2270 u112 112),Z3602⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z1532,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z1046,(R u98 Z1826 98),Z2794,Z4023⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4128,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1256,Z2115,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z604 80),Z1430,(R Z2324 u111 111),Z3726⟩,⟨(R u82 Z907 82),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2624,Z3944⟩,⟨(R u18 Z1083 18),Z1877,(R u119 Z2891 119),Z4042⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4152,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1297 18),(R u98 Z2158 98),Z3324⟩,⟨Z637,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2344 48),Z3817⟩,⟨Z948,(R u34 Z1726 34),Z2691,Z3983⟩,⟨Z1126,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4065,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,(R u98 Z1948 98),Z2969⟩,⟨⟨(R u39 Z319 39),Z4157,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1319 82),Z2172,Z3417⟩,⟨Z652,Z1481,Z2363,Z3849⟩,⟨Z963,(R u98 Z1735 98),Z2706,Z3988⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4088,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R Z1205 u56 56),(R u48 Z2029 48),Z3016⟩,⟨(R u65 Z437 65),(R (R (R Z1390 u75 75) u95 95) u123 123),(R u48 Z2240 48),Z3517⟩,⟨Z707,Z1512,Z2488,Z3912⟩,⟨(R u82 Z1011 82),Z1781,(R Z2751 u125 125),Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1228,Z2089,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 (R u11 Z519 11) 15),Z1413,Z2276,Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),Z1539,(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨Z1058,(R u98 Z1837 98),Z2804,Z4029⟩⟩,⟨⟨⟨Z281,Z4141,Z281,Z281⟩,Z1268,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z620 15),Z1438,Z2329,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1654 u95 95) u128 128),(R u119 Z2639 119),Z3951⟩,⟨(R u18 Z1095 18),(R Z1900 u103 103),Z2922,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u39 Z1962 39),Z2989⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4161,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3449⟩,⟨Z664,(R Z1498 u125 125),Z2375,Z3895⟩,⟨(R u18 Z972 18),(R u98 Z1740 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3995⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,(R (R Z2059 u103 103) u112 112),Z3086⟩,⟨(R u65 Z450 65),Z1394,Z2252,Z3546⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1516,Z2513,Z3916⟩,⟨Z1027,(R u34 Z1800 34),(R Z2776 u56 56),Z4015⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4120 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1239,Z2102,Z3177⟩,⟨(R u11 Z528 11),Z1423,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),Z1545,Z2598,(R Z3936 u56 56)⟩,⟨Z1069,Z1852,(R u127 (R u119 Z2843 119) 127),Z4033⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4145 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1280,(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨Z626,Z1446,(R u48 Z2333 48),Z3793⟩,⟨Z926,(R u34 (R u1 Z1668 1) 34),Z2656,Z3956⟩,⟨(R u82 Z1109 82),(R u34 Z1906 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4075 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u119 Z1168 119),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2994⟩,⟨⟨Z402,Z4165,Z402,Z402⟩,Z1343,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3493⟩,⟨(R Z668 u79 79),Z1502,(R Z2379 u112 112),Z3901⟩,⟨(R u18 Z983 18),(R u39 Z1751 39),(R u119 Z2727 119),Z4002⟩⟩,⟨⟨⟨Z185,(R Z4096 u56 56),Z185,Z185⟩,Z1216,Z2070,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z483 u2 2),Z1400,Z2259,Z3561⟩,⟨(R u80 Z820 80),Z1528,Z2539,Z3921⟩,⟨Z1039,(R u34 Z1811 34),Z2787,Z4019⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,Z2111,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u11 Z532 11),Z1427,Z2307,Z3703⟩,⟨(R u82 Z901 82),Z1552,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩,⟨Z1076,(R u39 Z1867 39),(R u119 Z2886 119),Z4037⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4149,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1288,(R u98 Z2152 98),Z3319⟩,⟨(R u15 Z632 15),Z1455,(R u48 Z2341 48),Z3810⟩,⟨Z937,(R u98 (R u65 Z1694 65) 98),Z2681,Z3960⟩,⟨(R u82 Z1119 82),(R u34 Z1917 34),Z2958,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4081,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,Z1185,(R u48 (R u39 Z2013 39) 48),Z3003⟩,⟨(R u11 (R u1 Z421 1) 11),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2229 48),Z3500⟩,⟨(R (R Z695 u16 16) u142 142),Z1507,(R (R u48 (R (R Z2457 u16 16) u47 47) 48) u176 176),Z3907⟩,⟨(R u82 Z999 82),(R u39 Z1764 39),Z2736,Z4007⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,Z1224,Z2080,Z3112⟩,⟨(R Z510 u66 66),Z1406,(R Z2271 u112 112),Z3603⟩,⟨Z830,Z1533,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z1048,(R u98 Z1827 98),Z2795,Z4024⟩⟩,⟨⟨⟨Z244,(R Z4129 u56 56),Z244,Z244⟩,Z1259,Z2116,Z3220⟩,⟨(R u80 Z610 80),Z1432,(R (R Z2325 u111 111) u125 125),Z3742⟩,⟨(R u82 Z909 82),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u119 Z2627 119),Z3945⟩,⟨(R u18 Z1087 18),Z1886,(R u119 Z2892 119),Z4043⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4153,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3325⟩,⟨Z638,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2345 48),Z3823⟩,⟨Z951,(R u34 (R Z1729 u2 2) 34),Z2693,Z3984⟩,⟨Z1129,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),(R Z4061 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z1949 98),Z2972⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4158 u56 56),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u82 Z1322 82),(R u11 Z2174 11),Z3422⟩,⟨Z653,(R (R Z1495 u95 95) u125 125),Z2364,Z3854⟩,⟨Z966,(R u98 Z1736 98),Z2707,Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1208 u56 56),Z2053,Z3017⟩,⟨(R u65 Z440 65),(R (R Z1391 u75 75) u123 123),(R u48 Z2241 48),Z3521⟩,⟨(R u80 Z713 80),Z1513,Z2499,Z3913⟩,⟨(R u82 Z1012 82),Z1792,Z2753,Z4012⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4117,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1231,Z2091,(R Z3121 u123 123)⟩,⟨(R u11 Z522 11),Z1415,Z2281,Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),Z1540,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z1059,(R u98 Z1839 98),(R u127 (R u119 Z2834 119) 127),(R Z4030 u56 56)⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,Z1273,(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z621 15),Z1439,(R u48 Z2330 48),Z3765⟩,⟨Z917,Z1659,(R Z2644 u123 123),Z3953⟩,⟨(R u82 Z1103 82),(R Z1901 u103 103),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,(R u39 Z1965 39),Z2990⟩,⟨⟨Z353,(R Z4162 u56 56),Z353,Z353⟩,(R u82 Z1332 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3488⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),(R Z2376 u112 112),Z3896⟩,⟨(R u18 Z973 18),(R u98 Z1742 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,Z2064,Z3087⟩,⟨(R u65 Z452 65),Z1395,Z2253,Z3553⟩,⟨(R u80 Z814 80),Z1525,Z2525,Z3917⟩,⟨Z1032,(R u34 Z1801 34),(R Z2779 u56 56),Z4016⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,Z2103,Z3194⟩,⟨(R u15 (R u11 Z529 11) 15),Z1424,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3665⟩,⟨(R u18 Z894 18),Z1546,Z2610,Z3937⟩,⟨Z1071,(R u39 Z1854 39),(R u127 (R u119 Z2847 119) 127),Z4034⟩⟩,⟨⟨⟨Z300,(R Z4146 u56 56),Z300,Z300⟩,Z1282,(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨Z628,Z1447,Z2335,Z3794⟩,⟨Z934,(R u34 (R u1 Z1669 1) 34),(R Z2670 u56 56),(R Z3957 u56 56)⟩,⟨(R u82 Z1113 82),(R u34 Z1910 34),Z2946,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4076,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1176 u95 95),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2995⟩,⟨⟨Z406,Z4166,Z406,Z406⟩,(R u11 Z1344 11),Z2223,Z3495⟩,⟨(R Z670 u79 79),Z1503,(R Z2381 u112 112),Z3902⟩,⟨(R u18 Z985 18),(R u39 Z1752 39),(R u119 Z2729 119),Z4003⟩⟩,⟨⟨⟨Z187,Z4097,Z187,Z187⟩,Z1217,Z2074,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z486,Z1401,Z2265,Z3582⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1529,Z2541,Z3922⟩,⟨Z1043,(R u34 Z1813 34),Z2788,Z4020⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4126,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1251,Z2112,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u11 Z536 11),Z1428,Z2309,Z3704⟩,⟨(R u82 Z902 82),Z1606,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3942⟩,⟨(R u18 Z1077 18),(R u39 Z1868 39),(R u119 Z2888 119),Z4039⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4150,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3321⟩,⟨(R u15 Z633 15),Z1464,(R u48 Z2342 48),Z3813⟩,⟨Z938,(R u98 (R u65 Z1695 65) 98),Z2682,Z3981⟩,⟨(R u82 Z1120 82),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4082,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1187,(R u48 (R u39 Z2016 39) 48),Z3004⟩,⟨(R u1 Z423 1),Z1369,(R u48 Z2230 48),Z3503⟩,⟨(R (R Z697 u16 16) u142 142),Z1508,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3908⟩,⟨(R u82 Z1000 82),(R u39 Z1765 39),(R u119 Z2738 119),Z4008⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4101,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1225,Z2083,Z3113⟩,⟨(R u15 (R u11 Z513 11) 15),Z1407,(R Z2272 u112 112),Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),Z1534,(R u34 (R u18 Z2561 18) 34),Z3927⟩,⟨Z1051,(R u98 Z1828 98),Z2799,Z4026⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4130,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1260,Z2117,Z3221⟩,⟨(R Z615 u75 75),Z1433,(R (R Z2326 u111 111) u125 125),Z3745⟩,⟨(R u82 Z910 82),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2630,Z3946⟩,⟨(R u18 Z1088 18),Z1887,Z2897,Z4044⟩⟩,⟨⟨⟨(R u39 Z316 39),(R Z4154 u56 56),(R u39 Z316 39),(R u39 Z316 39)⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3327⟩,⟨Z643,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2354,Z3842⟩,⟨Z952,(R u98 Z1730 98),Z2696,Z3985⟩,⟨Z1130,(R u98 Z1937 98),Z2965,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
