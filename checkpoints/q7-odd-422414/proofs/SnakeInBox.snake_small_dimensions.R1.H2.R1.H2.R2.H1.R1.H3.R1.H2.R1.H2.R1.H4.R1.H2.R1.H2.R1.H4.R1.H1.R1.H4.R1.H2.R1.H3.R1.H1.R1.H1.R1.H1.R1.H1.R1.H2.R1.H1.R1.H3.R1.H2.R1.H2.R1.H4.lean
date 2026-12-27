import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456284 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 16174948559) (lf 3490073)) (node (lf 113811198713999) (lf 16443154611) (lf 52233044189267) (lf 3424599)) (node (lf 10805780629) (lf 1548349) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 1466531) (lf 13490512009) (lf 1666395641519816754) (lf 15436374118))) (node (node (node (lf 11208302727) (lf 1876074) (lf 11208302727) (lf 11208302727)) (lf 96768768655502) (lf 102157552558725185994768402) (lf 3326245)) (node (lf 3422740499) (lf 101717107957911) (lf 6241869853) (lf 3408231)) (node (lf 102814874558611) (lf 103916332548268) (lf 132506789404873) (lf 136349106503696)) (node (lf 10846928731713944436742) (lf 1679437) (lf 136905641320629) (lf 1876142))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 7852433491) (lf 3506487)) (node (lf 86321931657363) (lf 3825639449) (lf 778319) (lf 3441009)) (node (lf 8117288054694580748428) (lf 1745097) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 1794235) (lf 133053121708086))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 16711868629) (lf 3178821)) (node (lf 5838659591) (lf 1116994424628641944) (lf 958565) (lf 3473785)) (node (lf 270365) (lf 118211393167559) (lf 1657386792527921232) (lf 133051376877596)) (node (lf 10994520700901422022666) (lf 114363102445710) (lf 3260675) (lf 1876035)))) (node (node (node (node (lf 1204363) (lf 133055269191766) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 14027432081) (lf 3375389)) (node (lf 927820697673220230) (lf 16443220149) (lf 12765570287955625001034) (lf 3391835)) (node (lf 1269787) (lf 499771) (lf 1908841) (lf 100065222246416)) (node (lf 1417379) (lf 1646729) (lf 16309182643) (lf 16107462768))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 7583703085) (lf 118211795902611) (lf 3244331)) (node (lf 5570453523) (lf 101167352135846) (lf 14832853197) (lf 3178857)) (node (lf 120409073885339) (lf 3825606689) (lf 136905372803273) (lf 11678187544)) (node (lf 127005338443943) (lf 6241787981) (lf 1117027413064843444) (lf 16241770610))) (node (node (lf 9597722763) (lf 32439284424723) (lf 2007253) (lf 3391803)) (node (lf 99516339658901) (lf 8120639513) (lf 14765654176) (lf 3391859)) (node (lf 2214813711) (lf 1876181) (lf 7315742797) (lf 11678220316)) (node (lf 7046897705) (lf 43435743043599) (lf 7852499005) (lf 117660227125306))) (node (node (lf 1140973579) (lf 8929061900174174208146) (lf 1761433) (lf 3342661)) (node (lf 118207768879251) (lf 33539064422427) (lf 2007269) (lf 3375485)) (node (lf 2214830105) (lf 118211393151111) (lf 132507057856689) (lf 12214255651)) (node (lf 102816082649227) (lf 44535523155985) (lf 3350935) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 1728595) (lf 3473695)) (node (lf 88520417992845) (lf 31339772796967) (lf 14832853203) (lf 3342685)) (node (lf 6107144219) (lf 4094124061) (lf 66527500755017) (lf 117657408552976)) (node (lf 1876137) (lf 50033081278475) (lf 66528306159701) (lf 16644333688))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914660876304) (lf 120410953375891) (lf 3244337)) (node (lf 10403111059) (lf 100617260679318) (lf 14832803997) (lf 3359083)) (node (lf 981886983818403986) (lf 175925618933792) (lf 9150634525732254580904) (lf 113259898847256)) (node (lf 127005875364007) (lf 14832738507) (lf 1693419988130267192) (lf 113261912113206))) (node (node (lf 11476885643) (lf 92484965266054652776169490) (lf 1540282755446358038) (lf 3350935)) (node (lf 1677910035) (lf 101717107875993) (lf 106994141352965631956762658) (lf 3539315)) (node (lf 1288047087359016974) (lf 56630151028807) (lf 110016382146554406048989228) (lf 113260167282716)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 208914994659388) (lf 126456320278586))) (node (node (lf 5301739535) (lf 7852171315) (lf 2040021) (lf 3342667)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 1612345848116297798) (lf 3539325)) (node (lf 10805780625) (lf 1035941177416278150) (lf 132506990543024) (lf 13825064995)) (node (lf 1417261) (lf 62127843418129) (lf 3547567) (lf 15369617486)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 63228026216531) (lf 3195173)) (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 990912328639266970) (lf 3260771)) (node (lf 3959644171) (lf 499757) (lf 108807456308923179341512744) (lf 126453501706256)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 8121131093) (lf 13825851470))) (node (node (node (lf 1006739467) (lf 16241279082) (lf 1006739467) (lf 1006739467)) (lf 132503030849705) (lf 1089988771796639890) (lf 3326259)) (node (lf 14161240211) (lf 3825655833) (lf 6376087631) (lf 3539307)) (node (lf 85837127663781805736280084) (lf 811075) (lf 58830516477995) (lf 15369175064)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 16712016057) (lf 15369420854))) (node (node (lf 9887797121270329483274) (lf 100617462112403) (lf 14430134423) (lf 3473729)) (node (lf 47832447000599) (lf 136901614182553) (lf 133056209641634) (lf 3375481)) (node (lf 1288081172219478030) (lf 56630151012359) (lf 1974385) (lf 15369207836)) (node (lf 15637881001) (lf 114363102478534) (lf 3162371) (lf 136351925076026))) (node (node (lf 96216999387275) (lf 7852236853) (lf 1646745) (lf 3277139)) (node (lf 1253401) (lf 12550824107) (lf 128108608643239) (lf 3441023)) (node (lf 417827) (lf 7047094345) (lf 64329148555347) (lf 14630469667)) (node (lf 4094042157) (lf 114912858316945) (lf 3457297) (lf 133054732320846))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 14027448465) (lf 3522841)) (node (lf 113811198697611) (lf 12685090997) (lf 51133398278219) (lf 3490135)) (node (lf 12416393365) (lf 4094124085) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 1859747) (lf 1712329) (lf 1666395641519685682) (lf 868387))) (node (node (node (lf 13355786375) (lf 16107044965) (lf 13355786375) (lf 13355786375)) (lf 96218677297294) (lf 102158438002440724053245970) (lf 3162407)) (node (lf 5570224147) (lf 101717107859607) (lf 6241820701) (lf 3424615)) (node (lf 120407060603027) (lf 4094107697) (lf 132506789404841) (lf 85772107743256)) (node (lf 10847144904496058220550) (lf 5436448843) (lf 136905641074869) (lf 15436464230))) (node (node (lf 2885902347) (lf 32439284441139) (lf 7852499029) (lf 3522871)) (node (lf 99516071190675) (lf 8120639541) (lf 1810641) (lf 3457393)) (node (lf 8117414157133615939732) (lf 1876169) (lf 1941613) (lf 136349643374616)) (node (lf 7046766631) (lf 1695823) (lf 16242131130) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 133602945163411) (lf 14430150809) (lf 3195205)) (node (lf 5838921751) (lf 1116994424494424216) (lf 1876195) (lf 3539321)) (node (lf 2214797329) (lf 127007486189767) (lf 1657386792527921200) (lf 136349911810076)) (node (lf 10994736873683535806474) (lf 113813011087502) (lf 3285391) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 16174948553) (lf 3359007)) (node (lf 26939175854093) (lf 16443154581) (lf 12765570287955625000986) (lf 3490139)) (node (lf 1946378259) (lf 33539064504349) (lf 66528037642343) (lf 102264245534736)) (node (lf 1482915) (lf 1663051) (lf 1099011914909499570) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 120410819158163) (lf 3309867)) (node (lf 10134659219) (lf 101167352135830) (lf 14832853149) (lf 3211625)) (node (lf 120409073868947) (lf 175925887434800) (lf 136905372803241) (lf 100065759117336)) (node (lf 100616656707719) (lf 7315529805) (lf 2039929) (lf 16644423800))) (node (node (lf 10403045515) (lf 63225878470707) (lf 1761367) (lf 3473723)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 1859683) (lf 3424627)) (node (lf 2214780943) (lf 125358554317000) (lf 7315742765) (lf 100066027552796)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 7315628093) (lf 119859250413626))) (node (node (lf 43431850270731) (lf 1482805) (lf 16711868617) (lf 3211591)) (node (lf 100615582834823) (lf 32439015923739) (lf 1892455) (lf 3391869)) (node (lf 88521223381137) (lf 127007486173319) (lf 132506789224625) (lf 12215148598)) (node (lf 837765199746654370) (lf 62127843434569) (lf 3449251) (lf 16643981379)))) (node (node (node (node (lf 1006706695) (lf 14630600794) (lf 1006706695) (lf 1006706695)) (lf 97318524510375) (lf 50033618231379) (lf 3490079)) (node (lf 97317584773263) (lf 31339772796951) (lf 14832853195) (lf 3318163)) (node (lf 50031738724379) (lf 4094074909) (lf 66527500754985) (lf 119856431841296)) (node (lf 1482925) (lf 58829979607051) (lf 66528306159669) (lf 12215238710))) (node (node (node (lf 900812294115631238) (lf 133056342933606) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524526737) (lf 133605092909203) (lf 3162419)) (node (lf 12013723795) (lf 1515577) (lf 14832738461) (lf 3391851)) (node (lf 981886983818403978) (lf 581699) (lf 9150666052578913616040) (lf 117657945423896)) (node (lf 127005338427527) (lf 15906480331) (lf 206716307144760) (lf 117659958689846))) (node (node (lf 13624369291) (lf 92487031301390908245950482) (lf 1540282755446259734) (lf 3375425)) (node (lf 1677910023) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3309941)) (node (lf 1288081172622163990) (lf 56630687899719) (lf 132507057627309) (lf 117658213859356)) (node (lf 12416589993) (lf 114912858300615) (lf 208914457788476) (lf 12483117114))) (node (node (lf 5301723147) (lf 4094107701) (lf 1745049) (lf 3457359)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 1612345848116297766) (lf 3359103)) (node (lf 88521156264080) (lf 1035945575462789254) (lf 132506722107568) (lf 13825761358)) (node (lf 3288703019) (lf 62127843385361) (lf 3383707) (lf 126457662455886)))) (node (node (node (node (lf 2617434119) (lf 15435874405) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 50033618214931) (lf 3227941)) (node (lf 1204243) (lf 1396146674501730326) (lf 1810525) (lf 3309923)) (node (lf 6107127819) (lf 499741) (lf 108807751456828358694338600) (lf 9664544784)) (node (lf 1368103) (lf 120410416439435) (lf 8121131061) (lf 14362722390))) (node (node (node (lf 1812045835) (lf 16643981418) (lf 1812045835) (lf 1812045835)) (lf 132503030849681) (lf 1089990970819895442) (lf 3359031)) (node (lf 14161436819) (lf 8120639543) (lf 778331) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 630857) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 136905574121656) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 14430036119) (lf 3506497)) (node (lf 3691175955) (lf 833265998702641304) (lf 827491) (lf 3408249)) (node (lf 1318945) (lf 56630687883271) (lf 62129722695729) (lf 126454307012636)) (node (lf 1400875) (lf 936862535504150670) (lf 3187075) (lf 13825065027))) (node (node (lf 113809185431691) (lf 12416622771) (lf 2039961) (lf 3342675)) (node (lf 10330428900450345598996) (lf 12550824091) (lf 128108608413863) (lf 3473791)) (node (lf 811043) (lf 14027399367) (lf 64329148555315) (lf 14631067738)) (node (lf 7315267629) (lf 14027448521) (lf 3227925) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 14362165334) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 132505178595473) (lf 3244315)) (node (lf 113811198697607) (lf 12416622741) (lf 51133398278171) (lf 3539287)) (node (lf 12416458905) (lf 4094124077) (lf 127558852591782) (lf 9663963152)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 1666395090623021106) (lf 1335402))) (node (node (node (lf 10134610055) (lf 16108003440) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 102158438020455122562727954) (lf 3309863)) (node (lf 3422773267) (lf 100617327796375) (lf 12839352759550854397980) (lf 3457383)) (node (lf 102814874558603) (lf 4094107681) (lf 136904835915977) (lf 10200834072)) (node (lf 100617059377319) (lf 6241755211) (lf 1117027414004498644) (lf 1425514))) (node (node (lf 5033385995) (lf 63225610018867) (lf 1745107) (lf 3211577)) (node (lf 117108257235091) (lf 3825541145) (lf 1810593) (lf 3482023)) (node (lf 8117414155484147122316) (lf 1745101) (lf 7584194667) (lf 10469269532)) (node (lf 3825606697) (lf 44535523106831) (lf 7852630109) (lf 12482797626))) (node (node (lf 918828891648401546) (lf 8929061901273753084066) (lf 1761481) (lf 3227973)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 1908965) (lf 3187075)) (node (lf 270361) (lf 127008023060679) (lf 1657386792527724592) (lf 1425443)) (node (lf 102816082665643) (lf 1712209) (lf 3293443) (lf 868419)))) (node (node (node (node (lf 1335443) (lf 14630559834) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 14027399313) (lf 3408159)) (node (lf 44532435656719) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3539291)) (node (lf 1946378251) (lf 4094124085) (lf 62129454243913) (lf 9664225296)) (node (lf 1417385) (lf 50033081294923) (lf 2007157) (lf 16241680498))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 7583703081) (lf 133604958691475) (lf 3178801)) (node (lf 12013707411) (lf 828762948696850582) (lf 121510733455517) (lf 3260777)) (node (lf 120409073868939) (lf 175925887434784) (lf 132506789159081) (lf 102264782405656)) (node (lf 127005875314855) (lf 7315628109) (lf 66528306077753) (lf 102266795671606))) (node (node (lf 11476787339) (lf 63225610002451) (lf 47834326425623) (lf 3506491)) (node (lf 954862087519273109) (lf 101717107974297) (lf 63229100089443) (lf 3473779)) (node (lf 1812127759) (lf 1630279) (lf 7584194637) (lf 102265050841116)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 208914994790492) (lf 12483076154))) (node (node (lf 1140973575) (lf 3825639475) (lf 14430052505) (lf 3342663)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 57731273482311) (lf 3416479)) (node (lf 10805813401) (lf 127008023044231) (lf 132506990739664) (lf 12482723875)) (node (lf 783720904639398026) (lf 44535523123217) (lf 3482023) (lf 117661569302606)))) (node (node (node (node (lf 1543626759) (lf 131956025983066) (lf 1543626759) (lf 1543626759)) (lf 97318524510351) (lf 63227757764691) (lf 3522847)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 14698569931) (lf 3514795)) (node (lf 3959644179) (lf 499765) (lf 66528037642313) (lf 9664503824)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 7852679253) (lf 12483674170))) (node (node (node (lf 900812294652502150) (lf 136354877866086) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 1089990970954121427) (lf 3277107)) (node (lf 14161207443) (lf 3825655861) (lf 995415378645057692) (lf 3441003)) (node (lf 1286173) (lf 614467) (lf 59930565173323) (lf 119856968712216)) (node (lf 127005875298439) (lf 14832771277) (lf 206716307046456) (lf 119858981978166))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3408193)) (node (lf 3691192343) (lf 136901614297241) (lf 126459139874978) (lf 3342709)) (node (lf 1288081172622163982) (lf 56630687948871) (lf 131957302001836) (lf 119857237147676)) (node (lf 11879653513) (lf 114912858267791) (lf 1711431637323710524) (lf 131953878499386))) (node (node (lf 5301723143) (lf 7852204085) (lf 16711852185) (lf 3490127)) (node (lf 819738705199775878) (lf 12685107379) (lf 1612345848116068390) (lf 3383707)) (node (lf 319523) (lf 5436416071) (lf 1085497268139327664) (lf 14362001443)) (node (lf 4094009387) (lf 14027448525) (lf 3244301) (lf 13825294414)))) (node (node (node (node (lf 4764917767) (lf 15436914790) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 63227757748243) (lf 3260709)) (node (lf 1812111379) (lf 1396146124410372118) (lf 6241869909) (lf 3342691)) (node (lf 6107389979) (lf 103916399665309) (lf 108807751488355205353373736) (lf 131951059927056)) (node (lf 56628540153895) (lf 113263389532298) (lf 112434528969722038816768052) (lf 14631157850))) (node (node (node (lf 1812062219) (lf 133057014022256) (lf 1812062219) (lf 1812062219)) (lf 132503030833297) (lf 1744981) (lf 3408183)) (node (lf 7748434236364146507923) (lf 66524279136297) (lf 6376054863) (lf 3285391)) (node (lf 88521223397517) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 10201415704)) (node (lf 1384489) (lf 14832738445) (lf 1990875) (lf 12214681654))) (node (node (lf 112709673787531) (lf 102816485367955) (lf 118211594469526) (lf 3522881)) (node (lf 5838659603) (lf 1116994424628740264) (lf 860261) (lf 3424633)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 62129722499121) (lf 10469851164)) (node (lf 58827831877675) (lf 936862535504150670) (lf 3195139) (lf 14362001475))) (node (node (lf 96216999387271) (lf 12685058227) (lf 1117010369560772760) (lf 3359063)) (node (lf 10330428900450345598984) (lf 12550758555) (lf 127558852821190) (lf 3506559)) (node (lf 1368227) (lf 1646791) (lf 64329148424243) (lf 1876003)) (node (lf 7315365933) (lf 132505178595529) (lf 3211543) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 16174948557) (lf 3293467)) (node (lf 783705509597364358) (lf 16443187381) (lf 50033349713947) (lf 3359067)) (node (lf 6789122479188201341064) (lf 4094124061) (lf 127008761233574) (lf 11678122000)) (node (lf 1384611) (lf 1908937) (lf 16309313747) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 3288702993) (lf 133605092925651) (lf 3162411)) (node (lf 5570256915) (lf 828762948696850582) (lf 14832853205) (lf 3539303)) (node (lf 120407060603019) (lf 4094042145) (lf 136904835915945) (lf 10939990040)) (node (lf 96218610196615) (lf 7315497035) (lf 1103514964915290292) (lf 16107552880))) (node (node (lf 5033517067) (lf 63225878454323) (lf 1810645) (lf 3359035)) (node (lf 99516339626131) (lf 8120639529) (lf 1712289) (lf 3359091)) (node (lf 2214813719) (lf 1876173) (lf 62129722712141) (lf 10940022812)) (node (lf 3288670217) (lf 52232104534087) (lf 7852630077) (lf 113262180548666))) (node (node (lf 1171471) (lf 8929043885775664726162) (lf 2040023) (lf 3293509)) (node (lf 100615582834835) (lf 33539064487963) (lf 1941733) (lf 3219847)) (node (lf 270353) (lf 127008023109831) (lf 1657386792259289136) (lf 1425571)) (node (lf 96218878664843) (lf 62127843434573) (lf 3326211) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 15369715802) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 16174948497) (lf 3440927)) (node (lf 82209907429036952849072140) (lf 1499191) (lf 12765570287405265141786) (lf 3244381)) (node (lf 3959660571) (lf 4094124077) (lf 62129454243881) (lf 113259361976336)) (node (lf 1482921) (lf 58829979639883) (lf 8121131123) (lf 16643981347))) (node (node (node (lf 13356032135) (lf 15435907174) (lf 13356032135) (lf 13356032135)) (lf 7583703057) (lf 133605361377491) (lf 3211569)) (node (lf 14161191059) (lf 101167352037526) (lf 121510733389981) (lf 3342697)) (node (lf 981870491076804746) (lf 175925887369248) (lf 8855486620552901755048) (lf 10201096216)) (node (lf 100617059360903) (lf 14027432139) (lf 206716307144808) (lf 12214362166))) (node (node (lf 13624270987) (lf 63225878437907) (lf 1540282755446358086) (lf 3522875)) (node (lf 1237015) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 6375563287) (lf 47834058006599) (lf 7584194605) (lf 10469531676)) (node (lf 11342766217) (lf 12322848423588720590862) (lf 208914994790460) (lf 15369453626))) (node (node (lf 43431850270727) (lf 4094074931) (lf 16711868569) (lf 3244363)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 57731273252903) (lf 3441021)) (node (lf 10805813393) (lf 963883583378350214) (lf 132506990739632) (lf 12483584058)) (node (lf 837764100167843978) (lf 62127843434513) (lf 3514795) (lf 119860592590926)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 97318524477583) (lf 63228026200147) (lf 3178789)) (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 14698504347) (lf 3162467)) (node (lf 6107127827) (lf 4094009373) (lf 66528037642281) (lf 15369109520)) (node (lf 1876149) (lf 120410416455883) (lf 7852679221) (lf 1425475))) (node (node (node (lf 1138699) (lf 16107044970) (lf 1138699) (lf 1138699)) (lf 97318524493969) (lf 981902380739747986) (lf 3309875)) (node (lf 12013756563) (lf 3825655849) (lf 6376087639) (lf 3457387)) (node (lf 33537051025421) (lf 680003) (lf 59930564976683) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 16712114409) (lf 12214640694))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 14430134471) (lf 3440961)) (node (lf 5838675991) (lf 136901614280857) (lf 1089997568963535010) (lf 3252619)) (node (lf 1288081172622131214) (lf 47834057990151) (lf 130307430383788) (lf 10469810204)) (node (lf 15637815465) (lf 113813078204559) (lf 3129438) (lf 133053390143546))) (node (node (lf 9961593089371192508422) (lf 4094074901) (lf 2040009) (lf 3162451)) (node (lf 963853893275631750) (lf 12685107371) (lf 1612345298024710182) (lf 3408255)) (node (lf 352291) (lf 7047028807) (lf 1990771) (lf 14362632278)) (node (lf 7315234859) (lf 132505178595533) (lf 3244303) (lf 131955220676686)))) (node (node (node (node (lf 4765048839) (lf 868453) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 63228026183699) (lf 3309861)) (node (lf 1812127763) (lf 101717107957927) (lf 6241869901) (lf 3359079)) (node (lf 85232590957988797898440714) (lf 103916399599773) (lf 136905372803303) (lf 133050571571216)) (node (lf 56628540137479) (lf 119860459298954) (lf 136905641320661) (lf 1425509))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 1080961228892078224) (lf 6241820755) (lf 3424567)) (node (lf 10182981059645284720658) (lf 66524279136281) (lf 778327) (lf 3375473)) (node (lf 6936696433977169445004) (lf 1679561) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 3288670247) (lf 15906480269) (lf 1990843) (lf 131953610063926))) (node (node (lf 112710479093899) (lf 102816619585683) (lf 1761493) (lf 3547567)) (node (lf 3691175943) (lf 1116994424628740248) (lf 893029) (lf 3449251)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 62129454063665) (lf 131951865233436)) (node (lf 58827831861259) (lf 114363102478478) (lf 3227907) (lf 14630469699))) (node (node (lf 113809185431687) (lf 12148170901) (lf 1794139) (lf 3408215)) (node (lf 10805780631) (lf 846779546229620890) (lf 127558852821158) (lf 3539327)) (node (lf 1400995) (lf 15638012103) (lf 1666395641519816786) (lf 15435874339)) (node (lf 11879686315) (lf 114912858284177) (lf 3375385) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ca421c22f0e0d 0xd2a422c17502f6 0xdec1ef48478706 0x1bd434f484987c6) (w 0x182e37a860a8d3f 0x21360a9884b8ca6 0x54a427c6f50ca5 0x17c432e4851823a)) (q (w 0xcc42f7865a8cbb 0x1b7c36e48538c26 0x16c442bc65710ab 0x1b7436f86c090b3) (w 0x16cc2f886e290b7 0x11b41a5485d8c2a 0x217e28585ae88db 0x2186408811d0fa1))) (q (q (w 0x17ce2f986f30bad 0x16ca431c6f50db1 0x1bca432c5eb0dba 0x1a7c36c48678dea) (w 0x142c42f84f110d3 0x191e37a864690d7 0x61433386930c3d 0x17b4352486d867a)) (q (w 0x1b84437c4f70d4b 0x219e43386d890e3 0x21d642f88738bae 0x18ea43bc6d90b61) (w 0xacc155486390c6 0x21ee0e8853290f3 0xf84423c3af108d 0x1bcc37a86be90fb)))) (q (q (q (w 0x220619f839e90ff 0xffe1fc83ff0695 0x175a441c5f10c29 0x17c437f48858dfa) (w 0x185630a88878bae 0x1d52444c3070ebd 0xaaa445c32d060e 0x4740aa488d819e)) (q (w 0x21f643e83e2911f 0x22463fe83671021 0x18ca449c40307c1 0x61412986170dca) (w 0x225615d82968c67 0xcaa44bc39907b1 0xa1c2d448998612 0x15cc1db856e850f))) (q (q (w 0x16d442d85629137 0x194a44ec5450a16 0x147c2b7489f8c8e 0x17d436b85fa9143) (w 0x17ee22288468beb 0xcf434786d70cc9 0x6c427f468f894a 0x228e3bb800e908f)) (q (w 0x19d2339c6c50ce5 0x17ac31f46758d2a 0x1bac37686548c7f 0x3a453c32f114b) (w 0x1a1a454c123024e 0x17bc32648ab8dea 0x19263768648915b 0x22b434548af8c1a))))) (q (q (q (q (w 0x1dbc45487ca915b 0x1dee3bd800e9153 0x22a40948121024a 0x22c645586e89153) (w 0xf623b7c76f001d 0x1be42eb48b386ce 0x221e44386428df3 0x1ff2231c46308d9)) (q (w 0x4c2236c4b9097a 0xd2a098c1330012 0x12fc3f6413387ea 0x1bd431d48b58982) (w 0x22de42b85b28c77 0xa6c45cc63b0ca5 0x217642e81509177 0xa6c320c5ef0c81))) (q (q (w 0x1b7c34048bd8c26 0x114c45fc60f0d03 0x19f637a867c9183 0x3a461c63f0c1d) (w 0xaec405476b8ed6 0x6c415848c58f66 0x232637686ea918f 0x18622f7c5ef0c25)) (q (w 0x184e0c286450dce 0x187412a85e30c69 0x20043bb81988bc7 0x1dde330833c8c8b) (w 0x17a60c285e90c41 0x18860be81810561 0x19fc465c6ed0d11 0x233e4618150919b)))) (q (q (q (w 0x1842468c88302a1 0x147c40146118ce6 0x12fc3cd48d3900e 0xf64027808691ab) (w 0x12fc40048d787c2 0xf641d8834a91b3 0x23040ab48db8992 0xfd446d48dd8f36)) (q (w 0x12a4098805691b7 0x13043cc48df8762 0x12fc25d87fc91c3 0x23960d8850491c7) (w 0x154473c1b10445 0x20c1f083df06e6 0xcbc42786f291d3 0x23ae18d86f38bae))) (q (q (w 0x1d72476c31b0e91 0x81410d48ef8636 0x23c620082350ae2 0x13d2479c4bb1031) (w 0x13043fd48f58a16 0x23e6429815691ef 0xb2e41586130595 0x3a309c621001d)) (q (w 0x7a410f46218ee6 0x6e247dc0830ee7 0xe1429841b982fa 0x1bf247ec5710ade) (w 0x18540ab46fd8d2a 0x139427485ba91ff 0xe0c1c385729203 0x17b62f686c29207)))))) (q (q (q (q (q (w 0x1b64358c6f50d61 0x158442d85b48d87 0x241e1b583e0920b 0xb7e170818f05bd) (w 0xe7a170c6df0d95 0x1b2e1f083e3075e 0xcb2363c6f50d8d 0xc6c2e886f5914a)) (q (w 0x1b24376863c9213 0x17442f586ee8c7b 0x139c2ab45eb8dba 0x151428589048dbb) (w 0xcb444f82ee920b 0x242e37285d8913f 0x24360c280010c2e 0x1b22487c5910b65))) (q (q (w 0x1b1c36c46c98dda 0x244e11285709223 0x20ea1c4c3890065 0x176400049158576) (w 0xdec1b945d98bb6 0x219643286ee8bb7 0x160a48bc58d0b9d 0x218c2da49198b1e)) (q (w 0x176c1ef48638536 0x7fc0f745db87c6 0x88a48dc2230442 0x246c48ec17d02fe) (w 0x241615f89049237 0x247e15c82bb0e85 0xd2a490c2bb0f25 0x17c4327492387fa)))) (q (q (q (w 0x193e2c785d08be3 0x135a492c3110ba1 0xcc226bc18309c6 0x142c2da49278576) (w 0xcb445c82989253 0x35446782989257 0x1b1435b492d857e 0x87a325c64b0d6f)) (q (w 0x87a100c201040e 0x24743b3492f8396 0x92c1774767801e 0x1ace37686b2923b) (w 0x192e178864b0a79 0x15b2498c5f105d9 0x1b9433b49338a86 0x19de19e84210cc2))) (q (q (w 0x174a49ac8430f4d 0x117c1a549378a8a 0xdc249cc45d06c2 0xd2a1b8c45d06fa) (w 0x24ee2328939088a 0x1a8a49ec5450ac9 0xd9c1f146a38dbe 0x24fe254834a8dbf)) (q (w 0x2506015802f08b9 0xe0c4a1c4470695 0x64c11f43b5876a 0x15c40eb8530928b) (w 0x11941a549478ada 0xda422e494988be 0x253620085709297 0x16ca4a7c4770695))))) (q (q (q (q (w 0x150c48949519222 0x254e0c682e29227 0x14fa253c4a7127d 0xfec099493f8d6e) (w 0xfee20083d88267 0xac415581cd0371 0x1c9e393800e92ab 0xcf4000890b0cc1)) (q (w 0x90c124890c8cc3 0x61e0c3800e8493 0xd2a485c4b90f31 0xd1423e49578816) (w 0x12dc3f64959867e 0x1322236c46d0fde 0x12dc3ce495b8706 0x138c26a495d8f36))) (q (q (w 0x257e1be836e89ab 0x6124b0c2610561 0x35c0a945e38bc6 0x9641554963897e) (w 0x259e376860c92cb 0x219e2eb88670b65 0x232c37b49698b1e 0x25b62eb848912d7)) (q (w 0x25be1c683910cc1 0x25c614c88c302ad 0xcb24b9c31b0659 0xeec2ab48b7916e) (w 0x25d62a2853a8aaf 0x8e01183810069 0x1a221c0c51f0ae5 0x1234428868992ce)))) (q (q (q (w 0x104c3304967823a 0x11cc1a549778836 0x14242b9497988f2 0xb2419885b5044a) (w 0x253e238894e92f7 0x12324abc40712ad 0x155a4bec38f0222 0x25fe2b9856d0416)) (q (w 0x1c8a4c0c10f02a5 0x11724c1c70102be 0x24bc111498586ce 0xf8401388d6925f) (w 0x14c02583de91af 0x15fc34a86ce930f 0x221c14c46cf8d16 0x19063208682910f))) (q (q (w 0x54a37dc6fb0bad 0x230c14c49898c2a 0x263603888fe9317 0x263e22888bf02ad) (w 0x230607188c102a5 0x13fa4c8c05b00ad 0x1a0a4c9c1ad0a46 0x114c37ec5d70dfa)) (q (w 0x265e37b85d6932b 0x1bae37586ed0ded 0x1bde2e686ed8bae 0x2652334c6690679) (w 0x22942e9499581c6 0x266e18487949333 0x174a341c6950d05 0x1bfa375c5d70dd6))))))) (q (q (q (q (q (q (w 0x175c179899d8be2 0x217c42d856085e7 0x190e32f864290b7 0x267e06c82bf110d) (w 0xf624d0c3110e91 0xbba4d1c3df0052 0x10044d149a58622 0xf644d18372934f)) (q (w 0x26ae07181529353 0x1ca243fc87f0bad 0x210c16489ad82e2 0x1afc36c85630b6a) (w 0x26c628584f0935f 0x13fa4d9c0b50555 0x199419e49b5835a 0x13fc017836e8ccb))) (q (q (w 0x26e628489b789fa 0x141a1b5c36b0a0d 0x14ba43dc4fd10f6 0x5bc38349bb83a2) (w 0x26f61f283ef0992 0x11ec22980d70e51 0x270608e848c937f 0xd44333c6670679)) (q (w 0x14724e1c4f10d26 0x70e27884f70386 0x175a345c6950d15 0x213c343499d933a) (w 0x213e07182988d0f 0x27163d188750f4d 0x122a4e3c99d05dd 0x13224b5c5d712d6)))) (q (q (q (w 0xd541e549c9888e 0x273628f856c9397 0x5524e7c19b09e5 0xae419849d180e2) (w 0x2756038870693a7 0x9a226ac18309a9 0x5f40db42698302 0x169627485a4836f)) (q (w 0x13622d3c4e90b4d 0x60413344d98306 0x7ae0bf81ea84cf 0x7b20f7c17f03dd) (w 0x5f40dd41ed82fe 0x9960c082648377 0x16a2143c4e9050d 0x139429745a989d2))) (q (q (w 0x14ce27285328a5f 0x14c22aac4e70aa9 0x5dc0f1453189ca 0x146626e851883c7) (w 0xe521afc33306bd 0x137428d4395866a 0x147626e851c8a37 0x9522cec4e10b39)) (q (w 0x5e4129425582f2 0x9460bc825084a7 0x15420d0c1750341 0xcdc212455189be) (w 0x108619b8420884b 0x782211c3370845 0x5d40d141e182ee 0xd76199835c8347))))) (q (q (q (q (w 0x133a268c17b09a1 0x5ec26944cf82f6 0x214625d885089a7 0xb2a319c1790c65) (w 0x12cc46f42cb8f1e 0x25be19a896e91bf 0x236a4bbc33712ed 0x12fc4df48db867e)) (q (w 0x237646a88dc937f 0x22f2c5e50001 0x177400045e78bce 0x177e2ef80008bbb) (w 0x612000c5e10001 0x18640c245e18c2e 0x186630d81848c2f 0x61230dc61d0309))) (q (q (w 0x198c19e41858c3e 0x175e37f85d6867b 0x18022fcc6c50bf1 0x197c30146018d2a) (w 0x187637286968c07 0x189a30fc6e50c45 0x1b9c2ee46238dca 0x185e37386168bbb)) (q (w 0x177a19ec6e70679 0x1b5c30c45df8dae 0x189e36b86648c33 0x1ab232fc6bd0d31) (w 0x1af400046638d7a 0x186e35e861a8003 0x1792303c6930c0d 0x1a4c33345e58d26)))) (q (q (q (w 0x18e632886388ccb 0x3a2f3c6510bcd 0x62c007417d82fa 0x60e0c1800e8317) (w 0x3a0bfc17f001d 0x62400741818302 0x19463c0800e8313 0x3a333c78d001d)) (q (w 0x1d1c00746938f12 0x1a5e3c8800e8d2b 0x662007c785001d 0x2c0cc4007800e) (w 0x3600681988017 0x133a0ccc33909a1 0xce426944cf8672 0x66626d819889a3))) (q (q (w 0x1342267c4db099d 0x138c26c44d189b6 0x136625f89aa89a7 0x237a34cc4bb12cd) (w 0xc47446ad877a 0x1b1625f89948d7b 0xf6236bc34711b5 0x5341e846e5869a)) (q (w 0x1a04339848f08aa 0x265c37c86fb1196 0x1bfe1c789ca8dcf 0x142c3a3c5450ac1) (w 0xc444e347818f4a 0x90425887490226 0xf944d784c88f0b 0x1e943c0850b0a8a)))))) (q (q (q (q (q (w 0x1e3637f87988f13 0x15ca3c8c3e50802 0x1b74105818d0a62 0x1e4446fc94711b7) (w 0x19cc2f687890f4e 0x1eac3c286fb0be6 0x1e943ce87a10696 0x1e8c3cd895d0f2a)) (q (w 0x1e2608989a48f0b 0x1e841a584710f09 0x162c3d0834b08be 0xd2c22484d50b7e) (w 0xc8c2d847858f42 0x1b642b185cf0f23 0x265c2f985ed1192 0x11143c248e98df6))) (q (q (w 0x1e162de87a10696 0x259e00580070301 0x5b4394811d12c5 0x1e043d3499582b6) (w 0x13243c0c3e5080e 0x1d242598995134b 0x17b42f786490f12 0x257437d8885132e)) (q (w 0x26924d5c79d0f36 0x19243c487490966 0x12ec37d89970bda 0x24d419749a58482) (w 0x1d240b7897b0612 0x192432e86d90f12 0x56c4cb85d70be6 0x269426384bb135f)))) (q (q (q (w 0x1e544d584690e52 0x13542c585bf0482 0x26963d1879d0f0a 0xe2c1c783db0f31) (w 0x4740aa848f00ce 0x26ae183832c87b7 0x12cc24581130e91 0xd341ed49cb8936)) (q (w 0x275e0ad879b089e 0xf6a4ecc2c912e5 0x13240ad89d708ae 0x1a0c34587811396) (w 0x1bec44285ed0bde 0x12ec20887ab0f4a 0x1eac4d285bf0f2a 0xf6e3ce87850f46))) (q (q (w 0x1e061f283f50f19 0x1d2425989950992 0x19cc2f786490f12 0x257437d8885132e) (w 0x9043ca84670f36 0x13543d1858b0b7e 0xf6c3d2879d0f0a 0x1e3646589968f13)) (q (w 0x1e4a4b6c38f12d9 0x1a0c22880d912aa 0x1405a80bb110a 0x1e6c4ae84370e52) (w 0x1e24208846708f6 0xf6e3c2834507b6 0x101c1fa890b1389 0x1e7425d89c48f13))))) (q (q (q (q (w 0x1444289886c9217 0x16bc187849d134b 0x232436c85cf0b9a 0x150c25d89970be6) (w 0x9ac3c4890b128e 0x1eac2df85a90f2a 0x1d943cb879f0f42 0x1e141d083450f46)) (q (w 0x16a61ed858d0f3a 0x12cc485c9a10ba1 0x128449249a18936 0x1e0426489950e92) (w 0x1ba433985ef1342 0x25742f986fb110a 0x16fc3ca84670f36 0x1e743c287a30b52))) (q (q (w 0xf6e1ed858d0f4a 0xcba2d4c5f30ca5 0x21fc2b247818cba 0xba6174853e8f0b) (w 0xbc424685370ba9 0x175632488cb1192 0xf6a492c5e50c6d 0xe5c4d443db8b7a)) (q (w 0x272e08884d89343 0x18461e8861102a9 0xf644ebc04f073d 0x82c36e49db87c2) (w 0x1bea4eec56d0ae6 0x1e943d389750d6e 0x100c421856493bf 0x3742f349e187ca)))) (q (q (q (w 0x17a24f1c15701c2 0x1e3424649e58632 0x12c43a4811313cf 0x27a61c787950936) (w 0x44c2e988b10919 0x21ea4f5c3110942 0x19d426583cb069a 0x277e3d0888513be)) (q (w 0x27ac3a489bd129e 0xe3c3ca87a70a8a 0x16f43ce879913d2 0xf6c3d0834b0b7e) (w 0xd3c33049bd8f4a 0x27541e649ed86ae 0x275626483e5081e 0x56c4f7c4c712f5))) (q (q (w 0x19d432986d913aa 0x1ca43d588850be6 0x27a44de8473129e 0xd2c3d28799071e) (w 0x16f43ce85bf0f42 0x1e9c2a286ea937b 0x27a6112832e93ab 0xcb24f0c9e10991)) (q (w 0x27840ad83090592 0x15142f986530d7e 0x16fc3ca87a50f4e 0xaa449049e18f56) (w 0x162c2da84f90566 0x26bc2f982410db2 0x16f43ce85bf0f2a 0x100426489dd0a12)))))))) (q (q (q (q (q (q (q (w 0x112439487ab13c2 0x111c2228473129e 0x1e841a583db137a 0x13e422f895c89f3) (w 0x13e63d0834b0b7a 0x25f243fc87f0ac1 0x132c43d49218942 0x23b4375495d869a)) (q (w 0xcba375c49b0966 0x132c4dc497d9332 0x26be05a84369333 0x13224dcc4cb12e9) (w 0x12cc20489bd82de 0x27c62d4833093c3 0x1e624f9c653065d 0x27d61c5838f1166))) (q (q (w 0x1cc03a83eb12ed 0x1754138825293ef 0x179418482ef0c6e 0x38424384830f2a) (w 0x114c22785bf01ba 0x221436286490d06 0x15dc3b28797132e 0x1e641ec834d0726)) (q (w 0x17563cd838b071e 0x142419888570b69 0x18de2b8856d044a 0x215e21185e70cf5) (w 0x27e6284819b0a09 0xe3c33a80710799 0xfd43838799110a 0x27ee3d283e50812)))) (q (q (q (w 0x258a4fec1dd10d9 0x73c01949ff8222 0x27564ea87a48067 0x1bac324853705e1) (w 0x12cc3a48311132e 0x279c25987490226 0x12cc3a481130936 0x16fc3ca87a509f2)) (q (w 0x1e641c789de8dd7 0xf6c1f2840707ea 0x17524efc7a509f2 0x277c1ed87a513ea) (w 0x1a3411287808bab 0x12343c0c5430ae2 0x47425089eb13aa 0x11f40b6874911da))) (q (q (w 0x1b40aa49e782b6 0x278433c87070002 0x128405487490846 0x123424781df093a) (w 0x1d943cb82f105de 0x191c455811d02b6 0xb2419686530c16 0x112c23487290612)) (q (w 0x13240ad85d513ce 0x15dc3d586eb13be 0x1e5427c83450f4a 0x27ec27c45d58b7e) (w 0x277e28f897e8dd7 0x12cc3a4831113aa 0x279e3d084c90936 0x237243cc24110f1))))) (q (q (q (q (w 0x19c3cd815b01ae 0x8944be49fb8e52 0x147c2b685730a86 0xd3423d89fa92fb) (w 0x27d43cc83df07b2 0x279c3d2838b071e 0x25f42a287a693eb 0x25f618484a113d6)) (q (w 0xae416082c50c65 0x123c19681dd0836 0x232c32982f105de 0x1834305811d0c92) (w 0xc244be8749132a 0x119c23d879b0e52 0x1bac4f3815b13ea 0x1e7c2df87950baa))) (q (q (w 0x13e41ed87a50aee 0xf6c2de879c87b7 0x13e62a2878487b7 0x11722eac61512c5) (w 0x12ec3ce46eb8866 0x25f61b6845c8f0b 0xf6e1ed85bd0f09 0x26560378359079d)) (q (w 0x44c2e888b10915 0x14d42e649e78622 0x1b1c46484890afe 0x163c36c86db1156) (w 0xc1b983e08a6b 0x113a4fac39f009e 0x1a0c2f781550792 0x265c465848f110a)))) (q (q (q (w 0xc6c45385d093f7 0x1ca2453c58f0942 0x1bc40b8865d13b2 0xc6c45385d11086) (w 0x1bc60ad858f0942 0x1e8e28489b70f45 0x22324ecc02702f9 0xb244b4488d8482)) (q (w 0x221434184509403 0x17ac2d94a0381ae 0x17ae2c784a10636 0x28161ab834f12dd) (w 0x281e06b8163131d 0x26662bf89990b5d 0x5b43a4811113f5 0x1b0c4ba49fb82b6))) (q (q (w 0x1b0e2c784cd10be 0x258a503c071140d 0x194c4bd4a0982c6 0x282e307860b10aa) (w 0x2352378c6f10e91 0x281c3834a0d88be 0xb242f5874902de 0x10642f5c9fb0e52)) (q (w 0x129408789d093f7 0x17a431786910462 0xb0c2a285490c2e 0x17442e781c503f6) (w 0x220c184832f065a 0x17cc2eb86530dd2 0x163c0ad87650f3e 0x279e25089e6941f)))))) (q (q (q (q (q (w 0x15362a7854d10d9 0x1eac1ed8a010f51 0x1e841a584730e52 0xb2418488b69423) (w 0xd2c5068a109427 0xc243794a0d8f42 0xd2c2388a0c9423 0x12842454a158f42)) (q (w 0x281c3944a178222 0x281e0b7816d0e0e 0x1e8a367c6cf0911 0x14d436785af099a) (w 0x10643d284d3071e 0x1ea42c787990f36 0x1b3e014845c8a6b 0x1e243cd84191331))) (q (q (w 0x285437c885505c2 0x14d23c4c3db0f52 0x163c3c484c90936 0x1ca229ac3db0f52) (w 0x14d43c4c4691402 0x1e741ed87a90f56 0x14240cd84fe8a6b 0x14660e485188f47)) (q (w 0x15424ccc5450b99 0x148427e45518d76 0x24ce28489328d77 0x13f2500c4cb0b01) (w 0xd9427e4a1989a6 0xdfc1bd856c86cb 0x10400a85e69437 0x109433d83cf0796)))) (q (q (q (w 0x10622784530146 0x1ea2212c3b30739 0x14642d94a1d8b7a 0x90450045198b5e) (w 0xa4c15587929403 0xacc06785830482 0x25f6079897c8f27 0x14ea50fc3090b9d)) (q (w 0x1142510c3ad074a 0x17a435747938f26 0x266e2e0899a9447 0x13fa4ccc58f1331) (w 0xcc2512c50706fe 0x255c2644a278ca6 0x122c17385d09453 0xb8446588c90b06))) (q (q (w 0x243a515c6f9132e 0x28a450784150f26 0x163c3cd87a1068a 0x215417086810f56) (w 0x242a3c9c47f0df2 0x2772485c49b0956 0x2834205890f870e 0x102e3d287a90f26)) (q (w 0x102c3d38545143d 0x23243d587a90b1e 0x232448587a5132e 0x1eac3d4858f132e) (w 0x256c24d8a2a8817 0x279c3a48a070a6a 0x163c205879d0832 0x1e6c3d583c30f52))))) (q (q (q (q (w 0x26b449a440b8f2a 0xc24196832f0592 0x22623c9c7ab02b6 0x102a485c22d058e) (w 0xcfc48749358b7a 0xf6c1a087a112ae 0xba424649ad8816 0x1e944ea838f0a8a)) (q (w 0x232c49a879d0f2a 0x26b43d389970d66 0xba424d895a85d3 0x26b42eb865d0f26) (w 0xba63ca840b07b6 0x8942e785430ae9 0x14243a488eb0646 0x11f42d7886702da))) (q (q (w 0x163c3d08a2902b6 0x285420383450f56 0x265c46486f910aa 0x1e7420c896c8817) (w 0x1e94205849b0952 0x102e3d4879b142a 0x28a23c9c5c105d1 0x10644b6849b13f6)) (q (w 0xd043d287930f3a 0x1e6c3d587a10816 0x17ac3d5440b8f52 0x113a2f5c79b0832) (w 0x16fc174479386aa 0x23fa205c40b126b 0x17ac29a49ad81ae 0xba41e185c10f3a)))) (q (q (q (w 0x281c37845358f52 0x17ae3cd84190f56 0x256c24d89990f49 0x14d42e0879d0bd6) (w 0x1e9c4cb88c905d2 0xba63d587a90816 0x5c43a4884311d5 0xba2205c15b02da)) (q (w 0x8b419542e9926a 0x166c2cc854d058e 0x28a229ac5d30ba2 0x1e2417445eb88be) (w 0xf6a378c7ab0f52 0xba617486f108ca 0x148619f852113b9 0xd2a378c07302b1))) (q (q (w 0x78a256c4af095a 0x9a20f1c6190c52 0x12be15882af04f6 0x16ea3d2c2b30661) (w 0x37422a48438566 0x14a41a54935883a 0x11ac230834a92b7 0xd96292836488c3)) (q (w 0x11ae27e837d136d 0xcba4eac3090659 0x16542e649e78612 0x281e2f3867093f7) (w 0x188e2f0862303c1 0x283637c82e10afd 0x1bc2507c50909f9 0x10743bb85d90232))))))) (q (q (q (q (q (q (w 0x11441ab834f082a 0x17043ca80d7137e 0xe843b287970f3e 0x1a0c2f7847b0e52) (w 0x1e743d0894f110a 0x1ea417484670f36 0x1d9612f82b08de3 0xd1450a479f81e2)) (q (w 0x10643c94a2b8682 0x11ec50187288f27 0xba4233879b0832 0x1e4a378c6f10f52) (w 0xe0c29047938dfa 0x280e06a81528a43 0xf6a516c0cf08b9 0xba617486f108ee))) (q (q (w 0x1224378c38b0dc9 0x28be33e88ab089e 0x13f2518c1470915 0xdf44d44a3386ce) (w 0x19c0aa4a3587b2 0x28e626684f0946f 0x185e11886170c5d 0x28da317c22d0bd1)) (q (w 0x1341ef4a378212 0x28f62c785ae9477 0x2f251fc0f11309 0x104422e40c5818a) (w 0xcf619e866a9483 0x13ca317c2290c5d 0x16c2289c513033a 0x38c0ab466b8522)))) (q (q (q (w 0x29161c583de9487 0x1b4e33286d30b39 0x16d24a1c3b11285 0xecc2b649f993f2) (w 0x292622b83d8948f 0xf82491c3f71245 0x275e1b388b313ae 0x21424fcc9f90535)) (q (w 0xd844ed4a4b81c6 0xecc46d4a4d867e 0x291e52389dc91b7 0x26a446dc8db128d) (w 0x276c1bf89dc949f 0x29461fe833f0b7a 0x942439c8730b69 0x147c5194a538c6a))) (q (q (w 0x295e1eb849894ab 0xde42784a5988ba 0x29760da836a94b7 0x261252fc4450875) (w 0x21ea530c0b90162 0x6da531c4fd070e 0x9e42d841b78396 0x106422841cb865a)) (q (w 0x299620c844e84f3 0x122420c85bf0f51 0x55c3ca860d1196 0x1e563cd80d70d32) (w 0x1e52533c58f1389 0xf64033838b02ca 0xdf4394879d07c2 0x25e44a4849b0956))))) (q (q (q (q (w 0x4cc4f084c9142a 0x1e8417487991456 0x163c45b4a6982de 0xd9c31b89c4916f) (w 0x1eac23e82c90b1e 0xecc1ed87a90e52 0xf7c1f0837d142a 0x1e643d08a2b0266)) (q (w 0x1bf44df4a6b85d2 0xd3453584670f36 0x1e64515813307c2 0x263a37ec7a105d2) (w 0x1eaa4c7c0d70832 0x263c3cd84670f12 0x11944d6879a8f13 0x19c3c487a907b6))) (q (q (w 0x1e26394879d0dfa 0xf6406b834d11b9 0x253c23383970f36 0x266c45b48dd8f42) (w 0x56c46e87ab0592 0x4cc264816d0e52 0x19c50e87a11456 0x56c0b687890dfa)) (q (w 0x1e6451581330992 0x1e5237ec7a105d2 0x25e4394879d0936 0xf8403384ab1292) (w 0x28541be83d90716 0x28ac09986fd0966 0x58c3d082e90f32 0x1c1c3d089790e52)))) (q (q (q (w 0x1bf637e84b314d2 0x1c1e24488cd08a9 0x263e19f84d310f5 0xd9c3d5894714cd) (w 0x1e64515813308ce 0x285a4cdc7a105d2 0x1064532867f1196 0xeec1a6899b0f36)) (q (w 0x132425a833f0dae 0xba43cc8a2b0266 0x1bf43a4879d0f42 0x27141b3898e935b) (w 0x1eac3d082e90f32 0x141c04988d6931f 0xecc46d84d30ae2 0x1bda4dfc3e107b2))) (q (q (w 0x263c4df899b0a86 0x11944a487ab0b1e 0x1e64515813308ce 0x12842bb87a105d2) (w 0x26b437e87490f3a 0x1eac23d8788931f 0x1ba447685d10b1e 0x263c3cd8419145e)) (q (w 0xba43cc8a2b0266 0x1d243ce84a10f42 0x1e264d6815b0dfa 0x28da456c8ad05e1) (w 0x56c22b84990c2a 0xe5c26483d907be 0x28ac09989490952 0x23b63d082e90f32)))))) (q (q (q (q (q (w 0x28541be849307b1 0x1e6451581330952 0x124e3c487a105d2 0x1ca41ef806711b9) (w 0x4cc4a7847b072e 0x1e8417487991456 0x102c23e498f82b6 0x102e3d38a2b067e)) (q (w 0x28541c3837d1431 0x1eac2c789c50816 0x4cc24984c9131e 0x1e8417487991456) (w 0x102e3c488ed0aee 0x28ac099890f1429 0x237439444938f42 0x12a4264815b08f6))) (q (q (w 0x23761cb83df00ce 0x244c384390931 0x237423e8171010e 0xe5c26489a307be) (w 0x102c249833f0952 0x1e64515813311da 0x1e242bb87a105d2 0x19c1c58794810f)) (q (w 0x56c39483e107b2 0x1324232847906fa 0x4cc3ce84b50942 0x1e8417487991456) (w 0xf6c19f86fd0e92 0x1ea42de80870f52 0xdf44ed4087810e 0x102e2f882f085d3)))) (q (q (q (w 0x169a249c3f5129d 0xa242dd44b58892 0x1bf616487c28b4f 0x87a394c3110ba5) (w 0x145c2a6478983b6 0x20c1ef47958a2a 0xb0c18a832c8f33 0xcb413a85d08f3b)) (q (w 0x46c2f247a1862a 0x12c41a548dd822e 0xb0419648ed8966 0xc1c4f9498f8606) (w 0x2c3b5499b8be6 0x1d2a4d6c7b9001a 0x163c2bf49bf8636 0x9c10b81b6938b))) (q (q (w 0x28661d983dc836f 0x8824d6c0071359 0x8ec10f4a1d80fa 0x28be11a821e9457) (w 0x88a51bc08307c5 0x18ca533c92f0376 0x7bc10d4a698152 0x29b611d822094d7)) (q (w 0x113a4d7c445135d 0x26b2466c48f119a 0x100c26449ad8f72 0x29c64f0897894df) (w 0x8a539c1210285 0x8e04a809903aa 0x13d2539c0c714e5 0x6ea434c5b510d2))))) (q (q (q (q (w 0x6a410d4a7583a2 0x50c106806494ef 0xacc4324a798282 0x44425d815490cb) (w 0x29f6180832e94f7 0x19ba53fc90f11b5 0x134c283466f8c32 0x14240cd88629503)) (q (w 0x87a431c4fd0a0e 0x8944f34a838ad6 0x217c488857e950b 0x2a2615c892a950f) (w 0x60245dc8bb0661 0x17ec1f04a8b8166 0x2a362a585ce8bf7 0xaba547c43106e1))) (q (q (w 0x5f41114a918362 0x1545334a9382fe 0x2a561f083df06ce 0x252a45dc2b91175) (w 0xd9c2834a97888a 0x73413482aa9533 0x6e625781b9031e 0x15fa54dca5f08b9)) (q (w 0x24044164a9d899a 0xccc19e835c953f 0xd761258296867b 0x138c2728a331039) (w 0x1b7c2fd89849543 0x115c43e45fb86ce 0x281c1ca46df888a 0x2a8e1c58540940f)))) (q (q (q (w 0x6e60dc8027095d 0x2a9601380290a0d 0x1612553c58f0b61 0xf942b24aa98d92) (w 0x27741bf83e09557 0x147c27f43fd87fa 0x90c18682ec955b 0x2abe1bf8372861b)) (q (w 0x173a108c2110015 0xdf41b94ab18a8a 0x2ad626685809567 0x159a55bc8e1010d) (w 0x38c2284ab987de 0x1f1c08787509577 0x1f54087875e957b 0xc2449885d6957f))) (q (q (w 0x7842f2862a9263 0x2c00386668c57 0x5fc10d4ac19052 0x1c0be800b000e) (w 0x1c3b74ac38016 0x2762562c7cf0016 0x276610f821b0096 0x99a562c00d1589)) (q (w 0x5fa563c2ff0b7e 0x345614ac983d2 0x15cc1db86dc9587 0x28941b74acb8ade) (w 0x74c0e6821a959b 0x2b461a68506959f 0x27aa569c1af0445 0x255c2b94ad5871e))))))))) (q (q (q (q (q (q (q (q (w 0x17a434e819895af 0x2b6e1c783ca95b3 0xdc256ec38f0799 0x6bc1584adf8866) (w 0x2b8e2c787f895c3 0x2a6a572c58f102d 0x13343dd4a9b8b7e 0xe441c6897695cf)) (q (w 0x2ba617e8222871b 0x192575c2f7159d 0xee42644aed877a 0x2bc60d9822095df) (w 0x69c50e4af3954a 0x16fc26984fe834f 0x1024206834a943b 0x940158220881b))) (q (q (w 0x26ea57bca8b15eb 0x12d44ddc5bb070e 0x2bee10982a895f3 0x2b3c110804d03dd) (w 0x7360e981cd031a 0xf3257ec50b0ac5 0x12e41c788850cea 0x2c06033821e95ff)) (q (w 0x2a2a581c38f0919 0xaa41578083010a 0x151443f4b058442 0x2c1e1c3853290ff) (w 0x13fa584c5b903b2 0x1421b45278a4e 0x2041ef436f86de 0x21bc37d4b0b8806)))) (q (q (q (w 0xe14299486f899a 0x65410788fc961b 0x2c3e1528222841f 0xe161c28a830a5d) (w 0x86a541c2810551 0x2cc1344b11809a 0x2a52134c2af0552 0x2c441104a958106)) (q (w 0x2c4e19f89789623 0x2c560eb81d10441 0xe16557838507c1 0x21221fec33f07f9) (w 0x2b2a58bc33f073e 0x5745014b198a56 0x2c6e23284a69407 0x155a22cc459135d))) (q (q (w 0x12ec4e0455789ce 0x270618e8a72935f 0x2aea4b3c00d12cd 0x12dc13c4a73897e) (w 0x2aee0798ae084f3 0x285a37fc4b90dfd 0x13044e84a178976 0x248625c892093a3)) (q (w 0x24d2447c4bb111d 0x5744ff4935897e 0x290e25f8a4293ff 0x1b4a36bc3450dad) (w 0x12e43c946d389c2 0x2a560018a948f27 0x26ea315c1770c55 0x63458c49bb9202))))) (q (q (q (q (w 0x268619f89a095c3 0x23322a6c4df0a99 0x12dc38348cd896e 0x1e5626e87948e0f) (w 0x278a4d2c4dd1349 0x12fc2ea49e3897e 0x1b9e26086e68bab 0x2a6a532c4b714c9)) (q (w 0x12e44b64a9b8b82 0xe16497838492db 0x1de2ef85f700ed 0x1b3a2fbc7cf1589) (w 0x6bc25746cf804a 0x2b5e11d8ad6958b 0x21b258cc4cd09e5 0x13ec53a45478a8e))) (q (q (w 0x7c0d04b1d805e 0x2c4410281ee8343 0xcfc36e4b1f8436 0x134634e84d09643) (w 0x15ba591c5091595 0x141a2b7c4e509ce 0x69447e4b2587aa 0x941574b278362)) (q (w 0x2c8659085309653 0x26ea48bc543122d 0x2c5c1b94b2b8362 0x2cbe59582ae965b) (w 0xf7c1a6838b1199 0x2cc602889d8919b 0x14ce27f8a250a65 0xaa228dca230a35)))) (q (q (q (w 0xa041554a2384b2 0x142c4204a258b76 0x142c41d4b339066 0x345494b35905e) (w 0x2c00686969527 0x141a59bc82d000e 0x163c4044acd959a 0x2cee1c785409673)) (q (w 0x22259ec0b1025d 0x2cfe1108b11004a 0x2d0650b88b10ba1 0x15fa5a1c0ef0555) (w 0x12cc4a44b458832 0x20b42c78828968f 0x1a5c2c78ac09693 0x2d24003800b001a))) (q (q (w 0x2c00681829583 0x14ca5a5c4e3000e 0x95c4b34b4d8362 0x2d46006817c969f) (w 0x2d4e38f83ef0ff1 0x188a5aac58f1079 0x5dc0238b5783ea 0x2d6e2c787c296b3)) (q (w 0x28d25aec4cd1361 0x142c2d84b5f898e 0x43408585e696c3 0x43618d89368217) (w 0x6ac5b1cb4f0555 0x18bc3344b658056 0x2da60f2821a96cf 0xac25b5c1b11439)))))) (q (q (q (q (q (w 0x9c5944b6d85f2 0x2dbe2a985709653 0x97c17f80b10555 0x2c865908aca96e3) (w 0xaa25b9c0f10555 0x1bb43274b758362 0x2dde20085728ddb 0x1025bcc12b13b1)) (q (w 0x12d42dd404186aa 0x1e563ca85ae96f7 0x2d2a5bec24b0531 0x1cca5bfc2cf05a6) (w 0x12a439c8949097e 0x2e0e25d87349703 0x13043984b819702 0x2c003800e970b))) (q (q (w 0x5fa5c3c821001a 0x18825c4c00d000e 0x1fc4006800b000e 0x2e3608787549717) (w 0x20425c7c155111e 0x4745c64b91899a 0x1a661c78698971b 0x2e4e07180d50e65)) (q (w 0x1f225cac1110e99 0x1eca5cbc72d01ae 0x2e665c9872b01ae 0x2b763de8add0f61) (w 0x2c00680070ca1 0x10142b94651903a 0x184626086109737 0x280a5cec0e30535)))) (q (q (q (w 0x5941964b9f821e 0x9d40c24ba18572 0x5fa5d1c4e10382 0x1692076c0e901da) (w 0x18e436a4ba58892 0x94e13882530b3a 0x12602680490421 0xf341aa838f105d)) (q (w 0x59439d404d879e 0x9c615d89f08423 0x18e618d84a11681 0x254a4f8c355079d) (w 0xfbc27c49538326 0x22b6456848c9683 0x7ba4f2c31513c9 0x18bc36a42038406))) (q (q (w 0x9a25d3c2750b3a 0x166c56c4ba98aee 0x6cc1b54ad98b1e 0x6e00d81a286d7) (w 0x2eae27f8b150a65 0x173a5d6c1211145 0x158a2d6c5630b5a 0x19da5d7c5b10b8e)) (q (w 0x241a240c481087e 0x19c522407f80fe 0x241e0ed8aa28cef 0x142c4d881a109e5) (w 0x6862f0869f0c3e 0x14f2522c0790ee5 0x20c10f4aa38d6e 0x2ece5528acc9763))))) (q (q (q (q (w 0x17625dac0851235 0x147c2dd4bb78232 0x14bc20385709773 0x2eee2dd894f08ee) (w 0x202c4628b390b65 0x149e0d48526977b 0xcba2a8c6190aa1 0x2b2a489c5d31226)) (q (w 0x1bea450c8a1040a 0x15c25dfc5451546 0x102c2eb4bc1881e 0x8e411a86448817) (w 0x2f1611288989787 0x53e5be814f05dd 0x5843888a710ea5 0xcb43998bc782ce))) (q (q (w 0x20042f986531742 0x19e42104bc98612 0x16042c2861b0b2a 0x1b240ee8115023a) (w 0xc244cb8931138e 0x194c0a3832c9797 0x2f362f989c7110e 0x92c31d8647029d)) (q (w 0x2f3e23d8732829f 0x194c36c8ba1177a 0x92c1848bcd029e 0x1eca0a7c7b31012) (w 0x20045e34bbd9792 0x271c1498988978f 0x2ef415c8733178e 0x16f43fe88e3023a)))) (q (q (q (w 0x1cca5dec3090f66 0x2f3a5e3c165178e 0x53c5e4c8c50572 0x53e3e487b3177a) (w 0xa7255cc22f1571 0x14dc2464bbd8336 0x11c44ab4bcd8ba6 0xbc40338788979f)) (q (w 0x19c110478982aa 0x18544ce878897a3 0x2f4e1fa89a0933b 0x2f5644185f10f11) (w 0x8725ebc0df0bb1 0xfd44bc421d83b6 0x2f6e2de88e297b3 0x2f7630586470f11))) (q (q (w 0x178253ac02714e9 0x11c4514461f8c3e 0x1324239840c97bf 0x185630a89d097c3) (w 0x13cc27b83770a39 0x240c1dd834a8a3b 0x4545db4be38ae2 0x201a5f2c5e1176f)) (q (w 0x25362a18545129a 0x253a06dc0db17ad 0x2f9e2648bd78966 0x2f8a4dec40f1379) (w 0x2f341784447888e 0x195432388ab1192 0xe3c4d74be38ca6 0x4745ea88050d1a))))))) (q (q (q (q (q (q (w 0x26541184be98f92 0x61430c85e50c62 0x18662e987a10a96 0x15c42b9855312b5) (w 0x16ec48b85748c63 0x1860308098922f 0x2a441548b1115ed 0x165c5e5495b8362)) (q (w 0x2be257bc2eb0b9e 0xbba5e5c9bb0502 0x182c3238851111a 0x2fae08e832f0ca6) (w 0x29aa5f6c4cd0b09 0x2fbe0d28a6b9622 0x13d24dac1d91369 0x1acc2a044f58336))) (q (q (w 0x1e225f8c4cd132e 0xaa23c4c7fd023a 0x1e225f9c27d0506 0x270a3c4c7c90b7a) (w 0x10fc3f68185134a 0x28842bf894d0a96 0x2ce437684cd0b9e 0xcb416387891012)) (q (w 0x1acc36486a30f3a 0x194c37485ef0c92 0x22144cb86f9044a 0x200c4028a110be6) (w 0xc243ba87ff0fba 0x256a3c4c80b0f92 0x279c19682250566 0x1e242d489c38612)))) (q (q (q (w 0x293a3c4c14f0f92 0x16f4236840114a2 0x26942d7446d9002 0x91c510854b149f) (w 0x2ad432785cf087e 0x1b1c4648855153a 0x194c32a86570d62 0x2f4c4bc4a51899a)) (q (w 0x1ccc47188b51002 0x2ce4528832d0592 0x1dd43ee846d1012 0x1e2440587c90612) (w 0x682236c8051006 0x279c48586e90452 0x133452885cf0f3a 0x238c2de88091672))) (q (q (w 0x201423688070a8a 0x1dd43ff87dd1006 0x202c3e48309051e 0x6863cd8789029e) (w 0x211c236c5090b5d 0x238c2de8b3909a6 0x6844e1865710aa 0x1f240a7879b0f12)) (q (w 0x151440341a19016 0x94c16785cf1786 0xbbc11280a117d6 0x2f74464849d10a2) (w 0x19545f1860b0c8e 0x16ac184828f0ca6 0x94e3e4811d029e 0x11dc24983b31351))))) (q (q (q (q (w 0x6942c68bbb129e 0x20044a68b050b9e 0x7741368a688f13 0x215a4a6c2f105de) (w 0x214403980750146 0x253432685ef111e 0xe3c5f4848f093a 0x1ba434687890fda)) (q (w 0xacc0e28bdd17aa 0x279c19689c3044a 0x1ffc3ee811d04a6 0x1f24184828f0eea) (w 0x15dc0a788050342 0x94e3cd87fd0b86 0x245c58f8509139d 0xd441e748578ae2))) (q (q (w 0x1c44510868f00e2 0x255c2078619087a 0x1f742ac885707ca 0x6843ba88010ffe) (w 0xcb40e282b3044a 0x221433a89e70612 0x1be435189970d66 0x53c3cd89c31006)) (q (w 0x2efa30cc7c9100a 0x1864403854515ee 0x17cc37487890fda 0xacc0e28803099a) (w 0x279c19689c3044a 0x45408c810f0b52 0x1f2418487750ffe 0x202423f88050342)))) (q (q (q (w 0x53c129879b0b7a 0x279c112899c84a7 0xc2412985f30ca6 0x253a129c79b0f92) (w 0x256a2d4c80117a6 0x15142b182251612 0x211c28488d30a3e 0x19642f685a909d6)) (q (w 0x53c2de84d3100a 0x18644e185a88c33 0x94c3e488b511c6 0x6863cd814f0342) (w 0x94e285879115f9 0x14fa2d4c1a504d1 0x10244a746198cee 0x19660b88be08813))) (q (q (w 0x1d820d0cbc70341 0xaec3a546778b1e 0x95649282548f13 0x16ca3c8c0711485) (w 0x1f2636c832d0b92 0x215e18e831f1359 0x47a2c1c4190b05 0x8822efc5df0c0a)) (q (w 0xcdc22a4605810a 0x88404348d38666 0x245e11280670336 0x9560bc80a504a9) (w 0x2bc2295c52b0ae5 0x8ac1984925810a 0x262c26c494d856e 0xc6c3a8498b81c6)))))) (q (q (q (q (q (w 0x270e15a85e0933b 0x273e03980750bbd 0x88a0d3c237034d 0x18fc5de4a51810a) (w 0x106450b4a698c1e 0x406080828c95e3 0x2bde0f28233043d 0x1bf648f86fd0e55)) (q (w 0x4ba5c4c00b1711 0x1c22097c00d0016 0x10925ddc7210576 0x5f4154442580aa) (w 0x2f7618d875e97ab 0x2f863af81111029 0x1d425f1c11d1311 0x9a25f4c7ef0226))) (q (q (w 0x13742d74269835a 0x38c3da4beb89c2 0x45c3304bf58ffa 0x2fe62f78a7a97ef) (w 0x2eb2030c23d00c1 0x4743d6423d824a 0x49c0918620975b 0x2f560c08bd497f7)) (q (w 0x1b4a072c5fd01c9 0x92c4e345fd86f2 0x2ff61aa84f68da7 0x1fda5ffc03f0bc9) (w 0x1d8a600c7f50a8a 0xaec3fd47898f12 0xaec59b4c038f62 0x3434a4c05935a)))) (q (q (q (w 0x1a4a34ac00b000e 0x301e0058007001a 0x1e1c41187e710d9 0xc84106814090db) (w 0x10645188278841b 0x46c1c9848e9463 0x30260ff8b888727 0x1f443ea8b610fb1)) (q (w 0x2c003877a9817 0x20946034c0d801a 0x303e1aa8830980f 0x304640c811d0fb1) (w 0x258a606c80f1819 0x60a55ec731157a 0x20f2609c0f101e6 0x2a845314c1592d2))) (q (q (w 0x9a260bc4eb06ce 0x139427e4269831e 0x305660a883e9833 0x2d46005800716a1) (w 0x21f260dc50b10e5 0x148c5654c1d86ce 0x15c41d989da983f 0x2a62610c3671166)) (q (w 0x116c4af48d791ae 0x4443e5495f805a 0x39c4b24c238e9a 0x20dc5aa8ab492cb) (w 0x163c5584c25907a 0x2ac64188833105e 0x309e4c088510ea9 0x13fa614c5450ded))))) (q (q (q (q (w 0x6b60d68c2b83ae 0x205234ac7590d29 0x5d45d14c2d926e 0x27c625e89f09747) (w 0xe4a56dc4b915b5 0xb3c51243938976 0x23f62b788fc944b 0x188a28dc4dd0a35)) (q (w 0x5dc5ab462382ee 0x2b660bd8ad896af 0x12022a8c4df0aa1 0x12fc4604481866e) (w 0x13625b804c9183 0x18c2124c1790491 0x240457c4631832a 0x2f2e4808bca95f3))) (q (q (w 0x28c230ac4c10c29 0xd0c58944b7896e 0x12e625c8b028687 0x111a518c4e115b1) (w 0x12f402044478ade 0x20fc61288308083 0x1b3e52f86ce897b 0x260256cc2051711)) (q (w 0x272423e4b0381ae 0x1f2c250874c9393 0x30be22284989627 0x29ea618c1630e05) (w 0x126c32c4c3382be 0x30de0ae875e986b 0x25e261cc15d1301 0x30c261dc6590952)))) (q (q (q (w 0x28a24c1c98302ba 0xd544084c3188e6 0x30fe2298279187b 0x2bf2174c2e91391) (w 0xfbc4f849c98a8a 0xba64ac82e89883 0x2a1a4acc25f0301 0x45294a87899a)) (q (w 0x21cc4b48b3294a7 0x2ac61888ab09887 0x19da590cb2111f9 0x2b942e985cf0942) (w 0x310c60a46778b9e 0x1cec581875a95cb 0x1992621c8030fa2 0x30dc39f43f387e6))) (q (q (w 0x83e1078b20986f 0x2c84622c1d114d5 0x7c19e4c479596 0x2ac43ad401f89e6) (w 0x128c2e6433d8fa2 0xfc41f944a38b32 0x2c4c32743f1830a 0x16a60c785a887e7)) (q (w 0x2ac6188810f05dd 0x235e1b3840111ad 0x2dca51fc433147d 0x7945c44b1384be) (w 0x312e0d28b109893 0x2052626c26316e5 0x2d9c57e4c4f8b82 0x1f1c5f187ee96cf)))))))) (q (q (q (q (q (q (q (w 0xe261c4810698a3 0x2ffe0c2801517fd 0x694142810305c5 0x10cc62682b1017a) (w 0x1fe2081c0f104c6 0x5ec2c24c5386aa 0x15451d4c5582f2 0x2fb620c8bec9477)) (q (w 0x9e42298c531065 0x315e52f837098a7 0x251a625c2391895 0xf6419f83470766) (w 0x77c1784c5993b6 0x8e40d2821a98b7 0x26ce05d89b298bb 0x176a62fc92307b1))) (q (q (w 0x1262630c0530096 0x133459d4c63872e 0xcb443c82ee98cb 0x246a326c65b0c9a) (w 0x16f42e084af004a 0x23540d780050006 0x21e61cb894e8cb7 0x319e25d84c10fdd)) (q (w 0xfd41cb81b907b9 0x11942de8005142a 0x6e632d80f306d2 0x6e41eec1af1769) (w 0x13043f841b98006 0x2ed626087f2942b 0x2382634c1650e61 0x3cc00281b9158a)))) (q (q (q (w 0x6e62e085bd0cb6 0x3122470c4c10fed 0x3126110822303a6 0x25f41b6842f1501) (w 0x6d632d81b9036a 0x12ec40841b991c6 0x252419f83da885f 0x21436f465b8372)) (q (w 0x6e4079894b0cb6 0x2a5c002894b0876 0x6e407981b518ce 0x10ee25d880e8373) (w 0x1b3a0dac1b50372 0x12ec3bd41b9800a 0x1b3e25d88148cb7 0x117c22d813307b1))) (q (q (w 0x116c44b89489297 0x1e16041878492fb 0x3c432d843b12f9 0x25224becc67036a) (w 0x10ec4be8a9787ea 0x25f62de88e318ce 0x1e161cc878507bd 0x24e2635c0cb0289)) (q (w 0x31b61fa8133084e 0x162c233845f050d 0x98c2198287989a 0x25541cc8798989b) (w 0x109e21385890696 0x196c21387851271 0x10ec63684d5189a 0x238c4be8465036a))))) (q (q (q (q (w 0x109e2de8c670b7a 0x16ba2c4c4bf1145 0x1bbe28586ef10aa 0x1b0c3c2c4bb102d) (w 0x204a3ccc6cf085e 0x1bbc4cc48a38976 0x20845a4882d1273 0x25f640e88251052)) (q (w 0x1fd2626c4c10ff1 0x163c5434c6f8982 0x24e2543c46711ee 0x12fc0d049398b1e) (w 0x66c4344c718b82 0x2dc15582b10566 0x115c24c804b0c26 0xf7c4a583d9069a))) (q (q (w 0x21a60da8949072e 0x1b0c378c6f110d5 0x20a44108b49099a 0x21a6285886918e7) (w 0x20845a4854510b5 0xf94099885b8a16 0x281a434c45f10d2 0x1acc0a8897501a6)) (q (w 0x77c35386a11106 0xc440cd864b09ee 0x48c05b87630562 0x42402586970136) (w 0x19c1a684570932 0x56c1ef894b07b2 0x133426483a1072e 0x1f642a281331292)))) (q (q (q (w 0x1e3c3f588410e86 0x6d4434882d1076 0x11a41e185c108fe 0x31cc416464b88be) (w 0x119432584c3094e 0x66c43885b28c97 0x2dc15582b10566 0x115c52c804b0c26)) (q (w 0xf7c1ec894b069a 0x4cc0da8949072e 0x2d5441e84cd094e 0x192c412883f106e) (w 0xaaa325c46508be 0x48c05b833d10ca 0x115c52c804b0c26 0xe5c1ef83d91296))) (q (q (w 0x20742e081b51292 0x4cc21388330b1e 0x192c41a881d094e 0x31c4213845f08ca) (w 0x2fec1888750867b 0xf1c1c584990f8e 0x2a1c43586c30822 0x126c2e7858f099a)) (q (w 0x163c49c85450dde 0x23846378c4d11ee 0x6d4638833d176a 0x31c219ec5c1084e) (w 0x196a19ec33d08ce 0x6d444b845d01e2 0x228a1e3cc6711c6 0x228a325c411153a)))))) (q (q (q (q (q (w 0xf1c1a6886b099a 0x16bc36c86c70c96 0x117c4a481330b1e 0x1e1421d8c6711c6) (w 0x1b3c213842f0a16 0x119c47943c7867a 0xcf619e88e3078e 0x23644a78a7f16bd)) (q (w 0xf1e47184011342 0x2364264890f094d 0xf1c47184011342 0x139452343c7867a) (w 0x139446f442791b6 0x251c1dd864b93ba 0x311a1b0cc5906c2 0x2dc4aa82b1042e))) (q (q (w 0x154c52c804b0c26 0xf7c4a5894708ae 0x109c1a384a907f6 0x6d423384650c96) (w 0x17041e3833d0802 0x1ec0a28172868f 0x196c19080cb130e 0x6d42df826304b6)) (q (w 0x254455a40cb8992 0x90406587850b1e 0x2c82065cb830592 0x255415881a5042e) (w 0x228c1ef894b0196 0x154c1dd83b3077e 0x11944a488f3128e 0x1004233846908be)))) (q (q (q (w 0x10ec21783c7067a 0x15b2065c347036a 0x22d2190c4e509ce 0x3c454743478196) (w 0x1a8626087c6878f 0xb24353c8b70612 0x2e140ad88f7189a 0x32c63385bd08d2)) (q (w 0x119c26485c1068e 0x2c6c065834718ce 0xd1c0658a1518ce 0x1bbe50a89488d87) (w 0x1b0c20383470196 0x261c24c40cb867a 0x31c4471433d8736 0xac40d888d4868f))) (q (q (w 0x16262c480b1016e 0x1baa361cc1914c5 0x1bae26981831826 0x6c4610809311ad) (w 0x1bac43d85eb1532 0x11944a48943072e 0xd9c1f0804f08ce 0x13ac0da8aa11166)) (q (w 0x3132027c3470196 0xb242de85c10d4e 0x2e14264815b11ee 0x2c6c027834708d2) (w 0x119c0278347142a 0x13e0278c67068e 0x285445a84071291 0xd1e02784010127))))) (q (q (q (q (w 0x2adc4238b091521 0x134c23386c308b6 0x16f445a83470196 0x2a844a446a798ce) (w 0x1a9c1fa80cb09d6 0x239c46a46eb809e 0x12642c480cb00a2 0x1b0c22283d507a6)) (q (w 0x238c06581b50926 0x1a9c0278133068e 0x32e37584d311b2 0x13e06584c3009d) (w 0x13e02786eb17b5 0x1ec2065c9b504d1 0x2e120dac04f0982 0x11a40ad858f1426))) (q (q (w 0x22d423384c911ee 0x1e8c2b042698d42 0x1b3432185ed052e 0xd1e15f89190da2) (w 0x28c26d85150901 0x2df42c089990ac2 0x190c36388c90bda 0x1b8c36c86db0dc2)) (q (w 0x163c15f83470b66 0x252447b8b850742 0x112c50a846708d2 0xf940da824b116a) (w 0x9a404988e10a8a 0x31342e086a109a6 0x24145c2434798de 0x2ed4233846911ee)))) (q (q (q (w 0xf9404988e1068e 0x22d42e08c6f04d2 0x173a049c1b5189a 0xe5c4a441b58dea) (w 0x13c509872a84d3 0x24b439d43478b1e 0x2ad406a873c87a7 0x1b6432186c716fa)) (q (w 0xf4c48f85b30dc6 0x56c2c783470496 0x2df21a3c10900ce 0x1d0c48f80d5119e) (w 0x56c02783470f86 0x26921a3c10900ce 0xbc425185b503ba 0xc4432488c910aa))) (q (q (w 0x90c3b0860d0c1e 0x354496812302a2 0x1f044208667057e 0x1d043f4878b1072) (w 0x56c02783471066 0x21720a8c10900ce 0x1cb448f858f01aa 0x5443d687d70fb2)) (q (w 0x19c0ad85c1009e 0x132419e84990212 0x115c04983df134e 0x251c32585430742) (w 0xc8413488b307b2 0x119423484670126 0x6d415d872a82a3 0x13c2a183091426))))))) (q (q (q (q (q (q (w 0x4f40488172836b 0xf7c24c89490782 0x24623484c904d2 0x24440e8c731049) (w 0x13240ad858f036a 0x24c0a88c1708d2 0x1eaa09ec46709a6 0x63410581bb163e)) (q (w 0x9a404889a30aaa 0x1704027813d105a 0x134c0498151182e 0x424468409188ce) (w 0xf7c24c86e300ce 0x9a415f80d50b6a 0x1d0459987c11082 0x24c027883d1052))) (q (q (w 0x21aa09ec46908ce 0x13342c783d9069a 0x1f4c3ec87d504d2 0x170404887cf0fa2) (w 0x134c0498c17027a 0x13240ad815108ce 0x24424a8a488123 0x12fc0a740918126)) (q (w 0x17040278091027b 0x209442d882c8123 0x117c60b8133103a 0x10041f284d308ce) (w 0x24c0278091027a 0x6dc2b840918b82 0x2a6460e89d70766 0x12ec3da40939166)))) (q (q (q (w 0x13745ab413d809e 0x13c42e7853b008e 0x144c29e824b048a 0x133455a834d0a86) (w 0x24c2178c59128e 0x1a7c35886c71192 0xafc2d986d90db6 0x11a422f84651706)) (q (w 0x10ec63388e3009e 0x1e14479858f027a 0x24e26980911146 0x163c63386f10f31) (w 0x1e1421784cd0d9e 0x319c4718093182e 0x134c04888a311e6 0x13cc3358ab48127))) (q (q (w 0x1b0434f86c710aa 0x142c26685610d7e 0x1b3c60b8545085e 0x134c04983e50802) (w 0x4f463388e31146 0x2443c288f30b1e 0x546112821a8127 0x24a0dac4bb0f95)) (q (w 0x24604888e308ce 0xecc31b40938b7a 0x252463388b3048b 0x11a45c182bf0876) (w 0x4f4471846711e6 0xcf6264815b0126 0x162c12080d51511 0x115c50983090b1a))))) (q (q (q (q (w 0x319c19e84d518b2 0x119c47984691706 0x13240ad813d11c6 0x24c04885bf036a) (w 0x190c42a89f8867b 0x261435c86b5019e 0xe2c265858712ea 0xd1e45983670d86)) (q (w 0x2c7c10d82030781 0x23d40cd83db152a 0x13e02783d9069a 0x66c2198a2d0535) (w 0x21410d83d70cb6 0x14fc0ed83db043e 0x1ac4027838b0732 0x1b6411286430d3e))) (q (q (w 0x10bc494889d0dc6 0xcf43678545068e 0x228c0488c670b7e 0xafc21d894908ca) (w 0x119c47984691706 0x2a5c049813d11c6 0x24c471843b18ce 0x2461128330809f)) (q (w 0x24e02784a90ddd 0x305a101c3211635 0x25f44a4433d89a6 0x119c02784a90936) (w 0x24c2338203067a 0x13a049c5bd009e 0x24e63880930986 0x80e45983b113ad)))) (q (q (q (w 0x238c027840106c2 0xcf6049843b18ce 0x1b3c60b8939085d 0x126c45184d3067a) (w 0x238c633878511e6 0x24da1a3c093009e 0x16fc46481b50612 0xafc21789290db6)) (q (w 0x11a44a18b811166 0x23cc09e8c670936 0x1b3c45188e3068e 0x24c027843b067a) (w 0x24c63388e3149a 0x238c233804f0986 0x61c299404f8126 0xb6c480409382fa))) (q (q (w 0x11aa09ec1970322 0x151429f41878a3e 0x1f4c08687d4836b 0x43440342db8e9a) (w 0x299a19ec753100a 0x87c043434783d2 0x1d321b0c04f044a 0x15a0b4c72d02d2)) (q (w 0xcb2104c20903fe 0xf0617886470ca6 0x232c2458c2d1025 0x15c21e9c04f1192) (w 0x71430d43d7963e 0x1e840f984e10cf2 0x1744220842313ce 0xf6e0548179065a)))))) (q (q (q (q (q (w 0xf4c32982ef05e2 0x183430586491192 0x10be1848b8d171e 0xbba21dc54515a9) (w 0xc2417883d307b6 0x182c32988c90c92 0x13c21743d38c1a 0x2324184891287b7)) (q (w 0x10be30586530c1a 0x11160b381610e05 0x1cf4398843b0e69 0x10ee027815d186e) (w 0x203c3f886991041 0x23fc03887128903 0x1ce2249c04f17c6 0x3142251c7b901aa))) (q (q (w 0x2ada249c04f0926 0x1a2c32644bb8476 0x22ac4648bcc897f 0xf044ea86530caa) (w 0x1cc447682c917d2 0x11a423283090ff6 0x1fd43f887ef08ce 0x2842260c04f0936)) (q (w 0x19745424513809e 0x161e08e84b90d1a 0x2744043823b0e25 0x16260278b8d085e) (w 0x2744043823b0e35 0x162408e8587085e 0x1194190844711da 0x1304027849b0986)))) (q (q (q (w 0x1ca445289d4885f 0x23b42a282c90eaa 0x203c40a88190e6a 0x76c1b085128b0f) (w 0xc241ed88ad00ce 0xd86027838f023a 0x33c2518309097d 0x23b4240811d135e)) (q (w 0x161c1c7849b06c2 0x8430943618936 0x88c04a86ad0206 0x1c6c0ed80cf0f7a) (w 0xf046138b9f010e 0x1d741e9806700e2 0xf6c16483bd0262 0x25244768b8d0612))) (q (q (w 0xd84410883b0e7a 0x119c2348465098a 0x15dc24d844b0986 0x1304217804f0b7e) (w 0x40e027878c8043 0x5843aa41318972 0x23b425d898286c3 0x11a42328321088e)) (q (w 0x59439143bd8986 0x1ce21e9c43b0783 0xf4c47683db82ca 0x841de846908ca) (w 0x248434383308043 0x1cb40b4874d0592 0x119c23488ed0fb2 0x111c1c382250f9e))))) (q (q (q (q (w 0x1f2c3e783b512fe 0x16fc01087c70fa6 0xb6c458892082d3 0x5a45a387d30e9a) (w 0x1f1c3e587cf0936 0x2132010c5bf0042 0x5a60278ba101aa 0xa6a16dc2250a25)) (q (w 0x17ca15ec2bd033a 0x5841e043bd809e 0xf4e1c789748783 0x15ba217c1670e1d) (w 0x22f40a9443b844a 0xb0c2f04481809e 0x12fe08e82ee8977 0x21a260c6fd0661))) (q (q (w 0x132c1e94087809e 0x161e1648734898b 0x307a2c4ca170ea1 0xc844ef45f3831a) (w 0x4840bf89d88c27 0x6cc2834637824a 0x484310436d86da 0x59c4e84621824a)) (q (w 0x1936038870a8c8f 0xaaa32ac04f12d5 0x2b8c3fd445988b2 0x2aec078817e8cb7) (w 0x90444f466b8562 0x6c454882b10566 0x54e02781528d0f 0x113a0abc04f02ad)))) (q (q (q (w 0x13c0aa444f809e 0x566027815882ab 0x122a246c04f0919 0x13c244448b809e) (w 0x114e02784528913 0x114222ac04f08a9 0x13c2474451809e 0xf3602783cc891f)) (q (w 0xf2a1e7c04f079d 0x13c1e843cb809e 0x1a3602788fe87a3 0x23aa34cc04f11f1) (w 0x13c4b8469f809e 0x1a9e02789688d43 0x221a356c04f1301 0x13c4cf46b1809e))) (q (q (w 0x1ae602788668d6b 0x175a360c04f11d1 0x13c37c45d7809e 0x1b3602789968d8f) (w 0x1bea367c04f1109 0x13c17946d1809e 0x1b6e027898885e7 0x2652370c04f13d5)) (q (w 0x13c49846eb809e 0x1bc6027887e8ddf 0x283237ac04f10dd 0x13c4cd46f9809e) (w 0x1ca602788748df7 0x2b723c2c04f1405 0x13c37b478d809e 0x1e660278b8e8def)))))))))) (q (q (q (q (q (w 0x271a376c04f0dd9 0x13c5cf47a3809e 0x9c602782708f57 0x2efa3f8c04f1681) (w 0x13c5e6484d809e 0x13e602784f890b7 0x2fc2379c04f0de5 0x13c48b485d809e)) (q (w 0x102e027840a90cb 0x2632433c04f11a5 0x13c3694869809e 0x21ae0278ae48da7) (w 0x3052437c04f1835 0x13c6144871809e 0x21fe0278c3e90eb 0x310a442c04f184d))) (q (q (w 0x13c61c4887809e 0x22760278b02912f 0x314a439c04f10e5 0x13c5f1489f809e) (w 0x228e0eb8b10809f 0x1b3a452c02515a5 0x40c49048ab97f2 0x26a41d989f48207)) (q (w 0x205a456c4010ae2 0x87c04348b18b82 0x22f63418452916b 0x100451a832110f1) (w 0x11642c5487988ce 0x233e271895688b3 0x21a468c235010d 0x22fc22a48d38442)))) (q (q (q (w 0x87c01381ba917f 0x86c53a821e91ab 0x1fbc20c858891af 0x13440245898fda) (w 0x21445ca404d871e 0x66c28e48d982a6 0x237e038815691b7 0x159c2b281fd0a35)) (q (w 0x238e1cb88b291c3 0x23a6447884b13a9 0x894475c95b010d 0xcbc19688f38566) (w 0x22942698acc91ef 0x6c4548895b03fe 0x23e64a98a6a83ff 0x23fe40b85c10fad))) (q (q (w 0x1d82482c25916e5 0x8bc38f490f8636 0x247e0878154922f 0x2ee22d4c1d30b51) (w 0x3da496c2cf1506 0x261207bc0030012 0x82c1c049318862 0x72428d420b939a)) (q (w 0x3ec04e81529273 0x2e94146409d81a2 0x254608481589297 0x5644a9c8830bad) (w 0x1974374853492ab 0x25a618485d7077a 0x1d824b5c1670e3d 0x25ac414816114e2))))) (q (q (q (w 0x25c646486cc92d7 0x2e724bec0091661 0x19742eb497f8c86 0x25ac0b287409303) (w 0x260e505896292d7 0x2626307863f1739 0x263652880830301 0x1b2a4cac34d0d95)) (q (w 0x97c0be49978432 0x266615782ab035e 0x1b2a4cdc1b10a0d 0x33405e499f805e) (w 0x106432a40cd886a 0x269e11c80869343 0x123a4d7c419091d 0x1a9451c46898d12))) (w 0x2c0038a92936b 0xf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948714),(13,1324114368224616471),(15,487301631484064890391735115939970007236679),(16,1094496220117393614),(17,62871485144761566481203340),(25,900811744359817350),(32,465561775529117575924014466722377843097634),(36,584376614251204040031361687691),(38,827013467372878199909706719246),(39,50031738748950),(48,72845455256526777952116878),(59,193138594659002634868287946758),(63,1040445877024596103),(67,174),(72,175933739171872),(73,74962256293718157952106630),(78,10552798648846000529427),(98,64383048328715367900954771),(101,8929264587446643253417),(102,329429556983314167756427346892381201023123),(109,14351864157160289263626),(114,118477903405421912725274630),(118,968367938397724810),(123,117657945956491),(128,73751411801025943633666201),(129,58829979639837),(133,15089733908563463725062),(134,1711429987989159965),(151,68916815309192502525001883),(152,481935743771074586),(153,125358554357967),(158,136904567079064),(167,117660227911766),(168,96218677297201),(169,157232310468630),(170,157232310468622),(171,157232310435854),(172,157231907782670),(180,270246216359690265),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,9187564043226314358990),(196,95117554827398),(197,99515601338502),(204,194621209362531),(208,14362820694),(209,1324114368224616454),(211,96218610016391),(214,1040455771018895529),(218,1630365194696343594),(219,100067437764751),(220,1089990971020664967),(221,1035927981128999046),(225,7302553858654636807934968194465862),(229,113650833504975049810419744),(230,102266997956777),(240,1342104577746755594),(241,262473513392650549699564290058),(245,102266259734699),(246,95669055742090),(247,102266125508746),(255,599232802376341104124293931181),(256,103915594293390),(257,8523391177432659263695),(260,7453281838030795161739),(261,1121528813870252205),(262,544750745893543643508466991252),(263,9150670554526656102568),(264,126454038577185),(270,792729752825872427),(286,7896048723000072126550),(290,72845455400665603111321632),(292,2028404386284037923462673126735878),(296,11289668611578937106450),(297,931042135182645058132356423741),(298,282270278373146871828672757766),(306,1089973376620331187),(307,1089971177462849682),(308,1026941125993816267),(312,66524144861216),(316,1540294300586926102),(323,73450582438299419968684179),(350,11437526317883373985814),(357,614054529363309102598229131288),(365,11878752288),(367,136351858475160),(368,3449203),(372,74961444560407829555708056),(377,32438948806682),(390,1414162722278776874),(400,16175112400),(414,14020606477588042055766),(417,1646745),(419,69520134529876093897367686),(430,11437499272096421175334),(431,12027736550504451858438),(432,119857237147681),(434,1121523315976626377),(437,1040455772629491847),(438,1040455773166362759),(439,65894353330339971014918343),(440,8486470663288824971398),(448,1121528813870252208),(450,576949579437753854169768378502),(452,455612715245090992391564951686),(454,2028466291749516073564784185065478),(457,1558304301049856011),(458,12175256455500821782538),(474,15302631633),(478,413),(480,10470228001),(483,69521315270132644193656966),(485,1504246261309063238),(486,1504246261309063182),(487,1504246261309030414),(488,1504245711217672206),(489,13355951674954057736271),(491,8892267494516890919078),(493,15369175073),(494,7637789816663504404615),(504,18777373889420711654804180977653661713),(505,940900323176949429703350386746),(509,132505044336838),(510,132505044328590),(511,1026937277300465809),(516,136904500191377),(517,32989308600346),(518,125358554357905),(528,12470404365078758055954),(529,12470512451469814947858),(530,130305953980587),(531,9150670554527931392200),(535,113259361976353),(541,16175112241),(546,10470162465),(547,132505983910064),(551,188022327492678),(552,188022327492630),(553,188022327394326),(554,1540278906820018198),(556,73753441132045577401852082),(560,136904500240588),(561,125358755643545),(565,1044962122311319758),(566,206723823378548),(576,2066283055127843782678),(580,1558296054712647754),(581,1558296054712647706),(582,1558296054712582170),(583,1558295504352788506),(585,65894058065304357844549654),(593,125906296438807),(595,125359158419656),(598,1026942225773822109),(599,8929061901822569136274),(602,16443654324),(603,104584701487576381735493665),(604,12765628834750780792858),(605,117270269065076169429549090),(606,111834788989416825252872242),(607,1414180314800414770),(608,11807033199947459985440),(610,13356465088610716835919),(615,194620672491619),(616,224308023345251),(617,1982691),(618,1884387),(619,16242229475),(620,1288077325875019802),(634,1612380482799722566),(636,62129588273200),(649,3959816224),(652,113652309244507547402813512),(653,297137347494716228791800496162),(654,891425031574052344718489354278),(656,16175128777),(659,1121523315976298665),(661,1121528812326486185),(663,1080992019110232232),(664,1117020816129196200),(665,9150666051479267508390),(666,63144820470472317848695823777978089506),(675,153825742750172195952898288667683769876514),(678,279807395206457740615961870370),(680,277331515939561726010775109666),(682,16108069036),(683,15906611372),(695,16175112368),(705,13651113095329869389874),(707,981868289771388985),(708,104580127140965141401460814),(718,13724918087124272185396),(722,136355885498580),(723,1121523863249158325),(724,8929061901823307538601),(726,940945655496914586780666634288),(746,47830903504921),(747,432),(748,14351864145614343323654),(749,8486466158039661658246),(750,14499438098204019736582),(751,1825580289944514897476308764278790),(752,14315123789751604543522),(753,2312442300355490579888528234397714),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,1085492869287567520),(758,3481969),(759,3514655),(760,3547451),(761,132506654736553),(762,2269453),(763,837768498281513018),(764,3481873),(765,8523422700980246069390),(766,2434178864865653283477311055216692),(768,3514649),(769,3547417),(770,932341891634348167),(771,3318043),(773,3383583),(776,2914918868503589240846),(777,1121528813870358736),(778,43432856993809),(779,277328793864097631546246447120),(780,109415461452963107158966287),(781,14794739135668052885538),(782,3187043),(783,10884029392041627942946),(784,7600900817820719300686),(785,30225285546889652440727562),(787,14647165200672710262850),(789,19949416044135956002979846),(791,15089945614031377539106),(792,9187564032779745624237),(793,282280554095039643588122443794),(795,6899875013319594303622),(796,63777781989405),(797,3383607),(798,3039543),(799,3449143),(800,2810167),(801,3547447),(802,963869287847886934),(803,157235464585233),(804,3416379),(805,9150670554527931400392),(806,837748700830187535),(807,1711434386572542012),(808,1035926881885814886),(810,50583642456090),(812,125359090770065),(813,1117025762320228430),(814,3547457),(815,3285347),(816,2028448957264014187361744988487686),(817,3285353),(818,14942313105852063088706),(819,1089951383434608754),(820,15052993570294320398402),(821,64986515114354248252702858),(823,12212194965348715659298),(825,3481935),(826,3514703),(827,114856882069391935814860860),(830,3383639),(832,3449175),(833,3514711),(835,571983612963129055019895357466),(836,1292583126337929242),(837,3514715),(838,2147663886),(839,247616118703174372530829410332),(841,1080944184179867760),(842,810742502202245148),(843,1116972981198831736),(844,252227969559478286),(847,3221487645),(848,2066283061724913516558),(849,3449191),(850,3481959),(851,8121114680),(854,1288061931168702486),(856,30790016974870),(857,3416427),(858,544983387359035417),(859,3481963),(860,8121122872),(861,1085494518957547718),(862,64685206127272410331078795),(864,544999334170427496),(865,1117024664487215302),(866,5839044663),(867,420),(868,3416435),(869,981898531508961418),(870,416),(871,428),(872,424),(873,517946946456313882),(875,113813212414112),(877,2147696662),(878,15906472108),(879,1026938926702125198),(880,486438792501616669),(882,114363102478407),(883,3357699279667998572614),(885,12322888955985366491143),(886,66528171753532),(887,3959832618),(888,62129588469840),(889,4026925088),(890,517972787932479526),(891,7785513052),(892,63779392733266),(893,32438814507037),(894,136351656902713),(895,100949254004974105169363023),(899,27808651550416138681237526),(915,684627416971264024),(916,66528239034471),(931,1657386792460812368),(946,842273746773524627),(947,80273879416966),(949,819735405792378934),(951,837749804301860922),(953,842269899086741643),(955,14315123807345938333762),(957,981864992377716826),(960,12803125869021149757472),(962,1288059731944095769),(964,1116992773615460380),(966,100952906816085069752877070),(968,10551929466763845304337),(969,517970588104056911),(970,7626485627525553365354139798110242),(972,10552519480646496944142),(974,175929981050912),(975,968376736504135827),(976,1711543786435682336),(977,32989308665882),(978,175934275977248),(981,1288061932712206361),(996,15201558335144124153888),(1016,508965587066945553),(1057,136905574121529),(1058,196819561537571),(1059,1044962122311065775),(1060,113813011112078),(1061,2629919),(1062,62129588420650),(1063,1396163716999209010),(1064,1288079525166710806),(1065,157783677075488),(1066,3449209),(1067,6973711533059362496566),(1068,1445722008624889912),(1069,940939005888303287318314573850),(1070,517972787932512298),(1071,1693419988130340967),(1072,1035947773545725979),(1073,69823804902845401987997718),(1074,3288653839),(1075,188022327369750),(1076,43432856961041),(1077,9150675063626592624696),(1078,594245071879327059109264850984),(1079,66528037625912),(1080,1117025764601888824),(1081,8121024568),(1082,63779258589276),(1083,1855549574715605048),(1084,1121528813803233487),(1085,74962256293719262832951494),(1086,1026937277166174350),(1087,103371644061172647355605014),(1088,119860392173706),(1089,3547423),(1090,10552519480646496944150),(1091,708171223601909577270332014624),(1092,1080949679992578107),(1093,96722109052197495193927712),(1094,101167351095319),(1095,1288079525166710798),(1096,8043712770668483002454),(1097,113812742217870),(1098,1396182408629731366),(1099,1288061930967343126),(1100,175925820325936),(1101,132506722082992),(1102,10551929455767185498137),(1103,103372086837123639960854550),(1104,9187564043776405405867),(1105,1049434931787513995),(1106,824254950485975175),(1107,4464630029825859649565),(1108,707150362641645626),(1109,50029926785038),(1110,72846267115957694573904048),(1111,2580767),(1112,133053457252442),(1113,1040449725382910154),(1114,11812552846),(1115,544998780857417760),(1116,2629943),(1117,2029358041783033077782),(1118,235851083202582),(1119,1292580927314640918),(1120,391851654179455002),(1121,2547999),(1122,1117010367546572857),(1123,1040432131183337622),(1124,3416445),(1125,3416411),(1126,515045625596326953934933082138),(1127,132506386596049),(1128,16174686381),(1129,11812520078),(1130,69519950035413760916914343),(1131,8597218666330316988586),(1132,10552375365460568571926),(1133,891425033308082321392344514600),(1134,14942272563556993163270),(1135,1288072926284922897),(1136,500915584819723041118006952914951292125218),(1137,8523382168583667310797),(1138,1044962120432017583),(1139,1040432130981970062),(1140,409860005442093070),(1141,127005942538416),(1142,125359158263965),(1143,10469851197),(1144,1085481321395232934),(1145,127005874397233),(1146,13208413754460270542886),(1147,1441278886632980512),(1148,74960263838165128617181336),(1149,932347939015483531),(1150,9150670557827942449320),(1151,133048558108730),(1152,16711983288),(1153,16174882992),(1154,968375087236817043),(1155,1630414677014831202),(1156,522468138068213789),(1157,1441218408795824169),(1158,2028404384168011861222355525255174),(1159,133051376877629),(1160,3088755),(1161,114859759865078811290206240),(1162,136346555850807),(1163,1089950282312196145),(1164,1666398390298755122),(1165,837765749099577482),(1166,11585073225236054728730),(1167,1288061931168702478),(1168,1558304301049831453),(1169,1085492868750647503),(1170,1040445325188653191),(1171,1441218404903419936),(1172,1693419987928932408),(1173,2213861520664204410902),(1174,9187564043223428407462),(1175,96218677321870),(1176,8523382168583599734931),(1177,132505110683753),(1178,1540294300318351379),(1179,1711429987989159996),(1180,297137347494716231541116469282),(1181,1026938926433665174),(1182,1657386792460615728),(1183,1914089222441615402),(1184,118211594215559),(1185,125359158288584),(1186,1080963428250878096),(1187,74962293209726508034818248),(1188,15302582476),(1189,74962329887016581418336404),(1190,1441182120080048145),(1191,16711975116),(1192,157240564826126),(1193,287),(1194,1745010702),(1195,132506453704913),(1196,842273747645841542),(1197,1040432681274704047),(1198,74962256293719261087293511),(1199,13826056343),(1200,1094477526070509718),(1201,1288077324331466777),(1202,828762948898070675),(1203,1026919683100868776),(1204,299615645351229325294250188834),(1205,16241279009),(1206,481935743771099215),(1207,2028466290842674116885172300431366),(1208,381),(1209,175925618802717),(1210,1630365194696540234),(1211,2028466291749516060052333485178886),(1212,15302492313),(1213,113650834045464184061427737),(1214,96768768565387),(1215,1950106471165780006),(1216,321),(1217,72845455022299456764854297),(1218,1040449725517127830),(1219,114363102093451),(1220,1292580925569687590),(1221,3209985700644520198170),(1222,62568515887658852229988495),(1223,1441184319908610073),(1224,61057026490673648194666635),(1225,1085494518957400233),(1226,981898527750832199),(1227,65894095012852750739628170),(1228,6899911046515867697290),(1229,1040455772025577647),(1230,113260167282749),(1231,8043712753078981705863),(1232,517964540790104090),(1233,114363102478471),(1234,2454431560583041301546289728946210),(1235,16174686377),(1236,8486466158589753508040),(1237,1441184320109936669),(1238,819754099772031030),(1239,12765664862997775466522),(1240,13208413754460270772294),(1241,116010826260627),(1242,15680250435441118732358),(1243,8560329705974331457736),(1244,1630427867262050378),(1245,9187577558973266985127),(1246,132505916383377),(1247,100066027610166),(1248,8117409665079062012051),(1249,117269494108169190139822114),(1250,1666398390298886226),(1252,13577348635934730281008),(1253,10551947485560401297437),(1254,1121528814205984976),(1255,1825612478804273427330400673480719),(1256,1288072926284955665),(1257,1441182120549810201),(1258,175925820325920),(1260,792729753094414482),(1261,981899081869263046),(1262,132506722107596),(1264,13758603409),(1265,1012721393541574235948188811274),(1266,1842027227269890082),(1267,175925820260384),(1268,175933739204640),(1270,16617114724944771795730637837180223498),(1271,113650834045438345538175001),(1272,12322888959833724805134),(1273,226503422246944),(1275,18777373906753686220848848909191364623),(1277,1711431087567896661),(1278,145657470096019569166547312004427082432546),(1279,1288079527045734425),(1280,1666456668710273139),(1282,2028466291749552967052931537059858),(1284,1288077323928805393),(1287,127008761233513),(1291,190221619183645),(1292,8744693553474032943246),(1293,132506990485703),(1294,127558852501670),(1295,208914994790459),(1296,1630361895557636173),(1297,828762948898177171),(1298,1121523862846480534),(1299,226503153811488),(1300,1085492869287542944),(1301,1085463728873414798),(1303,1085463729074946190),(1304,4464639043075850993704),(1305,1044962122311327951),(1306,1035945575999725770),(1307,932356186829086859),(1309,114363102224523),(1310,206716307136616),(1311,8966158069548157690003),(1312,118210788769875),(1313,1288077325875019790),(1314,842269899086766219),(1315,132506722107595),(1317,10551947485560669921312),(1319,62476170260686309932058844170685874210),(1320,932341341542989959),(1321,1338782651207984607975840436797446),(1322,9187564043226314367183),(1323,66499000698578623949652111),(1325,13208332681419164295238),(1326,1040455772629557383),(1327,133055538421906),(1328,1040449725315375251),(1330,1540294300586926150),(1331,8486322025257252274310),(1332,1292624905967648790),(1333,837766299459616934),(1334,1085463728604979342),(1335,120960171901073),(1336,125354862911633),(1337,188022327492663),(1339,1040428282691272873),(1340,544755278406032920444406988938),(1341,1288079523354746894),(1342,175934544412704),(1344,133056410730662),(1349,98416425255046),(1350,1711431637256339501),(1352,1040432681274695830),(1356,1040455773166624934),(1357,968382784086392978),(1359,15369437304),(1361,1914089222441812010),(1362,127008760782983),(1363,1693419988063158328),(1364,1878064273109434418),(1365,1657439569421631536),(1366,1121528813870399654),(1367,1049465171377447046),(1368,172627285393437),(1369,126458200121478),(1370,13651113095330943262770),(1372,1657386792259280913),(1373,968374537145409671),(1374,708163969013839111175342243872),(1375,1080966175620202523),(1376,9150675030637351862389),(1377,8412526042313250930856),(1378,73146875099735434166681735),(1379,56826413423925238221193362),(1380,842269349062525062),(1381,132506721845420),(1382,8523413693231168536710),(1383,101716571013289),(1384,127008760971335),(1387,8892375604000107913361),(1388,1067478468093370536),(1389,12322906976431257542726),(1391,73450730012249808406995078),(1392,136905372336297),(1395,8486321992267675230262),(1396,842269348727054478),(1397,851283146326794409),(1398,995390085313699978),(1399,120960037683341),(1400,1558308699096408093),(1401,1040455770549117063),(1402,96768768532615),(1403,842269349196734606),(1404,75264561576132708304060583),(1405,6789226075725338370219),(1406,13577348635934797389872),(1407,481935193277063182),(1408,96768768688143),(1410,7637780809464317075622),(1411,136355549880488),(1412,16108036281),(1413,113813010899089),(1414,1117024664621293736),(1415,6752314571529672384654),(1416,96768768655499),(1417,968376736571383955),(1418,128104850071694),(1419,981898531710288010),(1420,13208386729564038815782),(1422,128106460790951),(1423,1067455378080784550),(1424,9150670554525783654568),(1425,132502963716201),(1426,8523413690482456576143),(1427,614091105974070521880817033383),(1428,101167351849095),(1429,75264635363083714307678375),(1430,569518312424582741825109966982),(1431,75264635363083714307678358),(1433,9150675058121249792105),(1434,1117019159009247337),(1435,1116991675178483832),(1436,1089988765688963158),(1437,13355924648408021327914),(1438,981870491076845706),(1439,7600851288121161212048),(1441,968375087236792473),(1442,13651113095330339184727),(1443,125359158386845),(1444,136355684065397),(1445,124806650757288),(1446,74962256293718160435437736),(1447,8412557571359201657000),(1448,1026919682631073959),(1449,8929151952371149840465),(1450,1090003059340124272),(1451,30225396254380090508771338),(1452,30225912776728252397215784),(1453,1116992770998689846),(1454,108203325485551235583762502),(1456,13872496542763753201720),(1457,68915671629080378624770198),(1458,68915671629080378624761991),(1459,4103501831972760588003893858323376422833782818),(1460,842269899086995622),(1461,1044962119693820079),(1462,842273747109200022),(1463,1085481873164337325),(1464,6936818046012461760659),(1465,968375087236792467),(1466,1040432681274720431),(1467,132506722099376),(1468,8080516174183870578843),(1469,1121529363692978356),(1470,11437499272096421175318),(1471,1121521114201645228),(1475,98967590600810),(1476,1026919682631098536),(1477,927840490828922958),(1478,119857236893723),(1480,8486484121854260568154),(1481,117657945169943),(1483,963872585039691799),(1484,117659959230487),(1485,1085495067438088337),(1486,1396163716999208998),(1488,175925887426585),(1489,1819518574713471015),(1491,2434178864865948503441732438204450),(1492,6863017558368784269427),(1493,74962256293718159898493070),(1494,837769592356388891),(1495,931042135182631542382517485616),(1496,932341891634380939),(1497,8523413693231168536719),(1499,14351864159359312551942),(1500,1121530463808970936),(1501,1116992772810154000),(1502,1396207697397170198),(1504,132506990280849),(1505,8892294512816187367510),(1506,175933739196472),(1507,14362001441),(1508,963870381587243063),(1509,75264561576132708304052391),(1511,136905372762321),(1512,96768768655375),(1513,1035948325181448397),(1514,828762946549137542),(1515,136904500289693),(1516,125358353014937),(1518,131951865233469),(1519,1121528813669023904),(1520,1080983767806246939),(1522,2028404386283927211470834052063238),(1523,1121521665500774557),(1525,25233924197),(1526,111829881547431942942285874),(1527,6863013050920530706601),(1529,103916131229862),(1530,981902378725490711),(1531,16617195854582279560451134473835200518),(1534,13208332681419566997542),(1535,16616688715104353277841031299877453839),(1536,131955220652110),(1537,1117005969499996217),(1538,9150404814659709632569),(1539,1080962878159519856),(1540,1026919682966642856),(1541,931005871798895159290219675704),(1542,981883686357368922),(1543,8855473044873370263623),(1544,1117012566838542363),(1547,9150666051479267893455),(1550,8523422700980582080654),(1552,72846304009446391815987376),(1553,981886983817609243),(1554,111834567619415312622739506),(1557,1040455770616176806),(1559,990912328840593562),(1560,1085492869287116953),(1561,1288079523153321998),(1562,125354594410589),(1563,1080949682677350433),(1565,125359023661201),(1566,8486484108109022879815),(1568,100949475365900790123339790),(1570,8597020504648110669993),(1572,68915671633582329186009230),(1573,1085468127255666827),(1575,131953945608282),(1578,203417369329699),(1579,599232500292500697545736077446),(1580,74962293182698311858643142),(1581,11585037196439035527179),(1582,1085468127255675049),(1583,8892357580805170086086),(1584,8486466158036507517062),(1585,8117553796213210980506),(1586,109412029908202684592807978),(1588,113259898847265),(1589,4462655056206179551408873255616652),(1590,8966144558749409992854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456284,get4 s2456284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6616c82d71711 0x1f5246ac8d50435 0x239c04349c78496 0x277e111808693af) (w 0x21a4f5c083010d 0x27e62b889f58476 0x7f60fe81f705e1 0x1efc54885b9108d)) (q (w 0x211c0434a039062 0x282e4ab856c940f 0x122a506c3bd144d 0xf5c043448b8832) (w 0x284e033891a9423 0x115250aca67010d 0x23643e54a278832 0x26041964885910a))) (q (q (w 0x28b617086c691b3 0x22ee06a81651175 0x2e720b4c16502d1 0xdec27e4a399172) (w 0xaec5ce437b936e 0x159c1de86be9493 0x29661a984f0949b 0x1b6a531c22f0ac9)) (q (w 0x5944b14a7581c6 0x2a0e341845494ff 0x1d42542c9710b9d 0x1341e64a8782c2) (w 0x123c1c98bf6809b 0xd3c465849f093a 0x1b9c366896d06ae 0x136c37c4393871e)))) (q (q (q (w 0x5ec2a04a8989c2 0xccc1c94a8f82ee 0x2a3c20c86e71512 0xe4e1c786cd0d66) (w 0x123c0ac83c908a9 0x2a2620285708793 0x30c249fc93f0da1 0x29c21a1c34311da)) (q (w 0x8941384a8f9002 0x169e14185a69527 0x2a1254ac6b70da1 0x219414d4a978a8a) (w 0x6a46158a76953b 0x2ade0b68be69543 0xa6c18a80a10bc5 0x1974321832d052e))) (q (q (w 0x28342eb822d0452 0x2b5613785e295a7 0x294256ecbc90f65 0x2a3c5cc4ae38366) (w 0x190c3a987110536 0x28342eb8973045e 0x2f1c56e83bd0ca6 0xf408f4add8f66)) (q (w 0x1b6c00b80a511ba 0x181c5cc81570532 0xcb44b98315030a 0x1dd43ff87330572) (w 0xb943d98bc70fba 0x1b3c2f78add029e 0x8a411685d70c86 0xcf44008c34823f))))) (q (q (q (q (w 0x274a19ec559151e 0x2f1c19e8733023e 0x47e37486530f66 0xf943998ab70ea5) (w 0x24f446282b90636 0x1c441178331065e 0x20043d98bc7023e 0x20141de86bf0ca6)) (q (w 0x15cc1ea8500823f 0x148c0d4833d8442 0x9c2280c6451786 0x89445d4607978e) (w 0x274e0cd81931596 0xe040f283d5043d 0x147c27e8bc30a02 0x274c39945019016))) (q (q (w 0x16ec235850105ae 0xb5e405851f09fe 0x140652381b707bd 0x11240c989231596) (w 0x53c16b846b096a 0x147c27f88010f66 0xb5e08f88071016 0xc04120823d05fd)) (q (w 0x25cc19682970ea6 0x16c4371865d0c86 0x1ecc5e3814f118a 0x66c10f80270b56) (w 0xf541bd40278436 0x9c284857309fa 0x2a4c08f8807043e 0x2872013c7b3178e)))) (q (q (q (w 0x195c42a85b10a12 0x89410988c50662 0x8f62d58bc7029e 0x2f1c462885912e5) (w 0x5b41a144498b56 0x47c40388010687 0x2e6454e815690b3 0x220c321833110b2)) (q (w 0x23142d886e30cba 0x1ecc5e384490ea6 0x201c56585090b56 0x11260a781e5023e) (w 0x112242cc3bd10ed 0xb5c59c8027047a 0x235c0c68aca804f 0x47c403844911aa))) (q (q (w 0x8f41128606847b 0x147211ec0270f66 0x27942c086af0522 0x1bcc35282e1056e) (w 0x133436886c7141a 0x2f1c3ba87ff100a 0x112611282d79006 0x2352303c6750d9d)) (q (w 0x21de08f880715c2 0x1604432829502ad 0x220c35282e109e6 0x175c36886c70a12) (w 0x201456582d7099a 0x2f1c224887703ca 0x201c0a788090f66 0x202c0138803023e)))))) (q (q (q (q (q (w 0x10043f6423d847a 0x15c42f4866906a2 0x6742a1854b0a92 0x1adc27884f30a7a) (w 0x133436885090d4a 0x76c0f288051596 0x1dd43ff814f10ee 0x47c40387b30fba)) (q (w 0x202c2ca85971006 0x2d6429e411f8b1e 0x1adc15b85c70a76 0x13343688a0d0de6) (w 0x165c08f8225100a 0x1ffc0138803047a 0x53c17287b3178e 0x177a013c4d31012))) (q (q (w 0x9c3cd403b8076 0x47e0db83e0804f 0x42a0dbc38f127d 0x42e0aa815701be) (w 0x9e0a785bf004d 0x53e18f831d1585 0x106411ec38f091d 0x1ed43d887bd05af)) (q (w 0x1dd64b885d28893 0x24323cdca51010d 0xbc401f801503ba 0x1b3c2f786db02aa) (w 0x1eea178c6cd0c92 0x1bfa3d9c7c31252 0x1b644bd46ff8c0e 0xf9c33448778ca6)))) (q (q (q (w 0x22f436748c587d6 0x2432494c355117b 0x71c00981f904ee 0x3f4198809d01f6) (w 0xc243ba41c782ae 0x1bde2c786f683f3 0xcb4113822b0975 0xdf44a144bb865e)) (q (w 0x1f521bec3df07c2 0x5844d547758b82 0x24fe26686f8921b 0x2d3c60382830555) (w 0x12f24bdc1a5104a 0xacc15582411796 0x175c170865d065a 0x1d7a4d5c3010d8e))) (q (q (w 0x16fc4d589d382c2 0x25ee0d8897b063e 0xaac16782b310e1 0x26ae4128b4f180e) (w 0xa7c5e58a2d0979 0x26ac0f282ff0482 0x25ec0d881a50b7e 0xd34520880692f7)) (q (w 0x26ae37a89a10caa 0x28b609081250d25 0x205441b84a11355 0x424418819b0256) (w 0x6bc4bd8a2d0ebe 0x29062df81b1107a 0x89411984450d3d 0x12c0f2875f043e))))) (q (q (q (q (w 0x25ec5168a410d26 0x26ac41b4a41835e 0x20542df84a1107a 0x26ae0848831025a) (w 0x16fc41f8b551211 0xacc16682cf186e 0x205425089990ebe 0x301c4d586930256)) (q (w 0x6940d8819b1482 0x6bc4bd8a2d0ebe 0x301a4bdc2af1213 0xa0c10d8acf040e) (w 0x29060b38a0c9357 0x86c03c82250e3a 0x7a44bd82b30446 0x8945064a8f9212))) (q (q (w 0x1c740b382b30436 0x95c4848c4900fa 0x97c349882512f6 0xb846124a93951e) (w 0x134c55286c71062 0x95c12088251892 0x25ec547825f0d26 0x25864848961107e)) (q (w 0xb4c60381e51525 0x258612b897b12c2 0x25ee16682d1180d 0x242648489610561) (w 0x194c0e3c1c70659 0x1b6c01e86010bde 0x59434686cf077a 0x180641187870fce)))) (q (q (q (w 0x1cfc48482b3019e 0x12c59e496192f6 0x26ac45282ff145a 0xa8c41285c11892) (w 0x7940c989090542 0x58436d42a392c2 0x424516875f12c3 0x33c11182a505fe)) (q (w 0x21a24bdc909114a 0x1e43fb871d02ce 0x1a4c4bd89ab8106 0x229415180cf16e2) (w 0x2f844b0497b9212 0x33c412814f0ebe 0x128437649619212 0x81c603831d0ebe))) (q (q (w 0xbd415481a512c2 0x20f440a897b0602 0x20fc15185bf0b82 0x1cfc164860092c3) (w 0xaa454580eb0c03 0xa8c0f4883f019e 0x1802547c9611212 0x2a3c0d7869301ce)) (q (w 0x24240f4883f019e 0x2c545bd460192c2 0x7941548b4f04ae 0x2094452802b004a) (w 0x9630082a31212 0x133437c8419189d 0x6c459588310b1a 0x24240128a8b0552))))))) (q (q (q (q (q (q (w 0x16fc41e86010546 0x3cc3494025906e 0x94403458d81e2 0x2caa012c9090b1a) (w 0x59c34648a58512 0x7a44d5822292c3 0x26ae0128909019e 0x1fdc38e844510d1)) (q (w 0x20c03c82ff029e 0x33c412804b042e 0x2424152802503d2 0x92484c9ab034a) (w 0x301a3b9c9090ee6 0xa8c3b98207114a 0x25ec4d581a50c02 0x1a7a012c02503d2))) (q (q (w 0x2041be42a382c2 0x180620184c90806 0x15023b9c4a10eb9 0x5843ae48a5952a) (w 0x29945fa84529213 0x26ae15d87d892f7 0x222e3e583611115 0x21a547c1610ec5)) (q (w 0x25ac52146018c02 0x4743ea4a938f82 0x76c3774a95902a 0x2b764578ab0956f) (w 0x29da572c24b0f56 0x22e44ea4b038472 0x14ec3f248b996fa 0x167258ac3350672)))) (q (q (q (w 0x7e42e7859d8886 0x2c6e1de86e90612 0xadc1828be502a9 0x1bcc44180df056a) (w 0x2cae2eb868d141a 0x36c17783030bc1 0x2edc4e14b31829a 0x92459886db0d62)) (q (w 0x1d4124c5d70be2 0x2cac18282b700e6 0xef4329832f0662 0x2cae06a804e9387) (w 0x111a555c22f1555 0x228c5bd4b31876a 0xa94150825704c2 0x2dec1c3852e9147))) (q (q (w 0x259a1c3c25704c2 0x317410d852f846a 0x119c0ff4b3984ae 0x95c1308967070e) (w 0x7a415089011672 0x7fe04188a3054a 0x1fb2130c2f90445 0x1fe43fa87f317da)) (q (w 0x98404343878fde 0xa861508b29054a 0x289a451c9e1129d 0x943d34a2786aa) (w 0xa8615089588f4f 0x7fc15081e9161d 0xcba0ffc0870542 0x215436342a197ba))))) (q (q (q (q (w 0x160e2c78582961f 0x82a594c953111d 0xf3a59ec195179e 0xde449c4b4187de) (w 0x5460a880869273 0x100c5f34b59927a 0x16845dc4b5f82de 0x168422c4b81859e)) (q (w 0x158222cc2cf04b6 0x114a2b0c37506ee 0x239c6304b8381b2 0x116c5594b8580a2) (w 0x2e3e5f78ac29567 0x2e561f183af07c1 0x1e8a56ecadd0d59 0xaba446c6db111a))) (q (q (w 0x3c422e41ff83fe 0x2e960d78086973f 0xd2a5dac1e9010d 0x4dc01d4bbf9206) (w 0x237c047809f01c2 0xaa201dc9d100e2 0x6ac169808f83fe 0x6ae0428086826f)) (q (w 0x22720ffc4e715b1 0xb344b2489d82ba 0xf1e00283c692cb 0x2cc2300c1710c01) (w 0xc844a3456f8ade 0x78e0bb81e2928f 0x25ea025c04b1709 0x182c4f9497b8896)))) (q (q (q (w 0xb455949f382ae 0x12e001804a9567 0x290a435c5ab10d5 0x2f4256cc5df007a) (w 0xc3c5464b31844a 0x2e1610288fc951b 0x2dbe0ca8b6f1291 0x1341e78c3d0ff9)) (q (w 0x2f0e06b8734809b 0x1ed2026c6070099 0x50a5e4c73501aa 0xb243ec420d841a) (w 0x4743e34bcd8e5a 0x47411e4bcf8fde 0x1e646118154847b 0x2f460d280868f33))) (q (q (w 0x2f6e00280090111 0x20fa4d5c9ab0f59 0x102a5eec7bf0576 0xaec4ea4be3823a) (w 0x2f25f7c81917d3 0xc6c3a640e981d2 0x8e42974bf18612 0x26364c682228a5f)) (q (w 0x11525fbc465128d 0x231a320c29d0c82 0x132c26b85850482 0xc841a144d78aee) (w 0x2fe660787f68643 0x71a5fdc19b13bd 0x8e42954c0f807a 0x13d628484f48a57)))))) (q (q (q (q (q (w 0xbb402181f303c5 0x25c449b4c1385de 0x196423c894292e3 0x129c2644c159616) (w 0x12844b84c1988f2 0x27864f089489837 0x9e460fc6830d9d 0x28fc26a8286984b)) (q (w 0x216a143c2630866 0x1b345f186e91196 0x432219c11d077a 0x2362086c3bd0dd2) (w 0x249c41d485b8566 0x151c41d4be38f7a 0x143c286878f0fd6 0x159c2b284dd0a16))) (q (q (w 0x143e1c783cc89bb 0xea2a3c35516b9 0x1b3c37985f90bde 0x2e34611403b8da2) (w 0x2d7648d80868bf3 0x1c22611c2b90e69 0x59c3894c2782ce 0x2eb65d687b49853)) (q (w 0x14ea615cc5d010d 0x290c3a54c2d8d6e 0xfbc5314c3194f6 0x20dc5f6883094c7) (w 0x30d6403883d102a 0x204c3fe85471021 0x7c27847fd9032 0x2b7e0028ade803f)))) (q (q (q (w 0x1c8a61cc0d91251 0xeac29d4c3d8592 0x70427943a38746 0x56c51443ab8392) (w 0x1f4c26687d0987f 0x2b9e57387bc9887 0x1982623c67507a1 0x105c59d804306b2)) (q (w 0xf441d18375083e 0x143c4b684cd0972 0x1b4435b8673071e 0x1c721d1c6cf0d16) (w 0x1c5c1a14c4982ce 0x1c5e0b281670e02 0x123a593cb270441 0xb244374c4d823a))) (q (q (w 0x201453f873c989f 0x314e18d875a98a3 0x20344138b450ffd 0x1c823ffc4e109b6) (w 0x2eba2c1c7130b06 0x59c39087190a16 0x175c32e8a0d0656 0x2d161de86d90d7e)) (q (w 0x20cc42089c91071 0xb413082b09393 0x21c04281af0d96 0x2d3a130c5c10006) (w 0x139415782b103b2 0x31860b2874298bb 0x246a633c5bf09a5 0x21400181af04c2))))) (q (q (q (q (w 0x12142284261810e 0x2a5453f873e890b 0x2754425885098df 0x2b160028ac498e3) (w 0x21c1eec00307b9 0x31d64918c5898e7 0x21a63bc04b010d 0x20c1a34c79946e)) (q (w 0x8d410d43478006 0x1d6263dc1af03ca 0x2040434c7d82c2 0xf04300844498ff) (w 0x28ec02b4c8198fa 0x1ec4c3839900ba 0x1d443ac860080af 0xea02ec3c1088a))) (q (q (w 0x63c4a2403b845e 0x25160778a9080f7 0x2eaa1a3c347010d 0x14ca4c3caa50366) (w 0x1ae20ecc4ff03b2 0xcac4f286690b32 0x158c28a83bd0ca6 0x23625d5c3bd0d7e)) (q (w 0x19743e44c8397e2 0x173a3e4c6850cfa 0x1d72642c32b0ab6 0x21d63b1858f10ea) (w 0x94c2848b6b0eb5 0x1d342e5874b0d82 0x1d2428986f304e2 0x56c0b88703045e)))) (q (q (q (w 0x1d261de86d90d7e 0x19642648aab0e05 0x1afc24d85cb0eb2 0x1d722e5c749077a) (w 0x163c43a85cb152e 0x30f435345cb8ec6 0x13222e5c7630b96 0x1ebc178474997b2)) (q (w 0x5dc05082930f6e 0x1e8c36d822b04da 0xc2428988d90816 0x2dae117871a90eb) (w 0x2ab2467c471119d 0x47a5a5cb511696 0xd9c5198a990ad6 0x80e1018020823f))) (q (q (w 0x140168b6d095d 0x2a062698a81159a 0x1a6c2ca84cf0df1 0xe441c785e512de) (w 0x24ce1f2893292df 0x5dc0bd8b3b0f05 0x2a641b3899696db 0x2e165c288d6932f)) (q (w 0x15ec58dc6d51635 0xc3429e86ef0c5e 0x17c436886b70a8a 0x2f661848a970bae) (w 0xa6258dc62f1635 0x90c4ea87a3028e 0x175c321865d056a 0x4742524c3d8612)))))))) (q (q (q (q (q (q (q (w 0x1a44125891d1562 0x175c2f8862f1636 0x30f40fc83a90612 0x15ec2fe8562894b) (w 0xc3429e86ef17b2 0x17c436886b70bda 0xc2454b84430bae 0xc362a281f90752)) (q (w 0xea4186837913f9 0x226427c8563056e 0x175c32e86d10bda 0x7e41848a970886) (w 0x305c0d0430d8a8a 0x15e41e5844f0ff6 0x14e634186750a72 0x17941e7801508a5))) (q (q (w 0x120c05383950842 0x20d429c858512ea 0x1e3c33483770a1a 0x1a0c33a882b0fd6) (w 0x1b2436886b70d9e 0x2a5c22185590d9a 0x77c2a281f90612 0x29e33d86710fb2)) (q (w 0xcec51084cd0a35 0x1b4435b855f014e 0x151458d862f03f2 0x1e3c11481850fb2) (w 0x1bc2053c82b045a 0x247426980a7094a 0x2f6458d85770496 0x20ac3f5878f061a)))) (q (q (q (w 0x2a5c22185d70be2 0x20ec2a281f90612 0x29e3ec8c3d0fb2 0x55c0a9806d176d) (w 0xcee041869683f3 0x10866308a710e41 0x2b4a241c1dd1461 0x1f040cd82bb13aa)) (q (w 0x2ccc3d4884709fe 0x209c3c586f10a12 0x175c32e884109a6 0xf9411784f8894b) (w 0x228c5f3871f0a37 0x127425c45399052 0x66434d866511ba 0x1fa43c5835706aa))) (q (q (w 0x25dc373455f904e 0x17f64f088088af3 0x1cc03a83c50af2 0xf9c1c788270f16) (w 0xf0c5a9882907d6 0x1b3c34589210ec2 0x157c2fe4579907a 0x24843b0857907a2)) (q (w 0x1b3c34586751052 0x1b4435b83d3071e 0xf0c5a983eb07ce 0x104c4b6455f907a) (w 0x15642af4579893a 0x17f60b789168abf 0x260c06b87c90909 0x308442088090592))))) (q (q (q (q (w 0x2102242c47f0702 0x22b41de846710ee 0x11fc2008903090a 0x1fe40388afe890b) (w 0x2f92242c225090a 0xfb43304665931e 0x127c24e84850236 0x19943eb85c1102e)) (q (w 0x8ac4e8809f01a6 0x5bc38f8869044e 0x56c41387e90f16 0x175c32e86cf0bde) (w 0x127e06b8928890b 0x119c1c088091066 0x21043a08173081e 0x12143b089730592))) (q (q (w 0x1974112815b107a 0x253a242c7410bae 0x1862254cbdf0952 0x1866368868d0d6e) (w 0x123a223c4470991 0x1a2c08b86db0146 0x16c1cf40a38d9e 0x4c17382548cc3)) (q (w 0x3f414c803d04ee 0x190c54984d901f6 0x25ac3f488830c06 0x1b6a07dc7c101c6) (w 0xbfa13bc96b0212 0x8940158a8b14fa 0x424033821f0446 0xef436d868d0ca6)))) (q (q (q (w 0xcf2338c0cf0f52 0xcf629181a90472 0x2b2a348c0671329 0x33c13b46e78426) (w 0x1c7c46f87f884ef 0x1ea40f48a451762 0xa9414e87c08f93 0x240e0cd80cf0482)) (q (w 0x240c17f83010de5 0x89434680670446 0x175c2f786430f92 0x1ea40f480cf0d9e) (w 0x291a13bc96b04ee 0x19c23e4c3df09f6 0x11f2338c27712d6 0x3fc559845b0a3e))) (q (q (w 0x291c1a283b11452 0x2c5c20083df073e 0xf7c555871e81ff 0x151429f838b1616) (w 0x20a436580ff107a 0x76c13b88390f52 0xef435f85c10ce2 0x66207fc6d10d6e)) (q (w 0x17943bb869b06a2 0x10f4035806f0bb2 0x255c2878adb0e3e 0x1fa43c583e5081e) (w 0x1c7a035c829104e 0x1ac2b8823b11be 0x150c2a28549107a 0x3fc3fc8b3b036e)))))) (q (q (q (q (q (w 0x20e4067896b0f52 0x76c13b86670136 0x17bc2e088170ce2 0x1b4435b86cf0cea) (w 0x1be033868c80d7 0x1ae067896b00d6 0xae407fc47b0e81 0xacc04787c104ef)) (q (w 0x1f04075874086a3 0x14e2287c2bb0592 0xd44420453982da 0x2bd41128a0d0a1e) (w 0x1ac015896b0f52 0x1ae15f829a8057 0xaec1a8c95b0f81 0x144c46c82250566))) (q (q (w 0x143e3eb83090f52 0x22c2338c0cf02ad 0xb943f482550236 0x2ac4457891e9163) (w 0x87c0ed840a915f 0x1d8408783110f52 0x56c16d49038fae 0x247a16dc7d71206)) (q (w 0x56c16d806712a6 0x55216dc7d70ec2 0x634622490380ce 0x25de16a82aa922f) (w 0xf2620d80dd0791 0x1b2a4c1c27b118d 0x2a4a02ac3e300aa 0x9d446c499580ce)))) (q (q (q (w 0x27f631789e5152e 0x2362450c51f1141 0x6c43b24a318576 0x88458e83e094fb) (w 0x23fe48f88fe9557 0x27ca5a9caab0ae5 0x33c46f4bd980ce 0x1f044a2874097cb)) (q (w 0xacc3d482bb0592 0x25142338840928b 0x30f603888e8928b 0x20244b589451419) (w 0x119c5834945844a 0xacc15f8350960f 0x226c420850910e6 0x11a44a484670e82))) (q (q (w 0x1ea440489451052 0x12942af87f886a3 0x25ac2698839182e 0x20242338351107a) (w 0x210428785c1102e 0xd464b5880908ce 0x2362252c30911ed 0x1f044b5850f8572)) (q (w 0xaec23d88408abf 0x1d041de865313aa 0xc244b587c10abe 0x157c42d895a8abf) (w 0x157e3d4896b0612 0x147c1c08b7706f5 0x236417386b0902f 0x72c2f1489b8db6))))) (q (q (q (q (w 0x8ac11388550ca6 0x1a6438f860f0c16 0x19c04089950d42 0x1f0455580e30576) (w 0x1424333809b14fa 0x2ddc49288fb0802 0xac4b588270f16 0x205c420855f0fae)) (q (w 0x1ea41a8844b09a6 0xaec54e82708397 0x25ac3e08a9301c6 0x175c321888306a2) (w 0x6c4540821a844f 0x205c42081cb044e 0x134c1a8844b0f52 0x211c5b48c5c8397))) (q (q (w 0x9dc569422b8362 0x19c42082210336 0x8ac3e08a93044e 0x72c41e85d71106) (w 0x1e2c2af87d70056 0xd443d4896b104e 0xac54841cb89a6 0x283428982b30fae)) (q (w 0x72c112896b0f52 0xae407f88408457 0x8ac3e08a0d044e 0x3fe4b581cb044a) (w 0x72e41488ed121d 0x9c442082771419 0x30e43fc422792d6 0x2ccc204871e8457)))) (q (q (q (w 0x20a427c8747045e 0x227a13bc3e501fe 0x2024020874101b2 0x17ac3fc843d08e6) (w 0x9dc41e840112ae 0x20a43f4878b076a 0xf9441c80ff1066 0x1a0c33a83bd0d7e)) (q (w 0x8bc11340418d9e 0x22c21a8c83d0e3e 0x1ac43eb831300ea 0xae43d58ba10d1a) (w 0x1fe43a080d50f0a 0x5bc20181710ec2 0x220c1de865312d6 0x21a43fc43138bae))) (q (q (w 0x10263a080d512d6 0x1d840388a7b11fd 0x10043fc84090686 0x104189871f06a2) (w 0x25ac41485d71106 0x38c23488088083 0x1c7c4b5886902e6 0x3540b687408627)) (q (w 0x1c7c4b588690626 0x15bc0e589e88627 0x244a1a8c96b0992 0x10264b5849b0396) (w 0x11a418989a90ff1 0xe2c1a888290cb2 0x3fc46b81db0a7e 0x1adc41c8573051e))))))) (q (q (q (q (q (q (w 0x8942b885430da2 0x194c3748409044e 0xc4e02087a9077a 0x119c40489a90455) (w 0xc4c3a088771082 0x150c0ed853f0716 0x8942b9857111ae 0xef436886b7044e)) (q (w 0xa3c07f883312d6 0x8ae3d480411072 0x126c476810d0ec1 0x8ac41e88391052) (w 0x55c15c8c0e821b 0x5c43a080d50f0a 0x8bc2fe871f0ec2 0x89c32985ff1106))) (q (q (w 0x43426483bd0bae 0x25ac41387e90f16 0x106115883d0082 0x1d844f080fb1011) (w 0x1d0415c88d912e6 0xa3c4b5882908f2 0xef432985d70082 0xc6c29c876081f7)) (q (w 0x9c415c88410e82 0x1c7c11786f3141a 0x3ee41c896b01f6 0x9c41128b851641) (w 0x2774294852d1082 0x20a407d883d12ae 0xa3c07f896b0f52 0x1060208341067e)))) (q (q (q (w 0x20a44bc88770e81 0x313c3a040fb92d6 0x20a44a789791082 0x1d02086c0ff1066) (w 0x8bc164871f0cb2 0x20a442089c910d6 0x3fc41e83bd0d7e 0x24dc2ce8a96844f)) (q (w 0x1e2c4fe83230daa 0xef4374896b104e 0xac5128b7a8457 0x144c2b187d70a12) (w 0xacc16082c50456 0x1f041de86bf12d6 0x8ae2d585450082 0xcc44b985fd0ec1))) (q (q (w 0x89c23d87410456 0x20f41de86531072 0x16e45b1422792d6 0x1f5c2b986310056) (w 0x23645068309044a 0x1043e0896b1052 0x8ae23887a90a56 0x174c51a84850ff1)) (q (w 0xc8c2b885430766 0x11ec2ac80ff044a 0x20e41de86e90456 0x89c414894f08ce) (w 0x95c63542c58992 0xaac004812500be 0xc6c01589990ec2 0x144c37987d70602))))) (q (q (q (q (w 0x11ec11582b3058a 0x1ea4414894f08e2 0x89c02087c112d6 0x170433b402b8992) (w 0x150c3b082db0636 0xcfc3a0894702da 0x25ac37480fb10ee 0x2104264822701fe)) (q (w 0x72a015c3bd0056 0xef437980fb067e 0x15bc112896b1082 0x72c37940418056) (w 0x15bc112804108ee 0x20e2020c02b12d6 0xcfc37481cb126e 0x10441e810d077a))) (q (q (w 0x20e2015c02b0936 0x20f41de86bf04ee 0x127c3a040418056 0x17ac3fc89791012) (w 0xed40208401080e 0x20cc414802b098e 0x58c46f402b81fe 0x256c12d852e8083)) (q (w 0x2b640a940fb96ea 0x43610b808681ff 0xa1c04383dd0e4d 0x1d0c43786fd0b7e) (w 0x2524398839908ce 0x251c39f41cb8e72 0x119423383b30396 0x1ce439881331292)))) (q (q (q (w 0x1cb20e5c73b08be 0x16fc39a815b111e 0x19c1dd85bd0bd6 0x252423283df128e) (w 0x117c39c87310266 0x72c23385d71106 0x66c15786fc844f 0x1d0c1a68ab311ea)) (q (w 0xf64159873b08ce 0x72c113873f10de 0x1cc409986d10d4a 0x1d0c39d845f0e72) (w 0x1b944d841cb88ce 0x1cc409986d10d4a 0x119c3a1845f0e72 0x9cc0fa89a4844f))) (q (q (w 0x1adc2d785cf0a7a 0x1b4421f86d90dd2 0x1a9c37b86f9077a 0x1c944a385430b1e) (w 0x13343a183a10e5e 0x54426e41f58e76 0x76c0fb819b06ea 0x229427989b10a76)) (q (w 0x1afc35286b7003e 0x1b442c985910716 0x142c3948227077a 0xac26681f50e7e) (w 0x112c39b873b0396 0xe84233874308ca 0x1ce439881331292 0x308200fc73d08be)))))) (q (q (q (q (q (w 0x134c60b8a99021a 0xe5c60e84670aee 0x117c099801f1166 0x72e39c89490e62) (w 0x16fc0fac5130e59 0x30842f5815b044a 0xe5c0e5802b0762 0x117c099801f1166)) (q (w 0x72e39c89490e62 0x72c39f89b90d85 0x1cf423386d10d6e 0x7c459838b06ce) (w 0x1ce4398845f0266 0x21c42386fc803f 0xef436c85af0a12 0xac269858f0d4e))) (q (q (w 0x72e23387430b7e 0x142439f85431415 0x1ce42d78a970b9e 0x8ae2de802a844f) (w 0x1d0c22f82270b1e 0xef437486d908ce 0x72c39683090e7a 0xd343398ada844f)) (q (w 0x15641f7887b0da2 0xb164f0870084ef 0x1b8408987810919 0x3ea089c3090942) (w 0x47443a8c3d0566 0x21c0898723058a 0x1cb42f5815b0b86 0x89c39a838f0396)))) (q (q (q (w 0x117c4ab873d003e 0xc4437641138e72 0x23b410187230056 0x1ce44ab81130936) (w 0x119c3a1845f08ca 0x44e11381cb0e5a 0x1b4413b86b70989 0x1b8439189e10e02)) (q (w 0xe3c089873f0a8a 0x72c39682270e6a 0x1cf423384650e72 0x163c54b4113803e) (w 0x9d42cc8b668397 0x21cc39483eb0d7e 0x1c942a286f1077a 0x25241d087370e5e))) (q (q (w 0x142c00f873d0e72 0x44c39d84670e86 0x10fc2e842038e7e 0x160412389a50612) (w 0x1ba417085af151a 0xef436386f90db2 0x1c9401584cd0b1e 0x1d0c39d83a10e5e)) (q (w 0x2c8448b8572844f 0x279c112808716de 0x16f401085eb02b6 0x89c1e185d70cba) (w 0x80c22f89570e5a 0x252439e801f0226 0x30b2010c4670e72 0x1b442a184cd071e))))) (q (q (q (q (w 0x17044a3802b0e6a 0x119439e873b0b7e 0x80c4ab8113003e 0x119c010873908be) (w 0x862df802a803f 0x2b6a089c24116e9 0x59c28942038c0e 0x13341e94227845e)) (q (w 0xb1603888ae84ef 0x8a16dc23b1735 0x8e1fc8b9500c6 0x1ec2188c24b0ddd) (w 0x1efa189c70900e2 0x2f9a1a8c73f01b2 0x14721d8c4b112ae 0x35400f43b58d52))) (q (q (w 0x102606a872c87f3 0x31d221ec40107bd 0xdfe298834106fe 0xbba242c4190c81) (w 0x9a185c30b048e 0xfe45c9449f81c6 0x119c13c802687f3 0x13160388c408963)) (q (w 0xd9c34b8053146d 0x125c36544dd94c2 0xda404283e30006 0x88c0f48696892f) (w 0x1bd441d41e98f3e 0x2e422e84f3869a 0x14c2798a3689f3 0x7a40cd84f90d2e)))) (q (q (q (w 0x137441a85bf0056 0x19c4a9815483d3 0x299a27cc22309e7 0x7a41b9452980ce) (w 0x19c53386cb162e 0x42436785ef02aa 0x4ac0588009000a 0x305439041e989d6)) (q (w 0x20b40ae815f0e86 0x4840f4815d8ec6 0x202c53a87c283d3 0x7a441a8a61118e) (w 0x2c405b812102ba 0xc5c2f140b18212 0xadc15a84190152 0x194c14e8455065e))) (q (q (w 0x183c305863f0d02 0xd3407184d90902 0x88c1f187c30336 0x202c0ae88190ec6) (w 0x49404180530096 0x2b8c34b84dd025a 0xb94084878f1056 0x29d2025c9d9044a)) (q (w 0x424365812902ba 0x7a611286f2816f 0xc5e180806f043e 0x2d5c2a0838b146d) (w 0x1bd4266834d0756 0x2dc434b80371076 0xacc13986a50d6e 0x20d450686f30da2))))))))) (q (q (q (q (q (q (q (q (w 0x239c112819b035e 0xb94415821f0446 0x6be18b85bf0056 0x1a5c058825f05fd) (w 0xc5c0d78083010a 0xd34242880a835f 0x299c365819b130a 0x2ec059806f0446)) (q (w 0xac0d787c30012 0x206417f82410b7e 0x175a037c3170b82 0x121614e84818c86) (w 0x1f0c037898d0336 0xc5c17f8241035e 0x2144cf8a5080df 0x17040378003062f))) (q (q (w 0x6bc05b87c280df 0xc05889d9042e 0x1bc24b880b005e 0x6bc10b804b14ce) (w 0xbe03780b113b2 0xbc528833b0445 0x14f2017c06f0162 0x151418c84cd0c46)) (q (w 0x20ec08d86b704e6 0x13e436886f31032 0xb9441585c1168a 0x8942df802b037a) (w 0x24bc040872102ce 0x86c11c883f106a 0x12e10d81d7143a 0x25d41c5851b07b1)))) (q (q (q (w 0x1bd4368834d0d6e 0x2b2c41d883f099a 0x6a410b81d1106a 0x16fc015804b0336) (w 0x63449780810e42 0x25341f88b588097 0x16542cb81f102ce 0x160459b883f0e42)) (q (w 0x90412e852f0102 0x1f0c46a8a670376 0x20ac3f58b7105fe 0x14025882d0f1e) (w 0x16fc01584cd09d6 0xb842eb865d0162 0x20ec1de86bf0d8e 0x1bcc112814e80df))) (q (q (w 0x1c8461981670ec6 0x206441680670102 0xc042eb88830b82 0x2cdc4828372816f) (w 0x80453386cb162e 0x12c275806f016e 0x1be2e08009000a 0x202c0ae80e3005d)) (q (w 0x1b2c59b8367063a 0x2dc2e0804b0402 0x12c17a8b750f86 0x6be03788350012) (w 0xbc0b3842102b9 0x2ec4c2880b01c6 0x2dc417f87c31516 0x20b40378835035e))))) (q (q (q (q (w 0xbe0588009000a 0x1be12f825d05b9 0xa0c59b80b70401 0x12c017806f05fe) (w 0xc5c34b402f8162 0xe2c4ba883e80df 0x1adc51b83e10802 0x133437a86d1069a)) (q (w 0x2c32058c083106a 0x2de27e83e10ad6 0x10643678683089d 0x2dc1a683671016) (w 0x2ec4111819b0162 0x20ec269806f0106 0x17042df88190056 0x2062017c04b005e))) (q (q (w 0x1be2025c83b15fe 0x1adc29d896d0b8a 0x80a037c38f0da2 0x18a41ac862714b6) (w 0xe3c45281e10c56 0x2fda058c6c70d46 0x2c401f804b07ca 0x107c20c84171016)) (q (w 0x150c2a4854b00de 0x1adc13b853b107e 0x20641c786d1114a 0xac41d85c1099a) (w 0x20ac3f588350b7e 0x1be01787fb05ca 0x2c603e80790d2d 0x2de416834307f1)))) (q (q (q (w 0x25b441a8443127d 0xac26984171336 0x1ddc05b87c30b7e 0x743b1811b0bb2) (w 0xf4461989d1069a 0xfa433985ef107e 0x21a405183ef07da 0x1fac02586d10d9e)) (q (w 0x20641c7878f1056 0x1fec03381671076 0x29c463040b78b82 0x1c840d7c82d151e) (w 0x2b7c01541bd816e 0x202c1af84eb0746 0x20ac3f5896d089a 0xf4400e80cf0f1e))) (q (q (w 0x1fec1c786d10ce6 0xea424e877683af 0x17642f3866d03ae 0x5541ba801d0236) (w 0x1a3433985ef07a2 0x1fac02586d10d9e 0x20641c7878f1056 0x6f404d87fb1076)) (q (w 0x170405b87210162 0xb345c4401d80ce 0x1d0c12f82a705a2 0x20b407180d70f86) (w 0x574085404b819e 0x143406086690ec6 0x1044220883f017a 0x14242c285810aea)))))) (q (q (q (q (q (w 0xf5427b84f1052a 0x20ac3f58067069a 0x20c04286970f1e 0x2c606a8743019e) (w 0x151441f83f708c5 0x85441680b107b2 0x1f0c06a874305fa 0x1b1c17086a30f3e)) (q (w 0x150c1c586cf0bde 0x1b4435b853d074e 0x20d401584cd114a 0x1a5c025880b1532) (w 0x8640f28083010a 0x76c41d85bf09a6 0xbc17c801d005e 0x2043908961003a))) (q (q (w 0x2702025c067003a 0xc74063813f15da 0x56c22281930242 0x2c6082894a810b) (w 0x1f5444489d30de5 0x111463e8c3a816f 0x11ec1e0410b8782 0x159c194887282bb)) (q (w 0xef435f851507d6 0x145c2e38baa837b 0xc9c1928baf0d72 0xef435f86c710aa) (w 0xb1c2a685ac83af 0x1ae20f0c32b0586 0x784194862f0b36 0x75c29a849d0cd2)))) (q (q (q (w 0x194c35f86e9037a 0x1d3c3ab805d077a 0xd840b089d30e8a 0x25e420683a11832) (w 0x31f40ad8473151e 0x75e0ae83c1088a 0x19644bc83bb13f1 0x75c20783c118fa)) (q (w 0x17d402c41d7888a 0x7ec01c808b017e 0x4e42e987a10826 0x128450b86f30276) (w 0x1ba430486530636 0x29ec36688cb077a 0x37436785ef13fe 0x1c6201cc1110db6))) (q (q (w 0x594380405982ce 0x106431c408b82ce 0x4e659a8836817f 0x106409dc58f0df1) (w 0x47418482ee83c3 0x46c1c8848e842f 0xa5608b83c88473 0x304a153ca050799)) (q (w 0xb460e2824b056a 0xaa16ec0791321 0x1684015425b84b6 0xc9e2c5802a862f) (w 0x134a195c5770b49 0x15dc133433b8aee 0xd7e216802a84cf 0x10e21bac5770869))))) (q (q (q (q (w 0x15dc2e143a38aee 0x9962bb8264874f 0xaa1d4c59f0055 0x15dc257426384c6) (w 0xf362bb8af88793 0x2d521f8c5771691 0x15dc56044178aee 0x10862bb84b4883f)) (q (w 0x21c2216c5771795 0x15dc25e44358aee 0x6e62bb81b88873 0x315a220cc6d0055) (w 0x15dc065444f8aee 0x11ce2bb865a8197 0x33224bc5770b51 0x2e0401540cd8aee))) (q (q (w 0xe1e2bb8386895f 0xaa25ac57714bd 0x28fc015445988b2 0x134e2bb8c34897b) (w 0x1ffa143c2870055 0x15dc56244dd8aee 0x14562bb8a8089f3 0x2c2015c0fb0055)) (q (w 0x22243ea40b18aee 0x4c6250813081f7 0x2a28bcb230b61 0x1ec228dc2370466) (w 0x6c428a452d836e 0x1b442668aa28a2b 0x14d63f987f50a63 0x1adc0db8b910a79)))) (q (q (q (w 0x76c2a185398da2 0xc242bd85ce8a9b 0x1adc29e8c430dde 0x17041de86d10dd2) (w 0x14d40ed85430a9a 0x16c22a6c54303b6 0xc844d2801f0592 0x1dcc24e8319062a)) (q (w 0x20ec2c786f70b9e 0x1e0c3f2854308ce 0x1b1c42a8813105e 0x15542e083bd0dd2) (w 0x1b741db83a10a9a 0x1e4c4024321840a 0x170440983210abf 0x20bc2a181db0a6a))) (q (q (w 0xd141d143218a9a 0x8142ab86dd0932 0xe9c1d1c0510012 0x287a2b3c20503de) (w 0xef437485430b1e 0x15be2a683210fa6 0x109419084670acd 0xc862a6856f1076)) (q (w 0x6c44cd845b0791 0x8140f580090676 0x6c4335851488b7 0x153606381448a2b) (w 0x159e55682131141 0xc463ec83110f85 0x15be4d583091509 0x21622bbc6e709fd))))))) (q (q (q (q (q (q (w 0x1424188858f0ade 0xe8c22d85670aee 0x76c2a183a70aaa 0x7ac190833b084a) (w 0x6dc3e54311840a 0x2ed418843a38f8e 0x25c0b98a288623 0x25c2da801c812f)) (q (w 0x153457980350dfa 0x28a200ec2fd05ee 0x215400e80c30162 0xedc19f84e70d8e) (w 0xbe428a8567068a 0x15a4579817f0a12 0x7b42bb852303fe 0xefc2aa83210676))) (q (q (w 0x7bc17b85570dba 0x206200ec2050622 0xe8c3e94097836e 0x2c8412d8afa8163) (w 0x139c625802b03fe 0x155401081eb03de 0x14242da425b840a 0xc8629687bc8623)) (q (w 0x2c2188c6d90621 0x2b2c11280b19132 0x76c2a186530622 0x8142aa80210456) (w 0xc82188c3bd003a 0x96c0ed85430576 0xc8600e83110566 0x96c19082bb0f69)))) (q (q (q (w 0x7411583110566 0x1fec04b883a84b7 0x8ac0ed854304b6 0x135422c4097803a) (w 0x2604058425b895e 0x22845dc82250566 0x7ac29581ff062e 0x155404b86dd076e)) (q (w 0x74010822b040a 0x2c2188c54303b6 0x197411285691086 0xc440dd85d7163e) (w 0x7bc00181db0a86 0x14ac0ff825b062e 0x1b741db802103d6 0x8ac1028555012e))) (q (q (w 0x26d43684003803a 0x761a688131122 0x1d7204bca7b0eb5 0x25c27884cd1156) (w 0x175c36888830d4a 0x7fc2a68085012f 0xd341df85570a56 0xbf40bf808100ce)) (q (w 0xdcc225801d05ee 0x2b2c284833f1346 0x840f683df042a 0xfdc51d81ef0b82) (w 0x139c1a283b318be 0x2c600182050dba 0x3040ddc6fd10e5 0x12c61f8097028a))))) (q (q (q (q (w 0x112c335801d0162 0xefc19f855706e6 0x139c1a28c5f069a 0x268c0bf821900ce) (w 0xbdc01085c105fa 0x2b2c28481ef05f2 0x7b41d983df042a 0xc36e83f71476)) (q (w 0x231c618401d840a 0x29ec0ab8753019e 0x163c25085cc812f 0x23243408a650ea6) (w 0x8404b860d0c1e 0x33c4638bf4812f 0x183c34084528163 0x25c44880b102ae))) (q (q (w 0x12c0ff854d010a 0x13ac4cb85670be6 0xbdc17c833b003a 0x5fc17e85c10042) (w 0xd340338081042a 0xf7c4d181ef03da 0xecc1df8a3b18be 0x155c36e834507ee)) (q (w 0xc102854309ce 0x2c6200ec2050aaa 0x24e42b140978a16 0x92c358417f8aca) (w 0x1efc0f6c2b903d7 0x11a437e41ff8e7e 0x1f0c188c6a7040b 0x11ec5cc431788ce)))) (q (q (q (w 0x170444b87ac8643 0x17bc3a5847b0e56 0x1b3c34182790f6a 0xc5c1908317004e) (w 0x1efc2038574862f 0x173c112855b0a86 0x25e4284831b0546 0x1f0c37e86a68747)) (q (w 0x2d6c2d783a3062e 0x1b6437483170f86 0xc5e3dc874b077a 0x17645db8c5b099d) (w 0x153c28c43a38c3a 0x173c1d186a90bc2 0xc640e543a38612 0x198c30d84cf0a32))) (q (q (w 0xe8c12886350cbe 0xddc48c86f909da 0x1ebc3b487b7089a 0x17c436382e10dd2) (w 0x1b642d781c90bae 0x1a9c161858f077a 0x2a5a1d1c0dd01c2 0x1ef43df87ad0612)) (q (w 0x1ee44bd83430b82 0x279437643b3804e 0x114420a86690d1e 0xecc1bb83a304f2) (w 0x11a44bc80270742 0x1ee43d787690f6e 0x1b3c3418317026a 0xef436c85af0392)))))) (q (q (q (q (q (w 0x1a9c37e86a70b1e 0x318c3d843a38b56 0x1c2450480410212 0x11443da84111146) (w 0x1b3c2f7868304f2 0x9c5cc84b30e56 0x1f0c233894f08f6 0xc5e18b87b90746)) (q (w 0x29c21d1c1610e95 0x25e21d1c3a30f72 0xe8c613406380c6 0xe8c0b2872a8747) (w 0x46c37e81c68747 0x1edc07c80d712c6 0x71e1d187af0ed2 0xef436c86fd0f65))) (q (q (w 0x80c4ae83d28767 0xede11587b48407 0x1adc1d987bd0406 0x1efc18b87b90da2) (w 0xe0c20784030f62 0x1ee44518a7107ca 0x194c0e3872a8407 0x1b3c2f783bd0bfe)) (q (w 0x132425587b5004e 0x29c44f088a30406 0x23620e3c7b902de 0x1eb41d182038612) (w 0xece08e83b68707 0x1c241d988750f79 0x1eb418b83a3038e 0x1b720e3c3170042)))) (q (q (q (w 0x2e6c5448b1d1432 0xece0408221080a 0x2ec21dbca1b0d75 0x79446a43bf83ce) (w 0x6c14b43f7831a 0xacc4ea401b8532 0x10961598a0c880f 0x105620a84430df1)) (q (w 0x9921bcc37914b1 0xaec196427d84fa 0x116654186ce889b 0x206222dc3450655) (w 0x128424544e7871e 0x1456612880e8917 0x1f3a28cc5450a61 0x19f442882790042))) (q (q (w 0x145401045238c16 0x194c19683090f9e 0x19140b280d70a46 0x240423387390566) (w 0x6540c8880f08f6 0x13340f04515832e 0x203c01085239042 0x19143288515105a)) (q (w 0x14b60c88197032a 0x65432285230ca1 0x832291c191032e 0x2e43ac849b02da) (w 0x10dc0578a170caa 0x29fc19387390822 0x148c46585ef0482 0x47436686cf0f46))))) (q (q (q (q (w 0x191429687cf0612 0x203c1a484e909c6 0x6440ca8515105a 0xb2439c40b9832e) (w 0x20b428584690b6a 0x1b1c42a80b90a2a 0x65c0c881950ca2 0x10de23487388693)) (q (w 0xb2421b452382ca 0x209421d85230662 0x2e42eb865d0692 0x138c5038515105a) (w 0x11a425140b989ca 0x119c602829b0693 0x1ee40ca81970322 0xacc4808c048537))) (q (q (w 0x10de0ca8191032e 0x9c209ec47b0279 0x20b43dc843b0a46 0xa6c40044a3827a) (w 0x1ee421b8481173a 0xfc42d8429b8172 0xd34281865109de 0x138c0cb841908aa)) (q (w 0x20b427281950322 0xfc634088550336 0xfc4193841114e5 0x203c27484e30d02) (w 0x65c0ca864501c6 0xa6436382410322 0x19142eb80e30c86 0x65c0c88195086e)))) (q (q (q (w 0xa6c05c87b9027a 0xd2605c834907e3 0x120644c886512a9 0xd2401087cf023a) (w 0x194c14d8437101e 0x20721a4c0b9077a 0xd2420f8b6109fe 0x64421b84e509c6)) (q (w 0xa6c0cd8195032e 0x4f441686c710aa 0x2e41f884a3104a 0x10dc10187ce8173) (w 0x4f605c85c1051e 0x208214dc5c10171 0x20940cd8a9f012e 0xacc351843b1752))) (q (q (w 0x194446c86c70de6 0x1ee427284e3108e 0x6543e78309027a 0x21c14d8191032e) (w 0x293a09ec0b90456 0x16045108415048e 0x20b420f864f151a 0x133418483db08f6)) (q (w 0x170411588210f9e 0x4f405c87e10efa 0x1acc36382e110aa 0x65432286cd1192) (w 0x2e7205cc191032e 0x10dc27f829b8336 0x2e440e88470f72 0x64427284e30c8a)))))))) (q (q (q (q (q (q (w 0x1b1c31f8195032e 0x2e6043813d0a46 0x13e209ec2b31751 0x33c4a8419181e6) (w 0x474344419580ce 0x32c5a6419790a2 0xf6e15982a88693 0x2782193c4d5064d)) (q (w 0x154c59043f18172 0x2e41a5441f91fa 0x10de05c84628697 0x4ca21dc0b91275) (w 0x2e44a441338172 0x128e05c887a88c7 0x21f226ac0b912ad 0x2e44a744e38172))) (q (q (w 0x13a605c897889cb 0x2a006c0b90019 0x2e4230400b8172 0x13e605c85ea88c3) (w 0x12b2281c0b91451 0x2e42fd44ad8172 0x148e05c89668a2b 0x1032296c0b90dbd)) (q (w 0x2e4491440d8172 0x155605c89428a9f 0x2d3a2abc0b91585 0x2e45b245658172) (w 0x12605c80488acf 0x29c22b4c0b917ad 0x2e4097456f8172 0x15de05c8b88825f)))) (q (q (q (w 0x9a2220c0b90881 0x2e456b42698172 0x129e05c84a68af7 0x23b22c5c0b9168d) (w 0x2e416c45918172 0x1e05c800685b3 0xd0a0a7c0b9029d 0x2e41be43438172)) (q (w 0x164e05c860086fb 0xffa2ccc0b91811 0x2e45af43ff8172 0x167e05c88a28b3b) (w 0x2d422d0c0b9171d 0x2e459c45a58172 0x14be05c852e8b53 0x2d2a2d6c0b91829))) (q (q (w 0x2e459345bd8172 0x170e05c87488b7f 0x2f7a254c0b90951 0x2e461d45c78172) (w 0x178e05c8bbe8b9b 0xaa1bfc0b906fd 0x2e41d8402b8172 0x146e05c851a8763)) (q (w 0x4fa031c0b900c5 0x36403540b98192 0x1bcc2218ba680d7 0x32654b897111b2) (w 0x38c486884b0d59 0xa9c1e740d982c2 0xb3c2b3808e827f 0xce44e242a78326))))) (q (q (q (q (w 0x2c041e843cf866e 0x1b3c452867503b6 0x110e19c83350666 0x150c13889cd0fd5) (w 0xf2c58a83e5011a 0x1b3433a86b307a2 0x1c3419a83330d9e 0x21c22182250476)) (q (w 0x2e84397408d8fb6 0x1d3c2bf83430b92 0x19fc250865d0d92 0x38c43387070d0a) (w 0xcdc19c83350666 0x110e2e087df0042 0xaec1e789110b69 0x28cc52a85090fd6))) (q (q (w 0xcec04684430fba 0xb9c42743cf8042 0x110e15c8ba114fe 0x1cbc06c83430e9d) (w 0x11ec3f540d98886 0x110c39780d90576 0x1a1432e88830c86 0xf3c3e280e310ce)) (q (w 0x1f7c13483fa81b3 0x1cbc0b280d5032e 0x1f1419b833508d2 0x3643ee8367079e) (w 0x48c0a1408d811a 0xb444f340d9895a 0x1f920cbc30913aa 0xcd4626408d811a)))) (q (q (q (w 0x24cc29d4269866e 0x19cc35b84f10796 0xccc36386d10d46 0x2343f18339066a) (w 0x10042b642d18fca 0x1b1c35184f10a12 0x1adc29d85430666 0x1f8c3f283390da2)) (q (w 0xb443ed8335011a 0xcdc19c813a811b 0x1b3c34582688277 0x1b4435b897484d3) (w 0xce419a87e505a3 0x1f12046c08d0fce 0x8ac3ef802104d2 0xce455486cc84d3))) (q (q (w 0x55a1e7c269066e 0x197444183311662 0x159e03386988887 0x117e1b3845f09c5) (w 0x4ee3f5813b04d1 0xcec55682d10fcd 0x9a419c83350fca 0x2343d787970362)) (q (w 0xacc5e2413b8276 0x76c12082a90436 0x229432983cf0336 0xccc3f283bd0dea) (w 0x1ebc3cb8339066a 0x4ec3f187c5011a 0x171458a408d84d2 0x1be446586b30912)))))) (q (q (q (q (q (w 0xcdc19c83350d9a 0x9a404685c10fbe 0xa9c09b8576811b 0x4ee22b836e826f) (w 0x9a6039811b02a9 0xa9e0a9884b0659 0xb463988a7f0fd9 0x552199c22f1481)) (q (w 0x943ea433590a6 0xce6103823e866f 0x22a1b7c0670ecd 0x3121e7c3c107e2) (w 0x3c449840c58852 0x126421885da8913 0x13ac26688a50716 0x2fa43ea44e3800a))) (q (q (w 0x30922b6c7bf107e 0x16ba2e4c80701c6 0x2ff43bf45118a22 0x27b22f5c17502f6) (w 0x288c5d445f5811a 0xd6c5cf81a08bf7 0x12ec28e435b869a 0xd6c2ee85d90d56)) (q (w 0x26cc2fd819b09ee 0x54a1adc08d0136 0x31220a9c2991186 0x11bc60b44bb8ade) (w 0x7144c782f089ef 0x197407d80b7121a 0x1f5441187870bae 0x23622ecc08d0ebe)))) (q (q (q (w 0x2b943af45fd81f6 0x2ffc48f45ff8faa 0x17bc12381f3038a 0x1e8c20585fd016e) (w 0x208c3c386cf0db6 0x274c07d875f0faa 0x26c11580b7811a 0x48e091812b0212)) (q (w 0x30dc0af85cd0e39 0x2afc3d1415f8ebe 0x83207dc7d501f6 0x964056816b0956) (w 0x5b41c445fd8246 0x2b40c688d90566 0x63600280091516 0x301c0d28ab70445))) (q (q (w 0x17f46248bdb031a 0x1f5412080fb0612 0x1d7a07dc08704b2 0x1c743fb87d5058a) (w 0x141c4816d02b6 0x5ac56e875e831b 0x57c56e416b82b6 0xc406c81a58ebe)) (q (w 0x2b4120816b020e 0xc600280091516 0x2b4120818d01c6 0x1f5400280091516) (w 0x9ec0c7827d0f7e 0x201c07d822b04ca 0x1f541a881fe81b3 0x3ee06c88070456))))) (q (q (q (w 0x17d414f8a1307a1 0x20fc2a48537165e 0x174432785d30b2a 0x2a2c41187870136) (w 0x77c18480050012 0x2cba0b5c8370faa 0x132423e815b10b6 0xe741d7833f068a)) (q (w 0xc240b5849b0932 0x1b3c37486750dde 0x2a2c1208123077a 0x1f5405d80050012) (w 0x36440387f70456 0x2d3206cc08701f6 0xcec06580871406 0x8ac14783c709d6))) (w 0x3ee00280091516 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,15906488491),(3,810744151738220686),(5,98967590600843),(6,98967590600851),(7,80273610948714),(13,93702598165047054264844328),(14,1941675),(15,14429650968),(16,1532018),(17,62569475050789542951002254),(18,1080966727188471920),(19,14362787926),(21,8892371076209278574706),(23,9150517408498885935224),(24,326707463674034158522907218046096800964630),(25,900811744359817350),(28,409875399947059229),(29,18777171072752013622035723504652124177),(32,1288072925815160849),(36,71333560143779537324466315),(37,1116995523670302840),(38,8486484176278274039822),(39,50031738748950),(42,981898531509198990),(43,936862535705043083),(44,126453501706273),(46,85767141728284),(48,72845455256526777952116878),(49,86321931624589),(53,11437526309087280939033),(55,9150620991290315456632),(59,193138594659002634868287946758),(61,131953543487632),(63,1040445877024596103),(66,6899897515923695812641),(67,174),(69,10201727009),(70,67),(71,1121499123901980838),(72,175933739171872),(73,74962256293718157952106630),(75,108203325485551235583762470),(78,10552798648846000529427),(81,50032745381907),(83,1116994970223255607),(88,69823509827029160740732951),(91,72542412068297941740371986),(92,56826191963904516446953612),(95,522480784801194013),(98,64987621918987124745617555),(100,297140067983796383705364447264),(101,8523413677836462268531),(102,296761785104262134830914751935056557793395),(108,4949502220706449324183365730066544),(109,14351864157160289263626),(114,118477903405421912725274630),(116,64987511238522682488291475),(118,968367938397724810),(123,117657945956491),(125,4868320587600971598922580619321456),(127,3189129079498663883898924197570814065460264966),(128,73751411801025943633666201),(129,58829979639837),(133,14698119201),(134,11879637135),(137,1040432681274695731),(143,72846304045475188767637681),(145,1080984317495238768),(151,8043591158639566749851),(152,481935193209544730),(153,14228791503),(155,9187320822454533054599),(156,1117024664419123305),(157,8043735295270669844679),(158,6863013053118949515321),(159,55497297290311987246705503494408912910),(167,6973711529761297465501),(168,11409866801),(169,2066283061724913549334),(170,157232310468622),(171,157232310435854),(172,157231907782670),(174,16711385121),(175,1080984317562060833),(180,32989040033817),(190,91819019944070),(191,61146921975065661993044060364001869858),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,9187564043226314358990),(196,95117554827398),(197,99515601338502),(200,7932937721842857205875),(202,157240565883023),(203,792376530062711697818893344800),(204,194621209362531),(208,14362820694),(209,1324114368224616454),(210,72543629553405153746763798),(211,96218610016391),(213,13892706439),(214,1040455771018895529),(215,136349173612577),(218,1630365194696343594),(219,486447589735653418),(220,981902925864427635),(221,1116992773347549288),(222,544997682620997665),(225,7302553858654636807934968194465862),(227,12215099446),(229,544998784414605372),(230,102266997956777),(235,1277985),(236,9150666051479267647654),(240,544998783407841367),(241,32040223802813787805122570),(244,11878760480),(245,517946396499173398),(246,517946396431818774),(247,102266125508746),(250,837753096796110872),(252,963203791195364248659031146513),(254,1414190210337841178),(255,72542264476330953554747414),(256,103915594293390),(257,3959881760),(258,136353871740985),(260,7453281838030795161739),(261,1121528813870252205),(262,66497783078335928956305556),(263,9150670554526656102568),(264,126454038577185),(267,172629432950834),(270,792729752825872427),(275,7583784977),(277,1794162),(284,1558295504352829451),(286,12765628834200420999227),(290,72845455400665603111321632),(292,136123914096138964260731154650879536218118),(296,11289668611578937106450),(297,931042135182645058132356423741),(298,282270278373146871828672757766),(301,9187564036076602826866),(304,13893034119),(305,100617327632498),(306,837769598330101875),(307,819754100241612915),(308,1288079526508888075),(312,66524144861216),(315,109412029935226482185691215),(316,1540294300586926102),(318,851282596369686643),(323,968387731620257906),(330,104584702257691367991533587),(333,1396207699544703031),(336,11806997156854105505824),(337,393245),(339,270246766115504150),(350,11437526317883373985814),(357,614054529363309102598229131288),(360,10552501493742019657754),(363,104576326629737570555781146),(364,1121498023584948377),(365,1085495067438080145),(366,61057211016662830317445259),(367,136351858475160),(368,3449203),(372,74961444560407829555708056),(376,145657469730896578290034604044681839067154),(377,32438948806682),(389,11585073224685896048666),(390,19940712114008344720112716849116217378),(392,1117010917302673523),(393,927841588460568591),(395,12214755382),(400,136903560445975),(403,1099004767009914994),(405,136355885252723),(409,7583760401),(410,252227969559511054),(411,1080964527627829306),(412,1080967826297389200),(413,1859699),(414,8892371099300633370793),(417,16174522521),(419,1035941726299537547),(420,614090803558139171936910303347),(421,14228750536),(429,147288728401004914943660380073328795426567619941200019523956252682),(430,11437499272096421175334),(431,117112149532786),(432,119857237147681),(434,1121523315976626377),(437,1040455772629491847),(438,1040455773166362759),(439,80273610948623),(440,8486470663288824971398),(442,981902380739747955),(444,13208332681419567013961),(445,8560329705974331482318),(446,121509995208846),(447,74962293196215708481609896),(448,1121528813870252208),(449,102266795655222),(450,576949579437753854169768378502),(451,916145150349553544317935140914),(454,2028466291749516073564784185065478),(457,517972787127312463),(458,12175256455500821782538),(465,12214255649),(467,14631256179),(468,136905641074802),(469,1612345298024603689),(472,1121528813198770333),(473,72845418403579824480551057),(474,960749673774033640112840310822),(475,1085497268072366281),(478,413),(479,932341891634405515),(480,10470228001),(484,6863013045421294633075),(485,1504246261309063238),(486,75264487744095128156168307),(487,14429650977),(488,1504245711217672206),(489,13355951674954057736271),(491,8892267494516890919078),(493,100617260679225),(494,932347389729431687),(504,14429692049),(505,940900323176949429703350386746),(507,8486344547104082747565),(508,10200997911),(509,132505044336838),(510,132505044328590),(511,116562259992721),(515,175934276067360),(516,837753097467387927),(517,32989308600346),(518,14228791441),(522,517967839459205205),(523,1080930438875078768),(527,9150670554527729844392),(528,16443146355),(529,12470512451469814947858),(530,12415533088),(531,9150670554527931392200),(534,75264487744095128089059443),(535,113259361976353),(537,481935743770918971),(538,1117024656701653048),(539,14430077081),(540,111834788980404120722473010),(541,118211393192086),(542,132505044336782),(544,968388832742522994),(545,15975668589030485000214),(546,10470162465),(547,132505111232672),(548,856720401243530424248489656346),(550,1441218405239021600),(551,569518312461471699435135221875),(552,188022327492630),(553,188022327394326),(554,1540278906820018198),(556,47834259308566),(557,136355885195379),(559,127008023109774),(560,16711868620),(561,1761484),(565,1044962122311319758),(566,206723823378548),(569,1117005965138223182),(576,11806181950341070929942),(577,299616854535348407794569404456),(578,30239925518358),(580,8523382168583600005267),(581,12765664862997775097882),(582,1558296054712582170),(583,1558295504352788506),(585,65894058065304357844549654),(587,6863013051470286495859),(591,117659958435863),(593,9150666051479267770566),(594,1441278886632972320),(595,14832853192),(596,136905372688544),(598,121510733349021),(599,9187564043223428407410),(600,12618694442787824951318),(602,119860928594035),(603,104584701487576381735493665),(604,12765628834750780792858),(605,1080950232500273185),(606,8523364149785433104498),(607,1414180314800414770),(608,11807033199947459985440),(610,12322934004626561294353),(615,194620672491619),(616,224308023345251),(617,916148173106842457456457416754),(618,16174973137),(619,111834013960417611940257874),(620,1288077325875019802),(622,1666451723256750181),(625,36558212244342111552862467683999604778),(626,2040012),(627,9150566911256583331915),(628,1671321),(633,9596829722),(634,1612416770911297606),(635,8855477611153751400601),(636,132505916858528),(640,72846340857894143169798311),(641,132505916833952),(647,32989040082969),(648,1693419988130259017),(649,3959816224),(650,1040449725315334286),(651,113647919167146770964578360),(652,517976086736068650),(653,810745251450986635),(654,891425031574052344718489354278),(656,16175128777),(657,98968060395688),(659,1121523315976298665),(660,8486322025257252208655),(661,1121528812326477993),(662,118211661652110),(663,1085466478256726191),(664,517973337956999210),(665,9150666051479267508390),(666,8486430078658799058986),(668,69521277926230652866912298),(675,886401642377635721902182555727),(678,66497856869814173953056908),(679,132505379938511),(680,277331515939561726010775109666),(682,14832722120),(683,810744701695393960),(687,7895724435785864929359),(688,1657386792527667271),(690,842273747646120104),(691,644045536261046294),(692,16711917725),(694,96723216235197071279128608),(695,10537345169),(699,98967590625448),(700,481935193746874447),(701,1085495067773624465),(705,916150590515426508145647042576),(707,981868289771388985),(708,104580127140965141401460814),(709,14832820381),(710,8855405529915917942896),(712,14832697501),(713,13892788369),(716,98967926169768),(718,136903090479249),(719,16711393425),(720,6863013053119621095596),(722,98967590600871),(723,136904768463029),(724,72844680538322124993282214),(726,113811198779537),(734,9187564043223227007144),(735,74962293209700666021634190),(737,120960171901081),(739,136905372696736),(740,8855400988930277597239),(741,1116978477213294620),(742,14698094737),(746,47830903504921),(747,432),(748,4868238865723254580755405595680786),(749,8486466158039661658246),(750,14499438098204019736582),(751,1825580289944514897476308764278790),(752,14315123789751604543522),(753,132505379897520),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,1612415116274950179),(758,3481969),(759,3514655),(760,3547451),(761,132506654736553),(762,2028456387322359838346022978994186),(763,837768498281513018),(764,119859250954267),(765,6863017558367844589683),(767,72542412068297941740609561),(769,3547417),(770,932341891634348167),(773,3383583),(776,2914918868503589240846),(777,1121528813870358736),(778,43432856993809),(779,277328793864097631546246447120),(780,62871780058454819286024214),(781,14794739135668052885538),(782,3187043),(783,10884029392041627942946),(784,7600900817820719300686),(785,30225285546889652440727562),(789,19949416044135956002979846),(791,15089945614031377539106),(792,9187564032779745624237),(793,282280554095039643588122443794),(795,6899875013319594303622),(797,3383607),(798,3039543),(799,3449143),(800,26297162157928486757777430),(801,3547447),(803,157235464585233),(804,3416379),(805,9150670554527931400392),(806,837748700830187535),(808,1035926881885814886),(810,50583642456090),(814,3547457),(816,8043699262072315584653),(818,435578046347533668746836626380672511188998),(820,15052993570294320398402),(821,64986515114354248252702858),(823,12212194965348715659298),(824,157240296472590),(825,3481935),(826,3514703),(830,3383639),(832,3449175),(833,3514711),(835,571983612963129055019895357466),(837,3514715),(838,2147663886),(840,981898527481847823),(841,1080944184179867760),(842,810742502202245148),(844,252227969559478286),(847,3221487645),(848,2066283061724913516558),(849,3449191),(850,3481959),(851,8121114680),(854,1288061931168702486),(856,30790016974870),(857,3416427),(858,544983387359035417),(859,3481963),(862,64685206127272410331078795),(864,544999334170427496),(866,5839044663),(867,420),(868,3416435),(869,981898531508961418),(870,416),(871,428),(872,424),(873,517946946456313882),(875,113813212414112),(877,2147696662),(885,12322888955985366491143),(886,66528171753532),(887,3959832618),(888,62129588469840),(889,4026925088),(890,517972787932479526),(891,66528171884636),(892,63779392733266),(893,32438814507037),(894,136351656902713),(895,3948067152569081397327),(899,27808651550416138681237526),(907,132501688418337),(916,66528239034471),(946,842273746773524627),(947,80273879416966),(949,819735405792378934),(951,837749804301860922),(953,85769021268059),(954,131956093091898),(955,14315123807345938333762),(957,981864992377716826),(964,1116992773615460380),(966,100952906816085069752877070),(968,10551929466763845304337),(969,517970588104056911),(970,7626485627525553365354139798110242),(972,10552519497145680920590),(973,113810863341703),(974,175929981050912),(977,32989308665882),(978,175934275977248),(979,131953946189936),(996,72846303964405996891463822),(1016,508965587066945553),(1022,7261716725888061932480330596040783),(1058,196819561537571),(1059,1044962122311065775),(1060,113813011112078),(1061,2629919),(1062,62129588420650),(1063,1396163716999209010),(1064,1288079525166710806),(1066,3449209),(1067,6973711533059362496566),(1069,12415631392),(1070,517972787932512298),(1071,1693419988130340967),(1072,1035947773545725979),(1073,69823804902845401987997718),(1074,3288653839),(1078,594245071879327059109264850984),(1079,66528037625912),(1082,6715096760428146147345),(1083,15201202598604196544537),(1084,1121528813803233487),(1087,103371644061172647355605014),(1088,119860392173706),(1089,3547423),(1090,10552519497145680920598),(1091,708171223601909577270332014624),(1093,11806898094157930905656),(1094,6789226010846232313882),(1095,1288079525166710798),(1097,113812742217870),(1098,1396182408629731366),(1100,175925820325936),(1101,265743168031686678),(1102,1288077326143430681),(1106,58830449360938),(1107,4464630029825859649565),(1108,707150362641645626),(1109,50029926785038),(1110,72846267115957694573904048),(1114,11812552846),(1115,544998780857417760),(1116,4243016880121228558358),(1117,30239791300633),(1118,5839044630),(1119,1292580927314640918),(1120,391851654179455002),(1122,123314603015258981840576578),(1123,1040432131183337622),(1124,3416445),(1125,3416411),(1126,515045625596326953934933082138),(1127,136905372754129),(1128,16174686381),(1129,11812520078),(1130,8486322025807343861928),(1131,8597218666330316988586),(1132,4026990624),(1133,891425033308082321392344514600),(1134,14942272563556993163270),(1135,1288072926284922897),(1136,500915584819723041118006952914951292125218),(1137,8523382168583667310797),(1138,1044962120432017583),(1139,1040432130981970062),(1140,409860005442093070),(1141,127005942538416),(1143,10469851197),(1144,1085481321395232934),(1145,127005874397233),(1146,13208413754460270542886),(1147,1441278886632980512),(1148,74960263838165128617181336),(1149,932347939015483531),(1153,157239759601690),(1154,968375087236817043),(1155,1630414677014831202),(1156,10469851169),(1157,1441218408795824169),(1158,175925820325917),(1162,136346555850807),(1164,1666398390298755122),(1165,837765749099577482),(1166,11585073225236054728730),(1167,1288061931168702478),(1168,1558304301049831453),(1171,1441218404903419936),(1172,56630687948822),(1173,2213861520664204410902),(1174,9187564043223428407462),(1175,96218677321870),(1176,8523382168583599734931),(1178,1540294300318351379),(1179,1711429987989159996),(1182,1657386792460615728),(1184,118211594215559),(1190,1441182120080048145),(1194,1745010702),(1196,842273747645841542),(1197,1040432681274704047),(1199,13826056343),(1201,1288077324331466777),(1202,100617461899411),(1204,299615645351229325294250188834),(1207,1282431700738410423162823065898940926821285894),(1208,62129588371516),(1209,175925618802717),(1210,1630365194696540234),(1211,1121496924475826326),(1213,12618554831199376433222),(1214,96768768565387),(1215,1950106471165780006),(1217,8523229028602338467990),(1218,1040449725517127830),(1219,9150666051479267565703),(1220,1292580925569687590),(1221,3209985700644520198170),(1222,7637758287067730985106),(1225,1085494518957400233),(1228,6899911046515867697290),(1229,1040455772025577647),(1230,113260167282749),(1231,8043712753078981705863),(1232,517964540790104090),(1235,16174686377),(1237,1116994974383554617),(1238,819754099772031030),(1239,12765664862997775466522),(1241,116010826260627),(1243,8560329705974331457736),(1245,9187577558973266985127),(1246,132505916383377),(1247,100066027610166),(1249,247611886577249404253492232224),(1251,8855274888140710928435),(1253,10551947485560401297437),(1254,1121528814205984976),(1255,1825612478804273427330400673480719),(1257,131951865233441),(1258,175925820325920),(1259,127005875323022),(1260,792729753094414482),(1261,981899081869263046),(1263,11409866894),(1265,1012721393541574235948188811274),(1266,1842027227269890082),(1267,175925820260384),(1269,13892706443),(1271,113650834045438345538175001),(1272,12322888959833724805134),(1273,270242368068960270),(1274,16174686353),(1275,18777373906753686220848848909191364623),(1277,1711431087567896661),(1278,1012669108237898796818969673760),(1280,1666456668710273139),(1283,127558852821175),(1286,3758489632),(1287,127008761233513),(1288,1085481871889268902),(1290,1035927981263011974),(1294,127558852501670),(1296,1630361895557636173),(1299,103367400792108542871592982),(1301,1085463728873414798),(1302,8855279414832968810608),(1303,1085463729074946190),(1304,66524480462880),(1306,1035945575999725770),(1308,1445703312900284454),(1309,114363102224523),(1310,206716307136616),(1313,1288077325875019790),(1314,842269899086766219),(1315,132506722107595),(1316,1396182410777255974),(1317,10551947485560669921312),(1318,62129386946608),(1321,1338782651207984607975840436797446),(1323,66499000698578623949652111),(1326,1040455772629557383),(1328,1040449725315375251),(1329,1657386792527716369),(1330,1540294300586926150),(1332,1292624905967648790),(1333,837766299459616934),(1334,1085463728604979342),(1335,120960171901073),(1338,47832447057946),(1339,1040428282691272873),(1340,544755278406032920444406988938),(1347,113260167282721),(1349,98416425255046),(1351,136349911810081),(1352,1040432681274695830),(1354,1080983769819512859),(1355,63779258589244),(1356,1040455773166624934),(1357,968382784086392978),(1360,1040455770481967273),(1362,127008760782983),(1363,1693419988063158328),(1366,1121528813870399654),(1367,1049465171377447046),(1368,172627285393437),(1369,15436669079),(1370,13651113095330943262770),(1372,1657386792259280913),(1373,968374537145409671),(1374,708163969013839111175342243872),(1375,1080966175620202523),(1379,56826413423925238221193362),(1380,842269349062525062),(1381,132506721845420),(1382,8523413693231168536710),(1383,101716571013289),(1384,127008760971335),(1385,2312474499490454489182211777249312),(1386,2312442301262406305528384630046738),(1390,265739867953274902),(1392,136905372336297),(1393,1040445325121503367),(1395,1035927977571672118),(1396,842269348727054478),(1397,851283146326794409),(1399,120960037683341),(1400,1558308699096408093),(1401,1040455770549117063),(1402,96768768532615),(1403,842269349196734606),(1406,13577348635934797389872),(1409,1085494515534741673),(1410,7637780809464317075622),(1411,131957033459880),(1412,16108036281),(1413,113813010899089),(1415,377),(1416,96768768655499),(1417,968376736571383955),(1421,2434171436923296868801944423374882),(1424,9150670554525783654568),(1426,8523413690482456576143),(1428,50031738748942),(1429,409860005374984217),(1430,569518312424582741825109966982),(1431,75264635363083714307678358),(1437,13355924648408021327914),(1438,136905372786861),(1439,7600851288121161212048),(1440,12322933991431280402446),(1441,968375087236792473),(1446,74962256293718160435437736),(1449,72845455409661261185933454),(1451,30225396254380090508771338),(1453,1116992770998689846),(1454,102265722617994),(1461,79172421369905),(1462,199017712181283),(1465,968375087236792467),(1466,1040432681274720431),(1468,8080516174183870578843),(1470,11437499272096421175318),(1471,1121521114201645228),(1473,1540278906014588953),(1475,98967590600810),(1477,927840490828922958),(1478,119857236893723),(1483,963872585039691799),(1484,117659959230487),(1486,1396163716999208998),(1489,1819518574713471015),(1490,12282290311),(1492,6863017558368784269427),(1494,981886985562406939),(1497,8523413693231168536719),(1498,12550758539),(1499,14351864159359312551942),(1501,1116992772810154000),(1502,1396207697397170198),(1504,132506990280849),(1505,981868287690989591),(1507,14362001441),(1508,981884784526180375),(1510,1116994972370288697),(1511,981897980947316763),(1512,12282306727),(1513,1035948325181448397),(1514,828762946549137542),(1516,644047735284301846),(1517,113259563843727),(1518,1117024661197946937),(1520,1080983767806246939),(1521,11807033199944372977696),(1522,1288112511857721361),(1524,1441218405171912736),(1525,25233924197),(1526,111829881547431942942285874),(1527,96723216136065094663987232),(1528,12483526717),(1529,103916131229862),(1530,981902378725490711),(1532,8855473096552094556231),(1533,11409670183),(1536,131955220652110),(1537,1117005969499996217),(1539,1080962878159519856),(1541,931005871798895159290219675704),(1542,981883686357368922),(1544,1117012566838542363),(1547,9150666051479267893455),(1549,508965587872350237),(1551,343),(1552,72846304009446391815987376),(1553,981868287690743863),(1554,63228026216470),(1556,119856431841313),(1557,132503433461929),(1559,990912328840593562),(1563,1080949682677350433),(1566,3357663238225052041233),(1569,1035930176594927674),(1571,1932087675817869326),(1572,131951059927073),(1573,1085468127255666827),(1576,1288147151373549594),(1577,126454307012669),(1578,203417369329699),(1580,74962293182698311858643142),(1582,8597025012095827361942),(1584,136349643374625),(1586,109412029908202684592807978),(1587,1859771),(1588,113259898847265),(1591,86447051521488350125883479),(1592,409860005442093078),(1593,113811937222791),(1595,963884131992952971),(1596,113813011087499),(1597,8892172917275381571719),(1599,13892722831),(1600,13892812833),(1601,102265050824736),(1602,114859759302076631938990136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456284 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae2338bdd0869 0x36606c80fb0456 0x90449884670871 0x2a2c06c86cd0d92) (w 0x3ee11580050012 0xa745d1819f0bc9 0x63604680e3109e 0x26c05bcabf016d)) (q (w 0x295a162c22b04b3 0x2d34292891b095a 0x32c42381b11336 0x1cfa065c33b0012) (w 0xb5446c833f82ca 0x1b2421c8b2f0566 0xb1411580cb0d9a 0x9043ea8309010e))) (q (q (w 0x36400280091516 0x29aa1a8c0bb0246 0x312403d8a4314d2 0x64c07180670102) (w 0x22ec018873e8713 0x87c0cd8225047e 0x9ec0f783891236 0x994071818f0326)) (q (w 0x21c1a887bf04fa 0x1f5400482410456 0xc607d880701b2 0xd3448d819b0c81) (w 0x36607183e30b82 0x231c3ea87bf0496 0x19c24a85db0b82 0x10441158009000a)))) (q (q (q (w 0x2d421888070176 0x231c06c87be81f7 0x2400284950bb6 0x10c440380bb0822) (w 0x92c3ba40d9816a 0xf820f7c0d90456 0x5541a68c4907fe 0x66c17585ef0dea)) (q (w 0x20c448d84e30d9e 0x1efc4638025066e 0x124441b80d903de 0x2ec215822b0012) (w 0x9607d80b50246 0x1cfc4bb8417107d 0x133437c868d01ae 0x231c62488371062))) (q (q (w 0x201c05d84110456 0x20407d80b50862 0x312434640b5804a 0x38c012808101f6) (w 0x10c440380b50f7e 0x19243664025810e 0x1a342ce8c48816b 0x1b1c31f829d002e)) (q (w 0xadc15a85e1176e 0xa3c411878717ba 0x22e205dc08d0faa 0x77412580bb0976) (w 0x1cfa05dc7d5106e 0xbbc17680bb03da 0x8ac12580cf016a 0x22e205ac7d50612))))) (q (q (q (q (w 0x99205dc0d502ca 0x36611580310502 0x30439f82b90175 0x1f5411580b5017a) (w 0x48c012828f01b2 0x76c294891e816b 0x2ee36782f30bde 0x13dc40380e315b9)) (q (w 0x92c147833b0176 0x17fc39f875f0faa 0x1405a815f157e 0xf8a05ac0870456) (w 0xd34040821f120e 0x66c1ad86f50e3a 0xacc4468b050232 0x1bcc46c8225038a))) (q (q (w 0x133418488230f0e 0x20c43ea83bd0ca6 0x1b4435b86a5106e 0x2d43df82c50196) (w 0x8ac0918025010e 0x2d625d833e804b 0x962e082c5004a 0x170401882810841)) (q (w 0x133441b40318456 0x1fdc49488308177 0x6c419d8acc8197 0x35c01280ca81b3) (w 0x21c06c873f100e 0x32e1158025000a 0x50c10682831365 0x3040b684ab017a)))) (q (q (q (w 0x8ac091809b016e 0x32c07380310b82 0x18c5778a788197 0x3040b684ab0282) (w 0x1f5409181a50012 0x167c38e40638b82 0x1ad42f7883f0082 0x92c3fb80e30d9e)) (q (w 0x18c39f85ff0f7e 0x32c3df824b01c6 0x8ac2e087d5004a 0xf3c4ea4025900e) (w 0x2f45b980c10566 0x26c004858d016e 0x9421880310246 0x1f5411583bd0ca6))) (q (q (w 0x3540ff40418b82 0x2da031c7bf0e7e 0x10403180e90182 0x17043ea81230136) (w 0x9421880310456 0xc623c8590804b 0x1063678675027d 0x77c30e81991675)) (q (w 0x20dc1f485f50eee 0x24a41a784130082 0x1e1c13c845308a2 0x1b3c34187f71046) (w 0x23440a86d10d6e 0x13bc28288308083 0x2e0c0cd8509069a 0x20fc15f806b0b6a)))))) (q (q (q (q (q (w 0x1c741f8859f100e 0x58c36c86430d06 0x2cac1de85d70d9e 0x9440a80210faa) (w 0x1ae234880680c7 0x5040208a2d0fa9 0x13243fb83b900e2 0x1c7427484b30b86)) (q (w 0x304012809b000a 0x18c39f806b01c6 0x106031873f0ade 0x18e226884b1485) (w 0x201a018c0310b85 0x13241fa84630baa 0x940108a9502ca 0xb2406b82a68197))) (q (q (w 0x162c41f88070612 0x1f540b280cb0ad2 0x32e0128021152a 0xfc440380d7009d) (w 0x1c740388b2881b3 0x843ea80d901d3 0x9440a80cb0fee 0x1fda065c73f02ca)) (q (w 0x1c7447480710062 0x2054010856f0faa 0xca06cc0cb004a 0x41c156856f08f2) (w 0x39c0608263000a 0xacc25d80d88067 0x32c02087bf0066 0x35c14388068067)))) (q (q (q (w 0xc2461e82a70fee 0x1f5454a8025102a 0x1cfc0ad80250042 0xcc0b7871d02da) (w 0xc240b440418566 0x1efc01087d5152a 0x1cfc01280410183 0x1b6a020c03302da)) (q (w 0x9454a82ab019e 0x98c020803302b6 0x5b439f80c10f4e 0xe9c019c0250066) (w 0x5b40184041804a 0x1063d380408063 0x9440a84690b91 0x30601980410f7e))) (q (q (w 0x1043df83f91849 0x9440a80330182 0x2a5412581528183 0x1040b540cb8faa) (w 0x30440340338066 0x2f8436d40338066 0xcc4e980250066 0xfe4071806a8083)) (q (w 0xcc12c40418082 0x30602087bf0f4e 0x205427483a10071 0xcc03581d70ebe) (w 0xd3436b4039804a 0x842ec883680d7 0xe461b873f0136 0xcc060802517c2))))) (q (q (q (q (w 0x60468000804b 0x179a019c08d0bc9 0x2344f14039811a 0x36604686688183) (w 0x2372073c08d0bb9 0x23431540fb811a 0x4fe04687948247 0x2eda06dc08d01b5)) (q (w 0x2342ef4141811a 0x54e04682548287 0x25a20afc08d139d 0x2341784163811a) (w 0x5ae046824882d3 0x23120b6c08d1385 0x23403b41a5811a 0x77e046830c80ef))) (q (q (w 0x25ba0f6c08d0cc9 0x23452941ef811a 0x7e604681f883ff 0xea07fc08d01fd) (w 0x2b24043403b811a 0x8361d885c6811b 0x124a042c0090109 0x12d44c2421f85ca)) (q (w 0x95638b84448493 0x102a12cc497047d 0x23ec0434265821e 0x11142d683c084f3) (w 0x9f45f886f284fb 0xcb41178bba84fb 0x22fc26c42838de6 0x49c13e42ad81c6)))) (q (q (q (w 0x49e4be8225025a 0x21242538c2f0265 0x20c1cd812707be 0x1f4c5f4883a824f) (w 0x49c04341338f7a 0x9f60338670824f 0x48a100c201010d 0xe3c59d853b03ee)) (q (w 0x7de0d8892c8247 0x1afc0e4830311c1 0xef45268a0d0de6 0x16cc2be82988393) (w 0xdf426442bf8576 0x6c40408a6c858b 0x69c04342eb810e 0xc6416385e0834f))) (q (q (w 0x194c3ce86f3141a 0x35c38042ef877a 0x1f445cb8a2685e3 0x274a179c7cb0f8e) (w 0xa4c36d40b5816a 0x14540d042938f46 0x92c065898b019e 0x78a065ca950faa)) (q (w 0x7f42e941e3807e 0x4c0a141fd861e 0x4e01e80fd013a 0x1b3a04ec545036d) (w 0x1efa07ec355188e 0x260c5484143938e 0x13c03a81fe836f 0x1b3c2f782690d1a))))))) (q (q (q (q (q (q (w 0xc36472808683ff 0xc3e03a835907a1 0x1d4072c0e701c9 0x39e134888f10a2) (w 0x21a19fc5cb0ebd 0x86c043434f8aae 0x88c0e985988437 0x88e04381d38442)) (q (w 0x21a1a8c469079d 0xb740434237846e 0x2640ea803485bb 0x2e343694035812a) (w 0x2660b0874c812b 0x7aa020c0410d25 0x1c6a192c6d3064a 0xea4193435982ce))) (q (q (w 0x22c0188444864f 0xca61948afc86b7 0x2eea1becc850b61 0x14b422e438982ce) (w 0xe76071804e8737 0x6600b80190de9 0x10e02180451149 0xa721d0c0e30539)) (q (w 0x234431843a98496 0x7960f28086875f 0x143a1d8cc7b010d 0x4c52143b98612) (w 0x6c4043401389b2 0xf3e4c38086878f 0x206441d83930ff5 0xe4268837887a3)))) (q (q (q (w 0xafc2284379871a 0xafe42a863f0d02 0x21a021c04302a9 0x6a4043438d96ea) (w 0xfa629580868353 0xfd6612887f0fdd 0x21a209ca2f010d 0xcc312441791aa)) (q (w 0xb6a0d1c1a30843 0x38c1d442db8a3e 0x8d611a83f68753 0x1b34364814309a5) (w 0x205407483368287 0x1c4c11387ca81d3 0xee1f7803a866f 0x19241de8653032d))) (q (q (w 0xe4c3da41978d9a 0x2bc43a543f78f7a 0x21a215c1c70f6a 0x71c3a544319336) (w 0x111626c8448886b 0x3220e9c1d31521 0xc1c46c44498612 0x1ef422487be88a3)) (q (w 0x11e63db87690f5a 0x6a0efcb1b03bd 0x262452144918c3e 0x12565f5882a8927) (w 0x74e0d881b703a5 0x74a24bc2b31905 0x1b6c0aa80cf00ce 0x1a9a24cc6cf0bde))))) (q (q (q (q (w 0xfca256c7d9179a 0x2324256834317e2 0x24721f9c7d90d9a 0xfe2256c7c30612) (w 0x392259c1c70686 0x5e412783f70592 0x2fc425f809511b2 0x1d4039804f0966)) (q (w 0x12b436686491652 0x19c324808703a6 0x13c59486cd019e 0x12da04ac3f3023a) (w 0x132446586830936 0x95420786cd0d9e 0x2540ad8351178e 0x93e0678686812b))) (q (q (w 0xfce0d888f90055 0x1b6c358807502a5 0xfcc3d683f90d1a 0xd0c5e68a0d044a) (w 0x232c490879d0e9a 0x9a42eb865d0d9a 0x1f4c3ec86cf0bde 0x10d21f9c095010e)) (q (w 0x19e421180e31242 0x12e4051843f0002 0x74c099838f047a 0x33c0338075010e) (w 0xfcc08e804f1652 0x17bc32e8b6d04d2 0x1b3c2eb88cb0d66 0x1642000c0950d9a)))) (q (q (q (w 0x75c20784c90a42 0x6000815b04aa 0x25644583431791 0x1ed412582bb0d62) (w 0x8f62eb865d0f96 0x17e41a1858713a9 0x175c32e87cb0932 0xd0c39a43f3810e)) (q (w 0x12ce1b08165095b 0x8f625983f30479 0xfce2fc824f1109 0x226a25bc4070055) (w 0x12dc3da82bb012a 0x8f42eb865d010e 0x43e588190966 0x74c5ed83c88003))) (q (q (w 0x85c1598112812b 0x2144306864918e2 0x44e08e8309049e 0x2f3c11ec499010d) (w 0x44e0898086849f 0x1f1c3fd8be90f61 0x1f644d586a6896f 0x12fe46683e08977)) (q (w 0x54a268c1d3010d 0x1ac4034806d04de 0x1b646c868d0db6 0xc240898c0311b1) (w 0x239a137c0010f8e 0x1dbc041c08300aa 0xd9c25e808707ba 0x602269c3a704de)))))) (q (q (q (q (q (w 0x8944638b1104c6 0x19742218331019e 0x159c48d44e38362 0xf5e1eb86bd044a) (w 0x17dc1668b970802 0xacc0e6852111e2 0x1cb20e6c1b10056 0x73404342cd90ee)) (q (w 0x7361d3826f09a6 0xf744cd80830305 0x6de06781b68107 0xfea0e6c1130399) (w 0x26ac2008463048a 0x89419a44638fb2 0x11a461080670dfa 0x118c08e840108be))) (q (q (w 0x118e0e6826f06ce 0x10041fd824513b5 0x17e45f882a6848b 0x21dc33e8b82854f) (w 0xd3415383430e5a 0x26ac0718401048a 0x68413787d90f5a 0x12842194245839a)) (q (w 0xc243de81c70e96 0x9140e681a1073a 0x12f404141cd88c6 0x2f0c1eb408386ce) (w 0x68420085210686 0x194c30583f30106 0x6c401582b3065a 0x1fbc1d387cb0612)))) (q (q (q (w 0x20e0e68001010e 0x20c3da82bb0405 0x20e0e687cb1032 0x7366348343150d) (w 0x20c0e682eb04a9 0x1841d942458002 0x56c04380810476 0x73412281d7080a)) (q (w 0x604182550002 0x21c2c084cb0691 0x8f408b828f03fe 0xd2450088c680c3) (w 0x1e7403080cf010e 0x1b3432e86c90b1e 0x1db43e387d90bae 0xc5a030c1130002))) (q (q (w 0x12ec08e83090da6 0x12943e5406180c2 0x1ed2041c5d70cba 0x197404181ff97d2) (w 0x1843e588190bae 0x256c03d8ba880c3 0xccc04382b30362 0xd2211dc7d50e16)) (q (w 0x91600080870676 0x9be2eb865d0949 0x32c153c0671651 0x43df87d517ba) (w 0x29ba065c24500c2 0x1c1c2fc849b02de 0x68420c80e3055a 0xf8422f838b069a))))) (q (q (q (q (w 0x1c2c20180811616 0x1eb44d580870666 0x32e03082450196 0x117c0d08a4b062d) (w 0x175c594888300ce 0x32e12280610196 0x22e2156c3331029 0x1c4c040845f17ea)) (q (w 0x1ed415d8087055a 0x91406587cb1032 0x1162030c00100c2 0x135c20a80cf0bea) (w 0xd445e383490996 0xd5c53240cb810e 0x8e4267869b0066 0x1a2c1c981e1052a))) (q (q (w 0x175c36788830d06 0x10643b687c70fb2 0xa5411c80ca855b 0x1a0c2eb8883085e) (w 0xe9436686c918aa 0x1064367868b091e 0x4741a88bc71342 0xd2426581e08197)) (q (w 0x137406581af010e 0xab400086cd0d92 0x13ac0308351178e 0x30a42b787348197) (w 0x5940658361035f 0x47419240cb80c2 0xd445e380e3055a 0x206415d81ea83c3)))) (q (q (q (w 0xe8c07181e10f96 0xd445e384eb0196 0x164c39640cb80c2 0x18f42c141e18e16) (w 0xd445e3838916fa 0x12fa11cc3a30496 0x21c11c84030102 0xe8c07181e1023a)) (q (w 0x59c5e38419048a 0x32c030835102ca 0x30a42c987348473 0x1840b280cb0472) (w 0x38c22f81a080c3 0x32e594804f00ce 0x8f42eb865d0ad9 0x1f6211cc001152a))) (q (q (w 0x18bc17742458226 0x1e740cc869d0c3a 0x1f343e9838f12ea 0x13ac11e8b6d023a) (w 0x1acc12785d70cba 0x18411c86cd048a 0x37c21042458106 0x28c56a86b10036)) (q (w 0x11341c78229045a 0x1eb44d587d304e2 0x190c32e87cd0fb2 0x2db42eb888304d2) (w 0xf4a00dc6cd0d66 0x28c01c869d0332 0x2ca403a8133071e 0x19741348b6d0036)))))))) (q (q (q (q (q (q (q (w 0x1b3435985d71106 0x1f2c0ff88188037 0x7fe12285d70cba 0x19740ff801b096d) (w 0x13ac11c82450bae 0x44c3ea401b80c2 0x33c1f2861883ff 0x2a445ab8545127a)) (q (w 0xacc16182c70646 0xf7424c84e30236 0xef435f87d30f9a 0x21c2eb865d11ee) (w 0x18400d81ff0fb2 0x20e04181130002 0x28c0d08ad5109d 0x2c2c040838b08be))) (q (q (w 0x190c114822d0e16 0x9c446c8333010e 0x1eb44d587d50bae 0x43e6876d0fb2) (w 0x7fe041801b00c2 0x117a11cc0cb0f85 0x3740b44245854e 0x1ef43a5804f060e)) (q (w 0xb1c3db8769038e 0x13e08e82bb0586 0x32c0e384510e95 0x8e412281a1009e) (w 0x13e041801b03fe 0x2fd438980810a29 0x226c1998087019e 0x206440a87b50576)))) (q (q (q (w 0x6c041804f0f96 0x15bc396401b8002 0x59c0eb804f8e16 0x32e00d808382ca) (w 0x7fe630856f0e41 0x5941ac856f0e79 0x102c2418a968473 0x10bc18483d31216)) (q (w 0x1acc2eb865d023a 0x2fcc05c42458d9a 0x146c028805b01ee 0x88448d88e703a6) (w 0x98c15840518362 0x1f40ac8183019e 0x1440338bb300f2 0x13ac0d88239048a))) (q (q (w 0x175c441835102b6 0x32c08e80b503fe 0x6c03081d702ce 0x75c0d780870002) (w 0x87202dc01b02ca 0xc2444c840b044a 0x19c08e85d70cba 0xaec5ce819b010e)) (q (w 0x4744aa80b5014e 0x2f1c1d180e30196 0x16c1a885d70c86 0x75c0d780010036) (w 0x142000c01b02ca 0x56c1ad80870102 0x400d81d706a2 0x4742408b9c80a3))))) (q (q (q (q (w 0xe8c0718c290712 0x175c321865d178e 0x198401a405b86a2 0xf842c9802306c6) (w 0x100c585808100fe 0x75c0ad81e100b6 0x4028816502ce 0x252000c0870036)) (q (w 0xd24043401b8362 0xc0c11684908047 0x1d40b54035860a 0x1a34114822d00e6) (w 0x38c45c405182da 0x18607182be80b7 0x16e3a5878900b5 0x132203cc24d02bd))) (q (q (w 0x1f60ad8255081e 0x1c2a03fc247027d 0x2561d1838903d6 0x2fc437988f311b1) (w 0x1d8c1258ab08173 0x1132065c7d90f86 0x9bc3ec4035806a 0x2a64244817c827f)) (q (w 0x2f520acca5d024e 0x21c0afc1b10bf6 0x10dc204886282d7 0x24320e9c8e306ce) (w 0x194c08783070526 0x37c0ab421d877a 0xae01580868443 0x2e600084ab0171)))) (q (q (q (w 0x11a400f89ef09f1 0x8e61de86d90ca6 0x91603385bf010d 0x28f200dc01b010d) (w 0x26dc28483bd0db2 0x4fc29080b90472 0x8ac19d80230676 0x148425340b98002)) (q (w 0x8e6011813f80fa 0x8ac05c80010676 0x6dc1eb40b98002 0x57c159810505c6) (w 0x264c52e81270362 0x129c264833b02b2 0x2e420080010a42 0x8e419d8023010e))) (q (q (w 0x411580010676 0x173410e83128047 0x26ac37e8789123e 0x436788d90bde) (w 0x1f1a05ccbf10046 0x1a3436d876d00f2 0x1e609a81eb0d62 0xc5c1a186fd07f2)) (q (w 0x8c000847f0172 0x2fc40e580ca8173 0xfe423481a08197 0x29c15d807901c6) (w 0x15b409980cb062e 0xef42eb86530be2 0x8c000847f0172 0x5a203cc0010456)))))) (q (q (q (q (q (w 0x1edc3b4826d0142 0x43c10e8ab10d5a 0x23643798789038a 0x17c436785ef17e2) (w 0x180c00940b98bae 0xd0c371860f0e5a 0xc6c2d9806101c6 0x22dc2c781a117e2)) (q (w 0x1db43ec89ab03a6 0xc5c200833b08fe 0x4e01180790002 0x18637e83f91255) (w 0x16c1a6810f1181 0x11a41cb81a107b2 0x10045f8806109d2 0x418b80130496))) (q (q (w 0x22e202dc02300f2 0x16c1a186fd07f2 0x4e01183170026 0x1eb40e380b90f79) (w 0x8c25d405b8046 0x2f7415d80a680c3 0x38c030889b014f 0x4c60b81a100b6)) (q (w 0x8ac03c80230676 0x29403b40138002 0x1734396405b807a 0xe8c053809503d6) (w 0x2f1c071816702ca 0x4fc01183a306a2 0x22a009c0010026 0x8e0ad803114de)))) (q (q (q (w 0x600080130455 0x992009c5390a69 0x20342f04061860e 0xaba03cc11d0282) (w 0x23d40cd8865084a 0x1b1c351839b069a 0x28c03b409580ce 0x1b2c1f180370716)) (q (w 0xd2052c0670786 0x1eec12582710576 0x194c418881b0efe 0xd6363863f077a) (w 0x1ca2065c1410bc1 0x1f543e881358b1e 0x7742a5853c827f 0x7740fd853c82b3))) (q (q (w 0x1d6c1a1873a82bf 0xcc03481548363 0x7e406980d103da 0x3460c285e10c2e) (w 0x17bc03081e3123d 0xb0406840d38d9e 0xc2c16540d1838a 0x2e43b1828f021e)) (q (w 0x57c06887430686 0x17bc32985f10d66 0x175c36688d9038a 0x144c36783bd099a) (w 0x20d43ec883b0612 0x1564000882b0f1e 0x173c2a5861a82bf 0xd0c1288bf10c6a))))) (q (q (q (q (w 0x1f345e682bb058e 0x160405486a70eda 0x194c37482e10f3a 0x310c1de86c70df2) (w 0x362054c58f0fa6 0x17a40d08511082a 0x1c9439d801f099a 0x6de1de86d90e7a)) (q (w 0x15d20e9c7830aa1 0x1bac07241dd88da 0x1d44381811913e2 0x55404f81b10e8a) (w 0x2e4122868d123e 0x1b3c33a85ef0002 0xd0c207840107ca 0x7ec0db81d303ba))) (q (q (w 0x173c2a184df075a 0x71415d82c30592 0x1bb436c86e9044a 0x15641de851311b2) (w 0x57c05483090b1e 0x1584278409f8002 0x28842ca80d90a1a 0x13344b88a9713fa)) (q (w 0x1adc0e2883b0a8a 0x144c46c85ed0d4a 0x1f6441f83090da2 0x2a6415878f106a) (w 0x16ba06cc7290fa9 0x1542072c8310ab6 0x1b64072885f0f0e 0xeb446c82c3038a)))) (q (q (q (w 0x1ba42e781fb0dda 0x2a42c78309077a 0x10fc43640e58a26 0x20c426686f90a22) (w 0xeb40fd80e50a8a 0x1ba40e282c30b9e 0x144c46c86ed0db2 0x4fc184858f077a)) (q (w 0x27e000809f0152 0x1e8c050824702d1 0x67444a40a98db6 0x4fe159888c81cb) (w 0x176c1b980371101 0xf0c1ee80a500ee 0xe433d40a580ce 0x27c115415f8846))) (q (q (w 0x4fe09f88d882d3 0x13e41a184c70599 0xd0c20082cc833b 0x2a542c983368363) (w 0xc2409f41b78686 0x46c0cf815283a7 0x26ac26c8b9d109e 0x43e887cb0f5a)) (q (w 0xef40ce41dd813e 0x8bc1f8870a833b 0x67454a854515fa 0x1f443ec85f90b16) (w 0x6761de86bf0fa6 0x28c247849d02bd 0x1a2c039838f0972 0x1b3c2f78155002a))))))) (q (q (q (q (q (q (w 0x109c21e40738db6 0x28c04a87d48147 0x1cc3e384650882 0x1b6c0aa80cf00ce) (w 0x1f4c36785ef033a 0x1db43ec87d10f96 0x1ce225809f0002 0x236416484690e69)) (q (w 0x4fc184811d1032 0x1f52039c0730612 0x24a204ac1a50686 0x57e1c780fd029a) (w 0x1c2c29f838b1615 0x8a4116822f0c46 0x2a542a28afd010e 0x46c0af8bcf0362))) (q (q (w 0x1f2c3e686bf0bf2 0xef432987d90f3a 0x1d3401c809482bf 0x1bfc09882690af2) (w 0x258c396876d0f9a 0x10041fe80a28073 0x21c11780a4812b 0x2543ea854515fa)) (q (w 0x38403380390f8e 0x57c36d815501ba 0x1f643e887cb0fa6 0xef435f81a10eda) (w 0x2a5201cc6cf0bde 0x38403c83430452 0x17e428981c51252 0x1cd43ce87791022)))) (q (q (q (w 0xef432989d50592 0x6dc5e74079823a 0x2064164873500f2 0x194c4ea85f9023a) (w 0xe4184813f077a 0x1cc0d086cd0d66 0x2b5414c40398002 0x3942f04073857a)) (q (w 0x1cc06f80db02a6 0x1cb2039c11b022e 0x1cc36d80d508d2 0x26ac3ce844d0632) (w 0x1f643e887cb0f5a 0x1b1c31f87cd0eda 0xe400083bd0ca6 0x4745f74073813e))) (q (q (w 0x39c3da4079975a 0x28401f801500ee 0x102c0aa829302f2 0x1e443a86db0f46) (w 0xc244ea86fd01f2 0x1b3c2f7844b00e6 0xe41de86530266 0x1f643ce81dc802b)) (q (w 0x1e426c81c6807f 0x540d0803f0172 0x194c2f7863f0266 0xe41de86cf0d8e) (w 0x137c2e7401582d2 0x21fc5e7403989c2 0x1b3c3418bc7028e 0x1e4c3fd403f86a2))))) (q (q (q (q (w 0xd445e388351032 0x1de2b7821080e7 0x1e60b080590eb6 0x205204fc001002a) (w 0x1e4c050c4b3026a 0x1cc1a88bc7013e 0x1b02051c001002a 0x246424e850b00fe)) (q (w 0x10644d087f70b1e 0x1fbc3f98771039a 0xfc03980a30f8e 0xb841de86d9178e) (w 0x400a83510d8e 0x5940b381e0807f 0x1fc08e80a080ff 0x5400088611822))) (q (q (w 0xc4630407f807e 0x8c1e040a3951e 0x268424d815b0b86 0x1e40508351178e) (w 0x401f807f0146 0x52c494403f802a 0xe3c1a88bc701fa 0x21bc2e2832880f3)) (q (w 0x166c1be407f90be 0x1dc02c40a18586 0x3f44fb83ca80ef 0x7fa051c355091e) (w 0x29600a81d702ce 0xd5407e848708a9 0x2e40f08bce8173 0x2f1c0a38149023a)))) (q (q (q (w 0x1a0c04f816502ce 0x2e600a83510d9e 0x52c070837913e1 0x17ac03c89290722) (w 0x1b1c35186cf0cea 0x1e61a88bc70836 0xe2c03c8a350399 0x126c32a848d092a)) (q (w 0x75c12a840f137a 0x1b3c34583bd0db2 0x2e405a80d586a2 0x400a803f013e) (w 0x123403c865481bb 0xb4203cc6cf0d16 0x75c03c842f0ade 0x27c05c86cf0bde))) (q (q (w 0x400a8351007e 0xef436c86bf00fe 0x5404f80a501ba 0x137c129803880f3) (w 0x37403c80df89c2 0xef437486d90d7e 0x312203cc09f014a 0xd445e38c6f0b26)) (q (w 0xd4c362863281bb 0x85c0b181fd0142 0x106c02783091216 0x1ba436c86530caa) (w 0x21142eb85f1077a 0x1fc36386a30a16 0x1afc0b28167178e 0x37c1a883bd0db2)))))) (q (q (q (q (q (w 0x2e406a807901ba 0x27c01f81d7014a 0xef437486d90d7e 0x400a86cf0bde) (w 0x6f403f8162807f 0x13e1de86d90d7e 0x75c0b2803f035d 0x28ac043403f802a)) (q (w 0x1de03b810a80f3 0xc2401c804f0169 0x1ba45e385eb01b2 0xd4436386a3077a) (w 0x5408584ab00fa 0x2942c78001007e 0x1ca43fb404f813e 0x1f42c7809f009e))) (q (q (w 0xfc00a810b0956 0x8c01f822b014a 0xfc00a810b0956 0xfe19d8a06802b) (w 0x13e15b822d0661 0x241203ec0750441 0x742b8407f859e 0x8c40a0862c813f)) (q (w 0x27540ac813f038a 0x20dc26683090a26 0x2861de86530f0e 0x2754266815901a1) (w 0x236c15740a58a26 0x1a3406080cf0d5e 0x1b1c35186cf0bde 0x21940a083b48173)))) (q (q (q (w 0xeac08c80b90032 0x2754266813f0566 0x1dc43fa83090a26 0x1b1c35183bd0ca6) (w 0x216c15540198ab2 0x10442c2824105ce 0x1a340aa80cf06e2 0x1b1c17086cf0bde)) (q (w 0x34640f81968173 0x5dc0bd884d0f05 0xad40f980ca81ab 0x275437786d3056e) (w 0x1e1c411816d0612 0x17bc03e83bd0ca6 0x68a06cc24b0d9e 0x1c2a06ec1c102ea))) (q (q (w 0x37414e40df8b3e 0x5c1258b7d022a 0x8ac5d6403d807a 0x10140408b5281bb) (w 0x3962c78c0a8103 0x1f443e58a270f8d 0x1fec2c78ab481cf 0x19c5fd40f98fe6)) (q (w 0x1c2c1f786f081fb 0xfbc1e541158f8e 0x1c2c1c783d309da 0x1f2c3e387d3022a) (w 0xc419f41158faa 0x24e0c18092822f 0x21a08dc1b3010d 0x85404341338432))))) (q (q (q (q (w 0x5061198086826b 0x21a0a4c213010d 0x1af4043415383ce 0x58e497808682bf) (w 0x21a0b4ca77010d 0x2764043416d95d2 0x5e6567808682ef 0x21a0c1cabb010d)) (q (w 0x2bac04341979616 0x68e57a8086833b 0x21a0d7c385010d 0x2bdc04341b196f2) (w 0x6de5a680868367 0x21a0decc4b010d 0x15ec04341c18c6e 0x7762938086839b))) (q (q (w 0x21a0f0c36d010d 0x235c04341e38cd6 0x7ae4cc808683cf 0x21a003c007010d) (w 0x231c043414f829e 0x7e6581808683db 0x21a0fdcae3010d 0x16a404341fd8b42)) (q (w 0x846522808683ff 0x21a109c98d010d 0x2a8404342158a5e 0x88619e80868433) (w 0x21a118caf3010d 0x1bc04342338c0a 0x12e025808680df 0x21a017c02f010d)))) (q (q (q (w 0xdac04340b18162 0x8d611a80868473 0x21a122c3bf010d 0x964043424f8886) (w 0x7de0fb808684a3 0x21a129c2db010d 0x20404340e981d2 0x96627180868103)) (q (w 0x21a132cb3f010d 0xd445e340878322 0x9be11288d28323 0x290c427819f00b5) (w 0x1f443ea833309b2 0x5d42eb86431106 0x1db43e687d515a6 0x138426d858080b7))) (q (q (w 0x5c0ba80ca854f 0x5e52183a909b2 0x26604c816701bd 0x20206fc5690045) (w 0x143c396408193ea 0x3fc385831b0b9a 0x38c03e893511be 0x1b3c34185d71106)) (q (w 0x124203ec47f0eda 0xc1418181bf02ea 0x190c46c8a0d06ba 0x1b1c17082a70bae) (w 0x37c64040ff8496 0x63408c832481bf 0x190c07183a902ea 0x56412581910bae))))))))) (q (q (q (q (q (q (q (q (w 0x10742c086cd0d66 0x1b1c17084cd0b0a 0x20d20bac1910496 0xc545ab4035806a) (w 0xad41148622831b 0x11c0c688d90de6 0x1f54027851912ea 0x1f343e88c430fa6)) (q (w 0x1b3435983bd0ca6 0x2ee05d8830808f 0x87439d80310eb5 0x9a0dfc0ff0572) (w 0x165c00f8017802e 0x220c14783b902b2 0x1b3435985d70c86 0x1b1c1708581054e))) (q (q (w 0x8a400b42ad8496 0xa0c37982b508de 0xc42e68bf111b2 0x175c3218883051e) (w 0x1b1c170824b054e 0xab41de8653009e 0x13341de8653009e 0x4406586d2802f)) (q (w 0x27540ac8597038a 0x1e1c28980410612 0x6fc2668581002e 0x1b3435983bd0ca6) (w 0x1b1c170824b054e 0x4602380d1024e 0xd40288467093d 0x5ec05d84cd0fe6)))) (q (q (q (w 0xb8412582a7051e 0x11ec15640178d8e 0x5c1de8653009e 0x3643fb401781a2) (w 0x440238015002e 0x5e23380268023 0x16743aa403597da 0xd440a8337043a)) (q (w 0x1b1c17081bf002a 0xa3c008824b01a2 0x17ac0284035808e 0xa3c013838701c6) (w 0xb8412582a70d46 0x119c00a40518d8e 0x4401a80510197 0x119c2b64035808e))) (q (q (w 0xa3c00880350286 0x392008c3bd0ca6 0xa3c04c87d91356 0xd600883bd0db2) (w 0x1c6a023c0df0029 0x14648481670b3e 0x54028817500ed 0x204203bc011006a)) (q (w 0x644028839302ea 0x11c1258387002a 0xd4401a86c705c2 0x1362008c01100ee) (w 0xea40718a43007a 0xae423d872c806b 0x320c2ce870a807b 0x1f5400a803d0666))))) (q (q (q (q (w 0xd3450786f080ef 0x1f42fc4099878a 0x298c385859f0132 0x290c26c80770f8e) (w 0x151400a80cb004e 0xcec14787d30faa 0x220c1de86bf0022 0xd401340778bae)) (q (w 0xae423d801e806b 0x1dc000803501fe 0x220c00884eb051e 0x4201ac5d70c86) (w 0x103404540018002 0x126c264847b08e2 0x14405a8309126e 0xd40ad80830002))) (q (q (w 0xcca000c3bd0dd2 0x1f541f8870b007a 0xf0c01e805a8023 0x3245f88011004e) (w 0x543e6876d0b56 0xa3c00087d30faa 0xd449487c6806b 0x1f44008802701c6)) (q (w 0x16ac0648bf1051e 0x1f543e6876d002a 0x632008c7d30002 0x25d429e84d9008a) (w 0x13ac0658199004e 0x1b3c2f785450022 0x1a7414786cd0d66 0x542d580c913ca)))) (q (q (q (w 0x1db43e687d30002 0x1f541de8653009e 0x29c4ea40118106 0x4414783bd0ca6) (w 0x1122022c47b006b 0xe439e873f0e4a 0x1ba402283090772 0x4401a85ab077a)) (q (w 0xc8435840358002 0x2a5c0ef82750486 0x14418485450072 0x542d580b501aa) (w 0x414786cd1192 0x601a83510022 0x242008c3630695 0x1a402140358ca6))) (q (q (w 0x1ac201cc5d71106 0x67c01980db049a 0x6142f086af0a3a 0xcb418a831913ca) (w 0x1b1c35183bd0ca6 0x76c57084168067 0x10e28986ef044a 0x1c2c4a680390065)) (q (w 0xcb45f8820d02de 0xef432980010ab2 0x16ac3e987cd0eda 0x310c3e8803d002a) (w 0x10c00a4033802a 0xcc1258001051e 0xd82021c0830067 0x95410b859f0952)))))) (q (q (q (q (q (w 0x175c2f88001002a 0x10c125803302b6 0xfe4036870a8067 0x2fc4106834302de) (w 0x194c0198001065a 0x5401e8015077a 0xce019822a807b 0x47401984ad0ea9)) (q (w 0xc241dc89d50526 0xef43298001043a 0x83400a4033807a 0x4019815b03ae) (w 0x103c4fa84468067 0x11ec15c81f4807b 0x2cf45658225141a 0x401980150a3e))) (q (q (w 0x233c200837a8087 0x56c1a885c70c26 0xcc00a851f0086 0x14041c040018002) (w 0x119c0c340338a3e 0xcdc40a40438676 0x1160338c7f1652 0x144a027c3ab0151)) (q (w 0x16ac23c405b96d6 0x9140fe4069802a 0x1de000831680db 0x3dc128847507fd) (w 0x2d7446981531476 0xcec54c84d113ae 0xacc101407d878e 0x31fc4f5823b02d6)))) (q (q (q (w 0x1f603b826100fa 0x7cc116826d01a5 0x18437987a311b2 0x13c2030c10f060e) (w 0xe2c1a6853b0ab6 0x1c240cb8c7f1126 0x1bec35186b3045e 0x1eec26686c70d9a)) (q (w 0x1ef403481c70e96 0x1a600087ad0f7e 0xe9c2338bd309c9 0x2cb43654083802a) (w 0x2441cc84e48123 0x8ac63980cb0bb6 0x2660348083002a 0x6040be83db11d1))) (q (q (w 0x31cc143877b0ede 0x29e4f580670456 0x1a343cc8031172d 0x29c02285d71106) (w 0x20c115809900ce 0x2a2022c04700d2 0x1da43d686f3045a 0x16ac23c80010f6e)) (q (w 0xc1c3df8015021e 0x1ef43d681c70e96 0x223c5e140698002 0x1f400a409982ae) (w 0xc8c0bf407d808a 0x96435f8319062a 0x175c1de85450192 0x1db43e687d30faa))))) (q (q (q (q (w 0x11ec07b40a789d6 0x2a61e384d116ba 0x98c11780b113e5 0xc2440a877b0e26) (w 0x19c63f89eb0226 0x1f411580a70152 0x11400a85ab08ce 0x116023806918e6)) (q (w 0x15241ca82470cdd 0x564298854105da 0x1f40ed841680fb 0x714112811d15c2) (w 0x1acc4f3830910ea 0xe432983830be2 0x2b9c1de85d70d9a 0x1ef43db87690f5a))) (q (q (w 0xe600a80010f76 0x1c2401c80dd10e9 0x1eb402283c30102 0x5ca01cc0010f7a) (w 0x11c4309850308f6 0x541298401038e 0xe601c8001008a 0x1b203ecb970d19)) (q (w 0x1140de800b11a2 0x244143876680db 0x29e1af83268103 0x153c1d783e90019) (w 0x8ac12d8263014e 0x1dbc594877a814f 0x1b40408067014e 0x54130822b04b6)))) (q (q (q (w 0x1b601c80450106 0x11400a833b1559 0x20601c806d078e 0xc3411183d50415) (w 0x147c0fb8aad16fe 0xf1c040802b002a 0xae022803900da 0xaa01cc4010589)) (q (w 0x15c008402b808e 0x1b02008c3ff07c2 0x142c2a384731802 0x13a022c6d10d4a) (w 0x243418386a5099a 0x1b443298061021e 0x71c3dd83bd0e96 0x43d687690f6e))) (q (q (w 0x207c030875c808f 0x15e1f88718809f 0x1c2c2e68b971251 0xac3b687c70076) (w 0x2af201dc47f0342 0xaba036c02b0b9a 0x33c4944081892e 0x1bd40cd80810107)) (q (w 0x167c027806d06aa 0x13e02385d71106 0xaba036c2270e1d 0x1c6c37a819b080e) (w 0xac0368355098a 0x175c32e86d10ce6 0x13c015806d0106 0x11c06581a10076))))))) (q (q (q (q (q (q (w 0x1734443403b802a 0xddc0e4404f8b3e 0x1c41f78ab91682 0x1fcc0278719045e) (w 0x16ac01d87d10efe 0x220c36886730bda 0xac00a80cb0bae 0x25dc21682ae8077)) (q (w 0x39c0678b9705aa 0xac36786830342 0x2e345f8813e80db 0x5402380818b3e) (w 0x4740e940838076 0x11c0368083066e 0xee01d80150196 0x2e403a80710141))) (q (q (w 0x20c43fb87d5010e 0x2ec01586d10d6e 0x11e01d80010f7e 0x167c1e48be50e39) (w 0x24d437a80b70336 0x20dc02381a117f2 0x1efc41887f7004a 0x1a0c2eb88830002)) (q (w 0x54015803b0d9e 0x182023c22b0077 0x1ed45d6874b0262 0x1edc3df81c70f62) (w 0x11c01580010f5a 0x17e41f380a280c3 0x1f4c2cf838f0dfe 0x1db43e687c70f96)))) (q (q (q (w 0x1a2c36886730056 0x11c040406d8d9e 0x684036808180c2 0x1b6023801508ce) (w 0x35411387150891 0x1adc036811500b6 0x11c01586d10ce6 0x16e01d80150b56)) (q (w 0x1f543fb808101d1 0x11c015801500b6 0x1124417404780c2 0x1dfc40d80150b56) (w 0xec02388310fa2 0x11e2cf8bf08077 0x89403d813d1419 0xf1c015801b04ca))) (q (q (w 0x1fc200dc03b00d2 0x1f1c38587d3045e 0x23dc02383090056 0x5403483bd0ca6) (w 0x167c00d40478076 0x8f454a8abf0456 0x11c00a80690076 0x3ac5d282ae8037)) (q (w 0x11e2cf815c8077 0x6c00a847b0115 0x6e00d8015008e 0x1caa023c47b0029) (w 0x1eb40e3874b113a 0x643f9405b8002 0x68400d802b0f8e 0x186326807c8033))))) (q (q (q (q (w 0x1c6438a80a50e35 0x220c1de86530e02 0xfb40e140698bae 0x27c41aa86af099a) (w 0x1cec06087370e7a 0x191c46f811901ae 0x1564030806900e2 0x1acc2eb88830036)) (q (w 0x1a942f586730d9a 0x2842034c1a10da2 0x103c2b9835509ea 0x1a9403489f5009e) (w 0x220c02d80190da2 0x16ac00d81a10bae 0x68401582f2809f 0x1b6178821e80d3))) (q (q (w 0x1e44fa80031781 0x264033807100da 0xac00c804f00d2 0x16c36786830b56) (w 0x6c0d085d71106 0xac5e782d08033 0x1842cf8884809f 0x1860238015172e)) (q (w 0x4fc036859f0bf1 0x18404c830900e2 0x16c00c822b009e 0x5401585d71106) (w 0x6606581a1008e 0x6c28f803f00ed 0x71a015c019002a 0xfa40b985bd095e)))) (q (q (q (w 0x2cf428f8001039a 0x27341dd85c708f6 0x6c23884d509ca 0x600c802b002a) (w 0x5612a815b0079 0xfd2000c01b0002 0x200cc6cf0d06 0x146441a401b85ca)) (q (w 0x4e448a8aa68057 0xef436c87bd1076 0xae015883e807f 0x2023c5c10001) (w 0x974000404f84ae 0x18618e800080b7 0x2034c2fb0001 0x4ac000406d825a))) (q (q (w 0x1e6094800080ef 0x203ec1250001 0x484000408185fa 0x21e17f80008107) (w 0x2010c0210001 0x794000409985ee 0x28e5da80008143 0x2052c2f90001)) (q (w 0xbd400040a784be 0x2c618f80008153 0x205bc01b1151 0x5b400040b984f2) (w 0x30654d80008177 0x2064c7650001 0x67400040cb943a 0x34e2b2800081a3)))))) (q (q (q (q (q (w 0x206ac01b0c45 0x6c400040d798ce 0x36e0d9800081b3 0x206ecb130001) (w 0x70400040e58c42 0x3a60f5800081cf 0x2075c14f0001 0x1e9c00040f790ae)) (q (w 0x23e047800081ff 0x2087c1ff0001 0x317400041138422 0x4661a38000822b) (w 0x208ec3b10001 0x12c000406f80de 0x21604280008097 0x2017c02f0001))) (q (q (w 0x8d4000408d811a 0x4964ac80008243 0x48a093c1370001 0x2b1c000401b8036) (w 0x48e0b180068003 0x23a094c1b51075 0x23a095c2d317a2 0x2d6c2bf412d885a)) (q (w 0xaec19a413795ce 0x48c4d680670273 0x8ca09ec9a7044a 0x250209fc1ab133e) (w 0x140dc88d3096a 0x72c22687be8287 0x25c44a87ba829f 0x56628c87ba82a7)))) (q (q (q (w 0x20ea0aec5450a71 0x4a609487fb09ce 0x1eec3da8c650f61 0x205463287f682c7) (w 0x1ff440a416b9062 0x5be20c816d8fde 0x2b2a0b9cc010a69 0x34a090c12103ce)) (q (w 0x4740c18143134e 0x1f4041818a823b 0x21c0d785a68287 0x24406980a318ee) (w 0x4ac63f80db000e 0x31fc06d400784c2 0x15dc167808e82eb 0x5ee09580a10266))) (q (q (w 0x49e05081270119 0xe3c266830f0035 0x1f0a0c1c2690037 0x204a0c3c7bb11ea) (w 0x4da0c6c8110a32 0x24420c80671486 0xb8436785ef004e 0xccc02b41378d8e)) (q (w 0x61c04b82bb18a6 0x9c202bc6d10d4a 0xd3402b819b04de 0x194c015814f00aa) (w 0x76c01f8159077a 0x22ac08b83f880af 0x56402b806702ae 0x63436785ef007e))))) (q (q (q (q (w 0x22aa02bc1db004a 0x15c09b409780ce 0x76c0468025031a 0x10aa02bc0470146) (w 0x9c01f802b04e2 0x4fc02a822506d2 0x1b3c34580570356 0xae05181db008e)) (q (w 0x100404a8135013d 0x1514009402b8056 0xac0ed8025007e 0x234a02bc08d008e) (w 0x27e5658b2103a2 0x16c14680c50655 0x3b406182b30602 0x130419886f30aee))) (q (q (w 0x28c0508225134e 0x6ea062c3bd0ca6 0x12c5ed803d02e2 0xf6565809f0a12) (w 0x300c5dd879102c5 0x3141988be3004e 0x15c01e822513ea 0x194c05081db011a)) (q (w 0x1adc36785ef077a 0xf6023802b0da2 0x5aa02bc18d1029 0x76c01f80130a8a) (w 0x1e22076c6d10d6e 0xcc41a181178d3e 0x4de1de86530982 0x2fd41f280e30f19)))) (q (q (q (w 0xc0608571004e 0x68c033802902ae 0x3b409b8225013e 0x17bc33a803d000a) (w 0x11c050802b0d9e 0xa64cf879a8007 0x13041988031022d 0x54c0cd821b044a)) (q (w 0xc0404382410872 0x194c037803f029e 0x1a942eb8643077a 0xc36382e10da2) (w 0x1eec13b87b48057 0x66c10d822504e2 0x90421c80f902a6 0xfc0a78301010e))) (q (q (w 0x1a9435b82e10056 0x1b4436386530c86 0x1bc02383bd0bae 0xc4451a402b8006) (w 0xf6200837f148e 0x71c3a583131155 0x269c01e82710f6a 0xac090822513ea)) (q (w 0xe023800300de 0x71c3a5831b065d 0x2fd408884348057 0x9c34681551486) (w 0x1ec201ec6cf0bde 0x71c3de874b1242 0xc01040ed8f6a 0x1c6c28c87188007)))))))) (q (q (q (q (q (q (w 0x20400140f98e3a 0x1ef40e587be822f 0xa450a41218f86 0x42427980298232) (w 0x45e02381170006 0x1b6c013846907f1 0xc084844501da 0x45c367868b0bde)) (q (w 0x73c10d4003808e 0xc010411783aa 0x17bc26c80ec8007 0x4de01386cf0d16) (w 0x31fc020851900b1 0x11541a680550356 0x1b3c07184190d06 0xe8c0c8803f00ae))) (q (q (w 0xe2020c1db0232 0x1042008447026a 0xe6001804702b6 0xe40148c7f06b5) (w 0xba2014c003008e 0x56c01180310986 0xa4010402386a2 0x5cc1c980568053)) (q (w 0xc0c88015007e 0x1fca01cc0470052 0x2d402288110726 0x11c0148191007e) (w 0x5401c81db00de 0x1e408540038006 0xe00180208053 0x5cc5138393105d)))) (q (q (q (w 0x119c001403980ae 0xf434886c4807f 0x11c18b8119004e 0x53400c403f807e) (w 0x119c013803d026e 0x8401f8003008e 0x6403588bc807f 0x11c23d84e51732)) (q (w 0xd440c8815b0006 0x2e2a001c021007e 0x19445c38c0704ee 0xe3c3b94019981a) (w 0x25ca01fc9a1135e 0xaa2020c7551846 0xd3c05c8bd1024a 0x236437982b3044a))) (q (q (w 0x98418080610162 0x14b406380bc808b 0x3c45e8813305c6 0x28c01881e301ba) (w 0x1660018261011a 0x4cc0ab80cf0191 0x23402c809100ce 0x17bc02380a3014a)) (q (w 0x16600182610d9e 0x1cd439d8bed0e79 0xcc4164801f0e66 0x90409280b9044a) (w 0xc402c802f010e 0x19740238261008a 0x8436382e10bae 0xa142bb40318006))))) (q (q (q (q (w 0x3742968bd1017a 0x1b6c04880cf03c6 0x15c455811100ce 0x28405180a5011a) (w 0xcfc023826103b6 0x11600180210062 0xacc1648b43003d 0x166043830111b2)) (q (w 0x48c10483990875 0x84c05c89eb054a 0x16402780a7024a 0x1ae017800304c2) (w 0x894155827d1169 0xc0446c86f30566 0x1e636785ef010e 0x314c16380d510b9))) (q (q (w 0x7c41c5827311de 0x48c2ed86f30662 0xdc05c89eb044a 0x137403c804f024a) (w 0xc4022802f00d6 0x175c363865d05c2 0x11c001802104c2 0x5ec23380908063)) (q (w 0xde00182610146 0x11607580b1047d 0x5f416784710199 0x33c4bb82b101d2) (w 0x984048806702ae 0x11401086cf0bde 0x119c0038037010e 0xc018812b008e)))) (q (q (q (w 0x11419c80b8808b 0x1c01b812b010e 0xc018804708ce 0x84c14f842c800f) (w 0xc401b8007014e 0x1e02380030042 0x37c011c0231901 0x252003c047000e)) (q (w 0x28c09281e30266 0x15ca018c00304c2 0xc40488aaf026a 0x316400182610146) (w 0x2acc15840318802 0x23440698095021a 0xc4615837f0ae6 0x1004001804718b2))) (q (q (w 0x4342dc808e8063 0x11dc51a88ad148e 0x21e420082610122 0xff40af40378006) (w 0xc4233803713d6 0x1e00180070802 0xccc19f83f101f1 0x3cc07482b312e6)) (q (w 0x175c32e835101fe 0x21bc38c40318006 0x6c62940378e42 0xccc01b83f111de) (w 0x26c06e82b311b2 0x1adc1348031011a 0x1b3c36885ef0cea 0x3fc003805702e6)))))) (q (q (q (q (w 0xd4405181db008e 0x7ba018c0210006 0x13424783eb0f26 0x10640a5814701c2) (w 0x1a2c34181910072 0x1b4435b8b6d0d9e 0xb8426e805702e6 0x160c38840378d8e)) (q (w 0x1c41f7804c808b 0x20140e5880a80d7 0xacc07480cf07ea 0x1b3c341802111b2) (w 0x57462840718006 0xc5418c818501f6 0x2db436785ef00e2 0xb8426e86d10d6e))) (q (q (w 0xda038c0210d8e 0x5cc02b8191052a 0x1b3c34586830bde 0xacc067824e806f) (w 0x27ea048c2a90562 0x1340d2855d093a 0x8b4317807100ea 0x1adc5b683bd0dd2)) (q (w 0x1b1c17084dd0da2 0x6c40140718042 0x3a406783f5100a 0x259403883310566) (w 0x197434186750136 0x9a436886b70bae 0xc01086cf0bde 0x2e940be401b84d6)))) (q (q (w 0x2f4400c801b00e3 0x15c05180a10122 0x1b4435b85d702e6 0x76c0188021006e) (w 0xc00380ff008e 0x4940d380448037 0x1ac00d824101a6 0x840b986c705c2)) (w 0x76c05080a30062 0x11c00180ff000e 0xec077844e8037 0x7e15982c9003e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936795525814429106322),(1,1884342),(3,15436734618),(5,98967590600843),(6,98967590600851),(7,80273610948714),(8,8523350638984000815243),(9,69521278336062067315662890),(10,1974305),(11,16711598166),(12,7342826557262040012098662284198003),(13,1117024664419655834),(14,1941675),(15,4665494015684376310391414568411193),(16,114),(17,136354073272353),(18,16107331696),(19,14362787926),(20,14698111009),(21,1441251939940958240),(23,136353334771832),(25,75264524642100071154237607),(26,226511274049568),(28,6937178365189006603583977425289238),(30,981902378725015566),(31,104577839298780411757977626),(32,96722109052231582134755360),(33,1121528813870235763),(34,916150590515741776064360628240),(35,219),(36,71333560143779537324466315),(37,16644169848),(38,8486484176278274039822),(39,12282405043),(40,16710975521),(42,981898531509198990),(43,8855473103149365674026),(44,64986515114351498332413984),(45,12148170899),(46,85767141728284),(48,12685058205),(49,4464503911994332807182),(52,1466523),(53,8486484176280488632337),(54,14698111115),(55,136354878275704),(56,100616522317962),(57,74961887300278891743961121),(59,14698111123),(60,824256599753441312),(61,131953543487632),(62,10537361547),(63,1121514516997644435),(64,1400987),(65,10537361555),(66,99515668496417),(67,103366039781530),(69,10201727009),(70,11476811910),(71,136901547188390),(72,1950159255912103968),(73,9150666051473898553478),(75,78621188554781),(76,1548459),(78,508965587872505898),(79,9150670554525783654542),(80,1417387),(81,1400971),(82,1466539),(83,12282388627),(84,1548467),(88,12684992669),(91,86322065752154),(92,13892976779),(93,11141341326),(95,522480784801194013),(96,118210788769938),(98,41210956462416101661013776292046069792),(101,15571148966),(104,12685090985),(105,100617327837352),(107,227),(108,120408335794331),(109,11611021454),(111,16711802913),(114,927827845304074318),(115,96767560605830),(117,103915661361309),(118,1558365331663536182),(123,851280396406726710),(126,11408826383),(127,16107626608),(128,73751411801025943633666201),(129,58829979639837),(135,1085468127524110502),(137,11812348043),(138,1049439330035351702),(139,11409891465),(141,15503515783),(142,8892312546456552661107),(143,72846304045475188767637681),(144,9150666024533782659126),(146,100617327558790),(147,136901479981202),(148,109416937242082476766928938),(149,16711606441),(150,75264487744095128357593203),(151,8043591158639566749851),(152,481935193209544730),(153,11476983951),(154,11879669903),(156,4464359790207643631630),(157,8043735295270669844679),(158,4888511379062545255364359400718362),(160,11879686289),(161,99516339675270),(164,11879669927),(168,11409866801),(170,157232310468622),(180,127005405561001),(182,7261716728910819221443503138431066),(183,59487983443237431062065177710027268179),(185,8855473096552295809066),(186,13892952209),(187,96768433021074),(188,12416532649),(190,91819019944070),(191,61146921975065661993044060364001869858),(192,98416089710726),(193,60154341842211525943437458259231113234),(196,95117554827398),(197,99515601338502),(200,704545),(202,157240565883023),(212,15503532199),(214,1040455771018895529),(219,9150666051479267631272),(227,12215099446),(236,9150666051479267647654),(238,136904701657257),(240,127008761372807),(241,7932924208294927843466),(244,11878760480),(246,127005875388566),(252,132506654687401),(253,127007485935751),(256,12684992654),(258,136353871740985),(263,9150670554526656102568),(265,932343540566245522),(266,132503232209073),(268,127008761004201),(269,11812552870),(272,1085494518957596841),(280,127008761053319),(283,11879653521),(284,127008761307271),(292,69823509831548701609443443),(298,16174415905),(304,13893034119),(307,819754100241612915),(312,66524144861216),(333,1396207699544703031),(336,11806997156854105505824),(337,393245),(354,114363102134414),(363,104576326629737570555781146),(364,1121498023584948377),(366,7453250304037310570635),(367,136351858475160),(368,3449203),(373,1085494517682331793),(395,12214755382),(405,136355885252723),(409,7583760401),(410,252227969559511054),(413,1859699),(415,1117024659453141020),(417,16174522521),(424,1761313),(432,119857237147681),(434,1121523315976626377),(439,80273610948623),(442,981902380739747955),(451,916145150349553544317935140914),(454,127005942538418),(457,517972787127312463),(464,1396163716932059174),(465,12214255649),(475,1085497268072366281),(478,413),(483,15503646887),(486,75264487744095128156168307),(487,1117024664487215239),(488,9150566958536456036439),(504,14429692049),(507,8043600134497303650358),(508,10200997911),(521,132502762373262),(527,9150670554527729844392),(533,12766128783789052846134),(536,127008761233591),(546,7018421890460007251477009539530778),(550,1441218405239021600),(551,569518312461471699435135221875),(553,188022327394326),(556,47834259308566),(557,136355885195379),(560,16711868620),(565,1044962122311319758),(578,30239925518358),(581,12765664862997775097882),(585,3209985700643714891790),(593,9150666051479267770566),(600,12618694442787824951318),(618,16174973137),(620,1288077325875019802),(626,2040012),(635,8855477611153751400601),(651,113647919167146770964578360),(657,98968060395688),(665,9150666051479267508390),(678,66497856869814173953056908),(682,14832722120),(687,7895724435785864929359),(699,98967590625448),(708,104580127140965141401460814),(712,14832697501),(719,16711393425),(722,98967590600871),(747,432),(753,132505379897520),(759,3514655),(761,132506654736553),(773,3383583),(776,2914918868503589240846),(778,43432856993809),(797,3383607),(801,3547447),(805,9150670554527931400392),(814,3547457),(826,3514703),(830,3383639),(833,3514711),(837,3514715),(838,2147663886),(842,810742502202245148),(844,252227969559478286),(848,2066283061724913516558),(850,3481959),(851,8121114680),(856,30790016974870),(859,3481963),(867,420),(869,981898531508961418),(871,428),(872,424),(877,2147696662),(889,4026925088),(891,66528171884636),(894,136351656902713),(947,80273879416966),(949,819735405792378934),(978,175934275977248),(996,72846303964405996891463822),(1066,3449209),(1107,4464630029825859649565),(1114,11812552846),(1125,3416411),(1128,16174686381),(1129,11812520078),(1132,4026990624),(1141,127005942538416),(1143,10469851197),(1146,13208413754460270542886),(1153,157239759601690),(1164,1666398390298755122),(1171,1441218404903419936),(1194,1745010702),(1199,13826056343),(1209,175925618802717),(1213,12618554831199376433222),(1215,1950106471165780006),(1225,1085494518957400233),(1230,113260167282749),(1235,16174686377),(1243,8560329705974331457736),(1245,9187577558973266985127),(1247,100066027610166),(1253,10551947485560401297437),(1259,127005875323022),(1263,11409866894),(1269,13892706443),(1274,16174686353),(1283,127558852821175),(1286,3758489632),(1304,66524480462880),(1308,1445703312900284454),(1313,1288077325875019790),(1316,1396182410777255974),(1328,1040449725315375251),(1338,47832447057946),(1356,1040455773166624934),(1362,127008760782983),(1363,1693419988063158328),(1381,132506721845420),(1382,8523413693231168536710),(1384,127008760971335),(1411,131957033459880),(1412,16108036281),(1415,377),(1424,9150670554525783654568),(1426,8523413690482456576143),(1453,1116992770998689846),(1461,79172421369905),(1475,98967590600810),(1484,117659959230487),(1490,12282290311),(1502,1396207697397170198),(1512,12282306727),(1516,644047735284301846),(1517,113259563843727),(1539,1080962878159519856),(1542,981883686357368922),(1547,9150666051479267893455),(1549,508965587872350237),(1551,343),(1552,72846304009446391815987376),(1557,132503433461929),(1577,126454307012669),(1595,963884131992952971),(1596,113813011087499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456284 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x86c5d282a5089d 0x29c00f8a0d044a 0x84037835100b2 0x22d404b833e803f) (w 0x1bcc5e8822501d6 0xaa2018c3010122 0x2c400c8bd101a2 0xc40b0833f00c2)) (q (w 0x1b4435b85d7010e 0x50406940198042 0x2e940924031846e 0x11401881130436) (w 0x64120838700d6 0x1a94170801f02da 0x6c01086d10d8e 0xc07f8007008e))) (q (q (w 0x20140c188028033 0x1adc01c80570322 0x11c2f786750d06 0x5cc36786d1019e) (w 0x84167807f0556 0x49c2bb80d30136 0xc09581db0142 0x26ec14483cc8037)) (q (w 0x175c46c80910566 0x167c391401f8602 0x5840b3847b0e02 0x7c043403182ca) (w 0x544506401f8042 0x7c09682b3053e 0x6400d80210062 0x2c8200cc0070006)))) (q (q (q (w 0x6e0508bd10292 0x204a00fc0910bad 0x150c009882f0abe 0xe1c02683e50ae2) (w 0x49404f811d00ce 0x7c120804f042a 0x28405180470036 0x1b1c170801503b6)) (q (w 0x1c00180190042 0x1bcc112820e8027 0xd042f1401b8602 0xe1c02683e50c96) (w 0x107c45a844f00ce 0x43c10a8ba5054a 0x21c120804f014e 0x4c61580470036))) (q (q (w 0x5400386c705c2 0x1e00180190042 0x15c414685a309a9 0x23c15581490156) (w 0x740528099059e 0x4ac05081270aee 0x5403c40138006 0x6400380130006)) (q (w 0x1242a984e48037 0x2a45d288b50312 0x29c087821501a6 0x4ac009801b009e) (w 0x1e0018019000e 0x1a009c2250f49 0x240c45a40198102 0x1b3c2f786f3044a))))) (q (q (q (q (w 0xac40ca80ba8037 0xd3447a8c52803f 0x5f4029807d18f2 0xbc001826101fe) (w 0x4c45a40378336 0x55406780670556 0x1c08480138db6 0x197436785ef0032)) (q (w 0x7a01cc0030bae 0xcfc041807d00e2 0x17bc003803902c2 0x6a00fc0030d9e) (w 0x49401b8c7706a2 0x1c08482610426 0x29c36886a50032 0x277a00dc003003e))) (q (q (w 0x1b3c2f7815500ce 0x4c44024037974a 0x113c0b68589007e 0x494036807d067e) (w 0x42436d80cf006e 0x1a94367868b0032 0x6c00380a70da2 0x1ca01bc003003e)) (q (w 0x644014816f1232 0x90400d803706a2 0x1b1c35282e1003e 0x6e01080070da2) (w 0x197436785ef0025 0x5400381090bae 0x4e00180190036 0x13c053821502ed)))) (q (q (q (w 0xc00c801b0026 0xc401c4003800e 0x1a400340038006 0x25ec01340038006) (w 0x141a003c6cf0d06 0x1c1a680550266 0xc023833b182e 0x272c22688188027)) (q (w 0x6619f831b0242 0x8a00dc16100b9 0x4c010401f808e 0xc1e7808c8027) (w 0x27438940238676 0xcfa014cb6b0e1e 0xccc01483f112e6 0x175c32e82bb04e2))) (q (q (w 0x9c14d8acc8053 0x3b409482bb0052 0x76c0018025008e 0x190c367868b0676) (w 0x4c36886b70bae 0x2922014c023000a 0x11c56681290336 0xd440c883a3004a)) (q (w 0x1adc01180050052 0xcec2eb86d10c86 0x8400981db0006 0x89402588b4800b) (w 0x4e46c86f30576 0x8e05880610b49 0x4c0118161067d 0xc0410c81210a66)))))) (q (q (q (q (q (w 0x1404380d70042 0x41c04540138006 0x1c2411788a68053 0xd3400340318f6a) (w 0x441a084a3000f 0x99c05c89eb00f6 0xcec0018c170126 0x9c0718484806f)) (q (w 0x1d2a01cc33b182e 0x9401c81c70062 0xdc02d800d02ea 0x11c10c85330336) (w 0x90400181fb005e 0x3619d80050026 0x90418b8205052d 0x14cc0cd85d70c86))) (q (q (w 0x71a012c33b0006 0x9401380190742 0x90400185330336 0x17bc023833b0026) (w 0x175c321865d0d9e 0x277c11b8bda8033 0x63c0d4816904ce 0x4c001800d0032)) (q (w 0x66c1d0400d800a 0xcec2eb86430a66 0x64400982410006 0xa200cc00d0746) (w 0x99c11b80ad0166 0x63c0b48179022e 0xc006815b0032 0x1601080050026)))) (q (q (q (w 0x152006ca390659 0x4e1b38a990266 0x6646984fb00a9 0x15c400c81331649) (w 0x40200cc0a11596 0xcac162847d020a 0x15ac1ef839f068a 0x6409a81490196)) (q (w 0x7404c83b70026 0x8842bb80a3008e 0xc002833b0142 0x15dc11c808d00b6) (w 0x28400280030442 0x269c2f940258676 0xc61fb87b08053 0x1534146845b00c9))) (q (q (w 0xfc41a1859105be 0x1b6428b4037818e 0x23405083bd018a 0x163c19d800303c2) (w 0xda01cc0050576 0x28401485770146 0x1400e83b70132 0xcec00181e1011a)) (q (w 0x1ed4081874a8053 0x1d8a01bc7bd0f62 0x20ec3fd88190206 0xa401b80390077) (w 0x2a9a014c047004a 0x9c01882bb161e 0x9c4db850907a2 0x11c00e83b70052))))) (q (q (q (q (w 0x9419d80050006 0x960028015014a 0xa608f84011841 0x277a01cc0030676) (w 0x1841f8800b0112 0xda005c0b10046 0x784180800b1462 0x22d2005c33b0006)) (q (w 0xe4005804b03d2 0x2e00181f90602 0x38c1128bd913bd 0xc0407b80eb0046) (w 0x18c07e800c8073 0x2d6c05f400d8576 0x11c00687b50e96 0x3401783d0801b))) (q (q (w 0xc0400580270072 0x140fc8087008e 0xa005c0250006 0xfe435840298052) (w 0x9041a181c70dfa 0x86a022c0050016 0x190c11282970336 0xec15d85d704e2)) (q (w 0xcec0148045006e 0x9400580470482 0x1bf42494029800a 0x19c0cd8343038e) (w 0x148c10a84130436 0xee013800303f2 0xa7431d8653124d 0x66c11281c701c6)))) (q (q (q (w 0x16c0c582130172 0x7ec01382410076 0x22d201dc02f0006 0xa64033863b006a) (w 0xd607182bb0d42 0xec022c00d137e 0xee0138241005e 0xec1e880350061)) (q (w 0x9040238029004e 0x5401280050016 0x122a002c021000a 0x204002400b9196) (w 0x1dac53a8026804b 0x1f419d81fb182e 0x1bda014c1090106 0x1ef43da85450942))) (q (q (w 0xa419f8a750f7e 0xc0178c17004e 0xcec01280050212 0x1f40494029808e) (w 0xcfa01ac0030106 0x22d411280350546 0x554013806703c2 0x140848003088a)) (q (w 0x17bc023833b004a 0xa601486cf0d16 0x4f201ac0890ecd 0x1b406c818b0312) (w 0xc0fd810900ee 0x1ed4005874a8077 0x2e0aa84930c1a 0xc8c15d86530055))))))) (q (q (q (q (q (q (w 0x554005800d0c16 0x2984005c027005e 0x5dc073819b00ce 0x7ec084821b116a) (w 0xa4017803b0006 0xf82006c005004a 0xc5a015c9df0f92 0x11400583350522)) (q (w 0xac0338027005e 0x4f408f81430802 0xec006822511a2 0x1408481fb005e) (w 0xcec00180250052 0xdc15d86a68017 0x22d40bb804b0106 0x11c0058025000a))) (q (q (w 0x1fec0988762801b 0xdc138883b1032 0x12c09c80308057 0x7844ef802700ce) (w 0x20c03e80350236 0x3411289f50056 0xa419d800b008e 0x9400281090006)) (q (w 0x3a006c01f0017 0x1f405b80e505ae 0xdba00fc1090106 0xd844aa807700da) (w 0x7c19f848b01c6 0x1b3c34581910212 0xc006833b079e 0x5400583a3000a)))) (q (q (q (w 0x23aa002c0210016 0xf1c0db81d9035a 0x2e001800501ae 0x21542298aa71015) (w 0xcc432986570cfa 0x7412a8019044a 0x2b3415982eb008e 0xb41c681e3019e)) (q (w 0x34c2848115069a 0xcec4c984ff0862 0x2c1e380a10146 0x1a62006c003000a) (w 0xe3412a80cf0566 0x19c11289f503da 0x344eb821b021e 0xc002800b078e))) (q (q (w 0x307c4bd40058042 0x28c00386ca8017 0xcec00180470026 0x2f42d18374800f) (w 0x30c006c05b051a 0x1a340678b9905b2 0x11c009800700ce 0xcec0ee85770132)) (q (w 0x1e00280a10006 0x11742db80af0519 0x12c4020401380b6 0xdc5cc86830cba) (w 0x31c06186cf0bae 0x15dc27e8013001a 0x11c050833b03ba 0x3600180050132))))) (q (q (q (q (w 0xa2c23584570179 0x16c00684fb0b76 0x1419d81dd0aee 0x13f2006c0a10006) (w 0x14001833b0b6e 0x34055828d12be 0x7742bb809900b6 0x1405080030676)) (q (w 0x25fc018400d800e 0x2c2427e40138bae 0x2f4214813b002b 0x257c00a401986ca) (w 0xa1400980270032 0x16c0cd800d0566 0xcec0ee8577008e 0x1c00280a10006))) (q (q (w 0x13fc5838acc801b 0x7740468007001a 0x1e00180050676 0x204c40a85450ac5) (w 0xc407184590832 0x14241a683bd0d7e 0x141c0238027044a 0x8e40f0823109fe)) (q (w 0x3619d80030236 0x6a009c0df0009 0x167c02883610726 0x1c0c88085008e) (w 0x7742bb800d011a 0x28400180050676 0x13dc07a40078102 0x27ac0c4400d8492)))) (q (q (q (w 0x306c34a40158402 0x546038b87181a 0x86400083010072 0x1c06b800d004e) (w 0x1392000c003008e 0x27ac11f8011068a 0x40c9818b0172 0xc00280d70432)) (q (w 0x119c0024001800e 0x1b2c1a6800a8023 0x56033803c8017 0x540054019916a) (w 0x240238011004e 0xe8401840018002 0x21c10380188013 0x11c0088acd0b4a))) (q (q (w 0xc19d82190002 0x904004400b800e 0x2b340cd800b002b 0x175c0088643004e) (w 0x402380030676 0x86c16e823e8017 0x3040a284fb0aaa 0x11bc23080f500be)) (q (w 0x16ec29280870302 0x22008c003000a 0x440138acd0336 0xa0413d85d70c86) (w 0x21c120805b04fe 0x63c023800300c2 0x1c00580d70326 0x290c01340098002)))))) (q (q (q (q (w 0x89445a806708ce 0x17bc01b83010de6 0x2e645de400b8d9e 0x904233847b159a) (w 0x175c321800b010e 0x400480d7006e 0x1c0018005008e 0x26530800c8003)) (q (w 0x17bc34584d90855 0x11c00480270d9e 0x408480030676 0xe3c56886108013) (w 0x3940be800f06de 0xc041807d016e 0x1c140bf400b8212 0x23bc15a86150a8a))) (q (q (w 0xa843798a0d133a 0x19c45a80db044a 0x1b3c2f781f102aa 0xef435f85d70cba) (w 0x864005812f006e 0xc2d584eb0676 0x402380090212 0x5a005c005000e)) (q (w 0xdc36785ef09b2 0x11c00581430212 0x600280010012 0x46c4ef80d71549) (w 0x8c00a80868013 0x6442eb86430336 0xd841c980508017 0x1b3c345800b0b12)))) (q (q (w 0x8640238013159a 0x40c883510676 0xc00280070012 0x162401f83608017) (w 0x4c367868b003e 0xd440058109008e 0x1c00480010322 0xca000c0210006)) (q (w 0x147c06580430802 0xc00280010042 0xcec2dc8a068003 0x141e3808f0042) (w 0x10006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h108 h112 h117 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456284 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R u112 Z2045 112),Z3437⟩,⟨Z336,(R u82 Z1323 82),Z2277,Z3719⟩,⟨(R u108 Z604 108),Z1500,(R Z2643 u119 119),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4144 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1180 u95 95) u119 119),Z2086,Z3496⟩,⟨(R u1 Z420 1),Z1370,(R u62 Z2339 62),Z3786⟩,⟨Z650,(R (R Z1548 u96 96) u126 126),Z2679,Z3916⟩,⟨(R Z938 u23 23),Z1905,Z2995,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u34 Z2125 34),Z3578⟩,⟨Z486,(R u32 Z1406 32),(R u63 (R u15 Z2402 15) 63),Z3828⟩,⟨Z719,(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨(R u18 Z972 18),Z1955,(R u127 (R u125 Z3166 125) 127),Z4047⟩⟩,⟨⟨Z287,Z1274,(R u108 Z2252 108),Z3632⟩,⟨(R u15 Z530 15),(R Z1445 u96 96),(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨(R u32 (R u15 Z780 15) 32),Z1777,(R (R Z2880 u55 55) u64 64),Z3958⟩,⟨(R Z1044 u23 23),(R (R Z2009 u111 111) u119 119),Z3323,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4121,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R u112 Z2052 112),Z3451⟩,⟨(R Z348 u79 79),(R u82 Z1332 82),(R Z2297 u61 61),Z3735⟩,⟨Z618,(R u62 (R u32 Z1504 32) 62),Z2647,Z3901⟩,⟨(R u82 Z902 82),(R u108 (R u98 Z1840 98) 108),(R u125 Z2957 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1197 32),Z2094,Z3521⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),(R u112 Z2357 112),Z3793⟩,⟨Z654,(R u32 Z1623 32),Z2690,(R Z3922 u23 23)⟩,⟨Z950,(R u34 Z1916 34),(R Z3017 u126 126),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z221 65),Z1247,(R u108 (R u98 Z2157 98) 108),Z3591⟩,⟨Z497,(R u32 Z1413 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3835⟩,⟨(R u15 Z726 15),(R u98 Z1742 98),(R u62 Z2761 62),(R Z3943 u23 23)⟩,⟨(R u18 Z985 18),Z1971,(R u62 Z3196 62),Z4054⟩⟩,⟨⟨(R u15 Z302 15),Z1286,(R u112 (R u108 Z2256 108) 112),Z3641⟩,⟨Z542,Z1455,(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u32 Z789 32),Z1790,Z2898,Z3983⟩,⟨Z1063,Z2015,Z3328,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1126,Z2064,Z3464⟩,⟨Z381,Z1343,(R u125 Z2308 125),Z3749⟩,⟨(R u15 Z622 15),(R u62 Z1510 62),Z2655,Z3907⟩,⟨(R u82 Z909 82),Z1867,Z2968,Z4014⟩⟩,⟨⟨⟨Z185,Z4154,Z185,Z185⟩,(R Z1205 u23 23),Z2103,Z3547⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),(R u112 Z2368 112),Z3801⟩,⟨(R Z667 u79 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2697,Z3928⟩,⟨Z961,(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z237 65),Z1256,(R (R Z2193 u44 44) u59 59),Z3613⟩,⟨(R u15 Z513 15),Z1428,Z2512,Z3841⟩,⟨(R (R u15 Z745 15) u31 31),Z1752,Z2776,Z3949⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u15 Z309 15),(R u18 Z1297 18),(R u112 (R u108 Z2261 108) 112),Z3670⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3879⟩,⟨(R u112 Z821 112),(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),Z3993⟩,⟨Z1076,Z2027,Z3339,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,Z2076,Z3489⟩,⟨Z403,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3771⟩,⟨(R u15 Z632 15),(R u62 (R u32 Z1515 32) 62),Z2670,Z3912⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,(R u62 Z2977 62),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4159 u117 117),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1215,(R Z2114 u97 97),Z3561⟩,⟨(R u65 Z450 65),(R u32 Z1400 32),(R u63 Z2396 63),Z3809⟩,⟨Z694,(R u34 (R u1 Z1669 1) 34),Z2719,Z3933⟩,⟨Z966,(R u98 Z1944 98),(R u108 Z3117 108),Z4043⟩⟩,⟨⟨(R Z270 u2 2),Z1264,(R u108 Z2200 108),Z3617⟩,⟨Z522,Z1440,(R (R Z2539 u97 97) u117 117),Z3858⟩,⟨(R (R u15 Z750 15) u31 31),Z1765,Z2859,Z3954⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3317,Z4063⟩⟩,⟨⟨Z329,(R u18 Z1306 18),(R u112 (R u108 Z2267 108) 112),Z3703⟩,⟨Z565,(R u125 Z1491 125),Z2624,Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2920,Z3997⟩,⟨(R u18 Z1087 18),Z2041,Z3395,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),(R u112 Z2046 112),Z3439⟩,⟨Z342,(R u82 Z1325 82),Z2281,Z3722⟩,⟨(R u108 Z607 108),(R u32 Z1501 32),(R Z2644 u123 123),Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 (R u98 Z1836 98) 108),(R (R Z2935 u59 59) u61 61),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4145,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1181 u95 95) u119 119),Z2088,Z3498⟩,⟨(R u1 Z421 1),Z1375,(R u62 Z2348 62),Z3787⟩,⟨Z651,(R u32 Z1617 32),Z2680,Z3918⟩,⟨(R Z940 u23 23),(R u34 Z1906 34),Z3007,(R Z4028 u23 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R u34 Z2134 34),Z3579⟩,⟨Z488,(R u32 Z1407 32),(R u112 (R u108 Z2472 108) 112),Z3829⟩,⟨Z720,(R u98 Z1737 98),Z2753,Z3938⟩,⟨(R u18 Z974 18),Z1958,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4048⟩⟩,⟨⟨Z288,Z1277,(R u108 Z2253 108),Z3633⟩,⟨(R u15 Z531 15),(R Z1446 u96 96),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨(R u15 Z782 15),Z1778,(R (R Z2881 u55 55) u64 64),Z3959⟩,⟨(R Z1046 u23 23),(R (R Z2010 u111 111) u119 119),Z3324,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u112 Z2054 112),Z3460⟩,⟨Z356,(R u82 Z1334 82),(R Z2299 u61 61),Z3739⟩,⟨(R u15 Z619 15),Z1506,Z2652,Z3902⟩,⟨(R u82 Z903 82),Z1852,(R Z2962 u123 123),Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),Z2097,Z3524⟩,⟨(R u65 Z434 65),(R (R Z1390 u95 95) u123 123),(R u112 Z2359 112),Z3794⟩,⟨Z663,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2691,Z3923⟩,⟨Z951,(R u34 Z1917 34),Z3071,(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),Z1248,Z2170,Z3594⟩,⟨(R Z509 u66 66),Z1418,Z2488,Z3837⟩,⟨(R u15 Z729 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2762 62),Z3944⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R u62 Z3197 62),Z4055⟩⟩,⟨⟨Z304,Z1288,(R u108 Z2257 108),Z3644⟩,⟨Z546,Z1464,Z2594,Z3874⟩,⟨Z814,Z1791,Z2904,Z3984⟩,⟨(R Z1071 u117 117),Z2017,Z3333,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4128 u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1156,Z2065,Z3465⟩,⟨Z387,Z1344,(R u125 Z2310 125),Z3756⟩,⟨Z628,(R u32 Z1512 32),Z2656,Z3908⟩,⟨(R u82 Z910 82),Z1872,Z2969,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4155,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1211,Z2106,Z3553⟩,⟨(R u65 Z446 65),Z1394,(R u112 Z2370 112),Z3803⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1663 1) 34),Z2699,Z3929⟩,⟨Z962,(R u98 Z1937 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z238 65),Z1259,(R (R Z2195 u44 44) u59 59),Z3614⟩,⟨(R u15 Z517 15),Z1429,Z2513,Z3848⟩,⟨(R (R u15 Z747 15) u31 31),Z1754,Z2795,Z3950⟩,⟨(R u82 Z1007 82),Z1985,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4060 u117 117)⟩⟩,⟨⟨(R u15 Z315 15),(R u18 Z1299 18),(R u112 (R u108 Z2262 108) 112),Z3684⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z3994⟩,⟨(R u18 Z1077 18),Z2030,Z3341,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),Z2077,Z3491⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),Z2329,Z3773⟩,⟨(R u15 Z633 15),(R u62 (R u32 Z1516 32) 62),Z2671,(R Z3913 u117 117)⟩,⟨Z917,Z1893,(R u62 Z2978 62),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4160 u117 117),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1218,(R Z2115 u97 97),Z3572⟩,⟨(R u65 Z452 65),(R u32 Z1401 32),(R u63 (R u15 Z2398 15) 63),Z3813⟩,⟨Z695,(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨Z967,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨Z275,Z1265,(R u108 Z2205 108),Z3618⟩,⟨(R u15 Z524 15),(R Z1441 u96 96),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z777,Z1766,Z2872,Z3955⟩,⟨Z1023,(R Z2006 u111 111),Z3318,Z4079⟩⟩,⟨⟨Z330,(R u82 Z1316 82),(R u112 (R u108 Z2268 108) 112),Z3706⟩,⟨(R Z588 u44 44),(R u125 Z1492 125),Z2630,Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z2921,Z3998⟩,⟨(R u18 Z1089 18),(R u112 Z2042 112),Z3415,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4119 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2047,Z3445⟩,⟨Z345,(R u82 Z1328 82),Z2283,Z3724⟩,⟨(R u108 Z610 108),(R u32 Z1502 32),(R (R Z2645 u119 119) u123 123),Z3898⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2089,Z3505⟩,⟨(R u1 Z423 1),Z1381,(R Z2351 u48 48),Z3789⟩,⟨Z652,(R u32 Z1618 32),Z2681,Z3920⟩,⟨Z948,(R u34 Z1910 34),(R Z3012 u126 126),(R (R Z4029 u23 23) u117 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1239,(R u108 (R u98 Z2145 98) 108),Z3582⟩,⟨Z489,(R u32 Z1411 32),(R u112 (R u108 Z2474 108) 112),Z3830⟩,⟨Z722,(R u98 Z1739 98),(R u62 Z2755 62),Z3941⟩,⟨(R u18 Z981 18),Z1965,(R u62 Z3194 62),Z4051⟩⟩,⟨⟨(R Z296 u66 66),Z1283,(R u112 (R u108 Z2254 108) 112),Z3635⟩,⟨Z536,Z1447,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u32 (R u15 Z783 15) 32),Z1780,(R (R Z2883 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨Z1051,Z2011,Z3325,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),(R u112 Z2055 112),Z3462⟩,⟨Z362,Z1337,(R Z2300 u61 61),Z3741⟩,⟨(R u15 Z620 15),(R u62 Z1507 62),Z2653,Z3904⟩,⟨(R u82 Z906 82),Z1854,Z2965,Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1200 32),Z2100,Z3545⟩,⟨(R u65 Z440 65),(R Z1391 u123 123),Z2362,Z3797⟩,⟨Z664,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2692,Z3924⟩,⟨Z952,(R u34 Z1922 34),Z3086,Z4034⟩⟩,⟨⟨(R u65 Z232 65),Z1251,Z2185,Z3595⟩,⟨(R Z511 u66 66),Z1423,Z2499,Z3839⟩,⟨(R u15 Z735 15),Z1746,(R u62 Z2767 62),Z3945⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1290 18),(R u108 Z2258 108),Z3651⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),Z2597,Z3875⟩,⟨(R u112 Z816 112),Z1792,(R (R Z2906 u119 119) u128 128),Z3985⟩,⟨(R Z1072 u117 117),Z2018,Z3335,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4129,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1158,Z2067,Z3467⟩,⟨Z401,Z1355,(R u125 Z2319 125),Z3763⟩,⟨(R u15 Z630 15),(R u62 (R u32 Z1513 32) 62),Z2664,Z3910⟩,⟨(R u82 Z912 82),Z1874,(R u62 Z2971 62),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4156,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,(R Z2111 u97 97),Z3559⟩,⟨(R u65 Z447 65),(R u32 Z1395 32),(R Z2380 u126 126),Z3805⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2706,Z3930⟩,⟨Z963,(R u98 Z1942 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z239 65),Z1260,(R Z2196 u59 59),Z3615⟩,⟨(R u15 Z518 15),Z1430,(R (R Z2537 u97 97) u117 117),Z3849⟩,⟨(R (R u15 Z748 15) u31 31),Z1763,(R (R Z2801 u117 117) u126 126),Z3951⟩,⟨(R u82 Z1008 82),Z1991,(R u62 (R Z3202 u61 61) 62),Z4061⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1303 18),(R u108 Z2265 108),Z3686⟩,⟨(R Z559 u79 79),(R u125 Z1480 125),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R Z2911 u128 128),Z3995⟩,⟨(R u18 Z1081 18),(R u112 Z2039 112),Z3375,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1178 u119 119),Z2080,Z3493⟩,⟨(R u1 Z411 1),(R (R Z1367 u31 31) u59 59),(R u62 Z2335 62),Z3774⟩,⟨(R u15 Z634 15),Z1532,Z2673,Z3914⟩,⟨Z926,(R (R Z1901 u97 97) u117 117),Z2989,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4162,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1224,Z2117,Z3574⟩,⟨Z455,Z1403,(R u63 Z2399 63),Z3823⟩,⟨Z699,(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),(R Z3935 u117 117)⟩,⟨Z970,(R u98 Z1949 98),(R u127 (R u125 Z3162 125) 127),(R Z4045 u117 117)⟩⟩,⟨⟨Z277,Z1267,(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨(R u15 Z525 15),(R Z1442 u96 96),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u15 Z778 15),Z1768,Z2875,(R Z3956 u117 117)⟩,⟨Z1032,(R Z2007 u119 119),Z3319,Z4081⟩⟩,⟨⟨Z332,(R u82 Z1319 82),(R u108 Z2273 108),Z3716⟩,⟨(R Z590 u44 44),(R u125 Z1493 125),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1827 98) 108),Z2922,Z4002⟩,⟨(R u18 Z1094 18),Z2043,Z3424,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),(R u112 Z2051 112),Z3447⟩,⟨(R Z347 u79 79),(R u82 Z1329 82),Z2294,Z3733⟩,⟨Z612,(R u32 Z1503 32),(R (R Z2646 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨(R u82 Z901 82),(R u108 (R u98 Z1839 98) 108),(R u125 Z2955 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1196 32),Z2093,Z3517⟩,⟨(R u1 Z424 1),(R Z1388 u95 95),(R u112 Z2356 112),Z3792⟩,⟨Z653,(R u32 Z1620 32),Z2682,Z3921⟩,⟨Z949,(R u34 Z1911 34),(R Z3016 u126 126),(R Z4030 u23 23)⟩⟩,⟨⟨(R u1 Z213 1),Z1242,(R u108 (R u98 Z2154 98) 108),Z3589⟩,⟨Z491,(R u32 Z1412 32),(R u112 (R u108 Z2479 108) 112),Z3833⟩,⟨(R u15 Z725 15),(R u98 Z1740 98),Z2756,Z3942⟩,⟨(R u18 Z982 18),Z1969,(R u62 Z3195 62),Z4053⟩⟩,⟨⟨Z300,Z1285,(R u112 (R u108 Z2255 108) 112),Z3639⟩,⟨Z541,Z1453,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u32 (R u15 Z785 15) 32),Z1789,(R (R Z2884 u55 55) u64 64),(R Z3982 u23 23)⟩,⟨Z1052,Z2014,Z3327,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4126,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),(R u112 Z2057 112),Z3463⟩,⟨Z377,Z1341,(R Z2302 u61 61),Z3745⟩,⟨(R u15 Z621 15),(R u62 Z1509 62),Z2654,Z3906⟩,⟨(R u82 Z907 82),Z1866,(R u62 Z2966 62),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4153 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1202 32),Z2102,Z3546⟩,⟨(R u65 Z441 65),(R (R Z1392 u95 95) u123 123),Z2364,Z3800⟩,⟨(R Z666 u79 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2696,Z3926⟩,⟨Z960,(R u98 Z1932 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z233 65),Z1254,(R (R Z2191 u44 44) u59 59),Z3596⟩,⟨Z512,Z1424,Z2511,Z3840⟩,⟨(R u15 Z737 15),Z1751,(R u62 Z2768 62),Z3947⟩,⟨(R u82 Z999 82),(R Z1983 u55 55),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨Z307,(R u18 Z1293 18),(R u108 Z2259 108),Z3665⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),Z2604,Z3876⟩,⟨(R u112 Z818 112),(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z3986⟩,⟨(R Z1074 u117 117),Z2021,Z3337,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1161,Z2070,Z3488⟩,⟨Z402,(R (R Z1363 u31 31) u59 59),(R u125 Z2322 125),Z3765⟩,⟨(R u15 Z631 15),(R u32 Z1514 32),Z2665,Z3911⟩,⟨(R u82 Z914 82),Z1880,(R u62 Z2972 62),(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z194,(R Z4158 u117 117),Z194,Z194⟩,Z1214,(R Z2112 u97 97),Z3560⟩,⟨(R u65 Z449 65),(R u32 Z1399 32),(R u63 Z2394 63),Z3806⟩,⟨Z679,(R u34 (R u1 Z1668 1) 34),Z2710,Z3932⟩,⟨Z964,(R u98 Z1943 98),(R u108 Z3111 108),Z4042⟩⟩,⟨⟨Z244,Z1262,(R u108 Z2198 108),Z3616⟩,⟨(R u15 Z519 15),Z1436,(R Z2538 u97 97),Z3854⟩,⟨(R (R u15 Z749 15) u31 31),Z1764,(R (R Z2804 u117 117) u126 126),Z3953⟩,⟨(R u82 Z1009 82),Z1997,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4062⟩⟩,⟨⟨(R Z323 u23 23),(R u18 Z1305 18),(R u112 (R u108 Z2266 108) 112),Z3697⟩,⟨(R Z560 u79 79),(R u125 Z1482 125),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2912,Z3996⟩,⟨(R u18 Z1083 18),Z2040,Z3385,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4143 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),Z2083,Z3495⟩,⟨(R u1 Z417 1),Z1369,(R u62 Z2337 62),Z3784⟩,⟨Z643,Z1534,Z2678,Z3915⟩,⟨Z937,(R (R Z1903 u97 97) u117 117),Z2994,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z3575⟩,⟨(R Z483 u2 2),Z1404,(R u63 (R u15 Z2401 15) 63),Z3826⟩,⟨Z718,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R u127 (R u125 Z3163 125) 127),Z4046⟩⟩,⟨⟨Z282,Z1273,(R u112 (R u108 Z2250 108) 112),Z3620⟩,⟨(R u15 Z529 15),(R Z1443 u96 96),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u15 Z779 15),Z1770,Z2878,Z3957⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),Z3321,Z4083⟩⟩,⟨⟨Z333,(R u82 Z1322 82),Z2276,Z3718⟩,⟨(R u108 Z598 108),(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨(R u82 Z1103 82),Z2044,Z3432,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
