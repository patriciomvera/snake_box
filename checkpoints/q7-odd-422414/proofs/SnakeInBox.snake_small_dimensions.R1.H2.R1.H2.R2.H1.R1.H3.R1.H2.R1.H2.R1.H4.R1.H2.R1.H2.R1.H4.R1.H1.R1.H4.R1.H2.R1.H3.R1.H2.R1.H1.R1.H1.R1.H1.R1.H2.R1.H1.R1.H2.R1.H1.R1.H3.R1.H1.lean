import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2544611 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 286744) (lf 155655) (lf 155655)) (lf 58827831894059) (lf 5436399631) (lf 1657395038865129520)) (node (node (lf 1140973579) (lf 15369355310) (lf 1140973579) (lf 1140973579)) (lf 32439284424723) (lf 48934106587207) (lf 8658034753)) (node (node (lf 48932092846103) (lf 133055940280416) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 53332555816989) (lf 3522871)) (node (lf 10625756950164750401552) (lf 1876173) (lf 56631493189671) (lf 3309923))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 663569) (lf 134156727894226)) (node (node (lf 792713258540826760) (lf 136351656640566) (lf 792713258540826760) (lf 792713258540826760)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3383707)) (node (lf 10537361555) (lf 33539064487963) (lf 123709890863261) (lf 3522881)) (node (lf 1417385) (lf 126457260597382) (lf 7047274537) (lf 3375473))) (node (node (node (lf 109962438189190) (lf 11677319203) (lf 109962438189190) (lf 109962438189190)) (lf 1360112928808026126) (lf 102157552558725185994768402) (lf 16712114389)) (node (node (lf 12013707411) (lf 12885729344) (lf 12013707411) (lf 12013707411)) (lf 31339772796967) (lf 66526426767385) (lf 3244315)) (node (lf 1286173) (lf 33539064504349) (lf 106390194929471084095537232) (lf 3440975)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 13624500363) (lf 15435874339) (lf 13624500363) (lf 13624500363)) (lf 3288719377) (lf 5973385299) (lf 136905574121688)) (node (node (lf 47830433718279) (lf 15369683030) (lf 47830433718279) (lf 47830433718279)) (lf 100617260679318) (lf 51133398212635) (lf 3244331)) (node (lf 10335993998) (lf 96718788228420168508112928) (lf 133606435250403) (lf 3391835)) (node (lf 3825606697) (lf 6241755211) (lf 13429720636300764741676) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 12482723864) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 1504253957957566534) (lf 1990771)) (node (node (lf 3154239495) (lf 136351119769646) (lf 3154239495) (lf 3154239495)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 15704342629) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719541) (lf 53332555702301) (lf 3359035)) (node (lf 352291) (lf 5839069255) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 123709085556881) (lf 133605831098546)) (node (node (lf 936845489248239752) (lf 119859250413626) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094074931) (lf 48934106603545) (lf 3490059)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3227973)) (node (lf 1876141) (lf 5973352521) (lf 108807751456828358694338600) (lf 3506545))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 133605092925651) (lf 66528306077785)) (node (node (lf 14161207443) (lf 133053792796736) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828630) (lf 136903762043093) (lf 3244321)) (node (lf 51131384602653) (lf 11658617006051033448476) (lf 106390194929471083827036192) (lf 3162451)) (node (lf 127005875314855) (lf 7181393995) (lf 15906726059) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 16241279011) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783085) (lf 6241853525) (lf 136904768684216)) (node (node (lf 10256777027746147745798) (lf 136353804124246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 66524279136309) (lf 12765570287955624935450) (lf 3440943)) (node (lf 10335993998) (lf 12953518256) (lf 827491) (lf 3539291)) (node (lf 15637749927) (lf 100344827939109294114947084) (lf 1067481769849749676) (lf 105562780467216)))) (node (node (node (node (lf 89070240874630) (lf 14630469656) (lf 89070240874630) (lf 89070240874630)) (lf 102816082649227) (lf 1504253957554880526) (lf 1666395641519816786)) (node (node (lf 11745222795) (lf 117659958689846) (lf 11745222795) (lf 11745222795)) (lf 133602945179827) (lf 119311441748119) (lf 3260675)) (node (node (lf 32437539397651) (lf 16643981413) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 15101305051) (lf 3522875)) (node (lf 1400995) (lf 6912794631) (lf 15638257831) (lf 3342697))) (node (node (node (lf 13355901063) (lf 119857237147676) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 1728595) (lf 64329148440629)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 48934106505241) (lf 3522833)) (node (lf 12550627475) (lf 12550815914) (lf 6376087639) (lf 3211591)) (node (lf 30239724216359) (lf 14564270279) (lf 1049465172316979368) (lf 3424627))) (node (node (node (lf 80396297311661228071944203) (lf 14362001443) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 792729753094504590) (lf 120410953375891) (lf 13872528070710125199448)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957911) (lf 136904298930389) (lf 3260709)) (node (lf 86321998758028) (lf 35738222010401) (lf 15101296848) (lf 3408215)) (node (lf 6715398561535624495238) (lf 129207314784459) (lf 15772442827) (lf 3408255))) (node (node (node (lf 95117487743115) (lf 100067235512366) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783057) (lf 14832804051) (lf 1999068)) (node (node (lf 12282159239) (lf 126458467762266) (lf 12282159239) (lf 12282159239)) (lf 31339772715033) (lf 120410684874907) (lf 3162419)) (node (lf 35736342732817) (lf 680003) (lf 1876195) (lf 3375457)) (node (lf 15637881001) (lf 14832771277) (lf 15705358510) (lf 123154966773776)))) (node (node (node (node (lf 2617368583) (lf 15435874328) (lf 2617368583) (lf 2617368583)) (lf 8633913990596238000266) (lf 6510223433) (lf 134706483716307)) (node (node (lf 82208726765350394861289480) (lf 15369420854) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 133602945163411) (lf 972895731106496662) (lf 3350935)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740264) (lf 14832853149) (lf 3375425)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 1044962122311188646) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 25841409253391) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 5570453523) (lf 12885450816) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 66526426865689) (lf 3293463)) (node (lf 14698373275) (lf 102816283967642) (lf 53332555800657) (lf 3375437)) (node (lf 56628540203047) (lf 15638077641) (lf 59930564976683) (lf 3277173))) (node (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 981902380739747986) (lf 136905641238745)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 101167352135846) (lf 1117015867454554312) (lf 3211559)) (node (lf 990878240020267148) (lf 11806492703664571351088) (lf 63229100089443) (lf 3539287)) (node (lf 3288670247) (lf 119860459298954) (lf 1941613) (lf 3539327))) (node (node (node (lf 918820095555379338) (lf 117659421818926) (lf 918820095555379338) (lf 918820095555379338)) (lf 1466419) (lf 14564368533) (lf 1056863)) (node (node (lf 963870385950048390) (lf 15033213024) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524816023605) (lf 120410617757850) (lf 3408183)) (node (lf 53328528744465) (lf 1679561) (lf 1892455) (lf 3514795)) (node (lf 32438747504683) (lf 14832738445) (lf 8657936465) (lf 128652524994576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335320) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 5033746447) (lf 1657384043480219696)) (node (node (lf 1140973575) (lf 126455514972206) (lf 1140973575) (lf 1140973575)) (lf 63225878470707) (lf 48934106587159) (lf 1056865)) (node (node (lf 48932092911641) (lf 136354475212896) (lf 48932092911641) (lf 48932092911641)) (lf 66524279021593) (lf 51133398294557) (lf 3211577)) (node (lf 10625756967207516209168) (lf 1876181) (lf 1612345848116297798) (lf 3342691))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 6510223437) (lf 134156727894194)) (node (node (lf 936828446616682632) (lf 105565599039546) (lf 936828446616682632) (lf 936828446616682632)) (lf 8929061900174174208146) (lf 1777753) (lf 3211529)) (node (lf 10537361547) (lf 32439015923739) (lf 15101304989) (lf 3547567)) (node (lf 1482921) (lf 1646665) (lf 66527500754985) (lf 3441009))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 11879702699) (lf 102158438002440724053245970) (lf 16712114357)) (node (node (lf 14161191059) (lf 15369502784) (lf 14161191059) (lf 14161191059)) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3375389)) (node (lf 33537319477275) (lf 33539064438813) (lf 106389051217826615441096736) (lf 3457359)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 1630361895557480490) (lf 3424633))) (node (node (node (lf 7453250302387237781643) (lf 15436374118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362477613) (lf 6241820755) (lf 136905574121656)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 52232909905947) (lf 3309867)) (node (lf 1261718) (lf 12953518256) (lf 1053968771944571042) (lf 3440987)) (node (lf 7046832169) (lf 6241787981) (lf 15906726093) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 12885426200) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 1504246260973486094) (lf 64329148555347)) (node (node (lf 9731956875) (lf 102266795671606) (lf 9731956875) (lf 9731956875)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3187075)) (node (node (lf 84628054252196339615170568) (lf 15705350250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297269) (lf 12839352759550854397980) (lf 3391803)) (node (lf 417827) (lf 6912811079) (lf 15638257891) (lf 3506535))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 123709085524113) (lf 2007157)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 3557187605) (lf 53332287348809) (lf 3326221)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 6510338139) (lf 3260741)) (node (lf 1876149) (lf 7047094345) (lf 136904835915977) (lf 3539313))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 11745452199) (lf 118211795902611) (lf 66528306077753)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 1396146674501730326) (lf 123709622509769) (lf 3178789)) (node (lf 85835946946058649289785356) (lf 11658630518499183001628) (lf 123709890961617) (lf 3293523)) (node (lf 100617059360903) (lf 6107521035) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 16241680498) (lf 42333143965709) (lf 42333143965709)) (lf 97318524526737) (lf 7852466261) (lf 16443613405)) (node (node (lf 12282159251) (lf 123159932829786) (lf 12282159251) (lf 12282159251)) (lf 35737953558569) (lf 12765570287405265141786) (lf 3457327)) (node (lf 18143888220177) (lf 12953518256) (lf 860261) (lf 3244381)) (node (lf 12416589993) (lf 14027432139) (lf 1925351) (lf 9664225296)))) (node (node (node (node (lf 1105927) (lf 15033171992) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 1712209) (lf 1666395641519816754)) (node (node (lf 11745222791) (lf 119858981978166) (lf 11745222791) (lf 11745222791)) (lf 133603213615283) (lf 119311441649815) (lf 3285391)) (node (node (lf 50029725442067) (lf 16644874360) (lf 50029725442067) (lf 50029725442067)) (lf 136902151184565) (lf 123709890977949) (lf 3277117)) (node (lf 1466531) (lf 56630687883271) (lf 15504007367) (lf 3359083))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 50033618231379) (lf 13724904574675183108148)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 66526426882073) (lf 3522835)) (node (lf 14698111123) (lf 12550815898) (lf 778331) (lf 3342663)) (node (lf 56628003282983) (lf 15638012103) (lf 1117020815994978472) (lf 3473779))) (node (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 133605092909203) (lf 13872528070710125199416)) (node (node (lf 10182981059645553156114) (lf 15435874371) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107859607) (lf 136904298930377) (lf 3309861)) (node (lf 990878240020267148) (lf 35738221944865) (lf 15101264080) (lf 3424599)) (node (lf 8486285992611741450374) (lf 120410282221707) (lf 15772442795) (lf 3441023))) (node (node (node (lf 112710479093899) (lf 102266258800686) (lf 112710479093899) (lf 112710479093899)) (lf 106114751766673) (lf 16443416787) (lf 1933532)) (node (node (lf 14429642887) (lf 128657491050586) (lf 14429642887) (lf 14429642887)) (lf 66524279136297) (lf 120960977617098) (lf 3277107)) (node (lf 53328528777233) (lf 811075) (lf 1908965) (lf 3440993)) (node (lf 15637749897) (lf 15906513101) (lf 8657936489) (lf 9664503824)))) (node (node (node (node (lf 4764852231) (lf 15704342552) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 663625) (lf 134706483716275)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133603213598867) (lf 118761685926038) (lf 3449251)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120764072) (lf 15101305045) (lf 3440961)) (node (lf 1384611) (lf 127007083520135) (lf 1908841) (lf 3244397))) (node (node (node (lf 9740205152083120300038) (lf 128653330300956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1360113478899417126) (lf 50033618214931) (lf 136905641320629)) (node (node (lf 82814444134824463330082835) (lf 117660629778496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443187381) (lf 66526963769417) (lf 3424537)) (node (lf 120409073868947) (lf 35738222026805) (lf 53332555800609) (lf 3391821)) (node (lf 56628003266567) (lf 14027399305) (lf 58830516477995) (lf 3309941))) (node (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (lf 3288719401) (lf 1089988771796639890) (lf 136905641238713)) (node (node (lf 30238247673875) (lf 119861129461846) (lf 30238247673875) (lf 30238247673875)) (lf 101167352135830) (lf 1794139) (lf 3326247)) (node (lf 120956816359564) (lf 11806492703664571351072) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 3825541159) (lf 128656552321162) (lf 7315742797) (lf 9663873040))) (node (node (node (lf 918828891648401546) (lf 119858445107246) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 16443482325) (lf 25636634718)) (node (node (lf 31337759301653) (lf 15369764960) (lf 31337759301653) (lf 31337759301653)) (lf 66524279119897) (lf 1810525) (lf 3424567)) (node (lf 53330676293657) (lf 1745097) (lf 57731273482311) (lf 3539297)) (node (lf 25841543503883) (lf 15906480269) (lf 7315529777) (lf 133050571571216))))) (node (node (node (node (node (lf 1138823) (lf 11677319192) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 6375956495) (lf 1657395038864932912)) (node (node (lf 3154255887) (lf 128654538260526) (lf 3154255887) (lf 3154255887)) (lf 63225610002451) (lf 48934106488855) (lf 1056833)) (node (node (lf 48932092846089) (lf 15435874405) (lf 48932092846089) (lf 48932092846089)) (lf 94300641405253634983526424) (lf 51133398229021) (lf 3277113)) (node (lf 1335331) (lf 125358554317000) (lf 1612345848116297766) (lf 3359079))) (node (node (node (lf 10134560903) (lf 95667980976156) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 6510223433) (lf 134156727763122)) (node (node (lf 936845489248256140) (lf 12482797626) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 53332287348821) (lf 3227913)) (node (lf 12550643867) (lf 1414163272303001642) (lf 14832803997) (lf 3178821)) (node (lf 1876137) (lf 5973286983) (lf 8121032777) (lf 3457393))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 11879702695) (lf 102158438020455122562727954) (lf 9150688575524852891828)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 103972048137830297449857048) (lf 3522845)) (node (lf 51129505521691) (lf 35738221977629) (lf 106390194929471084095537184) (lf 3490127)) (node (lf 100617059377319) (lf 6107537483) (lf 15906726115) (lf 3449251))) (node (node (node (lf 15944059559947) (lf 15704342563) (lf 15944059559947) (lf 15944059559947)) (lf 4362477609) (lf 7852433491) (lf 136905573990584)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 12765570287955625001034) (lf 3359023)) (node (lf 1261710) (lf 1581240) (lf 1089997568963535010) (lf 3473755)) (node (lf 7046897705) (lf 7315529805) (lf 15906726061) (lf 100065222246416)))) (node (node (node (node (lf 1335435) (lf 548888) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 1504253957957566478) (lf 64329148424243)) (node (node (lf 9731956871) (lf 105565330604086) (lf 9731956871) (lf 9731956871)) (lf 102816619602099) (lf 12617996333166656798742) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 16241279077) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719529) (lf 123709890978005) (lf 3440955)) (node (lf 811043) (lf 6912925767) (lf 128108608643271) (lf 3539303))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 123159329734856) (lf 66528306159701)) (node (node (lf 3422724115) (lf 12483076154) (lf 3422724115) (lf 3422724115)) (lf 7852171315) (lf 66526963769431) (lf 3375377)) (node (lf 102814874558603) (lf 102816351084699) (lf 6510338135) (lf 3293509)) (node (lf 1026919682631073954) (lf 7047159881) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 5033385995) (lf 12885426211) (lf 5033385995) (lf 5033385995)) (lf 11745452175) (lf 133605361361107) (lf 66528305946681)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 1396146124410372118) (lf 136904298930391) (lf 3195173)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 123709823844560) (lf 3342675)) (node (lf 127005875364007) (lf 7181262859) (lf 130307900334251) (lf 3359103))) (node (node (node (lf 9887797121271134814221) (lf 16643981347) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751783081) (lf 7852499029) (lf 16376496348)) (node (node (lf 14429642899) (lf 14630559834) (lf 14429642899) (lf 14429642899)) (lf 35737953558553) (lf 121510733439179) (lf 3506479)) (node (lf 35736342732825) (lf 581699) (lf 893029) (lf 3342685)) (node (lf 11879653513) (lf 14832738507) (lf 1925295) (lf 117657408552976)))) (node (node (node (node (lf 2617319431) (lf 827416) (lf 2617319431) (lf 2617319431)) (lf 129205167022219) (lf 6510223437) (lf 1666395641519685682)) (node (node (lf 783705509597364358) (lf 123157516910646) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816619585683) (lf 118211661586583) (lf 3293443)) (node (node (lf 32437539397643) (lf 128658296356966) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184553) (lf 14832853205) (lf 3309885)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 15504007335) (lf 3391851))) (node (node (node (lf 7305658333200028598407) (lf 10469810204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1062946280693907596) (lf 63227757764691) (lf 13724918087123332661300)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 66526963769429) (lf 3227925)) (node (lf 12550627467) (lf 12550750362) (lf 778327) (lf 3162443)) (node (lf 56628540153895) (lf 13490512009) (lf 1925227) (lf 3539315))) (node (node (node (lf 10403029131) (lf 14630469667) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 133605361344659) (lf 13872528070710125068344)) (node (node (lf 99516339626131) (lf 15704342595) (lf 99516339626131) (lf 99516339626131)) (lf 100617327796375) (lf 1008925627905638600) (lf 3326245)) (node (lf 120956816408724) (lf 35737953509409) (lf 123709823844560) (lf 3473751)) (node (lf 8486322021408760414342) (lf 129207314768011) (lf 15772246187) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 105564793733166) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 14832836821) (lf 16376496348)) (node (node (lf 14429905047) (lf 133055537627226) (lf 14429905047) (lf 14429905047)) (lf 66524279136281) (lf 120960977617050) (lf 3309875)) (node (lf 53330676293661) (lf 696393) (lf 1941733) (lf 3473761)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 7315726417) (lf 15369109520)))) (node (node (node (node (lf 2617434119) (lf 16241279000) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 794705) (lf 134706483585203)) (node (node (lf 97316511015053) (lf 128655075131446) (lf 97316511015053) (lf 97316511015053)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3482023)) (node (node (lf 50031738707979) (lf 136355146301546) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 123709890928797) (lf 3473729)) (node (lf 1417379) (lf 127008023044231) (lf 8121032807) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 133051376877596) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417102) (lf 63227757748243) (lf 16443662549)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (lf 16443154581) (lf 53332287234073) (lf 3490073)) (node (lf 120409073868939) (lf 35738222026797) (lf 53332555735073) (lf 3359055)) (node (lf 56628540137479) (lf 15638143177) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 11476885643) (lf 1335397) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 1089990970819895442) (lf 136905641107641)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 828762948696850582) (lf 51133398278219) (lf 3162411)) (node (lf 10403111055) (lf 11806492703664571285536) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 2751782921) (lf 1679437) (lf 7315742765) (lf 85771570872336))) (node (node (node (lf 918828892453707914) (lf 123156980039726) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 14832803989) (lf 1056889)) (node (node (lf 48930482233367) (lf 126458870415456) (lf 48930482233367) (lf 48930482233367)) (lf 35737953443865) (lf 53332555817045) (lf 3473719)) (node (lf 53330676293649) (lf 1876169) (lf 57731273482279) (lf 3162467)) (node (lf 58827026571307) (lf 5436432455) (lf 7047094321) (lf 136349106503696))))) (node (node (node (node (node (lf 1204359) (lf 12214255640) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 6375923727) (lf 1657395038596497456)) (node (node (lf 3154239499) (lf 133052584837166) (lf 3154239499) (lf 3154239499)) (lf 63225878437907) (lf 47834326425623) (lf 8657838145)) (node (node (lf 84626873552489231146975240) (lf 15436914790) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 94300641436780481642561560) (lf 53332555767837) (lf 3326265)) (node (lf 319523) (lf 1630279) (lf 1612345848116068390) (lf 3424615))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 4094009357) (lf 6510223377) (lf 1099011914909499570)) (node (node (lf 936845489248256136) (lf 117660227125306) (lf 936845489248256136) (lf 936845489248256136)) (lf 3825639475) (lf 66526426882133) (lf 3293449)) (node (lf 14698127515) (lf 1414163272303001626) (lf 14832738461) (lf 3195205)) (node (lf 1482925) (lf 7047028807) (lf 8121032745) (lf 3482023))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 11879702671) (lf 120410953392339) (lf 2039929)) (node (node (lf 12013723795) (lf 128655746220096) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828646) (lf 123709622509781) (lf 3178785)) (node (lf 51131384569883) (lf 35738221912093) (lf 106390194929471084095471648) (lf 3539279)) (node (lf 100616656707719) (lf 7181279307) (lf 15906726091) (lf 3187075))) (node (node (node (lf 24740957888523) (lf 15704809578) (lf 24740957888523) (lf 24740957888523)) (lf 4362477585) (lf 5704933397) (lf 1121530463204868280)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 31339772813337) (lf 12765570287955625000986) (lf 3408175)) (node (lf 1228942) (lf 1581232) (lf 1089999767986790562) (lf 3490139)) (node (lf 12416524455) (lf 7315628109) (lf 15906480301) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 14362001432) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 1504253957957533710) (lf 63228563054643)) (node (node (lf 11745239183) (lf 12214362166) (lf 11745239183) (lf 11745239183)) (lf 100617462112403) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 123709890977997) (lf 3473723)) (node (lf 1368227) (lf 5839052807) (lf 15638257863) (lf 3309929))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 114912656949392) (lf 66528306159669)) (node (node (lf 1812127763) (lf 15369453626) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 53332287348761) (lf 3490065)) (node (lf 120407060603019) (lf 102816283967642) (lf 794719) (lf 3342661)) (node (lf 1368103) (lf 14027399367) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 5033517067) (lf 12886237248) (lf 5033517067) (lf 5033517067)) (lf 11745419407) (lf 133605361377491) (lf 66527500640313)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 101717107957927) (lf 136903762043081) (lf 3227941)) (node (lf 85837127663781805736280076) (lf 35738222010417) (lf 15101296856) (lf 3359063)) (node (lf 127005875298439) (lf 99740291233316286277107722) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 16644333688) (lf 86321394720907) (lf 86321394720907)) (lf 97318524493969) (lf 14564368595) (lf 1999084)) (node (node (lf 118209782145171) (lf 15369715802) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023607) (lf 121510733439131) (lf 3522863)) (node (lf 53328528777241) (lf 614467) (lf 958565) (lf 3318163)) (node (lf 15637815465) (lf 15906480331) (lf 1892527) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 1875992) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 663629) (lf 1666395090623021106)) (node (node (lf 1187857) (lf 12214640694) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 118761685926086) (lf 3326211)) (node (node (lf 50029725442059) (lf 133056342933606) (lf 50029725442059) (lf 50029725442059)) (lf 864792845495992488) (lf 14832853197) (lf 3350935)) (node (lf 368681) (lf 127008023060679) (lf 15503777959) (lf 3457387))) (node (node (node (lf 13745036271623) (lf 15369207836) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 63228026200147) (lf 16712114419)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 53332287332377) (lf 3277079)) (node (lf 14698111115) (lf 102816283967642) (lf 1843297) (lf 3244363)) (node (lf 30239724199943) (lf 14564335817) (lf 59930565173323) (lf 3178869))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 3288719405) (lf 1089990970954121427) (lf 13872528070709319761976)) (node (node (lf 116560313360530) (lf 16241279043) (lf 116560313360530) (lf 116560313360530)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3162407)) (node (lf 120956816408716) (lf 70922862469153) (lf 1859683) (lf 3490135)) (node (lf 1384489) (lf 128657491853515) (lf 1062978719843958954) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 11677491246) (lf 112711552966797) (lf 112711552966797)) (lf 797232803100295312) (lf 16443449557) (lf 16376496348)) (node (node (lf 118209782145159) (lf 136354072559706) (lf 118209782145159) (lf 118209782145159)) (lf 35737953542169) (lf 120960977551514) (lf 3359031)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 2007269) (lf 3490145)) (node (lf 1400875) (lf 15906611405) (lf 7315726385) (lf 126453501706256)))) (node (node (node (node (lf 4764917767) (lf 16643981336) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 6510223377) (lf 133605898215603)) (node (node (lf 114910844559503) (lf 133053121708086) (lf 114910844559503) (lf 114910844559503)) (lf 8929061901273753084066) (lf 118761685827734) (lf 3547567)) (node (node (lf 10404224881745549475850) (lf 136355683172466) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 33539064487979) (lf 15101305037) (lf 3506497)) (node (lf 1482915) (lf 117661167575174) (lf 7047274569) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 136349911810076) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899384334) (lf 63228026183699) (lf 16443662517)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 66526963769369) (lf 3522841)) (node (lf 8043618171440365453450) (lf 35738222026781) (lf 53332287299617) (lf 3408207)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 13624369291) (lf 1876131) (lf 13624369291) (lf 13624369291)) (lf 4362477615) (lf 1744981) (lf 136904835801273)) (node (node (lf 30238247673863) (lf 14362124374) (lf 30238247673863) (lf 30238247673863)) (lf 101167352037526) (lf 51133398278171) (lf 3195179)) (node (lf 10335993998) (lf 11806492703664302850080) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 7046766631) (lf 5436448843) (lf 7315497005) (lf 9663963152))) (node (node (node (lf 1171471) (lf 11677769774) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 1761367) (lf 8658034785)) (node (node (lf 31337759301641) (lf 128657893703776) (lf 31337759301641) (lf 31337759301641)) (lf 66524816023593) (lf 53332555817037) (lf 3506487)) (node (lf 10625612834976674545680) (lf 1745101) (lf 57731273252903) (lf 3228003)) (node (lf 32438747488267) (lf 5436432399) (lf 1657395038865129552) (lf 10469212184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f2490c44f092d 0x1782491c7f104c2 0x99c43a49258ada 0x97c3f4492784c2) (w 0x10223f1c9270fc6 0x160a493c41d0a5e 0x1612494c36d06e6 0xe12495c187031a)) (q (w 0xe1c24b492d876e 0x24c63f18606925f 0x1ba2499c7cf0f09 0x167448149358f8a) (w 0x12fc40c493791fa 0x24ee3e787189273 0x23f2390c69f0e41 0x1f0a49cc9191272))) (q (q (w 0x24fe38d893d8f8a 0x25063e187c50f45 0x1b924a1c26706bd 0x1f143b949458f9e) (w 0x25262a489478f86 0x1674328494b8caa 0x1a843e6867a929b 0x25463e787c0929f)) (q (w 0x1dc44a9c7cf0f99 0x255e2a489558cf6 0x25342c189330f81 0x1f3c38449598b3a) (w 0x256e34e87888e13 0x79c16d495d8b12 0x254e4a987c092bf 0x258e4a689618cf6)))) (q (q (q (w 0x1bda4b2c93b0dc9 0x12fc407495192a2 0x25a617182da92cf 0x1e824b5c3eb1259) (w 0x25be3e6896d8f9e 0x1e6a4b8c67b0c0e 0x178436789738f7e 0x25cc39449758332)) (q (w 0x1aba4b9c3770bc2 0x6e411d46af8ef2 0x43c0fb833492ef 0x25ee180881892f3) (w 0x204a4bec9450f41 0xa5c198497f8966 0x260e12f835e9303 0x15224c2c7d70cf5))) (q (q (w 0x24c24c3c42702f2 0x80411e49318b3a 0x193e32786069313 0x1dc43d0835f0a92) (w 0xa6c008498b8e32 0x1f1c378498d8326 0xa260cc82890d96 0xb1a378c0f502d1)) (q (w 0xedc24f498f85de 0x165c24f4991875e 0x265615a829c9327 0x1c624cbc22d0cdd) (w 0x144445f49998e12 0x1efc35a499b917a 0x1544237896a8d6b 0x267627b84f50a9e))))) (q (q (q (q (w 0x424cfc6370c49 0x1de43bb49a190a6 0x1d0a4d2c71f1347 0x1de43a249a78f4e) (w 0x1bea376c6ed0e8b 0x1f3c3af49a98d36 0x1c2a4d6c7711357 0x1a1c45549af8f96)) (q (w 0x215c00849b19146 0x26ce427801090af 0x424dac85b0021 0x484091884b9096) (w 0xddc34c872e936f 0x1f4c33d49b98daa 0x26ee28d83848fa7 0x8c41b349bd8a3e))) (q (q (w 0x14d446d49bf8ce6 0x14444ce49c18a66 0x271634e86ea9387 0x19ba4e3c71d047e) (w 0x23724e4c5750aee 0xb2a4e5c52f0a6a 0x217c00849cd85c6 0x424e8c385139f)) (q (w 0x236c4e9c133026e 0x2756299853510a6 0x1c644ebc7cf0ded 0x19b24edc2cb13b3) (w 0x25ac4eec5750aee 0x277e288855109e6 0x1d3a3a9c7c50ea5 0xfcc33649e18f9e)))) (q (q (q (w 0x1eaa4f1c3850c8a 0x424f2c6070d3e 0x1e9c3ea4847908e 0x1bae33d86eb13cf) (w 0x1a7c37749e9847e 0x27b63a9874093d7 0x23a24f7c26906cd 0x27c645d889105de)) (q (w 0x22824f9c5170709 0x27d644a8891095a 0x240a4fbc9e10ee1 0x27e644a88bf05de) (w 0x66438187c90d99 0x27ee13481ac8e07 0x1b4414586930de5 0x238442981ac8d27))) (q (q (w 0x27f6392837690a7 0x1a660cc86990da9 0x199236ac09102c9 0x9b44fd49ff8c6e) (w 0x280602c833893f7 0x5a2501c9a506b9 0x64c1704a058272 0x4c442b4a07831e)) (q (w 0x5a2504c139026a 0x283609a8a0b8122 0x283e09a81310021 0x188a508c9af0df1) (w 0x4cc0b14a138c6e 0x1cf250bc0eb142b 0x286e3b88a198f9e 0x1d4450ec7cb0ec1)))))) (q (q (q (q (q (w 0x287e3c385868ea3 0x232a510c6370cc1 0x287a511c67d0d0a 0x1a0c481469b8d36) (w 0x19fc4654a1f8cfa 0x1a044814a25917e 0xd9a512ca250d0e 0x216c47d887d13f6)) (q (w 0x8fc49a86fa90b7 0x24d63e287408df7 0x245c4fdc43911e1 0xd7449d87cc944f) (w 0xcfc41c47cd8cf6 0xcfc45a4a299162 0x10e44644a2b907a 0x16742c34a2d917a))) (q (q (w 0x24443818304945f 0x28c642180108e07 0x23fa503ca070021 0x15dc3104a338ab2) (w 0x112c24d4a358ae2 0x74e0c781d28897 0x198a51bc7790fad 0x1e9251cc5730aee)) (q (w 0x12b44444a3b8d3a 0x1f3c3c94a3d90f2 0x6840d38318947f 0x290e12e835e9483) (w 0x1ec2522c43109f1 0x1f3c3d647b18f8a 0x13e41f683da948f 0xa541994a4989ea)))) (q (q (q (w 0x224c0dc88f09497 0x293e3e586f8949b 0x1f0432b4a518f5e 0x3cc076801094a7) (w 0x295e15a833294ab 0x214a52cc17b101d 0x14cc4754a5b83d6 0x297e3e3868894bb)) (q (w 0x29860cc80030d96 0x19520fec1fd0406 0x12fc32a4a638c5a 0x1ebe3e587ae94cb) (w 0x902528ca510591 0xc044094a678402 0x247417788c694d3 0x29b6176880e94d7))) (q (q (w 0x29be11e896506b9 0x1a2634586890005 0x26d2345c12702c9 0x254432b4a718266) (w 0x1f2c37349518596 0xc044074a738e16 0xbb4177881e94eb 0x26664cc832894ef)) (q (w 0x29e645b82011111 0x29ee43882ef10e9 0x225253ec52f1201 0x4e427a4a7f8a5e) (w 0x29762978a5c9503 0x1c42541c2830655 0xbd4532469f8d3e 0x29960dc85888e23))))) (q (q (q (q (w 0x15960ca85710ac9 0x22aa542c69d0df9 0x2a1e13c82830672 0x8fa544c57d058d) (w 0xbbc1af4a8b92fa 0x294e2ce8a52951b 0x2a3e21382610c0d 0x184a548c59d0cad)) (q (w 0x25b439e4a938c56 0x1a7634e871c92db 0x1e9254ac62b0cd9 0x18ac338469d8d3a) (w 0x2a5e17a880e8f4b 0x59254cc2830c2d 0xbb44094a9b80b2 0x145628a89f2953b))) (q (q (w 0x274c27c49f389e6 0x2a860648162953f 0xb22551c4770c89 0x176454a4aa593b2) (w 0xcd2554c611154f 0x13ec3d24aab89de 0x1e5e3d38796955b 0xc9a542ca850f11)) (q (w 0x8042e04aaf8506 0x1e563e587949563 0x19ca559c52f1369 0x29d41ad4ab58bb2) (w 0x2ae634f8324956f 0x1d2255dc1390671 0x2af639287498f8e 0x2a239ac7c70e69)))) (q (q (q (w 0x19e44a14abf877e 0x33409b89b29287 0x22ea560c4f309ee 0x27843d04ac38a6a) (w 0x2b1617a88ca93c3 0x126c563c3b10741 0x274c0b14ac98942 0x2b2e29988bd01ea)) (q (w 0x5a2566c96b0aa1 0xac0b34acf89e2 0x113c27c4ad1805e 0x2b0c4278aca95a7) (w 0x1f143c34acb95a2 0x257e4af81d295a3 0x13ca56ac50f0709 0xcc2504ad78a1e))) (q (q (w 0x11d41c24ad9805e 0x22f456c8a9e95b7 0x2a7e561884f0a66 0x22f256ec033093d) (w 0x2b0c2238adf8a66 0x14445604ae1953e 0x1952571c533117a 0x1bdc35087c10f4a)) (q (w 0x4e44518283058e 0xe1417a850f09ee 0x1334265880b1196 0x6bc46186790946) (w 0x23245708acb111a 0x2a7c29988bd089e 0xbc019849f1586 0x22fa37bcac315c6))))))) (q (q (q (q (q (q (w 0x1bde37b8a9f8a5e 0x14cc45f899b0a99 0xe841d883af0a5e 0x13d2565c0330b2e) (w 0x3b42504ae187da 0x2b7c5658ac308a2 0x4cc0b44ae38022 0x2b8e4278ae295cb)) (q (w 0x132c24b84ed1339 0x14bc29988bf117a 0x2b8c02f8acb1186 0x125a573cac30dee) (w 0xf4c1c28447098e 0x2b0c4618533117a 0x14bc45f8ae71596 0x2b62565c6f715c6))) (q (q (w 0x22f4017802b159e 0x2b0c37b8acb0a66 0x2b2e23b83848def 0x153a567c3ef07b5) (w 0x17c1ed4ae388ee 0x131c265838495cf 0x22fc45d849b15d3 0xf64297853509e2)) (q (w 0x2232278c05f1186 0x2bae17182f505be 0xfb42978551117d 0x13c60b484f107d6) (w 0x1d82576c4d30709 0x68418d4761949e 0x11bc2768acc949f 0x22fc46184a1093e)))) (q (q (q (w 0x22ec29988bd0a5e 0x2b845744aef8a6a 0x274c00884510936 0x213c4618aef005a) (w 0x14bc45f84f100b6 0x14d445d8533117a 0x230c574854e89e3 0x2bc610088a295df)) (q (w 0x2bce2eb85eb0ac9 0x2bd60fb8201118e 0x1a843e08a950ca9 0x1f8c57a823d0dca) (w 0x24c57588a310ea 0x19e427b8ac10272 0x10a403f84f10dee 0x113c0b3855107e6))) (q (q (w 0x1334465880b0946 0x13c42798aef093e 0x127a372ca9f1586 0x1b9456f4a9595d2) (w 0x22f42878a948dcb 0x230c2978533117e 0x266a372cac30dca 0x13ca54ac5510a6e)) (q (w 0x143456a44f189e2 0x2bae06681629583 0x14cc54a4aef8936 0x2bd62598654952b) (w 0xe1457bc3f30ce5 0x230c278844715f3 0x22f43728a95075e 0x13c629a88bb0a66))))) (q (q (q (q (w 0xfc41c2850d15bd 0x230c54a83af09e2 0x231a278ca9f0dca 0xb22372c8c50ab2) (w 0x144454f4a119422 0x13d402f8a54952b 0x13c4427844f09e6 0x213c52a4afb952a)) (q (w 0x13d257fc4f115fb 0x17c2794b01952a 0x2bfe54a8aff1602 0x19a432181eb062d) (w 0x16742ec88cb0cda 0x94c33c86070c0a 0x2aa655485bc9603 0x1e8435087930f5a))) (q (q (w 0x1bdc2f882511602 0x231c46285590826 0x153437b83b90b32 0xf541c2856701ea) (w 0xf0c1e9806100b6 0x213c461813709ee 0x2bec4648a95153e 0x13c424884950862)) (q (w 0x213c52a8aff088e 0x275c3d0449589e2 0x161c54282ca89e3 0x166c31586608d43) (w 0xb8c2cd86688def 0x1eb615a83168f27 0x198433281f10b61 0x2a160f78668909f)))) (q (q (q (w 0x1256561849515bd 0x1bba54ac7970b81 0x257c17046ef93ca 0x3ac0b180cb13cb) (w 0x200e4018010953f 0x125a561c25306d1 0x14cc42b4adf88e2 0x23ba57fc0ed15f7)) (q (w 0xa0c5084b018a66 0x9dc1b34a119506 0x181a541c1a3034e 0x1e843024b038f46) (w 0x2c042a58af8960b 0x28a57cc4cb098e 0x22c05282750082 0xc52f8724960f))) (q (q (w 0x26f42a8472586ee 0x2c042658af914bf 0xbd41008a1095f3 0x23cc43d88f51152) (w 0x14cc449881111ee 0x22c0b2810f141e 0x11ec21786210cc2 0x17ac2f785930b1e)) (q (w 0xebc1f883a1070a 0x2be42a9854f092e 0x2c0400680f501b2 0x26541b24a0f95fe) (w 0x17bc2f685629423 0x9ec1408a6095f3 0xaec0f581ac9613 0x2c2e1b383651482)))))) (q (q (q (q (q (w 0x188a586c53311ed 0xc6413b82b515f2 0xd9c1b281eb1482 0x10ac1dc8a211616) (w 0x11c41f8845d070a 0x283c24885530a9e 0x3b457f800d1602 0x11c42a74a0f81ea)) (q (w 0x2ba41c2849b15ff 0x66e0cd80109617 0x10a404a824706cd 0x15c4c88b011616) (w 0x2c3e58089bc9617 0x2c2c2a984cb0aa2 0x283e507816702c6 0x153c1db84cd13c5))) (q (q (w 0x13bc0cf885f0aa2 0x2c2e223844f13a6 0xd9c1b281eb0631 0x2c4e288854e9623) (w 0x283c58581630922 0x2c5604581649617 0xebc4e88137085e 0x126c2a9849701da)) (q (w 0x295258bc50f0a1a 0x13e40b1816500b6 0x2c5c574885f13a6 0x217e5078b0b0a1e) (w 0x4cc1db84c713a1 0x15442a783eb00be 0x2c2c42f84f309ea 0x2774574485f941e)))) (q (q (q (w 0xe0454189e293a3 0x113c277855113a2 0x132c266846f02c6 0xa5c0ad813e93a3) (w 0x14cc44949e385c2 0x2c2e2998810941f 0x2c4258bc5570c45 0xfd454180d713c6)) (q (w 0x13340b180050aa2 0x2c04574846f08ba 0xac04684a113a2 0xb424f80070126) (w 0x278e42f80f302ce 0x278a58cc29705c1 0x132c4e88b01137a 0x23401684a1093e))) (q (q (w 0x217c07981670126 0x154c1f8854e90bf 0xde41bf84d713a3 0x2c6e17182d893c7) (w 0x2c760b280c502cd 0x238258fc85f1381 0x144427a4b218a6a 0x4cc0b180c91647)) (q (w 0x25ac2a74b25963e 0x14d44d04b278aa2 0x2cae14b83389653 0x238a4dcc9b90331) (w 0x2cbe4728b2d8bd6 0x2cc62a883b70a9d 0x2cd658f8b338a22 0x278a59bc4770cd9))))) (q (q (q (q (w 0x277c336845b0c6e 0x234217837f07e6 0x267409b85351342 0x2c7c28885510a9e) (w 0x2cd442f8b21164a 0x2ce629a8878966b 0x116c59dc6370cd9 0xfcc1f589e309e6)) (q (w 0x2c7c2a88b2506fe 0x171c3364b2590be 0x11bc23b84f307b6 0x153c1db8b25070a) (w 0x2cd40b281370aa2 0x217e42f8b21163e 0x217a590c3b90aa5 0x20ba42fcb1f0a22))) (q (q (w 0x158a58fc8db0232 0xfc1c245638ae2 0x14bc47f403f834a 0x2cd6297887c964b) (w 0xe7a59ec0c901f1 0x280c2a2439f8762 0x2cfe21385489407 0x126a3d4c7790f51)) (q (w 0xf4427b4b41889e 0x11ec3104b438a2e 0x2d1e2888670968b 0x2d262d784cf0cc1) (w 0x2d2e33081f10cc9 0x2d3625083b10935 0x276616489d906bd 0x13e2349c6930331)))) (q (q (q (w 0xa5c3144ae195c2 0x2d462148550969f 0x254e33d89530ca9 0x1f425a9c9550a89) (w 0x19ec2728b55943a 0x139c3b082c896af 0x1c923b0c4390506 0x126a5acc3c50796)) (q (w 0x2b9c2794b5b899a 0x18743224ae789ea 0x4e41994b5d856e 0x170c191861696bf) (w 0x103450d854096c3 0xed40204b63883a 0x27dc2a44027804e 0x10cc39249f7891a))) (q (q (w 0x13445764b658876 0x2d9e15b833095db 0x167425f89490cad 0xe1422383d89293) (w 0x294011804096d3 0x1ea43bb40238152 0x2dae14b86228f53 0x2db62cf84250bfd)) (q (w 0x2dbe2a48a1b0811 0x20125b8c33310e5 0x10742ff4b7381c6 0x2dde10a8b2a96eb) (w 0x15125bcc4190a91 0x22c0af4b7b897e 0x1e042af858296fb 0x19ec51b875696ff)))))))) (q (q (q (q (q (q (q (w 0x1f463e8867a946f 0x20125c0c4fb0ce1 0x1cbc1bb4b83897e 0x2e16119815a8e5f) (w 0x21d45c3c17b1009 0x19ec4f387889713 0x15323c4c59d0b06 0x171431049e78826)) (q (w 0x1d5e3bc87569717 0x153a5c5c63d1715 0x10225c6c47708f6 0x1a7c3ec4b8f8826) (w 0x17fa5c8c67b0656 0x220c2ce894d1282 0x1c0639187009283 0x2e4e33d82c90fb2))) (q (q (w 0x2e4a5cac05b02c9 0x274a5cbc0e305ea 0xc424d49d39086 0x5ec5a94b99892e) (w 0x250620e89409737 0x19ea5cec2e306d1 0x1e9e3d387d58faa 0x125a5cfc7010599)) (q (w 0x128c5d0cb990742 0xcc01882de9747 0x2e9e1888668974b 0x2e2c5d4c5e30709) (w 0x10743024b8b9102 0x2eb6266884e9757 0x74a5d7c4cd0a99 0x2ec616c82db005e)))) (q (q (q (w 0xe142378473109d 0x2ece5c588810bc6 0xe342ff89e10911 0x21e451e8683083a) (w 0x16742f183850892 0x17644408bb31112 0x14ac4418b8b0862 0x11345d44bb390fa)) (q (w 0x2e2c5d9887b1102 0xfdc1f9854c9753 0xfdc1f985509767 0x25be4b7867a976b) (w 0x2bfa5dacbb51751 0x2ed41c28aff88de 0x2e2e5d48b8b1102 0xb625d4c59d0b05))) (q (q (w 0x32416d4bb5861a 0x2e2e2f58b8a976f 0x1f42394c72906ed 0xca4385c70b0f96) (w 0x2eee4aa85409773 0x2e2c31b866d09f6 0x10745d084a30a56 0x210e4218a54977b)) (q (w 0x1f5c29b8b350cf5 0x128c2a087770ef2 0x13ec59a8ba1083a 0x2ef443d83d109e6) (w 0x1f5e44083850a6e 0x1f5c43e84cd1741 0x21f44de8b3a8faf 0x153a52ac8810d06))))) (q (q (q (q (w 0xf4456b4bbd89f6 0x167c3b78b7e95af 0x5c0018b650d2a 0x122424683cb0876) (w 0x1cf43a78927081e 0x1dc43bc87cf0f16 0xe3429685410eee 0x7a42d8473d883a)) (q (w 0x1d3e06c816683d3 0x21f23bbc4130aa1 0x147c251887b0e7a 0x2cec42784fb0a2a) (w 0x21fc42088770c6e 0xf7444185b50c12 0x1f5c43c8881070a 0x125a39ecb8b14aa))) (q (q (w 0x1cb41bb47d789b2 0x2dfe4b086568e5b 0x17843e282251605 0x19444a087990f86) (w 0x18843be862b0f8e 0x210443b85570abe 0x19f42da860910fe 0x178620e88830b3a)) (q (w 0x15043ccc4fb0cd9 0x1e1431587cf0ee2 0x167433e858312b2 0x1e1620e852b1106) (w 0x1f0e39e84d91741 0x14cc25189610ca1 0x26f4336862b1742 0x19f44408b8b0f86)))) (q (q (q (w 0x220c39e88890b3a 0x1f3e1e889f28f87 0x28f41c685e10f09 0x22241ee88831716) (w 0x22043e7887910f6 0x17844f1887c8bc3 0xe143e7887b0f86 0x25ca2f0c73d1102)) (q (w 0x2af41bb473d844a 0x213c23a8b3a8f0b 0x1f0e31c8b8b1102 0x17823b3c7790ecd) (w 0x4f427c47c38f86 0x1d7e49d875e8f9f 0x220a49dc63d0bc1 0x258c44149418f12))) (q (q (w 0x178423a866c92b3 0x1e224b9cb8b1276 0x22244418879071a 0x15023c4c6210aae) (w 0x2e843c44abd883a 0x1e264b9893b0f86 0x2cd459c84c71741 0x58a3c4c5e10f12)) (q (w 0x1c2c193493b8196 0x1e1e49a87868e17 0x18f449ac51b0cd9 0x2c0e33f887d12e7) (w 0x1e224aac9550a8d 0x17843e188891606 0x1e9c3a145e19716 0x19ec5aa84e68e87)))))) (q (q (q (q (q (w 0x154a3d3c1190f13 0xcca3e1c55108ea 0x2dcc4384b03824a 0x2d560638162966b) (w 0x25025b9c9bd0cd9 0xe342044bbf871a 0x2f0e1c689269783 0x2bfc2f0c5eb0bc1)) (q (w 0x2bae0648aea95ff 0x43c0b14bc588b2 0x58c02b8166978f 0x2f2e079849e9793) (w 0x2dca5e6ca370911 0x17845c588810c32 0x2c9e1f68b26979f 0x2f125e8c3f10aa5))) (q (q (w 0x175a57fc5e115fe 0xe145e78b8b164e 0x22042f08aff0892 0x58c196813e964f) (w 0x114c5e884911792 0x220422483850a42 0x2f164e88384865b 0x178457f88810892)) (q (w 0x13344ac888897a3 0x18ac5e88bd38946 0x14cc5e7832d0c46 0x2c9c2f08aff10f6) (w 0x220430e8b72865b 0x2f461c3840e964f 0x153a5eac2ed06bd 0x2c9c311862b17a6)))) (q (q (q (w 0x21ec2998aff065a 0xcb65e785e11716 0xe344e884a31799 0x113443c8b39070a) (w 0x10c4440832d089e 0x2222196c8830bc2 0x295652a85e18cfa 0x1992196cb8b065a)) (q (w 0x6542b14aff861e 0xa8e0c982a28ac7 0x19120e8c18f03a1 0x6542b346458aee) (w 0xa860c982a08acf 0x85a10cc1910431 0x63c0ea42178322 0xa7e0c9829e83ab))) (q (q (w 0x17a214ec1930539 0x15cc2d845e98aea 0x16ce2b985b28b63 0x1f8a4cac1931329) (w 0x15dc5514b27869a 0x2be60ca8af89547 0x25325aec57716b9 0x15bc319494d8cfa)) (q (w 0xe561b683948c67 0x8221e7c36f079d 0x15ac2d442098312 0x18d62b786348b53) (w 0x6fa145c18b0515 0xdc422241bf830e 0x11061b88440888b 0x81a221c3710885))))) (q (q (q (q (w 0x61c0e142078312 0x7060c381c08387 0x156a2aec18d0ab9 0x6342af455b831a) (w 0x1c4633f87108abf 0x23a24c3c683130d 0x64c5084b8b952e 0x2cfe3418b3e9423)) (q (w 0x1c0a144c18b0511 0x1a0c5b1470390da 0x7f60c481fc96c7 0x2d624fbc52d13ed) (w 0x1a1c5014b5986de 0x2dbe2978b6e9407 0x25225b2c37116c9 0x1a044c549498cfe))) (q (q (w 0x1a5634a80029317 0xa34bc6970005 0x1a3c001468d8d1a 0xe34880028d1f) (w 0x2ea028c6a900a1 0x1b2c0cc40bb8d66 0x1aa636681988d23 0x662359c6cf0331)) (q (w 0x1b4c0cc46cb8da2 0x1b3639383768333 0xfa21bbc72b06ed 0x1ce41f446cf8e76) (w 0x19ee3ec867a87d3 0x1aea367c7cb0d9d 0x1de435e46bb8f8a 0x1463bc80508d7b)))) (q (q (q (w 0x1afa358c7230d61 0x1c8c36246bf8e46 0x2ee39180ba8d8b 0x1b5a368c7c70ef9) (w 0x1f1c36e46d38f8e 0x1b763e486de8daf 0x1aa2346c7c90d19 0x1f2436646a98f92)) (q (w 0x1b7e3df877e8d9b 0x1a3a352c7bf0d49 0x1efc359468f8f7e 0x1c8e3df87288d67) (w 0x1b2a001c79f0005 0x1e7c1bb46cb8f3e 0x1a9e3b786a686ef 0x1d2a35cc76f0d71))) (q (q (w 0x1dbc34a47278ede 0x1ca63b7872c8d2b 0x1b6a355c7170d55 0x1c5c38346db8e2e) (w 0x1a5e38b86968e0f 0x420c7c18f0021 0x654008419f833e 0x6160c28010832b)) (q (w 0x420c8c1910021 0x67400841938326 0x1c5e42e8010833b 0x42395c8630021) (w 0x208c008472d90d6 0x1cee43780108e73 0x423a5c8670021 0x240d640118fc2))))))) (q (q (q (q (q (q (w 0x3600681ac8013 0x1572007c00f0359 0xdcc2ad41ad86e6 0x15761b9855e8ab7) (w 0x156a0d6c5690359 0x15a42ae455b8ad2 0x157e2b885668abb 0x2d722b3c57115f1)) (q (w 0xfcc2f4476f88e6 0x1df62978b628ef3 0x1d823bfc67d1261 0xb7443847618a62) (w 0xcb62f5832c85bb 0x153a3cfc3c91781 0x287439f47bf88de 0x1f1e16889948f8b))) (q (q (w 0xb823e4c0cf0c45 0x240c947cb8056 0x1f2422c47d9801a 0x13ec2a847c98c42) (w 0x208e4a78a528fc3 0x1f4242ec33f06b5 0xf245ab4863943a 0x58c01480f890cf)) (q (w 0x17410b486b82ca 0x1c06489e490df 0x294e06683329263 0x1bd257cc94f0e31) (w 0xf4c27b46f58d2a 0x2d5e1f98a5487a7 0x18a25a2c4711689 0x592239c62308e6)))) (q (q (q (w 0x13a45aec07f021e 0x26144d38767081a 0x81a5b1c3c90faa 0x176449a4bc18236) (w 0x155c3ea87970b7a 0x2b9c43d8ae30792 0x22041c2851b110a 0x1e5c3ea4935865a)) (q (w 0x24d45c6862095c7 0x1a2249ac881070a 0x1ca44fe86e31782 0xe3c1c4822107ce) (w 0x170c27284eb008e 0x1d9c20684090b7a 0x1f544c289a70f2e 0xf24420887710fe))) (q (q (w 0x146c3df8934971b 0x21ea3dfc881070a 0x2ce4299844915ce 0xe14196851b0f7e) (w 0xe24392432d9102 0x59402981528f7f 0x3ac0ca49358246 0x2be41af4b3981e2)) (q (w 0x2f3606484589783 0x6b45e7c6970f05 0x1d0e3a1840c97a7 0xa225ebc52116a1) (w 0x24fc32b4bd983c2 0x24518493f86be 0x2d925edc00d001e 0x3d424f4bdd8712))))) (q (q (q (q (w 0x2f86003813e97bf 0x59c0b18bc9012a 0x2f9603f816697c7 0x2f9e196851f15ed) (w 0x15425f4c51f0aa1 0xcb6196851f17ce 0x13a258bc279162d 0x3ac16d4be790c6)) (q (w 0x9e44b44beb8532 0x43c21884f492d3 0x2fbe1ce84a097db 0x146c5f8c63d0ce1) (w 0x2fd6440838517e7 0xcb45fa83f714a9 0xcb45fa8b570aa2 0x26ee44089ba865b))) (q (q (w 0x1d0252ac25306cd 0x2d625abc6110f62 0x1f142724bf5887e 0x2fe62f5888497ef) (w 0xa825fdc2e306c9 0x2ff619a83310262 0x2204189831517b5 0x30064dd854e97ff)) (q (w 0x13aa601c0e30915 0x19c2602c40d008a 0x22041c284771376 0xe245ac49bb9802) (w 0x301e31586109803 0x1e72604c7290f1d 0x2f3c2ad479d8e52 0x16f43cb8754979f)))) (q (q (q (w 0xf241c685590912 0x17ac4414c0b8872 0x303e0468166981b 0x59a608c13909ed) (w 0x3745ac4c1381e2 0x1fc3a74c158712 0xda412986068e9f 0x1f0432b82e30c96)) (q (w 0x192e3e086510f42 0x305e08780d902c5 0x181a60cc6410ce1 0x9da60dc35f0d3a) (w 0x27444dd4c1d861a 0x24c60678930983f 0x43c610c2790665 0x30963d887629847))) (q (q (w 0x56c0ab80bf01ad 0x30a601684a0984f 0x22041c2863d1701 0x30ae20e88871776) (w 0x10341c7804716c9 0xf245c685c3124e 0x1e5420e884110fe 0x2fe44c287450fa2)) (q (w 0x1ca43c08b8d835a 0x19442a085a509fa 0x1f4c4c2893d1346 0x222443b887f10f2) (w 0xe52616c579083a 0x169400d86cd0e62 0x1d143288927081a 0x10743e98985127a)))))) (q (q (q (q (q (w 0xf7443b887f09fa 0x11fc44489590af2 0x110a617c87b0792 0x1ccc3a6839506ea) (w 0x6c02280b70d2e 0x26ac49384e509d2 0x15043be87711432 0x210443b83c9185e)) (q (w 0x15e443d8c2b083a 0x2fe423f888912b2 0xf744448959185a 0x15021bac87b1856) (w 0x10744c289a31702 0xe1c21884968e67 0x1cca615c4e51703 0x2f6a1bac3750c56))) (q (q (w 0x5d45014bdb9102 0x110e3c284429407 0x1a5a3c2c4fb0ce5 0x13ac0258c2d815e) (w 0x1a5a617c3c90b82 0x185c0588b59180a 0x19cc2ec8c2f0ab6 0x13f4394872f0f02)) (q (w 0xe241c784fb09fe 0x12242458541071a 0x28743ca87451346 0x1f444c287530f62) (w 0x21dc43f841d0fa6 0x301643c84391082 0x122427283fd0a81 0x26143a98a1d1346)))) (q (q (q (w 0x21f21fec7d30fa2 0x6c1ca4c05980a 0x10742068927185f 0x2ab426e86109863) (w 0x1e0461883c90ab6 0x169436687290e62 0x21dc43f85ff0b3a 0x1ec420e84fd09fe)) (q (w 0x1e844c287450fa6 0x222455a8c33929e 0x301443e84fb08fe 0x2eee20e8bba980b) (w 0xff2602c87d180a 0x30141ba43fd8872 0x30ca1bac87b10fa 0x12b444487850bb2))) (q (q (w 0x149c1c24c059112 0x15ec2ff4c338a4a 0x1e842de8c31124e 0x26144a787950e8a) (w 0x2e0c1ba4c358fa2 0x2cda1bac88910fa 0x4645b84b3788ea 0x1cc46174b71821e)) (q (w 0x14e4366840d0812 0x2e0c5dd45398976 0x137429c4c379112 0xbe430889530872) (w 0x1e040cc855b0c5e 0x169c2d282630e52 0x10742ff86050b3a 0x1f4c3d889850e8a))))) (q (q (q (q (w 0x13f427f87d51476 0x136c29b83748a73 0x30ae61589269873 0x21d2602cc05186d) (w 0x181429c825306ce 0x1f5451d86730bb2 0x222461b84fb083a 0x14e643f88771082)) (q (w 0x181c31781d90331 0x16742ac894d0b0a 0x107461a8c310bba 0x28ec3e9893d15a2) (w 0x1146164c318faa 0x30c421c848b09d6 0xf24493840d0036 0x1cbc3988c050a72))) (q (q (w 0x13fc27e86cd0e52 0x1d9c61c83a3186e 0x10744c287450eae 0x2224420887710fe) (w 0x125c064845c8a73 0x2e0c4444c05893e 0x10346178408985b 0x123400b8410985f)) (q (w 0xf245fc4c31871e 0x107423f8883185e 0x21dc43f86cd0e62 0x195c158863297f3) (w 0x2fe42ce894d185f 0xdd41d183770f72 0x1f4c4c2893d0e8a 0x14dc444887710fe)))) (q (q (q (w 0x30dc27e84ff09b6 0x18821bacc2d0a72 0x19425fcc63d0892 0x13744934c2f985e) (w 0x2e344414c358912 0x21dc43f87290f02 0x1d1461a8389071a 0x13fc3e989850ea6)) (q (w 0x30dc1ba887909fa 0x188a1bacc2d0a72 0xf8420445398c7e 0x5c34b4b8d87c6) (w 0x30b620784090092 0x30b261ac2ff0331 0xe24244848d087a 0x142c3b5876d0e46))) (q (q (w 0x58609381608edb 0x2cc2228c2d0e99 0xe2461bc489091a 0x1fc0b04c398832) (w 0xd9443a416181b2 0xdac43a4c3b82ea 0xd56302825306aa 0x30ec3b6836b87ce)) (q (w 0x210443b887f05c6 0x5bc4024c3d883a 0x21dc43f876d187f 0x182c245476d9082) (w 0x209420685bd02c2 0x1db428483e707c2 0x1d4c43d8c3d12a6 0x1d143e887950fa6))))))))) (q (q (q (q (q (q (q (q (w 0x268c2a487d51476 0x142a3b6c41d130a 0xdac285c7230ed6 0x21fc171836b9876) (w 0x30fc285476b90ee 0x188261dc87710fe 0x155c2458c3d8862 0x209420685bd02c2)) (q (w 0x30ec28483e707c2 0x30e43b589530c56 0x17ac442876d110e 0x1d4c42088771106) (w 0x1d143e887950fa6 0x268c2a487d51476 0x21e451e841d130a 0x1dae1ba887b1112))) (q (q (w 0x2504244860b186d 0x1dac2bc838d129a 0xdd4444884110ee 0x1d4c20e8a3d10f2) (w 0x26143a287d3127a 0x73c4e984f68c17 0xb8c53d82df14f6 0xb8c20683c306ca)) (q (w 0x25644a980d902c2 0x118c23688250916 0x1d4c3a2860b0a0e 0x28f420e87d3130a) (w 0xdd443d888910f2 0x2e4220416189f6 0x156a305c6130c22 0x1241e7476b8f02)))) (q (q (q (w 0xdaa1e7c40f0812 0x254c32882e30b4a 0x1f4c49e887710fe 0x268c2a487d51476) (w 0x107427d87a5130a 0xb8c2ec835486d7 0x15241b58a630ce6 0x24f427d8889083a)) (q (w 0x28ec4c289a30fa6 0x12821aac3750faa 0x107420483871086 0x13cc27a83c300be) (w 0x1d141aa8887089e 0x21ec0b084fb130a 0x3dc5f7416186ea 0xdae1d884d886ab))) (q (q (w 0x3bc31284a108ee 0x181c1f3873c86eb 0x127a3b6c59d0bfe 0xf842de4843870e) (w 0x2e0c0b0494187ce 0x1a643c841619112 0x5860b08bba8f23 0x15124acc397092d)) (q (w 0x209251ec35b134a 0x2e0c0b04a63987e 0x4e40b141619112 0x2e0e1ea84f694f7) (w 0x127a501c33f1405 0xe641c24bef873a 0x30e613c82c8986f 0x116a61dc71906bd))))) (q (q (q (q (w 0x2b5c620c4f7019a 0x310e1bf850f07a2 0x194a622c0cb05b5 0x2efc4414c478bee) (w 0x31261c68488977f 0x1232529c0cf14a5 0x8ac4374c4b871a 0x98c0cc4c4d8666)) (q (w 0x31461078334989f 0x314e1bd83af1809 0x31561bd83971809 0x185262bcc530aa5) (w 0x29543034c598862 0x316e2ce87d51476 0x2cc42a88af71375 0x317e1c78b5898bb))) (q (q (w 0x364245848f094e 0x1394087811302c6 0x1f443a98a1d09ce 0x210443f84390fa6) (w 0x315a253c3a31112 0x21ec25388790996 0x26f42918511104a 0x21f44408c5d09f6)) (q (w 0x13da253c88702c2 0x2c06683db87b6 0x2d1a62ecae708b6 0x316c3bf4c618c56) (w 0x2d8c44285eb1106 0x22242a984130856 0x2cc4288887b09f6 0x58443e84a7065a)))) (q (q (q (w 0x6fa3bfc7d51476 0xc0c17a80e10db6 0x195c2c3848d0f06 0x2efc2ce838d0aba) (w 0x22242da85eb1106 0x2b443a984a70c12 0x2d925dfc7d3127a 0x30c42748417022e)) (q (w 0x22141e4886716c6 0x132c43c8805177e 0x28744d3877f0946 0x1f4c3e887d50ea6) (w 0x13ec1d1884110fe 0x144443d8523104a 0x21f4253832d1662 0xa5c16c416182c2))) (q (q (w 0x1dfe3d28952894f 0x2fba5b1c6990f79 0xe645e54bbf81e6 0x28c61ea8b691462) (w 0x13ec5b4c41d12a9 0xf3c39a89fc9797 0x12ac1c683e10e6b 0x316e234841d1786)) (q (w 0x28c2631c399093d 0x13d427b8b4308a2 0xa1c30a4a319102 0x12439b862b0d1e) (w 0x249c20783cf109e 0x127c21883870732 0x3cc5cc850910e6 0x49c00988250272)))))) (q (q (q (q (q (w 0x316c43c8a3113a6 0x10742a385490946 0x26143d889a71346 0x17ac44187d30faa) (w 0x210443b887f1102 0x5842da887b110e 0x26fc5ff8364879f 0x5841e78b8710ea)) (q (w 0x107461f8546879f 0x146441289851346 0x21f41e7873789f6 0x30242d443cf90f6) (w 0x302620e85469463 0x2aa261fc07f02c9 0x13d427b84310786 0xf0c61f840c9553))) (q (q (w 0x319643d8c5b89ee 0xb8416f82b50545 0x31a607881cf18cf 0x18140f183ad1371) (w 0xd0433985d90bfe 0x21c414183270686 0x21cc412850918d2 0x4e44e98133024e)) (q (w 0x15242348c65021e 0x269c51d89a30a8e 0x1f443ea8985135e 0x221c420887710fe) (w 0xe3443c434190f6 0x6bc0198589093e 0xa0c43880f105c2 0x1e943094c6584f2)))) (q (q (q (w 0x128c4398c6518d7 0x2aa42a4813913a6 0x2b443d887951346 0x15643e987d1130a) (w 0x221c20e83411106 0x298a1a0c87b110a 0x269c20e8c5b024e 0x21ec43e83410faa)) (q (w 0x128c3324341879e 0x1cdc1a043cf85c6 0x2f421a0c87b10fa 0x1cde0b4849f00fe) (w 0x21ce26784c90709 0x24b24e9c0f717dd 0x13ca496c47507e2 0x1e3c2d44bd19882))) (q (q (w 0x28c60f18a3097df 0xbc0f382d303a1 0x198a0e8c49f0b32 0x1cba169c6430616) (w 0x7443344c4188c6 0x17943394c5b872e 0x31b6321867098cb 0x2f42637c5e30ce5)) (q (w 0x1b5c1034c718786 0x2c4c43d4c738d22 0x1ec43084c758682 0x2b345e84c778fa6) (w 0x2bb428784d1159b 0x31d4266887b1102 0x19921a0c34102c2 0xc445ed4c758616))))) (q (q (q (q (w 0x17fc2cd866905a6 0x2e9a63cc5d90bca 0x2a243094c7b8b5a 0x98c1ad81990552) (w 0xc54402887502f6 0x1ca42cd866905c6 0x2db430285ff10e2 0x21dc43f85d918f2)) (q (w 0x107433981d71082 0x19c4315864317b6 0x13ec27f84fd18ca 0x1e8438c816110fa) (w 0x1f4c3d889a9129e 0x17ac44188870682 0x1cbc20e8c2c9513 0x12ac25280af078a))) (q (q (w 0xff427384e5091e 0x21dc43f8439071a 0x1d9c3ab87451082 0xff64438341130a) (w 0x21063348bff1711 0x17642f285ff0b36 0x12dc25e879c9713 0x89440283dd124a)) (q (w 0x16bc30385ff070a 0x21dc43f88810b36 0x10745dd81610f42 0x151c5ed8841129e) (w 0x19044a78771083a 0x30123cec1610c86 0x175a420c5b10766 0x249c1b383c30456)))) (q (q (q (w 0x30145c3838710ea 0x1d142da86410f3a 0x1dc42a38b89130a 0x21e426d8565083a) (w 0x253c3d08a8907fa 0x21f42f588830682 0xdec420479d82c2 0x1e743308b4b109e)) (q (w 0x220c54483fd10f2 0x584440887d0bd6 0x26ea1fec34109b6 0x2cd23cec37b06fe) (w 0x210632186650616 0x17944dd85af17b5 0xb1416e49bb8bc6 0x18ac32d861504f2))) (q (q (w 0x175a16ec1af01b2 0x13944cb865b8786 0x19b45a584fb17b6 0x10e442089bb05ba) (w 0x2cd216ec59b0b0e 0x2dc441249bb8622 0x319427d852309ce 0x185413c89bb17b6)) (q (w 0x210433086690c56 0x1ec424782dd0872 0x1f4c3ab876715a2 0x220c2b2838d130a) (w 0x221c1a084390bd6 0x307a16ec16107fa 0x21e41a084db18ae 0x1e1216ec3fd05ba))))))) (q (q (q (q (q (q (w 0x20962de83fd8bb2 0x18142ff83a71461 0x21fc2ec841d124e 0x1e142bc864710ee) (w 0x20921d3c4fd09fe 0x1e541d388830ab2 0x26143e887a10e8a 0x22141e48887129e)) (q (w 0x58443e834105ba 0x10e46158878874f 0x261443387450ece 0xb7444283c9110e) (w 0xe9e1d3887d0682 0xe1c1c68c0510f1 0x21064de854e904b 0x5842d58c1f074d))) (q (q (w 0x10e45de886690ff 0x22141a083a7110e 0x2e3c5d749bb85ba 0x31540e889bd070e) (w 0x26143a289bb10f2 0xf242af84db1102 0x19a41a082dd110a 0x7460b083a710fe)) (q (w 0x10242c185f50b79 0x1f443a28ad10f2a 0x156441289850fa6 0xe9c3ce81d11106) (w 0x136c16e88850792 0x2fd20e8c8870682 0x305c27542dd886e 0x19741b243a78916)))) (q (q (q (w 0x15240bd873310ea 0x253c3b88805083a 0x10de0b081d10946 0x21f23cec031073d) (w 0x10e46244437886e 0x30344ddca3710ff 0x128c21b84cd10f2 0x584443834103a2)) (q (w 0x1d5c3b383a69463 0x28c444283c9130a 0x10dc26688790872 0x221c1a081d10946) (w 0x18ec63a41d182c2 0xa5c10783308683 0x10de22a8628874f 0x28c650c89ab1855))) (q (q (w 0x13ca51bc5d90cdd 0x2cea544c3f707de 0xdfc26a4b358a2e 0x2a244394b7186f2) (w 0xa5c1994a89889e 0x18ec1498624970f 0x128c399887c9713 0x1cce0e881610c6e)) (q (w 0x2a264398a891669 0x2cd63d08a370bfd 0x2cd25c7c6370cdd 0x166c43e841d129e) (w 0x74439986370cc2 0xebc2a9473382c2 0x19841d98bde966b 0x18dc5908660977b))))) (q (q (q (q (w 0x5840e8832d09a6 0x7bc2d841618e66 0xdec320884e83a3 0x185c15686348e67) (w 0x17943374b218c22 0x2f7e2578c0297b7 0x19825facc190709 0x30363358c038772)) (q (w 0x151260ccc6f0709 0xdec2944947928e 0x98c1328698983f 0x168c0da85849857) (w 0x312618783648b47 0x126a62bc3ed15b5 0x126a63ac45301de 0x17c0b24c7988a6))) (q (q (w 0x31fe2d5866098fb 0x1522640c7290f75 0x160a641c5ff0f52 0x8142e14c858756) (w 0x321e237845c840b 0x6fa644c62b0c29 0xc443314c8b8b42 0xdfc2f44c8d8b5a)) (q (w 0x195c2fe835e991f 0x268c49e87190a92 0x17f64c287d3129e 0x122a648c7a90c0d) (w 0x10e42444c938872 0x325e2ce8606992b 0x123a64cc0eb02c5 0x2f4264dc4e50ea2)))) (q (q (q (w 0x327657684cd0a1e 0x306252fc4d314bd 0x14442a84c19937a 0x32863218664993f) (w 0x1982651c47b0709 0x21f2652c66d125a 0x134c4de4ca78d06 0x297e52f85529953)) (q (w 0x2fde1e48bf70f3d 0x19ba655c63f0ce1 0x220452f4cad8c7e 0x32be0b08ca70bc2) (w 0x19f44448af715d9 0x32c60b08881125a 0xcb4601c6371805 0x32bc658854e9967))) (q (q (w 0x326a65ac161194e 0x159441285d70786 0x221c21c85eb1106 0x1c04165482590f6) (w 0x13940d787691937 0x157c2f883c90b32 0x8ac0718825110a 0x201421c836710e2)) (q (w 0x19ac171830f17fe 0x314c330866910f2 0x146c4de83af0772 0x32cc4438cb509f6) (w 0x32c4440868510ea 0x21ec0b08ca7195e 0x1d82412c1610bc2 0x1a0c0b0476181c6)))))) (q (q (q (q (q (w 0x13441f58bd0910b 0xcb42f08aed099a 0x21f42888caf076e 0x20940b08881110a) (w 0xcb6286854e82c3 0x21f22f0c3150cd1 0x2c4c4124885910a 0xd920b0c88502c2)) (q (w 0x8c433748258576 0xb7c07582a2910b 0x1ac3674bff85b2 0x1b3e08c84e680d7) (w 0x822653c9f90ca5 0x201a36bc6910dae 0x211a657c8a1097e 0x5dc4034cb18242))) (q (q (w 0x228425988069967 0x32de18088a0996b 0x201a65cc05d0321 0x5b44034cbb82de) (w 0x32c60918cb0997b 0x2d4a65fc2150671 0xc0451e4cc1897e 0x14741c24a3d897e)) (q (w 0x14045014cc38a42 0xcec17b835a9407 0x331e09c84f8998b 0x2264007800d108d) (w 0x332e17f86989993 0x42a664c0091991 0x43c19440d381a6 0x11dc23786208217)))) (q (q (q (w 0x333e2378458999b 0x13ca56ac47515a9 0x592668c4f7019a 0x11bc5e64cd3824a) (w 0x335659884d6979b 0x26b62a289ad09c9 0x135a66bc2930661 0x4c44234cd988ee)) (q (w 0x286c2064cdb826a 0x30be6408c2e9437 0xd9a640c8991991 0xa6c1994cc984e6) (w 0x2940f6802699bb 0x167449f40278146 0x2fc0ad41ed84be 0x8c433940bf82ae))) (q (q (w 0xa4c31d8622927f 0x33861e385c099bf 0x338e0b3802d093d 0x339619a80cb0661) (w 0x13d2673c00b01f1 0xadc1504ce98a2a 0x33b62ec860499d7 0x33be06380290325)) (q (w 0x8f2678c47509e9 0x1bbc11f4cf393d6 0x2b8467883848ddf 0x33c6250849b0762) (w 0xd72572c0ed15c9 0xbb44ec49999332 0x276e4ed835e93b3 0x26d267acc87093d))))) (q (q (q (q (w 0x31c0c94cf781e6 0x188415b829c99f3 0x4dc5594cfb8c52 0x2b940b3816501e6) (w 0x285267ec9cb14ba 0x24c5598a1581da 0x272c52e8cfd0122 0x34062288ac899ff)) (q (w 0x18a2681c25304a1 0xadc3144d05889e 0x2982683c44f0c42 0xa743144d09843a) (w 0xcd2685c44f1a0e 0x19e44ec4d0d8422 0x4dc0998ab293b3 0x3b442b4d0f94ba))) (q (q (w 0x5ec4084d1181e6 0x345610088fe9a27 0xd7268bc0f302cd 0x225268cc33f02e2) (w 0x5b44094a9d953a 0x250e0bb89429a37 0x22aa538c13714e1 0x7fc34a4d159a2a)) (q (w 0xa0c1708a7e9a3b 0x1c64384832704f2 0x9742278d1914fa 0xb419f87f10942) (w 0x22ac419808d0056 0x4e40938d0f02ba 0x33fc43e8679021e 0x2a1c4ec4d1f9396)))) (q (q (q (w 0x2b4c12e817714fa 0x22c02d80590fe2 0x3b453f88131566 0x58c06c80f501e6) (w 0x29744e58cfd1a3e 0x23f24ecccff10fa 0x251411f81b90bd6 0x33b268fccff10fa)) (q (w 0x17ac2b285d70842 0x33b668f87a10cf2 0x2acc0458cff1245 0x58c0768cfd01e6) (w 0x2fec1644d1f9396 0x8f4690c6e91352 0x33fc43e8b250402 0x347c53e8a8701b2))) (q (q (w 0x16456983351156 0x3cc0768ab300b6 0x272c0b180f514fe 0x276445f8cfd00fe) (w 0x1fc68f8ced14ba 0x2b4c53f808b0fe2 0x3cc559805900b6 0x58c07a80ed19fa)) (q (w 0xd9253eca5d1396 0xd9c13b8a7f83d6 0x2ace67f89bf150f 0x2aca592c1b9047d) (w 0x23401684a109de 0x33f453e8d0f02ba 0x276445f8a5d1396 0x276607681629397)))))))) (q (q (q (q (q (q (q (w 0x200a4e5c52f1395 0x59252ec80f01da 0xe5c1c24a7d826e 0x79c15182da9567) (w 0x33b663381d30346 0x6ce0dd81b314c1 0x19c433783f70a51 0x33fe13087e699fb)) (q (w 0x1852687c2830c29 0x27ac11d4d1f8f5e 0x349614182c69a47 0x8ea5eac25f17a9) (w 0x15a45304d2792ca 0xecc24f4d2986e6 0x275c1634d2b877a 0x21411f4d2d8e32))) (q (q (w 0x126c0168ac69a5f 0xac6334ac78942 0x128c4214d3199da 0x4cc06481689087) (w 0x34d631b86209a67 0x34de093851909ed 0x34e607880eb1341 0x13da673c00519cd)) (q (w 0x34ee3e7845b08e2 0x33e269ecd3902d1 0x34fe16f82d901e2 0x23f26a0c47108b5) (w 0x11346744d438372 0x6bc11d4ce9870a 0x217e42f89ca9a8b 0x351e075893b05b5)))) (q (q (q (w 0x5926a4c5e70ce5 0x1a45304d4b8246 0x1564309406580ca 0x353631b8b6a80d3) (w 0x19c26a7c5e30cdd 0x265433785c91556 0x21cc1de87c90cc6 0x18840678d4f070a)) (q (w 0x2aae66686370c46 0x18dc55585750cdd 0x15cc5ed87d89557 0x19945a58661056a) (w 0x188c31080cf1556 0xe342074aab8c6e 0x354620e86069a9f 0x9026a9c4210c0d))) (q (q (w 0x10746414d558dd6 0x6e44f44c838d06 0x350e6a1889493d3 0x13da6abc4210fe1) (w 0x58a1e8c3d10a1e 0x10742064d59824a 0x2dd63418b749ab7 0x19ea6aec1390669)) (q (w 0x1a543714ab99572 0x243964d5f840e 0x1f626b0c90f001a 0x212a6b1c26d04d2) (w 0x3596457800d0012 0x7526b3c09302cd 0x10320eac2510bde 0x3c6b24d698f8a))))) (q (q (q (q (w 0x35ae09a83349acb 0x35b6277847108b9 0x35be337847b0c89 0x3c4d94d718ce6) (w 0x35ce4618009001a 0x35d604880931365 0x26ca32ac9470ca9 0x22ea6bbc131026a)) (q (w 0x31926bcc8c5071a 0x11626b7c5e51ade 0xfdc2f44d7b88e2 0x35fe338866f1afb) (w 0x8b42f44d81932e 0x36041bf847b0ce6 0x361606582e09b07 0x9426c3c2b50661))) (q (q (w 0x26d26c4c1eb03ce 0x362e45581350262 0x3a6c6c355158d 0x20a26c7c131115e) (w 0x188a6c8c80902de 0x12fc3ff4d938ace 0x12fc4084d95907e 0x19743104d9791ee)) (q (w 0x17bc5644d998936 0x22ac28088289b37 0x367e3c181ac9b3b 0x10326d0c3c90811) (w 0x4844ec4da38792 0x15441fa815a9b4b 0xaec18c4da78a42 0x362402e82189b53)))) (q (q (q (w 0x114c5644dab82ca 0x7566c481d49b5b 0x424ecc13113b1 0x36be049808f0122) (w 0x5a26d8c2490671 0x281a6d9c0f30126 0x72c1704db581ea 0xc4c18a80089b6f)) (q (w 0x36ee67c83389b73 0xce26dec13502c5 0xfbc5744dbf819e 0x22c0468a069b83) (w 0x3d40b34dc381ea 0x371e07a81629b8b 0x5a26e4c2a10665 0x295c6e44dcb99f2))) (q (q (w 0x373602c83349b93 0xce26e7c13502ca 0xad41974dd18542 0x59467783329ba7) (w 0x375631b888499df 0x9da6ebc5591135 0x373c6774dd9834e 0x376e02d8ad299df)) (q (w 0x37761e583c516c9 0x19c433782131af9 0x377e15d8d871afb 0x5440aa83f900f5) (w 0x2c5508a489bc3 0x379618a83689bc7 0xd926f3c2bb1afd 0x34b41ac4ddf9bbe)))))) (q (q (q (q (q (w 0x10a421583849a5b 0x26f428a85289bd3 0x37ae23d8c3307e2 0x198c33283bd03d1) (w 0xf5409784f683d3 0x37be20985529bdb 0x97c6f8c59d0c01 0x12244f684089be7)) (q (w 0x19bc6f586729beb 0x14cc1e487429bd7 0x37de321866e8e87 0x2e6a6fcc7b10c2d) (w 0x14dc4e58b9b8d0e 0x37f61e484e89bf7 0xe823c3c7870b05 0x37fe22e8c05000e))) (q (q (w 0x197c0f883bd0b65 0x8f4022832883e3 0x16ce10089450e12 0x8fa32fc2010b7d) (w 0x16ac1c24e018dda 0x1a1c1768bc09c07 0x25743ea4e0582f6 0x4645f3495d8ab2)) (q (w 0x22dc259880897cf 0x200c259873a9c0f 0x3c40e580349c13 0x63c69f40358126) (w 0x25fe256897e9c17 0x25fc40f84af1205 0x259e4b388dc92ff 0x9b4706c30d06d1)))) (q (q (q (w 0x3ac6c28c989c1f 0x153c1dc8ca29b0b 0x10ba4e8c55313a2 0x23a2651c37b06fe) (w 0x2e824b3c97f12ce 0x206a708c4970766 0x2402709c8ff095e 0xb7a70ac81d095e)) (q (w 0x9a41b14e17849e 0x146c2f486769c33 0x4c45034e1b86fe 0x387607a86f1026a) (w 0x36e4006800f0e95 0x387e18a83131216 0x388624b83b30cd1 0x3ac14a8db102d1))) (q (q (w 0xcd41088cf89b63 0x2ad43024e238666 0x1e84713c4fb1c4b 0x10744a78bbb1c53) (w 0x9cc13a8c809c57 0x38be289899c9c5b 0x9da718cae90aa5 0x132c56a4e339bd2)) (q (w 0x1de6118877895ab 0x35b2248c4911799 0x3d469c4bcd819a 0x1f6600787d89a73) (w 0x36da649c5311925 0x14cc3cf4d6d81ee 0x314e1db8c528f3f 0x320a43fc53310fd))))) (q (q (q (q (w 0x1bc469e4c838a5e 0x34a60c68d289a7b 0x35ba6dbc6831811 0x19f46f94d6f834e) (w 0x38862678e209be7 0x1cca221c3710885 0x1c63447338706 0x26ee29989ba98d3)) (q (w 0x377a6afc1891abd 0x15cc4e84ddf834e 0x7a651c81e893a3 0x378a6c6c0291b19) (w 0x19f44b14de38266 0x2c1e0028b0692c7 0x2eea618c5351861 0x19fc51e4bbb8d06))) (q (q (w 0x6ce0c381b2947b 0x32726fac5351be9 0x19f43254c9d89a2 0x38ae2978e2a8c97) (w 0x2f7a5b6c68316d9 0x14c464a452d8a5a 0x32562978d5a97bf 0x31ba6adc52f1b6d)) (q (w 0x14ac50145178a2e 0x2f563428bd49407 0x219a5ddc52f1775 0x5ec51e48678a66) (w 0x2fde29a8bf6947b 0x7b2605c5351815 0x14d44a741ed8d0a 0x1db633e876c9b6f)))) (q (q (q (w 0x1f32715c6831c55 0x312c44d4e35867e 0x29041b14c4b8bde 0x35964578d649c6f) (w 0x319a614c0291851 0x28dc3024e398396 0x3540908de09c77 0x13ec27a40d58016)) (q (w 0x38f62f688709bc3 0x161271fc2291371 0x145f04e418ab2 0x6fa721c16917c3) (w 0xe342c340218042 0x39163c1855c8b0f 0xa8a723c3eb07b1 0x1c0e94e498196))) (q (q (w 0xe8424f42a38546 0x393601482de9c97 0x7a2727c1211931 0xa641704e51839a) (w 0xadc7244e5381d6 0xb7a724c16905b6 0x5bc4154e519ca2 0x395e07581909cab)) (q (w 0x352a72cc5b71751 0x14541e94e5b8122 0x10bc2a643d399d2 0x33a61bd837f08e2) (w 0x26a0dfc6d9037d 0x1e442d440838106 0x1e46322866e8db3 0x397658a80550145))))))) (q (q (q (q (q (q (w 0x72c0c74e5f8116 0x23c0b34e619a7e 0x245c2ce891e9cc7 0x24542ce891c9ccb) (w 0x34007873a9ccf 0x3112734c9130012 0x24453e4c4581d6 0x23ac64988dc9cd7)) (q (w 0x39be1e484ea9cdb 0x195a738c3c90b85 0xf040204947928e 0x39ce1fd807c8783) (w 0xcca73ac2cf0661 0x21bc1994e77818a 0xc0e18189b890df 0x2ba273cc4390c21))) (q (q (w 0x16746a94e7b8a42 0x39fe2cd85989cfb 0x65273ace7504a1 0x15c4004800d001e) (w 0x3a0e14687d89d03 0x1fea742c00f031d 0x1b2c3894e878842 0xc5413683628e27)) (q (w 0x3a2e2f785629d13 0x2ea265accb51121 0x16743294e8d8ab2 0x3a4622786209d1f) (w 0x1f3a749c44f1731 0xf0c57947cf87aa 0x129c01782da9d2b 0x3a0c16d44a7852e)))) (q (q (q (w 0x1cba74bc02f038e 0x69c6f34e999856 0x12841d88ada9d37 0x12cc6494adb8936) (w 0x35c464786449d3b 0x109c4a54c8f9afe 0x39360158e4c9297 0x3a7e1dc83b70cd1)) (q (w 0x323c750c2311ae1 0x6fe35481be9d47 0xb6a354c3c309f1 0x73416c4ea581de) (w 0x37862188de09d4f 0xbd425980e312a1 0x3aa614182c892a3 0x3a02755c3131d01))) (q (q (w 0x2b4a756c30b0622 0x154a757c05d00c2 0xc5c3324eb1899a 0x276e33c89da9d67) (w 0x297275ac5111395 0xd6252ec47f01e6 0x3c40149c7938e 0x205c0048817001a)) (q (w 0x3ae652986249d6f 0x3c00680090e95 0x82c6724ebb9216 0x8f44b283589d7b) (w 0x3c004819092cb 0xf2450d85429d7f 0x27ac4c44543810a 0x3b0631b86629437))))) (q (q (q (q (w 0x22a43f385010a85 0x272c45988291156 0x3b0e2ac88f08a87 0x1a82762c3c911d5) (w 0x80444e46a18372 0x19fc4aa4ec79116 0x202433f8cc09d93 0x215a660c9cb1156)) (q (w 0x3b2e39c89b50a02 0x3400780091369 0x20cc0b588129d9b 0x5bc3ed4ecf8fe2) (w 0x15403d4ed182e6 0x255a03dc15b02aa 0x368c44e4ed38cfe 0x3b5e00680109dab))) (q (q (w 0x1d02766c8fb1d99 0x243954ed99352 0x3b6e483800d001e 0x358276ec2f51031) (w 0x1bb42064d61801e 0xf0c2e04edf847a 0x348e691867a9dc3 0x3b8e45081b91231)) (q (w 0x5cc29b841f0a85 0x33c22a1c8290fce 0xef44904cf1889e 0xedc4904ee58766) (w 0x16347084ee7875e 0xe1462b8b451242 0x13d45708ad31dca 0x11c6844c57889e)))) (q (q (q (w 0xd62684c23f0476 0x18ac58b4d279a4e 0x2b44329898f0b0a 0x14e258bc93d1352) (w 0x7ac7664ee98526 0x3bb601481629dd7 0xb32777c25f06b9 0x3bce0578ef18502)) (q (w 0x343a2f0c5ad0bc1 0x15cc3304d0f8872 0xf2448a4ef58aee 0x3bde207840d071a) (w 0x227477cc1b91229 0xd6277dc23f1312 0xbbc5e04efd8d0a 0x3bfe14b86249783))) (q (q (w 0x2a961768aa517a9 0x58a527c1a7149d 0x3c060928cef99de 0x3c0e25a84bb0e51) (w 0x1ef2782c9670cad 0xacc3198f079856 0xd6c32b8653096a 0x3b4c2ed8f029e13)) (q (w 0x3c0e3ea8a3b0bfe 0x2ffa5bcc4bb16f1 0x29d41af4f0b8c12 0x8f400c81c294eb) (w 0x23c6694f0d8476 0x7600e81c09e1f 0x260c19e833b1995 0x1a620e0c25f06ba)))))) (q (q (q (q (q (w 0x254a665c2f305d2 0x7144294f1192ce 0x4a609489a09e27 0x3c3278ace05101d) (w 0x161278bc6910da6 0x253278cc59d0372 0x1b4c5a98f0d08da 0x1cbc34889eb096a)) (q (w 0x8040e0833d0cf6 0x260c17f82f906ba 0x3c3604781648383 0x16745d480210b09) (w 0x3c6e388880e8043 0x2c5278ec7970b7d 0x24c4d04f1f8246 0x153c28e8de89e43))) (q (q (w 0x5a2792c5531e47 0x354a793c0d9021e 0x5dc4074f2984ce 0x203a796c7ed1e57) (w 0x11cc22c4f2f82da 0x27044a744738c52 0x1fc0d782509e63 0x18ec18986649e67)) (q (w 0x23744b3894a8c77 0x3cd618983649297 0x1a2c06c89c11725 0x305c5c94f3782ce) (w 0xad44294f398e16 0xd9c1b2826d04d2 0x18141fe85469e77 0x1c7438f8a3b1346)))) (q (q (q (w 0x3cf611781508e3f 0x16743298aa70c01 0xc861908b929e7f 0x1b3a0f1c1e30ca5) (w 0x119431a4f418a02 0x3d0e36986908c6b 0x3d162ac85ef11c5 0x13d462cc62b18b1)) (q (w 0x272c7884f47968e 0x335666a854e9e23 0x18dc31e88e91e22 0x3c827a4c6710c56) (w 0x3d2e0b181670242 0x5527a6c11d1721 0x26847a58121017a 0xa0c79b80930122))) (q (q (w 0x203c1768f4911ce 0x229c45d86851122 0x3d2623c815a9e6f 0x59427a80291679) (w 0x2cf60878b1f02c6 0xd6c38d893d1d1d 0x18ac31b88e913e2 0xcfc2f7867111c6)) (q (w 0x22ec4538f37105e 0x27040878f469e97 0x291c4a78aaf1396 0xa0c1ad87190e12) (w 0x22447a588e714da 0x229c79b882f067e 0x18dc3384f479176 0x3d3e34288ba9e97))))) (q (q (q (q (w 0x22ec7a78f2f1e8d 0x1c2a79bcf37105e 0x339c09f4f478506 0x398c0b28f51818a) (w 0x3d4e0478f370a22 0x23747aac17516d1 0x2da27abc8bb1396 0x272c46e880f02f6)) (q (w 0x3cdc27d88bb0a46 0x3cdc27d8f569eb3 0x38d27abcf59105e 0x1fb40b889c104ce) (w 0x20bc7ab85111ea6 0x3cdc45d88a71eb2 0x1c643848aae9e6f 0x22ec3428f369ea7))) (q (q (w 0x1ec1fd815a9e6f 0xd9415d82b90cee 0x18ac5c5894a80f7 0x1ec41781730ce2) (w 0x23744e588e90cfa 0x5e4764407b8fda 0x13ec3f68427101e 0x214c4e588dd00f6)) (q (w 0x23a4138826904da 0x19bc2f685e880f7 0x1ec1b289e30576 0x2244136826910a6) (w 0xaec338407b9e6e 0x252e33e8e8e82e7 0x1ee79b807b06cd 0x214a7abc50112a9)))) (q (q (q (w 0xd9c74482691e6a 0x1c2a03dcf3700f6 0x19ec38082811de6 0x101e20385889de7) (w 0x3cde17981b1058d 0x2c227acc50f15d9 0x7e40ff81b70362 0x3d7625d85409eb7)) (q (w 0x2ae27afca970595 0x39142d14ab98402 0x39161408b090d2e 0x59c1b480d91399) (w 0x90411d807f04a6 0x3d8642f867a939b 0x42a7b1c2c70e02 0x1fc37c8165135e))) (q (q (w 0x42e1008241139a 0x2bb237ccaed0aa5 0x3d962a885530a42 0xd627b3c5eb11c9) (w 0x9e455c4f6984be 0x155c5558a1311ca 0x18dc331859b0b0a 0x22443e98ad10372)) (q (w 0x166c1718ec09ed7 0x3dbe1008f669edb 0x8047b8c25f0475 0x185a7b9c56111ca) (w 0x156c31ac6130c6a 0x1a643688f758f7a 0x15845554f778d22 0x1a540ff8f4c9ef3)))))))))) (q (q (q (q (q (w 0x185c31680b30882 0x1c9c3e887af0c26 0x37cc278898e8e4f 0x97c78a44f18372) (w 0x2ad24c7c8dd1396 0x13446d85c10a32 0x263c45d4f15823a 0x263e03d88791122)) (q (w 0x3d7c793c07f1e4d 0x6e47a6c3290482 0x3dee00f8a2e9ebf 0x3df62ae859d0b09) (w 0x3dec1658ccb0f06 0x3d7c0ff81f91c8a 0x6e442888df119a 0x3d361008f4c9ebf))) (q (q (w 0x7e41748f7b14c1 0x3cdc16382cd03fe 0x214446f88cd064a 0xa0c7af4f7f8372) (w 0x1c045688f4d1efe 0x1f4c77989af13d6 0x3bce0dc87d10cf6 0x9e4311862b1e35)) (q (w 0x23942b087d3127a 0x1f444d789eb1e9a 0x3bcc471867b0e02 0x2a5c1634f1b8cfe) (w 0x19fc33d87011e36 0x6b42ee865e9e37 0x1a5458487811e9b 0x233441781151ebf)))) (q (q (q (w 0xa04304885111be 0x3dfc78a8f5e9eff 0x3d6c2f5832911ca 0x214446f88cd0502) (w 0x6c40db88e30c12 0x3d9e55c8f669ebf 0x3bcc4718f1b1ebe 0x19fc3e88795135e)) (q (w 0x3dfe54b8d249e37 0x6642ad862f0c25 0x2fec5c94f818f02 0x6dc7c08695015e) (w 0x3cdc0ff81f91efe 0xa0c5578ab9064a 0x1ebc3808f1b11ce 0x3bcc3e8867b135e))) (q (q (w 0x229c42888df119a 0x272c03d88791122 0x2374474867f131e 0x284c2f285629e37) (w 0xb1c4298279171e 0x3dac1718313062a 0x19ec38081b90af2 0x295411f4f379122)) (q (w 0xa0c55782cd1e4e 0x27ac3808f3711ce 0x6e43e8867b135e 0x2e3a79bc6831122) (w 0x155c32f8f6b8bb2 0xdfc5a28bf49eff 0x14543384f8386f6 0x265476085ab1f0b))))) (q (q (q (q (w 0x18847c180cf0f92 0xc9438787971efe 0x80431b88e104f2 0x21e44538f7911ca) (w 0x2b8c7bf470f80f6 0x3de4472870f1426 0x263c79b88e30d06 0x1ec43c89cb11ba)) (q (w 0x3d9a387cf1b114e 0x238c38788e70506 0x272c44888a71e6e 0x3c6c341807b10f2) (w 0x8ea387c8dd131e 0x3c12571c22303f2 0x167446e88e90cfe 0x8ec1298b9d11d2))) (q (q (w 0x3c160dc893d063e 0x3c6e30485b51ef9 0x3cde5c88f270481 0x1e0c78d88e50402) (w 0x3c1416382cd1996 0x27ac3808ad115c6 0x23a433f867b0fa6 0x23744e5885111be)) (q (w 0xc544294f058372 0x16142cd8ec10626 0x3c6e55585e50aae 0x69c7b3c0cf0539) (w 0x3df62f48a130c42 0x1f4c5688f1b0ac6 0x2e3c7a583f70d06 0x272c4538f050c6e)))) (q (q (w 0x15e4387898f11ba 0x1ec43c88910372 0x19ec4f58f369e0b 0x1c045c58d249e37) (w 0x3cde474867f0cf6 0xc1a7c3c6831aa1 0x1b2c684870501b6 0x8fc00b8f870b42)) (q (w 0xb8c56182af0372 0x1e845718d25059a 0x19ec4a789eb0e02 0xa0c79b86470d06) (w 0x23340dc8f0511ce 0x2244453885111be 0x23744e5807b10f2 0xc1e387898f069a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,10847144907794660253719),(16,886453928640649942551138517032),(17,7674746351356946292876),(19,936858133631975564),(26,891813343278465159),(31,954875282531164297),(40,129660024460957366941220875),(50,16616688715103144019930474951534026758),(52,13651113095330943262770),(53,1032474637155697984122497769489),(61,963872587053916246),(65,82209907429036952849022983),(93,130869245464505973024653331),(95,120956816351372),(105,381162111102365694651421744963710412275720),(106,815246101091344528),(133,747774118347039572087521271846),(148,64684431138816591129526358),(176,11677712430),(185,14765465781),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(214,194621209362531),(217,2089335797133173826439968242941962),(223,2028374673607142817089751238328326),(224,1267249140149159751786503465483425580960530574836351886057336243240992),(225,10847144912192706764806),(232,128108541313201),(233,1035923583082487942),(234,55919534564749182701256838),(241,113643749955257342412333097),(244,1121530463070388391),(246,36573806468974221797482528),(248,15638143161),(254,2170465435547780508135207559380998),(258,13355924648406880313355),(259,10994520702001000833034),(260,10994736881380184383498),(267,1053937981860438154),(268,1053944578930204810),(324,282280554095039643588122443794),(325,11289920815357093109778),(334,837769598330101906),(335,1089973376620331187),(336,1089971177462849682),(337,599232499111751435999570624679),(361,136904768413877),(366,284756435538809090376894529542),(385,164713282643592123120496281013406914592793),(387,8265105217608932450390),(400,316941062064586814320378339350),(406,123709756735701),(416,1121529912375042229),(426,1040449725516931207),(437,1117015867454554311),(442,5030639288272559713689123910205587),(443,14794739153262386675778),(458,12027736550504451858438),(463,119311374540934),(467,1094503914618151085),(480,128104380047494),(487,136905572950073),(488,1058469622188712090),(489,8966144560947828834443),(493,8634067138824306376842),(500,124523344331401877609070604),(510,893021),(515,13208332681420103532559),(539,1094498968963268755),(544,12470404365078758055954),(545,282280555275775397087943393298),(546,12470512453668838203410),(549,972895731307430035),(569,8966135553199758000274),(584,119861331779735),(586,12885680192),(595,1094477526137757831),(632,36573991003968953236471855),(645,247616118703174372530829410332),(650,125359158419656),(651,15772377293),(662,12618009843415447429145),(668,133605830860978),(673,4746623645332425949806445384384559),(685,194620672491619),(686,194621209395299),(687,16242262243),(689,15705358563),(690,16242229475),(691,1859759),(707,1612345848116207654),(721,13208413748962376736809),(724,13282196222757367775272),(728,128108541313192),(729,124825538748690652589318155),(752,1121523315305357481),(756,130307833036972),(766,316949223642192429954210660384),(773,916177787583101432530488442964),(793,1675403390463148084),(794,112443752355270242096021554),(797,1121529912375124149),(802,1117027414004367540),(805,15200986377992186560592),(807,111225898316013242266624048),(810,2596448045819348736855267885908000),(813,1062978719843696715),(815,13355929156955920621615),(829,28992077918),(836,14351864145614343323654),(837,14698127502),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,1896072624640409638),(846,3023169),(847,3547451),(848,31435871654542306642878486),(850,3252489),(851,3318025),(852,120410617364555),(853,3350797),(855,3514641),(856,3547409),(857,14647165183078376472610),(858,3252501),(860,3318039),(861,3449113),(862,3514649),(863,3547417),(866,3547421),(869,14794739135668052885538),(870,14499591248083033849922),(871,104575551798932480008347677),(872,3187043),(873,3186983),(874,11745312907),(875,2150183023526277184971203076702218),(876,2434149150677748454006948261855266),(877,3350823),(878,3219755),(879,3252579),(882,8634112159971199967296),(885,20335034462),(886,2744623),(887,38689463510749826800467982),(888,118209782169742),(890,11326598117525976858630),(891,136903694131305),(892,1121521666642018508),(893,1400645875545718798),(896,3547447),(897,614054529363309102598229131288),(899,3350841),(900,3383611),(901,4722789854223926706202),(903,8265105217608932311100),(904,13872496542762679066649),(905,11695686131284848214050),(907,80273610948709),(911,97021019827457707185930272),(912,3547457),(913,14647165200672710262850),(914,2028448957264014187361744988487686),(915,303068672879386307026897755960413195176198618048815110),(916,14942313105852063088706),(917,1035908187906162790),(918,1089951383434608754),(919,15052993570294320398402),(921,136904634466517),(922,454634856505791657618867499522093308493890),(923,100953275899619970961358928),(924,702641815480746012),(925,1116972981198831736),(926,269902968788159846498022473777),(929,576519582283071502),(930,3514703),(932,3187027),(933,1053922586415644778),(935,188431),(936,2842967),(937,3449175),(939,3514711),(943,2842945),(944,2332704912893443004169322554933273),(947,3514715),(949,222108463186019),(950,61146942240142593863819813062277922882),(951,136355885244595),(955,15101296721),(956,130307833077937),(958,436899747296002062),(959,8117143919711268569144),(962,1933405),(963,1508763056686776390),(964,4722789871818260496410),(968,1117025764334272692),(969,136903694032953),(970,3416427),(971,3481963),(972,16376496221),(974,119311374540951),(975,12322906983029065572432),(978,1802357),(979,38689094629935189986861085),(980,3023201),(982,864792845495984296),(983,3416435),(984,3449203),(991,16617114724943864916875950536806973446),(993,15101239504),(994,2842959),(995,837771247530205330),(996,9003105606939157643476),(997,824256598411174023),(998,4722789856972772868128),(999,1058466323049701515),(1000,27918336094),(1001,28186771550),(1002,28455207006),(1003,74961665925842512922607814),(1004,1026919683100868776),(1008,15101198429),(1009,105564794388529),(1025,80273610948632),(1041,4722911475055714828344),(1042,16443252917),(1056,125359426830536),(1057,118207567044679),(1059,819735405792378934),(1061,837749804301860922),(1063,9187577553475574890696),(1065,963869287847886934),(1067,981864992377716826),(1069,1008912431483453486),(1070,96718788228419618752167965),(1071,1581151),(1073,23287824478),(1075,576519582350270546),(1077,117659959246994),(1079,8633918497494601662635),(1081,1121521666105204940),(1087,12618090917005437370455),(1090,16376012973),(1168,1094495120471548102),(1169,1008901983707070513),(1170,1639370194860736556),(1171,183624952004678),(1172,196819561537603),(1173,196819561537571),(1174,125359158403281),(1175,118761685925959),(1176,1035943925054292115),(1177,3383655),(1178,120956816359563),(1179,1117019166458323040),(1180,1117019166458298457),(1181,12013715603),(1182,3449209),(1183,14765400237),(1184,1630361895557636173),(1185,11806344084876599435281),(1186,3383599),(1187,2596448042192571278011380361789472),(1188,299612622926008835875686055961),(1189,1693419988130259000),(1190,1693419988130259032),(1191,27717009502),(1192,38690090808156164995727385),(1193,4722911482202540408888),(1194,4722803383716721328160),(1195,4722803383716452892704),(1196,1040450275608510665),(1197,3481959),(1198,38689869460746878073749542),(1199,69519986937908557633470598),(1200,25301090398),(1201,544999333499224152),(1202,316932297315487604913977245710),(1203,136354475982937),(1204,100615380738099),(1205,1026940026280878283),(1206,3023183),(1207,24764219486),(1208,576517933216956464),(1209,133606502310101),(1210,269902968788123804504984715298),(1211,11142297321521979711530),(1212,12549709851),(1213,1035894441594331193),(1214,3023151),(1215,136354474958935),(1216,133603213631658),(1217,11806492703664302841888),(1218,28723642462),(1219,12986944728738331566097),(1220,11142315338119512449038),(1221,1020099165956288421698866642976),(1222,1094477525801844870),(1223,8265105220907736416342),(1224,118211527385238),(1225,1040450275608158358),(1226,837771247731761298),(1227,16375980203),(1228,316932297315501115712523730970),(1229,995401077208334400),(1230,1026944424864342170),(1231,136905506832562),(1232,963850593868234838),(1233,3514721),(1234,2892097),(1235,3481935),(1236,3449143),(1237,3383643),(1238,2596388618048186549767876863672352),(1239,3416379),(1240,1008911882130563130),(1241,864771402066083904),(1242,1008886590141939808),(1243,837755852756664378),(1244,2028448957264014187371642338213922),(1245,4722884453457749278807),(1246,125359426871496),(1247,14765531309),(1248,14631485535),(1249,125359426855066),(1250,3481903),(1251,316932297315487604913977212942),(1252,229),(1253,1835103),(1254,93702893722779249415634982),(1255,125903880405126),(1256,134705812611288),(1257,1040450275608289415),(1258,117658147143775),(1259,3383607),(1260,14429937811),(1261,235228254575074050580727201814),(1262,1876188),(1263,1013430327245963474),(1264,3023191),(1265,136354543091917),(1266,8486326530506415587462),(1267,123709823844433),(1268,38689426680315922522431502),(1269,3547439),(1270,2810191),(1271,12953444525),(1272,9150548936445525671993),(1273,1026941125658230984),(1274,9150593984536427307062),(1275,316941969755201819257287737366),(1276,9150593972441799458873),(1277,8486484121853924925523),(1278,14315123807345938333762),(1279,136905506881720),(1280,842270997189091467),(1281,29319808829428677921341469),(1282,120409073827982),(1283,824241204979908742),(1284,102814740168794),(1285,96217603424395),(1286,102816082477195),(1287,119858982019126),(1288,869296994879168658),(1289,136905506963634),(1290,14698602643),(1291,14698340499),(1292,3383631),(1293,15975362285431414972430),(1294,3416411),(1295,16644833409),(1296,136905507012824),(1297,16644571265),(1298,136354475802753),(1299,8929260079443331440723),(1300,8486340029205837258813),(1301,8929061886975671803965),(1302,8929206021953145167936),(1303,1612355193964904486),(1304,1022603762376520149584294142026),(1305,8634085096041432768608),(1306,16309330130),(1307,1998957),(1308,16711983288),(1309,3481969),(1310,36573585135081779058147353),(1311,3383659),(1312,136351858475181),(1313,96718788228417968880746513),(1314,120410080493651),(1315,3383667),(1316,1053962723422060682),(1317,102816619380883),(1318,8486484158686758821927),(1319,136352328261805),(1320,1670866251771428886),(1321,14161502355),(1322,1581105),(1323,102816753819802),(1324,963823652343128097),(1325,7896039728446677811286),(1326,118207634554904),(1327,136904500322512),(1328,2028404384168011861222355525255174),(1329,783712103579369505),(1330,13208332681418425950255),(1331,11142315338119445266446),(1332,1008872843427455033),(1333,9150639008432972570679),(1334,963817603619823671),(1335,316932297315451575566866841614),(1336,1008926723457204320),(1337,2580783),(1338,792346307396904224304205791264),(1339,136343804387383),(1340,9150422825756194070571),(1341,14698373270),(1342,14698004619),(1343,12953460905),(1344,120960977617083),(1345,106115020210320),(1346,1121515066820534441),(1347,106114550431888),(1348,9187573048775831920855),(1349,1661854653933207566),(1350,96718788480624496352821280),(1351,13577380156183648002065),(1352,13872528070709252653112),(1353,1666466560019808306),(1354,1914089222441615402),(1355,963836846482595895),(1356,13651108582383788974135),(1357,11476877451),(1358,1008906378532102201),(1359,1035928531287302278),(1360,14161232019),(1361,1117027414004408500),(1362,19647073935791654179119126),(1363,14764908653),(1364,916185044975410292786373419106),(1365,1121529913650462902),(1366,958557),(1367,11585073225236054728730),(1368,13355929156954310008879),(1369,8523422700980582056135),(1370,1802349),(1371,792346307396904224304205889568),(1372,38689574254271261716135983),(1373,120409074057386),(1374,12987084341976450695256),(1375,8006823787225169404044),(1376,1026944424931451080),(1377,12953518129),(1378,9150449786876590481433),(1379,1035946125889290383),(1380,1035946125889290374),(1381,1103507267595632840),(1382,599231896087867832412541731028),(1383,130307833028746),(1384,3449191),(1385,1094495120404332698),(1386,8412728729038447386839),(1387,1058469622188753101),(1388,118211594215559),(1389,8412710711340798935190),(1390,972895728220422279),(1391,995414279334830278),(1392,120410617782426),(1393,11142108172536586280998),(1394,120410952851598),(1395,1053963273782313164),(1396,1026944424662982860),(1397,1728659),(1398,1121521666642092236),(1399,118761685434515),(1400,7084387452663326171179),(1401,1090000867967975594),(1402,113643749955257344492765209),(1403,14765662413),(1404,21542994014),(1405,981864992377716831),(1406,968379483135492160),(1407,1121530462130938039),(1408,15369715807),(1409,12550815901),(1410,1855553422469234736),(1411,7674746360701251584139),(1412,16616688732438838669006218255830958086),(1413,14630510616),(1414,136354072559711),(1415,1013431426824601695),(1416,136352395346100),(1417,15101288664),(1418,10335953035),(1419,69955552220664109067963232467118645286),(1420,1094477526070509718),(1421,100617260679225),(1422,1204366),(1423,8043744272225300602907),(1424,112443752355270242096283730),(1425,123709756686490),(1426,11142297321521979711502),(1427,95667175825457),(1428,963850593868234847),(1429,1094477526070542490),(1430,129206978396246),(1431,117654858547286),(1432,15101296841),(1433,15101288649),(1434,123709555286215),(1435,15839469781),(1436,124806851911818),(1437,136905507045596),(1438,66498816105009052157173787),(1439,12986944728738331623441),(1440,1094495120471548054),(1441,129207314784410),(1442,133605831188693),(1443,16376406235),(1444,1121530462063894697),(1445,136905573990569),(1446,118211594494102),(1447,1094498968359362743),(1448,123709823754385),(1449,4722803383716721393696),(1450,12013748371),(1451,1508769654561849426),(1452,247615514018863101733507317766),(1453,1121520016703504534),(1454,221199),(1455,14698373298),(1456,7505387856700126030729720984199195),(1457,13761721467540317995042),(1458,2028466291749516060052333485178886),(1459,134702725243050),(1460,576514084926357536),(1461,1099011914909311159),(1462,1657384043413250121),(1463,38689205292379185883955232),(1464,123159866687693),(1465,1099008066753142984),(1466,202317388120161),(1467,8966176068551893532811),(1468,106390195037559124553965600),(1469,871548477747684348347361263641),(1470,84672462856331),(1471,4722911475605470642232),(1472,118761684885575),(1473,1058466873409224843),(1474,1067474069576982676),(1475,133603213631642),(1476,1121529911972421813),(1477,1117010361103884343),(1478,1504253958830006342),(1479,16712098028),(1480,4722789853673566847002),(1481,4722789852024635015190),(1482,13624361099),(1483,38690090763120168722120729),(1484,118761685926023),(1485,3579091739248066830361),(1486,12953452601),(1487,1950088878576943126),(1488,1035946675981140168),(1489,1035946125889699929),(1490,109413756493959),(1491,1121523865061089449),(1492,1612355193965133894),(1493,1657395038865072176),(1494,75264635318071910108684488),(1495,1121520017039089872),(1496,8486331036855090659496),(1497,130307229155533),(1498,869295345343209638),(1499,950360688727310483),(1500,4722789854223926640666),(1501,6510313560),(1502,9187577545778120958135),(1503,127008090284167),(1504,38690090763108074094198816),(1505,1504258906900848714),(1506,1026944424595849416),(1507,1228827),(1508,1228939),(1509,995365892903387168),(1510,133055739748507),(1511,262474119589653374185372729350),(1512,8929215044004330766538),(1513,282281160218219458583758716934),(1514,11806208971389616259097),(1515,123708816728209),(1516,2312442300053332916468614301057042),(1517,16376488109),(1518,2028466291749516060051783729364998),(1519,12618090910408166268998),(1520,981886983818403975),(1521,8043618181336037245072),(1522,1228815),(1523,38689094629935189449990173),(1524,15101198541),(1525,133603012305043),(1526,120960976576539),(1527,14905509701243808317480),(1528,16309256405),(1529,16309297365),(1530,1121521666306441416),(1531,32342566118351713927315536),(1532,133605831139541),(1533,1581113),(1534,1089973926376145066),(1535,8929061902373466046630),(1536,2028466291749552949036331521163270),(1537,1121529912375255241),(1538,8929206035155875692742),(1539,1666466560019808338),(1540,12987084341976450695200),(1541,34760602292582301121052759),(1542,9187546023329575608521),(1543,10067517575),(1544,120960977551547),(1545,12282085511),(1546,16617195862012337758505627821839409158),(1547,221207),(1548,1058471271858864328),(1549,38689463510759173253365792),(1550,58337496915969180479881360),(1551,8265136760399987286172),(1552,12550619187),(1553,12549775387),(1554,3039579),(1555,990908478334935180),(1556,118211594018951),(1557,15089887047994768236578),(1558,8296332500252484392701897606357010),(1559,511805949951477851509452113648690531991618),(1560,12619077197077225750535),(1561,125359158263965),(1562,1000292125438272184708288053282),(1563,8412683688093364576391),(1564,1396214294534086678),(1565,15200693613226860347424),(1566,134156727894099),(1567,1261583),(1568,123314123368387317909225538),(1569,8929282601297611768013),(1570,101167351947411),(1571,113643749955257345969160241),(1572,16711688375),(1573,846805999452776386206116528150),(1574,8633918497494803005611),(1575,122105197422654854925713442),(1576,129205167038618),(1577,1089990971021205705),(1578,8929264583050610270409),(1579,8966167083895043580058),(1580,1666466566462398514),(1581,616564265785070719723181252782),(1582,73148646153823890047664332),(1583,2028466291749552949036883760136210),(1584,15101288565),(1585,972895730502123655),(1586,15772385453),(1587,8929061901822569136274),(1588,1089998115900416135),(1589,1666452816124461106),(1590,16711909557),(1591,15772385485),(1592,8929215044004330766411),(1593,2028384577127457100133599765872650),(1594,1094493471136735379),(1595,4722888963654916227154),(1596,1094493471136465043),(1597,1121523315305275561),(1598,13624262795),(1599,1121530463137759433),(1600,819754099772031030),(1601,486445940870938656),(1602,13208332681419164295238),(1603,1089990971155439762),(1604,1666466560019677234),(1605,88859922021831174867181574),(1606,1121530463137489065),(1607,1117025764199792812),(1608,1589841044185940016),(1609,12618090910408166268950),(1610,183624952004622),(1611,13577380165529899761712),(1612,12282183827),(1613,1950089428668301334),(1614,75264561522086766345658570),(1615,15101288656),(1616,136903694680245),(1617,14295900304),(1618,9187577556774378307793),(1619,62478746394127924395127306217507848288),(1620,1121521666642125017),(1621,16309256373),(1622,16309387445),(1623,1116992769656299574),(1624,819741454247182390),(1625,819690869933482001),(1626,1117010367546597430),(1627,9150404751430072582169),(1628,94018647244934),(1629,819708462119526429),(1630,819690869933482013),(1631,1058448728715903115),(1632,8264979081079198007328),(1633,1026944424931295389),(1634,96718788228419618550841369),(1635,120410617757883),(1636,12953428113),(1637,123617129618052973334986786),(1638,133605831155925),(1639,981904030141407378),(1640,120960977551507),(1641,12550643854),(1642,1117016417411711188),(1643,133603213615274),(1644,1117027412326662344),(1645,842273196279382070),(1646,133603213394067),(1647,1121529913046163637),(1648,1630362445917298730),(1649,118761685434503),(1650,12550750355),(1651,117659959222411),(1652,1013428677710078096),(1653,1103514961828012178),(1654,599232499111764944048062873734),(1655,1532058),(1656,8966144560948835467414),(1657,1950085030084952078),(1658,73148055835491134084399250),(1659,8265109701964690702432),(1660,98416425255046),(1661,8966135548799832473746),(1662,1099001469012181148),(1663,837748699420827695),(1664,8486488680432355401862),(1665,788223404419432497),(1666,1094498968963571890),(1667,1094498968963571893),(1668,3367548648892260790728930442054176270729756678),(1669,73450582456316567458594962),(1670,102816082509963),(1671,111829918476942290041921591),(1672,981902926401323098),(1673,981838051121045537),(1674,8634085135073625366571),(1675,14429569159),(1676,96718788228419618215272465),(1677,1008859097451470877),(1678,1002751381274109157571668623366),(1679,1878064824006098994),(1680,1364696793656737814),(1681,4722789847626051567654),(1682,11437499272096421175334),(1683,316932297315487604913977245734),(1684,29922832695026112912244742),(1685,128107534688406),(1686,316932297315487608762469318694),(1687,1360113478899384337),(1688,599232499111764944048062873743),(1689,120410684416142),(1690,136905506963666),(1691,14698496157),(1692,100615448510550),(1693,599229175598864247485581377675),(1694,824243403734728790),(1695,101167352037514),(1696,1089992620221554834),(1697,8486511180284925698087),(1698,1360178899908419626),(1699,12349530259),(1700,14765629613),(1701,10537255051),(1702,1121529913046163639),(1703,12322888963682485272590),(1704,1657395038596636720),(1705,1657395038596235281),(1706,4722789847075960176654),(1707,123154966773841),(1708,12550643862),(1709,193520556802080),(1710,14698373290),(1711,163425616307353245215308726278),(1712,8929251051358054056050),(1713,68915892971992665942253714),(1714,837768498281513018),(1715,11745280135),(1716,1562800753113382926),(1717,12550750347),(1718,968374537145409671),(1719,136355684114605),(1720,136355684122804),(1721,864790096045736000),(1722,864787345521631296),(1723,864793943195304000),(1724,1035945574924869696),(1725,995415378779332754),(1726,1098981125161058475),(1727,16376479916),(1728,16376479915),(1729,15705219243),(1730,12282282131),(1731,102816753819818),(1732,833262149740863630),(1733,1008891537675518010),(1734,968389380887666823),(1735,6641602578040726118458),(1736,837755299107913761),(1737,134156727500975),(1738,1116978476005138460),(1739,1117012560865607769),(1740,75264598406562216347639958),(1741,968389380350853254),(1742,8264979100320718872634),(1743,224308023312483),(1744,12322906978081263190086),(1745,12322906978081263190030),(1746,14429692051),(1747,123708816728212),(1748,1117027410178916520),(1749,70729023469513376548593806),(1750,8966153565944704819334),(1751,96217066496016),(1752,6899906538517656977555),(1753,118209245298823),(1754,968374534997622918),(1755,27717009495),(1756,9187505475537685807239),(1757,6899847980176555196550),(1758,12550586507),(1759,950362337122140307),(1760,8744783635362990448843),(1761,968374534997680271),(1762,14429905038),(1763,14429905050),(1764,8929066406522781909138),(1765,806229005225246854),(1766,102814673133707),(1767,1532043),(1768,73146911988722732079726738),(1769,842274847291949210),(1770,136905506562221),(1771,8486321992267675230262),(1772,815248851011436688),(1773,8966104026349072146571),(1774,247615514129579596624601300998),(1775,106115422920879),(1776,120406858768467),(1777,15705268371),(1778,136902151110825),(1779,128655277072556),(1780,1026944424327389329),(1781,129757674610888),(1782,1058466873409249419),(1783,15101263953),(1784,13577380165530235494448),(1785,13577348633185682464815),(1786,3247018815225808371782),(1787,16712040629),(1788,1896078671618916402),(1789,436899747295928345),(1790,12765628835850359627802),(1791,599232500292505206097327055048),(1792,1508732266602610702),(1793,9187528014429429596364),(1794,3579091724402445123609),(1795,1116994968142667834),(1796,9150242661980829327447),(1797,828762946549137542),(1798,106115154444457),(1799,106115154436265),(1800,1049465171511795922),(1801,1053965465221275735),(1802,1089994262777110615),(1803,828762948495392911),(1804,106115221545133),(1805,1099006967040090284),(1806,968376736503939206),(1807,9187532497135450030186),(1808,1121514518809747640),(1809,842269347921715334),(1810,1657445617741987888),(1811,1657395037858299952),(1812,1855553421462601776),(1813,6510280752),(1814,7121262966551994310710),(1815,1026944424796725402),(1816,1026944424528707788),(1817,564568667813847565138505597096),(1818,38689094508320405579890717),(1819,1116998822675218605),(1820,73146875099735434166681735),(1821,1657458811881521200),(1822,129204830519342),(1823,18112759891526742782501747786997104674),(1824,13208386729564038815782),(1825,8043618171440029876359),(1826,267898457993624269404040377557231543195676208783245318),(1827,119860794843274),(1828,74055635513298410416554126),(1829,8486475169636828758150),(1830,101167351849095),(1831,12282208403),(1832,9187577528183787217046),(1833,133602945056915),(1834,7084252339176946802713),(1835,824252750187544710),(1836,108203325458526339015991366),(1837,11745337483),(1838,936828446616674440),(1839,114358941212808),(1840,828762948495360138),(1841,11745280145),(1842,1117025763930816617),(1843,1117021365884239977),(1844,1116991675178483832),(1845,14698274955),(1846,846818694760842776950768074774),(1847,12765628835850292445210),(1848,1630361895557619754),(1849,1067447680156934282),(1850,56524108186546687029100686),(1851,102816283811987),(1852,13651113095330339184727),(1853,8412728729038313152669),(1854,13577380165529899499537),(1855,1040455772025438313),(1856,124806650757288),(1857,8412557571359201657000),(1858,68915413320611904489603206),(1859,133050571571281),(1860,136902151102633),(1861,15705333935),(1862,13208413755560050876486),(1863,13872528070710125191224),(1864,1099011914909573335),(1865,1094495120471548039),(1866,1090000867967713355),(1867,68915671629080378624761991),(1868,2028448957264014187378789700739106),(1869,15704989877),(1870,103367622207080622914215958),(1871,136903225057464),(1872,1117025760575889581),(1873,1117025764199792817),(1874,968375087236792467),(1875,1040432681274720431),(1876,11437499272096421175318),(1877,9187500971938058436776),(1878,1121521114201645228),(1879,1094495120404078731),(1880,136904298914000),(1881,75264635255001721230229672),(1882,14832853087),(1883,98967590600728),(1884,1099011912291991699),(1885,1053941280395296874),(1886,102816082665619),(1887,8412526040113959207050),(1888,136905507012792),(1889,8486484121854260568154),(1890,1008926170479853643),(1891,8633913996085943459883),(1892,4464548966684787605536),(1893,67707889381477186628796509),(1894,1008905284121591904),(1895,1008892088102420513),(1896,79171347030045),(1897,4464548966684519170080),(1898,827014675118119710667733123086),(1899,564555065922452710034360025104),(1900,2744631),(1901,1035926881885814886),(1902,1035894441594265655),(1903,28412708573288342992797710),(1904,1630414672786972714),(1905,9150620988537844391975),(1906,1094502817254269129),(1907,1094495120404390089),(1908,133605830910133),(1909,8264974609920868843616),(1910,10335936647),(1911,11806492703664571277344),(1912,11437247068317056942099),(1913,35559445335288389829283435752158847023),(1914,16711983320),(1915,827014676889007141744320053262),(1916,8634112112688173015079),(1917,747786514375139103323181146126),(1918,1441187618913452080),(1919,1099011913835569335),(1920,1532061),(1921,551278704514289382110653613324821529640992),(1923,13761721474687680520226),(1924,34348856770752662226898196000767982694567514488864),(1925,6863017558368784269427),(1926,11745312913),(1927,102816082534545),(1928,74961665921292727833493560),(1929,64684283668457790280884310),(1930,7342762162313005246674537107644427),(1931,411078048925814595148352666896638757109794),(1932,13208413748962376736815),(1933,316941061990759300680219148311),(1934,1914089222441812010),(1935,10537279627),(1936,7895994673756424454230),(1937,8412728726288996737169),(1938,1026944424595398801),(1939,1812127759),(1940,1657395038596374545),(1941,963817603619627025),(1942,963849490866380833),(1943,963817603619627037),(1944,227063782621312),(1945,792729753093464079),(1946,16711688373),(1947,5030567454802624813553111502610470),(1948,38689094485802407980097586),(1949,963876435143286870),(1950,797232252337733780),(1951,931042138835154432320086671408),(1952,104575662488404121520398365),(1953,10884029392041627942946),(1954,7895994656711577985110),(1955,38689869402176441069002778),(1956,990911229328597132),(1957,16712098012),(1958,896375582583990803753886670893),(1959,117660630130774),(1960,65894353213230434428870807),(1961,11843327642267988451354),(1962,4722803383716721205277),(1963,38689205319406831364472861),(1964,9187505493132288155865),(1965,2028404386284037923464322595741730),(1966,871548477747684348347361656905),(1967,4036862315966536547515838235994473971077996583),(1968,28992610432),(1969,7121019703994207322150),(1970,1121521666642018461),(1971,950361788171845811),(1972,11806492703664571351087),(1973,16712097901),(1974,136905505972281),(1975,8523359579657029935147),(1976,1360122824748253222),(1977,50183286038411174143734361770435141670),(1978,8276139300913315486818514239914034),(1979,503637843795665278203456558679590902759458),(1980,1121529913650503862),(1981,13208413748958349942791),(1982,5050924179499425553383248344072374),(1983,109416974248172158869528623),(1984,549957784193497929607120731413282958934050),(1985,1121529913180700885),(1986,134155721203912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544611,get4 s2544611 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544611 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc584862b03c5 0x197c2e185d90092 0x1c1638880e883c7 0x188c3c0862b0d72) (w 0x23940f18557035a 0x2e7416580170bd6 0xc7c120823b04a6 0x237c46682790502)) (q (w 0x1c043e8879510a2 0x27ac57187d3127a 0x239c474867f0cf6 0x1c3c18388e31e6e) (w 0x21e44e588dd131e 0x78e453889100f6 0x22440f18b8b058d 0x23a433f867b0e02))) (q (q (w 0x2f4a0f1c9cb11ba 0x26242e0865f0092 0x311a5e9c2230452 0x19bc4c48c478c56) (w 0x197c2e185d90092 0x2c2434886d1035a 0xb042f588e517a6 0x233413d8281063e)) (q (w 0x6dc471885111be 0x19ba5e9c6090362 0x311e32f85d9188e 0x45608a8f15105d) (w 0x262434b8d9f188d 0x23341648f27015e 0x239454b811510a2 0x1e544718b910bd6)))) (q (q (q (w 0x19ec38089eb0fa2 0x3dbc30487d3127a 0x1f443ca88e317a6 0x1f4c49e867b13d6) (w 0xacc3884bd3836e 0x156c3c180e90d32 0x88c7c086b90e4e 0x233479380af047a)) (q (w 0x1f443d7885111be 0x1f4c49e867b13d6 0x3a633f82831722 0x16d40748a970641) (w 0x3a633f82831722 0x1adc34882b30e09 0x262400186890446 0x23347548f27015e))) (q (q (w 0x1c044f5885111be 0x19fc3e9893d0cf6 0x3a44728115152e 0x19fc3e887951722) (w 0x1a62074c8e70506 0x156c30a87830c5e 0x1ebc7c087270166 0x2e2c5c941158fa2)) (q (w 0x7e47c08695022a 0xa0c074820103fe 0x6dc0d88bd311ce 0x19fc3e887af03c6) (w 0x214446f88cd11d2 0x1ec43c8891114e 0xc1c38788dd1396 0x284c7bf88e481d3))))) (q (q (q (q (w 0x9e414188e71ef2 0x3dfc7be41159122 0x2e3c7a588e507ee 0x21e44538f790c6e) (w 0xc1c47180e900f6 0x1ade3c18f7483c7 0x1a640f081e51aa1 0xabc78d82010d6e)) (q (w 0x237c57182c7059a 0x27ac3e887af10a2 0x253c3d0867b0e02 0x295411e46b78d06) (w 0xeac2d446b99e4e 0x88c11486050c02 0x1ae45fd83208b53 0x19ec4f588911722))) (q (q (w 0x238c3e88795022a 0xabc0598ea88643 0x18542ad87830d2e 0x7e47bb82b30c26) (w 0x6c4190820103fe 0x78c47386b7036e 0x1e543d78701022a 0x237c46687d10cf6)) (q (w 0x272c44888a710a2 0xc1c32388e30e1e 0x3a4341807b10f2 0xb2a074c8dd131e) (w 0x275c4998e451ef6 0x349c38c81ff03f2 0x237c466825f06b2 0x4560dc868110a2)))) (q (q (q (w 0x26a41948c170595 0x78e37386e9135e 0xc1e100825f1a4d 0x4560dc8681022a) (w 0x452190c25f1a59 0x6e434083210506 0x24f43d08f3e822b 0x97c11d86e9128a)) (q (w 0x148c0dc8681063e 0xc8608a833f105e 0xc8433985d909e1 0x45419f882f0a46) (w 0x17ac18388e4822b 0x27c408a88e30d02 0x21e407488e91176 0xc1e453889100f6))) (q (q (w 0x1e040d684050b85 0x28fc2d9894f0d2a 0xa0c1ac89650e32 0x239412f83218502) (w 0xc1c0db8f5b0bd6 0x1a0442888df119a 0x22ec4f8811511c6 0x1ec43c80e911d2)) (q (w 0x2cba183c8a71122 0x1c647b44115822a 0x45410083250e12 0x22ec4f88681060e) (w 0x1ec43c80e911d2 0x19ca183c8a71122 0x2e142f444058a46 0x153c1f984d708f2)))))) (q (q (q (q (q (w 0x16d420285511662 0xcfc41781150a46 0x229c45d89f1060e 0x3a403d88791122) (w 0x3bcc596411591d2 0xc1e472885f1122 0x42e10081e30215 0x1f444d787951ebd)) (q (w 0x217c0dc828311ce 0x19f444883070216 0x27ac38089cc8217 0x2f4a0f1cf611122) (w 0x239c0f181b910be 0x2244141810b063e 0x229c54b88e90cfa 0x23a403d88791122))) (q (q (w 0x144458f410b822a 0x3d8c44841e3967a 0x224442f8f38860f 0x2e4406d8d1c89e3) (w 0xd0c0cc885f1726 0x19c4291882f03c6 0x7ac42982a50576 0x13c41b283671482)) (q (w 0xc1c0db81b1101e 0x224442888df119a 0x2a5c474867d10f2 0x229c47481150216) (w 0x42e074807b1122 0x3d2c08ac523105d 0x29b444841e3867e 0x3de447243079176)))) (q (q (q (w 0x6dc471832109e3 0x21444668d270372 0x101c47143219122 0xc847ad89c71ee6) (w 0x233413c8a130aae 0x2514448885111be 0xd6438c894f1266 0x80427888e28643)) (q (w 0xc8469683250372 0xd6438c87091122 0x229c0f183070d0a 0x22ec08580e904be) (w 0x1102190c07b10f2 0x184c30b863109c6 0x3ddc3c0874d0ab6 0x7fc0fc86950d2e))) (q (q (w 0x2abc19280af0402 0x1c24523894f1d52 0x6e40db81b113ae 0xa0c1ac8d2d0e32) (w 0x19dc32180d686b3 0x369c1fa83f3017e 0x3d942a78aed09a2 0x238419f882f0a46)) (q (w 0x23343428358880f 0x97c323885111be 0x29b4203889110f2 0x229c45d832111ce) (w 0x42c074807b1122 0x2bb463f85628643 0x179c4de851b0f92 0x2e3c7a58b470bca))))) (q (q (q (q (w 0x2384189831510a6 0x147c7a543598c6e 0x27fc271caed0883 0x42c07488e106b2) (w 0x19742a743598642 0x16622adc67109e3 0x34922d9c5eb0abe 0x16cc47146318df6)) (q (w 0x21431881af0372 0x9cc1dc83af0fda 0xc542ad8853137a 0xd9c1b282530626) (w 0x239c44888e114be 0x42c190835917f6 0x3a403d8879114e 0x3a61008f1680f7))) (q (q (w 0x42e185831110a5 0xc86366875d0985 0x19ba1acc2010649 0x156430b44c38576) (w 0x18c67898bfe8ab7 0x1c643e08f0906bd 0x253c4c546b78d0e 0xcec7a180208d73)) (q (w 0xd6c2ac826504c6 0x1c6435b8ad106be 0x238c2ce894f0fa6 0x1ec15f885111be) (w 0x8645388e90d0e 0x27fc76083bd03a1 0x3d2c1de8c3283a3 0x199235bc9ff1d82)))) (q (q (q (w 0xb4c32185b1077a 0x2d4c2118c408d9b 0x9fc251869912ae 0x86c3098c770cd2) (w 0x18ac2cd859f0b42 0x7140f4858510a6 0x237c4668bff035e 0x1ebc473807b10a2)) (q (w 0x238c3e98ad10fa2 0x190c6bf41e9914e 0x2be44c146e9834e 0x1c1614885388df7) (w 0x194c32b846b0c65 0x108c21281c088d7 0x97c3e641c19316 0x1c643e081c08e1f))) (q (q (w 0x70612f8687129e 0xa1c388c7bd0c69 0x76c02481b30d32 0xd7c2e189890476) (w 0x1c643ca87af138a 0x15644a787d10faa 0x214446f88cd11ce 0x14643e447278402)) (q (w 0x1d3631b8f831e96 0xcfc19d882f0e4e 0x238c2b187cd067a 0x239412f864711c2) (w 0x1bae34386ea8e4f 0x26223aec59d12e1 0x170a3c0c9eb17ca 0x25962ac87d10f2a))))))) (q (q (q (q (q (q (w 0x10744a78e2912a9 0x1a1c2f6887904be 0xbe47818c4e92e3 0x10742ce87cd05fe) (w 0x21e42f788e30042 0x1a1c42888df119a 0x23340e0498f91d2 0x1ec15f885111be)) (q (w 0x7064c788a711d2 0x10744a7834f1315 0x1a1c43c85ef0042 0x29d2010c1c111d2) (w 0x8412f841d0e3e 0x25c4472868711d2 0x38ea010c9cb11ba 0x3d143d081e90c86))) (q (q (w 0x20bc35b88e7129e 0xd741af833f05c6 0x229c34388e10e3e 0x190c0f441c1883a) (w 0x19c417188e71e8a 0x1c6427d835b1e96 0x7a6343894f12aa 0x1cba3a6c8e10e99)) (q (w 0x19cc61585d916da 0x13ec234833b1282 0x255c0f487a10f2a 0x253c7a287d112aa) (w 0x214446f88cd11ce 0x7a647188a70d0e 0x28ec1ad8f6d16e9 0xcfc3bd87750e42)))) (q (q (q (w 0x176427d882f1ab6 0x7a45c78f4b0e9a 0x159c2f7841d0382 0x25c44728687114e) (w 0x22ec01089cb11ba 0x7a639388a68383 0x1bac393cd4517fd 0x1bae12f86710c86)) (q (w 0x1dec16989eb0e4d 0x13ec6198d5b0b56 0xb8c41786b70dd6 0x1c7c1ae8983067e) (w 0x8040f4825f083a 0x239401081c110f2 0x1ec45388e112e2 0x22ec46e86871396))) (q (q (w 0x8645d88dd14b2 0x4dc69c8e391341 0x29d20e0c07b0266 0x1a0455b41e98d02) (w 0x1c7e12f81e88dd7 0x19042ec8ee117a1 0x1c9e2888b470ce6 0x1f223a6c3c91561)) (q (w 0x25c631b88e11f06 0x18c24c7c1c517fd 0x2752085c07b0216 0x2bb4791463181e2) (w 0x153a4e3cbd71eca 0x275621489cd95da 0x275e2a88f590aa5 0x10a46f48aed0659))))) (q (q (q (q (w 0x1542196c7ed13ae 0x99c196442993aa 0x275e38c8a7493ab 0x180441785d90809) (w 0x3cc42ce87a11c6a 0x23a434085ef11c6 0x1c7c7988718880b 0x101443c88e90d02)) (q (w 0x101645380211176 0x297c214842b1379 0x27c634287cc8e3f 0x22ec4538405080e) (w 0x1bac45d44058042 0x194c29187a48dd7 0x1bac19f834f105e 0x3cc42ce87190f82))) (q (q (w 0x229c01085ef11c6 0x22ec4748681080a 0x290612f88788dd7 0x1bae20288bb0dd6) (w 0x17dc2068f330b09 0x2b440fb85bd0bf6 0x1f4c4b287450f2a 0xf247a289850fa2)) (q (w 0x238c472868511ce 0x159c2f785ed12e2 0x1bac520825311b6 0x275a202c8bb080a) (w 0x22ec4748681129e 0xc0463086528bf7 0x16744a787c1101e 0x23a434085ef11c6)))) (q (q (q (w 0x101445d85fb1482 0x179c08545fb8042 0x19cc320864318ba 0x17b44f881e3168e) (w 0x17ec28888bb114e 0x2f42085c021080a 0x2d1c33986410b8e 0x229c4f8851103c6)) (q (w 0x8420285fb1176 0x2384042832c8bcf 0x78c3ca8726865b 0xcb44c48a6f0dce) (w 0x21e42f388e50402 0x22ec45386850216 0x27542fd84050042 0x22ec47084050bf6))) (q (q (w 0x1ddc303410b8042 0x1c742ce8a3b03c7 0x17ac0f4c1e911c6 0x10164e085110cf2) (w 0x7a633c85ef03d1 0x1c24194810f1339 0x179e470835d0e32 0xcfc41781271339)) (q (w 0x7a443c82010bce 0x19e4470840511ca 0x22ec08589c10a22 0x2aa20f4c021114e) (w 0x239447381c11e8a 0xf0c20541c18bda 0x1ccc2a68bd10826 0x310c4718aed0afe)))))) (q (q (q (q (q (w 0x262411f88e50bd6 0x3d2c0e08879065a 0x28fc5238a3b03c6 0x1c6438e89451432) (w 0x7a4474840706ba 0x229c47089c10a22 0x42c33c80211176 0x1444318899c8383)) (q (w 0x1fb443c89c11cc6 0x42c0e0826704be 0x8445d807b11c2 0x23842148f2c8217) (w 0x78e79588ba8383 0x393c69c8c0f1341 0x11e43f6882f126a 0x203c26b817702da))) (q (q (w 0x1ec598854f0382 0x70608588bb0042 0x704407816d0229 0x8608588bb0042) (w 0xc241868cc910a5 0x841b2807b0042 0x2d437a828a8217 0x1c4c1a441158316)) (q (w 0x7a61c68a648383 0xcd2196c61f1555 0x202a1a4c3630456 0xef426a4405895e) (w 0xef6332866308ea 0x101e53b8cb7100d 0x102e53b8ac51015 0x1f222f3c00d1d7d)))) (q (q (q (w 0x1a7430045fb8c6e 0x1a7643783308c63 0x2b3a375c90f1ac1 0x2eaa2e7c0610b9e) (w 0x2143f446f584be 0x356a389c23f0e13 0x2dd2393c6f50f52 0x356a3bbcd5b0f52)) (q (w 0x260a3d4c41d1922 0x1cba437cd5b134a 0x2352283c5090a0e 0x14261b888cf10ce) (w 0x13a427280b70d11 0x25c6044808707fe 0x26960dc8e011a9d 0x19424eac1c917fd))) (q (q (w 0xb7a4ebc56f0ad6 0x8fc1af81af05c6 0x28fe1e487f893e3 0x255450e83df09d1) (w 0x20f2520c4ff0fa2 0x4b40944a598a02 0x4b674183328253 0x29be004800f1dad)) (q (w 0x26e253ac6410cc9 0x29e448e4a7789fe 0x2a5e00283a094f3 0x2f02554c5e5171d) (w 0x1c3a557c68104be 0x1b0408f470f8d0a 0x1d7c2724ab18d1e 0x9e406c8b928ebf))))) (q (q (q (q (w 0x158c0e78194956f 0x2b3e20c8f5c958b 0x16222c3c1b90b0d 0xbbc7344ae3871a) (w 0x3c39c4b1f9902 0x19ca596c00d0012 0x10e430b4b2f8a32 0x5d471a4b3d8506)) (q (w 0x233c4dc4b6d8d0e 0x26525c2c8ed10aa 0x2e2e3108623019e 0x47608d811d0d29) (w 0x20aa5d5c4350e49 0x8ac2f34bd38a02 0x311e0dc8e409883 0x22da627c2751ac9))) (q (q (w 0x35fa62ec8b11d1e 0x186424e4c61834e 0x32463ec8472893b 0x19c265bc1a31bb1) (w 0x295a68ec643077a 0x3a046484d27824a 0x2442b4c91801e 0x255a696c00f001a)) (q (w 0x23bc6964d45883a 0x354625f88b69a5b 0x358675b84bf1cd1 0x3a0c6cfc5e70661) (w 0x1fd45374dd99392 0x1ffc0bc87dc94df 0x5bc5964e019da2 0x35444044e3b9d6e)))) (q (q (q (w 0x391613a8de49aa3 0x1fba75fc4af1031 0x98411f4ed1810a 0xcd276bc7ef1da2) (w 0x5bc41b4ee1824a 0x35a71dce3b1d6e 0x11f60a8815708fa 0x30ba779c7d91425)) (q (w 0x10941f1893d08da 0x2d4c3e9859d12c6 0xa458c43e39da6 0x12840198ac8985f) (w 0x165c2504f0385be 0x3c164b38d448b2f 0x3c2607780f70329 0x1cba789c41f0ff5))) (q (q (w 0x3c562118425096e 0x3c6e63381cf140d 0x24c4633803319d9 0x27560d189d499db) (w 0x3a1600680091d09 0xec42c98bf909b1 0x35fa1d8c49b0942 0x12443104885910a)) (q (w 0x1282793c63713fe 0x22a21b5c49b06d6 0x129c0c84f2b9b3a 0x2d3c2f38931061a) (w 0x17c41d385d30e0a 0xa5c199805d1392 0x36dc3b84f2d9302 0xe7a6dbc41d0a92)))))))) (q (q (q (q (q (q (q (w 0x9da249c0310926 0x25bc6a94f318462 0x1674547496f84c2 0x2ec41518bfe951f) (w 0x2cb641b8b2c8547 0x229a5d8ce1311c9 0x17c2799c809095e 0x22c53e4f37846e)) (q (w 0x382c0e78d3e9e73 0x31f60458c7c9e7f 0x37127a2c0f1181d 0x330445b4f599b86) (w 0x4dc51a8cf09ebb 0x187c2cc4f5f889e 0x3d8e02b80949ec3 0x74e00381d31b09))) (q (q (w 0x58c0b38057027d 0x2941dd80409edb 0x208c39d40418142 0x3d8c0b343bb8e56) (w 0x59a7b7c0f502c6 0x3d40e98f739a62 0x3dee04287fc9eeb 0xf027bec0850ff5)) (q (w 0x8cc73941f383e6 0x39ce11b87e28783 0x353a62bc57318ad 0x14cc6d04d4f8a6a) (w 0x3ca63428f289b43 0x39da295c52b1e81 0x69c06a4e77818e 0x260e342898281ab)))) (q (q (q (w 0x37c25bcc52f16f1 0x19fc5674df18cfa 0x2a3e33e8a8e959f 0x33a236cc56b0db1) (w 0x6246394ce988de 0x36c60988db098e7 0x3d6a75cc29b1d71 0x14c477b4f418316)) (q (w 0x65e0cb85a88a63 0x21ba2d4c18b1611 0x6846d5486f8d0e 0x25c629989709613) (w 0x2b3a5bcc67f16f1 0x14cc6fe452f8a5e 0x1ea634187a8959f 0x2f0237ac6850de9))) (q (q (w 0x1a143934bc18d02 0x36ae20f8d4e8e4f 0x395a69dc05b1a75 0xdfc1ed4dfd81e2) (w 0xf6e524845b08e2 0x395e23e809d06cd 0x33d6614802d19e9 0x367a77bc22d0bcd)) (q (w 0x14dc7824d9f8fb2 0xd9c1298e2a9eb7 0x312429b89671c57 0x3e062e285629eff) (w 0xd927c1c22b042d 0x9d47064f87861a 0x3e2618483649c1b 0x23da7c5c8630a55))))) (q (q (q (q (w 0x3e3647887ef151e 0x390e5638e431591 0xd9c1188dc31839 0x3e246b889d906ca) (w 0x34c41868d46983b 0x34c607a81671eea 0x38341b58383001d 0x3c6c7b180cd1992)) (q (w 0x3e2460e8d3118d2 0x3d40b1816700ae 0x351c7268a0686d7 0x3d40b1816700ae) (w 0x19bc7988366983b 0x30a401582e10c3a 0x59c02b8dc3140e 0x307418680f502c6))) (q (q (w 0x114c1d881d28c3b 0xc3407a836b0c3a 0x3dfc60e830f183a 0x34ea1b5c2370a6e) (w 0x2144c44f1b8016 0x3dd63ea89c51ec7 0x214303896d1a9d 0x17ac6ab88fd126e)) (q (w 0x8dc4918f7511fe 0x12cc3ed4f758fe2 0x3e3e4d38d4e9eff 0x26d27c8cd471e7d) (w 0x9e41974f939e3e 0x2bcc6e783d8865f 0x154c3e184d69f2b 0x3e5e4f1842f0f87)))) (q (q (q (w 0xeea7ccce07114d 0x39340b343bb9c12 0x2bcc48d4e4d81e2 0x14747a4854e9f37) (w 0x324c1c688f08a3b 0x27c2a84f49891a 0x1b3c06c84fb02ce 0xcc204fc4391d3a)) (q (w 0x3a8c2f28ef71d06 0x3a274ec9c91ae2 0x18bc4e285a70b3a 0x3c443ea8b7f11fe) (w 0x3b344b3821b1ade 0x216447c89011156 0x148c59640e99206 0x1d9c315809f0ce2))) (q (q (w 0x12cc4c289530eae 0x214c75b8d651a5a 0x27e73482770dd6 0x3bde2a78aa30ce1) (w 0x8dc04f8d6f1109 0x3bdc28d86450a22 0xd9c1298e9d01d2 0xdac1b282e3061a)) (q (w 0x27e6248f89057e 0x2062074c4b31045 0x353a73ec7db1cfa 0x24647bd8ef78842) (w 0x2afc0114f118ffa 0x12cc40d40238aa6 0x8ac6ec4abf91ca 0x3e767c4898106ce)))))) (q (q (q (q (q (w 0x22ac76682731ee9 0x2146d14f7591ba 0x144450c88a90842 0x9cc4df87c10fce) (w 0x22cc6b2880915ea 0x18ac17188a7116e 0x3e741b38f75110a 0xdac04f8f891f0e)) (q (w 0x38244a94da386ca 0x214c004800d001e 0x43c5674f9f9cd2 0x262403f8ed102ca) (w 0x1f544e287d1143a 0x247455f89529f43 0x26fc27d85111f42 0x3dd46d18f9f04e6))) (q (q (w 0x3e1c7ce8f8906d6 0x18ac129836505c6 0x27c1b388850aee 0x20e408c88f09b47) (w 0x3c4457a8e7c9f3f 0x23a474788e29cfb 0x1e843e089a71cfa 0x2f6c315894f0faa)) (q (w 0x39f6129823704ee 0x19c45a3851b0f91 0x38cc64f84728f93 0x15dc31e87d9001e) (w 0x39f41398e810f92 0xd941b382e31eea 0x17ac7968f8906d6 0x3e1c11b809f1b46)))) (q (q (q (w 0x1f2614a8192813f 0x229e45384ad1155 0x368e47184b31031 0x251e45b89471155) (w 0x26e62d0859f1371 0x13d26cacd951065 0x2ba45d04e7d889e 0x263a7bac44f15ae)) (q (w 0xc344ea498f8346 0x3e8622784f293ab 0x3d860f88f6105c1 0x3dba4acc9590709) (w 0x29543c04fa398d2 0x1e0675d867b01ea 0x3e241b2830d1d39 0x3a8a74ecf2d06ce))) (q (q (w 0x3a742f683671f12 0x82c5da8dd89f4b 0x26042b185390496 0x3a747d285ed052e) (w 0x584698809e8497 0x1f643114bb58496 0x2f6c3378e810aea 0x37662ce896e9a63)) (q (w 0x3a760b08c1d013d 0x3a7418681d30c39 0x74e5da8161013e 0x214c73480e91db5) (w 0xc2418689ef1d6e 0x3a60e9836505c6 0x23da184c8a7116d 0x107432548a78a02))))) (q (q (q (q (w 0x3b6c734859d129e 0x3e244f78e0f10b6 0x28ba325c1d3046e 0x1f625dac387035e) (w 0x3b941da8d6303ea 0xb4416a83a11c32 0x3a4c4908a350936 0x31d4382844f1a0a)) (q (w 0x383c6b0885a83eb 0x8dc3258f8913de 0x6bc72043b583a6 0x192e5ff8ebb0dd6) (w 0x3bc288851b08b9 0x128c24f84970a9e 0xb8c5d48b7f070e 0x3aec375864b0ab2))) (q (q (w 0x192e3e98ad10b3a 0x208c42dc2e31839 0x358608c8ace97ff 0x13ec2918d2d165a) (w 0x2ffc251854f03ea 0x39a44c287670c96 0x383c76d8ebb1aca 0x158c1258f8913de)) (q (w 0xed40e980e90bda 0x3a8c1868f9c81d3 0x74e7c4836706ca 0x3d6466487811b1d) (w 0x3e2407a8fa302c6 0x27542f58161013e 0x3a42f581d301d2 0x7d62cb8d8483a7)))) (q (q (q (w 0x92e07a861d08a6 0x15441b387790ce5 0x92c0e9430d8a46 0x17bc0748161013e) (w 0x82c2f3409f81d2 0x31d414c837481d3 0x10746a741d388a6 0xdd618081ec8497)) (q (w 0xed64d983011005 0x32622cbc1790fd1 0x36c416b464b8262 0x36ba16bc29501d6) (w 0x200a3c0cd7502fa 0x4d46bb89d582f6 0x192e325878102ca 0x2ffe451817b1011))) (q (q (w 0x257e14b895f1631 0x38021dac3b50775 0xeee7278167011e 0x363e14a80ef13c9) (w 0x319a6d8cbc9140d 0x202a70cc2e1019e 0x4d436a4e9d897e 0x202c25f8d449d47)) (q (w 0x3e766bb8cee9dcb 0x4b619a820d0259 0x19d27cec09f1f39 0x18ac27d8df30bb2) (w 0x253c4b18b530f42 0x206418086fa8ceb 0x3e740b086750df7 0x14dc07a89668ceb))))))) (q (q (q (q (q (q (w 0x259c6c788031b7a 0x19d629b8675097e 0x5d40bd8f010ffd 0x64233acf9d0cea) (w 0x363e19a8333052a 0x36f609881250e71 0x36de07a8db70041 0x1c3a7cec3011039)) (q (w 0x259c6db4fa39452 0x19d429b809f01ea 0x23146ec87e89b6f 0x10743f181610d72) (w 0x1ae604f81690116 0xbfc17c856d1c7d 0x37cc21189291256 0x1e844c58ad11306))) (q (q (w 0x253c3e9870f0e32 0x1ae24c5c59d04be 0x2c543ed46b99b6e 0x202a6dbc17d02f6) (w 0x36dc58a8dd98b2e 0x26ca35cc09f0d72 0x36de35c809f1932 0x12d41f1862d12c5)) (q (w 0x37cc494898b0ada 0x1d743d08ad1084a 0x167412f894f0fa6 0x36dc37d81611317) (w 0x326440146fb82c2 0x1ae46db86fb02f6 0x12b424d80208d73 0x5bc40546fb8946)))) (q (q (q (w 0x37ce091882b1b6f 0x10e42954e3f9dca 0x307441588c90042 0x22f4451812117d6) (w 0x26145bf876705c6 0x31406686fb0266 0x23142ce8e3f1366 0x1ca461a89829c7f)) (q (w 0xcf419d84fd084a 0x2d4c7698a410e32 0x20e261ac94f0e1e 0x97c4788a030246) (w 0x1ae471f898b1162 0x280e33a8161013e 0x262c501812f1f45 0x27c33a86b91c7e))) (q (q (w 0x14dc4c5893902c2 0x19d435c8e3f02c2 0x218461a412f813e 0x262c458890511a6) (w 0x4ac7d14a0382c2 0x33437d8a0311e2 0x43c4c5872b018a 0x27c33a86b91c7e)) (q (w 0x200a095c12f02c2 0x34e4503412f818a 0x48c3ff498b8266 0x4ac501c17b02ea) (w 0x1ae404f86751c7e 0x97c20e875c986b 0x1cac09088389dcb 0x58461a81751dca))))) (q (q (q (q (w 0x19d435c8e3f0256 0x1bc4782412b813e 0x19d609585370122 0x37c235cc5011ab5) (w 0x30ac34c87cd0452 0xbfc17c846d0e5e 0x24a4495882312c6 0x1f4c56887a10b3a)) (q (w 0x275e4a787c113ae 0xacc61acf0708d5 0xb8c329835b06be 0x15a463382df0c12) (w 0x24ac5178ba9035e 0x24cc49e86538b3a 0x1eac3d087a30e42 0x20ac7c588bc8f47))) (q (q (w 0x2b44329492b9146 0x253c3e987190f82 0x10c41c3892b1272 0x8407a86fb093e) (w 0x4dc6a284a3095a 0x14dc04f81350246 0x10944eb492b8016 0x275e7698b530846)) (q (w 0x189233ac92b0ce9 0x2ed470c492b8892 0x3bc63a86fb093e 0x128c2568021176b) (w 0x1f4c56889b31a8a 0x845da88029c7f 0x275c25184ad097e 0x2ed63e98ad11c7e)))) (q (q (q (w 0x363c5da89391a89 0x24e633a8537013e 0xce60c981910671 0x382c0cd819f0635) (w 0x12fc0978a06976b 0x4be4d9872b13ae 0x4ba4ebcbd31179 0x24e404f86750262)) (q (w 0x31437d8d4497a7 0x2f4c49c812f019a 0x13d2097c09f0cea 0x27544d946758a32) (w 0x4ac04f8c990daa 0x5ec3ff46fb825e 0x280c6f9493982ea 0x231c73788bc93ab))) (q (q (w 0xed604f83b49407 0x27541da80c50775 0x27c095812f0df6 0x3347278e42876b) (w 0x8469c8bb51316 0x1bec4ea864b076a 0x4ae04f812b025e 0x16fc31a85dd16c5)) (q (w 0x85448f891d0ab2 0xabc13c829703ee 0x1ebc4c18333066a 0x1f4438787190f2a) (w 0x75c488886d129e 0x222448c8913025a 0x167c53b412f9b1e 0x181c4aa84690b42)))))) (q (q (q (q (q (w 0x1e843b88427167e 0x2c543fe43b5929e 0x236443688f7076a 0x1c3c19d833d1222) (w 0x27c465825f116e 0x160469143b59112 0x247453c89270b86 0x146427b83c307aa)) (q (w 0x1d143ca883f076a 0x97c4c287d116da 0x22dc04f88cb1112 0x27c465812f1232) (w 0x326439d412f8256 0x363c751812b025e 0x11841538e98825f 0x2d4c520870b084a))) (q (q (w 0x4647ab852b06b6 0x1c6419f850116da 0xa9e4c28767129e 0x181c27f84fd1371) (w 0xcf419d841d1ab6 0x244446c886d0f9a 0x1e843b8809f1196 0x4bc45b8919129e)) (q (w 0x1ff21dac12b11ee 0x20fc1da82671e3e 0x236443688f7054e 0x22dc04f88cb1222) (w 0x821dac12b025e 0xf0c02d8bc30de2 0xed46ad84fb09ee 0x253c4c287710e8a)))) (q (q (q (w 0x4ac0978919013e 0xed614c8436825f 0x10746a284a30e6d 0x3d6c07789850e8a) (w 0x4be095812f0e76 0x48c41f43bb826a 0x236443688f7054e 0xeec09b88b71222)) (q (w 0x4ac04f88cb025e 0xeec098873a8777 0x20fa21bc12f0256 0x236443682a70242) (w 0x232c47b88b71222 0x4bc1dd873b013e 0x1cec099812b086e 0x4be097812b0776))) (q (q (w 0xeee09881350e75 0x1ff47278f1f0e75 0x4bc0ba817d107e 0x4ae04f812b1196) (w 0x392a097caf91485 0x10de22e837b08de 0x16060c5818d0c2d 0x231a2adc4390ab5)) (q (w 0x167e46288c912ba 0x262221bc4371591 0x192e40d87db04ba 0x19c237dc0cf176d) (w 0x4dc4c54889856e 0x33431448d988fe 0x5ec3ed498b8196 0x1564738417d82fa))))) (q (q (q (q (w 0x10f621e8baa9373 0x217c4eac5350041 0x37aa521c1391483 0x3bd44e583851766) (w 0x13bc2238399175e 0x3dc266849b093e 0x290e4e089cb1486 0x290c07b84cd19c5)) (q (w 0x3c40b14a439396 0x29ec5204a439486 0x131c4ef4a4181e2 0x29044e5844f1d26) (w 0x127c2238c3693bf 0x29de4e58ae91732 0x24c63381390de1 0x2be607b80070396))) (q (q (w 0x277e4ef8a410be2 0x157c2cc81f105bd 0xd544e9839d089e 0x290407b89df039e) (w 0x2b5c51a8a7693bf 0x319a56bc9cb089e 0x8f40d781f71aba 0x3ca43d589eb047e)) (q (w 0x241c3fa859d010a 0x290c00389131102 0x2be442f8495164e 0x290407b89df15ae) (w 0x4e47b947ab9e8a 0x2be43d58a7707a2 0x277c56b80071396 0x277c2f58a4101ee)))) (q (q (q (w 0x30da3d5c9c107a3 0x2ba45cc849f0892 0x3dc0b348819396 0x14cc47849df8f56) (w 0x3dc6b385f09483 0x1c67a4a778f56 0xde42f18b7295af 0x30a4170876f15f3)) (q (w 0x290c4e589df0056 0x29dc3d580f71102 0x59a440c3d11602 0x3dc1e8888115ae) (w 0x14cc3f748818f56 0x147b08f3e8a67 0x11741ce81cf01ee 0xf444e589d3098e))) (q (q (w 0x1eac4408355000e 0x1eae29a8d3887a3 0x282a440c5f11cd6 0x22042f88b29026e) (w 0x22061e88563076a 0x1eac09b8b7713a9 0x17b44f247ab90be 0x58a4eac3d10532)) (q (w 0x1eac4ea8b29026e 0x2b223d5c3d11102 0x1eac22783d101ea 0x18f631e892a8f57) (w 0x22062ce83011835 0x24ae3d580f51381 0x2eb2440c6791101 0x114c31449d58c72))))))))) (q (q (q (q (q (q (q (q (w 0x114c6d849df8532 0xf4449589c11592 0x143422d47ab8f56 0x14364e584f909ee) (w 0x24ae07a88d902c5 0xf4450b8a7d1651 0x290c02d850c9487 0x143650b8b29026e)) (q (w 0xf4449587ab07a2 0xb8412786f09487 0x10dc0678931019a 0x290c4e080f51592) (w 0x272a127c3d10f56 0x3bc68047ab8aa2 0x24ae1e8892a9487 0x29de3d58eb51381))) (q (q (w 0x2ca409b8b9509ed 0x29f64e083d1142e 0x2802594c92b14ed 0x280670e8297026a) (w 0x154c5b1c4cb1379 0x29dc5948b011396 0x15c57d4a778f56 0x2ca60b18167019a)) (q (w 0x153c5b6caf715d1 0x7346c28afa96ef 0x58c0b38f6f00ae 0xf444e584c71bd2) (w 0x2c0412780f514ee 0x126c1e88b28849f 0x24ac127c0f5049e 0xf4428689c09257)))) (q (q (q (w 0x236473e450d9256 0x144428683d114fa 0x93c4e043d19396 0xb8c754424f87a2) (w 0x99c60d43d181b2 0x24ae56186008a1b 0x1f6a53bc13919dd 0x3cc6074a7d82e2)) (q (w 0x131c4ee8c189587 0x1f740bb87fe95f7 0x2c3e58789ca9653 0x205a3d5c7ab1d6a) (w 0x11345734b9582da 0x5dc3ee444d86fe 0x3b463c4bab82da 0x29f653e87fe975b))) (q (q (w 0x154a5dbcce702d1 0x1eac4e589c10996 0x2e0e09b8b8297a7 0x28c053822f00f9) (w 0x1eac59989ca981f 0x5dc00847ab97a6 0x248261bc80317a7 0x1eb43114ab39566)) (q (w 0x1fe23d6c6651696 0x3ca43f34c799e52 0x340679487e499eb 0x19ba29ac53500f5) (w 0x18142cc85d90c32 0x220451d81af1482 0x250c0bb871d13b6 0x125c06c82671616))))) (q (q (q (q (w 0xee41d789910a66 0xbbc5878c530856 0x104c33c885f092a 0x152c1278a0f1382) (w 0x125658687ab1396 0x12545878c0318a5 0x27043d589cb0a96 0x2ba41f98dea892b)) (q (w 0x2c044e087ab0a9e 0x2cc2299c4951396 0x12564e58533092a 0x127a299c0f319c5) (w 0x4d458a458f8b1e 0x19e61b98bce8c33 0x1eae4e58b770f55 0x14d64ce81390a69))) (q (q (w 0x125428889dd0f55 0x277412785351396 0x93e4e584950a22 0x20a224acbab14f9) (w 0x253a29ac80902da 0x102c44647ab849e 0x22061f683d690bf 0x127a4a1c863159d)) (q (w 0x219a4e0c02d0052 0x27041d049cb8862 0x276e07a86f1093e 0x202c45f84bf16fd) (w 0x2776127885f1196 0x283e3fc81791035 0x2b3c431c24f10c5 0x20440b688309483)))) (q (q (q (w 0x2c0668988bc94fb 0x2c2e463817b1035 0x2d4a586c0851dbd 0x33e2587c24f0d06) (w 0x5dc3f84b7781e6 0x26d20bec17d1026 0x6e46aa4bcf82f6 0x250c47f4c03849e)) (q (w 0x365c5a94943849e 0x256651a89589a27 0xe826aac3871b41 0x10ac2a94ce399c6) (w 0x36c6229829c9abb 0x1d2a6f9cf1f1505 0x17bc0b04e3f8116 0x392e06387c69c87))) (q (q (w 0x338e07a8ce3093d 0x36c2427cef5109d 0x199431086230626 0x2a146f24e6f95fe) (w 0x93c5184a85862a 0x2e842388bc49463 0x25561278954978b 0x219a73ec09f0539)) (q (w 0x1c3c0b04c3d987a 0x3ad67278f589d33 0x128c772c4fb1775 0x39146648eda9e0b) (w 0x128c5dd4edb9e6a 0x219c367883a9e0f 0x3d467d4f5b849e 0x3d6a7b0cbad0936)))))) (q (q (q (q (q (w 0x3d6e12787d1143a 0x1fbc7b7c59d1e51 0x1e8447b88bd11e2 0x3dce127894f1eb6) (w 0x22f44188d190fdd 0x93c33d8f5b0e42 0x17bc7b94d199ce6 0x125c2188d1902c2)) (q (w 0x27242a98de9075e 0x26f428d84fb049e 0x346651185231392 0x3d409f8a97093d) (w 0x2dec40d49db93b6 0x219c4d188ff123a 0x23aa54bc24f130a 0x2a5a5bdc24f1a26))) (q (q (w 0x365c5cd4a9789f6 0x93c45e88eb1022 0x344e58588fe9737 0x13ec5cd8a9710ce) (w 0x35844194a97944a 0x28744d18c0911fe 0x289412787d1130a 0xcfc51e88109737)) (q (w 0x23dc45e883111d6 0x20ca51ec24f1736 0x125c08c8387124e 0x28743a28431159e) (w 0xf243e889851eb6 0x23aa5cdcd13049e 0x302645e883102ea 0x13ec5128a3d1736)))) (q (q (q (w 0x344c6ad4a3d9a32 0x261443389a311fe 0x10c4512824f09f6 0x2e6e293852512b2) (w 0x2c064758b0116f5 0x346451284fb1736 0x346454b4a3d947a 0x28f42b18f610862)) (q (w 0x22c0514a3d863a 0x33ec0638628952f 0x10747644b7b8936 0x346620389829737) (w 0x6e4218892f145d 0x232c415888d0d9e 0x3464497c24f118a 0x19ec39087d1143a))) (q (q (w 0x346612787d315a2 0x3e7c41f86531055 0xe1c21884e70d9e 0x346407a849f0936) (w 0x287439087c115a2 0x1f4433d894f0fa6 0xc7427d85ed02c2 0x93c51e85eb175a)) (q (w 0x24dc61a46539446 0x23e41ad835f0676 0x1f04534890310b2 0x17ac33d894f0e42) (w 0x240c5128a3d0c12 0x194c1278523117e 0xcfc2f68e988ca7 0x23ac12785231062))))) (q (q (q (q (w 0x194e51e8653117a 0x188a60fc379183d 0x6ac2b88577053a 0x2f2a61acce31866) (w 0x2f2e1278537144a 0x93c6e289c10255 0x194e5e5865299c7 0x20ca5e5c0f718c5)) (q (w 0x26f23d3c24f0f4e 0x10c43d38c639392 0x24ba68cc4fb1742 0x1d9c56886cf1652) (w 0x3d40b089850fa6 0xdf41bd8de90bda 0xebc24b84311322 0x346460f824f0aa6))) (q (q (w 0x194c51e84fb0bd6 0x1d742008a2e925f 0x225412f89e90372 0x2eb42f68f5902c2) (w 0x1fc412787d315a2 0x253c3d089371e52 0x240c45f85eb11fa 0x93c51e892f0a46)) (q (w 0x37a40b887ee925f 0x146c29185531062 0x24bc47788bd11d6 0x181a497c6531446) (w 0x167425a8b750e7a 0x20e4297841d1776 0x1b3c41f8835105a 0x26143b887a10ece)))) (q (q (q (w 0x20c2297c24f129e 0xf7429788bd02ea 0x2e8421884710a52 0x16d427d85eb183e) (w 0x14dc51e86531446 0x2eb461a473d925e 0xe644014b298bd6 0x5f478f8a5d093e)) (q (w 0x2ca45d6853702f6 0x28f4329892f0e7a 0x16744ee4653863a 0x14dc32988c51196) (w 0x24bc2f58a2319c6 0xb443d64653947a 0x16ac69585630c46 0x198477a89ff137a))) (q (q (w 0x3d42c7473d8c6e 0x265431e8cfc8b1f 0x18dc33089ff0b1e 0x2654311458f975a) (w 0x2eb42c7856313b6 0x307c497c9ff0c6e 0x276e329873d063a 0x384431184530f8d)) (q (w 0x30cc2d58d2b0ac6 0x3bd44ff831d13b6 0x1f1e32986370cc2 0x2aac18b85c50985) (w 0x26f44edcd2b01ea 0x18dc5a586611dea 0x307c42749dd93fe 0x27762f5863713ba))))))) (q (q (q (q (q (q (w 0x28f60be8dd9117d 0x1f1c4ee89db1865 0x19845a58ef513fe 0x39f2329c6530c6e) (w 0x244c33e862308a6 0x26f40d58571146a 0x19f448e47c7849e 0x2ca633e88f693bb)) (q (w 0x158c6c98db10c41 0x25642b14c358bde 0xdec1bc862119c7 0x365e44283669a33) (w 0x3d45884db18ca6 0x194c18e8bad1eda 0x2dea6eccdb10c7e 0x2c443294ce399c6))) (q (q (w 0x27a6d8cdb10c7e 0x37642918db1143e 0xe126d8c24f0ca6 0x146c28f87c70aee) (w 0x2a0e5418b108f8f 0x146c2f685531bd2 0x194c6d887c706fa 0x19f448c4dd9863a)) (q (w 0x287c29787a69cfb 0x3e344be8ed68a5f 0x3db45838d108f4f 0x224c47881b90f4e) (w 0xfc41fc852f11d6 0x114c238852907ba 0x307c2f58ba10862 0x5842da84fb1bb2)))) (q (q (q (w 0xc743298db10bda 0x37cc0ca452f849e 0x2e645bd8bad1622 0x194c2f6852f063a) (w 0x171429c452f9b62 0xd945888a110986 0x194c6d8852f08a6 0x10843fe452f863a)) (q (w 0x31d430e47a78cfa 0x194c6d885ed0a5e 0x163456f83848a5f 0x2e3c2b183f70b56) (w 0x39bc1898e8117b6 0x27fc77a86611696 0xc74329852f0c6e 0x11d460f84d88a5f))) (q (q (w 0x163629789c916c6 0x187651a89cb1215 0x2252329c9c916c5 0x36407a82791726) (w 0x10c43158adb0c4a 0x23ec27d886712a6 0xc044bec24f11fe 0x23f24e5c9031026)) (q (w 0xc044e585eb1046 0x128c48188bf1026 0x149c2918a230a5e 0x14ba4e5c24f0b1a) (w 0x148c58089cb1e0a 0x272e27d8a230b1a 0x225251ac40706bd 0x240c04f897d05ea))))) (q (q (q (q (w 0x132c3e3497d849e 0x149c4be88128f8f 0xc743e38a1f0b1a 0x16364e5852f0946) (w 0x1e8433785d91255 0x208c4a7862b05c6 0x17ac47e893712c6 0x16343e38903143e)) (q (w 0x272c29784a3063a 0x18fc442458d849e 0x27c3e3c3671622 0x163429b89cb143e) (w 0x1714311492b849e 0x2c4431f84c3056a 0x287c04f894f86ca 0x1634495824f0a6e))) (q (q (w 0x2eec475458d9396 0x23bc5b184a309f6 0x2af22c6c58d0a5e 0x3942495c24f0d06) (w 0x17bc18785631e4e 0x25f631b8c61186a 0x18dc4e5c47519f9 0x2af6297858d099a)) (q (w 0x2af456fc9c91865 0x14be297858d099e 0x151612786830a89 0x5c440186190fb5) (w 0x2c545d5458d82da 0x16343ff8739026a 0x59c04684948c33 0x2af64ec861901e6)))) (q (q (q (w 0x2b7658c8add12bd 0x2c32580c4211835 0x231c3f483c90842 0x260a583c24f1ce6) (w 0x2804503475f8ebe 0x6e43f24a0781ea 0x26341994b0d8fee 0x73c07b8b1896f7)) (q (w 0x34465ff88aa986b 0x200a6d8c86711fd 0x2e644c64dd99e3e 0x97c3d44df38c52) (w 0x3b5e10881909d33 0x22dc27d8bff1981 0x3c162978cc19156 0x3d6e23884751741))) (q (q (w 0x2b7258bc2ef162d 0x11ec77f44d989b2 0x2d2c7594add88e2 0x11ee238847b1712) (w 0x1cf445b868110cd 0x22cc45484fb1146 0x147c28d8ce30862 0x219a759c8af16c6)) (q (w 0x37bc2064f618cfa 0x93c3f38161010a 0x25f47b088b69edb 0x269c7598d5d1eda) (w 0x10c41e484e50eca 0x22a427d8ce31166 0x2d8c4de851b0a3e 0xd7a759c24f115e)))))) (q (q (q (q (q (w 0x97c58b871b0a6a 0x17ac45881b90b3a 0x1a0417785ed02c2 0x93c451888b116e) (w 0x2d244ed86609ec3 0x3d8431b89db93fe 0x148c4578b63137a 0x354a7b0c52f1d66)) (q (w 0x33fc33e859d1516 0x14bc3f38085116e 0x2a2e12785ed02c2 0x27fc5a48bdb1d55) (w 0x6e454586371556 0x35740b085eb1162 0x2d8c7598f610bda 0x14bc44588af137a))) (q (q (w 0x158c61e4a8b849e 0x21bc7214c3d9166 0x5d44e589ff05c6 0x228c45584fb1052) (w 0x31fa755c24f0c6e 0x3aac2938c3310e6 0x26c46608637187a 0x2a2c45488af09f6)) (q (w 0x5bc4044cc18a5e 0x13ec41488ab1eba 0x338a755ca8b0a5e 0x22cc43384311e0e) (w 0x149c29288b70cfe 0x2a2c45584fb1d56 0x39ba671c52f1152 0x2922c5c6610b16)))) (q (q (q (w 0xfe403f8cc9189e 0x21cc496877d0a86 0x58461e858b0946 0xf2445784fb12fa) (w 0x18dc63088a91166 0x296127852f0d06 0x30cc4398c7f1879 0x18dc34180a50a4e)) (q (w 0x22bc27d8cc119c6 0x14bc54588ab1152 0xfe65458f04814b 0xfe61fc894f0149) (w 0x18dc60f89cb109d 0x17645ff87768a87 0x27fc33084c30b36 0x2aa44398b491d02))) (q (q (w 0x13ec2a185271866 0x2aac31b88ab115e 0xc4c698458b9ef2 0x150c6198b490d6e) (w 0xfe431b8f790b16 0x14bc4578a8b014a 0x230c340861c814b 0x1f4a1fcc8ef1226)) (q (w 0x30845524543849e 0x1d2c2c681350b17 0x187641d88c71036 0x2044504858d0b15) (w 0x18744338831117a 0x3642f78161177e 0x288c1278397093e 0x2efc30c8a348b17))))) (q (q (q (q (w 0x10c4229858a8b1b 0xfe44de8b6312b2 0x29428d851f09f6 0x1da4390858c8b17) (w 0x2564218845309ca 0x22341e48b6304be 0x162c4498899113a 0x29427d85ef02c2)) (q (w 0x93c511851b0a3e 0x1c0406c8c388b17 0x10c433d8adb0c52 0x163612784fb10ce) (w 0x2e646f981351c45 0x5b4286461995b6 0x206c3fc859d1bde 0x2c02286c83b122a))) (q (q (w 0x1fbc2ce817104ce 0x1434433883111e2 0x23dc2c6891c8a1b 0x22f42c688c68c3b) (w 0x10c46ae861d0a1a 0x147c20585f10c32 0x2d8c4de85631446 0x2f02286c4fb07f2)) (q (w 0x1434052458d849e 0x3574680450d8b16 0x22342ce87d51476 0x2d8c28688a11136) (w 0x288c27d83f9137a 0x2aba1fcc24f0b16 0x93c721850d849e 0xccc55b81628b17)))) (q (q (q (w 0x1f4450e8acf021e 0x23fa30cc24f09f6 0x162c30c883b02ea 0x240a2c5ca2505de) (w 0x1876127883f1eaa 0x5d443785ef10f5 0xbbc2c5883111d6 0x162e51284fb0c3a)) (q (w 0x232c45f8e9d1775 0xfe405284fb0b16 0x22340ba8b9a8b17 0x162c4508827112a) (w 0x162e12783f909f6 0x219c5a984311745 0x102c30c461d849e 0x20ec0ba88c68c33))) (q (q (w 0x10c45d188228eef 0x240c47e89f91b62 0x206a3bec24f144a 0x2454177841d1292) (w 0x1df430e891d118e 0x2e1230ec24f144a 0x195c1a284bb096a 0x994390893d06b6)) (q (w 0x1ea43bd877304c6 0x23ac2ce82ef1ab6 0x20c447b88bd11e2 0x1df230eca250c3a) (w 0x289427d86190eee 0xf7460f861d1812 0x162c2b18bf90a52 0x162e27d80a507f2)))))))) (q (q (q (q (q (q (w 0x209c44a8f551119 0xfe451284fb0b16 0x2c5c38d43f9849e 0x2c7c0dc859d06be) (w 0x6a4483891304be 0x6964de81ab034a 0xe5410486dd0e61 0x8f411081b70796)) (q (w 0x181411f840d081e 0x93c3fb8421010a 0x162e2ce8b16872b 0x6e42c58f7b047d) (w 0x251450c8a3b072a 0xd7c38c871b0e3a 0x11fc6ae840b164e 0x132c1d181611446))) (q (q (w 0x162c38d4395849e 0x23c417781b91306 0x14bc0d2839511ee 0x17b40b08a230b6a) (w 0x69612783f90bd6 0x39cc21080850ddd 0x16746ae83958fd2 0x232c4de8b630372)) (q (w 0x288c0d288c3118a 0xfe42f585ed02c2 0x2c043f241a5849e 0x167412f8d5d080e) (w 0x226c44689bd16c6 0x288c0d288a11132 0xfe42f585ed02c2 0x2e5441b41a5849e)))) (q (q (q (w 0x22340dc83948b17 0x2d8c2ce85531bd2 0x2af446188c51196 0x288c28d8161034a) (w 0x2941fc85ed0bd6 0x6e458b41a5849e 0x260c47e89370e36 0x21ba30cc2ef10de)) (q (w 0x13ec30c89030816 0x167474c440b944a 0x228444a889b0c33 0x13ec2f681610816) (w 0x93c0d283f90bd6 0x24e468d88328817 0x1e6a205c1a50816 0x2dd42ae89250dbe))) (q (q (w 0x95c4998a3b0b0a 0x356c3d487710eea 0x5841ee81b90b3a 0x13ec7ad85ed0a52) (w 0x231460f85b50c12 0x36dc12788bf1196 0x102c415888d117e 0x3c040d283f90bd6)) (q (w 0x93c5b441a5814a 0x102e7748b1087f3 0x18766bf88851c6d 0x69236ec7ab0ee1) (w 0x186c33746df8f8e 0x186e2e985c50662 0x102a377c24f0f11 0x69405286df0c36))))) (q (q (q (q (w 0x102e266873c834b 0x11ea0e8c1eb03a1 0x18dc67e447b88ea 0x69420580a508f6) (w 0x186e7408ef288f7 0x18dc26689db1379 0x69423d8aab0ae2 0x307c7ad8cfc8dbf)) (q (w 0x11ec36f871b8bd6 0x365a23dc1a50c6e 0x2d2c36fc3131a62 0x27241fb887313fe) (w 0x69431b847b0cde 0x16ac2b187ac87ef 0x18dc4e488730cc2 0x17346c38e8088f7))) (q (q (w 0x2d2423d8aab0bca 0x30cc31b85270d6e 0x1adc5a486df1392 0xfdc5c789c91866) (w 0x29605281a50c6e 0x22c42ce8d5d19e9 0x28ec4c181610bde 0x13943b487650e42)) (q (w 0x228c1e48d190862 0x69612788b3116e 0x25640b084310ebd 0x31721fbc24f0bde) (w 0x69431583f712c2 0xf2429a88090602 0x22cc45b88a30d02 0x146c32989bd049e)))) (q (q (q (w 0x69645784fb0a3e 0x11d41c384310fad 0x26ac518892709ca 0x13ec6ad87711432) (w 0x228c45581750792 0x20a40d28c1f049e 0x69629788b31152 0x25244378e431161)) (q (w 0x10744048bff0602 0x93c45588a3116e 0x14bc27d81a50a46 0x26045e58cb8834b) (w 0x26f45b183f7970e 0x11d64ef8b6b0aee 0x93c1e48d6909c9 0x30d463a8a0688f7))) (q (q (w 0x11d42b8856316c6 0x129a36fc1a5014a 0x1744c0471d949e 0x30d45034731970e) (w 0x2ed239ec0a5034a 0x1cf42f88d6d0e62 0x74c05281a5052e 0x1e8a0d2c0a50dbe)) (q (w 0x127c67a8535070e 0x167434080f51aba 0x26f463a85eb1162 0x22dc45188af0ca6) (w 0x74e29780a5034a 0x17ac0ba86191161 0x17b40b081d31156 0x228c45b81a509f6)))))) (q (q (q (q (q (w 0x74e127852f1052 0x2ffc180859d128d 0x22c45e584a31012 0x30cc45585eb0256) (w 0x29427d81d30a46 0x228c34088af034a 0x74e127852f116e 0x26f45b18c7507ed)) (q (w 0x2940e984750ae2 0x17b407a84d887ef 0x2b741fb8c1f0bd6 0x69605281d3034a) (w 0x74c0d28125170d 0x19f404f41a5814a 0x2940d2824f116e 0x3c2424e41d38a5e))) (q (q (w 0x11d45b185630b26 0xcc404f8d81143e 0x27240528731052e 0xfde12781a503a6) (w 0xcc410985eb1e59 0x6940e983f7052e 0x272c2c741a5814a 0x24ba0e9c1a50c6e)) (q (w 0x188421889ad0946 0x307c0ba81d30ac6 0x228c31b84fb1052 0x22ac45488b30792) (w 0x14bc0d2840b1362 0xb4450941d3849e 0x19842d58d2b0ac6 0x149c619887313fe)))) (q (q (q (w 0x69431b80a503a6 0x26f20e9c52f115e 0x22bc31b8653177a 0x74c29786370e36) (w 0x35921fbc1a5014a 0x30cc4398b490682 0x22bc31b85271552 0x29429781d307ee)) (q (w 0x1cc40ca41d3834a 0x3bfc2298d4d186a 0x124416d43418c6e 0x158c1d38ead13fe) (w 0x353414b8eff0682 0x17b42b143418c6e 0x39442f78f2707ef 0x2d8c455836b02c2))) (q (q (w 0x22bc0e9830f15fe 0x2940d286370682 0x3152052c24f0a5e 0x19520d2ccc31cf6) (w 0x93c24441d3849e 0xd061278548861f 0x13a21b5c24f130d 0x93c273440b849e)) (q (w 0x11d612784e488a7 0x1502244c24f0a8d 0x93c2464491849e 0x123e127848e891b) (w 0x13aa245c24f0915 0x93c206449d849e 0x103e127840e881b 0x1042204c24f0811))))) (q (q (q (q (w 0x93c5a94411849e 0x13961278b3e89b3 0x2e4a273c24f1291 0x93c5cb44e9849e) (w 0x14be127895289d7 0x1f422a0c24f0cf5 0x93c4c24547849e 0x163e12787d48a93)) (q (w 0x2e4230cc24f1859 0x93c5c64655849e 0x1b7e12787368cf7 0x58238dc24f0e69) (w 0x93c4ab4161849e 0x1cde1278be68e6b 0x2572367c24f0d9d 0x93c63b473d849e))) (q (q (w 0x1dd61278e048ebf 0x38d23bbc24f1895 0x93c4b1477d849e 0x1e8e1278ed48f13) (w 0x1c2a3d4c24f1dbd 0x93c769470b849e 0x1f1e1278ec88f5b 0x1f323e8c24f1571)) (q (w 0x93c7ab47cd849e 0x1f5612789648fa7 0x27a23ebc24f1a45 0x93c4d24913849e) (w 0x24ce1278bb8925f 0x3d1a387c24f0e1d 0x93c1f14939849e 0x208e127882287c7)))) (q (q (q (w 0x3d224a3c24f12dd 0x93c5bf4949849e 0x27e127809e929f 0x4ba095c24f0255) (w 0x93c2cf412f849e 0x254e1278a028b3f 0x17f24abc24f1a89 0x93c3ae45fd849e)) (q (w 0xa9e12782a68ebb 0x452127c24f0efd 0x7ac3754115822e 0x256616d889e8eff) (w 0x123a4aec7570919 0xe045664961871a 0xf2429888e492c7 0x23c46a788da8a63))) (w 0x12cb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,10847144907794660253719),(16,117660630597718),(17,8301971678660090011788),(19,936858133631975564),(26,891813343278465159),(31,954875282531164297),(32,6494010598407284031622),(40,129660024460957366941220875),(50,16616688715103144019930474951534026758),(52,13651113095330943262770),(53,1032474637155697984122497769489),(61,117660227911766),(65,82209907429036952849022983),(79,136352395354240),(82,133605495619799),(93,130869245464505973024653331),(95,120956816351372),(105,381162111102365694651421744963710412275720),(106,99516339609744),(116,8412557569709665771688),(133,117660227608662),(138,2312420019852856447709170094006278),(142,122407096840672632358789126),(148,7896048723000072126550),(149,9150620989088540393569),(150,8412557571358463312011),(151,4722659247634904252433),(176,1425454),(185,14765465781),(190,123154966519841),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,111234457636805684796825645),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(210,599232802892935526924395667613),(214,194621209362531),(217,2089335797133173826439968242941962),(223,2028374673607142817089751238328326),(224,247606446115881701997610811420),(225,10847144912192706764806),(232,1121529913314517161),(233,316949224343182217754622492704),(234,55919534564749182701256838),(241,963875879145185297),(244,13208332681419566800943),(246,36573806468974221797482528),(248,15638143161),(249,15637487750),(250,8523364151434700570771),(254,2170465435547780508135207559380998),(258,13355924648406880313355),(259,10994520702001000833034),(260,10994736881380184383498),(267,1053937981860438154),(268,1053944578930204810),(293,1504258906900848654),(295,990862294886580280),(324,282280554095039643588122443794),(325,11289920815357093109778),(334,837769598330101906),(335,1089973376620331187),(336,1089971177462849682),(337,599232499111769452597506064552),(339,21269676413706892252526297977083658269),(361,136904768413877),(363,842274297670394003),(366,284756435538809090376894529542),(385,164713282643592123120496281013406914592793),(387,963875885588070457),(388,9150593984536695742522),(390,128657961525405),(391,1540279456911474758),(400,2434136767347830231678982132613144),(406,9187573052623585460403),(407,102815746965555),(412,842257802512646278),(416,12987084341976047943712),(420,869297544769151130),(426,1040449725516931207),(428,11585037196439035723823),(437,1585320401054146577),(442,36573806468974221193379865),(443,14794739153262386675778),(458,58033752580313359940182054),(463,119311374540934),(467,1094503914618151085),(472,74962366974181505328890006),(474,1094498968963309715),(477,1116995522328051832),(478,9187577550176570228920),(480,130302598029450),(487,136905572950073),(488,11437814574651831443511),(489,8966144560947828834443),(493,73148646149317537614151818),(497,2596448045215107215001184356548640),(500,124523344331401877609070604),(507,15436898479),(508,70375254491168),(510,893021),(514,864744460742484032),(515,136351656190009),(516,183623811153990),(517,1558296054712582170),(518,183623811153934),(519,183623811121166),(520,183623408467982),(532,1121521666642116753),(539,73148498570861897797746822),(542,19109680895795185690677187267669344262),(544,136905506955469),(545,282280555275775397087943393298),(546,12470512453668838203410),(549,972895731307430035),(550,1094503367077224661),(553,1558296054712647706),(565,931043344366741608341088698420),(569,8966135553199758000274),(570,1558296054712647754),(573,3948017612972844777486),(574,810734254925430924),(580,12987084341976316379168),(581,1540279456911474710),(582,1540279456911376406),(583,1540278906820018198),(584,12987084341976316444752),(585,14564253847),(586,85771571175457),(590,1558295504352788506),(595,1094477526137757831),(609,15839207605),(620,576514084792107040),(625,1121529913180692697),(626,1585320401054203921),(627,36573806509514864780902425),(628,576491542320398358),(629,4722911466257004249113),(632,1121531012490952889),(643,123314123386407213708361757),(644,1053962168162811971),(645,247616118703174372530829410332),(646,544971292731105312),(650,125359158419656),(651,15772377293),(654,123709353599116),(661,12765583798204147130397),(662,12618009843415447429145),(663,576527280542253112),(664,827014676889547573699134709774),(665,14497276039),(666,837755296960430113),(668,133605830860978),(672,3539072),(673,3440768),(674,1585320401323098144),(675,3408000),(676,3506304),(685,111829881547431942942285874),(686,194621209395299),(687,16242262243),(689,15705358563),(690,16242229475),(691,1859759),(704,203417369329699),(707,13208337187767973240879),(709,125904550895649),(710,544971292731113504),(711,3473536),(715,7084198295981418356761),(719,599233709660938544266187636774),(721,13208413748962376736809),(724,2028404386284037923462673126735878),(728,128108541313192),(729,1089998668676251814),(743,15906463915),(752,1121523315305357481),(755,1026919682631098536),(756,130307833036972),(765,9187573047676253159636),(766,38690090776631518031183904),(773,916177787583101432530488442964),(780,1012735900393173226457181380626),(781,9187573048773214306472),(782,1117026863711527094),(792,1445725856378716208),(793,1675403390463148084),(794,112443752355270242096021554),(797,1121529912375124149),(798,133605092925618),(802,1117027414004367540),(805,747786511201772201488668622862),(807,111225898316013242266624048),(809,123709890961623),(810,576493191252230170),(813,1062978719843696715),(815,13355929156955920621615),(826,120410617389210),(828,32040297801453765893636102),(829,183624683593798),(836,14351864145614343323654),(837,14698127502),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(841,2312442300355490579888528234397714),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,1896072624640409638),(846,1053945129088696492),(847,3547451),(848,31435871654542306642878486),(850,3252489),(851,3318025),(852,120410617364555),(853,3350797),(855,3514641),(856,3547409),(857,14647165183078376472610),(858,3252501),(859,1121529913180356765),(860,1585320401255530525),(861,3449113),(862,3514649),(863,3547417),(866,3547421),(869,14794739135668052885538),(870,9187514477789004079272),(871,12765561280206010277917),(872,3187043),(873,3186983),(874,11745312907),(875,2150183023526277184971203076702218),(876,297137347494716228791800496162),(877,3350823),(878,2891904),(879,12323397936965328486480),(882,8634112159971199967296),(884,16712024245),(885,1089970077414260850),(886,2744623),(887,576511335945879578),(888,118209782169742),(890,1657384043010334767),(891,136903694131305),(892,1121521666642018508),(893,116010826260627),(896,3547447),(897,614054529363309102598229131288),(898,133605830877365),(899,3350841),(900,864770297587687439),(901,576493741612089370),(903,35738154819616),(904,123324084731801904668377138),(905,91280983579182341093187622),(907,80273610948709),(909,55497419007053436558229601451265015874),(910,74962366798520776748540039),(911,136904500322449),(912,3547457),(913,14647165200672710262850),(914,2028448957264014187361744988487686),(915,3984933619667015426080),(916,14942313105852063088706),(917,1035908187906162790),(918,1089951383434608754),(919,15052993570294320398402),(920,133603213631627),(921,136904634466517),(922,576514084523606048),(923,4722780864068108902429),(924,702641815480746012),(925,1116972981198831736),(926,4722884455657577693222),(929,576519582283071502),(930,3514703),(932,3187027),(933,1053922586415644778),(934,13355929156955450859567),(935,188431),(936,2842967),(937,3449175),(939,3514711),(942,576527279669772336),(943,576524531696156754),(944,2332704912893443004169322554933273),(947,3514715),(949,222108463186019),(950,61146942240142593863819813062277922882),(951,136355885244595),(954,436884901674221593),(955,103369872980071943854538774),(956,130307833077937),(958,4722659249284238802973),(959,8929057396574412701810),(960,7084337934513203847201),(962,1933405),(963,1508763056686776390),(964,66528238952536),(968,1117025764334272692),(969,136903694032953),(970,3416427),(971,3481963),(972,16376496221),(974,119311374540951),(975,12322906983029065572432),(977,100953939833753197487767566),(978,1802357),(979,136349106577489),(980,2951812344557387202574),(981,3383424),(982,544988887132012576),(983,3416435),(984,3449203),(991,16617114724943864916875950536806973446),(993,1117016417009008840),(994,2842959),(995,544988887400448032),(996,842273747645841542),(997,824256598411174023),(998,576496490458251296),(999,1058466323049701515),(1000,4722848401019082522671),(1001,4722803382066648186909),(1002,4722884455657577725994),(1003,576487143736950822),(1004,1026919683100868776),(1008,15101198429),(1009,105564794388529),(1025,80273610948632),(1041,576527279669837880),(1042,16443252917),(1056,125359426830536),(1057,118207567044679),(1059,819735405792378934),(1061,837749804301860922),(1063,1121530463070650568),(1065,963869287847886934),(1067,981864992377716826),(1069,14429904953),(1070,96718788228419618752167965),(1071,1116998272918487097),(1073,2842752),(1075,576519582350270546),(1077,117659959246994),(1079,3579082717203257483296),(1081,1121521666105204940),(1087,12618090917005437370455),(1088,128657693294795),(1090,16376479921),(1092,14765433011),(1107,9150566911255912357917),(1132,986406528176316550),(1161,4722830383871055749134),(1168,1094495120471548102),(1169,1008901983707070513),(1170,1639370194860736556),(1171,183624952004678),(1172,196819561537603),(1173,193520556802136),(1174,125359158403281),(1175,31133049948863736691679246),(1176,1035943925054292115),(1177,576493741612023834),(1178,120956816359563),(1179,1117019166458323040),(1180,4722884429816101527578),(1181,12013715603),(1182,3449209),(1183,14765400237),(1184,1630361895557636173),(1185,70730425165314363635752986),(1186,3383599),(1187,70375723884561),(1188,103371644061172647422779414),(1189,1693419988130259000),(1190,1693419988130259032),(1191,576527279736946744),(1192,38690090808156164995727385),(1193,104580717454782197068726298),(1194,576514084792041504),(1195,70375254458400),(1196,8929052891873461289014),(1197,3481959),(1198,1932092624492609558),(1199,73450729886136376067539078),(1200,1540287703248683030),(1201,599230989209031176004224843981),(1202,100953792421997815033102350),(1203,136354475982937),(1204,100615380738099),(1205,1026940026280878283),(1206,3023183),(1208,7890714018136336801451453955981327),(1209,133606502310101),(1210,269902968788123804504984715298),(1211,11142297321521979711530),(1212,12549709851),(1213,1035894441594331193),(1215,136354474958935),(1216,133603213631658),(1217,1441187618644942880),(1220,11142315338119512449038),(1221,133605830647955),(1222,1094477525801844870),(1223,8929061902373466005673),(1224,118211527385238),(1225,1040450275608158358),(1226,837771247731761298),(1227,16375980203),(1228,316932297315501115712523730970),(1229,995401077208334400),(1230,1026944424864342170),(1231,136905506832562),(1232,963850593868234838),(1233,3514721),(1235,3481935),(1236,3449143),(1239,3416379),(1241,864771402066083904),(1242,1008886590141939808),(1243,837755852756664378),(1244,13355960682153648021546),(1245,4722884453457749278807),(1246,125359426871496),(1247,14765531309),(1248,118761685377159),(1249,125359426855066),(1250,3481903),(1251,1121521666641600657),(1252,229),(1254,1121521666642116812),(1255,125903880405126),(1256,134705812611288),(1257,1040450275608289415),(1258,616567590294190183953049755848),(1259,8043645193034236928064),(1260,14429937811),(1262,136355146375274),(1263,1094498968694874259),(1264,3023191),(1265,136354543091917),(1266,8486326530506415587462),(1267,123709823844433),(1269,3547439),(1270,2810191),(1271,12953444525),(1272,53175245572228331539964286925090848782),(1273,1026941125658230984),(1274,9150593984536427307062),(1275,316941969755201819257287737366),(1276,9150593972441799458873),(1277,8486484121853924925523),(1278,14315123807345938333762),(1279,136905506881720),(1280,8966085996559346000006),(1282,120409073827982),(1284,102814740168794),(1285,96217603424395),(1286,102816082477195),(1287,1053921484756230177),(1288,869296994879168658),(1289,136905506963634),(1290,14698602643),(1291,14698340499),(1292,3383631),(1293,15975362285431414972430),(1294,3416411),(1295,16644833409),(1296,136905507012824),(1297,16644571265),(1299,8929260079443331440723),(1300,8486340029205837258813),(1301,8929061886975671803965),(1302,8929206021953145167936),(1303,1612355193964904486),(1305,8634085096041432768608),(1306,96723215973956399202172960),(1307,1998957),(1308,16711983288),(1309,3481969),(1310,123158188392481),(1311,1053921483749416976),(1312,576519582350270490),(1313,8486488680434569994374),(1314,120410080493651),(1315,3383667),(1316,1053962723422060682),(1317,102816619380883),(1318,8486484158686758821927),(1319,136352328261805),(1320,1670866251771428886),(1321,14161502355),(1322,1581105),(1323,102816753819802),(1324,8928926755895965884507),(1325,7896039728446677811286),(1326,118207634554904),(1327,136904500322512),(1328,2028404384168011861222355525255174),(1329,783712103579369505),(1330,13208332681418425950255),(1331,11142315338119445266446),(1332,1008872843427455033),(1333,9150639008432972570679),(1334,963817603619823671),(1335,810742502202146832),(1336,1008926723457204320),(1337,2580783),(1338,136903694917816),(1339,1794235),(1340,9150639005139001606187),(1341,14698373270),(1342,981870486714064929),(1343,12953460905),(1344,120960977617083),(1345,1116998822675202192),(1346,136903694753961),(1347,106114550431888),(1348,9187573048775831920855),(1350,96718788480624496352821280),(1351,13577348630436500594705),(1352,13872528070709252653112),(1353,1666466560019808306),(1354,1914089222441615402),(1355,936828446482456712),(1356,13651108582383788974135),(1357,11476877451),(1358,1008906378532102201),(1359,1035928531287302278),(1360,14161232019),(1361,1117027414004408500),(1363,14764908653),(1364,136905507037357),(1365,1121529913650462902),(1366,958557),(1368,163425615864559321056148537350),(1369,601708682971479263127449272524),(1370,1802349),(1373,120409074057386),(1374,968376734691368993),(1375,1053959968669909081),(1376,1026944424931451080),(1377,14429593735),(1378,8634098644228005576842),(1379,1035946125889290383),(1380,1035946125889290374),(1381,1103507267595632840),(1382,599231896087867832412541731028),(1383,1558304301117038618),(1384,3449191),(1385,1094495120404332698),(1386,8412728729038447386839),(1387,8929206034601757237383),(1388,118211594215559),(1389,8412710711340798935190),(1391,14832697501),(1392,120410617782426),(1393,1612345298024849446),(1394,120410952851598),(1395,1053963273782313164),(1396,1026944424662982860),(1397,1728659),(1398,1121521666642092236),(1399,118761685434515),(1400,7084387452663326171179),(1401,1090000867967975594),(1402,113643749955257344492765209),(1403,14765662413),(1404,1099007516997329101),(1405,8670983145520491061448),(1406,968379483135492160),(1409,12550815901),(1410,1855553422469234736),(1411,70729244645748489603899434),(1412,8633913997743332073614),(1413,1053947873035296801),(1414,8486322008206566809616),(1415,53332488683552),(1416,136352395346100),(1417,15101288664),(1418,10335953035),(1420,1094477526070509718),(1421,100617260679225),(1422,1204366),(1424,112443752355270242096283730),(1425,123709756686490),(1426,11142297321521979711502),(1427,95667175825457),(1428,136354072633434),(1429,1094477526070542490),(1430,810742502202245148),(1431,15839486109),(1432,15101296841),(1433,15101288649),(1434,123709555286215),(1435,15839469781),(1436,124806851911818),(1437,136905507045596),(1438,111829881506892948957519927),(1440,1094495120471548054),(1441,129207314784410),(1442,133605831188693),(1443,16376406235),(1445,136905573990569),(1446,118211594494102),(1447,1094498968359362743),(1448,123709823754385),(1450,12013748371),(1451,1508769654561849426),(1452,247615514018863101733507317766),(1453,1121520016703504534),(1454,221199),(1455,14698373298),(1456,7505387856700126030729720984199195),(1457,1026944424931434711),(1458,2028466291749516060052333485178886),(1459,134702725243050),(1462,8412728728488557338833),(1463,38689205292379185883955232),(1464,123159866687693),(1465,1099008066753142984),(1466,202317388120161),(1467,118209513709706),(1468,1585333595798052896),(1469,1094477524124123270),(1470,84672462856331),(1472,118761684885575),(1473,129207382007947),(1474,539769061058762446553242501160),(1475,133603213631642),(1476,1121529911972421813),(1477,9003105606937009922230),(1479,16712098028),(1484,118761685926023),(1486,12953452601),(1487,1950088878576943126),(1488,1035946675981140168),(1490,109413756493959),(1491,1121523865061089449),(1492,1612355193965133894),(1493,702640711069343769),(1494,133605160050835),(1495,1121520017039089872),(1496,1053965472469172313),(1497,130307229155533),(1498,9150449852303505703046),(1499,963870386151342219),(1501,6510313560),(1503,127008090284167),(1505,1504258906900848714),(1506,69521647356570215791648968),(1507,1228827),(1508,1228939),(1510,133055739748507),(1511,67705232969259177191153689),(1512,8929215044004330766538),(1513,44131105699797613446176793),(1514,11806208971389616259097),(1515,123708816728209),(1516,2312442300053332916468614301057042),(1517,16376488109),(1518,2028466291749516060051783729364998),(1519,12618090910408166268998),(1520,981886983818403975),(1521,8043618181336037245072),(1522,1228815),(1524,15101198541),(1525,133603012305043),(1526,120960976576539),(1527,14905509701243808317480),(1528,16309256405),(1529,16309297365),(1530,1121521666306441416),(1531,32342566118351713927315536),(1533,1581113),(1534,1089973926376145066),(1536,2028466291749552949036331521163270),(1537,4722830383870988599310),(1538,8929206035155875692742),(1539,1666466560019808338),(1541,34760602292582301121052759),(1542,9187546023329575608521),(1543,62871669594184056575180936),(1544,120960977551547),(1545,12282085511),(1546,16617195862012337758505627821839409158),(1547,221207),(1548,1058471271858864328),(1549,38689463510759173253365792),(1550,14429913271),(1553,12549775387),(1554,3039579),(1555,990908478334935180),(1556,118211594018951),(1557,15089887047994768236578),(1559,8965959893569615552647),(1560,12619077197077225750535),(1561,125359158263965),(1563,5387097863744825860129),(1565,15200693613226860347424),(1567,1261583),(1568,1026919682966642856),(1569,8929282601297611768013),(1570,101167351947411),(1571,108203104088588605979025455),(1572,16711688375),(1574,8633918497494803005611),(1576,129205167038618),(1577,1089990971021205705),(1578,8929264583050610270409),(1579,1094502817254269082),(1580,1666466566462398514),(1581,616564265785070719723181252782),(1583,2028466291749552949036883760136210),(1584,16376479925),(1585,15101305032),(1586,15772385453),(1587,8929061901822569136274),(1588,1089998115900416135),(1589,1666452816124461106),(1590,16711909557),(1591,15772385485),(1592,8929215044004330766411),(1593,247605539200129040543652315146),(1596,13577857559734986276929),(1597,1121523315305275561),(1598,13624287371),(1599,1121530463137759433),(1600,819754099772031030),(1601,486445940870938656),(1602,13208332681419164295238),(1603,1089990971155439762),(1604,1666466560019677234),(1605,88859922021831174867181574),(1606,1121530463137489065),(1607,1117025764199792812),(1608,73450656238788712510881960),(1609,12618090910408166268950),(1610,183624952004622),(1611,13577380165529899761712),(1612,12282183827),(1613,1950089428668301334),(1614,75264561522086766345658570),(1615,15101288656),(1616,136903694680245),(1617,14295900304),(1618,9187577556774378307793),(1619,62478746394127924395127306217507848288),(1620,1121521666642125017),(1621,16309256373),(1622,16309387445),(1623,1116992769656299574),(1624,819741454247182390),(1625,819690869933482001),(1626,1117010367546597430),(1627,99517682008208),(1629,819708462119526429),(1630,819690869933482013),(1631,1058448728715903115),(1633,1026944424931295389),(1634,96718788228419618550841369),(1635,120410617757883),(1636,12953428113),(1637,123617129618052973334986786),(1638,133605831155925),(1639,981904030141407378),(1640,120960977551507),(1641,12550643854),(1642,1117016417411711188),(1643,133603213615274),(1644,1117027412326662344),(1645,842273196279382070),(1646,133603213394067),(1647,1121529913046163637),(1648,1630362445917298730),(1650,12550750355),(1651,117659959222411),(1652,123709354041488),(1653,1103514961828012178),(1654,599232500034174211926862971030),(1655,1532058),(1656,8966144560948835467414),(1657,1950085030084952078),(1659,8265109701964690702432),(1660,98416425255046),(1661,8966135548799832473746),(1662,1099001469012181148),(1663,837748699420827695),(1665,788223404419432497),(1666,1094498968963571890),(1667,1094498968963571893),(1668,3367548648892260790728930442054176270729756678),(1669,73450582456316567458594962),(1670,102816082509963),(1671,111829918476942290041921591),(1672,1008911882129981473),(1673,1053965470992777249),(1674,8634085135073625366571),(1675,14429569159),(1678,1121519466880368821),(1679,1878064824006098994),(1680,1364696793656737814),(1682,11437499272096421175334),(1683,102816753819805),(1684,29922832695026112912244742),(1685,128107534688406),(1686,981883686357368922),(1687,1360113478899384337),(1689,120410684416142),(1690,136905506963666),(1691,14698496157),(1692,100615448510550),(1693,599229175598796675348692066443),(1694,824243403734728790),(1695,101167352037514),(1696,1089992620221554834),(1697,8486511180284925698087),(1699,12349530259),(1700,14765629613),(1701,10537255051),(1702,1121529913046163639),(1703,1504258906229702670),(1704,1116994968679555130),(1705,1657395038596235281),(1706,1504311684130103376),(1707,123154966773841),(1708,12550643862),(1709,193520556802080),(1710,123709555286161),(1711,163425616307353245215308726278),(1712,12765628834750780629021),(1713,68915892971992665942253714),(1714,837768498281513018),(1715,11745280135),(1717,12550750347),(1718,968374537145409671),(1719,136355684114605),(1720,136355684122804),(1721,864790096045736000),(1722,864787345521631296),(1723,864793943195304000),(1724,1035945574924869696),(1725,995415378779332754),(1726,1098981125161058475),(1727,16376479916),(1729,15705219243),(1730,12282282131),(1731,102816753819818),(1732,833262149740863630),(1733,1008891537675518010),(1734,968389380887666823),(1735,842273745968119942),(1736,837755299107913761),(1737,134156727500975),(1738,1117015863359905820),(1739,16376479937),(1740,75264598406562216347639958),(1741,968389380350853254),(1742,8264979100320718872634),(1743,1026923531458674856),(1744,1504261105521393734),(1745,1035945570160394329),(1746,14429692051),(1747,123708816728212),(1748,1117027410178916520),(1749,12322888965331752198158),(1750,8966153565944704819334),(1751,96217066496016),(1753,118209245298823),(1754,968374534997622918),(1756,9187505475537685807239),(1757,6899847980176555196550),(1758,842258351731556380),(1759,950362337122140307),(1760,8744783635362990448843),(1761,968374534997680271),(1762,14429905038),(1763,14429905050),(1764,8929066406522781909138),(1765,806229005225246854),(1766,102814673133707),(1767,1532043),(1768,73146911988722732079726738),(1769,842274847291949210),(1770,136905506562221),(1771,8486321992267675230262),(1772,707145415577878552),(1773,8966104026349072146571),(1774,247615514129579596624601300998),(1775,106115422920879),(1776,120406858768467),(1777,15705268371),(1778,136902151110825),(1779,128655277072556),(1780,1026944424327389329),(1781,129757674610888),(1782,1058466873409249419),(1784,1657391190574424112),(1786,3247018815225808371782),(1787,16712040629),(1788,1896078671618916402),(1789,436899747295928345),(1790,100616790794378),(1791,599232500292505206097327055048),(1792,85771571437601),(1793,9187528014429429596364),(1795,1116994968142667834),(1796,9150242661980829327447),(1797,828762946549137542),(1798,106115154387089),(1799,106115154436265),(1800,1049465171511795922),(1801,1053965465221275735),(1802,1089994262777110615),(1803,828762948495392911),(1804,8929174493463661822102),(1805,1099006967040090284),(1806,968376736503939206),(1807,9187532497135450030186),(1808,1121514518809747640),(1809,842269347921715334),(1810,1657445617741987888),(1811,1657395037858299952),(1812,1855553421462601776),(1813,12952805464),(1814,7121262966551994310710),(1815,1026944424796725402),(1816,1026944424528707788),(1817,564568667813847565138505597096),(1820,73146875099735434166681735),(1821,6641602578040792817697),(1822,129204830519342),(1823,8633733831765856927850),(1824,13208386729564038815782),(1826,136902151053457),(1827,119860794843274),(1828,74055635513298410416554126),(1829,102266997989527),(1830,12349530247),(1831,12282208403),(1832,9187577528183787217046),(1833,133602945056915),(1834,7084252339176946802713),(1835,58337312331422206809743503),(1836,108203325458526339015991366),(1837,11745337483),(1838,936828446616674440),(1839,114358941212808),(1840,828762948495360138),(1841,11745280145),(1842,1117025763930816617),(1843,1117021365884239977),(1844,1116991675178483832),(1845,14698274955),(1846,846818694760842776950768074774),(1848,1630361895557619754),(1849,105562780344367),(1850,56524108186546687029100686),(1851,12550594707),(1852,13651113095330339184727),(1853,8412728729038313152669),(1854,136354877939814),(1855,1040455772025438313),(1856,124806650757288),(1857,8412557571359201657000),(1858,1026919682631073959),(1859,133050571571281),(1860,136902151102633),(1861,15705333935),(1862,13208413755560050876486),(1863,13872528070710125191224),(1864,1099011914909573335),(1865,1094495120471548039),(1866,1090000867967713355),(1867,68915671629080378624761991),(1869,15704989877),(1870,864757655418904640),(1871,136903225057464),(1872,1117025760575889581),(1873,12550791307),(1874,968375087236792467),(1875,1040432681274720431),(1876,11437499272096421175318),(1878,1121521114201645228),(1879,1094495120404078731),(1880,136904298914000),(1882,118209782194321),(1883,98967590600728),(1884,134156727574675),(1885,1053941280395296874),(1886,102816082665619),(1887,1035883995898519639),(1888,136905507012792),(1889,8486484121854260568154),(1890,1008926170479853643),(1891,8633913996085943459883),(1893,67707889381477186628796509),(1894,1008905284121591904),(1895,1008892088102420513),(1896,981863889644150799),(1899,842269349062525062),(1900,2744631),(1901,1121522764005646438),(1902,1035894441594265655),(1904,12550750365),(1905,9150620988537844391975),(1906,14831853656),(1907,1094495120404390089),(1909,8264974609920868843616),(1910,10335936647),(1911,11806492703664571277344),(1912,11437247068317056942099),(1914,16711983320),(1915,1504258906229186574),(1916,8634112112688173015079),(1917,747786514375139103323181146126),(1918,1441187618913452080),(1920,1532061),(1921,8486470663287348846742),(1925,6863017558368784269427),(1926,11745312913),(1927,102816082534545),(1928,100954456558789183211757615),(1929,1089950282312065105),(1930,123314123386405015289085977),(1931,411078048925814595148352666896638757109794),(1932,13208413748962376736815),(1933,73148092724462484783751307),(1934,1914089222441812010),(1935,10537279627),(1936,7895994673756424454230),(1937,8412728726288996737169),(1938,1026944424595398801),(1940,202317119365137),(1941,8265123232005697019962),(1943,963817603619627037),(1944,1067450430144184464),(1945,963872581348958266),(1946,16711688373),(1947,15705358383),(1948,14698029195),(1949,963876435143286870),(1950,797232252337733780),(1951,1040432681274458250),(1952,247607957310063223079140941863),(1953,10884029392041627942946),(1954,12282110087),(1957,16712098012),(1958,896375582583990803753886670893),(1959,117660630130774),(1960,65894353213230434428870807),(1961,11843327642267988451354),(1964,118209782104209),(1967,1094495120403906699),(1969,11142315338119512449041),(1970,1121521666642018461),(1971,950361788171845811),(1972,11806492703664571351087),(1973,16712097901),(1975,1657391190238568465),(1976,1360122824748253222),(1978,601709891971126391396179304648),(1979,503637843795665278203456558679590902759458),(1980,1121529913650503862),(1981,1116971880478531599),(1982,1089950282311655439),(1983,648584872768233488),(1984,15906685155),(1985,1053939631262097546),(1986,134155721203912),(1987,12953510057),(1988,12953510069),(1990,911198830801340127131095220271),(1991,1914086472320417806),(1992,127005942538378),(1993,8264848490437457002592),(1994,73148720008353628869320874),(1995,1117016417008943248),(1996,1117010367815032890),(1997,8929287092249566265450),(1998,1089937637928083513),(1999,8486484144393913065499),(2000,1094495670428688586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544611 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25be1b1831317f9 0x25bc189820b10a5 0x3a24bec3631bca 0x37944b783131392) (w 0x8a436c40e986c6 0x2b5a4b7c6070c0a 0x144462949858052 0x69628981a4930f)) (q (w 0x12de25b84bd0e5d 0x1cb24d2c387081d 0x352c0b380f301da 0x26b62f781609357) (w 0x26c61e482010f51 0x16624e5cf7d047d 0xe7e2d68c7b073e 0x112a147c28f1d49))) (q (q (w 0xf9c302444b81de 0x108c3b887a10912 0x247c25f881c87cf 0x105427f84888847) (w 0x27a669585b093b7 0x20723bfc22b0efd 0x76c11d4a0382f6 0x28967ce891e940f)) (q (w 0x24c600389311591 0x3c5a36cc1e50db1 0x27ac4f84a31940e 0x22c39649f18e42) (w 0x1b742484a8b811a 0x207236ec67f095a 0x2a9678f87fb02f2 0x33246dc81731621)))) (q (q (q (w 0x1fec48784fb06ca 0x2eea557c81d02f2 0x14dc4d588e71c2a 0x2a2c39680f1155e) (w 0x5e43fd8a031192 0x552501caa5103a 0x239c70a8bbb09f6 0x280c07680bd018a)) (q (w 0x5bc40e4a038a6e 0x59a501ca03107a 0x2a960b181211516 0x5e40b787fb107a) (w 0x542501ca03103a 0x2f41b3809d813a 0x34a557c15d1516 0x1694245803b0866))) (q (q (w 0x1af43ab82810b4e 0x19f42a484e9129e 0x247c58884b3054a 0x4c0788db9113e) (w 0x239c47a872d116a 0x26ac3458b1d19a6 0x3641b282e3155e 0x332435286b5154a)) (q (w 0x243c0c18f1f0d92 0x50440e8a03069a 0x148c2a840d3812e 0x1a9650189010307) (w 0x27bc79a8e890dd5 0x2abe1db8f968d6b 0x24c1fa80bf0e59 0x2abc4d58ae90122))))) (q (q (q (q (w 0x34c50189010d6a 0x2fe48786a5125a 0x49c0ae8ad70e59 0xfd40ab81210246) (w 0x280c48089ab15d2 0x1ad648786a5125a 0x1e8430285d9166d 0x247c26b867d0f56)) (q (w 0x98435283b70826 0x34c3fd80bf110e 0x35c6d340bf8d6a 0x13441fa81570242) (w 0x280c4808f3515da 0x2fc48786a5125a 0x34e291854e817f 0x2fe5018901017e))) (q (q (w 0x377420581190229 0xab4246848b071e 0x152429787570ece 0x227c17a80e309d6) (w 0x27c1d188e711ea 0x26f45b18511123e 0x154452f84a309f6 0x235c486890f0aa6)) (q (w 0x2074501890110d2 0xfa208ac0bf107a 0x19c1e585050bbe 0x1a243658377088a) (w 0x1ee41c780b90e92 0x18cc246848b0f6e 0x1d5c2d385a5055a 0x15243d5894f0a5e)))) (q (q (q (w 0x227c17a80e309d6 0x131c48f809f11ce 0x146c2a784a309a2 0x4542098de908be) (w 0x21a446b890d121e 0x5ac3fd8a031202 0x19e40e80bf107a 0x243c33e871f123d)) (q (w 0x1fec0338a031202 0x207405f883d02d6 0x2fe09a8cbe80cf 0x150208ac3f315e5) (w 0x7dc49943e98e42 0x43c396802f04a2 0x3c3c78680c5116a 0x5dc3fd808f1cc6))) (q (q (w 0x94c40e816d107a 0x19c464835306ae 0xbc12f8886805f 0x2c12017c0671192) (w 0x19cc34285d90f56 0x240429185510826 0x20740b6883d1406 0xbe01780671192)) (q (w 0xefc017806f152d 0x20f47928cc30a96 0x20740bb87fb02da 0x280c48080671192) (w 0x48c0a94353921e 0x37a423c802f00de 0x20f479283530aa2 0x20740bb816d0ff6)))))) (q (q (q (q (q (w 0x280c48080671192 0x80432a402f921e 0x1be4d2849880cf 0x1022127c681049d) (w 0x1f2c4f2435393ce 0x11167a287e886af 0x10322efcc931179 0x32452446818f8a)) (q (w 0x1c24210840c8d4b 0x25b420646b58fd2 0x44c07087248f6f 0x12746498503022e) (w 0x1d0450e875308ea 0x21fa089c4390e7e 0x231208bcd4f13da 0x17ac46347258bd6))) (q (q (w 0x21fe0e4839e8f97 0x1bba4b6c1af1a05 0x10e424e49a58872 0x279e1f683d89357) (w 0x357a501c23f02c1 0x2d415683910366 0x2d84025856d0442 0x185c2c189290b0a)) (q (w 0x127473885bd0c22 0x28743ca87af15a2 0xf242ac873f0e82 0x1a0c34288be816b) (w 0x88634288c88367 0x6ca494cd8717f9 0xcaa54bca2309a6 0x230c1c24aaf84f2)))) (q (q (q (w 0x17cc2de4ab78d0a 0x1a1445145f38b06 0x2b5e34288bc9573 0x88256ec6851015) (w 0x3d3c56b85fb0872 0x202c071888c95ff 0x217e203885e9603 0x13442668e8b0bf5)) (q (w 0x136c2da81b31446 0x37d43428d78960b 0x288c2668f4f0946 0x231258bc3c90366) (w 0x2c5c34285f91816 0x88421c84a30bde 0x288c2668f4f160a 0x1a1446245f98366))) (q (q (w 0x2c5e6f48550960b 0x2874089811f0939 0x37d4360873f0712 0x80c210868f081a) (w 0x2c1c38487e90402 0x128c460884d1172 0x5841e485b507ba 0x38406e84390bf2)) (q (w 0x2b742668f4f162e 0x2a5c55b83810a3e 0x1a140d98a2309a2 0x1a1458b86b48227) (w 0x134455b851f0702 0x269c2fc8161152e 0x128c089848b0eaa 0x288c2668f4f0872))))) (q (q (q (q (w 0x2ada089c3c90366 0x288c54b84d10882 0x44c110811f8366 0x147c26689628227) (w 0x2a5c51184d1156e 0x47c0898ad70366 0x47e2f681608227 0x45c101c5eb1609)) (q (w 0x5843f487090842 0x3d3c25185ed162e 0x310c45e82210702 0x133428f85e31676) (w 0x2a5c51184d1156e 0x1a140d98113118e 0x45e0d98b130227 0x103c4638709023d))) (q (q (w 0x1c2411e44419b42 0x2bcc0b087e303ee 0x15642f945f98bda 0x2b442fc88c70792) (w 0x1cfc3a089eb0f2a 0x198433584410e8e 0x1fa41c383b30842 0x35741108c05160a)) (q (w 0x26f428d80a518aa 0x22f446181b30226 0x44c2a78a23022e 0x15645ab45f38366) (w 0x1102347c4390f3e 0x1fa421085f90dda 0x1a3c37b80b48bf3 0x35e42fc88c70f3e)))) (q (q (q (w 0x10845118113160a 0x3d3c11084390fd2 0x2d608b88bd0be6 0x231c23d87091359) (w 0x1fa421084fb0bd6 0x19cc08b88bd0872 0x17cc7a780b50442 0x6842f585e8816b)) (q (w 0x2ae46bb83328bf3 0x16644d881cf059e 0x1f8c463855f0e12 0x35cc2f785e502c2) (w 0x198432185f9062e 0x10bc2d583af1d3e 0x45c45e8a230a9a 0x6cc5d987e90842))) (q (q (w 0x19ac63f45f98226 0x288c08985f9137a 0x180a2fcc8c30366 0x1f8c38986110afa) (w 0x27ac3d787a102c2 0x1d1c39f8a190bda 0x18ac3478441118e 0x176421c87e90842)) (q (w 0x1e843f186028afb 0x11044638a190bda 0xee42a684fb17ee 0x2adc2be86610b36) (w 0x17e43998b051af2 0x10e405a85d91766 0x6cc51181130442 0x17cc7a78117117a))))))) (q (q (q (q (q (q (w 0x1e1a05ac7e90842 0x35e42fd84410aae 0x45c45e8733160a 0x28842cd87e90842) (w 0x2dca220ca230226 0x16ac4de8bf51766 0x2d451086370882 0x230c0d98a230226)) (q (w 0x357442040b58be6 0x6cc46180b50afb 0x1f1423a40b58226 0x17ce1c684390812) (w 0x10240dc8c9b0e8d 0x36444682e302c2 0x1bc471085ed070e 0x17cc7a78c051592))) (q (q (w 0x22f4511860908ba 0x44c2be87e90842 0x230c4de84fb0786 0x1444081b30a36) (w 0x279c02f805b0016 0x17ce2bc80b5022e 0x17cc11080a50881 0x230c2be81170af2)) (q (w 0x220410181130366 0x123a101c0b5022e 0x1d043a9816901b2 0x3d3c6bc8aff06a6) (w 0x17c02d83c318a6 0xf5c1ec85eb0aca 0x2adc1dc8a21022e 0x15f465180b507d6)))) (q (q (q (w 0x6cc101854d1186 0x1ea205aca230226 0x1a1405a4113810a 0x45e1718e20816b) (w 0x37420d9ce110cc1 0x115a030c00b00c2 0x11434442039bfe 0x185461284528443)) (q (w 0x5a21a9c279021e 0x1c04a89e50196 0x30ea1ebc0eb0016 0x4d409643d98f56) (w 0x22c4489888a8883 0x10e422944579df6 0x17e621c848e8be7 0x22fc455885d1065))) (q (q (w 0xfa41ad4603816a 0x1c0788c6687d3 0x1a3e0bb812e8c23 0x1ad630987b10a85) (w 0x1b063218d870cc9 0x1bb630387ab0f41 0x181237bc25f1835 0x28ec327471384ce)) (q (w 0x1632327c58f07b2 0x1d5c247474184ce 0x1e1e12f83d88eab 0x151a298c5310819) (w 0x2d43e647a99a3e 0x21064d3858e8f8b 0x1e7616f879d0cd1 0x203a440c1311e41))))) (q (q (q (q (w 0x234051496382d6 0x4c41e083bf1342 0xccc6e7892d137a 0x2384337857d0ce2) (w 0x42c1b282bb056a 0x334c092809c8783 0xd9415c83670782 0x349c417409d8216)) (q (w 0x203c04e88dd02de 0xd9a04ec10b06ca 0x332404e885304ea 0x27479788ba813b) (w 0x23473b89a08217 0x846698b151ab2 0xf06085882f013a 0xf024f2ca950b1d))) (q (q (w 0x20bc04e8021024a 0x3bb4669409d8216 0x19f404f410b824a 0x1ec1e0cc4911d2) (w 0x20bc0bb88bb0216 0x2743f6880f02d6 0x31046ea8bfc8217 0x19f4474831310a6)) (q (w 0x288e0f5807b11c2 0x31040b58ee1105d 0x1fb44708313101e 0x7ac1e0807b013a) (w 0x2c4254ac36706ca 0x3e254aca950782 0x20bc094816301aa 0x2743f68a9512c6)))) (q (q (q (w 0x78c1e0807b0216 0x29a04ec09d0fda 0x29b41af40d59bd2 0x3dac318835e8217) (w 0x1984332859b05c6 0x18dc28f8aed013a 0x163a094c8e11e96 0x17bc10b41e38f2e)) (q (w 0x69c199833100ba 0x1ec66f85610526 0x97c53683d88783 0x2d445d89ad013a) (w 0xc5476046319122 0x365a318c5ad0c62 0xef24b1c5eb0c6e 0x3d2c09483170c6e))) (q (q (w 0x258c05a88bb04be 0x17bc1e0863110f2 0x22140f58da88253 0xf06094836706ca) (w 0x22ec2f7850d10f1 0x23a4448809d0782 0x1222094c5eb0252 0xd9405a43c19e2a)) (q (w 0x258e09c89c28c63 0x270e2a884131c49 0x23a44de8e9f14bd 0x22ec12f850d1386) (w 0x18c42c78a3b06ca 0x21e44708891013a 0x97c3ba880e9387 0x22ea536c89110f2)))))) (q (q (q (q (q (w 0x270c46e8a6d06ca 0x29b606782a09387 0x1e1a54ac4270911 0x2ade1718a978d0a) (w 0x2ae604e88791386 0xaec63085cd0c45 0x2c4415a84c31b0e 0xffc3024ad780f6)) (q (w 0x102c4f58a3b047a 0x15242a087670b1e 0x43c09c84fb11b6 0xaec52b85d90ce2) (w 0xd9c0f58c410986 0x19f456b892903ee 0x29544e188e111d2 0x21e455c88bb00f6))) (q (q (w 0x8c45c7892895af 0x214c1b38add8456 0x22ec56b83150626 0x214e4e1807b1572) (w 0x398a4e1c41d0681 0x150c4d482cb01b2 0x1c641af82670fda 0x2d445d8307013a)) (q (w 0x2d43d5889110a6 0x59c44081629573 0x1ec16580d9141a 0x150c4d488531122) (w 0xd92440cab917f6 0x19f4474897d1446 0x1824440807b10a6 0x377c52d48819572)))) (q (q (q (w 0x25f61b2836713de 0x2d442268b310709 0x310415d8622889b 0xd941b3833103d6) (w 0x239c09485631e76 0x1ec42988e11102 0x4a642985ed1572 0x2206429897d00f5)) (q (w 0xd021e0c3c11bf5 0xf042838425097a 0x99413183450d32 0x203c176877506b6) (w 0x274466885111be 0x220445d80b51122 0x57a1e0c7710e32 0x13a406c8125011e))) (q (q (w 0x99413181c10552 0x203c176877506b6 0x214446f83c1105e 0x214c18e8891013a) (w 0x220445d80b500f6 0x389c54a407b8e32 0x1ec3f68267084e 0x220445d80b5013a)) (q (w 0x42a03dc7a10ee2 0x22ec448809d04ce 0x42e44080b50e32 0x3520afc881060d) (w 0x31407c80251b06 0x23c731816504a2 0x4a40d7885311c2 0x1fb40af83d904a6))))) (q (q (q (q (w 0x27403d88dd0216 0x16d444088bb016a 0x1ee44080b50f56 0x214c03d85ed11c9) (w 0x35617a852e80f7 0x1162085c3c913c9 0x4a623884ef019a 0x254a0afc0851225)) (q (w 0xf2424e4307945a 0x224c44e83c18872 0x1294255872e884b 0x141e5b1867288e3) (w 0x228433e8a911135 0x2206420879e90a7 0x105e20d84170e5d 0xd9c1b281eb1881))) (q (q (w 0x46419f89328837 0x5c419f87c49123 0x25742a44171869a 0x24c68b47c5871a) (w 0x25f65b2830e91c3 0x27962ae81bb0b11 0x323a511c4cb15f5 0x78c2e14a2d9d36)) (q (w 0x22dc17788a283c7 0x2a46534890294b7 0x150255cc2150669 0x2bee0dc8ad7973e) (w 0x151a57fc31906c5 0xa0c32a4b05816a 0x76c0ee810c960f 0x16f446a41c38386)))) (q (q (q (w 0x20720edc36f06e6 0x38c40e41dd85da 0x7741ec4b13913e 0x2a4029807c963f) (w 0x1edc3024b3f814e 0x4ec5298a488f6f 0xaec375413b8016 0x294e1b3836503d6)) (q (w 0xcd41b28a570835 0x37a45434a57824a 0x8546b54a878a36 0x139e20e84e69693) (w 0x28a350c59d0d41 0x156435a403d807a 0x28ce51988fc8d6b 0x1d4c26c8de10915))) (q (q (w 0xe342fc4b538a86 0x177e2ef88ba8bf3 0x244de8d4917e9 0x2d5e2d985ad0b56) (w 0x4525b0c51f1a91 0x3c43e4411587d6 0x23d403488f296d3 0x2dae05a854880d3)) (q (w 0xd243ec495d92ba 0x2da409a82d1051a 0x4d471185f08693 0x2da4002834910fe) (w 0xd2607a82970abe 0x17c41cfc39f0881 0x2da42af80f5000a 0x4d436a829705aa)))))))) (q (q (q (q (q (q (q (w 0x1354333487f96d2 0xdf42bb83830ae6 0xdf607a82d110fe 0x1fdc64989e11e51) (w 0x1356462891711e2 0x1a630a843900d1 0x1e742d986d50be1 0x291c6444573826a)) (q (w 0x3ca425187a10cca 0x245c3fb8a2709aa 0x7bc22044d5918a 0x2da416a821104a2) (w 0x27422bbc2d11472 0x3d41be85730cb2 0xa5c16882d516d2 0x199425187c486fb))) (q (q (w 0x166c26a80b506fa 0xd2416a80f50ae6 0x2da409a8b151472 0x9e414b80d905a2) (w 0x2324387888686fb 0xe7c1be44d5805e 0x3d451c855f000a 0xa5c16882d516d2)) (q (w 0x2142bb887886fb 0x1e8450c840d00fe 0x1fb41e48f290842 0xdf447288bb11b6) (w 0x28e41a485730b36 0xb541688297162a 0x2d245b4813501ea 0x34ec0b242d596d2)))) (q (q (q (w 0xa5c07a813505aa 0x8d214acb69052a 0x454216420d841a 0xd262688a7485ab) (w 0x21f21bec41d1aad 0x19fc0e9439f94c6 0x15ce210840e83a7 0x12321d5c3ab0db1)) (q (w 0x1856257857781c6 0x221232ccaed0cd1 0x19f473446678c6e 0x38347c48cc90f3b) (w 0x274614a82de90ff 0x6424f0c02b185d 0x257a51cc9811cee 0x2e1c4c585670b2a))) (q (q (w 0xa5c0038e7705c2 0x291e0b683d88b2b 0x22ec464855b1179 0x2322531c8c7118a) (w 0x2d446388c50d6a 0x29d60d38bfc8d6b 0x3e125b4c4ad1299 0xb625bfc37b0c82)) (q (w 0x3c40b442d993a2 0xb624e8c1390126 0x2b325c6c1c70622 0x153c64f847716da) (w 0x2b3673b816888ef 0x1d2a5c8c16f1035 0x4d46de4b939e72 0x21fe43f80b4972b))))) (q (q (q (q (w 0x3bba521c0071485 0x1a0c54a4b978d0a 0x28e63988a38952b 0x270a5bfc38316fd) (w 0x19fc09549c38d06 0xe061c08af88cff 0xf9a500c0051401 0x27246f543e78d06)) (q (w 0x27561bd89d495f3 0x18254fc007153d 0x19f43ae406180be 0x10f61b8843c8ebb) (w 0x1bda2fec6870bf9 0x5d415346f78d0a 0xd3405a835c854f 0x16642498ba69737))) (q (q (w 0x16b40e4831105be 0x16b6323867e8927 0x167a33fc67d1045 0xe0c4ea459f816a) (w 0x1b3618586cc8707 0x255a411c13d1e35 0x3bc49849578d06 0x27562a58b6c9263)) (q (w 0x122a153c687054d 0x4a43124b6d81b2 0x6525cfc3330ce2 0x33c42508133073a) (w 0x13da5d1c44f1ebe 0x141e28885071b82 0x27a5d3c1191065 0x2ee62888bb3943e)))) (q (q (q (w 0x1e725dec67d0ff9 0x27c4df8f891f0e 0x140c3944bb99772 0x14c44b24bc18a0a) (w 0x25964c488f28a63 0x58470789ef0f39 0x21fc5de80851f12 0x1a042054bcb813e)) (q (w 0x28743f08ace8d03 0x26c44c484130dce 0x2f9e4e48d9e8fc3 0x27a5fbc05308f9) (w 0x26047504bf98f3a 0x3e240d4841b06ce 0x2ffc7c38bf897ff 0x3bdc4784bf99f12))) (q (q (w 0x1b3a5ffc8db0fde 0x151c21c84fb143a 0x302e33e883e9813 0xd940f589bf0f39) (w 0x3e245d9852306ce 0x19f445b4c1b813e 0x114c0dd8b64983f 0x1cfc4f58a1d047e)) (q (w 0x24444748d4f0e8e 0xf141d1867d10da 0x2943408f970796 0x35bc73e867309f6) (w 0x94c4d889dd0bd6 0x27bc1b381611e62 0x302c08c8f870f3a 0x1e9c7c48c1b183e)))))) (q (q (q (q (q (w 0x2fe404f887f1652 0x27e5d98bb91796 0x27a0ddc1af05b1 0x1644334409f9892) (w 0x1fc44918d2e8b23 0x1d1e4208ef68e7f 0x289a3d3cf8f0b1d 0x21fe3d487af00d2)) (q (w 0x289e4048301116d 0x193a221c4610885 0x24dc653446184ce 0x222a5d9ca1f1206) (w 0x139c4054a5b94b6 0x2ee645f88c51196 0x2f2e2068c951aad 0xc3a273c2f509cd))) (q (q (w 0x350427c4bf9871a 0xbec1814c1b89ee 0x26ca17dc4b90982 0x1cd2181c1370266) (w 0x38c40c44b982f2 0x8404f807a8983 0x122c260889a8043 0x10c424544c197f2)) (q (w 0x3096210892e9843 0x33e406281950c51 0x2e641ea849b09ea 0x1c6a616cfa1089e) (w 0x1c6e20483e106de 0x32e06680cb133d 0x2602617cb270f99 0x298261ac731042e)))) (q (q (q (w 0x30e617980e701ca 0x2b2a4afc4a712bd 0x2b2e29180d31662 0x2f5c7188ae91e45) (w 0x214e65a88529877 0x24ba61ec2e3013e 0x19da497c08504c2 0x3a5434044f189e2)) (q (w 0x148c47884fb1f3e 0x144447889b1122a 0x29d404288b109e2 0x8ac1b28883171e) (w 0x94c04f89ef0462 0x241c52f841306ce 0x16c61dc85b08cef 0x231c44e8a8d1239))) (q (q (w 0x231474788ca9107 0x2d43d587c107b2 0x231464b88ca920f 0x6a47014a8d816a) (w 0x310649f851f0a36 0x68462085b10aa5 0x46419a88b28b63 0x30144734c41821e)) (q (w 0xf0c1e48f9a9893 0x2d413989ca9897 0x272e12981b90e6e 0x151c0b082690169) (w 0x1da450e89eb1396 0x8ac1188c4b0816 0x27c58247698232 0x1da4205889f143a))))) (q (q (q (q (w 0x13ec11581191896 0x148c41e851111ea 0x8c45c78917127e 0x272e15f8bfc8ed3) (w 0x2d44648a471039 0x29d2582c66905c6 0x1da445a8b05013e 0x2e3c41e822b04a6)) (q (w 0x24fc2d885230462 0xe6c220819c8ed3 0x339419882cf0b66 0x6840d389cb113e) (w 0x8c45c7822b0352 0x221c04286809397 0x9cc13487fb1d0e 0x102c50e8547016a))) (q (q (w 0x312c4e588b50232 0x20f44de87690cd2 0x13ec11581a911ea 0x16c449f85110a46) (w 0x1e8a340c231171e 0x108404287698bd6 0x269c3d88d0f0fca 0x10e436787650ec6)) (q (w 0x17ac4b249cb82c2 0x38c16486fd138a 0x224c76888110506 0x343a37ec1611396) (w 0x209c071828314a2 0x3bda4b2c7ff1062 0x343c44d87e5010a 0x1d943b189a70f62)))) (q (q (q (w 0x1fba3b1c4390d9e 0x23c44498ed1184a 0x18ac4b286fd0ec6 0x94c17181610cc2) (w 0x24fc288852309f6 0x9a4139809f0b62 0xf6237ec68106ca 0x20ac3ff857d1756)) (q (w 0x24fc29181a904a6 0x16c433482e3016a 0x204452388bc8ec7 0x19a417187631812) (w 0x16c412986fd016a 0x1bf649f85110d02 0x16241a281df037d 0x28ec4ad83611e52))) (q (q (w 0x15643da87b30e42 0x17bc4788069071a 0x4bc579887b11e6 0x15f400987ef13ce) (w 0xcc413c84411412 0x204445e833502da 0x94c42a88ed1152 0x8ac10d81a90342)) (q (w 0x24fc337862b0a22 0x2d415f8231171e 0x16c433482e3013e 0xf245798c4080d3) (w 0x287422984750786 0x2d45c781bf8a8e 0x8ac0348439013e 0x1a6118893f09f6))))))) (q (q (q (q (q (q (w 0xcd4198843906a5 0x8ac03488291062 0x18ac288852309f6 0x1a6118893f0cde) (w 0x29d20efca751051 0xd4e1188b8f0456 0x77c21c84fb037d 0x24fc2918231171e)) (q (w 0x22ca0dfc0690456 0x24bc23d86770bd6 0x10e42a98413010a 0x1f9c0b080b51116) (w 0x6fc05a827304d2 0x1a449f835309f6 0x6fc53a88a8837f 0x8ac34086fd00d2))) (q (q (w 0x24fc2888231171e 0x2d404e83d880d3 0xb8c03d809f1176 0x16c412980690cd2) (w 0x301459a89bc80d3 0x8c40d48b8f00d2 0x1a649f85110a36 0x6fe3f484211519)) (q (w 0x24fc28d80690f21 0x144405281a70462 0x269c20841df927e 0xf2420643538b1e) (w 0x16261c68e8c86c3 0x26f22d8c8c31379 0x2c4233bc523106e 0x27c0d3836700d2)))) (q (q (q (w 0x9d401f8b3e8d03 0x1bf62d589bc807f 0x23223b1c6371695 0x218c18347659f3a) (w 0x8044994307816a 0x1ebc3d28d0e8f23 0x1ece04f8b108f4b 0x22f23dac67f1189)) (q (w 0x1eca431c81105da 0x162439549658576 0x291e3b1861a9397 0xf242c787970b79) (w 0x294605a88bd118e 0x2732389c4210e25 0x18124e6cb610352 0x2a8c2a74a8d84be))) (q (q (w 0x273633881a7139a 0x2d842f2820f1f29 0x832551c9cd0a22 0x6a402a8aed00d2) (w 0x197416c420d96c2 0x1e411a8069048a 0xcd414a820d1cc6 0x19bc2f8820b0662)) (q (w 0x148c5b081a71ae2 0x1eda122caa3139a 0x10843a588570792 0x35d46d7809304ce) (w 0x17c47288e7500fe 0xcc404f80b5052a 0x27c5274b0599ca 0x339458285f11cc2))))) (q (q (q (q (w 0x236c2c488f0960b 0x2c1259ac8f711e6 0x19ac118822d0882 0x6a40d082450bb2) (w 0x91655189cd0a22 0x1ea2582cae918a9 0x13ec21c89a51846 0x2734315809f016a)) (q (w 0x22ec3c38878967f 0x19a41718b3f013a 0x69c3228aed0b56 0x9142f7851b16c2) (w 0x6a44de809f016a 0x2d5c5274645939a 0x3cfc0c982cf0736 0x265c1988ce50882))) (q (q (w 0x9140d081a70c8a 0x27340d489bd013e 0x28c44bc8ace8c8b 0x163c1ec8767138a) (w 0x135412f8b6b068a 0x232441e88871236 0x1914017890d10d2 0x148c27d82bf0436)) (q (w 0x2a8c12285ef0af2 0x86e04f80b5139a 0x73c1cd8b571ae1 0x4b45258339045a) (w 0x9140d081a7066a 0x4b64e681a9137a 0x35c47688aed0af9 0x69c0fb822d047a)))) (q (q (q (w 0x2d5a1a2cb610352 0x19a40c982cf0736 0x35c457685ab041a 0x26f41228b61034e) (w 0x4b609689cd0352 0x18143f784130045 0x176411882330e26 0xd141988ce5025a)) (q (w 0x97c2c78a3b138a 0x14dc10d899b10f6 0x9142f785110342 0x8e04f80b5139a) (w 0x9140118b051379 0x27342888b610352 0x6445c7871c8047 0x26043988595045a))) (q (q (w 0x20aa011c09f0046 0xbd41808827013e 0x8364ab8902825b 0x10e464987510d9d) (w 0x8c60b6881e8437 0x87c05682ab17b1 0x53c0a6835b06ba 0x2920a6c6c50e42)) (q (w 0x1c6d6414f95a6 0x91607187c4843f 0x300a096c12d0ffd 0x3bc2155c1ff010e) (w 0xf942de42cf81ca 0x14945f8434587be 0xe6e5c5866486bb 0x1ffc40981751015)))))) (q (q (q (q (q (w 0x13560b6883287bf 0x165645985591161 0x1cd2322cdd71139 0x8044bb46c5895a) (w 0x1c7666185508d9f 0x1cc64618afd19e1 0x17ac05a8d7906a5 0x115427c83c30e62)) (q (w 0x23404589b30606 0x2d43a3435380fe 0x1fc39287519176 0x1cc21a9c3530fd2) (w 0x113c61483031bb6 0x39cc489435386a6 0x17ac46280b500fe 0x1c96046809302c2))) (q (q (w 0xb8c3da8f4b1195 0x128c392888d1a7e 0xa400280a5093e 0xd4c015802d0bd6) (w 0x1fc04687e90ea2 0xb2a1a9c5eb118a 0x1e0c665894f090a 0x163c4ad85850aba)) (q (w 0x253a392c5410e02 0x7446f2473190be 0x18dc5cf8cd70fb2 0x27fc57683bc83a3) (w 0x5b440c47518c6e 0x12e620f84b88f6b 0x21e60938eed0d15 0x19fa43dcf451365)))) (q (q (q (w 0x39e446f49798602 0x15bc2b488ed121a 0x21fe43f854691bf 0x23b63fb855b0ff1) (w 0x204a4c0cb2707b1 0x1d5c24549cd86ea 0x7c60f88f3e9497 0x5c2551c0071c71)) (q (w 0x13943f44b0584ce 0x3345c344e5917e 0x2cfe14b8b4f08e6 0x1eb25a5cf390e71) (w 0x20fa327c25f0c9e 0x3c439c412d825a 0x3b439d47ad81d6 0x4e46854b4f81e6))) (q (q (w 0x2d5e6788ba30266 0x2e2e227833519f5 0xd825cfc12316f9 0x231a5d1c421010a) (w 0x425d5c7f904ce 0x3b40798a5d02f2 0x1dc450c840897b3 0x1de03b815a97e3)) (q (w 0x3cc07681370329 0x15c42278b5715c2 0x15c675f88fc82b7 0x59436a80931095) (w 0x59c04f80f896af 0xdc0414c09963a 0x204c4a88902806f 0x30fc2064083912a))))) (q (q (q (q (w 0x28ec21087130b72 0x1ff24a8c58f134e 0x1a144a88c239e1a 0x39a46f3836492a3) (w 0x14c2612c26904da 0x10846f182c91db2 0x1cec06c8b4f05c6 0x58c1b4807f0126)) (q (w 0x30942f781650daa 0x29e445b8323021e 0x43c611809f1142 0x254448e432394f2) (w 0xc8c4658a79021e 0x3cc09a872c8647 0x1cb24a8c16702ca 0x4e409a8a79930a))) (q (q (w 0x308e4ec895102c6 0x5740148dcd0e59 0x308e4ec89511846 0x26f45438a8b0079) (w 0x1cb44878671196e 0x1f415d82130262 0x308c3bf831313c6 0xd9c11581351e02)) (q (w 0xf604f83651252 0x2b2c28e80751c35 0x148c2a88bd71bd2 0x3c7c6d2872c80fb) (w 0xad41b2451d9586 0x2d523bfc09f0542 0xa3bfc77f0262 0x95c379823d03f6)))) (q (q (q (w 0x2b400a86930516 0x169c084810d0596 0x27ac35f8701055a 0x150427580d5129e) (w 0x21a461188e70966 0x221c18e890d11ae 0x27c44f891f05ea 0x2a2c4a84003903a)) (q (w 0x2c0c52c41fb93b2 0x14b42188a8111ea 0x27c44f81fb11ce 0x13ec2a18753103a) (w 0xe45f741fb87f2 0x26c48986070e52 0x109c25e846907ce 0x1fea01cc36b04c2))) (q (q (w 0x28ec1fc803903f6 0x163c3d586b11346 0x243446b85410a92 0x191c40e809f113e) (w 0x32a4487857c8073 0xcc20fdc90f0852 0x15044f5823d03ee 0x221c3fd82610efe)) (q (w 0xc01c890103f6 0x239a001c8870efe 0x227c00180e31846 0x106a001c81d013e) (w 0x7ee19880399e6a 0x243c001867d123e 0x20f2001c02f0efe 0x23d2145c16f1606))))))))) (q (q (q (q (q (q (q (q (w 0x20f21b5c50116be 0xa2c1fc836b19a6 0xa2e03f881d0d06 0xcc401e8f8306cd) (w 0x24040b281350efe 0xc03f877f0516 0xf615c81508007 0x19620a8ca530ce1)) (q (w 0x1a0437583150b5e 0x190c28f89bd15da 0xa2e487866f0ce6 0xd9418a83130dd5) (w 0x26c2145c28b0bca 0x33247be8e8704a6 0xc5418986eb06ce 0x247c145891b06ca))) (q (q (w 0x221c34189010cfa 0xa2e47a8003116a 0x13a215cc09f1625 0x8f411f8f4117f6) (w 0xdae52a854113d6 0x239c090812314f1 0x36415c816302ce 0x227c48688d706d6)) (q (w 0xa2c45a8f7d013e 0x2f8a15cc8870006 0xae47be836b01b2 0x27c44f890d11ae) (w 0x221c001828b116a 0x6c41528a608573 0x1bac0ff81f9036e 0x9d4139823d047e)))) (q (q (q (w 0x243446b886904a6 0x2ac1b3809f113e 0x59c02b813f00fe 0x15044f580d902c6) (w 0x2d8c33842a5916a 0x9cc52980f90afa 0x2c740b38be106ce 0xa941b5807f02ca)) (q (w 0x227c487890d11ae 0x2a92152c8b5013e 0x1a34351441b81b2 0x16942d3843b0076) (w 0x239c4a7848b021a 0x128c48f881d05c6 0x3cd41b2802f0a3a 0x21c13a86eb1e4a))) (q (q (w 0x21a41b583670112 0x227c487890d11ae 0x1d5c35e8097013e 0xa942a4841b1992) (w 0x221c15c88f5116a 0x110a152c28b0006 0x1f4c29584d90832 0x276c3b3890d0a02)) (q (w 0x54215cc5491346 0xd8427d891b18ca 0x14747898f7d12aa 0x54601785490e8a) (w 0xae41ff80b306d5 0x140439b87d30a56 0x235c0178151107a 0x1d9c04f889f121a))))) (q (q (q (q (w 0x12420a8c8e70a92 0x21c2008b6509fe 0x14b41c4838f06d6 0x207470a80e30c2a) (w 0x227c48688d710d2 0x15244d18757013e 0xa2c152890102a2 0x221c00188b511ea)) (q (w 0x1bac1898ca08007 0x12fc48f8a85137e 0x1cd427d84a3103a 0x546341802f12aa) (w 0x11dc5a3428b883a 0x38ba152c90f0a22 0xa9448042b9824e 0x221a001c0030516))) (q (q (w 0xfe2145c0b50f0e 0x232440e817b016a 0xff437a42a58006 0x221c2c78a3b1192) (w 0xa961528003016a 0x87445a81bb0475 0xc4648887067a 0x13f420c872e8377)) (q (w 0x276c25b84d90e6a 0x1f32200c5491346 0x232444382550376 0xc05a858f138a) (w 0x96417e83d88377 0x232405a812e84b3 0x70a20dc8870006 0x1b4c08288e71a9e)))) (q (q (q (w 0x26c11f80d901ea 0x27144f88691006e 0x6ec35786bd0e8a 0x247c2a4858f0a82) (w 0xbf418082f7113e 0x3df420d82e305da 0x97405a890d10d2 0x20743fd8177110e)) (q (w 0xde74380031192 0xc464802f0515 0x4d4515870e8137 0x271c545872d02ca) (w 0x227c48f8d471e8a 0x26c17182ed0602 0xbc443890f006e 0x232440e82a51202))) (q (q (w 0x12b424640038006 0x1eac7144037871a 0x99c213868312aa 0x4162f680028137) (w 0x1baa0ddc3e512e9 0xc74486e913de 0x343400141c3820a 0x3146dd428b826a)) (q (w 0x592152c28b0e5a 0xc152824d018a 0x2212145c28b0e5a 0xa964f7836714a6) (w 0xa20dc003016a 0x258448b42a5854a 0x88c34985ef0172 0xb241f481d90552)))))) (q (q (q (q (q (w 0x21a417683d90596 0x1d5c06c8003121a 0x109e2a087010a92 0x106c21382a51191) (w 0x3cc40e889f11ce 0xc418e8003006a 0xbc082828b004a 0x1cb406286a4806b)) (q (w 0xa9617a82ca8517 0x15da213c5ef0005 0xb0c4ac443b8966 0x110e171827901b2) (w 0x227c75386cd1449 0xf6413c82e303ba 0x94c00186eb0caa 0x23220eec8c9016a))) (q (q (w 0x148c49f409b8136 0x2664515809b1202 0x232405a8253063a 0x774001826b0ff6) (w 0x19cc3bc818283bb 0x28ac04d89010a46 0x9bc3fd81051332 0xc05a88c903ba)) (q (w 0x294a04dc253063a 0x318404d800304d2 0xc13682690dd6 0x2d204dc1050136) (w 0x271c48041dd86ce 0x23c34588f50802 0xf641338c2b0ff6 0x243446b886905da)))) (q (q (q (w 0xc745158003121e 0x7740e188c9103a 0x9941ec41c38136 0x243405884430512) (w 0x227c04f88c9016a 0x239c258803a8887 0x2b47ac8109020e 0xa2435380ab0002)) (q (w 0x99c13287fb0332 0xaa44868869069e 0x644f809f1192 0x3d405c896111cd) (w 0xb8c17e82db0512 0x2074221800107b2 0x150c19e86bb0ea6 0x227c04f80b51192))) (q (q (w 0x9e448682a90386 0x7744994001922e 0x1952000c09b0002 0x604d800103ba) (w 0x29d201dc90f00f9 0x398a04dc20b0046 0x1fec01d8a2b006a 0xc08283d904ce)) (q (w 0x1374204403b8d0a 0x2e60ba87d2815b 0x17bc3998d551809 0x239c48f84db0006) (w 0x246c40e8e15097e 0x163c4d38537020a 0xbc34187350946 0xcc0fb8250820f))))) (q (q (q (q (w 0x4dc45a872d0002 0x43c01780031822 0xf0c03f8cd109ee 0x269c1c38927081e) (w 0x1a0c4aa84fb0b1e 0x608388f5005e 0x19ec4a0857b16e9 0xa0405d40338bb6)) (q (w 0x10c344811101a2 0x3d4079889f0516 0xe4419089fd0a16 0x243446b8869074a) (w 0x36447388f508d2 0xa2a01ac035116a 0xf0c27b80f3026e 0x125c2188035124e))) (q (q (w 0x15044738001093e 0x191c27d87350946 0x23d42f789170066 0x255448d8003020e) (w 0x163c4d38797005e 0x634187ab0f42 0x423f8c711785 0xc2f789170e66)) (q (w 0x1cd4251858f134e 0x1a0c017895509f6 0x1cd2000c10711ea 0xce01786830846) (w 0x181a000c1050002 0xb8c12986690b36 0xcc0a888c907b2 0x1cd4251800104a6)))) (q (q (q (w 0x1a0c3d587a1005e 0x16bc3754001883a 0x16b2019c6691942 0xc6201ac1cb039a) (w 0x2d458f4043813e 0x2be205dc02f069a 0x91447340d18ef2 0x3460688366820f)) (q (w 0x134448f8e650e61 0x2d421380011202 0x99c05d41118946 0x153c0888de90ff6) (w 0x4480890f137a 0x2ee06888c9057e 0x4480890f1379 0x2ec00089010aa2))) (q (q (w 0x23d43cf8c488177 0x2ccc068c427122e 0x15243a2837b1236 0x2ec1d783b70826) (w 0x41a088c0011202 0x245c2a98e310946 0x24041bc881d084e 0x2ec088890f0002)) (q (w 0x207205dc1050836 0x243c576891f12f2 0x109c48b80011202 0x2ec44f809f1192) (w 0x53419341058946 0x22d451581191122 0x1a7c464802f121a 0x227c04f80b50a82))))))) (q (q (q (q (q (q (w 0x2be2083c83d0176 0x181417185d91d3e 0x104c464802f07b2 0x27c05a87ab0f42) (w 0x1cca088c0bb113e 0x99c3fd8de909a2 0x4480890f0222 0x227c04f88c9084e)) (q (w 0xec1f441118176 0x247c40e83010077 0x2404464802f0222 0x227c04f80b50002) (w 0xbc01d41118176 0x232405a80011202 0xbe05d889f013e 0x2ec44f809f0ec9))) (q (q (w 0x23d41e18c9c8077 0x239c1c6879f0812 0x109c48b890f099a 0x240400185ed1236) (w 0xecc068414d8002 0x153433489bd0a22 0xd242f6891b029a 0xbc171803b123e)) (q (w 0x44808003121e 0x2d42a487450222 0xe05d889f013e 0xb8c01d8033123d) (w 0x23d40838023005e 0x13ec4de85230a22 0x4480890f0a9a 0xbe05d889f0222)))) (q (q (q (w 0x4141bf851f162d 0x4480890f1d0e 0x371a000c02f0006 0x21d2001c09f1aee) (w 0x2572017c09f0bde 0x2fdc0b240338966 0x6842498c8e8077 0x157c46184410346)) (q (w 0x46441540bb813e 0x1c24739898881a3 0x22f408c8306820b 0x41478f882b1e72) (w 0x15044f580bb1146 0x231c01780b51176 0x17dc3eb40bb813e 0x41e2c7895b1c82))) (q (q (w 0x131c26588171831 0x1edc1e488108223 0x984210808513e6 0xfbc34e87db0ede) (w 0x19cc5b08b510bb2 0x205c04f89bd0c3a 0x207c33e88051036 0x21455a87b6829b)) (q (w 0x1f6a0a8c25f0842 0x205c1e48151162e 0x141a0a8c80b0cfa 0x26f40a888110272) (w 0x201440d881f098e 0x2ba408885ef029a 0x53626684cb102e 0x1f6a0a8c7911359))))) (q (q (q (q (w 0x1ffc2ec8c3b0e26 0x1e840a8833f0ce6 0x534404881b0f56 0x43c2658ac10222) (w 0x3e820a8c8170a0e 0x2c1c000867307de 0x17bc40388050402 0x43c0a8880b013e)) (q (w 0x202440d8ae90a0e 0x205c5608111029a 0x133440f867d0996 0x108413089b082a3) (w 0x206c2f78805010a 0x20440a688090222 0x2ba45a887db02a2 0x4462658817137a))) (q (q (w 0x128c338862b0f11 0x44440c84cd103e 0x4462658817137a 0x36820a6c9d50aa1) (w 0x4d452e41519082 0x1b7a0e1ce631e1a 0x108405a85490e8a 0x1f6c7518a5d0222)) (q (w 0x10840a842458386 0x127c2f683871036 0x297412281391022 0x4440e187db1d46) (w 0x2d40af41c3816a 0x2064403880b04be 0x1e1a0afc111177e 0x2d40af8c1d05c6)))) (q (q (q (w 0x49455e81c3100a 0x57e09888031016 0x252122c9131031 0x25c0af8169000e) (w 0x200a140c1c314ba 0x57c0b482811382 0x200a0afca5d0222 0x57c3ed8ac313b2)) (q (w 0x916122880682bf 0x16e4140c5eb1035 0x1e8411e840d0e26 0x15243d589eb0e8a) (w 0x3d421082450a82 0x2d40b2816300fe 0x202c0e1880504be 0x57c09a8b150fb6))) (q (q (w 0x3d2c37e8a2082bf 0x9167738ac08387 0x408880a50a9d 0x48c3ff833f1272) (w 0x201c0b2810f026e 0x57c404880b016a 0x6946f642899b8a 0x5c44e287ff0c96)) (q (w 0x202c40b8ad30b1e 0x2d448988190fb6 0x20444d88280834b 0x201c4898819034a) (w 0x201459384211b8e 0x22c04880570fb6 0x2d4144807f00b6 0x57e0af88091016)))))) (q (q (q (q (q (w 0x6960af8a5d02c5 0xa2640180cd0935 0xa2e0af8a5d02cd 0x69414589c10511) (w 0x57e088815f14ba 0x2920d2c2610eb9 0x1b045f34245848a 0xe601c8a850d02)) (q (w 0x44440b82450a9d 0xa2e088854e8513 0xc661f88987085d 0xa2c18c8d5d1379) (w 0x154c08888170512 0x2f6c2b142898222 0x70c31b8a470736 0x1022145c63b013e))) (q (q (w 0x123c255853f1bba 0x1d5c3a2838d0f8a 0x120c229439b8a92 0xe3c20743b38a76) (w 0x14ec23a8b590112 0xede255853f094a 0xedc24780af0765 0xe6a057c38d17f2)) (q (w 0x14fc2418d4f0112 0x1d143ab8767015e 0x2b424840af8a92 0xf244f28ddc815b) (w 0x27f436889710822 0x2b420c84150a7a 0x163c3b389a312b6 0xe34219843916d6)))) (q (q (q (w 0x364009839a8767 0x23c09081671006 0x20544008e5b1e1a 0x204c1a683df0d0e) (w 0x1d141d9439b82fa 0x20041cd880516d6 0xd343438815101a 0x369440143b39026)) (q (w 0x203c1f8cac31e3e 0xd341ef83b30837 0x297440743b382fa 0x396c047839b02ce) (w 0xe6e1a683df02fa 0xe6c40280af0835 0x1a1c40a88010766 0x5f4409834d07be))) (q (q (w 0xd341f883de815f 0x339c5cf439b82fa 0x13fc20a84908767 0x108e0438c948837) (w 0x2d9421185ef1009 0xe3c2408ddd0836 0x1a1c40a88010712 0x14f4022840a871f)) (q (w 0x106e1e584090822 0x105429f8c3112f9 0xa0220cc4090832 0xe3c20d84190792) (w 0x1dc43a287570ece 0x205440087ab0a92 0x2bc40c88130d0e 0x3762057c39b101e))))) (q (q (q (q (w 0x122a1c7cf451c9e 0x1d143ab8767076e 0x23440185490156 0x58c0b2880f01b2) (w 0x201440a880107e2 0xe6e78f86871e1a 0xfc40b38b6d101d 0x152437787570a76)) (q (w 0x484401808d0d0e 0x2bc1cd810f0246 0x5f4409834d07be 0xe6e5558000815f) (w 0x29242f587a71031 0xede064880f0a7e 0x206220cc6a51005 0xedc20c85eb0f8a))) (q (q (w 0x1a1c06c8803101e 0xecc43c868b00fe 0x49c0b1817d071e 0x20441a683df1026) (w 0x5f41ef83f1015e 0x14640ab438f869a 0xede68280008767 0xa0c5838bed0f51)) (q (w 0xece02983b287bf 0x285434581271006 0x2854401441990f2 0x10647008f391586) (w 0x1a0c37644199026 0x28c050841304a6 0x5420f9c59b03e6 0x104c16a881b0d06)))) (q (q (q (w 0x16cc1c38397004e 0x2b3c14040279026 0x6bc16686ff0ece 0xa0c4098501004e) (w 0x9e04f88070002 0x17b4402868315f5 0x151a140c09f100e 0x206c5678a1d0d06)) (q (w 0x201c14185010502 0x43c0138819013e 0x20240b380d900ba 0x15400081f3026a) (w 0x204c561808b02ca 0x201478c881e804f 0x28442ab8567133e 0x1bbc568843119f6))) (q (q (w 0x27c40c88070a86 0x200c0b28135021e 0x17ac520881a83e7 0x1404341802703e6) (w 0x59408788131022 0x9e56188030116 0x2eec3a284a300dd 0x1fc066841d0a92)) (q (w 0x9c076816702c6 0x202c34187ff0a02 0x10644088813071e 0x335c31f8d7c804f) (w 0xd9c136826917ce 0x7ce2f68d7e80df 0x2f9c0f9824316cd 0x84c51641f384da)))))))) (q (q (q (q (q (q (w 0xd8c04f80e91252 0x29d2074c06f03e6 0x27c03780e90416 0x3a6341889480df) (w 0x1fc44918ec50225 0x44e0b0837d11fe 0xd941b38add1621 0x7420f9c1a7013e)) (q (w 0x35fc7bc8aab0b9a 0x272404f8637171e 0x27240fd41d183e6 0x1fc20e8c1d10efe) (w 0x21f447e8895125e 0x27c54141fb86fa 0x3b8c0dc8edc8427 0x361c2e48d7e8487))) (q (q (w 0xd9458882bb0986 0x7460e881f3013e 0x350c47e859d0105 0x23da041ca1f1206) (w 0x123c21c88110966 0x1a0c68a4281891a 0xe6266803885ab 0xd9c798854b09e1)) (q (w 0xc5470f8cc90d02 0x297c05a82370c62 0x1a0c47f89dd1216 0x339c0148094872f) (w 0x106e04f816302ca 0x108e1cb8201183d 0x403d843908f5 0x1f9c5108c05010a)))) (q (q (q (w 0x22a46f483b9075e 0x144428d89bd0a96 0x109e20988af09f6 0x22a41b089ed1925) (w 0x2cec071800117a2 0x2141f9807b1012 0x10bc25184cd12d6 0x2cc42a787e71946)) (q (w 0x297c20984270852 0x27c76388af0846 0xe5e1cb8201016a 0xa4c0f581f317cd) (w 0xcc41b283671252 0x7dc05a809f072e 0xd9c3338bfc83e7 0x7cc16a8a1f0dd2))) (q (q (w 0x7ce0fb80b5013e 0x2d404f867d1141 0xe5e563816885ab 0x27c725893b1329) (w 0x109e3d980b48847 0x109c0e889c90071 0x2d41b282b50846 0x33ac0058f828073)) (q (w 0x27c44286e917fa 0xa7a211c667016a 0x287c33384230dd2 0x8dc05a809f0072) (w 0x18a4000403983ba 0x2d404f8afe853f 0x10ce62683308847 0x3a2221c6831155))))) (q (q (q (q (w 0x8f405a809f1a42 0xa0c1958c1703e6 0x3a433380010886 0x1b9c4d7809f143e) (w 0x10cc0f98253047a 0x2d411b803903ba 0x10ce333800081d3 0x10e0f580430169)) (q (w 0x19742a980691c65 0x7ac15d80430c82 0x77444280e906ca 0x10e11b80b51392) (w 0x10c42ab860f053d 0x110e3418ecc81d3 0x108c13980851779 0x10c05a81a70342))) (q (q (w 0x2d4412879c8847 0x77453f80b488f7 0x108e2118d7f08f6 0x108c05a831506c9) (w 0x26a45fd8ea888f7 0x4141832b0e1a 0x35946408e811426 0x43c06c86e917ce)) (q (w 0x27c23d816502ce 0x1fc01c81f3016a 0x221201cc4230086 0x2d434083670cba) (w 0xe421180b506ca 0x9cc13a84428073 0x379422141f3816a 0x11ee05a8cc903e6)))) (q (q (q (w 0x10c34180850fe1 0x108c01c86e908f6 0x6a465480688073 0x7ac798827709e2) (w 0x1a631f8c608087 0x8dc1b2804306cd 0x10e4e480b50e3e 0x207a0d4c2b506c5)) (q (w 0x292a13bc0430cfa 0x189c37f84238862 0xd9417182b50596 0x3e0405a809f00f6) (w 0x431f8cad0bd6 0x7440718c1f0436 0x357471884a300f6 0x26f45948e331816))) (q (q (w 0x147c288851b0a46 0x6ac0d3809f09f6 0x10c16a82770072 0x2d40ee8237196e) (w 0x19c45748cd884ef 0x9dc2a78b511662 0x8dc65b81ab0086 0x17ac73e41ab83ba)) (q (w 0xe40d582d50372 0x27c0218b110086 0x68c21341ab816a 0x110a021c0430356) (w 0x267c00041ab8626 0x2d418a81aa84ef 0xb560528b3a8357 0x328433481ef0885)))))) (q (q (q (q (w 0x178c0d5887303df 0x10c01c85750bca 0x7be0d581ee862b 0x2d402181ab06c9) (w 0x14a406b8f3c884f 0x279c1f6800b00be 0x8ac339864115e6 0xb5421381a717b6)) (q (w 0x10c01c81dd062a 0x254572819c85ab 0x2bcc27683d51732 0x7cc26781ef0456) (w 0x19cc5c786430a2a 0x27240ee83150cde 0xe4021823705aa 0x9cc34181fa83df))) (q (q (w 0x7bc03d8043046e 0x2d41b380b5013e 0x18c201cc0390bd6 0x287c02180390356) (w 0x209444240398086 0x9a4136879d0bda 0x2d401c816103ba 0x1334649807a8087)) (q (w 0x34c59641ab8946 0x5840218e890dd2 0x110a0f7c0b50072 0x27bc0b041f38dd2) (w 0xb5605a80390457 0xe40b08e8903e6 0x19da0f9c0b50086 0x38c69684fb0436)))) (q (q (w 0x197403d8b470ce2 0x320425184cd09a6 0x314c77a89bc862b 0x34b408c876100f6) (w 0x153c2a984fb0a22 0x32046b2831503de 0xc4c0008eb717ce 0x7741b2866705c6)) (w 0x3a2404f81f305aa 0x2d4021803902c2 0xe601c81610bda 0x438f8a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,968376736503873600),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,10847144907794660253719),(16,14362820694),(17,123707608981677),(19,8265109704713401802776),(23,127005874454574),(25,7084094707692833284118),(26,824254950284402785),(27,12618117938603604238358),(28,129),(29,810734254925430923),(30,833265447403208844),(31,524949448326762068645235622033),(32,6494010598407284031622),(33,56630755123222),(40,129660024460957366941220875),(48,8929138465216331677835),(50,16616688715103144019930474951534026758),(51,4722848400468722704410),(52,16309371061),(53,1032474637155697984122497769489),(55,12953542831),(59,990904629574475924),(61,14362787926),(62,1053967672231043217),(65,74961887327287293757808687),(77,1089994817432576173),(78,14362001441),(79,1581239),(82,133605495619799),(86,7140235163120835929147448484298822),(87,1008856348672401432),(92,4722803382066648457245),(93,73148646203360735088697408),(95,129205167079563),(101,136905506381971),(104,7084252335878412132379),(105,15101264029),(106,4722911482202137485337),(116,97863179329587),(130,91280983579205981667024943),(131,316947410696243420819762790438),(133,576520133112717354),(136,123709622509592),(137,70730425570681214542282794),(138,1090000316467355818),(139,1121514518809747513),(142,122407096840672632358789126),(143,1925166),(148,121510397894811),(149,9150620989088540393569),(150,136349911293980),(151,4722659247634904252433),(157,128657558823059),(166,1026944424864325847),(167,1094496219915960474),(168,576519582283071558),(173,73450766959788302542676150),(175,123709488103448),(176,1425454),(184,292766414593564689),(185,14765465781),(190,123154966519841),(193,15101198493),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,111234457636805684796825645),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(210,544992185129754641),(212,106115020251312),(213,846826250805483333048840445974),(214,194621209362531),(217,9187577553474769576146),(221,269902968788146322503121567778),(223,111230326025539921086251056),(224,247606446115881701997610811420),(225,9187573050425703407832),(232,14362878139),(233,36574286124867380446691360),(234,55919534564749182701256838),(237,199027308986435),(239,1013428677844017325),(241,576519582752784426),(244,13208332681419566800943),(246,36573806468974221797482528),(248,8597223189171867369610),(250,8523364151434700570771),(253,69521499588936998782238807),(254,2170465435547780508135207559380998),(257,73148498570862451714842824),(258,13355924648406880313355),(259,10994520702001000833034),(260,10994736881380184383498),(262,1117015860943978528),(265,136352395280528),(267,1053937981860438154),(268,1053944578930204810),(269,284754017687192385712879280150),(271,1094501167717859475),(272,117570471080877648846643206),(277,12953428014),(280,1116958682647896093),(289,74961887138067387179720743),(290,8966144564247773503697),(293,1504258906900848654),(295,990858444381102136),(300,4722659242686699274265),(315,136903291977842),(320,103372308143959300899389462),(324,15101255704),(325,75264598415574913563238586),(327,968375087236817043),(330,1121499123834839191),(334,837769598330101906),(335,124258908258418),(336,1089971177462849682),(337,599232499111769452597506064552),(338,11437526291493953937430),(339,247617327665806404465943920669),(341,4722830386070548766731),(348,125359426855069),(359,11437373171306787553299),(361,136904768413877),(363,842274297670394003),(364,1121499123901980838),(366,284756435538809090376894529542),(381,2454419176951112886146214660423705),(385,986393881913376832),(387,73148646144801838861910042),(388,9150593984536695742522),(390,128657961525405),(391,1540279456911474758),(396,8929237563102046331024),(400,2434136767347830231678982132613144),(401,9150639005135377096731),(406,9187573052623585460403),(407,102815746965555),(412,842257802512646278),(416,12987084341976047943712),(418,1630361895557537869),(420,136904298897592),(425,8966176071297988091968),(426,1040449725516931207),(427,8486326530506415587471),(428,11585037196439035723823),(430,16309199005),(432,1504261105521393678),(437,3914821996380410175498270441390094),(442,36573806468974221193379865),(443,14794739153262386675778),(446,15033565265),(448,134156191015117),(449,9187573049875746185429),(455,123149664657432),(458,58033752580313359940182054),(459,1035946125889323158),(461,1121525514999611506),(463,1008901984511967265),(467,1094503914618151085),(469,297137347494756763937762803746),(472,74962366974181505328890006),(473,986374640392855691),(474,1094498968963309715),(475,1017933926738837618),(477,1116995522328051832),(478,9187577550176570228920),(480,12765664871794137030682),(487,136905572950073),(488,11437814574651831443511),(489,8966144560947828834443),(491,1035928531287302288),(492,576496490189815840),(493,73148646149317537614151818),(495,544759810697080185555228483626),(497,2596448045215107215001184356548640),(499,1855536377958367264),(500,576496490458316832),(504,118208037265432),(507,15436898479),(508,70375254491168),(510,893021),(512,1010197761372883686389249736729),(514,864744460742484032),(515,136351656190009),(516,183623811153990),(517,1558296054712582170),(518,183623811153934),(519,183623811121166),(520,183623408467982),(523,1837523629186359362),(524,1008926727482908696),(525,963876434807570576),(529,1932160244524965910),(530,856725237389530740534217719834),(532,1121521666642116753),(537,136904902582386),(539,73148498570861897797746822),(541,12618117929805699014681),(542,2332724718724998253256490438705158),(544,1026923531659968651),(546,864791742829297680),(549,972895731307700371),(550,73450877644759643297898641),(553,1558296054712647706),(555,6125867125761287662362824324538382),(560,38690090740598322965512209),(565,931043344366741608341088698420),(568,123314123386405015691821122),(569,8966135553199758000274),(570,1558296054712647754),(571,9039994592586930815195),(574,810734254925430924),(580,12987084341976316379168),(581,1540279456911474710),(582,1540279456911376406),(583,1540278906820018198),(586,85771571175457),(590,1558295504352788506),(595,1094477526137757831),(604,576514084523155473),(608,12618608874393092939858),(618,8264843959344669401113),(620,576514084792107040),(625,1121529913180692697),(626,106393737132202688451706912),(627,4464575989929335848985),(628,576491542320398358),(629,4722911466257004249113),(644,1053962168162811971),(645,247616118703174372530829410332),(646,544971292731105312),(650,125359158419656),(651,15772377293),(662,12618009843415447429145),(663,576527280542253112),(664,100953940049995807582715918),(665,14497276039),(666,837755296960430113),(668,133605830860978),(672,3539072),(673,3440768),(674,1585320401323098144),(675,3408000),(676,3506304),(685,111829881547431942942285874),(686,194621209395299),(687,16242262243),(689,15705358563),(690,16242229475),(691,1859759),(696,1035951066443358295),(697,183623139598350),(702,125359426830481),(704,203417369329699),(707,13208337187767973240879),(708,13208413755560050876503),(709,125904550895649),(710,544971292731113504),(711,3473536),(712,1121523315305283751),(714,8634112156672665083962),(715,7084198295981418356761),(719,73148646198845033249505318),(721,13208413748962376736809),(724,2028404386284037923462673126735878),(726,1035928528602734689),(728,1013431425616576576),(729,1089998668676251814),(743,15906463915),(751,846816881224440323224990384150),(752,1121523315305357481),(755,1026919682631098536),(756,130307833036972),(761,12765664863547799822362),(764,12618090917005437362198),(765,9187573047676253159636),(766,4464548963384440586272),(769,792349332072929274772731658272),(773,916177787583101432530488442964),(776,1089973376687325319),(778,12618009843414642122777),(780,1012735900393173226457181380626),(781,9187573048773214306472),(793,1675403390463148084),(794,112443752355270242096021554),(798,133605092925618),(802,8634112154473641828406),(807,38690090776627119984599072),(809,123709890961623),(813,1062978719843696715),(815,13355929156955920621615),(826,120410617389210),(828,32040297801453765893636102),(829,183624683593798),(831,66527366414392),(832,123709555220653),(836,14351864145614343323654),(837,14698127502),(839,4722659247634904195089),(840,14315123789751604543522),(842,14942159955973048975366),(843,15089733908562725388294),(844,15089887040847405711394),(845,1896072624640409638),(846,1053945129088696492),(847,3547451),(848,36573806387904480635379734),(852,120410617364555),(853,3350797),(857,14647165183078376472610),(858,73148646198845036336513074),(859,1121529913180356765),(860,1585320401255530525),(862,3514649),(866,4722911471756710117408),(869,14794739135668052885538),(870,1121522763334852776),(871,91277847448039477437923375),(872,3187043),(874,11745312907),(875,2150183023526277184971203076702218),(876,297137347494716231541116469282),(877,3350823),(878,544988887400505424),(879,12323397936965328486480),(882,8634112159971199967296),(884,16712024245),(886,70375724154928),(887,576511335945879578),(888,118209782169742),(890,1657384043010334767),(891,3837283091039662759968),(892,1121521666642018508),(893,116010826260627),(896,3547447),(897,614054529363309102598229131288),(898,133605830877365),(899,3350841),(900,864770297587687439),(901,576493741612089370),(903,35738154819616),(904,123324084731801904668377138),(905,1657395038864810001),(907,80273610948709),(909,6774587281134563412350251209130054),(910,1026944424058880157),(911,136904500322449),(912,3547457),(913,14647165200672710262850),(914,11693362448918108144847275701522611863064840290338),(915,3984933619667015426080),(916,14942313105852063088706),(917,1035908187906162790),(919,15052993570294320398402),(921,136904634466517),(922,576514084523606048),(923,4722780864068108902429),(924,702641815480746012),(925,1116972981198831736),(926,4722884455657577693222),(927,91282164305955031011942438),(928,544971292730982417),(929,576519582283071502),(930,3514703),(931,576517382990864398),(932,3187027),(933,1053922586415644778),(934,13355929156955450859567),(935,188431),(936,75264598415572714405855416),(937,3449175),(938,1932092074401251350),(939,3514711),(943,576524531696156754),(944,2332704912893443004169322554933273),(945,136905506881705),(947,3514715),(948,100953829153288755230457870),(949,222108463186019),(950,61146942240142593863819813062277922882),(954,436884901674221593),(955,103369872980071943854538774),(956,130307833077937),(958,4722659249284238802973),(960,7084337934513203847201),(962,1933405),(964,66528238952536),(969,136903694032953),(970,3416427),(971,3481963),(972,16376496221),(977,100953939833753197487767566),(978,126038633780181514431455287),(980,576524531696025650),(981,3383424),(982,824244503850336284),(983,3416435),(984,3449203),(985,16644579508),(986,1035883993750577181),(987,4722852915614832787470),(991,16617114724943864916875950536806973446),(993,1117016417009008840),(995,544988887400448032),(996,842273747645841542),(997,127006478778432),(998,576496490458251296),(999,1058466323049701515),(1000,4722848401019082522671),(1001,4722803382066648186909),(1002,4722884455657577725994),(1003,576487143736950822),(1004,1026919683100868776),(1008,557105359801668975219615940622),(1009,105564794388529),(1025,80273610948632),(1041,8929210537654111821963),(1056,2744448),(1057,118207567044679),(1059,819735405792378934),(1061,837749804301860922),(1063,1121530463070650568),(1065,113648177664781276613640246),(1067,981864992377716826),(1069,14429904953),(1070,96718788228419618752167965),(1071,136352328237113),(1073,981890277923299383),(1075,576519582350270546),(1077,117659959246994),(1079,3579082717203257483296),(1081,1121521666105204940),(1084,14698127495),(1085,7084373963310357364800),(1087,4908922549543367785345734207529010),(1088,4722848424660730306640),(1089,6490985162157264901185089604812832),(1090,16376479921),(1092,14765433011),(1107,9150566911255912357917),(1132,986406528176316550),(1135,1666464917665529957),(1136,14429839495),(1142,7505070978808051422927532427984912),(1155,74961887183135819113562144),(1161,4722830383871055749134),(1168,1094495120471548102),(1169,1008901983707070513),(1170,1639370194860736556),(1171,183624952004678),(1173,193520556802136),(1174,125359158403281),(1175,3800421136335905349649),(1176,1035946124077547667),(1177,576493741612023834),(1178,120956816359563),(1179,1117019166458323040),(1180,4722884429816101527578),(1182,3449209),(1184,1630361895557636173),(1185,70730425165314363635752986),(1186,3383599),(1187,70375723884561),(1188,103371644061172647422779414),(1189,1693419988130259000),(1190,1693419988130259032),(1191,576527279736946744),(1193,104580717454782197068726298),(1194,576514084792041504),(1195,6510280736),(1197,3481959),(1199,73450729886136926427529366),(1201,125359426855099),(1202,136355885097145),(1203,136354475982937),(1204,100615380738099),(1206,788223402808057895),(1207,500916914189695693259441549689642331471906),(1209,133606502310101),(1211,11142297321521979711530),(1213,1035894441594331193),(1215,136354474958935),(1216,6420115526370372026400),(1217,1441187618644942880),(1218,1089990971020664967),(1220,11142315338119512449038),(1221,133605830647955),(1222,1094477525801844870),(1223,8929061902373466005673),(1224,118211527385238),(1225,1040450275608158358),(1227,16375980203),(1229,995401077208334400),(1230,1026944424864342170),(1232,963850593868234838),(1233,3514721),(1234,4722884447410435317786),(1235,3481935),(1236,3449143),(1237,12765664862997775466522),(1238,1892398),(1240,32342123342433154566053902),(1241,864771402066083904),(1242,1008886590141939808),(1243,837755852756664378),(1244,13355960682153648021546),(1245,4722884453457749278807),(1246,125359426871496),(1247,14765531309),(1248,118761685377159),(1249,193520556769312),(1250,3481903),(1251,1121521666641600657),(1252,229),(1253,7261672134656253607546756510081111),(1254,554633711406355378818611798048),(1255,125903880405126),(1256,986391135013691527),(1257,1040450275608289415),(1258,1026944424662982865),(1259,8043645193034236928064),(1260,14429937811),(1261,12987084341976249245728),(1263,1094498968694874259),(1264,1094477526070321287),(1265,136354543091917),(1267,121510666264714),(1268,1049465171444301974),(1269,3547439),(1271,12953444525),(1272,8782736489774992637541603795533838),(1274,9150593984536427307062),(1275,316941969755201819257287737366),(1276,9150593972441799458873),(1277,8486484121853924925523),(1278,14315123807345938333762),(1279,136905506881720),(1280,1094492919501873291),(1281,1360182748199043086),(1282,120409073827982),(1283,11142090152090762821673),(1284,102814740168794),(1285,96217603424395),(1286,102816082477195),(1287,1053921484756230177),(1288,869296994879168658),(1289,136905506963634),(1290,14698602643),(1291,14698340499),(1292,3383631),(1293,15975362285431414972430),(1294,3416411),(1296,136905507012824),(1297,1058469622255919319),(1299,1116994966531817529),(1300,8486340029205837258813),(1303,1612355193964904486),(1304,411078048925822023393198867443441444667426),(1305,8634112177563386011744),(1306,96723215973956399202172960),(1307,1998957),(1308,1094477526070386822),(1309,3481969),(1310,123158188392481),(1311,1053921483749416976),(1313,1035948325248360595),(1314,120410080493651),(1316,1053962723422060682),(1317,1932092624492707862),(1318,8486484158686758821927),(1319,136352328261805),(1320,8634058116775201751104),(1323,125357279109277),(1325,9150449853955188408377),(1326,118207634554904),(1327,136904500322512),(1329,7505090787060779112545626662371378),(1330,13208332681418425950255),(1331,11142315338119445266446),(1332,1008872843427455033),(1333,9150639008432972570679),(1334,1089987120515678387),(1335,810742502202146832),(1336,1008926723457204320),(1337,2580783),(1339,1794235),(1341,14698373270),(1342,981870486714064929),(1344,120960977617083),(1346,136903694753961),(1348,9187573048775831920855),(1350,13577380158381530554415),(1351,13577348630436500594705),(1352,1117015859333177401),(1353,1666466560019808306),(1354,1585320401322639377),(1355,35737886384160),(1356,13651108582383788974135),(1357,11476877451),(1358,1008906378532102201),(1359,126456119541907),(1360,14161232019),(1361,8929061901823173116039),(1363,14764908653),(1364,136905507037357),(1366,958557),(1367,1414228693244788762),(1368,163425615864559321056148537350),(1369,601708682971479263127449272524),(1371,101709188030496),(1372,129205166882955),(1373,120409074057386),(1374,968376734691368993),(1375,1053959968669909081),(1376,1026944424931451080),(1377,14429593735),(1378,8634098644228005576842),(1379,1035946125889290383),(1380,1035946125889290374),(1382,102814673166478),(1383,1558304301117038618),(1384,3449191),(1385,1094495120404332698),(1386,8412728729038447386839),(1387,576490992228941846),(1388,118211594215559),(1389,8412710711340798935190),(1391,14832697501),(1392,120410617782426),(1393,1612345298024849446),(1395,1053963273782313164),(1396,1026944424662982860),(1397,1728659),(1398,1121521666642092236),(1399,118761685434515),(1400,7084387452663326171179),(1401,1090000867967975594),(1402,113643749955257344492765209),(1403,14765662413),(1406,968379483135492160),(1408,864791189852258327),(1409,12550815901),(1410,35738087563281),(1411,4722884429266077171738),(1412,8633913997743332073614),(1413,1053947873035296801),(1414,8486322008206566809616),(1415,53332488683552),(1416,136352395346100),(1418,10335953035),(1419,1026944424864284817),(1420,1094477526070509718),(1421,100617260679225),(1424,112443752355270242096283730),(1425,123709756686490),(1426,11142297321521979711502),(1429,1094477526070542490),(1430,810742502202245148),(1431,15839486109),(1432,15101296841),(1434,886440030163260558108099764314),(1435,15839469781),(1436,124806851911818),(1437,136905507045596),(1438,111829881506892948957519927),(1439,8966135553199758074039),(1440,1094495120471548054),(1441,129207314784410),(1442,133605831188693),(1443,16376406235),(1444,15772115083),(1445,8080376546100734115868),(1446,118211594494102),(1447,1117010915222438008),(1448,123709823754385),(1449,542264285573855104046893105174),(1451,837765748294303802),(1452,247615514018863101733507317766),(1453,1121520016703504534),(1454,221199),(1456,15101173933),(1457,1026944424931434711),(1460,13872496542763082063959),(1461,3506368),(1463,38689205292379185883955232),(1464,123159866687693),(1465,1099008066753142984),(1466,202317388120161),(1467,118209513709706),(1468,1585333595798052896),(1469,1094477524124123270),(1470,84672462856331),(1471,16711901397),(1472,118761684885575),(1473,129207382007947),(1474,539769061058762446553242501160),(1475,133603213631642),(1476,1121529911972421813),(1477,601707171482145318420981432466),(1478,1121499123834757255),(1479,16712098028),(1480,1053900593430798365),(1481,8634062595088545005674),(1482,102814740168732),(1483,1441187618913378336),(1484,118761685926023),(1485,1441187618913386528),(1486,12953452601),(1487,86321730297995),(1488,1035946675981140168),(1489,1504261105521123345),(1490,109413756493959),(1491,8264843959346414444571),(1492,1612355193965133894),(1493,1053947875585507377),(1494,133605160050835),(1495,1121520017039089872),(1496,1053965472469172313),(1497,931005871429933259521228963936),(1498,9150449852303505703046),(1499,963870386151342219),(1500,74961887327292789168209952),(1501,6510313560),(1503,127008090284167),(1504,122407429003680743806222365),(1505,1504258906900848714),(1506,69521647356570215791648968),(1507,1228827),(1508,1228939),(1509,1504325430508339214),(1510,133055739748507),(1511,67705232969259177191153689),(1512,8929215044004330766538),(1513,44131105699797613446176793),(1514,11806208971389616259097),(1516,7932780074412939157537),(1517,16376488109),(1518,2028466291749516060051783729364998),(1519,12618090910408166268998),(1520,981886983818403975),(1522,1228815),(1524,15101198541),(1525,133603012305043),(1528,194069171617862),(1529,16309297365),(1530,1121521666306441416),(1532,1540287703315832914),(1533,1581113),(1534,1089973926376145066),(1535,100953792421997818657062926),(1536,2028466291749552949036331521163270),(1537,4722830383870988599310),(1538,8929206035155875692742),(1539,1666466560019808338),(1540,117660697346182),(1542,9187546023329575608521),(1543,62871669594184056575180936),(1544,120960977551547),(1545,12282085511),(1546,16617195862012337758505627821839409158),(1547,221207),(1548,1058471271858864328),(1549,8929210537655118545042),(1550,14429913271),(1552,1540347076943732758),(1555,990908478334935180),(1556,118211594018951),(1557,15089887047994768236578),(1558,8966176086696251818199),(1559,6420115526370372059168),(1560,12619077197077225750535),(1561,125359158263965),(1562,8966171564952266326188),(1563,5387097863744825860129),(1564,164713282704414588596787910232872816140298),(1565,1026944424528289937),(1566,113648177664781277352894518),(1567,1261583),(1569,8929282601297611768013),(1570,101167351947411),(1571,108203104088588605979025455),(1576,129205167038618),(1577,1089990971021205705),(1579,1094502817254269082),(1580,1666466566462398514),(1581,616564265785070719723181252782),(1583,2028466291749552949036883760136210),(1584,16376479925),(1585,15101305032),(1586,15772385453),(1587,8929061901822569136274),(1588,1089998115900416135),(1589,1666452816124461106),(1590,16711909557),(1591,15772385485),(1593,247605539200129040543652315146),(1596,13577857559734986276929),(1598,13624287371),(1600,819754099772031030),(1601,486445940870938656),(1602,13208332681419164295238),(1603,1089990971155439762),(1605,88859922021831174867181574),(1606,1121530463137489065),(1607,1117025764199792812),(1608,73450656238788712510881960),(1609,12618090910408166268950),(1612,12282183827),(1615,15101288656),(1617,14295900304),(1618,9187577556774378307793),(1621,16309256373),(1622,16309387445),(1623,1116992769656299574),(1624,819741454247182390),(1625,819690869933482001),(1626,1117010367546597430),(1627,99517682008208),(1629,819708462119526429),(1630,819690869933482013),(1633,1026944424931295389),(1634,96718788228419618550841369),(1635,120410617757883),(1636,12953428113),(1637,123617129618052973334986786),(1638,133605831155925),(1639,981904030141407378),(1641,12550643854),(1642,1117016417411711188),(1644,1117027412326662344),(1645,842273196279382070),(1646,133603213394067),(1648,1630362445917298730),(1650,12550750355),(1652,123709354041488),(1653,1103514961828012178),(1654,599232500034174211926862971030),(1655,1532058),(1656,8966144560948835467414),(1657,1950085030084952078),(1659,8265109701964690702432),(1660,98416425255046),(1662,1099001469012181148),(1663,837748699420827695),(1667,1094498968963571893),(1668,3367548648892260790728930442054176270729756678),(1669,73450582456316567458594962),(1672,1008911882129981473),(1673,1053965470992777249),(1675,14429569159),(1678,1121519466880368821),(1682,11437499272096421175334),(1684,29922832695026112912244742),(1686,981883686357368922),(1689,120410684416142),(1690,136905506963666),(1691,14698496157),(1692,100615448510550),(1694,824243403734728790),(1697,8486511180284925698087),(1701,10537255051),(1702,1121529913046163639),(1703,1504258906229702670),(1704,1116994968679555130),(1705,1657395038596235281),(1708,12550643862),(1709,193520556802080),(1710,123709555286161),(1711,163425616307353245215308726278),(1712,12765628834750780629021),(1713,68915892971992665942253714),(1714,837768498281513018),(1715,11745280135),(1718,968374537145409671),(1722,864787345521631296),(1723,864793943195304000),(1724,1035945574924869696),(1725,995415378779332754),(1727,16376479916),(1730,12282282131),(1732,833262149740863630),(1733,1008891537675518010),(1734,968389380887666823),(1735,842273745968119942),(1736,837755299107913761),(1737,134156727500975),(1738,1117015863359905820),(1740,75264598406562216347639958),(1741,968389380350853254),(1742,8264979100320718872634),(1744,1504261105521393734),(1745,1035945570160394329),(1746,14429692051),(1747,123708816728212),(1749,12322888965331752198158),(1751,96217066496016),(1753,118209245298823),(1754,968374534997622918),(1756,9187505475537685807239),(1759,950362337122140307),(1761,968374534997680271),(1763,14429905050),(1764,8929066406522781909138),(1765,806229005225246854),(1769,842274847291949210),(1774,247615514129579596624601300998),(1777,15705268371),(1778,136902151110825),(1780,1026944424327389329),(1784,1657391190574424112),(1787,16712040629),(1788,1896078671618916402),(1790,100616790794378),(1792,85771571437601),(1795,1116994968142667834),(1796,9150242661980829327447),(1797,828762946549137542),(1800,1049465171511795922),(1801,1053965465221275735),(1803,828762948495392911),(1804,8929174493463661822102),(1806,968376736503939206),(1807,9187532497135450030186),(1813,12952805464),(1814,7121262966551994310710),(1816,1026944424528707788),(1821,6641602578040792817697),(1822,129204830519342),(1823,8633733831765856927850),(1826,136902151053457),(1827,119860794843274),(1828,74055635513298410416554126),(1830,12349530247),(1831,12282208403),(1833,133602945056915),(1834,7084252339176946802713),(1835,58337312331422206809743503),(1836,108203325458526339015991366),(1837,11745337483),(1838,936828446616674440),(1839,114358941212808),(1840,828762948495360138),(1841,11745280145),(1843,1117021365884239977),(1845,14698274955),(1846,846818694760842776950768074774),(1848,1630361895557619754),(1849,105562780344367),(1850,56524108186546687029100686),(1851,12550594707),(1853,8412728729038313152669),(1855,1040455772025438313),(1856,124806650757288),(1857,8412557571359201657000),(1858,1026919682631073959),(1860,136902151102633),(1864,1099011914909573335),(1865,1094495120471548039),(1867,68915671629080378624761991),(1870,864757655418904640),(1871,136903225057464),(1873,12550791307),(1876,11437499272096421175318),(1878,1121521114201645228),(1879,1094495120404078731),(1880,136904298914000),(1882,118209782194321),(1883,98967590600728),(1884,134156727574675),(1885,1053941280395296874),(1886,102816082665619),(1889,8486484121854260568154),(1890,1008926170479853643),(1891,8633913996085943459883),(1893,67707889381477186628796509),(1894,1008905284121591904),(1895,1008892088102420513),(1896,981863889644150799),(1899,842269349062525062),(1901,1121522764005646438),(1904,12550750365),(1905,9150620988537844391975),(1906,14831853656),(1907,1094495120404390089),(1909,8264974609920868843616),(1916,8634112112688173015079),(1918,1441187618913452080),(1920,1532061),(1921,8486470663287348846742),(1925,6863017558368784269427),(1926,11745312913),(1928,100954456558789183211757615),(1934,1914089222441812010),(1935,10537279627),(1938,1026944424595398801),(1940,202317119365137),(1941,8265123232005697019962),(1945,963872581348958266),(1946,16711688373),(1947,15705358383),(1948,14698029195),(1951,1040432681274458250),(1953,10884029392041627942946),(1954,12282110087),(1957,16712098012),(1958,896375582583990803753886670893),(1960,65894353213230434428870807),(1961,11843327642267988451354),(1964,118209782104209),(1967,1094495120403906699),(1969,11142315338119512449041),(1970,1121521666642018461),(1971,950361788171845811),(1972,11806492703664571351087),(1975,1657391190238568465),(1976,1360122824748253222),(1978,601709891971126391396179304648),(1979,503637843795665278203456558679590902759458),(1980,1121529913650503862),(1981,1116971880478531599),(1983,648584872768233488),(1984,15906685155),(1985,1053939631262097546),(1990,911198830801340127131095220271),(1992,127005942538378),(1993,8264848490437457002592),(1995,1117016417008943248),(1996,1117010367815032890),(1999,8486484144393913065499),(2000,1094495670428688586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544611 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150205ac421125d 0x1d0c47b41dd8072 0x5420f7c039123a 0x1b841c88723190a) (w 0xf240f182071abe 0x7ce01c854315a2 0x2aea103c0930775 0x7ba16aca49019e)) (q (w 0x1fc12682d50842 0x24c39d85ed040e 0x7be04787fd0122 0x2c02103c21f0001) (w 0x202a10fc0e3071e 0x5e440142d5871e 0xe4601c8f68862b 0x1bb21eac0390a91))) (q (q (w 0x8bc61343ed8072 0xe406c84e8884f 0xa0c11c8ad68887 0x2c3223dc039160e) (w 0x36423d4481810a 0x1fc0b28167021e 0x35455684d88923 0x2249c039097e)) (q (w 0xa44000444f889e 0xa4e14980008523 0x224bc63f0001 0x188400044b78c46) (w 0x130e3128000897b 0x2268c6270001 0x263400044d98ac2 0x13c6304855e89bb)))) (q (q (q (w 0xd7a27fc61f0001 0x1824150435f8072 0x1176304845c8543 0x21a0c0390681) (w 0xe432b45078c6e 0x14ae01c86508a3b 0x116a224c4490001 0x1154000445b8c12)) (q (w 0x14f601c860488ab 0x180229fc0390bfd 0xe424445418072 0xa5e14b80008913) (w 0x22a4c6390001 0xa64000429b8536 0xd6e01c835a8533 0x22a5c0390c0d))) (q (q (w 0x18242b2455f95a6 0x159601c89f68ac3 0x13a22bac03916dd 0x2cec00044e98072) (w 0x15ee58c80008aef 0x2275c03909d5 0x2fcc00045a792e6 0x17263048c048b5f)) (q (w 0x14ba2ffc0390f55 0xe42a1452f8072 0x151e01c85468a87 0x219a2c7c0390b1d) (w 0x2fac00046018072 0x181e5a280008c0b 0x31a2307c9210001 0x2a24000461d8c12))))) (q (q (q (q (w 0x18863048bd08c3f 0x310a311c60918a5 0xe44dd46258c12 0x18a666680008c4f) (w 0x2318c0391989 0x341c00046379a16 0x18ee3048c668c73 0x1cd231fcd4d0001)) (q (w 0x366400046418072 0x192e3048bcc8c87 0x1d0a328c0390e6d 0xe439e46558072) (w 0x196666e80008caf 0x1d7a333c6091b91 0xe46a946778072 0x1a0e50980008cfb))) (q (q (w 0x1df2342cd930001 0x3a4c00046878072 0x1a4e74880008d1b 0x25521e9c3d30001) (w 0x129c00046a38072 0x1a965c78000894f 0x2353c6091c91 0x182464745398a72)) (q (w 0x1ac601c8af48d5f 0x235dcb890001 0xe438546bf9d5e 0x1b4e62b80008d83) (w 0x2370cee70001 0x3ae400046e799e2 0x1bb63048af28dd7 0x1f32379c0390fa1)))) (q (q (q (w 0x3d2c00046fd8072 0x1c2e4ff80008dff 0x235bc6b70001 0x11cc00047058e0a) (w 0x1c367bc800088e7 0x1f4a235c03908d5 0xe40cb47238072 0x1cb601c87d4832f)) (q (w 0x1422398c0390fad 0xe448945098072 0x1cde01c89328e6b 0x24e239ec60917f9) (w 0xe41f147438072 0xa8e30482a287c7 0x33b23aec039128d 0x3dd4000475f8c12))) (q (q (w 0x1dbe01c894e8ecb 0x21d8c3b10001 0x18244c7477d9ebe 0x1e1e30488228eff) (w 0x167a097c039025d 0xe0c000459f8c12 0x4ae01c812a8707 0x23c8c9df0001)) (q (w 0x18f400043b5876a 0x1e7630489848c7b 0x10da3cfc6091c31 0x280400044378c12) (w 0x1eae4c580008f4f 0x300a052c0a50001 0xe451a47c58072 0x1f467d080008f9b)))))) (q (q (q (q (q (w 0x21cac0390729 0xe9c00047d39552 0x1f565598000874f 0x2377c0390ddd) (w 0xcb400047d7975a 0x1fee5bd8000865b 0x276a308c6090c21 0xe44d248058072)) (q (w 0x208e01c896e903b 0x22d9c6090b65 0x18241ed48259656 0x20f6648800087b7) (w 0x27c21ecc03907b1 0xe422b48678072 0x80e304820288af 0x22fdc5fb0001))) (q (q (w 0x288400048699a6a 0x1a3e01c868e90fb 0x33aa030c60900c1 0x113400048878c12) (w 0x224601c8b06889b 0x1eda42ec03910b9 0xe40f147b78072 0x227e5c3800083c7)) (q (w 0x2202085c0390215 0xe45a948818072 0x22d63048a62915f 0x235ac6090d69) (w 0x182408a48c99472 0x235e3048c86822b 0x1ea223bc60908ed 0xe43a347a98072)))) (q (q (q (w 0x239e4f080008e8f 0x247ac6091835 0x182418340cb8196 0xfe601c83f8860f) (w 0x230dc61b0001 0x53c0004901985a 0x242e6558000829f 0x30ba486cc350001)) (q (w 0xe41f4490f8072 0x118601c846087d3 0x19a389c0390e25 0xe406a40678072) (w 0x1d8e3b1800081ab 0x220a489c95f0001 0xe415548838072 0xd761ae80008557))) (q (q (w 0x212cc03904b1 0xe44a147518ea2 0x246e01c8980922f 0x193a1a9c3530001) (w 0xe443f464f8072 0x182446f487f8c12 0x100601c840091bf 0x248fc6091545)) (q (w 0xe454649219682 0xdae01c836a9253 0x12e2497c60914d9 0x56c00044b98072) (w 0x24ce59f800082b7 0x249ccb8b0001 0x394c00044e389c6 0x1c9601c87249277))))) (q (q (q (q (w 0x2e204dc6090135 0xe436240b98072 0x2ee30480ba8d8b 0x542083c039020d) (w 0x70c00041518072 0x91612280008387 0x218cc6090631 0xe4420428b8516)) (q (w 0x2b601c80ac8c13 0x201cc03907bd 0x1a400043df995a 0x1a63f18a028003) (w 0x3ca22cbc17b0b2d 0x3ac70b47e3926e 0x21060498091136a 0xf6249fc0eb02cd))) (q (q (w 0x1fc445f894384ce 0x23c420817d05c6 0x210604f88bf127e 0x240a49fcce908b9) (w 0x26e445e48a7914e 0x3b5c19a4947918a 0x28742a346598cb2 0x3b5c0c98330929f)) (q (w 0x254609a88e10262 0xfa24aac8e10672 0x36fc6cd495985da 0x25540768169049a) (w 0x254436a895111c2 0x9bc135800c92a3 0x9ae1768808801b 0x9be6d98a0b031d)))) (q (q (q (w 0x3c724aac28309d1 0x16fa4aec58f0ab2 0x163c3cb810b1d86 0x23ac25688f68b7f) (w 0x2586085889c92bf 0x25ae45986571161 0x15024b7cf331155 0x1c421d5c53d0756)) (q (w 0x68c36647119856 0x22c4623888a8d9b 0x13ec58749719166 0x223414186b492e7) (w 0x25d656189b48d6b 0x22324bccac31f25 0x1ee431a497d988e 0x23144be88c69303))) (q (q (w 0x15d620e857492fb 0x19a4c2c9571155 0x18ac29749878506 0x20724c6c4c31317) (w 0x128c4b9498f8232 0x32ec44c8b63112a 0x209c44c8b63112a 0x2656251895692e7)) (q (w 0x59a4ccc8271976 0x2696079899f8f3a 0x5324d7c33f0e1d 0x26520a6c89912e6) (w 0x209c0a6889502de 0x13c3df414d900e 0x1b0419489ab050e 0x46428285030292))))))) (q (q (q (q (q (q (w 0x225c0e8888b131e 0xf543b3888f108a 0x52603d81dd0d3e 0x5260a48cbd1119) (w 0x17fc38c82670f99 0xeac396889c850f 0x17642f181f70092 0x264339873d0d2a)) (q (w 0x3fc1a380650332 0x99c1ec86fd05ee 0x2d846368c8103ae 0xa1c3238aed0a3e) (w 0x22644478845112e 0x5242ff87a10d5a 0x266444a8bdf003e 0x324c40380dd104e))) (q (q (w 0x128c44983d50eae 0x52a04cc14d00f6 0x18c417e80fb00ca 0x222c19f811910ba) (w 0x223c42288970132 0x5242ff86c30e32 0x3744138bdf003e 0xf543ab8c93100e)) (q (w 0x53403d84a31126 0x58c0468cda80cb 0x5844d7888b02ce 0x36403287e51cc6) (w 0x2f7c649801f0292 0x1ec25183d50eae 0x196413814d1126 0x211444b8c15100d)))) (q (q (q (w 0x140c4d5807b003e 0x744445898f0232 0x324c5ef8065111a 0x224c1ea87570ece) (w 0x53403d88270946 0x13cc237862080cb 0x226423b8b468133 0x266444a80650a22)) (q (w 0x3ee049816080cb 0x55a07fcbc71039 0x5520a4c38507ea 0x2cc42a8814908f2) (w 0x26aa0a5c1270a26 0x3740aa810f1802 0x1d9c187848b003e 0x1ec1ea84390eae))) (q (q (w 0x225c22f84c708f2 0x224c40384a3108a 0x7e03288990296 0x324c06ec7530a85) (w 0x364079807b029b 0xbde2cd85b2850f 0x1ec31383ed1136 0xb40b082610f3a)) (q (w 0x104c0b380930056 0x154400f8b170fca 0x52c4498cb1050e 0x52425180651132) (w 0x22645988551003e 0x7e032852300ca 0xe1448084c70859 0x1b8422783eb15ce))))) (q (q (q (q (w 0x5bc44a42878fa2 0x226461989bd104e 0x228425f8bba85fb 0x1f941b38e2d1e6a) (w 0x13ec0bd8179111a 0x17ac3e08c3c861f 0x320400085ff06ca 0x37a40328b63007e)) (q (w 0x1f9438f8cc91aba 0x209c0b6816b111a 0xdec18788950a46 0x226440382fd06f2) (w 0x2c5c03285ae85fb 0x209c0b788950afa 0xc3e40382fd1132 0xd941b381731c59))) (q (q (w 0x2c5c00f85ae8653 0x22340bd889501a6 0x201c17e88990652 0x19744b2430f861e) (w 0x5e444a854f0ce2 0xc3c3f282fd100e 0x32cc44642fd86ca 0xbf618787e505fa)) (q (w 0x1eda187c1eb1901 0x9e426143298792 0xdee21884bc868f 0x37a2216c4310985) (w 0x2264792801f06ba 0x104c0d2445f8306 0x1f942f688710aa2 0x69644d88a108be)))) (q (q (q (w 0x2fe403f8ddd0821 0x3843a2875702ce 0xe3402183d501b2 0x330c73d83a300f6) (w 0x201c44c8845112e 0x226c0d288930946 0x10843d140e18bd6 0x224c07083d50e8a)) (q (w 0x22640a5845f0fca 0x1ec3ab877681c3 0x36465880f307aa 0x214438816702ca) (w 0x1f9425180e100fe 0x1da444d40e188be 0x38607080d28297 0x12320a5c7470295))) (q (q (w 0x59c06c848b17ba 0x1d5c0a5807f0102 0x211444b83d50e8a 0x55c03d8cb10026) (w 0x2bb449683dd07ea 0x117c3f284a3099a 0x224c0708f650826 0x20606988990572)) (q (w 0x1a8a070c5130149 0xc920a5c8ab1e56 0x21439a41a58646 0x232c118883e8573) (w 0xc8e0bd82d48463 0x24621eec4390f51 0x163a22fc8b70d9e 0x20fa23cc58512b6)))))) (q (q (q (q (q (w 0x123635186c5114e 0x46442e833f1ea5 0x23cc41d88c71166 0x140e1768818898f) (w 0x180a356c33f0e85 0x34445e46c393f2 0x1b865d388ea81a3 0x76164801d058d)) (q (w 0x1cb647e817b1031 0x13a23b4c4ad0cfd 0xa0c408881d182e 0xd9417e82e31012) (w 0x205c16a8a57013e 0x53414188a88eef 0x12bc45547b789d2 0x1c045fd87b71d52))) (q (q (w 0x74417e80e303ba 0x146404e8777013e 0x5323dfc4fb0a46 0x5ec73648718206) (w 0x46c62f48a78bbe 0x1d9c247845308ea 0xf5447c88590eae 0x12c425488eb0872)) (q (w 0x146404e8777095e 0x229a08dc52309f6 0x2743bb811b01ba 0x148c3df84fb0a32) (w 0x23f42f58d128237 0x23ac21c86270c02 0x344408d80fd1776 0x13ec28c809d0eee)))) (q (q (q (w 0x46e78085230f7e 0x369478f8ac31365 0xb5445f859708a7 0x2b6a2cbc11b0a46) (w 0x212c14184e901b2 0x3c7c56189cf14ae 0x14946d2845d0a4e 0x1dde1b282e30a32)) (q (w 0x59c3dfcbd91369 0x30a43df48a79a2e 0x149c29188a715b6 0x14642928da508ba) (w 0x46c04f82fd0eee 0x205c0bc87f48a4b 0xf401d452791f6 0x14940918d4b00a6))) (q (q (w 0x36941b287770a4e 0x27c17e811b0a46 0x149e2218b9e8a4b 0x25d23bbc0ed19ed) (w 0xbb414185271b4a 0x3ad417e452782f6 0x5f47808d110a4e 0x46c29282d50b2e)) (q (w 0x5ec26a411b8a46 0x5f472a88be82fb 0x1f2c462417d85aa 0x13ec21c86270c02) (w 0x35742518ae9013a 0x16c44cd816b0fd2 0x14dc461882b1016 0x135608d817d0a3e))))) (q (q (q (q (w 0x18b423a880116b1 0x39407380e30ad6 0x5343b7852f0ece 0x1f0c1d1843907aa) (w 0x8c42a984a30c8e 0x162c0be86f9080e 0x2072292c2bf013a 0x1eb407f4527821e)) (q (w 0x397460740ff8116 0x200c2938c988b2f 0x165c04580ff02da 0x27429282fd1e8a) (w 0x162c2be83bf1bd2 0x15f4574849502fa 0x12542c589bd14fa 0x146c288851f09aa))) (q (q (w 0x3fe08d84fb02fa 0x27440e8c170299 0x13ec2be84a315d2 0x40c10d44d58a3e) (w 0x40e08c80e30ec2 0x1eda10dc9c909a9 0x2740e882f501c6 0x1c7c2518ae911ee)) (q (w 0x86c47788110afa 0x144407f809f05fa 0x5ac408421b8a3e 0x1f9a26ac7ef1062) (w 0xbf404e81d10206 0x38c2081c16b013e 0x1fd4081851b8632 0x147c07f84fb02d6)))) (q (q (q (w 0x40e08d851109aa 0x46c41b851f0a35 0x21c4274451b8206 0x744414828301c6) (w 0xbf4081851b013a 0x86c26a80ff013e 0x2022081c11b0a22 0x1ffc04e81d1131e)) (q (w 0x86c26a81030512 0x144407f811b09f6 0xd9417184e88207 0x135604f82fd0437) (w 0xe7c1b580fd1775 0x20a40b3807f011e 0x20b441a89d901da 0xa0c26a451b82de))) (q (q (w 0x4d406c84d59052 0x1ce4045816502ce 0x27c17e8ac30a36 0x9d45ce451b82de) (w 0x74407184d48a4b 0x13ec0b7851b013a 0x46c081809f05fa 0xa0c10d44d581fe)) (q (w 0x74407188ab0437 0x3fc04f82fd013a 0x26d228dc10309aa 0x162e5618f39142a) (w 0x245c2cbc5eb1591 0x26d40b1810f019a 0x162c4758ac30eee 0xe7c23d836a8b63)))))))) (q (q (q (q (q (q (q (w 0x234447c809f05fa 0x9c40ea8368873f 0x1746c580d9073e 0x22c0b28167021e) (w 0x135428d8ac30b62 0x46c081809f09f6 0x259c5dd41d581fe 0xd9413a8eb70626)) (q (w 0x754013881306ce 0x46c08184fb1992 0x380476741d581fe 0x40e08d810303aa) (w 0x20e208dc4f10b31 0x5d647e88c502ea 0x15cc2bf85b31189 0x27ac3a2859b00d2))) (q (q (w 0x39cc0ee83d507da 0x15ec3f4842110ea 0xac016802900fe 0xfb213ac08d1aea) (w 0x292419984ff1cfe 0xac01680050272 0x23141a987e90842 0x39cc03f888d0e6a)) (q (w 0xc4e6ba8875011a 0x231c18986551179 0x1fa4210807f06a6 0xbdc1f64313811a) (w 0x223439a88c50626 0x39cc015802d00fe 0x1fa42108d7510ea 0x1bb213ac275011a)))) (q (q (q (w 0x1e8405d853d0bb2 0x22ec3a385ff118a 0x10846bb8003104a 0x10342dc87ca8177) (w 0x1e843a2823d0a7a 0x7742ff83d513d6 0x1fa421088751ce6 0x35d413a89b30116)) (q (w 0x1cd446242f780fe 0x39cc05d888d05ee 0x22c02d80590fd2 0x35d443a82751366) (w 0x18ac51b40bb80fe 0x226c2ce894d1906 0x15143b9893d0bd6 0x9d645082fd09f6))) (q (q (w 0xedc3d580c70dcd 0x1afc7c140c78c6e 0x217c1b183351ac6 0x228444a81d305c6) (w 0xbf4251887315d2 0xa6c349862b0c72 0x158c44c80c7076e 0x113c27a84fb15c2)) (q (w 0x10745f8848883a7 0x144444a42f785fa 0x74c307838705ee 0x13d42af84fb0786) (w 0x113c54041d3889e 0x74a17bc899018e 0x1a343ea88470f9e 0xa6c2278ae110e6))))) (q (q (q (q (w 0xc4e44c80c7076e 0xd4e44c8139018d 0x128c2cc827503a5 0x1b4c3468ad90062) (w 0x144444a88990dce 0xc622786070626 0xc442386bf1271 0x226406383b70536)) (q (w 0x2252018c2f706a6 0xe742b187650aea 0xbf425083870732 0xf0c018844f1132) (w 0x3cc34684a30fa2 0x74c099884683a7 0x113c3e884f500be 0x74e315834680bf))) (q (q (w 0x225427d82fd07f1 0x9d644c805f15aa 0x53c0628137108d 0x24842c985630ba2) (w 0x17c13a868d0c1e 0xbf44ab40318062 0x7e00f88950946 0x17e21a846d0ced)) (q (w 0x24404987811369 0xbf44ab8894829f 0xbde3d8854284eb 0x209a189c33d1eed) (w 0x13ec6ce85010f4a 0x26121a3c547103a 0x4ba1a9c8ab1e66 0x14b445f43998602)))) (q (q (q (w 0xede43182ed0872 0xf521adc2ef06b5 0x4dc42544358eaa 0x12b42fe447b8266) (w 0x247a26ac2ef0913 0x13ec6ad451b81ee 0x157e54b88a28a8b 0x15d645f86c51195)) (q (w 0x15642a182831bf1 0x164e3a5872b1096 0x232a2ccc507109d 0x2a52019c80b0066) (w 0x1f9444988270a02 0x222414e45b1912a 0x183e22e80a48c0f 0x33ca316c9c91875))) (q (q (w 0x120639881dd0902 0x26721c2c9c90709 0x272428a46379392 0x18e64e48ae88a2b) (w 0x3a32ac9c915d9 0x2724004400f9392 0x1a364e48b728013 0x2fd2349c9c910e5)) (q (w 0x272430f46bf9392 0x1b4e4e48c188c3f 0x297a37cc9c91949 0x27243ec47559392) (w 0x1dce4e48de88ec3 0x3a0a3c0c9c91b71 0x27241e947ab9392 0x1eb64e48e9687a7)))))) (q (q (q (q (q (w 0x1ada373c9c90dcd 0x27247b246b79392 0x179e4e485e68f6f 0x27523b2c9c90ec9) (w 0x272456047bf9392 0x1f664e48e7a8fab 0x20f23fac9c91985 0x27242be48179392)) (q (w 0x20964e48b168afb 0x1102414c9c91789 0x272471844419392 0x11364e4844c906f) (w 0x3a1241ec9c912c5 0x272423b48719392 0x186e4e4861a88ef 0x1d42439c9c9138d))) (q (q (w 0x272438e47519392 0x1f64e4807c8e3b 0x10a2271c9c909c5 0x272414544299392) (w 0x70e4e481c28517 0x91238fc9c90e3d 0x272400642459392 0x5264e48148801b)) (q (w 0x31a143c9c9050d 0x272456a40c79392 0xa9607182a490eb 0x2f2c4da8de31d89) (w 0x1fc0488093011e 0x24647f83d50e8a 0x3147548a110a71 0x22542b3816701b2)))) (q (q (q (w 0x26a476688ab013e 0xd9c2a1826d04d2 0x592134c06f0122 0x2465fd82690122) (w 0x9e4245843104ed 0x38c1ea84e90eae 0x222627d86fe84d3 0x69c18587ad05b1)) (q (w 0x58410081e28f5b 0x2266452837306de 0x2a62461c0e31019 0xbde17b837106e6) (w 0x23341b8836d0869 0xdcc1b68a6491df 0x185c13c833091f7 0x150c0f187b103ee))) (q (q (w 0x1b5e10e86d69203 0x2034416816d17a9 0x27ac11f807f19a6 0x6e447d878d0e42) (w 0x22e412f85eb11a6 0x327c468478d90ee 0x13ec284480d8826 0x1fac2d78825107a)) (q (w 0x1044493808511a2 0xdbc1b6858f134e 0xdbc3c688d51202 0x142643b837106e6) (w 0x1fac2be86530aa1 0x102404288d10826 0x163c4d38411124e 0x21dc0e8836f06da))))) (q (q (q (q (w 0x2d7424e45098a12 0xf544d387670822 0xdbc1b688cf0b1e 0x2034204478d86e2) (w 0x23ec3c58745124e 0x1e3406384d911a6 0x21dc15f836f06da 0xbdc284889911aa)) (q (w 0x10d217bc509114a 0x23341b8836d1186 0x17b40ed42f785ee 0x1e5c2c184090bea) (w 0x150c2c78ad1134e 0xbdc1b9836f06da 0x76e17b85ef11a6 0xdbc1b686090821))) (q (q (w 0x36407a88ee85ef 0x223c17b807f02ce 0x2e342f341db83b6 0x19ac2a642f78f5a) (w 0x53431583ce86db 0x2eba1b7c7a909d2 0x3c7c4d943718ee6 0x1e1432843739e8a)) (q (w 0x393c1b943cf9056 0xf3e1e483ce86e7 0x8041e785d90215 0x265c680088217) (w 0x5a21e7c3071175 0x17be0798509811a 0xaa434c45f58272 0x13a41f4825904aa)))) (q (q (q (w 0x5ec17687750802 0x2d4431c425583b6 0x18260b6885c84b3 0xd343c2c85f152d) (w 0x2240438688869b 0xacc1ee478b83b6 0x1efc2a742a98552 0x1bfc28885fa8567)) (q (w 0x1eb400443dd8b5e 0x9e431584b68013 0x1274110875a8f1b 0x76c5ac84c50822) (w 0x63457188608443 0x15c447144c5830e 0xd0625783408ae3 0x123a3adc7ab0661))) (q (q (w 0x1b02247c657058a 0xbb430447ad92d2 0x1a0c29c831a8fd7 0x20360dc82a48a73) (w 0x7f2416cbe9106d 0x76c34a41fd83b6 0x1a5e0ed86968d2b 0x142a3b6c1db0ed9)) (q (w 0x76c1bb450b83b6 0x1ca60ed872886ef 0x1cba41ec1db13f9 0x76c344472f83b6) (w 0x18660ed86188d13 0x16a243bc1db1a11 0x76c08e45a983b6 0x223e0ed8ab0823b))))))) (q (q (q (q (q (q (w 0xa9a1f1c1db07c5 0x76c19042a783b6 0x11c60ed84708643 0x2f0220bc1db082d) (w 0x76c61c489983b6 0xbee0ed82fa914b 0xdaa200c1db0801 0x76c0f9436b83b6)) (q (w 0x14bc0e984e883b7 0x7ce04f8a1083a7 0xdca307c60f1af5 0x21d45114373813e) (w 0x109e0d3842690eb 0xfa45cc09f1769 0x2c01d403f8342 0x68622784f48077))) (q (q (w 0x13d633f8843145d 0x230e2b184ff06a9 0x97612e80850479 0xa5c25388c905b5) (w 0x186433d8470894f 0x208a242c0e5090a 0x1bf43d081e50676 0x208e2ff83ed07b2)) (q (w 0x13a41ea860d1495 0x183617a80e301aa 0xdea464c0eb040d 0xdee4a68bf90c56) (w 0xc9a102c3cd0409 0x231a193c3250096 0x5e440c48cd95e2 0x179430d48cf8fee)))) (q (q (q (w 0x7ac79a86a50866 0xc5400848d186ca 0x234e3448690862b 0x1a7c75483510649) (w 0xa0c2a181dd1352 0x238e083895c91ab 0xf62477c5111215 0xeb436c48fb85c6)) (q (w 0x2e6c1af89c3055e 0x1cba36cc7190ee2 0xf8435149019856 0xf543a28415081a) (w 0x14f411486d887c3 0x6bc11f44158a96 0x31c02d81948a7b 0x1a2c43c8f0109f2))) (q (q (w 0x2854227809f024e 0x2b0c50a8b4a922f 0x29448587b2923f 0x5bc700891f1243) (w 0x130c48b860e923f 0x7cc1ae849702e6 0x36941b28f010f66 0x5cc3d94917923e)) (q (w 0x24b6081891f86ca 0x3cd471d4917922e 0x359249cce451992 0x3cd466485e71dc2) (w 0x24e648b8e451272 0x369479a8e5702c9 0x86c07e892a927b 0xbf43778431053e))))) (q (q (q (q (w 0x3f62ff8771013e 0x215c07e853b1c55 0x3a0449e810f024e 0x36946648f1f0ec2) (w 0x24e47228ac31e6a 0x332459640fd922e 0x5bc48b8e451e6a 0x352c5ec40fd81fa)) (q (w 0x57424d453b82ce 0x109c23e84490992 0x3cd45378367045e 0x23446f2415d9b4a) (w 0xea0aec0a502ba 0x1e74117c31500ae 0x369479a815d084f 0x245c07e8e010a76))) (q (q (w 0xecc18a415d82f2 0x14ec0ae812710f2 0x3f607e8e011b4a 0x57615d82b50985) (w 0x9e29b80271c01 0x10644968f35084d 0xfc429d8da50a6e 0x8ba0bcc0fd004e)) (q (w 0xfc429d8da51382 0x8be07e80271e6a 0x1dc18a878106c9 0x132434980d7126a) (w 0x5e40528f35045e 0xfc46d285370832 0x29448f80fd004e 0x14dc07e841902f2)))) (q (q (q (w 0x1de1448812804f 0xea07ecda512f1 0x5943bb8053007a 0x248201ec36502c6) (w 0x23f42f5879d0866 0x1fc1b382530e6a 0x26d4453809302c2 0x27c17e81270246)) (q (w 0xf401380fd1b4a 0x2c544da403d804e 0x2b0c18e89d91b16 0x18f424b8cfc82f3) (w 0x9c45586e1073e 0x68c020827103e6 0x1dc419816b0fe2 0x3bac1b241a3804e))) (q (q (w 0x2b0c0d18cc906ce 0x15400581790b16 0x22c0b380d902ca 0xf4419816b0fe2) (w 0xec20d1c02700ee 0x32e06682070196 0x32c4c3859711fd 0x58c04780cd02c2)) (q (w 0x68c3bb89b502ce 0x162c0bc88ab0dc2 0x20cc0b587f11586 0x1dc04f82fd007a) (w 0x194c12c403d804e 0x68e01e80cb8afa 0x1fd2103c7d902ad 0xad6289822f8c46)))))) (q (q (q (q (q (w 0x35215dc2f50cfd 0x20fc18ac68d0c56 0x132c266863907e6 0x9121cfc82d0946) (w 0xe7c2a781038206 0xf404f82fd105a 0x154a1cfc02700ee 0xc52081c54f0206)) (q (w 0x18e43fe882d07e6 0x40c25184cb099a 0xbf4081c39f02d6 0x1dc0d1803d013e) (w 0x13341094315804e 0xf418a80d3046e 0x67c3d941a38346 0x396c6d284cd11c2))) (q (q (w 0x154c15a80e0862b 0xbf408183150a9e 0xf40138077013e 0xf406581a302c2) (w 0xf612c854e804f 0x6e427a80d90595 0x40e6a1873081c3 0x23fc4558a1b03b9)) (q (w 0x127c46b84a08347 0x232c0bb87fc84b3 0x13342cd885f0ede 0xac51e85b30512) (w 0x128c0138167011a 0xad6079839d177e 0x96415a8a770c39 0xad61ce80f3000e)))) (q (q (q (w 0x58c0928abd0175 0x3cc003802702ce 0x231c21089b0862b 0x1fc45187e9117a) (w 0x1f843fc439f9ce6 0xe7c0bb87e70fde 0x24c14481611ce6 0x2b0c0b38a3d00fe)) (q (w 0xe7e18a80f3004e 0x128422785eb021e 0x58c15a80f3073a 0x192c0b142b581e6) (w 0x3cc24c854f0763 0x18e4287879c8767 0x7dc08a85508833 0x27ac20c8e73047a))) (q (q (w 0x28f431c807f03ba 0x1e7c6c64419804e 0xac03f80f308ae 0x39cc53d809302c2) (w 0x10640ee89eb01e6 0xb41d9809302c2 0xad4013808d147a 0x5ac415402b8f3a)) (q (w 0x59a016c4950fd2 0x1f9a015c0f30056 0xbb477e82c7063e 0x24e384823902ee) (w 0x1cd458681771189 0xbf42408093047e 0x1c044f585ff0e32 0x7dc2eb409383ba))))) (q (q (q (q (w 0x43c11e84ff073e 0xd5c0b1807f1852 0x7744f5809302ce 0x1f4418a83f3056a) (w 0xa244c8842f07d6 0x3cc12281611ce6 0x2b0c0138a3d0056 0x2b0c51e8d67105a)) (q (w 0x57a015c02701e6 0x49c181873902da 0xac0138b23026e 0x1ab417e4093942a) (w 0x2364181847b0e72 0x9c0878137024e 0x24c2278a150056 0x66c0b68eb68473))) (q (q (w 0x1ce40cec19f033a 0x12520cfca150056 0x1fa20cfc19f1e72 0x26cc144816b1e72) (w 0xac013819f1056 0x52438e416b942a 0x8e40b585131662 0x26ca049c093088e)) (q (w 0xac01389b50646 0x28f20b5c093142a 0xefc051419f9e72 0x9c0cf816a8473) (w 0x42c46340938126 0x67e013817c82d7 0x2bc42b424581fa 0x9c2298da502f6)))) (q (q (q (w 0x9140cf80930056 0x9c51e819f1e3e 0x153c11780a4815f 0xb4144422f8c72) (w 0x8be013822f048b 0x228a122c0270489 0x81a15ac7e702ee 0x26ca039c12300e6)) (q (w 0x1554088807317a6 0xac01385211b4a 0x57a039c245106e 0x9c4d9801102ee) (w 0x8ba088cda50056 0x352c02981570a42 0x91403981110246 0x126a039c0af0126))) (q (q (w 0x32c05740938762 0xd444aa407380e6 0x33422e40af8e86 0x94c12881608223) (w 0x15cc51f8410840f 0x91634c872e845f 0xbf406c832f09d1 0xbb4039816301ea)) (q (w 0x2ec0b180f505fa 0x4d40b280590512 0x16603989d9004e 0x1cc4ec8c371365) (w 0x2af2128c02b004e 0x1cc4ec89b30c5a 0x164128802b004e 0x114a02cc19f0057))))))))) (q (q (q (q (q (q (q (q (w 0xb5451e80fd02f6 0x9e013802b00b2 0x584015c25510ad 0x27640c2871712a2) (w 0x1ce5bb8aba80b3 0x211c1f880d900b1 0x27640c880731d6a 0x16678f8d5901e6)) (q (w 0x114c72b8dd306c9 0x3c7c0b2819100b2 0x2764092817901e6 0x31c49040599ab2) (w 0x211c39d82f512aa 0xd9a0cac1951096 0x3640ca821b11a2 0x212c75a884714ba))) (q (q (w 0x65678f8ac31b4a 0x14439b822700d9 0x1aac34b81ff0796 0xf8420080df01b6) (w 0x9c1b583f107aa 0x3ad442380970282 0x369478f81850e2e 0x23c42b81611586)) (q (w 0x59c087812700fe 0x3c7c425819502c6 0x2972028cac31b4a 0x59c34580d90056) (w 0xae6d281850e2e 0x1b6395825f0e69 0x3694036807f0055 0x144015845280db)))) (q (q (q (w 0x3c7c6d28eb5108e 0xe94207402b9586 0x97c20e89571046 0x1fc1ea87450a1a) (w 0x58403685790056 0x6144258847004e 0x369478f805108a6 0xb2a015ceb51586)) (q (w 0x1dd406c870112da 0xfc40b381dd05da 0x144229802b011e 0x3f478f88470322) (w 0x16475a8ac31b4a 0x128c4ab8a9c8057 0x14617180270cd2 0x103a02cc5e30aed))) (q (q (w 0x10744ab806d9086 0xf543a28027117e 0x1c9434d8542812f 0x37e5c8883a81b7) (w 0x38fa07ec8791725 0x3b940a941858052 0x2ec40908163017a 0x59205ec0270a6e)) (q (w 0x3aea0a9c163030a 0x7ac139877907be 0x28658580a10146 0x234050802502cd) (w 0x5340a981230e96 0x38c05e80fd11e6 0x274585809f113a 0x206c29b80271762))))) (q (q (q (q (w 0x2632012cb0b06ca 0x13a448e82790c1a 0x227407182e31c3e 0x9403a8365013e) (w 0xf543ab852d0862 0x27429b881b1762 0x9c585809f113a 0x1a8c012c0df141e)) (q (w 0x126a03ac8f30a02 0x255a050c45101da 0x27bc75d40a3804a 0x12fc48e86e91d12) (w 0x255a05ec0a31036 0x37e01285371762 0x13dc0d086e900c1 0x2efc3a58d5b09f6))) (q (q (w 0x128c09c85ff0ee2 0x9404f813b0146 0x18605e85f101be 0x3494166810112ad) (w 0x245406381b90506 0x27c44e80250ac6 0x18445980df1036 0x2f40b081dd0e02)) (q (w 0xfb412b8f768147 0xbc417386690b36 0x3641418ea905c6 0x1d2c09b86df0342) (w 0x128c27d80a1177e 0x15e44e1841d1ab6 0x1d143d787010146 0xf542a381dd0ee2)))) (q (q (q (w 0x9448488650bfe 0x191c40d809f113a 0x22cc06f80bd02c2 0x48c01d406180c2) (w 0x20ec20e80748077 0x1ae203ac0610076 0x23cc051c5ff0ee2 0x1b2030c02500c2)) (q (w 0x21420f84b901e6 0xac6d287f90e96 0x3cd403a80611076 0x14dc06f83d50e8a) (w 0x18605e81611036 0x18448e80250925 0x18640d809f113a 0x1eec31982ad09d1))) (q (q (w 0x6c32b406d8e52 0x1340f140198032 0x784503401b8096 0x13610581608097) (w 0x145203ac38d0ae1 0x2f637f887d0b56 0xdba06fc2e30c05 0x9e407441018506)) (q (w 0x3a60dc81e9059a 0x4ee44986271135 0x2e6a0a9c33d1461 0x14644194185867a) (w 0xf5421181d2832b 0x68602188c4833f 0x10a0e9c2ed04d1 0x1d4c4a441e181c6)))))) (q (q (q (q (q (w 0x4ee09d854301c6 0x2f0a0f5c43306cd 0x12b44af891d0792 0x82e4fa827483ff) (w 0x10d2113c3091309 0x10744404251887a 0x95647b8919123a 0x10745fc838d0159)) (q (w 0x72056c8f71232 0x1a5c3c1401d9e86 0x97c11f42698aba 0x1a8c1ff840a84e7) (w 0xb9e18086088513 0x22aa178c5eb00f9 0xc5645b8a5b0bfa 0xc7e20e86d90a95))) (q (q (w 0x1502197cb811b41 0x202a1cfc56b0ada 0x1a5437143b18876 0xc7e3d0831e8767) (w 0xcf419d82650039 0x1c640c2831e8797 0xc7e74e8956830b 0x209c19f840707d1)) (q (w 0x15b45ba43df8102 0xf2c1ad43e18ad6 0xc566a883148797 0x19c21f5c1871ee1) (w 0x26aa1f8c51108ee 0x13d21f9c8eb1d8a 0x1e7c37d81af05c6 0xffe28d8ac9086e)))) (q (q (q (w 0x1e8425a84bb0ed9 0x2de425a876c880f 0xf8420e89571ab6 0xbbc28683ca8823) (w 0x218444d82830b1a 0x26a42ff8719120a 0x8a40dd43cb8a86 0xbfc1a78df10a96)) (q (w 0x20640ddc59d05f2 0xbe618088151002 0xe9439742ff8b6a 0x1c3c0dd8a968833) (w 0x1dcc59887c28377 0x65220fc5230c5a 0xd416f41958a22 0x3de07b85ac806b))) (q (q (w 0xf543b385010511 0x1a643de846a8513 0x93e251824e85bf 0x270a211c4a30cfd) (w 0x3dc01a4427895a 0x255c20387c6806b 0x2d343b240f78bfe 0x17e447b4407889e)) (q (w 0x54469644339232 0x9941af443d9d76 0xc2c147435f85d6 0x111e2678c5a851f) (w 0x1dfa224c61f0179 0xfdc43444518622 0x141c30f81b287ef 0x105437e4453889e))))) (q (q (q (q (w 0x301a20ac5ff0f42 0x115e5d0884f0862 0x34942c2859b00a1 0x26a40c3818d10c2) (w 0x1f5222ec54315a2 0x20ea235c54f1aba 0x2440b0447d8402 0x262401281a28927)) (q (w 0x126631587a88347 0x1f52250c60d1011 0x10a6235842909a6 0x166c235c3870b65) (w 0x8fc33e8573035e 0x10ba25accff0fce 0x23fa25dc5511662 0x18447f4025804a))) (q (q (w 0x96c12b85a880c3 0x6360c6826884b7 0x7f2134c4271dc5 0xa1413e88e30726) (w 0x25c4166896b0b42 0x222c45888ad0372 0x150c56889a91166 0x13262e584d0884f)) (q (w 0x27c291890b1621 0x22c42fc88a88997 0x1f9a06ec0dd099f 0x22da268c8b1016a) (w 0xaee45888090576 0x13d607386791679 0x43c0b183d106c9 0x2a9c2e043d1930e)))) (q (q (q (w 0x13ec26f84e10f52 0x349226fc5470f2a 0x4743b544e197f6 0x33c0f944f7967a) (w 0x359227fc68310d2 0x13ec4df8a8518da 0x3dc6ad84a3116e 0x22b44588985083a)) (q (w 0x1cea287c3d51346 0x1c6a28acb4f1ace 0x10746ad838d07c2 0x1caa252c4ab094a) (w 0x255c2518a150a66 0x356c27d8b830ae2 0x17b40b081b912ae 0x268c380850f09c2))) (q (q (w 0x143e2da83d503ba 0x3640b18d6714e1 0x5841b282e309d2 0x77438084e11a86) (w 0x27c28788ab0506 0x212c0dc84e08a1f 0x12b44ab45218e56 0x13846a1811e8a5b)) (q (w 0x22ac0ee8701013e 0x58c0668ac88a67 0x1c044d2852101da 0x35444c2453b83ba) (w 0x13841218ea88a97 0x774380809f0a96 0x3cac636803a8487 0x90c10d8d5b09f6))))))) (q (q (q (q (q (q (w 0x58429d8bc901b2 0x143c1ea89a30bda 0x90e20e848c8077 0x356c246c4fb123d) (w 0x138229dc3d51346 0x1c0404f88a9149a 0x1e04290455583ba 0x13ec1b28121137e)) (q (w 0x27c08785f3068e 0x77438083d50ece 0x40426741218aaa 0x10e4090816301b2) (w 0x17b40b0853b0aaa 0x40601083d50eae 0xa0c270836f04d1 0x3642aa84cf0872))) (q (q (w 0x4042f68bc902c2 0xf544d18757013e 0xec01081dd0e02 0xee2f585330a1e) (w 0x238439584e71005 0xf440b08e6b0a2a 0x1840ee87010a96 0x91c0b341018076)) (q (w 0x17c410d80d906ce 0xec6f18101044e 0x1cec2738a5c8203 0x2bba090c4370e56) (w 0x255c251812101da 0x36410d412191c2 0xf440b081211792 0x1840ee87010a96)))) (q (q (q (w 0x8429682548243 0x40601d81010242 0x2c82090c3d102c1 0x89e32381b30862) (w 0x18ac33b832f0c15 0xddc3a487b9044e 0x250422b83a3107a 0x10746ad84a308d2)) (q (w 0x1d144568595130a 0x150c3d883d51346 0x89e23f85470f2a 0x10c42ac8a930365) (w 0x285473585930e56 0xe1c21e424791c2 0x1ccc37489ef0b92 0x10742518a85048e))) (q (q (w 0x5842a187b112ae 0x1c04113828307a2 0xec030810103ba 0xf3400c82508203) (w 0x356c25584850cf6 0x10741c68bc30496 0x1d1445688b1130a 0x2b4426283d51346)) (q (w 0x121410d42478a86 0x255c20e83e11ab6 0x1e841ea89a30e8a 0x8426282470bfe) (w 0x150c56880610202 0x41c32f41018076 0x28cc0b08d430402 0x27c455809111fa))))) (q (q (q (q (w 0x4042a3879500c2 0xf444d641018076 0x1fc25a8160820f 0x212c0b28b571e72) (w 0x30fa128ca1508f6 0x22a40a58361136e 0xf543a28bbf04a2 0x17fc3d081dd13d6)) (q (w 0x261420e84a306a6 0x41c030414b80c2 0xec0a581dd0e02 0x24409041018202) (w 0x77438081011156 0xfb201dc03b00c2 0x162c2f6837d1246 0x40621d88128123))) (q (q (w 0x244090c021071a 0x149439f409191fa 0x5847668d4301c2 0x2942f6890b137e) (w 0x24409088fd013e 0x14ec481893711fa 0x1d5c4f5870115a2 0xec1ea81dd0a86)) (q (w 0x130c24b87b28123 0x3862278a1503e6 0x4863ac87011019 0x52e27f8f810d49) (w 0x63407380e90869 0xe340f482ab059e 0x77438085b50372 0x242074c54315a2)))) (q (q (q (w 0x2462f5803b0296 0x158c0ad854515cd 0x255a0a5c0c7089e 0x43d9415b92ce) (w 0xec04881eb03e7 0x24628c891e8077 0xd9a128c8890d45 0x26fc1b28173061e)) (q (w 0x225420e86a309f6 0x9d201dc09f0076 0x9845924173995e 0x9a63ee8839010a) (w 0x21a2187c4310365 0x78a197c6831ece 0x1ec430b84310d52 0x21d42a741e38a86))) (q (q (w 0x188c41443478a22 0x19fc25185530a9e 0xd1c29b807705ea 0x364049854e86a7) (w 0x22dc416821b0f7e 0x328c4c886d28127 0x3aa4065882d01b2 0x24c17a83531162)) (q (w 0x14dc03b81dd0e02 0x19b42e3809880ef 0x24e288854f08ee 0x6e42708e070981) (w 0x1d5c2aa8439013e 0x2660ee870107aa 0x24641a9c4b30c19 0x58404980991032)))))) (q (q (q (q (q (w 0x1de03b80210bda 0x2942f6803d0425 0x13ca01ec07701c2 0x336459b846f0992) (w 0x4cc28b829d070a 0x23bc2a78b310c6e 0xdaa049c09f0a22 0x38c0c680898112)) (q (w 0x22dc40f82ab059e 0x161c0f4856b145e 0xe342f681610372 0x7742a1870115a2) (w 0x1eea04cc0210b6a 0x3774319840b1132 0x1304152801508ce 0x1c042d2810d0212))) (q (q (w 0x1dbc35e87570ece 0x3541ea81dd04f6 0x368c07184eb05ea 0x206448c88f11f3e) (w 0x22c441c8861120a 0x8404984cb0132 0xec03b809f007a 0xf4477c84e0802b)) (q (w 0xf626881dd0e02 0x20b41f8862318c5 0x354159882c81ab 0x263c300883a81ab) (w 0x3e642a780d309f6 0x2cd421c84c10946 0x1d5c1f880d50042 0x27c2a18ad107aa)))) (q (q (q (w 0x14440638cd481ab 0x3862d7809f0ac6 0xaea06ac0d503e5 0x10ec40d41099f32) (w 0x5406a410d923a 0x138c14540158076 0x12ec31280588267 0x1662148511068e)) (q (w 0x32c2a783190515 0x12ea13dceb1099a 0x149c2aa428b98de 0x13ec2f681610836) (w 0x9ec01080590516 0x31aa02cc1330e3e 0x1e9440841338506 0x153c251813b1012))) (q (q (w 0x38c267428b813e 0xee437c429d9012 0xa2c28f8c630bd2 0xf40b089ef0a8e) (w 0xa74141887f0c56 0xfc43ab871f0042 0xf543aa827b03d6 0xec00a803d80b2)) (q (w 0x1662ce8586802b 0x162145c8b1116e 0x1ff214ec54315a2 0x632152c29d016a) (w 0xaac0f4804301ce 0x9c613881608567 0xae63f38cff0571 0x196a15dc1b909c2))))) (q (q (q (q (w 0xc642a743478bb2 0x302218cc4cd1d62 0x22da1e6c16517c2 0x106e0108f990942) (w 0x5820e2c1c502c1 0x8dc04a41cb8396 0x85e11b8216812b 0x582108c21102c1)) (q (w 0x9b40b041cd839a 0x23e047816084db 0x582126c24d02c1 0x159c0b042498492) (w 0x10ee58481608853 0x58221ecd7502c1 0x1a140b044679b12 0x11de6b6816088df))) (q (q (w 0x58223dcdaf02c1 0x398c0b044979cc2 0x12d675e81608943 0xa8a262c237196d) (w 0x8dc3af42a3846e 0x133e73a81608993 0x582268c237153d 0x28340b044e78daa)) (q (w 0xb5e16b816089ff 0xd5a287cf0d02c1 0x8dc4984357846e 0xf5e11b83d68a2b) (w 0x58228bc2370d39 0x8dc39f451f93a2 0x149611b890c8a43 0x244a293c237121d)))) (q (q (q (w 0x8dc48d4533846e 0x151672d81608a77 0x582109c2370425 0x8dc089409b8136) (w 0x7ee11b81fa8227 0x1a20f7c1ef02c1 0x3b5c0b04069846e 0x9be13781608a97)) (q (w 0x582006c00d02c1 0x21040b045558cb2 0x159e4a881608abb 0x5822c5cea302c1) (w 0x1bc0b0414f829e 0x164e11b892280df 0x5822cbcd6702c1 0x8dc2234035806a))) (q (q (w 0x111e2288160846f 0x5821ffc3ff02c1 0x146c0b043f787ee 0x146e735816088a3) (w 0x2720b0ce8902c1 0x233c47e409d804e 0xb3c4b382b28b5b 0x1c04568828b09c2)) (q (w 0x27401381dd0a86 0x47c2da81b90076 0x5bc04888388517 0xec14588fd1032) (w 0x1d1402c80ac8123 0xf543b8875315a2 0x259c04185ff0a86 0xec04e8027013e)))))))) (q (q (q (q (q (q (q (w 0x24642568e2a80b3 0x47c048805911fa 0x22202cc03b013a 0x7a42b4818d01ce) (w 0xb3c2a18ad10556 0x2260ee87010372 0x353c03f868b1c01 0x77438082ba8123)) (q (w 0xe3430a880882df 0x1384044418d9156 0x1d4c0ee8701031a 0x6e401d809d0a86) (w 0x16408f8edb0b6a 0x6340b7808880b3 0x47c2a187530b6a 0x16b402c803b013a))) (q (q (w 0xdba02cc03b00b2 0x9c41b340898872 0xf543a2809082df 0x5bc1be88cf013a) (w 0x24601d80590926 0x5bc1be848d0db9 0x244249809d04aa 0x3720c6c0590076)) (q (w 0x1fc0b380d90436 0x6340f5841d0a62 0xf543a28493004e 0x16401d809d0122) (w 0x1c041e8841a8123 0x3cdc048418d83ba 0x2462f5805980b2 0x1bca02cc9ad00b1)))) (q (q (q (w 0x212a0a1c0670286 0x34dc345887900b6 0x58c08783c080b7 0x274454814d01b2) (w 0x184013818c8437 0x63601d80590122 0x16e455805b1b21 0x6360c6809103e5)) (q (w 0x16a138c02710d5 0x1840f583d11bc6 0x2440c681dd0e02 0x86a02dc03b00b2) (w 0x9c0f583d112de 0x28740ee870100c2 0x164048818d0a8e 0xea02cc05b0076))) (q (q (w 0xee04f805905fa 0x16600a80270211 0x206403f80e306d5 0x16404c83cd120a) (w 0x1dc04984cb013a 0x47c01d8015004e 0xf401d40158bd6 0x35400ac0150bd6)) (q (w 0xa1c7cb40598076 0x144464f844d1662 0x16202dc03b07e2 0x32c20d4061935a) (w 0x1d140308ba30fce 0x54459803b07aa 0xfc40b40779152 0x32c664877313c6))))) (q (q (q (q (w 0x16bc5d1830d0fce 0x22a403b89ad0002 0xf543a288b300b6 0xfe01d801500b2) (w 0x113402dcaf70975 0x541f88511193e 0x166c08d40778076 0x8bc130867d070e)) (q (w 0x183403d40918ff2 0x15f406584a31036 0xf4448e88f30122 0x13840d780610922) (w 0xf543a285ff0f42 0x16404f81dd0e02 0x1dc01f803b002a 0x122a01fc01503e6))) (q (q (w 0x38c13c862b085a 0x1ec55f84eb0d62 0xf543ab85ff0f82 0x2e8c4d640599036) (w 0xfc445987e71152 0xf40f583d50e8a 0xec00a803f0e3e 0x206c071808880c3)) (q (w 0x184141810711e6 0xc640ee807b0e02 0x1c7c01e81eb07e2 0xfc01d809f002a) (w 0x32c61e8364802b 0x17fc3ae87c10fca 0x228444d859d023e 0xf601d8015013e)))) (q (q (q (w 0x13ec1f88d611125 0x20441380650a9e 0x10ea01fc09f113a 0x9b43d1836900fe) (w 0x38464084211126 0x1d140b7822b0fca 0xf543b3803f0002 0xec00a809f1116)) (q (w 0x601e8f37007a 0x1f9403d80850e8d 0xec38f811f04f6 0x5404f80011136) (w 0x1ec4408892807b 0x1d5413d83f10826 0x444d803b03d6 0x5404f803d113a))) (q (q (w 0xfa01ec5eb0003 0xc466a403f929e 0x1862d7809f0a22 0xf244b083fd0ca1) (w 0x3b1c0308893113a 0x40408827135a 0x27c445803d007e 0x320201fc03b002a)) (q (w 0x178404f86e90d02 0x7ac04f808100ca 0x54000803f007a 0x27407b40018076) (w 0x12445240158ed2 0x8945e180370496 0x1d5c5ba809d05d2 0xfb400a87a10e8a)))))) (q (q (q (q (q (w 0x17fc1ea859d01ee 0x230446288bf083a 0x5201dc001109a 0x22b445588b1083a) (w 0x47a00ac03b05de 0x27201ec2bf069a 0x13a415f803d043e 0xec00a828305de)) (q (w 0x186200ac5b50002 0x10cc1e2847101ca 0xf0c69b88f7015a 0x2741188bc3071a) (w 0x1dc43a28757007a 0x24642ff841d07aa 0x232c481886d1222 0x19fa00ac001002a))) (q (q (w 0x22dc45888ab1aa2 0xee00082bf14b6 0x27ac0fc82570475 0x6e42ce81dd01b6) (w 0x98c19d82de807b 0x16341f487c104ca 0x24dc01fc2ef0bfe 0x1860bd838e8093)) (q (w 0x216447c803d11f9 0x226345817c80ef 0x231445f841d01ed 0xd342da80011182) (w 0x2312048c11f057e 0x228c42688c1007a 0x24404e80610002 0xf62da8015023e)))) (q (q (q (w 0x27401e80771155 0x47c00a85b50122 0xf615f834c802b 0x240c03080011196) (w 0x408f80151196 0x34c291824e802b 0x34943c682c680c3 0x1c042ff87c11296)) (q (w 0x6e42c2855703ba 0x1de2a18ad10b3a 0xafc048c8c510be 0x2666bc83b08127) (w 0x428680911145 0x1ea048c11f057e 0x24c45140ad9602 0x108c2be40938002))) (q (q (w 0x24404e82a501ab 0x5408f809305de 0x19c4251898a81b7 0x1ed441c80d30a46) (w 0x24404982ef01b6 0x15f2048c11f002a 0x3e640f040938946 0x36e04e80271012)) (q (w 0x60c1ae87730ff9 0x21741ec883f04ce 0xa92070c5ff0e32 0x24a42ec8b37083e) (w 0x8c406981830826 0x47c12f87cd013a 0x44658015057e 0x17fc3d087191232))))) (q (q (q (q (w 0x316470840158122 0x292048c6690cca 0x21da07bc6ff08a6 0xb34167818901ce) (w 0x1b5a083c1b912ee 0x22c439a8977008e 0x21847bb41099092 0x424141833d020e)) (q (w 0x1c3c1af8a97055e 0x27ac2ff871904be 0x150c3d881dd0e02 0xb8c3a886fe820f) (w 0x24403d411b952e 0xb34251848505c6 0x6e44ab8d5b058e 0x231445f841d0506))) (q (q (w 0x4451884d1182 0x1c042ff8771057e 0x1ec41ea874503ba 0x15a4309416f8a86) (w 0x1174359418d8ade 0xf9449281090f36 0xfb42a0856d0452 0x1e8415f80510b36)) (q (w 0x97c0ee89eb0bfe 0x161c4824051855e 0x14403d81070ad6 0xafc387835f152e) (w 0x2b442ff87190c8e 0x1a22028c16f0a86 0x3a4462416f81ce 0x1a92074c0011146)))) (q (q (q (w 0x1ec074811b0bc6 0x16d415f805101ee 0xeca028c015023e 0x62410e82090162) (w 0xb1c1658047002e 0x6e439a89771a4a 0xcec0d88f768163 0x2184141833d1a4a)) (q (w 0x97c1c880b11162 0xc940fc8f768237 0x92c3a782cc83d7 0x231445f82830372) (w 0x77438080011146 0xe420f9c3d50e8a 0x2f0a058c25f0162 0x82645586f5068e))) (q (q (w 0x634166816f0d21 0x82414182cf03f2 0x7dc05882eb05ca 0x1cd44bb80470312) (w 0x97c2b085b50372 0xbac17281ea82df 0x2414141811b06a2 0x16d40b788b110c2)) (q (w 0x7cc04e80150c8e 0x27ac2ff87a10e32 0x1d140ee869f0e02 0x47c2a187b107aa) (w 0x7a20b7c051013a 0x1cb404e854315a2 0xe6c2ab809d01d2 0x1440b78015057e))))))) (q (q (q (q (q (w 0xb940844051823e 0x157c12f870f06be 0x1c6400088ad1146 0x3a60ee89eb0bfe) (w 0x2b4084c4cd0121 0x6e469282cd05c6 0x77438082bf118a 0x2b614185430f62)) (q (w 0x41c171810900f5 0x63432382bf152e 0xa0c05685430f62 0x1442da800101d2) (w 0xd22074c015023e 0x2c415c877305c6 0x445888a30eaa 0x17fc38c80510b6a))) (q (q (w 0x47c0ee870113d6 0x5c3444107802a 0x6e439a82cf059a 0x6240fc8f770d22) (w 0xbac1728327064a 0x27412f811b06a2 0x2b400bc283031a 0x16d400080e9020e)) (q (w 0x17fc38c80510c8e 0x77434f870113d6 0x5408f85430f62 0x21f41dc8754815b) (w 0x141c1c086550b32 0x5600a8051015a 0x3442028c43109e5 0x6d434c40ad8002)))) (q (q (q (w 0x25643188d25067a 0x17fc38c840105da 0x1ec40c681dd0e02 0x22fa074c2830a86) (w 0x52083c8cb063e 0x14b445f40158bd6 0x13ac40541099196 0x7640c3801c8237)) (q (w 0xf64692833d0676 0x6340ee870107d2 0x7614185430f62 0x12542508f510a1d) (w 0x3a74272416f804e 0x6d600088bf0056 0x28e41580a31179 0xa0c08d41d98002))) (q (q (w 0x39c0db82cc8237 0x7ae12f854083d3 0x224430b810f1489 0x7ce2a187b10506) (w 0x4451826b152d 0xd7c172831283f3 0x11aa104ca970e1e 0xad4404421b835e)) (q (w 0x89608780ae843f 0xafc123822700f5 0xec45580151166 0x1a8c27d8c6a8077) (w 0x1ec445f841d0dca 0x104448a42278a86 0x1e843b888ff123a 0x1ec409942298bfe))))) (q (q (q (w 0xf2c48c41338a86 0x14641fc86c28457 0x8ac2ac813309f6 0x17fc38c82bf0452) (w 0x5401d8283044e 0x3f441d422f8002 0xb8c1ec885d1756 0x129403d80a10122)) (q (w 0x23fc48a89c30946 0x17fc3d087710e32 0x150c3d883d50e8a 0xac475440fd89b6) (w 0x1eec03d86350906 0xea425187290366 0x13ec3518b0f068a 0x4cc21884650c56))) (w 0x1c0415f86170c26 0x6342a3879503ba 0x191c2a187b10506 0x477))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,968376736503873600),(4,1121499123834781831),(6,810745249437671470),(7,98967590600851),(8,657604719695413264),(10,15772106807),(11,2268332881595202464728532426437509550225005866954525106209),(12,517972787932028935),(13,58830448975883),(14,284757039042380109021027090464),(15,119309226369078),(16,14362820694),(17,123707608981677),(18,128657893703713),(19,1761313),(21,123159732002961),(22,864776900026048537),(23,127005874454574),(24,986406528108871734),(25,9150449799521846689814),(26,69521167556555817523879982),(27,12618117938603604238358),(28,66499000275189672045895722),(29,69521499606918955927003168),(30,1116928445407158304),(31,2454453843806570139561809921982496),(32,6494010598407284031622),(33,56630755123222),(36,2765605501616202868757057308499826332416622624),(37,1360118426701742121),(38,102815948431406),(40,120960977551443),(44,579420622632067192378102317111),(45,123709823787152),(47,517967839459205205),(48,1013396235941847096),(50,977381185167450166),(51,481917599077490714),(52,11142698190817015939086),(53,1032474637155697984122497769489),(54,2373324204182447391987775830417430),(55,12953542702),(57,8080642281020415205514),(58,8486511197876642308167),(59,4464575969038682218543),(61,14362787926),(62,128657961230481),(64,123707273224246),(65,74961887327287293757808687),(68,1008926725940297761),(71,9731956782),(72,916150893189927583727232114738),(73,15100682329),(74,648596970684858415),(75,8265109724504946901006),(76,846820508001899170410982277175),(77,1013412732106334254),(78,704545),(79,1581239),(80,120411020517523),(81,8043645193034236690464),(82,121510666362994),(86,123157785034785),(87,34759015656392787813941270),(88,53175408126124311190840962812886835247),(90,463918594066341905),(92,436899197003243549),(93,864793942591397952),(94,1121523315506872434),(95,129205167079563),(99,8338914727845095194738),(101,15101255825),(104,8043645193032022056987),(105,15101264029),(106,1013389638872391736),(109,9150422786719370108961),(110,69521278245990073358565398),(111,792349332072929290719677120544),(112,614086265990633963026943246368),(116,19109741767785214877148371401675374617),(123,136904634458226),(125,9597673518),(126,22747228731247405140920896104100429676494784446496),(127,121508920713249),(128,103371422263384153625509943),(129,69521499588894111385903146),(130,91280983579205981667024943),(131,1117015865775620128),(132,9150593972435423854624),(133,58034195207588389969158191),(134,103372308216011947134992439),(136,981901281160552563),(137,70730425570664718646239274),(138,1058460825155879027),(139,1121514518809747513),(141,58032903971529828296253495),(142,14942272559708702466054),(143,1925166),(144,103669853607938883508887577),(148,121510397894811),(149,1117019163707097185),(150,136349911293980),(151,292764765259038737),(153,990855146517258295),(157,69521278227975674916429849),(161,3947868971642803986461),(164,8117522270465593417882),(165,7139987602620395108820321565417504),(166,517963990832963606),(167,8265006116424280031265),(168,58829979648070),(169,27586980878749665626088987342541916282733447168034),(173,1117015867252285472),(174,115461137539186),(175,123709488103448),(176,136902151053358),(181,70729244699791685132443695),(183,65893320177533608425537569),(184,292766414593564689),(185,1117015865104801846),(186,8486511185786510819361),(188,1008924526581522528),(190,123158188490785),(193,15101198493),(194,8356649893145104067222001521279008),(198,203417369485362),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,121510732496924),(203,13578425000093626638381),(204,14905419600110310195234),(205,92918531571846),(206,5387070839943407607837),(207,36574212297355938035589142),(208,8486367013419199496214),(209,6125867123947898378954145863573518),(210,6369290704535133238451958136061979),(212,106115020251312),(213,846826250805483333048840445974),(214,194621209362531),(217,9187577553474769576146),(218,871577495435743840308348583968),(221,7464226347673656477501671378010144),(223,111230326025539921086251056),(224,247606446115881701997610811420),(225,1121523315909525618),(226,100616656707630),(229,100616522227758),(230,127005875298350),(232,14362878139),(233,75259838525024072230166553),(234,121505766596641),(236,8043618171436472467488),(237,1193230081073897613502191509241534831472558090),(238,432),(239,1013428677844017325),(240,463919145969704985),(241,66194370739048437453832234),(244,11437373169107428827143),(245,1657384043480096815),(246,36573806468974221797482528),(247,1116995521522630702),(248,8597223189171867369610),(249,66196141626474563151257642),(250,8523364151434700570771),(252,837701420219490336),(253,69521499588920502886522927),(254,264949393471234821048244518918),(255,6774938896609569040856910620467287),(257,69521278381151396816289907),(258,1630361895557357579),(259,765703205647949870),(260,276896101546914126297831146129126094549338323765444640),(261,1117015867252981814),(262,1117015860943978528),(264,102815813951534),(265,136352395034671),(267,1053936882281431087),(268,1053944578930204810),(269,1044962114861064231),(271,864793392700669985),(272,2121223767992764310939437550431490912765405526086788464646),(274,46850118553970248780095510),(275,579425459885191909206883975200),(276,9150639029331612745760),(277,614087779435309270394391191584),(279,614087780985304193130083835936),(280,1116998271174115361),(283,75264192600716640523984943),(284,8006823787223089004684),(285,5050889478487902569047775540338720),(289,74961665939322517894914080),(290,247613398103517349159771635746),(292,94019452526638),(293,1504258906900848654),(294,11476787246),(296,1121458985888251936),(298,74962034928281274018439255),(300,8043748798918967836787),(301,247605841542286929390387412998),(302,1360122824748253201),(308,91282385585819119482429468),(311,7932852137505340932142),(312,100065894088737),(313,1360122824748220430),(314,123157516845110),(315,136903291977842),(320,103372308143959300899389462),(324,3579078195459876143119),(327,1121514516997644435),(328,100617462112370),(329,102816485367922),(330,1121499123834839191),(331,102816619585650),(332,100617327632498),(333,102816350888050),(334,544992185599582255),(335,124258908258418),(336,819754100241612915),(337,569508639911113083534466506799),(339,30226724568579333198987293),(340,517963990765641781),(359,11437373171306787553299),(361,136904768413877),(362,123158187483160),(363,842274297670164526),(364,1121499123901980838),(366,284756435538809090376894529542),(371,11806461178467112427545),(376,127008693788817),(379,9187320822454533054599),(380,111229661451813623857389625),(381,299611715936415142285970522137),(382,12214255649),(383,111229846410154966673498169),(385,986393881913376832),(387,70730204092626300297543706),(388,9150593984536695742522),(391,9187577553474769576019),(394,5030592236878516465508156323610656),(396,1121520016702963827),(400,297135835857889432578000748568),(401,1008911876157349921),(404,3984978655114539958286),(406,9187537010630480781426),(407,9187496464489939107954),(412,842257802512646278),(416,12986944724889504055321),(420,136904298897592),(422,1116992767508471840),(425,544998782669348889),(426,1040449725516931207),(427,8486326530504804917295),(428,11585037196439035723823),(429,11806461178467179749408),(431,1441187618577784864),(432,1504261105521393678),(438,1103512215934927056),(440,9187491979584224264337),(441,100615851221056),(442,36573806468974221193379865),(443,1805998431794724936),(445,931034281038656337069283672151),(446,15033565265),(448,134156191015117),(449,9187514500331140194418),(450,14228750536),(456,1441187618913452079),(458,7084198299829709168678),(459,1035946125889323158),(460,4464404825654161514513),(461,1121525514999611506),(463,24696889392),(467,1058448729051603058),(469,7464223872398003729398358012690466),(474,1017933924591100018),(475,6937138747480012372036498965848089),(477,1116995522328051832),(478,9187577550176570228920),(485,569507428660697427955360948256),(487,70730204191747825176412186),(489,986398279892820082),(490,428),(491,1035928529475338287),(492,35737886392352),(493,70730241085215083955568755),(494,1121520567130439794),(495,74961702670631048399208480),(496,24696889441),(497,36574212364917082023460896),(499,1855536377958367264),(500,35738154893344),(501,1360122824748253219),(502,6979977264),(504,15101288563),(505,856722215074679958388804870170),(507,1121522765146243118),(508,6510313504),(511,487322569157760360045658084251689139626030),(514,864744460742484032),(515,71032878418063697518968946),(516,183623811153990),(517,1558296054712582170),(518,183623811153934),(519,183623811121166),(522,297136440615920113026936881184),(523,224307083640913),(524,15052993573043636371527),(527,1117016416874373265),(530,856725237389530740534217719834),(531,4746653355894327899014987094810646),(532,1859630),(537,846825948758500339643409162262),(538,47834259308566),(539,69521278376613707965841523),(542,864771402401054766),(544,102816619495563),(545,83016886444082),(546,864791742829297680),(547,9187316318854703898670),(548,1121523315506864242),(549,972895731307700371),(551,120410953375858),(552,7932937721840172687406),(554,120410684416114),(555,916150893189927583728305856610),(557,963886882650996851),(559,6125901788082387373775800200724527),(560,4464512930189374914577),(563,833259400894464046),(567,134152364900398),(568,15052993577442018517068),(569,8338910223695174844530),(570,1558296054712647754),(571,968374537145081902),(572,57181517660198),(573,80273945772048),(574,8633778820476687441948),(576,8486322008206633984042),(578,55497297305169081291358455222612803607),(580,4464548962834684772384),(581,1540279456911474710),(583,6936868843000473018281953585455155),(586,85771571175457),(587,828762946549137454),(588,134697892593714),(590,1558295504352788506),(592,10067517486),(595,102816686727282),(602,102815948234798),(603,134155586650226),(604,53332219731985),(605,123709823746192),(606,134155586912370),(608,12618608874393092939858),(609,134154512908402),(610,99517681762351),(611,38884340917427581238689006064270499872),(612,569516196250901509625036562479),(615,56524108186546686693326894),(616,126456119320623),(618,4464548962834684764192),(620,129208120270962),(622,842271545871089778),(623,34760565336037159097155611),(625,136904298930290),(627,10335903790),(628,30790016974870),(629,544983387359035417),(632,15705333875),(634,4125794409231288888138392282597397246993645578),(635,503637012845616319352831089184252593659910),(639,102814404665390),(641,1035883993750773815),(643,16712114290),(644,84672462856327),(645,30226576990133590396829724),(646,544971292731105312),(647,10335952942),(650,1035946124077326383),(651,1053945129088679983),(653,14697979950),(654,1693419987324829752),(655,986391135013363758),(656,11142842306008380203046),(658,8633918500243246039087),(659,648554084496171040),(661,1693419988130267224),(663,66528238829624),(664,100953940049995807582715918),(665,69520134538887691735285807),(666,837755296960430113),(668,8338793114161944789106),(669,648554084227735584),(670,1360178899908419598),(671,202317388120144),(673,420),(674,10537230382),(675,416),(676,136905641074802),(677,842267148361449518),(682,842257801707143214),(685,111829881547431942942285874),(686,1008906931710722094),(687,7084387425724754419744),(689,15705358563),(690,29319698144468883111936022),(691,14429937710),(696,1035951073959657561),(697,183623139598350),(698,74961665822190993291083808),(699,136905037152370),(701,842273746773524594),(702,15101264017),(704,203417369329699),(708,13208413755560050876503),(709,12550496302),(710,544971292731113504),(711,424),(712,1121523315305283751),(713,1008885487811043375),(714,8634112156672665083962),(715,10067435566),(719,70730646814484068185931814),(721,13208413748962376736809),(723,129757473316978),(724,247605841542286926641138581510),(727,15101239410),(728,871577495546406289803884019744),(729,1044962120431878259),(735,8486484121854327742506),(743,15906463915),(751,846816881224440323224990384150),(755,98967590625448),(759,118207835938951),(761,12765664863547799822362),(762,986406528444670087),(764,12618090917005437362198),(765,9187496482084272898162),(767,413),(768,58830046847058),(769,792349332072929274772731658272),(770,101167351881842),(771,990894184818172050),(772,11806208973589243469849),(775,995415378645115026),(776,837770147146031219),(781,1121495274805854322),(784,8117553798412569755763),(787,517970588104065111),(788,124259378307186),(792,11806208973589042167833),(793,1675403390463148084),(794,112443752355270242096021554),(797,6863013045421294633075),(799,1121520564580049010),(800,53332220182560),(801,75263971167721363864731762),(802,8634112154473641828406),(807,4464548958986394001440),(810,136904298930380),(811,517972787932479526),(815,13355929156955920621615),(819,6899915549564329934963),(826,120410617389210),(827,63779392733266),(829,183624683593798),(831,66527366414392),(833,136904365719666),(835,292766414593589277),(836,1751918947952836614),(837,14698127502),(838,134156258123976),(839,292764765258981393),(840,14315123789751604543522),(841,136903762043084),(844,15089887040847405711394),(847,3547451),(848,36573806387904480635379734),(849,53332488618016),(850,16712040562),(851,74053569468954403721560179),(855,1117021362529337459),(857,14647165183078376472610),(858,579425458704555253046377447483),(859,136901546975346),(860,1585320401255530525),(861,1121511768487010418),(863,136903963279560),(864,32989308665882),(866,544988887064903712),(869,14794739135668052885538),(870,136904634196149),(871,91277847448039477437923375),(872,3187043),(877,3350823),(879,12323397936965328486480),(882,8634112159971199967296),(883,986406526230118514),(884,16712024245),(885,134152969150578),(886,1062978718233084019),(887,50583642456090),(888,118209782169742),(889,481918149437308975),(890,1657384043010334767),(891,3837283091039662759968),(893,116010826260627),(894,35738154827808),(895,16711909490),(896,3547447),(897,614054529363309102598229131288),(898,124257096343666),(899,3350841),(900,864770297587687439),(901,136903694680178),(902,1121525515335155826),(903,35738154819616),(904,61479228978961233119234380177795850274),(905,202317387800593),(911,16711950481),(912,3547457),(913,436899197002973213),(915,3984933619667015426080),(916,1824012830304206920),(917,1035908187906162790),(919,1837523629186318408),(920,26391433527334),(921,136904634466517),(922,463901001410535438),(926,842273197957398643),(928,544971292730982417),(929,517946946456313882),(930,3514703),(931,56630687440910),(933,1053922586415644778),(934,13355929156955450859567),(936,9187473961886441472114),(937,3449175),(938,16711950544),(939,3514711),(941,842273747176341672),(942,6979706897),(945,136903694557298),(947,3514715),(951,66527433523256),(953,123709286916241),(954,436884901674221593),(958,986406525961592946),(962,9150449851748313325600),(963,8080637777418975797363),(964,66528238952536),(965,1751926095852224527),(968,1017931725567844466),(969,136903694032953),(970,3416427),(971,3481963),(972,16376496221),(975,7785363769252576936051),(979,968376736503914610),(980,63779392602162),(981,842273747646120104),(982,6752183903911110189082),(984,3449203),(985,16644579508),(987,136904298856605),(994,463901001343385614),(996,842273747645841542),(997,127006478778432),(999,1058466323049701515),(1001,136904969658482),(1003,118761685409906),(1009,111230326025557510051078161),(1013,11806208973589176360985),(1018,123709890822301),(1021,842257801975742578),(1025,80273610948632),(1026,1585320401255899168),(1035,8043744285425212391538),(1038,517964540790104090),(1041,2434141716387387684655361838825504),(1042,123709823811729),(1054,1747451636638908488),(1063,1121530463070650568),(1065,113648177664781276613640246),(1067,981864992377716826),(1069,14429904953),(1070,11806208973589243494429),(1071,136352328237113),(1073,981890277923299383),(1075,1072111387911702669827462397966),(1076,136904365981810),(1079,3579082717203257483296),(1080,98967590600871),(1081,136904298438801),(1084,14698127495),(1085,7084373963310357364800),(1087,70730646931578211273465906),(1088,481941791085092944),(1089,792356587177400500631468638240),(1090,16376479921),(1091,1103481976277581939),(1095,17530678889124769464139782),(1096,517946396431958042),(1103,102816619380850),(1111,66194370657973198062354454),(1114,7505070978810781986962331767668786),(1116,1116993322700849286),(1121,70730536237639808068935794),(1124,1035946124077326450),(1126,8633941019883402027051),(1129,247603725516224686323537100806),(1130,34759015656392788417978390),(1132,986406528176316550),(1135,1666451723256750181),(1139,842273745229897842),(1142,7505070978808051422927532427984912),(1146,8080637785666051260531),(1149,101709188038688),(1152,247613398103517356307134160930),(1155,74961887183135819113562144),(1168,1117012568785297522),(1171,183624952004678),(1172,1657384041869484079),(1175,950359589014364275),(1177,8338910223695779127410),(1178,120956816359563),(1179,1117019166458323040),(1181,100616455217266),(1183,8302016733896340799603),(1184,1630361895557636173),(1185,35737886261265),(1186,3383599),(1187,896338109720888330699430953002),(1188,103371644061172647422779414),(1189,1693419988130259000),(1193,104580717454782197068726298),(1195,6510280736),(1196,292766964819165209),(1197,3481959),(1203,136354475982937),(1205,70730646787462470421659686),(1208,7261682063565781206096727329161263),(1213,1035894441594331193),(1214,7261682063566002567025611843829807),(1215,136354474958935),(1216,120906233092572646318964786),(1217,1441187618644942880),(1219,4243233054552609906714),(1220,11142315338119512449038),(1222,7748434218219788238904),(1225,1040450275608158358),(1226,14563418144),(1227,16375980203),(1229,995401077208334400),(1231,981902926334189683),(1232,963850593868234838),(1233,3514721),(1235,3481935),(1237,12765664862997775466522),(1238,1892398),(1239,292766414526480413),(1240,32342123342433154566053902),(1241,864771402066083904),(1242,1008886590141939808),(1244,13355960682153648021546),(1249,193520556769312),(1250,3481903),(1253,7261672134656253607546756510081111),(1254,554633711406355378818611798048),(1257,1040450275608289415),(1259,8043645193034236928064),(1260,14429937811),(1265,136354543091917),(1267,121510666264714),(1268,1049465171444301974),(1269,3547439),(1276,9150593972441799458873),(1277,8486484121853924925523),(1282,120409073827982),(1284,102814740168794),(1291,14698340499),(1292,3383631),(1299,1116994966531817529),(1300,8486340029205837258813),(1303,1612355193964904486),(1305,8634112177563386011744),(1309,3481969),(1310,123158188392481),(1313,1035948325248360595),(1316,1053962723422060682),(1318,8486484158686758821927),(1319,136352328261805),(1320,8634058116775201751104),(1325,9150449853955188408377),(1330,13208332681418425950255),(1331,11142315338119445266446),(1332,1008872843427455033),(1333,9150639008432972570679),(1336,1008926723457204320),(1337,2580783),(1342,981870486714064929),(1351,13577348630436500594705),(1352,1117015859333177401),(1355,35737886384160),(1357,11476877451),(1358,1008906378532102201),(1360,14161232019),(1367,1414228693244788762),(1371,101709188030496),(1372,129205166882955),(1373,120409074057386),(1377,14429593735),(1378,8634098644228005576842),(1379,1035946125889290383),(1380,1035946125889290374),(1382,102814673166478),(1383,1558304301117038618),(1384,3449191),(1391,14832697501),(1397,1728659),(1406,968379483135492160),(1408,864791189852258327),(1409,12550815901),(1410,35738087563281),(1418,10335953035),(1421,100617260679225),(1424,112443752355270242096283730),(1425,123709756686490),(1431,15839486109),(1432,15101296841),(1434,886440030163260558108099764314),(1435,15839469781),(1436,124806851911818),(1438,111829881506892948957519927),(1441,129207314784410),(1443,16376406235),(1444,15772115083),(1453,1121520016703504534),(1456,15101173933),(1460,13872496542763082063959),(1461,3506368),(1464,123159866687693),(1466,202317388120161),(1470,84672462856331),(1471,16711901397),(1474,539769061058762446553242501160),(1482,102814740168732),(1483,1441187618913378336),(1484,118761685926023),(1489,1504261105521123345),(1490,109413756493959),(1492,1612355193965133894),(1493,1053947875585507377),(1496,1053965472469172313),(1497,931005871429933259521228963936),(1499,963870386151342219),(1500,74961887327292789168209952),(1501,6510313560),(1503,127008090284167),(1505,1504258906900848714),(1511,67705232969259177191153689),(1514,11806208971389616259097),(1517,16376488109),(1522,1228815),(1535,100953792421997818657062926),(1542,9187546023329575608521),(1544,120960977551547),(1545,12282085511),(1547,221207),(1550,14429913271),(1552,1540347076943732758),(1555,990908478334935180),(1557,15089887047994768236578),(1560,12619077197077225750535),(1570,101167351947411),(1576,129205167038618),(1584,16376479925),(1585,15101305032),(1586,15772385453),(1590,16711909557),(1593,247605539200129040543652315146),(1596,13577857559734986276929),(1598,13624287371),(1605,88859922021831174867181574),(1606,1121530463137489065),(1612,12282183827),(1615,15101288656),(1617,14295900304),(1626,1117010367546597430),(1635,120410617757883),(1637,123617129618052973334986786),(1639,981904030141407378),(1644,1117027412326662344),(1645,842273196279382070),(1648,1630362445917298730),(1650,12550750355),(1655,1532058),(1660,98416425255046),(1672,1008911882129981473),(1678,1121519466880368821),(1682,11437499272096421175334),(1684,29922832695026112912244742),(1689,120410684416142),(1691,14698496157),(1692,100615448510550),(1694,824243403734728790),(1697,8486511180284925698087),(1701,10537255051),(1709,193520556802080),(1723,864793943195304000),(1724,1035945574924869696),(1725,995415378779332754),(1727,16376479916),(1730,12282282131),(1733,1008891537675518010),(1735,842273745968119942),(1738,1117015863359905820),(1745,1035945570160394329),(1747,123708816728212),(1749,12322888965331752198158),(1754,968374534997622918),(1761,968374534997680271),(1763,14429905050),(1765,806229005225246854),(1777,15705268371),(1787,16712040629),(1790,100616790794378),(1796,9150242661980829327447),(1797,828762946549137542),(1801,1053965465221275735),(1806,968376736503939206),(1822,129204830519342),(1827,119860794843274),(1830,12349530247),(1831,12282208403),(1836,108203325458526339015991366),(1839,114358941212808),(1843,1117021365884239977),(1846,846818694760842776950768074774),(1848,1630361895557619754),(1849,105562780344367),(1851,12550594707),(1870,864757655418904640),(1871,136903225057464),(1876,11437499272096421175318),(1878,1121521114201645228),(1882,118209782194321),(1893,67707889381477186628796509),(1896,981863889644150799),(1904,12550750365),(1905,9150620988537844391975),(1920,1532061),(1921,8486470663287348846742),(1925,6863017558368784269427),(1928,100954456558789183211757615),(1935,10537279627),(1940,202317119365137),(1946,16711688373),(1947,15705358383),(1948,14698029195),(1951,1040432681274458250),(1954,12282110087),(1958,896375582583990803753886670893),(1964,118209782104209),(1969,11142315338119512449041),(1975,1657391190238568465),(1976,1360122824748253222),(1981,1116971880478531599),(1983,648584872768233488),(1984,15906685155),(1990,911198830801340127131095220271),(1992,127005942538378),(1995,1117016417008943248),(1996,1117010367815032890),(1999,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544611 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1564123c5030039 0xb94388423b8476 0x14640ca86030d0e 0x8ec42c8a330266) (w 0x89c117864701fa 0x17fc38c82bf0002 0x150c3d88283031a 0xc3a07ec03b002a)) (q (w 0x270c30b862b0946 0x41c37286b5116a 0x1ec42ff8771117e 0xcec46941338a86) (w 0x61c0de80b304c6 0x349475483d907d2 0xa0c0c681dd0e02 0x1c641af85430f62))) (q (q (w 0xe2c0a840b38bfe 0x193417688f70642 0x270c20e82050166 0x11940c685ff0ee2) (w 0x150c3d886130c2e 0x151c3ca89410506 0x61e15f822b0ab2 0xfe40c384d504a9)) (q (w 0x65610280b2830f 0x156430b818713f2 0x1ec415f82290456 0xa0c2a387950a86) (w 0x23cc074881a830f 0x3a647f8865122a 0x18d425587290f75 0x2cc0d982e500f6)))) (q (q (q (w 0x356c10284a31282 0x10c4232862b1386 0xafc2ac86170c26 0x151c3ca85ff0ee2) (w 0x150c3d88283031a 0x13f420c41bd8c8e 0x356c615880502a2 0x61447882e5083a)) (q (w 0x6f4430801d12ae 0xa0c0c685ff0ee2 0x3a432385430f62 0x81454e80b2803b) (w 0x7447e8a330c2e 0x3f4099818701d2 0x150c3d882bf0002 0xa0c00a85470f2a))) (q (q (w 0x53c044401d8076 0x364112403b9bc6 0x14c2044c16702ca 0x22403f808f06fa) (w 0x1ec41ea8745116a 0xec14180270a86 0x54000801d015a 0x20ea01dc3f1003b)) (q (w 0x2b3a074c81b0fd6 0x18ac0ed801b0f32 0x185c3098465087e 0x150c3d883d50ece) (w 0x16f42ed85dd0bb2 0x3f62a387950792 0x12742068463082d 0x1a6400d8047159e))))) (q (q (q (q (w 0x177407e827d18e6 0x1d144dc83c90b7a 0x151c3ca83d50ece 0x165445888ad1092) (w 0xd7c01d88a91166 0x228c00a85ff0e32 0x13340d9401b8002 0x18bc1c58244808f)) (q (w 0x11c4658ba90b46 0x17742ed843108ca 0x294445a86170c56 0x231446386e50d6a) (w 0x63456882bf109a 0x3f62a187b10506 0x220c263807d1755 0x1c6415f800114d6))) (q (q (w 0x131a099c0150bfe 0x133404880d305c6 0x206a048c0150002 0x24403d85f901c6) (w 0xafc48a88f30266 0x1ec414183d50eae 0x652048c0150a86 0x1b2c3dc863505de)) (q (w 0xd7c0c685470f2a 0x156430b85ff0e32 0xcec14185430f62 0x26e442a40d3867a) (w 0x6943a141338312 0x1a7c2ff871906b6 0x34c141801503ba 0x1e5415f822b0266)))) (q (q (q (w 0x218c05940d38a8e 0x11c03d855b040a 0x185c30984310c56 0x150c3d882bf0ab2) (w 0x91c14185470f2a 0x6c07e809101a6 0x400a801d0076 0x228c14188b48037)) (q (w 0x25aa01dc0150002 0x3741c6855b058a 0x5445888b31152 0x2ffc21088ec808f) (w 0x1fc04780918a62 0xec02382830112 0x1ec41ea874507e2 0x9c00e80150a86))) (q (q (w 0x260200dc01b013a 0x640fe86cb050a 0xb941398f71043a 0x6e42ce85a1172e) (w 0x25c445988a30abe 0x212445688b10b2a 0x17fc38c82bf0002 0x1ec456881dd13d6)) (q (w 0x7600d80150a86 0x25f436785f70cbd 0xafc46288c70dca 0x2f5400a881a8077) (w 0x7401d85ff0e32 0x2b442a387950036 0x540ee89eb0a86 0xd3c69240478002)))))) (q (q (q (q (q (w 0xa0c37981b90d9e 0x4745978a4c8113 0xeac0cc81b70bb2 0x97c54b835f1ee2) (w 0xcf404483cb1452 0x261c37983eb0676 0x63401d80470402 0xafc000801d0506)) (q (w 0x27ac2ff87a10e32 0x1ec456881dd0e02 0x542a387950a86 0xec451401d8036) (w 0x2b440ee89eb0002 0x542a387950a86 0xab433b403b8036 0x3dc424381fd0c2e))) (q (q (w 0x29942d080e701ca 0x25c445984270372 0xafc45688b10b2a 0x1ec456881dd13d6) (w 0xec00d80150a86 0x5c17780b0808f 0x27ac2ff8719122a 0x1ec40ee869f0e02)) (q (w 0xec00d80150a86 0x5e00e809d008e 0x8044c38c1711a9 0x7404e8047002e) (w 0x26b400bc03b0036 0x16dc0f988bc8037 0x249c0a883c30b72 0x1e841d683a516ea)))) (q (q (q (w 0x761ea87450bfe 0x30c402280e5111d 0x104c25183610916 0x13ec0a285510a9e) (w 0xf2421c89ab08ea 0x22cc05683f11152 0x1d5c3a2809d1092 0x28f201dc3d50ece)) (q (w 0x16ec27a4047811e 0x2bc4d5804f01ca 0x2cf41ea87671122 0x1ec404e84390b02) (w 0x18ac01c404f8a86 0x2260c483ea8073 0x3382056c1f90035 0x137c0a3850b0bb6))) (q (q (w 0x270c6ad801d08d2 0x17fc3b888bf083a 0x1ec40c685470f2a 0x1bcc4c382010a86) (w 0xa0c0008015118e 0x2d1a00ec01b015a 0x1fa201cc5110072 0x22f40688ba300fa)) (q (w 0x8044c3801d0072 0xf543a28001118e 0x7605680150036 0x6342ff87190411) (w 0x2242a187b10506 0x19ba01cc1dd13d6 0x176434480b70932 0x1a441d581b7008a))))) (q (q (q (q (w 0xd7c4c18f711312 0x17fc3d0871904be 0x2242a187b1031a 0x261c10081dd13d6) (w 0xa0c379833d0676 0x2dfc22d867480fb 0x191c03e8038815f 0x5c00e8579007a)) (q (w 0xd2a00ec0ad0036 0xaa438a878f032e 0x30c0aa4039823a 0x22f428c8675015e) (w 0x43c42688cb0072 0x50c0f4811b1056 0x231c14189870de6 0x5c2bc80011146))) (q (q (w 0x77438085ff0f42 0x27401380150036 0xec00e4039803a 0x6c4469403b802a) (w 0x3dc419d833d01ca 0x1bcc01ec04511aa 0x940d18201130e 0x150c3d8818d13d6)) (q (w 0x774380828303d2 0x1f612f809d002a 0x1ec447984f7009d 0x2622027c09d0a86) (w 0x8044c386f3007a 0x97c03e83f1009e 0x150c3d8818d13d6 0x774380828303d2)))) (q (q (q (w 0x22401d809d002a 0x27ac00b85790072 0x5e00e801b03ba 0x22ac00083151145) (w 0xafc374832e8037 0x10a400ec017002a 0x6e15f801b0073 0x99c45880d50fcd)) (q (w 0x22dc52d858d135a 0xee15f80011146 0x133403d81d31011 0x742b181c30946) (w 0x5400b82bf0076 0x6e00d80011146 0x1a9427d85d90e4d 0x7e400d403b8dfe))) (q (q (w 0x22c400e80da8037 0x544d68563007b 0x344400d404f8036 0xf400d407d8002) (w 0x103201ec0150ac6 0x1c4c04284210b72 0xbc429a40ad84ba 0x13c45980ad0fce)) (q (w 0x1e8401e80011146 0x1d140ee89eb0bfe 0x5400d807d07aa 0xf62ce803e8037) (w 0x22fc4658e9d07c5 0x13e00088c1118a 0x2194733803f1239 0x1f7c01e403f9212))))))) (q (q (q (q (q (q (w 0x163413387f70fe6 0x365441a83e280fb 0x1f401588391066 0x17fc38c82ef10ba) (w 0xc84133877480fb 0x544015838b0ffa 0x107440284fd107e 0x83447b83f9054e)) (q (w 0x244448c886d1206 0x1dc403d80c700fa 0x158c027803f0bfe 0x5400b801b057e) (w 0x216447c8048807f 0x14421a404989aa 0x2f0c27d84850786 0x7fc1fc841d071a))) (q (q (w 0x24644368903041a 0x13c01f80491222 0xf543a280170036 0x36401b403f802a) (w 0x22fc465804702ce 0xde04e8001118a 0x18ac0ba8b691765 0x9e423984b70d16)) (q (w 0x158c00b82ef09d2 0x27401385ff0f82 0x541ea8757006e 0x5940b380c501b2) (w 0xde00082bf008e 0x8c4481868b04a9 0x400a8047006e 0x122a01bc03f013a)))) (q (q (q (w 0x19c31982c308ca 0x34a466580450f7a 0xbcc17482570726 0x12b451782cf08f2) (w 0x16745b486cf0f8a 0x22fc46581b900ee 0x1f0442688c1118a 0x77438089eb0bfe)) (q (w 0x150c56883d50eae 0x17643cc40458402 0x14bc31586f51776 0x40c22f84ad05de) (w 0x5c15f804504be 0x7744f585ff0f42 0xdc100809d0002 0x5401f80250036))) (q (q (w 0x76201fc9ad006f 0x5c15f81b50296 0x22fc00a8b6b1346 0x1ea022c0011196) (w 0x415f80450212 0x14340c28902808b 0x27ac022808904be 0x6c01f85ff03ba)) (q (w 0x1aca022c0370af2 0x1b1c36486d11e9a 0x13e1308f628093 0x1d342e083c70a15) (w 0x3943c540518402 0x17dc036883d1312 0x169423680510bb6 0x7744f5876f0a5e))))) (q (q (q (q (w 0x5fa028c5470f2a 0x12c17a82e90092 0x5045dd804f00a2 0x151c3ca81dd13d6) (w 0x21342bc80250402 0x27445f84ad1182 0x197c2fb852a8097 0xb042ab862b0e62)) (q (w 0x1f044c6829f0986 0x8042a387950bfe 0x21c12d406784f2 0x39c1628a670e62) (w 0x50c03384310916 0x22fc256804b1056 0x7744f5809d1182 0x9410083d50eae))) (q (q (w 0xf840288bba8097 0x1462ff87a1095a 0x1242d484eb0301 0x2b4043805111f2) (w 0x6dc19f833b067a 0x3dc41c889890362 0x12c04482ef04be 0x1e8438c809d0af2)) (q (w 0x1d140ee89eb0bfe 0x8042a3879507aa 0x39c447b4049804a 0x6b42e183c31a6e) (w 0xcec19e86990f06 0xd62025c86d1222 0x6c402583910582 0x12446582311ee2)))) (q (q (q (w 0x1a7c3ca803f0402 0x7742a3871913d6 0x15e4000801b0bfe 0x1140128017006e) (w 0x10741284037802a 0x11601c8036807f 0x5c01b803f117d 0x1adc41940498002)) (q (w 0x1c3c171833f0076 0x6c024804b952e 0x1260228037002e 0x1e5432f85d90d49) (w 0x11402480250a8e 0x5401b801d0aae 0x181a012c01b002e 0x31c3eb84b7014a))) (q (q (w 0x18ac25184b300f6 0x202c42f894b0cfe 0x232c4d68563118a 0x17fc3e08017057e) (w 0xe401bc001002a 0x20d4410803c808b 0x217407080611452 0x17fc38c885f07d2)) (q (w 0x11400d8001135a 0xe401282bf002e 0x2094085899a807b 0x231c02787e9083e) (w 0xf429b801b0002 0x9400a80170b5e 0x40ee89eb0f0a 0x70a01ec03d057e)))))) (q (q (q (q (q (w 0x742b1804589c6 0x5401e8025002e 0x1dcc64f816e807b 0x148c5984049883e) (w 0x14601384951f2e 0xe401b85af0092 0xafc01e8017004a 0xe615f8058806f)) (q (w 0x13a42598c2100cd 0x232c42f8b011016 0x1d5c463801b057e 0xf404e800116d6) (w 0x12600b8015006e 0x1243aa87730209 0x9400d80170b5e 0x40ee89eb118e))) (q (q (w 0x29a024c015006e 0x14bc03f862b110a 0x3a425183bf1312 0x15f442f84d70462) (w 0x9c15f841f0ee6 0x7744f585ff0e32 0x247202cc5af04be 0xe60138a6b0072)) (q (w 0x16e291805b0305 0xcfc02d80ad0fb9 0x26247bd82ef0722 0x6c02c803904be) (w 0x45b58745002e 0x27ac2ff87a10e32 0x5401e802503ba 0x1a3200dc0370092)))) (q (q (q (w 0x70c49484d30bb2 0x141c3aa85630826 0x12400b801b003a 0xdc01285ff0f42) (w 0x5dc40d4015802a 0x5471e40178ff2 0x1f9c51389428037 0x9600088a3003b)) (q (w 0x22fc54784450255 0xde00088c51196 0x273201cc0011199 0x20ca01ec8fd12ce) (w 0x12651e89b51e3e 0x2a5c4f5833b02a5 0x16612f81dd0e1e 0x216447f88bf0402))) (q (q (w 0x16e00a800111f2 0x18604089af104d 0x9da033cd7b0dfd 0x177a036c29908aa) (w 0x16c4554077895e 0x2234030888a80fb 0x162030c0150002 0x103a02cc33f08fa)) (q (w 0x3da043c23f0436 0x16ac11b40af8bd6 0x43c18189528163 0x3d456486df0862) (w 0xf543b3874508a2 0x400a888d005e 0x1b6c00c8c8a8167 0x11c4125859f0b06))))) (q (q (q (q (w 0x250405980211af2 0x128c08f88c70dca 0x1a8c3a28ad10f2a 0xf542a1854712ae) (w 0x223420e802f118a 0x6600a80011182 0x18ea059c01502e5 0x2de00381cb01e2)) (q (w 0x2ce05989ad0256 0x2c841ec8431022d 0xddc31887b91856 0x115c1d183210e5e) (w 0x211432386451282 0x11fc44e801f112e 0x222c2ff871908d2 0x151c3ca85430f62))) (q (q (w 0x9d435189ad002a 0x6420e801b0166 0xf0c31040c3802a 0x22045e18893018b) (w 0x26b400f889b0e66 0xf54351874509f6 0x6c44e80c30042 0x6e0598015083a)) (q (w 0x9fc615867b0e5d 0xf644b583a30ad2 0xe1c1d086770f52 0x19a424f862b05c6) (w 0x128c23485810cc2 0x190435187450f62 0x2b2421883d50a86 0x236413740c381ea)))) (q (q (q (w 0x30a063c0f51486 0x334378808f06fa 0x1e7c0d780c7086e 0x111c00c8ac913d2) (w 0x3d4228811f0166 0x204200cc9ad0036 0x15c44408bc3018a 0x1d144d687331762)) (q (w 0x128c20e802107aa 0x255c6ad834109f6 0x842ff8771083a 0x66059811f0032) (w 0x18ec0e680c7086d 0x157400dc45101ea 0x1472059c015112a 0x24dc4bf88130602))) (q (q (w 0x22fc4d680c39206 0x842ff87c10002 0x19a2062c0190166 0x29c4000867501be) (w 0x10d447584a30862 0x184406c85f90086 0x160c0d7859b0c76 0x23f41c68a330cae)) (q (w 0xf543ab85ff0e32 0x5444a854315a2 0x157408f89ad11fe 0x22540598021018a) (w 0xfb200cc0150032 0x2ce12f8a970f26 0x107432788a1003e 0x54000888d0032)))))))) (q (q (q (q (q (q (q (w 0x31e4ca849e818b 0x126c3cf89930991 0x3d44ab84a3093e 0x255a062c019018a) (w 0x34e0108001080a 0xcf438140d5818a 0x7941578309095e 0x1c3c4ab864f07da)) (q (w 0x8400a841d152e 0x35412f80c501b7 0x21b420a40dd8032 0x37e20e825f0c9e) (w 0x1c1c18240e18af2 0xd0420a84710b42 0xf9c20e895707da 0xe7c54b870f055e))) (q (q (w 0x22412f85ff0f42 0x2dac0ee89a313d6 0x35406e864701d3 0x5400080c50042) (w 0x39cc43340c58032 0x35607a807f1b86 0x2a5a06ec85b152d 0x3c7c29040fd94d2)) (q (w 0x3c2c0e3819b035e 0x225472786cd0546 0x17ac02d4103802a 0x3f448181030af2) (w 0x27ac171833f1066 0x22fc0ee8a970e1e 0x400c80c51156 0xd41718bb88033)))) (q (q (q (w 0x4446802f1196 0x641284035802a 0xd601a805b883a 0xd401084050c81) (w 0x1f9201ac001083a 0x2e423088270056 0xc4449841d04ea 0xd445080150032)) (q (w 0x29437f402b802a 0xac00a8031018b 0x864233402b8032 0xa4407eca4f0636) (w 0x3ec08f8477092e 0x4464812b000a 0x64015805b135a 0x47c46184768057))) (q (q (w 0x113c7818ac90c86 0x1b1412888a080b7 0x8400c8015083a 0x49c41f41038056) (w 0xfa445b8255067e 0x5a4171811f0912 0x1c07880fb092e 0x8401a812b000a)) (q (w 0xd64d681030056 0x41637f84ef02c5 0xb4408bc3bd0dfd 0x12dc0678067020a) (w 0x47c28383f70ac6 0xac0818035019f 0xd32015c9ad0032 0x54000888d0076))))) (q (q (q (q (w 0x17fc3d08036806b 0xb8c5d280c6806f 0xdc01580f5152e 0xac00c80350256) (w 0x56c01ac01901ee 0x31e01a80d2806f 0x34e00a800101d1 0x8401b8647018e)) (q (w 0x236201ac02b006a 0xde22786e706aa 0x1fa41b9810b117a 0x270c3bd89eb009e) (w 0x3d42f588c71d3a 0x4451888d1196 0xac00c80df002a 0xda063c0350af2))) (q (q (w 0x1c244d8403781ea 0x37e08583731ce6 0x17ac4638037117a 0x4451888d083a) (w 0xec0634037802a 0x640158035006e 0xdc2ba8020806f 0x2df201dc001083a)) (q (w 0x2aba063c9b30606 0x73c28482e1021e 0x1a7c02787e9018e 0x128c4e1877b13d6) (w 0x17ac463806d017a 0xac00c85eb0072 0x5444688a3006a 0x228a01cc03b0002)))) (q (q (q (w 0x54000888d01be 0xd401587cb00db 0x18a063c001083a 0x9dc4cb807109da) (w 0x1d4416982d10c36 0x32345b885ab0ce2 0x22c28380bd07a6 0x1dec4f5804f0fd2)) (q (w 0x26cc181880b0682 0xe446380f101d6 0xec06388bd0bd6 0x4451888d083a) (w 0xd40158019002a 0x36a01ac0370042 0xac01a825f006e 0xe432380d28073))) (q (q (w 0xac01b8021006a 0x20cc17388128057 0x30c3f880211d6a 0x28ec39087c10fc6) (w 0x240c2c781dd0bfe 0x22fc4558015112a 0x6406780358002 0xde0158015112a)) (q (w 0xdc06280f500b5 0x540158895006a 0x37401e40378032 0x22fc01b8015112a) (w 0xe601589030002 0x22fc45580190095 0xe401b802b0002 0x1f201bc9ad0033)))))) (q (q (q (q (q (w 0xdc00c85790056 0x222a00cc0190bd6 0x6400a888d07be 0x47c463402b8002) (w 0x163c4ad8589006f 0x8400088c51196 0x20fc13386868073 0xfc400c403b8ffa)) (q (w 0x23141ff88ca807b 0x99c3ee404b8002 0x9402583d90c12 0x1bec72782e302be) (w 0x3d456484a1086e 0xac00c800108a2 0x774390858f12b6 0x3dbc3f34025807a))) (q (q (w 0x31e2025c8b71162 0x28ec2ce811f0b12 0x1d1a02dc58f12b6 0x16c3fe806397ca) (w 0x25ec1ec405b8942 0x16c48c87f704ce 0x368c4a4405b8942 0x1c6140838d0866)) (q (w 0x8401c805b01b2 0xf41ea8757004a 0x16e06c8434804b 0x2cc42a8837f0291) (w 0x1f628981270976 0x2f61338a290df9 0x1bf4133857d0fc9 0x20400f8827067e)))) (q (q (q (w 0x54000888d1116 0x3162fc8856803f 0x15402086cd0019 0x3ac07a8021018a) (w 0x143c04780d901e2 0x111c1ea87570942 0x1e411a4041804a 0x1bc41bc836d0492)) (q (w 0x80c33083af03be 0x27a424f879f019a 0xa3c007844b16b6 0x6c07a800b1c9e) (w 0xf6203cc447099a 0x99c79484a30f26 0x228c45487e70c4e 0x31e2ff87a10002))) (q (q (w 0x1fa42108881006d 0x18a01bc001117a 0x1514062801101b2 0x1eb442e40639c9e) (w 0x1fbc3ee833f0232 0xb8c3538662819f 0x3ca41ec807f0b36 0x1c6406782670e8e)) (q (w 0x34e06385ff0f42 0x17e44188b050fdd 0x2dc03180d301b2 0x1e401080c7006e) (w 0xf543ab801f0082 0x7e01e8019004a 0x393c25080bd019d 0x5444d801b01ea))))) (q (q (q (q (w 0x1c844588001118a 0xf14480401b83ba 0x18c425484b10dfa 0x2064514848b093a) (w 0x143c43980d9021e 0x22c400088c50942 0x774390890510c2 0xde1ea87670eae)) (q (w 0x208c48a838902a1 0x1fdc1338421023e 0x6c01089fb006e 0x22c400088c50c8e) (w 0xf400f88f110c2 0x1bfa00dc0250032 0x2941b8401f8a22 0x16bc2fd40258706))) (q (q (w 0x1df40ae80fc806f 0x3d47818ac7080e 0x540008031089e 0x143c07883028063) (w 0x3964204403d8942 0x28ec4d3895b0a7e 0x108408f88c70b1e 0x35e42ce803d0fd2)) (q (w 0xc400088c51196 0x3c409b88b8807b 0xf2020c4a10a1e 0x158c1da8041003a) (w 0x6400d802b023e 0xdec7948f7e803b 0x1f043ab803b0b3a 0x163c2ff83d51476)))) (q (q (q (w 0x21e445c403b8ac6 0xec00e40638a36 0x18c020803d0042 0xac08f8563076a) (w 0x7600c801b0062 0x18c00e80bd0fed 0x158c1da803d0082 0x6c00c802b023e)) (q (w 0x7600d8019003e 0x151421e8c131365 0xd0c17d401f9c9e 0x18ac36087891296) (w 0x141414f84bd04f2 0x254c567880b0862 0x231c00f882b01a2 0x230446288cb117a))) (q (q (w 0x158c00088a3109a 0xf543b385ff0f82 0xc60788596803f 0x10672785451172) (w 0x3d47cc8a270a39 0x22c4025859d0942 0xefc053404b916e 0x15f43b98385001a)) (q (w 0x3604785af0e0a 0x32031c27908e5 0x3d409f800d93c6 0x104250850f01d6) (w 0xc0441f40798032 0x18ac133890702e2 0x3d433880cf02be 0x7743908001014a))))))) (q (q (q (q (q (q (w 0x17fc3e0801f0096 0x47c00c858f1476 0x29e015801b003a 0x9e45148f9f0d81) (w 0x29c01084730076 0x1f0400f804b0ac6 0x47c2c78a3b0bfe 0xee015801d0036)) (q (w 0x24ec14c81e70a71 0x403c803b0c0a 0x6c08f80410ac6 0x1a0a015c02b003a) (w 0x209c19f86c104f2 0x444680190102 0x158c08c80151116 0x20471e8893104e))) (q (q (w 0x6c00c80151116 0x183a01dc02b003a 0x16bc37f80370f22 0x6408f856307ee) (w 0xac01d801d0036 0x7600c80610037 0x15ca015c0610031 0x21ea01dc0690afe)) (q (w 0x59a025ca171e72 0x3d1445c406181aa 0x1d72034ca171e72 0xee3f487090076) (w 0x22c0b380d90065 0x3d644d980211af2 0x1d743f48f4509a2 0x446288cb0b3a)))) (q (q (q (w 0x289c7cc81ec8067 0x4b203cc8b71162 0x2063878a97067e 0x22e47ac8f1f00f2) (w 0x740198f4509a2 0x1840ee40798036 0x6c1eb800101ea 0xbfc79b4061803a)) (q (w 0x2a5c51d89a71e22 0x8400d858f0e1e 0x6c019807900c2 0x24c0214061803a) (w 0x26cc045816701b2 0x847a28001118a 0x1dca010c4d11eb2 0x2a5c17187550692))) (q (q (w 0x6c00c80210087 0x1d7200ec061003a 0xec46240218afe 0x15fc11f403b8002) (w 0x1f9c79480850ae6 0xaf433140799162 0x166c6d383f5184e 0x3a7c1f683850fea)) (q (w 0x24e3db84131946 0x15cc11f80211451 0xcfc04987dd010a 0x39cc51d801900f2) (w 0x149c29d82e30002 0x163c4e289a70076 0x6e00d8061003a 0x86015801d935a))))) (q (q (q (q (w 0x1a445e85eb02d5 0x13c3e5402b86e6 0x163c4e2802b0fd2 0x228c00d801d0042) (w 0x148c0ab402b8002 0x3cfc6a5805700a6 0xb8c51380811c9e 0x8400d8019152e)) (q (w 0x22f2015c01d0056 0x1fa4439804b0216 0x228c2f588c7009e 0x271400c801b0002) (w 0x8400e802b0b1e 0xe7c02c870e8043 0xee2c78a3b04be 0xec3f380ad1165))) (q (q (w 0xb8c02180930bd6 0x8412f8089152e 0x6400d8579002a 0x28ec0008b6b0e8a) (w 0x74015858f138a 0x231c210806c8033 0x6e00087e9117a 0x767a2812b0069)) (q (w 0x8600c80011479 0x6400a82fd003a 0xfc42518948803b 0xf543ab809d0afa) (w 0x7400c84a101b2 0x47c2b188b9001a 0x7401384a101d6 0x5400c82fd1e8a)))) (q (q (q (w 0x5401982fc801b 0x104c494402b8032 0x3fc33985510bb2 0x64000858f1476) (w 0xce006801d0056 0x175c314866b1049 0x135a01ac57d097a 0x17142d387730472)) (q (w 0x1a42be8ccf006a 0x2c5402e805518fa 0x13447a288b90116 0x6417e80270066) (w 0x3cdc00e800d002a 0x14401c400d801a 0x7a019c019004e 0x6400a82fd007a))) (q (q (w 0x47c0198041092a 0x7400c801505fa 0x14400c401f801a 0x7400f802b001a) (w 0x393c78f88b8801b 0x74000817c803b 0x5400c82fd1e8a 0x2cc466c8670803f)) (q (w 0x7c013857d03aa 0x724438402b8032 0x32640668a4f02ba 0x397c45c8f911b0a) (w 0x16bc3b984d7077e 0x7c0158f450afa 0xbf400680270002 0x8400fc0150032)))))) (q (q (q (q (q (w 0xbc02084948043 0x17ac03e801a8057 0x64000880b005a 0x8401580510037) (w 0x6417e800d003e 0x5ec024400d802a 0x5f40a08e4f06e6 0x7e51e8f4505aa)) (q (w 0x8600a82fd0002 0xae00c800d0e3e 0x55c0918e4d1c15 0x3a7c21787f507ea) (w 0x12ea017c7b71c9e 0x35c0008da701fe 0xbf4727802f0616 0x843db8ca3002a))) (q (q (w 0xce00680190056 0xc4401387d3102d 0x1f4019802f0616 0xbf400680210056) (w 0xf7201ac0150032 0x8401980270ac6 0x87a01cc019001a 0xd401c403b8002)) (q (w 0xe60c98276806b 0xcaa01ec5231269 0x1fc13c898914e6 0x58c0b382e1021e) (w 0xf401c80f1039e 0x39cc00d80170402 0xd401985eb135a 0x1164017830b01ae)))) (q (q (q (w 0x393c3db807d1946 0x8401d8001004e 0xac00a82fd001a 0xb4405400d8032) (w 0xac0068015892a 0x72000c0190002 0x3c7c5e7400d9e8a 0x5e51e82d51e8a)) (q (w 0xa044a4838d1b45 0x1f6c6d588188033 0x20442fc88188037 0xf543ab8948803b) (w 0xae052854c8043 0x2016c06710d1 0x221c6bf402f863a 0xd619a80008067))) (q (q (w 0x201cc28d0001 0x83c000403b8526 0x10610a8000807b 0x2021c4dd0001) (w 0x4e40004049827a 0x13e09a80008097 0x2029c1250001 0xcc400040558262)) (q (w 0x16619b800080af 0x202ec3330001 0x1340004061852e 0x1a61088000809b) (w 0x2036c29b0001 0x15ec00040799412 0x206628800080fb 0x2044ccdb0001))))) (q (q (q (q (w 0x18fc0004093940a 0x2b66728000814f 0x362a05bccef0001 0x35dc00040bd805e) (w 0x3363338000818f 0x2067c9d90001 0x1f3c00040d18f56 0x35670e800081a7)) (q (w 0x206bc6bb0001 0x1bac00040db896a 0xbe01781c081bb 0x206fc4cf0001) (w 0xce400040e98f0e 0x3fe27f800081fb 0x2081c2d70001 0x363c00041058776))) (q (q (w 0x4665ca80008217 0x208dcf010001 0x1cf4000411d8ff6 0x2fe05f80008247) (w 0x2092cc110001 0x3b8400041278882 0x4c628b8000825b 0x2099c89f0001)) (q (w 0x2ae400041359cee 0x4e65a48000826f 0x209eccc70001 0xb64000413f8a3e) (w 0x50e14a80008283 0x20a2cacd0001 0x239c00041479606 0x8e01180008293)))) (q (q (q (w 0x20a5c5250001 0x24cc000414f8a66 0x5560e8800082a7 0x204dc09b0001) (w 0xc00041578f4e 0x5760f780008007 0x20afc3a70001 0x152c000416b9576)) (q (w 0x5c62aa800082df 0x20b9c5670001 0x2ec00041758b16 0x1be03780008177) (w 0x20bbc7c90001 0x24000417f85ee 0x6062fa80008013 0x20c1c75b0001))) (q (q (w 0x1cc0004185894e 0x60bc800080e7 0x5e618881c50281 0x61e44d89b91125) (w 0xce056803300ad 0x2b624d87330221 0x502088c27900b9 0x13412485e70616)) (q (w 0x5fc0b7418d82f2 0x36c007417f809a 0x47c6f183da801f 0x36e0b9804b02ea) (w 0x8320cac17312cd 0x82c084819509aa 0x6560b9807b00de 0x1ec2a187530201))))))))) (q (q (q (q (q (q (q (q (w 0xe34481889502e6 0x5cc03d819511fa 0x6562808ace8203 0x65e037811b02f9) (w 0x1f0406141018202 0x27c45f817311ba 0x40409f812b0bfe 0x3c407d81688187)) (q (w 0x20ba0cdc12b0333 0x90c47288db032a 0x14c08f83d50ece 0x66e0b9819b021e) (w 0x189c2c186490ced 0x54c2ac895b0872 0x23ac2b188ff0b1e 0x47c46e88fd071a))) (q (q (w 0x5cc061819b1206 0x5c0be40c38202 0x59406380eb002f 0x30c023803102ce) (w 0x34ca023c101013e 0x5d40b78a49049a 0x30e08f804b006a 0x1ec21a8075115d)) (q (w 0x2924049843101b2 0x47c061800501f6 0x123a03ac04b02e6 0x7dc0f18a490862) (w 0x12c01a8a3302ea 0x1ec1c688ff112a 0x5cc1ea875711fa 0x1d408f804b02e2)))) (q (q (q (w 0x24c218805a8187 0x30c00280fb1492 0x1d447e811f071a 0x160b9807b0096) (w 0x6a02dc4af0275 0x1d140b4807f011e 0x1ec002805b07aa 0x36400e401b82e6)) (q (w 0x16c1ea87570036 0x6e0b9807b000a 0x1a0a03ac0c50e55 0xa7a021c0ff0086) (w 0x10c07c806d0192 0x158c0b980470036 0x16c00e401b823e 0x5a406c802d0087))) (q (q (w 0x6c3ab800701f6 0x11c08f856307aa 0x6e002817300f6 0x43c03c8ecb0be5) (w 0x23e02a804f00a6 0x14c3ff86b91021 0x23ca061c5ff0ee2 0x13ec2ec881d0b7e)) (q (w 0x10a062cc6d1bee 0x16c061404381b2 0x13ec63681228187 0x6a075c37d0d46) (w 0x5cc03d80050186 0x11c08f8563005a 0x6c02a800502e6 0x47c2b1802c8037))))) (q (q (q (q (w 0xea402f8220805b 0x1d9c07380e301ca 0x10d40a886010e8a 0x189c47f83d51466) (w 0x23e444a811f0872 0x23f41c688eb10b2 0xb4036846e80bf 0x1400d805f0a0e)) (q (w 0x11c323817300f6 0x37f40494005832e 0x5da00dc069031a 0x6c0b5814301fe) (w 0x5fc01a401b827e 0x140bc86cd001e 0x40c24b400f808e 0x3ec04789a0805b))) (q (q (w 0xf643b3825301be 0x5cc08f83cf07aa 0x154027810f013e 0x10a40a9405f85c6) (w 0x154016817f00be 0x6c0b9800f009e 0x27c00f8047000a 0x251c4634005800a)) (q (w 0x11e0d482a0801f 0x179a02fc1871139 0x1360268f3502c2 0x1dcc2158549109d) (w 0x1b60fb803480d3 0x59406c801902b9 0x1d5c03d817302c6 0x6606d817307aa)))) (q (q (q (w 0x14c420183c90219 0x26ac27d854d0826 0x640878425103a 0x1d5c3a2807b000a) (w 0x256c59a83d50ece 0x5cc06d811f0b1e 0x30e4e5874a8033 0x10e400c84a30981)) (q (w 0x163c3ab895b166a 0x36c08f807b07aa 0x1d1c395401982e6 0x378c03f80fb08f6) (w 0x36e025851b02ca 0x2c0440f87410fb5 0x1f0403d885301c6 0x47c06d40df8bfe))) (q (q (w 0xb2206dc17300f6 0x217c06f88530222 0x7742ff87010f82 0x37e037850f02e6) (w 0x200c70481e10e55 0x18e031844281cb 0x1f0442f88530b2e 0x214c07281730bfe)) (q (w 0x17fc3e0806f10be 0x36c00c817300f6 0x154027811f0ac6 0x264465401981be) (w 0x1bc42f80628133 0x165c06c80710ac6 0xf543ab82fd01ca 0x640278055023e)))))) (q (q (q (q (q (w 0x5cc03d80b70096 0x13602680348033 0x7417681110885 0x3c07d816901b2) (w 0xd40fb816f00be 0x1e5c1ea875700f6 0x47c0b980db0b1e 0x242007c019009a)) (q (w 0x51403f805d04f2 0xf543a2850f001e 0x47c06d85430f62 0x1401b817300f6) (w 0x47c2b180db02e6 0x176c035400f8032 0x2e1447987ef078e 0x13ec111881d005e))) (q (q (w 0x2564176854f07b2 0x7425184b10952 0x59c20980d90042 0x1d5c2a387550e3e) (w 0x21fc0c5827d07aa 0x35fc2f3862b03ae 0x1d9c21281f7018a 0x1bc08783cf07aa)) (q (w 0x12c2a187b111be 0x1ec00c800f023e 0x3ec002809b02e6 0x15404d803302de) (w 0xdc002800f023e 0x5cc002800f0096 0x7608f85630032 0x13ec06c81ab0a9d)))) (q (q (q (w 0x29f424a881d0942 0x43c0b9807b079e 0x3c037803700a6 0xf543ab801d000a) (w 0x47c00c856301b6 0x72c0c7400582e6 0xe8c42882dc801f 0x318c2f9840b0dde)) (q (w 0x661ea876709f6 0x5ba00ec0390d5d 0x16400281991932 0x8427381768043) (w 0xb82010c0050332 0x30c4d0402f81e2 0xc402a804f020a 0x5cc08f858f12b6))) (q (q (w 0x18401788b88063 0x13c02a800f0062 0x34e2017c0050042 0xc606c80f100ea) (w 0x5dc1ec80fb040d 0xc425082e1092a 0x3c17183d50eae 0x1541e7802d02fe)) (q (w 0x840878053009e 0x6c08f856302a6 0x1404f8173005e 0xadc6304005935a) (w 0x8f2007c1a70262 0x1fc00dc58f138a 0x7dc02380568043 0xb611f824104a6))))) (q (q (q (q (w 0xbe0c483eb1099 0x166c4a28a19010d 0x97c4c186f70e32 0xc440e481408063) (w 0x17944f386ec8067 0xde004803d18ca 0xe602080490069 0x128c17185910281)) (q (w 0x10620e89c30062 0x11e0778aeb03e9 0x1260e7839d0b65 0xb8c4f5853d0281) (w 0x97c02080310ef6 0x15ac2b681ea8063 0x23f40dd89028083 0x202a026c5ff0f42))) (q (q (w 0x3f202fc8cb06a6 0x1ec0c086930142 0xa404a40638096 0x3f2035c16502c6) (w 0x2e2037c1650116 0x1e40638119083a 0x33c0008ac300de 0x255c5ea88128003)) (q (w 0x1fc2518065012e 0x33e449781690936 0x774390800500ba 0x22fc4eb8d5a80df) (w 0x1d6150805c80e3 0x17ac374806f0016 0x6000807a80df 0x285c1ed818101f9)))) (q (q (q (w 0xe7412c40878096 0x25e0238db50123 0xb8c69e8c451e7d 0x1404018886f00fe) (w 0x236c46e882f083a 0x34e404380971176 0x17ac0028033024e 0xe403140018002)) (q (w 0xe5a01cc04b1686 0x3f2031c0ed1542 0x18e09b80630bde 0x2240638bd51005) (w 0x22fa04bc055009e 0x1c844ab881317aa 0x128c032809b83ba 0x1c8404b80f3015a))) (q (q (w 0xe4031806583ba 0x4002807b1e6e 0x19745ed40398236 0x24c60e80ad0012) (w 0x3d46e186f101aa 0x128c05940638a2a 0x237420e809392ae 0xe479b80631176)) (q (w 0x6002811b0002 0x1d201cc06f00f5 0x1ba401c8063800e 0x2e408c40398bd6) (w 0x1be05e8079018e 0x1bc1ce80f304b1 0x19ca037c04b00aa 0x3040ac86bf07f6))))))) (q (q (q (q (q (q (w 0xe40a38adf0542 0x1403d80b100de 0x1ba4278800106fa 0x1ac00240398bd6) (w 0xc2035c033024e 0x22ec46e87ed010a 0x7c44e9403186fa 0xc40238db50092)) (q (w 0x1401c8033024e 0x12c03240318002 0x12040fb812d006a 0x237201cce7300f6) (w 0x36d2023c8bb0126 0x371c027804b133e 0xe41eb804701ea 0x14000837d0062))) (q (q (w 0xc60458bb68003 0x7dc091403981fa 0x1fc038825f0036 0x378c02e8cf902d2) (w 0x268c00280390016 0xe6031811b07aa 0x384c3ff81951025 0x2a5c04d8bd510c6)) (q (w 0x43c0258307084a 0x11fc002811b0072 0x77439083d50ece 0x1404a8dca8073) (w 0x1d4005805d000e 0x7dc20a81128017 0x43c02583070246 0xe4739837d0016)))) (q (q (q (w 0x140ee89eb005e 0x3f40a185088017 0x260a023cc9900ba 0x1541838f3f05c6) (w 0x140438047021e 0x11e01981270bd6 0x15418388fb1e7d 0x39cc035810f0096)) (q (w 0x2c0198127008e 0x17ac37481dd0e42 0x432380050af2 0x107425785648017) (w 0x22fc6bc880b1602 0x4d40b1404788fe 0x1d2024c13701fa 0xd447a85cf1bee))) (q (q (w 0x423f8049000e 0x11c6a18f708093 0x3f40fb85090086 0xf543ab8005006a) (w 0x82021c1dd13d6 0x97c01a814503ee 0xf544d1804300e2 0x400281370092)) (q (w 0xe2010c11b0016 0x1ffa01cc0010dd2 0x350c526805b0512 0x7744f58f710036) (w 0x3474091404384be 0x2a5c171804303ee 0x84087804b008e 0x11fc002811b0072))))) (q (q (q (q (w 0x3aa010c00b0002 0x39cc0fd848103ee 0x2c00080050042 0x1d9c01b808e8043) (w 0xde027804b07aa 0x1479b81390215 0xe404080088073 0x2c0108f37006e)) (q (w 0x4f2000c0050002 0x3246f1816b0baa 0x9c07480fd19f2 0x2e0b181650052) (w 0x97c010c06d0035 0xa60b2807f0176 0x2740138077117d 0x17ac0fe8bb0806f))) (q (q (w 0x97c47e8e6d0036 0x6e413e803702f6 0xb2c27481b1036e 0xa405582d5076e) (w 0x1d5c38087b111be 0x9c1ea81dd0a86 0x58c06c82fd013a 0x14005816500fe)) (q (w 0x5f2014c0010017 0x7c014403780a6 0x41a000c001006e 0x7e0028001069a) (w 0x31a014c34d0009 0xe608280890a1a 0x400181091175 0x3840954043803e)))) (q (q (q (w 0x40028a971522 0x82021c043003e 0x5a42848e7300fe 0x7c002804301e2) (w 0x10e05188be8043 0x132023c8fb1839 0x3cfc0ad88dd07e6 0x1e84171802f0082)) (q (w 0x17fc1ec876713d6 0x97c02383d503ba 0x13c02a810f000a 0x12c0298043003e) (w 0x2a000c0010042 0x2ea005c001006e 0x2c0b28c99002e 0x3f2000c001006e))) (q (q (w 0x12c048400b9536 0xd200bc0f300aa 0x40aa80cf0016 0xd8c26282a08017) (w 0x17bc04f805d019a 0x40058005000e 0x15a005c00102aa 0x15402781930322)) (q (w 0x1202010c00b003f 0x48c4ab81f70b26 0x3cc0568f350946 0x14000809f1586) (w 0x2c01080170096 0x1e843918f8c805f 0x21401640358bfe 0xbc01a87f11a86)))))) (q (q (q (q (q (w 0x14c1be85b104d2 0x27ac1ea89a300aa 0x5c025800503ba 0x84561809f0016) (w 0x2e00081550002 0x2c000802702a9 0x2e73984808003 0x8600280331e6d)) (q (w 0x23a43f68399101d 0xbe02f888c805b 0x23da016c02d1175 0xce449881106a6) (w 0xe201ac71f0001 0x15402780051172 0x5340194037816e 0x2dc025857d0946))) (q (q (w 0x3647a28ac300f6 0xce000808d02ce 0x31a01bc035006e 0x1540278119033a) (w 0xd401b80330073 0x7c05b4033816e 0x10bc60684ba803f 0x391c08a86ed0caa)) (q (w 0x13c02580010eaa 0x240054037816e 0x1401b81f7007a 0x2e019801f0bd6) (w 0x223446280b50fd1 0x1ec00b88c4806f 0x223401787090e6a 0x14c00a8e7307b2)))) (q (q (q (w 0x5e00f800510be 0x7e0058033016e 0x11c17c8f110059 0x1e840df85270a76) (w 0x39cc5b585ff0e8a 0x16d4002801f0bd6 0xcc05b8053002a 0x13345cc400b8016)) (q (w 0x64768401f879e 0x120400d8673177e 0x2d840fb822d0caa 0x7c020813100ae) (w 0x25c37480130542 0x1540878e73127e 0x14c01a80150002 0x17fc3d081dd0e42))) (q (q (w 0x1400580b70096 0x4458d868e8027 0x24063818f1006 0x4010802301a2) (w 0x2c05b8055009e 0x260098035000a 0x4e05b8033002e 0x63c0088b1b025d)) (q (w 0x13c00280c70326 0x2dc029801500aa 0x8c00e82e08023 0x440788183038e) (w 0x40098023042e 0x24002800b009e 0x84a004c0b70066 0x140aa80cb0632))))) (q (q (q (q (w 0x162000c0010012 0xec06b85cd0252 0x1d8c37f83170cde 0x261cd85070e16) (w 0x262005c3810ca9 0x4640588c50242 0x1122009c507022d 0x34c57e40158002)) (q (w 0x5e025844f0dce 0x660008027007d 0x6e01385eb1771 0x232c25f802712ad) (w 0x22fc00c880b117e 0x22fc25786408033 0x1c08e401d9016 0x28f4029803104e2))) (q (q (w 0x7200fc00102fa 0x6403d801f083a 0x1c2439a4019917e 0x1400b80251ce6) (w 0x5e2f588c50002 0x68425180690aa5 0x5c03d8b01006e 0x223400080050bd6)) (q (w 0xca445e40178032 0x1fa438481250842 0x20942ec83ef1ce6 0x134c32a8c630d1a) (w 0x231c28385af0386 0x7600280011e6e 0x59200bc019002e 0x33c56180bb018e)))) (q (q (q (w 0x23140dc859d072a 0x42010c0050bd6 0x14010807b0bd6 0x4600b88cb111a) (w 0x86025844f1645 0x22f41ea87451745 0x1406587e90042 0x67a010c8c70002)) (q (w 0x8403d8b010966 0x64446880b0002 0x4400b88cb10be 0xc0a481668023) (w 0x5e000801101ea 0x17ac7568b39029d 0x2fc002815f014e 0x4ca00cc00100c2))) (q (q (w 0x5aa010c0010096 0x3747568067132e 0x29c283801304ee 0x5c008800100c2) (w 0xb6c171801a802f 0x4008806101ea 0x5f45dc401b802e 0x4cc16d805305c6)) (q (w 0x6c0a984d91672 0x4403080bf0042 0x14e200dc0170002 0xb6c00381c7158a) (w 0x55c07a800300fa 0x5f4084400380c2 0x22ec25c87e9001a 0x232c25f801b0006)))))))) (q (q (q (q (q (w 0x4440588bf002e 0x6400e40038002 0x3d640d78394800f 0x1407a851500fa) (w 0x42f588c50b3a 0x59a003c0071196 0x1c0a98b3906ae 0x1405f80210bd6)) (q (w 0x52a003c00100c2 0x1c00080050046 0x1ca001c0110006 0x1b9c06980f30322) (w 0x1e025844f019e 0x5aa006c001015d 0x14a402584f9065a 0x2dc459b8577025a))) (q (q (w 0x242e88f810ba6 0x4006870d0736 0xc013834c8023 0x660088017800a) (w 0x17ac04183230051 0xc008801900f6 0x2943384011800a 0x560008507002a)) (q (w 0x4600880051e6e 0xc0028ab70025 0x46008801f0002 0x7c54b4013802e) (w 0x14008885f0026 0x2c00440118006 0x3da004c0010a0e 0x442f580090002)))) (q (q (q (w 0x2e01480028013 0xe3435040138012 0x2740b680e31072 0x1c041658ee30236) (w 0x1404e80e303ba 0x207c14e8818802f 0x27442f8003002e 0x2400985eb000a)) (q (w 0x1c65a81ec8027 0x226c45082fd000a 0xaa00bc0010bd6 0x1bdc2518cb50826) (w 0x4002859d06ea 0x5c450880705fa 0x217c00985eb1136 0x2600880030012))) (q (q (w 0x400280451e6d 0x2c009c0090022 0x221411980a88017 0x14bc3158d7f0cde) (w 0x8c41c284a3077e 0x46c4f187730afa 0xc00085af00a2 0x9c42f80090022)) (q (w 0x612004c0130016 0xc0028a9705c6 0x4ca005c0010012 0x3d1424a40118002) (w 0x2c00880530072 0x2484001c0030012 0x552000c001000e 0x5540008003001a))))) (q (w 0x540aa40018006 0x40028f370006 0xc00787b2800f 0x8007000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h76 h79 h80 h94 h95 h97 h103 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2544611 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3920 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R u39 Z1965 39),(R u56 (R Z2881 u55 55) 56)⟩,⟨⟨(R u39 Z304 39),Z4027,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1247,Z2172,(R u63 Z3271 63)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1413,Z2333,Z3579⟩,⟨(R Z799 u15 15),(R u98 Z1740 98),Z2610,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R u56 (R u39 Z2021 39) 56),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z400 u80 80),Z4048,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨(R u79 Z645 79),Z1453,Z2370,Z3619⟩,⟨(R u82 Z906 82),(R (R Z1795 u97 97) u103 103),(R u56 Z2654 56),Z3826⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3981,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R (R Z1155 u31 31) u55 55),Z2086,(R u126 Z3003 126)⟩,⟨⟨(R u65 Z440 65),Z4071,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1343,Z2243,Z3445⟩,⟨Z671,Z1506,Z2456,Z3683⟩,⟨Z940,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4005,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u56 Z1192 56),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z521,Z4117,Z521,Z521⟩,(R (R Z1393 u95 95) u123 123),Z2285,Z3521⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1632,Z2525,Z3735⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R Z2778 u62 62),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3924 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R (R u39 Z1979 39) u55 55),Z2912⟩,⟨⟨(R u39 Z319 39),Z4032,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1259,(R Z2191 u59 59),Z3317⟩,⟨⟨Z588,Z4143,Z588,Z588⟩,Z1421,Z2344,Z3589⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1751 39),(R (R Z2620 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2052,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z405 u80 80),Z4055,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1293 18),Z2227,Z3368⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2377,Z3635⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),Z2671,Z3831⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,Z2093,Z3085⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3471⟩,⟨Z687,(R Z1525 u62 62),Z2460,Z3697⟩,⟨Z952,(R u39 Z1866 39),(R u119 Z2730 119),Z3868⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,Z1210,(R u34 Z2128 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z534 u15 15),Z4122,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1398,(R Z2300 u61 61),Z3539⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨(R u82 Z1000 82),Z1929,(R Z2802 u120 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3930 u76 76),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1063,(R (R u39 Z1984 39) u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z340 79),Z4039,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1265,Z2200,Z3323⟩,⟨⟨Z624,Z4149,Z624,Z624⟩,Z1429,(R u126 Z2358 126),Z3596⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1765 39),(R u119 Z2627 119),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3951,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),Z2064,Z2975⟩,⟨⟨(R u1 Z420 1),Z4059,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2232,Z3399⟩,⟨(R u79 Z656 79),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2394 63),Z3644⟩,⟨Z922,(R u98 Z1827 98),(R Z2696 u120 120),Z3837⟩⟩,⟨⟨⟨Z218,Z3995,Z218,Z218⟩,(R Z1176 u95 95),Z2103,(R Z3092 u59 59)⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,Z1370,Z2261,Z3493⟩,⟨(R (R Z718 u80 80) u94 94),Z1618,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3718⟩,⟨Z964,Z1886,(R u119 Z2738 119),Z3882⟩⟩,⟨⟨⟨Z276,Z4017,Z276,Z276⟩,Z1216,(R u98 Z2148 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u79 Z555 79),Z4127,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1402,Z2320,Z3553⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3758⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3934 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1074,(R u39 Z2016 39),Z2946⟩,⟨⟨Z374,Z4043,Z374,Z374⟩,Z1277,(R Z2218 u111 111),Z3328⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,(R Z1444 u76 76),(R u126 Z2365 126),Z3614⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,(R Z2644 u123 123),Z3810⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,Z1141,Z2076,Z2994⟩,⟨⟨(R u1 Z426 1),Z4065,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),Z2239,Z3428⟩,⟨(R u79 Z660 79),(R (R Z1499 u95 95) u125 125),Z2446,Z3671⟩,⟨Z935,(R u98 Z1837 98),Z2710,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3999,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,(R Z2112 u97 97),Z3111⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R (R Z1389 u95 95) u123 123),(R Z2275 u76 76),Z3500⟩,⟨(R Z722 u94 94),(R Z1628 u31 31),Z2499,Z3724⟩,⟨(R u18 Z971 18),(R (R Z1900 u97 97) u103 103),Z2753,Z3886⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4023,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1235,(R u98 Z2158 98),(R u63 Z3235 63)⟩,⟨⟨(R Z562 u76 76),Z4133,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1407,(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨Z795,(R u98 Z1735 98),Z2594,Z3763⟩,⟨Z1025,(R u98 Z1949 98),(R u56 Z2873 56),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3921 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,(R u39 Z1971 39),(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨(R u39 Z307 39),Z4028,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1248,Z2174,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z584,Z4139,Z584,Z584⟩,Z1414,Z2336,Z3582⟩,⟨(R Z801 u15 15),(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3942,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1087 18),(R u56 Z2025 56),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z401 u80 80),Z4050,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1286,Z2223,Z3352⟩,⟨(R u79 Z646 79),Z1464,(R u126 Z2371 126),Z3620⟩,⟨(R u82 Z907 82),Z1799,Z2656,Z3828⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,(R u119 Z1159 119),Z2088,(R u126 Z3004 126)⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1344,Z2247,Z3451⟩,⟨Z674,Z1508,Z2457,Z3684⟩,⟨Z941,Z1852,(R (R Z2726 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z244,Z4006,Z244,Z244⟩,(R u56 Z1197 56),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1394,Z2289,Z3524⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2537 u97 97),Z3737⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R u126 Z2787 126),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3925 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R (R u39 Z1981 39) u55 55),Z2920⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1260,(R Z2193 u59 59),Z3318⟩,⟨⟨Z589,Z4144,Z589,Z589⟩,Z1424,(R Z2354 u62 62),Z3591⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1752 39),(R u119 Z2621 119),Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2055,Z2965⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,(R u18 Z1296 18),Z2228,Z3380⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),(R u63 Z2385 63),Z3637⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),Z2681,Z3832⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u119 Z1168 119),Z2094,Z3086⟩,⟨⟨(R u65 Z449 65),Z4077,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u31 31) u59 59),Z2254,Z3488⟩,⟨Z692,(R Z1526 u62 62),Z2472,Z3704⟩,⟨Z960,(R u39 Z1867 39),Z2732,Z3875⟩⟩,⟨⟨⟨Z262,Z4012,Z262,Z262⟩,Z1211,(R u34 Z2131 34),(R u126 Z3220 126)⟩,⟨⟨(R u79 Z550 79),Z4124,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1399,(R Z2302 u61 61),Z3540⟩,⟨Z788,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R u127 (R u119 Z2843 119) 127),Z3904⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3931 u76 76),Z88,Z88⟩,Z1064,Z2011,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1268,Z2205,Z3324⟩,⟨⟨Z625,Z4150,Z625,Z625⟩,Z1433,Z2359,Z3602⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,(R u119 Z2632 119),Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3952,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2065,(R Z2990 u62 62)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),Z2233,Z3410⟩,⟨(R u79 Z657 79),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3651⟩,⟨Z924,(R u98 Z1828 98),(R Z2699 u120 120),Z3839⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3996,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2106,(R Z3093 u59 59)⟩,⟨⟨(R Z484 u2 2),Z4091,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1375,Z2266,Z3495⟩,⟨(R Z719 u80 80),Z1620,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3719⟩,⟨Z966,Z1887,(R u119 Z2739 119),Z3883⟩⟩,⟨⟨⟨Z282,Z4018,Z282,Z282⟩,Z1222,(R u98 Z2151 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4128,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1403,(R (R Z2323 u111 111) u125 125),Z3559⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3760⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R u56 Z2870 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3935 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,(R u56 (R u39 Z2017 39) 56),Z2947⟩,⟨⟨Z378,Z4044,Z378,Z378⟩,Z1280,(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R Z1446 u76 76),(R u126 Z2367 126),Z3616⟩,⟨(R u82 Z901 82),Z1782,Z2647,Z3813⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3956,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2077,Z2995⟩,⟨⟨Z429,Z4068,Z429,Z429⟩,(R u82 Z1329 82),Z2240,Z3434⟩,⟨Z663,Z1501,Z2448,Z3672⟩,⟨Z936,(R u98 Z1838 98),Z2719,Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u56 Z1189 56),(R Z2114 u97 97),Z3112⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3506⟩,⟨(R (R Z723 u80 80) u94 94),(R Z1629 u31 31),Z2511,Z3725⟩,⟨(R u18 Z972 18),(R (R Z1901 u97 97) u103 103),(R u56 Z2756 56),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4024,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,Z1410,Z2329,Z3575⟩,⟨Z796,(R u98 Z1736 98),Z2597,Z3764⟩,⟨Z1026,(R u98 Z1950 98),(R u56 Z2875 56),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3922 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,(R u39 Z1973 39),(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨(R u39 Z310 39),Z4029,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1251,Z2179,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z585,Z4141,Z585,Z585⟩,Z1418,Z2338,Z3585⟩,⟨Z830,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),(R u56 Z2028 56),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z403 u80 80),Z4051,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,Z2224,Z3353⟩,⟨(R u79 Z647 79),(R (R Z1469 u31 31) u61 61),(R u126 Z2374 126),Z3632⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R u56 Z2664 56),Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u119 Z1162 119),Z2089,Z3015⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1355,Z2249,Z3458⟩,⟨Z675,Z1512,Z2458,Z3686⟩,⟨Z948,(R u39 Z1854 39),(R u119 Z2727 119),Z3861⟩⟩,⟨⟨⟨Z249,Z4007,Z249,Z249⟩,(R u56 Z1200 56),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,Z1395,(R Z2297 u61 61),Z3536⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R Z2538 u97 97),Z3738⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),(R u126 Z2788 126),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3926 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,(R (R u39 Z1982 39) u55 55),Z2922⟩,⟨⟨(R u79 Z331 79),Z4035,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1262,(R Z2195 u59 59),Z3319⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,Z1425,Z2356,Z3593⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1763 39),Z2623,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),(R (R Z2058 u103 103) u120 120),Z2968⟩,⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1297 18),Z2229,Z3392⟩,⟨Z652,Z1490,(R u63 Z2388 63),Z3639⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),Z2682,Z3833⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3987,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1171 119),Z2096,Z3087⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1367 u31 31) u59 59),Z2255,Z3489⟩,⟨Z694,Z1606,(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨Z961,(R u39 Z1868 39),Z2733,Z3880⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4013,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1213,(R u34 Z2134 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4125,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1400,Z2307,Z3542⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3749⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R u127 (R u119 Z2847 119) 127),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3932 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1069,(R u39 Z2013 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z349 u103 103),Z4041,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1273,Z2211,Z3325⟩,⟨⟨Z626,Z4153,Z626,Z626⟩,Z1438,(R u126 Z2361 126),Z3603⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,(R u119 Z2633 119),Z3803⟩⟩,⟨⟨⟨Z139,Z3953,Z139,Z139⟩,(R Z1126 u94 94),Z2067,(R Z2991 u62 62)⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),Z2235,Z3415⟩,⟨(R u79 Z658 79),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 (R u39 Z2399 39) 63),Z3661⟩,⟨Z926,(R u98 Z1829 98),Z2700,Z3841⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3997,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,Z2109,(R Z3094 u59 59)⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,Z1381,(R Z2271 u76 76),Z3496⟩,⟨(R (R Z720 u80 80) u94 94),Z1623,(R (R Z2487 u80 80) u128 128),Z3721⟩,⟨Z967,Z1898,(R u119 Z2742 119),Z3884⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,Z1225,(R u98 Z2154 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨(R u79 Z557 79),Z4130,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨Z793,(R u34 Z1720 34),(R u98 (R u82 Z2586 82) 98),Z3761⟩,⟨Z1021,(R u98 Z1944 98),(R u56 Z2871 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3937 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R u56 (R u39 Z2019 39) 56),Z2948⟩,⟨⟨Z382,Z4045,Z382,Z382⟩,Z1282,(R Z2220 u123 123),Z3335⟩,⟨⟨Z638,Z4160,Z638,Z638⟩,Z1447,Z2368,Z3617⟩,⟨(R u82 Z902 82),Z1792,(R u56 Z2652 56),Z3816⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,(R (R Z1153 u31 31) u55 55),Z2080,(R u126 Z2997 126)⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1334 82),Z2241,Z3437⟩,⟨Z664,Z1502,Z2450,Z3680⟩,⟨Z937,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4003,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,(R Z2115 u97 97),Z3113⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,(R Z1391 u123 123),Z2281,Z3517⟩,⟨(R u79 Z761 79),(R Z1630 u31 31),Z2512,Z3726⟩,⟨(R u18 Z973 18),Z1905,(R u56 Z2757 56),Z3896⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4025,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,(R u98 Z2161 98),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z572,Z4135,Z572,Z572⟩,Z1411,Z2330,Z3577⟩,⟨Z797,(R u98 Z1737 98),Z2598,Z3765⟩,⟨Z1027,(R u39 Z1959 39),(R u56 Z2878 56),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3923 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,(R u39 Z1976 39),(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨(R u39 Z316 39),Z4031,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1254,Z2185,(R u63 Z3274 63)⟩,⟨⟨Z586,Z4142,Z586,Z586⟩,Z1420,Z2342,Z3587⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R (R Z2619 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1093 18),(R u56 Z2031 56),(R Z2963 u125 125)⟩,⟨⟨(R Z404 u80 80),Z4054,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1290 18),Z2226,Z3357⟩,⟨(R u79 Z648 79),(R (R Z1470 u31 31) u61 61),(R u126 Z2375 126),Z3633⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R u56 Z2665 56),Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u119 Z1165 119),Z2091,Z3071⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1363 u31 31) u59 59),Z2250,Z3469⟩,⟨Z681,Z1514,Z2459,Z3688⟩,⟨Z951,(R u39 Z1855 39),(R u119 Z2729 119),Z3866⟩⟩,⟨⟨⟨Z255,Z4008,Z255,Z255⟩,(R u56 Z1202 56),(R u34 Z2126 34),(R Z3121 u123 123)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1397,(R Z2299 u61 61),Z3538⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z2539 u97 97),Z3739⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u126 Z2799 126),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3929 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R (R u39 Z1983 39) u55 55),Z2932⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1264,(R Z2196 u59 59),Z3321⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1427,Z2357,Z3594⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1764 39),(R u119 Z2626 119),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),(R (R Z2060 u103 103) u120 120),Z2969⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2230,Z3397⟩,⟨Z653,(R (R Z1494 u94 94) u95 95),(R u63 (R u39 Z2390 39) 63),Z3641⟩,⟨Z917,(R u98 Z1826 98),Z2693,Z3835⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3988,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u119 Z1174 119),Z2102,Z3091⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1369,Z2257,Z3491⟩,⟨Z695,Z1617,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3716⟩,⟨Z963,Z1877,Z2736,Z3881⟩⟩,⟨⟨⟨Z275,Z4014,Z275,Z275⟩,Z1214,(R u98 Z2145 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,Z1401,Z2309,Z3543⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R u127 (R u119 Z2850 119) 127),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3933 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,(R u56 (R u39 Z2014 39) 56),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z353,Z4042,Z353,Z353⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨⟨Z627,Z4155,Z627,Z627⟩,(R Z1441 u76 76),(R u126 Z2363 126),Z3613⟩,⟨(R u18 Z890 18),Z1780,(R u119 Z2639 119),Z3806⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,Z1129,Z2070,(R u126 Z2992 126)⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),Z2236,Z3427⟩,⟨(R u79 Z659 79),(R (R Z1498 u94 94) u125 125),Z2435,Z3665⟩,⟨Z934,(R u98 Z1836 98),Z2706,Z3842⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u56 Z1186 56),(R Z2111 u97 97),(R Z3096 u59 59)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4097,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R Z1388 u95 95),(R Z2273 u76 76),Z3498⟩,⟨(R (R Z721 u80 80) u94 94),Z1626,Z2488,Z3722⟩,⟨Z970,(R (R Z1899 u97 97) u103 103),(R Z2751 u125 125),Z3885⟩⟩,⟨⟨⟨Z293,Z4020,Z293,Z293⟩,(R Z1231 u120 120),(R u98 Z2157 98),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1406,(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3762⟩,⟨Z1023,(R u98 Z1948 98),(R u56 Z2872 56),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3938 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),(R u39 Z2020 39),Z2958⟩,⟨⟨Z389,Z4047,Z389,Z389⟩,Z1283,(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨⟨(R Z639 u15 15),Z4165,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1452,(R u126 Z2369 126),Z3618⟩,⟨(R u82 Z903 82),(R (R Z1794 u97 97) u103 103),(R u56 Z2653 56),Z3823⟩⟩,⟨⟨⟨Z186,Z3959,Z186,Z186⟩,(R (R Z1154 u31 31) u55 55),Z2083,(R u126 Z2998 126)⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,Z2242,Z3439⟩,⟨Z669,Z1503,Z2453,Z3682⟩,⟨Z938,(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4004,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u56 Z1191 56),Z2117,Z3117⟩,⟨⟨Z520,Z4116,Z520,Z520⟩,(R (R Z1392 u95 95) u123 123),Z2283,Z3519⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1631 u31 31),Z2513,Z3733⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R u56 Z2769 56),Z3898⟩⟩,⟨⟨⟨Z300,Z4026,Z300,Z300⟩,Z1242,Z2170,(R u63 Z3270 63)⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,Z1412,Z2331,Z3578⟩,⟨(R Z798 u15 15),(R u98 Z1739 98),Z2604,Z3769⟩,⟨Z1037,(R u39 Z1962 39),(R u56 (R Z2880 u55 55) 56),(R Z3918 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
