import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2253916 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16711622825) (lf 9298240007367613317292) (lf 16643981340)) (node (lf 1812127763) (lf 12175328511995280900106) (lf 139104127525053) (lf 15704342595)) (node (lf 1026919682631073954) (lf 7852499029) (lf 3195205) (lf 1026919682631073954)) (node (lf 97318524510351) (lf 12987084341976316444752) (lf 3539315) (lf 97318524510351))) (node (node (lf 13355835527) (lf 12685090993) (lf 132506722107568) (lf 1335398)) (node (lf 30238247673875) (lf 14832738507) (lf 3326211) (lf 14362132566)) (node (lf 819750800901554310) (lf 14430134471) (lf 3342675) (lf 819750800901554310)) (node (lf 132503030849705) (lf 1612345848116297766) (lf 3441021) (lf 132503030849705))) (node (node (lf 10403045515) (lf 125358554317000) (lf 1117027413064843444) (lf 11677777966)) (node (lf 1269907) (lf 114363102478534) (lf 3490073) (lf 16108003440)) (node (lf 32438747504683) (lf 119311374647496) (lf 3309923) (lf 32438747504683)) (node (lf 7852236853) (lf 136904835670185) (lf 786448) (lf 7852236853))) (node (node (lf 9961593089371192508422) (lf 7047094345) (lf 13872528070709319761976) (lf 138550679928886)) (node (lf 319523) (lf 132505178595533) (lf 3408183) (lf 319523)) (node (lf 4094042157) (lf 68725987057693) (lf 3178861) (lf 4094042157)) (node (lf 12416639127) (lf 68726792478765) (lf 835608) (lf 12416639127)))) (node (node (node (lf 1204363) (lf 1414163272303001642) (lf 13577380161132188991568) (lf 12214255651)) (node (lf 5570453523) (lf 13893197963) (lf 139104060407996) (lf 117661569302606)) (node (lf 56628540153895) (lf 14832836821) (lf 3342661) (lf 56628540153895)) (node (lf 96768768688270) (lf 827491) (lf 3342709) (lf 96768768688270))) (node (node (lf 7305658333200028598407) (lf 12617973936) (lf 203417436438578) (lf 16107462768)) (node (lf 10256777027746147745798) (lf 15906611405) (lf 3482023) (lf 138552827412566)) (node (lf 7046832169) (lf 1777753) (lf 3473751) (lf 7046832169)) (node (lf 1080961229026328744) (lf 66528037642343) (lf 3441023) (lf 1080961229026328744))) (node (node (lf 13624369291) (lf 56630151012359) (lf 1761463) (lf 138550143057966)) (node (lf 33537051025421) (lf 1712209) (lf 3195173) (lf 16913309820)) (node (lf 58827831894059) (lf 14832787659) (lf 3424615) (lf 58827831894059)) (node (lf 12685058227) (lf 1630362445917470794) (lf 16107044880) (lf 12685058227))) (node (node (lf 13892706439) (lf 15638012103) (lf 136905641238745) (lf 786490)) (node (lf 1400995) (lf 1728595) (lf 3522871) (lf 1400995)) (node (lf 12684992683) (lf 16980353229) (lf 3285391) (lf 12684992683)) (node (lf 31339772813337) (lf 110016382146554406048989228) (lf 16912449560) (lf 31339772813337)))) (node (node (node (lf 1105927) (lf 1548349) (lf 13577380161131920359472) (lf 13825064995)) (node (lf 14161207443) (lf 5436448843) (lf 8658067569) (lf 13825261646)) (node (lf 56628540137479) (lf 52232641470535) (lf 3162443) (lf 56628540137479)) (node (lf 26941189365777) (lf 1876195) (lf 3424633) (lf 26941189365777))) (node (node (lf 11275411590) (lf 811075) (lf 8121131093) (lf 100067235512366)) (node (lf 14429642887) (lf 12322785372643846045710) (lf 3326217) (lf 15704342624)) (node (lf 12416524455) (lf 53332287348761) (lf 3375457) (lf 12416524455)) (node (lf 32439284424723) (lf 66527500754985) (lf 196624) (lf 32439284424723))) (node (node (lf 24740957921293) (lf 118211393167559) (lf 70926621122649) (lf 117659958689846)) (node (lf 51131384569869) (lf 53331750412305) (lf 3359023) (lf 16912449638)) (node (lf 129204361715851) (lf 14765670602) (lf 3309929) (lf 129204361715851)) (node (lf 16443220149) (lf 130307900137643) (lf 1335320) (lf 16443220149))) (node (node (lf 44533509398543) (lf 14027399305) (lf 68727329366077) (lf 15704342586)) (node (lf 1384611) (lf 14430150867) (lf 3440955) (lf 1384611)) (node (lf 15906349229) (lf 6376054863) (lf 3457393) (lf 15906349229)) (node (lf 66524279136281) (lf 132507057873101) (lf 475164) (lf 66524279136281)))) (node (node (node (lf 4764917767) (lf 11658900734476825231388) (lf 132507057660081) (lf 786467)) (node (lf 15944596496403) (lf 6241787981) (lf 8657969249) (lf 138552290541646)) (node (lf 100617059360903) (lf 12617996333166656897094) (lf 3457359) (lf 100617059360903)) (node (lf 62125695639569) (lf 57731273482279) (lf 3219847) (lf 62125695639569))) (node (node (lf 2885804043) (lf 1876169) (lf 139104933028053) (lf 117659421818926)) (node (lf 10330573028832560988168) (lf 114912858300615) (lf 3490065) (lf 1876070)) (node (lf 15637881001) (lf 66526963769417) (lf 3490145) (lf 15637881001)) (node (lf 100067571941522) (lf 108807751488355205353373736) (lf 12214255632) (lf 100067571941522))) (node (node (lf 25839664226315) (lf 113263121064070) (lf 70926621024313) (lf 12214648886)) (node (lf 1269911) (lf 62127843418129) (lf 3506479) (lf 136355548954736)) (node (lf 1417261) (lf 14094516378) (lf 3441003) (lf 1417261)) (node (lf 1396146674501828630) (lf 129207784521898) (lf 13825064984) (lf 1396146674501828630))) (node (node (lf 10035389090457605750796) (lf 1663051) (lf 14020102025498287898684) (lf 13825065027)) (node (lf 1876137) (lf 1744981) (lf 3277117) (lf 1876137)) (node (lf 1360113478899417126) (lf 12986944728738600517712) (lf 3359091) (lf 1360113478899417126)) (node (lf 12416639157) (lf 139104396091597) (lf 1875996) (lf 12416639157))))) (node (node (node (node (lf 1138823) (lf 1116994424628740264) (lf 1974385) (lf 16912449564)) (node (lf 3422740499) (lf 13893214411) (lf 139104597410012) (lf 16107044931)) (node (lf 1368103) (lf 14564368595) (lf 3227973) (lf 1368103)) (node (lf 96218744414351) (lf 7181492323) (lf 3178869) (lf 96218744414351))) (node (node (lf 11208417415) (lf 1548473) (lf 1085497268139327664) (lf 15704342563)) (node (lf 30238247673863) (lf 15906480331) (lf 3350935) (lf 128657222615126)) (node (lf 1384489) (lf 14430134423) (lf 3359063) (lf 1384489)) (node (lf 16174686383) (lf 1612345848116068390) (lf 3359103) (lf 16174686383))) (node (node (lf 11476787339) (lf 1630279) (lf 1135041811574325428) (lf 128654538260526)) (node (lf 1269899) (lf 114363102478478) (lf 3375389) (lf 16643981413)) (node (lf 58827026571307) (lf 136354006221012) (lf 3342691) (lf 58827026571307)) (node (lf 7852171285) (lf 1117020815994978472) (lf 1875984) (lf 7852171285))) (node (node (lf 11745222795) (lf 7047159881) (lf 16712114409) (lf 548922)) (node (lf 352291) (lf 132505178595529) (lf 3424567) (lf 352291)) (node (lf 7315267629) (lf 68725718556701) (lf 3244397) (lf 7315267629)) (node (lf 12282290327) (lf 59930564993069) (lf 15704342552) (lf 12282290327)))) (node (node (node (lf 1335435) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 12215148598)) (node (lf 10134659219) (lf 129206509461643) (lf 1056863) (lf 13825212494)) (node (lf 30239724199943) (lf 16443449557) (lf 3162439) (lf 30239724199943)) (node (lf 96768768655502) (lf 860261) (lf 3252619) (lf 96768768655502))) (node (node (lf 13745036271623) (lf 581699) (lf 203416228479026) (lf 16643981347)) (node (lf 12282159251) (lf 1695823) (lf 3514795) (lf 827488)) (node (lf 7046897705) (lf 53332287348821) (lf 3490135) (lf 7046897705)) (node (lf 1466419) (lf 62129454243913) (lf 3473791) (lf 1466419))) (node (node (lf 13624500363) (lf 56630687883271) (lf 16644751542) (lf 12214288438)) (node (lf 51129237069837) (lf 53331750412365) (lf 3260709) (lf 15704342630)) (node (lf 58827026554891) (lf 14832787611) (lf 3457383) (lf 58827026554891)) (node (lf 16443154611) (lf 1630362445917470762) (lf 16643981328) (lf 16443154611))) (node (node (lf 13892968591) (lf 13490512009) (lf 1121530463204868280) (lf 827450)) (node (lf 1466531) (lf 5839167571) (lf 3277113) (lf 1466531)) (node (lf 15906218155) (lf 138553297895628) (lf 3375473) (lf 15906218155)) (node (lf 66524279136309) (lf 110016824868412175078228012) (lf 1335324) (lf 66524279136309)))) (node (node (node (lf 4764803079) (lf 33539064504349) (lf 111225898279994892218925104) (lf 13825761358)) (node (lf 14161240211) (lf 6241755211) (lf 8658067553) (lf 128656685744206)) (node (lf 100617059377319) (lf 52232641470487) (lf 3359055) (lf 100617059377319)) (node (lf 26941189333009) (lf 1908965) (lf 3449251) (lf 26941189333009))) (node (node (lf 13422895238) (lf 11953940565911115726914) (lf 8121131061) (lf 11677417518)) (node (lf 48929945346057) (lf 12322848423588720623630) (lf 3326223) (lf 16107044960)) (node (lf 15637749927) (lf 66526426882073) (lf 3408225) (lf 15637749927)) (node (lf 3959873587) (lf 66528037642313) (lf 229392) (lf 3959873587))) (node (node (lf 13691363466) (lf 113812943986823) (lf 70926621122617) (lf 12214599734)) (node (lf 10478020865789331144716) (lf 62127843434513) (lf 3408175) (lf 131957099724906)) (node (lf 783720904639398026) (lf 120960373571738) (lf 3342697) (lf 783720904639398026)) (node (lf 9002857885867424759956) (lf 129758144512202) (lf 11677319192) (lf 9002857885867424759956))) (node (node (lf 10035244958226898321416) (lf 15638143177) (lf 14020102025498824900700) (lf 16107044922)) (node (lf 1482915) (lf 14295916691) (lf 3473723) (lf 1482915)) (node (lf 8707709976289488486540) (lf 53332690051161) (lf 3482023) (lf 8707709976289488486540)) (node (lf 66524279119897) (lf 132507057873069) (lf 13825064988) (lf 66524279119897)))) (node (node (node (lf 4765048839) (lf 16980091061) (lf 132506990739664) (lf 1335392)) (node (lf 29139004497941) (lf 7315529805) (lf 3162371) (lf 14362083414)) (node (lf 819750800968704162) (lf 12617996333166656897046) (lf 3490127) (lf 819750800968704162)) (node (lf 11879702701) (lf 57731273252903) (lf 3375485) (lf 11879702701))) (node (node (lf 5033287691) (lf 1745101) (lf 139104933028021) (lf 11677728814)) (node (lf 1269787) (lf 114912858300559) (lf 3522833) (lf 15704342629)) (node (lf 15637749897) (lf 53332287234073) (lf 3514795) (lf 15637749897)) (node (lf 1482805) (lf 136905372803273) (lf 475152) (lf 1482805))) (node (node (lf 43431850270731) (lf 117661167575174) (lf 13872528070710125199448) (lf 128655075131446)) (node (lf 1269903) (lf 62128917192777) (lf 3522863) (lf 138554572243056)) (node (lf 3288703019) (lf 1810525) (lf 3457387) (lf 3288703019)) (node (lf 1396146674501730326) (lf 1941613) (lf 14362001432) (lf 1396146674501730326))) (node (node (lf 10035389090457605750792) (lf 58829174317131) (lf 139104664527069) (lf 14362001475)) (node (lf 1482925) (lf 6241820755) (lf 3350935) (lf 1482925)) (node (lf 1360113478899417102) (lf 12987084341976450695256) (lf 3391859) (lf 1360113478899417102)) (node (lf 12416639145) (lf 139104396091565) (lf 835612) (lf 12416639145))))) (node (node (node (node (lf 1204359) (lf 33539064487963) (lf 62129722695761) (lf 11677319203)) (node (lf 5570224147) (lf 15772262603) (lf 139104597409980) (lf 16643981379)) (node (lf 30239724216359) (lf 14832804051) (lf 3260741) (lf 30239724216359)) (node (lf 792729753094504590) (lf 106993846205060452603936802) (lf 3277173) (lf 792729753094504590))) (node (node (lf 13355901063) (lf 1548465) (lf 203417436569682) (lf 15704809578)) (node (lf 47830433718279) (lf 14832771277) (lf 3416479) (lf 131955757547606)) (node (lf 7046766631) (lf 14430036119) (lf 3408215) (lf 7046766631)) (node (lf 16174686381) (lf 1612345298024710182) (lf 3383707) (lf 16174686381))) (node (node (lf 13624270987) (lf 56630687899719) (lf 2040023) (lf 131953073193006)) (node (lf 33537051025429) (lf 114363102445710) (lf 3522845) (lf 16644874360)) (node (lf 58827831877675) (lf 136354006221000) (lf 3359079) (lf 58827831877675)) (node (lf 93091568025198314593337364) (lf 1925227) (lf 835600) (lf 93091568025198314593337364))) (node (node (lf 13892706443) (lf 14027399367) (lf 16712114361) (lf 13825065018)) (node (lf 811043) (lf 114912791199944) (lf 3473719) (lf 811043)) (node (lf 7315365933) (lf 68725718491165) (lf 3309933) (lf 7315365933)) (node (lf 828762948696850582) (lf 68727060930637) (lf 16107044888) (lf 828762948696850582)))) (node (node (node (lf 1335443) (lf 1414163272302936090) (lf 13577312604388730732592) (lf 475171)) (node (lf 14161191059) (lf 15772246155) (lf 25636634718) (lf 13825253454)) (node (lf 56628540203047) (lf 16443482325) (lf 3211591) (lf 56628540203047)) (node (lf 96218677297294) (lf 893029) (lf 3375481) (lf 96218677297294))) (node (node (lf 22541666230281) (lf 614467) (lf 2007157) (lf 16644333688)) (node (lf 14429642899) (lf 52232104534087) (lf 3547567) (lf 1876064)) (node (lf 7046766601) (lf 53332287348809) (lf 3539287) (lf 7046766601)) (node (lf 32439284441139) (lf 62129454243881) (lf 3506559) (lf 32439284441139))) (node (node (lf 7453250302387237781643) (lf 98530627489893313900199942) (lf 2039929) (lf 12214362166)) (node (lf 51131384569883) (lf 53331750412361) (lf 3309861) (lf 16107044966)) (node (lf 58827831861259) (lf 14832722075) (lf 3539303) (lf 58827831861259)) (node (lf 16443187381) (lf 1630362445917274154) (lf 16912449552) (lf 16443187381))) (node (node (lf 927837190347636870) (lf 14564335817) (lf 2072701) (lf 1876026)) (node (lf 1859747) (lf 5839151123) (lf 3359035) (lf 1859747)) (node (lf 12685025453) (lf 6510338135) (lf 3408241) (lf 12685025453)) (node (lf 31339772715033) (lf 110016824881924623227781164) (lf 11677319196) (lf 31339772715033)))) (node (node (node (lf 1543626759) (lf 33539064438813) (lf 132507057856721) (lf 14362001443)) (node (lf 14161436819) (lf 7315497035) (lf 8658034801) (lf 131955220676686)) (node (lf 96218610196615) (lf 47834326425623) (lf 3408207) (lf 96218610196615)) (node (lf 62125695688721) (lf 1941733) (lf 3473785) (lf 62125695688721))) (node (node (lf 13423149193) (lf 1679561) (lf 8389566517) (lf 11677491246)) (node (lf 48932092846089) (lf 12322848423588720590862) (lf 3375377) (lf 16643981408)) (node (lf 12416589993) (lf 66526963769429) (lf 3440993) (lf 12416589993)) (node (lf 100617462112403) (lf 66528037642281) (lf 1335312) (lf 100617462112403))) (node (node (lf 13691617421) (lf 118210990497927) (lf 66528306077785) (lf 12214640694)) (node (lf 10478164998020038606868) (lf 62128917192781) (lf 3440943) (lf 136355146301546)) (node (lf 1053937981860438178) (lf 14765670554) (lf 3359083) (lf 1053937981860438178)) (node (lf 1499191) (lf 129758144512170) (lf 12214255640) (lf 1499191))) (node (node (lf 10035389073414974177288) (lf 14564270217) (lf 14020102025498824900668) (lf 16643981370)) (node (lf 1417385) (lf 14430134419) (lf 3506491) (lf 1417385)) (node (lf 1433647) (lf 53332690051153) (lf 3506545) (lf 1433647)) (node (lf 66524279021593) (lf 139104127639757) (lf 14362001436) (lf 66524279021593)))) (node (node (node (lf 10134560903) (lf 16980091053) (lf 132506990739632) (lf 1876003)) (node (lf 14228299922) (lf 7315628109) (lf 3187075) (lf 14362124374)) (node (lf 783718705347707014) (lf 12617996333166656798742) (lf 3162451) (lf 783718705347707014)) (node (lf 132503030849709) (lf 56631493189671) (lf 3391869) (lf 132503030849709))) (node (node (lf 2885902347) (lf 1876173) (lf 139104664330421) (lf 11677769774)) (node (lf 32437539397651) (lf 114912858267791) (lf 3293463) (lf 15705350250)) (node (lf 8560118009301034123400) (lf 66526963769369) (lf 3539297) (lf 8560118009301034123400)) (node (lf 4094107701) (lf 136905372803241) (lf 13825064976) (lf 4094107701))) (node (node (lf 43431850270727) (lf 1646665) (lf 13872528070710125199416) (lf 131953610063926)) (node (lf 1237135) (lf 62127843385361) (lf 3375413) (lf 138555109113976)) (node (lf 4094009387) (lf 53332555767837) (lf 3506539) (lf 4094009387)) (node (lf 1396146124410372118) (lf 68727060930667) (lf 786456) (lf 1396146124410372118))) (node (node (lf 10035389090457605734408) (lf 58829174300683) (lf 139104664527037) (lf 786499)) (node (lf 1876141) (lf 7852433491) (lf 3547567) (lf 1876141)) (node (lf 1360113478899384334) (lf 12987084341976450695248) (lf 3424627) (lf 1360113478899384334)) (node (lf 16711622839) (lf 8855504637150434525356) (lf 15704342556) (lf 16711622839))))) (node (node (node (node (lf 1335431) (lf 32439015923739) (lf 62129722695729) (lf 11678277678)) (node (lf 3422773267) (lf 15772278987) (lf 139104597278908) (lf 16912449603)) (node (lf 56628003282983) (lf 16443416787) (lf 3293509) (lf 56628003282983)) (node (lf 96768768688294) (lf 15302680738) (lf 3309941) (lf 96768768688294))) (node (node (lf 13356032135) (lf 1515697) (lf 203417436569650) (lf 16107044899)) (node (lf 47832447000599) (lf 15906513101) (lf 3449251) (lf 136353804124246)) (node (lf 3825606697) (lf 972895731106496662) (lf 3424599) (lf 3825606697)) (node (lf 16174686377) (lf 1908841) (lf 3408255) (lf 16174686377))) (node (node (lf 11476885643) (lf 56630687948871) (lf 2039991) (lf 136351119769646)) (node (lf 51129237069845) (lf 113813011087502) (lf 3178789) (lf 16912449637)) (node (lf 32438747488267) (lf 136354006204616) (lf 3408231) (lf 32438747488267)) (node (lf 12416622771) (lf 58830516477995) (lf 15704342544) (lf 12416622771))) (node (node (lf 11745222791) (lf 14564270279) (lf 16712016057) (lf 14362001466)) (node (lf 1368227) (lf 131955422757064) (lf 3506487) (lf 1368227)) (node (lf 11879686315) (lf 16980353237) (lf 3342701) (lf 11879686315)) (node (lf 1515577) (lf 68727060930605) (lf 16643981336) (lf 1515577)))) (node (node (node (lf 89070240874630) (lf 1414162721943142426) (lf 13577380161132188794928) (lf 1335354)) (node (lf 12013723795) (lf 1053955576194228362) (lf 8658067577) (lf 15369617486)) (node (lf 56628003266567) (lf 1761367) (lf 3342663) (lf 56628003266567)) (node (lf 1450033) (lf 958565) (lf 3408249) (lf 1450033))) (node (node (lf 9740205152083657170950) (lf 680003) (lf 8389599349) (lf 16912769148)) (node (lf 12282159239) (lf 12322848423588720623686) (lf 3383707) (lf 835680)) (node (lf 11879653543) (lf 66526963769431) (lf 3318163) (lf 11879653543)) (node (lf 3959857203) (lf 66527500755017) (lf 3539327) (lf 3959857203))) (node (node (lf 15944059559947) (lf 98531217821732469624815622) (lf 70926621122665) (lf 113261912113206)) (node (lf 51131384569877) (lf 62128917192783) (lf 3326245) (lf 16643981414)) (node (lf 129204361732267) (lf 14161633435) (lf 3211625) (lf 129204361732267)) (node (lf 12685058197) (lf 1630361895557480490) (lf 229400) (lf 12685058197))) (node (node (lf 26939175854093) (lf 15638077641) (lf 68727329366109) (lf 835642)) (node (lf 10773348927599370633250) (lf 12470386349580669698066) (lf 3391803) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 6510338127) (lf 3441009) (lf 15906250925)) (node (lf 66524279136297) (lf 139104396091627) (lf 12214255644) (lf 66524279136297)))) (node (node (node (lf 4764852231) (lf 68723570860061) (lf 132507057856689) (lf 14362632278)) (node (lf 7748434236364146507923) (lf 5167996941) (lf 8658034785) (lf 136353267253326)) (node (lf 100616656707719) (lf 52232641372183) (lf 3440975) (lf 100616656707719)) (node (lf 62125695672337) (lf 2007269) (lf 3187075) (lf 62125695672337))) (node (node (lf 1138699) (lf 1745097) (lf 112434676557187076642734132) (lf 113261375242286)) (node (lf 10330573028832560988180) (lf 12322848423038629232654) (lf 3457297) (lf 16912449632)) (node (lf 15637815465) (lf 53332287332377) (lf 3473761) (lf 15637815465)) (node (lf 98968060313746) (lf 108807751456828358694338600) (lf 11677319184) (lf 98968060313746))) (node (node (lf 1171471) (lf 118211393151111) (lf 70926621024345) (lf 15369420854)) (node (lf 10478164998020038606860) (lf 53331750395921) (lf 3457327) (lf 138554169589866)) (node (lf 1053936882281627786) (lf 14765605018) (lf 3391851) (lf 1053936882281627786)) (node (lf 1396146674501828646) (lf 129758144315562) (lf 475160) (lf 1396146674501828646))) (node (node (lf 82209907429028706310520840) (lf 8560262142083443769480) (lf 14020102025498824769596) (lf 16912449594)) (node (lf 1482921) (lf 117661972979858) (lf 3522875) (lf 1482921)) (node (lf 26941189316623) (lf 53332555800657) (lf 3539313) (lf 26941189316623)) (node (lf 11511308765289616048152) (lf 139104127639725) (lf 786460) (lf 11511308765289616048152)))) (node (node (node (lf 11208351879) (lf 138551150149804) (lf 132506990543024) (lf 1876131)) (node (lf 1237015) (lf 14027432139) (lf 3293443) (lf 15369683030)) (node (lf 819747502366670982) (lf 12617996332616565440534) (lf 3293523) (lf 819747502366670982)) (node (lf 11879702697) (lf 1612345848116297798) (lf 3416479) (lf 11879702697))) (node (node (lf 5033385995) (lf 1876181) (lf 1135043461982748852) (lf 15369355310)) (node (lf 32437539397643) (lf 113813078204559) (lf 3375385) (lf 16107044965)) (node (lf 1400875) (lf 136903762043081) (lf 3162467) (lf 1400875)) (node (lf 7852204085) (lf 132506789159081) (lf 14362001424) (lf 7852204085))) (node (node (lf 43433863553039) (lf 7047028807) (lf 13872528070710125068344) (lf 136351656640566)) (node (lf 10335993998) (lf 62128917192721) (lf 3359031) (lf 10335993998)) (node (lf 7315234859) (lf 53332555702301) (lf 3539307) (lf 7315234859)) (node (lf 12416639143) (lf 62129722712109) (lf 1875992) (lf 12416639143))) (node (node (lf 1204243) (lf 12175202411205714526218) (lf 139104664395965) (lf 1876035)) (node (lf 1876149) (lf 6241853525) (lf 3178821) (lf 1876149)) (node (lf 1360112928808026126) (lf 12987084341976450662480) (lf 3473779) (lf 1360112928808026126)) (node (lf 16711622837) (lf 9298226494919463764140) (lf 16107044892) (lf 16711622837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7e2e081950c75 0xaba370c38d07d5 0x902371c2cf06de 0x99416146e584da) (w 0x164c26a46e7858e 0x1abc1d486b48dd3 0x1bb619e85e08dd7 0xcf42f246ef8752)) (q (w 0x1aba378c6d90d66 0x1642376c6cf0dda 0x164c2b746f38b26 0x169426846f58b22) (w 0x1be62c985348def 0x1bf61bf86fb8b22 0x123237fc3a908b5 0x1632380c4af0b46))) (q (q (w 0x16942d147038b4a 0x1c1e24685310e0b 0xb7c2e2470986fe 0x12a42a5470b8d9a) (w 0x1632387c3a50e1b 0x1c4624687058e0a 0xd42389c70309bd 0xa7c3724715850e)) (q (w 0x15aa38cc2c50e2f 0x168e2d1871b8b4a 0xfac281858b0ac5 0x14ec25c43eb8466) (w 0x158e08681788a07 0x12322c5c6f70ad5 0x90c16345ad8b5a 0x1c7616f837e8def)))) (q (q (q (w 0x5ea38cc719058d 0x1bd4205471f8292 0x123c1ee83a908c2 0x62402283d68deb) (w 0x5a40b584848e43 0x1c961f7841a8e47 0x1c9e2ce859f0a65 0x193a394c617001d)) (q (w 0x166a395c63100d6 0x14ec29c472d895e 0x14662b985188e5f 0x136428dc53b0a35) (w 0x1cce25384e28e63 0x3a39ac59f09dd 0x186c00747378c5e 0x1cee307800e8e73))) (q (q (w 0x133c11984a30a11 0x1cfe17a800e8e7b 0xd5a2d4c5a90919 0x135a3a0c3690506) (w 0x19434547438952 0x19400747458e72 0x1d141b686170d12 0xdbc1b8869a8e8f)) (q (w 0x18ea3a3c7470e93 0xd623a5c68b00d6 0x1ac31c473f8e7e 0x1d363a5836d0d12) (w 0x3a30fc61f001d 0x137a3a7c0c10186 0x1c4c0ed47518b4a 0x1c4e35a865308be))))) (q (q (q (q (w 0x1d4e1ca83970905 0x148a3aac5930a4d 0x182c00745238b4a 0x135c2b985aa8eaf) (w 0x12b426d44d7891a 0x1d6e296817d0eb3 0x7723aec3690481 0x148c298475f8366)) (q (w 0x16723b1c31d0ec3 0x1ac06f47658b3e 0x12ac29c837c8ecf 0x1dae0cd81008ed3) (w 0x4023b6c06b0311 0x8ca3b7c69f0c2e 0xe5c242477189fe 0x18bc0804773872a))) (q (q (w 0x128c26747758d92 0x15ec21444a381de 0x2441aa44cf894a 0x1dae0cf876a8eef) (w 0x19a43bcc36d0ccd 0x19403186368ef7 0x1dfe0d182288efb 0x82c3c0c73509c1)) (q (w 0x6cc105478383ba 0x1e1e060800e8f0b 0x169629885a50a25 0x1e26249848f0d69) (w 0x1e2e24a84990d69 0x1e3632984970cbd 0x138a3c7c70d0a51 0x1e460be86e98dd2)))) (q (q (q (w 0x3a3c9c28906a1 0x184c00747958c0e 0x1e661c186b08f2f 0x1e6e35784970d9d) (w 0xf0a3cec0e70239 0x1e7e20f841d04de 0x1e86089819f0315 0x1e2c35984970db1)) (q (w 0x9b413984208f17 0x9b414f82e68f47 0x15c23d2c2c5058e 0xcbc32347a78952) (w 0x5c41eb47a98c72 0xa9c20047ab82d2 0x8ec17347ad872a 0x10bc22f47af846e))) (q (q (w 0x15bc25385910f63 0x1ece1ee848b081e 0x1c4a3dac6eb0811 0x77c32980a7085e) (w 0x63c389c18b0206 0x79c24583330f66 0xdb4345806b0d6a 0xccc2ee47b386e2)) (q (w 0x1ee61b686b50f6f 0x4c40ef8027023d 0x1abc37a818f0316 0xb24162861b03ce) (w 0x1ad43dc85dd0f66 0xdc41b6868b00d6 0xccc0d1871283bf 0x1ad40f3848b0bba)))))) (q (q (q (q (q (w 0x1adc35881df0d66 0xdb41b8868b00d6 0x1bd60a4820c83bf 0x2ec33485f7042e) (w 0x1ece0d986688e27 0x27c0f0865303b2 0x137c276871301be 0x3ec10141e183ce)) (q (w 0x16343d847b981ea 0x177419981e1095e 0x1adc35a81e70916 0xdb40ef863b0d62) (w 0x1ec63db845e83c3 0x1eee13c82e906b1 0x15542bc83cf084a 0x5242c684af0f7b))) (q (q (w 0x1774199866908be 0x1abc1c181e70916 0x1d1c060842f06da 0x77c31d81e100d2) (w 0x1ad434586b70d62 0x77e187837106da 0xffa0f0c5930af9 0x10740c382a702d6)) (q (w 0x434359863b0842 0x75c1d386eb0206 0x12942c684e108ba 0x109c2bc857b095e) (w 0x1abc1c186ad0916 0x1ad435b842f0d62 0x79c11387b30f7f 0x77c34d84490ca6)))) (q (q (q (w 0x1acc0d1863a8f83 0x11740eb86eb021a 0x12bc252858d09c2 0x109c3df85790af6) (w 0x1ac435783830916 0x1f0e35a86b7085e 0xf6c1ee841d0d65 0x1f1e1ed841c8f8b)) (q (w 0x108420e82a707fd 0xa3a3e4c0f90272 0x1f2e1aa83590542 0x10bc23b47cd80d6) (w 0x109c25685808f9f 0x1f4e12b80288fa3 0x13823eac069001d 0x15e23ebc57b0b3e))) (q (q (w 0x85c21384770e5a 0xb1a3ecc48b0366 0x1f7600787db84ae 0x80a3efc3610fb1) (w 0x19400780f101e6 0xc9a3f0c44900d2 0xa0c15f836b0612 0x30417a835906aa)) (q (w 0x1f863f087e3815a 0x16823f2c58d08c1 0x85c2c88477094e 0xd84217877b08be) (w 0x176c19e85a18bea 0x77c0f3848b0fc2 0x6cc33247e18f82 0xcf42ec47e7884e))))) (q (q (q (q (w 0x12bc2c6845f0fd3 0x10bc1c187e70af2 0x1a4c224864f0d22 0x122c3f087e78d12) (w 0x1f041b781df03ce 0x79c24587e68fc3 0x2b400747e786de 0x37c14487eb8162)) (q (w 0xb2416247ed86b2 0x3c1b082570702 0x1fb406080c30be2 0x109c21281b305d2) (w 0x1fbe24583830896 0xf6c164841f0e15 0x17ec1b084730702 0x85c32547f18916))) (q (q (w 0x1fbc2f7836108ee 0x1b4a3f7c48b0fe2 0xf6c16482df083e 0x171c1b084730702) (w 0x14d43f7848b0bfa 0x129425385790b3a 0x16342c78591095e 0xffa29ac48b08be)) (q (w 0x107417087ef872a 0x8d41ff47f18842 0x1fc41c983c30f3e 0x10bc29a47f18f92) (w 0x11242d0453583ce 0x79c24582270a6a 0x77c3e087e10fce 0x16863e0833d0a6b)))) (q (q (q (w 0x3cc30b84490405 0x1d942c7420381e2 0x1bbc1ee845d08e6 0x14d43f883730de2) (w 0x11243dc842f044e 0x80c2d085db0bc6 0x1f043f381e70916 0x62c324420383be)) (q (w 0x15141d08103021a 0xea4230858d095e 0x89c19e87f10db6 0x79c24587b90bd2) (w 0x1124330836f0d32 0xdce36b86d10706 0x19403487e30e6d 0x80c34c86a906e6))) (q (q (w 0x80e3e0836f03be 0x1a41b9c7e3001d 0xc8c3f6453580ca 0xd3c19345a181be) (w 0x1bbe12b82c70f4a 0x30406180d9001e 0x1ee411387f10b42 0x1a5c35384490a6a)) (q (w 0x1f041b782030c5a 0x68c20e41df83be 0xf7408686a50c72 0x138423c81d707b6) (w 0x13bc25784a50b36 0x6cc1b0820b09da 0x2ec3bd85f5042e 0x166a101c69b0916))))))) (q (q (q (q (q (q (w 0x6cc23c81d90ea2 0x122c1ed877b042e 0x1f0610b86668ea3 0x1f86245859b08f2) (w 0x137c0ec81b30ccd 0x1a941ee87e1095e 0x17d41b08751083a 0x80c06f809f044e)) (q (w 0x1a6c35486a30ca2 0x119c22381e70d42 0x18ea101c1df088a 0x1d46081810d0316) (w 0xf241d282790ded 0x129425485570a96 0x1d440ed84e109ca 0xe0c05382270f8a))) (q (q (w 0x194c357868b0bba 0x80c1b686b70d62 0x1d24233844703ce 0x199a101c1df088a) (w 0x13440bf86f78292 0x1ba637481d68f8b 0x1f860d9814902fe 0x1a8c328810d0ef6)) (q (w 0x15c22381e70d42 0x1f9e22287490e9a 0x152c21583110749 0x139425284a90af6) (w 0x1fc60eb87ed89c2 0x4343f9c7e10cd1 0xdb435886530d5e 0x80c02b874d0fce)))) (q (q (q (w 0x77c22384450e92 0x165c24d41df83ce 0x3bc00084c70407 0x50e0a1814b0feb) (w 0x117a0a5c0570fe5 0x14d43bd47f38862 0x1fde1b786650c1e 0x52e0a580570fc2)) (q (w 0x52e0a581b30ce1 0x1a6a3fcc33d08bd 0x1efc1c184450fe2 0x13540be818f0d62) (w 0x52c0eb84e3094e 0x14d434947bf80ae 0xdbc3f8c6250d46 0x5243fb47fb86da))) (q (q (w 0x129c26a817f0ff6 0x15c0a581d709c6 0x167c2bd414b8f7e 0x30417a87ca8f7f) (w 0x1d2403180670e72 0x1fde3a5863b0556 0x1e5c06082f50f99 0x1f363be863700ce)) (q (w 0x1ac034860706e5 0xdbc3a6877d0f9a 0x52e0a583738fee 0x52e0a5810d06e5) (w 0x188429a43738d5e 0x176a3fdc36f0d22 0x1fec35047fd867a 0x52e0a5837306da))))) (q (q (q (q (w 0x112430585350c9d 0x1fee1b7814b06e7 0x122c2c687fd08bd 0x5240bf47ff86da) (w 0x7943bc81031003 0x13442bc84270356 0x10bc1c187ff095e 0x1ca435386a10156)) (q (w 0x19440328069088e 0x1a8c35486890e9a 0x77c1b7836d0ff6 0xe923fdc14b00ae) (w 0x6ac18881e50206 0x15142bc8427084a 0x12bc2c687b08a8b 0x1a439c80ab0a8a))) (q (q (w 0x10bc1c1868b00ca 0x1ad435787490d36 0x1ac432984470892 0x122c0a587fb0d6e) (w 0xaec20d414b83be 0x11d41ad83db06ae 0xe9c334821708ee 0xccc37f845b0d66)) (q (w 0x16342cd85dd0bee 0x112c0558545095e 0x1a6c358848b0706 0x19403487390182) (w 0x1ec622687490d16 0x7723fdc1f10bb9 0x194a3ffc4270fae 0x201622388038f66)))) (q (q (q (w 0xc5c25285470749 0x1ffe21387ff0af6 0x194c0868383100a 0x1ac43d886b5088e) (w 0x1ec63a4874d0d36 0x201e2bd859f0a8d 0xc4c18b842b074a 0xc5e3f681dc8627)) (q (w 0x194c08683138626 0x10bc35a8447100a 0x1d3434d86b10706 0x1fec35a47ed8e92) (w 0x1abc3f687b09013 0x1fb6269817e8f63 0x112422288090ca5 0x52c0ef86b70f62))) (q (q (w 0x1f8e3f185d88f63 0x202e3cb85d10a69 0x1f8c40580650bb1 0x1f8c03485d88fc7) (w 0x52c0f887b106de 0x52e0ea844d0896 0x1a6431785350d51 0x1b3c22286a08c5f)) (q (w 0xd843ec87789017 0x202c1c186a90bea 0x20363d8836d0296 0x14d634b862d0a69) (w 0x1ec41b7880d088a 0x10bc317414b8296 0x18bc35385350c5f 0x6941ff841a8a6b)))))) (q (q (q (q (q (w 0xb0435282830842 0xca41c082c905be 0xe8412183a708d6 0x129c2988549074a) (w 0x122c26884d5095e 0x1a2434f844d1016 0x18be1b6836f088a 0x15c0bf81490ef1)) (q (w 0x1ec4222836f0e9a 0xd5c13c83c8901b 0x12941ad846f0aae 0x77c40684d30c5e) (w 0x3042df86a9085a 0x1a2403280690e52 0x11143d8836d06de 0x202c3a68383021a))) (q (q (w 0x52c29a844d088a 0x1ec41b7836d0fe2 0x40c0d581e48297 0x13b40bf820908df) (w 0x11dc2cd84af09a2 0x5242fa8361042e 0x1a9c055842f0ef6 0x1a403284470e52)) (q (w 0x1aa4344874d0ca2 0xdb40a583730d46 0x122c02b87b106de 0x126c000414b83be) (w 0x131c0878373893a 0x1a740d780ef0d42 0x64c317c6150cf6 0x82405e80bf0322)))) (q (q (q (w 0x524106817b02fe 0xb0c132825a8f63 0xc14487f1858e 0x2bc055800e901b) (w 0x204639a8546901f 0xe0c0d983a10412 0x1a9420e83a71027 0x166c23c83db07ba)) (q (w 0x63c0bc48158916 0x129c40a84d5102f 0x1d7c26f84e3095e 0x1a84086877b0292) (w 0x1aa41b086a30f82 0x194404f869b0bea 0x1d24344880d101e 0x1f0630b814b01be))) (q (q (w 0x62c0118133023d 0xf7435281a3083a 0x55a40cc61707b6 0x206e0c5818d0336) (w 0x12bc26f875f0206 0x85c40c84790b36 0xd84351848b0ef6 0x27c34d86a90bea)) (q (w 0x1a24406880f0ca2 0x185c0a580df0e92 0x205a3e0c7c10c72 0x12bc252881509a6) (w 0x43410684ed09de 0x1d942b648158292 0xf7416f840f08f2 0x122c0c781a30d4a))))) (q (q (q (q (w 0x8a40b48156902f 0x18e440b88198312 0x1a8c35085bf102a 0x30c05d861706c2) (w 0x20562fa86a9042e 0xe9c31c81a30841 0x116c0a482c90d4a 0x163c10683810dfe)) (q (w 0x12bc25284ed0a66 0xcf423b859b0b3a 0x111c35386a1085e 0x1dec10b88150ca2) (w 0x17d41b087c10176 0x1a6c35186a90bb6 0x14ce0a581df0916 0x5a43e0c80d02ad))) (q (q (w 0x1a2c30d81890452 0x111c37548158e92 0x4fc0c68027023e 0xb0c1628279079a) (w 0x15b4207840b0592 0x167425784a50aaa 0x1acc1ee84790b36 0x20540c7819f0346)) (q (w 0x1a2c358861b0916 0x85c33448158e92 0x1f0240bc5f70d6e 0x10b423a47c18c36) (w 0x6ac25281d30b3a 0x103c04e87830ada 0x89416487af0cd2 0x37c16280a70176)))) (q (q (q (w 0x46401180270ca6 0x1d24345848b000a 0x186c3b5818f0bba 0xdb40d186b30d5a) (w 0x1ddc06f456d8206 0x15b40c6476b8182 0x66c35987c107ba 0x1dac39c86b10346)) (q (w 0x1a2c406881506b6 0x205c40c836d0e92 0x186c40686b703be 0x1d24299836d0d16) (w 0x2641b9456d8296 0x16407780d3098e 0x5fc0c8819300de 0x434357405982f2))) (q (q (w 0x794069c65300df 0x130c26980590206 0x6ec0e484af094a 0x87c27684ef0292) (w 0x2ec38980d90cd2 0x1adc355867d0c32 0x1dde108836d0bee 0x12bc261806f00b1)) (q (w 0x19f430c820d09da 0x64c077406f8d56 0x127426381790322 0x2f405f80010936) (w 0x1aac33e861900de 0x64e0d9820880df 0x134c24dc4a509de 0x524357875100de)))))))) (q (q (q (q (q (q (q (w 0x8441b681bb0cd2 0x37c4078653043e 0x17742fb86b10eee 0x1ce4008856d0c76) (w 0x1a2c30d880d0ed6 0x1704114814b0e92 0x1be299836d03be 0x6cc104878103b9)) (q (w 0x29c35787510eef 0x15123a8c14906da 0x1acc1c186ff0e06 0x1e7c357842f0666) (w 0x194c22380af0d6a 0x3d40b886690ea2 0x122c114821100de 0x1ac435b86ad03be))) (q (q (w 0x1ce42b6863b0bba 0x1d24345880d0ed6 0x1be299836d0296 0x15f40bc846f084d) (w 0x52425284a709a6 0x1c4c33484ef09e2 0x1abc06f842f0706 0xcce22380af0d6a)) (q (w 0x434279874302f1 0x5240d986af0412 0x19a4237c36d042e 0x1bc0c783330ca6) (w 0x1ac435b876b0e72 0x20342b6863b0bee 0xdb40a587490d16 0x1ce2037c1df0a66)))) (q (q (q (w 0xccc06f87038182 0x19a42378653101e 0x186c40685f7031e 0xcce3a4836d0d16) (w 0xe0c23b872d0a89 0x203c35a86af085e 0xdb430d848b088e 0x194c3a8866888df)) (q (w 0xccc114821108de 0x15b431d806f06b6 0x1ac434585dd101a 0x77c299836d0d6e) (w 0xf3a037c7490296 0x59c0ab43338706 0x14ce2cf84d288df 0x7922a2c80d101d))) (q (q (w 0x62431c456d836e 0x1cb60d981d88e27 0x1d4607380e90319 0x5a411447c19036) (w 0x11be0ef815708de 0x11bc0c481a30f49 0x95c163834f064e 0x36406180c1001e)) (q (w 0x1bc0a587510b42 0x46e073811a88df 0x183c1c1842f0fbd 0x189430586210bd6) (w 0x1cdc39c800f0c5a 0x1f4c13880348bd7 0x87c11440358236 0x3d407b811b834e))))) (q (q (q (q (w 0x9c4058803484e3 0x3042f58257058a 0x111422481df0186 0x77e0a5846f00de) (w 0x2c4056800b0bd5 0x11240a580df0b42 0x1bba237c06f088a 0x3040ef85eb0162)) (q (w 0x11240a5846f0186 0x191a0a5c06f088a 0x193a0efc6750292 0x1a5a237c65306de) (w 0x1ada2f5c6b506de 0x1992377c69906de 0x17cc1c183610fb2 0x10bc1b786930d22))) (q (q (w 0x1f4e02583588f4b 0x17740f887b30f85 0x11bc2f586ef0f4a 0x1bc22284490296) (w 0xca43fd845e80df 0x1e9617182408297 0xbc415482c10802 0x1f0e1ac83570642)) (q (w 0x5fa3ecc1b3041d 0x12b427b47df821a 0xf4c1ed8478895b 0x17d41c38361042e) (w 0xb1c12b869f0d52 0x17aa27bc36d0916 0x11141b082170f9e 0x13dc34486ef0be6)))) (q (q (q (w 0x1bc24580c1001e 0x11da27bc36d06de 0x20562458361042e 0x111440a842f0bd5) (w 0xa1c34486ef0be6 0xdbc037804709ee 0x12bc2cd80e906da 0x111434b44f789da)) (q (w 0xe1c1e948178d12 0x205c2d082870d3e 0x205423c842f07b6 0xdbc2458361042e) (w 0x16842fa481586da 0x168435448198be6 0x1bc40c88150d32 0x3a427b836d06de))) (q (q (w 0x13de27684af0b36 0x7c43f1c0670fc5 0xd6414386970c6e 0x1bc29a842905d2) (w 0x14d6222836d06de 0x1f8e1b787e30c6d 0x1cfe14380690e7d 0x1a5c3f1842f0ff1)) (q (w 0x122c29a873f0dde 0x16340d980e900de 0x129c2be84ed095e 0x13dc222804309e2) (w 0x1a431b453586de 0x14d4060800f00ce 0xdbc27b804301d2 0xe1c14383d28a6b)))))) (q (q (q (q (q (w 0x54c35c869102d6 0x14d40ba817f021a 0x4fc074836f00de 0x15c27784a509a6) (w 0x1a8229ac4f70086 0x1d340bf87e3821a 0x134c09f836d06de 0x13dc02b84ef094a)) (q (w 0x1fe60f887f889ef 0x17ca27bc53509ed 0x10c39f86ef042e 0x14d6074836f00de) (w 0x1f4e19187d3001d 0x14d406f80b1015a 0x24417b453581d2 0x206e10b85f4902b))) (q (q (w 0x82405d85350d52 0xdb40d984f70fb2 0x1cfc33244f7827e 0x1bc00480ad01be) (w 0x3a427b877906de 0x20763fc85d88a6b 0x5fc26884af0b1a 0x19c2178637021a)) (q (w 0x3c37786970d22 0x37c02b80430e7e 0x4fc1b7806f0916 0x3a427b8779088a) (w 0x2c43e9481f8a6a 0x13dc3bc8535103e 0x1a43ed453581d2 0x304332800f050e)))) (q (q (q (w 0xdbc0378535008e 0x13de07484f70ef2 0x1f6a29ac09f01bd 0x54c00787d380d6) (w 0x5ac3e180470182 0x193c1c3828707a6 0x1f6e07484490cae 0x1eb60c581a30f59)) (q (w 0x1ca403581190586 0x5ac02380c102a6 0x3a4328838707a6 0x1f6c34482870d3e) (w 0x1bc27b836d06de 0x2ac3b38152903f 0xd5c18282f70012 0xf4c0b5881f06b2))) (q (q (w 0x1a243288287070e 0x1bc27b87db0d3e 0x13de074836d06de 0xf623edc10d0749) (w 0x1a24143881f870e 0xdbc037869f0c2e 0xe1a410c4f706da 0x2072411c0ed0722)) (q (w 0x122c2ce84a50b1e 0xd842f9482586de 0xf6c245882508e6 0x10bc224846f07aa) (w 0x1bbc1b784450d2e 0x208441183d9050e 0x139227bc06f09ee 0x1241ec46ef8952))))) (q (q (q (q (w 0xe640eb4821808e 0x1abc3fd848b08ba 0x1a2c3a484450d6a 0xd6c1748351050e) (w 0x15f423b8429084e 0x129c2c6859b09c2 0x13bc27884af094a 0x122c0d9820b09da)) (q (w 0x11de27b86b700de 0x1eb60b587ad02a5 0xb0c1ec83d3004e 0x1a2c1438069058e) (w 0x1bc22488230e92 0xb1a412c4f70c36 0x1eb41e94827850e 0xb0c013838707b2))) (q (q (w 0x1d243458287058e 0x13dc356861b00de 0x111421786b48f5b 0x1a2c03487ac9053) (w 0x194c23b88290e92 0x17dc39c8217104a 0x1adc06080c30cd2 0x1f0a23bc0bb09ee)) (q (w 0xa1c1ec83d302d6 0xaa41b547ad9046 0xd641ab83d305e2 0x1f0e03784771046) (w 0x8412c823706d5 0x12942c7814b064e 0xd6c1a484730b3a 0x1ad435b88290916)))) (q (q (q (w 0x194c222861b0fd6 0x1ab423b87ad0892 0x1bc3e1828509ee 0x96622488028297) (w 0x9640eb87d70851 0x1ce4033863b021a 0x52c1aa82e905ea 0x1abc35b882907b6)) (q (w 0x112432984451012 0x10720a5c4f708ee 0x1bac31d86b30302 0x135422e817f074e) (w 0x138c25784a70b1a 0x1ad402b848b09be 0x1ecc0eb4349827e 0x202435b88290692))) (q (q (w 0xf542248653088a 0x13dc411806f0296 0x107c13782e486d7 0xe7421347d7883a) (w 0x12bc28985790562 0xb4c375845d0b1a 0x19a40d987d70d66 0x43431d81810b82)) (q (w 0xa140a583d506d6 0x122c40487c304f2 0x194c35b882900ae 0x1abc22286b50892) (w 0x11dc3d6868b1046 0x52e27b806f0d5a 0x116021804507b1 0x52e03788230296))))))) (q (q (q (q (q (q (w 0xa1c356861b103d 0x52c3a4868b00de 0x5ac0a9436b89ee 0x1941b5882307a6) (w 0x1d24345806b050e 0x13dc30d806f0296 0xc1419188148297 0x52c06f835906ae)) (q (w 0x1d24345436b88ee 0xdac14682870fd6 0x186c23b814b01be 0x1a22037c06f09ee) (w 0xa1c0a5c68b06da 0x162c0be436b8e92 0x65416f810d0826 0x122c03385bd0c6e))) (q (q (w 0xe02209c05706de 0x15c425485370fd2 0x16f416f840908ef 0x1e5c17a835506b6) (w 0xfbc34a83a90826 0x1a4424583d507b6 0x122c23b441386de 0x1bec230447786de)) (q (w 0xcf40f884f78702 0x1a541d482df0bb2 0x122c0c085bd0fae 0xd541ad806d06de) (w 0x1124237879705ea 0xdbc34884450bd6 0xb7c0ca84108ae3 0x1fe23e1c48b0df7)))) (q (q (q (w 0x8942ec8485085a 0x1a541d484608fd3 0x17643eb833d03e2 0x1344257858d0fd2) (w 0x19c31b810d02fe 0x104c09f83d10ae2 0x1a443f580df00ae 0x1bc245836f0c26)) (q (w 0x11bc142828d1046 0xa1c22285eb0892 0xfbc1ea441386d6 0x1b7c09f86b30ae3) (w 0x129c26a817d02fe 0x18ec08681d709c6 0xb4c3da47e980de 0x122c1ed83ef0d66))) (q (q (w 0x121410882088f6b 0x4fc1a4842d0cd2 0x15ac27787b507aa 0x137c27084af094a) (w 0x208c222806f03ae 0x4f4080434986d6 0x9a4135821b0446 0xca42168327090a)) (q (w 0x109a135c46108ba 0x8441ce8485085a 0x144c2bc82090562 0x9ac2c684af09da) (w 0x1f5c35982d30dd6 0xf440c0814f0cd2 0x9e4037848b027e 0x1ab430d84450bd6))))) (q (q (q (q (w 0x15c3f483490206 0x1a2c2e088230d5e 0x9ae1b5844908de 0x76423080b300f5) (w 0x12ac26f85910972 0xb4c37584af094e 0x1acc2b5856f0aea 0x61c1f787b5031e)) (q (w 0xd24081826b07aa 0xbd41aa83670482 0x1ecc3f480670e72 0x208c037848b0bba) (w 0x1a2c35685eb050a 0x202406f80570d5e 0x1114146861b0fd6 0xdac224828708de))) (q (q (w 0x1fa2135c4130b82 0x208c02b80670ff6 0x1ce435784450d6a 0x19a40d980490182) (w 0xdac224865304d6 0xd2621684828563 0x15ac2c687b508be 0x111435a806f0916)) (q (w 0x40c09f818c8827 0x137c27681d7041e 0x894013818a8957 0x1ed41948489064e) (w 0x12ac257856b0826 0x1bc2e087e90827 0x1fac35780bb1046 0xa1c345834d069e)))) (q (q (q (w 0x6cc02480c10e72 0xac4404826b0cd2 0x112432984450c36 0x104c31d44b986d6) (w 0x202425c85c100be 0x19a439c81b30562 0xd3c1a680c10d16 0x2ec222806f050e)) (q (w 0x186c3f584490ca6 0xac61b5826b0092 0x12ac0eb810d0c75 0x121a209c4df0366) (w 0x82c25cc42d0422 0x12942c684ef0ff2 0x122c26f84e1095e 0x8941e884888a27))) (q (q (w 0x43431b818b031a 0x176428981d70206 0x1a441a686650366 0x1124037846f0bd6) (w 0xdbc05d836b088a 0x9ae13580db0562 0x120a2b7c78103ad 0xa1c135459187de)) (q (w 0x17ac0f885d884d7 0xdbc135828708de 0xdac22484450562 0x2ec3ec85d684d7) (w 0x1684032873e8563 0x12bc27682b106d7 0xea416f84090ad6 0x4fc1ed83ef0bca)))))) (q (q (q (q (q (w 0x16c441183d907a6 0x7c42f085d10bb2 0x1f72158c36f0916 0xdac41080c101b6) (w 0x18b440b873f9046 0x1114404836f0562 0xac6135806f061e 0x1e0615383ef05cd)) (q (w 0xb0c3d9c3d304a6 0x1a2c39c8823058e 0xb0c1c387b28fbb 0x1a7c30b8729058e) (w 0x36c3ee836d0d12 0x9ac03780c30182 0x6040a947b38e92 0xfdc24080df0452))) (q (q (w 0xf4c004800d0122 0xd9c41182f707b2 0x1bc3d9835906ae 0xac60f382b104d6) (w 0x1ece32984470d69 0x1f7622384450ca1 0x1f7435384490cbd 0x193a3f4c7b306da)) (q (w 0x1cfe328860b0e7e 0x794035812f0239 0x14048809501be 0xd9c24082f70452) (w 0x476224835906ae 0xb1c161825305cd 0x30406d800f0ff7 0xfbc1fa811d0186)))) (q (q (q (w 0xe1c3a483d30d16 0x186c35686530892 0x1ca2401c26b00de 0x30c06080db0ff6) (w 0xf4c1f783f5023a 0x1a7c30b8689070e 0xdbc1b6873f0892 0x79c135806f1006)) (q (w 0x6cc21542b18562 0xe1e07683868e7f 0xdac41180e907b1 0x1fee41183d886d7) (w 0xfdc0a9480384d6 0x34401882307a6 0x1a4035836b0e8e 0x9ac03780db00ca))) (q (q (w 0x9943c083d286d7 0x1d723a3c2c70586 0x1e061a8875d86ce 0x1bc1b588230e8d) (w 0x1d3c1ac436b84d6 0x102212ac32104aa 0x16f41d482df08ee 0x122c34586910d2a)) (q (w 0x1ed438d841288ef 0xdbc35785c10cd2 0xd6405d84770e37 0x17ac224846f0562) (w 0xf6c1ad836b088a 0x208c03783d307de 0xc8c06f474784d6 0x1d1e3a3834b8696))))) (q (q (q (q (w 0x1114158871b00dd 0x208c1e9844908de 0x1d1c1ab80bb06d6 0xdd4204471b84d6) (w 0x12ac25784770ad6 0x1a5433283a90366 0x54c38d868b0d22 0x1d1c1ab80bb0186)) (q (w 0x3a41ed83f707de 0x17ac41183d907a6 0x122c224844508de 0xdac158826b00de) (w 0x52e3a4814a8563 0xbd4007806702a5 0xd64074804307ee 0x208c06d83d907a6))) (q (q (w 0x1bc1b5814b0562 0xbd41ac426b84d6 0x1ca41b687388563 0x1f821b5c325004a) (w 0x72c2434375821a 0x11de299857a8397 0xd2621283db0691 0xd6c255c42d090d)) (q (w 0x9443ae87928e37 0x1d1e14482c70642 0xb1c1a882510eb9 0x1ed62b9855a8e9f) (w 0x200e1e787e189e6 0x19a440ac1490fb2 0x12240e88482902f 0x5ac0b78188903f)))) (q (q (q (w 0x5a40b68188904b 0x622414c8250912 0x8c08f482b825e 0x20b60c4818d025e) (w 0x30c060861f0e9d 0x95c19280df0642 0x1f04023818c8c3f 0x75c377854a8e9f)) (q (w 0x1d3c31d46ef874a 0x20c6081810d105f 0x902419c61f00dd 0x186c356825584aa) (w 0x184c3478254906b 0xd9c1b4883506de 0xc84037883306a2 0x120c0e8844084ab))) (q (q (w 0xd3411d82a30912 0x9ac037828f0d1e 0x1f62190c049088a 0x4340a483a51022) (w 0x1d44303860f0706 0x3c312860b0c42 0x9ac1b7832104ae 0x30405d82430892)) (q (w 0xc9406f82550092 0x9c40b882e8c27 0x194c35787390706 0x12406086130d62) (w 0x37c05d825504f2 0x956224826b064a 0x10b4192c21b090d 0x163408a845f0202))))))))) (q (q (q (q (q (q (q (q (w 0x18ec257874f1052 0xc9c40b84130652 0x1ce43f583831012 0x194c35a86af0cd2) (w 0x9ac245861b0d62 0x2ec12a84450892 0x104e03787530182 0x12a431984f30f09)) (q (w 0x55c20c855b0312 0xf6c0b883fd0792 0xc2c24384830422 0x1c05883270e2e) (w 0x1bc3a980bb04d6 0xdbc19082c50506 0x1241a6834f0826 0x1e52309c25504f2))) (q (q (w 0x304309800f0ea2 0x50c02c46138092 0x76c0eb84330106 0x163426984e108be) (w 0x12bc25281230986 0x15542ab85bb006a 0x7c410883db0792 0xc2c2eb84870906)) (q (w 0x4419383290e2e 0x19ac331800f0fd6 0x183c2f886750c1a 0x184c0ba810d102a) (w 0x2ec22284490916 0xb1403787530182 0xd3c209836f0642 0x95413c8049069a)))) (q (q (q (w 0x4340c48642806b 0xff40eb81570832 0x120c0f8851302e2 0x1c5c18585e3090e) (w 0x19c43f581b3064e 0xd431286d50107 0x1d4c05d844504d6 0xc84162828300de)) (q (w 0xd341a7841306de 0xd612a82790092 0x1b2c33788150c25 0x2ec13c826b006a) (w 0x156c0a483cc806b 0x13cc0c484a90c82 0xff410581570832 0x120c10883db02e2))) (q (q (w 0xc9c38b830b090e 0x188433787eb0366 0x1d4c05d826b0706 0xc84162828300de) (w 0xd341a7841306de 0xd412a82790092 0x1b5404186ca806b 0x111413580350c4a)) (q (w 0xa0c03787530176 0x104c1b78321058a 0x9e4024834d069e 0x1f84106403584aa) (w 0x13cc37a4083879a 0x156c0c484a90c62 0xff41e481570832 0x120c10883db02e2))))) (q (q (q (q (w 0xc9c38b830b090e 0x196432587eb0706 0xb1401a865b0c16 0x104c1b783210506) (w 0x1241a6834f0ea6 0x1124135806f0176 0x11ba01ac27904aa 0xc86224860b0b42)) (q (w 0x26409680130285 0x11841e783a50386 0x152c05b80b90ff2 0x12a425f858d0aae) (w 0x138427284af094a 0x7c408681db09be 0x176431b8383067a 0x184433c868d0d22))) (q (q (w 0x168440c85eb0d26 0xc3c135848b06de 0xc8404f8279088a 0x2b4007804b105a) (w 0x112401a80df0162 0xf3c0a486688027 0x76427084a50aae 0x964404863b0706)) (q (w 0x20b400986b10d5e 0x1124135800f0096 0x2b404f8279088a 0xd419080df0162) (w 0x2e62cf85568027 0x1d7c1e7814389c2 0x1e54307810d0292 0x189431087510706)))) (q (q (q (w 0x2c419080130016 0xd406f809f015a 0xd62009c26b04f2 0x1e5a01ac0df0646) (w 0x3ba12cc73906de 0x131c21983b1028a 0x12743fc84610fb2 0x1294285858d09de)) (q (w 0x137c270824d095e 0xa408181d70dde 0x176412e827503e2 0xc241b483290482) (w 0xc3c2458351064e 0x1a3433c86110022 0xdbc34883830d1e 0x2072190c1b3058e))) (q (q (w 0x82c1088487085a 0x12bc253858d09e2 0xd2c21585790afa 0xe0c0d9832105d2) (w 0xdbc34986910cca 0x11bc135806f0916 0x2ec22285eb0892 0x30c06082590162)) (q (w 0x95400982c7006a 0xf6c216848484b3 0x82c1e484270422 0x129427785570af6) (w 0x75c37784e1055a 0x19a41c181b31062 0x1ac435788090d16 0x11bc01a80bb04b2)))))) (q (q (q (q (q (w 0x9ac0378013058e 0x4e12a84450892 0xf2a01ac1f10bb5 0x9560a4820d0fc2) (w 0xf6c3a783830c72 0x120c01386a10422 0xc1c394877b090e 0xd5c17b80bb0186)) (q (w 0x1a7c3ae83510ed6 0x994135806f0d46 0x4c0a582c70586 0x18ec1c1825484b3) (w 0x8441ed874f0d5e 0x1dec2438483004e 0x2ec0618307001e 0xd443b5835705ee))) (q (q (w 0x186c35686b10eba 0xb0c132825906da 0x52c135806f058e 0x89c21042558026) (w 0x1bac0d586b303ca 0x13cc1cf820f074e 0x113425284a90a8e 0x1fa432985570ab6)) (q (w 0x9e41c18817079e 0x52405d86af04aa 0x9ac358874f0c76 0x9c00980df0ef6) (w 0x3c12182b906d6 0x52c144861b0ed6 0x37a12cc2550026 0x6cc05d86530a8a)))) (q (q (q (w 0x12a42798209041a 0x18ec0a483cd0ab6 0x55c1fe84190312 0x120c10883db02e2) (w 0xa0c13c806f090e 0x1ab430d82550512 0x964162826b0d62 0xab6009877b0296)) (q (w 0x8a2190c30705ed 0x1f64329832383f6 0xf342ad84a909e6 0x4040c4863b0292) (w 0xfec23e841902ae 0xa2413c806f07b6 0x1ab430d814b04aa 0x4c3bd826b0d62))) (q (q (w 0x112c2a280288697 0x69c20e81330276 0xd2c244821d0202 0xc841aa80bb0d5a) (w 0xb141568439087a 0x186c3b5800f04b2 0x4c0a582550512 0x8dc173836d00de)) (q (w 0x52c1418259058a 0xa6009825506da 0x1ecc3578383102d 0x2094220863b089a) (w 0xa0c13c83fd01f6 0x1ab4009814b04aa 0x1ffa09dc26b0d62 0x1abc0d988310706))))) (q (q (q (q (w 0x744220844d0f66 0x904171813b0912 0xc841aa80bb0052 0xb143bd82ad085a) (w 0xa0c037876b04b2 0x1ab4009814b04aa 0xa6135836d0d62 0x40c08687c10c75)) (q (w 0x1abc0d98383062e 0x27c13586b10512 0xd3406f85450ca6 0x52c12a861b0052) (w 0xa6009877b06da 0xff209dc2e30589 0xe0c40542598832 0x121421687f9055b))) (q (q (w 0x122c1e683cf07b6 0x155c26f84af0b1a 0x18e218bc4e1094a 0xc5c09f8149105a) (w 0x1a8c34d827900de 0x1514328877b04d6 0x9540a586170bb6 0x64a18bc0130052)) (q (w 0x55c0c486390292 0xc5c1088225043a 0x1cb427084a509de 0x1dec13586a300de) (w 0x185c2a28651013e 0x4c12a814b0512 0x52438941938052 0x874277820902ae)))) (q (q (q (w 0xc5c2528211044a 0x9ac351806f09c2 0x151432882890366 0xa40a582550c2e) (w 0x18e218bc0130ef6 0x1d7c081810d0f82 0x64c0f8880b062e 0x194404f877b04d6)) (q (w 0xa2430b85db0a8a 0x4c01482550296 0x8441ed84888327 0x155c277820d079a) (w 0x40412c881e862f 0x6240138115058a 0x52431c874f1052 0x185c34f86a3027e))) (q (q (w 0x20a408a876e8643 0x26c0e2434b8e9e 0x16432881e9035a 0x19ec34e8103022e) (w 0x137426180110c2a 0x16610684ed095e 0x1643fc856d0ca1 0x1dbc11185bf0bb6)) (q (w 0x30405d86170916 0x87410880df0bea 0x7441a58639055a 0xf341ed8483085a) (w 0x13cc254855b079e 0x134c34d8211041a 0xc8418b84a50b1e 0xa2430b80c1001e))))))) (q (q (q (q (q (q (w 0x2ec1a6814b0506 0x1a8c3bd819301be 0x9e413580130052 0xb1202cc06f04aa) (w 0x8a4013816f04b2 0x117c32881e703ca 0x6b634f833d0ff2 0x176c0d687d90fd1)) (q (w 0x12a4279820f0356 0xf6c21683cd0ab6 0x163c02c8489090e 0x3c1908317094a) (w 0x37c05d80c1069a 0x1a8c30b877b0326 0xa0c14480290d36 0x4c0a5825504f2))) (q (q (w 0x4e135806f0916 0xa62be85930ab1 0xf6c02cc4250792 0xd54244827905d2) (w 0x1f4426d419386ae 0x63c3bd817d0366 0x1d243a680570452 0x9d409e41ad8026)) (q (w 0x86c3b783c108d6 0x1d7423f8225043a 0x134c3ef41c58d3e 0x1de42bd8149094a) (w 0x7141aa82e9084a 0x4343f38121035a 0x202c35382ad03aa 0x1a6c02b806f0fd2)))) (q (q (q (w 0x1d340ba826b0d46 0x1a400780c10e92 0x4c0a580650c2e 0x109401483ce835b) (w 0x9562568208838b 0x71413ac3830d41 0x9e417487790292 0x1d243a6835706aa)) (q (w 0x30413586a30d36 0x19430b8069001e 0x1f0a0e2c0130296 0x116c35285950f4e) (w 0xc5e24583a7077e 0x6543e1858b02f5 0xc5c20e86a50752 0x89410e821b0ede))) (q (q (w 0x15c037877b0292 0x1d3413586a30d36 0x6b400985bf0e92 0x7143ae84810d42) (w 0x6b419e869f00de 0x1f8c3e241c58d36 0x122c3fc858d095e 0x1a8c3a4874d00ae)) (q (w 0x6b4009869b04d6 0xc415f8276862f 0x8a420d81a7023a 0xb240f383a70d4a) (w 0xe0422f845b0dfe 0x1ef425785310b1a 0x1a843bd83830292 0x1d741a183170ca2))))) (q (q (q (q (w 0x1bc245835b06ce 0x1d3434f826b0d46 0x1a400780c10e92 0x4c0a580650c2e) (w 0x1a6c0d6833d089a 0x9d40c94031838a 0x9ac35181c50062 0x185c034800f0182)) (q (w 0x52c037801300ca 0x144027862e8063 0x1f0c21583a5025a 0x15ec2a4807b00f2) (w 0x129425384b50ad6 0x134426984d5095e 0x47616f819502f6 0x89c0d381d30201))) (q (q (w 0x106c210848107f6 0xaf4134811d0d4a 0x16fc03f80570486 0x2341748031085a) (w 0xe0c2fa869f0eba 0x52403783570d42 0x3041ac80950ef2 0x19430b8069001e)) (q (w 0x9ac351869b0296 0xc63a480130e9a 0x10ac19e81b30fd1 0x1294298857b0702) (w 0x5ec26884d3095e 0xb2417186a5032a 0xe0c0a480310582 0xba41ad875d0ef2)))) (q (q (q (w 0x1bc245835906ae 0x1a8c3a4874d00ae 0x3c060869f04d6 0x1a6c032861700d2) (w 0x1a84009814b0b7e 0x47629985568063 0x1d32096c3cf02f6 0x9ac35187490dee)) (q (w 0x15ac3e141938026 0x134415684af0752 0x6b60ca817b025a 0x71625384e303ad) (w 0x1a8413583830d45 0x17d410887b084eb 0x11843bd81e70452 0x13cc3ef87e9067a))) (q (q (w 0x12a41d3858d09a6 0x156c21084af094a 0xf3c0c785550aae 0x6b43528275025a) (w 0xc413c82bb0326 0x1a6c02b848b0d42 0x1d243a6826b0d46 0x176c009814b0b7e)) (q (w 0x19cc3d183268063 0xd540ca82bf0eba 0x19b42dd82f506b2 0x2b4009806f0cca) (w 0x3041b7818f0062 0x15c086817d0cd2 0x1124325866f0026 0x1943ea41938062)))))) (q (q (q (q (q (w 0x19a213ac60b08de 0x3c032866506de 0x1a433242778026 0x4c334827706de) (w 0xf6c1e442778c1e 0xaec33982790836 0xe9c1d482f506b2 0xdbc1c183a10cca)) (q (w 0x192c3348675021a 0x19bc22284490026 0x152426984a50aae 0x9dc0c984d5094e) (w 0x9dc06081938062 0x108436942bd8292 0xe040be82df031e 0x12bc253853109aa))) (q (q (w 0x75c13984df09c6 0x7c419e81b3064e 0xaec15f835b0eba 0xd641aa85e30ce2) (w 0x3c2e380c105ea 0x1a4c03280690fd6 0x1b54365836f021a 0x1ac431286bd0cb6)) (q (w 0x9ac037848b057a 0x1114224801300ae 0x7c40e242bd8062 0x4340d985e309aa) (w 0x196c36a86cb0fbe 0x1114224801300ae 0x155c19941c584d6 0x15c3ef84d3094a)))) (q (q (q (w 0xd640098279057a 0x106a18bc03105ea 0xe041e6870b07b6 0x12bc25285310aae) (w 0xc8624584d109a6 0x63c0ca84210d99 0x1d74139832102f6 0x15c03786b90b8a)) (q (w 0xc86194835b0026 0x4b432e818f0841 0xd1c1c181ad04e6 0x15c19083170b72) (w 0x9e415e84450892 0xc9c15d806f06ce 0xd54150828f057e 0xd64009800904d6))) (q (q (w 0x6b601882f5015a 0x194c357880906e9 0x4c02b81c5035a 0xaf401884450892) (w 0x64c33841ad8182 0x64e0d680c104d6 0x1a4a0d6c30d0911 0x1ac41b7800f00d2)) (q (w 0x1abc1b78690838b 0x7c41b785d8862f 0xc5a190c5eb1012 0x3c034832106ea) (w 0x9d42228057038a 0x9ac00982770892 0x1f7c08686e8838b 0x1940d98321062e))))) (q (q (q (q (w 0xc5e222801300ae 0x18841ba81f10ba1 0xc5c0e2862d0c4a 0xaf40c9827504ee) (w 0x1124009805704d6 0x14720c9c031088a 0xbbc27f81c58b2e 0x1fcc21582d70466)) (q (w 0x14c42c6857d0702 0x15542ac84af094e 0xea427b42758916 0x6cc13a427785be) (w 0x106c1ed83c90c66 0x97413982770c8a 0x1d740f8833d064e 0x9e415d82bf06b6))) (q (q (w 0xe0c1ac83550ba6 0x1fac03f80c105ea 0x18fc31a863d0b6e 0x191c32087950c86) (w 0x1cac034806b0c0e 0x1fdc1b787cd0efa 0xc422484450326 0x4c135806f0916)) (q (w 0xc3c0ea844a8063 0xe0c18941938062 0x1d340868193100a 0x1ac41b88013061e) (w 0x64e135803106da 0x10842a383a7073d 0x6542ab86b3094a 0xaec09683cf031e)))) (q (q (q (w 0xba4188835904f2 0xe0c06085c100ae 0x1a4007877b0292 0x1ac430d814b00ca) (w 0xc3c3a6826b06da 0x4b601883710026 0x1acc11481fb0f3d 0x63c0ca821107b6)) (q (w 0x15640bd82090796 0x129425384d309e2 0x15c215857b0afa 0x1fa422685c10d5a) (w 0x194c3bd81490706 0x9ac1b686b10326 0xdc4009830f0e9a 0x4020eac12d0062))) (q (q (w 0x7ec0fc879f07f6 0x63c0ca81e50d66 0x1bc0bf817b0206 0x11342e086ad00ae) (w 0x1dec0a4880f0fd2 0x52c03281930ca6 0x9ac1b686b10c36 0xdc4009830f0e9a)) (q (w 0x7560ea81ab0062 0x13fc13ac5970a21 0x83405f823304fe 0x1d7410885f704ba) (w 0x10b42188357090a 0x109413c83db052a 0x155c2bd83cf0796 0x75426984a509de)))))))) (q (q (q (q (w 0x1dec1c18149025a 0x19f403781930fd2 0x9ac35886ad0d56 0x3c06083710e9a) (w 0x1941b680690c36 0xc418780130296 0x4e018836d0d5e 0xc6034806b0f29)) (q (w 0x1182037c28706b1 0x103a096c421074e 0x40c0ed414b831e 0x1a401180de8327) (w 0x7562c985488047 0xb0a135c3090481 0x944160427780d6 0x107c09b83c284ff))) (q (q (w 0x167c28a42bd8836 0xd241e442bf89de 0xc4e14382c08623 0x3a18bc06b058d) (w 0x80c27f43218ba2 0x3a101c2330002 0x1cf407740f181e2 0xd1e18584828667)) (q (w 0x117a1a4c53b0ae9 0x10bc1a5c48d0e0a 0xdd6383837a86d7 0xd541a88049051d) (w 0xffe15483fe8703 0xf22209c1a70839 0xe9c210445f87ba 0xcf437e846088df)))) (q (q (q (w 0x20ac0c644618752 0x12402082c288ff 0xfd61fa83d28917 0xdea1a4c3490a71) (w 0x102224ec5270df2 0xb341bf44a5859e 0x4be097879c859b 0xdd2253c5a70919)) (q (w 0x167c2d344a986c2 0x11cc257c48d0b3a 0x12fe284823288e7 0x16ba261c53b0a55) (w 0x123410784d1895a 0x137627e84e889b7 0x76624681d90b5e 0x8616180210581))) (w 0x8a224ec49d0639 0x4df834e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(9,95),(16,114363102478471),(17,113810661916807),(20,3039595),(24,932325396812218414),(26,963836846482595895),(34,129207784038539),(44,4280131072690821414986),(55,129206710821018),(65,32644945066126123295129626),(92,3416427),(105,100062000963623),(120,92918531571846),(141,9298244481826961064105),(142,2973999),(150,931003754997875986706373214264),(151,97318457368710),(157,1085481323140268174),(161,2974007),(165,13577600845760602931280),(201,1396207697464320022),(214,1139545411738575036),(226,3187027),(229,1139531664621740211),(234,3449191),(236,4722789852024635015190),(239,1116988373153439787),(240,3449203),(257,2028448957264014187361744988487686),(298,1950091627960090666),(300,71637488915328902368731308),(309,1026942225639637192),(312,138554639843497),(314,3187019),(315,114363102478511),(319,968388282987135177),(342,65977879126102),(344,118211057238163),(350,9150670557827808493768),(351,2744635),(358,106390194929471083827028041),(392,916185046192899879411166888010),(393,129206576603334),(395,113813011087535),(400,80273610948632),(401,103366375375017),(402,139104597278901),(409,2028448957264014187371642338213922),(419,1139540462862541013),(420,3023201),(421,4722911482202540408888),(437,4722929499349828960312),(441,14351864145614343323654),(442,576514084926357592),(448,1053963273178300620),(451,1868003),(501,2515288693821595292415957181939756),(506,1139539913509281994),(511,9298226494919463903404),(521,132506990739625),(559,13356005721448725102666),(560,2596448044912875746585078376366105),(567,132505111232617),(569,4722929496601989464156),(571,3039535),(575,96218677321870),(581,114363102093451),(589,1878034033922203690),(590,316941969976585270539126882326),(593,15089887040847405711394),(594,111225898279994892219064399),(595,27918336094),(596,4722929486155689426973),(597,139102986403957),(598,3547451),(599,25569525854),(604,139102985822269),(607,15052993570294320398402),(609,3514711),(615,229255959691314),(616,3137851),(619,20335034462),(621,4722789853673566847002),(622,3547447),(623,132503769120937),(641,3514641),(652,3481935),(653,3514703),(657,3383639),(666,10335928343),(689,11142297321521979711530),(695,1418664672638681126),(696,1139543212648317098),(712,1139544862318485724),(721,3137905),(722,2892111),(724,28186771550),(726,28723642462),(783,9335020889029928870030),(879,95665095704625),(880,13429788191944845393964),(881,12322934001327489499206),(882,1026940026280878284),(883,113813011112078),(885,136347026006112),(886,16643833945),(888,136355548889177),(889,3449209),(893,111225898279992692725637137),(895,113643749955257346237980760),(896,27717009502),(897,85221413273696),(900,576514084926324816),(901,131948241231953),(902,3481959),(903,1914086473058533414),(904,25301090398),(906,129207381934287),(908,8412692695292820635790),(909,139100838338653),(910,106390195001530327535124497),(911,11142315338119512449038),(912,8707921645472109117579),(913,139104596893867),(914,1139543212648366288),(915,3121505),(918,1396148323836420118),(919,3514721),(920,2744623),(921,3449143),(922,3416379),(923,1134987379708313724),(924,80273610948704),(925,80273610948666),(927,1666385743700254775),(928,139102114128026),(929,3481903),(930,657604169670852686),(931,9335079440223466274955),(933,78621524475950),(935,1053938531213467790),(937,16980418780),(938,3449175),(939,819735405792378934),(940,3547439),(941,1544761063621574670),(942,139103523545288),(943,1396148323769171990),(944,2892119),(945,13023824702788266934294),(946,3416445),(947,113811198787734),(948,15827882929327721644112),(950,113811266068650),(951,963869287847886934),(952,14315123807345938333762),(953,16980418748),(954,1135006073687965820),(955,2213875031462549700630),(959,132503769120943),(960,1139536064144818376),(961,18136064257745605194104854),(962,1414163272303042586),(963,89070844854406),(964,16644055165),(965,16644964481),(966,136351656714294),(967,2941271),(968,1400645875545718798),(969,120960373612683),(970,783706608773414958),(971,927821796849270862),(972,128649773473888),(973,16644055142),(974,95668787273862),(975,9150670557827808231592),(976,100617059377294),(977,132505715417264),(978,8892357580805304344780),(979,3481969),(980,9150548926544216793134),(981,129206173802669),(982,9298217484420801749146),(983,16107872465),(985,8053850166),(986,3481963),(987,66526896660567),(988,136351858475181),(989,10335445067),(991,3416435),(992,1053938531213361290),(995,132506721845357),(996,76171219020309195453202601),(997,1053957775351300234),(999,14020102025499160313916),(1001,968387732895555719),(1003,1085497266394464432),(1005,13208332681418425950255),(1006,16710811702),(1008,2974011),(1010,15200693644016407478328),(1014,1873523286328262670),(1015,1135037413930401964),(1016,963884133267914886),(1018,2028404384168011861222355525255174),(1020,113643749955257345163845657),(1021,15772237994),(1022,963836847221055574),(1024,11142315338119445266446),(1025,1418692713071067178),(1027,3039591),(1028,136345884762167),(1029,8053899350),(1030,117661636870283),(1033,264950604278680886788049158182),(1037,963839045505884219),(1039,139104060407989),(1040,129207784136843),(1041,227),(1043,129206509420686),(1044,1139531663749259406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253916,get4 s2253916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138e160802104b5 0x1232274c7110dfd 0xea41cf44ed8b46 0x13de283823289df) (w 0xee20b1c16307d5 0xfae1cf83a5024a 0x134610584d10919 0x8a227fc4830c91)) (q (w 0xe9c20e45078422 0x144612386e28a13 0x4820dbc0eb036d 0xe5c220412181ce) (w 0x110e1cb84428883 0x5520a9c0e902a5 0x3a40ab415581d2 0x47e073811e82af))) (q (q (w 0x10fa0dcc0eb0371 0xe541fe443f872e 0x10061ca840087fb 0xc21e1c3930785) (w 0x125437f403180ca 0x93e115824e8a27 0xeda140c22d0501 0xe2c1dc43b78716)) (q (w 0x10de1c784368773 0xfa21f6c38d07d9 0x8bc17743e9871a 0x8ae115824c85df) (w 0x1fe2126c0e50709 0xe5412c4385892e 0x147624c871c84b3 0x1e1a293c0350d4d)))) (q (q (q (w 0x194406452b8c5a 0x118624b84608a67 0x224fc49f0001 0x131c07740018942) (w 0x131e26480ee8943 0x3ba264c4cb01dd 0x140411940ef899a 0x8ce28282328997)) (q (w 0x1232266c5af0919 0x15cc25b448d8b56 0x130629d84c0896f 0x131225dc4fd0975) (w 0x165c29f44c589fa 0x14062cb850a89fb 0x132a263c599098d 0x15a426444cb8b32))) (q (q (w 0x8ce2b482328993 0x147a25ec52f0979 0x14bc24f45058a5e 0x13de29784f6893f) (w 0x12ca258c4fb0961 0x13ec00044b389f6 0x39e073800e8003 0x3a079c0f3001d)) (q (w 0x3a400740ed81da 0x3ae075800e81d3 0x3a27dc621001d 0x18b4007450b8c52) (w 0x14be312800e8a3f 0x402007c5b5001d 0x2c0804007800e 0x3600681008017))))) (q (q (q (q (w 0x4061c482310499 0xe7a126c2a704b1 0xec419942598f1e 0x13b42074539875e) (w 0x14fe14184e28a77 0x1fba15ec3f90579 0x151620d842102de 0x151e243817107f9)) (q (w 0x2c00680070f29 0x141e0f385068a93 0xad229dc3dd0a75 0x1522124c05d0492) (w 0x152e31f81ff0402 0xf4a0a5c3db0295 0xc1c243455587b6 0x10060b584008aaf))) (q (q (w 0x8a22adc3d307b2 0x29c18d456983ce 0x15ce00f80e68adb 0x10922a8c4f70aa1) (w 0x13dc2b245758f7e 0x843ca43e987d2 0xcca1a7c34f0916 0x1022199c3e707ca)) (q (w 0x151c24143e589da 0x122e21c848287cf 0x54a2a3c2870ab5 0x156e1ab83d91042) (w 0x13fa2b2c3f30839 0x122227fc42d085e 0x744220457983a2 0x15222bdc4830912)))) (q (q (q (w 0x5c12745498c7e 0x93e2518566802f 0x10721a3c309068d 0xaba2b3c41f04de) (w 0xe0200bc2b3002e 0xaac2bec3ef07f2 0x163e1b085ec8b17 0xba41ad858b0c92)) (q (w 0x91c2d487550632 0xa6414982ae8b17 0x8ec172841a8533 0x116c1d3857b046e) (w 0x164e3238483085a 0x22cac2d10b6d 0xad4157803b002a 0xc7418c80850b2a))) (q (q (w 0x181431c82470f52 0x116c1d784bf0c6a 0xa642c98649085e 0x146c18c82fb0b16) (w 0x16a42d687550de6 0xaac31a863d048e 0x1ea431c835b0c8e 0xc1c2bd42998c82)) (q (w 0xb3c38442fb8906 0x1ea414c8645075f 0x109404482ee8533 0xa141e94089884e) (w 0xec14043f187e2 0xdfa140c2b5055e 0x162e2d6872f0b2a 0x1024208829d02c5)))))) (q (q (q (q (q (w 0xa340a941638752 0x12241e983d502d2 0xf140b1864507de 0xd6c32386350c7a) (w 0x18ca204c8230c92 0x4241e580ef028a 0x115427f83a107b6 0x1dc40e280890866)) (q (w 0x181431a863d09ee 0xa4c1e444ff8706 0x1124318429d853a 0x754187864709fe) (w 0x129c05c85a903c2 0x190c1c1829d0c86 0x2e43d386410812 0xd6c2c784a7091a))) (q (q (w 0xddc19a83390532 0xa661ba86470b16 0x18ca204c4a30aa5 0xcf42e944ff8366) (w 0x16b214cc6470532 0xa341ab458b8ed2 0x9b41398724851b 0xd5c04982f68b27)) (q (w 0x166617484288b2f 0xd5a14cc2990c75 0xbdc0048093051e 0x163c1ba428f8702) (w 0x167e19885d28b3b 0x167631d86490b3a 0x10022d0c59f06e9 0x10061e983d90552)))) (q (q (q (w 0x167431c84450531 0x15241dd84128b3b 0x10ec14281690482 0x12241e983d50872) (w 0x168e31f83ef0b22 0x9d614082750ee1 0x144419682470526 0x18e2140c2ff059e)) (q (w 0xdf41bf8281088a 0x1cbc2d18645059e 0x208c24685ad0a32 0xf1431a863d0c82) (w 0xeec39242818532 0xdf416482cf0c8a 0xd6c3ae85ad0e5e 0xa6431f859d0502))) (q (q (w 0x16541be42818c76 0x168e39384788b2b 0x169e1b0821706fa 0xd5c17482790621) (w 0x111c318431186aa 0x12e421345ab8366 0x2ec31985ab0416 0x78439a80b90622)) (q (w 0x19041c185a9094e 0xa042ce82990c86 0x16b439785948503 0xa0631d828106b6) (w 0xa6618482a50dc9 0x122225cc59706a1 0xfd22cac3f70f56 0x78421243f5850a))))) (q (q (q (q (w 0x111414745978b52 0x16ae21d85488b3b 0xd422d7c3db0909 0x9022dac2a90546) (w 0xfec24245d1854a 0x17b618187148bd7 0x54a141c2830971 0x10e4120460782d6)) (q (w 0x183e1fb84848c17 0xa0a2b6c3310ad9 0x122c12042838476 0x10c0a9448b8eba) (w 0xf641e9816b0586 0xb242c54611850e 0x185e2a5846a8c27 0xa0431b86130c21))) (q (q (w 0xe1e31d863f070e 0x18ec22285a10c71 0x17b618485ec8b43 0x15221a7c093069d) (w 0xe82308c21d0436 0x109a1d8c3b10212 0xe0c2d481e109fe 0x13fe22486310c82)) (q (w 0xb1c02b80770b6d 0x9e4148829702b6 0xf8c01783c90796 0x143c26584c70962) (w 0x90c00d822b0a1a 0x10cc22a839f0742 0xcd419e83b109fe 0x75405c83750672)))) (q (q (q (w 0x1c042d484a7096a 0x19041c386430706 0x18f418784490c62 0xa0431b86050c6a) (w 0xbe2d086470c76 0x168401787a906e9 0x1844243402f8c76 0x56e150826a80ef)) (q (w 0x6e1d0801b0455 0x1e92135c2a30835 0xb8c13f429185c2 0x164c1a3824084ff) (w 0x9ac2a2429787de 0xd1e27b858684d7 0xd521c3c32f06fd 0x163c01743b185e6))) (q (q (w 0x15ea1f1c63b0c92 0xc2258c23b07f2 0x106c32240318182 0x90c1cf83a7080a) (w 0xf2416482c507b6 0x2e40ea837f0062 0x1c0425385a90a62 0x1c5413c86430706)) (q (w 0xd6c31d835106aa 0x19041408637005e 0xc44164834e8063 0x14c405c87bf06fe) (w 0x190c1c18701094e 0xa1c2ca855a869f 0xa0431b802f06b6 0xd3c1bfc82307c6))))))) (q (q (q (q (q (q (w 0xbc1ad863b0062 0x1904140863707c6 0x115400d839e8063 0x1dc428081c50112) (w 0x18e422286470672 0xa742cf86350c7a 0x16a405c87bf03aa 0xdfc3218383094e)) (q (w 0xbfc32082810c76 0xff200dc02f0062 0xd24208402f8476 0x1212018c2df0a3a) (w 0xfbc1de84690c22 0x11a403b40898e4a 0x10ec2434077877a 0xfec0d385490c22))) (q (q (w 0x1de03b841b0842 0x90430882a90909 0x18fc13983bd08d2 0xfe430541c58612) (w 0xef43088489090e 0x11aa140c63f0776 0x69c2a585490876 0xd2620d842107f6)) (q (w 0x107c24281a50b55 0x152c114434f8c22 0x18441a783fb082e 0x18421a4c349077a) (w 0x9021a7c4890826 0x18441528485061a 0x9bc20a83bd0502 0x10ec242426f8c7e)))) (q (q (q (w 0x104c0d286110a92 0x11ec30b4281883a 0xf8e2ba852486ff 0x121c23582010c21) (w 0x29c3b1440584de 0x19043188379048e 0xca42db844705a2 0x191c2e9833f0c72)) (q (w 0x1dc1ad875d092e 0x191424b86470c7e 0x105624986490932 0xfbc12083030701) (w 0xa64137828107f2 0x1914324841504da 0x125c24c84930c8e 0x18ec31b801b0c7e))) (q (q (w 0x1156249863a882b 0xbac21b82d7068d 0x1cbc18d842706f2 0x15642ae875503c2) (w 0xe0c05381b30792 0x190431881bb0c66 0x16dc13c84470a92 0x18e40b781a707b6)) (q (w 0x1e8c20d82c10ba6 0x71412e8267067e 0x1dc321835b0eba 0x18fc24c86450112) (w 0x113419486350c7a 0x6c22a863b0c92 0x1f841054077882a 0x18c41c181b30792))))) (q (q (q (q (w 0x2ec22386410c66 0xd441aa821104f2 0x190c1858303090e 0x122c14b824107b6) (w 0x124c322864905c2 0x9b414c863b0932 0x105400d863f00ee 0x191c24b863a80ef)) (q (w 0x1de00d80770113 0x191c32283490c91 0x71624b84990926 0xa5e03b801b0c76) (w 0xc2e00d84550c91 0xd3c1fc83ef0b39 0xcfe13784050872 0xcfc14083fb06fd))) (q (q (w 0x18ec24c864504de 0xc2c14b80770036 0xa0624f858684df 0x9be00d826f0111) (w 0x1d7412084390809 0x191432482e105c6 0x18fc24c8493038a 0x1dc13780890c76)) (q (w 0x63c114401b8036 0x2262d1837a80ef 0xcca0e2c21708f1 0x1d5a137c3b3076a) (w 0xa5e32b800d0016 0xa5a185c1a3030d 0x47c0c64297800e 0x24c1a8433f88fe)))) (q (q (q (w 0x55c0c3409386ae 0xc241818354868f 0xd3e03582c48693 0xd0e1a182370689) (w 0x197a14bc657052d 0xd1619e83310fba 0x11021bfc133023d 0x40c0c643b3860e)) (q (w 0x10163ae8354876b 0xf2a20ac14303b5 0x201c212443987b6 0x3d40ce879e88ab) (w 0x11a63ac817a833b 0x3aa14fc29f05c9 0xc142e840eb811e 0x994182c35906ae))) (q (q (w 0x47c07a815688f7 0x1fd2245c7c1067e 0x39c0c6415d82ba 0x6cc0eb44b581d2) (w 0x13fe0a486b0898f 0x19a2287c0c30e05 0x15bc10544ff89fe 0xf6430383d28ab7)) (q (w 0x15be3d784b88abb 0x7721e6c11d0799 0x11ec16145758f22 0xa1c1ec447b858e) (w 0x43c08387f48af7 0x43e15282e6820f 0x1fd2152c75902f1 0x10aa1c4c2310712)))))) (q (q (q (q (q (w 0x2e43df83cf0f76 0x4ee129813a8b0f 0xb8c2a282690589 0xd9c2ab840484a7) (w 0xb8c12d4269846e 0x11be164846e880b 0x155e0a483830795 0x1fd212dc26704b5)) (q (w 0x109a027c04f00a2 0xa8c1ec40518706 0x91c15a42a387aa 0x164e16984108b1f) (w 0xaca2cac3f307a9 0x1264252459d859e 0x167e12a84cc894b 0x16860cf819b000d))) (q (q (w 0x19b400580070e75 0x3a407381868b47 0x15ca2d5c00b000e 0x15ce0c481870082) (w 0x16aa2d1c00d0b45 0xc3422045ab801a 0x1fba186c489090a 0x16de20e8421054e)) (q (w 0x1746031806701e5 0x174e00f806b0f39 0x181609a8131030d 0x66627b819901dd) (w 0x6720d6c1ad0881 0x6b421f419d87f6 0xb4416f8694835b 0x180419e85ce887f)))) (q (q (q (w 0x118616f84608c0f 0x47a305c3ef0839 0x6240c380670262 0x1284051837280cf) (w 0x3ac03680de8c23 0x3ae21785cc80db 0xff2309c3830cb1 0xaa624284870552)) (q (w 0xb9230bc75d0911 0xb3c1be461b8476 0x62c02181568c43 0x4d409880f50c0a) (w 0x4d61d4840a8263 0x15e61f785790b21 0xe7a192c43b0649 0xf741f2445588aa))) (q (q (w 0x5241e543e58922 0x1896398817c8c0b 0x1b72314c2870585 0x18b63c486b7092e) (w 0x18be1c1870f0919 0x1ad2318c32f0f6d 0x18ce31885e70662 0x39a31ac7fd0d35)) (q (w 0x18de06f80c10186 0x18f631986350d4d 0x18fe2ec83310d11 0x190635883310bc5) (w 0x19160cd821d0451 0x1c82324c043030d 0x19240c5467982a2 0x4dc099818a8c93))))) (q (q (q (q (w 0x94e11a82528d3f 0x178c32080a70939 0x16da24ec6b10026 0x56c16046e3877a) (w 0xe6c0be415b8532 0x654208849d0d96 0x171c321865b05be 0x1d643d3806b088e)) (q (w 0x12641bd853d0a6e 0x15c35880130da6 0x29c0d985748737 0x1b2c32d8671021a) (w 0x63c0d18643088e 0x178c1ad839b0842 0x1c6402b82730652 0x1af414c815b0612))) (q (q (w 0x9020adc3430d46 0x5bc1264273887a 0xa661ca83fe849b 0x18d21a1c027023d) (w 0x123c3e7439b8c62 0x67607e819c87ff 0xe2224ec0130035 0x1264310438981ca)) (q (w 0x8fe11f82688a6f 0x13a2134c0f50dc5 0x123c1b544e9892a 0x14f611a853e86d7) (w 0x9ba199c38d0665 0x384083426f8716 0x14e61c58538820f 0x167229fc36d0ad9)))) (q (q (q (w 0xdbc29b456d86de 0x15d624985a68a6f 0xad20b1c49502c5 0xdb412382d100be) (w 0x7360e68228856b 0x14d21b6c66d0b45 0xe0c1d0459d80ae 0x169e143847a8b47)) (q (w 0x14ca310c7b90451 0x9c1bf46318e8e 0x7e410d82288c6b 0x1732371c5ab0c87) (w 0x17ca372c69905a2 0x55a374c5b305a2 0xf4402586ef82d6 0x1bd603582770312))) (q (q (w 0x9e421582e906a5 0x61c32486ee86a7 0x1bde0fc82288ddf 0xe8a11ac2350fdd) (w 0x101418b46f9848e 0x7e42a4440584ee 0xe5420e46fd83f6 0x8d41e146ff8726)) (q (w 0x18de08c8636846b 0xd62381c0470ae5 0x13c03e470584f2 0xf4c02581528e0f) (w 0x17403d415387aa 0x1ee110848480bb 0x792110c0690275 0x2bc25a41b5836a)))))))) (q (q (q (q (q (q (q (w 0xb4c345470f8156 0x6dc0f247118b82 0xb9c14386e68e27 0x2c00684b48e2b) (w 0x12d60cd819f0b42 0x46608c80af03c9 0x1c005800d0a3d 0xa2c3f845a18d8a)) (q (w 0x2ac06f428b8006 0x107c15d83d28e2f 0x1c763ce81e48e33 0x17aa191c1a70645) (w 0x1b222f5c3fb035a 0x1cda364c6c5085e 0x2c006851f085e 0x3b2364c6c9000e))) (q (q (w 0xe44003800b001a 0x1c9e21786da8e43 0x1ca6100819f0451 0x13a395c3a908b9) (w 0x35c06a80990136 0x12fc21a84a28133 0x35608b81e48137 0x110206bc441090d)) (q (w 0xbe154830d005e 0xbe017816f0619 0xffa11ac2350b6d 0xc82186c48f095e) (w 0x1c2ef800b001a 0x1c29743218bbe 0x10d635e800d0016 0x123e006800701d1)))) (q (q (q (w 0x3400580070f2d 0xfe417244af8d1e 0x193a297c41d0842 0x1812398c691021a) (w 0x4341c18179023a 0x10d414b84fb0292 0x74c005800706da 0x1c7a04ec1b9013a)) (q (w 0x5f20dcc149079a 0xe0c08683c9023a 0x15c0dc864b0cde 0xd6406f815b04f2) (w 0x23404587cb02b7 0x22e060800903a6 0x23c04a815b00d9 0x2400680c10116))) (q (q (w 0xc2400d809d000a 0xc2412082670026 0x11ac2228447090e 0xf6c1f783f9082e) (w 0x137c3bf8485072a 0x1b611481a5031e 0xe0c3028029084d 0x11dc0bc40298366)) (q (w 0xe0c086808b884e 0x111c14b84fb0366 0x15c421a873b0292 0x2c003854901d2) (w 0xe5c21d8721001a 0x137c3bf806d085a 0x1b611481a5031e 0xe940ee83150855))))) (q (q (q (q (w 0x1c3439981e1011b 0x43410484f309e2 0xe0c18585490292 0x3a427d8571086a) (w 0x6cc390821101ce 0x23e10d821d06da 0x1c04ac2250dfd 0x276036821d0436)) (q (w 0x1dbc04780950015 0x86c2238297088a 0x23e04e806d043a 0x87404780950019) (w 0x122a047c06d0436 0xcc09e812100d6 0x24002860b0a5e 0x107423e846b0f46))) (q (q (w 0x69c03683bd088e 0x11f42094095811e 0x20e0a48082813b 0x6cc08680a70f05) (w 0x1b2c351865b0bc6 0x15441dc40838106 0xc741d0835f048a 0x13143aa81d50132)) (q (w 0x29c1e4855f0ab2 0x199c2eb8383021a 0x192c334866f0b76 0x183433586630be2) (w 0x4400d80830ce2 0x55c07880bb0ae6 0xd443c9835504f2 0xca41a082f90606)))) (q (q (q (w 0x12042358447088a 0xb8c20e83db08fa 0x84422684030842 0x2543058123043a) (w 0x69c03683bd0026 0x1e8c2974011811e 0x1b4008809d08d6 0x4604783bd034e)) (q (w 0xdb4302810d0829 0x29c18583830a96 0x1dbc07384fb01d2 0x1c21a82970642) (w 0xfbc1fd800b001a 0x7fc0f3839507b6 0x1114008820103fa 0x1b403d841c80db))) (q (q (w 0x46008846708ca 0x434302814303ad 0x1542036c1b30706 0x4a41dc829505fa) (w 0xf3c215842704be 0x1b40bc83a1074a 0x1c343a183830292 0x13843df84e50f6a)) (q (w 0x1ee08681b303ae 0x20e081813f030d 0x23e32581490cb5 0x2c00680070e71) (w 0x26624b8708812b 0xc00f81570311 0x3a073c11f013b 0x1ab404a400f8016)))))) (q (q (q (q (q (w 0x4863998516812b 0x2c006800709f5 0xa9426641298d72 0x197c08686ce8287) (w 0x6e6248848c82b7 0x5f40bc803902b9 0x2040d881dc8073 0x1244169853a82bb)) (q (w 0x9160d9865083a7 0xb32152c42f08e9 0x40c26342cd8672 0xb540af86e08607) (w 0xf2a0afc4110816 0xa1c04942d58f6a 0x8614380208613 0x6e61ee82d50371))) (q (q (w 0x162a185c3a70f8d 0xce62fa836105a2 0x162a1a0c103030d 0x4c34d82df06c2) (w 0x16fc2fa83518922 0x107a1b6c1a30d4a 0xb4435286890dea 0xd842c583510592)) (q (w 0x1a6c2df85f50926 0x1dfa1b6c36d0026 0x1d720e3c1c9038e 0x7c1bf41c98ace) (w 0x81610281d8877b 0x16621e6c2fd086d 0x131a20ac355085a 0x105424344778682)))) (q (q (q (w 0x13442d480bb03c2 0x122e0d984d0882b 0xb0a262c2150941 0x4c2087c6e7021e) (w 0x1caa26fc1390c16 0xc943b74517892a 0x162a192c19f0336 0x4440ee452f85be)) (q (w 0x2f400080a30d42 0x12fc0d98785017e 0x1ccc19d833706be 0x16a4384858b0e6a) (w 0x185434e867b094e 0x17d42ed85bf05be 0x4435284990422 0x84c0cc807c8a77))) (q (q (w 0xcec19b835f01a2 0x162c20a80b3096e 0x19ec0ec848d0e12 0x17d424c86150d3a) (w 0x6cc00886a505be 0x16fc3b785db02b2 0x8a439481e703fe 0x1944009869b0a76)) (q (w 0xdb4354844b064a 0xf04235407d8cce 0x126429785be81a3 0x4435280130d36) (w 0x1aa4225807d06b6 0x97c1dc407d86da 0x13420ccc3a1074a 0x133426e81b102ba))))) (q (q (q (q (w 0x7bc08281d682bb 0x8240a083e88363 0xcec19b82d708f2 0xdd42c5859b0e6a) (w 0xf1438084a706a2 0x124c009869d0cf6 0x167a12fc69b06c2 0x97c2ed42d78292)) (q (w 0xb5c35185bf0bea 0x6cc009869b0926 0x18e432886671036 0x1a9212fc6a900fa) (w 0xf3421543258c16 0x1624080836d884e 0x128425184fd0773 0x10c404282ee8783))) (q (q (w 0x129c3df84270856 0xd40ed43cd8a0a 0xe9c1d4832487d3 0x640be83a3031e) (w 0x2ec29a4325802a 0x5fc1f4841580ae 0x1fd21f4c149041a 0x51c0a081eb064a)) (q (w 0x8240d881d703ba 0x43430a869d0cf6 0x7541f486a30366 0x57439a875909ba) (w 0x43425384cd0b52 0xc9601a84c682bb 0x3bc0808433084d 0x2f42fa43e98a82)))) (q (q (q (w 0xc9408583e9093e 0x8240d881470282 0x13740d9878505ae 0x129c26687350f7e) (w 0x185434e867b02ba 0x1f431c86510cce 0x1a9c24b801304be 0x15b4344415d8d36)) (q (w 0x8a20d8c279050e 0x6c41eb83570902 0x1a8c09f817d031e 0x77405d841503ce) (w 0x1e1426382d70412 0x1cd43ac84dd0366 0x16b425384cd0a36 0x1a9424c8651021a))) (q (q (w 0x4c333880b0022 0x57403e8639089a 0x5e20aec69b04be 0x5fa0d8c1610282) (w 0x13343ac84db082a 0x137429384c6864b 0x11e63538497099a 0xb6c2b085010455)) (q (w 0xe8c208815f059e 0x2840fb415f8932 0xeb4264803909d6 0x4340be801502be) (w 0xc940a48077037a 0x6c426381dd03ce 0x1d6426e81d50ad6 0x126426685a90e02))))))) (q (q (q (q (q (q (w 0x11e422680110d4a 0x1a7433d810d0366 0x18e432886670c2a 0x4c12f846d00fa) (w 0xe60ae82110d36 0x194400984790d35 0x2fc2fa40778cce 0x13e405e821882bf)) (q (w 0x128c0e0838483ef 0xf3408085430152 0x5ec0b083e9097a 0x185434e84150102) (w 0x13343ac84a70f7e 0x6cc26d85a90de6 0xd410240a9892e 0x6cc26d83c50152))) (q (q (w 0xcd417740a9892e 0x12840e0834b0852 0x41b981610a42 0x1cb420a80810e3e) (w 0x1efc30a869d0cf6 0x133426e8759094e 0x57c01a81b3092e 0x125c26d80a90d46)) (q (w 0x10cc25140358366 0x21408084290a86 0x129c3df83e9079a 0x20429381d88103) (w 0x51c0a083e9093e 0x4140d980350292 0x129c3df80770216 0x1a7433d86a7092e)))) (q (q (q (w 0x18e432886670c2a 0x57434d801300fa 0x150c1dc40358072 0xb7c00a806080ef) (w 0x4ac0be8411059e 0x1dc25984a3024e 0x6f41928149028e 0x1a740d881d703ba)) (q (w 0x1d6425387bf0c2a 0x1c042b584cd09ba 0x6542df40158932 0x17d2030c41502f6) (w 0x185434e84a3042a 0x102c13083b680ef 0x2060b08165081e 0x20426481f70711))) (q (q (w 0x154c2c4836d02be 0x18410281bd00ee 0x194430a869d09b6 0x44352844d08da) (w 0x15ac26687590f7e 0x18625382450e02 0x40de80850e59 0x109c21481010a86)) (q (w 0x51c0a083c10382 0x42c08280610292 0x1efc26e8245002a 0x1a7433d84a7099a) (w 0x11b432886670c2a 0xe4226815d0026 0x1a9424c807d0c72 0x1a6c12f80350022))))) (q (q (q (q (w 0xd61f7841e802b 0xf64022804708f5 0x1160a482088073 0xdd2030c1a109bd) (w 0x93c1f6407786b6 0x129c05c83ce80fb 0x2e430240818706 0x40621786028153)) (q (w 0xdf419782d10d2d 0x18bc36a412786f6 0x62c00d412b848e 0x63c02b810302ee) (w 0xdec19785ca82bb 0x1ba41c34127824e 0x1b941c3415f8c02 0x49c0af83610dba))) (q (q (w 0x16f416785c8824f 0x12d42d5415f887e 0x59624886b282c3 0x171a0bbc00b091d) (w 0x1c220d8c5c907de 0x4ac36741c182be 0xd7c1ae84be8257 0x434312858e83ef)) (q (w 0x1c006800e840b 0x77e0ef86d4801f 0x1be210cc4d702fd 0x34285422b821a) (w 0x4b2122c00b000e 0x5c42db412d8592 0xbac101424f883a 0x4ae09586968407)))) (q (q (q (w 0x17aa12fc10d0b45 0xce435442eb843a 0x4436a42ef8b7e 0xd2a192c6d70da6) (w 0x1cac36a4339865e 0x16821aec6cb0da6 0xaa21c2c21d0436 0x1b6a1c3c0fb0436)) (q (w 0x1b4a1dbc4990926 0x1a221dcc6730292 0x3ec0d442ef85de 0xd442df41a981ee) (w 0xd4635285f50d52 0x9121e0c1a50451 0x91c36642458d82 0x176419e8696879b))) (q (q (w 0xfb619e867487d3 0xb442e5833d0b61 0x102e1bd837d07d2 0x1b72007c5c3001d) (w 0x175a20ac5e9067a 0xd8430043ed87da 0x17cc1b086988853 0x1b6c1b085fe887f)) (q (w 0x17a419886a888f3 0x10a621486dc891f 0x1572248c3310bc1 0x3ec17544b3850e) (w 0x12de1f7815285d7 0x1b5a25ec2eb1046 0x1a9a264c6770292 0x12ba268c449088e)))))) (q (q (q (q (q (w 0x144a257c245075e 0x172c38585c901d6 0xf0610e83c081d7 0x72a26bc7010fc9) (w 0x137e0db81cb8436 0x135a275c21d0c1d 0x1dc24344f98752 0xfdc0d684ea89fb)) (q (w 0x14bc2e544eb843a 0x164a280c6d90852 0x1bea276c19509da 0x1c9c02845058752) (w 0xa2c2ae40518da6 0xc42145c2870892 0x49c17745138706 0xf62093c7010a62))) (q (q (w 0xb7c23c42ef81d2 0x16341ba870901d6 0xcbc1a840eb8e02 0x12e2197c44d01d6) (w 0xd4611d82850802 0x12ca08dc0f50235 0x208c0ba81270a66 0x10062248447024f)) (q (w 0x148637283610dd1 0x181a293c3750e12 0x102c297c41506c2 0x14ee38085310a4e) (w 0x132436b80810da1 0x40425c836104f2 0xe9c1e1845b046e 0x10a4164853d0a8a)))) (q (q (q (w 0xdd4384858d06b6 0x40631e87010a76 0x1004224844704e2 0x179419886a48803) (w 0x16cc16f85fe8a77 0xb24162815e8a7b 0x150e32086a28a83 0x15162eb83310ccd)) (q (w 0x15262e783310be9 0x1e9c19e85050b61 0x123428086ed0de2 0x1004223850181d6) (w 0x163409684288803 0x4b638083750e12 0x7f40fd81270201 0x7f428084490802))) (q (q (w 0x17c34b41018802 0xdc42c741278b96 0x100600882ea86e3 0xb32275c0fb09d5) (w 0x125409a42cd86de 0xdbe37f879e826b 0x18c2280c0fb0bd5 0xe3403e450580ca)) (q (w 0xc624c803080fb 0xd42166c4970599 0xb44159435187e2 0x8de11b861a8a97) (w 0x14636c80510d99 0xba0bbc16b02ed 0x110427e402f8352 0x1de03b848889fb))))) (q (q (q (q (w 0x1c722a8c0ab0369 0xa3c17b82210156 0xdd41ad83550396 0x3fc03b83f90482) (w 0xbc0d3823f09fa 0x404114863d02ea 0x8fc1ad80d6805f 0x12f40d4807786ea)) (q (w 0x4040ba8229005e 0xea4018402f8c7a 0x19bc33a85bb032a 0xff417d40318ce6) (w 0xd54384815f0e82 0x1a8206bc37506b6 0x27c18d86a30a26 0x90417981b703ca))) (q (q (w 0xba42108133077e 0x2e416484b106aa 0x1c241ad875503c2 0x3e41ba85a9094e) (w 0x86c10e80d7044a 0x35e080863d005e 0x2c003838309f5 0x2e43a98311001a)) (q (w 0x16a4253835b03c2 0x18f406b843506ea 0x404017821d0436 0xd5c14381c08017) (w 0x5d425e837506b6 0x88c03b400d8202 0x404006800b03f2 0x354078400b8c7a)))) (q (q (q (w 0x3dc06180c1036e 0x1e740138540801b 0x3041ad84df03ca 0x5d400683750e12) (w 0x36c06c863d0202 0xa2c257402f8016 0xf6c2ab835c80ef 0x1224018870b085a)) (q (w 0xd6c37980b9090e 0xdd42d484a70e12 0x88c0f3863d0202 0x1c8403b4031805e) (w 0x7ec0fc803109d6 0x18f40808175005e 0x32017c00b01b6 0x1a006c00b01b2))) (q (q (w 0xdd43ce835b0ea6 0x9ca003c1b703ca 0x3fc3ae84870962 0x10f4110828e8063) (w 0x121c25880f30062 0x1c10d837506b6 0x36431e80c30182 0xf040ba84bd0016)) (q (w 0x1e0068101005e 0x16843b784ab0671 0x88c1ba835b0a02 0x1c0f381fb03f2) (w 0x111c080863d005e 0xf7435840078892 0x116c13784748017 0x7cc379876506c6))))))))) (q (q (q (q (q (q (q (q (w 0xdac2d484a7061a 0x1ac2006c42f042e 0xf6c0ac83e102a6 0xd8c22d84750a72) (w 0x16342cd81f306ca 0x85c380836b061a 0x10bc41186af0cd2 0x1ad433e85f702ea)) (q (w 0x1a6c31986190bba 0x108a017c0070d6e 0xe7c0c782c9074e 0x17c123871f06e2) (w 0x54c1ef86b080ef 0x121427b821d01de 0x10441ed82d905ba 0x10cc21881f5026a))) (q (q (w 0x13a426b856b085a 0x1acc36f86eb0e02 0x177435a867d0b82 0x1a6c31986ab0c32) (w 0x72206ac6af1046 0x121424180d7844a 0x106c17187808203 0x116c2cb83a705d2)) (q (w 0x1dc3458101085a 0xf2c04083db04f2 0x1d640ea80b90a36 0x16b42c683830292) (w 0x1ac426685a9094e 0x35433484bd0e02 0x1ad42e081750d5e 0x1c34d86330d5a)))) (q (q (q (w 0xdc2017c447005e 0x1bac26b407785a6 0x19241a340818736 0x1ada080c11301ab) (w 0x3433441a986d6 0x1adc35985dd0bee 0x18f4197867d0c32 0x3407586b4801b)) (q (w 0x4b40d4400d8c7a 0x3ac09586a681d7 0x624081863d0ba6 0x16ac0b583f3030e) (w 0x79c0fc836f0dfe 0xc8c00d877f0346 0xdba075c02f001a 0x3740f2412b846a))) (q (q (w 0x143a0d4c18b025b 0x10140f180df0a4e 0xbc00d818307a2 0x166c15286b68397) (w 0x62403587010a4e 0xf6c017801b0396 0x1b7421480888397 0x72c0d440898d6a)) (q (w 0x224017801b0232 0x87c0e3812b07b6 0x894108836f02e2 0x9c431e802f0036) (w 0x3600680eb0446 0x32044c6df0d65 0xc0404d400d8892 0x85c0e28475053a))))) (q (q (q (q (w 0x3ae3ac871e8137 0x46607b81fb0235 0x1abc35886eb0b45 0x1124017411b8d66) (w 0x1c3c31b402f8036 0x1d4c282806b0f82 0xdd4384835b02be 0x8943a5818a8257)) (q (w 0x10b427782a9048e 0x46c27483830206 0x1acc35786b50d62 0x16a40ea812b0d36) (w 0xbc32281750c7a 0x43c2b7411b801a 0x1ac1438629021f 0xbc31e811b0382))) (q (q (w 0x8942d781348237 0x1c441b84135831e 0x1e8402b806b0e96 0x4d4114821b012a) (w 0x13a42b5851b085a 0x1abc35a87010b5a 0x191408d869b0d66 0xbc0ba863d001a)) (q (w 0x84409f82088237 0x1acc04086b4826b 0x18f40f3800d0256 0x170a040c02f0236) (w 0x16ac094809508c2 0x13ac19082450b42 0x79c017800d0102 0x46c11381fb03f2)))) (q (q (q (w 0x4060cf81008103 0xa7a040c4490101 0xd438c83d30ace 0x208c3d0810107de) (w 0x67437f86430b56 0x34040802f0346 0xbe0898648801b 0x90202ac2e100a9)) (q (w 0x6840174081857a 0x8ec1708080805f 0x68408981868103 0x15c40b484b68227) (w 0x4ae24081c88237 0x6862c885790765 0x10602480410fe1 0x41a024c2ed0405))) (q (q (w 0xc141894107835e 0x208c2ae41a9850e 0x3041d841c1850e 0x40608085aa8393) (w 0x72e1c983950835 0xd0a0f1c0c30519 0x7ce3e0815701ea 0x8620fac0130e01)) (q (w 0x1aca101c013021a 0xfbc2b3400b8016 0x1a2c24b86968433 0x25424b85a08447) (w 0x77c24b86b0846b 0x6e009801b0292 0x8fe2e2810d0b71 0x9be34584930d31)))))) (q (q (q (q (q (w 0x1ada005c00b0d6d 0x185a0b2c3b702ca 0x4c18c427387de 0xa36009837a8517) (w 0xdf214ec0130a39 0x4c1bc42a58026 0xb4e009831c857b 0xaca16cc013063d)) (q (w 0x4c15742b38026 0xade00982b6855f 0x76216ec01306e9 0x4c1a541d98026) (w 0xbce00984cc85c3 0x129a17bc0130b51 0x4c2d642fb8026 0xc36009848c8603))) (q (q (w 0x136a00bc013002d 0x4c12443198026 0xc6e00985748493 0x1c2213ac01304e9) (w 0x4c1f2431d8026 0xc860098460863f 0x13a2197c0130b15 0x4c23943398026)) (q (w 0x74e00981d28687 0x6e204cc0130131 0x4c16b41b98026 0x50e009814285af) (w 0x572102c0130409 0x4c205415d8026 0xd2e009848a868f 0x13e2003c013000d)))) (q (q (q (w 0x4c276435d8026 0xd96009854a86c7 0x12a21b5c01309ad 0x4c00643758026) (w 0x4e00983ae801b 0x15c02f81890939 0xdee26182d286f3 0xb4a12cc2590515)) (q (w 0xdf6053810d0eb6 0x19ba1cdc24705b1 0x47a1cfc5fb042e 0x17c1be43a9803e) (w 0x7fc2d5437d848e 0xef40c443af8402 0xea40c343b1830e 0xcec25f43a98312))) (q (q (w 0x16941524337866e 0xede00487028767 0xc4a1dec1490631 0x132133c26d04ce) (w 0x1272026c2c300aa 0x6cc0454055831a 0xf8c145408b821a 0x21c01f8106831b)) (q (w 0x1c342a783ea807f 0x8b413d857f0996 0x10941c5845704c6 0x91c22a818d00b2) (w 0x4c424e40598706 0x722043c1e700f6 0x3c4083c2410eba 0x10440fa856a8263))))) (q (q (q (q (w 0x98e26782fa8393 0xc3213dc5190619 0xb7c152428b8f6a 0x3ec21d82a8854b) (w 0xb860f882e08553 0x1e3432e80110cc1 0x209c3e043138926 0x1ac3b38023004a)) (q (w 0x68c08740238006 0xa1c413862904ae 0x209a012c06b0316 0x960358025004e) (w 0x43e2498361065d 0xa5c04e824d103d 0xc3e081151052 0x19840878652822b))) (q (q (w 0xd3416485ef022a 0x1f0401382c7069e 0x9403580230006 0x96035833e8047) (w 0xb0c012804b03e5 0xc1208ac06b058a 0x9415c81f3008e 0x454035865704ca)) (q (w 0x3d408f40478046 0xb1c02581570f82 0xcfc011806b008e 0x92023c02300d6) (w 0x3043ab40258046 0x8c023802502a2 0x11c03586570b4e 0x961bd83008047)))) (q (q (q (w 0x12641894047848e 0x194c1a285d48097 0x12e02582d1063a 0x16e4011864f0ca6) (w 0x4561c186cc8047 0x1f20a8c4470019 0xa2c1e7407d852a 0x5c4240829883e7)) (q (w 0x524401804484af 0x1ecc1d481b30c76 0x1abc1c1844d088e 0xe841a0849c84cb) (w 0xbdc0f981d50292 0xdbc359878b0dd6 0x996357838304ca 0xa2e31684010f15))) (q (q (w 0x2e430281a50015 0xa2c0d682fb090a 0x5b40b7866901f6 0x75404640fb8d62) (w 0x134c26a87bf0e66 0x1a6c0d98563021a 0x113422287b30d5e 0x1ac4334814901f6)) (q (w 0xe0c357408d831e 0x1ac431d808d01f7 0x15a403d408d8336 0xe0c355867d0372) (w 0x1194114416d8292 0x1074233822882df 0xea409f81b90d66 0x121435b816d093a))))))) (q (q (q (q (q (q (w 0xe0c22687b3088e 0x15a4036416d8d5e 0xf6c0b583a90c76 0x1ecc357816f02da) (w 0x5b607a844d088e 0x61c1ed86050c75 0x10bc35b8723090a 0x1efc05c8427085a)) (q (w 0x131c0d9810301f6 0x8a400681e70ca6 0x1ad417d82f309ba 0x1ac4046816d0516) (w 0xb5c01f820c81f7 0x40c0c3863b0292 0x1bac39a870d0742 0xe0c35982fb061a))) (q (q (w 0xa2c357836f04ca 0x1aac33e815901ea 0x5c4108808d0d62 0x97a01fc0fb02d2) (w 0x87438681650a12 0x18ec16b804509e6 0x1ecc1d486af0366 0x5a401f844d088e)) (q (w 0x3d407d821102e2 0xfe334808d0d62 0x172a046c1b30631 0xb9a07dc5b103e2) (w 0xf24340415984da 0xe20b6c22d0462 0x4dc3924039850e 0x208c1ea4137806a)))) (q (q (q (w 0x5c63cc86ae82df 0x1aca0d6c3310b61 0x1c4435941b98a76 0x125c003426582be) (w 0x7e404a85a10dfa 0x125c334429583f6 0x9ba14bc1df0036 0xb4a111c2230022)) (q (w 0x10214cc331014e 0x93430b40418006 0x1e2a126c6e70586 0x54215cc151088e) (w 0x10ec1c342c38f16 0xc16316815085cf 0x125c2e54313888e 0x208c2b843198b82))) (q (q (w 0xcfe008813f03be 0x4b21a0c0110979 0xf3c13c824d0ba6 0x8a4006879b0706) (w 0xe242c3412d8022 0x2fc039802b005a 0x85406480bb017a 0x4b40d58045041e)) (q (w 0x136439a80b90a06 0x1b54362817b09a6 0x8a40c785cb0bce 0x1c5a016c011070a) (w 0xc409d80f30a56 0x15c00884490a66 0xe142d081bb005a 0xb6008800d092e))))) (q (q (q (q (w 0x6640c881af0811 0x12b40ea81790412 0x18142af85590eb2 0x40c099841d07b6) (w 0x1161c181230806 0xcc002801d0e25 0x3dc210813d05c6 0x41c0db401d834e)) (q (w 0x141409840338d8a 0x20401981e5015e 0x172c022801d077e 0x18ac36186c50cea) (w 0x8440d380f70daa 0x4400684970646 0x180419f802d0f36 0xd0424e84970cea))) (q (q (w 0x760088295001a 0x1408b80af0e25 0x14cc078400581ee 0x83405d80df0156) (w 0x9e41e7855f095a 0x41a016c4490fe2 0x107c21083f9077e 0x4ac04940338576)) (q (w 0x1401687450066 0xc8c0d3821102e2 0x1ac415c86690d5a 0x3740da8744800b) (w 0x37c2248040805b 0x364144804c8067 0xb42a880f30066 0x884018402d825e)))) (q (q (q (w 0x190c016821b0022 0x55400e8005012a 0x341a08297052a 0x100415c83130022) (w 0x1a002c2b90626 0x1274002868b0446 0x88c0a840058572 0xbac31640078572)) (q (w 0x7f40fd800d0b56 0x760d186ff03f2 0x1bfc18986450dc5 0x1c6200ec1a3003a) (w 0x208c006862d07de 0x3d43d08101088e 0x68c37f801d01ee 0x4641f78100803b))) (q (q (w 0xb60d186ff01ee 0xae4002801d000d 0x1e1b48282800b 0x12c41c08307051d) (w 0xc61ca8176803b 0xa92019c3690961 0x1dcc30b40418932 0x1361fa8350808b)) (q (w 0xdd2016c0f50059 0x8bc02440738926 0x20624a835c8093 0x1aba009c4990025) (w 0xbe41ed869b00b2 0x7414782e90906 0xcc15584030702 0x35a055c005001a)))))) (q (q (q (q (q (w 0x2be05584810d5a 0xa6c13e80a50091 0x18141e782d306e2 0x2e43aa851b0bba) (w 0x5ec26984d509b2 0x127414b85c100be 0x9740c6877f031e 0x1d7412381f90dee)) (q (w 0x1a6c3578171012a 0xc8c05586ab0c32 0x19a420080af0ee6 0x1263588005001a) (w 0x164227845104b1 0x5c424182f907b6 0x100c358801d051e 0x1a6c35782470556))) (q (q (w 0xba424b862d0066 0x3431681a1000a 0xc1c224828e803b 0x121c1f7857d07f2) (w 0x16600282ab0912 0xcc1c084490039 0x763c580050556 0x164401a82370881)) (q (w 0x16410d8225003a 0x3400282ab0f16 0xa7c1e9401d860a 0x55c01681370432) (w 0x190c2d5802f0226 0xaac0d1819d1046 0x1452016c305000a 0x1f5c15a83db0152)))) (q (q (q (w 0xaac01984d10706 0x191c1a086d50d9e 0x1ad433a86c5005a 0xbe2e58005060a) (w 0x136428d82b509a1 0x172c017818f02f6 0x1ad400282ab024e 0x19d400d86470d9e)) (q (w 0x1b140168341001a 0x12200dc2c3060a 0x121421684490c7a 0xe0c05c860507b6) (w 0xa5c358817b09a6 0x63c10d86af0682 0xc1432185c100be 0x1ab4016849d000a))) (q (q (w 0xb0c006801b092e 0x6c00684970cd2 0x141458094800b 0x1600d800d092e) (w 0x1419181a70255 0x3418284970d5a 0x1600d801d0586 0xc6a006c2ab0e21)) (q (w 0x43c2a4401b87ba 0x1da00ec31d091e 0x111c002402d84f6 0xc7429082dc800b) (w 0x126168832e805f 0x166244814b0451 0x121a052c1f10641 0xf62054c6dd070a))))) (q (q (q (q (w 0x1d7a055c3d30062 0xf3434a40af814e 0x40c08680548193 0x35e002801480ab) (w 0xabc149822d04e9 0x17c0ca820481b3 0x7c400285ee81bf 0x92c08883a481e3)) (q (w 0x3c607885ce81e7 0x1cbc02080cb00f1 0xd0a065c2df0a06 0xe0c33741018926) (w 0x184c32d41078ce2 0x45e0a485628227 0x4662f682670481 0xc72093c51b056d))) (q (q (w 0x162421b412d85a2 0x125c2498324825f 0x163439585fa8263 0x3c4217849503ea) (w 0x2b428f40f18c02 0x124435740ad8162 0xae015805c8163 0xac4174853f01ad)) (q (w 0x179c1b282790f96 0x139c28c84c30d6a 0x1a5c32f80bb09ca 0x7b4308405d80c6) (w 0x75c0ee85e703d2 0x1b0c342862b00ba 0x81c36a8145029a 0x1db434b83790cbe)))) (q (q (q (w 0x147c03f81030cea 0x61c0c4801f00c6 0x17600281df027e 0x1b743d3835b00b1) (w 0xb7c00d830d065e 0x89c11286d90f16 0x1ad4300805d0346 0x172c0ef86d50cea)) (q (w 0x38c07283ca8037 0xe601c84b280b3 0x9e41ad83b30565 0x62a02ec35906aa) (w 0xb3c08740638346 0x39610c827280ff 0x4de07a813301a9 0x4ee0c586350589))) (q (q (w 0x108209ec2870fa5 0x18842db413b8276 0x52e00281a3049e 0x12b426380830411) (w 0x1792041c1b309ba 0x125c24c85e70022 0x194a0a8c4930bd2 0x17720aac65d0932)) (q (w 0x37c345415182a2 0x1abc32985c10d66 0x197206fc2650c76 0x13fa0bbc5e5014e) (w 0xa5c00883b90932 0x12640984179893a 0x124c26441318d62 0x5240ba81790cd2)))))))) (q (q (q (q (q (q (q (w 0x124c3ba41798262 0x124c368417b812a 0x124c33e418d8d5e 0x1aaa0ccc0110d0e) (w 0x17020cec6c70926 0x19820d0c5cd0926 0x6ae00286530926 0xe9422283150029)) (q (w 0x1efc00283830856 0x1ccc0ee81d509a6 0x6d6086856309aa 0x6ac0dbc0a702a1) (w 0x19a424b867483af 0x19a4249867683bf 0x7e62ce81dc83cb 0x7ee31681a704d1))) (q (q (w 0x1c3412f83a7049d 0x8940d9820909e6 0x6ac108813102f2 0x7920fec18d03ca) (w 0x142228015015e 0x1354399810d02a2 0x8a40c7818d0ac6 0x5e40fe862d03fe)) (q (w 0x1ec0f240af8356 0x694114819903ce 0x2bc0c681fb02f6 0x674098840303fa) (w 0x2be316844d0356 0x6660ef82111025 0x4e4114879b01a6 0x14008878d074e)))) (q (q (q (w 0x1b40ef4139834e 0x5440f8806d8f36 0x10741ed80050f1a 0x4c400884970272) (w 0x4e60d38179015e 0x13cc20e87b50871 0x8444098209074e 0xe0c0d980870452)) (q (w 0x1e3409881a70806 0x443618685000a 0x4e43cd815b03be 0x2bc0088179000a) (w 0x10b41ed8028810f 0x1e3423680a90912 0x1e6c0088385000a 0x4404381df0262))) (q (q (w 0xa43cd40a9815e 0x207c24383db085a 0x4c401f82350436 0x2bc00880050f1a) (w 0xa60548497010e 0x2a610e821b0469 0x2bc008802903bd 0x161c02b87ec8053)) (q (w 0x4341c1834d058a 0x9043cd827f04a2 0xd9c01987730522 0x2a4014813102f2) (w 0x443c681b30446 0x442258005015e 0x440ef8005015e 0x4340cc4139815e))))) (q (q (q (q (w 0x159c1d3879b008a 0x44002878d0826 0x79c036415b834e 0x56c1ed82570452) (w 0x44002878d0262 0x2bc0148139034e 0x159c022402982f2 0x1b602f8318808b)) (q (w 0xe0c0bf811d0795 0x143c6879b021a 0x2bc008813102f2 0x10b404581de823b) (w 0x4c43cd8383090a 0x5e40c780050f1a 0xa4036811d07b6 0x2bc00880870152))) (q (q (w 0x12140e682348117 0x22c00880a90802 0x21c036811d07b6 0xa601480af0022) (w 0x1b633984990cd1 0x21e2ff84990bed 0x22e12284990129 0x1b32057c1b30369)) (q (w 0x1a5208ec6af0932 0x47209cc68b0932 0x5e4036815b815e 0xfa0bfc029031e) (w 0x83c06280b70662 0x138426087350412 0x29c0d9872d09ce 0x3162228015010e)))) (q (q (q (w 0x7fc045815100da 0x5fc11481e70402 0x4c40148179000a 0x5fe014800502aa) (w 0x666014800502a9 0xf2c0c881e900f9 0xe0c057807b079e 0x1afc34185c9023a)) (q (w 0x113401481790c4e 0x56a03dc1230262 0x5d403d84990dbe 0x544098802902f2) (w 0x6cc10484f30f6a 0xa40bc806d0116 0x86c10e821108da 0xa43c5819902fe))) (q (q (w 0x82a014c02902ca 0x22a03dc213035e 0x6cc0f2407d83fe 0x440d5873303ba) (w 0x17c3148222815f 0x2bc26a817d00ae 0x6942b240af8052 0x440e8821e82b7)) (q (w 0x8040ff817a82f3 0x63c20c80ae82f7 0x75c0a980110342 0x111400a81750452) (w 0x6340868823000a 0xa4231815b02f6 0x56c0bc80110356 0x54a057c02908c6)))))) (q (q (q (q (q (w 0x5e6014882302ea 0x6cc3c180bb0691 0x5f610881ab03ca 0x90208cc1190445) (w 0x1064136822902fa 0x544053818d021a 0x208c0268179072a 0x111400a846b0052)) (q (w 0x6ac00280af02f6 0xdf408c417d8022 0x5f4210818f0342 0x1340bc839502a2) (w 0xca42228823002a 0x634014800508d6 0x440d580af02f6 0x88c12181a8809b))) (q (q (w 0x1e0c11583a30176 0x8a427282110e1a 0x54c0d9841703ba 0x434014817503ca) (w 0x75c1c983a70356 0xeec2228823002a 0x140bd818d009a 0x5a42ca404d8022)) (q (w 0x1340d280290452 0x1340ad84671046 0x80403e404d8052 0x1b0401c80c880fb) (w 0xa40ba84990532 0x77427384c31046 0x6cc00a8151014e 0x474086844500da)))) (q (q (q (w 0x2be002804d02aa 0x2bc356803901bd 0x5401481751046 0x1360268445000a) (w 0x1dcc07281a502a5 0x18b43c583ef02ea 0x5d408d8029009a 0x134316878b0052)) (q (w 0x68c02240299046 0x116014849d0f16 0x127400280e70ddd 0x68c37f80e50052) (w 0x1141fd8029093a 0x1e2c3bf80610f16 0xea2022c029093a 0x66c02280050e52))) (q (q (w 0x52026c029093a 0x79c06240af888a 0xa424e81510c8a 0x14022801102aa) (w 0x44036804d027e 0xaa4045404d808a 0xa424e8729009a 0xeba026c0450022)) (q (w 0xa424e8045044e 0x2d438340c58ee6 0xb6416981ed05da 0x1374291802b0e5a) (w 0x10342bb856b0976 0x186433e86b30b82 0x140aa80a70d56 0xaf43b08298816b))))) (q (q (q (q (w 0x2d424c80df8a76 0x1400a815502a2 0x6c424c85c0816b 0x55406f815081cf) (w 0x37e24c8005002a 0x3242bd8181104d 0x60431440c98486 0xb240af810d8af6)) (q (w 0x127424c80c901be 0x208c00280150052 0xb2408687108193 0xa1c0c086e681bf) (w 0xbb4140410d8af6 0xe6401d842b06da 0xac0ee8077055e 0x12ec26e85190f7e))) (q (q (w 0xb4c29685290a4a 0x29c1d3846b0652 0x4e41238151016a 0x19f435980df021a) (w 0x47407380c90c32 0x5403681b31046 0xd6c3ae8445010e 0x1214243815507b6)) (q (w 0x113423681bb0876 0x8a40c78773078a 0x440628029093a 0x22c002804d008a) (w 0x127402280110e52 0xa84029403b8052 0x5cc33c83d70912 0xec0cd814f07ee)))) (q (q (q (w 0xee014849d009a 0x11601d812b0f15 0xec240882307a5 0x82415f82ae809b) (w 0x47400a81b3048e 0x55403682650272 0x13413c8287088a 0xec10880050022)) (q (w 0x3e411a404d827e 0xec10d821d008a 0x1e2c34f860a808b 0xec10d821d046a) (w 0x112029c029093a 0x12040b74045809a 0xb92022c0450076 0xd425888230e32))) (q (q (w 0x14c3c5821907de 0xdc409c404d808a 0x146408e806b04ca 0x61c09f820909e6) (w 0xa424e80110422 0x1422280150076 0x14e02681b300ae 0x4e40ee81210565)) (q (w 0x5441a780a704ca 0x9e4235825b02b2 0x5bc15183d908fa 0x40c00f81830266) (w 0x16ac00881b300a6 0x1143a983af0436 0xa424e803b043a 0x1422280151046))))))) (q (q (q (q (w 0x440368057009a 0x12740028023009a 0x6dc00a401f8052 0x1b2022c005088a) (w 0x40c10880450eee 0x7c0c4813f0316 0x127402680110076 0x127400280230052)) (q (w 0x7e01d82250052 0x1fd2022c2250075 0x5340a28085037e 0x10ac213838b0032) (w 0xe941e5805902da 0x1c343da81e10b46 0x156c3c184f309e2 0xf6c09182110f0a))) (q (q (w 0x4c41c181b30206 0x4dc20e86ef0f36 0x1274022801f0f16 0x6601d80a90052) (w 0x168c1e584590035 0xe0c00f870d0f6a 0x6fc251812e809b 0x51417e838f08a6)) (q (w 0x824215842701c6 0x11b402684f30afe 0x1361c1803b0422 0x157c2c083530791) (w 0x6405d804d0106 0x4c410881b30706 0x40c12b83db0246 0x4dc20e86ef0f36)))) (q (q (w 0x1274022801f0f16 0x6601d80a90052 0x9f409c404d888a 0x5340ab83cf0eda) (w 0xdb42c18373006e 0x1e0c39680e103d2 0x5407982ed014e 0x10ac1178151009a)) (q (w 0x1c343da873303c2 0x143c284f309e2 0x114226821108da 0x127408e83830366) (w 0x4410e81310052 0xde00f803b0032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(2,183),(3,139102583906509),(5,1135039063197065312),(6,62128850083919),(7,98967590600720),(8,16980582641),(9,62128917250127),(10,14362787926),(11,827042477460455760500823244872),(12,1139547053824106551),(13,1117021358501748763),(14,1135024762432266320),(15,16980467841),(16,129206576603271),(17,12215246902),(18,576509136654090262),(20,1056815),(21,82209907568657337927475207),(22,38689795655747387625971726),(23,1135020364385755224),(24,130304208887976),(25,139104865886413),(26,1139543212648169648),(27,1139481628184600602),(28,1058471271925932206),(29,16980082817),(31,15704891488),(32,1585329197751697425),(34,16979992705),(35,4722830402015615115286),(36,576514084792033297),(37,819708463797420049),(39,16616688715103144019930474951534026758),(40,111834936590391012961943602),(42,765690008891220007),(44,199018853261347),(46,63474287703456818200698894),(48,1139543209292456105),(49,132502896558222),(51,833265998434263210),(54,16107184186),(55,129206710821018),(57,68725987016733),(61,1414162722144362522),(62,1121528261027135617),(63,563012082338488349),(64,544997684231733304),(65,130872714015360478022664247),(67,16107184156),(68,131953073061937),(69,1080962878159519873),(70,576493191587774490),(71,1053942371987087403),(73,14765605011),(74,98967590600800),(76,66526963761232),(77,2329664114369027565817053497378587411927668030907139506205),(78,8633868956249298886791),(82,36574175471427282517827601),(85,1058470170803470504),(86,1117010915222438008),(87,16711598166),(88,6845833303),(92,3416427),(101,1062186709440144928164131512334),(104,9187577545777181294761),(105,100062000963623),(106,1053939081573400742),(107,1753174),(108,6774587281134563385326454354542662),(114,9335137998015148032176),(116,94018043199622),(117,15975362285431414972430),(118,124804368777350),(119,14905419600110310195234),(120,136347831377948),(121,13208332681419566800903),(125,136343267500048),(128,563013732344275036),(131,15704285242),(135,68725986951197),(137,128655075074102),(138,131948912402531),(139,91277847448039477437923375),(141,9335137998015013822638),(142,16107184230),(143,100066833784966),(147,1932087675817869326),(148,98967590600806),(150,576514084523597841),(152,15704531050),(154,1414234198319259698),(157,72845455409661261185933454),(158,1058464123825021063),(161,576487143736950822),(165,9298276038364058419375),(168,1056792),(170,131953610203190),(171,128654404575370),(174,3288653839),(176,8412526041763293757582),(177,4103505916690493054526937070523963172245274690),(178,16913399937),(184,15704285280),(187,1080963973643952151),(198,16912490598),(201,1396207697464320022),(213,16912490550),(214,53332287348752),(220,131955757547609),(224,129206509224074),(226,114852675792881974466011165),(227,132503299317935),(228,576522881690370096),(229,16175112400),(233,4612194984014454849553),(234,3449191),(236,576491542320398358),(239,16644055098),(240,3449203),(241,15772385419),(242,16912490554),(249,576519582752784426),(250,3383424),(251,123314123386407213708361757),(252,11437674910282462576655),(257,4722830383870988599310),(268,1139543212648112304),(281,14794739153262386675778),(283,14295900366),(287,100058712563728),(292,12322888955985366491143),(297,9298244509316563935374),(298,1950091627960090666),(303,13208350699117684908079),(305,70376529477682),(306,16107814993),(308,9298280541963685331113),(309,9298244509318241714379),(311,138552290582606),(312,138554639843497),(314,55497419007051623021921723318199173186),(315,114363102478511),(319,1085485721589465289),(326,1585337444088905816),(334,1585329197751664657),(342,65977879126102),(343,1504246261309063238),(345,1504246261309063182),(358,1585333595798102089),(362,1914089222441812010),(363,4722848401019082522671),(366,70375254491224),(368,4722911482202137485337),(371,1139547611030438069),(375,8670987639219748421766),(377,3539072),(379,3440768),(381,3408000),(384,3506304),(385,1396207697665654839),(388,129207381909651),(389,132502963200105),(390,3473536),(392,111838994896594226715123810),(395,113813011087535),(398,70375254458448),(399,563012083009781840),(402,1053910490579599466),(407,70375254491216),(409,2535581007851665260734022372622370),(411,123314123386405014953541657),(412,544999334170386520),(418,819708464468508697),(419,12987624833857400610908),(421,576493741612130330),(423,114363102445743),(433,4722875446807444709393),(437,576527279736946744),(438,112443752373287389384572978),(440,12322888959833724805134),(441,14351864145614343323654),(447,128105319817350),(451,1139544862251368629),(461,12618036865013211848726),(463,8389443645),(468,819751900950118568),(472,1049438780548047018),(474,96218677100583),(475,96768768565387),(478,4722848400468722704410),(481,136355079848104),(499,9335151511563212128460),(500,1117005963795832910),(502,136345952133178),(504,132506923581645),(511,1711436585998450748),(512,16980517037),(514,8892294527661272064134),(521,132506990739625),(522,1135043453861503065),(539,13724936103172250435636),(543,1135020362305347662),(545,138554908508340),(559,13356005721448725102666),(564,1950085030084952078),(567,132502963167313),(571,93698245062271104039977015),(572,1135039055009685597),(573,1026934528051200142),(575,96218677321870),(589,1878034033922203690),(590,1425454),(591,14942159955973048975366),(592,14315123789751604543522),(593,15089887040847405711394),(594,13577312604388730871887),(598,3547451),(602,1026919682966675598),(603,9335137998015013699756),(604,120960642089162),(608,3514649),(609,3514711),(610,960671695881713977011655163933),(611,1396148323836420134),(613,14499591248083033849922),(622,3547447),(625,963884683359764680),(641,3514641),(643,11811659833),(645,1080944184179867760),(648,100949475365906288218857546),(651,13872496542763753201720),(652,3481935),(653,3514703),(663,1135043452049530969),(666,10335928343),(667,1585329197751697487),(668,2454431560583041301546289728946210),(669,1080981565830078553),(670,131947905556508),(673,128657222615129),(674,117654254460986),(675,9298240006267967496396),(676,117654254460956),(682,129207784521837),(686,1058470170803421322),(689,11142297321521979711530),(696,1139543212648317098),(701,129207784562858),(721,1612347497450889254),(730,15906521293),(744,99517547561103),(770,13355929156955920621615),(771,136345952133148),(773,1139543212648366256),(783,9335020889029928870030),(790,16913465473),(798,16644751449),(799,963883576465236046),(802,139100570378413),(804,96768768655499),(847,128104850071694),(868,9298276004824792498293),(882,1135020364117319761),(885,136347026006112),(886,16643833945),(888,136355548889177),(889,3449209),(898,14094123083),(901,131948241231953),(902,3481959),(906,8855495616205875150990),(909,139100838338653),(913,139104596893867),(916,136901815558313),(918,1396148323836420118),(919,3514721),(920,927841584031326247),(921,3449143),(922,3416379),(927,1666385743700254775),(929,3481903),(933,78621524475950),(935,1053938531213467790),(937,16980418780),(940,3547439),(942,139103523545288),(946,3416445),(947,113811198787734),(950,113811266068650),(951,963869287847886934),(954,1135006073687965820),(955,2213875031462549700630),(959,132503769120943),(960,1139536064144818376),(962,1414163272303042586),(966,136351656714294),(977,132505715417264),(982,9298217484420801749146),(986,3481963),(991,3416435),(992,1053938531213361290),(996,76171219020309195453202601),(1005,13208332681418425950255),(1021,15772237994),(1024,11142315338119445266446),(1028,136345884762167),(1041,227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253916 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdb40a282550b01 0x4441b985830942 0x1134108846d01c2 0x4741c181b30246) (w 0x86c10e808b0262 0xdc05e80bf003e 0xec00c8011010e 0x12840798372809b)) (q (w 0x137407181450a9a 0x84402681dd0eee 0x4741c181b30246 0x2f405f801f0262) (w 0x21c01b8151014e 0x87400c80110116 0x19f2026c03b0436 0x342029c6830932))) (q (q (w 0xc4405b875d0652 0x13843da84c10f7e 0x70c39684e509ce 0x1f41c7804d037e) (w 0x3e4098811d0706 0x29c02980bb003e 0x44045803702a2 0xec10d821d0032)) (q (w 0x1a341328370806f 0x614026876d00ae 0x82408181e9027e 0x12b428c81dd0e5a) (w 0x8442c0857f09ba 0xa424e811d0366 0x440a880a700a6 0xee022803b0032)))) (q (q (q (w 0xec213842d006d 0x4c408e83830366 0x2bc00f80190022 0x55200cc0050032) (w 0x64002878d0022 0x64008806c8033 0x18b400cc01903be 0x12740d18164803f)) (q (w 0x59201bc0190052 0x1e8c235403b8032 0x8dc153844305ca 0x19c210841d01ee) (w 0xec3b683b10752 0xa424e8005006e 0xe6a01bc01f0032 0x1ac04b826f05d2))) (q (q (w 0x130c2e880db01ba 0x82408184f50316 0x6cc3bb81c7039e 0x5405381e5043e) (w 0x8440b48445031a 0x68c01b813f000a 0x640d58029093a 0x5600f803b02a2)) (q (w 0xc400cc4670839 0x68c01b872903fe 0x127401d80150efe 0xcca00ac01f0052) (w 0x54180401f83de 0xc600a81c88053 0xde11f805f0e61 0xcf4170871b05b9))))) (q (q (q (q (w 0x54146403b802a 0x13600a845c808b 0xb72029c015081d 0x540ec4067802a) (w 0x1de00a81f480db 0xbda03ec01505e5 0x5417d4085802a 0x22e00a830c810f)) (q (w 0xcba04bc0150639 0x5416b40a9802a 0x2d600a8142815f 0xd2a062c015068d) (w 0x5404d40c9802a 0x34600a83628137 0x71206dc01506d5 0x5410140dd802a))) (q (q (w 0x23600a808c81bf 0x7ca023c015008d 0x5401240e1802a 0x7600a801c804b) (w 0x98a017c015005d 0x5401640e3802a 0x39e00a83bc805b 0x122079c01505c1)) (q (w 0x5402e4049802a 0x5600a812c80bb 0x23207bc7330109 0x3d43e4410d827e) (w 0x44603582e481eb 0x23207bc0f703b9 0x2ec08641198176 0x4760d9806c821b)))) (q (q (q (w 0x486045838305a9 0x192a091c0770ad5 0x4ae338866f04be 0x19cc33480130cc9) (w 0x39e0d980e6825b 0x8ec14283690971 0x4c60d180e4825f 0x212099c69f02c1)) (q (w 0x1514096413783c2 0x18fc34541398cd2 0x5360d685c08287 0x29c0f3811d0cd9) (w 0xe5c1c9846b0bbe 0x1b04020800e823b 0x2a429882c90396 0x3f407c80ff00ee))) (q (q (w 0x3e3a9835b0d5a 0x9e428885470d1d 0x1ab411e83910156 0x3fc007808b0a32) (w 0x472020c6c101f2 0x1dbc35680970652 0x3e407f80fd088a 0x1a3a055c4470cae)) (q (w 0x117c13c82cf09c6 0x1b0402086bd0706 0x4a43ba86ad0472 0x3c04380b90ede) (w 0xb2407e80f901fe 0x111405582c90396 0x4040de801e8083 0xddc19a851707fe)))))) (q (q (q (q (q (w 0x21c19c86f30eca 0x19fc30e86c9010a 0x3f407c800f0eea 0x1b0416d86c501fe) (w 0x4a435682c90396 0x10407f80fd01f2 0x17e200fc0050cae 0x3c3ba86ad021e)) (q (w 0x3fc07c80fd003e 0x1f401b8468801f 0x3c120401f816a 0x10600787ac806f) (w 0x1e02055c00f08f5 0x3c25a40f9801e 0x39600780e481fb 0x4c201cc00f0071))) (q (q (w 0x3c09940ff801e 0x52406980b4801f 0x1ac40c781a3093a 0x1312069c669000a) (w 0x2f405783730426 0x42c07381b3017e 0x19f430c8101820a 0x127400286530d56)) (q (w 0x131c28380ae820b 0x127435881050366 0x1432980850e66 0x20c03e41058bee) (w 0x1adc10b80050ca6 0x42e0f381050802 0x192402185350325 0x47623b8157076e)))) (q (q (q (w 0x79c08580850e66 0x4142fb80050ca6 0x20a085c0d30cd2 0x9a41d440838422) (w 0x1f404188090022 0x42c11480050ca6 0x20e33480d3020a 0x140088269023d)) (q (w 0x76c24d84e08253 0x14d408181291012 0xc1db86490086 0x194c041813f02ae) (w 0x8443348105000a 0xfc069810b0452 0x1ccc01f811c8087 0x143298669010a))) (q (q (w 0x1ccc181874e807f 0x6cc03680850a6a 0x1ac00286530cd2 0x127c02d80788107) (w 0xf7c09280ef009e 0x1cb402984c70142 0x1ccc2b581bb0056 0x1dc01880950a06)) (q (w 0x67c0cd8029010a 0xfc3598265031e 0x20c34586690086 0x18642fb85dd0b82) (w 0x194c35886ab0cfa 0xb9c04a402b800a 0x79c322819f007f 0xac00286531012))))) (q (q (q (q (w 0x92424f405b8086 0x2f40a280ef0d5e 0x8440648209007a 0x7b40f4805b0452) (w 0x186400685dd0b82 0x79c2fb86ab0cfa 0x12b4014851b0056 0x1ac402186b300fa)) (q (w 0x19a400286530366 0x1ca409a847e801b 0x6cc006874b007e 0x10c03e84ad1012) (w 0x194c0ba86450cd2 0x3601581e7000a 0x14d409f83b503b9 0x1ccc25680bb0412))) (q (q (w 0x6cc042807d0192 0x143298669042e 0x1d2c2fb800d0d6e 0xeac04d403d82ea) (w 0x1abc0b880b9032e 0x21c0e9831f0b36 0x1dc359800b04ca 0xf415586690086)) (q (w 0x1ac4355867d0c32 0x17042fb800d0d6e 0x1432985dd03da 0x8c439f400b8056) (w 0x363318137045e 0x3600680050c99 0xae143861f058d 0xde01b82f101f1)))) (q (q (q (w 0x1a8201ec33d00cd 0xb440a6403f8162 0x197202dc01d005e 0x4542154079800a) (w 0x24406087668107 0x24400481c08123 0x19740d980828123 0x1b4c04387bf000a)) (q (w 0x20e048867305d2 0x17fc08081f91001 0x1ccc002865d0366 0x127404580850e86) (w 0x1bc36986bf0c4e 0x3433980c10106 0x1f0408180f68123 0x243b3806b013e))) (q (q (w 0x244060808300de 0x2603c86730366 0x1acc00a84450371 0x2434a81f10db2) (w 0x1724002865d0bca 0x99417a805c80df 0x14d435280570d66 0x304037872d02ee)) (q (w 0x1ccc33980090d2a 0x26002865d010a 0x58a000c00d0001 0x34119405d801a) (w 0x1e600684ca80df 0x13a041c00d04e9 0x3429c404f801a 0x25600681f68123))))))) (q (q (q (q (q (q (w 0x40204dc00d066d 0x27406a400d801a 0x19414480aa813b 0x27e07a827080cb) (w 0xbba032c0c300c9 0x19407680650612 0x1c3404540938126 0xa1c049408b8b46)) (q (w 0x49c01440218042 0xe642134093848e 0xacc14980a88157 0x2f6014851b0596) (w 0x19d433b842f01e5 0x180c07885fe8187 0x19a4075807c81a7 0x11142a140eb8d62))) (q (q (w 0x3b62f1833d0daa 0x25c12182c9069d 0xb7c04b4025804a 0x3be0d186d30b8e) (w 0x178c05380ed0049 0x1dfa012c0050cb6 0x55c0b4816b0032 0x11c01286928033)) (q (w 0x196c35180a70d96 0x111407685e3000a 0x25c23780da804b 0x3bc04086d3008f) (w 0x178c36a81f10d96 0x3b401280050cb6 0xc9403985fc804b 0x113404b85c705be)))) (q (q (q (w 0x832076c4450a86 0x19c410880bf028e 0x1b5c39a80010076 0x1cc0438261012a) (w 0x188c04c80db00ce 0x7c4012849d0d76 0x17f407686d5067a 0x1432d80a10146)) (q (w 0xf436a40018bc6 0x1e12012c5e301da 0x1cd405b80c7019e 0x1cb427384e10982) (w 0x17f400080250ce2 0x3b436a81f1067a 0x6002865b0bc6 0x1292012c18f008d))) (q (q (w 0xda01ec38b071a 0x17201bc27904fe 0x4c29b82cd066a 0x82009c03d059e) (w 0xf2010c35b0592 0x59c072405d8246 0x25608d8571096e 0xba41f385b50905)) (q (w 0x266213842b085a 0x1b42000c0010d61 0x1c406f40b7873e 0xb02038c149022e) (w 0x1f6c1d3824304d6 0x2fe083812b0cde 0xcc2258037079d 0x362019c0110226))))) (q (q (q (q (w 0xb3c29b8247007a 0x4b201bc32d0656 0x17c07540c787da 0x33e24e80890b82) (w 0xfb206cc0050045 0xb7c04b8545088a 0xaa06dc6730b76 0x208c225803900d6)) (q (w 0x1ac38a82768057 0x1114411812f0072 0xae002802b050e 0x30e2eb83ed0185) (w 0xa1c020810d0ff5 0x151c153827681bf 0x208c143803907a6 0xd8406e402b8056))) (q (q (w 0x16ec1f6829c81bb 0x1c8c0ab40e58ce6 0x1ac07e876c81d7 0x97c203811681db) (w 0x3ac076849d0c0a 0xe0c213842d070e 0x7840ea807d0eb2 0x19404380b9010a)) (q (w 0x1c2c04b40ed8366 0x131a078c6ed01df 0x7c403480eb00aa 0x179436c850b085a) (w 0xe0c07684270012 0x1f426e800101e2 0x6cc032808503c2 0xac014872f01ca)))) (q (q (q (w 0xfe01f80ee8013 0x10b4033835b07cd 0xe0c07684270a76 0x6cc2228007007e) (w 0x784000800901b6 0x372003c02b010a 0x2942e6400987ba 0x3c400486dd0bd2)) (q (w 0x34c06181b300a2 0x2140f080770b36 0x17c416f810e80a3 0x1a633986770b76) (w 0x2616f80090b99 0x2436d853b00e5 0x1a4222801d0a7a 0x1dc003859b00a2))) (q (q (w 0x2d2003c02b0002 0x12740448149001a 0x19a430c85f70016 0xac00080070d56) (w 0xe740f484c6800f 0xba4071842b086e 0x1bc1218585064e 0x179c056833b0106)) (q (w 0x17437681e30026 0x18f437881b306be 0xf141f480e50c0e 0xa4397851b08da) (w 0x1dc2b5807d09ba 0xbfc1ad808503c2 0x99404b83290152 0x3622281388013)))))) (q (q (q (q (q (w 0x18fc29d8037007d 0x1cbc1e2844501ae 0x146c00480770ad6 0x1c13280970052) (w 0x34c03f84148013 0x4e21f8479088a 0x24017801d0152 0x1d2004c00704ca)) (q (w 0x2cc219804f02ba 0x20428b81090062 0x28405186af0dd6 0x1ad4404806d098e) (w 0x19a40d986190d56 0x1f426e80290a06 0x14a015c0770b1a 0xabc0ae82790aaa))) (q (q (w 0xb4053824703ba 0x208c357844501ae 0x17dc2e085dd0056 0xa428d86690366) (w 0x1dc2b5807d09ba 0x99400486b30d16 0xe0c3764009800e 0x406381b30132)) (q (w 0xd6c04b808503c2 0x1c13280090152 0x2641c186908057 0x78400086650366) (w 0x24054835b010a 0xd5a016c00704ca 0x5c13c83c70232 0xd7c19d80790a1a)))) (q (q (q (w 0xe0c05885fb0bc2 0x784014851b0132 0x6cc17f835b010a 0x25c054800d002f) (w 0x403b856b007a 0xac00382650012 0x1afc00b400d805a 0x4016800d0ce6)) (q (w 0x99400480a9012e 0x4c00e400d800e 0x9940548097001a 0x33c345400d800e) (w 0x1c004800d0016 0x3c1f88110800f 0x86c01a82190c16 0x208c04a80ff0346))) (q (q (w 0x2e00380098802 0x1cbc0228021012d 0x37c31e400d8052 0x14bc062400d801a) (w 0x1cbc006800f805e 0x3600580c30052 0x15ec09e80c101d1 0x4e03280410072)) (q (w 0xb2414382770071 0x340058445003a 0x1ac03140179046 0xc5c2028027003b) (w 0x32010c2870072 0x16c0a1400d888a 0x5c00680d7005e 0x89401d400b8016))))) (q (q (q (q (w 0x19d41f681f1008e 0x3600380110bae 0x38200bc1a30ed9 0x78421582e90e0a) (w 0xec2f04027810a 0x8440138383055a 0x52407380af0176 0x55c1878017093a)) (q (w 0x100400280650896 0x4ea013c1b30022 0xae00281a300d6 0x1c00080270019) (w 0x942e5400d8016 0x524038856301f6 0x9603e8759012e 0xb2405f802b0939))) (q (q (w 0x1433b85f1021e 0xf0a013c08503aa 0x1ac0a5809f04a6 0x11c420a402b8346) (w 0xe0c0128121084e 0x2bc0a4808503c2 0x127405780b70366 0x9601381b30056)) (q (w 0x5c09480030031 0xc2a001c1a3003a 0x45c12f8121031e 0x2bc05b80178292) (w 0x6cc0128003093a 0x1d640038001004e 0x3404281d500fa 0xfb400a40038016)))) (q (q (q (w 0x242006c5bb0cca 0x6c045835f03d6 0x1bb430382ff028a 0x16404b80c90412) (w 0x1dfc1ed82c90422 0x131c03084130842 0x274081811f06fe 0x400281a301aa)) (q (w 0x1f425684dd0802 0x1cbc06280870172 0x4400681b30052 0x56001800b000e) (w 0x2bc00b80cd0bf5 0x400a849d01ce 0x2140ea807d0eb2 0x6cc014872f018a))) (q (q (w 0x2c0038011001a 0xb44087400d8006 0x19dc2dd85f10cca 0x5e2228548802b) (w 0x85c06686e50151 0x1f4256808d0412 0x27c1d440198366 0x52424e81a3000a)) (q (w 0x6400b401b827e 0x54007801b005e 0xc00680290e5e 0x60058001000e) (w 0x82001c0090085 0xc02188230026 0x131c055804c8013 0x1ad440481b3085e)))))))) (q (q (q (q (w 0x1f426e86b70d5e 0x2140f080770b1a 0x152005c0030cd2 0x29c04981dd00ae) (w 0x11141ec80d704f2 0x208c0d98209027e 0x1f426e84ad0016 0x1adc10b80090d16)) (q (w 0x10c33486af0006 0x1c00085f70bba 0xe0ba855c8003 0x1272003c1750071) (w 0x36424e40098046 0x2c41180068017 0xcf404b40078002 0x1c32782d10baa))) (q (q (w 0x1400086530b72 0x12b403d84a2801b 0x1f404d80cb0282 0x25c05e8029003e) (w 0x197406883ad032a 0x3432f80110cb2 0x1c32782d100be 0x1954304864b0016)) (q (w 0x17542dc85ef0ca6 0x1e00080050cb6 0xa1c00488230005 0x124327400380ca) (w 0x1c33083610006 0x196c2dc85ef0ca6 0x19a001c001000a 0xcc32e4007868a)))) (q (q (w 0x241a2808f053a 0x14c42ea85b90ca6 0xf1404380b900ee 0xe00280010006) (w 0xc3308361000d 0x432985d50bde 0x12c3274003800a 0x432985b90006)) (w 0xa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h79 h80 h93 h95 h96 h97 h109 h111 h115 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2253916 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1438 96),Z2805,(R Z3959 u78 78)⟩,⟨(R u1 Z417 1),(R Z1877 u45 45),Z3223,Z4093⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2134 34),Z3633,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1158,(R Z2461 u16 16),Z3841,Z1158⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1643 96),(R (R Z2910 u119 119) u128 128),(R Z4006 u115 115)⟩,⟨Z515,(R u98 Z1936 98),Z3327,(R Z4118 u115 115)⟩,⟨(R Z969 u115 115),(R u123 Z2210 123),Z3706,(R Z969 u115 115)⟩,⟨Z1215,(R (R Z2616 u55 55) u59 59),Z3876,Z1215⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3015 u121 121),(R Z4028 u115 115)⟩,⟨(R u109 (R u79 Z657 79) 109),(R (R Z2005 u111 111) u119 119),Z3437,Z4146⟩,⟨Z1025,(R (R Z2271 u76 76) u112 112),Z3773,Z1025⟩,⟨(R u18 Z1306 18),Z2693,(R (R Z3909 u72 72) u112 112),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z322 u15 15),(R u34 Z1811 34),(R Z3096 u59 59),Z4049⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,Z3574,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1087 18),Z2345,Z3810,(R u18 Z1087 18)⟩,⟨(R u123 Z1377 123),Z2762,(R (R Z3934 u76 76) u115 115),(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1469 u31 31) u61 61),(R Z2880 u55 55),Z3983⟩,⟨(R u1 Z426 1),(R u109 Z1893 109),(R (R Z3227 u125 125) u128 128),Z4103⟩,⟨Z926,(R u98 Z2154 98),Z3641,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3849,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4010⟩,⟨(R Z534 u15 15),(R u98 Z1948 98),Z3335,Z4123⟩,⟨(R u18 Z983 18),Z2223,Z3721,(R u18 Z983 18)⟩,⟨(R Z1231 u72 72),Z2652,Z3883,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z238 65),Z1765,(R u127 (R u123 Z3063 123) 127),Z4033⟩,⟨Z679,Z2011,Z3489,Z4152⟩,⟨Z1038,(R u109 Z2307 109),Z3787,Z1038⟩,⟨(R u82 Z1319 82),(R (R Z2721 u55 55) u61 61),(R Z3914 u72 72),(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1828 98),Z3111,(R (R Z4056 u93 93) u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,Z3579,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1107 82),(R u109 Z2363 109),Z3823,(R u82 Z1107 82)⟩,⟨Z1397,Z2776,(R Z3939 u76 76),Z1397⟩⟩⟩,⟨⟨⟨Z88,Z1500,(R Z2884 u55 55),Z3993⟩,⟨(R u65 Z447 65),(R u34 Z1906 34),(R u63 Z3266 63),(R Z4108 u115 115)⟩,⟨Z937,Z2181,Z3661,Z937⟩,⟨Z1185,(R u98 (R u82 Z2577 82) 98),Z3860,Z1185⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 (R u1 Z1669 1) 34),(R u57 Z2968 57),Z4017⟩,⟨(R u79 Z556 79),(R Z1981 u55 55),Z3359,(R Z4136 u112 112)⟩,⟨(R u82 Z998 82),Z2230,Z3758,(R u82 Z998 82)⟩,⟨Z1247,Z2656,(R (R Z3895 u72 72) u76 76),Z1247⟩⟩,⟨⟨Z261,Z1777,Z3083,Z4039⟩,⟨Z691,Z2020,Z3536,(R Z4157 u115 115)⟩,⟨Z1065,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3799,Z1065⟩,⟨(R u82 Z1332 82),Z2736,(R Z3921 u76 76),(R u82 Z1332 82)⟩⟩,⟨⟨Z363,(R u98 Z1838 98),Z3195,(R Z4060 u93 93)⟩,⟨(R u82 Z901 82),(R u109 Z2091 109),Z3593,(R u82 Z901 82)⟩,⟨(R u82 Z1120 82),(R u63 Z2399 63),Z3829,(R u82 Z1120 82)⟩,⟨Z1404,Z2782,(R (R Z3945 u78 78) u93 93),Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1526 u32 32),Z2901,(R Z3999 u112 112)⟩,⟨Z460,(R u34 Z1916 34),(R u63 Z3272 63),Z4113⟩,⟨Z960,(R Z2191 u59 59),Z3684,Z960⟩,⟨Z1201,Z2598,Z3868,Z1201⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1737 98),Z3003,Z4023⟩,⟨(R Z590 u16 16),Z1985,Z3397,(R Z4142 u115 115)⟩,⟨(R u82 Z1011 82),Z2240,Z3762,(R u82 Z1011 82)⟩,⟨(R (R Z1287 u93 93) u121 121),Z2673,(R Z3901 u72 72),(R (R Z1287 u93 93) u121 121)⟩⟩,⟨⟨Z303,(R (R Z1795 u97 97) u115 115),Z3089,(R Z4044 u115 115)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2027,Z3542,Z4163⟩,⟨Z1076,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3805,Z1076⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),(R Z3928 u76 76),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z377 u16 16),Z1852,(R Z3201 u61 61),Z4079⟩,⟨(R u82 Z909 82),Z2117,Z3602,(R u82 Z909 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2457 u16 16),Z3833,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u96 Z1421 96),Z2793,(R Z3954 u78 78),(R u96 Z1421 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1444 u76 76),Z2859,(R Z3960 u78 78)⟩,⟨(R u1 Z420 1),(R u109 Z1880 109),(R (R Z3224 u125 125) u128 128),Z4095⟩,⟨Z917,(R u98 Z2145 98),Z3635,Z917⟩,⟨Z1167,(R u57 Z2499 57),Z3842,Z1167⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u80 Z1644 80) 96),(R Z2911 u128 128),Z4007⟩,⟨Z520,(R u98 Z1937 98),Z3328,Z4119⟩,⟨Z970,(R u123 Z2212 123),Z3716,Z970⟩,⟨(R u96 Z1217 96),(R (R Z2619 u55 55) u59 59),Z3880,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1746,(R Z3016 u121 121),Z4029⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z2008 u111 111) u119 119),Z3451,Z4149⟩,⟨Z1027,(R (R Z2272 u76 76) u112 112),Z3774,Z1027⟩,⟨(R u18 Z1308 18),(R Z2697 u115 115),(R Z3911 u72 72),(R u18 Z1308 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1813 34),(R u123 Z3099 123),(R Z4051 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2043,Z3575,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1089 18),Z2348,Z3813,(R u18 Z1089 18)⟩,⟨(R u123 Z1387 123),Z2763,(R Z3935 u76 76),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),Z3984⟩,⟨(R u65 Z434 65),Z1894,(R u63 Z3235 63),(R Z4105 u112 112)⟩,⟨Z934,(R u98 Z2157 98),Z3642,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3854,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1663 1) 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4013⟩,⟨(R u79 Z550 79),Z1958,Z3337,(R Z4133 u112 112)⟩,⟨(R u18 Z985 18),Z2224,Z3722,(R u18 Z985 18)⟩,⟨Z1235,Z2653,Z3884,Z1235⟩⟩,⟨⟨(R u65 Z239 65),Z1766,(R u123 (R (R Z3068 u115 115) u121 121) 123),(R Z4034 u93 93)⟩,⟨Z680,Z2013,Z3493,(R Z4153 u115 115)⟩,⟨Z1039,(R u109 Z2309 109),Z3789,Z1039⟩,⟨(R u82 Z1323 82),(R (R Z2722 u55 55) u61 61),(R Z3916 u72 72),(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1829 98),(R Z3123 u128 128),(R Z4057 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u57 Z2067 57),Z3585,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1109 82),(R (R Z2381 u78 78) u112 112),Z3826,(R u82 Z1109 82)⟩,⟨Z1398,Z2778,(R Z3942 u78 78),Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1506,Z2885,Z3994⟩,⟨(R u65 Z450 65),(R u34 Z1910 34),(R u63 Z3267 63),Z4109⟩,⟨Z948,Z2183,Z3680,Z948⟩,⟨Z1188,(R u98 (R u82 Z2583 82) 98),Z3861,Z1188⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u34 (R Z1729 u2 2) 34),(R u57 Z2969 57),(R Z4018 u93 93)⟩,⟨Z574,(R Z1982 u55 55),Z3390,(R Z4137 u112 112)⟩,⟨(R u82 Z1000 82),Z2233,Z3759,(R u82 Z1000 82)⟩,⟨(R u57 Z1248 57),Z2664,(R (R Z3896 u72 72) u78 78),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1779,Z3084,(R Z4041 u112 112)⟩,⟨(R Z692 u16 16),Z2021,Z3538,Z4158⟩,⟨(R Z1070 u93 93),(R (R u109 Z2324 109) u111 111),Z3800,(R Z1070 u93 93)⟩,⟨Z1337,(R (R Z2747 u119 119) u125 125),(R Z3922 u76 76),Z1337⟩⟩,⟨⟨(R Z374 u16 16),(R u98 Z1839 98),(R Z3198 u61 61),(R Z4061 u93 93)⟩,⟨(R u82 Z903 82),(R u109 Z2097 109),Z3594,(R u82 Z903 82)⟩,⟨Z1126,Z2436,Z3830,Z1126⟩,⟨Z1410,Z2783,(R Z3949 u78 78),Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1539 96),(R (R Z2906 u119 119) u128 128),(R Z4000 u112 112)⟩,⟨Z471,(R u34 Z1917 34),Z3317,(R Z4115 u112 112)⟩,⟨(R Z965 u115 115),(R Z2193 u59 59),Z3686,(R Z965 u115 115)⟩,⟨(R u96 Z1210 96),Z2604,Z3873,(R u96 Z1210 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1739 98),Z3004,(R Z4025 u112 112)⟩,⟨Z618,Z1988,Z3399,Z4143⟩,⟨(R u82 Z1012 82),Z2241,Z3763,(R u82 Z1012 82)⟩,⟨Z1288,Z2690,(R (R Z3902 u72 72) u93 93),Z1288⟩⟩,⟨⟨Z304,(R (R Z1796 u97 97) u115 115),(R Z3092 u59 59),Z4045⟩,⟨(R u80 (R u79 Z752 79) 80),Z2028,Z3543,Z4164⟩,⟨(R u18 Z1077 18),Z2329,Z3806,(R u18 Z1077 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2753,(R Z3929 u76 76),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z378 u16 16),Z1855,Z3220,Z4081⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3613,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2458 u16 16),Z3835,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 Z1425 96),Z2794,(R (R Z3955 u78 78) u115 115),(R u96 Z1425 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1453,Z2871,Z3981⟩,⟨(R u1 Z421 1),(R u109 Z1886 109),(R (R Z3225 u125 125) u128 128),Z4099⟩,⟨Z922,(R u98 Z2148 98),Z3637,Z922⟩,⟨(R Z1176 u95 95),Z2511,Z3847,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u80 Z1646 80) 96),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4008⟩,⟨Z521,(R u98 Z1942 98),Z3331,Z4120⟩,⟨(R u18 Z974 18),(R u123 Z2216 123),Z3718,(R u18 Z974 18)⟩,⟨(R u96 Z1223 96),(R (R Z2620 u55 55) u59 59),Z3881,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1754,(R u127 (R u123 Z3050 123) 127),Z4030⟩,⟨Z677,(R (R Z2009 u111 111) u119 119),Z3458,Z4150⟩,⟨Z1032,(R (R Z2274 u76 76) u112 112),Z3784,Z1032⟩,⟨Z1311,Z2700,(R (R Z3912 u72 72) u115 115),Z1311⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1826 98),(R u123 Z3101 123),(R Z4053 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2059 u72 72) u112 112),Z3577,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),Z2349,Z3816,(R u18 Z1094 18)⟩,⟨(R Z1388 u95 95),Z2767,(R Z3936 u76 76),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1471 u31 31) u61 61),(R Z2882 u55 55),(R Z3985 u93 93)⟩,⟨(R u65 Z441 65),(R u109 Z1898 109),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4106⟩,⟨Z935,(R u98 Z2160 98),Z3644,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3858,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1666 1) 34),Z2965,Z4014⟩,⟨(R u79 Z551 79),Z1969,Z3339,(R Z4134 u112 112)⟩,⟨(R u18 Z986 18),Z2228,Z3724,(R u18 Z986 18)⟩,⟨Z1236,Z2654,Z3885,Z1236⟩⟩,⟨⟨Z244,Z1768,Z3071,Z4036⟩,⟨Z681,Z2016,Z3495,(R Z4154 u115 115)⟩,⟨Z1043,(R u109 Z2311 109),Z3792,Z1043⟩,⟨(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),(R Z3917 u72 72),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1836 98),Z3177,(R Z4058 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u57 Z2080 57),Z3589,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1113 82),(R u63 Z2388 63),Z3827,(R u82 Z1113 82)⟩,⟨Z1402,Z2779,(R Z3943 u78 78),Z1402⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1508,Z2897,Z3995⟩,⟨(R u65 Z452 65),(R u34 Z1911 34),(R u63 Z3269 63),Z4110⟩,⟨Z949,Z2185,Z3682,Z949⟩,⟨Z1192,(R u98 (R u82 Z2586 82) 98),Z3862,Z1192⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 Z1735 98),(R u57 Z2972 57),Z4020⟩,⟨Z585,(R Z1983 u55 55),Z3392,(R Z4139 u112 112)⟩,⟨(R u82 Z1007 82),Z2235,Z3760,(R u82 Z1007 82)⟩,⟨Z1264,Z2665,(R Z3899 u72 72),Z1264⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1781,Z3085,Z4042⟩,⟨(R Z694 u16 16),Z2025,Z3539,Z4160⟩,⟨(R Z1071 u93 93),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3801,(R Z1071 u93 93)⟩,⟨Z1341,(R (R Z2748 u119 119) u125 125),(R Z3923 u76 76),Z1341⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1840 98),(R Z3199 u61 61),(R Z4063 u93 93)⟩,⟨(R u82 Z906 82),(R u109 Z2103 109),Z3595,(R u82 Z906 82)⟩,⟨Z1129,Z2437,Z3831,Z1129⟩,⟨Z1414,Z2787,(R Z3950 u78 78),Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1541 96),(R (R Z2907 u119 119) u128 128),Z4002⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u34 Z1922 34),Z3318,Z4116⟩,⟨(R Z966 u115 115),(R Z2195 u59 59),Z3697,(R Z966 u115 115)⟩,⟨Z1212,Z2610,Z3874,Z1212⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1740 98),Z3010,Z4026⟩,⟨Z624,Z1991,Z3428,Z4144⟩,⟨Z1021,Z2242,Z3764,Z1021⟩,⟨(R u18 Z1299 18),Z2691,(R Z3906 u72 72),(R u18 Z1299 18)⟩⟩,⟨⟨Z307,Z1799,(R Z3093 u59 59),Z4046⟩,⟨(R u80 (R u79 Z755 79) 80),Z2030,Z3563,Z4167⟩,⟨(R u18 Z1081 18),Z2342,Z3808,(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2755,(R (R Z3931 u76 76) u112 112),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z379 u16 16),Z1868,Z3221,(R Z4085 u112 112)⟩,⟨(R u82 Z912 82),(R u34 Z2125 34),Z3620,(R u82 Z912 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2459 u16 16),Z3837,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 Z1427 96),Z2802,(R Z3956 u78 78),(R u96 Z1427 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1464,Z2872,Z3982⟩,⟨(R u1 Z423 1),(R u109 Z1892 109),(R (R Z3226 u125 125) u128 128),Z4101⟩,⟨Z924,(R u98 Z2151 98),Z3639,Z924⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3848,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u80 Z1649 80) 96),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4009⟩,⟨Z522,(R u98 Z1943 98),Z3333,Z4122⟩,⟨(R u18 Z981 18),(R Z2218 u111 111),Z3719,(R u18 Z981 18)⟩,⟨(R u96 Z1226 96),Z2647,Z3882,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1763,(R u127 (R u123 Z3051 123) 127),Z4032⟩,⟨Z678,(R (R Z2010 u111 111) u119 119),Z3488,Z4151⟩,⟨Z1037,(R (R Z2275 u76 76) u112 112),Z3786,Z1037⟩,⟨(R u82 Z1316 82),Z2719,(R Z3913 u72 72),(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1827 98),(R u123 Z3106 123),(R Z4054 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2063 u72 72) u112 112),Z3578,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1103 82),(R u109 Z2361 109),Z3817,(R u82 Z1103 82)⟩,⟨Z1394,Z2768,(R Z3938 u76 76),Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1473 u31 31) u61 61),(R Z2883 u55 55),(R Z3986 u93 93)⟩,⟨(R u65 Z446 65),(R Z1901 u97 97),(R u63 Z3265 63),Z4107⟩,⟨Z936,Z2170,Z3651,Z936⟩,⟨Z1182,(R u34 (R u18 Z2561 18) 34),Z3859,Z1182⟩⟩,⟨⟨(R Z165 u2 2),(R u34 (R u1 Z1668 1) 34),(R u57 Z2966 57),Z4016⟩,⟨(R u79 Z555 79),(R Z1979 u55 55),Z3341,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u82 Z997 82),Z2229,Z3756,(R u82 Z997 82)⟩,⟨(R u57 Z1242 57),Z2655,Z3886,(R u57 Z1242 57)⟩⟩,⟨⟨Z249,Z1770,Z3082,Z4038⟩,⟨Z690,Z2019,Z3496,(R Z4156 u115 115)⟩,⟨Z1053,(R u109 Z2320 109),Z3794,Z1053⟩,⟨(R u82 Z1331 82),(R (R Z2726 u55 55) u61 61),(R (R Z3918 u76 76) u78 78),(R u82 Z1331 82)⟩⟩,⟨⟨Z356,(R u98 Z1837 98),Z3194,(R (R Z4059 u93 93) u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2086 u45 45),Z3591,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),(R u63 Z2390 63),Z3828,(R u82 Z1115 82)⟩,⟨Z1403,Z2781,(R Z3944 u78 78),Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1510,Z2898,Z3996⟩,⟨Z455,(R u34 Z1912 34),(R u63 Z3270 63),Z4112⟩,⟨Z951,Z2188,Z3683,Z951⟩,⟨Z1198,(R u98 (R u82 Z2587 82) 98),Z3866,Z1198⟩⟩,⟨⟨Z194,(R u98 Z1736 98),Z2991,Z4022⟩,⟨(R Z588 u16 16),(R Z1984 u55 55),Z3395,(R Z4140 u112 112)⟩,⟨(R u82 Z1009 82),Z2236,Z3761,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2671,(R Z3900 u72 72),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z300,Z1790,Z3088,Z4043⟩,⟨(R Z695 u16 16),Z2026,Z3540,Z4161⟩,⟨(R Z1074 u93 93),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3803,(R Z1074 u93 93)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),(R (R Z3924 u76 76) u93 93),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z376,Z1850,(R Z3200 u61 61),(R Z4064 u93 93)⟩,⟨(R u82 Z907 82),(R (R Z2114 u97 97) u121 121),Z3596,(R u82 Z907 82)⟩,⟨Z1135,Z2446,Z3832,Z1135⟩,⟨(R Z1420 u32 32),Z2788,(R (R Z3952 u78 78) u112 112),(R Z1420 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1551 u78 78) u93 93),(R (R Z2909 u119 119) u128 128),Z4004⟩,⟨Z512,(R u98 Z1932 98),Z3325,Z4117⟩,⟨(R Z967 u115 115),(R Z2196 u59 59),Z3704,(R Z967 u115 115)⟩,⟨(R u96 Z1213 96),(R (R Z2615 u55 55) u59 59),Z3875,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1742 98),(R Z3013 u121 121),Z4027⟩,⟨Z626,Z1997,Z3432,Z4145⟩,⟨Z1023,Z2257,Z3765,Z1023⟩,⟨(R u18 Z1303 18),Z2692,(R Z3907 u72 72),(R u18 Z1303 18)⟩⟩,⟨⟨Z310,(R u34 Z1802 34),(R Z3094 u59 59),Z4048⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2031,Z3572,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2344,Z3809,(R u18 Z1083 18)⟩,⟨(R u123 Z1376 123),Z2757,(R Z3933 u76 76),(R u123 Z1376 123)⟩⟩,⟨⟨Z406,(R Z1874 u45 45),Z3222,Z4088⟩,⟨(R u82 Z914 82),(R u34 Z2128 34),Z3632,(R u82 Z914 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2460 u16 16),Z3839,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1433 96),Z2804,(R Z3957 u78 78),(R u96 Z1433 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
