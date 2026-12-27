import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12953526425) (lf 136905574121656) (lf 141838208024582)) (node (lf 7674638256168252850316) (lf 14027399367) (lf 113260167282716) (lf 7674638256168252850316)) (node (lf 34087008157710) (lf 14967054547) (lf 34087008157710) (lf 34087008157710)) (node (lf 35737416622121) (lf 495454789460115498) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 84122371432583) (lf 1126003273486450842) (lf 974911) (lf 84122371432583)) (node (lf 10537345173) (lf 14027432139) (lf 102266795671606) (lf 10537345173)) (node (lf 19596148776) (lf 14564368537) (lf 19596148776) (lf 19596148776)) (node (lf 63225610002451) (lf 7584211051) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 13624369291) (lf 4228341807) (lf 3326251) (lf 13624369291)) (node (lf 119307817394327) (lf 936862535504150670) (lf 113262583201856) (lf 119307817394327)) (node (lf 58827026571307) (lf 14832795804) (lf 58827026571307) (lf 58827026571307)) (node (lf 1548437) (lf 1085497268139327664) (lf 1548437) (lf 1548437))) (node (node (lf 113809185431691) (lf 106115490054304) (lf 126453501706256) (lf 113809185431691)) (node (lf 102814874558611) (lf 1080978823225868432) (lf 2031736) (lf 102814874558611)) (node (lf 26941189349391) (lf 127558852821158) (lf 26941189349391) (lf 26941189349391)) (node (lf 101167352135830) (lf 8121131123) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 9799024774) (lf 1531963) (lf 16846315755) (lf 9799024774)) (node (lf 3422740499) (lf 15638077641) (lf 131951865233436) (lf 3422740499)) (node (lf 2214830105) (lf 14967054487) (lf 2214830105) (lf 2214830105)) (node (lf 35737416572945) (lf 138004481532075) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1138699) (lf 4362575931) (lf 1056889) (lf 1138699)) (node (lf 1677910023) (lf 15906513101) (lf 126456051843126) (lf 1677910023)) (node (lf 56628540203047) (lf 136903762026649) (lf 56628540203047) (lf 56628540203047)) (node (lf 12550824083) (lf 7449960551) (lf 12550824083) (lf 12550824083))) (node (node (lf 112709673787531) (lf 516143) (lf 3318163) (lf 112709673787531)) (node (lf 119309428007049) (lf 1712209) (lf 131954281152576) (lf 119309428007049)) (node (lf 58827026554891) (lf 63229100089443) (lf 58827026554891) (lf 58827026554891)) (node (lf 65424767508503) (lf 138005152948435) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 113811198697611) (lf 1745097) (lf 85772107743256) (lf 113811198697611)) (node (lf 102264984453258) (lf 14295916691) (lf 136354877866086) (lf 102264984453258)) (node (lf 4058562945234340462606) (lf 66528037642343) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 1515577) (lf 16712114389) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 279255615845777434) (lf 70376529690716) (lf 11208302727)) (node (lf 14161207443) (lf 1663051) (lf 105564793733166) (lf 14161207443)) (node (lf 4362346521) (lf 14161600663) (lf 4362346521) (lf 4362346521)) (node (lf 132503030849681) (lf 1126029664986939562) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 9597722763) (lf 12953559227) (lf 8658034753) (lf 9597722763)) (node (lf 10268893331) (lf 15906480269) (lf 136351656640566) (lf 10268893331)) (node (lf 127005875298439) (lf 6174687306) (lf 127005875298439) (lf 127005875298439)) (node (lf 133603213598867) (lf 7449927727) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1171471) (lf 4722659250934311682080) (lf 83572547584016) (lf 1171471)) (node (lf 7969822190145161576584) (lf 114912858316945) (lf 128656685744206) (lf 7969822190145161576584)) (node (lf 129204361715851) (lf 16242229475) (lf 129204361715851) (lf 129204361715851)) (node (lf 4353710855362368028694) (lf 138005018468531) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 927837190347636870) (lf 1468229558448218118) (lf 1245208) (lf 927837190347636870)) (node (lf 6936696433977169445004) (lf 14564368595) (lf 136355548954736) (lf 6936696433977169445004)) (node (lf 96218744414351) (lf 136905372803273) (lf 96218744414351) (lf 96218744414351)) (node (lf 66524279136281) (lf 7986896999) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11208417415) (lf 138001260109995) (lf 1056887) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 129206509461643) (lf 128654538260526) (lf 7748434236364146507923)) (node (lf 106113677893777) (lf 122060287819926) (lf 106113677893777) (lf 106113677893777)) (node (lf 131954281685136) (lf 132507057873101) (lf 131954281685136) (lf 131954281685136))) (node (node (lf 10403045515) (lf 4362592315) (lf 3326211) (lf 10403045515)) (node (lf 12282159239) (lf 495439944778072078) (lf 126456320278586) (lf 12282159239)) (node (lf 1035927981531652230) (lf 1810525) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 2007219) (lf 132506990739664) (lf 2007219) (lf 2007219))) (node (node (lf 3154239499) (lf 106115557105825) (lf 102264245534736) (lf 3154239499)) (node (lf 237595) (lf 132505178579089) (lf 1884262) (lf 237595)) (node (lf 128654538793098) (lf 4353927054535982596134) (lf 128654538793098) (lf 128654538793098)) (node (lf 101717107859607) (lf 1126034063570387122) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 114910844690577) (lf 13893165191) (lf 136349643374616) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 14832836821) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 59930564976683) (lf 96768768655502) (lf 96768768655502)) (node (lf 16711622839) (lf 4722911483303528562744) (lf 16711622839) (lf 16711622839))))) (node (node (node (node (lf 1138823) (lf 16711688377) (lf 136905573990584) (lf 1138823)) (node (lf 7674638256168252833928) (lf 14564270279) (lf 1277980) (lf 7674638256168252833928)) (node (lf 34087008124942) (lf 14564352199) (lf 34087008124942) (lf 34087008124942)) (node (lf 35737416622097) (lf 138004616011947) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 110511187435657) (lf 1126003273486385306) (lf 70376663924798) (lf 110511187435657)) (node (lf 117108525703317) (lf 14832738507) (lf 105565330604086) (lf 117108525703317)) (node (lf 1368103) (lf 16711885001) (lf 1368103) (lf 1368103)) (node (lf 12550856883) (lf 7584211047) (lf 12550856883) (lf 12550856883))) (node (node (lf 13624500363) (lf 516155) (lf 3350935) (lf 13624500363)) (node (lf 101715094462601) (lf 999913480378728590) (lf 1572928) (lf 101715094462601)) (node (lf 58827831877675) (lf 14832730268) (lf 58827831877675) (lf 58827831877675)) (node (lf 2007229) (lf 1990771) (lf 2007229) (lf 2007229))) (node (node (lf 96216999387271) (lf 106115489988768) (lf 128652524994576) (lf 96216999387271)) (node (lf 102814874558603) (lf 1728595) (lf 128658296356966) (lf 102814874558603)) (node (lf 4058562945784431853606) (lf 127558852591782) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 828762948696850582) (lf 136905641320661) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1543626759) (lf 279256166205636650) (lf 16846315707) (lf 1543626759)) (node (lf 10403094675) (lf 15638143177) (lf 136349911810076) (lf 10403094675)) (node (lf 2214830097) (lf 14564253847) (lf 2214830097) (lf 2214830097)) (node (lf 62126769446929) (lf 1126029664987136202) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 2885804043) (lf 4094124061) (lf 1056881) (lf 2885804043)) (node (lf 3691192343) (lf 14027432077) (lf 128655075131446) (lf 3691192343)) (node (lf 100617059360903) (lf 136903761928345) (lf 100617059360903) (lf 100617059360903)) (node (lf 16308986035) (lf 7449960527) (lf 16308986035) (lf 16308986035))) (node (node (lf 112710479093899) (lf 1581121) (lf 3309923) (lf 112710479093899)) (node (lf 6789122479188201341064) (lf 44535523123217) (lf 136352327729216) (lf 6789122479188201341064)) (node (lf 10994520702001000833034) (lf 194621209362531) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 65424633159703) (lf 134706483716307) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 113811198697607) (lf 1745101) (lf 100065759117336) (lf 113811198697607)) (node (lf 121506840682651) (lf 16309182611) (lf 131957099724906) (lf 121506840682651)) (node (lf 97318524510375) (lf 136905372803303) (lf 97318524510375) (lf 97318524510375)) (node (lf 35737953558569) (lf 8121147507) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 10134610055) (lf 103916399648939) (lf 70376529690684) (lf 10134610055)) (node (lf 12013756563) (lf 7181295691) (lf 113261375242286) (lf 12013756563)) (node (lf 4362346513) (lf 122060287918278) (lf 4362346513) (lf 4362346513)) (node (lf 132504104607889) (lf 1126029114627145898) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 10403029131) (lf 106115557187741) (lf 8657969217) (lf 10403029131)) (node (lf 10268893319) (lf 8707854109071898132620) (lf 105565599039546) (lf 10268893319)) (node (lf 100067236438150) (lf 6174687258) (lf 100067236438150) (lf 100067236438150)) (node (lf 1515699) (lf 7449731119) (lf 1515699) (lf 1515699))) (node (node (lf 3154255887) (lf 4722659250934043246624) (lf 85771570872336) (lf 3154255887)) (node (lf 7969822190145161560200) (lf 132505178595529) (lf 131955220676686) (lf 7969822190145161560200)) (node (lf 129205167022219) (lf 16242262243) (lf 129205167022219) (lf 129205167022219)) (node (lf 4353710854812276670486) (lf 133605898215603) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 97317584773263) (lf 13893181639) (lf 126454038577176) (lf 97317584773263)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 136355683172466) (lf 8117288054694580748428)) (node (lf 792729753094504590) (lf 131957033582792) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 66524816023577) (lf 7986896951) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13355901063) (lf 138001260044443) (lf 1056879) (lf 13355901063)) (node (lf 86321931657363) (lf 113263389532298) (lf 131953073193006) (lf 86321931657363)) (node (lf 106113677861009) (lf 122059885166742) (lf 106113677861009) (lf 106113677861009)) (node (lf 1466419) (lf 16108069098) (lf 1466419) (lf 1466419))) (node (node (lf 11476787339) (lf 4362592311) (lf 3178789) (lf 11476787339)) (node (lf 819738705199775878) (lf 495439944778039310) (lf 128655343566906) (lf 819738705199775878)) (node (lf 3825541159) (lf 761885) (lf 3825541159) (lf 3825541159)) (node (lf 1548473) (lf 132506990739632) (lf 1548473) (lf 1548473))) (node (node (lf 3154239495) (lf 106115288670369) (lf 105562780467216) (lf 3154239495)) (node (lf 3959660571) (lf 132505178546321) (lf 1917034) (lf 3959660571)) (node (lf 128655344099466) (lf 128108608643239) (lf 128655344099466) (lf 128655344099466)) (node (lf 100617327796375) (lf 1099011914909499570) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 6493974569610265067656) (lf 127007486173319) (lf 100066027552796) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 16443449557) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 495455339820105802) (lf 96218677297294) (lf 96218677297294)) (node (lf 106115288719513) (lf 136905641238745) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 16711622809) (lf 1121530463204868280) (lf 1204359)) (node (lf 1204243) (lf 15638012103) (lf 126454307012636) (lf 1204243)) (node (lf 34086605471758) (lf 14564352151) (lf 34086605471758) (lf 34086605471758)) (node (lf 62126769446959) (lf 138004481728715) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 109960827576454) (lf 1126002723126591642) (lf 2056415) (lf 109960827576454)) (node (lf 1237015) (lf 15906480331) (lf 113261912113206) (lf 1237015)) (node (lf 30239724216359) (lf 14564270233) (lf 30239724216359) (lf 30239724216359)) (node (lf 12282388627) (lf 7584211023) (lf 12282388627) (lf 12282388627))) (node (node (lf 7453250302387237781643) (lf 4228309039) (lf 3342663) (lf 7453250302387237781643)) (node (lf 119307280507017) (lf 999913480378695822) (lf 126456722931776) (lf 119307280507017)) (node (lf 32438747488267) (lf 1827023) (lf 32438747488267) (lf 32438747488267)) (node (lf 1499191) (lf 531488535422451762) (lf 1499191) (lf 1499191))) (node (node (lf 113809185431687) (lf 106115221553312) (lf 131951059927056) (lf 113809185431687)) (node (lf 102265051635858) (lf 1522279351851835410) (lf 131956831289446) (lf 102265051635858)) (node (lf 4058562945784431853582) (lf 127008761233574) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 101167352037526) (lf 16712114419) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 2617434119) (lf 279256166205636634) (lf 16846250171) (lf 2617434119)) (node (lf 10403111059) (lf 14564270217) (lf 100067235512366) (lf 10403111059)) (node (lf 4362346525) (lf 14967005383) (lf 4362346525) (lf 4362346525)) (node (lf 106114751783057) (lf 1126029664987136170) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 2885902347) (lf 4362575917) (lf 1056833) (lf 2885902347)) (node (lf 3691175943) (lf 15906611405) (lf 131953610063926) (lf 3691175943)) (node (lf 127005875364007) (lf 1117012018828214424) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816619585683) (lf 7449960495) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 112710479126669) (lf 4722659250934311747632) (lf 3342691) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 62127843434513) (lf 1687630) (lf 7969714099905612644488)) (node (lf 102816082649227) (lf 133606435250403) (lf 102816082649227) (lf 102816082649227)) (node (lf 4353710855362368127014) (lf 134706483716275) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 783705509597364358) (lf 14228750536) (lf 105563317338136) (lf 783705509597364358)) (node (lf 121508719730843) (lf 133055135768722) (lf 136355146301546) (lf 121508719730843)) (node (lf 97318524510351) (lf 132506789404873) (lf 97318524510351) (lf 97318524510351)) (node (lf 35737953558553) (lf 8121147495) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 11208351879) (lf 138001394393267) (lf 70376529559612) (lf 11208351879)) (node (lf 14161240211) (lf 129206509478091) (lf 1425454) (lf 14161240211)) (node (lf 88521223381137) (lf 122060287918230) (lf 88521223381137) (lf 88521223381137)) (node (lf 131954281685166) (lf 1941613) (lf 131954281685166) (lf 131954281685166))) (node (node (lf 11476770955) (lf 12685107357) (lf 3162371) (lf 11476770955)) (node (lf 12282175639) (lf 1695823) (lf 113262180548666) (lf 12282175639)) (node (lf 126455515504774) (lf 6174621722) (lf 126455515504774) (lf 126455515504774)) (node (lf 1548467) (lf 132507057856689) (lf 1548467) (lf 1548467))) (node (node (lf 5301739535) (lf 106115557171377) (lf 95667175669776) (lf 5301739535)) (node (lf 1269787) (lf 114912858284177) (lf 133054732320846) (lf 1269787)) (node (lf 102266259726474) (lf 1892455) (lf 102266259726474) (lf 102266259726474)) (node (lf 101717107957927) (lf 1126034063570518226) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 114909770817679) (lf 15503794375) (lf 128653061865496) (lf 114909770817679)) (node (lf 8117414157133615939732) (lf 16443416787) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 136355080093896) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953526455) (lf 7986798647) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 13356032135) (lf 846779546229620890) (lf 1056831) (lf 13356032135)) (node (lf 117108257235091) (lf 128656552321162) (lf 133052584837166) (lf 117108257235091)) (node (lf 88521156264080) (lf 1777753) (lf 88521156264080) (lf 88521156264080)) (node (lf 32439284424723) (lf 15906717900) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 13624270987) (lf 4362592303) (lf 3309861) (lf 13624270987)) (node (lf 84122774184073) (lf 495439394686681102) (lf 131953878499386) (lf 84122774184073)) (node (lf 1400875) (lf 14832795852) (lf 1400875) (lf 1400875)) (node (lf 1515669) (lf 132506990543024) (lf 1515669) (lf 1515669))) (node (node (lf 5301985295) (lf 869298094524989600) (lf 113259361976336) (lf 5301985295)) (node (lf 221195) (lf 1080978823360118984) (lf 1966192) (lf 221195)) (node (lf 4094009387) (lf 128108608413863) (lf 4094009387) (lf 4094009387)) (node (lf 828762948696850582) (lf 1126033512673722546) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 7674566190327676371080) (lf 15503777927) (lf 102265050841116) (lf 7674566190327676371080)) (node (lf 17593931055118) (lf 16443482325) (lf 17593931055118) (lf 17593931055118)) (node (lf 1450033) (lf 495455339820105770) (lf 1450033) (lf 1450033)) (node (lf 136902151184567) (lf 136904835801273) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1204363) (lf 136902151184537) (lf 136904768684216) (lf 1204363)) (node (lf 1812127763) (lf 14564335817) (lf 128653330300956) (lf 1812127763)) (node (lf 1318945) (lf 14967054535) (lf 1318945) (lf 1318945)) (node (lf 62125695688721) (lf 138004481728683) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 109961364447366) (lf 1548349) (lf 2048222) (lf 109961364447366)) (node (lf 1677910035) (lf 14832771277) (lf 1490998) (lf 1677910035)) (node (lf 30239724199943) (lf 16711884953) (lf 30239724199943) (lf 30239724199943)) (node (lf 16308953267) (lf 7584210991) (lf 16308953267) (lf 16308953267))) (node (node (lf 86321394720907) (lf 516151) (lf 3293523) (lf 86321394720907)) (node (lf 119307280490633) (lf 999912930287337614) (lf 128655746220096) (lf 119307280490633)) (node (lf 58827831894059) (lf 1859683) (lf 58827831894059) (lf 58827831894059)) (node (lf 65424767508519) (lf 531488535422320690) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 113811198713999) (lf 1679561) (lf 136349106503696) (lf 113811198713999)) (node (lf 102265051635850) (lf 16309199059) (lf 133056342933606) (lf 102265051635850)) (node (lf 4058562945784431820814) (lf 1908841) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 100617260679318) (lf 16443662549) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 9597689991) (lf 279256166205571098) (lf 138004951548090) (lf 9597689991)) (node (lf 12013723795) (lf 15638012041) (lf 102266258800686) (lf 12013723795)) (node (lf 2214797329) (lf 14967005335) (lf 2214797329) (lf 2214797329)) (node (lf 132504104607919) (lf 1062978719843958954) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 5033517067) (lf 4362575901) (lf 8658034801) (lf 5033517067)) (node (lf 100615582834835) (lf 14832738445) (lf 133053121708086) (lf 100615582834835)) (node (lf 127005338427527) (lf 6241804315) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213631667) (lf 7449927759) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112159850864778) (lf 4722659250934311747616) (lf 3187075) (lf 112159850864778)) (node (lf 7969822190145161576596) (lf 132505178595533) (lf 126457662455886) (lf 7969822190145161576596)) (node (lf 129205167055019) (lf 15705358563) (lf 129205167055019) (lf 129205167055019)) (node (lf 4353710855362368126998) (lf 138005018599603) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 927820697673220230) (lf 1630279) (lf 113259898847256) (lf 927820697673220230)) (node (lf 121508719763613) (lf 6241820755) (lf 133057014022256) (lf 121508719763613)) (node (lf 97318524477583) (lf 136904835915977) (lf 97318524477583) (lf 97318524477583)) (node (lf 66524816023607) (lf 8121147447) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13355835527) (lf 138001394393259) (lf 70375992688700) (lf 13355835527)) (node (lf 14161436819) (lf 113813212455051) (lf 126455514972206) (lf 14161436819)) (node (lf 106113677893785) (lf 118761350283414) (lf 106113677893785) (lf 106113677893785)) (node (lf 131953275027600) (lf 7584194667) (lf 131953275027600) (lf 131953275027600))) (node (node (lf 13624254603) (lf 12953559197) (lf 3293443) (lf 13624254603)) (node (lf 12282159251) (lf 495439944778072134) (lf 1523770) (lf 12282159251)) (node (lf 126456052375686) (lf 5503533082) (lf 126456052375686) (lf 126456052375686)) (node (lf 1466517) (lf 132506789224625) (lf 1466517) (lf 1466517))) (node (node (lf 43433863553039) (lf 106115557171361) (lf 100065222246416) (lf 43433863553039)) (node (lf 3959660571) (lf 132505178595473) (lf 136353267253326) (lf 3959660571)) (node (lf 128655344124075) (lf 4353927054535982596166) (lf 128655344124075) (lf 128655344124075)) (node (lf 101717107957911) (lf 1126034063570518194) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 114910844559497) (lf 15503843527) (lf 131951596797976) (lf 114910844559497)) (node (lf 8117414157133615939724) (lf 14295916693) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96768768688270) (lf 136355549880520) (lf 96768768688270) (lf 96768768688270)) (node (lf 12416639129) (lf 4722911483303528562776) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 7305658333200028598407) (lf 1126003273486450858) (lf 974959) (lf 7305658333200028598407)) (node (lf 10537312403) (lf 128656686538890) (lf 136351119769646) (lf 10537312403)) (node (lf 105563922038928) (lf 16711885013) (lf 105563922038928) (lf 105563922038928)) (node (lf 63225878470707) (lf 16108069068) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11476885643) (lf 532543) (lf 3162411) (lf 11476885643)) (node (lf 119307280507029) (lf 999913480378728646) (lf 136351925076026) (lf 119307280507029)) (node (lf 32438747504683) (lf 121510263619740) (lf 32438747504683) (lf 32438747504683)) (node (lf 2007225) (lf 132506722107568) (lf 2007225) (lf 2007225))) (node (node (lf 96216999387275) (lf 106115490054320) (lf 1179664) (lf 96216999387275)) (node (lf 483355) (lf 941365585509941392) (lf 1982578) (lf 483355)) (node (lf 1433647) (lf 127558852821190) (lf 1433647) (lf 1433647)) (node (lf 101167352135846) (lf 2007157) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7674638247921714299016) (lf 1035941177416278150) (lf 105563585773596) (lf 7674638247921714299016)) (node (lf 34087008157718) (lf 9003002018649834406036) (lf 34087008157718) (lf 34087008157718)) (node (lf 35737416622125) (lf 495455339819909162) (lf 35737416622125) (lf 35737416622125)) (node (lf 136901614297241) (lf 136905574121688) (lf 136901614297241) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d622f81870929 0x62e0c3818b0921 0x62c22a818508b5 0xe8c1d284ce8317) (w 0x13de143826c88ab 0x13e616382810585 0x13ee27283a7092d 0x13ec1d183b10935)) (q (w 0x13f606f80fe89f7 0xd7a27fc0df096d 0xc941364501869a 0x141606f84b88a07) (w 0x108a283c23f0205 0xfbc1fc45098746 0x143600982c48a17 0xb14287c2a109ed))) (q (q (w 0xb4416a826c8a23 0x145614b826c8a27 0x58a28bc14f02f5 0x4f411145198252) (w 0x147605281e08a37 0x147e1d083a909c9 0xb1a290c0df0201 0xfbc25445118a22)) (q (w 0xfd4274452387da 0x592291c5230962 0x44c22f4525828e 0x14a60d880088a4f) (w 0x58a295c2290499 0x2ac081452d830a 0x14c6114824e8a5f 0x942299c327080d)))) (q (q (q (w 0x8e41284535847e 0x14e613b82be8a6f 0x5d2281c3210a05 0x1c072453b825a) (w 0xfbc25240e581ce 0x4b40f340e789ae 0x14fe19384028a7b 0x129c26181ef09c1)) (q (w 0x150e1f284028a83 0x1516110803f043d 0x151e206814f0721 0x1526261823b094d) (w 0x129c2a5c3ef09c1 0x153e0c7825e8a9b 0xb122a8c34d0719 0x9cc162455384ee))) (q (q (w 0x155e21484e08aab 0x1b22acc42f09c1 0x1b616282bf007a 0x123a2adc1b503bd) (w 0x156a247c2490486 0x4b40bd455b825a 0x157e11784868abb 0x158624883b30981)) (q (w 0x124611f82490921 0x120a2b1c34909b5 0x5340bb456581b2 0x59a2b4c0690acf) (w 0xba418a456b8492 0xdd22b7c3210adb 0x15c61de83bb0512 0x15ce1d483a309d5))))) (q (q (q (q (w 0x87a2bac55909b9 0x15e611885778346 0x15ee143828b077d 0xb1c14382a105c1) (w 0xeb424d4287858a 0xe8424c457d89d6 0x136a2bec57d074e 0x120a2bfc495075a)) (q (w 0xaa41cf45818676 0x9a413582e08b07 0x8ac0a3820e85c3 0x161e11084b68b0b) (w 0x8822c4c19f0419 0x74a2c5c1b30376 0x113c21a458d833e 0x10d609080010876))) (q (q (w 0xfe20a0c1410292 0xa34012414986ce 0xa361cb8416804b 0x9422c7c3e1078d) (w 0x48c0e8459182fa 0x16560be82528b27 0x165e0f681ef08f1 0x9b228dc2270a35)) (q (w 0x4a40b4459985a6 0xfc02083928b37 0xec01e83928b3b 0x168609481668b3f) (w 0x7322d1c1ef04a5 0x2ac0e741cd833e 0x60c23245a583e2 0x57c0c285a78936)))) (q (q (q (w 0x169e0c585a68b53 0xb1a0f8c1f10995 0xbe413645ab84ee 0x16be13982be8b5b) (w 0x642d8c01d0631 0x16d61ba83b88b67 0x9b22dbc2790635 0x6fc20345b985e6)) (q (w 0xdcc1ff45bb87fe 0x16fe206838a8b7b 0x170613281bb04c5 0x79a2e1c19d0869) (w 0x6bc11245c5835e 0x172619d84168b8f 0xd061a0826b0685 0xf721a1c2fd07a9))) (q (q (w 0x8322e5c40b035e 0x108a2e6c2430452 0xa041b145cf87d6 0x10c412745d18512) (w 0x1756156839c8ba7 0xbfe188830b05fd 0x175e1d0839706f5 0x3fa2ecc36b077d)) (q (w 0x9822edc0df0486 0x37c19a45dd822e 0xa4c06c83348bbf 0x178e2ea83b88bc3) (w 0x87a2f2c2930701 0x4022f3c1b90386 0x35c07f45e980aa 0x102c21345eb8486)))))) (q (q (q (q (q (w 0x20400780268bdb 0x9dc18d400f8106 0x5403645ef868a 0xe416145f1858a) (w 0x6bc1eb45f38082 0xf540dc83dc8beb 0x17e602a81028bef 0x1122fdc1b30805)) (q (w 0xd9c1ab45fd808e 0x180611985dc8bff 0x1232301c0210195 0x1024213448d848e) (w 0x181e02881028c0b 0x1826189801b0629 0xafa305c0df0b99 0xb1a306c2c3002e))) (q (q (w 0x9fc189460f8026 0x6409a46118c12 0x17da309c1df03c2 0x8a41054615869a) (w 0x186606f83328c2f 0x186e1f281a707ad 0xffa30ec37706bd 0x354199461f86d6)) (q (w 0x188e05580fe8c43 0x18961f281a707b1 0xae2313c1bf0c25 0x17fc1ff462980aa) (w 0xe2c021829a8bff 0x8cc110462b871a 0x18be13b83128c5b 0x1852318c345084d)))) (q (q (q (w 0xdac1dc46158812 0x18d621584228c67 0x77a31bc1f30ba5 0x100a31cc1e10032) (w 0xd1429c463b83fa 0x169e12585a68a73 0x15ba2a8c4090aa1 0xd142db456f8162)) (q (w 0x14ae11c852a8b6f 0x169212ac2550ab5 0x91c0e7455b848e 0x18f608785da8b4b) (w 0x221bc4370001 0x10ec09040018872 0x48621e81208873 0x111a21dc44f087d))) (q (q (w 0x112421b443d8892 0x10fe2218440886f 0x14aa000c4430001 0x9042c24441885a) (w 0x111e1d484228887 0xcc2224c375077d 0xab41de444f8526 0x161601f81588a57)) (q (w 0xd0a29bc2290a6d 0xa4c2eb434385e6 0x19061d584228c7f 0xafc321c03d0539) (w 0xe741dc4645858a 0x172611585c88c8f 0x187a324c33b0bbd 0xcec2f043e387c6))))) (q (q (q (q (w 0xb3616686288c97 0x9822cac5950779 0xb8c1ec464d8402 0x19461f784228c9f) (w 0xcca329c36b0bc5 0xe94211465581b6 0x196600a80088caf 0x94a28ec19b0a39)) (q (w 0xa4c15b465b83d2 0x5c18d42b78756 0x197e18084268cbb 0xbb2330c30d0c39) (w 0x198e18c83130122 0x199613a836d06bd 0xd7a1e2c3470789 0x10f4225466784ea))) (q (q (w 0x782172c34b05ca 0x64c1df443d83ee 0x19a61a6838a8897 0xd82335c0b50631) (w 0x18aa336c365050a 0x18ae1a686690546 0x88a337c27d0631 0x88a338c225036a)) (q (w 0x1034213467381c6 0x16fe1cf85be8ceb 0x9d613482750cc5 0x77a33bc0a50205) (w 0xa4c15c4679835e 0x19ee0f4824e8573 0x97a33ec19304c9 0x74099467f83fa)))) (q (q (q (w 0x792340c36106be 0x143a341c1e70366 0x7a4200468585e2 0xc8c18f826c8d0f) (w 0x199e1b786668d13 0xca6195832904d9 0x16ea195c20704c9 0xa9c27b468b86d6)) (q (w 0xdc42dd44f785f2 0x1a3e06b820e8d1b 0x52a348c207080d 0x79a21cc4390876) (w 0x7e4201443b835a 0x8d40d182208d27 0x1a4e1f286928d2b 0x78234bc1a707b5))) (q (q (w 0x1a5c1e88699860a 0x197e32f83d487a3 0x6bc11043d187a2 0x1a6e0d583d88d2f) (w 0xf9430f469d87ca 0x199e1a686668d3f 0xd7a350c39904d9 0x143418c46a384ee)) (q (w 0x184163450d84f2 0x1a9e1b581348d4b 0x1aa620381ff0d01 0x198a355c0df0209) (w 0xb0a356c26904e6 0x27404c46af8076 0x2761f084148133 0x982358c0150265))))))) (q (q (q (q (q (q (w 0xa8c2d646b383fa 0x4860f581208d6b 0xee20f5c2990585 0xb3c1b58539054a) (w 0x1ae614a82be8d6f 0x191a2ccc2cf0b31 0xdc613682d306e2 0xb12169c2d30b5d)) (q (w 0x16be13b85390c86 0x16e2321c1b10449 0xdac35445b98546 0x4c413d83628d53) (w 0x1aee17882ec84f7 0xd1418c80910c5d 0x2342f746bd84ee 0x76420146bf812a))) (q (q (w 0xd7c145861c8d83 0x14a629482208d87 0xee2362c19b03bd 0xd7a363c26d055a) (w 0x70c20046c986d6 0x1b361a683d68d97 0x22367c28b06ed 0xc62368c0190122)) (q (w 0x53411146d384f2 0x1b5e0f984b08dab 0xe4a36cc14f0449 0xbc428846db869a) (w 0x1b762db82790632 0x4022c8c59102ed 0xfc421146df80ba 0x1b8e08682508dc3)))) (q (q (q (w 0x1b9600a816f0265 0x5da373c06302f1 0x53c11146e98322 0x1bb603482c68dd7) (w 0x5ea377c13702f5 0xa8414e46f182b6 0xe34152829a8de7 0x8dc326429b8726)) (q (w 0x1bde0d882208deb 0x98237cc0e101e9 0x27c37c46fb846e 0x3dc04580fa8df3) (w 0x20c147800e8117 0x6ac1f283d6801f 0x88c049821e8dfb 0x1c0615685b48dff))) (q (q (w 0xcd2381c04f01e5 0x36408047058526 0x1c261b985ba8e0f 0xc62385c36706b1) (w 0xd92386c3130da2 0x1aec18c45938b26 0x1c4604780088e1f 0xc62379c6f30589)) (q (w 0x9fa342c2c50d0a 0x1c4e18d83150506 0x79238ac15d0869 0x48c0e94717825a) (w 0x4ce09983648e33 0x9e42db82f10631 0x1c7613b83648e37 0x1a0a099c2770265))))) (q (q (q (q (w 0x1c3c18d471f826a 0x16ac34285ee8e1f 0xa1418c468584ee 0x15c0b347218516) (w 0x1c7c00a86828e47 0x5400b83648e4b 0x1c9e0c28164802f 0x58c10581230d89)) (q (w 0x1b1609484d882c7 0xa72394c36b06c1 0x15ec3504385870a 0xe3415283928d43) (w 0x174029845c8e57 0x1cb602e810288bb 0x141a362c6c5094d 0x61429a472f8156))) (q (q (w 0x1cc606b84808a6b 0x17ea293c5270985 0xe322fdc3d70cbe 0x13021cfc72b073e) (w 0xe432c465f80ba 0x128232cc17702ea 0x1232395c2470486 0x1bfc32c448d8492)) (q (w 0x6fc1eb46ff8446 0xefc154839c8e67 0xd242f247358776 0x6cc0dd821e8bcb) (w 0x1ce639083748e6f 0xa6a39dc12b03cd 0x102c37b473d881a 0x1c3e205870e8def)))) (q (q (q (w 0x98239fc40d02b1 0xabc02747418462 0x1cf60a7873c809f 0x193a3a1c14f0725) (w 0xa4c1bf464f87be 0x1d1e12384a68e8b 0x1bdc205809507b1 0x102c1a983608def)) (q (w 0x640bc4749881a 0x1d36388874b8026 0xe441c7840906a1 0x100c1458372871f) (w 0x9ac16f428b8802 0x1d3e0b581de85bf 0x70c2f3803f0441 0xd422f3c4250372))) (q (q (w 0x8c0664751879a 0x1d561b583ba8ea7 0x9b23abc45d02c9 0xfc41ab475985b6) (w 0x198c002827e86af 0xff4367475b85da 0xe641b6826c8d9f 0x1d7621684c286db)) (q (w 0xdda3afc1fd03bd 0x7f420347618512 0xdcc1db81768ec7 0x6e40ef47658512) (w 0x5e401d81748ecf 0x100417d86a08ed3 0x40217dc4070e6a 0xfa413646a181ae)))))) (q (q (q (q (q (w 0x1db615483908ed7 0x8323b7c0d70885 0x34a3b8c22b01ae 0x17425240d38142) (w 0x14961d685248ee7 0x16aa334c4090cd1 0x45c37a45ab868a 0x18be1a2862e8deb)) (q (w 0x190a29bc42d0a6d 0xd1416946438816 0x1be611a86f885a7 0x1c6a37ec40b0df9) (w 0x10a404e471b868a 0xa36215828c813b 0x143239dc0b90e75 0xd14356450d868a))) (q (q (w 0x1c3e212870e8d5b 0x1a122d7c3450b5d 0x8f43934685868a 0x1dd621485ce8e4f) (w 0x18aa3bbc42b0821 0x10b420a462b8812 0x8e611c86168ef3 0x18d215cc3ab0571)) (q (w 0x10c42ca46178742 0x58e12081628b2b 0x1482120c3ef0b25 0xc8c35645218486) (w 0x6c60d886f68b27 0xb32356c3a70e4d 0xd1436e42cd874a 0x1bde1f884468dbb)))) (q (q (q (w 0x1de232ec0130cb9 0xd7409b4727845e 0x1da40ad4779803a 0x7d412f477b82ea) (w 0x1dfe133839c8efb 0x7823c0c38902ed 0x1e0e0fa825f036a 0x7923c2c27f0631)) (q (w 0x1dfc1ba47878026 0x1e26096828a8eff 0x7921eec09507b9 0x19b41bb478b8f12) (w 0x10c0aa466d86c2 0x9821c6c38d0716 0xdac200478d83ea 0x1e460d281de8f1f))) (q (q (w 0x1e4e20081b903c1 0x1e561dc82b10c8d 0x1d1a3cbc2310a9d 0x7d43a34799816e) (w 0x9a3cdc18f04ca 0xc7c31d4027851e 0xa2416c837504da 0xd439a802700fe)) (q (w 0x47402f817702a2 0x63c3b4812d0e96 0x240e18237016a 0x7d42a7818f0e96) (w 0x3f2013c79b0f32 0x115c23d805501b2 0x15a408d8117094a 0x9c39580090176))))) (q (q (q (q (w 0x63c052874b0f32 0x9e3cd8107048e 0x1cd40c7877f0ae1 0xb5c08e407f831e) (w 0x9c0c787828513 0x1cfc11040278e8e 0xa3e003808d043a 0x8c42bc85850441)) (q (w 0x115e124849486eb 0x2d40f04027804e 0x1cfe19d809c8b0b 0x1cca3a5c40b043d) (w 0x4b43364733835e 0x1e661f084ee8f07 0x15e43cdc16b04bd 0x57421c479d8462))) (q (q (w 0x10340a786fe8873 0x1e7e00e82c48dff 0x8721bac1a306e9 0x1d2a3d0c2350346) (w 0x46413147a3835e 0x19e400c81e08f4b 0x68c0f047a7835e 0x16b23d5c0190f53)) (q (w 0xa0e18a831b0506 0x16b61a7827d06c5 0x5ea3c3c0150f0d 0x38c3d047ad8256) (w 0x87404681e08f43 0x1dfc39a47af835a 0x1ec605b81e08eff 0x10523d9c12d03bd)))) (q (q (q (w 0x1002199c3330c9e 0xf8439344158406 0x1ed602a85208c9f 0x12923dbc1bb03c1) (w 0x83a3dcc4cf0252 0xeb427147bb8486 0x90c29247bd8762 0x1f061b586808f7f)) (q (w 0xdfa3e1c0530ad5 0x13323e2c147075a 0x4dc3b447c78526 0x1f2e1fa84e68f93) (w 0x1f360cf83f3039d 0x73612183f30399 0x11f22d9c4250b65 0x43c22f47cf81b2))) (q (q (w 0x1f4e12181648fa3 0x1f5602981290ad5 0xeb40a380530fa5 0x1f6616b83be8faf) (w 0x8323edc2430c69 0x444127420d8486 0x2cc00441ed83da 0x7e405d47dd8162)) (q (w 0x1f7e0038003040a 0x70c2f3828f0011 0x6fc0ef81e10032 0x17426647e18372) (w 0x15aa3f2c3450fc7 0x1fa61d987e780ba 0x1aae121805d0d55 0x1f8425b8345099a)))))))) (q (q (q (q (q (q (q (w 0x6fc0dc81e1014a 0xf9427047e1892a 0x1fae1f983ef09be 0x109406a80df0b0d) (w 0x1fb608684828b0f 0x6e42c387e50201 0x41c3f0848d092a 0x161e0e181bf04c2)) (q (w 0x129c3f5848d0845 0x161e2c3875d0fc2 0x1332283c0530a0d 0x12541d987e1868a) (w 0x148425b45878b0e 0x1fae12184228fcb 0x62e2d4818b0991 0x13422d4c441098d))) (q (q (w 0x2023f7c3b3075a 0x6341314195832a 0x1fce0d783d88fe3 0x4023fac33901ed) (w 0x1fe606f87f780a6 0x8823fdc0510a41 0x5440bb47fd8352 0x1a40bb459f8b3e)) (q (w 0x200603586f08fff 0x93a401c17d0881 0x10b6114842d0486 0x20161cc82950721) (w 0xde620b83790669 0x100a403c13d0f75 0x9b2404c3e50406 0xb6416d832907c6)))) (q (q (q (w 0x90c3b842db8bb2 0x6d40d9854e8ee3 0x32c00880249017 0x460dd81c1019e) (w 0x1622012c015026d 0x61429b45898486 0x15ec156826c901b 0x90c347480f877a)) (q (w 0x1b6e20486da8d1f 0x82e0cf82430415 0x170a3ecc1930fb1 0x4fc0a28127024a) (w 0x204e10182609023 0x10da0b4c05d02d1 0x203a02cc05b00b2 0x89c2c4405b85f2))) (q (q (w 0xb6616c8758886f 0x1c5c0ef87690e99 0x90c370474d825a 0x1d660dc828a8dc3) (w 0x203e0da81bb03bd 0x77240ac05d0a41 0x1fe2008c1b50022 0xbec1dd41dd8486)) (q (w 0x147c2b984e285f7 0x94428d81648a3f 0x15ce0a686728a37 0x3e2339c67703c1) (w 0x8bc2404035806a 0x1fe6035817a8cef 0x134a40bc1b90805 0x133a40cc3ab0742))))) (q (q (q (q (w 0x151240dc3b30762 0x3ac1104545884a 0x1372077c42501de 0x1b5c235481d8856) (w 0x7c4236446b8b2e 0xec42d041f18b2e 0x87c2a281588b2f 0x190426d45a1884a)) (q (w 0xecc1d384d28daf 0x20862b28100903f 0x10f2411c1a30b09 0x5142e148258346) (w 0x83c0b08520828b 0x58606f82290a6e 0x170e0ff88170b09 0x94c09181e903c9))) (q (q (w 0xfbc245482782ce 0x197c290482988f6 0xdac203482b8966 0x20be0d585a0905b) (w 0x184a28dc4250a35 0x109434a48318346 0xc00280e88d2b 0x1dae3b584029067)) (q (w 0x32a41ac04d01e5 0x35428d48378142 0x1fa228dc23f0202 0x4a43f441c7838e) (w 0x20ee0d582209073 0x170a41ec3eb09a9 0x69c2c245c3864e 0x18e400441f783ee)))) (q (q (q (w 0x384004483f8a8a 0x582421c0e31083 0x4840e84161847e 0x674408810500b2) (w 0x8fc107820d027e 0x11c03e40598452 0x4fe28e820c8243 0x8fc0cec75d0845)) (q (w 0xb6c22f48118766 0x5f40c2818309ba 0x83428e81048307 0x1741d9851a85b7) (w 0xd1440884cc8a37 0x3540e581048a3b 0x1ab409e822302ce 0xc5a0e5c23f084a))) (q (q (w 0x151442187dd04fa 0x1a041e683cb0442 0xc5e193842507fe 0xc5c1b581cb09b9) (w 0xd14266805d0766 0x13841f984df092a 0x147411a84a707de 0x136428d810d0906)) (q (w 0xd14266805d0b2e 0x1d74253823f092a 0x13640c184de8397 0xfbc1fa83f309c2) (w 0x1d740e584230307 0x12541a284cd0766 0x72e25b84a7047e 0x12dc0e580b51049)))))) (q (q (q (q (q (w 0x10942c385fa8397 0x15042204317869a 0x162418b84de879b 0x129c2cb84d9079a) (w 0x174114852509b6 0x72c06f8345099a 0xb6a18bc23f092a 0x8a411f844103d2)) (q (w 0x37c1a284cd00ba 0xb6e0e58317092a 0x83c10680ad0289 0x8a411f818300b2) (w 0x137a02cc18102fe 0x170c27085cf03ee 0x1d7416d8059094e 0x12541a284cd0766))) (q (q (w 0x1660e580df047e 0x2b62408293090d 0x150a0a2c4250535 0x1fbc211417f840a) (w 0x13441cb84d28303 0x12940f784d68307 0x83e3a8828a8397 0x133214dc3e50f1d)) (q (w 0x16426142db8dae 0xc5e1f2840080b3 0x12a21e6c3270d51 0x12ba1ffc3f307e2) (w 0x125228dc3ff0f96 0x147628d81818302 0x10040e181b90b41 0x170e0a385e48a8b)))) (q (q (q (w 0x170c25b870b0a89 0x137c26c81290692 0x81c26684db094e 0x16428d851d0aae) (w 0x60228dc4950fde 0x60626f84a707e6 0x137228ec2070a65 0xf362ab842b079a)) (q (w 0x602166c2930599 0x6061a9851b079a 0x10940da81c307ad 0xc3c18080ce879b) (w 0x6d40e181c107b2 0x1640c0842504c2 0x17a20c0c0590402 0x51c27541c181ae))) (q (q (w 0x8c4326451b897a 0x117c02b85248a8b 0x45c32584828b87 0x16426684db0302) (w 0x179608d867c8303 0x12d22f4c1b50b09 0x46c2a2464d80ba 0x19f61f884e28a8b)) (q (w 0x41c08b81c10905 0x9940be85248383 0x179422f80570382 0xdd425b405783f6) (w 0x16424a842500ae 0x70422f405789b6 0x7ec132811b0383 0x89c0b14525899a))))) (q (q (q (q (w 0x51c0fd811b04c2 0x136c25b852502fa 0x14940be85c30fde 0x133426d8059096e) (w 0x117a0b1c4950302 0x13740b18545059a 0x60426684db00ae 0xf3202bc45700b2)) (q (w 0x37c2c484df069a 0x12dc02e859709b2 0x89c0be84cd094e 0x125402b826104ca) (w 0x12da02bc059091a 0x15c08d84cd0382 0x1641008059091a 0x58e118825e80af))) (q (q (w 0x984083845d1041 0x15c2a286010462 0x80402c848d092a 0x42c241405780b2) (w 0x15c0fd85e88303 0x1dc424041c180b2 0x11740b383b3096a 0x16140f2819b0246)) (q (w 0x17742478495016a 0x97c0be82610236 0x16402b81fb0382 0x16402b81fb1046) (w 0x1663da845e80af 0x176a0e0c4cd096e 0xd1402b42cd820e 0x69c1a6861280af)))) (q (q (q (w 0xc2431d43cd8c36 0x123e2c0809c88af 0x149639685db0969 0x10042a2c32306e5) (w 0x17761f686408b87 0x149212ec23704b9 0x6e420045258492 0x14e415283bc8bd3)) (q (w 0xb5c0c985af8b5e 0x1aa608c86fa8c03 0x12fa356c2a70679 0x116236bc4b907da) (w 0x40c07f805301be 0x2dc05c80088e17 0x1b2418587628f97 0xfb4273481186d6))) (q (q (w 0x103c21344e787d6 0x21161f884f29043 0x166204bc0970bdd 0x9dc2f8831905e2) (w 0x1dd427745f18bde 0x1a9614c86a4908f 0x9dc36182750c39 0x1c943cf871e8d87)) (q (w 0x7f441847258d06 0x139c42284e88f3f 0x20c60fa883089cf 0x13c2422c84709e1) (w 0x135a423c4ef07d6 0xfc426a483d907a 0x9dc18c44d5899e 0x1c7430085f09093))))))) (q (q (q (q (q (q (w 0x18063de84228be3 0x19fa3b1c36b0ec5 0x184a425c1970386 0x924211484d836a) (w 0x21463b88484909f 0x214e12f8119032d 0x1aca411c1fb1045 0x102c3f948558462)) (q (w 0x62e0af818a8fe7 0x17d2108c2430421 0x102c34e45f58816 0x1e4e0fc87928d3b) (w 0x7b2147c08f051d 0x102c39941ed8476 0x460dd80108e67 0x141a2cbc2450b2d))) (q (q (w 0x10a41fc45078226 0x8ee11d85a290af 0x4022d1c3ab0c69 0xd1436146358492) (w 0xd3420483d48d87 0x1f3612187cc87ab 0x8ea3cec1f50f39 0x924396423b8862)) (q (w 0xb7e13482de8863 0x117a42cc39709b5 0x17402984cd0fb2 0x216e2ed84b68fb3) (w 0x122242ec1f50e81 0x8ac39f485f8e7e 0x218e33a857c90c3 0x123e270848f09bd)))) (q (q (q (w 0x17aa432c1090bd5 0x4424180a50216 0x217422f84b7046e 0x460fd82610bca) (w 0x134a0fdc1ad0011 0x115622a84e5075e 0x13323bfc77f0ae1 0x1e32433c4d9075e)) (q (w 0x60422f478d84aa 0x21a60c785c08303 0x4b43bd486b892a 0xea4243486d8f1a) (w 0x1fc24a486f890a 0x218c42748718c0a 0xbc21c484f89ce 0xdf420983f90276))) (q (q (w 0xd241f0835906f6 0x127424c8369072e 0x139c24d849f092e 0xbe4318209109e) (w 0xba1bec1090905 0x117431a402f8cea 0xbe2f6802e87f3 0x5ac10e80e30011)) (q (w 0x68c39d87b103be 0x58c0c68259023a 0x208c0fa8741005e 0x58e12184b6805f) (w 0x96628f8423005e 0x96421cc3ed09b1 0x5b4161425989c2 0xe8c26c4497871e))))) (q (q (q (q (w 0x139c25b82430846 0x96430284dd005e 0x9242e784de805f 0xd4c3c1849510c6) (w 0x123a12cc02f0cea 0x126624184b70456 0x1dbc26d425984b2 0x17b424a8483096e)) (q (w 0x127612c849b8c0a 0x4b40ef83cf0cd9 0xf3c3e581e6893f 0x127c12d87830ed2) (w 0x96424e8427025a 0x1e342e04259805e 0x9660178259093a 0x133426e83eb0b45))) (q (q (w 0x125412484df09b6 0x17b41a986c30cea 0x173a24ec02f0cea 0x1f5c26d45a3874e) (w 0x13d42d184df0c0a 0x12dc26e845f0492 0x127424a82590232 0x168e0fa86fa893b)) (q (w 0x70212cc49d04b2 0x41c38b87cb00d2 0x5d43c6825b031a 0xd4c1c386750aba) (w 0xbc0968783084e 0x1da43e541c184b2 0x127c0f3886d04b6 0x7041a683cf0bda)))) (q (q (q (w 0x96409684270f06 0x1252017c4e1005e 0x9c27386750c02 0x77422f41c1805e) (w 0x12dc24c811903bb 0x9660e08495020e 0x40405287390fb1 0x12dc06b88650212)) (q (w 0xf3c2d18482879f 0xbc013801108e2 0x4612c81c1092a 0x2942f085f10999) (w 0x15942c0848301fe 0x19d4083835309b6 0x7060178011004e 0xaf422282cb04e1))) (q (q (w 0x13343e380010572 0x2a408085f101ba 0x14c08180a5014e 0x15fc26d845f08e2) (w 0x12540e08119022e 0xd5433a8353004e 0x6083802f0022 0x77425b40118932)) (q (w 0x125400880a78232 0x1262000c1070002 0x42d1800110ba 0x29c008c49b0003) (w 0x41c00085ed092a 0x42d180108003 0x460be87be8003 0x133a03fc67500fd)))))) (q (q (q (q (q (w 0x1fc00040a78756 0x144339407f805e 0xe0c0bb880b03ea 0x63c2b880271042) (w 0x1fc0178001084e 0x40af886b020e 0x40af8871005e 0x7d43a6407f805e)) (q (w 0xbc000818f00fe 0xbe06d87048003 0x68c0ef816b043d 0x2a60d181de80ff) (w 0xb0a06ec1350b89 0xa64034838f0b06 0x7ec11041c182a2 0x96627e84b483bb))) (q (q (w 0x10ea0f5c06103d5 0x8c03e4271816e 0xb2e20585c68573 0xbb413482f10f09) (w 0x10ee02186ae879f 0x1c4a222c05f0dd1 0x1b540ee43cf879e 0x29e05384e283bb)) (q (w 0x134215fc599057d 0x29e05383a9075e 0xcf21eec09307b9 0x111c27644998686) (w 0x126e39987a6888f 0x16da24ec12b1001 0x127e002871b05da 0xf4c1b186cf03c5)))) (q (q (q (w 0xf416241e38e3a 0x138e35e8008899f 0x163a2c1c1e90f99 0xd241ab458f833e) (w 0x171e39887ba86af 0x12aa2e7c14d0ddd 0x7c425145e187de 0x20641d284ea83e3)) (q (w 0x10942ba80008be3 0x44c08684528c03 0xb7e16f86ac88a7 0x18d6253865109c1) (w 0xce426d87c70bbd 0x1f4a336c4090bbf 0x1f442384673828e 0x1af605285da8d5f))) (q (q (w 0x1b56261811108e1 0x204a298c2430a61 0x19b425b46e9846e 0x424236466d8816) (w 0x444234446d88fe 0x17862f084ec88d3 0x176a37dc3f50fd5 0x19b4213471b8156)) (q (w 0x99c134833c8e63 0x13041d584c68e67 0xd3415684988e73 0x1a4c25344998c56) (w 0x13641f683f509c2 0x177c24c875d0fd6 0xfb43f5462b8cda 0x14ae153852a8edf))))) (q (q (q (q (w 0x177c24c88670c55 0xd1c2fb462b8cda 0x194c1f186ac8f0b 0x133438284da8d5b) (w 0x1c0615387008f1b 0x13843b7c76f09b1 0x1e9e33685df0932 0x136434986fb094d)) (q (w 0x1e9c33685df0932 0x1e9e0c985c08df7 0x96e295825b0a85 0x45c2a1c71b08e1) (w 0x1a4c25383410f9b 0x1ba23e9c3410dd2 0x1bec2ab87d3020e 0xf6237dc62b0682))) (q (q (w 0xcf417982fd1016 0x12543e9c18f0a56 0x1f5a3ecc7ef0faf 0x19b43ec84991036) (w 0xf04195800e8faf 0xab415381930232 0x1f5c37d400f855e 0x17c4268432b8c56)) (q (w 0x11543f545f19032 0x126427085750872 0xcae2ef832b0cda 0x130a21cc1870b2d) (w 0x202431545978452 0x41c02c432b8656 0x43423440598232 0x16d62da845488d3)))) (q (q (q (w 0x1f6a315c85909b9 0x1d743b746fb87da 0x42a6476f89c2 0x2040c684948faf) (w 0x1f44082805100ba 0x16425380ab09fa 0x1dba02cc0df0486 0x1bd42ef84990b6a)) (q (w 0x19b427b8341065a 0xbe419e82ad0e66 0x8e426145b58656 0xee41fd83d90336) (w 0x8e61c8813d09ee 0x12540f087510f15 0x129c298818503d2 0x8a408881ed0a6e))) (q (q (w 0x8e4261847109ba 0x16d419383090eba 0x1ad42ef838b0932 0xab4399866d0602) (w 0xcac17c8731067a 0x125440d87568473 0x3c02d817d031e 0x83c0f0400f8486)) (q (w 0x164238405b83fa 0x8e4007805b099a 0x12641c58391027a 0xabc2da83270bbe) (w 0xcf427b86b5055a 0x1cc418483410e66 0x3e19582f90cda 0x130a017c02f0905))))))))) (q (q (q (q (q (q (q (q (w 0xeac26d40598fda 0x19ec38b405b899a 0x26c05880cc841f 0x136c01784cc8473) (w 0xcae1fa84a6805f 0x108a1c5c1190fe1 0x6bc31343b981ce 0x11a423643fb8bea)) (q (w 0x12ec31f84bc88d3 0x16c406e446d896a 0x17439745318b8a 0x60c3bb84d28b63) (w 0x13142cd84a28307 0x14a2251c2490cbe 0x3c25b45298ae6 0x136c2a686408b37))) (q (q (w 0x1d742a484cd0b6b 0x240a687368a93 0x1cec0f38679016e 0x166c2a481af025a) (w 0xb7e16f86530cda 0x14a22a4c12f0dcd 0x6442a48843046a 0x19b41a0859b05be)) (q (w 0x194c27b86ac85bf 0x1d743f786348a93 0xb7c248c491092a 0x4c405c85c485bf) (w 0x1a5c01f88408bbf 0x177c11a85f58f46 0xd0433682df0bbf 0x177216fc5490b36)))) (q (q (q (w 0x130c27084d9047e 0x1c0419e454989b6 0xd3c33683430e66 0x1bf42cd434385be) (w 0xb7e1a182df069e 0xd0e26c8839094d 0x109a2eec66d0fa5 0x19b42cd8233105e)) (q (w 0xb7e1a082df0bba 0x12da195c32b09b1 0x1e1431f45dd8dfa 0x12ec25e844f05c6) (w 0x882329c339096a 0xddc2d6465f8c42 0x210429445ad825e 0x8d42d685298ae6))) (q (q (w 0x19842fb45ad8ca6 0x12422d6c4270b5a 0x194c39985ad0bbe 0x19b4007834105be) (w 0x52c01687048923 0xdfc1a5844d087e 0xa341cb822d0bae 0x12ec25984bd0526)) (q (w 0x57c1aa85f1096a 0x136c31f84dc845b 0xf4c11a865e8b5b 0x8b419c869d05c6) (w 0xd922efc3390786 0x1bf231fc27d025e 0xf0c19c822d0bbe 0xd0424882df001e))))) (q (q (q (q (w 0x1a74236422d8cda 0x16822efc00f068e 0xd1c23685df07a6 0x12441168731001e) (w 0xd1c236823505be 0x8b61a082df001e 0x130c25385b108e1 0x44626184710222)) (q (w 0x3c248822d0bb9 0x24014814a845b 0x18fc22682eb087e 0xd1c1a5815d0bee) (w 0xe5c14685d706fe 0x12d425d84bd0526 0xd542f883c30672 0xddc1b1402982be))) (q (q (w 0x8cc294827d025e 0x17c41dc40298052 0x12342ba85b50aea 0xa425b82330bea) (w 0x19b400782df0e66 0xcb20a5c341045a 0x182418d82f90166 0xb8c19c862082bb)) (q (w 0xa36399827d02ba 0xa3411083d30c39 0x19b400784b70466 0xd04399827d02ba) (w 0x20bc0a582df045a 0x1ccc01484b70466 0xb7c1a0800f0cda 0x3ac4094029845a)))) (q (q (q (w 0xa425b82331076 0xd04007866d045a 0x12d422784ba8053 0x152426640eb8672) (w 0x52e01482df0aea 0x57629187470845 0xd3c2f885290936 0x572110c2330aea)) (q (w 0x3ac0a5822107f6 0x15d42f88341001e 0x19b42fb82e305be 0x1902075c029069e) (w 0x10ac25083f50e56 0x12ec25e84b90c36 0x220a5c34f096a 0x1bf40a5415d829a))) (q (q (w 0xa41a782df001e 0x151a014c0eb0cda 0x1a6a075c2ad0546 0x52e19e82f305fa) (w 0x166c014866d01d6 0xbcc17c86108443 0x166c380814a845b 0x19b401484990e66)) (q (w 0x148c2ab84228297 0x12640a5848d08aa 0x52e110866d0052 0x1f2c29881f70659) (w 0xab4151839102a6 0x1264399822d067a 0x1fca146c66d0052 0xfe216fc2f305fa)))))) (q (q (q (q (q (w 0x1a5c0ca80d50a4e 0x3742e287b7002a 0x3bc24a8701061e 0xa9c3998341051a) (w 0x189c3f9833d055e 0x19b4014849905be 0x7d441f4015835e 0xbac00a82330002)) (q (w 0x52c0d786270fe6 0x166c11084990aae 0x5601483410cda 0x206c26987b90a59) (w 0x5f43d284f481bb 0x8cc26684dd0686 0x52e179869c81df 0x6be0758195867a))) (q (q (w 0x14ac0be805d02c9 0xab41518391027a 0x1d1c266814b067a 0xc0434e414b9036) (w 0x6bc0a584948443 0x543368499096e 0x16f20a5c00f0052 0x1ccc19e868905fa)) (q (w 0x128c08880dc835f 0xe3c02b8495027a 0x6bc15682a301d6 0x3c25b814b08aa) (w 0x19b40148499002a 0x204a007c7310e8e 0x8cc110819504b6 0x3ac077849481bb)))) (q (q (q (w 0x3c2cd80dd035e 0x126400a83410e62 0x1892007c66d0052 0x5439886930602) (w 0x1d6a007c00f0cda 0x560078611045a 0xa61f783f309e5 0xa425783eb0961)) (q (w 0x135c1d584ec8053 0x1cec05b800881bb 0x4c0bd40eb83ce 0x3be0d681db0012) (w 0x1252088c0130f59 0x1a641ed414b82ee 0x6be1498648832b 0x960ba802502ed))) (q (q (w 0x88607f85db0f9d 0x15aa116c0530205 0x11c079425b8246 0x108420c8252851b) (w 0xb7e2c98708855f 0x125217ec0d501fd 0x93c0f4817d0e9a 0x100a1a0c2510a6a)) (q (w 0xbb21a1c1f90ece 0x68c0f3434b85ea 0xdfe344876a86ef 0x15b21c7c1a50f61) (w 0x2e436943b9816e 0x17415d43d3868a 0xfe63ac81e08577 0xd1416243fb8e2e))))) (q (q (q (q (w 0x47422280088857 0x8dc40585850f62 0x10fe095818f04ca 0xdca222c30b080d) (w 0x4b4341444d8e42 0x7e43b3878e889f 0x3409d871488db 0x59c0b28087005a)) (q (w 0x94c12881030202 0xb61a28848801b 0x108a043c2d900f9 0x28c043413b874e) (w 0x1840904087817a 0x3cc06380828243 0x1a40044165809a 0x123637982c682cf))) (q (q (w 0x70c145449182e2 0x78409581fa8933 0x1cfc23f449b83ca 0x12be0dd821c8947) (w 0x1232279c40d0db1 0xb2415b401d803a 0x7c623581f08a53 0x11c2235c23f0985)) (q (w 0x1d7426184a703da 0x14b61d484da8a57 0x6720e5c1cb0981 0x1fc12f453188d6) (w 0x14d6118807f884a 0x1a5a1c5c2330715 0x26c07945478816 0x15b60dd86ca8a93)))) (q (q (q (w 0xc5a0e3c1c7055d 0x80c12f42af8406 0x166e09787f8862f 0xb122d8c1ef0ba5) (w 0xeb421145b58dca 0x14661d885188b8b 0x10d22e9c2010a9d 0x1eec015800b0286)) (q (w 0x2e12180ff0202 0x672015c33b0e09 0x1bdc27541438496 0x10d60d187b6833b) (w 0x68c0f081f508d5 0x7840fc884489d7 0x103428f84eb0346 0x4b409581dd0a8e))) (q (q (w 0x7f42ba41dd886a 0x10340f0819d0eba 0xfc3d1821f09de 0x1e64393419d89ca) (w 0x7e426481b109e2 0x126c24481f5037e 0x68c0ce80090676 0x210c2448435025a)) (q (w 0x1eba0cec12b03ba 0x126e0fa81b18f36 0x7540fe8601043d 0x1fc1fc800083ab) (w 0x126c004803f03aa 0x7740ce841d08d6 0xddc096812b086a 0x5ec02f819880ff))))))) (q (q (q (q (q (q (w 0x3aa0cec14d0ed2 0x67403f81d703b2 0x6760fa807f03b2 0x43407f41d583be) (w 0x8c4086c4c908d6 0x75409588430912 0x1fc052822501aa 0xe407741d58346)) (q (w 0x87c11181db02f6 0x1222077c07f03aa 0x87406a8843021a 0x444052817b03b6) (w 0x44c2fc410d80fe 0x17c269846508d6 0x1ebc004810d00d2 0x1fc088819d014a))) (q (q (w 0x8d442f410d8992 0x4277810d044e 0x3bc212840b0aea 0x147c21140ef89e2) (w 0x84c0a7819d0f66 0x756077846b0eba 0x4b4368834f0b95 0x75e0a6814f0cf2)) (q (w 0x75c423823103a9 0x756077807f033a 0x14c20eec19d0151 0x4ac28f80090362) (w 0x5340ea81dd025a 0x1fc0ce81d7108e 0x1fa077c0ef029e 0x114c2fc41b18f96)))) (q (q (q (w 0x87411a84d308ca 0x29401c806900be 0x1fc0ed81b1029a 0x75623584c903ba) (w 0x7560ea85670361 0x5f43d086e30911 0x6c40a6822703aa 0x43423584c90eba)) (q (w 0x1c22086c1b1029a 0x134c37684f90616 0x41c23280fd00aa 0x5bc0c680d50082) (w 0x8c43be821d0d66 0x4b408687890bce 0x6c40a681dd03b6 0x1fc052819d01de))) (q (q (w 0x7d4145860080ff 0x3f619d848681df 0x1faa086c0df0979 0x7d429a419d87e6) (w 0x7561f884de8363 0x1faa0ebc0530871 0x5441c941dd875a 0x4543a942138532)) (q (w 0x89612481028447 0x117a1bbc56309b1 0xa843b64393845a 0x10d611e84c287f3) (w 0x100a21cc2490dbd 0x149a232c6bb0696 0xd4a243c10700f6 0x126e38e85ab0532))))) (q (q (q (q (w 0xdd40a9828f0011 0x6c421285790462 0x68c0f0863902a7 0xfb4284437583ea) (w 0x2941ba885a89a7 0x17ac24144e5820e 0x13841d186fa89d7 0x70c12a828b09b2)) (q (w 0x21ac132826109ba 0x7d41ba84b702be 0xe8c2ac87ea89df 0x136426e878b03aa) (w 0x1c5c40581b9034e 0x7d427784e503c2 0x12e2272c375096e 0x20543f044ef8bb6))) (q (q (w 0x1426130810709f3 0x14d622f84f50f85 0x120c27c81070b45 0x12dc26d87c70c92) (w 0x13e62728375092a 0xbe2c0802f096d 0xf3227cc34509f1 0xed43be43cd884a)) (q (w 0x10041a8884d071a 0x7d421283cd0f1e 0x7d42848494871b 0xf362728375096e) (w 0xf341138237091d 0xdd42728587071a 0x1b34309438d89f2 0x10942c3838d034e)))) (q (q (q (w 0xe3627c81f509ca 0xf3608387a70d5d 0x1a4a14dc1f90535 0x7e40d383e5032a) (w 0x4161238104832b 0x210c240833b0305 0x8c4077821d07be 0x4b40d886750f3a)) (q (w 0x11ac01382490926 0x60e185828681df 0x4b40b7818d05be 0x97c24a81b18002) (w 0x15e411884250816 0x11ac0ec8027083a 0x13e6272842685bf 0x76c077824905bd))) (q (q (w 0x8c423540ef8032 0x20fc03c843a85bf 0x124c14781970012 0xb7c130825f02d6) (w 0x640ed81d901de 0x3be23580270492 0x3bc23581f503bd 0x3be3a381630346)) (q (w 0x58e00081fd07f5 0x3bc01384f9084a 0x125420e846b0e8e 0x41c12c40278492) (w 0x1e240e186b3004e 0x58c052800103fa 0x1acc08384fc81df 0x40528027101e)))))) (q (q (q (q (q (w 0x3be0b184b501de 0x1e2212cc34f0329 0x7f412f880f0386 0x4c0b3428f8002) (w 0x1d7c04783430306 0x23e0c680010362 0x69c3af83e50f11 0x58c077828f011e)) (q (w 0xb12047c00103fa 0xa1a077c2c70542 0x7f431d840106ba 0x58e000884b0002) (w 0x10041ae831f0a21 0x8820c1c1fd0c76 0x60a0d8c1070232 0x6c400086b30386))) (q (q (w 0x64052813502c6 0x13d41d3856a82c7 0x144091818389ba 0x1cc35941b1892a) (w 0x424081428f8cfe 0x2405784710906 0x14400c80a5046e 0x58c0d8828f00c2)) (q (w 0x203c35941638002 0x46427584b68363 0x405281b1020e 0xa860838392851f) (w 0x12540b1828f014a 0x58e00081630362 0x1dc2147c1b50d65 0x12dc24181e10336)))) (q (q (q (w 0x58c0f0828f0232 0xe9c29a800103fa 0x58c0f2812309ba 0x133424a800103fa) (w 0x23e40e8027011e 0x19fc35981930541 0x2940138163901e 0xa3e04781fd03ca)) (q (w 0xa860fa880f04c1 0x58a147c28f0aad 0x40fe81e5014a 0x58e0478027051e) (w 0x1e4c3c783b70e49 0xa3e0fe81db0372 0xfa42cc830b00d9 0x184c00c87630f1e))) (q (q (w 0x7f40c9828f03c2 0x70c3c7861280db 0x7f4036867f036a 0x62ab800080db) (w 0x23c24a816300da 0x4fc07f406d899a 0x58e0fe8000827f 0xa2408e80670589)) (q (w 0x78431d80c10616 0x153c40581c3046e 0x40c7816304ca 0x1b6047806d099a) (w 0x7d411b88530b45 0x1b63f0806c811f 0x65c03980790aa5 0x8c433f879f10aa))))) (q (q (q (q (w 0x1b41ba8001099a 0x5ac17e821c80e7 0x2940ef82310efa 0x41c03987a90346) (w 0xdd400081fd10aa 0xdca039c06d004e 0x68c3af407986ba 0x1b41ba85ec82c7)) (q (w 0x184c1a98810832f 0x54c11886750a9e 0x68c3d581e1032e 0x1cc03681fd02c6) (w 0x1b603683750002 0x9dc17580b70635 0x2de116845a80e7 0x114c23f810b08b5))) (q (q (w 0x54e20686ea8217 0x1f5a0cbc40d0e85 0xecc15d41f58832 0x91612285188513) (w 0x20ea147c2430d41 0x92438542bb8816 0xbf612380fe85bf 0xd021c9c2490459)) (q (w 0x4540b243418866 0x78e0f185ee82cb 0x83a043c115010d 0x8fc006420f8486) (w 0x8f611e8826801b 0x94211fc43f0a9d 0x134a125c24b0eba 0xf941e84251885e)))) (q (q (q (w 0x78e13b81e287a3 0xbea1fdc1fd1099 0x14424642fb86d6 0x10ce1e58312885f) (w 0x8ac24781a70665 0x160424184b701b6 0xe341ba84e5011e 0x2199c5570002)) (q (w 0xa3a000c333084a 0x3543fa433380ba 0x1e221fc3370662 0xe1c3784079850a) (w 0x19fa088c11106ca 0x1c8a142c0010462 0x184a1b2c45f09ea 0xe1e00081fd0eb2))) (q (q (w 0x12dc3b8808f0905 0x43af81630336 0x1acc11b8482811f 0x40c00081070212) (w 0x2bc238824900ba 0x240d281e1014a 0x12541c3808f0262 0x2be00081fd00da)) (q (w 0x1c443c3801b0221 0x1ecc38b8163084e 0x6e00081fd025a 0x7f40dc85c30685) (w 0x1d7c05784e50036 0x1ec400441098002 0x139400d81fd0eb2 0x2bc084812b0002)))))))) (q (q (q (q (q (q (q (w 0x29422687928037 0x18a2057c0010206 0x2ba084c2b50f8e 0x117c25b80550486) (w 0x115c38f40af80da 0x405784e51096 0x60a057c01b0006 0x1b415a849508ba)) (q (w 0x7f405780a90246 0x18ac3bb41118002 0x1fc33a87a10b02 0xdd400d8111029a) (w 0x7f4057828b07be 0x634142407f8002 0x19fa057c07f1062 0x40fe818d0932))) (q (q (w 0x464275411180fe 0x7f40f281b1014a 0x44409a84b70002 0x6c001807f015e) (w 0x41c24c86b28037 0x6e00081fd0036 0x12dc22f863d08e1 0x63435983430182)) (q (w 0x294047874d04aa 0x40fe816303ca 0x48c1b2407f8036 0x90c26e806d0766) (w 0x1fc0968495096e 0x1fa4036408f8036 0x1fc09684950246 0x41c19940af8036)))) (q (q (q (w 0x1b4057817d04ca 0x23c3548483096e 0x4b424a800103fa 0x1f9a047c01b00fe) (w 0xecc047828502fa 0x1fc091812d092a 0x1cd200dc06d0036 0x57c35387e902fa)) (q (w 0xe3433a87ab00da 0x7f400d80a90246 0x1e5c00d407f8002 0x1252047c00103fa) (w 0xfea03fc08f00fe 0x19fc00d81fd05f6 0x1b2047c15f0002 0x1fc25b8107102a))) (q (q (w 0x117c1218722815f 0x1b41d9807f096e 0x6c0c9817d0246 0x2bc150407f811e) (w 0x544004407f80fe 0x203c095838f047e 0x40fe801b0a9e 0xd62047c07f092a)) (q (w 0x2be26f81d506ee 0x48c1b3863b07a2 0x153c407856d0386 0x136403682b510ce) (w 0x63c3a6808f069e 0x7f403f84950036 0x2bc26c40018002 0x1334084845e8037))))) (q (q (q (q (w 0xdf4238406d89b6 0x11ac000874680ff 0x15441b6839e811f 0x2be280800902a2) (w 0xbac18682e70c7e 0x136421283d5069a 0x3061d98495075e 0x2ba084c3af09b1)) (q (w 0xf9c30a82eb061a 0x4241a6863f084a 0x16c1d984950182 0x2be1a284cd068a) (w 0x30608380f508d1 0x3a4072803301f5 0x39606f84b48067 0xbf2084c03901d1))) (q (q (w 0x1c03741118156 0x188c238406f800a 0x58e40e82da8233 0x1620c1c0ab0861) (w 0x7b20d2c10701ee 0x130423781b18452 0x7563ae84a5096a 0x12ca0f2c5030471)) (q (w 0x7b6260845b0f6a 0x18d20fec0af0845 0x8e605785570e8e 0x7f6000846b03f9) (w 0x14f40df830f07b1 0x8fe0d384250f66 0x12dc0f081bb0b41 0xf64290834d061e)))) (q (q (q (w 0x12542c387e307ae 0x7f41f684d9047e 0x40d381f70daa 0xd1421285570472) (w 0x1a7c2d641f789c2 0x108c1fa84d9069a 0x2024349875d094e 0xf5c1ec83470602)) (q (w 0xd1426680af084a 0x2be0fb83e5011e 0x6c63ae81b10985 0x2ac0d882cd04c1) (w 0x12dc253853f08e2 0x6ac0d381b3036a 0x2be0fb83e5015e 0x14fa0d5c18d0b81))) (q (q (w 0x8bc23e41f7840a 0xcc07a41fd8452 0x18c207ac1bb0067 0x1bd40c042398816) (w 0x1312124c6af047f 0x1a4212ac4c90746 0x13dc36342858652 0xf942fd428b85f2)) (q (w 0x166426782d28543 0xa2c345427384e6 0x5241df428b86d6 0x3440de80cc8293) (w 0x36406f847c819b 0x3660f4813e81a3 0x4fe028805d0295 0x14e4162803d09c5)))))) (q (q (q (q (q (w 0x80c3a042cd8a1a 0xb6e057842685a7 0xbae3aa82a90bb1 0xbe61a6840907b9) (w 0xbf621081130fed 0x2bc17383210629 0xc3622084b68603 0x1bb2187c0af0c09)) (q (w 0x436a43298532 0x8be11784848667 0x127a13dc36b04f5 0xd143e5866f03c6) (w 0x4c613d81310006 0x1a2435c82590d75 0xf4c05c82790b6e 0x78e0988005068a))) (q (q (w 0x78c167868907a5 0x7841b985e883c7 0xad4013865a83c3 0x40f185a70eba) (w 0xf4c05c832303c2 0x4c60af81e30262 0x1940f0c0b90db9 0x1dc16241318262)) (q (w 0x2e413c8287003e 0x4ac0bc834507a6 0x125205cc1e300d6 0x426180b90262) (w 0xccc19383d28173 0xc24e40b98172 0x4c61a286748257 0x78e14c843b0721)))) (q (q (q (w 0x96600180690b9d 0x940ad80030f91 0x10ec022427b831e 0x1842f982970092) (w 0x13cc0da8152808b 0x624044800a8093 0x90c29b820d01fe 0x1adc344400b8452)) (q (w 0xa0421986648113 0x199c057864704da 0x1a241f1861f04da 0x131a0a9c36b05d6) (w 0x75402e81c70ce6 0x8240e2841f0daa 0x5f41a682af092a 0x1a7c1b58089064e))) (q (q (w 0x1a041f984df02a6 0xf6a044c1c506d6 0x2a0c4c35f0606 0x136c22f84c301be) (w 0x1e3c0d98189069a 0x6440c786af07ca 0x54c34f83270112 0x2e1f984df06d6)) (q (w 0x1a8c38e83b70b69 0x4f4108408984ee 0x2e005854a8313 0x1b720dac1c90859) (w 0x4cc35881c78032 0x1af434241c98e3a 0x3bc13641d58ff6 0x826204880481df))))) (q (q (q (q (w 0xe641de849702a9 0x5561678209052a 0x2e1fa800b09b1 0x137a104c3f509b1) (w 0x9dc077421185b6 0x2bc31782e701df 0xa1e11885d28487 0x210a16dc23104c5)) (q (w 0x4040288179025e 0x23c316877f01aa 0xf8428543339016 0x155c25384e109be) (w 0x1c7413b8490868f 0xccc205834686b3 0x474119854f03d2 0xa1c39a83670002))) (q (q (w 0x80c2a7411d820e 0x44208ec11d0462 0x425384710aca 0x47408d838b020e) (w 0x23c21141118b82 0x47605583928237 0xa1e41688170c25 0x1cd2088c18f0221)) (q (w 0x4c28b433382d6 0x5ac1fc43478032 0xd961cc82eb0c66 0x1eea147c051051d) (w 0x10c246436d8452 0xdac39a4375858e 0x1a140b7871c86fb 0xe1e00084c282df)))) (q (q (q (w 0xfda1c5c1a70f65 0x63c39a438d8852 0x9a613482728723 0xf1a139c2770599) (w 0x67c04e8589065e 0x137a166c3ef07c2 0x51c25b432f8c0a 0x6840a0414789b6)) (q (w 0x7440e78125024e 0x1d72092c41d0832 0x49e0a3855705a6 0x4940cd874b09bd) (w 0x50620584de824b 0x137a0d0c41d0459 0x41c0d0422d8bda 0xf2c34e41a1824e))) (q (q (w 0x43c787c106a6 0x117a169c75d0aae 0x1d74118825f0326 0x6860a381a1103a) (w 0x7a412b8125039d 0x136c20e84190342 0x49c09e81470eba 0x49e00084a6824b)) (q (w 0xd5c26f41a18eba 0xd3c26c826f0dfa 0xc9c16983670632 0x11c410380570a66) (w 0x2943ae841b0aae 0x20740d081250156 0x4960a3815f09b6 0xd4a0a3c2310eb9))))))) (q (q (q (q (q (q (w 0x41b587c1055e 0x1d7418b8556839f 0xb4c0be824485a7 0x1d72122c1a1024a) (w 0x1a3c24141cf839e 0x89c1188237096e 0x73c26c82450eba 0x2074092815f0aae)) (q (w 0x43e087811c824b 0x12da08ec2030eb9 0x1f5426c41cf8b1a 0x11c408781a0848b) (w 0x97c0c9845f0a66 0x43e3ae811d0386 0x106c087836b0489 0x64c22f817d0342))) (q (q (w 0x1d7408e81c304be 0xf3439684cc821f 0x9163ae841d068a 0x10641228675039d) (w 0x1e3c26c8129083a 0x43c08e853f0342 0xc3c26f4245824a 0x496092824505a7)) (q (w 0x68429f80ab08e1 0x2074092810f023a 0xa3c0bb410f8aae 0x63c0008024824b) (w 0x963ae810f092a 0xbac142852f08e1 0x155c083802506d6 0x12540c7817700a2)))) (q (q (q (w 0x6843ae841d021e 0x9408e8264804b 0x12543ae818f0aae 0x9ea012c81d021e) (w 0x18140c781530816 0x4057881d084e 0x155c3ae810f092a 0x51c10584b6848b)) (q (w 0x4740d0825f044e 0x9409e85570eba 0x2072012c24509be 0x43c24a8025031e) (w 0x10437640258eba 0x1afc1a282770012 0x1ac0a78374821f 0x1fe208ec34504f2))) (q (q (w 0x476035811d038e 0x20ca0a3c0250845 0x19d4276411d823a 0x17b426f80250dee) (w 0x13a41a282b5004e 0x43a0d0c005021e 0x65c276410f8b36 0x17b426f83510dee)) (q (w 0x13a415a80270082 0x4740044197804a 0x181a087c10f032e 0x164208ec2b5004e) (w 0x132c11382b5004e 0x65e08e80250462 0xea4276840d0aed 0x9c211855d09d2))))) (q (q (q (q (w 0x71e0128197056a 0x240d081ad0439 0x65c0e3806900d6 0x47438c817a835b) (w 0x6b425882b5004e 0x4760cb821d0336 0x76035801d0ff1 0x35415a802701fd)) (q (w 0x9c211411d823a 0x10342234197856a 0x6b601282b5004e 0x12320cbc025032d) (w 0x71e206842504ee 0x5bc2b785990b5d 0x47405280ab08f2 0x119c1d0811309e2))) (q (q (w 0x12c40e38067032e 0x8c410a84cb0f66 0xd4c2768425000e 0x13a40d08643081a) (w 0x1c4404b4113835a 0x6b42748113043a 0x25e0d08007000a 0x68404b81a9095d)) (q (w 0x43a04bc1a10ce2 0x19c404b810f868a 0x7600e80088227 0xad401386f709d1) (w 0xedc3b0411d804a 0x47413b835f058a 0xd4c00e80690ffe 0x102c20684df09da)))) (q (q (q (w 0x7604b8113084a 0x25e165855d09cd 0x25c014840b0ce1 0x22089c01d00d2) (w 0x148c014859b0c86 0x2208ec113003a 0x139c035812d04e2 0x44c08e82cb012e)) (q (w 0x684087401d803a 0x9408d401d803a 0x43e0128640812f 0x27c078804f0df1) (w 0x42a027c0e1046a 0x13e083804f05b6 0x195a085c1610969 0x67c2e64113811e))) (q (q (w 0x44e01281128237 0x67208ec05f0bf9 0x154426f416f804a 0x67601287ea832f) (w 0x686204834d0541 0x137a0d6c0250ca1 0xf9426f41a7834e 0x82e1ed84de838f)) (q (w 0x137a10ac40909bd 0xf0c1a94245869a 0x94e012825284e3 0xbb2126c0250499) (w 0xb9c26f42798786 0xa161e484de84f7 0x105a147c0250821 0x9420942a1804a)))))) (q (q (q (q (q (w 0xb9e1e1840e8597 0xd42127c025049d 0xf0c33142eb8786 0xc3e1f184de85db) (w 0x137a18bc0250b91 0xf0c13a434d8cd2 0xd4601286e084eb 0x137a1a9c3c30b25)) (q (w 0x941bc43578bee 0xe4e30d84de86f3 0x139a1cfc6db09bd 0xf0c36143bf8786) (w 0xf261e184d4878f 0x123a1e5c3c31079 0xf0c1e743cd8786 0x83e012820e879f))) (q (q (w 0x137a014c3c30051 0x94006400f801e 0x8f6012823c801b 0x137a1e8c3c30eb5) (w 0xabc26f43d59012 0xa6e14d84de855f 0x1aea1ebc3c308c9 0xf0c00d43d98786)) (q (w 0xf6e1e1849a8037 0x137a1a5c3c30695 0x1cc26f4195832a 0x8e611c84de80e7) (w 0x52215dc2bb09bd 0x940ee4149804a 0x2be05784de83bb 0x4ea17cc2f909bd)))) (q (q (q (w 0x90c26f413b804a 0xc0618084de8487 0x137a012c0250b89 0x55426f415382a6) (w 0xe2e1c584de82ab 0x137a0bfc17f09bd 0xfc40a341a18342 0xbee0c782fa8787)) (q (w 0x1eea1eec3f3028d 0x36c19d822b06f2 0x12d41d584ba81b7 0xf7e08784a486f3) (w 0x51a01ac03f0069 0xf261e480a7004e 0xf8e09e83950e89 0xc000818f0f91))) (q (q (w 0xf2405383e287cb 0x19f404b43c98706 0x23c0d643e3814e 0xe0c1e483e2835b) (w 0x1f040d684ec8793 0x10c21f1c2710956 0x29405a81bd0182 0x426881e703be)) (q (w 0x30409181688183 0x53424a87ef07c6 0xe6c04782170432 0x4f401f82e70baa) (w 0x3061c184d10792 0x3e20b4c12d01d5 0x7bc42b409f813e 0x13b41f08111098e))))) (q (q (q (q (w 0x9c41b0872906ce 0x5a425583f30736 0x3040ac815b0432 0xa3a0efc3830792) (w 0x13b41f0809f01fa 0x5ac097800906fa 0xe741cd82b103be 0x56410d82170baa)) (q (w 0xf241ca80c102b6 0x5ac1be40c18706 0xccc1b041df8e52 0xa3e1c182e683cf) (w 0x51a199c10f0969 0xa404784950fde 0x5341e482710f82 0xf8e1c1828f0736))) (q (q (w 0x7e4143830b0f25 0x1252143c36b0d92 0x10d40a3830b875a 0x1d141e543e7892a) (w 0x4143830b07ce 0xa3c0a6839b07c6 0xe0c138813d072a 0x51a143c0c10792)) (q (w 0x8640b481df0052 0xe6c1e4827102b2 0xa3e1c1828702b6 0x3741f081cb10ad) (w 0xa4060828f0756 0xd9c10c816903be 0xf24138815903ce 0xe0c143815b0736)))) (q (q (q (w 0x3741f081488183 0x30412f81e9028e 0x5a40ef80290552 0x5640f383b50432) (w 0xe741cd83c904e2 0xe0c143815b042e 0xde43a240c1811e 0x1dea0a4c4bb096a)) (q (w 0x5a609683871006 0x64402c853703d9 0xe6c0b4877f02fa 0x17540de80350292) (w 0x5040ad81570376 0xe5409e83830182 0x13040d7847e82d3 0x20a408741af898e))) (q (q (w 0x79e19d80fd0902 0x5a40d781fd0542 0x17540de80350292 0x5040ad808f0376) (w 0xe5409e83830182 0x1954056833082d3 0xd6c10582e3015b 0x63c1c881e70ed2)) (q (w 0x5240b4800107ca 0x23c1cd813d072a 0x6f401a81b3037e 0x55c0dd815b0baa) (w 0xd606081410706 0xe2c3bf81a70e9d 0xe0c1cd814102ae 0x5a61ef84aa8293)))))))))) (q (q (q (q (w 0x16a408784410981 0x69c19984ba834f 0x1d1407341a7811e 0x1ce2073c41f0bc2) (w 0x6be0be818f0882 0x89c11485d30e71 0x39405587bb08de 0xde409e812303a2)) (q (w 0x3940d7877a81cb 0x23c1cd8157021e 0xe0c060814106f2 0xe6c0d7815681cb) (w 0xe0c060814106f2 0x8a42e984c6835f 0x2ac3dd8475044e 0x1da409181d101be))) (q (q (w 0x5a41bc80e5035e 0x4f41ca80e7028e 0xe0c0ad839b02ae 0xd40a48141011e) (w 0x43c26340e58182 0x43c2e341af8396 0x3f405641bf8666 0x82c17181bf0976)) (q (w 0xd6c40581c3046e 0x4f43b48735026e 0x56c001839b02ae 0x50404782270706) (w 0x6bc2a7818f0182 0xe6c0ab816903de 0x5240a0808f0706 0x39c06080e503d2)))) (q (q (q (w 0x5241c1813d072a 0x2b606080e503d2 0x12c40a481e90069 0x13b425f810f0016) (w 0xe0c1cd80ad09ae 0xd60608141011e 0xa6c056c34f0329 0x39400584a681cb)) (q (w 0xe0c060839b006a 0x39e0608141096e 0x10540be81e9034d 0x71c1b5837d0f1e) (w 0x5041cd803501ce 0x69a07ec3830182 0x1dec0be83b50d0e 0x39c07e83e5026e))) (q (q (w 0x3940e3815b0006 0xe6c01a814102ae 0x21ba01ac3830182 0x27c02781470e0e) (w 0xac42ea82b5004e 0x86c004806700a2 0x5c407583ff042e 0xb0c0b6860d0432)) (q (w 0x10ec0ad814102b2 0xe7421282a5059e 0x9c41ac8383006a 0x10ec0ad81590282) (w 0xe0c212839d059e 0xd61c1839b006a 0x13e04580e901ed 0x33c0c700f9))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(5,132499137585207),(6,4058576456583313883150),(7,14832746610),(8,797195961876471822),(10,8486502194534202065096),(11,127008760782983),(13,8634112117639666794534),(14,9150517408498885935224),(18,64878367195183),(19,639039),(20,136351656632435),(21,58829173923866),(22,127008090218646),(23,128656686399644),(25,66497856892333821558685842),(26,16846266539),(34,8191291231262745960587),(36,129205167055002),(39,66497856892333821558620298),(43,14966702233),(44,12886179873),(45,15705161839),(51,537328847096122236276697055372),(54,1053955572166934608),(55,113259563843727),(57,8523395674982824697970),(60,131957033328807),(63,10470228001),(67,596734554919356978718689050764),(68,72846304045479037058334897),(71,63),(75,966766),(76,64383048328715367900954771),(78,66528171753532),(83,128658297176175),(84,102816686727334),(86,1121524965512241266),(87,1826930),(91,58033752292059892903313430),(92,136903090692231),(102,972865490711134344),(104,12483526683),(105,7969822190145430036616),(108,55310643913882841787924506),(109,7181131805),(110,1117021364273741935),(114,1121528814071373938),(117,824256600089084042),(119,8523395677733214814350),(122,66497783100853927093108882),(130,30238314774542),(132,102264984453263),(133,7600896270784342122528),(134,131953878499355),(136,1085496166010282159),(137,7919771727),(140,684581231912026138),(141,517949695235383322),(142,61057211016662830317445259),(144,62871780292669494613074056),(146,6494042137343000051741),(147,1581110),(149,8634008573885799587975),(152,15772278971),(153,8523413689381267292294),(157,64878769848367),(159,96768432398351),(160,16845856882),(161,64878568546366),(162,8670987650768647307402),(163,7919747134),(165,96768432914478),(169,1121528813869990002),(170,4888642615819942615468230025756786),(174,842269349062525062),(176,35738087710752),(177,1080992567254761534),(178,4462667441652123926058495919726737),(179,932341339932188806),(183,63229301055543),(191,136903694426226),(192,10470162465),(193,355814610286411801),(196,94012204007450),(197,1080969473349263407),(202,136904365760626),(203,1062978720179241074),(206,7919747131),(208,136904970133618),(210,8117432186925086769185),(213,106114617442449),(214,8121073719),(216,105557076140057),(218,4390617855957936635927),(224,72544220182542367950495883),(227,16712114290),(228,1040455772629549230),(230,517946396499173414),(231,56219404561629697777385494),(234,127007485026336),(235,508963386433069073),(238,64878367170607),(239,75264524655623515695079595),(240,113811735560327),(241,75566571647585086510588043),(242,7526992244335807979656),(245,8670969628123867521163),(248,1116998272919207993),(250,136354341593207),(251,16712106137),(253,842273747645841542),(260,15436013623),(262,32989308665882),(263,571983612963129057768741756960),(264,2048114),(265,9224430507025914781835),(266,16846250098),(272,837755296758890518),(273,65289410557456870878118033),(274,25840670916622),(278,14899699826),(279,1035913683047817277),(284,13893066866),(285,544971292731113504),(286,453131393155261185790444830734),(287,106113140916257),(288,571996609764109536384279568406),(289,8523368653386201284722),(290,129208120270962),(292,12953190433),(293,292768064666468384),(294,292768064666533936),(295,292768064666533920),(296,66528037625918),(297,292768064398032928),(298,1080990367291924544),(300,8486434621845811880075),(301,752161614132011022),(302,869295894964732061),(308,1085489569880154251),(312,15705333875),(313,1040453574210486479),(314,1040453574210429043),(316,116562393710707),(317,14295916658),(321,999920627405652118),(322,138005152686194),(324,43985767284783),(325,1121528813870358728),(326,66496823744058005491163275),(333,1121528813870047346),(343,136904768495730),(347,58829241442374),(348,62871558931738411075223692),(349,103366643630194),(351,8892330559207405863110),(357,7785513020),(358,544998780857442359),(361,1925234),(364,132505379938449),(365,106115422879904),(367,837748698682490902),(368,131955691233424),(370,4206317070399232958482),(371,138004414283891),(373,15436898419),(374,999917878760751219),(380,1058472916428152946),(381,9187564043224099520687),(382,535964092939321361),(383,9003002016999626956948),(384,117108257243250),(390,102258943918128),(391,9187564043225643262066),(395,7248240669),(404,8670969627573507973259),(405,15436529783),(407,15772401778),(416,69822218100018308717183008),(417,136903694672038),(419,1058448728514551943),(421,134704335569011),(422,1062978720179503218),(424,63229301415995),(425,136903090839667),(427,137454121795698),(434,619045284167350264563475275943),(438,35738087669786),(440,9187564044874642219212),(442,8634076139426088837262),(443,128658296430691),(447,136902889504952),(450,1130528314731618442),(451,1499200),(454,545000433883349080),(455,12349530259),(457,1126036811208384626),(463,1058472919582457970),(476,999917878827737235),(479,136354877857907),(481,63229301415998),(482,1022381994384711730),(483,9150666051479267827827),(485,1117005965272440910),(486,136349911769148),(487,69521425910033900995919987),(488,569519521424211857348624973939),(489,118761148833927),(490,136903694753906),(491,1121512318041210995),(492,119311172780147),(493,8523328098445674242163),(494,63229301080119),(511,126456051982451),(533,114363102445710),(534,35738087784480),(535,8634076139426088566799),(536,43433863675926),(539,851243555451494426),(540,43433863675930),(542,100617260572822),(543,6936696433976229380170),(545,481917598876016666),(546,1121523863920246935),(548,9150670554527931367600),(549,1085495067505336465),(551,127005875363990),(554,131956832059503),(566,1121528813870047398),(579,7084342435913606955041),(587,4787230567801684267853193982386351),(593,7084252352374509142076),(625,1040450275071049862),(631,1035930175721963542),(635,14832836817),(637,131956831797359),(639,1523739),(641,14564294809),(642,126456320278555),(643,35737282199569),(646,118761216139399),(647,119311240405195),(649,116562259992721),(650,954876934080757899),(653,8855491099955487432747),(654,136904768495769),(655,131957100691567),(658,927843780974084118),(659,12886081569),(660,114906146398278),(661,105565331324988),(662,15704383591),(664,12885868654),(668,127007553347786),(669,1040432131049119914),(670,1040432131183337622),(671,136905573728409),(672,136352328237113),(673,83566843584544),(674,1121528264248836313),(676,66496823744058005826723980),(678,16644489335),(679,1085473625686343855),(682,999913480378720398),(685,545000429789265945),(686,1040432130981970062),(687,1053928081825734717),(688,927847088032440384),(690,1277979),(692,932347939015483531),(694,16712007869),(695,122060086124691),(696,1117025214578606256),(697,9224218816400803995787),(701,132505715417264),(702,131957100232815),(703,15704899695),(704,1278045),(705,833229156942012438),(706,101167352135833),(708,517946946456313882),(709,137451504345242),(711,4464643553821163216951),(714,596758433233301061579059953696),(715,12885401659),(716,132505379938511),(718,1126029114626760843),(719,9224430507023834407051),(722,531455546046693398),(727,8892384612848361922736),(728,4464404833902378016800),(729,138003206168711),(732,121510196502728),(733,16712007896),(734,9187577558973267247304),(735,8855495625551522644155),(736,12953452704),(744,127007620407462),(745,1085473625686270105),(748,1121528813870252208),(749,3959685142),(753,1085496168627806416),(754,1085473625417654417),(759,127007687565462),(760,131957100494959),(767,616567892008640794358029500486),(769,55616491349509745386070151),(773,4362559538),(775,8191286724913869807751),(779,64878770217022),(780,6174687291),(789,16108044397),(791,127008090243279),(792,2048207),(793,1121528814205984976),(795,4464404833902377828377),(799,127008761045127),(802,8634076139976448901318),(805,7181295645),(806,927843781712404495),(807,544998783004975133),(812,792729753094414482),(814,122059884716167),(821,999917877821104281),(824,137451504222362),(826,15772401851),(827,927827290380312637),(833,12282282134),(836,16711885004),(837,136905372786904),(838,136905372664009),(842,1004405533523026074),(849,127558852821199),(850,8670969627573507727499),(853,43434669105174),(855,10201727009),(858,121510599155912),(859,1121528813870244045),(863,127007485812883),(864,9187577545775973195927),(866,126456051392551),(868,1121528813870399686),(871,131957033476281),(872,116009685147786),(874,12886147105),(875,1117019163908300858),(884,136902150979741),(886,8191286724913870004363),(887,8486322025257252274310),(890,12953297049),(895,1058449279075877039),(897,544755278406032920444406988938),(900,1121528264047395016),(902,999917877820973194),(903,1130512370671730834),(905,8486502188486216564870),(907,1040432681274695830),(909,32439284269081),(910,127008761307302),(922,132506856521904),(923,137451504345258),(926,8670987641421523443850),(928,106115422945440),(932,1130531065322496166),(934,1040432681274704047),(946,8597218681173656813710),(948,96768768655499),(952,3959832605),(953,927841582420713487),(954,66528171900990),(956,128106460790951),(960,9261323982526869790862),(961,9150666051479267631279),(966,128656685629466),(967,1121530463808970936),(968,101167352037523),(969,136904768413846),(970,1085496168627699853),(976,842273747042017419),(984,101167352135827),(985,1040432681274720431),(989,32989308600346),(990,128658296397871),(991,481917598943272974),(994,486447588594638895),(998,7121168378307516227616),(1006,10268893322),(1007,136901614035083),(1008,1826894),(1009,13824811023),(1010,12482510862),(1015,128656685785135),(1019,279249017567920145),(1020,932341341542989959),(1021,9597050912),(1022,1126003273486254227),(1023,932341891634380939),(1027,94012271190042),(1029,132504104624303),(1030,508942495980576800),(1039,131955220668463),(1042,102816619372694),(1045,7600923351755667136544),(1050,66498483964537087903039633),(1051,6789122481387425939592),(1057,102814874558598),(1064,1035913683047768114),(1069,12482510870),(1072,66528171483165),(1075,15436726383),(1076,132504104591520),(1077,132504104468526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x51a045c1070b81 0x924293409f8f7a 0x39e12383dc8183 0x12f207bc247028d) (w 0x23c0b140fd874a 0x52609d84dc821f 0x16220abc0a50479 0x504108415981be)) (q (w 0x58e119826282b7 0x149c0b4c0610011 0x16f436083da82db 0x9a428a82be834f) (w 0x144c16041af868a 0xd1416341bf80c2 0xc141e9809102d2 0xf4c04881668397))) (q (q (w 0x149c1124167860a 0x40528167092a 0xd1416380510396 0xb7c1e1822c82cf) (w 0xad401384610762 0x9c05b83450a0e 0x2da0e5c001056a 0x429382b5004e)) (q (w 0x174412140b7814a 0x18dc23341d187b6 0x8b410e822707ae 0x141c0ec845105be) (w 0x10405b81d103b6 0x9c0e584e30086 0xb140008527056a 0xc141e980b502ce)))) (q (q (q (w 0x2de1a280a50122 0xcdc068811f087d 0x89c10e800105c6 0xfc40ca86d681a3) (w 0x149c2ed85310972 0x1e841e641958002 0x654116834b080a 0xb143b2803701a2)) (q (w 0x5ec0ed81d9069e 0xa6402180410aba 0x24418283d30012 0xa4405a80b7092a) (w 0x346052834502ce 0x3440cac52d09b1 0x2414c80430aba 0xf4c0b380b7092a))) (q (q (w 0x2205bc091060a 0xf4c04880b7007a 0x4ea05bc167060a 0xf4c00440d187e2) (w 0x12e209dc091060a 0x522068c4bd01a2 0x9ec17a85bd077e 0xb5c16a81d1092a)) (q (w 0x9c162817b0a26 0x7641828345056a 0x10c09d80b700c2 0x13ba09dc1670276) (w 0x13ec0a383f10152 0xad4013817b03a2 0x52613d8305014a 0x137426c83690035))))) (q (q (q (q (w 0x147c1b9840509c2 0x69c1e3401b8246 0xbd418281490036 0xb5436a827b04e2) (w 0x4162851305ae 0x18409d80b5068a 0x59c0218299016e 0x24418283d30012)) (q (w 0xdc02080f28037 0x4ee08a828c816f 0x1e0200dc3110035 0x8820a4c427031e) (w 0x3a40a4811f0e06 0xc35780a5068e 0x3a604880bb0026 0x19d435780a505bd))) (q (q (w 0xb1c17080e9092a 0x9c05d80130a1a 0x9ac048801b056a 0xb4c17682f305ee) (w 0x3a61a283050622 0x2208fc11701e5 0x4c416f84950652 0xc408f4131868a)) (q (w 0x2414c82c70072 0x2cc09885270302 0xbdc04880a501d2 0xc4416982ed05e6) (w 0x73a018c345060a 0x1c7424a84d90252 0x10341c283890ff2 0x109c1f982b5004e)))) (q (q (q (w 0x1f7405d8013058e 0x1b4400d84a70122 0xc1418882ed04d6 0xe605282d3068a) (w 0x3a625b822702b1 0xd1401886a50071 0xdd43ff40318622 0xd14099808900d2)) (q (w 0xdd4377403984e2 0x1c3401c813900d2 0x4cc09c4039868a 0xf1c3ef853e823f) (w 0x4a600c811f04b2 0x88402c818d0ffd 0x10409d811f0252 0xb8403082c70086))) (q (q (w 0x6405d86450072 0x29415a80270e1a 0x9c4048834b0036 0xbcc17b826b0062) (w 0xd14182831105da 0x41c05b80588033 0x1a41ba817a8073 0x10404f84948083)) (q (w 0xd1418882b5004e 0x9c400c871d07fe 0x183a00cc01b0062 0x6414e8009068a) (w 0xc44176826b0122 0x660188345060a 0xae42dc40418472 0x1840df8047022a)))))) (q (q (q (q (q (w 0x10442d40438a26 0x942314041814a 0x136c3df84b6813f 0x27c029c053030e) (w 0x28405b411589ba 0x45424a40b78dda 0x9c2898181016e 0x6bc0188345056a)) (q (w 0x2ec188801904f6 0x10408380910006 0x75c04f41158036 0x2dc24a84d909ba) (w 0xad401381070302 0xdc15c826c813f 0xde03081bf052e 0xd1408a8273013e))) (q (q (w 0x9ec0d78031060a 0xc05d83110032 0x10425381070122 0xa5c19f40618036) (w 0xcf2021c1bf0086 0x186422c409f852e 0x1bb424a84dd00a6 0x18419c8043013e)) (q (w 0x6bc018834505c6 0x2ec188801904f6 0x10e048801b0006 0x60411980e30575) (w 0x144c01b40538a4e 0x100c1428426806f 0x10c1f784e1040e 0x129c01b852700a6)))) (q (q (q (w 0xc05d8041020e 0xc141a2801b0122 0x6e00c827b0622 0xde00480b30d5d) (w 0xad4013842f0205 0xd1404880a5006e 0x9e00d80310622 0x9c28983110855)) (q (w 0x2200cc01904f6 0x6c04880190026 0x6618b84828027 0x9ac00dc279001d) (w 0xc6005819c804f 0x12dc06d86e90905 0xfcc05784270282 0x129c12384db028e))) (q (q (w 0x136c26e83a10002 0x10607b84a6806f 0x153426d84dd0742 0xde43480370002) (w 0x120c06b88070249 0x41c11884b7046e 0x153c113818f006e 0x129c2e985428087)) (q (w 0xdc12b8001020e 0x10e08884b70086 0x13741d080010081 0x56a020c04309b6) (w 0x4253804107e6 0x18ac3e680188083 0x12dc0838001094e 0x6601b80430082))))) (q (q (q (q (w 0x14e41de82a50a05 0x4c016403784e6 0xb634480138c5e 0x8d437f40418d6e) (w 0x14e10182fa8087 0x14e2030c345092d 0x16fa048c01309ee 0x27e122834d0552)) (q (w 0x9c205bc2350ff9 0x26206dc141081a 0xbcc141409985d2 0x36412740f7867a) (w 0xc9c1e340d9811e 0x23c08041118026 0x45628f80968203 0x109a08fc08f0b61))) (q (q (w 0x23c07f412585ce 0x4a6047825281ff 0x932098c08f0495 0x23c0814133811e) (w 0x4e604781d28207 0x16520a0c08f0ee9 0x23c1204147811e 0x56604786168293)) (q (w 0xd020b3c08f04a1 0x23c0a14181811e 0x61e04787f68287 0xf0a012c08f0049) (w 0x23c06841a7811e 0x23e047811881a3 0x1ca08cc0db0e6d 0xd140444073868a)))) (q (q (q (w 0x6be1d580968113 0x6fe00983d90bdd 0x12520e5c7bd012d 0x7e422241cf85fa) (w 0x1de439a41d18f26 0xecc04b41d38ed2 0x766096846c83af 0xb3c1cc81e302a9)) (q (w 0x76e06a810082ab 0x4a20f1c0510201 0xebc04b412982fa 0x7b60cd860a83cf) (w 0xd5a0fec7ef012d 0x6cc0754203848a 0x14ec096874d02a2 0x82e212859e840f))) (q (q (w 0xd8c1af836504e1 0x109434583070d12 0x137424a836b015e 0x133443383a50766) (w 0x6240a24211868a 0xf8420f83c50416 0x67c06f821109c2 0x2bc2c08043096e)) (q (w 0x12544338207094e 0xd1402d84cd0766 0x8a437a84c2828b 0x67c430820d0906) (w 0x37c0cf855b08e2 0x82e10384a7015e 0x8c4241864f0985 0x82c25b86ff0086))))))) (q (q (q (q (q (q (w 0x138420f80af028a 0xecc24a88670422 0x10e1a284cd00b6 0x1f940a781db0ce1) (w 0x10c0c8845f00aa 0xe941d984dd092a 0xd14212805b099a 0x1561d9810a8087)) (q (w 0x25a085c19f0ab5 0xc241a141458086 0x7fc0edc12d0e2e 0x7e40ed420b80ae) (w 0xfac26c84e103b7 0x5bc253814507e2 0x5160578043096e 0x37c0a284390929))) (q (q (w 0x15920a2c7e1096e 0x51408080d50d2a 0x85e0a084e08423 0x4b414983770701) (w 0x4f40a7817909b6 0x14402e813f092a 0x1f8402180af0422 0x39c253413f828a)) (q (w 0x10c057813f028b 0x129c0068386827f 0x15c3f184710306 0x1f840218345092a) (w 0x136209fc13f02fa 0x76c26c4183834e 0x10c057809707e2 0x10c0578217027e)))) (q (q (q (w 0x10e02180af028a 0x35406f858b096d 0x1f8c11b810504c2 0x12da082c18d092a) (w 0x4140b182650b06 0x1abc00084a70156 0x109436a807f08e2 0x3a41314105820e)) (q (w 0x46a074c10705b6 0x10c07484c301be 0x16c0a2411b815e 0x2bc08280570dfe) (w 0x16408d84b7046a 0x2bc02181c501d2 0x81c43340e9868a 0x10c082805700b6))) (q (q (w 0x129c04b8345015e 0x82c27040e981d2 0xfcc1f584d9094e 0x2bc021810507e2) (w 0x7b421e411b868a 0x2d42618825096e 0x2bc02181050002 0x5bc253413f868a)) (q (w 0x7a09fc0af027e 0x33439b830702d6 0x41c03180210196 0x10942b987dd0142) (w 0xe9409f84b7046a 0x164266819109ba 0x3a402b80c1031a 0x2bc02181050236))))) (q (q (q (q (w 0x2dc004401f868a 0x8d42b9801f1086 0x13741d2813f096e 0x3040c6819100b2) (w 0x41402b811b01d2 0xd140578425099a 0x84066401f8086 0x27427040438166)) (q (w 0x18e2c484a680af 0x2be08381ab0d5d 0x1512012c02509b5 0x2de1ea82af0342) (w 0x1ba40fa82d30049 0x64c26e83a701ce 0x129c083801f0116 0x1fc05784950002))) (q (q (w 0x7c21340258d5e 0x2be059860280ff 0x4e2065c6f50049 0x110c26d40cd8246) (w 0x8042f240e98906 0x7d40ce4105804a 0x8ac2c480e9016e 0x7c24184b701ae)) (q (w 0x13741d38001094e 0x63424a80cb020a 0x41c10087410116 0x96012823f004a) (w 0x1b52045c209012d 0x10c29340b7804a 0x10e0128107016e 0x28405781bb01f5)))) (q (q (q (w 0x164281804d020e 0x9c01280430a4e 0x194002801f0cba 0x134083802100fa) (w 0x9429380590a06 0x9e01286d50086 0x9406080210da9 0x1b5408388368043)) (q (w 0x2cc01081bb00b2 0x10fa010c0250daa 0x9e404f84db0526 0x136413e831b05c6) (w 0x1384059800502ce 0xb6426e850f064e 0xc8428984cd003e 0xaac08380210a4e))) (q (q (w 0x10c02c80270a06 0x8402780250daa 0x10c27b85030556 0xc01386d500b2) (w 0x4ea001c025020e 0x8a416640058142 0xaac2a482788043 0x22013c26b054e)) (q (w 0x3dc1dc80a30276 0x41c00f802704da 0x2d429380590006 0x1252021c0250daa) (w 0x42401f855d0512 0xb4c02180950012 0x133416482b709b6 0xa04001827f04de)))))) (q (q (q (q (q (w 0xadc26d40438606 0x9bc29484cc809f 0x27e08984dc80cb 0x19426d82d307d6) (w 0xc8419382d909c2 0x7c05a8043062a 0x9426685270daa 0x136c16682d28087)) (q (w 0xb2419384e1056e 0x9413784cd0daa 0xb4c171858e80cb 0x2be1f7801f062a) (w 0x84059c2150405 0x129c25b80af0622 0x16ec1b5809e8043 0x133418880b307e6))) (q (q (w 0x8a4032802109c2 0x9fc25b8043094e 0x9e204fc2810006 0x9ac013c027012a) (w 0xc54169868b05ba 0x7c01084e1013e 0x9fc02c86d5020e 0x8a403282810006)) (q (w 0x9425b8043094e 0x9bc26682c9009e 0x10e1d284dc8043 0x1382027c01f0635) (w 0x9436a8327035a 0x1f14227849480cb 0xb4c26d8293072e 0x59c26c8065094e)))) (q (q (q (w 0x1b5419384e109ba 0x41c0278027004a 0xc8429382d900b2 0x9e01286d50a06) (w 0x424099817d090d 0xcc07981ef044e 0x2d405880bf094e 0x1640838027018a)) (q (w 0x138401084cd096e 0x140c15584f7064e 0xb6402180250daa 0x1b5419084cd0a4e) (w 0x10dc0194027804a 0xb64253827b05e6 0x13742ae808701be 0x54402f83190626))) (q (q (w 0xecc26c84db092a 0x7c1d283af0756 0x133425b86d5020e 0x2402380270042) (w 0x9429380590006 0x7c13d8312810f 0x2be00f866a813f 0xb64059c0e7013d)) (q (w 0x149c36a80af094e 0x1f7c06940b7804a 0x65c26d407780ee 0xcdc0b98293026e) (w 0x3cc15480d5007e 0x1ec01180bd05ba 0x1b54083805f00ee 0x149c02c8047099a))))) (q (q (q (q (w 0x1ee043809680ef 0x138435580770929 0xbb400d807b07de 0x1b5405784a7099a) (w 0xc0048087016e 0xb8c18c80a5096e 0x7c01280270626 0x129c04380b30042)) (q (w 0x1b540108027015e 0x2c418c401b804a 0x7c01080270036 0x9426180250daa) (w 0x129c05a83008037 0x25a010c3f507e2 0x136401084dd0746 0xb5c28985030026))) (q (q (w 0x9436a852705a2 0x16142a0401b8036 0x644224402183d2 0xe8c1d884dd092a) (w 0xfb400d80c1012e 0x22013c4d909c2 0x99c011812103ca 0x940838059004e)) (q (w 0x1b5400d80c10006 0x165c1654027804a 0xfb40f3407787c2 0x9c26684d909c2) (w 0x1b54193817e804f 0x814067407b804a 0x21e19380b10136 0x1141b883e903ed)))) (q (q (q (w 0x1c24043800903d6 0x164001801f06a6 0x41c36a83270a4e 0x512022c07b004a) (w 0x794043c3cf016a 0x541d782670046 0x7c03d8045099a 0x136429380590006)) (q (w 0x9408386d5064e 0xc00f8086802b 0x1c4c11183d0808b 0x114058809b0ade) (w 0xc00f84cd075e 0xc9c26c852700b2 0x20d2022c0250daa 0x15bc18a826d012a))) (q (q (w 0x1ee00f80b10136 0xc641a5826f0bfd 0x21e1f8801f062a 0x2f429f81c30065) (w 0xea41a480870186 0x240f5812109b6 0x7c022835300f6 0x136429380590006)) (q (w 0x41c00a86d5064e 0x5fc00d8027004a 0x9c01286d5064e 0x2540dd80f0802b) (w 0x41c00f8315019e 0x1372013c09b0162 0x1f41d280710322 0x41c06480970106)))))))) (q (q (q (q (q (q (q (w 0xd9c1c64045899a 0x1c61f5831d0782 0x1c2032c3a500c9 0x129c03284dd0322) (w 0xf8404884cd0e2e 0xecc0a0406589c2 0xfac0228065092a 0x3c013832709c2)) (q (w 0xab41518091099a 0x6c001826d009a 0x542b780b1000e 0xc941114027803e) (w 0xdec17782e4808b 0xacc1ca8335066e 0x136c14f83ab0526 0x214003835505f2))) (q (q (w 0x1da003c4cd01aa 0xaf2032c025072a 0x18a038c3b30fc6 0xa4403884950a7a) (w 0x9bc00380650566 0x12dc270831b099a 0x25404986bf044e 0x3cc07d832701aa)) (q (w 0x9b4013804d00f6 0x2c400d8107008a 0x26c00f80150ade 0x9402c80250a4e) (w 0x101c03c8682800f 0x129c05a80af03fe 0x12dc02b828b0b12 0x4c00782750672)))) (q (q (q (w 0x8a406f8015003e 0x9e01284c3096e 0x9e405180f5019d 0x41c00f80b5062a) (w 0x9c012800700b2 0xcc06a8436808b 0x12dc08380a101e6 0xc0038009008e)) (q (w 0x9c012852700b2 0x27a022c045094e 0x64424a405785fe 0xe541cd87c500c7) (w 0x15c13682b300e3 0xa4c0e181bb019e 0x2041cf802309b6 0xcc084803f00fa))) (q (q (w 0x6c08380f30072 0x5400984cd096e 0xc0038009008e 0x9c012852700b2) (w 0x9402c80a1008a 0x3ec08480668047 0x149c02c8107034a 0x3c2cb809c804f)) (q (w 0x9c19c86b50122 0x12dc19280150036 0x24023832709c2 0x149c02c8003000e) (w 0x272013c0250046 0x149c02c80050672 0x59400884da800b 0x1254002800f073e))))) (q (q (q (q (w 0xf401d805f0212 0x5400d805102da 0xc84192826d096e 0x1c004832709c2) (w 0x8c29380590006 0x460138227004a 0x136c159829300e1 0x11c00782d30072)) (q (w 0x94266852700b2 0x11c01c82b2801f 0x12019c52700b2 0x3c032803301da) (w 0x3bc03e8081018e 0x11c01382270022 0x12dc004826d09c2 0xc9419380590a4e))) (q (q (w 0x7c00380230642 0x6c0018025020e 0x1601286d5002a 0x1e050823501e1) (w 0x1b54002810701c6 0x1a007c02500b2 0x41c007800901c2 0x16436a80050006)) (q (w 0x6a404c4007804a 0x2c404d822304da 0x134004850301c2 0x1642938007008e) (w 0x1400180250daa 0x1611480d88007 0x1582003c0490929 0x602007c49500aa)))) (q (q (q (w 0x11ea008c4dd0452 0xe8c25440158c96 0x95404b401b895a 0x960ca80968047) (w 0x9e24a82d30fdd 0x83a019c3eb09c1 0xe611485db014a 0x157201dc161092a)) (q (w 0x4ac004806906ea 0xf613b8073003e 0x125201fc3a50285 0x1e44004404583ba) (w 0x7b40104047825a 0x12dc27081f308e2 0x8626184b7085a 0x7c289855504d9))) (q (q (w 0xc01040498602 0xe64344868a8043 0xe40e7404d8c66 0x129c22f84b709fe) (w 0x1a2a01cc09707e6 0x8402682d9063e 0xe600f81250072 0x71c20081e90619)) (q (w 0x841b585d902fa 0x134164806c809b 0x13601080390342 0x404326800b0ee5) (w 0xbc04b80f901aa 0x10040de85e30f2a 0x125414d81c70ada 0x6841b585d90322)))))) (q (q (q (q (q (w 0x2e02680210072 0x2c16c831f061d 0x2e0108039009a 0x137425383f3007d) (w 0x4425b402f899a 0xbe005802f0023 0x562008c00b0021 0x176c16984db036a)) (q (w 0x4425b84dd094e 0xe3a005c00b005e 0x1425b401183f2 0xcac04b400589fe) (w 0x1a32002c00b000a 0xc9c238400b8646 0x12dc2ed80ab07aa 0xbe04b801f03ea))) (q (q (w 0x129a01cc0190929 0x49c0738001005e 0x4c18f80ee805f 0x642bf403f803e) (w 0x1440668178809b 0x10e02184cc80ab 0xcb202bc0fd0969 0x17bc1788599006e)) (q (w 0xde00f80130af6 0x11c437a88610905 0x425384e10216 0x49202cc02f083e) (w 0x16425b405f803e 0x7c197804c80b3 0xfa026c02f00b2 0x12dc02683530ff6)))) (q (q (q (w 0x10e017804300b3 0x1494055851d08dd 0x19600083b3094a 0x16403280530929) (w 0x134017804306d6 0x136c1d084dc8087 0x7c021802f065e 0x166026804100a7)) (q (w 0x164013818f02a5 0xbc026804300a6 0xffc0ce40278006 0x147c0458126805f) (w 0x40174043804e 0x7c021832f004e 0x1bd438d8472805f 0x11da026c3a310a2))) (q (q (w 0x400d80ab0dea 0x1343b8848901fe 0x37c000801b033e 0x1152026c027005e) (w 0xbc02682150c62 0xbe0018043004e 0x153c2d983fd0ae1 0x1eec1dd8227026e)) (q (w 0x5e4213813d006a 0x4080805102ee 0x37c00f8027031e 0x1540814035805e) (w 0x1440c481768087 0xec4282404d8202 0x2ac0214053892a 0xcac0c786f508e2))))) (q (q (q (q (w 0x25a021c001094e 0x35c241804300a6 0x129c0cf80270656 0x132021c02f0002) (w 0x4253819f031e 0x972026c043005e 0x117c0f481170326 0x8ac0c381cd0906)) (q (w 0x1254362820d011e 0xbc0cf8043009a 0x10e0138001094e 0xcac26d80190089) (w 0x12200cc0270002 0x61c080845f00a2 0x3fc26680a502aa 0xd424a8439011e))) (q (q (w 0x10c27f8019042a 0xbc0138001094e 0x6625b8003003e 0xb0a013c353007d) (w 0x7c33a402f803e 0x10e00f81c0806b 0x125200fc01f06e9 0x53c24a404582a2)) (q (w 0x13603584948093 0x1252029c12f0929 0x63c24a405582ea 0x1960bd849480b3) (w 0x1252033c14d0929 0x5c424a406b825a 0x1a6034849480db 0x15f2038c5690929)))) (q (q (q (w 0x57c09a407382be 0x1e632c849480ef 0x125203dc73d0929 0x202c24a407d8aba) (w 0x20e3c184948103 0x1252030c0610929 0x18fc24a40438086 0x21e0758494810b)) (q (w 0x1252047c2130929 0x57c0e440918f66 0x26608e84948127 0x125200ec01d0929) (w 0x77c24a409b82ba 0x27e0e98494813b 0x3a050c1d90929 0x11c24a400f82be))) (q (q (w 0xf601e8494808f 0x6c25483510941 0x8600c80208037 0xef2011c0190045) (w 0xe64167829500c2 0xec40b084c480c3 0x2ae00c84c28147 0x2be25b819f0c16)) (q (w 0x2c604b83b30999 0x4a057c0af05a5 0x6c423840b3864e 0x8425b80190166) (w 0xe841048005016b 0x6426e84db02b2 0x2de00180ab015e 0x22a05ec0191055))))))) (q (q (q (q (q (q (w 0x12ca045c0af032a 0xc605b80190062 0xc400c80410009 0xc010808b016e) (w 0x16c05a808a8063 0x129c018c031015e 0x6e018801a8117 0x10c05c80110011)) (q (w 0x6e08a801b0042 0x6e00d83f109b1 0x8400d80ad05a6 0x7e4023401b8116) (w 0x11603e80450087 0x2e402280690085 0x17c010801b0116 0xb4133803e8087))) (q (q (w 0x22c169803c805b 0xdfa00dc0430036 0x1840fc800b8016 0x17c010808b0036) (w 0x8416980e4807b 0xf6045801b007a 0xf400d80a10041 0xf6068801b8116)) (q (w 0x6426283f10045 0xfe0b0801a8047 0x32011c03d0046 0x12cc25e818500a2) (w 0xb4a006c01b0032 0x3401340238046 0x8400d84bd074e 0x754011400d8046)))) (q (q (q (w 0x9141c9400d801a 0x22c011800d042a 0x6a006c0030042 0x8e05584b7101a) (w 0x8c28d810d06d9 0x3400d80ab096e 0x8e028802c801b 0x1312006c0030019)) (q (w 0x28c01f8019034e 0x10400d8019096e 0xb4c00dc021001a 0x34010808b01ca) (w 0xba006c0030036 0x64002401b852e 0x9e0558005801a 0x9c02b803b08a9))) (q (q (w 0xc006808b0156 0x2ac4338004804f 0x284253402f801a 0x2f4013c0270062) (w 0xc60068021005e 0x9c018800f0009 0xbc010800d0032 0x360d480058006)) (q (w 0x12007c2310009 0x10340024019846a 0x9e02480048043 0x12017c0e30009) (w 0x38400240318436 0xf610f80048077 0x1201fc21d0009 0x1c4002404380ce))))) (q (q (q (q (w 0x11e0ad8004808b 0x1201ac0350009 0x1ec00240498e1e 0x17e3a4800480af) (w 0x12030c1a30009 0x1e8400240678232 0x1ee054800480e3 0x1203ec6710009)) (q (w 0x26c002401d803a 0x26e0fd80048117 0x12050c0db0009 0x1340f04005800e) (w 0x136013810e800f 0x15e010859d00ad 0x28e01a832b0049 0x2401e81bb0f61))) (q (q (w 0x28c003808f0136 0x1e17580270042 0xbac00380570009 0x161df8025008e) (w 0x1e017803b0011 0x4c2002c005008d 0x114038817d045e 0x2e400880090116)) (q (w 0x25c1f88001098a 0x6a012c0350a3e 0x1a40fc800b059e 0x9405c80110012) (w 0x1605180050006 0xd400280a70305 0xc403f4005808e 0x1304015847e8017)))) (q (q (q (w 0x1440324011898e 0xa404b401b8202 0x9c41e38004804b 0xf62f880248063) (w 0xd401e80350061 0x128a01ec0470063 0x1b400f4045823e 0x9c401382770e3a)) (q (w 0x25a00fc005004e 0x47c261405181ba 0x16c0124057894e 0x1292012c01f004e) (w 0x19da00ac4ab002a 0x1f2013c55f035e 0x52202dc0250042 0xdc28180a503e2))) (q (q (w 0x16bc253800f059e 0x7413b80130112 0x15a00ec00504e2 0xa400e8051044e) (w 0x9401e803f001e 0x20401e401d80b6 0x12405285a4804b 0x129c0f78129013e)) (q (w 0x2401484e10986 0x1fc042819b001a 0x9c400e8005004a 0x11c001803d00b6) (w 0x13a005c00b003b 0x52a012c08d012a 0x7400580d503c6 0x9c400280310112)))))) (q (q (q (q (q (w 0x1d42254037806a 0x9c022403d90d6 0x941ae803d0022 0xec0a5805501aa) (w 0x1bc00a800500f2 0x52c03c84e10076 0xc4014800b003a 0x122a012c037006a)) (q (w 0x8ec27684d70056 0x6a008c0150022 0xec017800900a6 0x940be80590022) (w 0x140188035006e 0xc005801d01aa 0x28403f400b808e 0x1400580830023))) (q (q (w 0x10c03080868037 0x76002800b00d6 0xd841db83b5028d 0x24429381e900ce) (w 0x15403084e100c6 0x1ac1c38001003a 0x2e002800b0036 0x6e02683f3094d)) (q (w 0x6a00ac3f30029 0x54087401b803e 0x6fc08880ba803b 0x1403e80a1003f) (w 0x2cc29540258036 0x89c00780050016 0x6c012800d007e 0x26401c8198801f)))) (q (q (q (w 0x3e41ae86b500aa 0x1a2405d804b0092 0xdbc00480210a7e 0x1400584030802) (w 0x340db81b90366 0x6c03e8019007e 0x1f4010810e8013 0x1f40108009002a)) (q (w 0x7a004c01b001e 0x1401a82710d7e 0x1c00e400d8012 0x26004800d006a) (w 0x14c0328011002d 0x11c002801b0012 0x6e40d9878e8013 0x1042c0878c801b))) (q (q (w 0x3401f80d5000e 0x17c04e80530ada 0xdac01a807f04e2 0x140058009008e) (w 0x2c0fc807a800f 0x16002800700d6 0xffc00280350395 0xfcc0fe8004800f)) (q (w 0x9c40494009806a 0x1c0048005006a 0x55c2184007894e 0x207c1c3818500ba) (w 0x13740028007099a 0xdac0e886c88013 0x24003803504e2 0xd43f781828013))))) (q (q (q (w 0x12004c0050012 0x2e004803303ae 0x241e580b10009 0x96c38e40098016) (w 0xe3c0b4400b800a 0x1a8c00586cf0316 0x40028013005a 0xd401182710172)) (q (w 0x2402080070012 0x7e403b807a8003 0x2405c80050002 0xd40394001800e) (w 0x240208001000a 0x1c01a87bc800f 0x85c000c0050002 0xd9c18e838c800f))) (q (w 0x13b4351801307c2 0x2401a82710f7a 0x1c1d6841f0002 0x238003000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h45 h48 h79 h84 h86 h90 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u90 Z1432 90),(R (R Z3119 u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z403,(R u98 Z1826 98),Z3949,Z403⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u107 Z2197 107),(R (R (R u15 Z748 15) u47 47) u143 143),(R (R (R u15 Z748 15) u47 47) u143 143)⟩,⟨Z1187,(R (R Z2726 u61 61) u181 181),Z1187,Z1187⟩⟩,⟨⟨Z172,(R Z1496 u95 95),(R u63 Z3243 63),Z172⟩,⟨(R u90 Z497 90),(R u98 Z1932 98),Z4034,(R u90 Z497 90)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u107 Z2253 107),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1251,(R u63 Z2808 63),Z1251,Z1251⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1568 63),Z3525,(R u65 Z238 65)⟩,⟨Z598,(R Z2007 u119 119),Z4067,Z598⟩,⟨Z1027,(R (R (R Z2378 u109 109) u112 112) u126 126),Z1027,Z1027⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z2911 u128 128),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z330,(R (R Z1655 u95 95) u128 128),Z3912,Z330⟩,⟨Z650,(R Z2063 u112 112),(R (R Z4139 u48 48) u112 112),Z650⟩,⟨Z1132,(R (R Z2642 u119 119) u123 123),Z1132,Z1132⟩,⟨(R (R Z1390 u95 95) u123 123),(R u62 Z2966 62),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1447,(R u127 Z3161 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z420 1),(R u98 Z1837 98),Z3957,(R u1 Z420 1)⟩,⟨(R u15 Z778 15),(R u107 Z2203 107),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1199,Z2746,Z1199,Z1199⟩⟩,⟨⟨Z194,(R u62 Z1504 62),(R u63 (R u62 Z3265 62) 63),Z194⟩,⟨(R u15 Z517 15),(R u98 Z1943 98),Z4044,(R u15 Z517 15)⟩,⟨Z935,Z2265,Z935,Z935⟩,⟨(R u90 Z1267 90),(R u63 Z2817 63),(R u90 Z1267 90),(R u90 Z1267 90)⟩⟩,⟨⟨Z277,(R u63 (R u15 Z1573 15) 63),Z3756,Z277⟩,⟨Z611,Z2011,Z4075,Z611⟩,⟨Z1039,Z2499,Z1039,Z1039⟩,⟨Z1351,Z2944,Z1351,Z1351⟩⟩,⟨⟨Z342,(R u98 Z1736 98),Z3918,Z342⟩,⟨(R (R Z670 u79 79) u109 109),(R u107 Z2094 107),Z4156,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1155 u151 151),Z2652,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1394,(R u90 Z3007 90),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1473 u61 61) u157 157),(R (R u62 (R Z3198 u61 61) 62) u190 190),(R u65 Z117 65)⟩,⟨(R u65 Z447 65),Z1852,Z4019,(R u65 Z447 65)⟩,⟨(R u15 Z783 15),(R u107 Z2211 107),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1218,(R Z2750 u119 119),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1527 90),(R u63 Z3271 63),(R u65 Z221 65)⟩,⟨(R u107 Z542 107),(R u98 Z1950 98),Z4048,(R u107 Z542 107)⟩,⟨Z963,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z963,Z963⟩,⟨Z1280,(R u63 Z2824 63),Z1280,Z1280⟩⟩,⟨⟨Z300,(R Z1630 u160 160),Z3895,Z300⟩,⟨Z616,Z2041,Z4109,Z616⟩,⟨Z1065,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1065,Z1065⟩,⟨(R Z1366 u155 155),Z2957,(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R Z352 u79 79),(R (R Z1770 u33 33) u43 43),(R (R Z3931 u48 48) u112 112),(R Z352 u79 79)⟩,⟨Z718,(R u98 Z2145 98),Z4163,Z718⟩,⟨Z1167,Z2690,Z1167,Z1167⟩,⟨Z1404,(R u63 Z3029 63),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1491,(R u63 Z3233 63),(R u65 Z128 65)⟩,⟨Z455,Z1894,Z4029,Z455⟩,⟨Z817,(R (R u107 Z2221 107) u123 123),Z817,Z817⟩,⟨(R (R Z1234 u84 84) u86 86),Z2782,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1557 63),Z3327,(R u65 Z231 65)⟩,⟨(R u107 Z558 107),(R (R Z1982 u47 47) u167 167),Z4059,(R u107 Z558 107)⟩,⟨(R Z969 u81 81),Z2329,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2906 u119 119) u128 128),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u15 Z314 15),Z1646,Z3902,(R u15 Z314 15)⟩,⟨(R u45 (R u15 Z622 15) 45),Z2053,(R (R Z4135 u48 48) u112 112),(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2616 u179 179),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1375,(R Z2961 u123 123),Z1375,Z1375⟩⟩,⟨⟨Z399,(R u107 Z1790 107),Z3938,Z399⟩,⟨Z722,(R u98 Z2154 98),Z722,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),Z2710,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u90 Z1424 90),(R Z3093 u188 188),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1433 90),(R (R Z3120 u123 123) u128 128),(R u65 Z24 65)⟩,⟨Z405,(R u98 Z1827 98),(R (R Z3952 u48 48) u112 112),Z405⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),(R u107 Z2198 107),(R (R (R u15 Z749 15) u47 47) u143 143),(R (R (R u15 Z749 15) u47 47) u143 143)⟩,⟨Z1190,Z2735,Z1190,Z1190⟩⟩,⟨⟨Z185,(R Z1497 u95 95),(R (R u63 (R (R Z3247 u47 47) u61 61) 63) u191 191),Z185⟩,⟨Z498,(R u98 Z1936 98),Z4035,Z498⟩,⟨Z917,(R u107 Z2257 107),Z917,Z917⟩,⟨(R u90 Z1262 90),(R u63 Z2811 63),(R u90 Z1262 90),(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 (R u15 Z1569 15) 63),Z3613,(R u65 Z239 65)⟩,⟨Z599,(R Z2008 u119 119),(R (R Z4070 u48 48) u112 112),Z599⟩,⟨Z1032,(R (R (R Z2379 u109 109) u112 112) u126 126),Z1032,Z1032⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2912,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z332,(R (R Z1656 u95 95) u128 128),Z3913,Z332⟩,⟨Z652,Z2064,Z4153,Z652⟩,⟨(R Z1151 u151 151),(R (R Z2645 u119 119) u123 123),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R Z1391 u123 123),Z2994,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1469 u61 61) u157 157),(R u127 Z3163 127),(R u1 Z99 1)⟩,⟨(R u65 Z437 65),(R u98 Z1839 98),Z3959,(R u65 Z437 65)⟩,⟨(R u15 Z779 15),(R u107 Z2205 107),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1202,(R Z2747 u119 119),Z1202,Z1202⟩⟩,⟨⟨(R u1 Z206 1),(R u62 Z1510 62),(R u63 (R u62 Z3266 62) 63),(R u1 Z206 1)⟩,⟨(R u15 Z518 15),(R u98 Z1944 98),Z4045,(R u15 Z518 15)⟩,⟨Z960,Z2269,Z960,Z960⟩,⟨(R u90 Z1268 90),(R u63 Z2820 63),(R u90 Z1268 90),(R u90 Z1268 90)⟩⟩,⟨⟨Z282,Z1606,Z3773,Z282⟩,⟨Z612,Z2018,Z4077,Z612⟩,⟨(R Z1044 u17 17),(R (R (R Z2512 u17 17) u33 33) u50 50),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1361,Z2946,Z1361,Z1361⟩⟩,⟨⟨Z345,(R u98 Z1739 98),Z3923,Z345⟩,⟨Z701,(R u107 Z2106 107),Z4158,Z701⟩,⟨Z1156,Z2678,Z1156,Z1156⟩,⟨Z1399,(R u63 Z3019 63),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1478,(R (R u62 (R Z3199 u61 61) 62) u190 190),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u45 Z1866 45),Z4022,(R u65 Z449 65)⟩,⟨(R u15 Z785 15),(R (R u107 Z2217 107) u123 123),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1228,(R Z2752 u119 119),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z225 65),Z1529,(R u63 Z3273 63),(R u65 Z225 65)⟩,⟨(R u107 Z547 107),Z1955,Z4050,(R u107 Z547 107)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u63 Z2826 63),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1631 u160 160),Z3896,(R u15 Z308 15)⟩,⟨Z617,Z2043,Z4110,Z617⟩,⟨Z1069,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1069,Z1069⟩,⟨(R Z1367 u155 155),Z2958,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z387,(R u107 Z1777 107),Z3934,Z387⟩,⟨Z719,(R u98 Z2148 98),Z4165,Z719⟩,⟨(R Z1176 u95 95),(R (R Z2696 u84 84) u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1413,(R u63 Z3031 63),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1493,(R u63 Z3234 63),(R u65 Z129 65)⟩,⟨Z486,(R (R Z1900 u97 97) u109 109),Z4030,Z486⟩,⟨Z820,(R (R u107 Z2222 107) u123 123),Z820,Z820⟩,⟨Z1235,(R (R (R Z2801 u86 86) u114 114) u126 126),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1560 63),Z3488,(R u65 Z232 65)⟩,⟨(R Z559 u79 79),(R (R Z1983 u47 47) u167 167),Z4060,(R Z559 u79 79)⟩,⟨(R u18 Z972 18),(R u62 (R u45 Z2339 45) 62),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2907 u119 119) u128 128),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u15 Z317 15),Z1649,Z3903,(R u15 Z317 15)⟩,⟨(R u45 Z628 45),Z2056,(R (R Z4136 u48 48) u112 112),(R u45 Z628 45)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2624,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1381,(R Z2962 u123 123),Z1381,Z1381⟩⟩,⟨⟨Z400,Z1791,Z3944,Z400⟩,⟨Z723,(R u98 Z2157 98),Z723,Z723⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2721 u61 61) u181 181),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1426,Z3111,Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1436 90),(R Z3121 u123 123),(R u65 Z25 65)⟩,⟨Z406,(R u98 Z1828 98),Z3955,Z406⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),(R u107 Z2200 107),(R (R (R u15 Z750 15) u47 47) u143 143),(R (R (R u15 Z750 15) u47 47) u143 143)⟩,⟨Z1191,Z2743,Z1191,Z1191⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1499 u95 95),(R u127 Z3255 127),(R (R Z190 u66 66) u84 84)⟩,⟨Z512,(R u98 Z1937 98),Z4038,Z512⟩,⟨Z922,(R u107 Z2258 107),Z922,Z922⟩,⟨(R u90 Z1264 90),(R u63 Z2814 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩⟩,⟨⟨Z244,(R u63 Z1571 63),Z3651,Z244⟩,⟨Z600,(R Z2009 u119 119),Z4073,Z600⟩,⟨Z1037,(R u127 (R u107 Z2425 107) 127),Z1037,Z1037⟩,⟨Z1341,(R (R Z2934 u61 61) u185 185),Z1341,Z1341⟩⟩,⟨⟨Z333,(R (R Z1657 u95 95) u128 128),Z3914,Z333⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z2088 u33 33) u43 43),Z4154,(R (R Z667 u79 79) u109 109)⟩,⟨(R Z1153 u151 151),(R (R Z2646 u119 119) u123 123),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u90 Z2995 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1470 u61 61) u157 157),(R u127 Z3165 127),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),(R u98 Z1840 98),Z4017,(R u65 Z443 65)⟩,⟨(R u15 Z780 15),(R u107 Z2207 107),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1216,(R Z2748 u119 119),Z1216,Z1216⟩⟩,⟨⟨(R u1 Z211 1),(R u62 Z1515 62),(R u63 (R u62 Z3268 62) 63),(R u1 Z211 1)⟩,⟨(R u15 Z529 15),(R u98 Z1948 98),Z4046,(R u15 Z529 15)⟩,⟨Z961,(R Z2275 u112 112),Z961,Z961⟩,⟨Z1273,(R u63 Z2821 63),Z1273,Z1273⟩⟩,⟨⟨Z288,(R Z1628 u160 160),Z3774,Z288⟩,⟨Z613,Z2021,(R (R Z4105 u48 48) u112 112),Z613⟩,⟨Z1063,Z2525,Z1063,Z1063⟩,⟨(R Z1363 u155 155),Z2947,(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨(R Z347 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3925,(R Z347 u79 79)⟩,⟨Z707,(R (R Z2115 u97 97) u109 109),Z4160,Z707⟩,⟨Z1158,Z2679,Z1158,Z1158⟩,⟨Z1400,(R u63 Z3023 63),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1480,(R (R u62 (R Z3200 u61 61) 62) u190 190),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),Z1881,(R (R Z4025 u48 48) u112 112),(R u65 Z450 65)⟩,⟨Z814,(R (R u107 Z2219 107) u123 123),Z814,Z814⟩,⟨(R (R Z1230 u84 84) u86 86),Z2753,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1532 90),Z3317,(R u65 Z226 65)⟩,⟨(R u107 Z548 107),Z1958,Z4053,(R u107 Z548 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2898,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u15 Z309 15),Z1643,Z3900,(R u15 Z309 15)⟩,⟨Z618,Z2044,Z4111,Z618⟩,⟨(R (R Z1070 u81 81) u86 86),Z2594,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1369,(R Z2959 u123 123),Z1369,Z1369⟩⟩,⟨⟨Z388,(R u107 Z1780 107),Z3935,Z388⟩,⟨Z720,(R u98 Z2151 98),Z720,Z720⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2697 u84 84) u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1421 90),(R u63 Z3036 63),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1494 u95 95),(R u63 Z3236 63),(R u65 Z130 65)⟩,⟨Z489,(R (R Z1903 u97 97) u109 109),Z4031,Z489⟩,⟨(R (R Z825 u79 79) u112 112),Z2223,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1247,(R (R (R Z2804 u86 86) u114 114) u126 126),Z1247,Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1562 63),Z3495,(R u65 Z233 65)⟩,⟨Z593,(R (R Z1984 u47 47) u167 167),Z4061,Z593⟩,⟨Z1023,(R (R (R Z2376 u109 109) u112 112) u126 126),Z1023,Z1023⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2909 u119 119) u128 128),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z1653 u95 95),Z3906,(R u15 Z320 15)⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z2058 u112 112),(R (R Z4137 u48 48) u112 112),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u18 Z1081 18),Z2630,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1388 u95 95),(R Z2964 u123 123),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z401,(R u107 Z1792 107),Z3945,Z401⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u98 Z2160 98),(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨Z1182,(R (R Z2722 u61 61) u181 181),Z1182,Z1182⟩,⟨Z1427,Z3117,Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1439,(R (R Z3122 u123 123) u128 128),(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R u98 Z1836 98),Z3956,(R u1 Z417 1)⟩,⟨Z777,(R u107 Z2201 107),Z777,Z777⟩,⟨Z1192,Z2744,Z1192,Z1192⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1500,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R (R Z191 u66 66) u84 84)⟩,⟨(R u15 Z513 15),(R u98 Z1942 98),(R (R Z4041 u48 48) u112 112),(R u15 Z513 15)⟩,⟨Z934,(R u107 Z2259 107),Z934,Z934⟩,⟨(R u90 Z1265 90),(R u63 Z2815 63),(R u90 Z1265 90),(R u90 Z1265 90)⟩⟩,⟨⟨Z275,(R u63 (R u15 Z1572 15) 63),Z3704,Z275⟩,⟨Z606,(R Z2010 u119 119),Z4074,Z606⟩,⟨Z1038,Z2488,Z1038,Z1038⟩,⟨Z1350,(R (R Z2935 u61 61) u185 185),Z1350,Z1350⟩⟩,⟨⟨Z336,(R u98 Z1735 98),Z3916,Z336⟩,⟨(R (R Z668 u79 79) u109 109),(R u107 Z2093 107),Z4155,(R (R Z668 u79 79) u109 109)⟩,⟨(R Z1154 u151 151),Z2647,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u90 Z3001 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1471 u61 61) u157 157),(R (R Z3175 u109 109) u126 126),(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R u98 Z1841 98),Z4018,(R u65 Z446 65)⟩,⟨(R u15 Z782 15),(R u107 Z2209 107),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1217,(R Z2749 u119 119),Z1217,Z1217⟩⟩,⟨⟨(R u1 Z213 1),(R u62 Z1516 62),(R u63 Z3269 63),(R u1 Z213 1)⟩,⟨Z541,(R u98 Z1949 98),Z4047,Z541⟩,⟨Z962,(R u45 Z2283 45),Z962,Z962⟩,⟨Z1274,(R u63 Z2823 63),Z1274,Z1274⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1629 u160 160),Z3866,(R (R Z296 u66 66) u86 86)⟩,⟨Z614,Z2040,Z4108,Z614⟩,⟨Z1064,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨(R Z1364 u155 155),Z2956,(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R Z348 u79 79),Z1746,Z3928,(R Z348 u79 79)⟩,⟨Z713,(R u34 Z2122 34),Z4162,Z713⟩,⟨Z1161,Z2681,Z1161,Z1161⟩,⟨Z1401,(R u63 Z3025 63),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1482,(R (R u62 (R Z3201 u61 61) 62) u190 190),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),Z1882,Z4028,(R u65 Z452 65)⟩,⟨Z815,(R (R u107 Z2220 107) u123 123),Z815,Z815⟩,⟨(R (R Z1231 u84 84) u86 86),(R u62 Z2755 62),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),(R u90 Z1538 90),Z3325,(R u65 Z227 65)⟩,⟨(R u107 Z554 107),(R (R Z1979 u47 47) u167 167),(R (R Z4056 u48 48) u112 112),(R u107 Z554 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2904,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z310,Z1644,Z3901,Z310⟩,⟨(R u15 Z621 15),Z2047,Z4112,(R u15 Z621 15)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z2615 u179 179),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1370,(R Z2960 u123 123),Z1370,Z1370⟩⟩,⟨⟨Z398,(R u107 Z1789 107),Z3936,Z398⟩,⟨Z721,(R u98 Z2152 98),Z721,Z721⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2699 u84 84) u114 114),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1423 90),(R Z3092 u188 188),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨Z139,(R Z1495 u95 95),(R u63 Z3241 63),Z139⟩,⟨(R u90 Z491 90),(R (R Z1904 u97 97) u109 109),Z4032,(R u90 Z491 90)⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2252 107),(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨Z1248,(R (R (R Z2805 u86 86) u114 114) u126 126),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u15 Z1563 15) 63),Z3517,(R u65 Z237 65)⟩,⟨Z595,(R Z2005 u119 119),Z4063,Z595⟩,⟨Z1025,(R (R Z2377 u109 109) u112 112),Z1025,Z1025⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2910 u119 119) u128 128),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z329,(R (R Z1654 u95 95) u128 128),(R (R Z3909 u48 48) u112 112),Z329⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z2059 u112 112),(R (R Z4138 u48 48) u112 112),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1129,(R (R Z2641 u119 119) u123 123),Z1129,Z1129⟩,⟨(R (R Z1389 u95 95) u123 123),Z2965,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z402,(R Z1795 u97 97),Z3946,Z402⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),Z2166,(R (R (R u15 Z747 15) u47 47) u143 143),(R (R (R u15 Z747 15) u47 47) u143 143)⟩,⟨Z1184,(R (R Z2724 u61 61) u181 181),Z1184,Z1184⟩,⟨Z1430,(R (R Z3118 u123 123) u128 128),Z1430,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
