import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (lf 90119) (lf 14564335817) (lf 8658067577) (lf 90119)) (node (lf 46731190542357) (lf 48934106488855) (lf 3359079) (lf 46731190542357)) (node (lf 127005875298439) (lf 106390194929471083827036192) (lf 136349643374616) (lf 127005875298439)) (node (lf 1396146674501730326) (lf 62129722695761) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 13355901063) (lf 14832738507) (lf 3522841) (lf 13355901063)) (node (lf 12282159239) (lf 53332287348809) (lf 3424627) (lf 12282159239)) (node (lf 102266259726474) (lf 1612345848116297798) (lf 102266795671606) (lf 102266259726474)) (node (lf 1515673) (lf 16443662547) (lf 1515673) (lf 1515673))) (node (node (lf 11476885643) (lf 7583965201) (lf 3424567) (lf 11476885643)) (node (lf 10537361547) (lf 119311441666201) (lf 3539325) (lf 10537361547)) (node (lf 97318524510351) (lf 66528037642313) (lf 123159664394326) (lf 97318524510351)) (node (lf 1548475) (lf 2039929) (lf 1548475) (lf 1548475))) (node (node (lf 44532435656719) (lf 133605092925651) (lf 3162443) (lf 44532435656719)) (node (lf 1228942) (lf 123709890928797) (lf 128652524994576) (lf 1228942)) (node (lf 32439284424723) (lf 1630361895557480490) (lf 133055940280416) (lf 32439284424723)) (node (lf 1630279) (lf 1990843) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1204363) (lf 14564270217) (lf 8658034785) (lf 1204363)) (node (lf 30238247673863) (lf 12617996333166656798742) (lf 3342697) (lf 30238247673863)) (node (lf 3825541159) (lf 15101296848) (lf 102265050841116) (lf 3825541159)) (node (lf 101167352135846) (lf 13577380161131920359472) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 40133852274697) (lf 15906611405) (lf 3227941) (lf 40133852274697)) (node (lf 7896026202252887867526) (lf 66526426882073) (lf 3342709) (lf 7896026202252887867526)) (node (lf 7315234859) (lf 128108608643271) (lf 131953610063926) (lf 7315234859)) (node (lf 33539064487979) (lf 16309182643) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 112710479093899) (lf 62128917192721) (lf 3309881) (lf 112710479093899)) (node (lf 837755303000948874) (lf 136904298930377) (lf 3441023) (lf 837755303000948874)) (node (lf 96768768655502) (lf 136905372803303) (lf 136353804124246) (lf 96768768655502)) (node (lf 16980091037) (lf 13872528070710125068344) (lf 16980091037) (lf 16980091037))) (node (node (lf 114910844559503) (lf 133055135768722) (lf 3539279) (lf 114910844559503)) (node (lf 53328528777233) (lf 1135030266232471756) (lf 138548129792016) (lf 53328528777233)) (node (lf 133602945163411) (lf 68727060930667) (lf 131956831289446) (lf 133602945163411)) (node (lf 127008023060679) (lf 68727329366109) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 4764852231) (lf 13691871370) (lf 3326211) (lf 4764852231)) (node (lf 10268893331) (lf 118761685926086) (lf 3285391) (lf 10268893331)) (node (lf 1400875) (lf 194620672491619) (lf 126454307012636) (lf 1400875)) (node (lf 1515577) (lf 132506990543024) (lf 1515577) (lf 1515577))) (node (node (lf 1138699) (lf 5033746447) (lf 3359023) (lf 1138699)) (node (lf 84628054252200188107210760) (lf 66526426767385) (lf 3424633) (lf 84628054252200188107210760)) (node (lf 90673421238059478307651596) (lf 127558852821190) (lf 1523770) (lf 90673421238059478307651596)) (node (lf 1414163272302936090) (lf 68727597867123) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 3154239499) (lf 123709085524113) (lf 3473723) (lf 3154239499)) (node (lf 846763051944411276) (lf 9150562459341049888920) (lf 83572547584016) (lf 846763051944411276)) (node (lf 62125695688749) (lf 131957033582792) (lf 1917034) (lf 62125695688749)) (node (lf 1540280) (lf 136905574121688) (lf 1540280) (lf 1540280))) (node (node (lf 5570224147) (lf 7852499029) (lf 3490135) (lf 5570224147)) (node (lf 1368103) (lf 6510338135) (lf 102264782405656) (lf 1368103)) (node (lf 1548473) (lf 68727060930637) (lf 131957099724906) (lf 1548473)) (node (lf 126457260597382) (lf 14020102025498824769596) (lf 126457260597382) (lf 126457260597382)))) (node (node (node (lf 10134610055) (lf 6241787981) (lf 3547567) (lf 10134610055)) (node (lf 14429659287) (lf 118211594469526) (lf 3457393) (lf 14429659287)) (node (lf 58827831894059) (lf 15705358563) (lf 138548935098396) (lf 58827831894059)) (node (lf 1405154423445192728) (lf 1666395641519816786) (lf 1405154423445192728) (lf 1405154423445192728))) (node (node (lf 10403029131) (lf 1712209) (lf 3506479) (lf 10403029131)) (node (lf 972878684850651272) (lf 123709622509769) (lf 3187075) (lf 972878684850651272)) (node (lf 1360113478899417126) (lf 127008761233574) (lf 131953878499386) (lf 1360113478899417126)) (node (lf 1548349) (lf 136905641320661) (lf 1548349) (lf 1548349))) (node (node (lf 11745239183) (lf 1728595) (lf 3178821) (lf 11745239183)) (node (lf 990895282651824268) (lf 68725987057741) (lf 117657408552976) (lf 990895282651824268)) (node (lf 16174686383) (lf 59930565173291) (lf 2064508) (lf 16174686383)) (node (lf 1679561) (lf 2072819) (lf 1679561) (lf 1679561))) (node (node (lf 14161207443) (lf 16443449557) (lf 3514795) (lf 14161207443)) (node (lf 56628540203047) (lf 53332555735073) (lf 126454038577176) (lf 56628540203047)) (node (lf 2007229) (lf 131957302051020) (lf 136355548954736) (lf 2007229)) (node (lf 7047094345) (lf 16980484285) (lf 7047094345) (lf 7047094345))))) (node (node (node (node (lf 141838208024582) (lf 15638077641) (lf 8658067569) (lf 141838208024582)) (node (lf 10537312403) (lf 47834326425623) (lf 3424615) (lf 10537312403)) (node (lf 100067236438150) (lf 123709890961617) (lf 138548666662936) (lf 100067236438150)) (node (lf 1396146124410372118) (lf 13577380161132188991568) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13356032135) (lf 14832771277) (lf 3522845) (lf 13356032135)) (node (lf 14429642887) (lf 66526963769431) (lf 3178869) (lf 14429642887)) (node (lf 128654538793098) (lf 1612345848116297766) (lf 1490998) (lf 128654538793098)) (node (lf 2039993) (lf 16443662515) (lf 2039993) (lf 2039993))) (node (node (lf 13624369291) (lf 62128917192781) (lf 3473719) (lf 13624369291)) (node (lf 12550643867) (lf 136903762043033) (lf 3359103) (lf 12550643867)) (node (lf 97318524477583) (lf 66528037642281) (lf 126458199326806) (lf 97318524477583)) (node (lf 12685107357) (lf 66528306077753) (lf 12685107357) (lf 12685107357))) (node (node (lf 44533509529617) (lf 118211795902611) (lf 3359055) (lf 44533509529617)) (node (lf 10335993998) (lf 139103322218701) (lf 131951059927056) (lf 10335993998)) (node (lf 63225878470707) (lf 15906726115) (lf 136354475212896) (lf 63225878470707)) (node (lf 5839069255) (lf 1925307) (lf 5839069255) (lf 5839069255)))) (node (node (node (lf 9799024774) (lf 7181279307) (lf 8657969249) (lf 9799024774)) (node (lf 47832447000599) (lf 12617996332616565440534) (lf 3391851) (lf 47832447000599)) (node (lf 7046766631) (lf 15101264080) (lf 117658213859356) (lf 7046766631)) (node (lf 101167352135830) (lf 132506789224625) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 109960827576454) (lf 14832738445) (lf 3309861) (lf 109960827576454)) (node (lf 31338296188951) (lf 66526963769429) (lf 3252619) (lf 31338296188951)) (node (lf 4094042157) (lf 128108608643239) (lf 136351656640566) (lf 4094042157)) (node (lf 32439015923739) (lf 133605898215603) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 112159850864778) (lf 132506252353741) (lf 3359035) (lf 112159850864778)) (node (lf 1286173) (lf 123709622395033) (lf 3473791) (lf 1286173)) (node (lf 96218677297294) (lf 132506789404873) (lf 138552827412566) (lf 96218677297294)) (node (lf 12685090993) (lf 13872528070709319761976) (lf 12685090993) (lf 12685090993))) (node (node (lf 792713258540826760) (lf 1744981) (lf 3162451) (lf 792713258540826760)) (node (lf 53328528744465) (lf 1135030266232471708) (lf 85772107743256) (lf 53328528744465)) (node (lf 1515699) (lf 62129722712141) (lf 133056342933606) (lf 1515699)) (node (lf 118210990497927) (lf 68726792364093) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 2617434119) (lf 1679437) (lf 3350935) (lf 2617434119)) (node (lf 100615582834835) (lf 972895731106496662) (lf 3375473) (lf 100615582834835)) (node (lf 32438747504683) (lf 194621209362531) (lf 131951865233436) (lf 32438747504683)) (node (lf 66524279136297) (lf 132506722107568) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 5033287691) (lf 1504253957957566534) (lf 3408175) (lf 5033287691)) (node (lf 101715094462601) (lf 123709622509781) (lf 3449251) (lf 101715094462601)) (node (lf 1433647) (lf 127558852821158) (lf 123157785346106) (lf 1433647)) (node (lf 1414162721943142426) (lf 68727597867093) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 3154239495) (lf 132506252353681) (lf 3522875) (lf 3154239495)) (node (lf 990878240020267148) (lf 9150593986187708924056) (lf 85771570872336) (lf 990878240020267148)) (node (lf 62125695688745) (lf 136355080093896) (lf 1966192) (lf 62125695688745)) (node (lf 1540272) (lf 136905574121656) (lf 1540272) (lf 1540272))) (node (node (lf 5570453523) (lf 14564368595) (lf 3318163) (lf 5570453523)) (node (lf 30239724216359) (lf 794719) (lf 117657945423896) (lf 30239724216359)) (node (lf 1515669) (lf 68727060930605) (lf 136355146301546) (lf 1515669)) (node (lf 1646665) (lf 14020102025498287898684) (lf 1646665) (lf 1646665)))) (node (node (node (lf 11208351879) (lf 7315529805) (lf 3383707) (lf 11208351879)) (node (lf 100615582834823) (lf 1777753) (lf 3482023) (lf 100615582834823)) (node (lf 58827831861259) (lf 16242229475) (lf 1425454) (lf 58827831861259)) (node (lf 1515703) (lf 1666395641519816754) (lf 1515703) (lf 1515703))) (node (node (lf 10403045515) (lf 7583965261) (lf 3522863) (lf 10403045515)) (node (lf 1269787) (lf 136904298930391) (lf 3375485) (lf 1269787)) (node (lf 1360113478899417102) (lf 1908841) (lf 136351925076026) (lf 1360113478899417102)) (node (lf 68723570860077) (lf 16712114419) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 11745222795) (lf 63227757764691) (lf 3260741) (lf 11745222795)) (node (lf 10403111055) (lf 68725987057693) (lf 1179664) (lf 10403111055)) (node (lf 16174686353) (lf 1630362445917470794) (lf 126458870415456) (lf 16174686353)) (node (lf 1745097) (lf 2072811) (lf 1745097) (lf 1745097))) (node (node (lf 12013756563) (lf 16443482325) (lf 3162467) (lf 12013756563)) (node (lf 100617059360903) (lf 106390194929471084095537232) (lf 128653061865496) (lf 100617059360903)) (node (lf 1499191) (lf 138554371817676) (lf 138554572243056) (lf 1499191)) (node (lf 14027399367) (lf 1139544861982818492) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1138823) (lf 14027399305) (lf 8658067553) (lf 1138823)) (node (lf 1237015) (lf 12617996333166656897094) (lf 3457383) (lf 1237015)) (node (lf 126455515504774) (lf 123709823844560) (lf 95667980976156) (lf 126455515504774)) (node (lf 100617327796375) (lf 13577380161132188991536) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7305658333200028598407) (lf 15906513101) (lf 3244321) (lf 7305658333200028598407)) (node (lf 14429905047) (lf 53332287348761) (lf 3277173) (lf 14429905047)) (node (lf 128655344099466) (lf 1612345848116068390) (lf 123157516910646) (lf 128655344099466)) (node (lf 16711622809) (lf 16309313747) (lf 16711622809) (lf 16711622809))) (node (node (lf 15944059559947) (lf 62128917192777) (lf 3506487) (lf 15944059559947)) (node (lf 12550627475) (lf 136904298930389) (lf 3383707) (lf 12550627475)) (node (lf 96768768688294) (lf 13282196222757367775272) (lf 131955757547606) (lf 96768768688294)) (node (lf 1548445) (lf 13872528070710125199448) (lf 1548445) (lf 1548445))) (node (node (lf 97316511015049) (lf 133605092909203) (lf 3457359) (lf 97316511015049)) (node (lf 18143888220177) (lf 123709890863261) (lf 133050571571216) (lf 18143888220177)) (node (lf 12282388627) (lf 1062978719843958954) (lf 138553498501216) (lf 12282388627)) (node (lf 6912925767) (lf 138554707361978) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 1543626759) (lf 7181262859) (lf 3162371) (lf 1543626759)) (node (lf 47832446984211) (lf 119311441748119) (lf 3457387) (lf 47832446984211)) (node (lf 7046832169) (lf 1859683) (lf 1277980) (lf 7046832169)) (node (lf 101167352037526) (lf 132506990739664) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 109961364447366) (lf 15906480269) (lf 3326245) (lf 109961364447366)) (node (lf 48930482233367) (lf 66526426865689) (lf 3375481) (lf 48930482233367)) (node (lf 7315267629) (lf 128108608413863) (lf 138550679928886) (lf 7315267629)) (node (lf 1414163272303001642) (lf 1099011914909499570) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1171471) (lf 123709085556881) (lf 3391803) (lf 1171471)) (node (lf 85837127663781805736280084) (lf 136904298930329) (lf 3506559) (lf 85837127663781805736280084)) (node (lf 1450033) (lf 136904835915977) (lf 1835104) (lf 1450033)) (node (lf 12617973936) (lf 136905641238745) (lf 12617973936) (lf 12617973936))) (node (node (lf 936828446616682632) (lf 7852433491) (lf 3277139) (lf 936828446616682632)) (node (lf 1297054836503805968) (lf 1135030266232406172) (lf 95667712540696) (lf 1297054836503805968)) (node (lf 1548467) (lf 62129722712109) (lf 136354877866086) (lf 1548467)) (node (lf 127008023044231) (lf 14020102025498824900700) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 9597689991) (lf 6241755211) (lf 3449251) (lf 9597689991)) (node (lf 10268893319) (lf 118761685926038) (lf 3408241) (lf 10268893319)) (node (lf 58827831877675) (lf 194621209395299) (lf 133051376877596) (lf 58827831877675)) (node (lf 66524279136281) (lf 1990771) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 5033517067) (lf 1504253957957566478) (lf 3440943) (lf 5033517067)) (node (lf 828746454143238280) (lf 136903762043093) (lf 3473785) (lf 828746454143238280)) (node (lf 26941189349415) (lf 1044962122311188646) (lf 126456320278586) (lf 26941189349415)) (node (lf 12550758555) (lf 1675407238955417684) (lf 12550758555) (lf 12550758555))) (node (node (lf 9731956875) (lf 1008921229187940496) (lf 3350935) (lf 9731956875)) (node (lf 990895282651873428) (lf 1810525) (lf 100065222246416) (lf 990895282651873428)) (node (lf 62125695688721) (lf 136355549880520) (lf 1982578) (lf 62125695688721)) (node (lf 1507504) (lf 136905573990584) (lf 1507504) (lf 1507504))) (node (node (lf 10403111059) (lf 14832804051) (lf 3375457) (lf 10403111059)) (node (lf 56628540153895) (lf 778327) (lf 1245208) (lf 56628540153895)) (node (lf 2007225) (lf 13429734148749316948012) (lf 138554169589866) (lf 2007225)) (node (lf 7047028807) (lf 16980549853) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 13355835527) (lf 7315628109) (lf 3408153) (lf 13355835527)) (node (lf 12282159251) (lf 53332287348821) (lf 3359091) (lf 12282159251)) (node (lf 102816082649227) (lf 16242262243) (lf 123156980039726) (lf 102816082649227)) (node (lf 12416639129) (lf 1666395090623021106) (lf 12416639129) (lf 12416639129))) (node (node (lf 11476787339) (lf 7584096337) (lf 3359031) (lf 11476787339)) (node (lf 32437539397651) (lf 123709622509721) (lf 3391869) (lf 32437539397651)) (node (lf 1360113478899384334) (lf 66528037642343) (lf 138550948364346) (lf 1360113478899384334)) (node (lf 68723570860061) (lf 16980582645) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 11745222791) (lf 63227757748243) (lf 3293509) (lf 11745222791)) (node (lf 1261718) (lf 68725718556701) (lf 123154966773776) (lf 1261718)) (node (lf 131953275027600) (lf 1630362445917470762) (lf 128657893703776) (lf 131953275027600)) (node (lf 1745101) (lf 2072763) (lf 1745101) (lf 1745101))) (node (node (lf 14161240211) (lf 1761367) (lf 3309923) (lf 14161240211)) (node (lf 127005875364007) (lf 106390194929471084095537184) (lf 131951596797976) (lf 127005875364007)) (node (lf 1396146674501828646) (lf 138554573168844) (lf 136355683172466) (lf 1396146674501828646)) (node (lf 14564270279) (lf 1056863) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1204359) (lf 15638143177) (lf 8658034801) (lf 1204359)) (node (lf 30238247673875) (lf 12617996333166656897046) (lf 3309929) (lf 30238247673875)) (node (lf 126456052375686) (lf 15101296856) (lf 100066027552796) (lf 126456052375686)) (node (lf 828762948696850582) (lf 13577380161132188794928) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 13745036271623) (lf 14027432077) (lf 3178789) (lf 13745036271623)) (node (lf 118209782145159) (lf 66526426882121) (lf 3309941) (lf 118209782145159)) (node (lf 4094009387) (lf 1612345298024710182) (lf 128655075131446) (lf 4094009387)) (node (lf 1531963) (lf 16309313715) (lf 1531963) (lf 1531963))) (node (node (lf 24740957921293) (lf 62127843385361) (lf 3522871) (lf 24740957921293)) (node (lf 12550627467) (lf 123709622493337) (lf 3408255) (lf 12550627467)) (node (lf 96768768688270) (lf 13282196226605859799080) (lf 133055269191766) (lf 96768768688270)) (node (lf 2072765) (lf 13872528070710125199416) (lf 2072765) (lf 2072765))) (node (node (lf 114908697059465) (lf 117661972979858) (lf 3490127) (lf 114908697059465)) (node (lf 53328528777241) (lf 139103053717661) (lf 136349106503696) (lf 53328528777241)) (node (lf 16308953267) (lf 1941613) (lf 128658296356966) (lf 16308953267)) (node (lf 5839052807) (lf 2072701) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 2617368583) (lf 1486246156249423882) (lf 3293443) (lf 2617368583)) (node (lf 47832446984199) (lf 119311441649815) (lf 3309933) (lf 47832446984199)) (node (lf 7046897705) (lf 63229100089443) (lf 123155772080156) (lf 7046897705)) (node (lf 100617260679318) (lf 132506990739632) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 109961364504713) (lf 5436399631) (lf 3375405) (lf 109961364504713)) (node (lf 84628054252200188107210772) (lf 66526963769369) (lf 3408249) (lf 84628054252200188107210772)) (node (lf 7315365933) (lf 127008828350631) (lf 117660227125306) (lf 7315365933)) (node (lf 1414163272303001626) (lf 2007157) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 3154255887) (lf 132506252353737) (lf 3440955) (lf 3154255887)) (node (lf 85837127663781805736280076) (lf 8265118743802991411352) (lf 3539327) (lf 85837127663781805736280076)) (node (lf 26941189365777) (lf 136905372803273) (lf 1884262) (lf 26941189365777)) (node (lf 12617973936) (lf 136904835801273) (lf 12617973936) (lf 12617973936))) (node (node (lf 1204243) (lf 6241853525) (lf 3424599) (lf 1204243)) (node (lf 19596148776) (lf 1135028616360984732) (lf 100065759117336) (lf 19596148776)) (node (lf 2007219) (lf 68726792478765) (lf 138553901154406) (lf 2007219)) (node (lf 117661167575174) (lf 14020102025498824900668) (lf 117661167575174) (lf 117661167575174)))) (node (node (node (lf 11208302727) (lf 7315497035) (lf 3482023) (lf 11208302727)) (node (lf 12282175639) (lf 118761685827734) (lf 3441009) (lf 12282175639)) (node (lf 32438747488267) (lf 133606435250403) (lf 136349911810076) (lf 32438747488267)) (node (lf 66524279021593) (lf 64329148424243) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 9597722763) (lf 1504253957957533710) (lf 3457327) (lf 9597722763)) (node (lf 972878684850667668) (lf 119311441764505) (lf 3539321) (lf 972878684850667668)) (node (lf 25841409253391) (lf 127558852591782) (lf 128655343566906) (lf 25841409253391)) (node (lf 846779546229620890) (lf 1675407239156768852) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 9731956871) (lf 1080978823225868432) (lf 3547567) (lf 9731956871)) (node (lf 990895282651873420) (lf 68725987057749) (lf 102264245534736) (lf 990895282651873420)) (node (lf 11879702673) (lf 1925227) (lf 2031736) (lf 11879702673)) (node (lf 178126521466952) (lf 136904768684216) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12013723795) (lf 14832836821) (lf 3490145) (lf 12013723795)) (node (lf 30239724199943) (lf 1843297) (lf 123155503644696) (lf 30239724199943)) (node (lf 1548437) (lf 132507057873101) (lf 133057014022256) (lf 1548437)) (node (lf 5973352521) (lf 16980484317) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 11208417415) (lf 14027432139) (lf 3490073) (lf 11208417415)) (node (lf 14429642899) (lf 66526426882133) (lf 3391859) (lf 14429642899)) (node (lf 129204361715851) (lf 1892455) (lf 136351119769646) (lf 129204361715851)) (node (lf 16711622839) (lf 16443662563) (lf 16711622839) (lf 16711622839))) (node (node (lf 13624270987) (lf 6510223377) (lf 3408183) (lf 13624270987)) (node (lf 10537361555) (lf 136903762043081) (lf 3416479) (lf 10537361555)) (node (lf 1360112928808026126) (lf 62129454243913) (lf 1753174) (lf 1360112928808026126)) (node (lf 68723570745373) (lf 16712114389) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 783705509597364358) (lf 1522263958689046546) (lf 3342661) (lf 783705509597364358)) (node (lf 1261710) (lf 139103322218709) (lf 126453501706256) (lf 1261710)) (node (lf 1466419) (lf 1630362445917274154) (lf 131956428636256) (lf 1466419)) (node (lf 14228750536) (lf 1990891) (lf 14228750536) (lf 14228750536))) (node (node (lf 15944596496403) (lf 48934106587207) (lf 3342691) (lf 15944596496403)) (node (lf 127005338427527) (lf 106390194929471084095471648) (lf 133051108442136) (lf 127005338427527)) (node (lf 1396146674501828630) (lf 1974385) (lf 138555109113976) (lf 1396146674501828630)) (node (lf 15638012103) (lf 25636634718) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160611e82f30465 0x12022c1c20103bd 0x12cc21a4481898a 0x156c19e85628b0b) (w 0x162625984b08b0f 0x125e25884b3092d 0x10c2258c2c103bd 0xcf41e24431898a)) (q (w 0x106c26183fe8b17 0x163e26284ac8b1b 0x130a2c8c4c508e9 0xffc23a8593898a) (w 0x112a2cbc3010b2b 0x92426f444b898a 0x105c24245998ad2 0x12b22cec3270b37))) (q (q (w 0x167e1ff85938b26 0x160a2c7c58f0879 0x131424945a1843e 0x4e22d2c4c30b47) (w 0x10c424945a781f2 0x133626683fe8b53 0x16ae1ff8419099d 0x16b612480eb0601)) (q (w 0xe122d7c1190275 0xa5a0a9c1530686 0x3822d8c1fb0402 0x26406e45b38132) (w 0x11de23c84768b6b 0xc2a2dbc49b08c9 0x11e423345b9849e 0x110221cc43908cf)))) (q (q (q (w 0x12fc22645bb882a 0x75c209845e8b7b 0x13241ff45bf885a 0x16ae2d584468993) (w 0xb7e17182df03bd 0x14fa15bc2b70961 0x105c21b44b185ea 0x170e262843c8b83)) (q (w 0x132a237c4b308dd 0x10de1ff84370936 0x17160ce80970169 0x12f221dc4190875) (w 0xb0c1ea45c7897e 0x172622c81d68587 0x104e07784130859 0x372216c05b01bd))) (q (q (w 0x173606285cb8122 0x173e06380c50015 0x60c0d785bd087d 0x174e12782de8ba3) (w 0x158a2eac52d0a52 0x11022ebc4050802 0x5e41ea45858b0a 0x140c20184fc8bb3)) (q (w 0x74416685d88bb7 0x6222eec19d0bb3 0x5dc05c45df82da 0x177e07e85de8bc3) (w 0x6740e881770b89 0xe3c10183528b8b 0x81c1c945e38722 0x105c24c45e58402))))) (q (q (q (q (w 0x179e112837c8933 0x125e1c184970795 0x17a60de81190361 0x1272250c4b30941) (w 0x3e42a7449d898a 0x17ae25683ca898b 0xff41b4833d092d 0x17b62c2813e892f)) (q (w 0x109c206c4b90819 0xf222f7c0ef0006 0x12fc24f45f1855e 0x17ce08c813e893f) (w 0x10ca104c2090055 0x147a219c44d097e 0x15322fac53b0232 0x3e40c045f785e6))) (q (q (w 0x17ee0b181b28bf3 0x17c220cc41908a5 0x2140714453832a 0x17f607c83268be3) (w 0x118a225c44b0975 0xf406f44638b46 0x126c24645a38082 0x6ba2ffc451091b)) (q (w 0x12fc245460182c6 0xd72301c43f0917 0x6b22ffc1b10bfe 0xd2c1c646058832) (w 0x16a62d4813a8c0f 0x1182235c4b908d5 0x3c40c044618972 0x182e1b483f28c13)))) (q (q (q (w 0x120a306c369070d 0x8c14c44838966 0x9dc0ef44b3803e 0x88c2d882950c1f) (w 0xc8c1ac83848c23 0xd4c1c646138272 0xacc15c81de8c2b 0x6042c281388c2f)) (q (w 0x186e16481de8c33 0x77a30ec15f031d 0x5d41eb461f84ea 0x1f406e462187a2) (w 0x10d424286128c47 0x106c20a84170926 0x60421e84410886 0x3e41fe8195067a))) (q (q (w 0x105e1a883d0882b 0x52a20ac1550829 0x170409d441b823e 0x4140c7443588a2) (w 0x7540b881d2887b 0x1b2242c15d0883 0x1162016c055005a 0x1b60eb8003081a)) (q (w 0x20403f8029004e 0x9e07280af0162 0x5ac014c16d03a1 0x2be0b085ee8103) (w 0x77a058c07d0015 0x15406f440d849e 0xc2c111830688b3 0x7640ee82d10c27)))))) (q (q (q (q (q (w 0x37c03a80e08c4b 0x16fe2df80ee8c4f 0x18a61848201060d 0xbb2315c2030615) (w 0xc6a175c2eb03ba 0x5940c542ed865e 0x18b6126830882cb 0x164e1ff85930791)) (q (w 0x165417e462f8762 0x80c0fd83368c63 0x18d615d82948c67 0x77a31bc22906f5) (w 0x186a165c2cb058e 0x92c206461b858a 0x103631b838c8497 0x16840ef822506c9))) (q (q (w 0x8f417f45a18402 0x16ae2d5817e8c73 0x126c265c4cb07fd 0x131c1ff446588ca) (w 0x18ee16d86308937 0x131e25e84bf098d 0x18fe1f6863d87fe 0xbea22fc45f03ad)) (q (w 0x11c2261c4c30b22 0x131c1f9447188f2 0x106426744c787fe 0xa420d9c3ff0366) (w 0x115c223459183e2 0x22c0ca85aa888f 0x131e0de84c68c83 0x190e14880210529)))) (q (q (q (w 0xfca322c19103a9 0x164225ec4bf097a 0xaec20b45918c86 0x167e2cf858a8c8f) (w 0x6240c5801f0209 0x16962d283fe803f 0xcc2324c33d0641 0x12fc24d464b86aa)) (q (w 0x12fe0d8844d889a 0x1642326c34907a1 0x11740eb464f8576 0x130e26183fe88bb) (w 0xbfa226c44d035d 0x9dc18546518b2a 0x7942c046538612 0x19561a4838c8b03))) (q (q (w 0x38232bc0bb01b9 0xf5232cc0dd0076 0x101c2c5465b833e 0x114e20484528b17) (w 0x16b220dc05b0835 0x101c0a945ad8816 0x177e0e585de82a7 0xa207c40f0005)) (q (w 0x109c07740038822 0x109e21480ee8823 0x4c2077c42b01dd 0x116c0eb4131885e) (w 0xffe26783fe83af 0x108220fc479083d 0x115c211442188ae 0x10a625c847a8847))))) (q (q (q (q (w 0x75a213c4ab084d 0x11cc20741d78922 0x10ae239845c881f 0x10aa001c4550005) (w 0xc5214fc2a7053e 0x5e40e842a788fa 0x11562d28386885f 0x37a22bc28d0315)) (q (w 0xe3222dc04d0176 0x84070445d86f6 0x11e61dc864c88e7 0x11ee0f381e300d9) (w 0x30406f803701a5 0x12ae2d283828923 0x35a25cc07904cd 0x18b2069c0d302ee))) (q (q (w 0x2ec2f840d785ca 0x17c600380c8899f 0x19760b4809d0315 0x115232fc3490819) (w 0x6e40e9445586d2 0x27c0054661829a 0x19160a686448cc7 0x2a332c1a103a1)) (q (w 0xebc1cc46678036 0x121e21584868cd3 0x4bc1ba842b091d 0x123e12b830486eb) (w 0x382335c05701c1 0x19be026866d810a 0xdce1b983710b7d 0xf0c0ea814d0711)))) (q (q (q (w 0x5740ea46718322 0x12b433883ca8ce7 0x19c625683c50926 0x2ec33ac08501b9) (w 0x19e60dc81d08cef 0xc1a33dc3690705 0x7414c467d858a 0x79e0f3806c8cff)) (q (w 0xa52261c23d0985 0x1e413446818132 0x74a03cc2970522 0x26414b468382b6) (w 0x7fc0fd838c8d0b 0xed61da83c48d0f 0x8ca344c1910cf1 0xa10cc219042a))) (q (q (w 0x8dc1198033001a 0xce0e481d0801b 0xe6c1cc807304bd 0x8ce0ad81d480e7) (w 0x85610e821506b5 0xcca1adc4130911 0xa5a244c33903fe 0x7ac0ef468b83da)) (q (w 0x1a36125830883d7 0xe0a2f0c5e103a1 0x8ee11d868f86e2 0x1a4634682b3060d) (w 0x1a4e0ed81fb00f1 0x7a60ed81e900f1 0xd2e0ec834b08b9 0x40a34ac04d01bd))))))) (q (q (q (q (q (q (w 0x1a5e19983310046 0xad615f82b503bd 0xafe16b829d05f5 0x188234cc1a503a9) (w 0x88c2c1469b8692 0xddc1c6458384ee 0x1a76196818c86ef 0xa6234fc2df060d)) (q (w 0x134267469d8d3a 0xdde1258376899f 0xd2a350c3bb0cb5 0xefc1ea46a38402) (w 0xe661db8398877f 0xa62352c3b107e1 0x67c0e846a784b2 0x183e110860e8d53))) (q (q (w 0xa52355c273059d 0x10c06f46ad84ca 0x1abe21584a68087 0xaa358c2a30601) (w 0x9cc134406580ca 0xcc4103864a8d67 0xade15b86848c97 0x622342c09d01b9)) (q (w 0x71c0e846b582be 0x1ae60d181d08d6f 0xef60d183bd07a9 0xb7a35dc27b03bd) (w 0x1af618583090592 0x1afe0ef82290719 0x129a360c3490661 0x10bc1ea44a7881e)))) (q (q (q (w 0x1b0e1b283e4885f 0xf4a362c20706a9 0xecc1b946c782f2 0x1b2e05f800a8d93) (w 0x522366c13300bd 0x6f41f946cf82ae 0x1b4e11f82fe8da3 0x1b561a0834306e5)) (q (w 0x1b5e17282e103bd 0x1b6600d81430205 0x52a36dc27304cd 0x4940a246dd824a) (w 0xb141bb861a8dbf 0x1b8606180de86ef 0xed225cc2730971 0x71433243b58d5e))) (q (q (w 0x1b8e0e281d08d5f 0x1b96070801d052d 0x182a373c2290c29 0x112e0de85e90896) (w 0x16a630681190b51 0xa5a2fdc1110bf5 0x28c00546e98d66 0x1de03b800a8dd7)) (q (w 0x1b760a580410db9 0xa6414a81fd03e1 0x1bbe05186628ddb 0x382378c1030671) (w 0x10cc0d646f38146 0x27c06e44338276 0x18ce07886328deb 0x5f237bc43b0271))))) (q (q (q (q (w 0x81c14b46f982c6 0xa5a343c38d0d0e 0xf5237dc20703fe 0x7419c46fd8322) (w 0x9dc14a46ff8036 0x274005426384c6 0x2405447018142 0x1c040714703800a)) (q (w 0x6b407886b48e03 0x1ad621d84190272 0x6340c480a100ed 0x24404a800a8e0b) (w 0x15541d885588e0f 0x11402385ee8e13 0x11e187839a808b 0xe22385c1e5046d))) (q (q (w 0x10dc09f470d8482 0x1c4612084dc8e1f 0x382302c60507fd 0x199a389c09500ba) (w 0x199e0a381450076 0x63a38ac27504d1 0xdea04dc0fb0136 0x3ee1c78393044a)) (q (w 0x7ba112c1b50295 0x1ec34243938912 0x39c2764717831e 0x77412a44ed8a0a) (w 0x145c15784ea84ab 0x155c15784f48a0b 0x51402e81068e33 0x2240134147828e)))) (q (q (q (w 0x104c23f83128e37 0xd54362862a8e3b 0x1c7e05f86f48c57 0xc0237ac0c50de9) (w 0x15c0054721847e 0xf84134472380aa 0x1c9614c829704e6 0x1c9e28682db0ab1)) (q (w 0x139627483b109c9 0x1ca6183861305dd 0x742395c16b036d 0x31c06f472d8382) (w 0x354115804a8e5f 0xa6c185473181a2 0x1cd602e814a8e67 0xbbe0ec81db05dd))) (q (q (w 0x15320a0c14103a5 0xbbc31447378e4e 0x1cee11c87328e73 0x1cf6126825103bd) (w 0x1cfe1b283df0635 0xf4c1ea820706a1 0x9560ed82548e83 0xd2e0ed824b0695)) (q (w 0x1d0e183827b0e51 0x9a403c800703e1 0x100c1b484aa80f3 0x1d161e786c48957) (w 0x4f23a3c11906b9 0x124c38644398872 0x1594204857e8e93 0x67c0c445d78bae)))))) (q (q (q (q (q (w 0xc3c2ce84ca8e97 0x14ec15484f08b3b 0x1d3e10183548e9b 0x13da3a8c19f07ad) (w 0x158a3a9c2a30552 0x1d563a98501054a 0x13ce2a082af09e5 0x1aea38bc09d0e2d)) (q (w 0xc2c30983070406 0xc960f283248d77 0x1d5e3aa84f30a91 0x16423acc07d0529) (w 0x5120ffc29103fe 0x7c414b475b807a 0x1d6e3ad814883e3 0x1d760ec82cb0b71))) (q (q (w 0x4ea3afc40b08c9 0x132c10785c1006a 0x165415f85c908c2 0x1694205838706e2) (w 0x1d7c11a823703c6 0xd611e840b05e6 0x5720f1c6170615 0x12e2107c24b0e7a)) (q (w 0x1f438a428d851a 0xdc63a984f2857f 0x1a92230c4030c19 0x100c30544b98802) (w 0x169604a866a89e7 0x18e2305c2010d25 0x100c225460d8816 0x167e203859e8897)))) (q (q (q (w 0x18ba016c0050059 0x102c261462f8802 0x18e620386708987 0x183211dc4030475) (w 0xbcc261460d85e6 0x130e20185a885e7 0x79411f804f046d 0x6433f45a985e2)) (q (w 0x19fe0d181d48ce3 0x71404180bf0e61 0x1b1c0e840838012 0xc3c19146938346) (w 0x1c5600285f08d4b 0x71c0e7473181c6 0x1d4e11f84e8839f 0xdea3afc23f09a5))) (q (q (w 0x186c185437b83b2 0x1d8e04e81648ec3 0x62a10fc21f0421 0x67c0ea476582da) (w 0xfe61fc838e8ecf 0xd4a3b4c0190319 0x2fc342435386f6 0x1dae07e874086f7)) (q (w 0xd523b6c0410ccd 0x15fa1aac3330912 0x37a3b7c56f067a 0x1dce02d87718182) (w 0x123a3bac05901c1 0x123e0ed81dd04ea 0xb21adc35b0689 0xd241e947778072))))) (q (q (q (q (w 0xf4c0b7818a8ef3 0x1df60de84b88ef7 0x1dfe2b5833d0af9 0x1e062b3833d0ae5) (w 0x3821c9c3930671 0xec42a5478380b6 0xa40c445478a8e 0xe34116845c8053)) (q (w 0x1e16172861688bb 0x1302123c24706e5 0x1fc02244238846 0x1da203fc0cf019a) (w 0x8041eb40cd8036 0xd4c07d40cf8406 0x100431e84b88403 0x1da60b1817e86a7))) (q (q (w 0x2a3c3c30b0bed 0xd2434b47898142 0x1e3621d85ae8f17 0x3e43a3860302f9) (w 0x121a301c163061e 0x4341a3821704da 0xd841ce839b03ea 0x180c09c8323064e)) (q (w 0x166c2e0830f0232 0x10fc24f8443091a 0x43607c816302fa 0x51210bc1a30d6d) (w 0x190a191c0f10222 0x5d41fd43278c3e 0x14ac086856c868f 0x14ec2b9819b0d2e)))) (q (q (q (w 0x64418e837f0afa 0x153c3018522821b 0x1a5c2a885550a62 0x146c0c8831d0336) (w 0x3a407384d0891b 0x35401c804a8afb 0x56424640d581b2 0x10242cb436786ce)) (q (w 0xd1c1b381d2891b 0xd1e1ec83dd07b6 0xbea1b3c1cb07f1 0x1be21fcc2af0812) (w 0x13fc27784f901f2 0x111c23b83f909e2 0x43420483ff099a 0x64417b85f70a36))) (q (q (w 0x4e42c286f8821b 0x15742ad811901f2 0x14742b085250a66 0x1a5c0d0810d0ba6) (w 0x5340ac82390336 0xb541fb838f071a 0x85c0c88367068e 0xf641ed831d07ba)) (q (w 0x4e621a81b0821b 0xffa086c10d0d6d 0x1e341ff43478dee 0xe3e00c80dc86cf) (w 0xaa0b0c1610305 0x159a033c20500ce 0x16bc29383f981f2 0xfd43a14435827a)))))))) (q (q (q (q (q (q (q (w 0xda43a343f5860e 0x16160ab81d289df 0x174e201824108a9 0x1a3a16bc2d70855) (w 0xb6416b46038486 0xe141e183ee85af 0xf0e05f85ca85b3 0x7ba2e5c05901bd)) (q (w 0x122624483390dfe 0xf5230fc0c108b1 0x8f42cb468f859a 0xc1c170873c8def) (w 0x35c165830b0dff 0x92416d86508e87 0xf522a0c5f70a82 0x1e3e1dd878d8346))) (q (q (w 0x1b8a2a0c4030a81 0x1d5c31847918346 0x2d400b82088f27 0x5e0b88177016e) (w 0x1a32104c26d076d 0xb1c39e467d8cfa 0x11323cac3070612 0x8a40ef479782c6)) (q (w 0x5f22f2c3910bca 0x2ba0bec19301e6 0x44c08b80f701e6 0x181608c86048f33) (w 0xc2418582e50c35 0x1e760a684408f37 0x8261cd82090739 0xca0e7c14d039d)))) (q (q (q (w 0x94c184479f8322 0x179613b85e48f43 0x1a3a3d1c1c70cc9 0x4640d6468f834a) (w 0x1b7e3ad86de8f4b 0x6260b681710311 0x9343adc61b060d 0x94416f47a78612)) (q (w 0x1e6a3d3c6bd0f4e 0x4e23d4c2e10496 0x5c0c341398232 0x56400f401782da) (w 0x4ea0c3c19f0692 0x7942fe47ab809e 0xbf415184e68bfb 0x1d7c35846d38da6))) (q (q (w 0x1d4c358475f8a2e 0x1b4c3af82db0afe 0x8fc11e84e28d63 0x3e40f2859c8da7) (w 0x3e421c870a8ea7 0xf5e1a483d68873 0xfb41f8821b06e9 0x2e601580b88437)) (q (w 0xe221bac5f50ae5 0x79432445f58daa 0xc9607c83248ebf 0xf4a3d6c0c10015) (w 0x96c03643bb8776 0x1a9607c86a480db 0xc922d4c5a909ad 0x4642b847af867a))))) (q (q (q (q (w 0x150426c47b18a72 0x13662a2850b0a96 0x15a22a0c19b03a1 0xabc26847b383ca) (w 0xbf417f823f09ce 0x13ac07584d28f6b 0x16543da44d38afa 0xbdc39b86308afb)) (q (w 0x1ed616d85168b2b 0x1ede2bd82db0a25 0x1ee628182a50a95 0x136a3dac7b50afd) (w 0x3ac27a47bb809e 0x39c28947bd89b6 0x1efe179851389fa 0x152c2a4854707e1))) (q (q (w 0x18fc1c083c48a8f 0xed21c0c4c90b12 0x1c6439043b584e2 0x115c32d454989b6) (w 0xeb222bc3a10752 0xcc238cc3d30656 0x1d42390c291079a 0xe7c390828f065a)) (q (w 0x115c0c5874b0e32 0x6141478338873f 0xe8c32d83d30d3a 0x61622b839f074e) (w 0x15da1cfc19f0ef5 0x15d21d1c57b0c5e 0x1a9a1d3c53d0232 0x15e222bc08503c2)))) (q (q (q (w 0x13942c543a38746 0x162e273859909c6 0xcf42ccc58d0bd5 0x6160cf81848bd7) (w 0x133423b838105f5 0x90c12283b48703 0x1234318859f095a 0x1452121c33d0b1a)) (q (w 0x18c21dac51706a6 0x11240cc448d8f6a 0xf141a0834305ae 0x18bc2c68381095a) (w 0x13f427f85010762 0x24c0b241998a06 0x5962fa83868127 0x183216bc3490ea1))) (q (q (w 0x9243db43818f6a 0x12b431885970b16 0xa8c26c42498b1a 0x9261e082f70492) (w 0x61435183b9059d 0x6161ef82d70ef2 0x112605281670315 0x136617b87370f25)) (q (w 0x61422486e309a6 0x59c00f418585ee 0x1c020c2c1850266 0x112600280cd0192) (w 0x7f430383630d81 0x9e405282cf019e 0xb5c1a48779073e 0x1cdc269857c83fb)))))) (q (q (q (q (q (w 0xf9417b81fd0dc6 0xa6c2ca4185830a 0x1b8c0b784d30cb6 0x5be0c28133003e) (w 0x63408287630891 0x1b8c26984d9014a 0x19cc0c2813302de 0xa942a241058266)) (q (w 0x13cc2a9416f89fa 0x4820c6c1bd030b 0x4cc33941218b46 0x9e6066800a83fb) (w 0x1e2406e80e10182 0xb3a16bc61f0cba 0xf4c38c8273069a 0xbca1b1c1670d42))) (q (q (w 0x136428982f70e6e 0x2941b182f70eae 0x6240bc801f0316 0x7440ea815b02ce) (w 0x41416b82f70266 0x2c080870486c7 0x10e02a8042873f 0x2a224c0a10cd5)) (q (w 0xdec22484d98c3e 0x14561d8859e8a03 0x1b0a280c5010209 0x774005837d0086) (w 0x2941a6832b059e 0x1d9400f83d507a6 0x4840b6818902f2 0x112435481d502b6)))) (q (q (q (w 0xed428c401f8ec6 0x1d5c0cc863101ce 0x1d9405282f70e6e 0x7440ea81b902b6) (w 0xd8c280801f02f6 0x7e09982f7020a 0x742021c7bf0c61 0x2a082c097002e)) (q (w 0x374070803b0ec6 0x25c082817b8b4a 0xeac19a401f803e 0xb3e01d805e8333) (w 0x7a195c03b0191 0xb3c070401f8336 0xd3605282cf81ba 0x19a1b1c04f09cd))) (q (q (w 0xbd43854067802a 0xed620186028757 0x123a224c1710ec9 0x5c400b448f84e6) (w 0xbd617a8752802f 0x592178c2f10d61 0x39403f41658802 0x1156201845480ff)) (q (w 0x1cb2280c0c70015 0x7e00f85458336 0x1ba22bec15d03a5 0x7a2c5c671003a) (w 0x3ac278401f8d6e 0x66c00f459589ae 0x2ec34a85ae803f 0x168e0cd86b68b2f))))) (q (q (q (q (w 0x9e22fac1550b5d 0x374070803b0ec6 0xda42ae4279814a 0xf1436a83ee8c07) (w 0xd4c2c485c705ba 0xec40de84c90936 0xecc0cb82468b13 0xf141e583850712)) (q (w 0x4160ce8104832f 0x1532123c763073d 0x194c168439f803e 0x189412b86078616) (w 0x197623085368ca7 0x13d2297c74d0a5d 0x4cc2be46958552 0x4cc0cd86728afb))) (q (q (w 0x25c0ce817a8d3b 0x12640b2855282f7 0x9ac2ac85570996 0x1ce4303823903be) (w 0x1a740bd86250dc6 0x66c1cf81d5029a 0x540bd802a82cb 0x25c3ae85c501c2)) (q (w 0x87412e81e682f7 0xa1c144803103ea 0x11bc00583c507de 0x132413584ad0976) (w 0xb5418382d10b1a 0xec4042809d06a6 0x112439c85590d2a 0x38204ec5570372)))) (q (q (q (w 0x14fa050c0a1019a 0x2840bd86e3013a 0x15541cf81650a82 0x18bc3b7409d8336) (w 0xb2c18540a18b32 0xc1c163868c819b 0x8bc1c4855282cb 0x170429f813d0512)) (q (w 0x1324265849308de 0x214078814d0b1a 0xf5414d833b0316 0x5b40bc83d30312) (w 0x2740cf81d50d52 0x5e40c383d282f7 0x5ec0c3c19f02da 0x2740cf86a903aa))) (q (q (w 0xa240f2854e813b 0x2762d1809c82f7 0xda427781530e39 0x62612083aa82a7) (w 0x14c20c5c2410985 0x7d604e81e787c2 0xffc35a81190aa1 0x72c0a681b903ea)) (q (w 0x110404e83df0a82 0xdc42c38598813b 0x876302855083eb 0x15842af85150ab5) (w 0x2843bf422f8aca 0xaa427c40a18b32 0x1d24272426b8a86 0xb1e19e859f0b1a))))))) (q (q (q (q (q (q (w 0x13ac27f877d0a05 0x142c0de85468597 0xb5416582a90a96 0x12ec1c48239060a) (w 0xa6c19e858d0926 0x11d41c085788597 0x8042f143058b1a 0x8bc26982488403)) (q (w 0x158c2698304845f 0x8be3ab8157045e 0x5a124c5df0a81 0x4141174017812e) (w 0x25e22081570492 0x25c082c19b0dc5 0x12e204bc09d0a36 0xc1c2bb857b05aa))) (q (q (w 0x154a117c29b0596 0x146c0a68157058e 0x162429a42c7813a 0x15bc2b585690a22) (w 0x27428d8249058e 0x1d342a342c78a8a 0xa6c18382d5045e 0x25c163826b0c7a)) (q (w 0x66c0e881b9029a 0x2742a2851b0492 0x66c0e881c50aae 0x7440ab8016812f) (w 0x25c04e851b033a 0x25e05083a2802f 0x110200bc0170881 0x8be28d80a182b2)))) (q (q (q (w 0x65a00bc09d002e 0x13dc24984ad0b0e 0x16342b2855f09ba 0x146c0ab87370c62) (w 0x7540a6809d0eae 0x7d431d8510832f 0x1d5c0cb81910bd6 0x65c2468562832f)) (q (w 0x15ba0cbc1050eae 0x65c2bf85650486 0x154c3ab8017072a 0x90e0ab8440832f) (w 0x6440fa42c789a6 0xe140a681d50ac6 0x124c2ae858706d2 0x41416341f58b1a))) (q (q (w 0x41604e851b03ea 0x64427482d70a31 0x140c2f585ad01ce 0x4142bf85650ade) (w 0x5c2c6847507be 0x138a082c1970eae 0x13f42af80eb0486 0x27428d8197020a)) (q (w 0xeb42478266820b 0x55c3b1817902ce 0xf7c18c81d503a2 0x41400b809d0a36) (w 0x64437141058336 0x7d607e86de832f 0x76c05c42498492 0x26c1d682670db6))))) (q (q (q (q (w 0x5e40b381770126 0x6740ea815703a2 0xf7c1248319020a 0x5c04e83e10a36) (w 0x146c0ac82008127 0x5c04983df013a 0x146c0ac81f48137 0xf7c04e809b07c2)) (q (w 0x5e13c80170126 0x24e2b4815509bd 0xfbc10a82710b7d 0x5a04dc1bd0da2) (w 0x57c1d640178336 0x2e612b830a813b 0x17c2082c1550315 0x5d41d641678076))) (q (q (w 0x1c5c0b48299065e 0xec0b3800b04ca 0x59e05280dd01c2 0x7b43a28199031d) (w 0x2c338868b0202 0xdec06e80c101c2 0x9e40b380a504f2 0x5a60cd82788203)) (q (w 0x5a0c5c30f0ebd 0x8f41d540178b46 0x76c13981f08333 0x1bb20cec6ed04d2) (w 0x9dc2c841db80fa 0x1b612e806c83e3 0x190c14b826103d5 0x63a0f5c5f70c2e)))) (q (q (q (w 0x38400d86710752 0x3820fac4b1014e 0x162a100c4b1014e 0x7d41008249800e) (w 0x191a053c4b1014e 0x29425841f58772 0xea43c1843c8403 0x80437682650016)) (q (w 0x1a12100c0a70962 0x294376819d00fa 0x67605382010962 0xe42100c3090bed) (w 0xfdc34342678c6e 0x136a138c5f705be 0x4841b242738482 0x1bd407e82ed07ca))) (q (q (w 0x8a414c800b0e2e 0xafc01d860f05be 0x37407082b90c2e 0x29405385f70616) (w 0xb1e100819d0962 0xec00586f50201 0x29c16380dd01c2 0x4060ce84b1014a)) (q (w 0xb2e03e803b0015 0x12c216bc0dd01c2 0x404176c5f70d22 0xea4196818e860b) (w 0x59a0c7c295052e 0x63c30b827905ca 0xb1c1ef83e1081a 0x12c4052830504e2)))))) (q (q (q (q (q (w 0x406080819d0bee 0xec07e87170015 0x1cf406e80e1069a 0x40405385f70566) (w 0xb5a0b3c19d014a 0xc1c2fb40a7814e 0x12c40b38306831f 0x29c30841678bee)) (q (w 0x4040b384b1014a 0x2140c88768814f 0x59e2c787688203 0x14ec2bc804f0209) (w 0x15fc2b984e70a3e 0x6000871a833b 0x34a138c0a30cd5 0xcda13cc0c10092))) (q (q (w 0x28c0f680e10036 0xb1e05385228037 0x9240f684b30049 0xa3c16742d78146) (w 0x56401782d70de2 0x8a405386150d06 0xfc40dc81d30c2e 0xa6c1e484af0b8e)) (q (w 0xb5415e84f5032a 0x155c16f87090ab2 0x17dc10083fd058e 0xc161b4855085af) (w 0xfb416b832d8aa6 0x1bd425782690b8e 0x1c2418e83e50792 0xb54159829b07fa)))) (q (q (q (w 0xaf427a8557032a 0xb1c2fb82df0ab2 0x108401342d78402 0x2141fe83cb096e) (w 0x6540028031059e 0x1c04f82ce869b 0xdee05180dc86e3 0xdc61b880c90016)) (q (w 0x56c19d84db069a 0xa6c2f2838d02b2 0x84c16382bd09ea 0x185c172850d0452) (w 0x107c01343818bee 0xcdc0788181088a 0x1822013c50d0676 0xd3425b814b088e))) (q (q (w 0xe7e0ca83fd0796 0xe8e19e80270a9d 0x384042828f073e 0x65414d80410076) (w 0x14342fb86170426 0xe7e01884db0aa6 0x21414783a30699 0xc41cf80dd085a)) (q (w 0x185c10981950536 0x136c2a9850d0bee 0x171c18283ec869b 0x154c1fe83c9095e) (w 0xfcc211807e860b 0xff436480ef037e 0x10740df84bc80ff 0x1fc00086c901de))))) (q (q (q (q (w 0xff41a183410856 0x1542000c3b3032a 0x12d424c82730cf6 0x1fe2a983fd0796) (w 0x27c06e80bb0001 0xcf42a7801b0016 0x136c1a6807f0676 0x14342fb86170426)) (q (w 0xa6c0ca83050aa6 0x6fe22585308003 0x1dd405d851b0aa2 0x9c4005809f01ba) (w 0xe042a98001005a 0x13d416a82d707c2 0xb7c2ac8557057a 0x185c172850d0456))) (q (q (w 0x8ae10082c70bee 0x171c1f881bd0a61 0xf8c38483c9095e 0xa6c1fe822b07be) (w 0x13d42ab819505aa 0x143416f8559057a 0xb1c2fb861705ca 0x80625887870402)) (q (w 0xc2a115c09f0d59 0x12c42fb82010572 0x76405181ea8403 0xf540b583ac83d7) (w 0x1482139c3b904c2 0xb1e29385070bd2 0x17dc18582bb0961 0x2742e842018402)))) (q (q (q (w 0x52c0de80f1065e 0x31c02083e50a62 0x148c216805b0176 0x143416f8559014e) (w 0xa442c8827b0dae 0x184404f800b010a 0x12c419381df04ea 0x80411185f70606)) (q (w 0xb5e0278138813b 0xdbc0984305837a 0x10cc21880af008a 0xc1405e804f0b5e) (w 0x148c30c80f701e6 0x46428681bd014e 0x6542ac85510f3a 0x136c2ab80a70a46))) (q (q (w 0x13d410085f704a6 0x1a5c1c58440808b 0x11429883e1063a 0x2142c886d705be) (w 0x2c01880a70d02 0x77c13a8611013e 0x17dc18184b1064e 0x27428d82010446)) (q (w 0x2ec06381be808b 0x11412b855308b2 0xb7c2ac82d50aa2 0x27c00586d70a1a) (w 0xc9c0ef82750c22 0x88c2fb83030962 0x11604e851b0402 0x4642a786330c31))))))))) (q (q (q (q (q (q (q (q (w 0x93c2a9841502aa 0x2142fb825109b6 0x65410084b10b62 0x1ce204ec0a70a46) (w 0x146c02d83d90ee2 0x14c400584f5013a 0x7ac1f0822b056e 0x12c4022860b03f6)) (q (w 0x88c2fb83030aa2 0x14c2022c5570402 0x12542e3818d0e5e 0x154c19680550706) (w 0x193419d800b04ae 0x184432783d1013e 0x1564286827504f6 0xb7c36b81df064e))) (q (q (w 0xb542a8823907fa 0x80411185f70606 0xa4204ec4b1008a 0x80c0fd83d10742) (w 0x11404e860b017b 0x12c410085f70606 0x17fc08a85be808b 0x12c437780dd0176)) (q (w 0xa3c013409d837a 0xa6c0538523010a 0x1cf426d86170426 0x17dc10084b10566) (w 0xc4c04e80310cb2 0xd041a185c90852 0x32c000807f05ba 0x185c1098531065a)))) (q (q (q (w 0x154414d84970a9e 0x29c29181950472 0xc1c159873d0aa6 0x17dc10084b1008a) (w 0x2c362801a8003 0x143413c80d3017e 0x125c113854f0002 0xf84183829b0c2e)) (q (w 0x80411c85f7032a 0x155c05385230962 0x154402282ed0aa6 0xaf41834001872a) (w 0x17dc000801b89ea 0x602285590962 0x12641f7866108c1 0xf2425784b50b8e))) (q (q (w 0xff40ca818f0536 0x29c29182010472 0x37412482ca804f 0xaf404c86810b66) (w 0x4384802709ea 0x12c42fb8559065a 0x11417685530aae 0x1b6422040018aa2)) (q (w 0xa3c070874f0666 0x9e10080a70c96 0x1da432484570739 0x18e42e18481093a) (w 0x9c2a7833d061e 0xa6c1ee853102c6 0xf6418e8555060e 0x12c41008239032a))))) (q (q (q (q (w 0x154c2ab80a70a46 0x42a8804505da 0x12c42fb801b0bee 0x1bbc2584001808a) (w 0x11e4130864e8037 0xaec18340278576 0x12c42fb800100ff 0x9ec1d64001808a)) (q (w 0x2a4070404584ea 0x28c372409d8c4e 0x4c604a80e08153 0x18020c6c3df0001) (w 0x111c20c87690cee 0x6f42aa84b90982 0x156416a850d031a 0x182a0dfc0a70a46))) (q (q (w 0x6540df86d7031a 0x12c429185570a62 0x13d410085f7014e 0x16f405d81ae837f) (w 0x5fc02a843f01be 0x1934042801b04ae 0x9d40de864f0c22 0x1b5c0ef86fd0a1a)) (q (w 0x188430581630d76 0x148c298818d0aaa 0xc0c05385590962 0x6fc10082230bee) (w 0x168405d85fa8037 0xe6c042830d01ba 0x111c20c849d0ed2 0xacc1e484b7095a)))) (q (q (q (w 0x1c240b1818f0536 0x155c0ca818d0aaa 0x410085f707fa 0x148c25884f50036) (w 0x12c403f8531014e 0x41f1801b0bee 0x1a0412480b08037 0x38401d818d057a)) (q (w 0x17dc258809901ba 0x600083db0036 0x1ca4064809f04c5 0x1fe37580e08037) (w 0x1fc06d85b103bd 0x88c00d82e1017e 0x240ac86668037 0x42c640a78082))) (q (q (w 0x15cc1b181388163 0x16ec3cc8180817f 0x426484bf043a 0x149c16b84d48273) (w 0x15d416b84e8831b 0x2fc0c681390802 0x6a43dd813a831f 0x426585ab0b82)) (q (w 0x16f416385d48353 0x94c1bf849b0352 0x6f428b41a98002 0x15640c781a90802) (w 0x29c28d879d04a6 0x13ea053c0c10176 0x10040ca84bf0232 0x146c05f818d0ab2)))))) (q (q (q (q (q (w 0x7440a681590372 0x94c053819103aa 0x199a053c0010176 0x112c28b40bf82ae) (w 0x6362b9857f0af2 0x149c283844b0a51 0x10042bd418f8a5a 0x6ec05741a9880e)) (q (w 0x4e42d5818101e6 0x4e600084c90b76 0x13ec27e844b09d5 0x8dc0298139032a) (w 0x6a426585b70ab2 0x2fc28d818d031e 0x78429880a704ae 0x9d404280a50522))) (q (q (w 0xbbc39480e10b66 0xc406080410076 0xf6416a801b0012 0x8e405d83e107be) (w 0x6e000830b0446 0xf44148832904e5 0xfd413a802703ea 0x6c05e86d703be)) (q (w 0x37200dc30b0446 0x1542018c01b0dde 0x16bc2a84041830a 0x411b84690876) (w 0x100423240a78472 0x1564053853b046e 0x11419480fb029a 0x164414881e10102)))) (q (q (q (w 0x13413a851b004e 0x1ca4216823904ae 0xbbc185861301be 0x11641f083df07b2) (w 0x9e000801b0062 0x6e402085f90a59 0x24c0ea81d30322 0x19743d84041829a)) (q (w 0x1042ac813b086a 0x16ec2e384990b82 0x6a4264849b0996 0x2f4000851b033a) (w 0x7ec14883a50662 0x29412582570406 0x10b40268239010a 0x1dc4172830b01ba))) (q (q (w 0xc422c802705c2 0xf7c1ec82d50036 0x6414b401b87c2 0x100c2bc4027803a) (w 0x9c3d640318802 0x1a0407080dd04ca 0x3ac32840418132 0x157427084fb047e)) (q (w 0x1eec1b340458002 0x175c0208001008a 0x6c17583df05aa 0xe843c6404187b2) (w 0x146c020865f03fe 0x18dc1c8814d02b2 0x1061ef83d9081a 0xf7c020815b04cd))))) (q (q (q (q (w 0x198c14a404187b2 0xba412a82750c3e 0xbac05480410446 0x1102020c3d90036) (w 0x134082404582b6 0x1dc426e80938a36 0x2c060861f085a 0x1b4a052c55f0aba)) (q (w 0x294202865109b2 0x41ef822b0152 0x29e1ec82eb05aa 0x138c04c80eb09f9) (w 0x2c060861f01ba 0x2fe33084f2817b 0xda424984bb070e 0x10b404984da81f7))) (q (q (w 0x2c060861f0ee2 0x3ac27d40938152 0x187c06e84e10132 0x2f4049800b0182) (w 0xf7c11580a9014a 0x24e1ec82eb014e 0x10404983d90ab1 0x6e1f085310036)) (q (w 0x13d429181950b31 0x155a020c0010aae 0x5a42ac80410802 0xaec15e840d0676) (w 0xa6c1ef83d90606 0xf3c16940418036 0x88c20686e30d5e 0x10417582e903b2)))) (q (q (q (w 0x6c13b83df07b2 0x14341b484c68083 0x156400080310aa6 0xaec15c86d70aa2) (w 0xf64020854d05aa 0xb4a020c01b07be 0xbac17b86af0f22 0x10417b82e903b2)) (q (w 0x6e00d827707b2 0x79a020c0bf08c1 0x3e4387401b8036 0x88c37340938002) (w 0x29e128830a814b 0x1942054c1a90afd 0x180c2af40bd8002 0x41611e8552817f))) (q (q (w 0x154a09cc16b03a1 0x15720b4c557080e 0x146c08c83750812 0x10242a64185834e) (w 0xae416f418d8aae 0xc601880a8831f 0x2a626f80f909a9 0x920cec001086d)) (q (w 0x2fc2b2402583da 0x69e13a81f0817f 0x13220d7c27b082d 0x2c423a41bb8002) (w 0x16440d38078837f 0x1e140f440798036 0x414241a78dae 0x7a6000830083cf))))))) (q (q (q (q (q (q (w 0xbfa0f5c00105f9 0x417d41f18002 0x806000828883eb 0xa1a101c0010515) (w 0x411a421d8002 0x8de0008236846b 0x18ba12ac0010c61 0x42d542618002)) (q (w 0x99e000864084c7 0xffa139c0010b25 0x424d42758002 0xa1600084cc84f3) (w 0x32143c0010995 0x40d9400d8002 0x86600082188367 0x1672144c0010955))) (q (q (w 0x431f428b8002 0xa460008352851f 0x174a15bc0010899 0x430242c78002) (w 0xb4e00084548597 0x10e216bc001068d 0x425f42e58002 0xbae000879685d3)) (q (w 0x25a00fc001003d 0x42f540978002 0x5ee000817a85db 0x166217dc0010a91) (w 0x402142fd8002 0x5e00080168087 0x1cfa000c0010ded 0x7440e083e50242)))) (q (q (q (w 0x5641c68655079e 0xb242f2860f0452 0x1af418583090c36 0xb140d183be8593) (w 0x802164c2c90496 0xa3431142ff88e2 0x56428d43018db6 0xc9e3c782c8860b)) (q (w 0x1b6c1468007059d 0x5640e8816d075a 0xf341e781d502b6 0xf7c32f840d0632) (w 0xc0c15d82c907b2 0xb920b6c67d064e 0xeac29f42c9809e 0xc9429143278a9e))) (q (q (w 0x922194c54f0a7e 0x78411b42498032 0x1794185432d866e 0xcc637d8350865f) (w 0x3721a0c10f06b5 0x6fc0fa43478d96 0x1db20dfc4090546 0x4640d940098012)) (q (w 0x89611280e283eb 0x6c21a6c45d01b1 0x1a7a094c12f0252 0x16e434f40a7814e) (w 0xd4e24c8286825f 0xa1a101c4710405 0xcbc3d0435b8b6e 0xe3c370436784a6))))) (q (q (q (q (w 0x1b5c0b243818186 0x5c4363438f8eba 0xe8e0d183ba873f 0x1a5a169c23d05a5) (w 0x9ca1d2c3e3063a 0x70435c4273832a 0xa74150845e8753 0x101416d80bc853b)) (q (w 0xefe083814a8777 0xbfe0f282ff0509 0xe921e4c05d0de5 0x67409e43a587c2) (w 0x6ce0b181b2833b 0xf2e268819509cd 0x1d6a01fc03f043d 0xe2210fc6d701ae))) (q (q (w 0x11c2a8435386a6 0x5be0b7855e808f 0x157a1e6c47102f5 0x14721e7c6d30e22) (w 0x55c0ea43d389da 0x5be11e816e87cb 0xdd40c284090a65 0xdd61208236830b)) (q (w 0x8020fcc1f90681 0x66c01443418116 0x2960ec80a48053 0x25a07dc40301f5) (w 0x68c01840978352 0x6a620382ec8337 0x25a000c40b0001 0x13c1d540978782)))) (q (q (q (w 0x155c200855885db 0x13a420084e687db 0x14ec200853c87df 0x168c1f6801687e3) (w 0x1aa40bc8740802f 0x168c201855887eb 0x83c3bb43fd8aa6 0x177402680df048e)) (q (w 0x1dac33982c5040e 0x196c1cf80290e82 0x1aa40cf81d502f2 0x1dac28d819d002e) (w 0x1aa401480f102f2 0x5c0cf81d5029a 0x1d9c00b419d87fa 0x67e0cf83f4841f))) (q (q (w 0x5a0c4c35b0311 0x7c2a6419f833e 0x67c07e851b07fa 0x1aa200fc19d0052) (w 0x7c00b820f030e 0xa601f873e803f 0xfe0f482a509e9 0x1afa07ec1e503cd)) (q (w 0x6ba0c3c2770b06 0x8f429c419d84ee 0x25400a80e0833f 0x1e6c128821e802b) (w 0x78c30b86fe835f 0xfdc20640d781ae 0x61c34d41e7871a 0x55417241878692)))))) (q (q (q (q (q (w 0xb341eb4155809e 0x87e08c82e8841f 0x153a109c21303ad 0x155c2a8853f0316) (w 0x45c0288092848f 0x586046816080a3 0x94629b830f0a69 0xb1615b879905d1)) (q (w 0xc2a10ec4710439 0x1ec1d6435b8576 0x38401d80c904ca 0x198c1c9407b81ba) (w 0xce40a58021023a 0x17404a87308043 0x1640838148823b 0x526003801f02ae))) (q (q (w 0xf42132c4630e19 0x9ee183872904f6 0x3421c6c0ff0e69 0x1a2413140d182e6) (w 0x4ec09e8799058a 0x6021fac2750876 0x7540dc8191058a 0xfd40a682c583a6)) (q (w 0xb121fac275088e 0xc22162c275088e 0x1c1c1a3432f865e 0xfde0ca8180868f) (w 0xd021ddc23d0775 0x6540d443418552 0x996132837487fb 0x15521ffc1bd0521)))) (q (q (q (w 0x182c12b440787c2 0x6f415b42238446 0xc8c0d644098806 0x1c7c00543238df2) (w 0x1036138861f0817 0x155a20ac3df0aa9 0x107610084f50552 0x61220fc0050725)) (q (w 0x63c3484185842e 0xf642aa4421825e 0x14cc20283a687b3 0x154408c8133030a) (w 0x1c0c00c805e830b 0x108e00f80dd01be 0xf742a881190a61 0x12cc33880248863))) (q (q (w 0x185415f85cf0146 0xbc0e8816b036e 0x8a41c8815b0382 0xf8430b824b0d22) (w 0xaf415c82b30062 0x9621881110576 0x1994168820703cd 0xc418182770382)) (q (w 0xbe01284310752 0x14ac1b182e50ad9 0x14b4164856e82d7 0xfbc1d2816b0802) (w 0x66c11c82530716 0x7440a683090346 0x4cc00f81c10882 0x10c4012853f005e))))) (q (q (q (q (w 0x10c40b683ec804b 0x5ae0c38078805f 0xbc018819b085d 0x1762012c431004a) (w 0x5b429c402f834a 0x941d383f10806 0x962a881190862 0x6141d483dd0bad)) (q (w 0x10142b74025804a 0x101429641858ab6 0x14f20cdc01f0a4a 0xf520f3c533080a) (w 0x1be213bc3a10d56 0x17042dd85a70c8a 0x58c0d68451089e 0x19bc0c042b981f2))) (q (q (w 0x113c2e085bb027e 0x17b40c0413f88a2 0x37406f8085009a 0x64409f81b10176) (w 0x7040f380f903aa 0x4fe012819b0372 0xd3c13b828d00f5 0x7141cf878f075a)) (q (w 0x155409f81cb02f2 0x175c04080250572 0xc7c18c81b90336 0xc0203dc1c103ce) (w 0x5e43c783ad0586 0x1ec0d282b90aaa 0xc7c18c81c103ce 0x66c2eb8081004a)))) (q (q (q (w 0xd241cf40258372 0x962eb8025030a 0x5b401286b90bad 0x1ee00f8522804b) (w 0x632012c02507d9 0x37a040c025042e 0xe2c0e9413f8192 0xb7a0bcc025021a)) (q (w 0x204086830b040e 0x5e4184802502f2 0x9601281c70102 0x2062ac84030aa5) (w 0x436012821702d1 0x20205cc6130171 0x4fa012c10d004a 0xa6c13d410d8c4e))) (q (q (w 0x1ea419482010676 0x111433e859b08e2 0x3e40f281830886 0x14fc045802507b6) (w 0x15540b1854f003e 0x7c291802507be 0x4fe01283e30a62 0x941a483770d35)) (q (w 0xc1a09fc13f02f3 0x4fc15d85b900f2 0x941ed808102f2 0x5b41ed85da827f) (w 0x9209fc025027e 0x4fc1f6416d87b6 0x5e60ad8366827f 0xfb209fc16d027d)))))))) (q (q (q (q (q (q (q (w 0x4fe09f802f02da 0x4fc2ac84050a99 0xf6c2eb416d842e 0x9609f816d004a) (w 0x146c0e9815902d1 0xd8209fc6b9004a 0x4fa0b4c11b041a 0x284018413f838e)) (q (w 0xc6012851b027e 0x9428d81590101 0x19fc0184025827e 0xc617f8025804a) (w 0x1e52040c24102a9 0x1043dc413f8036 0x55602683268083 0xd4a0b6c0250509))) (q (q (w 0x89c06a4181804a 0x3560b9817101b2 0x15520b8c7810ae1 0xe5418e4185862e) (w 0x66e1ca8268831b 0x7aa0d8c02503d1 0x941e241cb804a 0x7a601283c683cf)) (q (w 0xe0a0f5c025070d 0x941f94201804a 0x9a60128384840f 0x15520f8c02503e1) (w 0x941c442778772 0xa161ca831a84f7 0x98a12ac02504a9 0x941334263804a)))) (q (q (q (w 0x2c601280b084cf 0x6ea13ac02504e9 0x9413c41bb804a 0xa1e012828684f3) (w 0xafa146c3950c15 0x9414542b9872a 0xafe012870c8517 0x2f2161c39509c9)) (q (w 0x9414740bd804a 0xade01282b6851f 0xb5a164c0250595 0x9410d42cb804a) (w 0xb4601282e88437 0xbd216bc02505e1 0x9417542df804a 0x25e1ca809685cb))) (q (q (w 0xbea04dc0250135 0x9417e42e9804a 0xbc601286d085d7 0x922021c0250085) (w 0x6c2aa4249872a 0x24e01280928037 0x6ca115c22b0aa9 0xe8c2aa41b3804a)) (q (w 0xfe012803e85eb 0x62217dc3950d65 0x940fa4189804a 0x9ce012827283eb) (w 0xb12028c02500a1 0x9410f42c5804a 0xbf601283f4843f 0x9920d3c395034d))))) (q (q (q (q (w 0x9416c4265804a 0x88e1ca8222804b 0x1c9209fc13f0aa9 0x28c00382250046) (w 0x1bd4005400780ba 0x1c06f805b0047 0x3140038500844b 0x47c1df4007844a)) (q (w 0x60208fc00500b6 0x58c1314181847a 0xb661518556844b 0xf7436f42ff8a9a) (w 0x1e8c27a430187b6 0x148c0b18263032a 0xf7429883d90aae 0xc5e042801f0607))) (q (q (w 0xa041ce861d0605 0x78414b853f04fe 0xc3c0d486490536 0x15440c683550a9e) (w 0x127c143859b0aa6 0xf6c1ec855704f2 0x1ea13fc191062e 0x64413f80f10df2)) (q (w 0x14c41ec8275088e 0x195c0fa427f87ba 0x9fe13f86b68607 0xc02181c0850605) (w 0xc0628d80f1029a 0x38c02c826509b5 0x78404280bb099e 0xeda071c5530a36)))) (q (q (q (w 0xe741368071094e 0xd6408d82658736 0xc0413480e30366 0xccc19c833b0606) (w 0x1be40bf80f10026 0x154c2a8818d07ce 0x111c0b1827f0782 0x127c143849904ea)) (q (w 0x14c41ed83d904f2 0x7e4134401387ba 0x11ac12f40e383d6 0x9b403884a3011e) (w 0xe6c1ce820904ca 0x46c08a80e306b2 0xa1c24c81630366 0xf9c32b8279093e))) (q (q (w 0xf7429883c10aa2 0xf6c1ec8085063e 0x73a071c191039e 0x19e40d6411b8322) (w 0x104c254820906b2 0xcec08d826906da 0x60c07881090666 0xf9c009819101c6)) (q (w 0xf042a98551031a 0x1064223816304fe 0x127c143849904ea 0x14c41ed83d904f2) (w 0x1d0413f401387ba 0x4c2a78047075e 0xf6c13c849f02c6 0x38e1ec83dd0a62)))))) (q (q (q (q (q (w 0xcc419082830a7d 0x14fa084c0850676 0x9640f082830532 0x84c236411b810a) (w 0x73e29f825f056a 0x73c04581a509e9 0xf4408d8321067e 0x6440bf80710212)) (q (w 0xe741d7826d01c6 0x4c2a7830f008e 0x9e4223859b093e 0xf640b18275050e) (w 0x14c41ed85530aa2 0x1ec13f83dd0027 0x14d43528520808f 0x9c426c40718a6e))) (q (q (w 0x14e4000853281c7 0x46e0b181f48213 0x3820bfc2710015 0xffa0e7c0a30492) (w 0x89c06941f585b6 0x19c09841df83be 0xc2c2f082050056 0x40a015c2cd034a)) (q (w 0x1842d74067803e 0x98c0b1853080c3 0x7e62ca85328263 0x148c045879f0261) (w 0x14fc27a801f07ba 0x1fc338800a840b 0x814173871f0336 0x1dc401b80d08337)))) (q (q (q (w 0x724019819b0182 0x654045813081a3 0x185c2ab853f07ba 0x148c27a80a70f4e) (w 0x13d2098c2e3003e 0x66e26d850d01ca 0x98a098c0d10262 0x148c0e381d10322)) (q (w 0x71e2848163003e 0x81629f83dd0116 0x6e405686830085 0x1641e982b705fa) (w 0x3840b180bb009a 0x1bd404f850901ba 0x2140e340ad81ce 0x15406f80e1018e))) (q (q (w 0x148c13880ad0016 0x39c10280e7003e 0x4c400f852305aa 0x13d4098854d01a2) (w 0x13dc072850e815b 0x4c405684d309ba 0x3a426b40ad81a2 0xaf434040d18a12)) (q (w 0x144c19d81808263 0x7440a6815b073e 0xeea0c0c1a30882 0x14f4284853901a2) (w 0x8160ca8260838f 0xc8a104c5590aae 0xcec15f421382c6 0x173c07f8020844f))))) (q (q (q (q (w 0xf8c06f80e1031a 0x3fe1f1818c8043 0x3fc1c9814303a5 0x146c01081c100ba) (w 0x6440dc82128043 0x50e101816c81ff 0x80e27a82090a45 0x3560b980d50699)) (q (w 0x7740ec86d70d19 0x9d421d87aa83b3 0x56c28d84dd0232 0x14cc2ae814d02b2) (w 0x84e04583f683bb 0x9260dc80bb043d 0x920eec1dd0881 0x7540e8814d0372))) (q (q (w 0x18b430b40258322 0x1e003851a84bf 0x37a132c1b90359 0x3e4109426d80be) (w 0xa0e00d830684ff 0x33c13b873d04ad 0x694347830b0c26 0x7c04e40cf859a)) (q (w 0xd61698034813b 0x14ca13bc4610afd 0x2fc2b2850f05e2 0x2a414584de817f) (w 0x86414e40a989c2 0xa060468281001a 0x43c1b584870689 0x872087c27b03d6)))) (q (q (q (w 0x9cc131816d072e 0x6fa0f5c1950116 0x6e40a0421d847e 0x58c05d81ad01be) (w 0xd02088c1110366 0xb920a0c4fd0f66 0x114269429d8372 0x1a0c06a81d0856b)) (q (w 0xbaa06ac415038a 0x103427383cb055e 0x3ac15a80d50676 0x35600d801f0a46) (w 0xbdc28287370085 0x1c7c07184da8087 0x39c07580d50086 0x1a0c1bc404387b2))) (q (q (w 0xfec1ed822d0096 0x5cc0ba849101b2 0xce05680330392 0x139c16182af04e5) (w 0x7c2918033081a 0x17ba019c04301d6 0x6cc093804b822e 0x16405d851b05ca)) (q (w 0x21c08580e101ba 0x1da437c80850112 0x146422383dd0a12 0x654130827505d6) (w 0xcc26985050a2e 0x7c29180e70086 0x1be405581828067 0xf9428d404382c6))))))) (q (q (q (q (q (q (w 0xb943448262810f 0x1e44019408982c6 0x2ac0c080328157 0x2b63c884d28157) (w 0x153427a80330156 0x29c0c7825e8067 0x12e089804a814f 0x2ae29d82050a79)) (q (w 0x4f407b80f30096 0x6c14d843b0276 0x1a4184830b04ea 0x18d40538441029a) (w 0x13406d806f00fa 0x148c06b810d0192 0x1a601984f5003e 0x1a406e809f02fd))) (q (q (w 0x1a4138802280d3 0x1a604485308047 0x93430b83070036 0xe439c8085005a) (w 0x29c07080bb018e 0x8c02a861f08b2 0x8e019801f0a46 0xb626b80e50a11)) (q (w 0x4cc348815d0589 0xb4044801b010a 0x30401d80e1010a 0x13d400f85230176) (w 0x66a06ac0330046 0x143206cc0230196 0x18a418482b303be 0x35406c801b060e)))) (q (q (q (w 0xf5c33940e38066 0x145c07c82bb0a22 0x111c0c881950086 0xb40b1827504c6) (w 0xb600f85230266 0x1b5a021c78501a5 0xc1c18580d3851a 0x364071802d0086)) (q (w 0x374042802309ea 0x35406f80370066 0x8c0998370805b 0x764242402d805a) (w 0x88a01bc1330c2e 0xc2c170801b0496 0xcc0168037060e 0x39428c402d8046))) (q (q (w 0x4cc242403789d2 0xda06cc02301ab 0x6dc0dc81c30522 0xb5401e826302be) (w 0x1a4400d80df010a 0x1406382cf0842 0x7c29181950266 0x38e1bd826c818f)) (q (w 0x74149829b04c1 0x1fc099805f01b6 0x38c06182b9006e 0x148c0ca86f50266) (w 0x1084348801b003e 0x8c27a80d9018e 0x139a00ec033005a 0x95a01bc51701ca))))) (q (q (q (q (w 0xc2c1ee82ef02d6 0xdc15d83070c26 0xcc016802309ea 0xf4395401d803a) (w 0x70c1c081d100be 0x4cc00e86e10186 0x2a00ec02d0046 0x8e3b9871f0792)) (q (w 0x66a016c0d30035 0x90c00e851b0046 0xc1a00ec01d0a36 0x54032403384be) (w 0x5dc05b80b50582 0x2642d9844103a2 0xa6200ac01d0342 0x37200ec29705f6))) (q (q (w 0xb418340378572 0x124021402d8c2e 0x1f409840438182 0x16cc06e803b0192) (w 0xdc14a403b8132 0x12605d829c806f 0x81a016c02d03c5 0x9a407782f90256)) (q (w 0xed4364842b0402 0xfa4100405f8766 0x79c02f8245037e 0x171c24984ad0326) (w 0xa8c13c80b105d6 0x1960ac867e80bf 0x3e00780110515 0x5ea008c0b108e9)))) (q (q (q (w 0x148c0dd808b08de 0x1fe000856880fb 0x82c006833f08bd 0x8f4190825d04b6) (w 0x79407e817b0b02 0x120c0b6847108ce 0x50a006c30f0376 0xcf402f406d80da)) (q (w 0xc54001847e80bf 0x2d6026814a8007 0x15fa05bc1ab0305 0x31e2b9857909de) (w 0x34e08a836f06b9 0x36608a812d06b9 0x36e0b8827b0ae1 0x7c40e581f70435))) (q (q (w 0x39614f82a681c7 0x19a2077c1ff07a1 0x3f62c8841704b2 0x33a085c1050361) (w 0x155a067c1a5041e 0x4361cd85590762 0xec40ca816708a5 0x44e2ab84f50ab2)) (q (w 0x53409a82650399 0x49e0f584f0822b 0x24e07c80b70125 0x17e00a805f0a7d) (w 0x84c29d40b78a7a 0x135a095c0f909e2 0x14ea040c5350102 0x14d429c84f107fa)))))) (q (q (q (q (q (w 0x45e08b81b2825b 0x6e406e810103a1 0x58c08d87a50176 0x4c63ac80dc8237) (w 0x2140e8804901b9 0x58c37c81830322 0x37c12481d28093 0x17cc165804d029a)) (q (w 0x4d608c82750876 0x36606c85970251 0x372094c0f90091 0x73c005809f03b6) (w 0x50e2058726827b 0x1220aec0590d9d 0x9d4223815f898a 0x5ae28d81678a62))) (q (q (w 0x4f600f813d023e 0x2f401f86af0e4d 0x124078815d079e 0x9d4223816d08ee) (w 0x4f41ed85310a7e 0x4f62a681670a36 0x7540e980ff0a61 0x9d420c844702b2)) (q (w 0x44a07fc13d02d6 0x2f2089c0850132 0x5ce0a1813d820a 0x73c29881130cb2) (w 0xa8c085411387b6 0x14fc00881758aae 0x116433940118226 0x98c04481910176)))) (q (q (q (w 0x5cc32c841b010a 0x58c223804901e2 0x44e0e7853104ea 0xfc39381a50dc5) (w 0x5ce08285530c1a 0x5ca0bbc48901c1 0x44c29f816d08ee 0x462a683db0022)) (q (w 0x15641d882ab01c5 0x11dc0a182550aae 0x38e05884bb02da 0x98c17481910465) (w 0x38c32c80850132 0x58c0b68477039e 0xf6c1ab837f0a62 0x4360b1810c81c7))) (q (q (w 0x12241c984730671 0x38c086830d0227 0x111c250804901e2 0xf6c13a81bb0a62) (w 0x1a4a071c0ff0022 0x38c2a641738692 0x4607f801102e6 0xa6c005809f0261)) (q (w 0x27e2a983c90002 0x10b404280bb0111 0x46c28d809f0cb2 0x9d420c84470a62) (w 0x3403f409f8aa2 0x14fc2a985570546 0x360088551013e 0x96419d82890731))))) (q (q (q (q (w 0x1fe1e080ef07a2 0x129403f83af00e5 0x7cc2e481d708d6 0xa6c137821501fa) (w 0x944084819f0c1a 0x12840b684770a72 0x9f413c848b0376 0x1c9c3b9814280e7)) (q (w 0x4306829b077a 0x154c1e4816d08ee 0x111c039811b0a36 0x154400682750832) (w 0x3c03640738022 0xa841408219041a 0x7942c081990c1a 0x14d429c8109033e))) (q (q (w 0x3e0b6847708ce 0x53402683ab021d 0x64405d81d501be 0xa8414087690112) (w 0x411e860d04de 0x111c0b6847708ce 0x154c058849304ea 0xf04039853f001e)) (q (w 0x15340088551001a 0x1240788354801b 0x3e13a8447031a 0x8dc02686dd01bd) (w 0xce40ae81e1079e 0x46c024851b01e2 0x5b4233818d0aa2 0x1b613a8419088e)))) (q (q (w 0x3600680110a62 0x146c07881590dbd 0x1544298811b0092 0x1ce13a8419088e) (w 0x1ca03fc11b0a61 0x1054006c00d0022 0x1ce00683d88023 0x16cc06080270285)) (q (w 0x1cdc20682e90b6a 0x11dc000860d0536 0x5d429f855302da 0x4f2000c16d08ee) (w 0x1cc00087910e4e 0x3e409a40018a9a 0xba2039c51b004f 0x4fc40d0d5e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1080987068353929248),(1,4206335084793312657414),(3,14429937710),(4,96768768565387),(6,1008908578830344224),(7,74962256307231703532265527),(8,1058469070217076768),(9,1139547611030044727),(10,1761313),(11,2031799),(13,14832820338),(14,968382781603332211),(15,183),(16,1040449174217056302),(17,14429839517),(18,114861530230044503286054969),(19,481941788937347119),(20,8707921675161204768911),(21,136904298406032),(22,123709488201885),(23,16711950489),(24,56630755123222),(25,123709823836305),(26,37783101264014815900590094),(27,995414279334314099),(29,1013428126141874329),(31,12987192428367037726752),(32,517290347319329674994868659468484341342288),(33,8302012232499696214155),(34,1974417),(35,2072816),(36,1396179110363324454),(37,2176927493522398003206),(40,463903200903553035),(47,37783396483986388672765985),(48,747748125482682656079890096145),(50,16712081583),(51,11678310534),(52,837732756300709910),(54,594281949540834658390943162423),(56,7261682063565781206096727329161263),(57,783685165947248695),(59,98416425255046),(60,1035949424827359432),(61,54),(62,1035927975759634457),(63,94912114658806849927045167),(64,569508638435058254529113284655),(65,10537296016),(67,12349218862),(68,517946396431826966),(73,767553956373754371656273543182),(75,76171182108771461058199608),(77,517289347822204359754904306519939200909341),(78,117657945882758),(79,12987624838807149092896),(80,1974447),(82,1117025214175879373),(83,139103322169489),(84,579425458335449234233570484240),(85,623996740063354523317495586841),(86,1121479879763435553),(87,17833685210871661313736710),(88,413),(90,96218677297167),(91,5111627770389010579724252517687329),(92,1080987620124197008),(94,53332488618016),(95,7707939643711617854771332781965404),(99,7342856273263960832298133620219951),(102,123709018439833),(103,1121523315909009522),(104,6862891436133170233377),(105,13356005718149585920045),(106,16107307055),(107,123709487816849),(108,7343009794144497165333153146331181),(109,911198831170347113478928072752),(114,36574212378427330612879436),(125,15200680128819680215120),(128,11437814574651831443511),(130,16106922065),(133,1585399016740028448),(134,111834936590322284357967927),(136,11585343502240350429239),(137,127008761364646),(138,94907465507307384423702567),(139,4243016879570935824395),(141,94912114339046875116003375),(142,837765748428578951),(143,1058472368484507787),(144,12483674283),(147,460559638259936846350322712631),(148,11437499296285878313007),(149,6288161051612162266237256459542575),(150,614090803521065521106322407479),(151,139104395993304),(154,58827831894054),(156,1540275),(159,1013428123927191666),(160,846823530906563873359207784503),(163,1035927981665935530),(164,126455582449809),(169,500955794210031502065857489547801510928428),(170,1504328733741408336),(174,11745411217),(175,11438017216840095686703),(176,11437373171306787553299),(178,132506252443801),(179,1035930176594567215),(180,1630361895557357579),(181,1035930180554481719),(182,428),(183,72543814282076662012780625),(184,9150666053128802877545),(185,16712081639),(187,1040455773099180182),(188,16175079569),(189,1540357522304196630),(190,11437526291494759424041),(194,129208120270962),(195,1121528813870358728),(196,508963388580306958),(197,108203325485551235583762519),(198,15705333875),(203,1286201),(206,9187559539076595622088),(211,8523409193480435769459),(212,544997684231733304),(215,136904298438801),(221,420),(223,544988887400505424),(227,76171181910632320853614650),(229,1585320401323098144),(231,14429511795),(238,1085496168090648672),(241,123709488234700),(244,1693419988130267192),(245,4464630028179209642009),(248,1585320401323032608),(250,4612231017210728374301),(252,8264979098125117898785),(254,131953744543791),(257,9298276005922961514584),(260,9298275969085026525209),(267,2072825),(269,7707625169460437423097580949741640),(270,544988887400505361),(271,481918149437284378),(273,8855432569109760573555),(274,517946396499173398),(275,1657452763560673297),(277,118761685409906),(279,1974318),(282,183623811153934),(285,1657393389933232205),(289,1433745),(291,108208011494538642077933681),(298,53332488683552),(307,544983387359035417),(309,8486466127797655748697),(312,14429593735),(314,432),(315,911200040390801158608572252208),(316,416),(317,1657386792259289136),(319,93696215596118192817561625),(321,123709555400818),(322,15436898419),(323,424),(324,563012083009781840),(327,68727262249052),(328,563016481593065532),(348,121510196109427),(351,1657386792259026961),(355,563012083009323025),(356,481918149437308975),(359,95667579125894),(360,32989308600346),(363,871585959133831136440144814112),(364,136345952133207),(367,4243233078744013266991),(372,12987624804171660402720),(373,66527433523256),(374,12322888959833724542993),(377,62128917282904),(378,16712007794),(382,2176963524517500731406),(383,136354474958935),(386,16174686254),(402,13208337187767973240879),(403,1504328733740892174),(405,837755303000948879),(406,12323470003356264169486),(407,132506252345520),(416,12618117929805699014681),(419,86321931567238),(421,9298244509318174744777),(426,1117024664487215270),(429,136904298914000),(441,4612194985114302218280),(442,1504264402646474766),(454,127005338452103),(455,132506251927705),(457,1040455773099180166),(468,2039995),(469,1504258906229702670),(481,10537345171),(486,1932170689885429782),(487,131956428898385),(492,2072690),(498,12349464721),(508,8634112112688173015079),(515,1532018),(516,4612194957624229470234),(519,222652312666118),(520,26038599720),(522,1925234),(524,3547451),(525,129204361674891),(526,12618689922693643943958),(527,1040455773099180171),(528,139104395993303),(529,963865988104913040),(531,26642579496),(532,3187043),(534,11745312907),(535,16711876792),(541,3547439),(544,176),(547,3547447),(556,10335953035),(557,221199),(560,13577366650333239574576),(563,3514703),(568,3514711),(571,3514721),(573,3210111812980367835146),(577,3449191),(580,1040455773099180175),(581,3416427),(592,3449203),(610,126447528566823),(617,702645114417979425),(631,109412398870107956040917039),(663,9150548933144977547322),(702,131954012979247),(706,12617900177),(717,3481959),(722,10268844167),(724,827000166606372321211361738799),(727,11142315338119512449038),(729,14429659278),(730,14429667481),(741,11745312913),(742,12550611091),(743,12550627462),(755,138554573168849),(762,91278068826982759924899854),(766,13208332681419566800943),(768,11585073225236054728730),(777,15101264077),(779,123709622509772),(786,1117016417008984216),(787,1204366),(789,136355549880545),(796,15200662114420969373776),(804,13208413754460270772294),(809,74962256266689966742110352),(818,1540249),(822,1163287),(826,1261591),(830,136905372737756),(832,118761685926041),(840,132506252443863),(844,16711549081),(855,1286297),(862,139104932864208),(870,648596970684858415),(873,131951059804241),(887,14429642890),(888,8523413684433464967302),(890,14429937811),(899,10268893322),(905,11745304711),(906,102265051635847),(911,14429692051),(913,9799082127),(915,138548934877277),(916,1135030815652741276),(921,15101198425),(923,138553498763357),(924,138553566240924),(925,15100223569),(927,1062978720112394410),(929,123705595469969),(931,13355929156955920621615),(938,1117015863091470423),(939,1117015867252736089),(944,136904298856652),(948,11437499272096421175318),(953,11745337483),(954,11745280145),(965,9187564043226314096814),(968,2039965),(974,49),(977,2072729),(979,139104932864145),(983,108203325476538537428312111),(989,9664061455),(990,83572548182049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3062da832b0b65 0x304071c04505d1 0x1c9c12a829b0456 0x27e0b68477013e) (w 0x5b423b86af01c5 0xbfc12a40c183ba 0x27c06087270a7e 0x4d204fc1dd07b2)) (q (w 0x146c060c531098a 0x404f81730142 0x1ec00680110aa2 0x3615481ea8003) (w 0x111c08d83f90091 0x204008c2750832 0x14ec19e80708103 0x7c00885390a6a))) (q (q (w 0x154a038c1bb0906 0x14bc096409f848e 0x15cc1a084fa81c7 0xc1c11183d881df) (w 0x29e1ad82bb014e 0x44407880b5064d 0x20428d85310092 0x29c11c853f0aa6)) (q (w 0x5b423387a70d7a 0xf6413a8419088e 0x1ebc29d408187b6 0x1342053c5390a6a) (w 0x50419e82bf0682 0x7ec12b40b583ca 0xaf4309830b052e 0x1cec17540998132)))) (q (q (q (w 0x124c19e819504f6 0x155c2a780fd8162 0x26427a8441029a 0x3fe0b585530486) (w 0x136c0a5804d0311 0x1064298815d0222 0x41c2a9853f04ea 0x41e2a7801f0e26)) (q (w 0x4441be82110e7d 0x47c08380e30c4a 0x41e13a8419003e 0x41c28d8129014d) (w 0x111c07f853f0a9e 0x10540dd848304ea 0x41e000804701ff 0x15e42bf82c709cd))) (q (q (w 0x55c28d40b5816a 0x4fc15c86808213 0x26415e85b50066 0x32401c806a8133) (w 0x1d0c0ab80910166 0x1dd41f285cb00b2 0x62c086853a8073 0x14fc2a98551061e)) (q (w 0x18e4072864880b3 0x138411d824103ca 0x15cc2b8857502e2 0x1ccc0d4406b8926) (w 0xda414480250472 0x12ec249833d0ab2 0x1ac2a985570162 0x6ec24180b10072))))) (q (q (q (q (w 0xc92012c0990a7e 0x29c07c813502e2 0x120c02c80250a36 0x26429f81bb0942) (w 0xa6c05c40258a9e 0x1ce42ab8195012e 0x8e27a82430046 0x146c01180590a9d)) (q (w 0x6ec250848300e2 0x3f413b4023804a 0x11040a680db0aa6 0x9427a80b10926) (w 0x8c00d83090472 0x4940a340238a9e 0x2d439c814d0ee6 0x3bc24982430ca6))) (q (q (w 0x14fc01280b103ca 0x7c0b684710046 0x11c40f280ef00e6 0x8c29f80e302da) (w 0x41c011c54f004a 0xc1a012c0470002 0xe615d835b0446 0xd92014c5e70051)) (q (w 0x1d8418482290442 0x444078814b0052 0x106422385310092 0x14c2014c28504ea) (w 0xa428d80f90092 0xa0a014c275088e 0xa420a40598576 0x4417a40298a9e)))) (q (q (q (w 0xd4429882430a36 0x4601481af0e72 0x14341b4833f0135 0xc3c2ac80d30642) (w 0x3d40f287910aa2 0xe4024853f0aa6 0x2c425d8275088e 0x4429881bb0906)) (q (w 0x4601482790916 0x1ae06f87150139 0x1e4439c835105e9 0x94008c54f0022) (w 0x13c2012c001008e 0x1c601887a30116 0x1e8c2b9827f09f5 0x9d42238071004e))) (q (q (w 0x1e2013c0a10a36 0x2940f18617049e 0x12420a40718d22 0x146c07c812b00e7) (w 0x1cc17684d680f3 0x59405280cd0472 0x119c223853f00f2 0x5e40b6827500e2)) (q (w 0x153c050851b01f2 0x14c409a855080e3 0x153c050851b01f2 0x2840b5841480e7) (w 0x96012807980e6 0x14fc29781270a75 0xb541b9828e8123 0xac40f483070686)))))) (q (q (q (q (q (w 0xec40ca829b055a 0x14e429e853b0156 0x105405884ad07b6 0x2a04bc09909ea) (w 0x1c7c01683070086 0x10242ac402d834e 0x21406e80bb0aa6 0x14342ab81950ed2)) (q (w 0x13d404b8163005a 0x111c1ed8099039e 0x5da016c41504ea 0x3c420f800b012a) (w 0xc3413a84470092 0x10540dd84a1021a 0x25e08881208087 0x12418680f10225))) (q (q (w 0x12840168531021a 0x105413a81bb088e 0x4cc081402d87b6 0x17602e851a8137) (w 0x48a04ec1450a35 0x16c28d40a18266 0x29620d851a80b7 0x146a053c1330de1)) (q (w 0x4cc3c540b38e26 0x2e609982ce816b 0x146a066c42d0a35 0x51c28d40d38b0a) (w 0x38e2e5851a81b7 0x146a004c0090a35 0x47428d40e58292 0x3d63b9851a81df)))) (q (q (q (w 0x19a07ec1330845 0x47c28d40678266 0x41e1c6851a8207 0x14fa032c0650a35) (w 0x2dc29c410f802a 0x1d5205bc5330a76 0x1d40058031012a 0x13406f80e1010a)) (q (w 0x322018c10f0756 0x38c07280d3038a 0xbf203ac01f0206 0xc04780530126) (w 0x6ec24180510bfa 0x9d422380f902c2 0xe13a844702be 0x40c03a83cf0061))) (q (q (w 0xd5c00f80b70006 0x43c1ed816d08ce 0x1cda018c54f0002 0x145a028c1bf068e) (w 0x114018405381d2 0x119c00185a8811f 0x14ca049c10f02da 0x23c11780930006)) (q (w 0xc41ab8001021e 0x1e440e340038a9e 0x2ec38380dc8063 0x6940e881b90c02) (w 0x23e05682750832 0x1d420a854d0062 0x400f810300ca 0x1052001c3db0006))))) (q (q (q (q (w 0x1a2001c00302ce 0x37c07080bb010a 0x154c11e8327009a 0x153400a822f07b2) (w 0xc6000816d08ce 0x154a032c1090881 0x155c2ac854f00be 0x4018822f0a9a)) (q (w 0x1a60d1808680bf 0x53403ac4610aa5 0xf3c05680878d32 0x8bc02f80690ab2) (w 0x2c4249854d0aa2 0xc601880010006 0x46c02fc7a30121 0xf6413a8419088e))) (q (q (w 0x1544060803080d3 0x3d400540038006 0x7e406880b30786 0x2cc1c940318a66) (w 0x434075830d09ea 0x128400a83db09b6 0x111c02480f10376 0x194018841504ea)) (q (w 0x24e2a680010006 0x12407880a5011d 0x19420a8275088e 0x19401880930a9a) (w 0x8bc007408f8002 0x20c005400f87b2 0x20e0328125020e 0x136c077805100a5)))) (q (q (q (w 0x43c369808309a6 0x15340328031001e 0x8bc0018001011e 0xc1411f807480a3) (w 0x2426d8559029a 0x15440078051019a 0x19401880b10926 0x4001808f0a9a)) (q (w 0x23c03683d88013 0x240b980650062 0x1462007c0010006 0x134c26d808701d2) (w 0x5cc00786d30f22 0x19405884930012 0x404785510a9a 0xfac10e40098006))) (q (q (w 0x10a407683130e8e 0x5f42138411084a 0x122c22382c904ce 0x3e087827504f2) (w 0x822018c06300c1 0x2ec08b4051854a 0x21404680dd081e 0x10540cb822480a7)) (q (w 0x1840fa850c80c3 0x14c2ab854d0ab2 0x43407b831108fa 0x12841ed85310092) (w 0x43c13a81bb088e 0xd5c0008009063e 0x13d2029c003082a 0x694030c7690116))))))) (q (q (q (q (q (q (w 0xd42a940638322 0x6e40d681370ab2 0x106403181d1022a 0x9d4223804902c6) (w 0x2408785310a9a 0x10541ed800102e6 0x1fa01ac00300a6 0x154413a84470832)) (q (w 0xf64029c009006a 0x1564057800e80c7 0x31c3a3816901b2 0x122c13a84190876) (w 0xc341aa400f84f2 0x14c001831f001e 0x4d407980f701e2 0xd42a880630a62))) (q (q (w 0x153406580090002 0x1abc0ad87bc801f 0xd400781dd0882 0x4140df400f8002) (w 0x155c05884bb017e 0x1cdc000810f006a 0x136a029c063001e 0x7740df8031008a)) (q (w 0x3c2ab873700a6 0x18c13a843b0a62 0x2401a8551021e 0x116c10f400f8002) (w 0x7440a681b90b5e 0x9d421d81a50d32 0x1163c8800e8063 0x1cdc11e804105e5)))) (q (q (q (w 0xc41ec85530a9a 0x106402285310236 0x9d424984bb088e 0x154400781730162) (w 0x400a8009006a 0x4340c240018006 0x42914003861a 0x7ac27d4001803e)) (q (w 0xf6c07f80008013 0x1992007c00100e2 0x14f429d82910372 0x3c424486268063) (w 0xc402480030086 0xe3c0b282d50076 0x6ec2508275088e 0x420a802d07b6))) (q (q (w 0x26c1964031801e 0x7a4027821b0676 0xb5411782ad0562 0x1a440e780ab032a) (w 0x24427884d70762 0xd5c00f853d0a76 0x12ec256817906fe 0xf6c0b684670162)) (q (w 0x3c0008415005a 0xc1404e40358062 0x1da40ca85568077 0x13d40e780b9010a) (w 0x122433680888083 0x10407e80030176 0x25c02480f10076 0x10642508031006a))))) (q (q (q (q (w 0x5e413a81bb088e 0x3c016841507b6 0x20401440038002 0x10ba007c00100f2) (w 0xaec18380370202 0x136c11383368053 0x154c0a6873903de 0x194083809d0f22)) (q (w 0x6b2016c17307b6 0x143403781bd0096 0x15c02a800b0ab2 0xbc1ed81af00d6) (w 0xc6000841502c6 0xc40fe819100c1 0x14fc01680f701e6 0x25c02480f10052))) (q (q (w 0x111c20c802f0a62 0x5cc05882750926 0x4001800f082a 0x8bc03485668007) (w 0x11c097829b004e 0x43c00a80010006 0x1cc011400f804a 0x3e00780010006)) (q (w 0x3c4001818d06aa 0x14c413a84470092 0x1eec2fa84da8047 0x8c1ec40258aa6) (w 0x108402f83d8804f 0x22014c0270002 0xa408d85730f46 0x1084097853f0536)))) (q (q (q (w 0x111c013822f07b2 0x400182750832 0x9e10680ae8013 0x1562014c0030aa1) (w 0x11040a68553058e 0x24032802909b6 0x43a18024805b 0xc342778552805f)) (q (w 0x7bc31583350ab2 0xbc39c80990b4a 0xb4014813501e2 0x10ec245800f0a62) (w 0x24000827904ea 0xa413a843b004a 0x16ba012c531005a 0xd041af81510462))) (q (q (w 0x155c27a836902a6 0x14fc2ac81190aa6 0x11c4058849301ae 0x122c13a843b02da) (w 0xca017c0d504f2 0x13c03584db0036 0x11040a685af009a 0xb40148025005e)) (q (w 0x9d421d85310046 0x24007831f0002 0x8d401382c88013 0xcbc0e982390372) (w 0x3dc079814d029e 0x46409a804f0276 0x5e42a884db045e 0x9d421d816d08ce)))))) (q (q (q (q (q (w 0x14c400180010012 0x3e08383928013 0x3a009c0130011 0x12408d809701e2) (w 0xe413a84470832 0x40048003031a 0x111c20c811a801f 0x1e742d7401b84ea)) (q (w 0x1ac02682750876 0x19400d80cf00b2 0x240098011035e 0x6e01485310002) (w 0x3ec03782dd08f5 0x1434005820b041a 0x9041ba82350ab2 0x13402e805b0aa6))) (q (q (w 0xac3c8806b09b6 0x5b423380b10a7e 0x6e42be40238002 0x46407e80bb05a2) (w 0xac00780590046 0x4429880290036 0x3e00480010026 0x85c1a581870cf9)) (q (w 0x4001800f00f2 0x5ea000c07b0012 0x10740f2855704d6 0x2602d80e08007) (w 0x2007c3cd02d9 0x704000401187ba 0x6e1f180008027 0x2011c0c30001)))) (q (q (q (w 0x3140004025836a 0xa60e18000804f 0x2015c1b70001 0x1734000402d880e) (w 0xc62e78000805f 0x2019c6f50001 0x1c00040358752 0x60108000800f)) (q (w 0x2cc01780090015 0x14400784f5010a 0xbfc003853f0a46 0x1534003853f0022) (w 0x1f2004c017005a 0x5e27a800b854a 0x8fc27a85a509b5 0x2601a80088043))) (q (q (w 0x27a01bc0130cc9 0x1c00d82870b36 0x37c11c81548073 0x5b423380070616) (w 0x9418280da8077 0xa6c33a800e804b 0x2401c80250076 0xd401680070a7e)) (q (w 0x1c0004009803e 0xaa000c02d0012 0x1b32003c0130272 0x2606f80dd0032) (w 0xe4a009c1ed0039 0x5bc08540258136 0xe629f8477007e 0x37a01dc2df0ab9))))) (q (q (q (q (w 0x2d4000404180ae 0x134411f803e8087 0x149401d855a807f 0x1163ab82028077) (w 0x4e05180270025 0x72c29f82a50041 0x5b423b854d03e2 0x11e174854c8043)) (q (w 0x11a024c72301bd 0x5b423b8049006a 0x2019c0330b6a 0x11e0c6801f004a) (w 0xfc357803505ad 0x124023803b0016 0x14fc05884750022 0x6c000801f0066))) (q (q (w 0x634012803a8017 0x96000801f0a7e 0x9401c8043002d 0x5b4005802f008a) (w 0x63401980110a7e 0x22005c01f0036 0x400580050082 0x2a2004c031000b)) (q (w 0x2f400e81e1047e 0x6c00887370a9a 0x400980a304e2 0x140138023003e) (w 0x1cdc010400b8012 0x8c004800b0022 0x640334005800a 0xb62004c0dd01be)))) (q (q (q (w 0x122401d800f006a 0x400d818d0012 0x2140878015003e 0x2600280dd01be) (w 0x2e28680e909b5 0x2c07385a509e9 0x8c018854d0a1a 0x672002c0050012)) (q (w 0xc2c394830704a6 0x29c001800f0536 0x5b4238873903de 0x342ab40038a7e) (w 0xa004c52309ea 0x28401580290dde 0x422c80770022 0x37c00c8085003e))) (q (q (w 0x6c0c6800501ba 0x1b3401e80068007 0x406f80dd0032 0x14fa000c0370006) (w 0x73c01a801f0012 0xb401b80010062 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h45 h55 h59 h61 h79 h80 h84 h86 h95 h96 h109 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u98 Z1836 98),(R u63 Z3265 63),(R u1 Z8 1)⟩,⟨Z472,Z2179,Z3784,Z472⟩,⟨Z963,Z2460,Z3938,Z963⟩,⟨(R (R Z1366 u31 31) u59 59),Z2871,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1936 98),Z3439,(R u65 Z129 65)⟩,⟨(R u79 Z555 79),Z2228,Z3837,(R u79 Z555 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2615 u55 55) u59 59),Z4034,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R u125 Z2944 125),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z2021 39),Z3575,(R u65 Z237 65)⟩,⟨(R u79 Z646 79),Z2258,Z3879,(R u79 Z646 79)⟩,⟨Z1158,Z2664,Z4115,Z1158⟩,⟨(R u96 (R u90 Z1527 90) 96),Z3071,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩⟩,⟨⟨Z362,Z2093,Z3661,Z362⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2368,Z3913,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1247,(R (R Z2726 u55 55) u61 61),Z4138,Z1247⟩,⟨Z1746,(R u127 (R u125 Z3163 125) 127),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1840 98),(R u63 Z3270 63),(R u65 Z28 65)⟩,⟨Z520,(R Z2195 u59 59),Z3800,Z520⟩,⟨(R u18 Z972 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3945,(R u18 Z972 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2884 u55 55),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z159,(R u98 Z1948 98),Z3491,Z159⟩,⟨Z562,Z2233,Z3849,Z562⟩,⟨(R u18 Z1083 18),Z2623,Z4046,(R u18 Z1083 18)⟩,⟨Z1452,(R u125 Z2957 125),Z1452,Z1452⟩⟩,⟨⟨Z282,Z2031,Z3586,Z282⟩,⟨(R Z669 u109 109),Z2266,Z3883,(R Z669 u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2678,Z4122,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1542 96),(R Z3094 u59 59),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z389,(R (R Z2115 u97 97) u109 109),Z3688,Z389⟩,⟨Z792,(R Z2376 u109 109),Z3917,Z792⟩,⟨Z1277,Z2755,Z4154,Z1277⟩,⟨Z1780,Z3194,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3327,(R u1 Z101 1)⟩,⟨(R u79 Z539 79),(R (R Z2217 u111 111) u123 123),Z3823,(R u79 Z539 79)⟩,⟨Z1023,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3955,Z1023⟩,⟨Z1394,(R (R Z2909 u119 119) u128 128),Z1394,Z1394⟩⟩,⟨⟨Z194,(R u39 Z1971 39),Z3536,Z194⟩,⟨Z590,Z2243,Z3860,Z590⟩,⟨Z1100,(R (R Z2641 u119 119) u123 123),(R (R Z4055 u45 45) u109 109),Z1100⟩,⟨(R (R Z1471 u31 31) u61 61),Z2966,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u39 Z316 39),Z2055,Z3594,(R u39 Z316 39)⟩,⟨(R Z718 u80 80),Z2273,Z3895,(R Z718 u80 80)⟩,⟨Z1186,(R (R Z2696 u84 84) u114 114),(R (R Z4128 u45 45) u109 109),Z1186⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z3118 u123 123) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2134 34),Z3722,(R u1 Z421 1)⟩,⟨Z917,(R u63 Z2388 63),Z3924,Z917⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2767,Z4158,(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R Z1795 u97 97) u103 103),(R Z3200 u61 61),(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1916 34),Z3339,(R u65 Z125 65)⟩,⟨(R u79 Z545 79),(R (R Z2222 u111 111) u123 123),Z3829,(R u79 Z545 79)⟩,⟨Z1038,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3960,Z1038⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z2933 u59 59) u61 61),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z225 65),Z2011,Z3542,(R u65 Z225 65)⟩,⟨(R Z617 u80 80),Z2254,Z3866,(R Z617 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2646 u119 119) u123 123),Z4061,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1500,Z2994,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z334 79),Z2064,Z3632,(R u79 Z334 79)⟩,⟨(R Z723 u80 80),Z2343,Z3907,(R Z723 u80 80)⟩,⟨(R u96 Z1217 96),Z2707,(R (R Z4132 u45 45) u109 109),(R u96 Z1217 96)⟩,⟨(R u98 Z1735 98),(R u127 (R u125 Z3151 125) 127),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2157 98),Z3763,(R u65 Z447 65)⟩,⟨Z935,Z2450,Z3934,Z935⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2802 u86 86) u114 114),Z4163,(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u34 Z1811 34),(R u125 Z3212 125),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1837 98),(R u63 Z3266 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u90 Z491 90),Z2185,Z3787,(R u90 Z491 90)⟩,⟨(R (R Z964 u81 81) u84 84),Z2472,Z3939,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2880 u55 55),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1942 98),Z3458,(R u65 Z130 65)⟩,⟨(R u79 Z556 79),Z2229,Z3842,(R u79 Z556 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2616 u55 55) u59 59),(R (R Z4040 u45 45) u109 109),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R u125 Z2945 125),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩⟩,⟨⟨(R u65 Z238 65),Z2025,Z3577,(R u65 Z238 65)⟩,⟨(R u79 Z647 79),Z2259,Z3880,(R u79 Z647 79)⟩,⟨Z1161,Z2665,Z4118,Z1161⟩,⟨(R u96 Z1529 96),Z3086,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z373,Z2094,Z3680,Z373⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2369,Z3914,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1248,(R u125 Z2731 125),Z4139,Z1248⟩,⟨(R u39 Z1751 39),(R u127 (R u125 Z3165 125) 127),(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u39 Z1855 39),(R u63 Z3272 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z522,(R Z2196 u59 59),Z3803,Z522⟩,⟨(R u18 Z974 18),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3950,(R u18 Z974 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2904,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1949 98),Z3495,(R (R Z190 u66 66) u84 84)⟩,⟨Z571,Z2235,Z3854,Z571⟩,⟨(R u18 Z1087 18),Z2624,Z4048,(R u18 Z1087 18)⟩,⟨Z1464,Z2958,Z1464,Z1464⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2051,Z3589,(R (R Z296 u66 66) u86 86)⟩,⟨Z671,Z2267,Z3884,Z671⟩,⟨(R (R Z1181 u95 95) u119 119),Z2679,Z4123,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1643 96),(R Z3096 u59 59),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z400 u80 80),Z2117,Z3697,(R Z400 u80 80)⟩,⟨Z795,(R Z2378 u109 109),Z3918,Z795⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2756,Z4155,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1781,Z3197,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1905,Z3328,(R u1 Z102 1)⟩,⟨Z541,(R Z2218 u111 111),Z3826,Z541⟩,⟨Z1025,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3957,Z1025⟩,⟨Z1403,(R (R Z2910 u119 119) u128 128),Z1403,Z1403⟩⟩,⟨⟨(R u1 Z207 1),(R (R u39 Z1979 39) u55 55),Z3538,(R u1 Z207 1)⟩,⟨Z599,Z2250,Z3861,Z599⟩,⟨Z1129,(R (R Z2642 u119 119) u123 123),Z4056,Z1129⟩,⟨(R (R Z1473 u31 31) u61 61),Z2977,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u39 Z319 39),Z2057,Z3596,(R u39 Z319 39)⟩,⟨(R Z719 u80 80),Z2275,Z3896,(R Z719 u80 80)⟩,⟨Z1189,(R (R Z2697 u84 84) u114 114),(R (R Z4129 u45 45) u109 109),Z1189⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z3119 u123 123) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2145 98),Z3756,(R u1 Z426 1)⟩,⟨Z922,(R u63 (R u39 Z2390 39) 63),Z3929,Z922⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2768,Z4160,(R u90 (R u82 Z1328 82) 90)⟩,⟨Z1799,(R Z3201 u61 61),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1917 34),Z3341,(R u65 Z126 65)⟩,⟨Z546,Z2223,Z3830,Z546⟩,⟨Z1043,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4024 u45 45) u109 109),Z1043⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z2934 u59 59) u61 61),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z2014 39),Z3543,(R u65 Z231 65)⟩,⟨Z618,Z2255,Z3873,Z618⟩,⟨(R (R Z1153 u31 31) u55 55),Z2647,Z4063,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1509,(R u90 Z2995 90),Z1509,Z1509⟩⟩,⟨⟨(R u79 Z340 79),Z2067,Z3637,(R u79 Z340 79)⟩,⟨(R u79 Z761 79),Z2345,(R (R Z3908 u45 45) u109 109),(R u79 Z761 79)⟩,⟨(R u96 Z1228 96),(R (R Z2721 u55 55) u61 61),Z4135,(R u96 Z1228 96)⟩,⟨(R u98 Z1736 98),(R u127 (R u125 Z3152 125) 127),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2160 98),Z3765,(R u65 Z449 65)⟩,⟨Z960,Z2456,Z3935,Z960⟩,⟨Z1341,(R (R Z2804 u86 86) u114 114),Z4164,Z1341⟩,⟨(R u98 Z1826 98),(R Z3229 u128 128),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1838 98),(R u63 Z3267 63),(R u65 Z24 65)⟩,⟨Z512,(R Z2191 u59 59),Z3789,Z512⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2482 u111 111) u128 128),Z3943,(R (R Z966 u81 81) u84 84)⟩,⟨Z1381,(R Z2881 u55 55),Z1381,Z1381⟩⟩,⟨⟨Z139,(R u98 Z1943 98),Z3471,Z139⟩,⟨(R u79 Z557 79),Z2230,Z3847,(R u79 Z557 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2619 u55 55) u59 59),Z4041,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u96 Z1439 96),(R u125 Z2955 125),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨Z249,Z2028,Z3578,Z249⟩,⟨(R u79 Z656 79),Z2261,Z3881,(R u79 Z656 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2671 u50 50),Z4120,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z3092 u59 59),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩⟩,⟨⟨Z385,Z2106,Z3684,Z385⟩,⟨Z788,Z2370,Z3915,Z788⟩,⟨(R u90 Z1264 90),(R Z2749 u119 119),Z4140,(R u90 Z1264 90)⟩,⟨(R u39 Z1763 39),(R u125 (R Z3175 u109 109) 125),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u39 Z1868 39),Z3317,(R u1 Z99 1)⟩,⟨Z528,Z2200,Z3806,Z528⟩,⟨(R u18 Z983 18),Z2488,(R (R Z3951 u45 45) u109 109),(R u18 Z983 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2906 u119 119) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z1950 98),Z3496,(R (R Z191 u66 66) u84 84)⟩,⟨Z572,Z2239,Z3858,Z572⟩,⟨(R u18 Z1089 18),Z2630,Z4049,(R u18 Z1089 18)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2962 u123 123),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z300,Z2052,Z3591,Z300⟩,⟨Z694,Z2268,Z3885,Z694⟩,⟨Z1182,Z2681,(R (R Z4124 u45 45) u109 109),Z1182⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3111,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u34 Z2125 34),Z3703,(R Z401 u80 80)⟩,⟨(R (R Z798 u15 15) u32 32),(R Z2379 u109 109),Z3922,(R (R Z798 u15 15) u32 32)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2757,Z4156,(R u90 (R u82 Z1319 82) 90)⟩,⟨Z1792,(R Z3198 u61 61),Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 Z1910 34),Z3333,(R u65 Z115 65)⟩,⟨(R u79 Z543 79),(R (R Z2219 u111 111) u123 123),Z3827,(R u79 Z543 79)⟩,⟨Z1032,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3958,Z1032⟩,⟨Z1404,Z2912,Z1404,Z1404⟩⟩,⟨⟨(R u1 Z213 1),(R (R u39 Z1982 39) u55 55),Z3539,(R u1 Z213 1)⟩,⟨(R Z612 u80 80),Z2252,Z3862,(R Z612 u80 80)⟩,⟨Z1130,(R Z2644 u123 123),Z4059,Z1130⟩,⟨(R u125 Z1493 125),(R (R Z2990 u26 26) u50 50),(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R u79 Z328 79),(R Z2059 u103 103),Z3613,(R u79 Z328 79)⟩,⟨(R Z720 u80 80),Z2329,Z3901,(R Z720 u80 80)⟩,⟨Z1192,(R (R Z2699 u84 84) u114 114),(R (R Z4130 u45 45) u109 109),Z1192⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z3120 u123 123) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2148 98),Z3758,(R u65 Z443 65)⟩,⟨Z926,(R u63 (R u39 Z2399 39) 63),(R (R Z3930 u45 45) u109 109),Z926⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2776 u50 50),Z4161,(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u34 Z1802 34),(R u125 Z3209 125),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1922 34),Z3433,(R u65 Z127 65)⟩,⟨(R u79 Z550 79),Z2224,Z3833,(R u79 Z550 79)⟩,⟨Z1063,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4025,Z1063⟩,⟨(R u96 Z1426 96),(R (R Z2938 u59 59) u61 61),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u39 Z2019 39),Z3572,(R u65 Z232 65)⟩,⟨Z624,Z2256,Z3874,Z624⟩,⟨(R (R Z1154 u31 31) u55 55),Z2652,Z4064,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1510,(R u90 Z3004 90),Z1510,Z1510⟩⟩,⟨⟨(R u79 Z343 79),Z2080,Z3639,(R u79 Z343 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2348,Z3909,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2722 u55 55) u61 61),Z4136,(R (R Z1231 u84 84) u86 86)⟩,⟨(R u98 Z1739 98),(R u127 (R u125 Z3154 125) 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2170,Z3773,(R u65 Z450 65)⟩,⟨Z961,Z2458,Z3936,Z961⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2805 u86 86) u114 114),Z4165,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),(R u63 Z3235 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1839 98),(R u63 Z3269 63),(R u65 Z25 65)⟩,⟨Z515,(R Z2193 u59 59),Z3799,Z515⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3944,(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1388 u95 95),(R Z2883 u55 55),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z146,(R u98 Z1944 98),Z3488,Z146⟩,⟨Z558,Z2231,Z3848,Z558⟩,⟨(R u18 Z1081 18),(R (R Z2620 u55 55) u59 59),Z4045,(R u18 Z1081 18)⟩,⟨Z1447,(R u125 Z2956 125),Z1447,Z1447⟩⟩,⟨⟨Z261,Z2030,Z3579,Z261⟩,⟨(R u79 Z658 79),Z2262,Z3882,(R u79 Z658 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2673 u50 50),Z4121,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z3093 u59 59),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩⟩,⟨⟨Z386,(R (R Z2112 u97 97) u109 109),Z3686,Z386⟩,⟨Z790,Z2374,Z3916,Z790⟩,⟨(R u90 Z1265 90),Z2753,Z4153,(R u90 Z1265 90)⟩,⟨(R u39 Z1764 39),Z3177,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1877 u33 33) u45 45),Z3325,(R u1 Z100 1)⟩,⟨Z532,Z2205,Z3816,Z532⟩,⟨(R u18 Z985 18),Z2499,Z3952,(R u18 Z985 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u39 Z1965 39),Z3527,(R (R Z193 u66 66) u84 84)⟩,⟨Z588,Z2242,Z3859,Z588⟩,⟨(R u18 Z1094 18),Z2636,Z4054,(R u18 Z1094 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2965,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u39 Z310 39),Z2054,Z3593,(R u39 Z310 39)⟩,⟨Z695,Z2271,Z3886,Z695⟩,⟨Z1185,Z2690,(R (R Z4127 u45 45) u109 109),Z1185⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3117,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨Z406,(R u34 Z2128 34),Z3719,Z406⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R Z2380 u109 109),Z3923,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2762,Z4157,(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R Z1794 u97 97) u103 103),(R Z3199 u61 61),(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1911 34),Z3335,(R u65 Z117 65)⟩,⟨(R u79 Z544 79),(R (R Z2221 u111 111) u123 123),Z3828,(R u79 Z544 79)⟩,⟨Z1037,Z2525,Z3959,Z1037⟩,⟨Z1414,Z2922,Z1414,Z1414⟩⟩,⟨⟨(R u65 Z221 65),(R (R u39 Z1983 39) u55 55),Z3540,(R u65 Z221 65)⟩,⟨(R Z614 u80 80),Z2253,Z3864,(R Z614 u80 80)⟩,⟨Z1141,(R (R Z2645 u119 119) u123 123),Z4060,Z1141⟩,⟨(R Z1494 u95 95),(R (R Z2991 u26 26) u50 50),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R Z2060 u103 103),Z3620,(R u79 Z331 79)⟩,⟨(R Z721 u80 80),Z2341,Z3902,(R Z721 u80 80)⟩,⟨(R u96 Z1216 96),Z2700,(R (R Z4131 u45 45) u109 109),(R u96 Z1216 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3122 u123 123) u128 128),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2154 98),Z3762,(R u65 Z446 65)⟩,⟨Z934,Z2435,Z3931,Z934⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2782,Z4162,(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u34 Z1810 34),(R u125 Z3211 125),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1932 98),Z3437,(R u65 Z128 65)⟩,⟨(R u79 Z551 79),Z2226,Z3835,(R u79 Z551 79)⟩,⟨Z1065,Z2594,Z4032,Z1065⟩,⟨(R u96 Z1427 96),(R u125 Z2943 125),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z2020 39),Z3574,(R u65 Z233 65)⟩,⟨(R u79 Z645 79),Z2257,Z3875,(R u79 Z645 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2653,(R (R Z4114 u45 45) u109 109),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1520,(R u90 Z3007 90),Z1520,Z1520⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z2086 u33 33) u45 45),Z3641,(R Z349 u103 103)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2367,Z3912,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1235,(R (R Z2724 u55 55) u61 61),Z4137,Z1235⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u125 Z3161 125) 127),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z460,Z2172,Z3774,Z460⟩,⟨Z962,Z2459,Z3937,Z962⟩,⟨(R (R Z1364 u31 31) u59 59),Z2859,Z4167,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
