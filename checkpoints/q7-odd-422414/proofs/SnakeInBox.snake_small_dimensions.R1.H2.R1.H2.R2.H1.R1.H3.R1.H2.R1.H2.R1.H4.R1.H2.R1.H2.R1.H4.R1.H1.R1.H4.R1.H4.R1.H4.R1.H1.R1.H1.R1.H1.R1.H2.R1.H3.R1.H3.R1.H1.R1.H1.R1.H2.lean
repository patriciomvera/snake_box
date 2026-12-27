import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2573437 : Store4 := (node (node (node (node (node (lf 155659) (lf 1396146674501828646) (lf 15101321431) (lf 1490998)) (node (lf 79174434898054) (lf 1581121) (lf 68727597867061) (lf 79174434898054)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 3440927) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 66526963769431) (lf 3424615) (lf 127005875364007))) (node (node (lf 13355786375) (lf 66524279136281) (lf 1612345848116297798) (lf 133053792796736)) (node (lf 1812127763) (lf 1679561) (lf 1693419987324829752) (lf 1812127763)) (node (lf 837755303000948874) (lf 123159329734856) (lf 3457327) (lf 837755303000948874)) (node (lf 102816082649227) (lf 136903762043033) (lf 3391869) (lf 102816082649227))) (node (node (lf 2885787659) (lf 4094124083) (lf 15906660523) (lf 136354877866086)) (node (lf 117108525703317) (lf 5436416071) (lf 139104664527037) (lf 117108525703317)) (node (lf 8117414157133615939724) (lf 1744981) (lf 3473729) (lf 8117414157133615939724)) (node (lf 1071953480082866342) (lf 14967005387) (lf 100065759117336) (lf 1071953480082866342))) (node (node (lf 86321394720907) (lf 35738222026805) (lf 16040911023) (lf 86321394720907)) (node (lf 118209782145171) (lf 13758980235) (lf 3350935) (lf 118209782145171)) (node (lf 1008894837687255184) (lf 48934106488855) (lf 3359063) (lf 1008894837687255184)) (node (lf 11289920815357093109778) (lf 15101305037) (lf 126454307012636) (lf 11289920815357093109778)))) (node (node (node (lf 1204363) (lf 101717107957927) (lf 193520556802128) (lf 105565599039546)) (node (lf 10035389090457605750796) (lf 175926222979120) (lf 136905641320661) (lf 10035389090457605750796)) (node (lf 1946378259) (lf 5436399631) (lf 3178789) (lf 1946378259)) (node (lf 1515687) (lf 66526963769417) (lf 3285391) (lf 1515687))) (node (node (lf 11208417415) (lf 11511308765289750364184) (lf 8781695141208057757862) (lf 126458199326806)) (node (lf 5570453523) (lf 1630279) (lf 136905573990584) (lf 5570453523)) (node (lf 51131384569877) (lf 1728595) (lf 3326259) (lf 51131384569877)) (node (lf 102266259726474) (lf 136904298930377) (lf 85771570872336) (lf 102266259726474))) (node (node (lf 5033385995) (lf 3959840795) (lf 16040681643) (lf 2064508)) (node (lf 1677910035) (lf 14027399367) (lf 139104597409980) (lf 1677910035)) (node (lf 19193348110) (lf 7852499029) (lf 3178821) (lf 19193348110)) (node (lf 1450033) (lf 122060556353690) (lf 123155503644696) (lf 1450033))) (node (node (lf 112160656171146) (lf 68723839311925) (lf 7718330419) (lf 112160656171146)) (node (lf 963870386017198226) (lf 6241755211) (lf 3547567) (lf 963870386017198226)) (node (lf 1368103) (lf 1540278906820018198) (lf 3539287) (lf 1368103)) (node (lf 133603213598867) (lf 14832803997) (lf 138548935098396) (lf 133603213598867)))) (node (node (node (lf 2617319431) (lf 101167352135830) (lf 1013431976714764496) (lf 1523770)) (node (lf 7674566190327676371080) (lf 106115288670369) (lf 136355885498580) (lf 7674566190327676371080)) (node (lf 3959644171) (lf 183623408467982) (lf 3309861) (lf 3959644171)) (node (lf 1450121) (lf 123709622509781) (lf 3342709) (lf 1450121))) (node (node (lf 84122371432583) (lf 12416639129) (lf 197919140266056) (lf 138552827412566)) (node (lf 10403111059) (lf 118210990497927) (lf 942139) (lf 10403111059)) (node (lf 121506840682651) (lf 133605092925651) (lf 3506487) (lf 121506840682651)) (node (lf 7315267629) (lf 8265118743802991411352) (lf 117657408552976) (lf 7315267629))) (node (node (lf 13624254603) (lf 103916399583387) (lf 130857723052202) (lf 13624254603)) (node (lf 5838659603) (lf 15638077641) (lf 1958111) (lf 5838659603)) (node (lf 106113677893785) (lf 14832804051) (lf 3342661) (lf 106113677893785)) (node (lf 12953460911) (lf 1810525) (lf 136349643374616) (lf 12953460911))) (node (node (lf 3154255887) (lf 106115557187741) (lf 134706483585203) (lf 3154255887)) (node (lf 10330573028832560988168) (lf 6241755149) (lf 3424537) (lf 10330573028832560988168)) (node (lf 1324114369164140550) (lf 119311441649815) (lf 3318163) (lf 1324114369164140550)) (node (lf 133053390676114) (lf 139103322218709) (lf 1425454) (lf 133053390676114)))) (node (node (node (lf 4764852231) (lf 35737953558581) (lf 1859683) (lf 117660629778496)) (node (lf 7674638256168252833928) (lf 106115489988768) (lf 66528306077753) (lf 7674638256168252833928)) (node (lf 10537361547) (lf 6510223377) (lf 3162411) (lf 10537361547)) (node (lf 1908873) (lf 136904298930391) (lf 3449251) (lf 1908873))) (node (node (lf 13490069641) (lf 16711688377) (lf 16040960227) (lf 136354475212896)) (node (lf 14161240211) (lf 117661167575174) (lf 8389369917) (lf 14161240211)) (node (lf 121508719730837) (lf 14430134419) (lf 3350935) (lf 121508719730837)) (node (lf 1360113478899417102) (lf 14967087259) (lf 133050571571216) (lf 1360113478899417102))) (node (node (lf 11476885643) (lf 103366643761306) (lf 16980484301) (lf 11476885643)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 3260675) (lf 118207768879251)) (node (lf 106113677861009) (lf 14564368533) (lf 3457359) (lf 106113677861009)) (node (lf 105564995960976) (lf 53332555702301) (lf 102265050841116) (lf 105564995960976))) (node (node (lf 122887) (lf 105565801365660) (lf 134156727763122) (lf 122887)) (node (lf 119307817394327) (lf 13758980237) (lf 3326235) (lf 119307817394327)) (node (lf 12282290311) (lf 999917328870719638) (lf 3514795) (lf 12282290311)) (node (lf 4094074901) (lf 139103053717661) (lf 105565330604086) (lf 4094074901))))) (node (node (node (node (lf 141838208024582) (lf 1396146674501828630) (lf 1827031) (lf 133053121708086)) (node (lf 95667176464522) (lf 35738222010417) (lf 13724918087124272185396) (lf 95667176464522)) (node (lf 7969822190145161576584) (lf 14832738445) (lf 3473695) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 53332287348761) (lf 3457383) (lf 127005875298439))) (node (node (lf 10134610055) (lf 35737953542169) (lf 1612345298024710182) (lf 136352327729216)) (node (lf 5570224147) (lf 1745097) (lf 136904835801273) (lf 5570224147)) (node (lf 1286173) (lf 114912656949392) (lf 3506479) (lf 1286173)) (node (lf 12550791339) (lf 136904298930389) (lf 3416479) (lf 12550791339))) (node (node (lf 1812062219) (lf 4094124075) (lf 15906463915) (lf 138553901154406)) (node (lf 116558434312338) (lf 5973286983) (lf 139104664395965) (lf 116558434312338)) (node (lf 8117414155484147122316) (lf 5973385299) (lf 3506497) (lf 8117414155484147122316)) (node (lf 1071953480082866318) (lf 14967005339) (lf 102264782405656) (lf 1071953480082866318))) (node (node (lf 112710479093899) (lf 35738222026781) (lf 1990771) (lf 112710479093899)) (node (lf 118209782145159) (lf 13758980235) (lf 3449251) (lf 118209782145159)) (node (lf 1008911880453062808) (lf 1540279456911474758) (lf 3424599) (lf 1008911880453062808)) (node (lf 102816619585683) (lf 16980386013) (lf 1277980) (lf 102816619585683)))) (node (node (node (lf 9799024774) (lf 101717107957911) (lf 193520556769360) (lf 117660227125306)) (node (lf 10035389090457605750792) (lf 106115557171377) (lf 139104664576213) (lf 10035389090457605750792)) (node (lf 1946378251) (lf 183623811153990) (lf 3195173) (lf 1946378251)) (node (lf 1368201) (lf 53332287234073) (lf 3482023) (lf 1368201))) (node (node (lf 13355901063) (lf 12953526455) (lf 1071984270166769830) (lf 1753174)) (node (lf 10134659219) (lf 5839069255) (lf 136904768684216) (lf 10134659219)) (node (lf 51131384569869) (lf 47834460741651) (lf 3375413) (lf 51131384569869)) (node (lf 3288703019) (lf 123709622395033) (lf 100065222246416) (lf 3288703019))) (node (node (lf 5033517067) (lf 3959775259) (lf 15235375275) (lf 136355683172466)) (node (lf 3691192343) (lf 14564270279) (lf 139104597278908) (lf 3691192343)) (node (lf 19193315342) (lf 6241820693) (lf 3195205) (lf 19193315342)) (node (lf 35737416622125) (lf 122060556288154) (lf 126454038577176) (lf 35737416622125))) (node (node (lf 1171471) (lf 35738221912093) (lf 7718199347) (lf 1171471)) (node (lf 963870385950048390) (lf 6241787981) (lf 3383707) (lf 963870385950048390)) (node (lf 30239724199943) (lf 122610110882003) (lf 3211609) (lf 30239724199943)) (node (lf 102266796662930) (lf 16980353229) (lf 100067235512366) (lf 102266796662930)))) (node (node (node (lf 4764803079) (lf 101167352037526) (lf 1013431976714764448) (lf 133053390143546)) (node (lf 7674638247921714299016) (lf 869298094524989600) (lf 138554908754132) (lf 7674638247921714299016)) (node (lf 10404224881745549475850) (lf 1712209) (lf 3326245) (lf 10404224881745549475850)) (node (lf 1908913) (lf 136903762043093) (lf 3252619) (lf 1908913))) (node (node (lf 9731907719) (lf 16711622839) (lf 16712016103) (lf 126458870415456)) (node (lf 12013723795) (lf 127007083520135) (lf 2072701) (lf 12013723795)) (node (lf 103914386186389) (lf 16309199059) (lf 3522871) (lf 103914386186389)) (node (lf 4094009357) (lf 9150562459341049888920) (lf 123154966773776) (lf 4094009357))) (node (node (lf 10403045515) (lf 102816351084699) (lf 129757540335786) (lf 10403045515)) (node (lf 5838659591) (lf 14027399305) (lf 1949918) (lf 5838659591)) (node (lf 106113677893777) (lf 16443416787) (lf 3162443) (lf 106113677893777)) (node (lf 11879702673) (lf 68725987057749) (lf 138548666662936) (lf 11879702673))) (node (node (lf 3154239499) (lf 139101174472891) (lf 133605898215603) (lf 3154239499)) (node (lf 101715094462613) (lf 14027432139) (lf 3490073) (lf 101715094462613)) (node (lf 12282355879) (lf 999917878962176198) (lf 3375457) (lf 12282355879)) (node (lf 7852171315) (lf 123709890928797) (lf 133052584837166) (lf 7852171315)))) (node (node (node (lf 2617434119) (lf 31339772813337) (lf 23757471843) (lf 123158187999296)) (node (lf 1204243) (lf 106115221553312) (lf 1693419988130267224) (lf 1204243)) (node (lf 12550643867) (lf 53331750395921) (lf 3244331) (lf 12550643867)) (node (lf 1044936280432230536) (lf 123709622509721) (lf 3539321) (lf 1044936280432230536))) (node (node (lf 13490135177) (lf 136902151184537) (lf 16040960203) (lf 138553498501216)) (node (lf 14161436819) (lf 126457260597382) (lf 68727329235005) (lf 14161436819)) (node (lf 6936696433977169445004) (lf 133605092909203) (lf 3375425) (lf 6936696433977169445004)) (node (lf 1360113478899384334) (lf 14832787659) (lf 136349106503696) (lf 1360113478899384334))) (node (node (lf 13624369291) (lf 846779546229620890) (lf 16913375436) (lf 13624369291)) (node (lf 100615582834823) (lf 1663051) (lf 3285391) (lf 100615582834823)) (node (lf 123705863905425) (lf 16443482325) (lf 3490127) (lf 123705863905425)) (node (lf 1466419) (lf 68725987057693) (lf 105563585773596) (lf 1466419))) (node (node (lf 385039) (lf 138551351550138) (lf 133605831098546) (lf 385039)) (node (lf 101715094462601) (lf 14832771277) (lf 3391773) (lf 101715094462601)) (node (lf 15503646887) (lf 1777753) (lf 3539297) (lf 15503646887)) (node (lf 93091568025198314593337364) (lf 139103053652125) (lf 117659958689846) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 1843297) (lf 136351656640566)) (node (lf 95667176464518) (lf 175926223011896) (lf 13724936101522781667380) (lf 95667176464518)) (node (lf 7969822190145161560200) (lf 15906480269) (lf 3490079) (lf 7969822190145161560200)) (node (lf 1035927981531652230) (lf 66526426882073) (lf 3211625) (lf 1035927981531652230))) (node (node (lf 11208351879) (lf 66524816023605) (lf 1071984270166999238) (lf 138551351017536)) (node (lf 3422773267) (lf 1745101) (lf 136905574121688) (lf 3422773267)) (node (lf 33537051025429) (lf 123159329734800) (lf 3522863) (lf 33537051025429)) (node (lf 11745452171) (lf 123709622493337) (lf 3383707) (lf 11745452171))) (node (node (lf 5033287691) (lf 4094124059) (lf 16040878283) (lf 1982578)) (node (lf 116558702747794) (lf 5436416009) (lf 139104127525053) (lf 116558702747794)) (node (lf 1812127759) (lf 6241820755) (lf 3522881) (lf 1812127759)) (node (lf 1071953480082833550) (lf 14966939803) (lf 105563317338136) (lf 1071953480082833550))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 7852679251) (lf 112710479126669)) (node (lf 819738705199775878) (lf 1663115) (lf 3482023) (lf 819738705199775878)) (node (lf 1008911880453062800) (lf 1540279456911474710) (lf 3473751) (lf 1008911880453062800)) (node (lf 133603213631667) (lf 15101304989) (lf 133051376877596) (lf 133603213631667)))) (node (node (node (lf 1105927) (lf 100617327796375) (lf 123710025179297) (lf 123157785346106)) (node (lf 97317584773261) (lf 106115557171361) (lf 139104933028053) (lf 97317584773261)) (node (lf 3959660571) (lf 183623811153934) (lf 3227941) (lf 3959660571)) (node (lf 1908903) (lf 66526963769369) (lf 3277173) (lf 1908903))) (node (node (lf 13356032135) (lf 106115288719513) (lf 1071983720075411622) (lf 133055269191766)) (node (lf 12013707411) (lf 6912925767) (lf 1024115) (lf 12013707411)) (node (lf 10478164998020038606860) (lf 1522279351851835410) (lf 3359031) (lf 10478164998020038606860)) (node (lf 4094009387) (lf 136904298930329) (lf 102264245534736) (lf 4094009387))) (node (node (lf 10403029131) (lf 103916399648939) (lf 130857723248842) (lf 138554706460786)) (node (lf 5838675991) (lf 15638012103) (lf 139104060407996) (lf 5838675991)) (node (lf 157231907782670) (lf 7852433429) (lf 3227973) (lf 157231907782670)) (node (lf 35737416622097) (lf 120960373571738) (lf 1245208) (lf 35737416622097))) (node (node (lf 3154255887) (lf 68723839311917) (lf 63228563054643) (lf 3154255887)) (node (lf 1253401) (lf 7315529805) (lf 3457297) (lf 1253401)) (node (lf 56628540203047) (lf 119311441748119) (lf 3244381) (lf 56628540203047)) (node (lf 133053390700723) (lf 14832738461) (lf 117659421818926) (lf 133053390700723)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 1013431976714698912) (lf 136351925076026)) (node (lf 7674638256168252850316) (lf 106115490054320) (lf 138555110105300) (lf 7674638256168252850316)) (node (lf 10537361555) (lf 6510223437) (lf 3162407) (lf 10537361555)) (node (lf 1515657) (lf 119311441764505) (lf 3375481) (lf 1515657))) (node (node (lf 110510650499207) (lf 136901614297241) (lf 16712016073) (lf 1835104)) (node (lf 14161207443) (lf 127008023044231) (lf 8389566557) (lf 14161207443)) (node (lf 103914386186381) (lf 14295916691) (lf 3211577) (lf 103914386186381)) (node (lf 1433647) (lf 9150593986187708924056) (lf 126453501706256) (lf 1433647))) (node (node (lf 11476787339) (lf 103366643826858) (lf 130857051963562) (lf 11476787339)) (node (lf 5838921751) (lf 15638143177) (lf 3162371) (lf 5838921751)) (node (lf 123705863938193) (lf 14832836821) (lf 3342667) (lf 123705863938193)) (node (lf 106114751783057) (lf 53332555767837) (lf 95667980976156) (lf 106114751783057))) (node (node (lf 122891) (lf 139100906021021) (lf 134156727894226) (lf 122891)) (node (lf 119307280507029) (lf 14832738507) (lf 3522841) (lf 119307280507029)) (node (lf 11745419399) (lf 999917878962176150) (lf 3440993) (lf 11745419399)) (node (lf 4094107701) (lf 139103322218701) (lf 136351119769646) (lf 4094107701)))) (node (node (node (lf 10134560903) (lf 35737953558553) (lf 16309346531) (lf 126456722931776)) (node (lf 1812111379) (lf 696397) (lf 1693419988130267192) (lf 1812111379)) (node (lf 12550627475) (lf 123709085556881) (lf 3359023) (lf 12550627475)) (node (lf 1400875) (lf 136903762043081) (lf 3187075) (lf 1400875))) (node (node (lf 1138699) (lf 16711622809) (lf 16040960171) (lf 1884262)) (node (lf 29139004497941) (lf 126458200121478) (lf 14020088509751603462204) (lf 29139004497941)) (node (lf 8117288054694580748428) (lf 16309182611) (lf 3408193) (lf 8117288054694580748428)) (node (lf 1360112928808026126) (lf 14832787611) (lf 138548129792016) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 102816283967642) (lf 1958119) (lf 13624500363)) (node (lf 118207768879239) (lf 181424519471114) (lf 3293443) (lf 118207768879239)) (node (lf 123708011454617) (lf 14832803989) (lf 3539279) (lf 123708011454617)) (node (lf 63225878470707) (lf 12839492372788570325020) (lf 117658213859356) (lf 63225878470707))) (node (node (lf 96216999387275) (lf 138551150198940) (lf 2007157) (lf 96216999387275)) (node (lf 119307280490633) (lf 15906513101) (lf 3359007) (lf 119307280490633)) (node (lf 15503515783) (lf 53332287348821) (lf 3162467) (lf 15503515783)) (node (lf 1499191) (lf 9298167940976408625308) (lf 123157516910646) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 193520556802136) (lf 138550679928886)) (node (lf 95667109314694) (lf 175926223011888) (lf 139104933028083) (lf 95667109314694)) (node (lf 1269787) (lf 5436432455) (lf 3522847) (lf 1269787)) (node (lf 1450151) (lf 53332287332377) (lf 3309933) (lf 1450151))) (node (node (lf 13355835527) (lf 66524816023577) (lf 1071984270166999206) (lf 123159664394326)) (node (lf 5570256915) (lf 14228750536) (lf 136905574121656) (lf 5570256915)) (node (lf 51131384569883) (lf 123159329702032) (lf 3277107) (lf 51131384569883)) (node (lf 12550758539) (lf 136903762026649) (lf 83572547584016) (lf 12550758539))) (node (node (lf 2885902347) (lf 3959840811) (lf 16040878251) (lf 2031736)) (node (lf 1237015) (lf 5973286921) (lf 139104597410012) (lf 1237015)) (node (lf 19193348118) (lf 6241853525) (lf 3547567) (lf 19193348118)) (node (lf 1071952929991475342) (lf 122060556353738) (lf 117657945423896) (lf 1071952929991475342))) (node (node (lf 112159850864778) (lf 35738221977629) (lf 7852679219) (lf 112159850864778)) (node (lf 963853893275631750) (lf 1679437) (lf 3514795) (lf 963853893275631750)) (node (lf 19596214316) (lf 1540279456911376406) (lf 3490135) (lf 19596214316)) (node (lf 133602945163411) (lf 16980353237) (lf 136349911810076) (lf 133602945163411)))) (node (node (node (lf 1006706695) (lf 101167352135846) (lf 123709890961569) (lf 126456320278586)) (node (lf 6493974569610265067656) (lf 106115557105825) (lf 138555110105330) (lf 6493974569610265067656)) (node (lf 3959644179) (lf 183623811121166) (lf 3260709) (lf 3959644179)) (node (lf 1515697) (lf 103972048106303450790821912) (lf 3309941) (lf 1515697))) (node (node (lf 7305658333200028598407) (lf 136902151184567) (lf 1908841) (lf 136353804124246)) (node (lf 14161191059) (lf 127008023060679) (lf 1024059) (lf 14161191059)) (node (lf 103914654638235) (lf 14430150867) (lf 3424567) (lf 103914654638235)) (node (lf 4094042157) (lf 136903761928345) (lf 105562780467216) (lf 4094042157))) (node (node (lf 11476770955) (lf 103916399648923) (lf 130857723248810) (lf 138555109113976)) (node (lf 47832447000599) (lf 14564335817) (lf 1139544861982818492) (lf 47832447000599)) (node (lf 88521223381137) (lf 14564368595) (lf 3293509) (lf 88521223381137)) (node (lf 35737416605713) (lf 122059885199514) (lf 133051108442136) (lf 35737416605713))) (node (node (lf 139279) (lf 68723839311901) (lf 134706483716275) (lf 139279)) (node (lf 10330573028832560988180) (lf 5436448781) (lf 3490065) (lf 10330573028832560988180)) (node (lf 1324087980348203014) (lf 122610110881943) (lf 3293533) (lf 1324087980348203014)) (node (lf 133053122240658) (lf 16980353181) (lf 123156980039726) (lf 133053122240658)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 1013431976446263456) (lf 138550948364346)) (node (lf 7674638256168252850312) (lf 106115490054304) (lf 2039929) (lf 7674638256168252850312)) (node (lf 102814874558603) (lf 6510223433) (lf 3309863) (lf 102814874558603)) (node (lf 1908921) (lf 123709622509769) (lf 3424633) (lf 1908921))) (node (node (lf 10268844169) (lf 12953526425) (lf 136355080093896) (lf 133055940280416)) (node (lf 12013756563) (lf 126458200129735) (lf 8389566525) (lf 12013756563)) (node (lf 121508719763613) (lf 16309215443) (lf 3277113) (lf 121508719763613)) (node (lf 11142049619144025096206) (lf 14967087315) (lf 1179664) (lf 11142049619144025096206))) (node (node (lf 13624270987) (lf 103366643826842) (lf 200118431744044) (lf 13624270987)) (node (lf 100615582834835) (lf 14564270217) (lf 3227907) (lf 100615582834835)) (node (lf 123708011454621) (lf 16443449557) (lf 3359055) (lf 123708011454621)) (node (lf 12953460881) (lf 68725987057741) (lf 100066027552796) (lf 12953460881))) (node (node (lf 3154239495) (lf 139101174472861) (lf 134156727894194) (lf 3154239495)) (node (lf 88520954929289) (lf 15906480331) (lf 3244315) (lf 88520954929289)) (node (lf 15503581351) (lf 999917878962077846) (lf 3490145) (lf 15503581351)) (node (lf 7852204085) (lf 123709890863261) (lf 102266795671606) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 66524816023607) (lf 16242229475) (lf 1572928)) (node (lf 3422724115) (lf 178126521466952) (lf 1693419988130136120) (lf 3422724115)) (node (lf 12550627467) (lf 123709085524113) (lf 3440943) (lf 12550627467)) (node (lf 1342104577746755594) (lf 119311441666201) (lf 3219847) (lf 1342104577746755594))) (node (node (lf 1006739467) (lf 1531963) (lf 15906660555) (lf 133056342933606)) (node (lf 86321931657363) (lf 1646665) (lf 139104664527069) (lf 86321931657363)) (node (lf 8117414157133615939732) (lf 1089988771796639890) (lf 3440961) (lf 8117414157133615939732)) (node (lf 792729753094504590) (lf 14832722075) (lf 85772107743256) (lf 792729753094504590))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 1958063) (lf 7453250302387237781643)) (node (lf 118209782161559) (lf 1679563) (lf 3326211) (lf 118209782161559)) (node (lf 123708011454609) (lf 1761367) (lf 3342675) (lf 123708011454609)) (node (lf 63225610002451) (lf 15101305045) (lf 123155772080156) (lf 63225610002451))) (node (node (lf 96216999387271) (lf 138551351550108) (lf 68727597867123) (lf 96216999387271)) (node (lf 6789122479188201341064) (lf 14027432077) (lf 3408159) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 53332287348809) (lf 3342691) (lf 100617059360903)) (node (lf 31339772698647) (lf 1843423) (lf 126456051843126) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a328c33706e5 0x169427e4653859e 0x51c32bc53b0cab 0x196e2cc851e8cb3) (w 0x173232ec5a50a75 0x197e3238635071a 0x14022a2c4e90a89 0x150a330c5810b32)) (q (w 0x198e282828909ce 0x165a332c10704ad 0x19a629f86678b32 0x166a335c2cf0769) (w 0x19b6283849f09d2 0xa9a337c41d0849 0x169428e439f873e 0x165c2cc85748ce3))) (q (q (w 0x19ce32a85728b2f 0x16942ca46758296 0x19e62d285728cef 0x8422c1c4e50b05) (w 0x19f610a867b8312 0x14b232ec65d0a39 0x85c10846778cee 0x1a0617986528cff)) (q (w 0x141a341c5730815 0x1a160a4850789d2 0x71a277c57909dd 0x67412c46878346) (w 0x5240dc81070d13 0x13f627584fd0a3a 0x1a2e06d817f0425 0x1a36290858b0a05)))) (q (q (q (w 0xdda347c2630bc5 0x5ec300469181ba 0x7a400546938c7a 0xb2416783768d2b) (w 0x1a6634681488d2f 0x524332c25f0cc9 0x139429d8503050a 0x13ae28e852109d6)) (q (w 0x12aa28ec0cb0295 0x121c23c469b8742 0xa1c32b814a8d3b 0x15de2bc85768d3f) (w 0x162c2ac46a18a86 0x148c2bc855a8d47 0x138e271852e8ab7 0x1a9608a81190015))) (q (q (w 0x144c14f84e10aa1 0xfd41f882a68d4f 0xe561ca839e87e3 0x14821cfc1810381) (w 0x15040dd83f589ca 0x1aa62d2852c8a83 0x14ea334c669093d 0x139c29846ab8d52)) (q (w 0x1abe28282050d5b 0x14042b1c5990ac5 0x1582359c3670d63 0x1ad62ca85618b4a) (w 0x81a35bc4e30a01 0x3aa35cc5050d5a 0x13a429246bb8162 0x14961f582a689d3))))) (q (q (q (q (w 0x17f42fd83810c09 0x1afe2b085728d7b 0x14122d0c5a30b41 0x87c31c44e789ce) (w 0x142a282c5fd0c36 0x14d60b385350b3e 0x143c0f084db0a4d 0x1b062a4829e89b7)) (q (w 0x13860b384e10a25 0x134a289c4870951 0x47c12c46c38802 0x1b1e0c684aa8d8b) (w 0x952364c27304ad 0x15ca365c25700b2 0x1a8414346cd8ce2 0x1b460d0800a8d9f))) (q (q (w 0xce41ba46d38bde 0x1b5e0d181c08dab 0x113a36cc1a308a1 0x16942ab46db883a) (w 0xc3c2d2c5730aaf 0x1b7e35185028dbb 0x196c29746e1861e 0x196e0c984aa8a5f)) (q (w 0x8b40ae829b075a 0xd7409c80c48dc7 0x1b86370814a8dcb 0x1394373c5030295) (w 0x1acc0a544e58a42 0x1b9605586e48a43 0x52a374c181038d 0x14d411446eb8cc6)))) (q (q (q (w 0x1bb61f6813c8a6b 0x712377c4e50375 0x1bce0b986f183a2 0x1bd6307810d0bc1) (w 0x1bde06b81e30421 0x17b62f683810be9 0x9522fac1cd0511 0xa1237cc19d03b6)) (q (w 0x14bc0de46fb8a76 0x13562ce84d48a5f 0x1bf60b380030a12 0x127a24ec42f0939) (w 0xd6406246ff871a 0x6e432e82868e03 0x81433b84a08cbb 0x87410f85d08e07))) (q (q (w 0x1a2612f86888e0b 0x1bfa383c221093d 0x5b421146ff8442 0x15402b84548e13) (w 0x11f412f84ca8e17 0xf9e1f385248e1b 0xd5c2484525878e 0xa1435582028e1f)) (q (w 0x1c4e1de82588e23 0x70a38ac11d0791 0xd4c19f4717830e 0x8060b682008e33) (w 0x154a38dc35b0999 0x9cc26545538b3a 0x1c7e0e685b68e3b 0x88431147218be2)))))) (q (q (q (q (q (w 0x1c9619b83ce8e47 0xa9a2c0c5990b01 0xb41bc472787c2 0xd5415347298052) (w 0xe441cb82a68e57 0x1cbe1d482a68e5b 0x127a398c3df0e4d 0x76c12e4733870a)) (q (w 0x12940cb84a88e6b 0x1ce617283ce8e6f 0x80a39dc3f50371 0x13542a4473d89c6) (w 0x125226ac29f0006 0x63c14b45498986 0x79410a42998532 0x105c17d84128e7f))) (q (q (w 0x1d0615082a50766 0xa5a3a1c1e504b9 0x1a9c0b347458456 0x105416784128d4f) (w 0x1d2616582b88e8f 0xdd2367c6cf080d 0xb7c1e5474b866e 0xe54348474d87d6)) (q (w 0x1d3e1c184068d23 0xdd23a8c3e30995 0x16aa3a9c3790596 0x59a2f5c5eb00da) (w 0x7cc23384db89b6 0x1d5e19b86448eab 0x117436d47598962 0x51c35883648db7)))) (q (q (q (w 0xf3c17a83c88eb7 0x2dc12781208ebb 0x1d8606681468ebf 0x11d23b1c1e508f5) (w 0x1adc0a54765883a 0x9bc14247678406 0x1dae23884908ed3 0x972334c6690509)) (q (w 0x1afc205476d8896 0xa5a3b7c3670d7f 0xe94153477182a2 0xe8c39747738756) (w 0x1dd6339840a8e5f 0x1bc18c87778292 0x1dee08681468ef3 0x1d8406683830d65))) (q (q (w 0x1c5e38b81c68efb 0x11523bfc4590899 0x1694185478185ca 0x1ab42b347838816) (w 0x97c12c46ad8406 0x1e1e0ed82028f0b 0x52a3c4c6b70405 0x51a3c5c3650d62)) (q (w 0x1acc0a3478d8eea 0x1d0a3c7c0d50d67 0xc5c2054791834e 0x5be0b784228f27) (w 0x1e560bc82310425 0x1e522a8c551053d 0x9dc3b8479581b6 0x1e5e20c84548ee3))))) (q (q (q (q (w 0x101c296c6790a59 0x10e426946798406 0x159e2bc85668f33 0xdca3cdc15b082d) (w 0x15143b4479d8576 0x151c299479f8af6 0xdcc01583748a67 0x12aa3cec79d0f43)) (q (w 0xab41b147a38466 0x1e9e06a81468f4b 0x84a3d4c333054d 0x158c1b247ab831e) (w 0x8ac10747ad8aea 0x109c0c484aa8f5f 0x117426947b18866 0x15362a6829e8f67))) (q (q (w 0x1094213802d0571 0x1ede24384c68f6b 0x1ee616f83e1078d 0xa7a3ddc3e70f6d) (w 0xb7c1e3454f8a9e 0x1efe24a84748f7b 0x10223e0c2270509 0x1bc3e1c30d0b4a)) (q (w 0x140c0a447c58632 0xf1a2acc5590b16 0x47c1e747c786aa 0x1f2e066876e8f93) (w 0xf1a3e6c0d50405 0x1e7c20347cf888a 0x10541aa84168f3f 0x1f4e13882568fa3)))) (q (q (q (w 0x9723eac3f1098d 0x89c33447d7820e 0x1f6e03781488fb3 0x1f761088029041d) (w 0x3123efc22f0951 0x100c39247e1815a 0x15261ad85488e4b 0xa26ec4dd0005)) (q (w 0x135c00144df89be 0xe26c800289af 0x59a26cc50902cd 0x14340b345098a16) (w 0x143628781668a17 0x7ea0b3c51102cd 0x152c14f41fb8a56 0x13ee2d184fa853f))) (q (q (w 0x13b2278c59909e1 0x15e427944ed8b16 0x13d62a384f489e7 0x1452287c59d0af9) (w 0x167428c45118b3a 0x14262cf85088a2b 0x135a14fc59f053d 0x164c28544d78b26)) (q (w 0x14662c9854c8a17 0x1432001c5890005 0x15c42b7450d8b12 0x13762b884dc8a57) (w 0x13e22a3c5710a9d 0x14e429444f98a72 0x137e29c84de8a53 0xa1229cc3530ed5))))))) (q (q (q (q (q (q (w 0x1bc3b3454b84c6 0x153e05a867c8a9b 0xd922b7c545050d 0x11ea2b8c49f0d6a) (w 0x15322bcc47706a6 0x1564188454d81aa 0x34c06884de8ab3 0x9b4270457d8296)) (q (w 0x162e0c182128b13 0xfdc18e81550829 0x166613984cc8b27 0x1d6a2cec187041d) (w 0x1514142459f819a 0x15c606785708b47 0x2a35ac0cf06c9 0x8842b8476b804a))) (q (q (w 0xe14066878a8ae3 0xa14386849e8fc7 0x15a42b085450b2a 0x115c2a385868e1b) (w 0x1e84058800a88af 0xf1c1e4805b06ea 0x1f9610b87688b0f 0xf1a3f3c48d098d)) (q (w 0x153a3f4c32905b6 0x9c1bc454f8176 0x1fb624884c68fd7 0x1212337c45d0cdd) (w 0x11d20fbc4a103ee 0x126a198c48b0662 0x5426f41f783ee 0x56187830b008a)))) (q (q (q (w 0xd9c051832d0abe 0x10c424d40a386c6 0x1fbe21f83cc8943 0x1fc628c856d07b9) (w 0xb723f9c40309a5 0x116187830b008a 0x161a185c2f90121 0x101a2c3c403066e)) (q (w 0x1c92350c2850d42 0x47c39c47f58232 0x47c17283ca8e73 0x47c17283cc8fef) (w 0x11400a85548ff3 0x1163f08100802b 0xd922aac2db0619 0xacc21647fb88ca))) (q (q (w 0xb3421342b38306 0x9cc12c47fd885a 0x1eb63d684068fff 0x1b3a400c11b04ad) (w 0xf6c203480384c6 0x127c25b8284900b 0x20262bb840a900f 0xdda405c1ef04b9)) (q (w 0x14cc3c3480d8562 0x45e08b82588f0f 0x2e419f480f834e 0xb7c3dc88118796) (w 0x204e1ff82a507c2 0x41240ac45b0899 0x1b9614b81030dca 0x83a3f6c4590fd9))))) (q (q (q (q (w 0x2ac062481783ca 0x1022055c103020a 0xfa4153481987b6 0xc0422d43e987da) (w 0x154e2a986c09037 0x962360c22f0529 0xca41e3481d898a 0xe741c982a6903f)) (q (w 0x208602c81a88727 0x1ed621282cb0f69 0xe9e1d783a7054d 0x194a411c23b0535) (w 0xf1a329c35505f6 0x100c3d948119022 0x209e11d84aa904b 0x1dfa414c2770999))) (q (q (w 0x944229477f85be 0xb7c3a68459099a 0x96405b81ee84a3 0x1344128482b84aa) (w 0x117420f42518efe 0x20be0f18214905b 0x11ea418c4330f45 0x32c0a34833867a)) (q (w 0xc0417b83c6906b 0x20e61f587b6906f 0xe4a2c5c0db0b15 0x20de19b8403106e) (w 0x20e241dc1e504ad 0x1cda41bc393106e 0xf8c2084839890e 0x20fe2468736907b)))) (q (q (q (w 0xa9a35ac3830d69 0x15f23f3c3e70fce 0xa9a2bec1490216 0x15841b147ed8fda) (w 0x165e2cb84069083 0xa5a421c0d50295 0x163c2414845845e 0xbd439548478a8e)) (q (w 0x212e08f87909093 0x213619d80e106e9 0x163a427c1e904b9 0xe04205458f8a8e) (w 0x10cc11e84aa90a3 0x215623f866890a7 0x1d9a3f6c3f10fd9 0x8e425548578196))) (q (q (w 0x216e1ab849290b3 0x69c12c485d894e 0x21860ce81b890bf 0x1b3a3cfc3db0f3d) (w 0x1812367c26f07b6 0x15ec2044863844e 0x219e0d1825c90cb 0x1022434c41d08a9)) (q (w 0x12bc2fb486b8632 0xe3411386a090db 0x43c08884de90df 0x894134828490e3) (w 0x13660e584d890e7 0xa9a43ac44b038d 0x59a1f9c3f707e6 0xc642d548778396)))))) (q (q (q (q (q (w 0x21ee08d825890f3 0x21f61ab834f08e9 0x96243fc07f0389 0xd5439348818346) (w 0x148606685208e4f 0x7da2d2c5a50619 0x8dc14d41f78b1e 0x7a412b458f83ae)) (q (w 0x2c34a88329107 0x221e0bb81c0910b 0x222612c80b704a9 0x18da445c573080d) (w 0x12bc256860d03ca 0x223e1f383c8911b 0x1c0a448c1690375 0x1094216842f02d2))) (q (q (w 0xa9c1aa83c88e07 0x2256106825c9127 0x11ea44bc0b30015 0xb2c15d489983d6) (w 0xce444dc37906ea 0x227e19b847a913b 0x2262450c1ad0df9 0x1d7444948a3866e)) (q (w 0x22960c6842c9127 0xabc1534425884a 0x81c0ce8734914f 0x1f1e22287c68e6b) (w 0x114a454c4c30925 0xc0616f83cb0602 0x22ae01280270859 0xde41ba82af1125)))) (q (q (q (w 0xcfc1a883ca855f 0xccc44748938f92 0x9b43534333854e 0xeec1268452915b) (w 0x1c4a457c4c70992 0x13441e54713898a 0xf0426948b188aa 0x93c45848b38876)) (q (w 0x132a389c7130996 0x10f412684d3076e 0x7ac45788b30e26 0x121c23b84750176) (w 0x113c17b84548e27 0x139627281bc85ef 0x1c415683190dc1 0x1b8631a85b70c7a))) (q (q (w 0xab418748af8c56 0x3a415b802e9163 0x18aa15bc3ad0732 0x138c10380d50e4a) (w 0x18f40b681bd0a3e 0x76c2f8807b0c02 0x68c12982df08ee 0x7ac43e82a7033a)) (q (w 0x11dc23a80bb05aa 0x4f414d827e8a3f 0x16962d2840a9167 0xa9c17b84d10601) (w 0x1d6a45ac87d05aa 0x22de300862b01aa 0x18ac45cc2ad0a41 0xd9245dc63d0b9a))))) (q (q (q (q (w 0x1ac45d48bd81aa 0xcdc45b42b7856e 0x41c23a837b0652 0xada28fc51f116a) (w 0x1c9c3fb800b032a 0xea41ff83ad0312 0x147c25381eb06f6 0x11d419b84770176)) (q (w 0xade11e83b0832b 0x3a401748b58542 0x1594351831100d6 0x18ac1bd82ad06c6) (w 0x33c35686b4805f 0x18a431985ff0b96 0x2c0c4802f01d3 0xca40ed82db05ca))) (q (q (w 0x17c2017c0bb042e 0x15a429986010402 0x18ac1bd82ad06c6 0xbc40a845f01d2) (w 0xadc16583af05ae 0x1c4c19b8195116a 0x85c43e832903b6 0x11dc23a851f094e)) (q (w 0x3a608685e2805f 0x12bc31d41958c22 0x10cc3da42018c1a 0x11d43d9845d06d6) (w 0x3543b3402f805e 0xbe0178736856f 0xdae31e82ad0621 0xbde17b845b089d)))) (q (q (q (w 0x70c0e080530ed5 0x1ad612c88890a3f 0x1dae0bf80db0429 0x15e623b85790929) (w 0xf3a2cbc597093d 0x1ff415c48158176 0x22de20e842c916b 0x22ee30e82ad0c31)) (q (w 0x70245fc41d084d 0x10b2460c18f0312 0x1c6c24848c38552 0x210615688408e37) (w 0xc32247c71b091d 0xcec44d471b8aae 0x231e18c840a918b 0x1322464c45d0855))) (q (q (w 0xbfc03448cb890e 0x1c9204bc08f012e 0x117c34342ff80ae 0x23360d184548d0f) (w 0x392467c2390535 0x21fa468c3750f42 0x9fc12c487f82ea 0x5d403f81be91a7)) (q (w 0xc7c15341bf83a6 0xb44190431d863a 0xa40e242fd85fa 0x83c44b84d10046) (w 0x63425348d58426 0x124c1ab86c691af 0x4641e548d991ae 0xa8419348db85ca)))))))) (q (q (q (q (q (q (q (w 0x9d443d4325864a 0x21ee1398294864f 0x21ea02dc05b0241 0x46c1e448dd8472) (w 0xabe20182ae91bf 0x15c22adc55b0375 0x8bc1074571870a 0x17b62f685ee91c3)) (q (w 0x17be30a83850b85 0x1722471c22f0955 0x18e2472c381070a 0x174647285d10706) (w 0x239e313838d0b8d 0x7c2474c22b0535 0xc8a475c4710176 0x23b620882a3054a))) (q (q (w 0x17462e888e70c5d 0x1e72374c4610dd1 0x18da477c373059a 0x702478c5cf0706) (w 0x2cc0f848f380aa 0x134a47ac213041e 0x23cc0e248f788be 0x64c0c681c491e7)) (q (w 0xdcc16684aa91f3 0x9640d08896859b 0x9c414b48fb84ae 0x9c40f548fd8476) (w 0x1a247fc0ad0fc2 0x4342eb490180a2 0x241603d814a9207 0x1c9a483c07b0291)))) (q (q (q (w 0xa941d84909872e 0xd6c454490b8542 0x194620186509153 0x163a36cc45f0db1) (w 0x2394473490d82b2 0x239e0a888fc91cb 0x1f2a166c39d0599 0x1404247cb8706)) (q (w 0xffc3dc40838106 0x9461f58250810b 0xab418c8071061d 0x1fae01187ea8f73) (w 0x48600280070241 0x16f247ec577080d 0xc642d4490f8632 0x244e39787de9223))) (q (q (w 0x245603581690389 0x190a48bc4af0c61 0x8c1094919855a 0x247618c85b69237) (w 0x113c226805d0351 0x247e0c388f4889f 0xdd245ac8b50859 0x2c4072492186a6)) (q (w 0x24961ff83ca9247 0x95a493c30500d1 0x37c10849298162 0x24b60c388169257) (w 0xa521a9c3530925 0x205412b492f83a2 0x117c35a4815823a 0xcdc3d049318346))))) (q (q (q (q (w 0x42c08484de8f43 0x24d608d83ca9267 0x20b6228882d08a5 0x84249bc1e504a9) (w 0xa60f288170052 0x132a247c48f0991 0x1caa49cc539077a 0x1cae1ba83790596)) (q (w 0x24ee24683550951 0x12aa48dc0251235 0x39a168c2d1059e 0x24fe1cc893d875a) (w 0x702249c1e50925 0x117c385465b8cb6 0x384108470b8d0e 0x250e0bd82129283))) (q (q (w 0xf3245ac17b1169 0x217447149458896 0x251e08e851e90bb 0x12aa051c2ad0145) (w 0x1b924a4c4a710b6 0x57414d84130322 0x16402e87248dcb 0xb1c1be86a680bb)) (q (w 0x102c20482f10366 0x15cc044808b050e 0x140c32a84ed0a76 0x8c40b982128117) (w 0x84c06d81608367 0xbc624384a6858f 0x171a276c27304a9 0x5822e3c0d50196)))) (q (q (q (w 0x334305494b87de 0x3342fd494d8b86 0x6e22e3c5c70b82 0x5b437746cd8d9a) (w 0x18140b68640929f 0x1d7439583c892a3 0x19424a9c403066e 0xc42164c2c9059e)) (q (w 0x255e156895580f6 0x241a4acc0d50409 0xa124adc53b0caa 0xc1422d495d843a) (w 0x21662198858860b 0x257e31d84ad0c6d 0x1baa430c3f510c1 0x189a4b0c1cd00da))) (q (q (w 0x16424b1c40301aa 0x1c7c30f45298a52 0x94422f882092cb 0x11e2226c44d08a6) (w 0xf4c2a3482183ca 0x1626134858892cf 0x25a61eb83d30aa1 0x259a1c4c3890f25)) (q (w 0x30419f479387ae 0x25ae08f800a92cf 0x1c52362c1a70d89 0x6940e1496d867a) (w 0x10b445582b892df 0x137c4b442b98ffa 0x22ae19e84788ffb 0x7121d6c3ad0951)))))) (q (q (q (q (q (w 0x11f424e497180d6 0x25ce22c83a6893b 0x11e23eac4590fa9 0x19540a44975876e) (w 0x1954124814692ef 0x1404120873c92f3 0x25ee122873d828e 0x25f632a853b12b9)) (q (w 0x18b24bfc9790a75 0x260e30589818962 0xf224c2c2790995 0xe9418e498787fe) (w 0x132a18ec413082a 0x7fc0a54989890e 0x262e22d882c83ff 0x105420b83f70e5d))) (q (q (w 0x245e48b860a87ef 0xebc1d384590f75 0x263e20e8712931b 0x13724c8c3490909) (w 0x6e203bc07700e6 0x1e4c43b49938d1a 0x265e256862c932b 0xe3e14f856b071d)) (q (w 0x31c33888910425 0x15ae143869f0a76 0x23cc46a489180f6 0x23ce0c982f091ab) (w 0x23d2419c1e71065 0x1cbc209499982e6 0x5a406382129337 0x56c18e499d8296)))) (q (q (q (w 0x123421d881082b7 0x267e0eb829a863b 0x18940e680710371 0x268e10f82849343) (w 0x210a4d2c21f0bad 0x12d433449a780de 0x1a0e18c8682896b 0x17fa4d4c1a30385)) (q (w 0xc6445881a3110e 0x15cc28385571086 0x221e03588c70af6 0x210c4d5c6550d05) (w 0x8640e78166935b 0x1e4c2c48285050e 0x15cc29d840912d2 0xc640e7c8430caa))) (q (q (w 0xdfc35e86230c9e 0x26a403588870702 0x1a240dc488786be 0x15142748689850e) (w 0x26a618c840b0af6 0x26be2fc81cd00da 0x26ba4d6c07b1359 0x22b24d7c9ad0236)) (q (w 0x1bac34f831b0432 0x1b418dc0d5039e 0x1af4311864f039a 0x26bc1c0837f06fa) (w 0x5941af88870be2 0x15ec12f856e910f 0xc640d1840b04b2 0x15be2fc811b0392))))) (q (q (q (q (w 0x1bc456c6750815 0x15be2b780d50632 0x17e4036811b1351 0x7242b785f1135a) (w 0x193c037831a8adf 0xdfc1be86bd0c46 0x221c0e4856f0702 0x6ca18dc16506be)) (q (w 0x6da2b7c14b018e 0x964109819d02d2 0x52c12f8107018e 0x13a428382870292) (w 0x26ac2b741b78a8a 0x6dc2bd88c68adf 0x1bc2b785f1039a 0x18740638942910f))) (q (q (w 0x141c2ab87b90296 0x15bc2bd85730be2 0x221c18c806f0816 0x45e0d081168adf) (w 0x71c063806b0d3d 0x45c12f81870366 0x12b431048878342 0x26ae0b988d49353)) (q (w 0xc3c1b084b90d3d 0x15742bd83190812 0x17c40e6806d036e 0x221c00549ab9356) (w 0x221e0e486f70d16 0xc3c32082a90855 0x64c0c383191162 0x17c403681b70aba)))) (q (q (q (w 0x193c4d581c9110e 0xc6c2b783810c46 0x12ec203488782ca 0x15cc25dc49f050a) (w 0x140432a86670a76 0x14ec2ca84ba9357 0x12ee29886a90aee 0x2456421891512b1)) (q (w 0x2154334848103c1 0x95c001825f0a4e 0x10c00b81db014a 0x1e9c4ac8203020e) (w 0x26ac25d80d51086 0x16f411f85ab043e 0x16da001c3810b5e 0x1adc4ac4017910e))) (q (q (w 0xe00185ba8a4f 0x5e00b82310636 0x6fc18dc07d0015 0x74c0d181c31112) (w 0x9fc12b46b784fe 0x5c0a786b690ab 0x10741a087be910f 0x22ec256832d0c42)) (q (w 0xca400c89330abe 0x1e9c45e83670212 0x15cc28385611086 0xf6c06a84070af6) (w 0x188c2ed85f90702 0x137200cc35f0c4a 0x52406980d10216 0x59c283807b0296))))))) (q (q (q (q (q (q (w 0x101c0e582250af6 0x175c1ed86cf0f3e 0x13dc08947bf8702 0x1cc05284d789ae) (w 0x80c0a5814702d6 0x26ac25d879f12b2 0xe043df821f01aa 0x41c0ed885480e7)) (q (w 0x1cc32440a58406 0x42403b416b847e 0x21dc28388430f4e 0x1e7c20382190af6) (w 0x210a03bc3db0d9e 0x12b4241410980f6 0x151c2c882ed097a 0x72c10c887709c2))) (q (q (w 0x15cc14384090ed2 0x13fc32a85a10a76 0x1dc1bf837d0212 0x179c30283db04de) (w 0x221c2f8816b0c9e 0x1de00b814f0032 0x21540f284ad0bc9 0x13de34681bc8907)) (q (w 0x31c2c8c19d09c9 0x83c108825d02d2 0x1b3e42f800a8d1b 0x217e3ca87bf84fe) (w 0xca441048878dee 0x26b60d388d29113 0x1b724d8c7950015 0x1b761558389062e)))) (q (q (q (w 0x94c0c1841f08a9 0xa406d82110426 0x221c08f83c50016 0x1ec34641838dee) (w 0x192a4d9c1e5110f 0x53c0c149b5895a 0x26a60f289a88307 0x1de00b818300ed)) (q (w 0x175c2ea818f1229 0x26ac25d823f00e6 0x12ee10b83810f3e 0x201a241c79f0905) (w 0x15ec2ba85450cce 0xc5c3fe45d5842e 0x1754203840b00ea 0x51c0a480d301a2))) (q (q (w 0x26ac25d8483020e 0x2082241c381042e 0x11f423f86210786 0x21542ba8667093e) (w 0x641ed89a9080e 0xe0410b84830bb6 0x24542f6447f8c92 0xd7c3028109031e)) (q (w 0xfc26a4483842e 0x4b406980d105de 0x215408381470292 0x102424189b503ca) (w 0x195435484fb0aee 0x14f42a1837f06fa 0xf6c137879f0a76 0x188c32785e70ed2))))) (q (q (q (q (w 0x53c03b821708fe 0x19544d34017802e 0x95c12f82850a76 0x141408d854d03b6) (w 0x1bba01fc61b0bfa 0x31c0b481cd00da 0x1bdc108820f0da6 0x223412e82310f2a)) (q (w 0xfc08d861b0b66 0x59400b85b30c76 0x1aa405287a6807f 0x3543b4853b0caa) (w 0x186c2ef85fd0a0a 0x223442a40778c76 0x36c4b540a58c76 0x2234177c6f70422))) (q (q (w 0x1dc05282310c76 0x5e00b803f029e 0xcb408984f90abd 0x68c2f8403f814e) (w 0x17ac0e6865c80ef 0x6742d581a30be2 0x29e03d8076814b 0x1da089c0a51086)) (q (w 0xb04241c79310ee 0x35420383670816 0x12ee14382850432 0x10240d882ed08ad) (w 0x11f424181b1897a 0xdec1bf837d0952 0xa1c14282190976 0x16842b1853b0ae6)))) (q (q (q (w 0x44c27f85010caa 0x97412b825f014a 0x72436b8720814b 0x14ec103828702d2) (w 0x354280865509c6 0x1ec38b85f085db 0xbb4089884300d6 0x11bc17b411383b6)) (q (w 0x294089860085db 0x44e48e8408814b 0x115e42186550ae6 0x17c411485450be9) (w 0x10240d185370af6 0x115c2d588790a1a 0x264c4214229892e 0x96405382288907))) (q (q (w 0x97c13682690972 0x222a25dc0ed014a 0x53c25d44bd86f6 0x5c11e811b002e) (w 0xbb617684a889f3 0x84a27cc4f90c91 0x129c29bc0f9031a 0x153611a853d8952)) (q (w 0x13e12c804f0285 0x17c4390807b0d3d 0x64c10980c70382 0x13c12f824d031a) (w 0x30425587950016 0x7942a6849310b6 0x13e11a86f7029e 0x84410780f90d8d)))))) (q (q (q (q (q (w 0x8d408d804f0bab 0x1a7a027c4f9002e 0x12243f044f980da 0x1152244c4a90202) (w 0x86443b45db88de 0x175c2a38711050e 0xb041ed83d30972 0x14ec2b98367080e)) (q (w 0x1e3428086550ac6 0x35430042c1828e 0xe9c17382c10bd7 0x6fc2f882ed06f6) (w 0x7bc12981db020e 0xb0605b800b016e 0x5c0278165023e 0x17b613f825485cf))) (q (q (w 0xa1a310c26f0bc5 0xdfc1be86210362 0x168429d8573080e 0x18043d384ff0caa) (w 0x1b4e15687088c43 0x14042f885e10b02 0x175c3d381a3083a 0x11f420c862107b6)) (q (w 0x1912310c47b08f2 0xf0c31087fd895a 0xb9c2f6c1070bda 0x5c11e8649009e) (w 0x140c141873a85cf 0x1ec0a587670c43 0x9640ce81a30be2 0x211c0d8473b84be)))) (q (q (q (w 0x101c18b831506fa 0x14ec2b982870812 0x201e27f86550b42 0x1ec2f881a311a5) (w 0x86440388219086 0x76c06a873b0e22 0x11f40d8473b90aa 0xdec1bf837d0952)) (q (w 0x14ec2b98287080e 0x6c627f86550b42 0xdf624b84630e75 0x179413781b11041) (w 0x178a1bec37d095a 0xb9c1be85a187b6 0x6fa1bec017009e 0x6fe03d85f10346))) (q (q (w 0xba410c1b10295 0xb7c1e6847108e6 0x20840638489074e 0x7a40058031037e) (w 0x9bc1ed8855135a 0xdf425686030bae 0x13c0b282e7002e 0x12aa017c017047a)) (q (w 0xe9c15381bf886a 0x1d9c310884285cf 0x21fa1bec0d500f6 0xc5c3b7448983a6) (w 0x1922155c2ab06fe 0x11c0de402f805e 0xa4005437f82d2 0x8d437b89b08c43))))) (q (q (q (q (w 0x8d4177476f823e 0x2c2c5841e85df 0x94c08f83c508aa 0x8d437b82ef03ca) (w 0xbc11a86f710be 0x210a00bc017009e 0x1bc204802f8ce6 0xdec429404f8632)) (q (w 0x15cc458840b0c3a 0x210c28186550d46 0x53c2d7831900de 0x187a177c1650bf2) (w 0x73427c4017802e 0x5e00b863489f3 0x208612c828f0385 0x1bc2423c37b10b1))) (q (q (w 0x210c103806b02d2 0x101a378c1db01aa 0xe042dd48598702 0x21ae435840710bf) (w 0x21fe2f3891110a1 0xf6c327890f10a1 0x230a445c86b10fe 0x17942f0830f083a)) (q (w 0x5b408983db1222 0x1a8c2b9820702d2 0x1404281865509c6 0x19ba461c0d51086) (w 0x1ee415485ff0866 0x10242b98557061e 0x21e430183db0f73 0x1ec46185d70b56)))) (q (q (q (w 0xb6c43448c383b6 0x22c40d1830d0bfe 0x16ac43c860300de 0x141c29985570de2) (w 0xbb2378c57b0ae6 0x179420581a306f6 0x1bc408983db1222 0x8ec25688c30be2)) (q (w 0x1ee430142ed8c92 0x1ec22b85ab10f2 0x1e9c05387d688af 0x68c3eb46f19086) (w 0x141c37885ab0fb6 0x115c2f881130af6 0x13c2de4113895a 0x44e08984578c0e))) (q (q (w 0xdec20e86c70859 0xc3c20585e10552 0x195435185731162 0x1794378806f0a06) (w 0xf6c2eb85a91222 0x211c321442d895a 0x1a8c2b988b10816 0x1bc42185030caa)) (q (w 0x10b430385bd121e 0x5640a882ed0226 0x20842f841138476 0x1ac03d80a7020e) (w 0x19ba11dc8430f4e 0x17fc154841d114a 0x180c03788b1061e 0x12b411d85ab10f2))))))))) (q (q (q (q (q (q (q (q (w 0x181c4d385bc85db 0x15cc283855705da 0x544089888b0af6 0xd84187411382b2) (w 0x31c4a1863e85db 0x141c2ab814b1162 0x10241b0c57b0ae6 0x16e418c806f07b6)) (q (w 0x10b60f284ad0bca 0x22c406389430c85 0x15cc28385570296 0x1bc6037866f8af6) (w 0x1fe400588d9058d 0x102c1bd87df0e32 0x10b42de890f0de2 0x5640a8835f03ca))) (q (q (w 0x5c089822d0dee 0x5c089822d0baa 0x10b637985f0858f 0xd822eac06b00da) (w 0x16e4445831900de 0x19ba1b0c1e5095a 0x16f42ea888b121e 0x1ec216436186c2)) (q (w 0x15ec283814b00d6 0x10b610880c71116 0x5640a882c706c2 0x5e00b8113045a) (w 0x1e5a163c3810c8d 0x6f421182db033a 0x108e0b682ad12ae 0x18ea00bc0170c69)))) (q (q (q (w 0x10cc21545d5911a 0x9b413482288cdf 0xf4405380ed014a 0x9641e882ef08ae) (w 0x5c0b281370262 0x5c1e8804e814f 0x1af44d780768453 0x4c412c835f0452)) (q (w 0x29c00b8165026e 0x8a6296820280ef 0x3541c0821f0cf1 0x9a631286070c9e) (w 0xe05380770005 0x125c1dc83d10e75 0x53c300861f095a 0x1de32480170006))) (q (q (w 0x1cc053c6b70be1 0x29a039c019047e 0x12b410c88070212 0x181413780d50e22) (w 0x6413480730bce 0xf44001814f00ee 0x95a001c1db002e 0x215200cc1370262)) (q (w 0xc00cc0190772 0x1ce11e8003802e 0x17c4203806d10bd 0x1ac29881c50aee) (w 0x180406a82b70406 0x85c00b83d1029e 0x1cc0c7818903b6 0x1ec05340778006))))) (q (q (q (q (w 0x59423f8605056e 0xc10b81db00ee 0xe00b801900e6 0x1534039c35b0925) (w 0x15ba03bc0170006 0x45c00540a78702 0x15ec43541178d16 0x16ec03681cd036e)) (q (w 0x15bc2db41318702 0x188a134c14f0006 0xf4413483810262 0x4dc0a781170be2) (w 0x193a08bc0170006 0x45a053c5bd014e 0xc0f180770462 0x5940c18002822f))) (q (q (w 0x26d43274131822e 0x794098847f0307 0x6403b81170006 0x8b429e4003802e) (w 0x5440ac807306c2 0xc089822d002e 0x3e4363842c802f 0x8b400b8211041e)) (q (w 0xc0a881590226 0x33c38840038c6a 0xb541d84017843a 0x6625484a706aa) (w 0x170203bc07b056d 0x1712089c70510c6 0x173a08bc7050e46 0x3344824131895a)))) (q (q (q (w 0x9b609885d284d3 0xbbe0e981730389 0x7160b987ab0389 0x2fc0a1845900cd) (w 0x262426681ef0012 0x1f84059810080cf 0x1cdc289848d03de 0x4021b0c037047a)) (q (w 0x17d2216c037047a 0x7342a281b7042e 0x19e033825688af 0x5941f782750236) (w 0x11fe1d3836082cb 0x1344001814f08b2 0x1edc1f5847e8927 0x14b616f83cc88ff))) (q (q (w 0xd841d783a707ce 0x11fc0f7811d0176 0xc0b2814f0926 0x64c049436189a2) (w 0x12ac35d802305fa 0xe9c11e8037085a 0x249c265848d018a 0x95c36583b9023a)) (q (w 0x129a062c45906be 0xa1431e82170866 0xfd4351853b0846 0x140428186550b02) (w 0x1304300807b1086 0x5940a780c504be 0xd8426880030be2 0x13341dc825688ff)))))) (q (q (q (q (q (w 0x121c4ba87b68927 0x5a423582068a9b 0x10cc1bd819b117a 0x18f410b803710a6) (w 0x1a8c29d8423050a 0x138c2b1858107ea 0x140428186550392 0x191406a88430d3e)) (q (w 0x153403d84d10c02 0xd8423f849304be 0x134400185f102ca 0x1b3420441658c3e) (w 0x734038865c86c3 0x124e22183cc88ff 0x132c12b84cd0a72 0x14e61f782750236))) (q (q (w 0x87c336456f864e 0x18961c086010f4e 0xa1429d86550f4d 0x132c12f8601043e) (w 0x41c1dc862508fa 0x180410f80768c4b 0x42203bc25703b6 0x87c142853b0caa)) (q (w 0x189403b825f0c02 0x4262f880778c8e 0x1284232843103ed 0xab418a829f0b0a) (w 0xd9c2058407068a 0x199c2b18573117a 0x1b741c085010caa 0x188c2fc80d51086)))) (q (q (q (w 0x17c4259810900f6 0x134400181650c6a 0x133438c84928213 0x9d408d84cb1312) (w 0x26c20b2c32707de 0x2a0fbc6f7023e 0xa7e12c8795034e 0x10c611a86f70ede)) (q (w 0x8d421884c10a79 0xd6c11a82e68a7b 0xb9e26684c907d6 0x2a311c2e508a1) (w 0x189608f824f0fba 0x2c336c4d10c45 0x1894346824d0f2a 0x19e611a86f700f6))) (q (q (w 0xb9e2f8853d05ce 0x42229ec6c50015 0xb9e268800305ce 0xa7e37b81f7053d) (w 0x1154345c2e50015 0x84c3ca817b083e 0x1a3612686f709a2 0x191c1c087fb0935)) (q (w 0x158c0cd842f0c8a 0x1a7c28081c90cce 0x834217c07b0296 0x97c34680c701ee) (w 0xa7c31289b3110e 0xb9c30f86f70be2 0x42411886350212 0x24744b283608213))))) (q (q (q (q (w 0x9bc32442e78be2 0x7fc0dd43618bc6 0x151427485070bea 0xb0c1c741ff839a) (w 0x102c17483d3071f 0x15ec186830f0812 0x16c418c81ff0aba 0x18aa1e9c5fb0c62)) (q (w 0x426084849b8806 0x21922a3c54710ed 0x19a312c31903fe 0x13f429d406784ea) (w 0xf542a844fd8512 0x99c14246b787b2 0x19ee33d873e8d77 0x994365c0d509f1))) (q (q (w 0x18ec2fe85b30c1a 0x1bc610c808a8d9b 0x35418c82ab039d 0x73e2fb85ad0c2e) (w 0x16f44d0824309f1 0x210c28184af07ea 0x181a379c07b01aa 0x1ec0e786f3095e)) (q (w 0x25820e7c62b0d9a 0x210c18c81cd0de2 0x17dc30685ad01aa 0x90c0dc46cd80f6) (w 0x13e60e684f90de3 0x16e4211898f0b69 0x16041fa86a309f2 0x210c28085030962)))) (q (q (q (w 0x180403d84d101aa 0x73c31586f38d9a 0x22c20e7c1090be2 0x1f922adc16d0ab6) (w 0x52c32a81b10a76 0x35403d83db04de 0x1c8e2fb86170bb2 0x1c8c39dc4af0c91)) (q (w 0x90c120837c8e47 0x160426884228483 0x140c35183f50a02 0x1912211c07b1086) (w 0x108c31e876f931e 0x184430084238962 0x53c2f887230f2f 0x1834211873a8f57))) (q (q (w 0x73c2f887ab0bfa 0x268a0e7c1090c56 0x14ec27c85bb0482 0x210c281865507ea) (w 0x11fa211c07b01aa 0x1af43bc824b048a 0x1b3421185fd0b56 0x73c08485f10c56)) (q (w 0xe0410f86a08847 0x22f4054875488ff 0x72c3338563093e 0x210c37582b70a02) (w 0x185403d8381043e 0x87c32340a981aa 0x14ec350c28509f3 0x1ec42182410caa))))))) (q (q (q (q (q (q (w 0x25e437d42418152 0x183403d82b712f6 0x90606a82410a0a 0x8940e584e10d6d) (w 0x15cc1428287080e 0x1b740a486550a76 0x175c03d8263021a 0x17f42fb86050d7a)) (q (w 0x108c0a7862b0482 0x187c08485f1039e 0x9060c688f4839f 0x902211c1090c21) (w 0x1ada366c4ab0a26 0x15f42058407062e 0x14d22bec4e70aee 0xa1c144826704d6))) (q (q (w 0x14dc178426b8a86 0x12c411a86450a26 0x73e21181cf0e76 0x25da211c17b11e9) (w 0xa1c32e853b0496 0x19d633a84068a6f 0x1bc628183f50de1 0x1bc437dc2450291)) (q (w 0x14de03d853700f6 0x4242f886110e42 0x151e1ea85468de3 0x89417586dd0bc6) (w 0x15cc14284070816 0x1d561c086550a76 0x191c3aa80e90291 0x53c29b868f00f6)))) (q (q (q (w 0x18ac2f886110de2 0x3a631a81cf0212 0x187a084c98d0a25 0x85c10940e981d2) (w 0x53e0dd828902d2 0x15aa074c40301d1 0x25620e7c06d039a 0x12e425a456b8d56)) (q (w 0xd861b08284896b 0x40c07f83590fc1 0x29406a86068d57 0x1ec26889650d3e) (w 0x181a052c11b0be2 0x76c0ce837d0976 0x29412f825704b2 0x29608d85f109a2))) (q (q (w 0xe3e187838f0815 0x125c052807b07a5 0x16ea052c5f101da 0xada1e9c6050d96) (w 0x87c4d544bb843e 0x26bc2d585bd1086 0x12e431246cb8702 0x18142dd864f07a6)) (q (w 0xf4e315807b0d96 0x19a052c5f1014a 0x19e08d856f07de 0x19c052823d07a5) (w 0x10cc31e40678be2 0x2960b4816d0336 0x72405287350379 0x138c1fa853b0d12))))) (q (q (q (q (w 0x210c28085030caa 0x11c26b43d381aa 0x34429d86550292 0x197434f828701a6) (w 0xdc1e986008d97 0x18ac08d807b07a7 0x201a378c23d0be2 0x193c10c86cb132a)) (q (w 0x12ec15b837d0556 0x12ee03d80d51086 0x6e425c88fd0a45 0x12dc2cb47358d96) (w 0x255a3aac2830972 0x5c405084d70092 0x155c0de81490296 0x15ec2b984e90a0e))) (q (q (w 0x13643c98511080e 0x19a2024c07b10ee 0x1240b8c2250902 0x181436e87350eaa) (w 0x118c25d86070d7a 0x9640ed81ef033a 0x17c403d823f04ae 0x1c2b7811b0246)) (q (w 0x1e4c4034481801a 0x8643278877095a 0x195429d8285043e 0x35442182ab0d3e) (w 0x11c34244bb80f6 0x1454203819f0af6 0x21dc26c80490f26 0x5c4024c1cb00f6)))) (q (q (q (w 0x1af430286cb0dba 0x120412f84bb0c0e 0x17c403d823f001a 0xada240c56f0246) (w 0x95c34481db0506 0x195412f83f50a76 0x1ec42184bb0a06 0x95c40786948a23)) (q (w 0x1e4c06986748a2b 0x12603d88770092 0x145412f86cb02e2 0x181436e84ad0c06) (w 0x120428886070d7a 0x48c2f8807b047e 0x18ac378856f0236 0x203c005406780ce))) (q (q (w 0x8d437b879502e3 0x97c0e785b68903 0x12062f882350902 0xfa445989670799) (w 0x23c04c805705a2 0x22440e4800b00c2 0x79437b816504be 0x8d408d8795110e)) (q (w 0xb441f44057806e 0x18402a81410122 0xdc02b82590016 0x8d437b84810f2a) (w 0x21aa02ac11b0be2 0x6dc448857b0972 0x1ec11880a70e3e 0x25a202bc56f0be2)))))) (q (q (q (q (q (w 0xe2420481cf0b12 0xc6422b857b0462 0x15c2d8862f0c62 0x1542b785f100f6) (w 0x21ca02bc0e900ce 0x102c2bd80490a8a 0x2c03080990626 0x1ec4da86dd0702)) (q (w 0x224432481c90246 0x221c0f2817104be 0xdc11887950dee 0x46c0fe85f1047e) (w 0x7944cb40498ade 0x1243188231110e 0x19c02a856f00ae 0x1262f880e90236))) (q (q (w 0x12e429a86250b51 0xa1c0fa81ad04de 0x15603d84fd0372 0x16a41ed826f0361) (w 0xa1c12f805480af 0xfd424b8057039a 0x15632a853b0a06 0x17d404581f5050d)) (q (w 0x1ec2de890f039a 0x9aa02bc6550a76 0xf6c0e684090aee 0x210c2eb85ab10f2) (w 0x15624b807b00aa 0x21e4044812b0811 0x13bc2bb85d70b56 0x6e432e852306fa)))) (q (q (q (w 0x25940dc406180f6 0x26240f78255033a 0x1c8414340678be2 0xfd429d806704be) (w 0x524281865500ae 0x1ec08383b9023a 0x67403040678be2 0x18612b825903b6)) (q (w 0x175c43c82ed0af9 0x14ec2a180d50aae 0x18412f82870d3e 0x3b402a80670e42) (w 0x15611e85f100f6 0x15ec1ec83d5071d 0xc640ff86250aba 0x1542d885fb0bba))) (q (q (w 0x1242f8807b01da 0xb042f64055892e 0x312030c4d10966 0x19244c484cd03de) (w 0x47c030811d0772 0x1adc020812c80c3 0x59c27081df09ba 0xaac103800d0c8a)) (q (w 0x35410c80a5037a 0x1a742f1800b0c02 0xa1c14281c90396 0x18412f824f04fe) (w 0x138c1fa853b006e 0x1404281865509f6 0x47c08e814909fe 0x17c403d81070786))))) (q (q (q (q (w 0x1ec1e980550092 0x126c11e80550be2 0x179c137864e8083 0x17c403b816b0976) (w 0x181403b816a80ab 0x10402485f100aa 0x7c35540418c56 0x15606d87dd0426)) (q (w 0x18612f87211121 0x1efa033c6f712d5 0x8d402a80670dee 0x13044b984a880cf) (w 0x19c218867900ef 0x1242f880e9046a 0x8c40fb40678082 0x15437b86ce8113))) (q (q (w 0x10ba02ac5f100c2 0x1a34063820d006e 0x79402a829f04be 0x22411885f1110e) (w 0x10402480e900ce 0x1264cb86308083 0x1842020c0410c55 0x1863248055895e)) (q (w 0x12a42468435054d 0x2261d380678956 0x502045c48d0951 0x104030408f84f6) (w 0x29e2688450814b 0x29c22c823d0111 0x29e08c83c50352 0xbf407e81930131)))) (q (q (q (w 0x31617885130a9a 0x1bb4062833f0a59 0x7ac04482a500ca 0xe9c08240c587de) (w 0x2fc09e803700ca 0x29c11e83ef018a 0x17c407480a50de6 0x4fa052c0410c56)) (q (w 0x10d415380c106b6 0xe9c13d84ab0952 0x8d404440a7846a 0x3060c682f08113) (w 0x3d4108821303e2 0x1e540058063027a 0x3161fd82350d9a 0x35c109818b01fd))) (q (q (w 0x184205fc0c5017e 0x1bea062c2e70486 0x31425c861700ae 0x17c403d89651122) (w 0xfb40474057846a 0x1a9402b80a700ca 0x8d405f40578f2a 0x15c04487950d4a)) (q (w 0x10431580e9014a 0x18ac39185f080af 0x10431585f10f2e 0x12b4309406580ae) (w 0x101c1e889848113 0x144c32a837b0ae6 0x6543228149090e 0x184308807b0962)))))))) (q (q (q (q (q (q (q (w 0x17c402b8065046a 0x2a42fb40578082 0xa144bf871080cb 0x354323821f12f6) (w 0x18ac2f880650c02 0x84c1bf84dc80cb 0x52c06380d301a2 0x23e27485070292)) (q (w 0x1fc2052c5370be1 0x101a053c3150692 0x199c2b9849f1322 0x9140a485010caa) (w 0xe04286858d0962 0x72c13082650506 0xab425040a980f6 0xf741a2834906c6))) (q (q (w 0x102c20383150d6e 0x16142b4857b0b36 0x1424270852b011e 0xe0410b822510ee) (w 0x23e03d86dd0396 0x15f420580a7080d 0xa1433485430aee 0x1ec36e8381011e)) (q (w 0x191c05280a9095e 0x18ac02b80650c22 0x18d420185f10082 0x15e29782068083) (w 0x196268841d1169 0xb9422a84730799 0x1344109820f112e 0x29601b80fe811f)))) (q (q (q (w 0x242053c4d10571 0x158405140a98606 0x143c26c40a38aae 0x3164d285e6817f) (w 0x113a069c2ad0c1d 0xc4c04a40e989a2 0x3f63da87b0812b 0x187a095c3290799)) (q (w 0x212c00540418082 0x4f601486f7025b 0x5220b2c4af0c11 0x61c2134167821a) (w 0x134411b829b0326 0x6a6342857a82d7 0x11606f80451255 0x13a0d6c8090a45))) (q (q (w 0x156c2f0404f87b6 0x163c02041b18bae 0x5ac20e85e4836f 0x1ec31581b10962) (w 0x5ae14d81c90806 0xe04464882712a1 0xc3c20582a906f6 0xfd435185730376)) (q (w 0x59c0d8c5030caa 0x5ac201807b0c56 0x64c3b8891d0392 0x210a0b5c29b030e) (w 0x100c31581cf8362 0x24740e4816b0bee 0xa6c0c3819300f6 0x18d402085f1036e))))) (q (q (q (q (w 0x6de0e7860682d7 0x6dc25781cf0bed 0x64c0c3891d00f6 0xa6c0e4862b0b1e) (w 0x100c0b580410be2 0x185a0b5c16b0402 0x17dc2d685d9009e 0x107c4238778809f)) (q (w 0x17942dc80e9021a 0x21fa03bc10900ee 0x102a017c5d7005e 0x52432a8573058e) (w 0x12c403b802f021a 0x5443158611123a 0x5ac0ac85f100f6 0xbe2018041052a))) (q (q (w 0x6ec0b481930361 0x17c403d850307ea 0x1de0e48159123a 0x210c0a489030bed) (w 0x17c403d815100ee 0x5ac01780410936 0x18ac39d804e805f 0x5640a8802f0806)) (q (w 0xbe31a804102d6 0x13e25884af0c99 0x13e02780890c2d 0xbe0208237005d) (w 0x23fa044c0030c55 0x97407f810306b2 0x5240a58107018e 0x4260d8862a81ff)))) (q (q (q (w 0x40c0dc837b0359 0x52c07f80c7033a 0x61c084829b0392 0xa6c0e481910326) (w 0x224486891d046e 0x18d4139807b09a2 0x10401785f10806 0x18ac03b823a8113)) (q (w 0x132a03bc4d10c02 0x9541dc83c50bb6 0x3fe26887ff1056 0xa542018077052d) (w 0x10401782370112 0x3fc430850280ef 0x17f431380030476 0xa540e4840300ee))) (q (q (w 0x8dc03d8089052e 0x10426885f1005e 0x1f7406b800a8007 0x4342d4402f8422) (w 0x4cc04740778b5a 0x6741e8837b020a 0x15cc0dc84090816 0x52c281865507ea)) (q (w 0x23d40638201123a 0x7240c881870426 0x8b40a882770536 0x226486807b0f2a) (w 0x130422c87a908f1 0x134422a8451083e 0xaf416c868b0b22 0x3dc0b4818d02f6)))))) (q (q (q (q (q (w 0x83c06380d701f2 0x23e20187950422 0xc34174855305b9 0x42648e807b01ff) (w 0x1024205834701fd 0x140c32a86a30ae6 0xafc44b803d0296 0x194366819b086e)) (q (w 0x23d406380f901ee 0x247403d87950426 0xc3c1618108807b 0x102c1a3891d00f6) (w 0x6f4186804b0812 0x6a4281855d07ea 0x1ec0ca81490d0a 0x23c01e8169123a))) (q (q (w 0xc9413e840300f6 0x2434116829b0c6a 0x10400185f10112 0x12e03288ae807b) (w 0x61c10988f5018e 0x1e541168403007a 0x10400185f1121a 0x31c06f804a807b)) (q (w 0xa540c3821311ea 0x1e5411685f1007a 0xf60208003121a 0x69c336830500bd) (w 0x1a2c139800b023e 0x14f43ca822d0dee 0x2434041803d0dee 0x104001822d0f2a)))) (q (q (q (w 0xf607c82128007 0x23d2020c0190995 0x12e0bd843305e2 0x191434988b70c79) (w 0x1df425882a9055a 0x7f42688611032a 0x10140da80030b9a 0x191202fc2730c56)) (q (w 0x582041c6110962 0x17c14b829503ae 0x17e20281b50006 0x1484044c2ad0c79) (w 0x17a07bc07b011f 0x185202fc4030456 0x26740dd40ff871a 0x197a084c4e90a0e))) (q (q (w 0x2474205837b0956 0x1ec084857b0326 0xa5c14a81530392 0x10140da80030456) (w 0x17e30f805f04ee 0x170a099c91d0815 0x9a42e940ff81fe 0x101420185d082d7)) (q (w 0x6c62d08648835b 0x6de2e184b10b9d 0xc1bd88e30359 0x4220e7c405036a) (w 0x73c099857b00f6 0xa540e481d70326 0xe0c31541098456 0x54c46741cf8b9a))))) (q (q (q (q (w 0x1a2c1e641df83ae 0x233c47581e7026e 0x5e40c384a710ba 0x31c1098211031a) (w 0x8ac483814b020e 0x15ec283807b04e2 0x7de0ef81090266 0x247435185550799)) (q (w 0x4bc06388eb0dce 0x233c109820f026e 0x1f7c4718193031a 0x9c411581f706f6) (w 0x4be0ef807b0212 0xa6a09bc4af0c29 0x4cc0eb815382a6 0xc09781ad0456))) (q (q (w 0x6f2097c405036a 0x84c0b481338496 0x52c0a480c7129a 0x4bc2bd84e90a0e) (w 0x9c420281b50006 0x100c115807b0212 0x64c40b885c825f 0x101a0efc22b030e)) (q (w 0x5ac31841b18362 0x31c46c821282d7 0x1ec443814b03ca 0x15ec2838907020e) (w 0x4bc13e822b0362 0xc20181cf0212 0x6c20fbc405036a 0xc0fb81ad025e)))) (q (q (q (w 0x173a0d6c405036a 0x221c0f2862d04d2 0x100c0b5822b095a 0x15ec2838907020e) (w 0x424097827d035a 0x42620281b50006 0x4be202865f080d 0x17e02f81090c3d)) (q (w 0x42603d891d1159 0x144c43e84350761 0x111c3b1416b85e2 0x6b62a780b1109e) (w 0x134c10881b181ce 0x1eca0fbc1e50052 0x3dc0ffc28100be 0x1ec45c40f78706))) (q (q (w 0x8ee211841e846b 0x84c1bc802d1135 0x51c339812e84c3 0xf3c1e3810707a2) (w 0xf440d4840884cb 0x9ae1e783c7020e 0x1942137c0f7122d 0x51c15d8655097a)) (q (w 0x99408383d1059a 0x3843458725078e 0x1ecc13080c701c6 0x9f6115827b866e) (w 0x3b4137828100be 0x8ac13e81f684df 0xa0402f826f04fb 0x8bc42e426f81da))))))) (q (q (q (q (q (q (w 0xa7e3fe86488507 0x262a15cc26f009d 0x38c15dc3010d16 0x69c08f841f0c56) (w 0x18ac07180e10016 0xaf60ff828100be 0xa54126824f0575 0x8440bc818703c6)) (q (w 0xa0402f82bd0426 0xae40ff841f0456 0x1c6a137c26f01ee 0x98215cc5730632) (w 0x9ec31542bb866e 0x99213dc28100be 0x18ac19b889f088a 0x8bc10580c701da))) (q (q (w 0x134c07b80ed04f6 0x18aa13dc28100be 0xaf6140805f0576 0xaf215fc7590c21) (w 0x9ee13d81ff01ee 0xdd41bc82cb0769 0x9ee115827a857b 0xf2c029804d0125)) (q (w 0x62c0c3800b0d16 0xf4418981f1041e 0x19542b984070816 0x38c0708109120a) (w 0xb06140805f018e 0x844130854f03e1 0xa0402f82c103e3 0x238a160c9830456)))) (q (q (q (w 0x12c432542418482 0x90207fc0ff0587 0xdec1c680ff045e 0x9ec07b80ed0582) (w 0x248424840f783fe 0x8ac31040ff8e1e 0x16422387630a9e 0x9cc49b81e504ae)) (q (w 0xb060c3821284f7 0xb0406381d70211 0x238a163c22b10f6 0xb2e13986c10326) (w 0x21ea166c3d10fed 0xb2c32f42c18582 0x3b420282c706f6 0x1d22076c26f01ee))) (q (q (w 0x173207bc02b06e2 0xf4411426f81da 0x8b428988f30182 0xaee06f82ba807b) (w 0x184137803d0c8d 0xb1e0ac899e807b 0x13a409941098212 0x4ce205857b0352)) (q (w 0x5a409982c71239 0x1ec08480c70426 0x18aa084c26f045a 0xf601e81090702) (w 0x1842084c22d0575 0xa0402f8109007a 0x184201ec1ff04de 0xf404141098962))))) (q (q (q (q (w 0x4ce1618614807b 0x17c2e9827d0261 0x3b601e80ed0502 0xf4076822d0279) (w 0x4c6180845a81db 0x6e2076c0ed053d 0xefc416413d8d32 0x1ec49c826a8353)) (q (w 0x10f421d87ff123a 0x83c07c88e3091e 0x9cc14b84d30582 0x9bc0c388170326) (w 0xf443d828100be 0xf443d81d701da 0x21f201ec22b01da 0xcdc3d082bd0f8e))) (q (q (w 0x3b620187a080bf 0x7120ffc3ff12c5 0x2cc49441c589a2 0x9ae11b86e4845b) (w 0x2352137c45f1181 0x8cc366427d89a2 0x12e119804a8503 0x113215dc3bf04b1)) (q (w 0xc6445842c388b2 0xb2e0eb88e8858f 0x17e19b805f1135 0x1faa0f8c22b03e1) (w 0x12c430642dd866e 0xba601e895e85cf 0x174c48c807b0a41 0x12432284ad0f66)))) (q (q (q (w 0x1241c2826c85db 0x574024c18305da 0x46c3e9418385d2 0xbb611581f684db) (w 0x34a180c03d0c69 0xd9c48c84af05da 0x1ec0a585010ac6 0x2532181c4d308ba)) (q (w 0x3342e984af05da 0x193c1c285d2860b 0xc0c17685ef095e 0x60c180815d060a) (w 0x12bc176860a8607 0x5740c183030c62 0x23b424841838602 0xbb61f187510e1e))) (q (q (w 0xc040af818304e6 0x79c02d43038106 0xc1623d83c9078e 0x167c3f1806d00ed) (w 0x11141824077870a 0xc3619483e3078e 0x1dc1b482ad0c81 0x24142808563061a)) (q (w 0x9ec31585cd019a 0x55c0af815d0f66 0x60c18184d30602 0xc8c039841080ef) (w 0x2384409872f1226 0x8bc42e818d086a 0x13c180807702be 0x1d4418e859880e7)))))) (q (q (q (q (w 0x1cc269827307c6 0x1f9a0c1c0770602 0x61c36084c11026 0x23d412088d70752) (w 0xc0403b822f0306 0x8bc0fb407380e6 0x7de35188b08307 0x1b8c039818300c1)) (q (w 0x1cba0c1c0770602 0x121c20784c708b2 0x8bc03981830a26 0xeca039c30100ee) (w 0x1d0419184170fa2 0x1a0440840778e8e 0xeac1d28727082a 0x1cc174804904d6))) (q (q (w 0x60e3b984168093 0x1cc14d81930505 0x18da024c049045e 0xf8c03b424185ce) (w 0x9cc48f829a80ef 0x8ac0398049052e 0xa0e03987448093 0xa0c145892d00c1)) (q (w 0xa0e03988e90092 0x149419184730585 0xf8c3458925082a 0x1dc13587950756) (w 0x61c3d781e70c6a 0xf411582cb0536 0x126141804900e6 0x1ce0b9845f0dad)))) (q (q (w 0x183203bc1e30015 0x17c2141c60b0702 0xb0e024828b91ee 0x52a165c0490be1) (w 0x1922174c59b0a0e 0x25040964303895a 0xa7c0f2822b0052 0xb0e32480550586)) (q (w 0xcdc042872d0f39 0xd1e19b83c6861b 0x75c176817102c1 0xb0406f80e301c2) (w 0xb0c16582730522 0x2e3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(10,12322785370994309783570),(11,3210026235790281293849),(12,75264635291046463315312792),(20,1094477526137757831),(23,828762948696744074),(30,106115153797167),(31,34457485285851971472023562),(32,626472924513693461712236642456),(34,534855084556336815274632355976),(36,9150584977337911533615),(37,1139547610426065079),(39,16913416378),(42,1523837),(43,16624574905800796888285198),(45,914332989407846546),(46,133605092581515),(47,5030639292806511193128895627067542),(48,2064570),(50,8966158073946673963142),(51,1139547609419579576),(57,102816619561135),(59,842273747645841542),(65,1982650),(66,15101214925),(68,15435751495),(69,1139547609419653304),(71,1035876298645512206),(74,6493974569610265067601),(75,53198639723788536736989320),(81,124825797196778414036123728),(82,6789122479188201341073),(83,8523413698179507732623),(84,66800826302568819349110920),(85,65289816507427531120648328),(95,1598813605334491183),(96,1139547611231355047),(98,9150404801458388541468),(105,1035930174715650106),(116,1062973771840176302),(118,133605160050823),(123,14564253847),(126,9187550532977523704022),(127,9150688575524450263190),(132,1523827),(137,1116992773347090489),(139,1116998270905163831),(144,102265051635847),(149,120959836307539),(150,1094477526070345862),(151,1585403418477600860),(152,9298226490521014321306),(153,136355683713144),(155,136351925117048),(158,216198623455821838),(167,792372905794208187097280798734),(169,869295894964707473),(173,1013431976714248337),(178,105565599539264),(179,157234122432526),(181,626472924476808986263375249560),(183,886453927976544622506295017478),(184,5030636811787132663290088090091681),(193,8302034746649475285145),(202,12483526683),(212,1090000867028189339),(214,8966194082950402990227),(216,601711100306465524987685167238),(217,100617059246230),(219,133053390454808),(223,136903694819512),(226,1004403333962842254),(231,117657945514073),(239,9298280515572252205233),(248,599232500440074642991003132054),(251,1914086472320417806),(253,124523639335178673135697940),(255,122601989398551),(256,138553499009120),(276,1589801458478759958),(278,103366643605651),(282,463919145969639449),(285,1089995916877168823),(288,133055940870240),(296,139103389196475),(304,69521425950599285541626006),(306,74961592116342718496251926),(308,157236001628185),(309,1013431976446140569),(310,106115422896285),(311,12416573610),(317,9335147007411077210295),(318,8228076619823022727334),(320,1139547609419432119),(321,8265105217604838694970),(325,1818670),(332,12953551008),(335,2064626),(341,53332153016342),(343,1040449725516693654),(345,8781690634857973473415),(347,391843957598208014),(348,1589823999741927438),(349,995407130697097386),(350,614085967522769794793001386134),(351,14430134458),(352,9334921798841802350742),(353,1135043460438958263),(355,12322888965331752198158),(356,133605092892873),(358,122058341179485),(360,136903225057464),(366,1094496769671291015),(371,123157785501792),(372,25300221966),(375,1071957328373358734),(376,1139547611231748280),(379,138554438860970),(382,130307766091985),(383,1094492917286953099),(384,123158255820847),(385,2064499),(386,601707171592848316255612362908),(389,62871706699349633019265160),(390,8966153571447095353544),(397,788210208870621318),(398,5132066197919072488653884682371286),(402,15034097808),(403,139100771664029),(408,1139544311555875029),(409,9335146998065966678170),(419,1094496770007425226),(425,138554908754131),(432,1441290429693173816),(437,1504328725218017294),(452,193522167455817),(457,136903762043084),(458,119311441690777),(463,8781690611216795689130),(467,136903761952921),(470,1121530462734844057),(499,16980353224),(500,14832697501),(504,139103322218696),(505,123709890822301),(506,3481903),(507,9187491980683265704093),(530,130857387704518),(534,9187451410349575798929),(575,36573585126071831024336951),(577,3209981193196400885774),(580,130853628944519),(583,1139547061408858300),(585,1067474072060125338),(589,1826902),(590,1693488165703065656),(602,4612231005115496538168),(618,3099395317538511470598),(619,2139948428184489377798),(621,4206118886174890491922),(622,222652312666118),(623,224851335921670),(624,27447951404),(625,3449143),(626,211692274780913678),(627,3514655),(628,3547439),(629,11179569179659203969038),(630,1139516821147631786),(632,3449113),(633,3514649),(634,3547417),(635,1292558934397468686),(636,136343804387383),(642,9150593972441799458873),(643,3547423),(645,26642645036),(649,1139547611231617208),(652,218258695880776),(654,157233853964302),(655,8781442908838840983698),(656,396364600662237198),(658,1139532765609935048),(659,1292580925569687590),(660,3055923),(665,3547447),(667,35738087718959),(668,1139547057717338269),(672,1445681871819423758),(674,3547457),(675,1967624011373766308441149476823069),(676,136355885326525),(677,1441187618846343197),(679,14161469587),(680,224306009833544),(683,3383631),(684,40686628061198),(688,3383639),(689,3449175),(691,3514711),(693,1445703312900284454),(695,139104865443997),(696,4464634531228745654297),(699,3514721),(700,1135043461848514738),(704,3449191),(705,3481959),(707,133605428494551),(708,224858517020733),(709,1040432681274515591),(713,1013431975707648145),(715,4464634536726975152184),(716,1139540462862344379),(718,101167352135857),(719,396364601467551769),(721,238048629981240),(722,436897547735875598),(739,117659959230487),(744,1117015867252736089),(746,1135030263682064480),(757,12214525975),(762,1441187618644942865),(785,130857722790027),(809,14832836817),(810,3383583),(811,2629919),(812,21542158358),(813,75264413894068438199255206),(814,2398346971951317467150),(815,136354475475033),(816,2941215),(817,157784281120816),(818,102816283074587),(819,3449209),(820,4464634531777360658488),(821,9150593986187708997784),(823,1121527164602728614),(824,3383599),(825,2892063),(827,3088695),(829,1094477526070608022),(830,12282380438),(831,100617260548153),(833,226505905602577),(835,102816082608270),(837,13624295558),(839,85766269542459),(840,8191322754810400415879),(842,1094477525801844870),(843,999917328803635350),(845,1121523864993988761),(846,1139547611231568050),(847,292766964349321230),(848,1441288224562970679),(849,3481935),(851,378344154973241388),(852,3383607),(854,1544765462205054998),(855,1292563883072208918),(856,2810143),(857,396364600662245398),(858,8781496958631842013354),(859,1837521980522823709),(860,1292563332980850710),(861,1441187618644992029),(863,188572754444368),(865,15973753047),(866,12617998475),(867,136903694680231),(868,1139516821147631770),(872,842269349062525062),(873,13208332681419566800943),(874,999917878961684627),(875,1071959527463968934),(876,129755929600175),(877,133606502359210),(879,2744607),(880,8486511159393600790550),(884,1040432130981970062),(885,292764765326065678),(886,7563885732483294199948),(887,216198623187353614),(890,1035930179346415643),(891,842274297670213779),(892,103366642786347),(894,234211371087118342),(895,13872496542762679066649),(896,119307481817234),(897,4827785482278861670450123736801302),(898,1116976274834137143),(899,13872496542762075086873),(900,13208332681418425950255),(901,1017916331868340363),(902,103674724075314193145274424),(904,2398346976349900914710),(905,1139547611231699126),(906,999920077649698963),(907,130853629149326),(908,1103514963975757970),(910,1139544860908855483),(912,95667175825457),(914,133605092835482),(916,999917328870465671),(917,8191349782456284315798),(918,123709622509772),(919,136904298930380),(920,15101305032),(921,13872496542762007986201),(923,16712106200),(924,122059885076619),(926,2250768520160596934678),(927,1094477526070509718),(929,1094477526070542490),(930,106115490046112),(931,1013431976714641568),(933,1094496769738989718),(934,139103120760986),(935,1585320401323089945),(936,139104597319868),(937,999917328870744214),(939,14430134386),(941,396364601467551766),(942,122059885224090),(943,851278746333962378),(944,157236001456153),(946,134156727935186),(947,252231819058135054),(948,1441220604597829661),(949,824256600088977543),(950,1022428728394137754),(951,1139547610426032242),(952,1139516820946133145),(953,123709622419609),(954,157786428866640),(955,436897547735482382),(956,53332219740177),(957,157234122432534),(958,436896997308579865),(959,139104194674893),(960,130857051701387),(961,436897547735875654),(962,102815746965565),(963,1950157048700657686),(964,1292563883072307222),(965,396364601467518990),(966,436897547735482390),(967,396364600662482970),(968,1094477526070411403),(970,12282175623),(972,15906660574),(973,8302034751047790174353),(974,8486502191785355919560),(975,4612122915974116999197),(977,136904768684215),(978,1540287703315832914),(979,157236001693722),(982,3579082729849721864214),(985,1892574),(987,1139547611231781084),(989,1139547611231781064),(990,122060556353741),(992,1441218405574606873),(993,436899746759131150),(994,53332488568849),(996,999914579554689163),(997,436896997980028953),(998,1396163716999209010),(999,1076485120411271378),(1002,1139544861244498120),(1004,4464634531777360658457),(1006,101167352135815),(1011,1139547610761756872),(1012,122060555313227),(1014,9335169527060629192904),(1015,1067477921022230682),(1016,4575211411229903487004),(1017,1949911),(1018,1094492920508293259),(1019,122060556165259),(1020,120960373448843),(1021,12618099930801560543254),(1023,1139516821147566234),(1024,103366643826845),(1025,29319845722916825340444701),(1026,1585335794821431325),(1029,8929066404872709161106),(1030,8191327264457543041159),(1032,8929224051753341321418),(1033,133056008208589),(1034,999910180568653971),(1035,1094477526137757862),(1036,1585335794821365789),(1037,16913375453),(1038,9335119975917305544858),(1039,122060556288083),(1041,1121502421899804825),(1042,1892567),(1043,1121523865061171353),(1044,1139540462862344349),(1045,1089974476467519658),(1046,133056746307754),(1047,842273746773524627),(1048,136904701575351),(1049,133605830877331),(1050,157233853972505),(1051,1139547611231625431),(1052,139104933011672),(1053,1094478076094898330),(1054,1139534415682797776),(1055,139104932790485),(1056,1860043276859138130),(1057,157236001693710),(1058,1121502422705299616),(1060,121510599155912),(1061,133603213631627),(1062,8966117537701804040339),(1063,1094477525197996179),(1064,1585333595798167632),(1065,136904701575321),(1067,252231819058159630),(1068,1585333595798208599),(1069,138554908754137),(1075,102816284008602),(1078,102266796220470),(1079,4464548965583463874585),(1080,224854087524358),(1082,8781672607813335302286),(1083,1819489987075645487),(1085,1139516821147680944),(1086,133605831155925),(1088,103366643802266),(1089,1094478076094660755),(1090,1094498966815457414),(1092,1099011912292032595),(1095,1139532765609918618),(1097,599230082293228958457462407307),(1098,6899906535768877908119),(1099,98416425255046),(1100,8966135548799832473746),(1101,8486502191235264069766),(1102,8486502191231237513350),(1103,133605831139506),(1104,2250736987813896601606),(1105,8966135551548611543186),(1107,1040449725651321031),(1108,134706416558269),(1109,134156727500947),(1112,1504258906229702670),(1116,463919145969459214),(1117,1035945574924869696),(1118,1540279456911474743),(1119,1094505566905884838),(1120,130854300278954),(1122,73450730043779953600913542),(1123,193520556769297),(1124,127558852591782),(1125,1139547611231781052),(1126,1071980969685639343),(1127,136902151110816),(1128,67103352950441142543122578),(1131,136905573728423),(1132,1135044011536875687),(1133,122060555919499),(1134,1139547607875936432),(1135,999920077649698973),(1136,1121502422369714342),(1138,1008923974476701785),(1139,1121502422637977753),(1143,8597218688323234226386),(1144,8929233021562488823895),(1145,1139547611231355057),(1146,1089973376754573478),(1147,1818799),(1148,130857521504398),(1149,6936818041062713122950),(1152,112163810410637),(1154,19193520150),(1156,123709890961623),(1157,1008925627905581208),(1158,12953264273),(1161,9187577550725185020087),(1164,1135033558256771143),(1165,101167351849095),(1166,9664471121),(1169,819740354534367366),(1171,130302598029450),(1175,106115490054319),(1176,103366643810479),(1177,224852074258438),(1178,999920077112828061),(1179,1094478076094898346),(1180,9335169510015715664027),(1181,1139547609755197624),(1182,75263934283242612441890950),(1183,9187491977930661314694),(1186,1022438075786420378),(1187,8781492448984833540251),(1188,1135044011537268920),(1189,9335061429120404750480),(1190,963872585039691799),(1191,3800277003555106373646),(1192,9150620988537844391975),(1193,133605092442262),(1194,183623408468015),(1195,1504258906229653551),(1196,1396163716999208998),(1197,21542330394),(1198,1441187618913443865),(1202,105562780344367),(1204,1837537373954220104),(1205,102814740267142),(1206,1094496770007195795),(1207,1071953480082636939),(1208,1071953480082833423),(1214,1292568831210217497),(1216,133055268962363),(1219,123709823795354),(1220,1139547611231649980),(1225,1292559484488859662),(1228,1089973376754573487),(1229,9187491980684071370912),(1233,1441218405574606903),(1240,100615582793866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573437,get4 s2573437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c0b8822b10f5 0x5c616182730e8a 0xb0c0b8827b09a5 0xafc1e3417191ee) (w 0x38412083e30d16 0x12401e81f101c6 0x7c616181710be2 0x9ee19b83e30609)) (q (w 0xc040ab875108de 0x12416182950b3a 0x8ac0f881710be2 0xb2401c809282af) (w 0x1c942928053009a 0x3840b0800b0d16 0xcdc13080df01c6 0xf8c3e7827a8073))) (q (q (w 0xe4269804d866e 0x55c13b828f051a 0x7c40b885f10092 0x13431a40398586) (w 0x134c01e829704ee 0x124161803903e2 0xe611581710be2 0x191c31583810c69)) (q (w 0xe044c082828093 0xa6a026c2410266 0x23dc01c413383a2 0xb9413240398f66) (w 0x147c17f4157866e 0x25ba0b8c05d0386 0xd5c15e41f180fa 0x21340f380e108f2)))) (q (q (q (w 0x79433d42618676 0xa7c26981b104f7 0x4c441641b180c2 0x107c08f82e5034e) (w 0x78c070867c8263 0x4c6098800a8507 0x4b2146c1b10506 0x6c4202828d04c2)) (q (w 0xb940638264851b 0xcdc130800b00be 0x6c402784050fe6 0x624417404f851a) (w 0x4c402fc0d70dee 0x17c0964131809e 0x13e030804f0262 0x1972096c2e51125))) (q (q (w 0x97412b819d04be 0x4b6004812c8263 0x95a0d8c0df0f22 0xb34437426180ee) (w 0x17340d3825904be 0xe52132c0390c3e 0x226c19780450e9a 0x84c0c581a7064e)) (q (w 0x6c4118827b025a 0x131a022c04f04ca 0x11f4096c3cb0886 0x89c437866907a2) (w 0x62c02f85cc8317 0x98412e804904be 0x11400581e30506 0xe430f804f080a))))) (q (q (q (q (w 0x47c08e800a808b 0x1eb2022c045009f 0xf3c1e5832907a2 0xe041ba862a80bf) (w 0x256c143418b86f6 0x37c0ab81b68363 0x21042b94157818e 0x12419483d1080e)) (q (w 0x1c941e783cb0c56 0x1014258864505ca 0x6de31e80450c22 0x102c20383150a8d) (w 0x19542b982630362 0x226a0d8c07b0292 0x6c40248157057e 0xa143e08389044a))) (q (q (w 0x52432a853b0ae6 0x4642f1826300f6 0x17c420281b7020e 0x11430880390c3e) (w 0xf3c22284d282af 0x19140f3833d08f6 0x6c600586110962 0x11f4131867f0cd1)) (q (w 0x191408a84790bc6 0x2c405c818b0962 0x55c00581b1016e 0x11430880390c3e) (w 0x107c106870a808b 0x117c0d28780822b 0x11647b804482af 0xf220c5c0e11139)))) (q (q (q (w 0x117c0f841b187de 0x1160228646836f 0x9e20f8c54f1135 0x12bc06941238246) (w 0x2e423d40d39232 0xd543ce4263816e 0xa0e16d855884cb 0x1f520a1c11b0285)) (q (w 0x68412e428d8542 0x2408f88928343 0xa4619c8714851f 0x1fb439683370109) (w 0x15142a542c38722 0xb3603480908597 0x17e208bc1170bf1 0xbb603d861d129e))) (q (q (w 0x9e013802306ed 0x196217fc2210e05 0x1022182c95d0196 0x1c618c80710572) (w 0x4ca15cc03d0515 0xcde0a88133846e 0x1a4219dc31f0f35 0x38c40642b18562)) (q (w 0xd66347861e8693 0x19ba1b8c1d7119d 0x24121bac46102ee 0x97c35a437d8196) (w 0x9921bfc2850392 0x5b4300426586a2 0x1abc48243518c7a 0xa221c7c0cb0713)))))) (q (q (q (q (q (w 0x5b41c7437f86fe 0xc8619080928723 0x24da1d2c18f11e5 0x1a7a02cc83b00b2) (w 0x230410943a984be 0xed626883b382e6 0x8340058023038d 0x70c2f843b983c6)) (q (w 0x15e0b68056877f 0x17fa1e1c6b106d1 0x52a1e9c629056e 0xe2c2a843d580de) (w 0x1ec1874387870e 0x62e201818a861f 0x13921c5c9930295 0x2407343d980f6))) (q (q (w 0x27426a43db800a 0x6c450434b8696 0x6ec0dc80a1008e 0x141c274814b0292) (w 0x1c0f8401b83ea 0xa2400d8286808f 0x2740a3401b8a8a 0x53a04ec0c901de)) (q (w 0x1c5a050c54509d2 0x17c4064c45f0346 0x14a40f0414f80d6 0x134446041b9890a) (w 0x2c412e41e18346 0x78c10881f183c6 0xfee23e888883eb 0x144a207c2330421)))) (q (q (q (w 0x44c08b4423906e 0xa2e03d828a822f 0x1a8c1b487e90621 0x35428085030ac6) (w 0x152c2ef43119086 0xd92217c61b0c1a 0x109a218c385019a 0x29e26880a711f2)) (q (w 0x141c14286650ec1 0x8ac49744278a8a 0x16fc06683d4887b 0x11361388258888f) (w 0x6a227c6630291 0xc1d8445180f6 0x115e0ae800288ab 0x61222dc3ff0005))) (q (q (w 0x2ec0f74185804a 0xcee1d5833a88c3 0xdfa1d5c15b07e2 0x1b621bfc1a308be) (w 0xeaa1f8c45905be 0x162414243ab87fe 0x12161c1840a8903 0x15ea250c4b10bed)) (q (w 0xcac00a42cb8596 0x15840518363053a 0xab420585730aae 0x6bc0fc86fc802b) (w 0xa2404e80ef001e 0xb0a051c14b01e2 0x16c1e441af872e 0x68c1d9405b878e))))) (q (q (q (q (w 0x28c14241f988be 0x1ce0c780728147 0x83a14ec6590509 0x5fc4b5407380e6) (w 0x7e40f8825d00e6 0x74434f861e80e7 0x71c0e0806b0392 0x97c039820d08be)) (q (w 0xee2039c1f9018e 0x14e10681c700a6 0x1cc12a825908be 0x2a039c1a303f2) (w 0xdd20bfc0e101c6 0xa6a07bc83101ee 0xcb20efc22f03be 0x7c61b383690686))) (q (q (w 0x7e609e82450cb9 0x24d2161c2f30615 0x2bc080430b87de 0x8f434d833f016a) (w 0xa8c150803b074e 0xa84158403b886a 0x40610e8856815f 0x15c2158c7fb0e65)) (q (w 0x17c2195c46708d6 0x15042fa432d920a 0x17c20e6c1cd00da 0x934267434380f6) (w 0x3541e1884286eb 0xe641d680e68767 0xee601e85d4875b 0x3de07b81e50229)))) (q (q (q (w 0x115208ac45f1199 0x39a1e1c36f127a 0xffc22ac0030806 0x246c10686868973) (w 0x4fa25dc20b00ee 0x1a413a83ef0236 0xfbc0a140918122 0x2440b1808d04ea)) (q (w 0x22e42e4408d83ae 0x762048c6330c4e 0x1ec2f88091007a 0x246c0cd85f1011a) (w 0xb541bd82d10542 0x79416a88c91292 0xac00e80e3041a 0xa8c061820b0976))) (q (q (w 0x6fc0f1807701b6 0x8d200ec3ff0416 0x173c31685f311e2 0x8d4315408d8c7e) (w 0x20fc1bd85cd0c7a 0x1344324877f054e 0x12ec04685f1095a 0x107c06d83ff003a)) (q (w 0x760f2807701c6 0x83400e84331191 0xa7a00ec0770056 0xe0c2d3408d83ca) (w 0x1c6421d84c68187 0xf3a09fc3c90796 0x130c19f82590892 0x4fe09f893b0032))))))) (q (q (q (q (q (q (w 0x50e00c84bf0351 0x50c266831d0995 0x23409f824f04a6 0x82c0f181e509a6) (w 0x1dc00e80e301b6 0x164c0aa899a811b 0xbe448040db87e6 0xa9c168883c827f)) (q (w 0xa7c409872f107e 0x23400e81e501c6 0x39a00ec0770416 0x18d2046c393074e) (w 0x3dc00e4143839e 0xdb43e440f78be2 0x6fe362801c8353 0xa3a0e7c85b0759))) (q (q (w 0xb5417a83c30352 0x12a4253808d06aa 0x1fda046c0051152 0x6fc046800508aa) (w 0x78c00e80f7036a 0x20b20d4c20b03ca 0xd4c4c341d985c6 0x6a400281cf0952)) (q (w 0x7407b81b5011a 0x93c0f281e30416 0xe8c045408d837e 0x3de1d684a88117) (w 0x12ac21a81d9054d 0x22c07b84c1127e 0x6fc12681a9011a 0x1410581e303ca)))) (q (q (q (w 0x1b7c4aa401d803a 0x247431a408b920a 0x741198212811b 0x3dc10488d881ef) (w 0x15bc0b040f783ca 0xb040eb801d0353 0x8ac0018297052a 0x6fe1dc8273087a)) (q (w 0x6fe0df80730be1 0xf620e7c22d0015 0x17c422a81f5033a 0x83c0b487dd02e6) (w 0x8ac0df8211018e 0x7661db8474837f 0x7440b9822b04f9 0x183c257864282e7))) (q (q (w 0x17c401e820083eb 0x23d2104c173037e 0x1eda105c187074a 0x643af84730fde) (w 0xdbc24383db02d6 0xc470821311ea 0xa5413b828102e6 0x82411781bf0416)) (q (w 0x130411d80e8841b 0xa5410688d70182 0x6fc0b982090416 0xc042f840e9845e) (w 0x16aa0b9c1730413 0x33c1b3420d80de 0x77a116c3830457 0x84a0efc84504e6))))) (q (q (q (q (w 0x8bc470801d803a 0xb4015873e8477 0x6b60d6827a8057 0x93e2e2859f0c31) (w 0x83a13bc1630131 0x72434f401d803a 0xa06156831084fb 0xa3e15383930691)) (q (w 0xa7e0bc82330039 0x73a150c7010205 0x1bc2dd41cf80b2 0xb460d684d28583) (w 0x10c007812509ad 0x27407880ef048a 0x141c27a82850296 0x1d6c1b285690a8a))) (q (q (w 0x8dc1494125819a 0x9d440042e383ae 0xbe6201834685eb 0xa42180c45d117d) (w 0x56417142918806 0x62e003818a85c7 0x14a132c2a304c9 0x1004186405384a6)) (q (w 0x68c22f81c28547 0xc3624b80448387 0x6ba0b8c00902e1 0x38402341af8732) (w 0xc461cd80ec808f 0x210a18ec3a101d9 0xeca19fc4d70086 0x27c0dc4347855a)))) (q (q (q (w 0x3bc10181f3069a 0xe1406782210e0e 0x16542b4853309ea 0xe042cb409f8ac2) (w 0x4961c281248373 0x25c20d0c11f0341 0x8842cb41f38392 0x5ce0b98038869b)) (q (w 0xe60b983ff0071 0x5ce01c822f0415 0xa34489420b8536 0xe411788f5090e) (w 0xe4117820a86a7 0xd56211816a8417 0xb541aa84390f75 0x23d428982f109a6))) (q (q (w 0x144c07c8039045e 0x82c117821311ea 0x18207cc0390476 0x24fa0efc03903be) (w 0x1e8c108840d05a2 0x5e407b88d9031a 0x8bc0ef8061003a 0x30404140f78072)) (q (w 0x8bc07b887b06a6 0x61c00e41df8072 0x8bc0ef817382e6 0x90207bc03901ee) (w 0x17c407c803d0182 0x8bc43d80f701d2 0xe407488f70072 0xe4117817301ee)))))) (q (q (q (q (q (w 0x3a415c8200807b 0xe601e80f70072 0x6fc47b80f70411 0x22a01cc03901ee) (w 0x13e430f403d855a 0x1ec42b40c18c02 0x52a074c5f90b8a 0xf542d940f7829e)) (q (w 0x53e0f488aa81f3 0x17fa0b9c21f0e21 0x11ac1b2418781aa 0x77e4368606837f) (w 0x1c4a104c8390105 0xe7400c82330f32 0x20c2438209075e 0x20c46583e307ce))) (q (q (w 0x8e41f782788413 0x144a104c2090417 0xf9c10482f105aa 0xb943fa42098106) (w 0x8261048060845f 0x259404888030bc5 0x23042f880e900f6 0x232c49384410132)) (q (w 0x82c1d281630012 0x85c11c823303d6 0x194c1d382d70032 0xf4420e883906f6) (w 0x764308840309a2 0xfac1f783e3090e 0xedc34e81db07ce 0x6603080830412)))) (q (q (q (w 0x2462ec84af0bd1 0x2660f580b70799 0x4d401180930dc1 0x31c1e684b905fa) (w 0xe40f3821304f2 0x1a740e085f10132 0x5ac1a7843f0882 0x10cc0c681990762)) (q (w 0x262416a84a30326 0xe9c201862b09a2 0x1cdc3db84590e5e 0x20c03084870032) (w 0x10fc04c869c8127 0xbc43db82330e26 0x20c03080190126 0x1514142861e8133))) (q (q (w 0xca42e383650ad2 0x85c11c82330132 0x11641d3809305e2 0x18ac4c4825f0f6e) (w 0x6439b837b0806 0x24e0418061090e 0xd9412785a30ad1 0xf1c2e381070652)) (q (w 0x2dc34e40998796 0x10fc04c40b98172 0x85c11c82330e26 0xdec049898904be) (w 0x1cdc1c9862b074e 0x20c24387b708b2 0x5aa04cc0610032 0xe4c39780990f32))))) (q (q (q (q (w 0x24c2438737074e 0x20c03087b708b2 0xab40c340198032 0x25a2041c36506c6) (w 0x24e203840b062e 0xdec1c080ed0c55 0x3a61ff88f68133 0x36e1fb831f01b5)) (q (w 0x3da09ac3850469 0x1ec1df40f784d2 0x29a0b5c4d100d6 0xbbc2f8418782ee) (w 0x1ac2fc807b0b5e 0x760bd801c831b 0x4340a380c70389 0x179c30a816700d6))) (q (q (w 0x18143d3849a82f7 0x179c30a810d02f6 0x179c30a81670686 0x1c20188c482f7) (w 0x71620e82628333 0xc6403781f70a05 0xb141a541d987aa 0x82620182dc83ef)) (q (w 0x2372105c33b0e61 0x1b42db4239874a 0x8ee47287d880db 0x70a120c2a90459) (w 0x64414d424f83a2 0x56411b80a484f3 0xa6e1c08804814b 0x32c41a82210f11)))) (q (q (q (w 0xb1622b84d28573 0xb46156838106cd 0xf2416d83d10f85 0xe1411542dd879e) (w 0xbbe201889a8457 0x7c201fc043007d 0x5740c141f18abe 0xbc601c861e8307)) (q (w 0x1cc217ec33f028d 0x1c4c32242c98592 0xcee44f8644863f 0x1c7219fc2731261) (w 0xcfa1a5c3bd08e2 0x19dc3e6433f83a2 0x11bc2294353893e 0xaee2cc84c90576))) (q (q (w 0x23740eb83e31295 0x5821aac2730532 0x110c408811b07fe 0x1c74246859904ae) (w 0x8e401c882b0532 0xd5446e81d704e6 0x1184129849282c3 0xd542cc882b02c2)) (q (w 0x58613980390472 0x8e61c586f90ecd 0x25440b682210b95 0x8e603686ef0472) (w 0x5b4271821712b1 0x72431e8501052a 0xe403682390296 0x17c42e386010473)))))))) (q (q (q (q (q (q (q (w 0x58419f82730c56 0x57c14c42538072 0x1d9a129c27304a6 0x75c14a821700f6) (w 0x9cc0ed86010472 0x58419f85f10b8e 0x1aca11cc0390c56 0x8e412b81070112)) (q (w 0x94c2e882730b8e 0x8e601c862b02c2 0x94e2e680cf0c01 0x1e9a1aac0390c01) (w 0x80c0ed8257020e 0xd9c2b485070a66 0x123c22084290552 0x65c22e83011056))) (q (q (w 0x75c14a82170312 0x17442e3803904e6 0xe40b0862b02be 0x8e20afc3550472) (w 0x6a20c4c3ff0f66 0xa640c4815f02c2 0xb1414b415f84e6 0x57c19f8273046e)) (q (w 0xb641bd877682c3 0x18d423a848b054e 0x1164046832500f6 0xaec08385f10872) (w 0xd2c0c8819302c2 0xcfc01c882b04aa 0xa5c0ae815910f6 0x5860af8273046e)))) (q (q (q (w 0x52428186a3061d 0x584154807b011a 0x564083815d0be2 0x8dc19f8273052e) (w 0x1ec09e416182be 0xcfc2f88161033a 0x57c11b887b0392 0x1b4241413d820e)) (q (w 0x6742f880390c02 0x56409e81c90ffe 0x57c11b887b052e 0x1b63158273067e) (w 0x261a09ec0cb0b99 0x11ec322415f87c6 0x6260be800a82c3 0xca420c846d02c1))) (q (q (w 0x65e34e86448323 0x1912033c39300cd 0x66432241a9909e 0x24cc15586b68333) (w 0x208a0a2c079028a 0x13441cf41d583aa 0x10c41fd87328473 0x79421385690b36)) (q (w 0x1b6c32242978c8a 0xaee23b86448557 0x1912162c4750c89 0x107432242d988f2) (w 0xc962318490861f 0x191219fc6950c89 0x118c0f7434b88e6 0xdbe243864483df))))) (q (q (q (q (w 0x19121c2c48b0c89 0x794322433d867a 0x7b623181ec83cb 0x19120f4c1e90c89) (w 0x1c9432241e783ce 0xe7e231841e8733 0x19121d1c7910c89 0xcc432243ad8f6e)) (q (w 0xebe41b86448663 0x19121d8c4631021 0x228c32243b390fa 0xcce1998644876f) (w 0x19121dcc4631015 0x118c45443bd910a 0xf0e4418644877f 0x19121ecc5790c89))) (q (q (w 0xa432240ed81da 0xf6e40b86448053 0x19121f9c463091d 0x17432243f79132) (w 0xfee4a9864480bb 0x1912206c4631059 0x118c415441d92da 0x1960328644883f)) (q (w 0x191207fc46301fd 0xa8c32244238eca 0x109e23189988547 0x191213dc27b0c89) (w 0x5c432244299066 0x136231804c82e3 0x1912131c2630c89 0x16432242f985f2)))) (q (q (q (w 0xe961d2864480b3 0x191221dc7430c89 0x20ec32243018602 0xee231803a887b) (w 0x19120e7c1cf0c89 0x6b4322431d863a 0xae0158644835b 0x191205cc0b90c89)) (q (w 0x20e432244538b0e 0x26604c864488ab 0x1912117c22f0c89 0x714322414f829e) (w 0xc461888644838b 0x191222bc84b0c89 0x118c230446d8e96 0x826104864488c3))) (q (q (w 0x56a164c2c90c89 0xd64308415b8416 0xf0c36882588417 0x118e35c814c86b3) (w 0xa9416f83eb0761 0xf1c1a783b0854b 0x9a41c18774869f 0x4ae083812a8763)) (q (w 0x1092237c40306e5 0x2cc1fd4425914e 0xedc131c33b04c6 0x30e06185b28677) (w 0xede1ff83e511bd 0xb621f2c6bf06c9 0x4ec1ae849503d6 0x544376413b8282)))))) (q (q (q (q (q (w 0x3d408c839500c6 0xe400280e501d6 0x3ec0a8827880c7 0x3d601c800501ca) (w 0x54407a82370209 0x18c01c800501ca 0x3ee200800281eb 0x6c402888270275)) (q (w 0x1d5c1cc805d089a 0x422028c1510072 0x64c02881ef04da 0x3cc14981d101f6) (w 0x18c075803902a2 0xe400280e501ea 0x4cc07d88da80a3 0x14072815101d6))) (q (q (w 0x3d402881390072 0xe4c46840518232 0x3ce23e82d880c7 0x3c207ac21d071d) (w 0x3ee17580ef03ee 0x23da082c47d0dfd 0x152416c41198806 0xa240f9814a8267)) (q (w 0x186a09cc5450a0e 0x7c209dc63b00da 0x74c0b5414189be 0xd5c1fc84ce82d7) (w 0x7ae03986108327 0x84c14380530f09 0x195410b853b041e 0x1ac0e48149089e)))) (q (q (q (w 0xbc40d186870382 0x7aa029c45f0302 0x2f40fd41818962 0x1a9c3f8822304ce) (w 0x1e2c232846b068a 0x101c0668315062e 0x18ac2e686350816 0x116c2b984ad0286)) (q (w 0xaba05ec3ff036a 0x11e023833901c2 0x8a20f5c97d06f9 0x32c2cb840708ce) (w 0x4641a141f18442 0x19ac0b182cc8233 0xe340f841f38d22 0x116416f840c83e3))) (q (q (w 0x7ee219830083ef 0x3f2107c4d10dad 0x1b1c32d4229861e 0x78626881e10346) (w 0x1cb2133c30f07b1 0x2163ab8453010a 0xc3c180849d0575 0x80c10281db02d2)) (q (w 0x6213cc4e30cce 0xdec202800303c2 0xaee1ff86348527 0x190437a83810eed) (w 0x15cc428817a859b 0x5ee2ae85570a0e 0x1aca166c8b10599 0xe04156810d002a))))) (q (q (q (q (w 0xb042da85ad0b52 0x18ac0bd82cd00de 0x561ff808d0806 0x100c00a830f030d) (w 0x5615d83ff0006 0xffc0018231084d 0x6543bc85b682f7 0xffc15d8403009a)) (q (w 0x253200ac019002a 0x13603783d502ce 0x59e30d8227085d 0x76c0ee80f30e65) (w 0xe42fe82b90442 0xba429d832902ce 0x1bc08686550f16 0x18342ef80f90c72))) (q (q (w 0x33400c85d1090a 0x100c31583ff002a 0x111a037c3ff011a 0x18ac2bd8507009a) (w 0x1722026c403002a 0x1744026806f118e 0x541ff84030032 0x334046878c809b)) (q (w 0x169c2d685a9021a 0x5402685b30186 0x56201862b07fe 0x1b52026c15903a9) (w 0x1be06c83a10806 0x30e421806b0191 0xd7c129814300bd 0x5f41de405f8c6a)))) (q (q (q (w 0x640d3830f03f6 0xf8c42c86348193 0x110c1ba40f387a2 0x47c0d3889481f3) (w 0xf8c31a41678212 0xafc022822f00b6 0x59c22b801900c2 0x3840bf80e30806)) (q (w 0x82c0ca829c81c3 0x64323822f044e 0x41c14e41678c3e 0xf6c1d1825f042e) (w 0x5fc063816700b2 0x37c2e680390c3e 0x69c40e840c80b3 0x42408f82e50fee))) (q (q (w 0x1ecc07040df8606 0x5fc20180df00b2 0xf72070c27b00b3 0x1464437856d0246) (w 0x133c18b831504be 0xd5c2e6843f0f06 0xa9c1ca83410766 0xaa431a82db05be)) (q (w 0xdec1f382a30a4a 0x12bc236875306f2 0x184403082bf0c8e 0x100c41280e10032) (w 0x38602c80390c3e 0x149415481070505 0x48e3a98379111e 0xc9c48e806904ed))))))) (q (q (q (q (q (q (w 0x18d407c818f0b4a 0xe5c07f837b05ae 0xa3c34b8349015e 0xe416d82df054e) (w 0x1dc08c830300b2 0x384084840301be 0x1d7c14f893881f3 0x1dc07c830b0796)) (q (w 0x464091832f01be 0x100c02c83030212 0x9dc39040f981c2 0x15ec0c780690142) (w 0x2bc1ce812f05ae 0xfac31a86970692 0xf441f183ef07ce 0x1cc2f880390c3e))) (q (q (w 0xc0c02c821301f2 0x100c06f80770232 0x1dc0bc80e10212 0x384084840301be) (w 0x7dc14781f28143 0x7340de85b7033a 0xcbc1bb81af09d6 0x7c394802d004a)) (q (w 0x37c08c80390c3e 0xbd403985f10806 0x85c10a81690606 0x38408480a10422) (w 0x474023401f80b2 0x42406f801f0016 0x109200fc40301c2 0xaac18784590662)))) (q (q (q (w 0xc3c17b402588ba 0x1df2023c1a708ba 0x2c433e40598112 0x4740844073816e) (w 0x2de05881988143 0x22403a80790281 0x3543d385010ac6 0x41c04d80b70c56)) (q (w 0x26e05080730c02 0x3cc16882bb0501 0x66431540df81aa 0x18400c864701be) (w 0x140432a85630ae6 0x2c4083809b0292 0x1cc300863d023a 0xffc0ad40738142))) (q (q (w 0x4240e280728137 0xd3431a4073823a 0xdec1ce89090c8e 0x197c2cb40a187a2) (w 0x17c407486470c6a 0x191c11083d10116 0xdcc15480190b9a 0x11f41ad82a70142)) (q (w 0x36405985cd05b2 0xb6c3ae83fb018e 0xcf403983c9079e 0x1cc0d880608163) (w 0x19cc42c40d9867a 0x18d406c85e30ef6 0xcf403983c907a2 0x18ac06a86470c22))))) (q (q (q (q (w 0x57c03040b18162 0x180419e80730162 0xc3c02240b18032 0x1840cb83e30c6a) (w 0x1cc21483c9000e 0x11619e80b103ce 0x1c19f876d02c1 0x1cc19e83cf008a)) (q (w 0x50c29040458012 0x17c422d807b0b9a 0x18ac06488670112 0x1cc1ff81a90806) (w 0x1140038009067e 0x2c42a489448163 0x5840d483c305b2 0x1cc0048007067e))) (q (q (w 0x243400a40b1867a 0x8842e687710193 0x180432382170182 0x76c0f3860106a6) (w 0x6402486470c56 0x11f402283ff0806 0x30206cc0b100c2 0x178c2f885cd066e)) (q (w 0x1dec3698707093e 0x158428385830b2a 0x35416885690aca 0x37e20c864703fa) (w 0x85c113802f0b99 0xbe01c861f0012 0x97c1e887ef0999 0x187c01786690372)))) (q (q (q (w 0x18f406f86010072 0x11f406c8161061e 0x18d4315833d00e6 0x12432380610c22) (w 0xffc20180b10032 0x1264210402f808a 0x159429985830f9a 0x35406f82d10ad2)) (q (w 0x106431e80890c02 0xb1421181db03ce 0x191c024802f05b2 0x18d405886110032) (w 0x11420183ff0c56 0x1b4181402f867a 0x7b4201802f008b 0x1860fe802f0182))) (q (q (w 0x165445e8465093d 0x1f3429886a90ace 0xbc323804900c2 0x100c31583ff03b6) (w 0x8b4184848480c3 0x159c27385cd0a3a 0x70c08440b18aee 0x24140e4806b0be2)) (q (w 0x3540178289056e 0x1aa429d853109ce 0x366201862b0f9a 0x116c02683d50b6d) (w 0x139c06c861f0162 0xffc31a87cd0a62 0x136201862b01aa 0x7da058c0450211)))))) (q (q (q (q (q (w 0x173422d83030346 0x100c058861f043a 0x76c030804d005e 0x8742e683a70212) (w 0x85c25480b10c3e 0x76c0178061009a 0x1dc08440b18806 0x2401780b10c02)) (q (w 0x42401740b1800e 0x1cc3ae872a81b3 0x2400388970e2a 0x37e06c80b10176) (w 0x173432383a70859 0x107c12f801708fe 0x110c26440178c02 0x1d740ed8017049a))) (q (q (w 0x57c31a83d1079e 0x1c42db83030c3e 0x1b431a88f70be2 0x37c315830302be) (w 0x78c1e783d105b6 0x2ec05880d90e2a 0x2400380ad112e 0x134a00bc02f00e6)) (q (w 0xf3c12e80718892 0xc32056c01700e6 0x2c623f86010f66 0x191c01d840f00bd) (w 0x101412f83bb0162 0x5c0178007025a 0xa9c19c862b016a 0x17e039874d066a)))) (q (q (q (w 0x4b2058c3e30259 0x2c431a805f07a2 0x187c00b825d04ae 0x1cc056833900da) (w 0x2f202fc02f0606 0x4c413481cb0caa 0x1ec31585cd0c3e 0x17c201845b0d92)) (q (w 0x1cc18188670be2 0xf3a02fc017005e 0x1c605d807300e2 0x4040e482950c3d) (w 0x1342e6838b042e 0x18422d807b0b8e 0x1c00482610c02 0x17c412c819d03b6))) (q (q (w 0x1cc12c807100e6 0x100c157889a80e3 0x2ec0038009112e 0x2b44408070815b) (w 0x1c6039825700e6 0x7244b280950761 0x58c09f81310b9a 0x116c315808700f6)) (q (w 0x187c1e48291079a 0x9cc1df85f10c6a 0x17c433815f04ea 0xbc00480070606) (w 0x1802043c07300e2 0x116c33e85cd03d6 0x1ecc31e40958be2 0xec2e680cd007a))))) (q (q (q (q (w 0xa941e582a705b6 0x219c2f8862b012a 0x9cc1df83250c3e 0xbc039830300be) (w 0xce405a807104be 0x173201dc087066a 0x10d410e84ab074e 0x9cc26087e70c3e)) (q (w 0x13410b830303ee 0xefc30083c900c2 0x2ec00b8077049a 0x1c038803b03b6) (w 0x5e01780730012 0x104a017c02f0212 0x195c421403b8592 0x6b4269404d9346))) (q (q (w 0x18608d843a80bf 0x92038c2e10f91 0xad40058047034e 0xdb4038402583d2) (w 0x9412e4047872a 0x1d5c237804f00ba 0x100c00480e5008e 0xbc00540098072)) (q (w 0x972004c009004b 0x11e012804f00ba 0x9941fe839504d5 0xf243ae80e50ffe) (w 0x1443ab804f00ba 0x24023802503d2 0xfea004c0390806 0xec20b4047809e)))) (q (q (q (w 0x24023403b8736 0xbe417d80a88013 0x1de42db81590586 0x82418883950c6a) (w 0xde401080ed06f6 0xaf2010c4030eae 0x9cc1d784cb070a 0x2014203864907a2)) (q (w 0xdec3ab8403080a 0x18d2028c00901da 0x19542b980510546 0xad401085cd106a) (w 0x1804201875306f2 0x8600487570072 0x1461cb87310109 0x1de004807181da))) (q (q (w 0xebc26581050c8d 0x101c32483d104e6 0x15cc03b8635100a 0x173428086550cce) (w 0x8406380dd028e 0x18042f180ed06f6 0x46c08380090072 0x15ec3c382d88043)) (q (w 0x884050840708fa 0x18c2e686350c8e 0x3741e888491212 0xf243ae837b018e) (w 0x1d5c07683cf07f6 0x180400480070042 0x51a004c4030072 0x13d4051851d0086))))))))) (q (q (q (q (q (q (q (q (w 0x1c142bd85450a0e 0x18c30085cd080e 0x31c07180dd07a2 0x100c1fd83c90eba) (w 0x3b41bd802f0eae 0x3bc09484068043 0x140432a84f10ae6 0x8740658305106a)) (q (w 0x794071821480c7 0x192416f852480ef 0xc741ca80c10f3e 0x178c03185cd015e) (w 0x187c01081070236 0x3b41bd86350012 0x1d5c39480770c02 0x117c0b840218806))) (q (q (w 0xaa404585f103a6 0x1f141ca85b708de 0xb6c1e8843b01ca 0xf243ae80c700ba) (w 0x13c023800b079e 0x1d5c20186350042 0x9fc1ac4021805e 0x3b4154808b0be2)) (q (w 0x57c16d890908de 0xedc20183cf0792 0x2600487570042 0x840048071009d) (w 0x1442364009818e 0x2620180210012 0x192010c40308d9 0xe0c11a40478806)))) (q (q (q (w 0x14606680f6809f 0xd9c2b485070185 0x1d5c1e4405d81aa 0x19611080fa80c7) (w 0x79401481cf0421 0xd9c00982fc8053 0x139c2b380f1013a 0x32c3e6853109e6)) (q (w 0x27400784d68027 0x1482007c04301e2 0x1dd2021c2ad0706 0x22411540718702) (w 0x69431140778b9a 0x12c119801c810f 0xee201803a803b 0x12e2018753054d))) (q (q (w 0x642045c4030285 0x5b4369820703b6 0x22e1ff808a812b 0x27633385630561) (w 0x14fc1bf82690be1 0x22c113809d0a02 0xbc43238109013b 0x80a050c49b019a)) (q (w 0x28e2718563037e 0x4c15c81450ecd 0x128419581f10442 0x187a054c4b105ce) (w 0x191c054806d013a 0x18ac2e384ad0c92 0x276201808b0142 0x4a050c0fb080d))))) (q (q (q (q (w 0x14023401383b6 0x2a61138296808f 0x52c1228127007d 0x166c1a285070ec2) (w 0x11f424f823b0b2e 0x89c09283290846 0x22c20182f1019a 0xd9c1f7870c807f)) (q (w 0x89c0448059032a 0x191c24d803f019a 0x63202cc08b013a 0x1874066852103b2) (w 0x100c26880591176 0xfc01c81fd0116 0xfe04e86470936 0x12d443784b70371))) (q (q (w 0x19240b28059844e 0x191c01c808b007e 0x2a430f403f8936 0x191c01c809d007e) (w 0xacc153403f8936 0x10a43bf83850016 0x134418780470846 0x2b61f785de808f)) (q (w 0xd9c359870d021a 0x18ca058c4030c4e 0xca405882ad008e 0x2a43068201024a) (w 0x189c04e808b019a 0x186c31c82270806 0x1ab201fc039007e 0xaa43d3822d0492)))) (q (q (q (w 0xc3c13c82ff0a02 0x11e11080cf09a2 0x192054c30f0e05 0x3c410284070022) (w 0x44427a85330ae6 0x1e3c3e585690ac2 0x13440544011845a 0x76c356822c80cb)) (q (w 0xc3c03283d90552 0x1802054c221019e 0x27c12040b1807e 0x11e110804700ca) (w 0x2d604f82d10c1d 0x2d411080890021 0x3a008c4b3008e 0x148414d856909ea))) (q (q (w 0x14042ba822d0f1e 0x88403282790552 0x15cc050400f895e 0x158403a807909ea) (w 0x1e3c29087cb0ad2 0x192400780d3045a 0x22c32382210022 0x27420185c70c56)) (q (w 0x70a007c0b1007e 0x11c323401183a6 0x1e7c00940478966 0x8fc023864904ce) (w 0x16404f80768027 0x22c08980130c8e 0x100c2e3862b013a 0x2c4007823f007e)))))) (q (q (q (q (q (w 0x27404580468027 0xfc20185c70c56 0x2a432340478162 0x18ac04e808b008e) (w 0x8b2023c0b10806 0x12cc036809f1176 0xa6c2f04059847e 0x19540ed857304da)) (q (w 0x1ec134804f07a6 0x1ac04740658c56 0x187c03285f1049e 0x18ac02c86490442) (w 0x4c02386470806 0x3c01f809d0116 0x30c196400f8162 0xffc00786348027))) (q (q (w 0x68c137400f8b9a 0x11e00c800e807f 0x158c02cc08906cd 0x74032c0510a02) (w 0x126c066800f0116 0x62200ec303008e 0x1344219842b005e 0xc1c3fc836b001e)) (q (w 0xca415483d10612 0xd941b3874f090a 0x19542b186a30ae6 0x22c02885010a06) (w 0x28c2804075819a 0x4ec2fe8051043a 0x11c20184b300ea 0x126c066801d07fe)))) (q (q (q (w 0x8a200ec3030116 0x11e20184d10866 0x11c04580cd00c9 0x126c0078019001e) (w 0x5a4102400f803a 0x3c2e6401d8272 0x23ec0e483a8801f 0x41c2c5806b018e)) (q (w 0xfc37483b50472 0xc0d182f100a6 0xfe007817b001e 0x11e29d80c106fd) (w 0x52c009816b0419 0x11c30f40518346 0x17ac08480510caa 0x126c0078003007e))) (q (q (w 0xfc41d38852807f 0xfc00c84ad0c92 0xdfa01fc00f0006 0x100c31580510cae) (w 0x1e3409583e4808f 0x3c0c0800280a7 0xf1400b83b880cb 0xc30881a3022a)) (q (w 0xfc032839f001e 0x83416340178962 0x1224005403f8b56 0x5a032c4d1005e) (w 0x324007401787fe 0x5c19b801700eb 0x5c022800f0006 0x7200bc3ff0806))))) (q (q (q (q (w 0x29a00ec4d10a66 0x5dc00b8403061e 0x2a022c00f0006 0x3c00181d3036e) (w 0x19040ec85ba80ef 0x234029838100f3 0x541f7863500a7 0x31c06b868b00ee)) (q (w 0x3c00181b30f2a 0x22e02284030c56 0x21c100881b00a5 0x35c005868b00ee) (w 0x22c0d98795018e 0x18ac007800309a2 0x1a2a03bc0450806 0x18ac2f58053005e))) (q (q (w 0x22e03b80450806 0x97c035827d0c3d 0x112c26681c70382 0x5d41e083f7087e) (w 0x17ac0458053000e 0x18ac007800309a2 0xfbc03b80450806 0x5631a8017002a)) (q (w 0x192029c5610105 0xc00a81d3036e 0xb440fa4015801e 0x4dc10f801d0ad2) (w 0x100c315800f0006 0x17ac0ef81650c92 0x1dc02284030c56 0x5410080150c92)))) (q (q (q (w 0x35c13d40158032 0x7940d0876b0016 0x760078003002e 0x19618c807107a9) (w 0x1c6008807f0635 0x4403f807d067d 0x1ac40284077802e 0x18ac007800305a2)) (q (w 0x2142028c403003a 0x16ac2ab83190ae6 0x4740d4407d807e 0xc00b81a300e2) (w 0x17fc03e8071801e 0x74201862b0c0a 0x16d203ec045002a 0x18ac03c806500a2))) (q (q (w 0x97c02640518806 0x191c12a806b0c3e 0x68c02880770022 0x354022800f0006) (w 0x100c00a862b00fa 0x14140ff80468023 0xc008861b0bfa 0x4600a801d001e)) (q (w 0xfc2d585570d05 0x3c2ff829300e2 0x7420180450c56 0x16201fc011002a) (w 0x30c28085630526 0x44022800f0006 0x54315803f01aa 0xdec0f0403f8806))))))) (q (q (q (q (q (q (w 0x18cc2fe82ad00ba 0xc0228011007e 0x5400e862b001e 0x149c42140118806) (w 0x7603a8010802b 0xfe008890d001d 0x4400783370005 0x206c3fc401d803a)) (q (w 0x2040ab80870696 0x83c4a3817510ce 0x13440d1824f03a2 0x44201806d002e) (w 0x7401f800f0006 0x3e47b800387fe 0x1022008c0030f65 0x24a00bc31507ae))) (q (q (w 0x88c270801d870e 0x3c2f8403f802e 0x11e00184d2808b 0x1732026c3fb0c55) (w 0x177a028c7210756 0x166001815f0362 0xc3202ec3e30159 0x1961fd800301c6)) (q (w 0x1a8c2c1895702dd 0x15fc28b85650836 0x22443884dd0f4a 0xb6c08781110c7a) (w 0xfbc0d883cb0652 0x264006862b0bc6 0x434083830d00ca 0x142032c00303fa)))) (q (q (q (w 0x14dc01e8635019a 0xb6c31e800f0be2 0x1743ab83cb0c56 0x41c323806500b2) (w 0x443248003021a 0x13201ec6110212 0x1c44026c0c701aa 0x17606285d700b3)) (q (w 0x193c0ef821f00b1 0x17ac0b9860080b3 0xfbc031862b0c8e 0x91401e805d00b2) (w 0x41c308810d0492 0xa7201ec0030212 0xf8c04240598e7a 0x10fc0c9804a80bb))) (q (q (w 0x149412f805b05be 0x1d4c05b89a307ce 0x180419d83fb0042 0xa1a025c0030eae) (w 0x12202dc1f90486 0xca4218836300a2 0x2241b582db078e 0x3c2f8805b01e6)) (q (w 0x158c00f862b0c8e 0x14ec28186a30a02 0xc0a486550ae6 0x16c001828a80b7) (w 0x192401e80110c22 0x18e02c861080b7 0x87c025c04b018e 0x52432a853b0c8e))))) (q (q (q (q (w 0x14ec02540658c02 0x21d2025c601043e 0xde444d8525005a 0x19540a380c70ea6) (w 0x17c422f86470096 0xcec032806b00f6 0x18a016c0030eae 0x17ac3238601043e)) (q (w 0xf4008802d0c56 0x242016c10900b6 0xf441f684070596 0xe5431d82df05f2) (w 0x174c010837b0736 0x31c06a80cb0c56 0x193c303821f00b2 0xf402d802d0c2e))) (q (q (w 0xb630f80550212 0xb201ec37b08a9 0x23bc25240198032 0xc3ab836f075e) (w 0x12e00187bc805b 0xc20a87470645 0x53412384f680ab 0x20a202cc07b08c6)) (q (w 0x41c026405b87de 0x1ec02b863c80c7 0x12c412580630492 0xe5402d85d280af) (w 0xfa417c804b087e 0x48444d404b8eae 0x1d5c01087530096 0x4401c804d0676)))) (q (q (q (w 0x35431580c70196 0x12e25784b10006 0x12c2f8835100b1 0x3c2f8803900ae) (w 0x184401c86010022 0xbcc40f8082801f 0x104c20a805506f6 0xde2025c0030072)) (q (w 0xc208404d8006 0x15e00183ce80ab 0x1d3202cc003078d 0xc3fb405b8006) (w 0x196001833280c7 0x1ce2035c00311a1 0xc40a40718006 0x1de001841c80eb))) (q (q (w 0x2ba013c003004d 0xc06d40798006 0x1fe00182dc80fb 0xd3a040c0030305) (w 0xc02f40838006 0x17e0da81848007 0x162028c1b500a1 0x55403e40598652)) (q (w 0x21621980fc80fb 0x72007c00f0031 0x8fc0074017802e 0x7629c800e8033) (w 0x3a043c1a7001d 0x46c007408b823e 0x246138800e811f 0x3a049c259001d)))))) (q (q (q (q (q (w 0x95c007409984b6 0x27e13a800e813b 0x67a050c25d001d 0x7a400740a38032) (w 0x18e031800e814f 0x3a054c251001d 0xc9c00740ad8786 0x1c6038800e815f)) (q (w 0x3a058c8e7001d 0x1d400740b587b6 0x2de276800e80eb 0x3a03bc077001d) (w 0x10f400740bb84f6 0x30e1dc800e817b 0x3a00cc01909b5 0x53c007402b8056))) (q (q (w 0x326364800e818b 0x3a065c457001d 0xa7c007406d80da 0x186030800e819b) (w 0x3a001c003001d 0xa400740098012 0x3e009800e8053 0x21441c080530ae5)) (q (w 0x190416083468027 0x162009c08d0026 0x22c005405385b6 0x187a067c07300b3) (w 0xa12069c6010d42 0x4cc03b40d78ad6 0x1c1774077867a 0x1b40f784610166)))) (q (q (q (w 0x6f2003c3030192 0x35c338862b0232 0x34c30f80c10a76 0x11412f860106a2) (w 0x110c1f940b3833a 0x2cc04e81ef00ea 0x30a03ac303000e 0x19a03ac075005e)) (q (w 0x173406a862b047a 0x67403d80f509ca 0x187c1a8860100ea 0x30c022805b000e) (w 0xda2003c303005e 0x7bc05b402f812a 0x18f2033c1bd033a 0x140c1fa806702da))) (q (q (w 0x11403681190292 0x1b4a033c073020e 0x18f40b6846308d2 0x14042c080d5008a) (w 0x1ec00381070f4e 0x9c1904075808a 0x1441ca803100f2 0x187c00580f50b9a)) (q (w 0x1a402289650392 0xfd431e816d0376 0x18ac08c81490a06 0x22c03380a900ea) (w 0xe7c022808f00e6 0x18041818007020e 0x21c20640078022 0x74057402785ca))))) (q (q (q (q (w 0x9c2628092803b 0x9e04380630116 0x9200fc01f000d 0x19240038027019a) (w 0x3cc0294063895a 0x15a42bd89570f4a 0x89435d40538aba 0x19c43b845080cf)) (q (w 0x524068810b09ba 0x14c2a28507120a 0x18f42f18025001a 0x1ec323862b0092) (w 0x11400e80270c3e 0x7c00880070072 0x152006c30300c6 0x22c416d83130106))) (q (q (w 0x9a4028401d92ae 0x742ae85070036 0x1ec30f862b0c7a 0x114003803907c6) (w 0xc0c006801f0022 0x72c01f8480800f 0x3629d8573002e 0xba00bc0910531)) (q (w 0xd2c050401b855a 0x314005808700e2 0x76003836f063e 0x1a7c10b825f0081) (w 0xdbc03d89650dd6 0x16200fc007008a 0x76003801d0172 0x110402b834b0131)))) (q (q (q (w 0x961b784c9087e 0x1a41d282cf04ed 0xd4012809f08aa 0x14003805b00ca) (w 0x17f402785c0804b 0x85c03d876707a6 0x171c022836f0082 0x1c0cb81db0c56)) (q (w 0xeb43298276804f 0x11c485843900d2 0x27c22a83a50066 0x187c00f831f004e) (w 0x1c3b7802d0b8e 0x1d6a013c01d000a 0xca40128107007a 0x187c00f801d004e))) (q (q (w 0xc7c016862b0b8e 0x2ea00ec0070ede 0xc01680cd01ce 0x7600e80070022) (w 0x115400e828d0e5d 0x2200ec00706de 0xe4430e401f800e 0x18f2012c5c50bf2)) (q (w 0x18d42e6862b0086 0x1c022800900f6 0x241406380ba804f 0x9a016c007008a) (w 0xbe003801100ba 0x173431581350c79 0xbc019c0450c8e 0x21200ec01d0022)))))))) (q (q (q (q (q (w 0xbe003830f08ba 0x140432382790c01 0x45c0038045120a 0xbe41285c7005e) (w 0x146c00c80010145 0x6ac271850b040e 0x5b4176850109ca 0x9409e821b06fa)) (q (w 0x17e42e2807b0c3a 0xe22000c045000e 0x180200cc60106a2 0xbc0228019027a) (w 0x180410e85cc8033 0x601780010032 0x5fc005802b0099 0x18640c580cb0eae))) (q (q (w 0x1ec30e80070086 0x44022861b0b8a 0x342df40198002 0x97c05e808f0bbe) (w 0x14ec3b482850512 0x114003802d0caa 0x6f40ce8060801b 0x2d4014816904fe)) (q (w 0x32012c045000e 0x140c1fa8025042e 0x114324807b005a 0x3600e80010032) (w 0x242db807d0065 0x9410b85f506c2 0x140c32a83f50a76 0x1c022807b005a)))) (q (q (q (w 0x3400e80110c3e 0x2403640018002 0x11141314009800e 0x3b403589230732) (w 0x1d5c00080390042 0x44013400d800e 0xa8c1cb800c8033 0x6400880070d86)) (q (w 0x6600d8044801b 0x138c2b185810c7a 0x6e02282690a02 0x138c2b185810031) (w 0x3c00d85010b96 0xe400685c70c56 0xe430080010022 0x198438440018002))) (q (q (w 0x1ec044863d1086 0x106c10c80be801b 0xd4400680150dde 0x114003861f00f6) (w 0x4400f862b01aa 0x1c4005400d8c02 0x418e875700de 0xc4d8400b800e)) (q (w 0x4003800d0196 0xa82004c0090007 0xb8c01b80a50122 0x56401c80eb046e) (w 0xdc2006c0010006 0x3e000800302b2 0x1c05380770159 0x40c16a8436802b))))) (q (q (q (w 0x11402f80230336 0x6600180390002 0x75c00c8153012d 0x5640028031046e) (w 0x32002c0010006 0x33a006c005002a 0x3c00f800d000a 0x20642f140058022)) (q (w 0x1ec42186550ae6 0x18ac31a8601001b 0x2c40058649011a 0x2400180390002) (w 0x1fa005c045000a 0x34009808f0652 0x1431a808d00f6 0x440018039008a))) (q (q (w 0x2c00486490c02 0xc01c801f0c56 0x40a88016800b 0x8dc05540098006) (w 0x1cc4040877305a6 0x158c02583e107be 0x18ac00488430a02 0x1c0ae803b00f6)) (w 0xc00280010136 0xd540014001808a 0x110002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h55 h56 h59 h61 h79 h84 h86 h90 h95 h109 h117 h120 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have good : Claims4 f s2573437 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1363 u31 31) u59 59),(R u127 Z2414 127),(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R Z348 u79 79) u103 103),Z1606,Z2978,(R (R Z348 u79 79) u103 103)⟩,⟨Z615,(R u98 Z1948 98),Z3463,Z615⟩,⟨Z961,Z2229,Z3787,Z961⟩⟩,⟨⟨(R u65 Z118 65),Z1404,(R (R Z2615 u55 55) u59 59),Z4076⟩,⟨(R u1 Z417 1),(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),(R u1 Z417 1)⟩,⟨(R Z665 u79 79),(R (R Z2058 u103 103) u120 120),Z3540,(R Z665 u79 79)⟩,⟨Z1063,Z2259,Z3874,Z1063⟩⟩,⟨⟨(R u1 Z200 1),(R u61 Z1454 61),(R u117 Z2733 117),Z4156⟩,⟨Z498,(R u34 Z1800 34),Z3221,Z498⟩,⟨Z721,Z2117,Z3617,Z721⟩,⟨(R Z1177 u95 95),(R u109 Z2313 109),Z3923,(R Z1177 u95 95)⟩⟩,⟨⟨Z275,Z1501,(R u127 Z2850 127),Z275⟩,⟨Z554,(R u109 Z1887 109),Z3328,Z554⟩,⟨(R Z825 u79 79),Z2179,Z3716,(R Z825 u79 79)⟩,⟨(R Z1260 u17 17),(R u109 Z2357 109),Z3955,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1369,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4050⟩,⟨(R Z377 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2994,(R Z377 u16 16)⟩,⟨(R u15 Z619 15),(R u39 Z1965 39),Z3488,(R u15 Z619 15)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2240,Z3823,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1418 u20 20),Z2643,Z4118⟩,⟨(R u1 Z426 1),Z1746,(R (R Z3120 u123 123) u128 128),(R u1 Z426 1)⟩,⟨Z690,Z2064,Z3561,Z690⟩,⟨(R (R Z1070 u81 81) u86 86),Z2266,Z3896,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),(R u61 Z1466 61),(R u117 Z2742 117),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u15 Z513 15),(R u98 Z1826 98),(R (R Z3225 u125 125) u128 128),(R u15 Z513 15)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z2134 34),Z3632,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1182,(R (R u109 Z2325 109) u125 125),Z3931,Z1182⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1513,(R u61 Z2930 61),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z561 u79 79),(R u34 Z1910 34),Z3339,(R Z561 u79 79)⟩,⟨Z917,(R (R Z2196 u47 47) u59 59),Z3724,Z917⟩,⟨Z1280,(R u109 Z2362 109),Z3960,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1390 u95 95) u123 123),(R Z2482 u128 128),(R (R Z4061 u56 56) u120 120)⟩,⟨Z401,Z1649,(R (R Z3015 u90 90) u114 114),Z401⟩,⟨(R u15 Z632 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3495,(R u15 Z632 15)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2250,Z3849,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z172,(R u84 Z1428 84),(R (R (R Z2670 u20 20) u50 50) u56 56),Z4123⟩,⟨(R u65 Z443 65),Z1781,(R u63 (R u61 Z3137 61) 63),(R u65 Z443 65)⟩,⟨Z701,Z2093,Z3578,Z701⟩,⟨(R u18 Z1089 18),Z2271,Z3907,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1481,(R (R u117 Z2750 117) u125 125),(R u65 Z227 65)⟩,⟨(R u15 Z525 15),(R u98 Z1837 98),(R u127 Z3260 127),(R u15 Z525 15)⟩,⟨Z815,(R u98 Z2148 98),Z3641,Z815⟩,⟨(R u84 Z1213 84),Z2329,Z3938,(R u84 Z1213 84)⟩⟩,⟨⟨(R u39 Z310 39),Z1529,Z2948,(R u39 Z310 39)⟩,⟨(R Z590 u16 16),(R u34 Z1923 34),Z3434,(R Z590 u16 16)⟩,⟨(R (R Z941 u17 17) u20 20),Z2205,Z3756,(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2367,(R (R Z4030 u56 56) u120 120),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1395,Z2488,Z4068⟩,⟨Z405,(R (R Z1656 u95 95) u128 128),Z3086,Z405⟩,⟨(R u109 Z653 109),(R u39 Z2020 39),Z3517,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2255,Z3861,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1438 84),(R u117 Z2727 117),Z4139⟩,⟨(R u65 Z450 65),(R (R Z1794 u97 97) u103 103),(R u61 Z3187 61),(R u65 Z450 65)⟩,⟨Z716,(R u109 Z2103 109),Z3613,Z716⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2306 109),Z3915,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R u117 Z2787 117),(R u65 Z237 65)⟩,⟨Z542,Z1850,Z3323,Z542⟩,⟨Z820,(R u98 Z2158 98),Z3684,Z820⟩,⟨(R (R Z1232 u86 86) u120 120),Z2344,Z3945,(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1547 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),(R u39 (R u15 Z318 15) 39)⟩,⟨Z598,(R u98 Z1938 98),Z3449,Z598⟩,⟨(R u84 Z951 84),(R Z2222 u123 123),Z3763,(R u84 Z951 84)⟩,⟨(R u18 Z1305 18),Z2374,Z4035,(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1364 u31 31) u59 59),(R u127 (R u109 Z2420 109) 127),Z4047⟩,⟨(R (R Z350 u79 79) u103 103),Z1617,(R Z2989 u50 50),(R (R Z350 u79 79) u103 103)⟩,⟨Z616,(R u98 Z1949 98),Z3464,Z616⟩,⟨Z963,Z2230,Z3789,Z963⟩⟩,⟨⟨(R u65 Z125 65),Z1406,(R (R Z2620 u55 55) u59 59),Z4077⟩,⟨(R u1 Z421 1),(R u98 Z1736 98),Z3117,(R u1 Z421 1)⟩,⟨Z671,(R (R Z2060 u103 103) u120 120),Z3542,Z671⟩,⟨(R u117 Z1064 117),Z2261,Z3875,(R u117 Z1064 117)⟩⟩,⟨⟨(R u1 Z205 1),(R u61 Z1456 61),(R u117 Z2736 117),Z4157⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1801 34),Z3222,(R (R Z509 u66 66) u90 90)⟩,⟨Z722,(R u34 Z2119 34),Z3618,Z722⟩,⟨(R Z1179 u95 95),(R u109 Z2315 109),Z3924,(R Z1179 u95 95)⟩⟩,⟨⟨Z282,Z1503,Z2912,Z282⟩,⟨Z558,(R u117 Z1888 117),Z3333,Z558⟩,⟨(R Z826 u79 79),(R (R Z2191 u47 47) u59 59),Z3719,(R Z826 u79 79)⟩,⟨Z1273,(R u109 Z2358 109),(R (R Z3957 u56 56) u120 120),Z1273⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1370,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4054⟩,⟨(R Z378 u16 16),Z1643,Z2997,(R Z378 u16 16)⟩,⟨(R u15 Z620 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3489,(R u15 Z620 15)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2241,Z3830,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z1425 84),(R Z2645 u123 123),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u65 Z434 65),(R u39 Z1751 39),(R (R Z3122 u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z691,Z2068,Z3563,Z691⟩,⟨(R u18 Z1077 18),Z2267,Z3901,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u61 Z1467 61),(R u117 Z2745 117),Z4165⟩,⟨(R u15 Z518 15),(R u98 Z1827 98),(R (R Z3226 u125 125) u128 128),(R u15 Z518 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z2135 34),Z3633,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1184,(R (R u109 Z2326 109) u125 125),Z3934,Z1184⟩⟩,⟨⟨Z300,Z1514,(R u61 Z2931 61),Z300⟩,⟨(R Z564 u79 79),(R u34 Z1916 34),Z3341,(R Z564 u79 79)⟩,⟨Z934,Z2197,Z3726,Z934⟩,⟨(R (R Z1282 u81 81) u90 90),(R u109 Z2363 109),Z4017,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1392 u95 95) u123 123),(R Z2484 u128 128),Z4062⟩,⟨Z402,(R Z1653 u95 95),(R (R Z3016 u90 90) u114 114),Z402⟩,⟨(R Z643 u45 45),Z2011,Z3496,(R Z643 u45 45)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2252,Z3854,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z173 84),(R u84 Z1429 84),(R u84 Z2682 84),Z4135⟩,⟨(R u65 Z446 65),Z1782,Z3177,(R u65 Z446 65)⟩,⟨Z703,(R u109 Z2096 109),Z3579,Z703⟩,⟨(R u18 Z1093 18),Z2273,Z3909,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1490,(R (R u117 Z2751 117) u125 125),(R u65 Z231 65)⟩,⟨(R u15 Z530 15),(R u98 Z1838 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u15 Z530 15)⟩,⟨Z817,(R u98 Z2151 98),Z3661,Z817⟩,⟨(R u84 Z1214 84),Z2341,Z3939,(R u84 Z1214 84)⟩⟩,⟨⟨(R u15 Z314 15),Z1530,Z2958,(R u15 Z314 15)⟩,⟨Z594,(R u98 Z1932 98),Z3437,Z594⟩,⟨(R u84 Z948 84),(R Z2217 u123 123),Z3758,(R u84 Z948 84)⟩,⟨(R u18 Z1297 18),Z2368,Z4031,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1397,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4070⟩,⟨Z406,(R (R Z1657 u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z406⟩,⟨(R u109 Z654 109),Z2026,Z3521,(R u109 Z654 109)⟩,⟨(R u84 Z1021 84),Z2256,Z3864,(R u84 Z1021 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1439,(R u117 Z2729 117),Z4140⟩,⟨(R u65 Z452 65),(R (R Z1795 u97 97) u103 103),Z3196,(R u65 Z452 65)⟩,⟨Z718,Z2106,Z3614,Z718⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2307 109),Z3916,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1498 u125 125),(R (R (R Z2805 u86 86) u114 114) u120 120),(R u65 Z238 65)⟩,⟨Z546,Z1852,Z3324,Z546⟩,⟨Z821,(R u98 Z2160 98),Z3686,Z821⟩,⟨Z1235,Z2345,Z3946,Z1235⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1548 u86 86) u90 90),(R (R Z2964 u123 123) u125 125),(R u39 (R u15 Z320 15) 39)⟩,⟨Z599,(R u98 Z1942 98),Z3452,Z599⟩,⟨(R u84 Z952 84),Z2223,Z3764,(R u84 Z952 84)⟩,⟨Z1311,Z2375,Z4039,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),Z2435,Z4048⟩,⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2990 u50 50),(R (R Z351 u79 79) u103 103)⟩,⟨Z617,(R u98 Z1950 98),Z3465,Z617⟩,⟨(R Z969 u81 81),Z2233,Z3794,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1407,(R Z2641 u123 123),Z4078⟩,⟨(R u1 Z423 1),(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),(R u1 Z423 1)⟩,⟨Z677,(R (R Z2061 u103 103) u120 120),Z3543,Z677⟩,⟨(R u117 Z1065 117),Z2262,Z3881,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z207 1),(R u61 Z1457 61),(R u117 Z2738 117),(R (R Z4162 u56 56) u120 120)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1812 34),Z3223,(R (R Z510 u66 66) u90 90)⟩,⟨(R u15 Z735 15),(R u34 Z2122 34),Z3619,(R u15 Z735 15)⟩,⟨(R Z1180 u95 95),(R u109 Z2317 109),Z3925,(R Z1180 u95 95)⟩⟩,⟨⟨Z288,Z1504,(R u61 Z2918 61),Z288⟩,⟨(R Z559 u79 79),(R u117 (R u109 Z1898 109) 117),Z3335,(R Z559 u79 79)⟩,⟨(R Z827 u79 79),(R (R Z2193 u47 47) u59 59),Z3721,(R Z827 u79 79)⟩,⟨Z1274,(R u109 Z2359 109),Z3958,Z1274⟩⟩⟩,⟨⟨⟨Z88,Z1381,Z2468,Z4056⟩,⟨Z393,Z1644,Z3003,Z393⟩,⟨(R u15 Z621 15),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3491,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2242,Z3847,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1426,(R Z2646 u123 123),Z4121⟩,⟨(R u65 Z440 65),(R u39 Z1763 39),(R u63 (R u61 Z3125 61) 63),(R u65 Z440 65)⟩,⟨(R Z695 u16 16),(R (R Z2089 u33 33) u45 45),Z3572,(R Z695 u16 16)⟩,⟨(R u18 Z1081 18),Z2268,Z3902,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1478,(R (R u117 Z2747 117) u125 125),Z4166⟩,⟨(R u15 Z519 15),(R u98 Z1828 98),(R (R Z3227 u125 125) u128 128),(R u15 Z519 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z2137 34),Z3635,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1190,(R (R u109 Z2327 109) u125 125),(R (R Z3936 u56 56) u120 120),Z1190⟩⟩,⟨⟨(R u15 Z308 15),Z1515,Z2932,(R u15 Z308 15)⟩,⟨Z565,(R u34 Z1917 34),Z3395,Z565⟩,⟨Z935,Z2200,Z3745,Z935⟩,⟨(R (R Z1283 u81 81) u90 90),(R u109 Z2364 109),Z4023,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R Z2485 u128 128),Z4063⟩,⟨Z403,(R (R Z1654 u95 95) u128 128),(R (R Z3017 u90 90) u114 114),Z403⟩,⟨(R u109 Z651 109),(R u39 Z2013 39),Z3498,(R u109 Z651 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2253,Z3858,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z174,Z1430,(R u84 Z2693 84),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u65 Z447 65),Z1792,(R u61 Z3183 61),(R u65 Z447 65)⟩,⟨Z705,(R u109 Z2097 109),Z3582,Z705⟩,⟨Z1129,Z2275,Z3912,Z1129⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),(R u65 Z232 65)⟩,⟨(R u15 Z531 15),(R u98 Z1839 98),Z3317,(R u15 Z531 15)⟩,⟨Z818,(R u98 Z2154 98),Z3670,Z818⟩,⟨Z1216,Z2342,Z3943,Z1216⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1536,(R (R Z2959 u123 123) u125 125),(R u39 (R u15 Z315 15) 39)⟩,⟨Z595,(R u98 Z1936 98),Z3439,Z595⟩,⟨(R u84 Z949 84),(R Z2219 u123 123),Z3760,(R u84 Z949 84)⟩,⟨(R u18 Z1299 18),Z2369,Z4032,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1400,(R u117 Z2525 117),Z4073⟩,⟨(R u1 Z411 1),(R u34 Z1723 34),(R (R Z3093 u59 59) u64 64),(R u1 Z411 1)⟩,⟨(R u109 Z663 109),Z2052,Z3536,(R u109 Z663 109)⟩,⟨Z1023,Z2257,Z3866,Z1023⟩⟩,⟨⟨Z194,(R u84 Z1440 84),(R u117 Z2730 117),(R (R Z4154 u56 56) u120 120)⟩,⟨Z471,(R (R Z1798 u97 97) u103 103),(R Z3203 u64 64),Z471⟩,⟨Z719,(R u109 Z2109 109),Z3615,Z719⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2309 109),Z3917,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),(R u127 (R u117 Z2843 117) 127),(R u65 Z239 65)⟩,⟨Z547,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3325,Z547⟩,⟨Z822,(R u98 Z2161 98),Z3688,Z822⟩,⟨Z1248,(R Z2354 u45 45),Z3950,Z1248⟩⟩,⟨⟨Z329,(R (R Z1551 u86 86) u90 90),Z2965,Z329⟩,⟨Z606,(R u98 Z1943 98),Z3460,Z606⟩,⟨(R u84 Z953 84),Z2224,Z3765,(R u84 Z953 84)⟩,⟨Z1341,Z2381,Z4041,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4049⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2992,(R (R Z352 u79 79) u103 103)⟩,⟨Z618,(R u39 Z1959 39),Z3467,Z618⟩,⟨(R u84 (R u82 Z997 82) 84),Z2236,Z3816,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R Z2642 u123 123),Z4115⟩,⟨(R u1 Z424 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3119 u123 123) u128 128),(R u1 Z424 1)⟩,⟨Z681,(R (R Z2062 u103 103) u120 120),Z3559,Z681⟩,⟨(R u117 Z1069 117),Z2265,Z3895,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z211 1),(R u61 Z1465 61),(R u117 Z2739 117),(R (R Z4163 u56 56) u120 120)⟩,⟨Z512,(R u34 Z1814 34),(R (R Z3224 u125 125) u128 128),Z512⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z2128 34),Z3620,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1181 u95 95),(R (R u109 Z2323 109) u125 125),Z3929,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1512,(R u61 Z2919 61),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z560 u79 79),Z1905,Z3337,(R Z560 u79 79)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z2195 u47 47) u59 59),Z3722,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1277,(R u109 Z2361 109),Z3959,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1389 u95 95) u123 123),Z2474,Z4059⟩,⟨Z400,Z1646,(R (R Z3013 u90 90) u114 114),Z400⟩,⟨(R u15 Z630 15),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3493,(R u15 Z630 15)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2247,Z3848,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z139,Z1427,Z2647,Z4122⟩,⟨(R u65 Z441 65),Z1780,(R u63 (R u61 Z3128 61) 63),(R u65 Z441 65)⟩,⟨Z700,(R u109 Z2091 109),Z3575,Z700⟩,⟨(R u18 Z1087 18),Z2269,Z3903,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R (R u117 Z2748 117) u125 125),Z4167⟩,⟨Z522,(R u98 Z1836 98),(R Z3228 u125 125),Z522⟩,⟨Z814,(R u98 Z2145 98),Z3639,Z814⟩,⟨Z1196,(R (R u109 Z2328 109) u125 125),Z3937,Z1196⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1516,Z2947,(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z588 u16 16),(R u34 Z1918 34),Z3397,(R Z588 u16 16)⟩,⟨(R (R Z938 u17 17) u20 20),Z2203,Z3747,(R (R Z938 u17 17) u20 20)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u109 Z2365 109),Z4025,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,(R Z2486 u128 128),Z4064⟩,⟨Z404,(R (R Z1655 u95 95) u128 128),Z3071,Z404⟩,⟨Z652,(R u39 Z2016 39),Z3505,Z652⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2254,Z3860,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1437 84),(R (R Z2694 u114 114) u120 120),Z4138⟩,⟨(R u65 Z449 65),(R (R Z1793 u97 97) u103 103),(R u61 Z3184 61),(R u65 Z449 65)⟩,⟨Z713,(R u109 Z2102 109),Z3585,Z713⟩,⟨(R Z1150 u31 31),(R u109 Z2303 109),(R (R Z3914 u56 56) u120 120),(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u65 Z233 65)⟩,⟨Z541,(R u98 Z1840 98),Z3321,Z541⟩,⟨Z819,(R u98 Z2157 98),Z3680,Z819⟩,⟨(R u84 Z1225 84),Z2343,Z3944,(R u84 Z1225 84)⟩⟩,⟨⟨(R u15 Z317 15),Z1542,(R (R Z2960 u123 123) u125 125),(R u15 Z317 15)⟩,⟨Z596,(R u98 Z1937 98),Z3445,Z596⟩,⟨(R u84 Z950 84),(R Z2221 u123 123),Z3762,(R u84 Z950 84)⟩,⟨(R u18 Z1303 18),Z2370,Z4034,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1401,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u1 Z414 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3094 u59 59) u64 64),(R u1 Z414 1)⟩,⟨(R u109 Z664 109),Z2055,Z3539,(R u109 Z664 109)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2258,Z3868,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u1 Z195 1),Z1447,(R u117 Z2732 117),Z4155⟩,⟨Z486,Z1799,Z3220,Z486⟩,⟨Z720,(R Z2114 u97 97),Z3616,Z720⟩,⟨(R Z1176 u95 95),(R u109 Z2311 109),Z3918,(R Z1176 u95 95)⟩⟩,⟨⟨Z244,Z1500,(R u127 (R u117 Z2847 117) 127),Z244⟩,⟨Z548,(R u117 (R u109 Z1886 109) 117),Z3327,Z548⟩,⟨Z823,Z2170,Z3706,Z823⟩,⟨Z1251,(R u109 Z2356 109),Z3952,Z1251⟩⟩,⟨⟨Z332,(R (R Z1552 u86 86) u90 90),Z2966,Z332⟩,⟨Z612,(R u98 Z1944 98),Z3462,Z612⟩,⟨Z960,Z2228,Z3774,Z960⟩,⟨Z1349,(R u127 (R u109 Z2411 109) 127),Z4044,Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
