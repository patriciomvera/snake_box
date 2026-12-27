import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906218155) (lf 14027399313) (lf 3457297)) (node (lf 122887) (lf 16443154611) (lf 66526426865689) (lf 3293515)) (node (lf 31337759301641) (lf 32439015923739) (lf 139103053652125) (lf 3441023)) (node (lf 12953264273) (lf 47833655336967) (lf 136905641320661) (lf 136353804124246))) (node (node (lf 11208351879) (lf 1450033) (lf 133605361377491) (lf 3195173)) (node (lf 5570207763) (lf 100617327796375) (lf 136904298930377) (lf 3473755)) (node (lf 6107144219) (lf 68723839311931) (lf 123709823844560) (lf 136349106503696)) (node (lf 335911) (lf 15638012103) (lf 136905641238745) (lf 138555109113976))) (node (node (lf 1138699) (lf 63225878454323) (lf 14564368595) (lf 3424567)) (node (lf 15944596496403) (lf 66524816023605) (lf 121510733373595) (lf 3342697)) (node (lf 837755303000948874) (lf 106115557187741) (lf 199018853187658) (lf 119857237147676)) (node (lf 11879653543) (lf 5436448843) (lf 14020088509751603462204) (lf 11879653543))) (node (node (lf 13624369291) (lf 133603213598867) (lf 119311441748167) (lf 3440961)) (node (lf 5838921751) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3277173)) (node (lf 12684861581) (lf 1441187618913452080) (lf 1666395641519685682) (lf 119859250413626)) (node (lf 352267) (lf 15906480269) (lf 14167680481138641207360) (lf 352267)))) (node (node (node (lf 9799024774) (lf 12684992653) (lf 47834460741651) (lf 3490073)) (node (lf 44531361882121) (lf 16443220149) (lf 123709622509781) (lf 3293521)) (node (lf 10330573028832560988168) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3277185)) (node (lf 105563586494608) (lf 118210990497927) (lf 139104933028053) (lf 133055537627226))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 981902380739747986) (lf 3326245)) (node (lf 3422773267) (lf 101167352037526) (lf 9150593986187843240136) (lf 3318163)) (node (lf 6107127827) (lf 68723570860077) (lf 196819561267238) (lf 102264782405656)) (node (lf 319495) (lf 15638143177) (lf 136905574121656) (lf 319495))) (node (node (lf 5033287691) (lf 63225610002451) (lf 14832836821) (lf 3309881)) (node (lf 954862087250813074) (lf 66524816023577) (lf 120960977551514) (lf 3539307)) (node (lf 981886983751221386) (lf 139100906021037) (lf 1941613) (lf 136349911810076)) (node (lf 12416589993) (lf 7315529805) (lf 139104597409980) (lf 12416589993))) (node (node (lf 24740957921293) (lf 1089973376486105234) (lf 118761685926086) (lf 3547567)) (node (lf 100615582834823) (lf 136902151184553) (lf 123709890977949) (lf 3375481)) (node (lf 1812127759) (lf 12953559225) (lf 16376553650) (lf 136351925076026)) (node (lf 11544125578) (lf 1712271) (lf 3227907) (lf 11544125578)))) (node (node (node (lf 2617368583) (lf 3288686631) (lf 50033618214931) (lf 3490077)) (node (lf 11879456911) (lf 31339772796951) (lf 136904298930391) (lf 3408215)) (node (lf 12416393367) (lf 103366643826858) (lf 778331) (lf 100065222246416)) (node (lf 123158188458128) (lf 5436416071) (lf 1135041812513849524) (lf 133055940280416))) (node (node (lf 40133852274697) (lf 106114751733905) (lf 5973385299) (lf 3457327)) (node (lf 10403094675) (lf 31339772813337) (lf 51133398278171) (lf 3490145)) (node (lf 85232590957988797898440714) (lf 68723839311917) (lf 8121032745) (lf 123155503644696)) (node (lf 1384489) (lf 6107521035) (lf 1121530463204868280) (lf 1384489))) (node (node (lf 80396297311661228071944203) (lf 11289920815357093109778) (lf 14832803989) (lf 3473723)) (node (lf 1677910023) (lf 101717107974297) (lf 53332555817037) (lf 3285391)) (node (lf 10478164980977407000588) (lf 106115557073053) (lf 139104127393965) (lf 117659958689846)) (node (lf 15637881001) (lf 14832738507) (lf 1056863) (lf 15637881001))) (node (node (lf 112711552868493) (lf 7852171315) (lf 1777753) (lf 3260741)) (node (lf 118209782145159) (lf 9150449853405433594008) (lf 121510733389981) (lf 3187075)) (node (lf 157236471185422) (lf 696393) (lf 68727597867123) (lf 123158187999296)) (node (lf 4094009387) (lf 1712209) (lf 3326211) (lf 4094009387)))) (node (node (node (lf 10134560903) (lf 166029477363750) (lf 120410953392339) (lf 3473695)) (node (lf 1204243) (lf 1396146674501730326) (lf 136903762043033) (lf 3539287)) (node (lf 1269787) (lf 1548349) (lf 12987084341976450695248) (lf 119856431841296)) (node (lf 1482925) (lf 7047094345) (lf 13872528070710125199448) (lf 2031736))) (node (node (lf 110511187370119) (lf 105564995911824) (lf 7852466261) (lf 3277107)) (node (lf 14161207443) (lf 66524816023607) (lf 12765570287955624935450) (lf 3457383)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 15638003880) (lf 100066027552796)) (node (lf 3825606697) (lf 120410282221707) (lf 14020102025498824900700) (lf 3825606697))) (node (node (lf 13624254603) (lf 133603213615283) (lf 12617996333166656897094) (lf 3277117)) (node (lf 3691175955) (lf 136902151184567) (lf 68725987057749) (lf 3424627)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 64329148555347) (lf 136351656640566)) (node (lf 368683) (lf 15906513101) (lf 8658067521) (lf 368683))) (node (node (lf 1140973579) (lf 7852236853) (lf 66526963769431) (lf 3211591)) (node (lf 963870386017198214) (lf 1531963) (lf 139103322218701) (lf 3416479)) (node (lf 15100780697) (lf 1745101) (lf 13724918087124272185396) (lf 138551351017536)) (node (lf 7315365933) (lf 1513254010118275088) (lf 3514795) (lf 7315365933))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 15101206673) (lf 3277079)) (node (lf 9731956875) (lf 12685090997) (lf 66526963769417) (lf 3178833)) (node (lf 10330428896601853558792) (lf 11584825526706189451290) (lf 9298167940976811344076) (lf 3473791)) (node (lf 15100747921) (lf 1468220762355195910) (lf 136905641320629) (lf 138552827412566))) (node (node (lf 11208417415) (lf 4362477613) (lf 120410953375891) (lf 3227941)) (node (lf 1812127763) (lf 101167352135846) (lf 123709622395033) (lf 3490139)) (node (lf 50029725442067) (lf 33539064504349) (lf 942179) (lf 138548129792016)) (node (lf 3691323431) (lf 13490512009) (lf 136905641238713) (lf 3691323431))) (node (node (lf 1006739467) (lf 63225475784723) (lf 14832804051) (lf 3473719)) (node (lf 29139004497941) (lf 66524279119897) (lf 120410684874907) (lf 3391851)) (node (lf 981870491076804746) (lf 139101174472891) (lf 199018853187626) (lf 123155772080156)) (node (lf 12416524455) (lf 6241755211) (lf 139104664527069) (lf 12416524455))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 119311441748119) (lf 3473729)) (node (lf 84023517546404981246148614) (lf 136902151184565) (lf 123709890978005) (lf 3309941)) (node (lf 14832607389) (lf 1441222253865304120) (lf 1666395090623021106) (lf 123157785346106)) (node (lf 3959775243) (lf 14027415751) (lf 3162371) (lf 3959775243)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 63228026200147) (lf 3522841)) (node (lf 44533509398537) (lf 9002857885867424759956) (lf 136903762043093) (lf 3162451)) (node (lf 10330573028832560971784) (lf 1414162721943142426) (lf 6510338139) (lf 3309953)) (node (lf 123155772539024) (lf 14430036103) (lf 139104933028021) (lf 136354072559706))) (node (node (lf 1122313) (lf 4362477585) (lf 1089988771796639890) (lf 3359023)) (node (lf 5570256915) (lf 100617260679318) (lf 8265118743802991411352) (lf 3375457)) (node (lf 3959644171) (lf 68723570860061) (lf 196819158614054) (lf 105563317338136)) (node (lf 3691307015) (lf 15638012041) (lf 136905573990584) (lf 3691307015))) (node (node (lf 2885902347) (lf 63225878437907) (lf 16443449557) (lf 3359035)) (node (lf 954862087519248530) (lf 66524279021593) (lf 120410617757850) (lf 3178861)) (node (lf 1286173) (lf 139100906021021) (lf 8389501005) (lf 138548935098396)) (node (lf 11879653513) (lf 5436448781) (lf 139104597278908) (lf 11879653513))) (node (node (lf 86321394720907) (lf 1482805) (lf 118761685926038) (lf 3178821)) (node (lf 118207768879239) (lf 136902151184537) (lf 139103053766869) (lf 3424633)) (node (lf 157231907782670) (lf 12953559217) (lf 134156727763122) (lf 138550948364346)) (node (lf 12483649674) (lf 1663175) (lf 3260675) (lf 12483649674)))) (node (node (node (lf 4764852231) (lf 3288686607) (lf 63227757748243) (lf 3359007)) (node (lf 11879456909) (lf 30239992635415) (lf 123709622509721) (lf 3424599)) (node (lf 14563877015) (lf 103366643826842) (lf 778327) (lf 102264245534736)) (node (lf 160532187676712) (lf 5973286983) (lf 1135043461982617780) (lf 136354475212896))) (node (node (lf 84122371432583) (lf 105564995944616) (lf 6241820755) (lf 3506479)) (node (lf 12013707411) (lf 66524279136309) (lf 51133398212635) (lf 3514795)) (node (lf 102814874558611) (lf 68723839311901) (lf 1621361843598065704) (lf 1245208)) (node (lf 3288670247) (lf 1486237360156401674) (lf 2072701) (lf 3288670247))) (node (node (lf 9597722763) (lf 102816619602099) (lf 16443416725) (lf 3506491)) (node (lf 3691192343) (lf 136901614297269) (lf 68725987057755) (lf 3482023)) (node (lf 10478164998020038606868) (lf 139101174472877) (lf 16913375436) (lf 119858981978166)) (node (lf 15637749897) (lf 15906480331) (lf 25636634718) (lf 15637749897))) (node (node (lf 918820095555379338) (lf 4094107701) (lf 53332287348821) (lf 3293509)) (node (lf 819738705199775878) (lf 9150418326558640242840) (lf 139103053766813) (lf 3219847)) (node (lf 1288081172219478030) (lf 178126521466952) (lf 66528306159669) (lf 1572928)) (node (lf 7315234859) (lf 53331750395921) (lf 3350935) (lf 7315234859)))) (node (node (node (lf 11208302727) (lf 166029477363726) (lf 133605092925651) (lf 3490079)) (node (lf 1543675923) (lf 1396146124410372118) (lf 136904298930389) (lf 3359067)) (node (lf 1946378259) (lf 35738222026805) (lf 12987084341976450662480) (lf 123154966773776)) (node (lf 12081004712) (lf 5436416009) (lf 13872528070710125199416) (lf 2064508))) (node (node (lf 110511187435657) (lf 1466419) (lf 7852499029) (lf 3309875)) (node (lf 12013756563) (lf 66524279136297) (lf 12765570287405265141786) (lf 3178857)) (node (lf 120409073885339) (lf 95509714830349899516968988) (lf 7315677259) (lf 102265050841116)) (node (lf 3288670217) (lf 14698504331) (lf 14020102025498824900668) (lf 3288670217))) (node (node (lf 10403045515) (lf 102816619585683) (lf 12617996333166656897046) (lf 3309885)) (node (lf 5838659603) (lf 101717107875993) (lf 68725987057741) (lf 3473779)) (node (lf 14832345243) (lf 9298023808193998979228) (lf 63228563054643) (lf 138550679928886)) (node (lf 3959791659) (lf 14027432077) (lf 8658034785) (lf 3959791659))) (node (node (lf 1140973575) (lf 12416622771) (lf 53332287348761) (lf 3162443)) (node (lf 963870385950048390) (lf 33539064487979) (lf 123709890863261) (lf 3359103)) (node (lf 12953297041) (lf 14228750536) (lf 13724936101522781667380) (lf 119861129461846)) (node (lf 11879686315) (lf 15101206733) (lf 3547567) (lf 11879686315))))) (node (node (node (node (lf 1204359) (lf 11879686285) (lf 1728595) (lf 3375385)) (node (lf 9731956871) (lf 16443187381) (lf 53332287234073) (lf 3211601)) (node (lf 10330573011789929414664) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3506559)) (node (lf 15101075609) (lf 14430052551) (lf 139104664576213) (lf 123159932829786))) (node (node (lf 13355901063) (lf 3288702993) (lf 133605092909203) (lf 3260709)) (node (lf 3422740499) (lf 101167352135830) (lf 136904298930329) (lf 3539291)) (node (lf 50031738724379) (lf 68723570860085) (lf 196819561496646) (lf 85772107743256)) (node (lf 3691307015) (lf 14564335817) (lf 136905641107641) (lf 3691307015))) (node (node (lf 1812062219) (lf 32439284424723) (lf 16443416787) (lf 3506487)) (node (lf 46731190542357) (lf 35737953443865) (lf 120960977617098) (lf 3441003)) (node (lf 981886983818403986) (lf 139100906021045) (lf 199018852991018) (lf 1277980)) (node (lf 11342766217) (lf 7315497035) (lf 139104664395965) (lf 11342766217))) (node (node (lf 7453250302387237781643) (lf 1089973376620331187) (lf 119311441649815) (lf 3506497)) (node (lf 100615582834835) (lf 136901614280857) (lf 123709890977997) (lf 3342709)) (node (lf 121508719730837) (lf 1441222253865304112) (lf 134706483585203) (lf 1523770)) (node (lf 102815948431499) (lf 1712331) (lf 3187075) (lf 102815948431499)))) (node (node (node (lf 1006706695) (lf 15906218125) (lf 63227623530515) (lf 3244315)) (node (lf 10035244958226898321416) (lf 1499191) (lf 119311441764505) (lf 3227987)) (node (lf 10268893333) (lf 103916399648939) (lf 794719) (lf 83572547584016)) (node (lf 123158188490904) (lf 117661167575174) (lf 136905641074869) (lf 138553095848026))) (node (node (lf 13745036271623) (lf 35737416572945) (lf 1089990970819895442) (lf 3408175)) (node (lf 5570453523) (lf 1515577) (lf 9150593986187708924056) (lf 3408225)) (node (lf 6107127819) (lf 35738221977629) (lf 1908841) (lf 117657945423896)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 1121530463204868280) (lf 100616656707719))) (node (node (lf 5033385995) (lf 11289668611578937106450) (lf 14564368533) (lf 3391803)) (node (lf 1237015) (lf 94300641436780481642561560) (lf 1810525) (lf 3244397)) (node (lf 51131384569877) (lf 106115557138589) (lf 8389500973) (lf 102266795671606)) (node (lf 15637815465) (lf 7315628109) (lf 139104060407996) (lf 15637815465))) (node (node (lf 95117487743115) (lf 3825639475) (lf 118761685827734) (lf 3195205)) (node (lf 118209782161559) (lf 136901614182553) (lf 121510733455517) (lf 3449251)) (node (lf 157236471218198) (lf 12953526449) (lf 16309174450) (lf 117660629778496)) (node (lf 1417261) (lf 1630351) (lf 3285391) (lf 1417261)))) (node (node (node (lf 2617434119) (lf 3288653839) (lf 63228026183699) (lf 3408159)) (node (lf 14027202705) (lf 1396146674501828646) (lf 136903762043081) (lf 3473751)) (node (lf 14563877013) (lf 103366643761306) (lf 1843297) (lf 105562780467216)) (node (lf 1417385) (lf 7047028807) (lf 2039929) (lf 138553498501216))) (node (node (lf 92918464454791) (lf 97318323159184) (lf 7852433491) (lf 3522863)) (node (lf 10403111059) (lf 35737953558569) (lf 12765570287955625001034) (lf 3539297)) (node (lf 120407060603027) (lf 68723570810909) (lf 136904835670185) (lf 136349643374616)) (node (lf 3825541159) (lf 14698520779) (lf 70926889558077) (lf 3825541159))) (node (node (lf 10403029131) (lf 133602945179827) (lf 1761367) (lf 3522875)) (node (lf 5838675991) (lf 106115288719529) (lf 53332555816989) (lf 3359091)) (node (lf 10478164998020038606860) (lf 139101174472861) (lf 15906472108) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 8658067577) (lf 8560118009301034123400))) (node (node (lf 918828892453707914) (lf 7852204085) (lf 48934106603545) (lf 3342661)) (node (lf 963853893275631750) (lf 9150449853405433495704) (lf 139103322218709) (lf 3375485)) (node (lf 10537345169) (lf 1679561) (lf 68727329415221) (lf 133053792796736)) (node (lf 4094042157) (lf 53331750363153) (lf 3449251) (lf 4094042157)))) (node (node (node (lf 13355786375) (lf 166029477330958) (lf 118211795902611) (lf 3522847)) (node (lf 1812111379) (lf 101717107957911) (lf 123709622493337) (lf 3391835)) (node (lf 1946378251) (lf 35738222026797) (lf 15101305049) (lf 1179664)) (node (lf 1368103) (lf 7047159881) (lf 13872528070710125068344) (lf 136355683172466))) (node (node (lf 756688309946753158) (lf 32439284441139) (lf 7852433429) (lf 3326259)) (node (lf 14161240211) (lf 66524279136281) (lf 121510733439179) (lf 3211625)) (node (lf 120409073868947) (lf 106115557187765) (lf 7315677227) (lf 105563585773596)) (node (lf 7046832169) (lf 119860459298954) (lf 14020102025498824769596) (lf 7046832169))) (node (node (lf 11476787339) (lf 133603213631667) (lf 12617996333166656798742) (lf 3350935)) (node (lf 3691175943) (lf 136901614297257) (lf 68725987057693) (lf 3506547)) (node (lf 121506572230805) (lf 1581121) (lf 1666395641519816786) (lf 105565599039546)) (node (lf 3959775243) (lf 15906611405) (lf 8658034753) (lf 3959775243))) (node (node (lf 139279) (lf 12685058227) (lf 66526426882073) (lf 3195211)) (node (lf 1253401) (lf 33539064487963) (lf 139103322218653) (lf 3383707)) (node (lf 15100780689) (lf 1630279) (lf 13724936103172250435636) (lf 123159664394326)) (node (lf 12684992683) (lf 14027432081) (lf 3383707) (lf 12684992683))))) (node (node (node (node (lf 1204363) (lf 15906250925) (lf 63227757764691) (lf 3424537)) (node (lf 79174434898054) (lf 12685058197) (lf 66526963769369) (lf 3244369)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3539327)) (node (lf 15101075601) (lf 13490512007) (lf 139104664576181) (lf 1785946))) (node (node (lf 13356032135) (lf 4362477609) (lf 133605361344659) (lf 3309861)) (node (lf 5570224147) (lf 828762948696850582) (lf 136903761928345) (lf 3244381)) (node (lf 3959644179) (lf 33539064438813) (lf 196819561496614) (lf 100065759117336)) (node (lf 450599) (lf 15638077641) (lf 136905574121688) (lf 450599))) (node (node (lf 2885804043) (lf 63225878470707) (lf 14295916693) (lf 3522871)) (node (lf 954848893111279762) (lf 66524816023593) (lf 120960977617050) (lf 3457387)) (node (lf 981886983818403978) (lf 103916399599773) (lf 199018181902378) (lf 133051376877596)) (node (lf 15637749927) (lf 6241787981) (lf 139104597410012) (lf 15637749927))) (node (node (lf 15944059559947) (lf 1089971177462849682) (lf 118211661586583) (lf 3522881)) (node (lf 118207768879251) (lf 106115288604825) (lf 139103322218715) (lf 3252619)) (node (lf 8117414155484147122316) (lf 1441222253865271344) (lf 16376553682) (lf 133053390143546)) (node (lf 12483657899) (lf 1712327) (lf 3195139) (lf 12483657899)))) (node (node (node (lf 1543626759) (lf 8707709976289488486540) (lf 63228026216531) (lf 3391773)) (node (lf 10035389090457605750792) (lf 31339772796967) (lf 123709622509769) (lf 3539285)) (node (lf 10268893321) (lf 103916399648923) (lf 6376087639) (lf 85771570872336)) (node (lf 123158188490896) (lf 1646665) (lf 1117027414004367540) (lf 1835104))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 1089990970954113170) (lf 3440943)) (node (lf 10134659219) (lf 35737953558581) (lf 1794139) (lf 3440993)) (node (lf 6107389979) (lf 68723839311925) (lf 8121032777) (lf 119856968712216)) (node (lf 11275657350) (lf 1663051) (lf 136904768684216) (lf 11275657350))) (node (node (lf 5033517067) (lf 11289920813158069854226) (lf 16443482325) (lf 3440955)) (node (lf 1677910035) (lf 106115288719541) (lf 53332555817045) (lf 3342701)) (node (lf 10478020865789331144716) (lf 139101174472885) (lf 1639378441399271468) (lf 105565330604086)) (node (lf 12416524425) (lf 14027432139) (lf 1139544861982818492) (lf 12416524425))) (node (node (lf 112709673787531) (lf 4094074931) (lf 118211594469526) (lf 3227973)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 139103053766861) (lf 3539321)) (node (lf 157236471218190) (lf 106115490054320) (lf 2007157) (lf 119859653066816)) (node (lf 3288703019) (lf 114362766901390) (lf 3293443) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 2886000655) (lf 12470512451469814947858) (lf 3440927)) (node (lf 7674638247921714299016) (lf 1396146674501828630) (lf 119311441666201) (lf 3490135)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 12987084341976450695256) (lf 117657408552976)) (node (lf 1482921) (lf 5973352521) (lf 66528305946681) (lf 1982578))) (node (node (lf 110510650499207) (lf 105564995944592) (lf 5704933397) (lf 3162419)) (node (lf 12013723795) (lf 35737953558553) (lf 12765570287955625000986) (lf 3424615)) (node (lf 102814874558603) (lf 68723570745373) (lf 16644907176) (lf 138548666662936)) (node (lf 7046766631) (lf 13758980235) (lf 68727329366077) (lf 7046766631))) (node (node (lf 11476770955) (lf 102816485367955) (lf 48934106587159) (lf 3244349)) (node (lf 47832447000599) (lf 106115288719513) (lf 68725718605853) (lf 3391859)) (node (lf 10537361557) (lf 7084401006900703232156) (lf 1990771) (lf 1490998)) (node (lf 1400875) (lf 14832771277) (lf 8658067553) (lf 1400875))) (node (node (lf 1171471) (lf 4094074901) (lf 53332287348809) (lf 3162439)) (node (lf 963870386017198226) (lf 9150449853405299277976) (lf 123709890928797) (lf 3391869)) (node (lf 12953297049) (lf 1745097) (lf 68727597867061) (lf 136352327729216)) (node (lf 7315267629) (lf 1513262256791060552) (lf 3482023) (lf 7315267629)))) (node (node (node (lf 10134610055) (lf 166029074677774) (lf 133605361361107) (lf 3178789)) (node (lf 3422724115) (lf 101717107859607) (lf 136903762026649) (lf 3440987)) (node (lf 3959660571) (lf 35738222026781) (lf 15101305041) (lf 133050571571216)) (node (lf 3691323431) (lf 14564270279) (lf 13872528070709319761976) (lf 138554706460786))) (node (node (lf 900812294652502150) (lf 63225610018867) (lf 102762974726248130400632852) (lf 3408183)) (node (lf 14161436819) (lf 35737953542169) (lf 121510733439131) (lf 3309929)) (node (lf 120409073868939) (lf 106115557187757) (lf 6644391979) (lf 117658213859356)) (node (lf 7046897705) (lf 1679437) (lf 14020102025498287898684) (lf 7046897705))) (node (node (lf 11476885643) (lf 133602945163411) (lf 12617996332616565440534) (lf 3375425)) (node (lf 5838659591) (lf 136901614297241) (lf 68725718556701) (lf 3539315)) (node (lf 14832345237) (lf 35738222010417) (lf 1666395641519816754) (lf 117660227125306)) (node (lf 483371) (lf 14832738445) (lf 8657838145) (lf 483371))) (node (node (lf 122891) (lf 12148170901) (lf 53332287332377) (lf 3244363)) (node (lf 31337759301653) (lf 33539064422427) (lf 139103053717661) (lf 3408255)) (node (lf 15101075613) (lf 5839069255) (lf 139104933028083) (lf 1753174)) (node (lf 11611234445) (lf 15101206729) (lf 3391755) (lf 11611234445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdea3d1c42108d1 0x1bf430947a5874a 0x5b43d3c65f0c27 0x18be376862e8f53) (w 0x1cca3d5c6fd0cbd 0x1eb63cc878f090e 0x142c3d7c12f02d9 0x21a3d8c78b0ed2)) (q (w 0x2d418947b380ba 0x199e2fd86668f6b 0x186c1b385f90cc9 0x1ee637686ea8f6f) (w 0x4bc3b146618cc2 0x1ef61d284ac8f77 0x1aba24bc49706f5 0x146a357c6eb0dda))) (q (q (w 0x184c35546eb8a1a 0x1c1638285d28f7f 0x5c43e0c61b0bf2 0x17f437d85d28f87) (w 0x1baa3e3c6e90f8b 0x1bf437d47c98f7e 0x146c37dc5d30d56 0x192e37e864a8a37)) (q (w 0x64c33986a90c4d 0x1f1c2ce47cb86e6 0x1ae62fb86b88f9b 0x70c15247cf8a56) (w 0x1f263e4816c8fa3 0xdea315c7ab0c55 0xa923d5c3fd0802 0x18723e9c0e504be)))) (q (q (q (w 0x69c10c461d8bf6 0x1f5e12e83108fab 0x1f663c384d50e89 0x1f6e31886d30c31) (w 0xa923eec31f0e89 0x3ac23647df819a 0x1f8e097816e8fc3 0x20c0298239041d)) (q (w 0x223f2c19b00ba 0x1bc431b47e784c2 0x18de0c9824f0c3e 0x164a3f4c2b90529) (w 0x6c01f47eb850a 0x1fbe3ed816e8fdb 0x98a3f8c0d302e1 0x8042e447f384f6))) (q (q (w 0x139c3bc47f583fa 0x8723fbc76f0ee2 0x18643fcc5f70c62 0x15fc2b547fb82e2) (w 0xd943d381708ffb 0x1de41a0876a8fff 0xb86170819a9003 0x20041aa834b0eb9)) (q (w 0x17f62fe86f49003 0x1994358c6b30d61 0x17d62fa86409007 0x1a6a402c7bf0a31) (w 0x201e355869b8dfa 0x1854404c6f90c99 0x1a6e34d86f49017 0x203627283ff06f5))))) (q (q (q (q (w 0xdea380c7010ba5 0xb82407c4f909ea 0xed426442e185ce 0x123424b42e789de) (w 0x125e4018364891b 0x198a408c5f70c61 0x1c0a246638ff2 0xfec1bd4145828e)) (q (w 0x1986330859c828f 0x186c14c85f90c89 0x1a4e37686928ff3 0x205622e88138c2e) (w 0x197a40bc5f50c2d 0x206e1b288198f8a 0x174c31886d30e05 0x18d240fc21d103b))) (q (q (w 0x13bc1bd46358bf6 0x1d4423c87589043 0x1be437b48238eaa 0x17e62fc861a904b) (w 0x66a30dc4990b55 0x7342d44827838e 0x9442f686389053 0x19ac1b945ed8c4a)) (q (w 0x64c2f986289057 0x18a61dd84c88be7 0xc42416c57f0b55 0x20be19f836f03f6) (w 0x16ac2d78583104d 0x20c61a18312904f 0x11aa419c6fb0a31 0x202431f48358846)))) (q (q (q (w 0x15a241bc29b060e 0x8ec18948398afe 0x198e33183649077 0x5aa41ec6f90d39) (w 0x15fc2d3416b902e 0x18be3178640907f 0xa1c22881650195 0x17dc30c817082cb)) (q (w 0x20540b842878c62 0x144c288877a8bef 0x19061dd84c48c63 0x2106190831f0e95) (w 0x32a3dbc7b702e1 0x576058845102ba 0x1e12421c27f0195 0x1e62422c7430242))) (q (q (w 0xc42423c78f0bb6 0xa92424c33d04a6 0x1e12425c0e504b6 0x21363a1879509ae) (w 0x213e19581df0611 0xbc617a819705e1 0xbd60ca819905e5 0x193c428c6ed0db1)) (q (w 0x4ec0c548538abe 0x1bf637e86d490ab 0x215e1d6841906f5 0x216636b86f90c7d) (w 0x1b5242dc23b0621 0xc4a2fec5bd0bfa 0xd8a36ac27b0506 0x18bc10f485d8cbe)))))) (q (q (q (q (q (w 0xc5c0fe81e890bf 0x1bc42f148618626 0x64c000861f10c7 0x219e0ec81e110cb) (w 0x1ba236bc6f90dad 0x77c10f46fd8dfa 0x86c315836490d3 0x1744115832110d7)) (q (w 0x17942f1800090db 0x179622185088bc7 0x21be15b82b90e69 0x87a438c1df0ed1) (w 0x17ec32a4873834e 0x19562b885bc8bf7 0x172a43ac1a70a55 0x208243bc56f0632))) (q (q (w 0x112c2c7482189d6 0x34c0b5829690f3 0xa042e5416b857a 0x21f603e871a90f7) (w 0x1b1a43fc13d098d 0x1be436148818da6 0x10aa441c63f0d87 0x148c2a34885888a)) (q (w 0x1b6437686c4910f 0x1b662ae85410d8b 0x1a2a444c5fb0609 0x222e335868b8de2) (w 0x203233dc6f10cf5 0xd0c2e5480d89c6 0x223e115871c911b 0xdea448c23b0549)))) (q (q (q (w 0x11bc23583850912 0x123c1c2846c9127 0x225e21084ca912b 0x6ba35bc6ed0d6d) (w 0xffc0a347d18fa2 0x226627284c8828f 0x226e1f7838506f5 0x1cf244ec4e506f5)) (q (w 0x9c237489f8656 0x11241bd48a18046 0x8401383ee9147 0x229e05a846a914b) (w 0xdea454c3d1098d 0x123c1bd48ab876a 0x11ba244c489115b 0x112426348af8716))) (q (q (w 0x11bc235839f06f6 0x18be31782189163 0x1672459c4a106f5 0x65417b46fd8dfa) (w 0x22de221837a916b 0x169c2d782850b21 0x22ee271889c9173 0x8da45ec47d0b39)) (q (w 0xfba11bc239032a 0xf8c2344239876a 0x22fe0a3852087c7 0xbba460c4630832) (w 0x74429c48c384f6 0x6ba462c5a70b56 0x1f4415548c78386 0x232e1f384689193))))) (q (q (q (q (w 0xdcc00088630cd5 0x304018802d0cd7 0x218e0838109018a 0x233611e824510c9) (w 0x233e2e282890b25 0x171a468c25d0555 0x234e1bd844b0aaa 0xc5246ac25d062d)) (q (w 0x112c2e348d7867e 0x18be317829a91b3 0x145a46dc5350b4d 0x11aa24bc5df092e) (w 0x12343f048dd8842 0x237e22785668fc3 0x172a470c41f098e 0x7442d548e389ce))) (q (q (w 0x1f438841d18b4e 0x17b62f6819291cb 0x239e1eb83df012d 0x5b43dfc7bf0a2d) (w 0x22a645484ca91d3 0x23ae28980d502d9 0x1852476c25d0ad9 0x15c43e648ef8df2)) (q (w 0x23ce37d851691e3 0x12d447ac83d0dfd 0x142c2eb84d30ba6 0xbc165810891ef) (w 0x23ee405830891f3 0x5c247ec11f11d6 0x163a47fc297102e 0xd8a480c2810aca)))) (q (q (q (w 0x158a330c5dd0cc2 0xfa481c5470602 0x1a7200ec01d0746 0x12e43d7869d91de) (w 0x1c0c2e948ef825e 0x128c24e837a8e07 0x128e24d88b2893b 0x12d436386d30d41)) (q (w 0xa2418846a18a8e 0x47c0b646c78502 0x35423d88149167 0x201c28b490591d6) (w 0x9742b44807896e 0x24263e0816c920f 0x5c240bc817052d 0x5b2409c45b1026))) (q (q (w 0x242e0708815902a 0x23ca486c4870a2d 0x7040d7490f899a 0x1bfe37f85d29223) (w 0x245637b89138df2 0x1f0a48bc12f1211 0x1ab428b491980ee 0x23ca37bc6f70df2)) (q (w 0x134c479491b89ba 0x247e48a85b8923b 0x20ca33ac67506e5 0x1acc34b492189a6) (w 0xc2c2fd87068d2f 0x19a432349238ba6 0x174c14b87070c8f 0x249e06b82bd124b))))))) (q (q (q (q (q (q (w 0x11aa494c183010d 0x25a495c469004a 0x941544035806a 0x1244462492d804e) (w 0x24c62488520925f 0xa8c1528023035d 0x24d609789229267 0x148249bc0e102d9)) (q (w 0x167a49cc3dd07b2 0x1aa437147c78f8e 0x24ee1b9857b0ce6 0xdca49ec2d50545) (w 0x38414b466f8cde 0x1936489864c927f 0xa2418949138612 0x250e2bf85c69283))) (q (q (w 0xc2a48ec50b1239 0x11c44794945825e 0x71c29c4947899a 0xdca4a5c5af1293) (w 0xa042c946738ce6 0x14ca4a6c5670ada 0x6de292852b036e 0x1a8a445c88b06e5)) (q (w 0x4fc26546a38d66 0x19363268306929f 0x20ca4a8c4f50b8d 0x23d425b4953899a) (w 0xd0418948f58ba6 0xa9401182a292ab 0x256616c85aa92af 0x210a3f6c1c50fd9)))) (q (q (q (w 0x113c46740b38166 0x1fc628687f09087 0x1f8a3d7c5110f5d 0x143448248cf8a1a) (w 0x1f2628687c8920b 0x2482403c50b100d 0x17bc00049218a1a 0x17c62f880008bdf)) (q (w 0x22f3c5e70001 0x17ac00045e98bd2 0x1462ff80508003 0x64a2f5c61f0325) (w 0x188c0c945ff8c42 0x188631281928c3f 0xdca0c9c6270325 0x19c41b946238cda))) (q (q (w 0x10fe347843e86e7 0x17822e9c7070ba5 0x1c2c2f046258e12 0x183e37c860e8bc3) (w 0x181a028c6f900a1 0x1b4c30046078dda 0x182635986088c03 0x182a308c6b30c21)) (q (w 0x1bc433b460b8cd2 0x19a6379867c8c4f 0x17fa2f3c6f30bcd 0x1bcc31145ff8de6) (w 0x19b6373868c8c47 0x187a2f4c6e70bd1 0x1b9c337461f8dce 0x636880008cdf))))) (q (q (q (q (w 0xdca310c6d10c41 0x1aa434043738da2 0x19de35486888ce3 0x19ca2f7c6a90bdd) (w 0x197431e46738d52 0x17c632e85f08c7b 0x155232ec4451201 0x144c49b467d87b2)) (q (w 0x1a2628888ee8d03 0x2482346c5d71239 0x2fc2b4468f8bae 0x14c43e546a98852) (w 0x17c0f446b38a5e 0x1405c88c88da3 0xc4c02f81428da7 0x1c05e88608dcf))) (q (q (w 0x1bc61be83ee8ddb 0xaa2379c5ef0c75 0x17e447546f9833a 0xee426447078e0a) (w 0x1c2608f83068773 0x484340470b863e 0x237e22188de91df 0x24062b484450ad9)) (q (w 0x24762e5820b0aa9 0xcc42f9492192a2 0x254640c8366926f 0x15aa4adc0b90851) (w 0x484475495d880a 0x25861a185cc92bf 0x131a4b1c1c10545 0x259622d8119080a)))) (q (q (q (w 0x17e434b80d511d6 0x97443049678e0a 0x25ae48a85bc92d3 0x172a40cc81906c5) (w 0x8ec3ef496d888a 0x1afe33986be92df 0x25c623e80d51025 0x157a4b9c5f10d81)) (q (w 0x24742e349758476 0x13224bbc589123b 0x101423549798232 0x25f6190881a92f7) (w 0x25fe09084d7096d 0x163a369c0bf0da5 0x26062e385cd0512 0x1502445c88b082d))) (q (q (w 0x14041bd49838a46 0x17cc36744ff89fe 0x260422488d8930b 0x11a405c842c91b3) (w 0x9d42bd498788da 0x106c2b342758b3e 0x9d42cc49898b0a 0x161e2c3856884eb)) (q (w 0x138633786a709c1 0xf0e1e683c30a81 0xf361b188030a2d 0x1a9e18b834903d1) (w 0x99a401c3430629 0x262e18b831504fa 0x5b24c6c38906f5 0x8ec14b4805900a)))))) (q (q (q (q (q (w 0x264632f8366931f 0x264e26480bd0855 0x1bb22cbc5970b79 0x7ec36846ed817e) (w 0x25ea4cbc313132b 0x10142b04999819a 0x3343e1499b8476 0x267e12e82a2933b)) (q (w 0x21de3e6887706c5 0x13c627884ed06f5 0x9a24d0c2d906dd 0x268e15582a904f6) (w 0x122e24a848b06f5 0x2696253849f06f5 0x1e9622483d70f49 0x13124d3c5910b55))) (q (q (w 0xc841b149939326 0x26ae1aa85cc9353 0x26b62c582d30b51 0x26be2c583450b95) (w 0xc4418a80bb04cd 0x1c04428855c9363 0x26d612d82aa9367 0x24224dbc2890b21)) (q (w 0xb742d749b98232 0xf3c1e889309377 0x14e40cb8590879f 0x26fe213856c937b) (w 0x5b24e0c20b0b95 0xf4c26249c381a6 0x13bc4a149c587ba 0x10844e2848a938f)))) (q (q (q (w 0x272e1eb837a9393 0x15aa4e6c25d0625 0x271a4e7c58304b2 0xd8a4e3c48b1392) (w 0x1aa42b349c9865e 0x274619f836e8d53 0x14e24e9c25d1265 0xf4c2e349d5839a)) (q (w 0x27661da899293af 0x276e1bb85891189 0x15742b182710af9 0x277e4bb837a93bb) (w 0x13224f0c37913b1 0xe144c349e389e2 0x1abc28b49e586ee 0x279e1bb85048d5f))) (q (q (w 0x27a629881a30a4d 0x5c24f5c3430621 0x9b431b49ed81c2 0x19cc371857893df) (w 0x27ce1e888a293e3 0x27c24fac0bb098d 0x11aa4f8c2790872 0x159a4fbc42501de)) (q (w 0x27ee20d89f98b02 0x16e62df89f10b71 0x12a61ba83790951 0x22da4f8c27d04c5) (w 0x18e412648b787a2 0x27f611d8562849b 0x15824ffc4410859 0xde42aa4a018ade))))) (q (q (q (q (w 0x2816207845a9407 0x11a2503c40f08b1 0x204a504c385084a 0x11a2409c0d5081e) (w 0xa8a505c421070a 0x162c2d54a0d8476 0x284622585a8941f 0xa62509c0d311fd)) (q (w 0x2fc2154a158c8e 0x28661fd84a2942f 0x172250dc141098d 0x112c2c84a1d840e) (w 0x12da510c5a9143f 0x2e40044a23824a 0x11b2513c023144b 0xd2c39c4a298716))) (q (q (w 0x28ae26984d50eb6 0x125a516c31f1035 0xf32517c33309ba 0x17c21e6c4870592) (w 0x2722518c1270256 0x89c2f549c98582 0x13dc1bd4a338446 0xd8a27bc52109f6)) (q (w 0x64a27dc31b057e 0xc5a51ac223044e 0xc5251bc31504fa 0x11042b34a398276) (w 0x28f61bd8a3b8896 0x227251fc4410851 0x2f4262489d8892 0x3542fb4a418992)))) (q (q (q (w 0x256e220895a8bef 0x1c12130c2610625 0x160c2b44a438bbe 0x2ec188425984b2) (w 0x4944274a45862a 0x484288816e824b 0x292618c8308948f 0x292e1c5808507dd)) (q (w 0x872526c821098d 0x3c40044a4f833a 0x26f44624a5181de 0x18d452749bd9172) (w 0x294e1408266949f 0xa6230fc61f0cfd 0x289c236485990b2 0x14343c74a2788d2))) (q (q (w 0x21b60ef886c94ab 0x295e26483df00c9 0x80c52cc27d06b5 0x297605b800894b7) (w 0x132c26484431395 0x159c14082629397 0x15342dd4a5f8ada 0x298e210856c94c3)) (q (w 0x10842b382810ad9 0x7c60f8886494cb 0x108453282630ad9 0x22bc220846c94cf) (w 0x17d414d4a698716 0x70c13482a494d7 0x29b64d181af032e 0x6860d481a110c9)))))))) (q (q (q (q (q (q (q (w 0x172c2e483dd0a09 0x29c636b856094df 0xa52539c6350431 0x18ac10c4a75848e) (w 0xea41d0846c8c57 0x29e62e289b694ef 0x836100820d00c9 0x29ee53680211345)) (q (w 0x1e6a53ec4ad08d5 0x21b63b2871d10da 0xc4a53fc57f0acd 0x110c26446a78d4e) (w 0x1552540c94f0856 0x6745064a83840e 0x18d42fd8219060a 0x2a16061810a941b))) (q (q (w 0x2932543c4430855 0x2932544c37b083e 0x25b61bb84eb12da 0xc9611e83250609) (w 0x188e311868507ed 0xe32545c5510b99 0xe7c1c64a8d8742 0x19c0348864951f)) (q (w 0x2a46291855e80d3 0x87a549c57f120d 0x207410f4287850e 0x207e0d3881e952b) (w 0x116a54bc1a70ea9 0x47c3a24a9981c2 0x38447f4a9b8eca 0x222644485d291ff)))) (q (q (q (w 0x110c2164a9d8642 0x113c2c74a9f897e 0x1faa550c5cd0b92 0x16723f5c5691202) (w 0x7f418946af8d5e 0xd244d84aa3862e 0x2a9e3fa81e8954b 0x1d2a4e0c9c10b8d)) (q (w 0x1c923a5c4d309aa 0x1cba554c749090e 0x1722555c78b090e 0x7441774aad8aa2) (w 0x107620e837a955f 0xdd41bc842d14f9 0x1d0426e878c94fb 0x15fc2e4474b8e96))) (q (q (w 0x2ace1ee85549563 0x141a4aec56f12b9 0x213255ac37506ee 0x2acc2e5474b8e96) (w 0x24ac079484d8b92 0x20842824ab388d6 0x113c27f83d7101e 0x16ac1d48948956f)) (q (w 0xddc4a54ab98b52 0x112e55c85910896 0xdba4a5c34b1471 0x2adc2e64a398686) (w 0x177c4794ab78b92 0x2af628a8a551577 0x131a55fc2e91471 0x77c2a14ac18276))))) (q (q (q (q (w 0xc401787ca9587 0x2b1616c89d0805f 0x1f3e29187cf0e05 0x1cc2563c2d90b5d) (w 0x1e4a564c47908fa 0x2b26564873508f6 0x2b2e3be84870e59 0xa042b280bf04d1)) (q (w 0x2b245658780959b 0x2b2e14082a29593 0x25642358acd0549 0x2dc1344acf85b2) (w 0x16ba568c2a90546 0x2b22569c4690742 0x1d2a56ac4710b5e 0x1d256bc4cd098e))) (q (q (w 0x1fc2f84ad980b2 0x123c44e4adb8cea 0x19f6103867c891f 0x29e244ec46312b5) (w 0x2f454f495b889e 0x19562ea865494f3 0x281254cc5131531 0x14444bf4a058a1e)) (q (w 0x1f8e28887e292ff 0x27b24e4c5d51391 0x143452149ed8a26 0x2a7e2ef83629487) (w 0x23c2569c49515a5 0x144c4b848f18baa 0xf362ed83cc92e3 0x17da409c5111025)))) (q (q (q (w 0x144c38345f78a26 0x3dc00280f88e0f 0x3e62878a0681ef 0x25f2287c49513c9) (w 0x176454e497d8bb2 0x2a761008554940f 0xef256ec2f513a1 0x15a256fc0610982)) (q (w 0x5022c9c9010b26 0x19ca570c003000a 0x133426344098812 0x2b96291852695c7) (w 0xdba573c2f506dd 0x128c4ac4ae9859e 0x9a400281ae95d7 0x2bbe00f82a895db))) (q (q (w 0xee654488210771 0x1e443c28a050ef9 0x2bc6222846a9513 0x1a6e4bf869b0b79) (w 0x62a1d5c3ab007d 0x16c18a4af382b6 0x1b46368831295eb 0x212619e81991092)) (q (w 0xa9257bc4e712c1 0x9743f54af981da 0x2bf612e859295f7 0x2bfe4e981c1133d) (w 0x66a580c073041d 0x11142c84b0384a6 0x1e6c2b88796960b 0x19663108658960f)))))) (q (q (q (q (q (w 0x50a584c4a30a41 0x2c2e522831500c2 0x26f2586c0d51409 0x2f42b64b0f889e) (w 0x2c4e21085669623 0x132258ac4211255 0xd1c18a4b178276 0x2c0a58cc3171606)) (q (w 0xc5a58dc22f0462 0x8c1524b1d816a 0xa9258fc25d133e 0x2c8601181ad1606) (w 0x2c8e32e8a790b95 0x11ac237839f1145 0x2a84501858e9147 0x27142aa4a03909a))) (q (q (w 0x13062608b0a964b 0x16ba577c02115dd 0xfba593c3a7074a 0x129407a4387870e) (w 0x94c2c84b298922 0x81c5504b2b84ba 0x10145714b2d9406 0x175448a865495c7)) (q (w 0x12dc4ae85bc922b 0x28865108ac692bb 0x2cbe2d48a1f0b5d 0x241a598c3450625) (w 0x47c3a049419282 0x2cd60b787e31667 0x148c56186c50abd 0x77c18246c5848e)))) (q (q (q (w 0x2ce62bf85a8966f 0xa52599c12f1665 0x148c0d38ac31106 0x10d435f4883848e) (w 0xe540de8533078a 0x14ac2a385630abe 0x77c44182190a4e 0x220435c88110a46)) (q (w 0xa5431f86d70c86 0x1722321c1a7048e 0x7ac58046bf8686 0x384069872c9107) (w 0x2c060ef874c8e5b 0x1cea59dc5db0a35 0x3543af4b3d8242 0x3543a84b3f8e52))) (q (q (w 0x1f8a393c72d0e4e 0x1512396c21b0fb6 0x1cb23a8c549075e 0x29cc2e9472d80fa) (w 0x2d060d3875894e7 0x22c2396c1df0e59 0xd92458c4211152 0xa625a1c71b0456)) (q (w 0x47c4e14b4581c2 0x2d2615b8362968f 0xa8a5a5cb210551 0x1a744bf4b4d85b2) (w 0x2d4603f85ee969f 0x1eda544c6971511 0x1b925a9c22b00fa 0x9c412785790c7a))))) (q (q (q (q (w 0x2d5644787728af3 0x1e62119c1c90465 0xae44a84b578bba 0x135c2ec869a92a3) (w 0x9742b5469b8666 0x2d6e05b846a96b3 0x181245ac1991169 0x1f40b74b5d8c26)) (q (w 0x19ca5b0c12f16bf 0xb2454f4b6389b2 0x24de1978936953f 0x2d9626d84d90ce9) (w 0xaa25b1c4db16c5 0x20ec2b04b6781d2 0x2dae052825096d3 0x150a5b6c0cd0205))) (q (q (w 0x165c4794b6f9102 0x1f1442e87c50dea 0x217609585e28b2f 0x1cfa5b8c4a50b55) (w 0x143440c4b73823e 0x15b4480842896eb 0x209441e895c96ef 0x2de60c2872692bb)) (q (w 0x5ce184880b02e5 0x2dee2c182e30b55 0x19aa5bec0dd0bc5 0x10f404d800f072e) (w 0x14642de83cb0086 0x54c0b7816d0a2e 0x17e435886f502aa 0xc1c329864b0c22)))) (q (q (q (w 0x1434195811f09ba 0x134c40240438bae 0x26e2eb850d025e 0x288a21ecac90f99) (w 0x10d42be461189aa 0x2dfe13e887a8afb 0x172a21eca550879 0xd4c0cd4b818afe)) (q (w 0x2e160ef82189707 0xe542994b87834e 0xa6a5c4c5270a56 0x21725c5c21f02d2) (w 0x67c2f5885d824e 0xc945c58329034a 0x191c31a8923060a 0x1c5a5c6c5d30bf6))) (q (q (w 0x20444394b8f830e 0x2e3e03e8b8e90e7 0x16f25bec0d916f9 0x77c4444b9189a6) (w 0x157c2be85629113 0x2e4e1a78b828afb 0x2d425cac8210b95 0x5a410f4b518102)) (q (w 0x98e05f8262972f 0x2dd23edc7db0435 0x2d8c51a4b758bbe 0xc1405489ee9733) (w 0xa0422549ef8612 0x25bc1834b9b9572 0xa1414185c8973b 0x2e862918562973f))))))) (q (q (q (q (q (q (w 0x27525d1c0e50011 0x27564168b390752 0x162c29c83a90b55 0x9f442649ad935a) (w 0x161a5d2c1990b16 0x13342e5458784aa 0x167c21c857a974f 0x1f438b44398b36)) (q (w 0x166e4c2854e8af7 0x1d7a4c2c3c50a9d 0x162c4264b7396e6 0x1bfc36185469753) (w 0x1b045c44bab8a46 0xa0c1514bad8be6 0x12742904baf84fa 0x2ec65a88a34893b))) (q (q (w 0xaa24dfc25f137d 0x87c0b8819d019a 0x134c3df8b609767 0xae439c47bf8bae) (w 0x1bce3798250976b 0x2c625dbc01b022d 0x7f41ad4bb9826e 0x4c25ddc313062e)) (q (w 0x28d2098c5e90c1a 0x2a437945e98bde 0x38440b86808c1b 0xce632c83388de7) (w 0x16ba32cc2af0bd5 0x28042d548178a6a 0x2ef603e87c29403 0x1c825dfc07d0e1d)))) (q (q (q (w 0x7ec46b4bc188f2 0x4844744bc393a2 0x103c538861491d3 0x113c5954bc5948e) (w 0x2f264ad85aa978f 0x16a422483a90955 0x134c4b544498b56 0x2f2e2bf86a892d7)) (q (w 0x115e3518457096d 0x2b6a5e6c07d0e39 0x105421883c10102 0x187425b84b9148e) (w 0x174c479883d072e 0x48426a86ff1066 0x1c1422b8908882b 0x1354474445791e6))) (q (q (w 0x1a5c258845a89ab 0x1c14258c8f31212 0x1b46368831091d3 0x2b6e39082b90e21) (w 0x1c625a5c0e91695 0x2ca5e7c72309a6 0xccc3cd40b388a6 0x16c0a14bd18e8a)) (q (w 0x1d14090878697a7 0x1fbe3f7821a97ab 0x1d143c384150f2d 0x2ede5db81ae97af) (w 0x291a527ca4f0551 0x4bc22b4bd98c3a 0x174c0668a4e88af 0x1f7c4594a4f8f86))))) (q (q (q (q (w 0x2e7445947df8476 0x2f6e0ef8922973b 0x1f8a527c07d149d 0x25f448985f90426) (w 0x2f7609783210e0a 0x2f7e0ce82ad0551 0xd9a17fc2ff0435 0x291a5efc21d17be)) (q (w 0x140a14be18bf2 0x2f441b14be38006 0x66c5818b3097cb 0xc00281489663) (w 0x2f9e18c820e8293 0x16aa5f4c12f0e99 0x8ac3964beb8b12 0x177c2588a428e5b))) (q (q (w 0x217e42f829a8963 0x16aa5eec5d917b9 0x160c2d54b2b9656 0x11c2f7458385ca) (w 0x2ed65da874897db 0x28b25f7c4f30b99 0x200439e4a2d8bbe 0x2fc605e83129003)) (q (w 0x2fce188823b0535 0x24d25fac4070cd5 0x77c4a2493583be 0x4b41d884ba928b) (w 0x2fe60fd819a97ef 0x280a5fdc1a715c9 0x2f643524bfd8686 0x6641a7884c97b3)))) (q (q (q (w 0x1d24092878a97ff 0x213a600c7690f42 0x1da43d08749023e 0x30162eb879a9807) (w 0x8d2603c1df0ec9 0x105a604c1970332 0x44c154468b8d16 0x1dfc25887869817)) (q (w 0x11ec06a88e88963 0x2ef65de871691d3 0x30363c584d50e91 0x1c32607c4870ed1) (w 0x1f43894c1182f6 0x30563a588f29827 0x1d22607cc0f0e51 0x1f40b84c1789ba))) (q (q (w 0x306e1de83869833 0x307639b847b0f05 0x1e8260fc22f0335 0x35460c4c17982e) (w 0x23ac03e870c9833 0x2d7e5af87169843 0x7040e6899f1441 0x2592611c2d5032e)) (q (w 0x259638089090d26 0x259e47984cd12cd 0x14e2612c4d30f0d 0x14d42554c278752) (w 0x30a659c882d1476 0x25a2615c2d913a5 0xa9407a8007016a 0x259a616c25d163e)))))) (q (q (q (q (q (w 0x2fbc0c5496788f6 0x30be1b7822f040e 0x1c8c618c07d1025 0x23a43c34c338f1a) (w 0x7c468496792ce 0x6b421380f4986b 0xb5449e82a50ada 0x13cc59285cc986f)) (q (w 0x21341188acd0316 0x286a592c19506de 0x25b450b4a1b8c82 0x4ec2798ac10626) (w 0xfc117809692db 0x62c3d2805500b6 0x13140ad814115c2 0x2b1c4558421112e))) (q (q (w 0x97c56989fb0a72 0x29942108a630336 0x1e8c1f584c493f7 0x1e8e2108a3b11be) (w 0x1e8c4a682d913f5 0x27ee28a88df8842 0xd641b782310315 0x131250bc195032e)) (q (w 0x22ac210889702b6 0x1e8c4a68ad3142e 0x29723d1c2d50842 0x1e8c4fd4a658c82) (w 0x259c07e85150efe 0x16a424a853893f7 0x59a61cc2d912b2 0x8161a8836f040a)))) (q (q (q (w 0x8bc04b820906dd 0x140c102818a9877 0x1ef41ba819b1876 0x9c00d846d095a) (w 0x5240788aef0552 0x1aac4868c00840b 0x1d2c30a86131012 0x22744ac45038a2a)) (q (w 0x5ec50b4959959a 0x11fc242888a9803 0x251425b8517015a 0xf04404883d0d56) (w 0x1a2404d86150c26 0x26e09784d30f5e 0x1a2628b8c250f35 0x1f438c89450e25))) (q (q (w 0x1ad430e85fb02e2 0x4bc3c64c258d12 0x5b42de8c3b8ed6 0x1ad4356861d104a) (w 0x26843a583190a2e 0x11c4612822f02f6 0x15bc5698539158e 0x8ec12a819b12b2)) (q (w 0x33428a89331872 0x14543d68c248d5b 0x22cc5544c3d81fa 0x1d2c28188f3181e) (w 0x8ec61e817b0a07 0x27ec07e85151266 0x259c4fd877f0d5a 0x1f45e746ad819a))))) (q (q (q (q (w 0x3f428a87ac9553 0x32461c8204979f 0x6bc4578a69159a 0xa9412f82550552) (w 0x3f428a877f0d5a 0x1d7a102c9fb12ce 0x26e3bd87830136 0x140e07e85150a05)) (q (w 0x17ec185812f0f0d 0x1a265e786888d5b 0x1a22356c1df0d59 0x305261ec9fb0df6) (w 0x28f42364c1582f6 0x28f61f3840107fa 0x81610282d91879 0x24f441384630ad9))) (q (q (w 0x19261fc2d5032a 0xfac1f6816102b2 0x11a40e689a10012 0x25646128471158e) (w 0x6540f38c3f0476 0xfae07780f1019a 0x1f438c812f0e25 0x18744acc17102da)) (q (w 0x26c1f586890d6a 0x27ec2ab8967019a 0x81416a8c01142e 0x1efa04dc51501fa) (w 0x1e0c3af871715aa 0x1921f5c5150ef6 0x2b341db846f07da 0x6544138ab90916)))) (q (q (q (w 0x5840ac83eb187a 0x6b40e0800906de 0xa94154825f038e 0x285c60081e70136) (w 0x27ec4b380fd0a2a 0x26e10282d5032a 0x164a0b0c1970b25 0x81612e88491856)) (q (w 0x23b461684211139 0x71c57e82a5158e 0x212410282d5127a 0x26e07e809b04ba) (w 0x8d40c5834d15d1 0xb6449942058332 0x1cfc0bd8bbc87d7 0x30e43c1875f0086))) (q (q (w 0x8ec05b82690502 0x33404d896707d6 0x1a263e0895887d7 0x24223dfc5151829) (w 0x1c8a49ec17b16e6 0x1f438f872111e2 0x3345e787c102e2 0xfbc00e80968f83)) (q (w 0x20c036851b07e2 0x1efc11780090776 0x3bc07887ad0336 0xab416787c1127a) (w 0x259c07e85151266 0x761f580cd0136 0x2024355890d1805 0x5b426686150c26))))))))) (q (q (q (q (q (q (q (q (w 0x1942338119098a 0x2428183bb07de 0x254048817b01e2 0x79c102893d0126) (w 0x9a45d7819915d2 0xfac00e80b70542 0x259c07e8515019a 0x2e6c154401d8136)) (q (w 0x24616c82a500db 0x24e3cd88f10f2d 0xa94154820515d9 0x8160498798812b) (w 0x14545e78095055a 0x26c07e801d0122 0xfae0ef876a812b 0xdbc1108c0714e5))) (q (q (w 0x6bc002826904fa 0x140e15282a9033a 0x1efe28b8093182d 0xab40bd86fb0f5a) (w 0x7404880950a06 0x7604d80fd0a2a 0x1f4048cc07043d 0x30042e986350e3a)) (q (w 0x2b440ce80fd0a2a 0x7416a809b032e 0x2561298848803b 0x140e5818b1b13a1) (w 0x1bee281882f0335 0x14e41bb83a9134d 0xb6449982531442 0x212628189328f83)))) (q (q (q (w 0x2124156817b0f7d 0x1efe3e087050d62 0x7b416182cb0325 0x1e640cd809316c6) (w 0x1c741fa80950f36 0x1f0428d88f30f7e 0x25a049c01d0136 0xed400480750032)) (q (w 0x131c26486d30776 0x8c41b783410e96 0x46403b807d0e3a 0x145406689090f86) (w 0x146c1f882d5032a 0x1d2a3dfc8f3099a 0xdbc1a0830f0c52 0x6b40e0825b0012))) (q (q (w 0x13343df82a9054a 0x24c16a851511e6 0x1f043cc4093803a 0x24c243801d0136) (w 0x16f4548879e9093 0x1f1437f86f50dae 0xc3c222823b15ae 0x16445a683190682)) (q (w 0x16ac225836f0ade 0x65c23885151846 0x121c424879905aa 0x7604d801d0126) (w 0x2f8a049c8890ebd 0x21ea04dc15b097e 0x66a2c8c269069e 0x24a424cb93185e))))) (q (q (q (q (w 0x30dc11d8b250632 0x1dea049c5871092 0x14543af8093122e 0x21ee1a98c2e9093) (w 0x66c592884314c9 0x298c589857f10f6 0x287442648438842 0x20b444e856690f7)) (q (w 0x1f64479489d8afe 0x2436344817b11e3 0x161c42480f11086 0x1e02424c0cd0a2a) (w 0x1f34606443d887a 0x10f4531868902f6 0xb6414e85690ade 0x14540668849055a))) (q (q (w 0x10f600e896701fa 0x11ac237839f0959 0x10844c4857f073f 0x1dea049c0931626) (w 0x2ae2344c75f126a 0xef4452477b8afe 0x289c25687bd06ea 0x226a256c0030716)) (q (w 0x20c04b806f00b2 0xd540c547bd947a 0x7140e087bd06de 0x1dec2568009035e) (w 0x97c04986891312 0x145415282a90476 0x10f400e896701fa 0xaac25688c88d13)))) (q (q (q (w 0x1ad43568764895b 0xd542e584cd0a2e 0x1ab45c18a6e8d5b 0x1084256823b159a) (w 0xb543bf8989073e 0x10f434482cf05b2 0x744b380fd0a2a 0x24cc0e0836e887b)) (q (w 0xc2411d83190546 0x1ebc30a8809128a 0x3c44218aab025e 0x20b45648c0f10e2) (w 0x161c06684710a2a 0x134433786568d13 0x184425b826f0676 0x202441e89450612))) (q (q (w 0x101409787af0c2a 0x298c2b681ed1556 0x2b2460788710336 0x1a2416c82d5053a) (w 0xd7428a80cd0b0e 0x1ef439046578b66 0x6bc2fc81c116c2 0xe2c32987ed0012)) (q (w 0x11b44c48945070a 0x303c11d825f1556 0xa9415480931592 0x24e2388515105a) (w 0x12b41bd8acd1559 0x11ac4c483850842 0x2b245c9819b08da 0x161c04982d905aa)))))) (q (q (q (q (q (w 0x11fc24284870cae 0x3f428a843d08e2 0x173a049c01d12ce 0x6641a785550886) (w 0x2b341348a7d085a 0xa04134443d817e 0x24cc0028268895b 0x162c56881c7035e)) (q (w 0x122a2e7cac70b56 0x2403b83ef076e 0x119428d87c307e2 0x173c06680f101de) (w 0x26841aa88f08caf 0x2ec0d782e70382 0x162c5668269115e 0xa941548ab90916))) (q (q (w 0x9a62e7877f0cae 0x132432bc3bb0011 0x3bc48481190d13 0x27d2356c0cd01e2) (w 0x164615285910da6 0x65446946ad8d5a 0xe7c0d7838506f2 0x10f4457846b08de)) (q (w 0x243406682a50552 0x1dfc47984cd0d5a 0x9a607e82690a2a 0x24243e180811461) (w 0x2774202846b019a 0xf1433986750dc6 0x1b0c36b8ac30a8e 0x1e7443886ff0a46)))) (q (q (q (w 0x173c21ecac9181e 0x11c423f8485090e 0x16cc07e851504d2 0x119c231885684d3) (w 0x46401582e7098e 0x182406689090212 0x2bc42c7446f8e0a 0x1ef62e5860990f2)) (q (w 0x11be237819b06a6 0x3343048b93174d 0xfc4266846f121a 0xab43bf851b11e6) (w 0xb6416a8537059e 0x121c21e446f84d2 0x11bc238847f090a 0x1454049826905b2))) (q (q (w 0x742d9896701fa 0x258404d80088127 0x7a447682010da6 0x9743eb831300be) (w 0x7404983430137 0x182445185ca84d3 0x2c640ad8960887b 0x2c0c0c581fb040e)) (q (w 0xaa40e08b0288df 0x11ba243ca39054a 0x268416c89330df6 0x24641f7446f8686) (w 0x25842aa867d07a6 0x2b1c24a846509fe 0x65411881cd0316 0x25428a80cd08de))))) (q (q (q (q (w 0x2582237c3431342 0x81c0c5850f09fe 0xa942438b1b185e 0xb644d0877f08de) (w 0x1dfa237c3430a2a 0x200c14e8b23087a 0x28e42a882010622 0x11bc5968a031542)) (q (w 0x28e2237c343012a 0x9a4237467d855a 0x74049896701fa 0x24e1038234803b) (w 0x1e6c3b280430e89 0x11be5b98b5e84d3 0x1bee39d81210ec1 0x213a421c07d1765))) (q (q (w 0x2682424c6151012 0x2b42144cc090512 0x2fc53648578896 0x11b423582a9004e) (w 0x6ba44dc0ed15f2 0x1f7c02148d3804e 0x2bb456840438e4a 0x47c42447df9266)) (q (w 0x3042021c7250086 0x174c2fc86351086 0x1cdc0ef80430e0a 0x5dc021c01d0e52) (w 0x24cc11d82689087 0x2f343e142699086 0xdbc0e082a9019a 0x9a40cb819506b2)))) (q (q (q (w 0x10e02181811086 0x9a63cb8b071521 0x10c421c2d70e65 0x5dc3994043803a) (w 0x248a48cc01d11e3 0x77c49ac90912de 0x259e5a8863a927b 0x1cca4b7c1a114e5)) (q (w 0x1dec6054989803a 0x24d24d3c2d7105a 0x1da43a4811f10e2 0x262416b8919134e) (w 0x13344b249358086 0x11e4486c90d11e6 0x2a6c603892292cb 0x334152823b134f))) (q (q (w 0x262416b891912ca 0x2dcc49e4935926a 0x262416b8919126a 0x269c3b249358eca) (w 0x246449a8af90476 0x1d0249ac98905ae 0xc2a3a0c8b30f5e 0x77c0b480cd1122)) (q (w 0x1d82448cb350e82 0x224439d8767082a 0x174c2fd87050bf2 0xb9c4d285ce882b) (w 0x242445981190e92 0x1d9e16b87050bf2 0x6740ef8b970615 0x33415282a90476))))))) (q (q (q (q (q (q (w 0x174c2fd86350ece 0x27623b3c2d7082a 0x126425389a51042 0x1d9c3b485cf093e) (w 0x24d448c82d7082a 0x11ba2e7c0431312 0x3342c8446f8302 0x11e4479890d099a)) (q (w 0x226c4a386ac8b23 0x10c20a859108de 0x17e44c482d71232 0x10e49a85cf0e0a) (w 0x71c0898ac702c1 0x9744cf89d3054a 0x586021898905ae 0x22145e384c717ad))) (q (q (w 0xc3c08980ed0b56 0x112c1b78b4d0552 0x212c3e081971846 0x1e6402182d702ee) (w 0x5ba20ac98902c2 0x7ec46b8119179a 0x17e40cd89d10a06 0xb5c49982530e0a)) (q (w 0x2ef2237c0431312 0x33407687bf08f2 0x11bc4c484150086 0xa9411d826888df) (w 0x1b5c4c482d708de 0x60420a81610dfe 0x2edc15441619312 0x23cc4848471019a)))) (q (q (q (w 0x11be5938ab6882b 0x200c26681190829 0x7ec4b086bf0166 0x28e411a8093105e) (w 0x10c0b0898902ee 0x44c5638b2c882b 0x6540cb8343090e 0x26240e0899f039a)) (q (w 0x5840218a39082a 0x8c404a819a882b 0x10c51c8415045e 0x7600e884302c2) (w 0xb5c5638113090d 0x1ccc23d877e8087 0x1c9423d873e82c3 0x140e1e88ade882b))) (q (q (w 0x307a1d5c1d30755 0x142c30845918462 0x18462888bf68b9f 0x2502356c0b70f69) (w 0x13d4490473f84a6 0x1ed628988fe8ecf 0x20123dfc5131215 0x61c52a450d8a1a)) (q (w 0x210e2eb896a900b 0x288226ac50b09a9 0xd2c4b6489185b2 0x130626083149137) (w 0x1d9a47fc5d71721 0x17744a847678b0a 0x142e28588429217 0x22f2134c2690f31))))) (q (q (q (q (w 0x1ccc3cc877f160e 0x2436100819a9087 0x24661a78c0915d1 0x1e3a490c1fb03d1) (w 0x306438e4935803a 0x1dfc2e9861d0e66 0x1dfc23e8732927b 0x61c0c2893c9283)) (q (w 0x11f43864935926a 0x8045fe493d8e42 0x251e1a18aa11006 0x14844a8c3e50989) (w 0x2bac144885692cb 0x1d1c03e8a468513 0x66a4b5c71f0f12 0x25b6101833d1846))) (q (q (w 0x26260cb81cd1121 0x1d8a4d3c25b0011 0x9323afc75f08f2 0x2a6c475424d8002) (w 0x1c724e9c77f0e66 0x27661108591149e 0x8ec03e899d0549 0x1e3c0c382690e3a)) (q (w 0x267637f86d7003a 0x1f44d989990f85 0x1e5c583871d0a46 0x1e3c0c3820508e2) (w 0x26743cc82ad003a 0x2542c9499d926a 0x1f7a4eec99d04ba 0x28324facad10382)))) (q (q (q (w 0x5fc3a249fb83be 0x27ec3c7832b141b 0x174c3cd8221003a 0x2a6c5ce49fb8eca) (w 0x174c2fd861d0e8a 0x1e8c3c34a178eca 0x1eb43c7819b0d1a 0x5dc0bf8351069a)) (q (w 0x27ec1b78319142e 0x26744ee89350f36 0x8ec5318786869b 0x1e6c1958889024a) (w 0x1e1a092c5d30bf6 0x1e3c3d6868d11be 0x1d143cd893502fe 0xb5c16a8765024a))) (q (q (w 0x26744ee8935069a 0xd3660489f4824b 0x25ea1a8c32b0e11 0x2c8c21e470988e2) (w 0x154448689eb053a 0x2a84596819513a2 0xd0c04a89471406 0x26c0928935087b)) (q (w 0x2f6a04dc1250686 0x1d0c3b1823b023e 0x65c0bd81871266 0x741b689f5069a) (w 0xf9c290434d8136 0x163c22284f508d2 0x279440747a390f2 0x238c2e5851d11bf)))))) (q (q (q (q (q (w 0x494574878f0f46 0xd361a68935003a 0x1d940ef8a9b1225 0xd343d1c31906aa) (w 0x27621a6c09b024a 0x4941b7834d0b0e 0x251e4b189328b0f 0x172c14e8895101d)) (q (w 0x293459949638ad2 0x159418588950232 0x93a4bdc23b053a 0x294137896792ce) (w 0x1d04489830b133b 0x25ec5318b33166a 0x17e42fd876503be 0x155c14687050ba6))) (q (q (w 0x161c3c7817f12c6 0xd3404d8935003a 0x49404d87a3024a 0x49623c878e8137) (w 0x1da21a6c7990efe 0x15cc35945878ebe 0x1e8e3d682048ebf 0x63241ac0ef1069)) (q (w 0x6ba49ac09700d6 0xb2439941c5838a 0x26c3b985150f46 0x97439f85928f47) (w 0x9743e888d08e7f 0x243e48784c892c7 0xf1c26c85770d65 0x1f343e382231676)))) (q (q (q (w 0x1ccc164897d1576 0x26c3b9879b0eca 0x1ace1f886f08aef 0x1bc612d80ef1191) (w 0x232406689b90e7d 0x1eb42bb87a304ba 0x231c4da45778a2a 0x18a23d1c0e51096)) (q (w 0x1d143c384cd026e 0x1e6c48d868d11e6 0x212e2bb87a30012 0x2d8c49b8a351035) (w 0x166429788f316ca 0x11ac4cd88c8918f 0x2c1c3cb834d01da 0x15dc28a86ff0dae))) (q (q (w 0x2dda425c84b08e2 0x2439f891b827e 0x9744b187a301da 0x231a39fc5771096) (w 0xb1c160879b160e 0x1f143748773040a 0x9045cc42058136 0xc842b083650caa)) (q (w 0x1e6c3b28b070f2e 0x3b423584050ee6 0x11c423c84830efe 0x197c37a86d7040a) (w 0x15dc04d87c50dfe 0x1bdc47f42058e7e 0x4e44f1448389a6 0x88c60389ee8aef))))) (q (q (q (q (w 0x155c4be8363044e 0x17ec3e2865f0642 0x1e6c14687650ba6 0x81439f809b0ee6) (w 0x96c3e889b4840b 0x2ddc2e284c88cab 0xc4c18b8063120e 0xc541a48b308def)) (q (w 0x1f461dd8a808e7f 0x243a37bc25d0ded 0x59408b484b80c6 0xeec17384c9091a) (w 0x1cfc0f28b3082cb 0x1bde00386f68e7f 0x231e1c282e706f5 0xc540eb86f914e5))) (q (q (w 0x23fe4d383128df3 0x1e5c36184b3110d 0x97437f8abb1212 0xd2c18a831303ae) (w 0x12ce3c384d50e8a 0x1344267852f0ce9 0x34455d87c70be2 0x1043c384b3019e)) (q (w 0x133455d44b38592 0x2dd2487c0630992 0x12cc48783150632 0x14543d687330592) (w 0x12ce04d8773040a 0xd3437b87d10961 0x1dcc28a80cd01da 0x223a258c0070136)))) (q (q (q (w 0x2f5c1a586f902ea 0x1f4237cc73f05b6 0x59418a47d1800e 0xaa40e280071096) (w 0x1cfc16d89630fa2 0x11b41be87ce82cb 0xaa40ce816508e2 0x258c3cb86f90fa2)) (q (w 0x1cfc25982db0962 0x59604d8773040a 0x13343ec86d3098d 0x18ac1b241c5879a) (w 0x7143d18732879b 0x2447f83190696 0x26c3b9820502ca 0x1eb4076834c82cb))) (q (q (w 0x2f5c4b180cd09aa 0x4dc09f87450f0e 0x258c5eb41c58a2a 0x2405a813d0266) (w 0x1dfa0b2c165038a 0x716238847908d6 0x29418e85e912dd 0x301c4a2830904de)) (q (w 0x1d9409785d30bf6 0x233c259c0810963 0x1d943b98787122e 0x18ae38285f90082) (w 0xc7c51682131225 0x2a6c37cc74502de 0x18ac1dd84c909e6 0x26c3b987050bf2)))))))) (q (q (q (q (q (q (q (w 0x18ae0b282050eca 0x1e1c48484b302dd 0x17e408c80410ee6 0x4e437c44b38e0a) (w 0x1dcc38285f90966 0x26c31581190eca 0x1fc25844b382ca 0x1e1c48b88cf0102)) (q (w 0x1c142fc87650ee6 0x1e5c6038baa8963 0x132426383af084e 0x712315c8f3099a) (w 0x1eb41a68ba30846 0x26c28a84b10c56 0x116407144b18012 0x9d429282c90ab2))) (q (q (w 0x14bc1c887c70b32 0x1a0c30183f906e2 0x2d442f180010dc6 0x5bc03e808100fe) (w 0x1a5c35b83c71212 0x2cec47986e90bf2 0x2643e287050e02 0x2d405e81c50232)) (q (w 0xa3425980090962 0x26c3b982050b66 0x106c2b5400182ca 0x59627984c681c7) (w 0x1c720e2c34b11fd 0x3c5f6420582ea 0x43cc42758326 0x12c618d824e8003)))) (q (q (q (w 0x15b2259c40f1741 0x1daa2acc25f0da6 0x197c43b46038d1a 0xab45ba462b8f8a) (w 0x1be60f786368da7 0x2fd23d1c0bb1621 0x3bc45847d18826 0x144e289877e9097)) (q (w 0xdec4de8939156d 0x144d1487794aa 0x233c18782aa919f 0x9c1c4893110ee) (w 0x2c5423684bf0832 0x144c078849108d6 0x275c452487794aa 0x233e15282ab0b4a))) (q (q (w 0x24ba47fc8770c61 0x524468842d088a 0x11ac23680270712 0x21dc47f80f10922) (w 0x128a43bca55000a 0x201414448ff876a 0x2262144ca5505b2 0x10641c4837b079e)) (q (w 0x3c4248846b08da 0x18c443b8a550a26 0x3c42488a288713 0xe2652a8389079f) (w 0x2c7a318c51d0759 0x1084457480595f6 0xfba43bc51301e2 0x51c1bd83b514f6))))) (q (q (q (q (w 0x1444a838b14d2 0x21dc52a851301e2 0x243e2448a549133 0x24ac23684191319) (w 0x622495ca550912 0x132409d8a4b087a 0x24e41ec83d30926 0x139c49583791302)) (q (w 0x144c078838914aa 0x9a221ec89910ee 0x1e642e88b070dfa 0x2bbc15582ad0476) (w 0xfec1da83ef114a 0x10f443b8389121e 0xe2c236847114aa 0x1e1a1c4c51301e2))) (q (q (w 0xe261c4843d8a22 0x14534842d115d 0x2534569837a8a23 0x131427384e509c6) (w 0xe2452a829d0cae 0x1bf6210856d137e 0x224c00484e50c81 0x26fc1c48a550dfa)) (q (w 0x190621e85130842 0x1482071c58501c5 0xd5c4264585901e 0x4f412d86a686af) (w 0x1c09f8a808dfb 0x22661c4800890ef 0x107644a841d1125 0x230652a88c10989)))) (q (q (q (w 0x10721f1c3e30989 0x1394487441d876a 0x3bc41a841d1482 0x10f42898a551132) (w 0x132409f8a6c883b 0xe241dd88359182 0x190452a84e7000e 0x20d244cc41d0a26)) (q (w 0x1c28986410712 0xeb241ac41d0776 0xdba01ec537007a 0x9a2460c35913ea) (w 0x1e64583879b0bfa 0xc5418b83190476 0x65c0ca82d51182 0x1740418189007a))) (q (q (w 0xe1423483ef14f2 0x17440a3837b0912 0x1074320838914aa 0xf628980ed099a) (w 0x20c0c487c10511 0x22e41c2853507de 0xf4248814706f6 0x10741dd88990c82)) (q (w 0x20d427484e309ca 0xf628980ed14aa 0x138c01e889506f5 0x144c52a883509ca) (w 0x147452a403d887a 0x82c43c88e28513 0xe2627388d90332 0x10761a18b2313d5)))))) (q (q (q (q (q (w 0x243a2fec3b50911 0x34c42c4641876a 0x148c0d3855d057a 0x1e5c3ab8b070e66) (w 0x13142028799007a 0x295449884930c82 0x1e5c36287568c83 0x5040ac88e30ade)) (q (w 0x1b1652a803d05f2 0x107609d841d0311 0x1d9420e8a4b0011 0xfbc02d81e90d8a) (w 0x290426284c908c2 0xe2446c85fd0a92 0x295424989310c82 0x10762898a550a42))) (q (q (w 0x10741fd890f07c5 0x10640a3464194aa 0x107652a841d0c82 0x144a320c3bb10ed) (w 0x148220ec43d083a 0x10842628a550bfa 0x17f41f146c5883a 0x295421084c50d8a)) (q (w 0xf8e21e8513083a 0x1d241998b410cc5 0x107601e85d10f42 0x16ac4db831510d9) (w 0x1ecc3b9888f083a 0x7c0798183030a 0x12f425f83ef00ee 0xe1444a84690846)))) (q (q (q (w 0x13a4273803d06f6 0xf8c27284e3115a 0xa241f1441d94aa 0x99c18b886c8513) (w 0xeb42ca8537032e 0x43c3d98773083a 0x3cc0c181850222 0x12fc1f78077003e)) (q (w 0x22542348423097a 0x139c01e837b070a 0xf8c14484e309ca 0x282c1bd403d94aa) (w 0x138c272803d0912 0x295428f8a5507c6 0xfba01ec51307c6 0xe14407410f897a))) (q (q (w 0xf601e843c8513 0x2ad21f1cb0f1189 0x10760bc8111105a 0x10f63ab81a70fd1) (w 0x41c08480c3005d 0x7444618568805f 0x213c3a645138b56 0x17543cd45d18e72)) (q (w 0x17562ea87988bfb 0x1a7401e812f096d 0xf438246c58f5e 0x20d601e88f28e0b) (w 0xf45a480d30f51 0x213e01e897c8f53 0x165a42cc03d17b9 0x69c54a4597807a))))) (q (q (q (q (w 0x68c14c486d807a 0x17643b948778576 0x22b601e89529133 0x1e82419c03d1065) (w 0x8242e445fd8bfa 0x23065ab87728f43 0x5b23e2c03d0f89 0x279a3fcc03d0ff2)) (q (w 0xa7428948c386ea 0x203c53b841d0ad2 0x144e2bf85a7105a 0xc2a479c5df0ee5) (w 0x5dc079490f9016 0x1f763ee87729257 0x206a28bc03d0a2d 0xf440c481b807a))) (q (q (w 0x24de5ec897e9033 0x1c422eac5d50bf9 0x2d6c55945fd834e 0x207601e881c9273) (w 0x273402f81330011 0x22643cd49538fae 0x25be0d387569133 0x1c024bdcc050f1d)) (q (w 0xf44854701807a 0x213443d8adc9217 0x1b9c4f5497d8686 0xf447a46e78686) (w 0x273402f87d691eb 0x1abe01e86ae80bf 0x5c20b6c03d02d9 0xf422c4171807a)))) (q (q (q (w 0x5be01e816e88b3 0x12da25cc03d0971 0xf425a44b7807a 0x146601e8518896b) (w 0x117a22ec03d08b9 0xf422d445f807a 0x12ee01e84ba88b7 0x1f0a3ffc03d0ffd)) (q (w 0xf43fd47c3807a 0x1ede01e87b68ff7 0x22ca24bc03d092d 0xf449248b3807a) (w 0x249e01e8926924b 0x174a3e6c03d0f99 0xf437f45d3807a 0x1c0e01e87028dff))) (q (q (w 0x2422491c03d1245 0xf43504909807a 0x146e01e851a8d43 0x28ba4c0c03d140d) (w 0xf4511498d807a 0x1f3e01e87ce9337 0x270a4d1c03d1365 0xf448f49b3807a)) (q (w 0x26d601e8b34923f 0x193248ac03d1229 0xf45a3464d807a 0x26e601e8b3a936f) (w 0x2572444c03d1111 0xf45c6495d807a 0x5ce01e81729387 0x29ca4ebc03d1755))))))) (q (q (q (q (q (q (w 0xf422b49d9807a 0x207e01e881e88af 0x2d4a489c03d1225 0xf447449dd807a) (w 0x278e01e8a1291d3 0x723f7c03d0fdd 0xf4143401d807a 0x1d0601e8740850f)) (q (w 0x1f1a4acc03d12b1 0xf404d47c7807a 0x601e80008137 0x2052241c03d0905) (w 0xf448b4815807a 0xf601e862a922f 0x1fea315cbe10e09 0x18740b649e7834e))) (q (q (w 0x205606a881493eb 0x7424fdc69708b9 0x20f425b4a078b02 0x2f242904a138c2a) (w 0x5b43d78b3c942f 0x11ac3568ab2943b 0x1dfc20789369443 0x26c249bc7870e8a)) (q (w 0x288e51c834305c6 0x19d2513c19d1711 0x16aa33ac47f090a 0x25b2516c2d31596) (w 0x1e9c0b7496d8686 0x28a60788a28945f 0x5c2518c11f02dd 0x28f603e87db8fb6)))) (q (q (q (w 0x291e001800701e9 0x2ae21980ab0cd5 0x7c210cc1b50431 0x28c0258015036a) (w 0x5c40b7821d0436 0xd94139861d0c6a 0x5b20f8c66706ce 0x2740b6466b8bf2)) (q (w 0x2f7a04ec0cf020e 0xaa2527c6670c6a 0x11b42d783a11292 0x174a52ac49905be) (w 0x2b1c04d4a658c3a 0x9fc08a80c894e7 0xc4c02b8167089a 0x45609b8007062a))) (q (q (w 0xf213fc1df1245 0x28143b7403d8bba 0x29ee12d8b1c8bbb 0x2ddc1ad81630991) (w 0x58e4e6825d0dee 0x147c281c50307dd 0x22744e3882c8def 0x29f620788f4938f)) (q (w 0x2002540c69701f1 0x12ea400c12f0242 0x1a7425d4a95881e 0x1a76479878e8977) (w 0x14842738513130d 0x226434e88c1028e 0x1a740a385210512 0x276c44c45139132))))) (q (q (q (q (w 0x144e2898aad9182 0x230428984910d39 0x2aee0a3869c8a27 0xfec55d84f513bd) (w 0x230444c869d07fe 0x1db420787f69597 0x1dfc20787868fef 0x117c00a897295ab)) (q (w 0x1ae434b852b036e 0x1a8436d86dd0762 0x1dfc3c385230aba 0x6de141819a802b) (w 0x236c3fa884d0b56 0xfbc1be801491b7 0x86c25b80770246 0x1b7c36e86350d46))) (q (q (w 0xebc46d856f0aba 0x1d141c785230d42 0x165456a837b0f0e 0x13d427e84cd03ae) (w 0x226434e852109f2 0x48e5e58796802b 0x148427a8b55002a 0x144c4608acb0d3a)) (q (w 0x2a341f740159132 0x220c001805300b2 0x285c2d785c3041e 0x148427e84f90b56) (w 0x1540394053905a 0xc542d585c3041e 0x144c11b80530692 0x148427e84f9002a)))) (q (q (q (w 0x14e44c88c10d3a 0x14c0cd8817101d 0x1a7429088991182 0x14e44c88c1141e) (w 0x622172c2e50311 0x14c27e88c105da 0xbb634e85211132 0x230417682e50335)) (q (w 0x148444c805309fa 0xb7c0c442e58d3a 0x1a7429084fd00a6 0x1e5a176c8c11132) (w 0x10143fb86a18ffa 0x1bcc41e823b096e 0x1d3c47781210c2a 0x1db43b7873d05da))) (q (q (w 0x23cc46085130b66 0x226429084fd099a 0xbb602982ad0d3a 0xc7c11d83110ec9) (w 0x21441b085630632 0x1a7e352869f0cce 0x4643b283490629 0x148c34f84b71336)) (q (w 0x223c354879715aa 0x1e1c27a84cd0a26 0x226434e84fd0e8a 0xb9402982ad002a) (w 0x1a9634e852105da 0x1d5c5ea8a1311dd 0x266a36ec7450f0e 0x1cfc29187650d3e)))))) (q (q (q (q (q (w 0x223c107807300aa 0x1e5c56a86dd046e 0x1a942bf85c30b8a 0xbb43bf87870e8a) (w 0x14c15682e5032a 0x148426684f909fa 0x5446085131132 0x2ab455d40158d3a)) (q (w 0x27040db4015802a 0x13ac2e581d10b56 0x22fa029c8990b12 0x2264029869d09ce) (w 0x1a7200ac8c1002a 0x54029c8c10942 0x2304251869c80e7 0x622172c015076a))) (q (q (w 0x13244c98b8102b2 0x1a7425284e70936 0x226400a85131182 0x233c3ab415985ca) (w 0x14ac2b181a70476 0x1a5434886b90dae 0xdf454780f9004a 0x6263bf840f08e2)) (q (w 0x6241f780771025 0x1ccc5e587970a46 0xdec27c877f0f0e 0x1a7424d84a51576) (w 0x11c428988991182 0x6260ac8073002a 0xb1415f81d90b35 0x199c44083610a8e)))) (q (q (q (w 0x1b642ae86df0db6 0x1e1c399840f0a46 0x15bc18c87730efe 0xf4c1e885c70b9a) (w 0x2f2c1bd8797077e 0x1a745aa849b094a 0x144c44c85b31182 0xebc0ac8073002a)) (q (w 0xb9c3c340158312 0x1ce44c81190242 0x1e1c5e5840f0f2d 0x13120acc77f1132) (w 0x116c202815911fe 0x35447586170d26 0x1d14399877f00e6 0x1244250849b06f6))) (q (q (w 0x11c40be81831182 0x1ce34e80150a42 0x20b44e78b59155d 0x101456a87970afe) (w 0x23ac30a883d096e 0x230426688990efe 0x1e5a0acc7330f0e 0x101456a818994fe)) (q (w 0x56406a87650d8a 0x1ccc09085130efe 0x1d143c380530306 0x13e427e88c106f6) (w 0x133434e84e709ea 0x2b2c00a889900e6 0x14e365854e802b 0x1ce0fc81f30611))))) (q (q (q (q (w 0x2b4a0acc30f0b99 0x1f144c841f3855a 0xb1603e816e857f 0x642172c0770f85) (w 0x543e14191926a 0xd8608c890885db 0x132a176c07705d9 0x28743b045138776)) (q (w 0x168c49945c58e82 0x157c42887008b47 0x1fc5be816c8d23 0x11f406a845a8d2b) (w 0x191633586448d3b 0x117a335c4d712b9 0xd24545445f8d2e 0x1a9600a87048d3f))) (q (q (w 0xd62362ca710dfd 0x4844d946d982fe 0x1b7600a881a8db7 0x145a36fc57b02dd) (w 0xd0418a474189a6 0x1ff644087028fef 0x2ffa441ca3b140d 0xde44bb48998502)) (q (w 0x2fc13344eb89d6 0x17b613785ec9183 0x14842e58589028d 0x236e158860c919f) (w 0x2a82479c1991751 0xa3c5c4495d973e 0x12fc05e8428851f 0x47c3f749738886)))) (q (q (q (w 0x26461e083b292ef 0x11c00781db10c9 0x17e4484816f0612 0x76e37f88090e0a) (w 0x2840b68b5d020d 0x1bfa050c417014e 0x137441944179012 0x18c440744dd8bae)) (q (w 0xc7c36e451f8a3e 0x27ec382431f86ba 0x7d413b88648c63 0x27408381bb001a) (w 0x360b8810906ce 0x2761f983f51055 0x11f42738bd51029 0x2f320ddc7990baa))) (q (q (w 0xfce00a8277830e 0x139c3c38bd50971 0x237c29043f5899a 0xe5c24086228dbb) (w 0x61439987990903 0x20561e0878f002a 0x884045867d0211 0xaac3ab467d8fb6)) (q (w 0x223406680d30cba 0x240a0867d114a 0x139c2648a41098a 0xebc40a83b10f0e) (w 0x185430b80510c0e 0x10408e806702de 0x1ccc2ea874507e2 0x5fc0c3871d030a)))))))))) (q (q (q (q (q (w 0x5063c783f3002a 0x28e40c982ad1509 0x8840458229044a 0x2f5427384c88fb7) (w 0x1f6c3f748df8232 0x147436e47db8c0e 0xb3c30485cb11c6 0x8ec12782a50aae)) (q (w 0xc2418583190646 0x1dfc3ab87db0eca 0xfc406680d501a6 0x1c740c287330e8a) (w 0x185c30a8809030e 0x5fc1d788df02de 0xc9c0b9424f8c76 0x1b7433e87648dbb))) (q (q (w 0x218c47c82c30326 0x1e643a285ef049e 0x61c38e81850e66 0x5bc30986050782) (w 0x93e0bf83af11be 0x33c082808b0fdd 0x5bc30986050182 0x1d9418c8172819f)) (q (w 0x1fbc1108a3906de 0x19f64318173855a 0x1d14067824f01a2 0x61c38e81850e66) (w 0x5bc30986050782 0x12040bf83af11be 0x1ccc3cc85d50782 0x1e3c1f98015030a)))) (q (q (q (w 0x5cc084424f8282 0x185c30380d1005a 0xf242a240d182de 0x185c303867c8213) (w 0x7d4046417382de 0x4040c98069029e 0x1a616582c301fe 0x42c06182250325)) (q (w 0x1a43f782290116 0x3442f7810902e6 0xfd42908471019e 0x20f436186070c02) (w 0x185430b86190c1e 0x17543a283f102de 0x1c740c287330f32 0xfcc00a817f030e))) (q (q (w 0x131c32e831280d3 0x2a6c2738343111a 0x1a2045c11917aa 0x17540458141049e) (w 0x1a63c7801502fe 0x21e40b587d70ead 0x1e644f586c70476 0x2360eb85cb180e)) (q (w 0x234067c343180d 0x20f41f883f50a42 0x1ccc045816f0c2a 0x52068c17f030a) (w 0x2bfc59640cf819e 0x175448c8c0701ff 0x218a080c01506de 0x1d1415e80d3102a))))) (q (w 0x22c0b786170c0e 0x1e6403480d10782 0x61c38e81850e66 0x541f985d502fe) (w 0x1098f1e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116993321895460961),(6,435608955239042172246866967672462227193866),(10,1572993),(14,106115154051169),(23,46524764912514075155380629188968103953),(26,62870636635062723996123271),(30,9335043359741414219832),(33,626472924070831977511016300697),(40,126033247002113479417102347),(41,1747464832456163372),(47,1094478076094898315),(52,1116963632530989098),(54,76171514204242622538997910),(57,1414190210337841178),(69,9335169517712632414235),(70,42041865949038878727419364611104907278),(72,166038738354190),(73,130304007536784),(74,106115422937269),(77,136352395354240),(78,1747449987371507729),(80,6855736722962762919847370011394073),(85,28110587807869520008265734),(89,134702188167317),(103,139100905545771),(104,626472621581122598540356706318),(113,1139544310817661106),(123,117659959230615),(124,12618090910408166268998),(127,626472620216036572120250482865),(128,74960337620641670038036523),(132,9150166077693862797322),(135,8154447284910452949134),(138,8117544776917985763467),(145,9335174017465378832498),(146,123153423212631),(152,27202970889757340920266758),(162,119859250954395),(163,15101231313),(164,119859250946183),(172,9335115471767922434203),(174,121508115734677),(176,117657945514073),(177,330790021593561598422757692982840100274315),(178,1139531116342124698),(182,19193348118),(183,19193348110),(184,19193315342),(196,139104932741234),(200,554660008826812765283191709832),(201,222104838832168),(208,234211372496470026),(219,103916265373864),(221,614086269717065452286873485337),(226,76471457997153916479946886),(232,136905573990569),(237,38687840102697946738540562),(248,1950129011758071822),(249,1121514518809747513),(258,10537345040),(262,8744666513181148037259),(268,1360118426768850985),(281,105565532856492),(283,12886352016),(284,986402681362366606),(294,17531416866987303042629638),(300,136905506644149),(304,1094478076094660755),(305,950361788171845811),(308,1666470417237164082),(314,15717659162145441464860687),(315,15101075471),(319,70372704010266),(323,23092294500366),(324,1139534415615680711),(327,891425031573989269032053137448),(351,70373106712624),(354,19193348113),(368,106115288629401),(370,9597616150),(371,139102919434394),(374,12886073366),(376,1116998273120780440),(378,1116994424628682904),(383,11142108172536653242382),(399,35738087718941),(402,11585118260682304167978),(412,37478951172067865624117276),(422,136354475982937),(424,1414199006430904349),(427,76473560966526660678877340),(432,10402922518),(441,220457719136328),(451,936859786657513607),(452,76473708765680674818171053),(463,74961665925842512922214550),(469,128103306305670),(476,9335146996416430424203),(481,199018182058061),(486,4722659249833994698790),(487,1121520016703283335),(497,9298280542512569057480),(501,138550948364331),(505,15100551183),(506,12766286433422624915530),(516,14942254558507151458323),(522,7895909108658951888924),(523,2580608),(526,5050921698178590426483416756330647),(540,7627107077052457967525339045756980),(542,1396215948163686450),(543,130568268577384601418874900),(548,75264635291046463315312792),(549,9298280542510085734567),(555,4722803382617142648891),(556,1540279456911474758),(557,1540279456911474710),(558,1540279456911376406),(559,1932092074401251350),(567,9335174027360647741624),(577,38690238436157450175053884),(579,76471679376112044857458838),(580,123709622509772),(581,136903762043084),(582,119311441690777),(583,1013431426891849943),(587,3579082729848245289008),(590,1013430876397731993),(593,136904298930380),(596,1117015867454570701),(598,1103514962096447634),(600,757653760826863226768471777298),(601,1666395090153300018),(602,1558296054712647754),(603,1558296054712647706),(604,1558296054712582170),(605,1292583126337929242),(608,8154375214670621786268),(618,4722803382067185033238),(622,68725986951197),(624,37480131907821365445066780),(629,139104932815061),(632,121510733349021),(635,1013428677374443677),(637,11806492703664504217625),(639,139103053611165),(641,995409880146993294),(645,563013731606028348),(646,4722803382616403951638),(647,1121529362753708233),(648,1089990971020722311),(649,120410617364619),(651,1585337444088905816),(652,1585337444088905808),(653,70375254458448),(655,9335097460120473878664),(684,16308953235),(699,986399382491603083),(700,36272091640008663909163026),(701,117657408552975),(702,921139219441970303187357696050),(705,1121529912375025817),(706,1139534415280079048),(707,9150593984536695742522),(712,106114953126033),(713,1135043461848137906),(715,38690238458675448378826812),(717,4575283464424284061736),(721,9187582058721449492648),(732,63140926257734053179022696360545189960),(738,1288149352678916118),(743,12765583798204147130397),(744,94907539848284712645083162),(745,3539072),(746,16913465473),(750,846816880412436791966988501014),(752,14905550244087023272000),(753,213856219643910),(754,9298167940976341516444),(755,216055242899462),(756,2398310943702107897862),(757,213308745809960),(758,34456636623030742931537938),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,3449143),(763,396364600662237198),(764,3514655),(765,3547451),(766,100065222123536),(767,216057524879400),(768,3481873),(769,9297996736012726501434),(771,3449113),(772,9150688575523980214422),(773,3547417),(774,34456525915544701768908806),(775,3416349),(776,190221619183627),(777,3383583),(781,1121530462063755417),(782,3547423),(783,181972664418344),(784,220455571390504),(785,432391749152374856),(786,14757976291497346859072),(787,3187015),(788,120960977158283),(789,70374851321870),(791,2029367054480517152790),(792,576509136654090262),(794,3547439),(795,34456378341592113233592338),(798,3350835),(800,1089991520709730443),(801,540495181162938423),(802,20871069718),(803,3547447),(805,3383611),(806,576493741612089370),(810,842273745699758214),(811,120410147537030),(812,14314966166514163875880),(814,136355885244595),(816,4464634531777360658488),(817,4722659249833994665998),(819,3547457),(820,3219787),(821,8458366497383761163933457907425306),(822,3252563),(823,218258695880776),(824,3318091),(825,222656742391880),(826,1837521980254421017),(827,3318097),(829,3187019),(832,157236001693722),(836,990912324880711814),(837,14352080346988189212690),(838,68725987041368),(839,68725987041360),(840,576524531696156722),(841,3449175),(842,1752057488901095439),(843,3514711),(845,4612208486017445404701),(846,1540297598853333017),(847,1139531665762640045),(848,1139547609016713330),(849,3514715),(850,3506368),(851,1139513522008572042),(852,1099011914372661460),(854,103366643605651),(855,38690090862204860565749816),(856,3514721),(857,111060204527687),(859,3449191),(860,3481959),(863,1139544861982597307),(865,3416427),(866,576524531696025650),(872,103366643826860),(873,101711335661628),(874,102816753819802),(875,3416435),(876,76170628539853451719770284),(877,1288079524898250777),(879,1288147150836514842),(883,76472601740338977031028882),(885,1585337444088873040),(886,14161502355),(888,968376736503980166),(889,391843957598208026),(891,1013431425482055822),(892,282266651374322594358569009170),(893,981886983817609243),(894,9335038892432046579850),(895,3408000),(896,3440768),(897,3473536),(898,3506304),(899,70374582861849),(900,118207567044691),(901,1414166021082071069),(915,117659959230487),(918,50032141623313),(927,9334894775043940892811),(928,12987084357369814802520),(933,1135030266030686301),(936,199027511091242),(943,36574323099427467715772460),(947,1139544311488749772),(957,1139547611231355047),(976,1139544861982433421),(977,16308723859),(978,14832836817),(979,2629919),(980,4722659249834464329753),(981,14228791441),(982,136354475475033),(983,157236270161942),(984,86447346669393527331102742),(985,94017909022854),(986,391843957598208014),(987,4722659247634971279374),(988,3449209),(989,1008908577555570715),(990,626472622208433567911351058582),(991,396364600662482970),(992,76171514204247570609791144),(993,8590114830),(994,3383424),(995,576527279736946744),(996,4722803380417380696086),(997,3099395317540793450536),(998,576527280542253112),(999,70376462270502),(1000,34759827421229969580310534),(1001,1094475876802961555),(1002,166029947174954),(1003,1094478076094898346),(1004,119857237205085),(1006,105563585749051),(1007,8929061902373466046632),(1008,968386083359498375),(1009,157236270161934),(1010,71333707753763123043098763),(1011,1094477525801844870),(1012,11437526296992653131814),(1013,1135043461848178866),(1014,109962371203209),(1015,26391097851918),(1016,1288082823433101326),(1017,837771247731761298),(1018,139104596893867),(1019,869297543829495962),(1020,252231818252861462),(1021,26390829383694),(1022,2973824),(1023,4722659249833994534926),(1024,7084400972809869197339),(1025,1139516821147566234),(1026,9298276039460415529095),(1027,38689205310399632647012378),(1028,3416379),(1029,2580767),(1030,123709890978001),(1031,139103322218696),(1032,3481903),(1033,4243161012903637884942),(1035,1121515067961442473),(1036,70373106745400),(1037,70373106745392),(1038,2482304),(1039,70372435558414),(1040,139103053766856),(1041,9150593984536427307062),(1042,3416445),(1043,9187573042176412975271),(1044,1121530459983323305),(1045,213310893555784),(1046,1139547611231617208),(1047,869297544769192109),(1048,1139516821147631770),(1049,70375254491216),(1050,70375254491224),(1051,18136064257745605194104854),(1052,139104933011634),(1053,103366643630131),(1054,3416411),(1055,1139547611231748312),(1056,1134992872366907451),(1057,931007081019916737689854935096),(1058,1008926173768187931),(1059,16644833409),(1060,1292601816491728922),(1061,8966104026351018393747),(1062,139104597016748),(1063,68723839295536),(1064,3449203),(1065,1418697662014439474),(1066,8265127736155013578896),(1067,76171514204243722117767348),(1068,68725584175163),(1069,103366643761203),(1070,213858971246598),(1071,2029367051181713702926),(1072,102816283836554),(1073,5679292589441038684265956960772106),(1074,1918659564040838266886),(1075,234210822807764998),(1076,166030215528462),(1077,4722659249833994698766),(1078,70372435509262),(1079,1116976274834137143),(1080,136351925076011),(1081,233649912233998),(1082,196819158614071),(1083,1396182408629657622),(1084,1117027414004408500),(1085,139104597016753),(1086,123154966773775),(1087,990912328639144083),(1088,3481963),(1089,136905506857129),(1090,1103514963975757970),(1091,199019322753066),(1092,70372771192882),(1093,34457559077345613054541842),(1094,1139544860908855483),(1095,9664208945),(1096,76171514204269011489185972),(1097,1013428127752880278),(1098,123709488177302),(1099,1094495120404332698),(1100,139101174407347),(1101,9335142492817742848157),(1102,9335174031209542385815),(1103,7084252354570109820987),(1104,118211594215559),(1105,995413729243398294),(1106,114362766647431),(1107,972895731106144403),(1108,120410617782426),(1109,120410751983816),(1110,121504625598544),(1111,118211594076295),(1112,1094495120403939478),(1113,157234122432534),(1114,1116998273120706712),(1115,121510196502728),(1116,9298280542513307254996),(1117,123709890977992),(1118,113643749955257344492765209),(1119,123709823844564),(1120,1089987120515678387),(1121,1008927827197239452),(1122,136905573990600),(1123,9335038907827155951770),(1124,100617260548230),(1125,118761685926097),(1126,17833685210871661313736710),(1127,9335174021314072215740),(1128,1094477526070509718),(1129,13356040359),(1130,1094477526070542490),(1131,869297544030929050),(1132,9335169527061367455961),(1133,2312338313090069833496874815930374),(1134,1094495120471548054),(1136,133605361361050),(1137,1139544861244612796),(1138,100065222246415),(1139,8154384215269987958920),(1140,576514084724989977),(1141,157236001456153),(1142,133604757168311),(1143,1288079527045947421),(1144,12953296920),(1145,139104932561077),(1146,576511335945879578),(1147,563003285842837578),(1149,1292566082363932698),(1150,3210003717241516040217),(1151,1121520016971997387),(1152,16309199026),(1153,916185041101049062167285293083),(1154,436896997308579865),(1155,134156727574711),(1156,8590147606),(1157,66524816007216),(1158,130304208887976),(1159,1292565532004139034),(1160,11879637126),(1161,576493741612023834),(1162,563016481593065532),(1163,70374851567638),(1164,1139516820879220880),(1165,73450139590323267307716747),(1166,139104597278924),(1167,576529479565672540),(1168,11879669898),(1169,576493191252230170),(1170,576491542320398358),(1171,4722911466257004249113),(1172,1013394038395584646),(1173,7121262953905865769094),(1174,109413756493959),(1175,1121530462735098056),(1176,1121520017039089872),(1177,101167352135848),(1178,4543774792309250173201555955736712),(1179,8043744272227918307342),(1180,7969961829223347151000),(1181,37481017459623294560436276),(1182,9150269686874108518416),(1183,1396163716999209010),(1184,117657945710681),(1185,1139547611231781084),(1186,172629432950834),(1187,101167352135857),(1188,15638003879),(1189,1139531114798727325),(1190,1135043461848400082),(1191,986403780672577675),(1192,120960977617105),(1193,8965964399369407144070),(1194,869297544366366874),(1195,101167352135815),(1196,1288149352678817814),(1197,134706416558269),(1198,9335169527061367193785),(1199,1288079527045734425),(1200,1139540462862344379),(1201,1094477526070378630),(1202,1013430877136027858),(1203,4206100871776380796943),(1204,1094477526070411402),(1205,10552627601128924774514),(1206,9187347847351838892209),(1207,1490983),(1208,544983389170769934),(1209,121510397894811),(1210,1666430276203339874),(1211,265738769112735758),(1212,120960977551387),(1213,16913268865),(1214,76473708774670279739097240),(1215,1558314196654506013),(1216,562985691509047338),(1217,199019323031626),(1218,1639378441399263276),(1219,8929206035155875692742),(1220,76171514204247570341306537),(1221,8929066404872709161106),(1222,4612122915974116933661),(1223,1396214294534086678),(1224,1486237360491945994),(1226,11879669915),(1227,846779546229678251),(1228,118761684885527),(1230,4206132398073284059151),(1231,1094477526137757862),(1232,1121502422705299632),(1233,576524531696156754),(1234,136903761952921),(1235,842273747645841542),(1236,11806492736650255753272),(1237,1139540462862344349),(1238,9335173998771600531624),(1239,1139547609687875765),(1240,8929070911221921120426),(1241,157233853972505),(1242,1288149350664855566),(1243,1288061932712206361),(1244,66526963761232),(1245,1121523865061089449),(1246,9298280542512233480392),(1247,133605361115283),(1248,139104597278893),(1249,4722929465262350942250),(1250,130306826453197),(1251,9335174031209341059223),(1252,1441220608355999797),(1253,986403230916870298),(1254,1094478076094898330),(1256,869297544769175725),(1257,1288147153655660696),(1258,1139547611231355057),(1259,70376462303274),(1260,70371965747238),(1261,139104932790485),(1262,576496490189602833),(1263,1139547609688015048),(1264,1089992070801309901),(1265,252231819058159630),(1266,1089990971088363721),(1267,30239791169550),(1268,1612355193629237289),(1269,1139516821147631786),(1270,157236001693710),(1271,6368958884011645846577117779017768),(1272,851282596369686674),(1273,121510599155912),(1274,29058351126),(1275,1094493471136735379),(1276,136905506857170),(1278,1666430276136091730),(1279,1089990971155439762),(1280,111834825765780588316999730),(1281,9335169527058145902764),(1282,12618090910408166268950),(1284,1094493471136882835),(1285,1094495120471548105),(1286,15101075484),(1287,1139547609419415733),(1288,1121523865128444088),(1289,1292583676697788442),(1290,1950089428668301334),(1291,75264561508571018922795192),(1292,136904298930385),(1293,8117553796211801292946),(1295,1135041812513890484),(1296,65289927305000958932992152),(1297,626472924439766858985140256938),(1298,116008611299462),(1299,13283268113554750586920),(1300,118761685704839),(1301,57128644878783260614418486),(1302,1121515066753458342),(1303,21542158350),(1304,157234122432526),(1305,213309618290737),(1306,222105711312945),(1307,102816485294234),(1308,1139516821147680944),(1309,16309231829),(1310,26391097819153),(1311,981904030141407378),(1313,28723388481),(1314,103366643761299),(1315,117657945956491),(1316,1414234190802927642),(1317,968388282651123847),(1318,1139531116342476954),(1319,130872972157224903070056462),(1320,118209782145162),(1321,1103514961828012178),(1322,1121514516997415062),(1323,66196252698791761784455307),(1324,9298023808193931870364),(1325,9298023808193931911324),(1326,98416425255046),(1327,1094490170655686802),(1328,14020102025498824507437),(1329,133605361377458),(1330,2351232),(1331,8966104026351219949714),(1332,118211795402887),(1333,1896045683048497174),(1334,8929061901821495361670),(1335,76473561110659443088392348),(1337,1044953873759264896),(1338,11437499272096421175334),(1339,128107534688406),(1340,133055739748507),(1341,842273747041968275),(1342,4722884447410435317786),(1343,139104933011666),(1344,15827824379233628250182),(1345,15906472113),(1347,1089992620221554834),(1348,1062225701984066208323351543830),(1350,128107467563142),(1351,119311374540934),(1352,203417436708914),(1353,1139547611231379639),(1354,12765664862997775466522),(1355,123157516910631),(1356,1540279456911474743),(1357,12483526683),(1358,15906472107),(1359,11806461196059701379097),(1360,9335169527061367193780),(1361,102816283992218),(1362,76473487157030168680571050),(1363,139104596877450),(1364,9298140877039728304143),(1365,9150566928848098377817),(1368,1139547611231781052),(1369,7969961829223346929810),(1370,1135028616763613340),(1371,1139540462124204220),(1372,136905573728423),(1374,53332488683585),(1375,9335174003719671251113),(1376,990912328639144093),(1377,199018853187643),(1378,9187347846252058771629),(1379,1121523865061171383),(1380,1117015867252736089),(1382,134704335896755),(1383,75263602232830543892242582),(1384,8929061902373466046630),(1385,1121514518809747640),(1387,9298167934925336166493),(1388,918845935957803149),(1389,9150404794861318774800),(1392,102265051635847),(1393,120406858768467),(1394,196820299743270),(1395,74960522106096258035064984),(1399,101167351849095),(1401,1008927822968979600),(1402,846779545692528779),(1403,9335115474518849102011),(1405,9298276039460415545527),(1407,1094477526137757873),(1408,102266795638827),(1410,1135041812513841332),(1411,138554706436213),(1412,1121520017039032524),(1413,8043694750228364476572),(1414,12618090910408166268953),(1418,1094495120471548039),(1419,990912328102273181),(1420,6899906535768945041562),(1421,7121285486199533084817),(1423,1094477526137757831),(1424,6899911046515666509959),(1425,76473708765672976156090523),(1427,136903225057464),(1428,9187491977930661314694),(1429,623997043402050974995499638963),(1431,9298280542513306992820),(1433,119857236893723),(1435,172627352576050),(1436,1139547611231748280),(1439,963872585039691799),(1440,136351656640551),(1441,96722330359104077384130620),(1442,1396163716999208998),(1445,6899911046515666395271),(1446,1121502422369714342),(1447,1292601818639646749),(1448,27179237391),(1450,12886081585),(1457,1824026575072108616),(1459,828762947891437703),(1460,111832575132382713950920786),(1461,11289920815357093109783),(1462,10330856755609085313032),(1463,233653469462570),(1464,1121530462734844057),(1467,1094494570581213330),(1468,1013427576856035351),(1469,1121529912375124149),(1470,213858702778378),(1471,139102986346675),(1472,1139547611231649980),(1474,166030215610406),(1475,166030215667760),(1476,13283268087714750464038),(1477,93702893101279751723859995),(1479,1013427576855248911),(1482,1139544860841803964),(1485,9298280542510085726375),(1487,139104060121269),(1488,203417369329714),(1490,139104932503731),(1494,108203288515468355166339110),(1495,103916131229862),(1496,292762566369886223),(1498,9150404801458388541468),(1500,6899906535768945041547),(1501,76169411027718040785748122),(1503,85771570872335),(1504,9150233632238566301712),(1505,869297544769151130),(1506,35063091929836597465554958),(1507,9298262516566905512115),(1510,1179663),(1512,138548934615101),(1513,981870491076804751),(1514,14631010331),(1521,119857237680263),(1522,11807051200050707832888),(1523,8707655931444491026493),(1524,837769592356388891),(1525,1139547609419653304),(1527,1139540462795194525),(1528,950362888019001491),(1529,93698687838172068329078806),(1532,98967926169768),(1533,196820299743287),(1535,139104597057717),(1537,11585690321747621150840),(1539,1523755),(1540,12148154512),(1545,102264245534735),(1547,9298275991627162722397),(1549,65894131933376787627720839),(1550,9298122867041077305433),(1552,10552222236475899723791),(1555,15638143144),(1556,626472924476799973564548980888),(1560,4243161012903637884945),(1561,623987671570221458649149792281),(1562,8965959893569615552647),(1565,1135026965348057115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a40eb89eb180d 0x1ef20a0c0150baa 0x301c44a87d7101e 0x11f4431414f83ae) (w 0xa740a7877f01aa 0x50408082cf055a 0x33c1e081090eae 0x185c303806901a2)) (q (w 0x17541f9808b02de 0x1d140c287330f32 0x540c3871d02fe 0x7743b240cf8f1e) (w 0xfd4290808d0686 0x20f403480cf009e 0x1754045816f0c2a 0x1ccc0bf83f307e2))) (q (q (w 0x13e00a878f030a 0x1a6062843302a1 0x5bc30a81e100a1 0xfcc0c3871d00ce) (w 0x540bf8745023a 0x30241b740518f1e 0xe5c1c885f68117 0xfc41df8b08811b)) (q (w 0x116c0448068819f 0x19cc0628475020a 0x1dfc06a808d019e 0x1e6c2f083f51262) (w 0x61c38e835d07e2 0x614399817f0e8a 0x20f4307804f0b2a 0x185c34986070c2a)))) (q (q (q (w 0x1e3c00a83f302de 0x11c406a810481a3 0x40649885210efe 0x42606a84750209) (w 0x10fc085840503e5 0x42e30b86070c3a 0x2b4c23582ad16d9 0x12fc5b487968283)) (q (w 0x42c21881410842 0x147445d81090efe 0xcac2da87650202 0x54c3c380890632) (w 0x137c06284b902a2 0x1d140c3871d07e2 0x183c0c2873302fe 0x181c30a86d7107a))) (q (q (w 0x541f9816f0c2e 0x1e3c02780d10c46 0x22ec25c87868203 0x2343bf8931099a) (w 0x185441e83f1071e 0x260c3cb410b82de 0xa6c3ab41419416 0xc443cb823b0fae)) (q (w 0x15040d081d70a46 0x5043bf80d50a8a 0xcac19b88bb0eca 0x1e1c06180c10632) (w 0x128c25c815102aa 0xf1c1e583c9019e 0x3440858101077e 0x183c41e86c30bea))))) (q (q (q (q (w 0xfcc0b786150c2e 0x614399817f0e8a 0x14402780150f1e 0xcf440b819a8187) (w 0x34618a88d706d2 0x33406a88950efd 0x1514364861d02e2 0x61439980d103ae)) (q (w 0xf2406784a31176 0x31408440cf877e 0x1a1c2f1866f005a 0x181c1fb802d8d06) (w 0x35404681710c2e 0x61439981870e3a 0x33c3a2811b00a2 0x2f541f9804f0232))) (q (q (w 0x1e3c0bf80c31536 0xcdc2f54051802a 0x22c445c40cf866a 0x221c3cb410194ee) (w 0x5c430a86c31416 0x3440eb8101019a 0x124427388bb09c6 0x2a6c028877f1262)) (q (w 0xfc4061811917aa 0x1e3c00a817f07e6 0x19a43424051809e 0xe3c1e0899107ee) (w 0x2f5408e84c91176 0x5fc3a281190242 0x1441d780150f1e 0x34625789908187)))) (q (q (q (w 0x12dc2bf84050acd 0x13340bf8787156a 0x5bc30a883d01a2 0xfc4290801507e6) (w 0xdcc31241098942 0x2ad425b85b30816 0x4243cb80d10f0e 0xf042ca817f06ba)) (q (w 0x5bc30a883d00a2 0xe3c00a83f30186 0x12841f88521099a 0x25fa068c78f009e) (w 0x19dc01685e10822 0x541ae808d07ee 0x10c40448104805b 0x33a044c0c500d2))) (q (q (w 0x6d406085c10d16 0x149443181050a76 0xe641cb839b0a52 0xdf406680890c46) (w 0x10142ab846908d6 0x15bc25b879b07c6 0x124449784cd101e 0x2644016877f1262)) (q (w 0x1d140c3871d07e2 0x16540c2873302fe 0x183c02883c1009e 0x181c30a8825107a) (w 0x30c0b786170d6e 0x3443c7801507e6 0x17040da80ce805b 0x1e1c25b853b0142)))))) (q (q (q (q (q (w 0xf8c45d856f0aae 0x24c4248892f099a 0x23429485250efe 0xdc41cc83970722) (w 0x1a0c2d983f7071e 0x19c433d866d0bc2 0x1d141ae83f10cfe 0x16540c2873302fe)) (q (w 0x20f402883c1009e 0x185c35b8615104a 0x541f980c302de 0xec43c340898f1e) (w 0x314311838f1176 0x1ccc49884cd02a2 0x183c1e0804f030a 0xfcc061816f0c2a))) (q (q (w 0x1c740bf874500ce 0x61c1f88089005a 0x13e028878f002a 0x188c034847508b5) (w 0x13c3bf80d5011a 0x1441e081850e66 0x185c34986150c1e 0x19c1f980c302de)) (q (w 0x5fc3a28089005a 0x1e3c00a81870e3a 0x13e1a4819a805b 0x4dc0044051868a) (w 0xb6c0cd40678266 0x341b1406985a2 0x22600a8908801b 0x151a046c0150dfd)))) (q (q (q (w 0xae43ae40a18ffa 0x4bc3b240c18ed2 0x91c49140c38f0e 0x33e5a786da818b) (w 0x1f8a068c80b06a1 0xc6c2f5410594ca 0x4260b48b7d060e 0x2424492885d0cb1)) (q (w 0x174c2fd88cd0212 0xd8a084c35d002a 0x6cc0dc829505f6 0x99a085c35d002a) (w 0xc4c49081e9158a 0x34c48b411d862a 0xe601c81168283 0x2f4a0a7c34b17dd))) (q (q (w 0x179426541518176 0x299445941538992 0xa9411d864c82ab 0x5ce23183e282d7) (w 0x7762488b7101e9 0x61407a83e91261 0x25ec3e141f3803e 0x1dc06681f3044b)) (q (w 0x73429a8a3907c6 0x2b1c14e825b04ba 0x2c6c57a808683e7 0x66c4e8833f03f6) (w 0x7c12981f3049f 0x94c12741f3853a 0x200a127c29d003e 0x2c6c3d9808700b6))))) (q (q (q (q (w 0x7741124087957e 0x3341298087143e 0x7cc127829d00ee 0x21e12e825b003e) (w 0x5403b80cd0f85 0xea459541f3810e 0x974597853906ee 0x148c348422584a6)) (q (w 0xb0e1b08314849f 0x28e408e8b1b10a9 0x94c12d825d0686 0xb3e5e384488597) (w 0x16aa168c3190a15 0xb6e582842b0882 0x2b044bd801d0319 0x97412d825305b6))) (q (q (w 0x269c07480f1059e 0x226c0c642cf853a 0xa7412e82cf0596 0xb2e4d380f101d2) (w 0x1a4c41a8ae308b5 0xb2c3c742cf8e02 0x540b086ea8597 0x224400876e866b)) (q (w 0xc6404b8b5506ca 0x14e42d985cd039a 0xf5425585af137a 0xdd41bc83d107a6) (w 0xcd41f883ef077a 0x1c1435885d30cce 0xb2c0748019002a 0x269c57780f1004a)))) (q (q (q (w 0xcd612e80cd053a 0x103c38088511741 0xcd43c8877d0f0a 0x97416580f10476) (w 0x29f219ac9a7002a 0x1e443be8785108a 0x25ec1a0801d0e96 0xcde12e8a3906de)) (q (w 0x185423886d71401 0x103c03e81711026 0x1df439887850e36 0x30c438e43518f22) (w 0x1ccc3c3877f02c2 0xcdc58d83510f2e 0x97416580cd0476 0x269c19a80e901e2))) (q (q (w 0xf4c54142cb853a 0x1c6219ac5cd098a 0x1f45c7896b140a 0x1c043e1861d0d26) (w 0xfcc49b43378ba6 0x30cc39b43518f2e 0xcdc1a8879f0f06 0x2f1219bc18708e2)) (q (w 0x1e5c3bf874504ee 0x16ac2b7878706a3 0x131a19bc341066e 0xc3c29a83371176) (w 0xdbc0cd889105b6 0x33411d8ac51472 0x94c14e80e901e2 0x9744d382cb04b6))))))) (q (q (q (q (q (q (w 0x9744c4822485b7 0xcd219bc2db053a 0xcdc47184e7110a 0x3c412e82cb04b6) (w 0xcd616d896d134e 0x5fc19a81430239 0x96c12e82db12da 0xb0a08ec2cb04a6)) (q (w 0x7340cd8bf90406 0x2cbc08e8015019a 0x80e129829d04ba 0x5f4161c3d515b1) (w 0x89404b83ef032a 0x1f0c03e871d0806 0x6414e8aef019a 0x47400a82cb004a))) (q (q (w 0x7fc0f442db934e 0x80c16d4335812e 0x51c50c89da8407 0x139c27c83bc85b7) (w 0x1dd42ee876c866f 0x66c0ea82211036 0x1a4c18c83490b42 0xf4c38085cd0b8e)) (q (w 0x148423884a311fe 0x5416d83ef066e 0xdc627c869e83ab 0x94c12e81d50405) (w 0x3c457782a1019a 0xa7416580250032 0x3d208ec9a7023a 0x1e220eac48b134a)))) (q (q (q (w 0x2a443a342039522 0x242436b82030242 0x1e3a101c015011a 0x223c40d42cb82c2) (w 0xe3e222842c86e7 0x77208ac5010229 0x2f441b24397943e 0xe3c2d5439b8ee6)) (q (w 0x126c5f543b193fe 0x7760ee85aa8793 0x1adc29285230f2d 0x1d2a1e5c37d0e02) (w 0x3d21f4c13f026e 0x61450b8b051196 0x54a1fac1dd1652 0x2424422865714ae))) (q (q (w 0xd041fa897b003a 0xc066830d061e 0x97412d811d010e 0x892043c253053a) (w 0x2cbc043836f039a 0x21e129829d04ba 0x44c46185390b5d 0x24c09f818b0b9a)) (q (w 0x28e439f8bf91772 0x4540c543418686 0x734563804303aa 0x28e40018341032a) (w 0x139c28740438686 0x61446780f5101e 0x28e458d80431652 0x96c12e80870686))))) (q (q (q (q (w 0xa7408e800304a6 0x1cfc3f286f68087 0x170c40785350742 0x16bc0a38a170a42) (w 0xc0ee8b290792 0xe84281873e810f 0x80a08acb270a6a 0x16bc08a882109fe)) (q (w 0x80a08ac5ab0ade 0x15c03181670992 0x544848119062a 0xc09f868880af) (w 0xf9c0e6819083bb 0xeac4f289870a72 0x15a0c8c00301ea 0x4540ee8191021a))) (q (q (w 0x16ac2d7856f0b12 0x10c04380cd0476 0x47412e8253053a 0x11941c6405784b6) (w 0xfbc1ec8ab6810f 0x7541ba83b7010e 0x96c08e800300ae 0x1941ed83ee80af)) (q (w 0x7541ba83b7010e 0x77410140878006 0x21c2d5856f12b6 0xc34187834b019a) (w 0x474021823b00ae 0xb9412e825b053a 0x15e0218015019a 0x195c4a781730991)))) (q (q (q (w 0x436001813f0c82 0xe5c0ea83fd1269 0xf2c23441158006 0x2cbc29680ed022a) (w 0x80a08ac3b1002a 0x44c2d5856f02ea 0xc066811501ea 0x4545e687c2822b)) (q (w 0x73429a81d3021a 0x33412d823b044a 0xa745978015023a 0x15c12e804304a6) (w 0x2d5415f404383e6 0x66c16e806c80af 0x1b6021825304ba 0x1e02086c5db0d5d))) (q (q (w 0x28c208ac78b11d2 0x204c399411d94ca 0x5ce3cb877f0f0e 0x64600e88890ec5) (w 0x1db20b5c0cd02d5 0x74e395873d12be 0x66a0eac4d308ad 0xaa20eec1c30daa)) (q (w 0x2bbc37b41f3914a 0x1f0448888d312c2 0xb644e8819511ae 0x1d8c0aa87428407) (w 0x25620aac17b030e 0x2e426387050bf2 0x1e3c28e8b29016a 0x24cc0e38a7302aa)))))) (q (q (q (q (q (w 0x33400e809b05b2 0x552112c2a10046 0x21ea0aac0cd003a 0x77c51e42a18afe) (w 0x743b1871b061b 0x22ca187c9a10442 0xc3438740d181a2 0x1f43e1430d81a2)) (q (w 0x1c8a1a0c30d0e26 0xd021cbc3eb147a 0xe5c0bf823b019a 0x302456882a1061e) (w 0x33416c89a10442 0x8940aa809b169a 0x77c487816c82ab 0x8ec06687651536))) (q (q (w 0x55418c819102fe 0x89404d8b4d0476 0x26c2488ace82ab 0x17e4610821e8323) (w 0xc0c32886531022 0x8963bf81df1536 0x2684110881d1709 0x8ec0ce82250632)) (q (w 0xaa40c88185054a 0x26c0bf82d902aa 0x743c781870eca 0x113405780c682ab) (w 0x162c1a78a0f0516 0x240418086815f 0x3d42318a1b028a 0xfbc03b8172810f)))) (q (q (q (w 0x2a3c2638375077a 0x2d405c87ab0956 0x11c4043800701de 0x1dec4dd895b0b12) (w 0x66c0e381e71572 0x2bc2c8836f06a6 0x61c4bd817b0302 0xb645a682a50046)) (q (w 0x61c423408782aa 0x25ec16c89ac815f 0x5160aa80af030e 0x5ce1a9822f1341) (w 0x25ec0b981450335 0x5160aa80af030e 0x1dec2b78a910f2d 0x22cc06682a91572))) (q (q (w 0x194c32785f910a2 0x1d943a28a9b060e 0x61c4bd817b0476 0x8c41b78319010e) (w 0x55405782d9028a 0x2ca457082e6810f 0x271c44184ab06f6 0x20b408983a9113a)) (q (w 0x2ce40e6836f06aa 0xaa45a68ad1016e 0x62a0a2c2d5032e 0x1dfa0b9c1131652) (w 0x1ccc0b980ef11fa 0x5ce3a287650226 0xa9411d8853166d 0x15bc3cb852302e6))))) (q (q (q (q (w 0x26ec603831906aa 0x71c1b78ab90ef6 0x1d940a281ad0382 0xdba0a2c2d5010e) (w 0x6540cb81c10db2 0xc343b2417385aa 0xd644d08221072e 0x3340cb819502fe)) (q (w 0x5cc1548b4d0476 0x21c0a2815512f6 0x29241b7414585aa 0x1fbc30a82211012) (w 0x5fc3a28a9b1462 0x1d9438e81df00fa 0x55416a8145108e 0x147c2904145810e))) (q (q (w 0x11c4015814708ce 0x40c480856d0efe 0x27c29b869d020e 0xa342ab8637015a) (w 0x8ec0c287330f32 0x1040d0402b819a 0xf142a1409f94a2 0x101c2ad802f0a8e)) (q (w 0x27c3bf847d12e2 0x33401587970496 0x9bc11d819d0556 0xc24185821f055a) (w 0x181c349881106de 0x88411488090d86 0x1fbc30a86170c32 0x5fc3a28a9b1462)))) (q (q (q (w 0x1f460387990eca 0x175442381850e66 0x66c38e81ed06a6 0x21c0aa85d51232) (w 0x21240b7402b828a 0x5fc13b87451536 0x27e3b2897b0f36 0x1f7c1a989d51341)) (q (w 0x55404f89190336 0xac16c8145010e 0x2ce4613882c8057 0x162c5ff40878fbe) (w 0x1f449e857a813f 0x5160b589088207 0x1e4411d856f049d 0x268457f894710f6))) (q (q (w 0xd0c04d801d05b2 0x11bc28141558056 0x81c5e18aef12c2 0x121c0e088d3035e) (w 0xb644a380430552 0x211c01583431342 0x743c7415582aa 0x50a00ec15512f6)) (q (w 0x27342ac815589ce 0x794100895d0b9a 0x1dfc0dd873282d7 0x5ce0bf86f706fa) (w 0x5cc446856f06a1 0x5fc2ea878702a2 0xe244b241738476 0x2c8c449817309ce)))))))) (q (q (q (q (q (q (q (w 0x27ac3eb8803053a 0xb5c1a1817f02d6 0x246416a819b06e2 0x5ae04d85d5015e) (w 0x24640b580ff1471 0x26c2ea80af0686 0xaa204dc01d0056 0xb645a680af8086)) (q (w 0x5ae16c8b9a81ff 0x28e410381fb0405 0xb64021816b090e 0xac04d80ff003a) (w 0x1b441a1844a82d7 0xb640b5882f012a 0x256015809b01fe 0x2ca452380b510c1))) (q (q (w 0x20bc15288270922 0x3fc04a825d163e 0x7404d82d9030a 0x94468401d8056) (w 0x8461a4027804e 0x29ec0fe86ac8043 0x23540fe81dc8057 0x5bc3358614812b)) (q (w 0xd8c39e876f0ef2 0x7a204dc015145e 0x3fe0038a7b0056 0xa9415580951399) (w 0x3fc4b1409584ba 0x11ec4c640ff800a 0x1c5438687230e1e 0x2d542bd807d0e36)))) (q (q (q (w 0x5ac331877282d7 0xfbc3d5814716aa 0xb7c2368b770986 0xd241a388050b4a) (w 0x67407f80150632 0x9c4768901012a 0x15a4142819b0042 0x97415582a50386)) (q (w 0x2d540b587ee82e7 0x20143d5814705be 0x4ec26185cd07de 0x240408c8b7712e6) (w 0x84013825d11da 0x2f8a0c8c7d703ae 0x164c3f085cd0a02 0x28a421085a505ee))) (q (q (w 0x5cc3eb890d0322 0x70c04a80ff004e 0x15a414288ed0556 0x744b1825d054a) (w 0x543db8772812b 0x1eac0a38b5502d6 0x3c45f184c307de 0x240406680270042)) (q (w 0x21f20b5c8ed04ba 0x1eac0a383e90a1a 0x119c04d83ef07e2 0x3d409f806100b6) (w 0xab416f816b0012 0x24cc476890115f6 0xc6406680ff002a 0xd1c5dd8119032a))))) (q (q (q (q (w 0x740cc834904ba 0x65c0d78bae8137 0x246c07f800882d7 0x1ffa0b9c25d01fe) (w 0x2d5438d877100fa 0x41f787ab028e 0x38c4768a9308ce 0x4dc030805b06b6)) (q (w 0xc64066801d002a 0x5cc12e816b0136 0x5ce07f8009012a 0x267c16e800110f9) (w 0x64643583cd033a 0x2d540c88a3d0e29 0x119c1f787ab028e 0x646066801501ea))) (q (q (w 0x66c0c880ed02c5 0x17403188ed1202 0x5cc46a81d70012 0x26c18c80ff003a) (w 0x58e12e816b012a 0x198434c845b0f01 0x1c1c3b6416b93ea 0x51c564816b0e56)) (q (w 0x130c0cd83ef05ba 0x2ddc08c84050ade 0x25a447685691202 0x3fc12e801d002a) (w 0xab401080270006 0x3a40788283163e 0xc6404d8163163e 0x222010c095019a)))) (q (q (q (w 0x464013c0cd003a 0x8604a8021139a 0x187439988eb0efd 0x22600a81190ba6) (w 0x74189893305be 0x10142654095832a 0x275c3c38563075e 0x1c0442884b30a46)) (q (w 0x1e5c0eb823b002a 0xb7c04483150efe 0x1dd204dc021003a 0x233a0b1c015049e) (w 0x269401c416b8946 0x14d42d1403985be 0x64627789e082e7 0x15540d7c1991549))) (q (q (w 0x16245ca41bb953a 0x11e428b41c186ee 0x2be05782a283bb 0x29320f2c0070df9) (w 0x2ba0fec3770832 0x632101c1ad05ba 0x1d9a112c0970066 0x14378422986f2)) (q (w 0xa0e2ec89a8849f 0x216ac5d70e81 0x175c24142d78bb6 0xc0e002865485b3) (w 0x210a0ddc1bb0aa5 0x129420e430d8baa 0xd0600a839a861f 0x4021a7c5df0b2d)))))) (q (q (q (q (q (w 0x541b24101892a 0x165416b435186ba 0xe6074803885af 0x5ba1a9c0ed14a9) (w 0x1144f643598d2a 0x25cc2b541318262 0xe261a18313111a 0x32a1cbc4790219)) (q (w 0xaf408640cb82ae 0x55e1948a60821b 0xca6518811f11f5 0x274a1cdc0cd02e1) (w 0x2b3455c43a18bf2 0x307426e84148757 0x1bac5a143c98a36 0x194c32586b10cbe))) (q (q (w 0x8ac26984968797 0x1d8c3b587130ec2 0x66a1e5c3cb166e 0x34c49243cd96fe) (w 0x1d543988793057a 0x1ca4164876887cf 0x1cc40a0876287d3 0x5ba0a0c7850eaa)) (q (w 0x18321fac9b50df6 0xa6c14c83f784da 0x104606981708817 0x1e62060c0c10e99) (w 0x10763ab87730572 0x250a218c66717c9 0xa0a21fcb810416 0x1daa226c78b0572)))) (q (q (q (w 0xcce420873b0666 0x11a20a8c1510a05 0x20c0c742898512 0x132454384ca831f) (w 0x11d631386ba88df 0x11aa23ec3bb0aed 0x32c01c44818932 0x120e59986fa8197)) (q (w 0x742243ca1302d9 0x17e42e244978afe 0x12860ef89128937 0x66a25bcbe90ea5) (w 0x163c48e44dd892e 0xd8a26fc37506ee 0x5aa271c015083a 0x25420b5c34906e2))) (q (q (w 0x173410083110cba 0x5ac43c85210692 0x1e1a27cc1991382 0x14063bf87970966) (w 0x147e00e808d0dae 0x14de18885358476 0x13e41a485cd0402 0x13e4013860889f3)) (q (w 0x4644e0819902d6 0xd242e68201062a 0x5ae4288500804f 0x139c10083490a6d) (w 0x11940a844f9804e 0xdc427c88a30512 0xc5418884f5085a 0x139c1008349148a))))) (q (q (q (q (w 0x13d40a3802709fa 0x8ec0b54151804e 0xe3c14480950e02 0x5401384e70606) (w 0x2a842e484a3003a 0xdc41a4819902a2 0xe3c144809482d7 0x128c0b5802b0086)) (q (w 0x6640a88aa10b92 0x9c273834906e2 0x173427e8154804f 0x17c4e680ff0402) (w 0xae1a480270fae 0x10e0df81b50a4d 0x25ec3a2807d0239 0x20b424b81b6812b))) (q (q (w 0x56c537411d9702 0x2fc3f98315097e 0x15fc53f88390886 0x145417a8797087e) (w 0x14120a8c20b0402 0x172c2b38443097e 0x5ae379875482ab 0x15520dbc6c10a65)) (q (w 0x6fe2e389c107a6 0x2d5208ec43f0239 0xb7c5b3420b8806 0xdc623c89b88513) (w 0xeca232c01d0ee5 0xece1e281f90c3e 0x6d41d985230a85 0x18d410d89d90092)))) (q (q (q (w 0x9cc38188810ba6 0x104c0218866836b 0x14fc188823b0ac6 0x1c0c35c81b503ae) (w 0xafc13986ff0dae 0x7c20dac81b0632 0x12fe38f83b380fa 0x27f20dac5d3036a)) (q (w 0x75c43383110826 0x1ae429189d70086 0x12fc37f86d70e06 0x9cc36f85d30827) (w 0x6d440d8319057e 0x6d625781190dbe 0x75c10d84130af5 0x206c1398319062a))) (q (q (w 0x542e98635057e 0x6d423783af003a 0x1a942fc800b002a 0x223c010801d08ca) (w 0x8ac1d941b588ca 0x1e3c1a689b88457 0x100c1d9c3f10f32 0x10041fe882113be)) (q (w 0x45c16f8c168827 0x1dfc074803308f2 0x131458b84470792 0x1ac437584711066) (w 0xf2600e80150e0a 0xb7c08b84530b59 0xf22223c0e90066 0x1e3c1f887ab07ca))))))) (q (q (q (q (q (q (w 0x104c3c788ad0806 0x7400a83f10806 0x174c15684308793 0xdc3f680190552) (w 0x104e00e80150066 0x5c219ac9210669 0x1ccc4eb80d50426 0xebc1a087970efe)) (q (w 0xab438285f903e6 0x842e9866717ca 0x9a21a0c01d002a 0x2bc15184f58476) (w 0x5437f86d70046 0x9a227cc021003a 0xa4152823b1736 0xab427c83408053))) (q (q (w 0x174c333818317ca 0xf240be801d002a 0x2ba1a0c465036a 0xcd404d80370fda) (w 0x21840368b19068e 0x218201bc0850406 0x5437f86d709ea 0x840ba8037003a)) (q (w 0xde0da83c90276 0x1b61f7802503e5 0x148204dc2ad1259 0x63419b81bf10f2) (w 0xaa415180e904a6 0xf320dfc003003a 0xcde0108337004e 0xdec2298879022d)))) (q (q (q (w 0x13021a3c4df123a 0xcdc0c68347009e 0x6c499833504a6 0x740df81ad0046) (w 0x1b41da80210006 0x129c08b404f810a 0xcdc059837b031a 0x8c00d8ab909d6)) (q (w 0x13c10180af1266 0xed4010801d1136 0x2141e482ad00da 0x6e0018005036a) (w 0x104c0c680e90051 0x1b5c00d8341006e 0x54156809b0dfe 0x2142328021003a))) (q (q (w 0x6e0018005036a 0x5401b84310ba5 0xc232801b003a 0xcb45d84023800a) (w 0x1dfc3a280db02de 0x7fc18a811913ea 0x88418c822500ea 0x6c04282bf1032)) (q (w 0x64400184650792 0x174c38285f90046 0x6e010801d002a 0x6c4a58a9d029d) (w 0x6e01080230322 0x1484251855511b1 0xf2400d84e70056 0x6d401080230322))))) (q (q (q (q (w 0xe9c60d401b800a 0x15a011c00306ea 0xab4232801d002a 0x119411587168053) (w 0xde00e80150ba6 0x13e036801f03e5 0x54259822b0e31 0x1b5c2e98465006e)) (q (w 0x6c00e80150dfe 0x174c232888f097e 0xde010801d002a 0xa401b823b12ad) (w 0x1c1428d8a888053 0x1c34474871a806f 0xafa02bc7170e32 0x10ec3af406d911e))) (q (q (w 0xafc2ce879703ea 0x199c164859f153e 0xf1c3e286e90ba6 0x119408a851b106a) (w 0x1ccc00d801d002a 0x213203acac90f1e 0x167418c80270ade 0x1ba41648819061a)) (q (w 0x7400a80750f8a 0x2c3439a402788ca 0x1d63c0879d0f16 0x1a5c03a80270e65) (w 0x9e00e801b0d4a 0x8401389410f31 0xd9c1568b4a804f 0x174c33384650442)))) (q (q (q (w 0x1d6013801d002a 0x13c03a81fb1615 0xd9c40d82ad0632 0x174c33384650442) (w 0x5d400e80150036 0x13a03ac0270052 0xc52034c2c300d2 0x25c034820903fe)) (q (w 0x6c0ba8be300ea 0x9c01480850066 0xa401381830766 0x14e44d28446804f) (w 0xcd420083fd0f56 0xc0198203010a 0xc540ba81428067 0xcc0cd8b9b0692))) (q (q (w 0x2c7c05782a504a6 0xc00280e905be 0x9c10180290036 0x2c7c00d851e8053) (w 0x9c10189330476 0x6c12e85348067 0x740448aa28037 0xb4c0cd801b0052)) (q (w 0x6e01382030066 0x9e3b1884f0f29 0xfac3c6812f1245 0x180c3b04029909e) (w 0x892013c0270052 0x884447808502ea 0xfac4914027804e 0xce11585d28053)))))) (q (q (q (q (q (w 0xdec284815f0071 0x11c418c83ca8073 0xf642d784c5041e 0x14e411b83d707b6) (w 0xf9459387ab06f6 0x7ac00e801507e2 0x5401340698006 0xed400d8465003a)) (q (w 0x14e42d7847107aa 0x1604034804f06ea 0xa04043819b0896 0xa9411d8ab9159a) (w 0x6c14481ad01d2 0x131a013c2df08ca 0xdec1de80cb0072 0x1604034804f004e))) (q (q (w 0xa04043819b0896 0xa9455c823b159a 0x3a416f8289035a 0x6c001800508ca) (w 0xe659f8908804f 0x46401c83210051 0xe618387648053 0xa608c8029082e)) (q (w 0x1ccc3c7847b1579 0x21c01484c7099a 0x14e456682810046 0x7400a85af0b56) (w 0x9c00d877f08ca 0x8e499823b15de 0xef45668029098d 0x2c9c1d483870b52)))) (q (q (q (w 0x2842014c23b0006 0xa2034c4ab0a72 0x1e3c41a84cd06ea 0xea42d48281010e) (w 0x24cc011847100d2 0x119400e801515de 0x23aa011c0270036 0x1d9427d8a3310ba)) (q (w 0xafc2fc86670e66 0x7400a86a50ba6 0x8c014c2ad0016 0x9c00d877f08ca) (w 0x301c4c0879a8047 0x2b4411d8c290eca 0x65c0d682dd0546 0x9c00d84650046))) (q (q (w 0x30c47587328047 0xb7c07482a4804f 0x5e41e8850680d3 0x27e40a381f30a42) (w 0x1a456684ad14fe 0x3a416f8b71094a 0xf441de4069800a 0x17e401340758a42)) (q (w 0x1a43bf801d0d4a 0xab40364027879e 0xab447f804e80d3 0x9c00a8521057e) (w 0x741e784650036 0xafc156885680db 0xb6c46285810b1a 0x7400a84a306f6))))) (q (q (q (q (w 0xd92043c3fb07fe 0x1b427384e90666 0x11942e98667010e 0x6c00e8015004e) (w 0x16f43cd406d879e 0x206415685ab0ade 0x7400a87c50dea 0x11942738333099a)) (q (w 0xf3c00d802709d2 0x6c01384e50946 0xa40274087879e 0x21c29084a511fe) (w 0x6c01384650efe 0x100c4474027879e 0x9e232806d004e 0x6743bd8aa90439))) (q (q (w 0x174c41a82a90c6a 0x223c00e80150842 0x28a423880f1115e 0x1442014c0270046) (w 0xfc402780291156 0x28a424a80f114d2 0x5428d80270046 0x8c5148471003a)) (q (w 0x7400a8069004e 0xfc411c837a8053 0x144423884950a36 0x28a4078838b14d2) (w 0xa4042801d002a 0x8a027c0270046 0x8845f34069804e 0x1daa036c36706c6)))) (q (q (q (w 0xc6459b876105aa 0x145c3a5814902ce 0x197c332864b0d62 0xf4c11d843f00da) (w 0x1c45258569116e 0x7ac0cd848b0f56 0x12542d284210192 0x22bc534802108e2)) (q (w 0x13c0348a2901e2 0xab416f82d305ba 0x7400a80050006 0xa92014c029004e) (w 0x3c445782a90756 0x13bc2e640238046 0x2e6c24585510692 0x28a407885111642))) (q (q (w 0x80c58f80af1266 0x9c01480230036 0x8e23280270f1e 0xcca013c0f1115d) (w 0x1b9a014c31900be 0x76a027c34317e2 0x2424116826d014a 0xc8442788190c9a)) (q (w 0x1ec42e405f8bb2 0x41a034c17102da 0xa6a017c02f086e 0x46c2f14071834e) (w 0x1ee15a85eb06b2 0xf2042c80b1461 0x10342b1403d899a 0x1b342f1866f0486))))))))) (q (q (q (q (q (q (q (q (w 0x6f42a7859b0d96 0xe54024801303ee 0x18d4572821f13b2 0x1b5c38186b90ba6) (w 0x148c05083c50dfe 0x226098816c810f 0x2f8c5bd890d0629 0x125c504889501e6)) (q (w 0x139c1a1801d1562 0x32e090872e8137 0x45626784d11055 0x1e5a08dc1df1385) (w 0x1594446412194c6 0x1b5c548413192e6 0x1e5c3ab82970c7e 0x7439388310476))) (q (q (w 0x2a8417587f50ade 0xdbc15681990402 0x741a181af03f6 0x744b787f88293) (w 0x46400e87270eae 0x80455082eb0292 0x7ec1b782ad0332 0x5261a1801d035e)) (q (w 0x1fd40fd857f15cd 0x8720a7c343003a 0x204403e815f92de 0x8840b686190e3a) (w 0x64639385c3041e 0x61c0c88a7f12f9 0x8a42148119003a 0x29140bf814300aa)))) (q (q (q (w 0x5240a788d70686 0x2e040498ae68323 0x6541a1801d12c2 0x5240c38191035b) (w 0x5240c381ad09ce 0x23940b74191830a 0x6d6379861d035f 0x176c23c859d0dde)) (q (w 0x211c48441bf82d6 0x13341cb875501c2 0x8ec188820112c2 0x6441a1877f037e) (w 0x7417582ad0302 0x1c6c03e87b4837f 0x258426683970eaa 0x200c41882010476))) (q (q (w 0x6443bf81bf0232 0x6fe00e82ad0302 0x5ac0ee81b50d69 0x211c11d88d70232) (w 0x22341c487f5099a 0x5243bf81bf0ade 0xab40c0801d0322 0x2d045a2416b85d6)) (q (w 0x1f40b886170bea 0x5ac3ac872101c2 0x743bf82ad05d6 0x211c532416b8302) (w 0x6d434081ae836b 0x235c5588119003a 0x5ac51c81fb040e 0x5241a1877f0302))))) (q (q (q (q (w 0x249c398416b8322 0x1e4a0dac8350eaa 0x6b20dac1b5106a 0x64451c822f15e6) (w 0x5240b5814f11ae 0xbcc0988a7e8323 0x64446b81950332 0x5240b5814f0622)) (q (w 0x21320a4c01d0686 0x5ae0a483430afe 0x1b440f4800704cd 0xd0c00e858b1362) (w 0x20a20c8c16b0292 0x6440cd8abf0392 0x61c22441ad8292 0x65c13d8a390126))) (q (q (w 0x24e0c886bf035a 0x2c622880b1018d 0x62a063c2e30515 0x73411885b10a3a) (w 0x31c0cd8abf0392 0x24c189815b0162 0x24e0a483430322 0x524058c3430da1)) (q (w 0x294c00381e8818f 0x22344d789b1018e 0xd0c00e816b0126 0x2f344f340938292) (w 0x17d41568b44818f 0x88430b836f034e 0x1d5c5e680c702e2 0x741a1877f0e4e)))) (q (q (q (w 0x75c2fa8bf2818f 0x69c0b882870c2e 0x31e0c380c68323 0xf9a0cbc3610625) (w 0x8ec5bf84cd106a 0x744238343032e 0x24c564801d0e4e 0x211c3e141ad818e)) (q (w 0x740498727018e 0x6d600e81b4837f 0x15c1c682310069 0xf841ec89c507de) (w 0x25842aa837507a6 0x213432e81b5099a 0xd0c0df807700fa 0x6b40cd88471592))) (q (q (w 0x1dfc04980c70292 0xd0c39381970476 0x7404980c7108e 0x1ccc06b8756806b) (w 0x45c5f180fa80af 0x155405984a9138a 0x2a5c5354093909a 0x5b428686170eaa)) (q (w 0x3ec00f850307e2 0x2ce2668119019a 0x1aac10e8517152d 0x5bc30c86131022) (w 0x11c43d2850300ee 0x13340ae80b3022e 0x8840bb809312c2 0x291411a81cb0232)))))) (q (q (q (q (q (w 0x211c18881310476 0x302400e89b102d6 0xb840c281811472 0x24e01a83430292) (w 0x239403e8bc10f7d 0x1864408815e8167 0x743c780b302de 0x24c1be8a390442)) (q (w 0x743bf89b102d6 0x6046048119030a 0xd41708a390686 0xb8451c89950292) (w 0x18ba049c0350292 0x2ce38880e10bfa 0x28f4063c0e10ead 0x75c110801d0166))) (q (q (w 0x24c418823b1006 0xd41708a390302 0x304a01ac77f0292 0x2efc48487c3023e) (w 0x6e410e40938f86 0x185c2fa819f168a 0x203a059c6191022 0x12444d8811d0136)) (q (w 0xd40bf818511e6 0x1d5a04dc01d0686 0x45e00a80d7803a 0x2e041ee815b02a9) (w 0x23cc4d8857f1562 0x25ec42383431006 0x5208ec015003a 0x33c3c3409b8136)))) (q (q (q (w 0x26c449c84050842 0x22a067c7330622 0x1ed2045c01505c6 0x279a098c1d710b6) (w 0x4c4156836f0442 0x2f3406980cf0efe 0x22c00a801d0e66 0x22e08b879b03ae)) (q (w 0x64c43380310811 0x1ccc01682b1011e 0xefc0d2802d83b2 0xdbc11084a30ff6) (w 0x180422d8131055a 0x185c30c80b30d26 0x45c28a807d02e2 0x54248877f08e2))) (q (q (w 0x7404584910e4e 0x1cca018c71d002a 0x135c3c3408b81a6 0x1e5c29e8a630b82) (w 0xa6c5fd85270476 0x1e6c00a801d12de 0x16bc2d5852d0ade 0x5fc3a281170922)) (q (w 0x1adc2fa8615104a 0x1c7403e81710c2e 0x22fa047c015030e 0xc5c2b6890112e6) (w 0x1b045c485230f2e 0xa6c158823b0be6 0x764399896f0532 0x1adc2fa81b10b2a))))) (q (q (q (q (w 0x1c7403e81710c2e 0x66c08b808b011e 0xc641b4833d067e 0x5fc0c387450062) (w 0x75c08e809b030a 0x1f2a059c015003a 0x219c1288381080e 0x188431c81df015a)) (q (w 0x84401640cf83b2 0xac4067829b034a 0xefc0ec8733005e 0x11c4251845d1532) (w 0x1804047877f0166 0x186430385f50d26 0x6c404581710c2e 0xcfc1b4833d0336))) (q (q (w 0x1c7403e80310632 0x145404d81170e8a 0x4740c3817f030a 0x642016c01503ae) (w 0x1f400a85d50686 0xb438e81170116 0x5408e8185030e 0x2e22016cc0703ae)) (q (w 0x614399402f8a46 0x1c740458a3c8063 0x23e08b8185030e 0x884016801512f6) (w 0x88404780148137 0x1c490408f805a 0x21ec47989b114a6 0x2ce1508015003a)))) (q (q (q (w 0xa8405988f304c9 0x5400e808f108e 0x2fc53f408f8136 0x243408e87f30137) (w 0xba400e827b1562 0x11aa059c015108e 0x66c35687f50b4a 0x99c46080351446)) (q (w 0x211c17480b304ca 0x541b7827b003a 0x278c39940b3811e 0x33e08b871d00fa) (w 0x540c38185055a 0x8ec00a836f0166 0x61c06740b3811e 0xab44bd8015030a))) (q (q (w 0x23c11d801506de 0x2f3442f408f8166 0x540c281870116 0xb408b81a7022e) (w 0x139c26340b38476 0x27c404d8264819f 0x74423897b0686 0x23c059827d002a)) (q (w 0x26e03e8328811f 0x1e5a059c0d30e51 0x614179411d8ada 0x4c600a801d06de) (w 0x28c40a4c8730c31 0x45c3b2817f0e8a 0x65417486d1108e 0x541b7808f005a))))))) (q (q (q (q (q (q (w 0x1b9c02788a682ab 0x20c2027c0351062 0x1694027415b8232 0x8043fa82f515ee) (w 0x5fc00e89eb0da2 0x169445f404f802a 0x238c14281310382 0x4c600a836f09ce)) (q (w 0xb408b814907e9 0x614027813102fe 0x554047801506de 0x4c641c8796809f) (w 0x278c3b28149848e 0x743ab82ad011e 0xdbc42382eb0e66 0x28820aac04f002a))) (q (q (w 0x53c2e685a514f2 0x20c436882010fea 0xbac0aa803513d6 0x741b7804f108e) (w 0x27aa027c08f002a 0x5943a2414f932e 0x10144a2811f0f0e 0x91c18585610232)) (q (w 0x1d5c15087970eca 0x21ec2b7801d108e 0x86c31686d71012 0x13c0a7802d0442) (w 0x1c920aac015011e 0x7439c81850822 0x614059415d802a 0x2ce00a801d0e9a)))) (q (q (q (w 0x2cc016822112ed 0x18cc2fc815d02e2 0x53c01682210436 0x5540bf808f009e) (w 0x22c143404f802a 0x6140d38117005a 0x13c059c11712f6 0x2cc00a404f802a)) (q (w 0x540c288468167 0x2140a48304822f 0x45c3ab87650e8a 0xc64047802d003a) (w 0x13c05983550686 0x17e44db4085802a 0x1e5c12383050ca6 0x1d943a287331072))) (q (q (w 0x23c016801d0eae 0x2cc1aa83430632 0x2160428015009e 0x540c3809b0e39) (w 0x1d943a28847005a 0x2cc1a18355010a 0xb600a804f0632 0xb400a8277108d)) (q (w 0x2161f9802c809f 0x20da04dc5910029 0x47c123873301a6 0xd543b287450302) (w 0x743ab83190686 0x1fe2059c97b002a 0x190c069876502b6 0xdbc0c082ad0e66))))) (q (q (q (q (w 0x25bc41c87970166 0xb40478bcd0136 0x27c00e87570b2a 0x54027808512f6) (w 0xb62b48796802b 0x1a04027c01514c9 0x23e03b8170810b 0x174a04dc01505c9)) (q (w 0x543e1409f802a 0x1dcc3ee881a8167 0x249208bc0150eca 0x1e5a0a4c015019a) (w 0x9543cb414f8842 0x56e2b5879682ab 0xd9a0aec7e70f2d 0x155c133415f802a))) (q (q (w 0x6462ab842c82d7 0x145a0cbc0150dd5 0x15fc3cb419f802a 0x6b600a859c834b) (w 0x16620dac0150b3d 0x106c3cb41bf802a 0x72620f87968383 0x10ba0e5c5570855)) (q (w 0x109c3cb41eb8aae 0x7fe212879683e7 0x16fa100c5650f2d 0x542dd4203802a) (w 0x83e00a8518840f 0x1e5a10dc0150b79 0x97c3cb422584ba 0x8b600a83628457)))) (q (q (q (w 0x2212117c8970f2d 0x155c43c42318aae 0x8de00a8834846b 0x1e5a11cc8e10f2d) (w 0x544924243929a 0x95600a87c884a3 0x1e5a12ec015100d 0x155c4c342298452)) (q (w 0x99600a87c484bf 0x1c02133c0150f99 0x5437f4277802a 0x9f600a870484f7) (w 0x248a140c0150e05 0x24043cb4287802a 0xa2e00a89088513 0x1e5a150c0150b71))) (q (q (w 0x27dc3cb42b18d52 0xb862ab89e48587 0x1e5a172ca3b0f2d 0x282c3cb42f39412) (w 0xc162ab850e85eb 0x21aa185c01509f5 0x299c3cb430d802a 0xca62ab8a6c8623)) (q (w 0x26f219bc0150a35 0x9643cb43418aae 0xd1e2ab895a84b3 0x1f3a1a4c55714f1) (w 0x9843cb4359802a 0xd8600a89a284c3 0x1e5a1b1c7eb0f2d 0xee43cb4365962a)))))) (q (q (q (q (q (w 0xda600a883286cf 0x2c1a1c0c0150a19 0x241c3cb43878aae 0xe2e4cf87968713) (w 0x22f21cbc5571405 0x5448f43a7802a 0xeae52f87968753 0x1e5a1d9c0150c99)) (q (w 0x5444443b99162 0xf2e00a881a8793 0x1e5a1e6cb810f2d 0x2ddc3cb43cf905a) (w 0xf4e00a843887a3 0x275a1ebc7d30f2d 0x544ec43d9802a 0xf7600a845687b7))) (q (q (w 0x207a1f0c01509a9 0x5448943e7802a 0xfce00a89dc87d7 0x26c21fac01511d1) (w 0x155c13443fb8aae 0xff600a87c684d3 0x1e5a000c0150001 0x38c3cb4407937e)) (q (w 0x102600a891681c7 0x1e5a206c5570a21 0x155c32044119096 0xc3e18787968827) (w 0x1ea220bc7a30f2d 0x54436441b802a 0x10864a98796883f 0xf8a212c01511e9)))) (q (q (q (w 0x540f843e38aae 0xafe00a82be83e3 0x1e5a213c015149d 0x2dec3cb442b907e) (w 0x31600a80c4885b 0x320edc01503b5 0x54315400d802a 0x28600a80a0885f)) (q (w 0xb3a0eec01503b9 0x155c0dd42cf802a 0x10c600a86308377 0x1e5a0eac01503a9) (w 0x155c1d840218042 0x51600a81448763 0x262a0b1c55702c5 0x3fc3cb44378aae))) (q (q (w 0x10e600a86c481ff 0x55a1c7c557071d 0x155c2374157802a 0x10fe21f8796888f) (w 0xdca224c4dd0f2d 0x5440c4373802a 0x9fe00a827e8897 0x1e5a082c0150209)) (q (w 0x540a04451892e 0xa601487968283 0x1282019c0150065 0x23743cb4453802a) (w 0x1b600a806c88af 0xda22ec5571181 0x21a01bc0150aae 0x5408d4087802a))))) (q (q (q (q (w 0x5600a80928237 0x1c52049c5830f2d 0x1f743b2446f95b6 0x126e24d827c892f) (w 0x15bc10d82650de9 0x128e15b844a8943 0x2dba254c56f0435 0x1e2a255c2810a46)) (q (w 0x10e2256c78508f2 0x17ec1208b3704f2 0x173c3a44439813e 0x61404544b38f26) (w 0x13065fd874c897f 0x1d3a26ac4cd046d 0x91c13f44d797f6 0x137e0eb80a089bb))) (q (q (w 0x1aaa275c3190795 0x46414544ef84ca 0x2814349827689eb 0x5bc0248a9489f3) (w 0xe4408a85e3025a 0x36c06f89b9046e 0x9f435185f909f2 0x24e252809289f7)) (q (w 0x5f4252c0330e21 0xa02280c17f0e9e 0xae411645078d72 0x12ce259878a8573) (w 0x1b84360828f0af9 0xabc15a86210be6 0x14361138bac851f 0x143e3a681050ea5)))) (q (q (q (w 0x48420b80b70771 0x56445443118622 0x122412184e5138a 0xb94090814f0922) (w 0xb960a788ae82b3 0x8d220bc0cd0515 0x117c13e42358b4a 0xccc44f877888bf)) (q (w 0x139615681448913 0x7aa206c0f10819 0xfba288c0210826 0x1e3a28bc0830f56) (w 0x111446285198002 0xfbc20187ab0802 0x118c066809b1452 0x1dc06680b28803))) (q (q (w 0x147603e80b28a37 0x252415180af1599 0x1c842d58b270b5e 0xab428e870d0592) (w 0x3b423180cd057e 0x1c52151c01d16aa 0xfbc151851f8a3a 0x7406684010a36)) (q (w 0x100600e851e8547 0x256425dc12f0975 0xc5228dc7190e26 0x100428e851b09d6) (w 0x241dd806300c2 0xebc00e840516aa 0x146e164844a8803 0x100225dc4bb0f5d)))))))) (q (q (q (q (q (q (w 0x118c51480b9019a 0x28a451244018546 0x30c0b6451d88c6 0x154c036865f0c26) (w 0xe3c462406d8262 0xb740cd806d05c2 0x1b618b82ad145a 0xfc5cf82e106c5)) (q (w 0x8cc04b81cf05ee 0x1d720e7c8b50aaa 0x1014036876f0976 0xf940e78317003a) (w 0x20c1d78a29003a 0x18402c83bb076e 0x3b423180b9019a 0x1474200829d053e))) (q (q (w 0xa8c28e80630546 0x4290878e80db 0x28a412f83b10886 0x16bc1008172839f) (w 0x5f424d41738b56 0x7041bd81730a32 0xf9451481cf0042 0x2e406683b70776)) (q (w 0x1b420082a308c6 0x2e42318a290012 0x2e4074800880db 0x43e087852081d3) (w 0x11c40818ac90806 0x2cc13b869308b6 0x3d4011801f0efe 0x2e420280cd01d2)))) (q (q (q (w 0x5f456440f580da 0x17e4241845b12b2 0x9dc13e828b0d26 0x84462877f01d2) (w 0xddc51f8405019a 0x2e40f58429088a 0x2562074c06d01ea 0x126c0ba80f5809e)) (q (w 0x291c06685110207 0x73e05c806d01d2 0x8ce1dd85170029 0x5ca14ec0030a31) (w 0x13a414e84a705be 0x8cc09c847d0992 0x144452380cd0392 0x73c1dd806d0172))) (q (q (w 0x25e4145417381d2 0x72c14ec4430467 0x73c1dd80cd02e6 0x1b603680b901d2) (w 0x1dfc1be840508bd 0x1b60368467019a 0x1f43b9846f057d 0x272a074c4030416)) (q (w 0x5ce1f283ff09ea 0xfbc25e83b50939 0x9407b80cd02e6 0x1b405c80fb003e) (w 0x72e5fd871082e7 0x21840f4819902d5 0x2f340b841cf886e 0xccc3ae404f809e))))) (q (q (q (q (w 0x11e454b420b8912 0x82404b429f9682 0xc5c18a8a5b14b2 0x8240928c028413) (w 0x161c4598748824b 0x19743c7886108f2 0x17e419a8125123a 0x1a5c22d809f0bf6)) (q (w 0x4963bf840504fa 0x8044308a9b0515 0xed409285ab0462 0xc1f784c3097a) (w 0xf9414e87aa824b 0x44c0888175024a 0x6407b80cd0302 0x2e407d801f004a))) (q (q (w 0x13a012c06d02e6 0x9601280fb819a 0x116c411829f0535 0x27c11d86970c8e) (w 0x1dfc462828904fa 0x111407d818306ee 0x9451f842903d6 0x2e420280cd01ee)) (q (w 0x13341b4402580da 0x23e066808e81ef 0xfc43c780f70465 0x9f42fc808f07de) (w 0x23e0128467019a 0x11413880a90499 0xa2c1b085631206 0x24291800b0166)))) (q (q (q (w 0x9ec361827710a2 0x130412380708153 0x2400c83ad0a5a 0x2a432386b7039e) (w 0x3ec3d5809f04ee 0x118c05c8405019a 0xdec26183af08ce 0x23c1dd8419076a)) (q (w 0x1c6012814f00da 0x23e3a984bb0e99 0x334001810301e5 0x2a603680710172) (w 0x30ec19b868f1555 0xa2c0a0891d118a 0x7c07583ef07e2 0x2a41de8009019a))) (q (q (w 0xde405c838f05c2 0x118c233825f0886 0x2a6036802500e2 0x3341458119039d) (w 0x3de054806d0172 0xa2c08c8063086d 0x83c48e874a81f7 0x211407d83ef07e2)) (q (w 0x1dc14582650d56 0x16b423740fb8166 0x4440bb82990a5a 0x5d447285fd0396) (w 0x1adc059807d01f6 0x3cc04f82770c8e 0x110c05480f70006 0x33412f838f06f2)))))) (q (q (q (w 0x119c231806d0172 0x102a054c02500e2 0x239403e80810bfa 0x2cc32382f90082) (w 0x5d4020c09f0516 0xc07980cd01ef 0x3ee05480b900da 0x44e100891d14b5)) (q (w 0x6040898061062d 0xdec585803b012e 0x145c1db806300b2 0x3ec02087ab0106) (w 0x2a40e08071019a 0xc079802508ce 0x231201dc0b900da 0x145c0204059834a))) (q (q (w 0xec07b8505076e 0x2a40e08071019a 0xc079802508ce 0x40a01dc0b900da) (w 0x3cc038803b019a 0xee05c806d0006 0x18603880cd01e9 0x1c3414d88db0531)) (q (w 0x114472807d034e 0x27c14580b30c8e 0xbe4004800b01d6 0x1b405c80cd00c2) (w 0x18601280a90076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136351723864161),(6,6491079259499060065926141603659786),(10,102265051545622),(13,117660295028871),(14,1581239),(16,12550856818),(17,16711606407),(18,14363025559),(19,118211594346631),(20,76169078846690581281251389),(21,1139534413333717165),(22,16376021106),(23,13283268087715891314726),(24,15101075480),(25,532497),(26,139102583791803),(27,67707889642668919230169110),(28,1414232541602660378),(29,123159463518347),(30,9334597487985141751864),(32,6899902017873720000534),(33,196819158507561),(39,1179670),(40,139100906021032),(41,1747464832456163372),(43,100065759387671),(44,1139547609419546738),(47,562985691508850705),(48,123159463518352),(51,102814874558598),(52,1752057489169498129),(54,14161469591),(56,123160000880791),(57,1414190210337841178),(58,8302016736649281101962),(61,5800930096078707146252596369506310),(66,5838921754),(67,4575310504165265195046),(68,5800992002147725756342504712716294),(69,10200997911),(70,3408064),(71,65893320177492927099355158),(72,166038738354190),(73,1121520014421336178),(74,1135030261869142033),(77,1171478),(78,1747449987371507729),(79,432),(80,6577274922),(84,123159463518323),(85,28110587807869520008265734),(87,1121499123901980838),(88,1139516821147631788),(89,180238),(96,9150449853955188408377),(97,14631256091),(98,517946396431958042),(99,12214525975),(101,981868283596857368),(103,1139534415481421978),(104,562982392370012182),(107,1581110),(113,1139528917520367730),(116,9150598485387947458575),(124,12618090910408166268998),(127,102816619323506),(128,623997043512744963981675020438),(130,6107389966),(132,160950038792278780000107315206),(133,792375319292005981896594251817),(134,36574286124867380446683161),(135,68010158000120707809853582),(138,1747449987975569480),(139,105565599793200),(141,68723436609586),(142,14094319730),(144,120410953105522),(145,9335174017465378832498),(152,139104932479090),(162,828762940777127962),(163,15101231313),(164,83016886444082),(167,120410953375858),(168,626469295559329643400231010401),(169,76170591763467142023053466),(170,100617462112370),(171,1711436585662636077),(172,8302021240799133917298),(173,134154512908402),(174,842271545871089778),(175,175926222979120),(176,117657945514073),(177,864754907847589938),(178,1139531116342124698),(181,819754100241612915),(182,19193348118),(183,19193348110),(184,19193315342),(196,139104932741234),(199,1008911880117411979),(200,981901281160478835),(201,222104838832168),(203,193520556769360),(207,193520556802136),(208,234211372496470026),(210,139104933027954),(214,1693419988130136120),(215,1288129558650208282),(218,1693419987324829752),(219,1837534625711849512),(221,1067465274423689331),(223,1693419988130267224),(224,118211795902578),(226,76471457997153916479946886),(228,120410819158130),(232,136905573990569),(233,86446092173686434242977856),(234,563003285842878523),(237,2213875029813147942930),(238,1585333595798208599),(242,1139531114798833811),(248,238048629882894),(249,120410684416114),(254,1139531116678127770),(255,118211661160562),(256,134704335839346),(257,1711436585126035516),(258,10537345040),(259,1711436585663037500),(261,1135012671697158205),(262,8744666513181148037259),(268,1360118426768850985),(269,1711436585662906428),(274,102816619585650),(276,139103322153074),(277,100617327632498),(278,175926223011896),(279,986406529451376754),(282,1103501218133999731),(283,6510313560),(284,120410818691186),(289,1135043459768008818),(294,17531416866987303042629638),(295,118210050842771),(296,30790016974870),(298,436897547735482390),(300,136901748498546),(302,3579082731499056414746),(304,846779544618819698),(305,950361788171845811),(306,413),(307,66528238829624),(308,1666470417236123698),(314,15717659162145441464860687),(315,420),(317,416),(318,428),(319,3959832602),(320,424),(321,1441220604597854264),(323,32438948806682),(325,213014),(327,61484056214735868180368122158783062060),(336,7707625170669437038695704552898632),(344,1098998170208862322),(348,1441218405574606903),(351,4362534960),(353,972895729294139506),(354,19193348113),(357,123159664853081),(359,8080367511959618904086),(360,851249056835182683),(362,1585335794821455960),(363,100614307520609),(364,4612208489316584456252),(365,139104932864209),(370,986406525961560178),(371,139102919434394),(374,12886073366),(376,1116998273120780440),(377,972895730502099058),(378,986407080079990898),(383,11142108172536653242382),(385,102816619348115),(386,1121516168412733555),(389,1441187618846318617),(390,292766964349485070),(391,616562149795915475600417153138),(392,986406528377864306),(399,35738087718941),(402,11585118260682304167978),(404,6863013036624933077107),(410,7674615729923577430152),(411,6510280784),(412,37478951172067865624117276),(416,9298280528218313785459),(419,134705007009907),(420,121510196109427),(422,136354475982937),(423,4612231007314788229180),(424,175926223011888),(425,136903627563161),(427,76473560966526660678877340),(428,7718092838),(432,63779392733266),(434,986407080079450226),(435,9335038899576925937778),(436,6510313552),(440,66526963753040),(441,9664208956),(448,436899746758737942),(451,138546586230899),(452,134152969445490),(453,842274297670320242),(459,9335169497370795016307),(461,19194372110),(463,74961665925842512922214550),(464,1932161900369641624),(467,13872496542762007986201),(468,68727262249052),(469,945858188544196722),(472,9187460449436949430387),(473,32989308665882),(476,986406526230118514),(481,199018182058061),(484,4027015218),(485,4362567728),(486,1139547609687883890),(487,1139547609419415666),(488,981902378457514098),(489,931043344219167655751412285492),(491,828762947018973298),(492,7718125610),(493,3221569574),(494,436899747497435195),(496,436899197539819542),(497,9298280530967361290355),(499,3691380750),(500,9150422813657874776121),(501,32989308600346),(505,35737886179345),(506,53332421566489),(507,34456525938062699905761286),(509,6936818044912748806259),(510,66527433523256),(515,120408805367922),(516,6107389974),(517,6287829244992428595538186706436102),(518,981902928548782195),(520,8080642278820318175346),(521,986405978688807027),(522,7895909108658951888924),(523,1237018),(525,292766964819116057),(526,136352328237113),(527,3691331598),(528,6936818045460960821362),(530,50583642456090),(531,15975704609032015052814),(533,1139547610493419634),(534,1121515067424546930),(535,6107144206),(536,48384350666774),(539,6899902032168378056819),(540,63227422007349),(542,1396215948163686450),(543,1139547609687761010),(547,8080637785666051260531),(548,9335174016363585175666),(549,4362567736),(550,792356586586802898517442912311),(552,1139547609419292786),(553,4027015194),(555,986407080079573106),(556,1540279456911474758),(557,1540279456911474710),(558,950359589014364275),(559,47834259308566),(562,1499200),(570,2957639),(574,120409946300555),(576,1121514518809354390),(577,119859250954267),(579,414381199000289302),(581,136903762043084),(582,119311441690777),(583,1013431426891849943),(587,105565599793213),(592,134698563764284),(593,35738154885145),(594,100065222336566),(596,1711502556964552764),(597,7718404138),(598,9150593986729276547159),(600,757653760826863226768471777298),(601,856729468851422472749632340027),(602,1558296054712647754),(603,981886985562406939),(604,1558296054712582170),(607,123708010586135),(618,14831853656),(619,13208733547967770591296),(622,63225878470682),(623,11476418634),(624,37480131907821365445066780),(625,11807033205447031529532),(626,824191721117523994),(629,12684107824),(631,353),(632,121510733349021),(634,1269782),(635,1013428677374443677),(636,517963990832963606),(637,36574249231378683272028231),(639,139103053611165),(640,123707273224246),(641,995409880146993294),(643,359),(645,563013731606028348),(646,886401339518775316716456345638),(647,981886985562406926),(649,120410617364619),(651,954874184965693579),(652,136354475729030),(653,66524816048153),(700,36272091640008663909163026),(702,921139219441970303187357696050),(706,1139534415280079048),(707,9150593984536695742522),(712,106114953126033),(717,4575283464424284061736),(744,94907539848284712645083162),(753,213856219643910),(755,216055242899462),(756,2398310943702107897862),(757,213308745809960),(758,34456636623030742931537938),(759,222652312666118),(760,224851335921670),(761,224853617901608),(762,3449143),(764,3514655),(765,3547451),(767,216057524879400),(771,3449113),(773,3547417),(774,34456525915544701768908806),(776,190221619183627),(777,3383583),(781,1121530462063755417),(782,3547423),(788,120960977158283),(794,3547439),(798,3350835),(802,20871069718),(803,3547447),(819,3547457),(823,218258695880776),(826,1837521980254421017),(832,157236001693722),(838,68725987041368),(843,3514711),(845,4612208486017445404701),(846,1540297598853333017),(848,1139547609016713330),(849,3514715),(850,3506368),(851,1139513522008572042),(857,111060204527687),(859,3449191),(860,3481959),(863,1139544861982597307),(865,3416427),(872,103366643826860),(873,101711335661628),(875,3416435),(877,1288079524898250777),(886,14161502355),(892,282266651374322594358569009170),(900,118207567044691),(901,1414166021082071069),(915,117659959230487),(918,50032141623313),(927,9334894775043940892811),(933,1135030266030686301),(936,199027511091242),(976,1139544861982433421),(978,14832836817),(979,2629919),(981,14228791441),(982,136354475475033),(984,86447346669393527331102742),(988,3449209),(989,1008908577555570715),(997,3099395317540793450536),(1000,34759827421229969580310534),(1002,166029947174954),(1004,119857237205085),(1012,11437526296992653131814),(1016,1288082823433101326),(1018,139104596893867),(1019,869297543829495962),(1024,7084400972809869197339),(1025,1139516821147566234),(1028,3416379),(1030,123709890978001),(1032,3481903),(1040,139103053766856),(1041,9150593984536427307062),(1042,3416445),(1047,869297544769192109),(1048,1139516821147631770),(1053,103366643630131),(1054,3416411),(1058,1008926173768187931),(1062,139104597016748),(1063,68723839295536),(1064,3449203),(1068,68725584175163),(1070,213858971246598),(1072,102816283836554),(1074,1918659564040838266886),(1075,234210822807764998),(1076,166030215528462),(1079,1116976274834137143),(1080,136351925076011),(1082,196819158614071),(1083,1396182408629657622),(1087,990912328639144083),(1088,3481963),(1093,34457559077345613054541842),(1095,9664208945),(1098,123709488177302),(1100,139101174407347),(1104,118211594215559),(1105,995413729243398294),(1108,120410617782426),(1111,118211594076295),(1113,157234122432534),(1114,1116998273120706712),(1117,123709890977992),(1122,136905573990600),(1123,9335038907827155951770),(1124,100617260548230),(1126,17833685210871661313736710),(1138,100065222246415),(1139,8154384215269987958920),(1141,157236001456153),(1143,1288079527045947421),(1144,12953296920),(1145,139104932561077),(1147,563003285842837578),(1154,436896997308579865),(1157,66524816007216),(1162,563016481593065532),(1168,11879669898),(1172,1013394038395584646),(1173,7121262953905865769094),(1175,1121530462735098056),(1181,37481017459623294560436276),(1183,1396163716999209010),(1191,986403780672577675),(1194,869297544366366874),(1203,4206100871776380796943),(1207,1490983),(1210,1666430276203339874),(1216,562985691509047338),(1218,1639378441399263276),(1223,1396214294534086678),(1228,118761684885527),(1230,4206132398073284059151),(1235,842273747645841542),(1237,1139540462862344349),(1241,157233853972505),(1252,1441220608355999797),(1253,986403230916870298),(1256,869297544769175725),(1261,139104932790485),(1268,1612355193629237289),(1270,157236001693710),(1271,6368958884011645846577117779017768),(1273,121510599155912),(1286,15101075484),(1290,1950089428668301334),(1299,13283268113554750586920),(1300,118761685704839),(1301,57128644878783260614418486),(1304,157234122432526),(1305,213309618290737),(1306,222105711312945),(1307,102816485294234),(1308,1139516821147680944),(1313,28723388481),(1314,103366643761299),(1317,968388282651123847),(1318,1139531116342476954),(1326,98416425255046),(1338,11437499272096421175334),(1339,128107534688406),(1344,15827824379233628250182),(1350,128107467563142),(1351,119311374540934),(1355,123157516910631),(1357,12483526683),(1363,139104596877450),(1369,7969961829223346929810),(1372,136905573728423),(1377,199018853187643),(1382,134704335896755),(1387,9298167934925336166493),(1394,196820299743270),(1408,102266795638827),(1442,1396163716999208998),(1448,27179237391),(1457,1824026575072108616),(1461,11289920815357093109783),(1468,1013427576856035351),(1470,213858702778378),(1475,166030215667760),(1476,13283268087714750464038),(1477,93702893101279751723859995),(1488,203417369329714),(1490,139104932503731),(1494,108203288515468355166339110),(1496,292762566369886223),(1498,9150404801458388541468),(1505,869297544769151130),(1510,1179663),(1512,138548934615101),(1514,14631010331),(1532,98967926169768),(1539,1523755),(1565,1135026965348057115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x23c25a8a2b0629 0xfda031c7530eaa 0x1f5414d82990602 0x4640228063034e) (w 0x2cc35186350c8e 0x101413e809f0516 0xf5404b82210016 0x292c19a83af077a)) (q (w 0x1b40668019003e 0x1843d5803b00e2 0x2401280a90382 0x43a00cc03b0172) (w 0xfba01dc419028e 0x100c027406180ea 0x3ca027c03b00c2 0x334027801f1252))) (q (q (w 0x119c231806d0172 0x2ca00fc019004a 0x10400a404f81d2 0xbb401d40418322) (w 0x60c0bc84430082 0x119c066804f0a42 0x7c00180f3030a 0x118c00c80b900da)) (q (w 0x26c01d4041804a 0x118c2338019019a 0xd6c368403b804a 0x14e414581950906) (w 0xc3c04983cf0402 0x186c2d7803b0322 0x14840bc81110886 0xc0798185019a)))) (q (q (q (w 0x6405c806d003e 0xee020802508c6 0x10640e081110761 0x94020803b028e) (w 0x7c00180f30032 0x1da200cc0b900da 0xda43c7401f8966 0xee22f86b3004b)) (q (w 0x112417781510d7d 0x6941e7845104b2 0x74001892a8083 0x1862458ab2809f) (w 0xd3a031c461151d 0xc74225407189a6 0x1cc4069828a80eb 0x5bc3d3815e811f))) (q (q (w 0x26e055845a8127 0x2a626884cf1275 0x2ae0fb82270b35 0x3a6132865f09c5) (w 0x2d4410f804b02dd 0x9bc5198a3516fa 0x17e421e8299014a 0x3a448585f51022)) (q (w 0x25bc13b828104fa 0xd7420e87990eae 0x3d60be871c81e7 0x14bc2928393037d) (w 0x3ee272844a81ef 0x2914081c52309bd 0x191414b410f84c2 0x4f409f80088223))))) (q (q (q (q (w 0x1dcc24b844a8227 0x17e41098a30824b 0x1d9413e811707d6 0x28c20a0c4970e8a) (w 0x9040f781b904ea 0xfac09281170bf2 0x1d9413e828b0766 0x101c08bc4970e8a)) (q (w 0x4f408c8099003a 0x12043cc4125826a 0x17ac0d18a750576 0x374023877f0bc6) (w 0x1ccc1458a310d02 0x17d419383231366 0x9dc1d980c50bf2 0x46404c824704fa))) (q (q (w 0x4f43b280bd016a 0x4943ab81350e8a 0x2ee05d8120808f 0x2ec042c0850efd) (w 0x11c09287570232 0x8b40dc89ee808f 0x2f633385fb06a2 0x123c3cc810d0f1d)) (q (w 0x4362668471092a 0x15bc227837b05e6 0x39c05b873302b6 0x11c26388a90772) (w 0x584167412183e6 0x4843bf804700ae 0x1a404e40578eae 0x17e42398a9b040a)))) (q (q (q (w 0x9f41b482370516 0x15c0708765099a 0x7cc02384c70f1e 0x15e3ab81210efe) (w 0x8ec41284a902b5 0x38445980d10c2a 0x33c3a2879b0656 0x131c266805709d2)) (q (w 0x1dfc3b281f3008e 0x1e6a02bc7570242 0xc84250406982ca 0x74115877302b6) (w 0x2763b2879b03e6 0x139c3c7834d046d 0x131c266809d0d42 0x15c11580470822))) (q (q (w 0x57408e405783e6 0x1c0f98057000a 0x15c60383d880af 0x2fc26583af013b) (w 0x1af401740d1808e 0x15342ba85ff12de 0xc6448a82030436 0x66c0f481b107f6)) (q (w 0x1ae43cd82650dea 0xcfc087402f8502 0x11c02b8007005e 0x133445481bb0d7e) (w 0x132c1d7825b10fe 0x2fc02380d104ae 0x7e41e5402f80ae 0x2242a282af00f6)))))) (q (q (q (q (q (w 0x20403f8217042a 0x38449f89ed0536 0x9dc2fa82811102 0x17e43b982f9095e) (w 0x228c3bf407b8d4a 0x264017807b0113 0x140038a5d0476 0x96c3ab88a910fe)) (q (w 0x2fc06884cb075e 0x1c430402f808e 0x1c12d886080f7 0x43e54d811681a3) (w 0x132c1d780d10139 0x11c03d409d808e 0x5bc06f885c80f7 0x9f42fc876502e2))) (q (q (w 0x21a45d883da81a3 0x28ca08bc2811022 0xab415f821501a2 0x1dcc08b819d054e) (w 0x2fc05c8099003a 0x10e460384230efe 0x15c3768765080a 0x1d5c1238ba08173)) (q (w 0x101413d86d70172 0x2e602b86ed0eca 0x46c034409d813a 0x91c26e87651536) (w 0x2e402b809d0eae 0x1e62034c765008e 0x1ec034409d922a 0xd1c081831480f7)))) (q (q (q (w 0x21fc02b807b005e 0x2e403484cb075e 0xc64251402f808e 0x66c142815a80af) (w 0x1dfc0e188b503fe 0x33406a82a50556 0x1a6399822b003a 0x17c3cd84fd087d)) (q (w 0x3fc0cd87650186 0x1dcc01782d305ba 0x17e0be871d02fe 0x17c3ab808b07e5) (w 0x1c740bf877302f2 0xfca02fc2ad02fa 0xab402f82f100d2 0x1c740bf877302f2))) (q (q (w 0x105c152405f82fa 0x8ac02f802f0186 0xadc1f9405f8042 0x1c740bf87730e66) (w 0x17c3ab808b02fa 0x10843b2405f82f2 0x1dcc00283190642 0xcc07a4069803a)) (q (w 0x71203dc01d0ee6 0x2e600380050266 0x24e4478bcd0125 0xadc12880571075) (w 0x30c123811080af 0x4cc02b40bf8eca 0x5fc3b982b7017e 0x1d5c0bc808b0e66))))) (q (q (q (q (w 0x15e017805f00f6 0x15c02fcbd50515 0x2f34217407b805e 0x15c068c7450f0e) (w 0x22c07ac183005e 0x74087407b80f6 0x1ec3ab824f0132 0xcc38e410380ae)) (q (w 0x3543998183021f 0x1ec3ab801d0ee6 0x15c0178bd50516 0x1ec081877e80f7) (w 0x1d5c045828a80f7 0x50206ac01d0117 0x3d406ac0d501fe 0x15c03d802f17aa))) (q (q (w 0xbc5ea80f50116 0x1b4c152405780ae 0x1e3c00e87730456 0x2f42045c0e500ae) (w 0x743b9879b00d2 0x1dcc0ba809280d3 0x24e1eb82ad003a 0x22c04980ff092d)) (q (w 0x24e06a808b803a 0x10d42fd8579060d 0xb5416c825d0d6a 0x1a843cd806909a6) (w 0x2642ca80ff0eca 0x8ac146802f0f0e 0x11c40ff80570f1e 0x1a403840d58586)))) (q (q (q (w 0x1e641cf80e30f36 0x1e1c0ff80ef01aa 0x743b9822b005e 0x1a604580570f1e) (w 0x24140da83950151 0x1ee43cc82c9074e 0x1aac16a819f0c2e 0x4c43bf88eb0c26)) (q (w 0x1e6c05c87650616 0x184c32f86ab05aa 0x1a43bf82cb11d6 0x1dcc04587330126) (w 0xbc3c3801d0456 0x1d5a034c0570f1e 0x2a2038c069010a 0x67c16a82710732))) (q (q (w 0x1ee435581ad036a 0x95408886170c26 0x9e401c408582da 0x56c054823b02ba) (w 0x6d40cb856f0732 0x20243dc86ab035a 0x1430a86170c26 0x1e6403881ff000e)) (q (w 0x1e1c02b878f09a6 0x1e41fc4039805e 0x4543378b7d0d0e 0xe641fe4079899e) (w 0xefc3c3819700f2 0x123401c816f09de 0x1ccc0ff80cd08d6 0x1e3c3cc808501a6))))))) (q (q (q (q (q (q (w 0x1d5c017878700ae 0x1e3a01cc07100d2 0x23c203cc057046e 0x1f6401c841d057a) (w 0x15c3c7802f00f2 0xe603487990eae 0x1eb403cc0e708d5 0x7fc02b803908e2)) (q (w 0xf0425c403980e2 0xe0430a888b107a 0x1214269816d090e 0x1a84399879b08fe) (w 0x11ac06680b701ce 0x1e3c3c3809908e2 0x1c40ff845500ae 0x1dca045c039005e))) (q (q (w 0xf3418c83550836 0x67c16a84cd0f36 0xf8430987450d56 0x1e2049c0d302da) (w 0x22c04987330932 0x1d5c03881ff0072 0x1e3c017878700d2 0x127c091403980ae)) (q (w 0x1d5c15b87330932 0xab42d481c70716 0x67c35a8667045a 0xd0c3ec81d10ee6) (w 0x69418c834b00a2 0x14426a83cc80a3 0x14634684af0f36 0x1d5c1108bcd07cd)))) (q (q (q (w 0xb441b74057803a 0x15bc0c0805700d3 0xbac1e785ab0f36 0x1e6a02bc05108e2) (w 0x1144174856f00d2 0x2dac14c406983a2 0x1c63e581a3052a 0x1c413780d304a1)) (q (w 0xea42a586750c7a 0x11fc00e87570a16 0x134c04f8647090a 0x8ec0a48a7680e3) (w 0x15bc01688c50b4e 0xbe4020879b00e2 0xab40f6801d0eae 0xbac02881610e66))) (q (q (w 0x1a40cd404193a2 0x142020c42d0082 0x62a020c04108e2 0x10b42c8851500ae) (w 0x15e020805108e2 0x15c0bb8ab302c1 0x2fe44178a450402 0x16ac2d781cd0336)) (q (w 0x11c4216836d06d6 0x10600e804100a2 0x1d5c4b78a15013d 0xe44aa8bd480af) (w 0x240ae80b5005e 0x1c027805e8073 0x253a027c0cd0072 0xe4027814f0776))))) (q (q (q (q (w 0x13e08983b88073 0x1092018c0fd0061 0x17e3c38bd50fb2 0x1c2411b406982ee) (w 0x5dc02fc7d900be 0xe402780310f1e 0x8ec4b7829a80e3 0x34c36d874512aa)) (q (w 0x1e1c3ab80710e66 0x27c323827d0bf2 0x1c600e8039009e 0x1ccc018805f0f1d) (w 0x1c403387450db6 0x1e1c3ab827d0bf2 0xe600e8039009e 0xc0a1841705ca))) (q (q (w 0x13e08c8039000a 0x1e643d682bd0109 0x743ab85150082 0x1ccc069805f8e66) (w 0x1e1c0bf878f02ee 0x743ab804f0276 0x1014034404f8232 0x3ac018878f115e)) (q (w 0x8ec12840318072 0x34c02f8bd512aa 0x1e1c0208799057a 0x1e3c00e87570e66) (w 0x2832020c031009e 0x10413e85f90db6 0x1d5c3c380310e66 0x191c4c74031803a)))) (q (q (q (w 0x67c2b786b502b6 0x1e3c3cc82bd021a 0x27cc24780610e66 0x11c406680eb099a) (w 0x132c1dc84c71152 0x13c018814f06ca 0x743ab8039000a 0x1fc4022816c8063)) (q (w 0x199c30e860b001a 0x1ccc0cf886f0d6a 0x3ac26680610eae 0x131c45480cd01e2) (w 0x11c4017814f0772 0x5340cf400d86ca 0x184c30386ab020e 0x34c20d89b30c2e))) (q (q (w 0x3c41554039856e 0x3ac4574041844a 0x4ec3a280390e66 0xc43b9800d0232) (w 0x1d5c1b284710f1e 0x360a788a10082 0x3408985130011 0x22ea006c02f029e)) (q (w 0x34263848f05ea 0xe606684f5029e 0x3401c815908ad 0x8ec0698296801b) (w 0x15bc1c4802d0eae 0x11c413b82670bea 0x1e6401887730592 0xb624987330922)))))) (q (q (q (q (q (w 0x15bc3cd869b0e89 0x3cc497805909ee 0x1dcc44a81470042 0x101400687870062) (w 0xb6016846b0382 0x134c47b853b0541 0x14402c839d0f36 0x14ac29480f30b2a)) (q (w 0x9dc41286b712de 0x841bd83bf04f6 0x343c38773070a 0x7041be80310f1e) (w 0xb4236846b080a 0x10607987728073 0xe423880510042 0xb43c7800d0f0e))) (q (q (w 0x8ec08e400d8062 0x25bc13b85f50536 0x1d5c0068019019a 0xa1411a400d8042) (w 0xc600e8b78805b 0xe608c801d0281 0x1c3a027c1390042 0xbfc1a840518066)) (q (w 0x25c0fd81e680b3 0x145c03583a300ca 0x17e1dd80830f56 0xab40008ab90551) (w 0x232456682bf0f1e 0x11940368003111e 0xeec26581c900be 0x1e84032405f8042)))) (q (q (q (w 0x5541ab87f5041a 0x7400188c9159a 0xeec265806d0042 0xdd402f8509031e) (w 0xeec26484cb0392 0x301c186405f803a 0x18603b8083111e 0x82c030838d07dd)) (q (w 0x17c1b389cb08fa 0x119411780210006 0x9f202fc01d0776 0x8bc1b981830742) (w 0x119427480290042 0xeec264805f09ce 0x641944029809e 0xeec00380030996))) (q (q (w 0xe601c804f8052 0x242027c139009d 0x13c01c405f80ee 0x13e08787728073) (w 0x43b880330e35 0x19e00e804e80c3 0xe1403183e30a31 0x19e00180670a2e)) (q (w 0x19a034c8951175 0x253c00c80690832 0x104c09f83bb0992 0x182033c0290072) (w 0x139c28b846d0916 0x7f42648019118e 0x104c09f894f05ce 0xa400e83bb0006))))) (q (q (q (q (w 0xe94234402980ce 0xd2441083850a06 0xa6014803880c3 0x1d9201cc4a50e9d) (w 0x231c23e871d012a 0x941f883ef070a 0x132c00384470886 0x961dd84c9099a)) (q (w 0xfba033c3870f31 0x4041a089cb08c2 0x64264844300ce 0xeec2658007088e) (w 0xd842b1823b1062 0x9dc42880250a46 0xeec2658405009e 0x2a3c3d283ee804b))) (q (q (w 0x1d5c070803a80cf 0x1014012814f0efe 0x132c01484c9099a 0x1c9c22f40258776) (w 0x6143bf837d0077 0x94406806907de 0x132c26484050032 0x9602780290776)) (q (w 0x60410580e90ee5 0x6540fd88e7007e 0xf8c1ef806503ce 0x20840a9851700c6) (w 0xc314844309e2 0x144c01280290776 0xeec45d84c8807f 0x19604e879a809f)))) (q (q (q (w 0xc64189823b04d1 0x9dc42884cd00ca 0x20841f7806307c6 0x13c01f84c91396) (w 0xfe1dd80030a26 0xddc28b8385088d 0x941dd8007007e 0x1dfc0ba803a807f)) (q (w 0x14240c1803a809f 0xa43bf8405009e 0xe341ba837d0992 0x72428b822f0006) (w 0xeec012803f0996 0x1a5c41184588077 0x101422f827d01c2 0x8bc265837d0efe))) (q (q (w 0xec21584c909ce 0x7240338517151a 0xfc11784cb0992 0xa41dd8003004a) (w 0xc40708038804b 0x1dc014877f0166 0x1a2018c0250106 0x18a401884cb0032)) (q (w 0x8dc54b40318776 0x11b421b847100be 0x18d402e800707da 0xa426484cd013e) (w 0xeec1178031004a 0xc61dd84cb0032 0x1d5c03b80e10165 0xa4018877f004a)))))))) (q (q (q (q (q (q (q (w 0x239426e8712804b 0x9f42fc816f058a 0x17e407081ae8063 0xc443bf827d002a) (w 0x4e408c80290062 0x1d3a018c025027e 0x1ce43a68221063e 0x1c9c07080970302)) (q (w 0x145c145838d0746 0x1dfc1d581c90f56 0xeec00380030622 0x15402d81390232) (w 0xa4012813f0062 0xc6403085cc8063 0x2b0c184875b0a92 0x148c58085d10e9a))) (q (q (w 0x17ec02d81390232 0x4fc13d86c3013e 0x1d9201cc029004a 0x31c3bf803909ba) (w 0x4fc08c80310516 0x131a012c029004a 0x141c5724029829e 0xcc416385ea8063)) (q (w 0x197c4e483cb057e 0x2a6c0a0403984ca 0x1ae4428828e8077 0x9dc15f8523063a) (w 0x242c42783cb0502 0x78c0858108807f 0x314082865f0c8e 0x1d401f8265013e)))) (q (q (q (w 0x30c05f80dd0f0e 0x21c255403f8eca 0x1dbc097875c809f 0x16e2f1811480ab) (w 0x109202ec5e70cf1 0xb3a02fc28b1332 0x4c1ac40618232 0x13405040118022)) (q (w 0x6e410c404b8096 0xf601e8236809b 0x18e52184fb1501 0x4c02283c70135) (w 0x2cc11b86970722 0x1e1413e84310516 0x178a01bc4f9006e 0x1eec3c240658c22))) (q (q (w 0x1a6017800880cf 0x45406d80df00c9 0x12b43d8840f07ba 0x1dfc23b84790b0e) (w 0x1ae0bc848280cb 0x112a036c2230179 0x60c38940718416 0x1de16382be80eb)) (q (w 0x18e3bf858700c5 0xcc34e80750e51 0x1e60ea875480eb 0x20e01d817d1799) (w 0x2163b481dd0ec5 0x18623c80610515 0x5bc02c885d1465 0x213c190806c80b3))))) (q (q (q (q (w 0x27c3b2879b180e 0x9b405281da810f 0x6e408f870b1166 0x82c22583cb176a) (w 0x27c2fd827d0bf2 0x1fc1c8805a8117 0x9f434b810501f2 0x1da202dc337046e)) (q (w 0x18e3b0876300c6 0x36c031805b0f0d 0x10343bf8065006e 0x1a8c2fc80010016) (w 0xfc3ab405b84fa 0xfe3c7805b083a 0x1cc05580770b35 0x132420281190872))) (q (q (w 0x150c1d783c5098a 0x301c29184f30142 0x27c2fd85b30076 0x1d943cc808d0d86) (w 0x148c07b403f807e 0x136c26c81f70f96 0x15c44e4834f040e 0x213c14181b90f32)) (q (w 0x1bd435b879b0642 0x99413b865f0dd2 0x1f2a02dc03f0eca 0x55c0dc83c30866) (w 0x112c48a89c901ee 0x1ba437a86b70d86 0xc8442783610cbe 0x15c41328277011a)))) (q (q (q (w 0x148c3b187930f2a 0x28201fc03f00b6 0x15f417d8543130a 0xc742f986cf0dca) (w 0x16e13b88510636 0x16c0de81b30061 0x16e291844b057e 0x28400780490bdd)) (q (w 0xbf417d828b02de 0x64c372857d0496 0x17e418d831d0be6 0x18e13b885104fa) (w 0xb243998179092d 0x125c0be888e80cb 0x114a032c065057e 0x1ccc0bc8745023e))) (q (q (w 0x1d94032844b0592 0xfe3b98799007e 0x1fa2032ca2905ad 0x5943a140738346) (w 0x60c0284077819e 0xbd2028c7430e4a 0x2934266823708e2 0x162048c14f0052)) (q (w 0x138421d82670582 0x131c20284590722 0x13341e3816901be 0x11e41b881dd059e) (w 0x47c25780910efe 0x17e413286ab0cbe 0x27c31a827d0d2e 0x30c08c87650f32)))))) (q (q (q (q (q (w 0x47c0284091807e 0x5e4019870c80a3 0x1a74028878f02fa 0x101401f814f0efe) (w 0x1a5c08c811f00ee 0x1d943cc809104fa 0xb5a028c79b0186 0x172a03bc3b901e2)) (q (w 0x51415283190402 0xf411b82ad099a 0x334032802708e2 0x9fa01ec2d70516) (w 0x1401e83d10476 0xfc3b2879905ae 0x20c3c7400580a2 0x9f42fc816f000a))) (q (q (w 0x163cd80f300a2 0x2ec01ec0270011 0xf2032c025029e 0xf62038025029e) (w 0x9fc229863b0961 0x1dfc06d828d16a2 0xa2c2fc816f007a 0x14401f876504fa)) (q (w 0x1a043ab4083800a 0xfc00283110efe 0x144041827d0bf2 0x4b40d5860c800b) (w 0x3043408b45127e 0x14601f87610e9a 0x19c16b800b0bd1 0xb04164872f00d6)))) (q (q (q (w 0x49c3c5884f0896 0x3ec190812f0256 0x2e00287650642 0x19e43b85ed052d) (w 0x2df430680730bd5 0x4b4094806701ba 0x1a34238805e80cf 0x5e43b1406b89a6)) (q (w 0xa2c069872900d6 0xae4105833100ce 0x1d843a680c11392 0x197c13b85f50ed2) (w 0x2c00285b304ca 0x4bc2264067807e 0xc842298073896e 0x14132865f00ce))) (q (q (w 0x272402840678016 0x140403c40518ed2 0x22c03986810ea6 0x17d4033877f00a2) (w 0x9f413b865f0bf2 0x142d9800b04ca 0xfa427480708017 0xee403b80ed0ec6)) (q (w 0x7c2028c7690052 0x11641bf8b63146a 0x13340b484c7080a 0x1d8c2c38085059e) (w 0x9f434b86ab013e 0x1da4132865f1392 0x1d2033c77f0232 0x19c11c8243080a))))) (q (q (q (q (w 0x16cc08c80510efe 0x1da401f800b000a 0xee2028c27d0d2e 0x28d401c406580ca) (w 0x272403f8b510bc6 0x36c01cc2650cbe 0x33400780650efe 0x17e4028828b02de)) (q (w 0x2c01f800504fa 0x13b4121400f8ed2 0x146c39940518e92 0xee401480ed00a2) (w 0x1b2014c119029e 0x27c427828d10e2 0x4c01c40518642 0x162009c0b308be))) (q (q (w 0x1014009816901be 0x49c08c82390486 0x17e4132865f0efe 0xb0404f863504fa) (w 0x47c014844b00a2 0x2c01f83210b66 0x1be2009c005001e 0xfac0dc80db04da)) (q (w 0x213c225828b0766 0xc84009803d0efe 0x1401f828d001e 0xc84074400b8016) (w 0x1dcc002800b0eca 0x13740d38b8a800b 0x17d40ef8757048e 0x2e04f863504ee)))) (q (q (q (w 0x2a007c4f31355 0x11ec166400b803a 0x18402683250c92 0x15c3cd8b51059e) (w 0x77c00e835d0f1e 0x38404f85fb0c6a 0x27b434081270232 0x1322009c27d0bf2)) (q (w 0x2a6c279800f0ea2 0x35c34081190026 0x2c188877f03be 0x9ec361827d0bf2) (w 0x2674229400f803a 0x1d4c287840904fe 0x3c005801d096e 0x1e6c03587868027))) (q (q (w 0x30c340877f0f1e 0x2332014c27d0bf2 0x52c00f83d3037a 0x1b8c20281f50676) (w 0x4c408e83db0cb6 0xa4c148807f16a2 0x36406e823b047a 0xa2c13f845302de)) (q (w 0x1a8c01485b30186 0x99413e86e90bf2 0x2c0ef835d0026 0x259c0b7400b801e) (w 0xa2c2fc80a504de 0x3e13e827f08a6 0x37406c805d0705 0x8fc433401381c2))))))) (q (q (q (q (q (q (w 0x2cc14d80810492 0x1d9200fc2770bea 0x204205400b8016 0x5b40b88045034e) (w 0x2a014c61d0c8e 0x5fc0054039897e 0x5401c8756807b 0x74005803d030e)) (q (w 0x4c413181888017 0x160058004802b 0xc1424589db06f5 0xf642c87868073) (w 0x69c5c3835f14e9 0x1d943b982470792 0x27c32386350016 0x1160058772807f))) (q (q (w 0xa340988ba50029 0x2d4200ac005007e 0x107c4c08a35048a 0x1e6c603884f064a) (w 0x543b2809f0bf6 0x8fc19c4015808a 0xafc14a81f5044e 0xfe04f86470896)) (q (w 0x1460ec82230fa9 0x8b415f832f0a19 0x9dc35b82650cbe 0x17615a8bac80b3) (w 0x15403581d50efd 0x2c3ae87790ede 0x1612030c00b0ee2 0x196248830505b6)))) (q (q (q (w 0x15f2033c0150ead 0x1fc5a8824d0dc6 0x8c034406b8102 0x1b60128067000a) (w 0x16c02680630611 0x18d460385230186 0x23404f88090d86 0x1d9400285950016)) (q (w 0x16cc026c06d008a 0x13401e876480b7 0x13602d806d00c2 0x14011802500d1) (w 0x1d7402a800e80b7 0xa1a02ac0150016 0x4c411d8c070186 0x186002805b0eca))) (q (q (w 0xf40308c3b001d 0x5402d80550eca 0x1a82007c04d00ce 0x94004822b03e6) (w 0x5f401d403d8046 0x943c3872d0e3a 0x1dcc3b2807b0012 0x1403380230016)) (q (w 0x2254497400b801e 0x8a40c482b10032 0x11200cc03d034a 0x2c00c8015010e) (w 0x160028067001e 0x94c002400b85f2 0x5619e8004801f 0x1200cc3450009))))) (q (q (q (q (w 0xd2c002403b826e 0x11618b8004807b 0x12026c6ed0009 0x200c002405590fe) (w 0x186353800480b7 0x12031ca390009 0x93c00240679786 0x1b639f800480d3)) (q (w 0x12038c3030009 0x1fdc002407390c2 0x1de368800480eb 0x12010c0210009) (w 0x10dc0024079815e 0x20e0f2800480f7 0x12015c02b0009 0x6c00240859062))) (q (q (w 0xd601a80048037 0x12043ca370009 0x269c002408b8162 0x1600680048123) (w 0xfa006c00b0051 0x2c03540298016 0x2940538ba08017 0x1ae27f8166807f)) (q (w 0x18a049c2e306dd 0x11ac4908aa7005a 0x5ac22e80b7000e 0x32a003c085006a) (w 0xa2c422841508f6 0x6043938187006e 0x23a016c77f02f6 0x11c43ab8237108a)))) (q (q (q (w 0xde5ea805e806b 0xdc3bf88ef0829 0x1e3c3a5823708e2 0x1d5c0c3818102f6) (w 0xde3c3827d0bf2 0x1d5c0d38bcd043d 0x22202fc2811022 0xab449f80551152)) (q (w 0x8ec0b5845d016e 0x940f4807300ce 0x15401b805e80ab 0x17d400381d70eae) (w 0xd4235400784ee 0x61c56b802f005a 0x342016c04d0302 0x11405b802d005e))) (q (q (w 0x1c02d807500f6 0x219a016c041000f 0x89c01f80dd065a 0xa415f80570896) (w 0x1ae40278051051e 0xa041ac86d71022 0x25bc3b98523011a 0x165400385b30eae)) (q (w 0xabc14a4029805a 0x17402c402f847e 0xbc01ac52300a2 0x9dc40886b90bea) (w 0x1e6c4b787730502 0x165400380290eae 0x15cc0b14007805a 0xfc06e8867047e)))))) (q (q (q (q (q (w 0x14c41ac804f003e 0x1ddc3a784d7034e 0x9dc42882810d72 0xf142f18052803f) (w 0x87c25580a10352 0xa52014c2811022 0x64a016c23f0566 0x76429185ef13d2)) (q (w 0x107c01f80dd03c2 0x214414086b90166 0x9dc2fa81a7005a 0x15340248864805b) (w 0x107c25580a10022 0x17c40db401190ce 0x87400b8395037a 0x21a00bc3590062))) (q (q (w 0x2264045402f83ae 0x20400840318332 0x9a401689e90492 0x9ac3cc879b0a46) (w 0x9dc42882810d72 0xbc3ea40118062 0x4400a80930442 0x4a008c2811022)) (q (w 0x3cc00f4013872a 0x562d9801911e6 0x16543cd80350ee5 0x9ac0d380150082) (w 0x4414086b91022 0x149a003c0070eae 0x1ae429188750026 0x1fc14581a70502)))) (q (q (q (w 0x46413e85f902de 0x13c1ac4007800e 0x1e00387568023 0x3e03b800f072d) (w 0x4e30e839b084d 0x5a00ac01911e5 0x148c02580290422 0x6604f86350146)) (q (w 0x2e241ca84750705 0x20410a835915ca 0x15d44ba401f8a46 0x5c0ce81a10556) (w 0x5bc06680a30096 0x88c113801f0166 0x18d413e85f90a46 0x9dc42886b7013e))) (q (q (w 0x1e435e8a26802f 0xcbc15680430bfe 0x16541e582bf0662 0x4200fc2770d6e) (w 0x112a008c213042a 0x1e425582ad0b6e 0x1af45c4819d0422 0x1adc2ca85750bfe)) (q (w 0x7c113822304ee 0x15bc400884c8053 0x1b40b1876f032a 0x2324004823b004a) (w 0x5bc066811900e2 0x17e4011801d0166 0x22016c5b304fa 0x1aa017c0250106))))) (q (q (q (q (w 0x1bc0c6803d0076 0xc141bc80090192 0x741a9803900d2 0x1e2018c0070046) (w 0x1cac2b782df1572 0x1db420783f50aba 0x9dc42887710062 0x1f438a8523002a)) (q (w 0x8c017876f005a 0x74a00ac007003a 0x54032818302fa 0x1f438a802f0ede) (w 0x17e4011801d005a 0x6200ac00704fa 0x2cc0b780130446 0x9f42fc809f0b2a))) (q (q (w 0x157c05683608027 0x2ae4139856f0016 0xf2c15f82ad00f2 0x5400985230022) (w 0x21442ca828d0b66 0x1ca005c00704ee 0x940048091008e 0x5623280068013)) (q (w 0x148c464802912e9 0x21440598013019a 0x152c3e8401384ee 0xd841ac84ab06fe) (w 0xa410a8213002e 0x2043cd8523003e 0x8c2ca801300fe 0x2e003800b002a)))) (q (q (q (w 0x13aa007c02b001d 0x9a42d9800f0022 0xa2c06688c90476 0x5f43a28bd5085e) (w 0xcc3c787870e3a 0x413b885108ca 0x6003800b0012 0xe1c11d84c300c1)) (q (w 0x1eac1b085631496 0xcc3cc871d0a46 0x1034202844108ca 0xc00d80271452) (w 0x1c13b88510002 0xe01080018016 0x12003c00d013d 0x400340058002))) (w 0x1d5c002877f01c2 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h56 h59 h61 h79 h80 h95 h103 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u23 := (R (R (R Z4030 u56 56) u87 87) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u51 := (R (R (R Z4154 u56 56) u115 115) u120 120)
  have u53 := (R (R (R Z4158 u56 56) u117 117) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1109 82),(R u103 Z2044 103),Z3395⟩,⟨(R u23 (R u15 Z317 15) 23),(R u82 Z1323 82),Z2239,Z3668⟩,⟨Z573,Z1464,Z2375,Z3883⟩,⟨(R u80 Z820 80),Z1755,Z2994,Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2102,Z3489⟩,⟨(R u1 Z415 1),Z1381,Z2266,Z3738⟩,⟨(R u15 Z622 15),Z1504,(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨(R u51 (R u23 Z924 23) 51),(R u98 Z1828 98),Z3111,Z4167⟩⟩,⟨⟨Z194,Z1242,(R u98 Z2145 98),Z3575⟩,⟨Z460,Z1407,Z2311,Z3800⟩,⟨(R Z665 u79 79),Z1529,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3951⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),(R Z3202 u61 61),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1280,Z2198,Z3616⟩,⟨(R u15 Z531 15),Z1432,Z2354,Z3847⟩,⟨(R u80 Z711 80),(R (R Z1627 u16 16) u31 31),(R (R Z2935 u59 59) u61 61),Z4055⟩,⟨(R u53 (R u23 Z1039 23) 53),(R u98 Z1950 98),(R Z3290 u56 56),(R u53 (R u23 Z1039 23) 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1119 82),Z2068,Z3437⟩,⟨Z366,(R u82 Z1332 82),Z2250,Z3694⟩,⟨(R Z590 u16 16),(R (R Z1471 u31 31) u61 61),Z2381,Z3890⟩,⟨(R u80 (R Z824 u79 79) 80),Z1781,Z3003,Z4130⟩⟩,⟨⟨Z139,(R u23 Z1188 23),(R Z2112 u97 97),Z3496⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2270,Z3756⟩,⟨(R u15 Z631 15),Z1509,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3924⟩,⟨(R u51 (R u23 Z936 23) 51),(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),(R u51 (R u23 Z936 23) 51)⟩⟩,⟨⟨(R u1 Z207 1),Z1251,(R u98 Z2154 98),Z3586⟩,⟨(R Z509 u66 66),Z1413,(R (R Z2326 u111 111) u125 125),Z3809⟩,⟨(R Z670 u79 79),Z1535,Z2753,Z3959⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z3225 u125 125) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z261,(R Z1286 u81 81),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z546,Z1438,Z2359,Z3858⟩,⟨(R u15 Z735 15),(R u80 Z1644 80),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4063⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R u119 (R u103 Z1994 103) 119),Z3321,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u23 Z1130 23),Z2077,Z3456⟩,⟨(R u80 Z387 80),Z1344,Z2255,Z3718⟩,⟨(R u80 Z597 80),(R (R Z1495 u95 95) u125 125),(R u63 (R u15 Z2398 15) 63),Z3901⟩,⟨(R u80 (R Z828 u79 79) 80),(R u34 Z1800 34),(R Z3016 u114 114),Z4138⟩⟩,⟨⟨Z159,Z1225,(R u34 Z2119 34),Z3540⟩,⟨(R u65 Z437 65),Z1397,Z2283,Z3762⟩,⟨Z643,Z1515,(R u51 Z2656 51),Z3931⟩,⟨Z970,(R u53 Z1872 53),(R Z3123 u128 128),Z970⟩⟩,⟨⟨Z218,(R Z1260 u17 17),(R u98 Z2161 98),Z3594⟩,⟨(R u15 Z517 15),Z1423,Z2331,Z3823⟩,⟨(R Z693 u16 16),Z1540,Z2799,Z4039⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u63 Z3235 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z289,(R u18 Z1297 18),Z2223,Z3637⟩,⟨Z558,Z1443,Z2364,Z3866⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u34 Z1720 34),Z2966,Z4070⟩,⟨(R u18 Z1081 18),Z2011,Z3327,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2091,Z3464⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),Z2259,Z3724⟩,⟨Z618,Z1500,(R Z2459 u16 16),Z3908⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R Z3092 u59 59),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z176,(R (R Z1233 u87 87) u120 120),(R u34 Z2131 34),Z3559⟩,⟨(R u65 Z447 65),Z1401,(R Z2300 u61 61),Z3789⟩,⟨Z653,Z1525,(R (R (R Z2696 u114 114) u115 115) u120 120),Z3944⟩,⟨(R u18 Z981 18),Z1887,(R Z3198 u61 61),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1268,(R Z2191 u59 59),Z3602⟩,⟨(R u15 Z524 15),Z1427,Z2341,Z3837⟩,⟨(R u80 Z700 80),Z1551,Z2920,Z4048⟩,⟨(R u53 (R u23 Z1027 23) 53),(R u98 Z1943 98),(R u63 Z3268 63),(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1306 18),Z2229,Z3644⟩,⟨(R Z563 u79 79),Z1447,Z2369,Z3875⟩,⟨(R u80 Z816 80),(R u98 Z1739 98),(R Z2989 u50 50),Z4078⟩,⟨(R u18 Z1094 18),(R (R Z2034 u39 39) u56 56),Z3337,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),(R u103 Z2046 103),Z3427⟩,⟨(R u103 Z330 103),(R u82 Z1325 82),Z2240,Z3689⟩,⟨(R Z586 u16 16),(R Z1468 u31 31),Z2376,Z3884⟩,⟨(R u80 Z821 80),(R (R Z1768 u33 33) u39 39),Z2995,Z4123⟩⟩,⟨⟨(R u65 Z128 65),(R u23 Z1184 23),Z2103,Z3491⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2267,Z3739⟩,⟨Z625,Z1506,(R u53 (R u51 Z2499 51) 53),Z3917⟩,⟨(R u51 Z926 51),(R u98 Z1829 98),Z3112,(R u51 Z926 51)⟩⟩,⟨⟨(R u1 Z195 1),Z1245,(R u98 Z2148 98),Z3577⟩,⟨Z471,Z1410,Z2320,Z3803⟩,⟨(R Z666 u79 79),Z1530,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3952⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z3220,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),Z2200,Z3617⟩,⟨Z536,Z1433,Z2356,Z3848⟩,⟨(R u80 Z713 80),(R (R Z1629 u16 16) u31 31),(R (R Z2938 u59 59) u61 61),Z4056⟩,⟨(R u53 Z1043 53),(R u103 Z1985 103),Z3317,(R u53 Z1043 53)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),Z2070,Z3439⟩,⟨Z372,Z1337,Z2252,Z3697⟩,⟨(R Z591 u16 16),(R (R Z1473 u31 31) u61 61),(R u63 Z2385 63),Z3891⟩,⟨(R u80 (R Z825 u79 79) 80),(R u103 Z1790 103),Z3004,Z4131⟩⟩,⟨⟨Z141,(R u23 Z1190 23),(R Z2114 u97 97),Z3536⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2271,Z3758⟩,⟨(R u15 Z632 15),Z1510,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3925⟩,⟨(R u51 Z937 51),(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),(R u51 Z937 51)⟩⟩,⟨⟨(R u1 Z211 1),Z1254,(R u98 Z2157 98),Z3589⟩,⟨(R Z510 u66 66),Z1414,(R (R Z2328 u111 111) u125 125),Z3810⟩,⟨Z671,Z1536,(R u53 Z2761 53),Z3960⟩,⟨(R u82 Z1008 82),(R u34 Z1918 34),(R (R Z3226 u125 125) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨Z275,Z1288,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z547,Z1439,Z2361,Z3860⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u80 Z1646 80),(R (R Z2961 u123 123) u125 125),Z4064⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R u119 (R u103 Z1996 103) 119),Z3323,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u23 Z1132 23),Z2080,Z3460⟩,⟨(R u80 Z393 80),Z1355,Z2256,Z3719⟩,⟨(R u80 Z598 80),(R (R Z1496 u95 95) u125 125),(R u63 (R u15 Z2401 15) 63),Z3902⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),(R Z3017 u114 114),Z4139⟩⟩,⟨⟨Z172,(R (R Z1230 u87 87) u120 120),(R u34 Z2122 34),Z3542⟩,⟨(R u65 Z440 65),Z1398,Z2285,Z3763⟩,⟨Z650,Z1516,(R (R Z2673 u50 50) u56 56),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u18 Z971 18),(R (R Z1874 u33 33) u39 39),Z3177,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1262,(R u98 Z2163 98),Z3595⟩,⟨(R u15 Z518 15),Z1424,Z2332,Z3830⟩,⟨(R Z694 u16 16),Z1541,(R (R (R Z2800 u114 114) u117 117) u120 120),Z4040⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1299 18),Z2224,Z3639⟩,⟨(R Z559 u79 79),Z1444,Z2365,Z3868⟩,⟨(R (R u15 Z750 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2969,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u18 Z1083 18),Z2026,Z3328,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2093,Z3465⟩,⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),Z2261,Z3733⟩,⟨(R u15 Z619 15),Z1501,(R Z2460 u16 16),Z3909⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1812 34),(R Z3093 u59 59),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z185,Z1235,(R u34 Z2134 34),Z3560⟩,⟨(R u65 Z449 65),Z1403,(R Z2302 u61 61),Z3793⟩,⟨Z654,Z1526,(R u53 Z2706 53),Z3945⟩,⟨(R u18 Z982 18),(R u103 Z1893 103),(R Z3199 u61 61),(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1273,(R Z2193 u59 59),Z3603⟩,⟨(R u15 Z525 15),Z1428,Z2343,Z3839⟩,⟨(R u80 Z701 80),Z1552,Z2932,Z4049⟩,⟨(R u53 Z1032 53),(R u98 Z1944 98),(R u63 Z3270 63),(R u53 Z1032 53)⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1316 82),Z2230,Z3661⟩,⟨(R Z564 u79 79),Z1452,Z2370,Z3880⟩,⟨(R u80 Z817 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2990 u50 50),Z4114⟩,⟨(R u82 Z1103 82),(R u103 Z2039 103),Z3339,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1114 82),Z2064,Z3432⟩,⟨(R u103 Z333 103),(R u82 Z1329 82),Z2241,Z3690⟩,⟨(R Z587 u16 16),(R (R Z1469 u31 31) u61 61),Z2377,Z3885⟩,⟨(R u80 Z822 80),(R u103 Z1777 103),Z2997,Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u23 Z1185 23),Z2106,Z3493⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2268,Z3741⟩,⟨Z628,Z1507,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3918⟩,⟨(R u23 Z934 23),(R u98 Z1836 98),Z3113,(R u23 Z934 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,(R u98 Z2151 98),Z3578⟩,⟨Z472,Z1411,(R (R Z2323 u111 111) u125 125),Z3805⟩,⟨(R Z667 u79 79),Z1533,(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u82 Z999 82),(R u34 Z1911 34),Z3222,(R u82 Z999 82)⟩⟩,⟨⟨Z244,(R Z1283 u81 81),Z2205,Z3618⟩,⟨Z541,Z1436,Z2357,Z3849⟩,⟨Z716,(R (R Z1630 u16 16) u31 31),Z2948,(R (R Z4061 u56 56) u120 120)⟩,⟨Z1057,(R u119 (R u103 Z1987 103) 119),Z3318,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1121 82),Z2074,Z3445⟩,⟨(R Z374 u16 16),Z1341,Z2253,Z3701⟩,⟨(R u80 Z592 80),Z1478,(R u63 (R u15 Z2392 15) 63),Z3895⟩,⟨(R u80 (R Z826 u79 79) 80),(R (R Z1796 u97 97) u115 115),Z3007,Z4132⟩⟩,⟨⟨Z146,Z1199,(R Z2115 u97 97),Z3538⟩,⟨(R u1 Z426 1),Z1394,Z2275,Z3759⟩,⟨(R u15 Z633 15),Z1512,Z2647,Z3929⟩,⟨Z951,Z1850,(R Z3121 u123 123),Z951⟩⟩,⟨⟨(R u1 Z212 1),(R Z1256 u17 17),(R u98 Z2158 98),Z3591⟩,⟨Z512,Z1420,Z2329,Z3813⟩,⟨Z690,Z1538,(R u53 Z2762 53),Z4034⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨Z276,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨Z548,Z1440,Z2362,Z3861⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u80 Z1649 80),(R (R (R Z2964 u113 113) u123 123) u125 125),Z4068⟩,⟨Z1076,(R u119 (R u103 Z2003 103) 119),Z3324,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u23 Z1135 23),Z2083,Z3462⟩,⟨(R u80 Z399 80),(R (R Z1363 u31 31) u59 59),Z2257,Z3721⟩,⟨(R u80 Z604 80),(R (R Z1497 u95 95) u125 125),Z2435,Z3903⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z3071,Z4140⟩⟩,⟨⟨Z173,(R (R Z1231 u87 87) u120 120),(R u34 Z2125 34),Z3543⟩,⟨(R u65 Z443 65),Z1399,(R Z2297 u61 61),Z3764⟩,⟨Z651,Z1519,Z2693,Z3938⟩,⟨(R u18 Z972 18),(R u103 Z1880 103),Z3190,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1265,Z2170,Z3596⟩,⟨(R u15 Z519 15),Z1425,Z2333,Z3833⟩,⟨(R Z695 u16 16),Z1542,(R (R (R Z2802 u114 114) u117 117) u120 120),Z4041⟩,⟨Z1021,(R u98 Z1938 98),(R u63 Z3265 63),Z1021⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1303 18),Z2227,Z3641⟩,⟨(R Z560 u79 79),Z1445,Z2367,Z3873⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),Z2972,Z4076⟩,⟨(R u18 Z1087 18),Z2029,Z3333,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2094,Z3467⟩,⟨(R u1 Z411 1),Z1370,Z2262,Z3735⟩,⟨(R u15 Z620 15),Z1502,(R u80 Z2474 80),(R (R Z3914 u56 56) u120 120)⟩,⟨Z917,(R u34 Z1813 34),(R Z3094 u59 59),Z4165⟩⟩,⟨⟨(R Z188 u66 66),Z1236,(R u34 Z2137 34),Z3561⟩,⟨(R u65 Z450 65),Z1404,Z2307,Z3794⟩,⟨Z663,Z1527,(R u53 Z2707 53),Z3946⟩,⟨(R u18 Z983 18),(R (R Z1903 u97 97) u117 117),(R Z3200 u61 61),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1274,(R Z2195 u59 59),Z3613⟩,⟨(R u15 Z529 15),Z1429,Z2345,Z3840⟩,⟨Z704,Z1606,(R (R Z2933 u59 59) u61 61),Z4050⟩,⟨(R u23 Z1037 23),(R u98 Z1948 98),(R u63 Z3271 63),(R u23 Z1037 23)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u82 Z1319 82),Z2233,Z3663⟩,⟨Z565,Z1453,Z2371,Z3881⟩,⟨(R u80 Z818 80),Z1746,(R Z2991 u50 50),Z4115⟩,⟨(R u82 Z1107 82),(R u103 Z2041 103),Z3341,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),Z2067,Z3434⟩,⟨(R (R Z347 u79 79) u87 87),(R u82 Z1331 82),Z2242,Z3691⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),Z2380,Z3886⟩,⟨(R u80 Z823 80),(R u103 Z1779 103),Z2998,(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1187 23),Z2109,Z3495⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),Z2269,Z3745⟩,⟨(R u15 Z630 15),Z1508,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3923⟩,⟨(R u51 (R u23 Z935 23) 51),(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R u51 (R u23 Z935 23) 51)⟩⟩,⟨⟨(R u1 Z206 1),Z1248,(R u98 Z2152 98),Z3579⟩,⟨(R Z507 u66 66),Z1412,(R (R Z2325 u111 111) u125 125),Z3806⟩,⟨(R Z668 u79 79),Z1534,(R (R (R u53 Z2726 53) u55 55) u61 61),Z3958⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R (R Z3224 u125 125) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z249,(R Z1285 u81 81),Z2211,Z3619⟩,⟨Z542,Z1437,Z2358,Z3854⟩,⟨Z722,(R (R Z1631 u16 16) u31 31),(R (R (R Z2959 u113 113) u123 123) u125 125),Z4062⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R u119 (R u103 Z1990 103) 119),Z3319,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1126,Z2076,Z3452⟩,⟨(R Z378 u16 16),Z1343,Z2254,Z3715⟩,⟨(R u80 Z596 80),Z1479,(R u63 Z2394 63),Z3896⟩,⟨(R u80 (R Z827 u79 79) 80),Z1799,(R Z3015 u114 114),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z158,Z1222,(R Z2116 u97 97),Z3539⟩,⟨(R u65 Z434 65),Z1395,Z2276,Z3760⟩,⟨(R u15 Z634 15),Z1513,(R u51 Z2655 51),Z3930⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),Z1852,(R (R Z3122 u123 123) u128 128),(R (R (R Z966 u81 81) u87 87) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1259 u17 17),(R u98 Z2160 98),Z3593⟩,⟨(R u15 Z513 15),Z1421,Z2330,Z3817⟩,⟨(R Z692 u16 16),Z1539,(R (R Z2779 u50 50) u56 56),Z4035⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R Z3229 u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨Z277,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z554,Z1441,Z2363,Z3864⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1654 u95 95) u128 128),Z2965,Z4069⟩,⟨(R u18 Z1077 18),(R (R u103 Z2006 103) u111 111),Z3325,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u23 Z1141 23),(R Z2088 u33 33),Z3463⟩,⟨Z402,(R (R Z1364 u31 31) u59 59),Z2258,Z3722⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R Z2458 u16 16),Z3907⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z3087,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z174,(R (R Z1232 u87 87) u120 120),(R u34 Z2126 34),Z3553⟩,⟨(R u65 Z446 65),Z1400,(R Z2299 u61 61),Z3787⟩,⟨Z652,Z1520,(R (R (R Z2695 u114 114) u115 115) u120 120),Z3939⟩,⟨(R u18 Z974 18),(R u103 Z1882 103),Z3195,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1267,Z2174,Z3601⟩,⟨Z522,Z1426,Z2339,Z3835⟩,⟨(R u80 Z698 80),Z1547,Z2912,(R (R Z4046 u56 56) u120 120)⟩,⟨Z1023,(R u98 Z1942 98),(R u63 Z3267 63),Z1023⟩⟩,⟨⟨Z300,(R u18 Z1305 18),Z2228,Z3642⟩,⟨(R Z561 u79 79),Z1446,Z2368,Z3874⟩,⟨(R u80 Z815 80),(R u98 Z1736 98),Z2978,Z4077⟩,⟨(R u18 Z1089 18),(R (R Z2032 u39 39) u56 56),Z3335,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2096,Z3488⟩,⟨(R u1 Z414 1),Z1375,Z2265,Z3737⟩,⟨(R u15 Z621 15),Z1503,(R u80 Z2476 80),Z3915⟩,⟨(R u23 Z922 23),(R u98 Z1827 98),(R Z3096 u59 59),Z4166⟩⟩,⟨⟨(R Z191 u66 66),Z1239,Z2140,Z3574⟩,⟨(R u65 Z452 65),Z1406,Z2309,Z3799⟩,⟨Z664,Z1528,(R u53 Z2719 53),Z3950⟩,⟨(R u18 Z985 18),Z1905,(R Z3201 u61 61),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R Z2196 u59 59),Z3614⟩,⟨(R u15 Z530 15),Z1430,Z2348,Z3841⟩,⟨(R u80 Z710 80),Z1617,(R (R Z2934 u59 59) u61 61),Z4054⟩,⟨(R u53 (R u23 Z1038 23) 53),(R u98 Z1949 98),(R u63 Z3274 63),(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u82 Z1322 82),Z2236,Z3665⟩,⟨Z568,Z1455,Z2374,Z3882⟩,⟨(R u80 Z819 80),(R u51 Z1754 51),Z2992,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u82 Z1108 82),(R u103 Z2042 103),Z3363,(R u82 Z1108 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
