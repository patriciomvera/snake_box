import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2501643 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129205167055019) (lf 999912930287337614) (lf 1056889)) (node (lf 113809185431687) (lf 106114751733905) (lf 48934106603545) (lf 3293509)) (node (lf 100615582834823) (lf 103916399648939) (lf 1892455) (lf 3383707)) (node (lf 10805813401) (lf 127007486173319) (lf 7584194605) (lf 113262583201856))) (node (node (lf 13355835527) (lf 12685025453) (lf 16174948553) (lf 3514795)) (node (lf 114909770817679) (lf 102816619602099) (lf 14564368537) (lf 3440987)) (node (lf 119307280507029) (lf 35738222026781) (lf 1908841) (lf 85772107743256)) (node (lf 30239724216359) (lf 15638077641) (lf 132507057856721) (lf 136354877866086))) (node (node (lf 9597722763) (lf 97318524510375) (lf 14228807826) (lf 3162407)) (node (lf 10403094675) (lf 1499191) (lf 6241820701) (lf 3359083)) (node (lf 3959660571) (lf 864795044384964764) (lf 136905372803273) (lf 117658213859356)) (node (lf 127005338427527) (lf 1679437) (lf 8121131061) (lf 127005338427527))) (node (node (lf 112710479093899) (lf 62126769446957) (lf 12617996333166656897046) (lf 3506487)) (node (lf 99516339658901) (lf 35737953558569) (lf 14967054497) (lf 3252619)) (node (lf 121506572181645) (lf 1745097) (lf 138004616011979) (lf 131953073193006)) (node (lf 1044931881915957384) (lf 8707854109071898132620) (lf 136905574121688) (lf 1044931881915957384)))) (node (node (node (lf 9799024774) (lf 1053937981860438154) (lf 62127843434513) (lf 8658034753)) (node (lf 783705509597364358) (lf 7084346957107568115856) (lf 66526426865689) (lf 3408207)) (node (lf 118209782145159) (lf 138001394393243) (lf 1612345848116297798) (lf 3506559)) (node (lf 106113677861009) (lf 1035945575462789254) (lf 130307900154029) (lf 136352327729216))) (node (node (lf 13745036271623) (lf 15906349229) (lf 8855378520966094717072) (lf 3375377)) (node (lf 114910844690577) (lf 100067639189650) (lf 16711884953) (lf 3514795)) (node (lf 119307280490633) (lf 4362575925) (lf 66527500755017) (lf 105563317338136)) (node (lf 56628540203047) (lf 15638012041) (lf 132506990739664) (lf 56628540203047))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 14564368595) (lf 3244331)) (node (lf 14161207443) (lf 1396146674501828630) (lf 121510263619740) (lf 3309933)) (node (lf 102814874558611) (lf 11806492703664571351088) (lf 1117024664621465768) (lf 136349911810076)) (node (lf 1035927981128999046) (lf 7315529805) (lf 8121131061) (lf 1035927981128999046))) (node (node (lf 918828891648401546) (lf 106114751783085) (lf 119311441748119) (lf 3506491)) (node (lf 954848893111279762) (lf 66524279136297) (lf 14832771233) (lf 3449251)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 138004481728683) (lf 113261912113206)) (node (lf 32438747488267) (lf 43435743043599) (lf 136905574121688) (lf 32438747488267)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 14027448521) (lf 3195139)) (node (lf 927837190347636870) (lf 32439284441139) (lf 119311441764505) (lf 3359063)) (node (lf 963870386017198214) (lf 846779546229620890) (lf 128108608643239) (lf 95667175669776)) (node (lf 864779649611399312) (lf 5973352521) (lf 130307833036972) (lf 131955220676686))) (node (node (lf 900812294115631238) (lf 26941189349415) (lf 696403) (lf 3244321)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 1558297154291384394) (lf 3359079)) (node (lf 972861642219094152) (lf 106115557187765) (lf 13282160193960348811304) (lf 128653061865496)) (node (lf 10847144912192706764806) (lf 5302214667) (lf 1085497268139327664) (lf 10847144912192706764806))) (node (node (lf 13624500363) (lf 96218677297294) (lf 16443449557) (lf 3440943)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 6376054863) (lf 3457393)) (node (lf 102265051635850) (lf 106115557105825) (lf 1925227) (lf 1572928)) (node (lf 7046832169) (lf 15906480331) (lf 2039929) (lf 7046832169))) (node (node (lf 25839664226311) (lf 97318524493969) (lf 122609976533143) (lf 3408193)) (node (lf 30238247673875) (lf 66524279119897) (lf 122060556337312) (lf 3219847)) (node (lf 1318945) (lf 56630687883271) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 10994736874783114616842) (lf 12322848423038629232654) (lf 1711438234930479196) (lf 10994736874783114616842)))) (node (node (node (lf 10134560903) (lf 11879686315) (lf 14027448465) (lf 3350935)) (node (lf 82208726765350394861289480) (lf 3959873587) (lf 136903762043081) (lf 3490135)) (node (lf 48930482233367) (lf 1126002723126591642) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 1482921) (lf 14564270279) (lf 13577380161132188991568) (lf 131955757547606))) (node (node (lf 2885804043) (lf 1360113478899417126) (lf 679955) (lf 3195173)) (node (lf 3422740499) (lf 16443154611) (lf 1810525) (lf 3539303)) (node (lf 32437539397651) (lf 103916399599773) (lf 132506789404873) (lf 100066027552796)) (node (lf 100616656707719) (lf 129206509461643) (lf 203417436438578) (lf 100616656707719))) (node (node (lf 42333143965709) (lf 35737416622097) (lf 1761367) (lf 3162419)) (node (lf 99516071190675) (lf 100617260679318) (lf 14967087321) (lf 3424627)) (node (lf 51129505521691) (lf 106115489988768) (lf 1630362445917470762) (lf 1917034)) (node (lf 15637749927) (lf 14027432077) (lf 13872528070710125199416) (lf 15637749927))) (node (node (lf 43433863536647) (lf 132503030849681) (lf 999917878962077846) (lf 3547567)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 7181492323) (lf 3441021)) (node (lf 35736342700049) (lf 127008023060679) (lf 7584194667) (lf 126456320278586)) (node (lf 129204361732267) (lf 999913480378728646) (lf 1056863) (lf 129204361732267))))) (node (node (node (node (lf 1138823) (lf 129204361715851) (lf 1712209) (lf 1056881)) (node (lf 113811198713999) (lf 132504104607913) (lf 66526426882121) (lf 3342661)) (node (lf 118207768879239) (lf 103916399648923) (lf 57731273482311) (lf 3408255)) (node (lf 106113677893777) (lf 127008023044231) (lf 13429734148749316948012) (lf 126456722931776))) (node (node (lf 11208417415) (lf 11879686285) (lf 14027399313) (lf 3547567)) (node (lf 114910844559503) (lf 100617462112403) (lf 136903762026649) (lf 3490139)) (node (lf 119307817394327) (lf 4362575931) (lf 66528037642343) (lf 1245208)) (node (lf 56628003282983) (lf 14027399305) (lf 132507057856689) (lf 131957099724906))) (node (node (lf 10403029131) (lf 97318524510351) (lf 14363025554) (lf 3211559)) (node (lf 12013707411) (lf 31339772796967) (lf 6241755165) (lf 3391851)) (node (lf 3959644179) (lf 1581121) (lf 136905372803241) (lf 126454307012636)) (node (lf 127005875298439) (lf 5436448843) (lf 958549) (lf 127005875298439))) (node (node (lf 95118293082253) (lf 62126769446953) (lf 12617996333166656798742) (lf 3522871)) (node (lf 117108525703317) (lf 35737953558553) (lf 14966988961) (lf 3375481)) (node (lf 121508719730837) (lf 1745101) (lf 138004616011947) (lf 136351119769646)) (node (lf 1400875) (lf 1695823) (lf 16712106216) (lf 1400875)))) (node (node (node (lf 1543626759) (lf 1053944578930204810) (lf 14027448525) (lf 8657969217)) (node (lf 927820697673220230) (lf 8855234388183685070992) (lf 66526426767385) (lf 3457359)) (node (lf 819738705199775878) (lf 138001260109995) (lf 1612345848116297766) (lf 3539327)) (node (lf 10805780625) (lf 5436416071) (lf 132507057627309) (lf 117661569302606))) (node (node (lf 84122371432583) (lf 15906218125) (lf 1728595) (lf 3244315)) (node (lf 6493974569610265067656) (lf 102266662445202) (lf 136903761928345) (lf 3162467)) (node (lf 720660063086346376) (lf 4362575917) (lf 66527500754985) (lf 113259898847256)) (node (lf 56628003266567) (lf 1663051) (lf 132506990739632) (lf 56628003266567))) (node (node (lf 13624270987) (lf 96768768688294) (lf 14832804051) (lf 3309867)) (node (lf 12013756563) (lf 1396146674501730326) (lf 1826911) (lf 3375473)) (node (lf 102814874558603) (lf 11806492703664571351072) (lf 1080992019110232232) (lf 1425454)) (node (lf 1384489) (lf 7315628109) (lf 136905641074869) (lf 1384489))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 122610110881943) (lf 3522875)) (node (lf 954862087250813074) (lf 66524279136281) (lf 14564335777) (lf 3473785)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 138004481532075) (lf 126456051843126)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 16846250171) (lf 58827831894059)))) (node (node (node (lf 4764917767) (lf 7315234859) (lf 132505178595529) (lf 3227907)) (node (lf 1187857) (lf 3691421747) (lf 14564384969) (lf 3408215)) (node (lf 963870385950048390) (lf 1126003273486450858) (lf 128108608413863) (lf 102264245534736)) (node (lf 368681) (lf 7047094345) (lf 131957301805228) (lf 136353267253326))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 712787) (lf 3293473)) (node (lf 7674638256168252850312) (lf 7852204085) (lf 1558297154291384346) (lf 3408231)) (node (lf 972865490711134344) (lf 106115557187757) (lf 13282196222757367775272) (lf 131951596797976)) (node (lf 100617059377319) (lf 7181262859) (lf 7852417075) (lf 100617059377319))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 16443482325) (lf 3457327)) (node (lf 15944596496403) (lf 12282380454) (lf 1827031) (lf 3482023)) (node (lf 102264984453258) (lf 106115489988768) (lf 59930565173323) (lf 1687630)) (node (lf 7046897705) (lf 13758980237) (lf 66528306077753) (lf 7046897705))) (node (node (lf 43431850270727) (lf 132503030849705) (lf 999917878962176198) (lf 3440961)) (node (lf 47830433718291) (lf 66524816023593) (lf 122060287901856) (lf 3375485)) (node (lf 18143888220177) (lf 12027664488512367419398) (lf 1126029664986939562) (lf 105565599039546)) (node (lf 10994736881380184383498) (lf 114912858300615) (lf 1711438234930479164) (lf 10994736881380184383498)))) (node (node (node (lf 11208302727) (lf 12684992683) (lf 132505178595473) (lf 3416479)) (node (lf 82209907356971112272592904) (lf 3691405331) (lf 119311441666201) (lf 3539287)) (node (lf 31337759301641) (lf 1548349) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 1482925) (lf 15638012103) (lf 13577380161132188991536) (lf 136353804124246))) (node (node (lf 5033287691) (lf 1360113478899417102) (lf 118211795902611) (lf 3227941)) (node (lf 5570224147) (lf 12685058197) (lf 761941) (lf 3178857)) (node (lf 1946378259) (lf 106115557138589) (lf 132506789404841) (lf 102265050841116)) (node (lf 127005875314855) (lf 113263389532298) (lf 203416228479026) (lf 127005875314855))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 48934106587159) (lf 3359031)) (node (lf 117108257235091) (lf 35737953558581) (lf 14967087313) (lf 3473779)) (node (lf 85837127663781805736280084) (lf 12953452704) (lf 1630362445917274154) (lf 1966192)) (node (lf 11879653513) (lf 15906611405) (lf 13872528070710125068344) (lf 11879653513))) (node (node (lf 96216999387275) (lf 106114751766673) (lf 999917328870719638) (lf 3178821)) (node (lf 47832446984199) (lf 1414163272303001626) (lf 194620672491619) (lf 3473789)) (node (lf 1297054836503805968) (lf 127007083520135) (lf 7315742797) (lf 128655343566906)) (node (lf 102815948431499) (lf 936862535504150670) (lf 25636634718) (lf 102815948431499))))) (node (node (node (node (lf 1204359) (lf 129205167022219) (lf 62127843434573) (lf 1056833)) (node (lf 113811198697611) (lf 132503030800529) (lf 48934106505241) (lf 3162439)) (node (lf 118209782161559) (lf 138001394393267) (lf 57731273482279) (lf 3441023)) (node (lf 10805813393) (lf 963883583378350214) (lf 132507057873101) (lf 128655746220096))) (node (node (lf 13355901063) (lf 15906250925) (lf 132505178546321) (lf 3383707)) (node (lf 114908697043081) (lf 102816485367955) (lf 16711885001) (lf 3539291)) (node (lf 119307280507017) (lf 4094124077) (lf 62129454243913) (lf 100065759117336)) (node (lf 56628540153895) (lf 15638143177) (lf 132507057660081) (lf 136355146301546))) (node (node (lf 11476770955) (lf 97318524477583) (lf 1744981) (lf 3309863)) (node (lf 10403111059) (lf 31339772796951) (lf 14832803997) (lf 3457387)) (node (lf 3959644171) (lf 35738222010401) (lf 132506789159081) (lf 128653330300956)) (node (lf 819750800968704134) (lf 6241755211) (lf 958517) (lf 819750800968704134))) (node (node (lf 112710479126669) (lf 62125695639569) (lf 12617996332616565440534) (lf 3359035)) (node (lf 117110136316053) (lf 66524816023607) (lf 14832836817) (lf 3408249)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 130307900137643) (lf 102266795671606)) (node (lf 32438747504683) (lf 44535523139655) (lf 16712106200) (lf 32438747504683)))) (node (node (node (lf 2617368583) (lf 1417261) (lf 132505178595533) (lf 3162371)) (node (lf 927837190414786698) (lf 8855301943827363070096) (lf 14564384981) (lf 3490127)) (node (lf 963853893275631750) (lf 138001260109979) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 12953329817) (lf 5973286983) (lf 131957302051020) (lf 126457662455886))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 5839167571) (lf 3522845)) (node (lf 7674566190327676371080) (lf 1482805) (lf 9150562459341049888920) (lf 3309923)) (node (lf 7969714099905612644488) (lf 4362575901) (lf 66528037642313) (lf 117657945423896)) (node (lf 56628540137479) (lf 5302231115) (lf 132506990543024) (lf 56628540137479))) (node (node (lf 11476885643) (lf 96768768688270) (lf 16443416787) (lf 3359023)) (node (lf 14161240211) (lf 1396146124410372118) (lf 778327) (lf 3408241)) (node (lf 85772310036618) (lf 11806492703664571285536) (lf 1117020816129196200) (lf 1490998)) (node (lf 3825541159) (lf 14027432139) (lf 16645005524) (lf 3825541159))) (node (node (lf 1171471) (lf 132503030849709) (lf 119311441649815) (lf 3350935)) (node (lf 954862087519248530) (lf 35737953542169) (lf 122060556402896) (lf 3539321)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 1126029664987136202) (lf 128655075131446)) (node (lf 58827026554891) (lf 12322848423588720623630) (lf 16846241978) (lf 58827026554891)))) (node (node (node (lf 4765048839) (lf 4094042157) (lf 114912858284177) (lf 3293443)) (node (lf 44532435656719) (lf 3959857203) (lf 16711885015) (lf 3424599)) (node (lf 1253401) (lf 1126003273486450842) (lf 127558852821190) (lf 105562780467216)) (node (lf 160532187676712) (lf 7047159881) (lf 1974385) (lf 126458199326806))) (node (node (lf 1138699) (lf 26941189316623) (lf 5839151123) (lf 3326241)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 1558297154291318810) (lf 3424615)) (node (lf 972865490711117960) (lf 106115557187741) (lf 13282196226605859799080) (lf 136349643374616)) (node (lf 96218610196615) (lf 129206509478091) (lf 203417436569682) (lf 96218610196615))) (node (node (lf 15944059559947) (lf 35737416622125) (lf 14832803989) (lf 3506479)) (node (lf 46731190542357) (lf 12282380438) (lf 1827023) (lf 3359091)) (node (lf 1286173) (lf 12953551024) (lf 59930564976683) (lf 1753174)) (node (lf 11879653543) (lf 14832771277) (lf 66527500640313) (lf 11879653543))) (node (node (lf 43433863553039) (lf 106114751783057) (lf 999917878962176150) (lf 3473729)) (node (lf 47830433718279) (lf 66524816023577) (lf 120960776274080) (lf 3391869)) (node (lf 35736342732825) (lf 118211393167559) (lf 1126029114627145898) (lf 113262180548666)) (node (lf 102816082665643) (lf 114912858300559) (lf 1711438234930348092) (lf 102816082665643)))) (node (node (node (lf 10134610055) (lf 11611234445) (lf 16174948557) (lf 3449251)) (node (lf 88520417992841) (lf 3959840787) (lf 136903762043033) (lf 3359067)) (node (lf 48932092846103) (lf 35738222026805) (lf 127558852591782) (lf 131951059927056)) (node (lf 12081004712) (lf 13490512009) (lf 13577380161132188794928) (lf 128658296356966))) (node (node (lf 2885902347) (lf 1360113478899384334) (lf 14363033811) (lf 3309861)) (node (lf 5570453523) (lf 16443220149) (lf 761933) (lf 3211625)) (node (lf 32437539397643) (lf 106115557073053) (lf 136904835915977) (lf 105563585773596)) (node (lf 100617059360903) (lf 128656552321162) (lf 2007157) (lf 100617059360903))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 48934106488855) (lf 3424567)) (node (lf 99516339626131) (lf 31339772813337) (lf 14967087265) (lf 3506547)) (node (lf 85837127663781805736280076) (lf 178126521466952) (lf 1630361895557480490) (lf 2031736)) (node (lf 15637815465) (lf 14832738445) (lf 13872528070709319761976) (lf 15637815465))) (node (node (lf 113809185431691) (lf 132504104607917) (lf 1777753) (lf 3195205)) (node (lf 100615582834835) (lf 1414163272302936090) (lf 1884387) (lf 3539325)) (node (lf 88521223381137) (lf 127008023109831) (lf 7315742765) (lf 131953878499386)) (node (lf 129205167038635) (lf 999913480378728590) (lf 2056415) (lf 129205167038635))))) (node (node (node (node (lf 1204363) (lf 837765199746654346) (lf 62127843434569) (lf 8658034801)) (node (lf 113811198697607) (lf 132504104607889) (lf 66526426882073) (lf 3211591)) (node (lf 118209782145171) (lf 138001394393259) (lf 57731273252903) (lf 3473791)) (node (lf 12953329821) (lf 1035941177416278150) (lf 132507057873069) (lf 131954281152576))) (node (node (lf 13356032135) (lf 12684992653) (lf 16174948497) (lf 3522823)) (node (lf 114910844559497) (lf 102816619585683) (lf 14564270233) (lf 3318163)) (node (lf 119307817394325) (lf 4094124061) (lf 62129454243881) (lf 102264782405656)) (node (lf 30239724199943) (lf 14564270217) (lf 132506789224625) (lf 136355548954736))) (node (node (lf 10403045515) (lf 96218744414351) (lf 6241853525) (lf 3162411)) (node (lf 12013723795) (lf 1396146674501828646) (lf 14832738461) (lf 3244397)) (node (lf 10404224881745549475850) (lf 35737953509409) (lf 136904835670185) (lf 131951865233436)) (node (lf 1035923583082487942) (lf 6241787981) (lf 8121131093) (lf 1035923583082487942))) (node (node (lf 774704907479523466) (lf 62126769446929) (lf 119311441748167) (lf 3391803)) (node (lf 117110136348821) (lf 31339772715033) (lf 14832836769) (lf 3424633)) (node (lf 8117288054694580748428) (lf 1630279) (lf 138004481728715) (lf 105565330604086)) (node (lf 58827026571307) (lf 44535523106831) (lf 16712007896) (lf 58827026571307)))) (node (node (node (lf 4764852231) (lf 3288703019) (lf 114912858316945) (lf 3187075)) (node (lf 927837190414786694) (lf 1466419) (lf 136903762043093) (lf 3539279)) (node (lf 963870386017198226) (lf 138001260044443) (lf 1612345298024710182) (lf 1179664)) (node (lf 12953329809) (lf 7047028807) (lf 131957302050988) (lf 128656685744206))) (node (node (lf 110511187435657) (lf 1433647) (lf 5839167571) (lf 3178785)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 6241804315) (lf 3342691)) (node (lf 972865490711134356) (lf 4094009373) (lf 66528037642281) (lf 126454038577176)) (node (lf 10847144907794660253702) (lf 7181295691) (lf 132506722107568) (lf 10847144907794660253702))) (node (node (lf 13624369291) (lf 96768768655502) (lf 14832836821) (lf 3408175)) (node (lf 14161436819) (lf 100617327796375) (lf 778319) (lf 3441009)) (node (lf 102265051635858) (lf 11806492703664302850080) (lf 1117024664621220008) (lf 1523770)) (node (lf 3825606697) (lf 14832738507) (lf 16443408564) (lf 3825606697))) (node (node (lf 43431850270731) (lf 106114751783081) (lf 118211661586583) (lf 3375425)) (node (lf 1237015) (lf 66524816023605) (lf 122060556402848) (lf 3187075)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 1126029664987136170) (lf 131953610063926)) (node (lf 10994520702001000833034) (lf 12322848423588720590862) (lf 7852630109) (lf 10994520702001000833034)))) (node (node (node (lf 79187223900077411688054791) (lf 7315267629) (lf 16174948559) (lf 3326211)) (node (lf 44533509529617) (lf 32439284424723) (lf 14564384921) (lf 3473751)) (node (lf 48929945346069) (lf 1126003273486385306) (lf 127558852821158) (lf 117657408552976)) (node (lf 1417385) (lf 14027399367) (lf 62129722695729) (lf 128657222615126))) (node (node (lf 1812062219) (lf 25841409253391) (lf 5839151123) (lf 3178789)) (node (lf 1204243) (lf 12148170901) (lf 1558297153620230170) (lf 3457383)) (node (lf 1269787) (lf 103916399665309) (lf 136905372803303) (lf 1277980)) (node (lf 127005338443943) (lf 113813212455051) (lf 203417436569650) (lf 127005338443943))) (node (node (lf 24740957921293) (lf 35737416622121) (lf 16443416725) (lf 3522863)) (node (lf 86321931657363) (lf 12282282134) (lf 14967038159) (lf 3391859)) (node (lf 33537319477275) (lf 12953551008) (lf 1630362445917470794) (lf 1884262)) (node (lf 11342766217) (lf 15906513101) (lf 13872528070710125199448) (lf 11342766217))) (node (node (lf 43433863536651) (lf 132504104607919) (lf 972895731106496662) (lf 3522881)) (node (lf 47832447000599) (lf 1531963) (lf 1859683) (lf 3416479)) (node (lf 35736342732817) (lf 127007486189767) (lf 1941613) (lf 117660227125306)) (node (lf 96218878664843) (lf 114912858267791) (lf 1711438234393477180) (lf 96218878664843)))) (node (node (node (lf 11208351879) (lf 15906218155) (lf 14027432081) (lf 3482023)) (node (lf 97317584773263) (lf 11289668611578937106450) (lf 16711885013) (lf 3391835)) (node (lf 48932092911641) (lf 35738222026797) (lf 127008761233574) (lf 136349106503696)) (node (lf 1368103) (lf 14564335817) (lf 13577380161131920359472) (lf 131956831289446))) (node (node (lf 5033517067) (lf 1360112928808026126) (lf 117661972979858) (lf 3326245)) (node (lf 10134659219) (lf 1098981675319574676) (lf 761885) (lf 3342697)) (node (lf 1946378251) (lf 851282596235411612) (lf 136904835915945) (lf 113260167282716)) (node (lf 127005875364007) (lf 128656686538890) (lf 991349) (lf 127005875364007))) (node (node (lf 112709673787531) (lf 35737416605713) (lf 12617996333166656897094) (lf 3473719)) (node (lf 117108525670547) (lf 66524279136309) (lf 14967054545) (lf 3539315)) (node (lf 103914386186389) (lf 1679561) (lf 130307900334251) (lf 105564793733166)) (node (lf 15637749897) (lf 15906480269) (lf 136905641238745) (lf 15637749897))) (node (node (lf 96216999387271) (lf 132503030833297) (lf 66526426882133) (lf 3227973)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 1917155) (lf 3359103)) (node (lf 106113677893785) (lf 118211393151111) (lf 7584194637) (lf 136351925076026)) (node (lf 102816082649227) (lf 999913480378695822) (lf 2048222) (lf 102816082649227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7e12e82670ebd 0x1d7c388825b0e29 0x1c561cf83648e23 0x1d7e200839707f9) (w 0x19423d4c7010d61 0x19ba3d5c6b50dd2 0x12404447ad8e02 0x20c20783fc8f5f)) (q (w 0x19de31186768f63 0x19cc3d9c6e90dcd 0x1ed61a785d90ce7 0x1b9e37386e90d9d) (w 0xd923dbc267069d 0x1c0432647b98936 0x1eee29185d68c9b 0x1ef631286ff0bf5))) (q (q (w 0x1bfa3dfc7010dc5 0x1ea437147c18e02 0x1f0e29187bb0a12 0x1ada332c7010cc9) (w 0x1f1628786b78c3e 0x17ec3e0c7c10dc5 0x1f2637185d88f8f 0x153a3dfc7bf0cb5)) (q (w 0x741ff47cb83b2 0x1f3e1e687148f9b 0x1c0436547d187fe 0x167c3eac6ff0fa7) (w 0x10541b247d78bf6 0x8041284415881e 0x1f6e0d482388fb3 0x4043eec1bd05ad)))) (q (q (q (w 0x1f8632686ca8fbf 0x17ea3f1c25b069d 0x8043a747e58e12 0x40c23c47e78e96) (w 0x1f463e884008fd3 0xffa3f5c1eb0475 0x1bbc32c47ed8832 0x1fbe17282c68cb3)) (q (w 0xd223f8c3b707f1 0xf5c2d547f38646 0xe7c23c47f58b5e 0x1f4c35847f7872e) (w 0x1f4e2fe87f08d63 0x161c126804b0ae5 0x19ba3f8c1f904da 0x11243e747f98cca))) (q (q (w 0x1ff624e85e68ff7 0x1bca3ffc41709e5 0x1b4c34548018c4a 0x200e141835a8d17) (w 0x1a32402c42109e5 0x195632a868d8d52 0x19c2403c61d0cb9 0xd34404c6f50dee)) (q (w 0x2036380869c9017 0x199a334c6210cd1 0x19a435146678dee 0x203e40686f28cd3) (w 0xd5c1ad8221067d 0xd7430c86829023 0xdf41fc48138c7e 0x1c1638285fa902b))))) (q (q (q (q (w 0x194a3dcc4910f71 0x1c0a748178c3e 0x102c1b2414f82a2 0x2066267875282a3) (w 0x176a32dc7010cb5 0x196c337481b8ce6 0x18863108660903b 0x1a4234ac6e90d29)) (q (w 0x207e37186918e02 0x17ec32986d30e0d 0x195a410c23d0ca7 0x9a41ac46578c46) (w 0x209614c82cc9047 0x672413c6f70de9 0x9a40ce482984de 0x65430c863e9057))) (q (q (w 0x186c36b85b88c33 0x18fe02382508c37 0x20aa416c4d30bfd 0x134189482b84de) (w 0x7fc004482f862a 0x20ce100824a9063 0x20d62f582010ae5 0xbea41bc27706a9)) (q (w 0x13542ff48398532 0x1a7e37b869e9077 0x20fe259883d8d26 0x672420c37d07fd) (w 0x17942f382bd03ba 0x9f41ac48438442 0xd6c2548842908b 0x211e0c6884386ae)))) (q (q (q (w 0xaec22a816301d9 0xfe402580889093 0xf3c1b2484b87fe 0xb4a426c4f107f2) (w 0x102c426484f856a 0x212605f884890a3 0x214e0df884f1055 0x94242ac4cd0ea9)) (q (w 0xe240288857837e 0x216604283ff07fa 0x17ec1a687ad0dfd 0x1d123d6c32d0dff) (w 0x87c125485b865a 0x217620b826d0b5a 0xc5a42fc5230a19 0x18fe2fe81ff0c7e))) (q (q (w 0x3b2430c4f90eb1 0x7fc12640ed856e 0x15c2432c08510c7 0x16261da81f90b12) (w 0x1244433c43b08e9 0x16ac1d0854c90d3 0xae4155486b8b5a 0x6cc137824e90db)) (q (w 0x1c26354870890df 0x21c619882a10625 0x21ce07e82a705a9 0x21d61cf83a50b5d) (w 0x167c43bc61f0da1 0x86c114857290f3 0x21f61eb859290f7 0x1b8c360c7010d81)))))) (q (q (q (q (q (w 0x22061c083fe90ff 0x220e19381eb05f9 0x1b62442c259069d 0xf341de46d98dd2) (w 0x22261ff8401110f 0x1642380c7010da9 0x222e2d785ab07ae 0xd2a446c5bf0be9)) (q (w 0x17d2447c5f51012 0x1c0436548099012 0x1b5640086d49123 0x1832400c6e30bb9) (w 0x431b88938dde 0x79c0f68895832a 0x225e2df875c83db 0x1b8a44cc6f70dad))) (q (q (w 0x94c2d6489b8e02 0x1b5c37b86b2913b 0x227e1d380308daf 0x22863d282e50f09) (w 0x1836307860d0001 0x1b32307c3970711 0x16fc2dc48a3904e 0x100430783fc914b)) (q (w 0x229e10c820a8c1f 0x1cd2454c2990591 0xd5239ac2e305ca 0x65c0cc8283067e) (w 0x1dfc0f587629157 0x22b6128874a8ec7 0x19aa457c41306c9 0x6a428746238c46)))) (q (q (q (w 0x22c633286f28cd7 0x22ce026804f0ae9 0x22d6024804b0ae9 0x19d245bc2e5069d) (w 0x804126461f8c3e 0x187e30f86d08ceb 0x1b12368c2e50ea1 0x88412646c58da6)) (q (w 0x75412646d38436 0x22ee0f5855a9173 0xbe2361c6f70d85 0x1f8411d48bd8c46) (w 0x187432e82c68fc3 0x105c276461d851e 0x1ede2fc87b68cbb 0xe761ce839b03c1))) (q (q (w 0x1c763b082590e39 0x1c723b0c22f04b6 0x15e42fb471d8e22 0x23061758788917f) (w 0x11d41ba848d06c9 0xe641c348c388f6 0x11e2462c47b08ea 0x11e2463c49306ea)) (q (w 0x112422584ed07e6 0x232646388c306ca 0x1ad2465c5790b39 0xdf420046b58dd2) (w 0x2336193873c8dd3 0x11d4467c44f06c9 0x11e23fbc3d50fee 0x7742a647fb8ff6))))) (q (q (q (q (w 0xd92468c5a90b5a 0x13c1de48d388a2 0x1234249836491ab 0x23661bf847a91af) (w 0x176a46dc4a506c9 0x112c1b2489b9136 0x16fc24385da91bb 0x238629085e691bf)) (q (w 0x1432471c44b0881 0x23962fc859f0d62 0x542473c1dd0bcd 0x205c11d41518822) (w 0x23ae20b83f891d3 0x17da476c5eb0ad9 0x19ea312c6250de6 0x19ee1ae80011126))) (q (q (w 0xa4614882971129 0x1102449c42106c9 0xf5427748ef8892 0xd8c25688f189e6) (w 0xccc18b48f386be 0x204e409819491eb 0x23de1ad822106ad 0x23e6278839f09dd)) (q (w 0xe121cec39d0711 0x1ee43f448fb8732 0xf541ee80ae8fd3 0x23fe15182d491fb) (w 0x24060c7841f09e1 0x1f062fd87c10bb5 0x1a7c38149038b7e 0x241e2fd84b1120b)))) (q (q (q (w 0xeb61d683b10cf5 0xd2a484c49508e9 0xd2a485c605065a 0x10a240dc6091036) (w 0xd8427684ef030a 0xf6c2c8490d86c6 0x12c4312869c921f 0x1a762bc85568c4b)) (q (w 0x16ba475c4d511d5 0x5fc1ab49118a6e 0x10d4216867a9227 0x129c2508364885b) (w 0x94c29085ae886b 0xbd41a785dd122b 0x236e24f88da922f 0x243a449c41d1125))) (q (q (w 0x24662d785a9044a 0x1f3c1b283d70ae1 0xaf4189491b873e 0xdf423d491d8572) (w 0x22e4128491f89ae 0xffc00f884a9173 0x13c02383fc9243 0x188631086989247)) (q (w 0x24960dd853b0a2d 0x1a62493c28106b5 0x17ea384c5fb0e12 0x6e416b49298e06) (w 0x24b619a89129257 0x17ec37a86f70e05 0xd7237bc5f10deb 0x1bcc2f946838d06))))))) (q (q (q (q (q (q (w 0x166435885088e07 0x1a6635486988d63 0xbfc497c6230e15 0x19e433149318bf6) (w 0x17ec164870b0cc7 0x11cc01284749267 0xff401083f8926b 0x24e619382fa926f)) (q (w 0xd5a49dc0250801 0xe1c239493d831a 0x11f4239493f926a 0xfe449b83889283) (w 0x251624a85e49287 0x1eea4a3c49509d9 0x8c0e347c78f8e 0x13b24a4c2d305aa))) (q (q (w 0x17ea4a5c3db07ae 0x148c28447d58faa 0x253e06482d4929b 0x17c233fc67f06b9) (w 0xe124a8c5991146 0x254e28a8517004e 0x147a4aac3810a3d 0x15ca3e5c5150f96)) (q (w 0x250a4abc1e30756 0xd940a88959876a 0x25760ec854a92b7 0x24fa340c68106b9) (w 0x1aa4351495f892a 0x1aa649785fa8d47 0x15bc2b680510775 0x1aa635482fa925f)))) (q (q (q (w 0x24162fd89050965 0x2586278844f09e5 0x19724b1c36b07d5 0xdf4239465d89aa) (w 0x259e29b85a892cb 0x25a616a802305a5 0x2052076c0c301d9 0xd0c38e481589ae)) (q (w 0x251e26989468e3b 0x21a23ddc6070f75 0x135c46c486981fe 0x231e26988c691b3) (w 0x1f0a495c1011255 0x131448647c38c0e 0x213626a884c921b 0x1eb2428c35f10a1))) (q (q (w 0x185400047ad8c0a 0x185e30b80008c2b 0x2308c6110001 0x189c00b40018c26) (w 0x184e31b8194802f 0x652313c6390329 0x18f40ca46378c76 0xd7633e835c832b)) (q (w 0x17ea31cc70b0bf5 0x19e431645fb8e0e 0x5e33c80168c5b 0x1a1231dc6ef0d55) (w 0x1bbc320463d8dde 0x191e37786468c83 0x189a308c6f10c21 0x1bc41ae46278de2))))) (q (q (q (q (w 0x6370800086bb 0x19fa31bc6e10c6d 0x1a9c31946798dc2 0x185635386148c67) (w 0x18d233ec6a70d01 0x19b430b46358cda 0x19b630287f28c2f 0x230a33fc00310b1)) (q (w 0x1354464468189a6 0x120c23f867c8d0b 0x1aae1b383f88d4f 0x1a22370c3af12c5) (w 0x15342d746898d3e 0x1bbe2c88225032e 0x50449c46f191a2 0x1c2e00d81c68e0f))) (q (q (w 0x16b23f9c3210695 0xe44409485987b6 0x14a429588128723 0x23260a683149187) (w 0x167249cc7bd0cdd 0x207c23049638faa 0x12c1de481f8bb6 0x25b61ff83f912d7)) (q (w 0x16a42d782250b21 0x25c6195861892df 0x5042fb880f0969 0x19ea4b9c327097e) (w 0x204a4bac36d06d2 0x24e41a749778a5a 0x10fe064843e92f3 0x107c4bdc18509e1)))) (q (q (q (w 0x124104497d898e 0x228e45185f292ff 0x14841a786730bb9 0x17762d685a904a6) (w 0x258a4c0c27d0339 0x75416949638af2 0x203e40784b29307 0x189240fc0f7103d)) (q (w 0xd2a312c579075e 0x203c2fa49399272 0x1bda407c3270282 0xbac2ec49858af2) (w 0x16d42a985f0930f 0x24122a9c8270962 0xe241ff49898282 0x262e1de804b0006))) (q (q (w 0x17d438385b30965 0x1bcc333869f131b 0x50419387bd1252 0xcb440585f4931f) (w 0x164a405c5bf097e 0x94c1aa4991843e 0x265600f80089327 0xeb240fc2eb103d)) (q (w 0x19f4364499786d2 0x12fc40446c98b06 0x155c36286969013 0xebc1b584f908be) (w 0x21fc34e46978866 0x21fe2df84f90f76 0x204a407c4bf101d 0xa2a4ccc5810afe)))))) (q (q (q (q (q (w 0x266e1ad83570442 0x206a4cec31b06ad 0x1ac24cfc2f50646 0xccc1ac49a189f2) (w 0x1f542cc49a384fa 0x269e29b8952934b 0x17924d4c42b08e9 0x263a4d5c5f50b7a)) (q (w 0xc8c37f498f897e 0x12fc0a0898c935b 0xd3c30f859e931b 0x253e067894e8c3f) (w 0x11ea4d7c28f0629 0x14842d449b186ce 0x241e1d789069367 0x14bc2cf81cf0bb1))) (q (q (w 0x26de2bc85f0936b 0x11e423980c90881 0x160e36385829373 0x16da363c5390a29) (w 0x17ac2ff49bb89ee 0x26fe27f8514937b 0x27061cd83970b51 0xfaa4e1c2870b5d)) (q (w 0xa7a1e2c3c7078a 0xcec0ce42c5858a 0x271e143835a938b 0x1afa1e9c3d30159) (w 0x16fc4db49c98c32 0x272e0778460936f 0x4c20f0c02d03c1 0xe6c28b40ed81da)))) (q (q (q (w 0xe0c23c49cd8a3e 0xc5c15a82a8939f 0x19bc1a749d18632 0x27560a5831693a7) (w 0x3fc00449d7840a 0x224c27849d98206 0x98c179866c93b7 0x277e1b5845e93bb)) (q (w 0x266417982630691 0x17dc2fa85c90b8e 0x23b40fe859293c3 0x212409a49e38aea) (w 0xc5a099c3570266 0x13ba424c33303fa 0x279626989db091a 0x279e1b083971371))) (q (q (w 0xde61b083791371 0x27a61af853912dd 0x16e24d4c0ef1351 0xf6c4c849eb8856) (w 0x7c24c8c56d0aea 0x7124f6c6370c92 0x27be28b8515004e 0x17924f8c1c305ad)) (q (w 0x16142b649f388fa 0x1264247836493eb 0x27e629e851493ef 0x27ee28a839912a5) (w 0x12ae25584a306c9 0x179a4fec2b90b9d 0xf5438a49ff8a6e 0x15042f34715889e))))) (q (q (q (q (w 0x280e2c285a89403 0x1792502c53d0bcd 0xc8c1a54a078b9e 0x282e191834c9413) (w 0xc4c18b80cb0551 0x184c32381ee941b 0x1c1436c85b4941f 0x284e15e85ce9423)) (q (w 0x251a50ac5430bcd 0x173a50bc3cd079e 0x16ba50cc54b0332 0x9447d4a1b8806) (w 0x277e21989de943b 0x277a501c8931405 0xccc1aa47098e12 0x1aae1d586aa93bf))) (q (q (w 0x12c24c6c3271319 0x1a44406845f0d56 0x287e2c28364901b 0x1452510c5bd0bc5) (w 0xe644a14a2386fa 0xed41b24a2587f2 0xdfc3e68478944f 0x28a622683648f9b)) (q (w 0x28ae2a18537038d 0x28b62c3827f0b59 0xc52517c0c70629 0x16da518c2b9057a) (w 0x26e2519c5c50526 0xff251ac36106ea 0xed44fa4a378092 0x36e06d80d093eb)))) (q (q (q (w 0x142a1aec35d0d0d 0x17620d2c52b034a 0x10cc406452b8586 0x20361b385088d0f) (w 0x166a51cc01f0389 0x178c1aa852104a6 0x28f61e788ce9477 0x28fe3f286a30969)) (q (w 0x16a2520c39b07f1 0x14dc40a8a4387a2 0xed41fc4a45881a 0x22be20688ae948f) (w 0xffa4acc35f12b1 0x25ae1be881512d6 0xd62377c3d10ddd 0x292613e85ad0452))) (q (q (w 0x2342521ca4312dd 0xf3c46e46ef8dde 0x29362bb88ec9497 0x2552527c3930a11) (w 0xe0428e4a518386 0x23bc48f4a538386 0x11e4064896494ab 0x247a52bc37d09ae)) (q (w 0x1f2a52cc0cd018a 0x1b7252dc515074a 0xddc4fc46dd8d32 0x29760ea81c493f3) (w 0x117a52fc43308c1 0x148c2cf4a618866 0x206e2df881a94c7 0x29961d5836711d5)))))))) (q (q (q (q (q (q (q (w 0xbf2533c39912d9 0xf6c2d44a698c46 0x14dc28a4a6b86ca 0x29be20588da94db) (w 0xd5c538c4531425 0x11442e74a738bca 0x204a53bc5e314eb 0x7742a7432f865e)) (q (w 0x171c4cc4813874a 0x50425945c78b92 0x8c064800894f3 0x29f61bf847894f7) (w 0x29fe309864703e5 0xc62540c2f50ee1 0x103c1de4a838402 0xc9c2fb440f8802))) (q (q (w 0x11e422487d0950b 0x2662543c8d906fe 0xd2a544c52d0a5e 0x17d2545c2ef0652) (w 0xace194834b0566 0x2a3612a82570c25 0x2a3e26384c506c9 0xbb41a54a9189da)) (q (w 0x95c0ca42ed863a 0xed43d84a9384aa 0xc5c15a83188f63 0x7c1228a5c952b) (w 0x2a5e03f824e94bb 0xc5a54cc4f70a29 0x93254dc5eb0402 0x9b412645a58b4a)))) (q (q (q (w 0x2a7e0428400953b 0x2a8645c81c904a1 0x20fe5308433107d 0x229e12788a704a1) (w 0x280e24f8a0311b5 0x17fa551c1b70a2d 0x206a552c5ad0ac6 0x112421f481b8646)) (q (w 0x15bc1e883ba887f 0x10642784aa78aea 0x2aae19d83569553 0x722556c33d1389) (w 0x6dc1254aaf83b2 0xccc198819c9563 0xc5c06583129567 0x2ad627f851e8197))) (q (q (w 0x22fa55bc08907f9 0x220e19388831162 0x8f255cc4cb0bfd 0xcb439b4abb833e) (w 0x2afe14c85b6957b 0x28662f38a190bc9 0x16d2448c8910b31 0xae415446d78dae)) (q (w 0x11cc53d84789583 0x2b1632b823a9587 0x1f8646581eb0fc1 0xffa563c0c70011) (w 0x1fec1ff4887910e 0x2b2610888948ff7 0xb5a565c1ff13a1 0x1445504acd837e))))) (q (q (q (q (w 0x2b3e1ff83fd06fa 0x145428f81d90389 0x2b4614c82c6838b 0xdfc46c844908f1) (w 0x2b4e1be851e86ff 0xb5256ac37d0389 0xb5c0e381990556 0x6ac0d1889495af)) (q (w 0x2b6e27c85b495b3 0x166a56ec2990b71 0x179429085bd1146 0x13f42b848a38bce) (w 0x191e323861295bf 0x8e21aec35d06e5 0xee427f4ae18cae 0x1ba43fd891e95c7))) (q (q (w 0x9f44ef47fb86fa 0xb1c11882f895cb 0x2ba6114859295cf 0x2bae56b801f05ad) (w 0x2bb600f80210a3d 0x178a577c2591415 0xe6c1ff4af18b9e 0x145a4b7c41312de)) (q (w 0x13140a84af38a6e 0x159c1de4af589e6 0x2be651e84f095ef 0xef250fc875143d) (w 0xe6c1c44afb879e 0x2bfe116819c95fb 0x1792580c2b50555 0xe641c44b0388a6)))) (q (q (q (w 0x15402b8894960b 0x4ec069815a80af 0x4ee27c85b681a7 0x15d2583c5410b51) (w 0x1c3a584c56f07a2 0x2c363a98b0b80ea 0x167a587c36b07dd 0x161c2b74b118812)) (q (w 0x15bc57483169627 0x22f431c4ae99612 0x185432548bd8646 0x82a58bc1ef162b) (w 0x265258cc24b0436 0x2656126824b008e 0x265258dc2a90621 0x7d458ec3170196))) (q (q (w 0x2c861368994963f 0xc52591c3070495 0xe12592c3190436 0x10cc4074b27939a) (w 0x2cae1b3851e9653 0x2cb612881f9114d 0x11e41c383610881 0x224c2d74b2f91de)) (q (w 0x2cce27f85169663 0xb6259ac3af07d5 0x17ac5534b37837a 0x2cee21d83649673) (w 0x13222f0c5130bc1 0x82259ec4ef11e2 0x31c58d4b3f8bd6 0x13e43b54b418622)))))) (q (q (q (q (q (w 0x2cc1ec806a9687 0xcc41ab43d98156 0x17fc1878250968b 0xcc41528310968f) (w 0x90c134826f033a 0x2ce61008b389693 0x13225a5c2010ae9 0x23e45a6c35f06c2)) (q (w 0x2d3e2bc875891f3 0x2d4612582011115 0x2d4e23a89350215 0x240ce81b5152d) (w 0x225aac1f503fe 0x2d54126807f00f6 0x2d5e03f824896ab 0xd92599c5eb1665))) (q (q (w 0x93a20fc41f0846 0x2b1c5acc01d0046 0x2d7616b82d316b7 0x9cc5afc26d0339) (w 0x17941d2895c96c3 0x25742f34b638bc6 0x2d8c2e7845106c2 0xac41e3839092bb)) (q (w 0x17c42cc8215039e 0xe46301859b0be6 0xc5254cc3671531 0xae415e891d009a) (w 0x148c2cd4b658bfa 0x6725b4c25b16cf 0xb1213fc27f050a 0x27a2157c2af0172)))) (q (q (q (w 0x184a162c3611126 0x14dc2d5463d8c7a 0x1f9434683ec93d3 0x13b25b5c4cf075e) (w 0x10cc2dd4b6d9126 0x2dc6430875696df 0x2cf25b9c3af0969 0x2dd62fe84ef08a6)) (q (w 0x257a5bbc44d02a1 0x13544de495f89a6 0x1b5e36b850896f3 0x11044dc8005070d) (w 0x180c2bc89a496f7 0x2df60f58558934b 0x8f25bfc53f0a2d 0x121c40f46558caa))) (q (q (w 0x106404183fc903f 0xf3c4b64b8189aa 0x2e0e2fe89430712 0x1f1627c87c50bf5) (w 0x1c9a51fc141147d 0x21aa5c2c77f090e 0x9bc1ad4b878452 0x152c2d3824c9713)) (q (w 0xd8c2144b8b8742 0x2e3e2768b8d86c2 0x225c8c2b905a5 0x1b542f94b93820e) (w 0x11cc1cd893e8dab 0x2e5e024824a972b 0xb5c16980c70555 0x2e6e1d180309733))))) (q (q (q (q (w 0x93a567c085159d 0x10d44024b97972e 0xa0c4c04b9d86be 0x105c2138b0c973f) (w 0x178c2288a1e9743 0xb4a50fc5e71116 0x16ea5d1cb99060a 0x1b762198a5f0dba)) (q (w 0x2e960ee81d9049d 0x2e2e57e8b8b07fd 0x1d7a4b7c35f12dd 0x222a3afc35f077a) (w 0xe6c2f34ba78a86 0x7fc5634ba988e6 0xd92563c315062e 0xa040ce4bab8b96))) (q (q (w 0x13c42468150975b 0x2ec646b84f2975f 0x4d25d9c0190061 0x11a421f4bb581c2) (w 0x21262f58848887f 0x2aaa374c4d70dd1 0x6244934bb782fe 0x259626b89649773)) (q (w 0x282a4ebc5eb13ad 0x180c4654a0b8c0a 0x2c1e2098b069197 0x22321bfc4d706fd) (w 0x180c45f4bbb8c02 0x297e2668a5e917f 0x2cda5dec1f91539 0x133c3704b378212)))) (q (q (q (w 0x279e1cf89e68dc3 0x28d23e6c4d70f99 0x18045454a3589ae 0x2da63038b689517) (w 0x21425d4c4991751 0x135c4b5485186c6 0x1c26267870892d7 0x220a567c003159d)) (q (w 0x17ac4f148838c06 0x1fee26b87fa93c7 0x1f1a5d3c197174d 0x180448147c78c0e) (w 0x256e26a895a9207 0x202a4a8c60312a1 0x181c4da480b8c02 0x223e302888e936b))) (q (q (w 0x1772159c6050565 0x180c45145dd8c12 0x245e30489169147 0x2360468003011d) (w 0x23e08780050221 0x28d2087c4cd14c1 0x135442841118932 0x26de30389b690a3)) (q (w 0x2bba530c4d7159d 0x1c5654acf8c0a 0x241e26789069597 0x26b241fc4cd107d) (w 0x135c54349ad8c0a 0x22f630288bc950f 0x1f8234bc4d10d2d 0x22e45c547e18c06))))))) (q (q (q (q (q (q (w 0x1a1e266868695df 0x2eea5c5c32d111d 0x2e940ce4bbf897e 0x2f0e27c850a9783) (w 0x2db25e2c8db0bc9 0x43416a4bc7969a 0x2f2e1af85909793 0xeea5e6c19f049d)) (q (w 0x14844454bcf879a 0xaac00281c697a3 0x2f561fb851e97a7 0x2f5e0df81b310d5) (w 0x2d8a5e5cbcb0a99 0x1443074bd9837e 0xb4c0638b0097b7 0x15a427f4b0185ae))) (q (q (w 0x145c4e6854e97bb 0x27360c7870e8a9f 0x10a42764bdf8812 0x2f861b083630896) (w 0x81a5f1c1bb1731 0x2f962b7856d00a2 0x17fa299c9c90a65 0x7545d14be78bda)) (q (w 0x2fae15e85e297d3 0x21c5f6c0850011 0x178c15c82d497df 0x2fce556835697e3) (w 0x1d525fac3271775 0x2c242c94bf794be 0x148c3d24bf98ade 0x2c9c28f4bfb8f3a)))) (q (q (q (w 0xc1dc860e964f 0x2ffe1d7855c97fb 0x30062f582011639 0x532601c0050299) (w 0x7e41254c05818a 0xce1d48032980f 0xc521d4ca770bcd 0x31453bc311167e)) (q (w 0xa0c1aa4b3f800e 0x302e08282d49813 0x26f22afc55f0b55 0x7745784c0d89a6) (w 0x303e150819c95e3 0x173a608c26913bd 0x12fc3a44c13889a 0x305e0d98ab2982b))) (q (q (w 0xd5260cc211141d 0x13c0a64c1b84de 0x286260ec0cb062e 0xe845204c1f88a6) (w 0x148c2ec4a418a96 0x308e0e084fc9843 0x2eb2612c02707fd 0xd5c1ad83330662)) (q (w 0xc5c19c8c0e975b 0x1fc1284c278632 0x9ec1408c0e9853 0x30b660782d49857) (w 0x13fa617c0230372 0xebc3ac4835906a 0x30ce06283109863 0x2261ac46d0219))))) (q (q (q (q (w 0x11c0044c3780fe 0x1a7261cc01d018a 0x17ac2b74c3b875e 0x30fe5ac8008987b) (w 0x233a620c4bf0e6d 0x310e23a847b0732 0x31160a4814b0011 0x2e4a623c48714bd)) (q (w 0x2dc42db4b37966e 0x7c00e82d69893 0xe841cf85e69897 0x3136254810c873f) (w 0xa842e74c4f892a 0x314e0de825098a3 0xb5262ac221172d 0x315e1538311018a))) (q (q (w 0x15ba62cc1050e45 0x1c3a62dcbf9044a 0x2f2c4454c5d84ba 0x317e08382d49797) (w 0x303a630c1bf05a5 0x318e16a82d70376 0x2c9a632c1891759 0x1bd45dd4c678376)) (q (w 0x31a625f86f58c02 0x31ae43085230a15 0x2ac2636c5430751 0xdac3a94c6f84de) (w 0x31ce53a85e698e3 0x4ca63ac53f0751 0x6341ad84ef03b6 0x2a2424185d68267)))) (q (q (q (w 0xd6a63bc6011332 0x1b542db4c79831a 0x1f9434683f08dab 0x31f60d982d698f7) (w 0xb4a63fc1f50195 0x14dc4f74c818546 0x28862908a209907 0x1db246ec8dd1269)) (q (w 0x11d23b2c76503d6 0x82c1264c8581de 0x1cda643c003003e 0xbfe17f8c898282) (w 0x17ea570cae10c71 0xe45644c8b8c06 0xd32564c23d0472 0xa5c1664c8d84b6))) (q (q (w 0xbec01e81f0852f 0x2cfc00441f185f2 0x8c15e819b16ca 0x323e15c82d305aa) (w 0x27ca56ec43315b9 0x10457f49f38b7a 0xebc3ce40418092 0x2bfe1f783ed06d6)) (q (w 0x1d863b087110f0d 0xd624bcc2e512f1 0x9ec1ac4c9184ea 0x180c20489629927) (w 0x8ac11280b0992b 0x325e2df85f28163 0x1f1a4b8c32912e1 0xe40f94c998b7e)))))) (q (q (q (q (q (w 0x9ac138819c9937 0x8e464d823c993b 0x70c08082d69937 0x32862bc8c96993f) (w 0x6c24aac1c112a9 0x6c611c823b001a 0x153a651c011035d 0x1862652c517174a)) (q (w 0x17ca653c2e905be 0x6c2654c59b0ba6 0x22020d8c6130c82 0x32045cc40818102) (w 0x218e03d88628c83 0x2c9a440c6c50ab1 0x198c1634c8195da 0x32b629b85e29957))) (q (q (w 0x2dfa657c4a90bc9 0x18dc2c14b7f836e 0x27a410f888a8b07 0x15e44408c8a8c6f) (w 0x32c621385ac9917 0x13ca534ca690c71 0x107a659c4d50832 0x10d427984ef098a)) (q (w 0x12e432e4cb592fa 0x32e61338b10996f 0x12d265dc19f0599 0x67225ac5f70aaa) (w 0x107c2794cbd867a 0x33062058434997f 0x227a661c2b5106d 0xaec097812b0036)))) (q (q (q (w 0x331600f8aae913f 0x2cc24f5c5bd13d5 0x107c27a4b318a82 0x276c24f84ee998f) (w 0x13c4250841e9993 0xa643544ccb89de 0x333e12d89ac999b 0x142c287838f0a69)) (q (w 0x21d41ed836499a3 0x6841634cd38b5a 0x15e42cd42e985d2 0x1ffe26a87fe99ab) (w 0x54466bc8db09e5 0x236a66cc4c5098e 0x336e27884f3098e 0x50e0a281430c29))) (q (q (w 0x25ea66ec1e50471 0x63c554497b884e 0x334e2278cd299bf 0x16ba670c47d09d9) (w 0x8942b94ce3882e 0x2e5c5ad4ce58432 0x2d6e0df8acd05a6 0x2572645c4f91915)) (q (w 0x2d72673cb630572 0x13e42dd4b5d972e 0x286e1298a1a99d3 0x1432675c0fd0011) (w 0x10942d74ced833e 0x96c37f44258a72 0x33c61d583fa99df 0x15723ebc5230fad))))) (q (q (q (q (w 0x33ce27c89290d86 0x334267ac1b31731 0x22ea67bc6190d7e 0x236c27748bb875e) (w 0x332e0c58cca99f3 0x33ee262889319b5 0xb4267ec41f19b5 0x227e15a8199113e)) (q (w 0x252250fca1f0b55 0x1ce267fc53704ee 0x10cc4524d0185ca 0xcdc19c819c9a07) (w 0x2d760de8b5c9a0b 0xc5a4eac1ff13a9 0x1d2a683c229043e 0x67c11a8d09849e))) (q (q (w 0x5b211ac25300da 0x1162fe8317008a 0x19aa685c32d0e7d 0x8046144d0d86d6) (w 0x8a411089e89853 0x344604382509a1f 0x23d2689cab3106d 0x67247ac9df0432)) (q (w 0x17f447a4b6596ca 0x49e09382be91eb 0x1472417c5fd105d 0x114c6284d158a7e) (w 0x346653885e49a2f 0x22163de866f1109 0x106c2a182850b5d 0x3476135824c9a37)))) (q (q (q (w 0x2a043924d1f83ea 0x230439447258e6a 0x3dc39147298e6a 0x9c40d9824e9183) (w 0x289e51388ec9503 0x20be4b4882f0011 0x1f12410c1a91041 0x24e2690c1a906d6)) (q (w 0x96c3a8493985ca 0x341e2fe8d069a47 0x24e63a689390eb9 0x19560d48655161d) (w 0xb5a692c4fd17c9 0x34a611e8d27833e 0x2522695c1fb062d 0xc6014d2d981e))) (q (q (w 0x17f419c8d2a9807 0x34be15c819c9a57 0x34c6001800502a5 0x59a5d5cbab0bc9) (w 0x1d8c3d24d3380ca 0x194e329823e8ec7 0x34d6304825b12f1 0x33ba69bca890b3d)) (q (w 0x18ac0a34cef8c16 0x17f455340018002 0x18ae4308b6e828f 0x1e463c785790f21) (w 0x2dba553cd010e91 0x2eea5b7c4f70532 0x75c3854d018de6 0x34e620d85ac8e17))))))))) (q (q (q (q (q (q (q (q (w 0xfea573c29915cd 0x8640ce4d3b80da 0x2cae0cf8b2a9a7b 0x16aa44ec89d0479) (w 0x77469e4d3f8452 0x350e0d48bc29a83 0x145a6a2c4f917fd 0x351e1ad81dd03aa)) (q (w 0x8f462ecc5d0eb5 0x3b46054d498cae 0x66c14540ed820a 0x6244e3428b8332) (w 0x1cdc634875c9a97 0x2d144d1819c9a9b 0x3546110819c9a9f 0x354e16a896919d5))) (q (q (w 0x14846aac19f0a39 0x3566383874e9aaf 0x32f26adc18906b5 0x32f44894d5d976e) (w 0x35441ab4cbd976e 0x324a6afcb4506b6 0x7741d44d618666 0x324e0c18c929ac7)) (q (w 0x358a6b2c3670a39 0x318c6734d678332 0x2236446879a9ad3 0x5940b5845501d5) (w 0xb540e1810c81d7 0x14a6b5c94905a6 0xcf46494d6d879e 0x60c4e283569927)))) (q (q (q (w 0xcec1aa41839926 0x29144fb85e69adf 0x2fc41d44a458a6e 0x16fc3dd87429ae3) (w 0x296c1bc87ca9ae7 0x322c3d34d7586fa 0x1d8e3d087a50ec6 0xb5c5758c2515ad)) (q (w 0x2f8e0cc8be295d7 0x281a612cae51a59 0xea42a58361074a 0x322e4a48a078542) (w 0x6ec696cba30bfd 0x35de14183550332 0x2e8a6bcc19918d9 0x11344dc4d7b83b2))) (q (q (w 0x11e26bec37d12ca 0x1ef44004d7f86fa 0xd526c0c5231003 0x360e169894903aa) (w 0x29326c2c37d0fa1 0x14ec4454a4d8756 0x36260cb82831b0f 0x20542d683d112d9)) (q (w 0x24845694d8b86fa 0x363e44b87c69b1b 0x23ea6c8cd791849 0x23fa47dc02508da) (w 0x34dc2ce48ff81fa 0x364e2bb85729a6f 0x365614582bd06a9 0x365e12e87d51621))))) (q (q (q (q (w 0x2c326ccc95d1731 0x81c024823b17fa 0xcf41298c5b03c6 0x8bc0bf891306b6) (w 0x25245e98b988093 0x2ff62df813a97a7 0x32843ce4d9b8f46 0x188c4c6479d8f3e)) (q (w 0x1cda650c6f30d46 0x2e7c1ad498f931e 0x145a6cec17f176e 0x2aea6cfc1bb03ba) (w 0x30742ba4da1902e 0xea46ca85e29b47 0x16341eb80b09b4b 0x34fc1ac40b18b1e))) (q (q (w 0xcf4422458d84fa 0xce0ef8032908b 0x34aa3b0c22f0ec1 0x13445874d2b8296) (w 0x2cd62678b34961f 0x337a65cc60b1971 0x31c59f4cdf89aa 0x31d60cc8c74967f)) (q (w 0x33fa3f1c60b0fc5 0x181c5b34cff8a86 0x34fe26b8d8496cf 0x2cc25f0c44917c1) (w 0x5f465a4b3186c2 0x35f626b8d7c996b 0x2bfa574c5eb15d1 0x135466c4aff899a)))) (q (q (q (w 0x13462688d2099b3 0x35d263dc4cf18f5 0x180469b4d2189ae 0x278630589e09a6f) (w 0x1b72267c4cf16e5 0x18244bc44cd899a 0x258e30189628dbb 0x1e7a4bcc8710339)) (q (w 0x2fa23cfc7a71b36 0xd5c1ad899b0662 0x2fa610f819c96e7 0x17ca6bac2190411) (w 0x209c26085d71512 0x24a437a82f10f66 0x16fc19389030e0a 0x366e10982f89b0b))) (q (q (w 0x154e34f88990aa5 0x43c2eb85030b69 0x1be434887010f66 0x230a281c4330de6) (w 0x15ec2be842f052a 0x13e45be8a110b6e 0x1b642fd86c50b7e 0x130419742958e0a)) (q (w 0x26dc17885f30986 0x1d6439187370af2 0x175c0e9875b0a5a 0x1b8c37988970f82) (w 0x26f43a7432f8f7a 0x1c8c39b8d850af7 0xcbe3ae832f0eb6 0x1d54348c4870e45)))))) (q (q (q (q (q (w 0xcbe3ae832f1187 0x26604c8a1b0135 0x16a42bb84bf0ded 0x46c02b80991742) (w 0xbc452f80f301ea 0x18a439187370e1e 0x74c29087050d2a 0x1f043de86e30bae)) (q (w 0x1d54348832f112e 0x63c0c6875d00af 0x1d5a04cc171030e 0x34b41aa409b98e2) (w 0x322c0cc8d6703b2 0x63c1178d911b4a 0x328439b411b8132 0x1f9431c87bd0e9e))) (q (q (w 0x46e0c3811b0c53 0x31743ad852119a9 0x272a50dc22f1b4a 0x27fc631843308fa) (w 0x21dc3ac8a1b15ca 0x26f43f286990bf6 0x18a408d8099031e 0x27fa04cc755030e)) (q (w 0x1f545b3411b9406 0x2f8c4cd47d58af2 0x286e4018d4e9397 0x1f544138bbf0e89) (w 0x2df62df87bb0dca 0x1d1c25f85031775 0xc42281c5bf16fa 0x12b25bec137051e)))) (q (q (q (w 0x1e5a5dfc4f312c2 0x31c63ca87990faa 0x121c5c28b290e41 0x31a43a04b298b7e) (w 0x1e6e18d879b155a 0x26225c2c4bf0e75 0x1d2460a877f0866 0x305604c83569313)) (q (w 0xcba634cc410de9 0x146a650cc15066a 0x140c1f7879d06ce 0x78c2b984ff0f22) (w 0x17cc6608b0d0476 0x17ec34588170b7e 0x100c3de86f308fa 0x1d02281c4a10f9e))) (q (q (w 0x13c42bb8503097e 0x1bd42df84b90be6 0x7543ae87bd0de6 0x2dcc4cd813303ba) (w 0xcd4117835b04a6 0x26465083570636 0x1df2281cca118ca 0x1eec2eb87a3052a)) (q (w 0x16fc25c84ef08fa 0x2f9414ac79d0dea 0x266c27e81d51746 0x1b8c11789cb06b6) (w 0x164c18d87bd0de6 0x1d54197833b067a 0x26447985030eba 0xeb439f432f982a))))) (q (q (q (q (w 0x12dc05c8013071e 0x297c08784bf0d52 0x12b42228c890866 0x175c25c8b8509de) (w 0x2ca437a85bf0832 0x1ef437188f9177e 0x24a434f87050d2a 0x262228dcaad0636)) (q (w 0x249c3cd851b155a 0x140c04c8c15065e 0x1d8c14a8c70865f 0x75419f8ba30092) (w 0x272c4cd828b09fa 0x1ef437986e3045e 0x88412985fb102e 0x2641ab831b06b6))) (q (q (w 0x10d2024c503065e 0x1bd425c84ef1202 0x32d44c442958636 0x124493879b052a) (w 0x140c197809906ae 0x1cdc0b980568093 0x200c391870f155a 0x12414380490132)) (q (w 0xd6c04c83570eba 0x12844ed40578132 0x1bd425c829589de 0x12402b83570636) (w 0x672024c75d0132 0x15e11083311ace 0x2b2197c183067d 0x24041ee88510122)))) (q (q (q (w 0x35ac0038bc5083e 0x127c42385e30066 0x178c0e185130bca 0xad415e884f1292) (w 0x884117899b065e 0xd6c6b3835700ae 0x178a019c0490132 0x24615a82bd19fe)) (q (w 0x2441d4853717a5 0xd6c02b8d670066 0x264117804906ae 0x13cc5338bbe8067) (w 0x2662048b0e8093 0x1f82024c8f30091 0x504441432f8812 0x12861148bf887bb))) (q (q (w 0x140e3cb84870e61 0x34b228dc26f0e95 0xd540cc874b0366 0x1eea28dc0330a36) (w 0x20ca373cb670dce 0xa9c00447318366 0x15e42df86e68ec7 0x1e6e0df854e8f23)) (q (w 0x1f3e2f5820112f1 0x6f41208c570219 0x1cca3f0c2d305aa 0x1f82419c799090e) (w 0x1cba3f0c269181e 0xd523cac795090e 0x6343a5851b0fc2 0x121c3c847e18066))))))) (q (q (q (q (q (q (w 0x1c9c3bb877d0ef2 0x15e45b347778ef6 0x3264193879c8f23 0x1e443ca48839ae6) (w 0x1bcc3ad88830a06 0x1ddc3de86cb0dc6 0x61c3f0875d1326 0x9a46004503831a)) (q (w 0x1d5a3bbc74b0f9e 0x1c823c8c75b1932 0xc9c446472197ea 0x12e439084870e82) (w 0x1bcc2cf840309da 0x11f429187bd0d96 0x1d3c3c887951066 0x1ddc3ae89930e43))) (q (q (w 0x61c28d80330a06 0x1e6c3a54503831a 0x4323bbc4ff0e83 0x2b341698c4b018e) (w 0x6fc3cd856910ae 0x140c3bb874b0bfe 0x140e28d8033031a 0x6fc2ff884f1745)) (q (w 0x363c6c2872e8ad3 0x1cbe3de86e31ae6 0xbc4244848b1331 0x1cb42f985d904ca) (w 0x148c59485bf0e2e 0x1b8c379872f0f2a 0x1c843ad874f0f7a 0x99618d8ab30eba)))) (q (q (q (w 0x994178cb5b0e95 0xd440c3818d031e 0xd46019851b0a06 0xd44244c8370e95) (w 0x2f2c43545038066 0x1ef43798c968a37 0x23ac20b86ee8e43 0xb445ac839d0116)) (q (w 0x92c5cb85450602 0x1cc40d9886f1116 0x20dc1998ab30ad2 0x2f1a1cec277031e) (w 0x15162a6836110ea 0x21ac2bb87210eb9 0x140c18d85691156 0x61c3a58277073a))) (q (q (w 0x357a1a8c03306a2 0xd443a5835b04de 0x214c1ab439d8066 0x9bc13a82648a07) (w 0xcc3a5850306ae 0x9bc1ab8aad06a2 0x9961a880330e96 0x15a62798b9b0269)) (q (w 0x4042b4847d0f21 0x9bc19f82bb113e 0x35741ab826904ea 0xe743a5850304de) (w 0xd4413283570066 0x9961a8835b0eba 0x1d2c1cec27706b5 0xcc1a882650e43))))) (q (q (q (q (w 0x9bc13489c48067 0x208a132c35b06ae 0x2e5c58c4351867a 0x140e28181bf06b2) (w 0x1d62396cb870a35 0x1d743ad87570faa 0x31723bbc2530e5f 0xd72397c72f031e)) (q (w 0xd6a00ac50b002a 0xd763a587770e5e 0xd62397cbe10881 0x26f41ae47779566) (w 0x16fc27c86d486bb 0x31ac3ab46d58af2 0xb4c3c8c19f0eb6 0x1c1435a882b0542))) (q (q (w 0x1e7c36a87588f2b 0x24a444c82d3051e 0x1ef4379831b0f3a 0x1b540d9819c8dab) (w 0x30443ca83550662 0xd764de835d0eba 0x1b565cc81d517a5 0xb3c06789b10a19)) (q (w 0xad45cc82ab033e 0x2b7c12183fc8f2b 0x1f3e1ae874e8f3b 0xcfa3eac28b0da9) (w 0x1e544a48199032e 0x1f3a3cac7d506aa 0x12e437a47cf931e 0x1f860cc8cf48fab)))) (q (q (q (w 0x1b521c8c9990721 0xd6c19e833b1052 0xd743e7818706ae 0x1c3c64a875286bb) (w 0x34840c7875918ba 0xcc1ae89bd09fe 0x2d6a36ac75b0e96 0x13fc36a879b1b3e)) (q (w 0x18a6314835d137a 0xf72197c25d065d 0x1d3c3ac8737097e 0x1b5618d8c6887bb) (w 0x31a2314c62906ae 0x1f3e3a78737064e 0xd5a1eec3dd0eb5 0x208e3148335030e))) (q (q (w 0x2fca414c1870c51 0x208c314835d17c6 0x30221aec75d1052 0x16dc14789490daa) (w 0x22643ab889710c2 0x18a61ae89bd1252 0xa0c6048d7b0b5d 0x61c31446d58332)) (q (w 0x1f3a314c35d1436 0x2792411c629030e 0x1d3c39b83270faa 0x208c314835d0fab) (w 0xcec5e948298066 0x200c414862906ae 0x18a63ae835d1046 0x1b45d088411619)))))) (q (q (q (q (q (w 0x20a61298aba9047 0x303c18d835505a6 0x18e432b8ae518d2 0x18a46bb818f1046) (w 0x1d2c0c3803306ba 0xdf420b8d8c9047 0x210625f8bf49067 0x1d740c388230f9d)) (q (w 0x1f546bb8d4e8f9f 0xd7401986290f9e 0x18a43e78d7717e6 0xb4a019c75d06ba) (w 0x20dc55983050366 0x18a61ae80330bfe 0x9dc1aa831b1a99 0x6723e7c35d0066))) (q (q (w 0x1f3c5f385871ade 0x9dc31487e110d6 0x9dc5ad835d0066 0x22019c35d0066) (w 0x260c4a4435d93ae 0x1cdc0b9870e8c53 0x230c3ae41738e46 0x1f5643085088f9f)) (q (w 0x2b1a3cdc7e10f35 0x208e16a810d018a 0x303c16982410625 0xff4112887c90a7) (w 0xee4042824d15be 0x364098486f8406 0x22363b183149107 0xff244fc2f50e45)))) (q (q (q (w 0x217a461c07d0772 0x11f464248f39a4e 0x260e0288a3692f3 0x23124c4c43319d1) (w 0x16942b8498f965e 0x80c1dc808507fa 0xd7c1e888d08b4b 0x92a4d8c96d07f2)) (q (w 0xfe24e5c2730366 0x11c30749db915e 0xfd41dd4a37809e 0x1d64267875287eb) (w 0x230e20d88c294cf 0x2aee0de8087114d 0xdfc002844111b1 0x236642a81091032))) (q (q (w 0x1234236815107f1 0xbd430f4ac78996 0x1a0230fc5f90a46 0x2502340c8c71676) (w 0x2b6c2eb83670856 0x1ea438087b3129a 0x17e426586f30df2 0x1d5a463c52309f2)) (q (w 0x26da43fc75b10fe 0x1e52463c5bf118e 0x21dc5b48751031e 0x17c437986fb0f52) (w 0x1bee29185f90996 0x26824a0c4931469 0x2e4c23d49a18af2 0x215446c84cb0fa6))))) (q (q (q (q (w 0x291c3ac47d39032 0x132c215846715b6 0x23ca233c81910aa 0x119c3e9836708da) (w 0x175c37187a90e02 0x123446b81510b7e 0x206442a85f908fa 0x2f4a233c7570a46)) (q (w 0x2b7c2c9819b032e 0xee443784010f5e 0x102c20c88d90bda 0x132c3ad846709da) (w 0x2b6a2c9c8191572 0x1ebe2fc85791122 0x21bc2c9846f15ad 0x243d787590bd6))) (q (q (w 0x148c42a842b0876 0x13b40a884030eae 0x2ae4265875b08ce 0x164e2df88d91032) (w 0x1d443d481870f29 0x31742cf861f0d96 0x17e42f6886f0e96 0x106420187570a46)) (q (w 0x13bc0b8881909da 0x1c8c46c81070012 0x119c2c98475020a 0x215455c84cb0eb6) (w 0x26f44d087588c3f 0x164c23983670c3e 0x132c23384ed0806 0x148c42a8ab90bf2)))) (q (q (q (w 0x23ca233c7570eb6 0x2b1c37183670f52 0x235c51e85d710a2 0x148c2fc847d09ce) (w 0x253c22045938b7e 0x15dc37d461f8896 0xee44378adf0e96 0x11d408380091306)) (q (w 0x132c2798a910c3e 0x1d642f585930b7e 0x236423384b9118e 0x1d5c40c875b1282) (w 0x1cda37dcab910aa 0x209c3a78bbb064e 0x1d2c62e859f0d9a 0x11d4083800910de))) (q (q (w 0x10640a8844b098a 0x17ac2c986fb0806 0x119c25c88c70eb2 0x1d5c2fc84cb0a46) (w 0x2ae440c89410eb6 0x3662233c8d910aa 0x25044a28a190b96 0x119c3ae84951032)) (q (w 0x14841d4459390aa 0x1d6427c85790d62 0x100c1b38593137a 0x11342e5894708e6) (w 0x12544a28a1908a6 0x1d6c4a084670eba 0x132c42a87571032 0xe7c21444678bf2)))))))) (q (q (q (q (q (q (q (w 0x23441ed86f08853 0x303a1bac9b106ea 0x2ae416a85ed0daa 0xf4456385850b16) (w 0x125420b849311a2 0x164e42a846711ae 0xa3c2df889b0275 0x1c8c3a882f50bf2)) (q (w 0x1d64563859305aa 0x1d74468858507a2 0x125424b849311ae 0x2154233841708fa) (w 0x2c0c26445938eae 0x197448c85411522 0x33fa358c4170996 0x3b40c885e513fa))) (q (q (w 0xff42d6809f0062 0x1ac41b18a171296 0x24642a185411522 0x215420b84cb06ea) (w 0x164c32e87ff11b2 0x10e444a40ed88ce 0x7940d1c1ab0346 0x8ec11e874f0b72)) (q (w 0x1bf437986570e02 0xa3c12985bf0be2 0x2f1416983550eba 0x67422982ad109e) (w 0x161c03681c70992 0x1d2c36a85770b0a 0x16940c8857107fa 0xd446189830772)))) (q (q (q (w 0x11d408381050012 0x13f44a08a910c3e 0x197425c80ed0bd6 0x2ae43ab85930ffe) (w 0x23642fc84cb10aa 0x3b640c8467082e 0x20ca0d5ca570011 0x2b4c0df8d8b013e)) (q (w 0x291c27f87cb13ca 0x125424988d7147a 0xdf41ff804b0356 0x3b446c84cb102a) (w 0x2062233c81910aa 0x34822c9c467082e 0x355c2cf45a58bca 0x1b6c32b8877047a))) (q (q (w 0x100c07685f90dbe 0x17943ae45b988ce 0x31742dc85b50b7e 0x1ba454f806d0e96) (w 0x169427b84ff0ace 0x25946be81ab0856 0x132c1be875b11ae 0x1064076859311b2)) (q (w 0x215423388190816 0x1d42076c4cb0bfe 0x29742d64467831a 0x2b4c69f896b07a2) (w 0x3b43a64567902a 0xfc0d48c188b27 0xa4c28785f30aae 0x15dc0d285590532))))) (q (q (q (q (w 0x234427c813b06ce 0x209c2b387571362 0x1b943d486c10e02 0x1c8c17585db0dc6) (w 0x11f424b848d0926 0x3b42fc84cb0cba 0x16fc2c9881910aa 0xfe27f87590eba)) (q (w 0x132c43f86ab0f85 0x13e43ad85bf1032 0xfc6908ce10eae 0x1d7440c88550996) (w 0x4ea01fc4ff0eb2 0x1c043d9850b0a56 0x166436586cf0f52 0x15e43ab852309f2))) (q (q (w 0x100c20b875b1a42 0x17e43ac84ff007e 0x16fc2c9881910aa 0xed446b403f8eba) (w 0x23442c288d6891b 0x1974249848d102a 0x12343e681aa8a57 0x1c4a2b3c8150772)) (q (w 0x92a2d2c99f0f6e 0x15dc2b186e704a6 0x1d440c3806707c2 0x1bb433b85eb0b4a) (w 0x13c441d81710f76 0xfe41b3885f033e 0x1ec43dd86e30f52 0x132c1fe80850b12)))) (q (q (q (w 0x235c42f81a90e96 0x1b8c17583670f52 0x12343dd872307f2 0x2154265847d092e) (w 0x13f427688190b26 0x14ac3ad85670eae 0x16fc40c88550996 0x2152295c03f0eba)) (q (w 0x22dc3a8458991ae 0x42c042818d0e22 0x3b42fc801d0356 0xdf423c8a570b26) (w 0x5c442a84cb1032 0x1c8c290898688f3 0x2456187e90a3a 0x295c1be85930bf2))) (q (q (w 0x132c2c488551032 0x1ba423c84ee8b4b 0x19dc37185a50772 0x10ac2da86df0e02) (w 0x132c690896509ee 0x1d6c40c875d10aa 0x119c39144798b12 0x119e2c982eb05ca)) (q (w 0x11cc16583f71799 0x102c340843b01de 0xdfa2d2c4cb02a2 0x5442d2800916b2) (w 0xdfe20b84cb10de 0x1d2a2d2cad10e9d 0x167c1298c5d06fe 0x1bb4375866310ee)))))) (q (q (q (q (q (w 0x132c27784670bb2 0x16242c988550bf2 0x102c23c87570a46 0x16fc01f84030832) (w 0x14ac20b875b0eba 0x35f42f2403f9032 0xdfe42a84951032 0x1d2c0d48c5d11c9)) (q (w 0x132c2908a41174a 0x1d5c3ad85931032 0xfcc42a84950bce 0x1134239836707ee) (w 0x10640a8837f0bca 0x12544a3865d0806 0x206442a84cb007e 0xdfe4608754807f))) (q (q (w 0x20544b583b70355 0x20541dc81aa88f3 0xf3c4b543b98f9a 0x132c20b8375102a) (w 0xdd640c8855007e 0x1d6c69088c70ead 0x12e43ac84ff06ea 0xfc42a88190eba)) (q (w 0xf6c40a88d086eb 0x22a42bd452b879e 0x17c437e85898cc6 0x119c46880ef0aee) (w 0x112c4b083b91886 0x105c295836511ae 0x215425c85f90996 0x1d7401f85bf0b26)))) (q (q (q (w 0x188c17f452b9032 0xbfe23e87bb0dda 0x1c0416489a91149 0x176437686e30cc6) (w 0xa6417f84f308ce 0x289c56f874f03c6 0xd8c1e783db098e 0x164c42a85f90996)) (q (w 0x148c40c803f0b7e 0x1bb217fc75b0eae 0x258423385d90b12 0x3bc2c985f90996) (w 0xbfc1b2844b1886 0x159c3ab84fd0a46 0x1d7401f85bf0996 0x25041ba852b0eb6))) (q (q (w 0x15a217fc8551032 0xb9439187510266 0x4ce2c984cb05d6 0x4cc2ec87bf1151) (w 0x13f44f185230e9e 0x259407783f30eae 0x112c22a87f708e6 0x139420c815111ba)) (q (w 0x1d6c17f840b09d2 0x25042df83750a56 0x215401f85f90996 0x4ce3ae85931032) (w 0x2217fc2010e95 0x1d2c04282431866 0xa64161874f047a 0x195c44c84750276))))) (q (q (q (q (w 0x1acc215806d04a6 0x1b5c1fe85ad0d72 0xf3c1ed82b90a12 0x26e41b285cf06ce) (w 0x17942de8a7108a6 0x20643e685930996 0x12542f3852109f2 0x4ee01f88550266)) (q (w 0xd9403683db1139 0x11d4525844b07fa 0x195c33182cb01de 0x132c0d4850b0d72) (w 0x12542c98819007e 0x220a1bac8550266 0x9dc018819101fe 0x242d6819d04f2))) (q (q (w 0x3b442e8a61121e 0x132c548803f09e6 0x4cc24a88190f9a 0x4ec1ba874b10aa) (w 0x1d643ab84f90a86 0x11e42f38aaf0a42 0x206409984950f9a 0x1792018c0ed10aa)) (q (w 0xfc01880ed983e 0x4cc24a87cd08f2 0x81a018c8551032 0xf6c47685711306) (w 0x173c1b2819b079e 0x13f409dc5e508a6 0x132c40c80310772 0xfc42a8133092a)))) (q (q (q (w 0xf6c3ce85ac840f 0x2c0c1b24375879e 0xee401f820706ea 0x125440c80310996) (w 0xee407688550266 0x125440c803f0062 0x206451a813310aa 0xc642a8133092a)) (q (w 0x12540188b0302a1 0xfc42a88190266 0xfe03a832e8063 0x1792099c32d117d) (w 0x14dc4fd42079426 0x145c0ea8ba6865f 0x13ba1bacc830a6e 0x7fc55043b9951e))) (q (q (w 0xfce1cb847287b7 0x1d9a233c0310f79 0x180c3d344798e52 0x1a2426744cb8c02) (w 0x1d4c48387588a57 0x5e60bc87228acf 0x15a601881a90ca5 0x16b42a185870339)) (q (w 0xf5442c45898b5e 0x16e601886248b27 0x336a2edcb4f0eb5 0x239c1ad45f1830e) (w 0x187e2bc88ba8bf3 0x13ca312c42309e5 0x1092329c4230316 0x3fc096442584f2))))))) (q (q (q (q (q (q (w 0x96c1a440ff81ae 0x18960c786248d03 0xbea344c94d0ead 0x1c941a746ab9912) (w 0x1c8c0ba87368d63 0x150c61246b38ea2 0x65c6c346c18bce 0x1b3e08189ce8d9b)) (q (w 0x345236ac1c1152d 0x70428f46db836e 0x30ec3ad43838706 0x672373c7590dbf) (w 0xc6c58e46eb9a56 0x24fa376c34b04a6 0x8ea37dc44b089e 0x5dc3874701961a))) (q (q (w 0x1bb41a741778e6e 0x1ca601889048ddb 0x1bee49f86fb16f5 0x1c1a3b3c5bf0f25) (w 0xb623cac8411162 0xc422f47a7966e 0x12ce01884b288bf 0x118a258c0310961)) (q (w 0xc423244638062 0x1186018846088cb 0xfb225bc031096d 0xc41f743ed8062) (w 0xfae01883ea87df 0x1eb21f8c03107e1 0xc448147a98062 0x1ebe01889328f5b)))) (q (q (q (w 0x1f023d8c031101d 0xc431c47b78062 0x1c1601887048c73 0x1f923dec0311251) (w 0xc42fd47bf8062 0x1f06018881e8bf7 0x26323e1c0311261 0xc44b947d38062)) (q (w 0xf1601883c48fcb 0x22f23f4c0311359 0xc451f47f78062 0x20660188a78901f) (w 0x1f1240fc0311349 0xc450847c58062 0x1f1e01887c69067 0x1bd237bc0310ded))) (q (q (w 0xc435446f58062 0x1b7601886dc8d53 0x12d2420c0311929 0xc44b144b58062) (w 0x21560188cce90a3 0x33ca37fc0310dfd 0xc457048598062 0x21fe018893890bb)) (q (w 0x1952410c0311041 0xc453446558062 0x22460188d349107 0x333244dc03119dd) (w 0xc46c0489d8062 0x22de01889849163 0x200245dc0311b2d 0xc42a948018062))))) (q (q (q (q (w 0xce01880328aa7 0x1f5a442c0311109 0x14dc63940318062 0x31f461647d7995a) (w 0x23060ee8b96917b 0xb3c004801d04a1 0x7462948c3854e 0x18fe62a863e918f)) (q (w 0x16b44a183d11315 0x9343a548d9882e 0x118e34c846291bb 0x1d421bfc37f0e99) (w 0x12fc29548e58c0a 0x1d3c39b8b351912 0x14ae3ac87530136 0x2e0c4a1800315f5))) (q (q (w 0x252415a8bd291cf 0x7c0e448f3984a 0x252415c8bd29207 0x179a482c9ff0bca) (w 0x16bc1eb892991b6 0xd521ebc53713d2 0x344c64349318436 0x72400f824d1262)) (q (w 0x82a499cba707ae 0x2e5c12589311a26 0x1792498cba71266 0x24ba499caa509d6) (w 0x206249cc41d0b42 0x13842f249418cd2 0x258e21984649297 0xcfc15e894b1265)))) (q (q (q (w 0x80441b835b030e 0x35e40e449339262 0x24cc125824d003e 0x331412641c987ae) (w 0x7e42d589338496 0xf5c49881c90b0e 0xebc57f87968393 0x25ae68c84ec9263)) (q (w 0x25ce6bc8ae50339 0x117c1bf847d1209 0x3104259498588ca 0x32244c286930d3e) (w 0x8bc6bc84330e9e 0x1a4e4b987550136 0x22c00382ab1791 0x30440e486d31896))) (q (q (w 0x1d2c13b819d106e 0x63c0c681870d26 0xdc430b46939af2 0xe344ff86830eae) (w 0x3bc230846508fa 0x354147874d05aa 0xbec41c805500b2 0x1a540ae80d302b6)) (q (w 0x1a94350862d0c46 0x322425f83271032 0x1cdc391874f0866 0x6340c381710e1e) (w 0x1663aa8055831e 0x1bec5258837156d 0x2db41038005000e 0x14dc22684411126)))))) (q (q (q (q (q (w 0x134c0c785e70bca 0x1322069c4951402 0x3562698b6d0b26 0x134c24a80d308e9) (w 0x11342f2405980b2 0x10fc064815d8882 0x27fc1c3420780b2 0x134c49a84731402)) (q (w 0x1d521c3c0550eaa 0x1541c3843f892a 0x2c0c06a4387840e 0xef206ac65d04ee) (w 0x2241fe8a170276 0x354482810b000e 0x63c0c689351af2 0x2d3426a820700b2))) (q (q (w 0x19744ff84fd030e 0x1543aa8387082e 0x27fa02ac055087e 0x2cfc5a94059892a) (w 0x34c572896b08ea 0x35424a84d3031a 0x15424a8187082e 0x354069895e81ab)) (q (w 0x34e24a8a0100b2 0x34c4ff8d130d81 0x34e02a84951af2 0x6741988837167d) (w 0xb541698c2f021a 0x3565728d79181e 0x1d5c04d88610dad 0x16f409dc7550866)))) (q (q (q (w 0x1d5404d83f0840f 0xeac0f18ac50d1e 0x81c2f588ed0626 0x13f43a58b0d0ea6) (w 0xe1e26a83fe840f 0x14842d385a3040e 0x28042f385e50712 0x1541aa825301a6)) (q (w 0x81e0c780070112 0x17fc1f085eb077d 0x1d621dfc5a307fe 0x15dc3aa87570d2e) (w 0xffc2d483e18ea6 0x236c58283bf1406 0x11f427584e109ce 0x19c1aa80d3040e))) (q (q (w 0x2240c3805515ca 0x13fa033c18f000e 0x14dc64185e71406 0x34c06a8067040f) (w 0x19e6bc818d00aa 0x280c2d4884b07c1 0x1a4a1dfcb0508fa 0xefc2ef82bf1096)) (q (w 0x13ac2708b0501d2 0x19c0c78187093e 0x34c06a8d79040e 0x4ea074c18d00aa) (w 0x4ee2ff884b0bd6 0x4ec2fe8b651191 0xe2429085a70b7a 0x3a450085e70bca))))) (q (q (q (q (w 0x63c0c38067040e 0x2b94069818d01aa 0x19e02a83551af2 0x19c0018c0314ed) (w 0x19e02a8ae5030e 0x1d543ab88610999 0x179423e85ff0bd6 0x67415c8cad1296)) (q (w 0x3541bf8067051e 0x15457280d3031a 0x1546bc8ab31af2 0x19c13b81c880cf) (w 0x63402a80d301aa 0x34e301875a80cf 0x258a074c19f19a1 0x8046d1413b86d6))) (q (q (w 0x81e12982f08393 0xefe129825d05e1 0xf861a68c8d040d 0x2c9a21fcb910bc9) (w 0x231c461804b106a 0x2e6410c822510ae 0x6fc5668b5b05a6 0x89666984f28433)) (q (w 0x29f2083c10710cd 0x28a2220c4d70212 0x13862f385e50a82 0x179a273c269180d) (w 0x2e44656454188da 0xc003810c8bbf 0x1a3e0e682388c2f 0x7860dd853b03c1)))) (q (q (q (w 0x35fa349c58713d1 0x74c299469789ae 0x6c634781b08a67 0xd22347c6571a51) (w 0x18540ca82db063a 0x6840d381e503d2 0x19dc32b823d0476 0x1b0638a81348343)) (q (w 0x179c01946d782ce 0x219e3198194906b 0x119c33b86f313c1 0x230e30283230c72) (w 0x1ef2464c3ab1321 0x4a405a4905904e 0x18e2094c06502ce 0x10d427a49358cee))) (q (q (w 0x32324c2c18b12e7 0xf341fa4987865a 0x262e60e857287eb 0x2fb2266c28f0999) (w 0xebc1f6498d9a22 0x26862f58a82933f 0x1ca24d2c1bf0a3d 0x13f449c47298866)) (q (w 0x17f44f485ab0b5a 0x10cc25b493989aa 0x88411380b49353 0x273e27c87a4935b) (w 0x20324f0c2730e95 0xf3c1dd49e98d6e 0x284611e874a93fb 0x2f6a509cbbd0339)))))))))) (q (q (q (q (q (q (w 0x25fe104897f0006 0x22bc1b2896712b1 0x92c3a54a17960e 0x33c2514c19f144f) (w 0x1a8c2674a3f80da 0x11e639284789483 0x274a392cb7b0879 0x1f543ab49d388ce)) (q (w 0x295e21984b28fab 0xd2a530c4331065 0xf344974a69926a 0x9b458f4a778ada) (w 0x16dc36c870494f3 0x2a0e4e9875094fb 0x2a5e2cf84670d95 0x2abe4a983970a29))) (q (q (w 0x17544198a99021d 0x21dc2cf85210ba6 0x10cc3df85fb0d32 0x2a6625f86f48ba7) (w 0x1d4a55bc2670b39 0x2e9428b4ab989aa 0x51a562c54f1902 0x7e468e4ac783c6)) (q (w 0x2b8634c846495af 0x2c9257fc8e50f7d 0x96c4e94b198bfa 0x24c649883ec964b) (w 0x10cc30dc61b0f79 0x306c42983549653 0x2aaa429cc110bfa 0x2b343a54b2f830e)))) (q (q (q (w 0x2cee6118c28966f 0x17ea5a7c4fd1671 0x28742f34b538d16 0xc6c37a4a1d85ae) (w 0x2d9648288be96b3 0x2d9e03f802b0165 0x2da626c8d330869 0xa525b9c4c71a65)) (q (w 0x16ba5bdcb9d151e 0x9a458e4b858a76 0xe125c3c1f50666 0x1b142fd40218042) (w 0x180c23387029723 0x240c12547038af2 0x33c1544903849a 0x194e2538652819f))) (q (q (w 0x1bb2592c60b1649 0x70468846ed8402 0x4dc4d782cc9727 0x2e6e1bf87ae935f) (w 0x93c2d783f70a31 0x26364c6825087ef 0x17ec36283af0ab5 0x14641cb80209747)) (q (w 0x14ec0db8b85049e 0x2dee0c08b7a8043 0x1b8a3e4c4670f91 0x14843e44b8588ce) (w 0x2e9625f888e8f93 0x16a412985210f69 0xbac3db47b58b5a 0x2f1e6558638977b))))) (q (q (q (q (w 0x12da5e4c6010eb9 0x1d4c3ac8433075e 0x2f3648285f69797 0xfe25edc32d0de9) (w 0x2d4c3704be1879e 0x19bc37189168dc3 0x101c2028682922f 0x2f8e66984f0880b)) (q (w 0x1efa3d8c5bf0f61 0x2f961b5846388c6 0x2f325fac3270de9 0x16fc37b4c038646) (w 0xffc1cc8a3c980f 0x23dc472439987fa 0x251c24a86fa9813 0x12945024c1589a6))) (q (q (w 0x308e2fe8cb4983f 0x1422612c42b1065 0x2f9435a847d11c2 0x23861b584f90e0a) (w 0x1ef2616c2bd0339 0xe646594c3391ca 0x1d1625f87449887 0x2a0a5c8cb910ab9)) (q (w 0x196c4544a8391ca 0x195c31c4c538cde 0x31960cf8c55847a 0x1f0a634c26d0e95) (w 0x96c11c47c38532 0xdee1bd851898d7 0x146632b8c5d0475 0x31c61ab805706b5)))) (q (q (q (w 0x2ac2639c6030f7d 0x20745044c7d84e6 0x161450b481d9152 0xf4e1e683d2942f) (w 0xc5a517c0c5145d 0x7543ec4c81829a 0x33aa641c201049a 0x2ac45a74c858202)) (q (w 0x804138808300f6 0xe9c4674c879906 0x4ba1d3c12b025e 0xfd204ec131013a) (w 0x62405a41318096 0x1254657810c816b 0x634416810c87eb 0x7741aa8305003a))) (q (q (w 0x233e2f382a70bf2 0x322c4b2893d0219 0x2b94615808d1826 0x6744ef8c110666) (w 0xa8415385e5119e 0x29d41fa48cf803a 0x7446782a11827 0x23041d448cf854e)) (q (w 0x92a460c2cf0542 0x2d7e15089cb16be 0x179468b8b8f18a1 0x281c31f8219092a) (w 0x7fc5af82a1033a 0x1ec04288c1059e 0x230627c8a7c8433 0x34f253ec46b1899)))))) (q (q (q (q (w 0xa845ae88c71ac6 0x22646244b5d8ec6 0x23843ac4b8f9866 0x238647287550eae) (w 0x29da380c7610e01 0x1aa43ec5fd10fa 0x252c0c28c5106c6 0x1c0443e80b3015e)) (q (w 0x51c31c81e30cae 0x77429f854309fa 0xa841d484d5032e 0x1d52035c74b11ca) (w 0x23944a585bd14c2 0x6740fe814709ee 0x312c084801900d6 0x13545ae87630542))) (q (q (w 0x1d6c588870e8e03 0x23942fd88771893 0x15ca626c5210ec2 0x2cc0558bcf0456) (w 0x1f5c55c8c4d0e02 0x6740fe814709fa 0x1d2c625801900d6 0x13541508b5d0752)) (q (w 0xf4a380c7630bfa 0x8841dd8c1d030a 0x2ae4626870119ca 0x7f40a384fd0fae) (w 0x312c3a5806b033a 0xea426a85fd0032 0x66150876316ba 0x14fc035c4fd13c5)))) (q (q (q (w 0x23d41b1819d0776 0x61c4a5814d18a2 0xa9c00c80d518e2 0xea426a81090202) (w 0x22ea00cc2a10ec6 0x1c3c3ad83bb8c06 0x31c455c818f0e96 0x26243c543d381aa)) (q (w 0x2384380c78f0f1a 0x147c1e98c331132 0xea4290801909fe 0x3bc150828f09aa) (w 0x940848101059e 0x2e3a00ccb5d0ec6 0x232a1e9c5e50b7a 0x222438048bb84b6))) (q (q (w 0x147c47087050db2 0x232e47289bd09fe 0x1d6c52f869918e5 0x254247ac47d0eaa) (w 0x1d6c39b84bf0bb6 0x25ac41d8b8c92a3 0x151c0c788f51432 0x6741d483050a7e)) (w 0x3bc4ef835506b6 0xa84080810901aa 0x47ac7630032 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(10,59485062437019035034756677438475403335),(11,130868802688602808906743815),(12,75263860361141288231428234),(16,596756922740528242234702028969),(24,4722911480553876881456),(25,1117014766332076160),(31,4169446089253156413457),(32,71333560143779537324466315),(34,552187755378176438376726691979),(36,614088989837314325567086264472),(42,1121528811319935137),(43,1121502422772441265),(44,136905372786903),(51,136905372475553),(53,8855495627750545899707),(64,8523395675534191108231),(70,113261375783055),(71,117659959230615),(72,75264524470952838343073969),(76,100949475365900790123339790),(77,126457662332999),(78,7969682573058819367055),(88,8855504637145870639246),(90,62871263855890825760309384),(101,1126003273486385299),(103,116010692018355),(105,1966209),(106,75264524565530629809561752),(109,64383048328715367900954771),(116,891425033308082321392344514600),(117,465519862336850895076083253388),(118,9187559539076595646664),(127,65289927079803932852248712),(131,8191327264458348617875),(135,188022394642502),(136,136903627759817),(141,1121528814138884327),(147,73752481730196617297141913),(148,36558171682014199202284711022618157201),(152,14027415695),(153,14020034461607198728221),(157,1540287703248658454),(161,222655064268806),(163,8670987650768647307402),(167,12483526811),(168,14228791503),(174,136903694901394),(185,85772108693537),(187,85771571175457),(188,83567246057489),(193,106114147655825),(202,222104838832168),(208,8782600290678451883182326737420302),(209,31132902248805959133880330),(210,13208413748962376736809),(213,8523368657784717525126),(216,6125540257300004097690147737665578),(226,8523413684433464967302),(228,75566534713545849337929884),(240,72846303851798961763590289),(246,32340684347767820887670790),(248,777516413555760094553181634604),(259,127005874331694),(268,616550663598500932342078627979),(274,8892330564155275083936),(282,3288653839),(306,106114617442461),(319,132503232192657),(325,1080963428250927248),(328,17833685210871661313736710),(330,1085489570752233625),(331,11437247068317056942099),(343,1378133375638200343),(345,14020966698481915174944),(354,132506856513737),(372,11437526291494759424041),(374,96718788228419618550841369),(376,127005875372078),(383,129205167022126),(407,75264524642109967430238414),(424,869290946961080477),(430,8670816494188309397638),(442,75264524655623515695136942),(444,1040453574210543817),(445,8560329705973458714759),(447,117659959230487),(449,1040455773166362759),(451,114363102445710),(456,517290344560671890502310452308502714417192),(460,8191349783555661750414),(462,132504104591520),(463,16711819465),(467,8154379702874804502676),(468,16712007860),(470,3099408829990284967942),(476,999917877955133597),(477,508963937799495697),(479,1040432126820229137),(482,1504253408134668358),(489,9187532517478495682610),(491,136905372786864),(492,435806883542358030672054009992),(493,69520134529876093897367686),(494,1080992565912895535),(496,792351447360810974627047637024),(501,1504246261309063238),(502,1504246261309063182),(503,1504246261309030414),(504,1504245711217672206),(505,8191327264458147504329),(506,9187577546323581354118),(507,596757225156504630374375481510),(514,1837530776011939919),(519,579423041480217957366827696266),(522,116562259992721),(527,14228791441),(530,1085494517279613073),(532,9187559527530716823696),(534,3210107309380807507974),(538,14564294809),(543,1121515066753458342),(544,972895730905047175),(559,1540279456911474758),(560,1540279456911474710),(561,576509136654090262),(562,1540278906820018198),(563,3383424),(572,1116998272919207993),(580,132504104697902),(582,1058465223873781963),(592,75566719230552023475134634),(597,136903761952921),(600,190221686292554),(601,190221686292506),(602,940939006663134092958282113050),(603,190221015138330),(613,16644964481),(614,806198215275372566),(615,1558304301116940314),(616,38689574294818503111663663),(624,1121528812863643852),(627,1058452027049615526),(641,70730683712514855479402656),(652,15975961310911032279054),(653,74962293200719305290121384),(661,70730646877573501403455568),(665,36271648864101102483046444),(672,1121523864994111639),(674,614091105863399086078291148956),(679,9150666051479267508390),(681,15385161082004925284434),(687,8892389116999019921579),(691,1053955571093045330),(692,4722830383870988599310),(701,15772401722),(705,33853944816841031007174696),(708,9187564045424129376432),(710,1085495066498539680),(713,132505983885488),(722,1396218142824783910),(732,38689795673764535116357692),(739,4464639049123836264488),(745,571966988240694375566715330608),(749,16108044397),(750,596758433233301074223644999712),(751,9187564043223428407462),(752,9187577554024525258919),(760,1121518366966161565),(764,1121515067424448672),(765,3473536),(774,213856219643910),(775,69521425946094037854437510),(776,216055242899462),(777,213308745809960),(778,222652312666118),(779,117657945956491),(780,224853617901608),(781,70376529477682),(782,1896113853172211750),(783,13355951674952782405679),(784,2810167),(785,3547451),(786,999917878022512785),(787,216057524879400),(788,1035928531555983534),(789,1666460511900459058),(790,3547421),(793,3318049),(794,3350817),(795,75264524655624065786445995),(796,3539072),(797,3187043),(798,179773641162792),(799,8228090126223656927371),(800,102266863665299),(803,164380478373928),(806,3383599),(809,122059280818321),(810,255041945181199821217651351566),(811,3547439),(812,3186995),(813,3383607),(814,132505916866767),(817,3547447),(818,3383611),(819,3416379),(820,2842939),(821,13208332681418425950255),(822,1441187618846343216),(825,3088705),(826,1058448728581857422),(827,3547457),(828,218258695880776),(829,3099395317538511470598),(830,222656742391880),(831,549710062648836114465542234251),(832,96718788444595699669467183),(833,224306009833544),(834,968387733030002838),(835,124829782166441717450604631),(836,13208904651218371756102),(837,3481935),(838,3514703),(839,15975704609030874193934),(840,83571004612695),(841,9187564045425672847533),(842,3449175),(843,1040450275608486038),(844,3514711),(846,1630365194696540234),(847,3416411),(849,3514715),(851,1824024375511933004),(852,576493741612089370),(853,1414216048928317490),(856,792356585258758943291015036960),(857,105563586494497),(858,3449191),(859,3481959),(864,8154402220872941338760),(865,3416427),(866,3481963),(867,1085494518957547718),(868,33853944816845430664527916),(870,1085496168560328873),(871,8523395679932774555783),(872,105561236906039),(873,103915594293390),(874,1040428282691068039),(875,517507299247044817684809220232),(876,3449203),(877,1121523314097250473),(878,544971292731113504),(879,1630435013684904015),(880,4722848424660461813839),(883,1630435022207729743),(884,1040449725315760270),(885,8228090128972100378763),(886,6490990114219468998643909256478752),(887,74962293200719307437859016),(888,74962293200719307437867208),(890,8120926268),(891,70376529690716),(893,69521425977624183921295560),(895,576496490458251296),(896,111834272426525270594928690),(897,63779258589244),(898,3440768),(899,172627285393437),(900,576517383058546767),(901,126455515504777),(904,864786795631353905),(906,14832836817),(910,1080959577744744497),(912,132504104468526),(914,69521425955103986492752072),(916,70374918905882),(918,74962293200719306162569384),(919,8855437070510163378320),(920,8670811988390934077609),(922,1116976274834137143),(928,74962256293718160435380270),(930,128653330301021),(943,8634076139426289926282),(944,1080969473349263407),(945,842273747645841542),(946,8633913996085943459883),(947,136353267228750),(955,869297544232239264),(968,13208949749344904732793),(970,66524413313053),(973,74962256293718160636829871),(974,4787230567801684267853193982386351),(975,111834788980406327463247922),(979,7932924208295196278922),(980,35737349390365),(981,2941231),(982,8120893496),(983,576491542320398358),(984,576527278260314141),(985,3449209),(986,4888645085047460803103957625274400),(987,576527280542253112),(988,119311441690777),(989,13872496542763753201752),(990,3408000),(991,3506304),(992,38690090862199362336251929),(993,576493191587774490),(994,576519583088295974),(995,544999334170386520),(996,1049409090042626104),(997,9150666051479267770566),(998,972895730972352647),(999,136353804386393),(1000,8191331766408306016398),(1001,14021083914122245398557),(1002,1612417324894978118),(1003,136905372786868),(1004,1058448728514674830),(1005,11142297321521979711530),(1006,100617059221639),(1007,100617059246215),(1008,102266863739049),(1009,11806425149669892284448),(1010,576520130897862685),(1011,129204092354606),(1012,35738087718944),(1013,11142315338119512449038),(1014,999912930018467982),(1015,11437526296992653131814),(1016,9224457533569333829771),(1017,96718788228419618752167965),(1018,132506722082992),(1019,35738087735338),(1020,2629947),(1021,1040449725315334286),(1022,136904768675993),(1023,132505648357536),(1024,576527279736946744),(1025,132504104542368),(1026,1085489570484134048),(1027,3449143),(1028,1445725856915226653),(1029,544971292261220381),(1030,1612398074985767010),(1031,576511334804840477),(1032,869296994744795292),(1033,1117024664621359281),(1034,1040449725382910154),(1035,3481903),(1036,1558296054108479517),(1037,4464508418343007879200),(1038,38688024570140883863994390),(1039,62129588469840),(1040,4722830383871055749134),(1041,5071132296076145177172208319135878),(1042,1396148323769171990),(1043,3416445),(1044,1360184405452513294),(1045,106114953126063),(1046,2048215),(1047,8228094636421025251474),(1048,842269349062525062),(1049,70376529608786),(1050,8560289168078717509760),(1051,132504104698031),(1052,1414163272303042586),(1053,2048207),(1054,2842967),(1055,414379550068752410),(1056,508965587066945553),(1057,136902150979737),(1058,1085473624679514269),(1059,16711688345),(1060,1058452027854921882),(1061,67103057766500568564629638),(1062,7822356349788219818144),(1063,103916131229862),(1064,62129588273200),(1065,8228117154969186394287),(1066,508942495980576800),(1067,1040432130981970062),(1068,576519583088328746),(1069,1053928081825734717),(1070,576487143736950822),(1071,13208413754460270542886),(1072,15704318051),(1073,842269899086766219),(1074,932347939015483531),(1075,158882920235048),(1076,999917329071677587),(1077,9150670557827942449320),(1078,134702658117778),(1079,72544220182542367950495883),(1080,9224241334399477915818),(1081,102816619372691),(1082,132505715417264),(1083,3481969),(1084,15680308985534809243696),(1085,1126029113016426669),(1086,72544220164528519331299500),(1087,9150404786065225777184),(1088,1914089222441812010),(1089,576493741612023834),(1090,4722659247634904252433),(1091,70730351734181270345859210),(1092,8634076139426088599690),(1093,1085496168627437740),(1094,75564800543959784178663558),(1095,4280058992004488953888),(1096,4464621008333423632416),(1097,16174973137),(1098,1918659564040838266886),(1099,2031733),(1100,3416435),(1101,508942496047685664),(1102,576493741612130330),(1103,83571004416057),(1104,9150639008432972570679),(1105,9187451388356523950128),(1106,203417771982898),(1107,8633913992245169733770),(1108,1396148323836420118),(1109,1085473625552003228),(1110,93469629595694),(1111,132505379938511),(1112,4722911480553876947000),(1113,1126029114626760843),(1114,1126029114626662539),(1115,576524531562012764),(1116,96218677321870),(1117,13577312603837364183087),(1118,842273747377684630),(1119,1711429987989159996),(1120,576524531159326770),(1121,4464621023177971605563),(1122,69521425950599287017750662),(1123,824254950485975175),(1124,9224453029973129404491),(1125,338958127871063678497347842422916235280406),(1126,864776894657568827),(1127,75262753556496865658331279),(1128,9150670557827942711496),(1129,134704738697416),(1130,128656552321179),(1131,14564384972),(1132,596757829582502938993405526192),(1133,16711885004),(1134,96768432914478),(1135,13872528070708178649113),(1136,75264266383182737120550934),(1137,14832787602),(1138,1572993),(1139,5091464235976380812002496802840776),(1140,1914056233065988110),(1141,132505044336838),(1142,1062978719843958971),(1143,14564352146),(1144,122060287877280),(1145,72846267003353958383468712),(1146,616552477134822323474727624842),(1147,12953428128),(1148,122059280875676),(1149,119310837670039),(1150,8154384215269987958920),(1151,100617461899411),(1152,999920077314203793),(1153,8486322025807343861928),(1154,3121280),(1155,576519582350196815),(1156,1121518367436062870),(1157,1441187618644819997),(1158,8855437073259412701341),(1159,130307833176236),(1160,1121528813870252208),(1161,106115489833113),(1162,132505110650929),(1163,1020135437826175646525613670425),(1164,1085496168627806416),(1165,8670987647470515396778),(1166,1126034609567867050),(1167,1040449725517127830),(1168,67103057766500568564818064),(1169,999913480378343563),(1170,1085494518957400233),(1171,106114214789265),(1172,16712007884),(1173,100616656593031),(1174,106115422724249),(1175,9224435015574619799756),(1176,100953940049993599566864398),(1177,8597218666330316988586),(1178,2629760),(1179,999913480378728583),(1180,9187564045975697481904),(1181,8191286724910715617415),(1182,12953551001),(1183,69521425955105635693084872),(1184,1418684465659994141),(1185,69521425946094587946287304),(1186,16712106199),(1187,136903963369680),(1188,1035928531555958952),(1189,136905574047905),(1190,13208413754460270772294),(1191,14161469587),(1192,8855491083463081918544),(1193,8560329705974331457736),(1194,1040455772629491847),(1195,1126029664985899051),(1196,71032878404550149388493005),(1197,8671005660219757420744),(1198,1121528264047100071),(1199,9187514494833246453960),(1200,122060086575264),(1201,188022327394326),(1202,1040450275608510671),(1203,1121528814205984976),(1204,12282380423),(1206,8634076139976448901318),(1207,8892384607900492439694),(1208,224854490456104),(1209,990906280922316953),(1210,26297235985448724523532298),(1211,299615645535660739432410349608),(1212,999917328869826583),(1213,1085489570752209041),(1214,122059549286545),(1215,579425459811504062688765771947),(1216,1085473625149415592),(1217,999913480378474635),(1218,990906280922259601),(1219,96718788444595698796855325),(1220,1666390692912095282),(1221,75566571647566393403326620),(1222,932341341542989970),(1223,69521425950597084236365958),(1224,9224453029973129404618),(1225,12953550897),(1226,792729753094414482),(1227,26297235985448174767718406),(1228,4169455099202062680104),(1229,8855306445777454497936),(1230,12953321533),(1231,1504261104783187982),(1232,1058448728716075162),(1233,1085473625619144864),(1234,1040455772025577647),(1235,75264524642109967228846280),(1236,190221350682650),(1237,14020647011082320969788),(1238,7674696810111240904840),(1239,767598389157479659845105967126),(1240,614091105900292574227858055366),(1241,132506990542953),(1242,113652604392412726822567977),(1243,1711434386438447196),(1244,999917878962192582),(1245,203424885801010),(1246,15772401851),(1247,128658431598790),(1248,132506990485703),(1249,1085495067505336465),(1250,869298643475431581),(1251,132504104468625),(1252,198465338834984),(1253,1085468127255675049),(1254,12953329680),(1255,1117021358502240355),(1256,9224214310052061986962),(1257,576496490189815840),(1258,9224218816400803995787),(1259,1058449279075721355),(1260,118207768879242),(1261,8892330559207405863110),(1262,11806461204855794393129),(1263,106115422879917),(1264,132503030800430),(1266,132505916858528),(1267,122060220801225),(1268,1914139250019590242),(1269,203426094538802),(1270,32038452888361113923944458),(1271,8560329705972183711912),(1272,127005875159175),(1273,16711065689),(1274,9224457533572756660429),(1275,136903762043084),(1276,1121523315976560841),(1277,8560329705974532849870),(1278,121509860958346),(1279,136905372786904),(1280,136905372664009),(1281,1121528814138884313),(1282,136904701575369),(1283,75264487744096777625034920),(1284,11806492703664504242208),(1285,1441187618846277664),(1286,9224218816401273946282),(1287,17531343052985563827470346),(1288,1360182748199043086),(1289,8892389088408227872910),(1290,136905372663977),(1291,616566986015720789730278367437),(1292,9187559539076260069576),(1293,132504104689824),(1294,75264192524144450668519590),(1295,1121528813937098924),(1296,16711065705),(1297,1044962122311327951),(1298,69521425959608685430431946),(1299,96768433111086),(1300,96768432128039),(1301,9187564044322335940742),(1302,1085496716772614289),(1303,1126003273486229651),(1304,1126034609567867034),(1305,203416228257845),(1306,118761685901513),(1307,69521425946094034700296326),(1308,819750800968704143),(1309,911199133549191299052908453996),(1310,121510599155912),(1311,936862535234707471),(1312,1932103070188691482),(1313,1085496168627699915),(1314,1121528813870309583),(1315,8670969628123868012742),(1316,1085481872359006368),(1317,121510196502728),(1318,1058470169796255819),(1319,13208332681419164295238),(1320,1040455772629557383),(1321,1044962121035997319),(1322,8523373161384344993938),(1323,190221686333466),(1324,1040449725315375251),(1325,9150666051479267909830),(1326,100067437764751),(1327,188022394642454),(1328,70376529608791),(1329,111225898316026437949849648),(1330,132505043296327),(1331,1558374127755821082),(1332,576496490458316832),(1333,8892375600151817486536),(1334,1121528813870399686),(1335,136903761993935),(1336,16443482301),(1337,1121517817747218592),(1338,16443449524),(1339,9224435015574619824334),(1340,9224457507731615899821),(1341,116009685147786),(1342,9187482970731406573702),(1343,32038674276311596202786826),(1344,824254950418817166),(1345,105556874756128),(1346,14020102016151365050397),(1347,968387729405624455),(1348,4464621032526035189812),(1349,1441218405574549536),(1350,1747432393037717551),(1351,14832697501),(1352,999917878492332189),(1353,1819489987075645487),(1354,1126002723327918234),(1355,576522881690370096),(1356,8120664093),(1357,1058449279075868826),(1358,1085463729074946190),(1359,8191286724913870004363),(1360,8486322025257252274310),(1361,1044962122311000233),(1362,8892389111500186714283),(1363,9150404801458388541468),(1364,999920077448151185),(1365,106115020095645),(1366,106115557032093),(1367,8560329705974331482318),(1368,1040428282691272873),(1369,106115557187752),(1370,128658364219558),(1371,111225898279994890608189457),(1372,1826894),(1373,70729798237272470224715911),(1374,10469515325),(1375,1666395640378646583),(1376,134702389682322),(1377,8191327264457341853834),(1378,614090803558139187331616596134),(1379,8670987650768647045163),(1380,6125438744705404038538038238920710),(1381,9224214310052397531275),(1382,127005875363990),(1383,11806208973588639514641),(1384,1396148323836420134),(1385,1040455773166624934),(1386,69823804979453883109982342),(1387,1058442131310518414),(1388,31131758528153741401669642),(1389,1666395640982986834),(1390,1666395639640449079),(1391,1062978720112394410),(1392,1932092074401251350),(1393,124808462950539),(1394,132504104689837),(1395,777520038636113978410867761199),(1396,8855495625550381531290),(1397,4665503917089107316127303529054354),(1398,127008760782983),(1399,4726370957172189611122971573862534),(1400,1121512867528843433),(1401,1121528813870399654),(1402,8191349783005838442653),(1403,1130528314731618442),(1404,8191331764209014341792),(1405,128657693171850),(1406,1049465171377447046),(1407,3506368),(1408,103916332572838),(1409,136904030486741),(1410,1035947225669755014),(1411,1121528814205788361),(1412,1126029114627170474),(1413,79170139185167),(1414,113259361722383),(1415,12322888959833724805134),(1416,111225898279992691517685777),(1417,9224457533572756381866),(1418,164378196393990),(1419,17531121683048928624328710),(1420,1004405533187612826),(1421,56826413423925238221193362),(1422,9224218816400871252138),(1423,9224218816400871252141),(1424,8892118868581959295122),(1425,9261116808147917725862),(1426,508942495779250208),(1427,8523413693231168536710),(1428,70376529518642),(1429,127008760193063),(1430,6862977020473640075402),(1431,12953493661),(1432,136905372541104),(1433,1130531065322496166),(1434,1504261104783188038),(1435,127005875159086),(1436,8670987641421523443850),(1437,8670992134574984798343),(1438,999917878760439964),(1439,6936818040514165268627),(1440,56826413423925238221193367),(1441,1035927977034801206),(1442,106115422920864),(1443,8191196638075767971982),(1444,58337570675922776699854991),(1445,9224430507025579335855),(1446,14832705692),(1447,8671005655820032925834),(1448,72846340763301508094984358),(1449,2744448),(1450,6899893028269067485329),(1451,6494042137350181625991),(1452,12684566620),(1453,127005875372207),(1455,72844680538322124993282214),(1456,132503232192687),(1457,1121530463741853863),(1458,576522881891795004),(1459,62870636662092568835793031),(1460,552186847650658949638955106449),(1461,576519581544865806),(1462,1085489570752692436),(1463,1666456662535790647),(1464,15705358435),(1465,7563885732483294199953),(1466,1130538211141222556),(1467,134704336085199),(1468,15772278971),(1469,132506050601113),(1470,846779545691775003),(1471,1121523315976298665),(1472,113813010899089),(1473,5091464235976343886985853390094470),(1474,3088512),(1475,1126006022265495725),(1476,106114617516192),(1477,4280058992004220321821),(1478,1080981022584717456),(1479,1053968769527742514),(1480,576519582752784426),(1481,1040445325121503367),(1482,70428415494743934782554318),(1483,96768768655499),(1484,102266863780006),(1485,64684246648843006986608690),(1486,1085489569477165209),(1487,132504104632497),(1488,132505177284623),(1489,576520133112619050),(1490,4279937392065502248989),(1491,1121528814071316649),(1492,1121518367436062921),(1493,1121515068162900149),(1494,106115422748817),(1495,8191345279956504141984),(1496,999917328736551072),(1497,900812294585450633),(1498,7969808679346547925128),(1499,106115020071065),(1500,106114214731921),(1501,208915330203708),(1502,4722911482202137485337),(1503,74961592134360418762358936),(1504,1049437680969285774),(1505,1612347497450889254),(1506,16712106188),(1507,576491542320398374),(1508,2031745),(1509,1558374127755780122),(1510,70375992688700),(1511,114912791191690),(1512,1085496164869308521),(1513,8486340044054479618216),(1514,8523413690482456576143),(1515,74962293209700666021634215),(1516,9187577558970112794791),(1517,66526628028445),(1518,16846184619),(1519,869283246352506959),(1520,8191349778607792300230),(1521,8892330561956251828384),(1522,4722830402015615115286),(1523,15705292986),(1524,130304208887976),(1525,136904768463029),(1526,932341339932188806),(1527,113811198722191),(1528,1121523862846480534),(1529,106114147680413),(1530,66526627979293),(1531,188030850367510),(1532,9224453029973129003178),(1533,9150639029324163661929),(1534,1666398389762056242),(1535,1630361895557521450),(1536,1058449279075877039),(1537,576520132105871419),(1538,85772310077578),(1539,70376865235036),(1540,11611144321),(1541,118209782366361),(1542,15772344507),(1543,842273747646120104),(1544,106115422871725),(1545,9187455928792677236870),(1546,9187514494833112236232),(1547,7121294495598079500455),(1548,18438258805648117498970122),(1549,106115489980585),(1551,16711999689),(1552,113643749955257346237980728),(1553,137999246631057),(1554,116007067615330),(1555,75564763632450092364177562),(1556,8670811983992216232071),(1557,7121285486199533084817),(1558,134702859387048),(1559,842273747176317063),(1560,15704121419),(1561,3408064),(1562,8006783227888810475654),(1563,788210208870621322),(1564,10403111055),(1565,1630365194696540239),(1566,1062978719843836074),(1567,792729751819272330),(1568,1278045),(1569,67103537386355031503151246),(1570,102814874558598),(1571,1540297598852866070),(1572,111230030490289986723242032),(1573,12282093703),(1575,1121515614361501830),(1576,1103498469489172659),(1577,1445687919737495574),(1578,576487143736918030),(1579,846779546565165203),(1580,118209782145048),(1581,9224453029973129044138),(1582,131951059410991),(1583,118209782366355),(1584,127005875388591),(1585,1040434330542112918),(1586,752171509736661006),(1587,69823804974949733793865862),(1588,132503030833198),(1589,11142342363015744405542),(1590,136905372369065),(1591,1040437628540108969),(1592,136902151200928),(1593,3506289),(1594,16711999657),(1595,7626485627525553365355790273511464),(1596,12953452697),(1597,576504187979350030),(1598,1085494515534741673),(1599,9224218816400804126867),(1600,75564800543952637487366282),(1601,1058448728514699406),(1602,100615582834826),(1603,1058448728514699409),(1604,10469466139),(1606,96718788444595699669393440),(1607,9039909001651203514542),(1608,869298093920878737),(1609,106114483200145),(1611,1711438235266023484),(1613,747805852612901954708832616486),(1614,98967926202513),(1615,127005875183751),(1617,10847144907794660253719),(1618,74962256293718159898493070),(1619,1842038771873669164),(1620,7708226811946639649682388093968432),(1622,136905574195431),(1623,16712106137),(1624,132506990280849),(1625,118761148645521),(1626,122056328028305),(1627,132505648357469),(1628,13577312602188029632529),(1629,1396207697397170198),(1630,106114147655833),(1631,999917878760439953),(1632,119311039062169),(1633,1085473625216540847),(1635,990910679505698961),(1636,1121528813266370720),(1637,122060555886737),(1643,1121518366966251680),(1644,1121517817142968477),(1645,1121518366965891229),(1646,11142099159290017587238),(1647,120960172171409),(1648,122060556337241),(1649,132506722099376),(1651,1121528264047091879),(1654,1612380482799722566),(1659,7261399777570449922909246547361830),(1660,1121518367771558048),(1661,9187564038278176047261),(1662,9187478464383604203665),(1663,75264524651099022461124785),(1664,226507516248124),(1665,203417772023858),(1666,103916399558813),(1667,1067475719784079514),(1668,96768164479022),(1669,927827290380312637),(1670,108202661326189092844003375),(1671,1121528813870096557),(1672,932341341542989959),(1675,1103503417291497651),(1677,1121528812259319953),(1679,842269349196734606),(1680,9150666051479267893455),(1681,105560699969583),(1682,75566571647589483080433836),(1687,134702188298408),(1688,12483518599),(1691,111225640025564664534827056),(1692,1085497266461343889),(1693,936862535504150543),(1694,98967926169768),(1695,8523373161384681005198),(1696,128105185681579),(1697,13208350699117684908079),(1698,1630361895893065770),(1699,1040455771689918624),(1700,15975961310911032246286),(1701,132504104411281),(1704,103915929870504),(1705,100617260572810),(1706,127558852591655),(1708,172635808219165),(1709,106114684493969),(1712,869297544030847121),(1714,127558852329543),(1715,16711557289),(1716,616566682013202795367262118038),(1718,66800715464475091397607563),(1720,136904768413846),(1722,1053939631262097546),(1724,16712081577),(1729,8486371572000851640494),(1732,1085496168560468137),(1737,1126029113016270957),(1738,9039985566143269421200),(1740,9187559539074246566068),(1741,11585046203638290464813),(1742,132504104444057),(1743,1040455771018895529),(1744,1914121654074990606),(1746,9187559540174227882128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501643,get4 s2501643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67450388491569 0xd5c0c3814d1ace 0xa9c06a88f500ae 0x42408082cf0542) (w 0x33e202bc763004a 0x356547897d030a 0x23d63ad85db0b35 0xb3c077828f1195)) (q (w 0x6401281091896 0x1d6a00cc76300ae 0x348c3ad405784b6 0x25ae54b875a9197) (w 0x16ec28585c50345 0x68e4de88610b6e 0x179421b846b0ea9 0x142c2de85c515b2))) (q (q (w 0x2c4c43085b70b76 0x1adc0d1820d0bfa 0x1d2c61985fb1132 0x7ec5728b5f11ca) (w 0x13f43ab819d041a 0xea43eb85210a86 0xd416782a1051e 0x7fc5af41a38032)) (q (w 0x10de2f58b1283f7 0x11ae4fb84ab0219 0x281a255c4eb07fd 0x86442b824903ba) (w 0x68c16782a10752 0x1d2c10cc01903fe 0x278e53e85fe8493 0x147a4c5c2051315)))) (q (q (q (w 0x251a238cb2708e2 0x30ac214c10d0852 0x345c0d1884706aa 0x304c2f28c5106c6) (w 0xa9c15080190006 0x176c2f5898a94fb 0xcb412d88a30aee 0x9243ad87510e6e)) (q (w 0x640018c130346 0x228e53e82a70542 0x115c486814b0089 0x17946288d171146) (w 0xc15082a71826 0x1792022c1a30032 0x228e0018a7113c6 0x1d6a0aec8ef02b9))) (q (q (w 0x26ec23848ef9136 0x77c6198a071132 0x13bc269810d026a 0x228c167828f02e2) (w 0xea40d18045060a 0x179462884570b7a 0xa8400c80031826 0x20246464471854e)) (q (w 0x16f43ad87510e6e 0x23940018c130bca 0x13f457488e09013 0x243429f8ab909a6) (w 0xea40778809184e 0xc6c23880031826 0xc60985e518a2 0x68c12483010542))))) (q (q (q (q (w 0xc0c18282a70032 0x63c2144249808a 0xd8c124884718e2 0xa8460985e518a2) (w 0x11418288a30006 0x11615380190346 0x20ea124c3f50bc9 0x1ba2181c045060a)) (q (w 0x4321facad315c6 0x77450383f5108e 0xc1d4830306aa 0x6446780450346) (w 0xc0e15382a1059e 0x10a623386cb11e9 0x6403e84718ec2 0xa841d4852111ca))) (q (q (w 0x1144de83030e96 0x3b2404c1a30432 0x304a451c8fd08d6 0x106427648cf8006) (w 0x11c400188a3119e 0x281c0ee854703be 0x14844728019054e 0xc0c3a582a10752)) (q (w 0x68c10c8045137a 0x239421441df9012 0x114c66544718ec2 0xedc23583650bca) (w 0xc34238805d00a6 0x17fc0ce810d0616 0x77c29f853d07ea 0xb3c15389bd1012)))) (q (q (q (w 0x1140d180190006 0x1d2c15083a90a42 0xf8c55c83030432 0x22cc5744019808a) (w 0x71a022c5fd040a 0x6415082d70fae 0x1761508c6d0006 0x16b420e88db07a5)) (q (w 0x2c8413687f11a0e 0x7ec45e81bf15ca 0xa9c147805d03fe 0x257202ec5fd0032) (w 0xa8445e863f037e 0x6416b41a38032 0x640fdcd6903bf 0x1d6c12d88f4840b))) (q (q (w 0x1b2c3a8874b11ca 0xea4472852108ce 0x34c31c42198542 0x30ac3a58b0d1a92) (w 0x1444022821913be 0xa840cf81c70752 0x8140cb84d50006 0x6416b805d0346)) (q (w 0x67463681fa808b 0x30f202ec0190542 0x7641d441a38402 0x8163f0819c83f7) (w 0x33f210cc27b06b5 0x10241f74303830a 0xe4e1c98532861b 0xd6a1e9c1850165)))))) (q (q (q (q (q (w 0x11ae0c783f584ea 0x2222238cab306a9 0x215c51b4533804e 0x30d4255404d809a) (w 0x44457745478246 0x9142a388351432 0x18fe0198023037e 0x303a3ebc46d1609)) (q (w 0xb5c16a8c110366 0xb545668ce68fe3 0x3662404c03305ae 0x2c045ec88a3857a) (w 0x22f60198b5b06aa 0x2bbc41a8b050fa1 0x233c62f863e919f 0x366415e85cb06ae))) (q (q (w 0x6fc5ec8241048a 0x18fe0198023059e 0x151e25580250a8d 0x10fc2a3801d17d9) (w 0x2c045cc80c706ae 0x22f4019863f05a6 0xffa2a3c8090ea6 0x12aa1e6c401079a)) (q (w 0xcc2f285e30a26 0xd9c23187548c7f 0x11f422884ab1a7e 0x100c4b5445181de) (w 0x148428983ff1013 0xd5c31f8451106a 0x18a40ea819d0442 0x2732228c2cf04a6)))) (q (q (q (w 0x1b2c3ad859f04ba 0x100c1ad874b08ce 0x20d4290851307fe 0x127c2e7863e906b) (w 0xcc228835b106a 0x11440fd894888a3 0x266a0fdc2cf0066 0x11460cc8d950c7e)) (q (w 0x63c20c8c4319bd 0x7ec0cc81c708a2 0x2ddc4b241fb8046 0x313c1248617102a) (w 0x224003804b108e 0x228c5b144518046 0x114616784511b06 0x18fe1aa809f06ad))) (q (q (w 0xfe241ac0931399 0x20d41ad80a315f2 0x2fac2f283a50a26 0x8c0cc81c7057a) (w 0xcc0fd84510c7e 0x249c6a8835a8147 0x114431f80a3106a 0xd5a051c03303f6)) (q (w 0x7ee04989cd1602 0x127c62580250fa1 0xfe643685e50492 0x7ec1aa828b1731) (w 0xfe401941fb8146 0x2c040fd43f9818e 0x7544cd40a38146 0x202442541d586b6))))) (q (q (q (q (w 0x1d2c62e85210a26 0xb546738d710386 0x7ee01980a305ae 0x63c20c89611099) (w 0x35c429e851303f6 0x28c16a82d719ce 0x28e2a387530066 0x28a0fdc1d51601)) (q (w 0x1541ab40a381a6 0x1565cc80a3109e 0x2f22228c84f06ad 0xfe416b405580aa) (w 0x2baa02ac05505a6 0xae45f88cad0b4e 0x212a151c2cf0546 0x22bc091810d08da))) (q (q (w 0xff42b08a428247 0x259c09180070112 0x27fc65685cb115e 0xb543148cff0046) (w 0x2262ff82870546 0xad415e8cad1291 0x23ca044c08906aa 0x26041aa819d1a1e)) (q (w 0xd5c048835a8247 0xca044c1230112 0x15404481239792 0x61c40140558146) (w 0x1d4c05180551156 0xd6c048898080ab 0x1512044c80306ae 0x16b46718585178a)))) (q (q (q (w 0x67415e8be7082e 0x61c2d682291156 0x20dc1ad8b5b082e 0x28c02a82770ea6) (w 0x359c50340559572 0x2862048c3551b06 0x313c0ae810d1752 0xd542e5824118ae)) (q (w 0x6f40df819d0662 0x6416981b317b2 0x664238c110fe2 0x64051c4cb0065) (w 0x28a151cab900aa 0x100c4a840a39572 0x29d4229852109da 0x16f46ca85cf0752))) (q (q (w 0xfe66388187031e 0x144c27589210ea5 0xfe45b185e50bc6 0xa8c4de8c71031e) (w 0xa8e02a8ab90146 0xa8c0efc1df05a5 0x27fa051c0550146 0x20dc3148b3f189e)) (q (w 0x35e40ce833106aa 0x2b9402e8c2f05aa 0x48c051805503be 0x23043c140559572) (w 0x2db2051c8e50f0a 0xd4a151c36510ea 0x5dc3a843f98502 0x19e03388e48a8b))))))) (q (q (q (q (q (q (w 0x10da2a3c5eb1695 0x6241fc443783fa 0xfe63028a088313 0x2dca0f0c28503c1) (w 0x182c4c34285830a 0x18fe30088de8b9f 0x16e23d8c6010f61 0x134c5d845b98c06)) (q (w 0x2026302881c8fe3 0x22da026c0470099 0x181c018481d8c06 0xf8630583e08063) (w 0x82094c17d0251 0x180464b402184e6 0x182e2f586ec82fb 0x1ed2376c9d71315))) (q (q (w 0x14442b846098c12 0x2a740258adf0b56 0x9b40fc824b0b0e 0xd0c472834c8a23) (w 0x15c601287d68687 0x301a2d5c6071161 0x181460146078c02 0x136001804c8c0b)) (q (w 0x1bea0e4c5eb0391 0x135446c47b589a6 0x20d629b8a1e8faf 0x13ba368c6d10e99) (w 0xa3c6ac484b830e 0x67c0f182d310e2 0x195c311823d0476 0x2e7c3a580750c72)))) (q (q (q (w 0x213602a825304ee 0x21342d685770c0d 0x1cdc4e68bc9097e 0x1d7427185fd030e) (w 0x174c3db484d8246 0x148c29685c70eae 0x1d742ce8b110a5e 0x171e2fd88770eaa)) (q (w 0x217a1dfc3bf0eb5 0x1d5c04d8099046a 0x1a2c35b85c7077e 0x134c3aa84870bf6) (w 0x132c3ad803317be 0x1d744e68723109a 0x8d60c6805507c6 0x132a1dfc6010e3d))) (q (q (w 0xefa2e3c235138e 0x171c02a872100ea 0x217a1dfc4cb046a 0x1d743ad87570136) (w 0x17ec35b85c78eaa 0x674228819f037e 0x2c343a58b8909a6 0xefc019805507c6)) (q (w 0x1b4c1ac45d3846a 0x1c842e9426984d2 0xf8c586874b04d2 0x9a6036823500aa) (w 0x2a621fac23507ea 0x2cbc1ab87370636 0x203a2e9c75d046a 0x1d3c25f887b0756))))) (q (q (q (q (w 0x35841ac873707ba 0x174c0ce827b1926 0x8d413489270bfa 0xefc01983f50e96) (w 0x9a611a8269138e 0x204213dc6010efd 0x8d40cd88451346 0x11441298c64877f)) (q (w 0x1c84134833f06b6 0x8d41ab8235077e 0x2acc11a835687bb 0x2f2411a880307ba) (w 0xf74597819c87bb 0xefe1df82351006 0x8d41eec33306ad 0x174e681875c87eb))) (q (q (w 0xa3c3de88990eaa 0x132c01984d305a6 0x6744938b8903aa 0xefc11a8b4507ea) (w 0x8d40fd83568067 0x7ee1178033077e 0x1d0a1fac23504c9 0x2663a3870d0132)) (q (w 0x1d6c1f1809b0619 0x18043e987128c03 0x209c34587550132 0x1ef42fd86670d3e) (w 0x1144273819c8133 0xfd404c8503037e 0x1540fd874b1712 0x134c0198269046a)))) (q (q (q (w 0x11ac04cc3bf0996 0x264493818283f7 0x20a42284099846a 0x2044134823506b6) (w 0x1d2c04c85fb102e 0xefc11a84cb03f6 0x1d2a019c1230066 0x180c3a340998366)) (q (w 0x60e21684608247 0x118c2fd83e710f1 0x148412980d30eaa 0xad416a80ef00aa) (w 0x17945f5849508fa 0xd6c110819d057a 0x1d2c62a803306ae 0x11440cf82bd17b2))) (q (q (w 0x94c1ab8221033a 0x7ee069803306b6 0xda434c81e90305 0x118c3df885d06da) (w 0x1df41b287990782 0x125424f874b03f6 0x2f641d280ef08fa 0x2fac0cf82d50bca)) (q (w 0x67422882b5057a 0x94c63880d300aa 0xcc1ab835b0442 0x60e019835b1ace) (w 0x7ee3ab8be50ea9 0x1bcc333869f0fa5 0x1cdc06984670f7a 0x8d63a78183030e)))))) (q (q (q (q (q (w 0x51a134c9cd0305 0x6fc6d243bf83fa 0x1d6a1e0c03303be 0x8f432686cb1622) (w 0x1484134819f01a6 0x6fc3a58b0d0782 0x63c019823503be 0x94c02a83e30306)) (q (w 0x8d40ef81bb08e2 0x214c00c41838066 0x60c11a80330122 0x64198895c8033) (w 0xcc11a81df0306 0x6460b88368033 0x20d2048c03303be 0x2fac1d441839a1e))) (q (q (w 0x27fc47d89be846b 0xf8c16a862919fe 0x9a600c803300aa 0x640488cc30555) (w 0x257c20e84e08123 0x313c08682ab982a 0x22c003809105aa 0x9dc2358b3116b6)) (q (w 0x211c00c805507c6 0x271a048c0331896 0x224019410d831e 0x46c13440898032) (w 0x9dc019862919fe 0x12540fd42698032 0xb3c2ef843f08fa 0xcc033805501de)))) (q (q (q (w 0x224141827d033a 0xb5a0fdc2690032 0x1d2c58681fb18ca 0x1541f1825304ee) (w 0x2240198067021a 0x24454e40558032 0x1541aa821b0032 0x64572805c83f7)) (q (w 0x138c2d6405d8066 0x7ec4558bd28437 0xad40c3805d067e 0x64044805506aa) (w 0xad402e833f1a1e 0xd5404481870032 0xd5202ec03300aa 0x8d60198055046a))) (q (q (w 0x13ac0038aa50415 0x9342f2894b0492 0x11c40ce8091057a 0x6411a85431456) (w 0x8c02a83550112 0xcc02e82d505a6 0x65c0fd89488113 0xd5402e81830112)) (q (w 0x66019801900aa 0x15ca019cacf0e1d 0x144413685ad179e 0x93202ac58703f2) (w 0x22645a805d98b6 0x29dc2d68d410b51 0x1aca048cb090b0a 0x5ba0c1c17102d2))))) (q (q (q (q (w 0x10e0a9814f0086 0x53e55181dd1561 0x179a0a9cd1f0e95 0x2240a341dd8a26) (w 0x1c04540898bfa 0x1b443ae408b800a 0x1d5c610875c828f 0xfe211acb8503f7)) (q (w 0x99c387426985ca 0xad63a882678eb6 0xcfe191832d0e75 0x13d2021c04302d1) (w 0x10441dc43c18302 0x15b41e7892e8773 0x124c27643f589ea 0x1884232442d91a2))) (q (q (w 0x1f7c0044451859a 0x1c54535446391fe 0x1484676444f889e 0xacc10b861288e3) (w 0xd341a581cf0bee 0xf410789ec842f 0x1d72107c2fb05f2 0x302c159c72305ea)) (q (w 0x1cdc19086aa869b 0x138621985668997 0x52406b86c102d1 0x327401680b316aa) (w 0x1c016819707b2 0x4b21eccc9d16aa 0x52406b8a2f16d2 0x1d52273cc23196a)))) (q (q (q (w 0x138626984bf09c2 0x12a459e84550269 0x332c25c86f50eba 0xcb439b802d09c2) (w 0xf6427380830e6e 0x1d44472802d1802 0xf6664e8b551712 0x52406b8b690269)) (q (w 0x65c1ec8341196a 0x32745aa8b89005a 0x1d6444b8702805b 0xb60b8802c81af) (w 0x131420f87f11735 0x1d340c1828505c6 0xc54446828f0186 0x1d4447280070e46))) (q (q (w 0x5c464886b30292 0xbd43d64183800a 0x13cc3ae83d988fa 0x5a2181c41f0606) (w 0x17f418184c501be 0x1d4435981490306 0x37e39181711922 0xb8c4d0861d0e09)) (q (w 0x92c3a68c45033e 0x19d43f3873100fe 0x309222ac2f7045e 0x2314445895d112e) (w 0x1d5c126808310c2 0x176c2ac44e1993a 0x91c0598861084e 0x32743ac84e103c6)))))))) (q (q (q (q (q (q (q (w 0x7640eb81b50672 0x6dc3ab87bd0d86 0x11ac47283371a0a 0xb2c077837f09a6) (w 0x1d341718705100e 0x327422a819f0366 0x23943a88d05066e 0x1b7a0d9c72308d6)) (q (w 0x1d645bf8ba709ee 0x1b8c31f8754836b 0x1c0a270c75d08ce 0x20b427044e78b7e) (w 0x1b0c0da875d05ea 0x21845ff41b58f7a 0x121c5f244e18eb2 0x1382275c75506fe))) (q (q (w 0x1b0c0da875703c6 0x93c04187530f7a 0x11540d98b230496 0x1acc19b8d05193a) (w 0x5c423588e50ea2 0x108c06a41b38e46 0x78c5ff41b599b6 0x6d426a8b1d0ea6)) (q (w 0x239443087bd0d86 0x11563ab87591922 0xb2c3ad81190b55 0x2cc3a6842705d6) (w 0x5c40cf801b037a 0x1c14403824f00fe 0x13862d5875c8037 0x115403f801b0eb9)))) (q (q (q (w 0x324447281830012 0x6cc391817113aa 0xf64277401b8eae 0xc0c0da84c50eba) (w 0x6c2fe8c910ea2 0x6e0d9872302e2 0x1b5443180df0011 0x37a00dc1b30036)) (q (w 0xadc0b2407f8366 0x52c0ff805b0622 0x6d4270875680b7 0xdfc08c84d30706) (w 0x1d3427f82e30f5e 0x1d6c391828f0542 0x9d43a888e504f2 0x6c64e805b0012))) (q (q (w 0x1fe03f81710366 0x1edc5c0847d1219 0x1d741de830305ea 0x17f40da897d112e) (w 0x145c3ab40df8626 0x15642cd88610a42 0x1ef42fd86c310ee 0x9042ed875909fe)) (q (w 0x16c03f80df03c6 0x32743ad88e50ea2 0x6c129827904ea 0x6e0d9872302e2) (w 0x1d340cf82e3178d 0x1d4414782a11852 0x524189800911ca 0x17ac4eb8275193a))))) (q (q (q (q (w 0x6c3f38c011536 0x6cc39182f7045e 0x6c64886b28037 0x1dda00dc1710366) (w 0x1d7202dc2751712 0x12fc254807f8dea 0x2d5406280c1013a 0x1d72060c19d1a3e)) (q (w 0x30c37a809d0952 0x30425f8319018e 0x67468f8b5503ea 0x21a43aa409d8636) (w 0x1d7421984a9197e 0x1d6425c86f50b72 0x17f42f587531996 0x32c404e80830eb6))) (q (q (w 0x6741148b551a3e 0xc6c0b8801b0e6e 0x332c3298a3c813b 0x30626a8b811966) (w 0xc6c25f8caf00fd 0x1cdc04e807f857a 0x15dc5e6409d8036 0x12fc5b2875b1962)) (q (w 0x23946008759065a 0x1cdc04e805b0ea2 0x664016409d82e2 0x12fc5b2402d8036) (w 0xcb43ad88e50eb2 0x225a06fc05b0ea2 0x22642db8183995e 0x247427b828f0f7a)))) (q (q (q (w 0x1f9c2f58bf90626 0x239417b822f01be 0x3274135827900b6 0x1cdc04e8c9d00fe) (w 0x1fe01681710036 0x9e40048b3b18b5 0x30042f589d70196 0x27617b822f0fce)) (q (w 0x3bc16484a9028d 0xac4038bb50256 0xa943a680090e0a 0x23940b8828f0542) (w 0x25543ab402b81c2 0x1b0c3a9855910c2 0x1d6427f87bd1746 0xc540f181490012))) (q (q (w 0x23942ed802b0626 0x275404e817100b6 0x6c03f802d1a0a 0x31142138b668057) (w 0x30fc1d3405b84f2 0xc540b48065054a 0xac13c805b02ca 0x275400d817101c2)) (q (w 0xae016807f1a0a 0x31fc53c8c370161 0x6740fa8063045a 0x5c44ea802b193a) (w 0x1fc0168d05013a 0x6e03f801b1846 0x2432015c4eb0e45 0x235c20c841f084e)))))) (q (q (q (q (q (w 0x17ea016c97d0fe2 0x19c475805b93d2 0x17f427688f1079e 0x1a6403387be80ff) (w 0x1d544738a5f09e2 0x11f4254849506fe 0x1d5c2fe84f900fe 0x1ea43a8407f8eb2)) (q (w 0x1b4410874b04ee 0x5c403383fd04a6 0x23c41e785930e6e 0x1d5c2fe84ed1522) (w 0xf444d9409d86be 0x12544ac894300fe 0xd7c3a685fd013a 0x218402d896c80ff))) (q (q (w 0x227202dc7570bfa 0x2763a78c89064e 0x148439b805b0bd6 0x19c50085e71522) (w 0x1d3403f88db0ffe 0x99c37f405b8bfa 0x14dc22789fe80ff 0x1acc49a83e08163)) (q (w 0x1d4419688e50952 0x1d6c54787370032 0x209c4d540cb8162 0x1d4419688e51866) (w 0x12e406587370032 0x2f6c3a840cb951e 0x1d7439b80df8032 0x32e54784b90196)))) (q (q (q (w 0x4cc18d8a3b0ea1 0x225c36586f3117e 0x176c40e84670b7a 0x2a3c39b84b90eb2) (w 0x10f20d9c75b0c06 0x112c5258151102a 0x8b624a89648453 0x322440c86691071)) (q (w 0x12a46594275864e 0xc0e0b881770d66 0x2de421982750e9d 0x8b639b822d0eaa) (w 0x15ec1afc2990f29 0x1354114822d0eba 0x1d3454787370972 0x20b43aa42298196))) (q (q (w 0x13dc2da8433045b 0x15dc37689fd1322 0x225c37a86070636 0x17ac44c84b90eba) (w 0x1ef434f87d30e9e 0x18e431184670de6 0x1cdc3ad86030452 0x167a1ecc1b3151e)) (q (w 0x94c29084b107ca 0xd642f3843308ca 0x137426c875506fe 0x1d444de882d127a) (w 0x1d4c25c831b065a 0x1efc34c86cb0452 0x1a7c3e9874f0bd6 0x188c23386f30f7a))))) (q (q (q (q (w 0x1cdc06586030c72 0x13642f24229951e 0x1a7c3e9874f137a 0x1cdc31c86230f7a) (w 0x8a42fa85bd151e 0x6cc23386f307b2 0x6ce25c875b0c06 0x2c43ae84b90de9)) (q (w 0x63450d42298366 0x51c175872307b3 0x1f021f2c75d0e9a 0x1f2448c44558866) (w 0x11543aa882d0bd6 0xd5c274818d0e46 0x8a418d832d0ea2 0x225c1af874f07ca))) (q (q (w 0x6cc058875d1792 0x2a3c39b80cb0e9a 0x181c2bb88d08197 0x32c25c84e90367) (w 0x2d641ac42298eba 0x2e8441043598eba 0x94c13b81b30e96 0x1d5c25c822906b2)) (q (w 0x1d343ae8bc90196 0x1d443598b8a8367 0x8d43ad42298e6e 0x1c8c17582290366) (w 0x1d740658a8f0972 0x6ce3a688971792 0xc6c196893d0ea1 0x1cdc25c81b30dea)))) (q (q (q (w 0x1d7406f875d151e 0x37e54787370972 0x12e42de89050be9 0x1cdc3a8832d11ca) (w 0x28943a941b3951e 0x1c5451e87550e12 0x1d5c23e84d9092a 0x1794114c0df0196)) (q (w 0x6447280df0366 0x1f6c4ab84b08367 0x1d543a5843304b6 0x15dc2f589450346) (w 0x17d42fb87590b7a 0x195c27e832d0266 0x31cc35187d30e9e 0x18e431184670de6))) (q (q (w 0x4ce3ab875b0c06 0x10cc25883ab11d9 0x16f42bb89450eaa 0x22fc2fa85f70eb2) (w 0x119c3798c730d46 0x1ca211ac75b0c06 0x1d343aa837f135e 0x7243a581a9181a)) (q (w 0xc6c49e86630bd6 0x4cc3a884fd046a 0x12e406f81b30e9a 0x31cc35187d30e9e) (w 0x18e431184670de6 0x32c3ab875b0c06 0x2622099ca8f0e6e 0x25143aa872916fa))))))) (q (q (q (q (q (q (w 0x20742ac85bd03c6 0x4cc3ac85db10c2 0x1f4c3a782350636 0x1bcc31186c31132) (w 0x119c31c87bd0d46 0x12e43ad860318e6 0x1d5c27e8a8f0e6e 0x159a099c0df0196)) (q (w 0x10cc23284b114ca 0x16a0e4c75506fe 0x134c3da85ff082e 0x1f4c3a783d90392) (w 0x1bcc311869f0d32 0x119c31c87bd0f7e 0x32c54787370972 0x4cc11481b301be))) (q (q (w 0x17fc26e8a7280b7 0x16c11480df0bd6 0x1d345478737013a 0x1ffc3da405b8366) (w 0x286c3a7409d892a 0x2743aa843304ea 0x1cdc25c805b00ce 0x1d3406f80cb151e)) (q (w 0x12c202dc1330366 0x1a7c3a785f7149a 0x1ef413a85670de6 0x1ffc3aa843308ce) (w 0x32c27e84b9013a 0x8a40d9874d01be 0x1d44196813311ca 0x276547873700b6)))) (q (q (q (w 0x209c2fb85770b59 0xcb43de87a904a6 0x1d4404e817109d2 0x12e4099805b11ca) (w 0x195202dca8f0e6e 0x1e2204ec07504ba 0x23943c3878314c6 0x206441e84648197)) (q (w 0xa6430d40df8866 0x12a44ff41338866 0x72624389168367 0x1d2a114c4fb1065) (w 0x2d4c4984235934a 0x9d6064844284bb 0x1d421acc09b12c5 0x1a2203fc8e500fe))) (q (q (w 0xf663ad875d0136 0x1672221c409156d 0x1a443ae445584b6 0x13760c68b9c898b) (w 0x20541ff804b0355 0x54284404b8f9a 0xdc40d6850e802b 0x2a3466e86128357)) (q (w 0xa5a0d6c2db05c2 0xf242ab429781f2 0x73428543c38786 0xd8c50b41cd83a6) (w 0x1dec27c877883a7 0x13865a1876c8793 0x19ea274c8e50c71 0x10c45ff803d06de))))) (q (q (q (q (w 0xfc41e1838b0872 0x267c48384f9099e 0x17ec362868b075e 0xb2a1c5c7bf0d46) (w 0x1d821e1c80108ba 0x12c2267c419082e 0xaec0b544eb9192 0x144600c87508a07)) (q (w 0x1d0a2acc5211019 0x26f427f456d865a 0xe943ff457394a2 0x7ea1d2c5490a9a) (w 0x29bc27741fb912e 0x1c6a2a4ccdb19b2 0x16ea2bdc7191312 0x1d542c9c43316e2))) (q (q (w 0x23943de88990b73 0x22222b9c5730032 0x17de001801d004a 0x17dc168801f0a65) (w 0x26f40018573051e 0x5e60bc870e8a67 0x14ca2b9c57b0e2d 0xf3c49b453389aa)) (q (w 0x21543ad457b87aa 0x180629b8a528bef 0x25aa30ec69908c1 0x672310c5210e3a) (w 0x70c68881f9087e 0x294427f8a530a7e 0x239453784190c42 0x18042888a530032)))) (q (q (q (w 0x32bc0c846018806 0x13b4548862188a6 0x2041b288db12c2 0x13fc30084d5148e) (w 0xe045298a510a7a 0x40416a46018032 0x18a60028caf10da 0x1f74453856b1275)) (q (w 0x21c0de8d111076 0x1812326c4d50006 0x256c2bb849f196e 0x133c59887d70b5a) (w 0xc8c50588ef04a6 0x6447286390cee 0x19343a585110c02 0x152435944cf8e9e))) (q (q (w 0x135400c84cf02e2 0x125422044cf8c52 0x152429984cf0a93 0x13a600c84e8899f) (w 0xf6a2a4c0031575 0x92a1edc003010a 0x92e0de81f504da 0xedc02f898300a5)) (q (w 0x17ca02fc07d1246 0xe4203ec3490b2e 0xe4617782f30baa 0x13ba250c4a10add) (w 0x1d6a2b7c4f11982 0x8c5434597903e 0x17565698ad51472 0x13ca300c3cd06c9)))))) (q (q (q (q (q (w 0xfcc49f4605892a 0x18061be860087e7 0xeb435685c30451 0x8a61d883af0c2a) (w 0x1a540ad811708c9 0x12cc35286a10c5a 0x17208bc433107e 0x17ac33a827709fa)) (q (w 0x225c2a9405d8402 0x22220adc7590866 0xec6569837d048e 0xb2232c1410e91) (w 0x316c600402d830a 0x12862f582010942 0x12ce277890111b5 0x13c22e1cbe30ffd))) (q (q (w 0x9cc1fb4225844a 0x178a1fbc53b036e 0x8062fe8201123a 0x15ba316c5eb1419) (w 0x13ca326c4d5031a 0x157a1ccc4d50732 0x9cc0108c7d0a76 0x100402888888a77)) (q (w 0x157e29b863680a3 0x24ca205c40b148d 0x55c5dd46378b46 0xdf4025415782b2) (w 0x2cd2025c4d3082e 0xc8c4d5415996a6 0x19d627c8c3a8cd3 0x1bd444e84af0c35)))) (q (q (q (w 0x2092344c5bf0532 0x3dc3b746918352 0x2e7c47246a18e66 0x2d14472835b01a6) (w 0x29cc47246a591ca 0x1b0653984ee8d57 0x239400c86030edd 0x1dd423e87fe8dab)) (q (w 0x1adc34c8d0d14be 0x1ae232fc65f0cc2 0xa40d58371002e 0x4340f6871300e2) (w 0xb3416e82e70536 0x239407b865f0596 0x195200bc1a903d6 0x1dd427a80750806))) (q (q (w 0x94c3ff86ab0e26 0x1c9c1ad84a91a96 0x1de413d88e5002e 0xdd41e4822d03d6) (w 0x180c3be84ff0bda 0x64352876504f6 0x1d640f5822f11ca 0xa60c68722802f)) (q (w 0x34c086c0671791 0x1eac6a14017802e 0xd6c47241ab8fb6 0x170a13dc10d045b) (w 0x67216ec4d5082e 0x134c30242e79492 0x170e20b83fc8793 0x6427f83750ead))))) (q (q (q (q (w 0x1d32302c22f11ca 0x239400c86050352 0xd9c47587688cab 0x157428783ab075e) (w 0x643b6876b09c2 0x2fac1ab465f91ca 0x6ac290819d11ca 0x1ad432f87590c0a)) (q (w 0x8e432786510d86 0x6427f83750caa 0x43413e8283045e 0x5c472827b04a6) (w 0x104c4d840179792 0x1a82086c54d0736 0x6ae47280190c06 0x1df200bc01701a5))) (q (q (w 0x10cc228427b8c06 0x1d540d480f706d6 0x33ec40c873e8827 0x10cc66486a30972) (w 0x6a420982cd0cc2 0x17f407b82990eae 0x46408b44138eaa 0x50406f8327107e)) (q (w 0xdac25c8cfb0e72 0x104c3b4876b1992 0x239400c87550bfa 0x37e00b85eb0e9e) (w 0x5c08bc5370235 0x1ffc4ac88da8237 0x17f400b80df082e 0x1bec27740df8236)))) (q (q (q (w 0x37c24a87ff100a 0x1b0206fc5fd0236 0x48a08dc8e5092a 0x6d418d82fb0282) (w 0x1a6c4cd83570c46 0x1b5414c88e514be 0x104e36088e48247 0x48c0cc8af106b5)) (q (w 0x6ac209847d093e 0x37c13d811b0eaa 0x8bc47285fd0bd6 0x136453940df802e) (w 0x24e208dc8e50bfe 0x3492091c27d0b0e 0xcc45f585370b46 0x48c0ce835b06ae))) (q (q (w 0x23944018017045e 0x5c08d8cc8802f 0x5e39180df01a6 0x2f2400b806701a5) (w 0x37e0c68294802f 0x30b208dc28318f1 0x24f42548caf0bf2 0x5c0c68bc91812)) (q (w 0x12545fb401791ca 0x30c43a9412388fa 0x1d2c13b80d28357 0x19c11688e5002e) (w 0x27200bcbc901a6 0x17bc41940678812 0x17ec3628557120e 0x56204ec017075e))))))))) (q (q (q (q (q (q (q (q (w 0x19241b78679149e 0xebc5c881ef162e 0x34e00b87050d6a 0x7be3c284e70f0d) (w 0x51c3a882671505 0x167c1a38800845b 0x119c365852d080e 0x2664654427b802e)) (q (w 0x5c1a482ef05e6 0x2e7402d8cca84fb 0x7e60fc8088852b 0x1d2a203c58d1115) (w 0x14ac3aa407b80f6 0x6743a586d3163e 0x1d4c498806d1742 0x1a3420184d30bfa))) (q (q (w 0x104e00b84d50f7e 0x934369821d02dd 0x19b43a7416f833a 0x5c340421d8ea2) (w 0x114627b8a60849b 0x2a5a24fc0170f7d 0x5bc3a544d9802e 0x138c26d806d1742)) (q (w 0x172c22b893904ba 0x134c26a87531126 0x16844ff85e50806 0x137c2f385a70a86) (w 0x24e4209416f802e 0x150c2d089ff02de 0x224c2e585e70b4e 0x29da0b7c4df0bca)))) (q (q (q (w 0x29dc2ed44138aee 0x13542fe85990aee 0x137c2f385210806 0x5c23386cb02de) (w 0x1d54228816f0eb6 0x137c2f285bd09a6 0x2ecc097416f802e 0x6645da80e10746)) (q (w 0x209c20985f2825f 0x30cc19184f70eb2 0x1d6c133883310a2 0x10cc44b87510e9e) (w 0x1d5420184d50bfa 0x224c00b84d302de 0x1d3c099874c8827 0x5bc2098019112e))) (q (q (w 0x4ce00b84d30eaa 0x1d5c5d083670469 0x1d644308b6b02b2 0xc8c2f9857714ee) (w 0x1d3427b80190ea2 0x17f444b8add14c2 0x1bcc26a87530806 0x5bc38286d908ce)) (q (w 0x4cc5c68755002e 0x4ce269874f09aa 0x21ec11ac1fd0c59 0x2209c5fd0336) (w 0x12c4039806f097e 0x1a8c14d83ed1352 0x10cc3df861b0d1a 0xbdc2018897002e))))) (q (q (q (q (w 0x15a43ab406f82de 0x1d2c0f18aaf1742 0x151c2ba887d0b42 0x225c53084f714ee) (w 0x1d5426a85fd0826 0x5c3a6816f09a6 0x1d54099806f0756 0x1be3a6870f09a6)) (q (w 0x30ec29084f7155d 0x134c26a875b0b2e 0x67c1e140738806 0x1354557851f0a42) (w 0x134c38288070eaa 0xf9427f801706ce 0x564362875700e6 0x1bc3ac85fb0dc2))) (q (q (w 0x4cc201875d0e9a 0x5c0b784d30eaa 0x1eb2037c4d50ea6 0x1d7439182b3090e) (w 0x1d44269875500e7 0x9643a541598032 0xd6418d81bf0dfe 0x21cc16980ef105e)) (q (w 0x643a884d505aa 0x186c14787050d2a 0x5c26987550866 0x1bac63383588787) (w 0xb546a9812f01de 0x138c26f84d512d2 0x298427b87050d2a 0x1d54219861b051e)))) (q (q (q (w 0x56444b83c302ee 0x4cc0b7870f09a6 0x5c03780190ea2 0x3bc3e58358825f) (w 0x108c4b482d5070a 0x1b642e9828f0d2a 0x225c53084f70e0a 0x1354097842702de)) (q (w 0x4ce00b84d30eaa 0x166425e821512ed 0x31dc30385f30b3a 0x26d4099874d0526) (w 0x1d7420188970ba6 0x107c222875b0eaa 0x119c37986e30d96 0x4bc21387050db2))) (q (q (w 0x4be00b84d302de 0x20ca099cbfb0f45 0x56600b84330b7e 0x5c25e857f0ded) (w 0x85627b815882df 0x73c14c82db041d 0xa644ce86a8839f 0x645a2874f0e9a)) (q (w 0x1d3c5558c89002e 0x2c340c7820f968a 0xd3e00b834e870b 0x175a1a4c0170691) (w 0x5c2ec43c3802e 0x107e00b859c8827 0x17ca211c0170b35 0x5c2fa4445802e)))))) (q (q (q (q (q (w 0xd2e00b834a88a3 0x1eba22bc0170b3d 0x5c23344db802e 0x137e00b87b688cf) (w 0x1c12271c0170c71 0x5c3de452b802e 0x153600b85fa8a8f 0x1f4a2c6c017120d)) (q (w 0x5c3f24599802e 0x167600b87088b37 0x2daa176c01705d9 0x5c3e2459f802e) (w 0x175e00b88328b47 0x12d22ecc01718f5 0x5c37f44b5802e 0x17ce00b88588bdf))) (q (q (w 0x21fa2fac01710b9 0x5c41045f9802e 0x180e00b88828bf7 0x2272268c01709a1) (w 0x5c4004605802e 0x18e600b8a848c5b 0x22122a9c0170aa5 0x5c2b44649802e)) (q (w 0x193e00b86b08ad3 0x1ca22b3c0170acd 0x5c4e94651802e 0x68600b81a08cab) (w 0x1fca32fc0170f85 0x5c5c84661802e 0x1a6e00b8ba28d03 0x3122305c0170c15)))) (q (q (q (w 0x5c21446a1802e 0x1a9600b88f48853 0x97230dc0170c35 0x5c534425d802e) (w 0xae00b802a8d53 0x2ef2221c0170885 0x5c10b46ab802e 0xe2e00b838a842f)) (q (w 0x7ea358c0171651 0x5c0ad41fb802e 0x1f600b807c82b7 0x8a222ac01708a9) (w 0x5c6544229802e 0x19a600b86688d73 0x284200bc0170d11 0x1bc27a46898e22))) (q (q (w 0x201c295406f89de 0x12fc520849e8d83 0x1b7e5e884128dab 0x1aa2370c5bf0825) (w 0x1b0416646eb85c6 0xc9c25a82fc8d83 0x1c1a0a0c141097e 0x13e444042fd9282)) (q (w 0x158c3ac44b58a9a 0x37606e816c8ddb 0x157e57982410abd 0x156a073c0e702d9) (w 0x15dc2a686c50356 0x6ae2b186ed03c6 0xd9c2a686b70fa9 0xff4121888b0a42))))) (q (q (q (q (w 0x276c20689830412 0x16442fe836307a2 0x156e2b181ab043e 0x56c3728ce10785) (w 0x225c39b8755097e 0x1d745f480dd0bfa 0x156c1d8855f0d9a 0xc1c44584ff0a42)) (q (w 0x8241218009061e 0x260c1fe89370416 0x164420683d107be 0x87c2b185fd121e) (w 0x158c10f858f0356 0x56e2918bc281bb 0x6ae20f83930845 0x43c104c699093d))) (q (q (w 0x8261048a5e8417 0x332a10fc2530fd5 0x19ba1c9c985025e 0x221a4c34908ce) (w 0x58466343b1803a 0x2944b9416181c6 0xbe0178a8f00ca 0x19421a81610259)) (q (w 0x280429e806a814b 0xdfc104406b8bce 0x61c5d7884a825b 0x131c20887f082c3) (w 0x5860c38161151e 0x1112211caf500dd 0x108a29ec671104e 0x13540c385f114de)))) (q (q (q (w 0x156e4e086c68847 0x17d22afcd450ead 0x7d448145638352 0x328c1634197832e) (w 0x16743a942c98592 0x194c02d458f8eae 0x10f6224843c8b3b 0x13fa224c0f70411)) (q (w 0x13fc01042018402 0xb941a540218a76 0x17c6570849e8a77 0x28020f7c1ef0f11) (w 0x2332197c9a7065e 0x12fc52b4671867e 0x22fc41385468d8f 0x1bb62bc84b48dcb))) (q (q (w 0xf0a37bc21303e5 0x4243ee46fb88fa 0x48e1bf81228dff 0x11a423784d71371) (w 0x135c276470584ea 0x92612482b28e0f 0xad412480191505 0x1974383841902f2)) (q (w 0x1d44382844d0896 0x11a422081050032 0x1dca124c0c904ea 0x1dca220c77d164a) (w 0x59a19fc671067e 0x74444416782fe 0x11bc26b80c90012 0xc43ae467184ea))))))) (q (q (q (q (q (q (w 0x1c163ab875b18ba 0xec2383c8e309d9 0x15ac2ff43b18192 0x135c20084d704a2) (w 0x2bdc26b85fe8e13 0x2514382470d95a6 0x1134384874b0e1a 0x100c20c8151082e)) (q (w 0xec41ff8401079a 0x11bc26b8a7b0ce2 0x112c0a843b184ea 0xffe0c6864d09e6) (w 0x11be20b84190459 0x1d6c3a881471649 0x1bc0b8846e8ce3 0x1c1c20c81510896))) (q (q (w 0xec4001810b07fe 0x135c23480c90492 0x1be064815d04ea 0x1d42064c7e10519) (w 0x135c0b042498bf2 0x11b424887d082c3 0x1a443a7427589ae 0x14ac40387570e9a)) (q (w 0xc0b081128763 0x271402143ff8032 0x2b405583d50502 0x52c02380611926) (w 0x75428e83b08087 0x2edc409882b0e96 0x640a5804306b6 0x10e3dc849d02fe)))) (q (q (q (w 0x14c27181e30a31 0x2e243a5808d161a 0x6740b3849b147a 0x5fc0b2833b067a) (w 0x2d2023c7b900c2 0xcf40ce80470502 0x10c0b286d70676 0x48409287b900c2)) (q (w 0x5fc08980ef11f6 0xffc00c80030216 0x11e0ed835a8087 0x5fc02340ab826a) (w 0x32f400c80030216 0x4d400c80030216 0x64001810b02fe 0xde41d840478086))) (q (q (w 0x4860bf88f6816b 0x5aa092c0191681 0xd92030c0611ada 0x78c0928061016a) (w 0x6427186570476 0x134c586817f01de 0x624137874b011a 0xd4c1298121033a)) (q (w 0x10c1ff817f0226 0x42c02380e301c2 0x13ba030c0190006 0x10c089817f09a6) (w 0x58c00c80030216 0x2aa023c04700c2 0x244c0bf8aad02be 0xc0858043008e))))) (q (q (q (q (w 0xc0858d9d0032 0x161428d40438032 0x9dc3a5404790d6 0x2364fa809080c3) (w 0x11e435858b008d 0xb04391837f188d 0x16a048c49f0d32 0xad41a140ab894e)) (q (w 0x2443aa40b58ea2 0x38600d81768123 0x66c071cc2f03bd 0x259403786968243) (w 0xfe40e78a0a80df 0x1adc2a641258646 0x58e1088a7e82bf 0x235a0b2c49500dd))) (q (q (w 0x123440a41678816 0x186c4f9820882d7 0x6262f584fe82ff 0x1d720e7c26b16ad) (w 0xb40bc41d585d6 0x10ec06d426b8d66 0x150c5018a1481b7 0x9de0bc875084df)) (q (w 0x1472140c2b50d41 0x6ee29f81bb143a 0x18320bac1750cc1 0xf0a03bc07900ee) (w 0x1e62948509071a 0x12dc01b83c50cf5 0x11fc1d685d90962 0x2b2a19dc4330906)))) (q (q (q (w 0xcf62fe8b391166 0xd4e2f381d903bd 0x34821adc8870dd1 0x8d21bcc06f093a) (w 0x321c04542358672 0x1afc298438d9906 0xbe01780a4875b 0x2a3a052cc530cc1)) (q (w 0x13ca1d8c56f094e 0x6041d883b98772 0xf1626a8aa88763 0x85a016c4d30059) (w 0x134c48442178c1a 0x10e003804287ab 0x8d21ffccfb1991 0x134c21642358336))) (q (q (w 0x10b652a806e8817 0x32221dc40310a1 0x15045f840c98032 0x151406086b28897) (w 0x88c02940c182e2 0x173c39b405383ee 0x1d411d44698ea2 0x6fc2ef423b84b2)) (q (w 0x57e0af8bc288db 0x136c24f85b30c39 0x11be17580f70d56 0x18c0c289ad01d5) (w 0x3ae26285aa80c7 0x1d6c3aa875d0eae 0x61401780ac891b 0xb5c0cf85c6805f)))))) (q (q (q (q (q (w 0x124626a84d30202 0x134c24882b30919 0x643a8854d0d6e 0x135410a8ac4891b) (w 0xaca10ac4d30eaa 0x19bc3a5824d193e 0x1d6c1918467042a 0x70c288874f0eba)) (q (w 0x24543364215891a 0x123626282b30c5a 0x1d74233866f193e 0x8542698755025e) (w 0x1d72248c74f0a22 0x1236233866f091a 0x1bcc435857702f9 0xbc586417d88ce))) (q (q (w 0x1c2c3a584cb047a 0xb5c3ef828f033e 0x4040be825312d2 0x205c333848d1256) (w 0x1d74191854d0a8e 0x135409780190ea2 0x85462584d30eaa 0xbcc309402f8922)) (q (w 0x2a2c2f786550656 0x1d3a0bec4670cde 0x856314802f805e 0x67403182770065) (w 0x1d5c286852117e2 0x34c409780050136 0x19bc01784d30eaa 0x6e42a686b708ce)))) (q (q (q (w 0x85426a8019033e 0x2f2c56386028067 0xc19f8c8909fa 0x6457f874f0d46) (w 0x18e26a84d30eaa 0x18c3a7870b0065 0x1f744f882d70e96 0x1fa408f82088067)) (q (w 0x1d6c12d8723043a 0x1d2c233866f0e9e 0x85426987550032 0x9428e853701de) (w 0x18e01780330046 0x10fc4b4847d0999 0x13dc0318b2d1782 0x1d54001851f0a3a))) (q (q (w 0x3bc0178c4b09a6 0x8e0198023004a 0x8c24f869906b1 0x1d5426a803301de) (w 0x8e00c875109a6 0xb4a012c8970d61 0x77c012402f8386 0x70c011802f051e)) (q (w 0x1d52012c4d30eaa 0x127c34c802f86b2 0x135401284d301de 0x8c61782d70067) (w 0xb6414785b880c7 0x134c29586d90066 0x6140564033804a 0x8f418b8b0d029a))))) (q (q (q (q (w 0x94c6ba82210446 0x4bc2fe80050006 0x138c32b822f0046 0x89c64040ad89aa) (w 0x2c3408fc0af07a6 0xc11c823d03c6 0x8c09785fd000a 0x6e626a84e30cae)) (q (w 0x2cc02b822b0435 0x4bc5868751015e 0xc08f405789aa 0x8c09785fd000a) (w 0x14840af8758800b 0x78c00287610b5e 0x2b40dc8057047e 0xcc0cf870b003e))) (q (q (w 0x8bc09780190eae 0x18c01284e30cae 0x13540018063077e 0x1601284fd0046) (w 0x24c414784090ae5 0x231c0e7806d05b2 0x7d455c875b04a2 0x143a581bd0496)) (q (w 0x14ac36c849f0d1a 0x7e01284d30046 0x3bc16c828f0c55 0x1e5a019c1bd0276) (w 0x2ae43ad80330cea 0x1a643ab80050e96 0x1b642a686c5093e 0xce01284d30a56)))) (q (q (q (w 0x303c16c80ef005d 0x127c34c824f04e6 0x7c0198c4b037a 0x9401184d309aa) (w 0x1d2c5a780050e96 0x13540118025000a 0x743ee40058006 0x14443f4874e803b)) (q (w 0x743ec824f04a6 0xacc10e401f837a 0x1444233866f0032 0x5c413b86b3036a) (w 0x94c0028019003e 0x1f643ee8101049e 0x195200ec1bd003a 0x424543401f8566))) (q (q (w 0xbe401e82fa8047 0xce3d9852a804b 0x1c8a02bc1050565 0x14142db40638ffa) (w 0x20e43fc853a815b 0x2ce09b8b18815f 0xbc2080c1e3184d 0xfba084c2531526)) (q (w 0x136434685211aca 0x20541d2411f893e 0x12542278a3d0506 0x1ffc4f282250926) (w 0xa4209dc4d3082e 0xbec30181e503d2 0x1cda0dcc4e30c46 0x9940b941c386be)))))))) (q (q (q (q (q (q (w 0x24020e7c17108d6 0x134c24988d700b6 0x13bc312805a83d3 0x5c40f4c4d303d2) (w 0x131c4f387f0842b 0x5cc0b884d3151e 0x35543ab421b842a 0xc342d5823d06ce)) (q (w 0x1c3c3ad8c5d0ea6 0x138c290868d0cae 0xbac586862d093e 0x279423e84950eba) (w 0x5cc0b0821b09de 0x1c8c0e7874b042a 0x643a6817109a6 0x40c0218008839f))) (q (q (w 0xe8c07f872f08ee 0x5845bd8a8f072e 0x134c24b84ef09e6 0x13bc5a6805a8087) (w 0x73c02184d3092e 0x3fe0b881e902e2 0x134c3d689791151 0x1fec13a806e8207)) (q (w 0xd1417081b8839f 0x856453874a8373 0x19603285030509 0x2a3a10dc1fb0eb5) (w 0x134c46b84ef13ce 0x8ae6448604844f 0x1d4211cc4d308f5 0x20c3a5423f81fe)))) (q (q (q (w 0x1b42fd874a8497 0x94613c874a849f 0x151203ec07d0825 0x9ac24b84ef0b3a) (w 0x5c426980ff047e 0x125c27988f1044e 0x3fc0b884d304d6 0xe0420740ff847e)) (q (w 0xbe2001c0030102 0x184c0d681e50586 0xb6c1a281a100ee 0x20632b834705c2) (w 0x36006800f0b45 0x1d8a0f2c2990d61 0x208c6474045808a 0x89e26985fd057a))) (q (q (w 0x179211fcb870e95 0x48609082a1044e 0x1d520fac1f50e95 0x134c3e7422789a6) (w 0xc8c1f0875a84d7 0x1d441ac874f0a6e 0x34bc16a80ef0242 0x6640cd85e70bca)) (q (w 0x6413584d508fa 0x119c337849f0d32 0x19f40844121844e 0x19a408e84bd06b2) (w 0x1d3c3f483f905da 0x9ac26a847d0ea2 0x19bc24f86990032 0x120424284670de6))))) (q (q (q (q (w 0x3414189411d844e 0x2f2c36381fd0e6e 0x6740228b19026e 0x17f4090811d06a6) (w 0x1413584d508fa 0x1c8c113849f0d46 0x10cc14c817e823b 0xdfc135874f0e9a)) (q (w 0x486269811d0eaa 0x7f62fe8a310bc9 0x5fc1b6829b132d 0x1d4c21989a90be2) (w 0x127c35184d50e9a 0x1d2a139c4d30eaa 0x31d40ce42758db6 0x10cc0bf828f1632))) (q (q (w 0x9cc09b81fd06b2 0x135423e84810242 0x127c34c837f04d6 0x1c8c269811d0eaa) (w 0xd64502805a823b 0x5c427a84d50232 0x127c34c847d025e 0x9ac269811d0eaa)) (q (w 0x1a6452f81198e46 0x6c208ec755093e 0xacc3d64121863e 0x1d743a680190ea2) (w 0x46411384490232 0x11e426d417f8e46 0x14dc100832e8363 0x21543a741fd89a6)))) (q (q (q (w 0x14dc3a58c630eb6 0x3bc1bf8bf1159a 0x1d540bf81190412 0x26a2100c19b09a6) (w 0xda408482290286 0x282c079837f01ea 0x10cc104810f05da 0x119c34c86a30cde)) (q (w 0x140408c874f093e 0x4263a984d30eaa 0x1140ce80b31351 0xda400281bb0452) (w 0x117c079837f01ea 0x10cc10486990d46 0x14040bf8119093e 0x1163a984d30eaa))) (q (q (w 0x1d4426a82010212 0x4262c787548167 0x135426981190166 0x194022874e8167) (w 0x13d44ba88db028a 0x4dc25c84bd0976 0xda411489a90962 0x1a7c34a8753021e)) (q (w 0x3cc07a812f09aa 0x1acc13b85470a56 0x5fc08c84330412 0x1404269875502e2) (w 0x135408440458166 0x11602284d30232 0x64269837f0239 0xfa434e4045808a)))))) (q (q (q (q (q (w 0x116022872280cb 0x10fa059c4630409 0x65a079c5e708e2 0x16f40c140f584da) (w 0x13dc02285d70233 0x135400281bf164e 0x476113843309a6 0x1d443878acf0e9d)) (q (w 0x1cdc4eb8c848287 0x17bc3d4868f0636 0x50c3a8870f04b2 0x119c33784e3008a) (w 0x135408e874b161a 0x516546817c8287 0x10cc2eb84fb0c76 0x5f63a888970eba))) (q (q (w 0x7840ce82ad0366 0x4bc0228143145a 0x4743a585010aa2 0x21cc1ae4143844e) (w 0x2154234831b0e9e 0x50c3a8875b1136 0x4743a584670cde 0x174a08ec005008a)) (q (w 0xb540798143851e 0x14ac35a85471132 0xb52079c4d30eaa 0x161c0ce826f0286) (w 0x11f4079808d125e 0x26c1ac810901de 0x13542fe87570eaa 0x226424f869909fa)))) (q (q (q (w 0x236269811d0a8e 0x12840fc82030165 0x22626a80450112 0x1d3c16a89d70ec5) (w 0x215407784690636 0x1d541ac875b1136 0x234044874b0ea2 0x119c24f866f0d32)) (q (w 0x1354269811d09fa 0xf0439b4089800a 0x16341e184bf08fa 0x16c44b875d0866) (w 0x1b8c55c87550eb2 0xcbc4a9852108ce 0x4bc02284d3058a 0x23604484ff09aa))) (q (q (w 0x16d42de8caf0ecd 0x1e2c3c7843309f2 0x2ce26a804509a6 0x21843ac84330139) (w 0x2264059809d8eaa 0x134c04687570a8e 0x4043a7408d8112 0x2154635813708d2)) (q (w 0x1d443aa8bcb0eb6 0x138c33786a30cae 0x6fc3a58467093e 0x17f45938c67033e) (w 0x13fc00284d509a6 0x1d5a046c08d0112 0x22455c808d013a 0x19bc092408989a6))))) (q (w 0x2362a3866708ce 0x1d3c0fe83e50c15 0x8402a819d011a 0x19bc26a85fd045e) (w 0x1d342a884d308ce 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(1,70730683843130786994831495),(2,14966775943),(6,58830784421895),(10,7261360160768925175141195976376392),(11,66524480495671),(12,1581239),(13,102816082436129),(14,129204898619527),(15,1116976274834063392),(16,596758131850855816803411042336),(17,968387731620216967),(18,1414163272303001611),(20,12953329688),(21,7896026202250874249295),(22,14429692049),(23,1540357530760888342),(24,544997684231667760),(25,377),(31,4169446089253156413457),(32,71333560143779537324466315),(33,7932969234394657267856),(34,1826968),(35,9150670554527729844392),(36,614088989837314325567086264472),(37,1085494518286573775),(38,67103279127421206809239691),(40,8634076139426088837262),(41,61057284826165919385501835),(43,9150553435095270170681),(44,136905372786903),(45,1810632),(46,8671005648673207345294),(47,8191291231262745960587),(48,132504104607790),(49,136904768675864),(50,109411956121223640170160143),(51,34155954825249060334985233),(53,75264303213614992870416571),(55,127008090284239),(57,136349643104321),(59,1751943688910684175),(60,113652235457531251960594505),(61,79724190720046),(62,7708246677015707570782534862602296),(63,1080969473349353504),(64,71950834144088291674063033848939421714),(68,122608432898080),(69,113259563843727),(70,3911002510041488408608),(71,117659959230615),(72,117657945710647),(76,100616656707630),(77,126457662332999),(78,128657222590543),(81,8634112159971266789426),(82,19647221536770239666298902),(85,14832836761),(86,13651113089833116254247),(87,36572404390320531703070746),(88,1121528813870358728),(90,11806997176647462387744),(96,932350687727288353),(100,72542412189929220768891024),(101,911198831170329078187952701488),(103,116010692018355),(105,145657968840491532117740717651911742996490),(106,1121518366428995729),(107,136355146244156),(109,64987621918987124745617555),(110,16846266539),(111,1085489570752503961),(112,842269348055228449),(113,1121499123834781831),(115,66498779238556251163148428),(116,891425033308082321392344514600),(117,74959009171303100767199288),(118,9187559539076595646664),(122,8892366574258851537069),(127,1761313),(129,93699684065907902308089911),(131,8191327264458348617875),(132,126458200178776),(134,614091105900306089425726202024),(135,188022394642502),(136,136903627759817),(139,136905372819687),(140,1253493),(141,132504104542361),(143,69821590910728050070388750),(144,411078048215947592297046454630857218318378),(145,12618694462035922960536),(147,73752481730196617297141913),(148,4462667441652123926058495919726737),(150,963870386016682071),(151,1827025),(152,14027415695),(153,9150666053128802877545),(157,1085485721589391520),(160,14021083914120836112413),(162,14315218372491141832736),(163,136352328237113),(167,1040455770481967273),(168,14228791503),(169,842268247806033966),(171,1711434381069099035),(172,8120975447),(173,13208413754460539248678),(174,16711835794),(175,58830852251686),(176,118211393101981),(177,32038784983802034270830602),(178,136904701567183),(179,8670969633072207225030),(181,8671010165468853567695),(183,7785553997),(185,85772108693537),(186,11806208973589243469849),(187,85771571175457),(188,83572547919905),(190,614076291836059277171014098976),(196,16846184635),(202,222104838832168),(208,1072075721242671580855396352014),(209,1062978719843836079),(210,13208413748962376736809),(213,7464223873909382567510261274902572),(214,960732746783178471124440047654),(216,74960485185570012056141846),(217,136905372786841),(218,1121518363744641169),(220,160950038866115299740345384966),(225,85770027622455),(226,8523413684433464967302),(228,1020135437826175645975857856537),(230,1612345298024603689),(231,1040449725315358862),(233,75264524660122166715080909),(234,136343267500057),(238,1121523315305406631),(239,136901748514982),(242,63777513365559),(244,118210453307537),(246,32340684347767820887670790),(247,9150666053126252396604),(248,777516413555760094553181634604),(250,102815948431406),(253,1693489814769115192),(259,127005874331694),(261,5906292806),(263,12953493664),(266,8633913987295756763182),(267,7708107958820469602575515224457222),(268,106114483224721),(269,1693489815441162296),(270,1441257446357532720),(271,11142630616482445647886),(274,1085489569947058336),(277,85765933981751),(278,9150666030035837780000),(282,1058448728984494237),(284,118211594469526),(285,11142189240628413808657),(287,1126006022265479214),(292,1116998272918454304),(293,113809185431598),(294,11806425149670160793647),(295,783704957156515888),(296,132503030603822),(302,8634112172063478898702),(306,106114617442461),(307,131951059542065),(308,11806461178467112640544),(314,1121523314097201198),(315,105563317993505),(317,36574175403863393710907425),(318,63145794518835847095676069033602940976),(319,132503232192657),(320,13577884607723579703375),(325,1080963428250927248),(330,1085489566725644433),(331,11437373171306787553299),(337,8892330563605787934896),(341,75264524637600870110445768),(343,1378133375638200343),(345,136349642924089),(346,131954281414705),(354,132506856513737),(356,767611684168065468537604784168),(366,132505044123808),(371,8892267498365449994400),(372,11437526291494759424041),(376,127005875372078),(382,414376249654657053),(383,129205167022126),(385,9187410899393808179233),(390,12322933991431280402446),(407,9187564043226314358990),(413,7018540703383010556353637383290886),(414,71032730835096759883448495),(417,1441187618913386528),(420,35738154893360),(421,1441187618913452064),(422,9150553435097082110009),(423,1441187618644951072),(424,869290946961080477),(428,1540357530223042582),(429,579425762042963469947297185930),(442,75264524655623515695136942),(444,8855477611153751400601),(445,8560329705973458714759),(447,117659959230487),(449,1040455773166362759),(450,927847638257491983),(451,114363102445710),(453,481941791152136206),(454,8670897558982810214547),(456,63145794026134200302842725932959539257),(457,120959970517137),(460,995409880751014030),(462,132504104591520),(463,16711819465),(467,8154379702874804502676),(468,16712007860),(470,15053047625036465766440),(472,122059683504281),(476,999917878424895645),(477,508963937799495697),(481,1693419988130267224),(482,120960171901073),(484,136903627767968),(486,999912930488664206),(490,136903627784342),(491,136905372786864),(492,108208011521560239305146455),(493,8486434621845811880075),(494,106115422855328),(496,96722588789153246367678496),(501,1504246261309063238),(502,1504246261309063182),(503,1504246261309030414),(504,1504245711217672206),(505,69521425955105635693109454),(506,619041354937035047491360899232),(507,8892371099300633370793),(508,1441187618846343200),(511,1121528813265879197),(514,1837530776011939919),(515,8892384613397110849696),(517,74962293209726507498004688),(521,1693419988130267192),(522,116562259992721),(527,1657386792527724592),(529,9187410899945309577360),(530,1085494517279613073),(532,131957099659312),(534,1040449725315334290),(538,14564294809),(539,1085496717980688557),(541,114906549280816),(542,14564376787),(544,72542633564303475236790304),(545,13577312604387052888081),(546,208914994790460),(549,9187523502031762809013),(552,208914994659388),(554,13577312604387119996975),(555,1657386792259289136),(560,1540279456911474710),(562,1116978477548396571),(563,413),(564,11806780984072058822688),(566,9187564043223428407471),(567,544983939262373913),(572,1116998272919207993),(580,132504104697902),(582,74962293083582828051439675),(591,428),(592,1080993118353318063),(597,8191331763658922664078),(600,190221686292554),(601,9187478468783865331857),(602,59380809392170),(603,190221015138330),(610,136349643120727),(615,136903090692231),(616,3948067150369521066031),(621,30790016974870),(622,1085489569477435545),(623,66528238829624),(624,1053968768856514614),(625,432),(627,66528037658684),(628,3539127),(629,856730073904704690106275692626),(661,420),(665,963884132261617799),(669,11806461178467179749408),(670,176479401771068),(674,105563586428961),(675,416),(676,8634008573885799587975),(678,424),(679,9150666051479267508390),(681,1878064823469310034),(684,1612416773058781282),(685,1085497268072366281),(687,1630429516126609450),(689,463901001410535466),(691,128656685629522),(692,463901001343385614),(694,1035913683047817277),(696,126458401448087),(701,999920627204333703),(705,33853944816841031007174696),(708,9187564045424129376432),(713,1666460520423284786),(715,131948576833616),(716,1711558094985060381),(717,59378594439197),(719,58829241442318),(721,58830784872486),(722,1396218142824783910),(732,1666460520424325170),(737,1085489569880162446),(739,108208011521560239842902054),(745,203426294849586),(746,69823804979453883109982376),(747,7785431122),(748,43435675926542),(749,16108044397),(750,596758433233301074223644999712),(752,9187577554024525258919),(759,35738154827808),(761,58830784905258),(762,26391433527334),(763,1080899648656629792),(765,463901001410535438),(768,69823657405504043890573454),(771,8121057372),(772,596758433233301089616807788576),(773,96722736381154319414001696),(774,213856219643910),(775,69521425946094037854437510),(776,216055242899462),(778,222652312666118),(779,117657945956491),(780,224853617901608),(781,7785300018),(783,13355951674952782405679),(784,75263786691263530299261072),(785,3547451),(787,216057524879400),(790,66527433523256),(793,3318049),(794,3350817),(795,72846525437937515333279914),(796,1711427238203187229),(797,3187043),(798,179773641162792),(799,1693419986183716889),(800,102266863665299),(803,164380478373928),(804,292764765259038737),(806,120960172171417),(807,96723215973969593341706272),(808,6174728218),(809,122059280818321),(810,35737886392352),(811,3547439),(812,3186995),(813,3383607),(814,132505916866767),(815,32439284351002),(816,11806208973589243494429),(817,3547447),(818,3383611),(819,3416379),(821,13208332681418425950255),(822,1441187618846343216),(824,9150666030035836985376),(825,3088705),(826,1630365194696581199),(827,3547457),(828,218258695880776),(831,549710062648836114465542234251),(832,58830449360938),(833,224306009833544),(834,968387733030002838),(835,124829782166441717450604631),(836,91280983714334314741415950),(837,3481935),(838,3514703),(839,15975704609030874193934),(841,9187564045425672847533),(844,3514711),(845,59380809195562),(846,1630365194696540234),(847,3416411),(848,13577884581332616077360),(849,3514715),(850,1657456619972001840),(851,1824024375511933004),(852,35738154893344),(853,544999332492271641),(856,7785340978),(857,105563586494497),(858,3449191),(859,3481959),(860,940945655496914586780666634288),(864,30239925518358),(865,3416427),(866,3481963),(867,190221350314010),(868,33853944816845430664527916),(870,1085496168560328873),(871,8523395679932774555783),(872,105565331071033),(873,103915594293390),(874,58829173923866),(876,3449203),(878,544971292731113504),(879,931003755957106702728525938744),(880,206716307046456),(882,62129588371516),(883,1630435022207729743),(885,292766964819165209),(886,62129588461610),(887,74962293200719307437859016),(888,74962293200719307437867208),(890,8120926268),(891,10994750418568285085706),(893,1693472765024043112),(895,118209782341767),(896,111834272426525270594928690),(897,63779258589244),(912,132504104468526),(914,69521425955103986492752072),(918,74962293200719306162569384),(922,1116976274834137143),(928,74962256293718160435380270),(930,128653330301021),(943,8634076139426289926282),(945,842273747645841542),(968,13208949749344904732793),(973,74962256293718160636829871),(974,4787230567801684267853193982386351),(975,111834788980406327463247922),(979,7932924208295196278922),(980,35737349390365),(982,8120893496),(984,66525956890653),(985,3449209),(986,8486497688185728516296),(989,13872496542763753201752),(995,544999334170386520),(1000,8191331766408306016398),(1003,72846414743953479778762928),(1005,11142297321521979711530),(1007,100617059246215),(1008,102266863739049),(1009,11806425149669892284448),(1012,35738087718944),(1014,999912930018467982),(1015,11437526296992653131814),(1018,132506722082992),(1019,35738087735338),(1021,1040449725315334286),(1023,132505648357536),(1027,3449143),(1028,2398342472750273396758),(1029,544971292261220381),(1033,1117024664621359281),(1035,3481903),(1037,4464508418343007879200),(1038,63779258589276),(1043,3416445),(1046,2048215),(1048,842269349062525062),(1053,2048207),(1056,508965587066945553),(1057,136902150979737),(1060,1058452027854921882),(1066,508942495980576800),(1067,1040432130981970062),(1069,1053928081825734717),(1071,13208413754460270542886),(1072,15704318051),(1074,932347939015483531),(1075,158882920235048),(1079,72544220182542367950495883),(1083,3481969),(1092,8634076139426088599690),(1093,1085496168627437740),(1095,4280058992004488953888),(1096,4464621008333423632416),(1097,16174973137),(1098,1918659564040838266886),(1099,2031733),(1100,3416435),(1101,508942496047685664),(1103,83571004416057),(1104,9150639008432972570679),(1106,203417771982898),(1110,93469629595694),(1113,1126029114626760843),(1116,96218677321870),(1117,13577312603837364183087),(1121,4464621023177971605563),(1122,69521425950599287017750662),(1125,131954280636463),(1129,134704738697416),(1130,128656552321179),(1133,16711885004),(1134,96768432914478),(1140,1914056233065988110),(1141,132505044336838),(1144,122060287877280),(1148,122059280875676),(1151,100617461899411),(1153,8486322025807343861928),(1157,1441187618644819997),(1160,1121528813870252208),(1162,132505110650929),(1163,1020135437826175646525613670425),(1164,1085496168627806416),(1165,8670987647470515396778),(1167,1040449725517127830),(1169,999913480378343563),(1170,1085494518957400233),(1172,16712007884),(1174,106115422724249),(1177,8597218666330316988586),(1182,12953551001),(1185,69521425946094587946287304),(1186,16712106199),(1187,136903963369680),(1190,13208413754460270772294),(1191,14161469587),(1193,8560329705974331457736),(1194,1040455772629491847),(1196,71032878404550149388493005),(1199,9187514494833246453960),(1200,122060086575264),(1201,188022327394326),(1206,8634076139976448901318),(1207,8892384607900492439694),(1208,224854490456104),(1213,1085489570752209041),(1215,579425459811504062688765771947),(1217,999913480378474635),(1222,932341341542989970),(1223,69521425950597084236365958),(1225,12953550897),(1226,792729753094414482),(1232,1058448728716075162),(1236,190221350682650),(1240,614091105900292574227858055366),(1243,1711434386438447196),(1244,999917878962192582),(1246,15772401851),(1249,1085495067505336465),(1251,132504104468625),(1252,198465338834984),(1253,1085468127255675049),(1254,12953329680),(1255,1117021358502240355),(1256,9224214310052061986962),(1259,1058449279075721355),(1260,118207768879242),(1262,11806461204855794393129),(1264,132503030800430),(1266,132505916858528),(1267,122060220801225),(1269,203426094538802),(1271,8560329705972183711912),(1275,136903762043084),(1276,1121523315976560841),(1277,8560329705974532849870),(1278,121509860958346),(1280,136905372664009),(1282,136904701575369),(1285,1441187618846277664),(1287,17531343052985563827470346),(1289,8892389088408227872910),(1292,9187559539076260069576),(1296,16711065705),(1297,1044962122311327951),(1298,69521425959608685430431946),(1299,96768433111086),(1300,96768432128039),(1301,9187564044322335940742),(1305,203416228257845),(1306,118761685901513),(1311,936862535234707471),(1313,1085496168627699915),(1314,1121528813870309583),(1324,1040449725315375251),(1325,9150666051479267909830),(1326,100067437764751),(1331,1558374127755821082),(1334,1121528813870399686),(1337,1121517817747218592),(1344,824254950418817166),(1348,4464621032526035189812),(1349,1441218405574549536),(1350,1747432393037717551),(1351,14832697501),(1352,999917878492332189),(1354,1126002723327918234),(1356,8120664093),(1359,8191286724913870004363),(1360,8486322025257252274310),(1363,9150404801458388541468),(1368,1040428282691272873),(1369,106115557187752),(1372,1826894),(1374,10469515325),(1375,1666395640378646583),(1376,134702389682322),(1377,8191327264457341853834),(1380,6125438744705404038538038238920710),(1381,9224214310052397531275),(1383,11806208973588639514641),(1384,1396148323836420134),(1385,1040455773166624934),(1387,1058442131310518414),(1389,1666395640982986834),(1390,1666395639640449079),(1394,132504104689837),(1395,777520038636113978410867761199),(1396,8855495625550381531290),(1398,127008760782983),(1399,4726370957172189611122971573862534),(1401,1121528813870399654),(1405,128657693171850),(1406,1049465171377447046),(1409,136904030486741),(1411,1121528814205788361),(1413,79170139185167),(1414,113259361722383),(1415,12322888959833724805134),(1418,164378196393990),(1419,17531121683048928624328710),(1421,56826413423925238221193362),(1422,9224218816400871252138),(1426,508942495779250208),(1427,8523413693231168536710),(1429,127008760193063),(1432,136905372541104),(1433,1130531065322496166),(1435,127005875159086),(1436,8670987641421523443850),(1440,56826413423925238221193367),(1442,106115422920864),(1443,8191196638075767971982),(1444,58337570675922776699854991),(1446,14832705692),(1448,72846340763301508094984358),(1455,72844680538322124993282214),(1456,132503232192687),(1457,1121530463741853863),(1462,1085489570752692436),(1463,1666456662535790647),(1466,1130538211141222556),(1469,132506050601113),(1472,113813010899089),(1473,5091464235976343886985853390094470),(1476,106114617516192),(1477,4280058992004220321821),(1478,1080981022584717456),(1479,1053968769527742514),(1481,1040445325121503367),(1482,70428415494743934782554318),(1483,96768768655499),(1487,132504104632497),(1488,132505177284623),(1490,4279937392065502248989),(1491,1121528814071316649),(1493,1121515068162900149),(1494,106115422748817),(1500,106114214731921),(1503,74961592134360418762358936),(1509,1558374127755780122),(1514,8523413690482456576143),(1515,74962293209700666021634215),(1518,16846184619),(1519,869283246352506959),(1520,8191349778607792300230),(1523,15705292986),(1525,136904768463029),(1527,113811198722191),(1529,106114147680413),(1530,66526627979293),(1534,1666398389762056242),(1538,85772310077578),(1541,118209782366361),(1542,15772344507),(1543,842273747646120104),(1544,106115422871725),(1546,9187514494833112236232),(1548,18438258805648117498970122),(1549,106115489980585),(1551,16711999689),(1560,15704121419),(1561,3408064),(1564,10403111055),(1568,1278045),(1570,102814874558598),(1579,846779546565165203),(1580,118209782145048),(1582,131951059410991),(1584,127005875388591),(1588,132503030833198),(1589,11142342363015744405542),(1591,1040437628540108969),(1593,3506289),(1594,16711999657),(1595,7626485627525553365355790273511464),(1598,1085494515534741673),(1604,10469466139),(1613,747805852612901954708832616486),(1618,74962256293718159898493070),(1619,1842038771873669164),(1623,16712106137),(1628,13577312602188029632529),(1629,1396207697397170198),(1631,999917878760439953),(1636,1121528813266370720),(1637,122060555886737),(1643,1121518366966251680),(1644,1121517817142968477),(1645,1121518366965891229),(1647,120960172171409),(1648,122060556337241),(1649,132506722099376),(1651,1121528264047091879),(1659,7261399777570449922909246547361830),(1664,226507516248124),(1666,103916399558813),(1668,96768164479022),(1669,927827290380312637),(1672,932341341542989959),(1677,1121528812259319953),(1680,9150666051479267893455),(1691,111225640025564664534827056),(1692,1085497266461343889),(1693,936862535504150543),(1694,98967926169768),(1697,13208350699117684908079),(1699,1040455771689918624),(1700,15975961310911032246286),(1709,106114684493969),(1714,127558852329543),(1732,1085496168560468137),(1737,1126029113016270957),(1741,11585046203638290464813),(1743,1040455771018895529),(1744,1914121654074990606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f202ac1b3028d 0xd3c19482531222 0x843a580550696 0x4bc02285510ea2) (w 0x2243aa84670cde 0x104a010c50109a6 0x1d742908055112e 0x13fc162832f12a6)) (q (w 0x1b8c26a80450042 0x86269808908ce 0x12fc196813f042d 0x13d40c087370d8e) (w 0xcec3ae8a0100b6 0x1d4c07c80fb08fa 0x1d3404d83590212 0x4bc02280210ea2))) (q (q (w 0x119c379866f09aa 0x127c35186990d1a 0x8626980890eaa 0x32ba02ac8550119) (w 0x13dc0a385b50b7a 0x1d4402284a10c16 0x2ce26987550866 0x16c4fe84c700d5)) (q (w 0x12a40c089d709ea 0x226c33884690636 0x1543a780b30e96 0x135409780450aa2) (w 0x151c44c84670cde 0x1d6c044874d0ea2 0x204c4fd406b8042 0xe4c27a81290952)))) (q (q (q (w 0x110c39b870f0302 0x12e425f81370eae 0x159c5e5809d0bb6 0x1d6c219806b09fe) (w 0x1a8c0108ab90ea2 0x1d54233849f0d96 0x1354097804509a6 0x1ae0ab86c68043)) (q (w 0x1d2c03a82590479 0x14593819f037e 0xa22002c4d509a6 0x8d419e85af0396) (w 0x1d3c24185210a62 0x51c56e87ad0826 0x5ec04980050e9a 0x18cc35d806b0e6e))) (q (q (w 0x13dc27d86ad0c76 0x6cc3ae889702b2 0x4bc02281150a02 0x1a8c23386f30dc6) (w 0x195c2a38899093e 0x134c010875509c6 0x154426a87530ea2 0x181c3ae40898b2a)) (q (w 0x12e402d85771402 0x42423e84f507ea 0x134c2fe808909fa 0x840b884d5025e) (w 0x1ab4319817a8113 0x1ac27b84fb000a 0x1bcc022811502b2 0x195c24f86a308ce))))) (q (q (q (q (w 0x1d4c269875509c6 0x13d2002c50109aa 0x1142548a0500b6 0x1a9c3d6406b825e) (w 0x5bc27d81470d5a 0x1d7444b8159000a 0x1d540b8850100d6 0x15443a884d30042)) (q (w 0x13aa002c0890eb6 0x42423e84f50972 0x17f4044800509fa 0x1a8c0b884d5025e) (w 0x843aa8433093e 0x14841e1400589a6 0x11f44fd875d112e 0x12e43ab84f500d6))) (q (q (w 0x1427f8567013a 0x119c37187530866 0x134c01081710eaa 0xb9a002c4d5025e) (w 0x1140c6812f0236 0x4640224021800a 0x134c0f2875480d7 0x1ac00280190e9a)) (q (w 0x1c3c03387568113 0x2e245dc8d470e96 0x175c27b83dd033a 0x1d3c5a280210eb6) (w 0x1d4c219806b0112 0x1d5426a818d0e9a 0x11426980050032 0x8615a87e8800b)))) (q (q (q (w 0x12a022c2f502e9 0x25b2025c41702d6 0x1772033c00517c2 0x25b432e83d108fa) (w 0x1420b806711d6 0x282c33983c280cf 0x16b42d482530a42 0x24541e1406b8b7e)) (q (w 0x1be433b87b31416 0x1ac2bb84450dfa 0x17fa035c5bf0646 0xdf40b34089800a) (w 0x42a059c00500de 0x1fec0e7835b000e 0xe00280830006 0x22041c79b0e95))) (q (q (w 0x9da079c1bf0c82 0x140b883b1078a 0x46623e89168203 0x1bfc462894f131d) (w 0x18f41b9411b800a 0x49627c8078823b 0x15dc0af82310969 0x94c6718d390a42)) (q (w 0x4be002897a8253 0x1aa09fc53d0695 0x2dea0a1c00519c2 0x148437d4157800a) (w 0x59e2a4874a82bf 0x25bc00286ef0b85 0xe420b5c005082e 0x9ea0bac48308fe)))))) (q (q (q (q (q (w 0x5f607f87550906 0x1f617785c900f9 0x5fe1708263069d 0x60656b8a810339) (w 0x60e505825307ad 0x6d20cbc4991401 0x6ce0028423030e 0x14037848f0c01)) (q (w 0x73e0c389e48377 0x105c5bd81870091 0x12fc17e41e1800a 0x7e600283b083cb) (w 0x7f60cf85211ac9 0xe74129824f0731 0x105c0c3822509e2 0x5840f04201800a))) (q (q (w 0x786002818707fe 0x40a102c00517cd 0x1d5427d86af194e 0x1ac42db83250856) (w 0x14042df8017114a 0x1b6427186630532 0x1436740178a56 0x1e345fe87928207)) (q (w 0x6ee08881ba8413 0x85e39b83270455 0x13ca113c00508e5 0x142764229800a) (w 0x98e00284ee849f 0x1002135c00509e1 0x141fe426d800a 0x9ce002847484df)))) (q (q (q (w 0x248a13cc0050cfd 0x144a1427b800a 0xa1600288f08507 0x1a1a144c0051371) (w 0x144f34291800a 0xb9e00289588587 0x2a42176c0051449 0x144de42f9800a)) (q (w 0xbf60028ac285f7 0x2e52189c0051189 0x145b64317800a 0xcf60028b46864b) (w 0x25ba19fc00511f1 0x143af4353800a 0xd6e0028aee86b3 0x25821aec0050c1d))) (q (q (w 0x14665435f800a 0xdb60028cda86d3 0x1221b9c005177d 0x143ce4049800a) (w 0xe5e00289b08727 0x21ba1d1c005153d 0x144c743a5800a 0xefe00289828763)) (q (w 0x25fa1e0c0050ca5 0x1444443c5800a 0xf4e002872487a3 0x352083c005020d) (w 0x1465f40d5800a 0x136002804c87af 0xf321eec0050955 0x1426e43cd800a))))) (q (q (q (q (w 0x6d600281b487cb 0x15ea0e9c00503a5 0x141f943f5800a 0x17e002805e87e7) (w 0x33221fec0050965 0x1406f4401800a 0xa8e00282a281bf 0x142086c0050219)) (q (w 0x1414a4051800a 0x8960028224852b 0xffa207c00519ad 0x143e843ff800a) (w 0xee600283b88847 0x104a002c0050fd9 0xa642df8ad1015a 0x10fe243846e815b))) (q (q (w 0x112662e8b0d0bf5 0x1d54391802d0085 0x86c0c38add05d6 0x1d743a781c3112e) (w 0x14ac36c84670dc6 0x218444b8abe8087 0xaa227c74f0eae 0x1c3c02d81e9094e)) (q (w 0x2f7c204826b0452 0x1d4c29185970806 0x1d6c3ab875d0eb2 0x6cc10b402b8032) (w 0x1d2a231c01908bf 0x6d4224826584ca 0x118c3ab85990e6e 0x188c63986a30e9e)))) (q (q (q (w 0x1d6c23386f309c6 0x11ae0c3821688c7 0x10e021874f08c6 0x9ac17382010991) (w 0x4ee20b813b06be 0x10c09d81870385 0x4ee3ae87570e9e 0x2c3c02d89e50ea9)) (q (w 0x94c11284030842 0xe743a58b0d0bf6 0x1a343a98757138e 0xbac05641c3893e) (w 0x1b640e1818d0e46 0x119c29586630dc6 0x1d5c3ae813b09c6 0x113a09dc0430e9e))) (q (q (w 0x4ee09d852b0db2 0x10040e1c33f00b5 0x85c3a7420187fe 0xe76100818706bf) (w 0x74e20b81d3081d 0x10e021839d0275 0x15443ae80170e9d 0x58404840178086)) (q (w 0x5860a0873703f2 0x1cdc0f18c6f17e5 0x187c0a0869b0e96 0x1d3c0b087530bb6) (w 0x1a8c3ac875d0eb6 0x1bcc2718623093e 0x5862a386c308ce 0x1d7404884ff1a41))))))) (q (q (q (q (q (q (w 0x13fc52d82268843 0x12dc04883670856 0x1d4c6188bdf07d6 0x6340c38c890842) (w 0x127c34686a302c2 0x1d3c3ad875d002e 0x80c3a541618086 0x6f60de874a8407)) (q (w 0x1d2a043c0870e95 0x7fc3a541c18382 0x6fe0df874a83ff 0x1d2a113c2470e95) (w 0x2143a54245848a 0x90e121874a810b 0x1d2a0dbc1b70e95 0x9043a5424784e2))) (q (q (w 0x7de0fb874a8483 0x71a138c8650e95 0x9e43a541c7845e 0xfae369874a84f3) (w 0x27ba210c8b90e95 0x2a843a5442b845e 0x118e565874a889f 0x1d2a0e2c22f0389)) (q (w 0x2c743a5446f9562 0xcf619e874a88e3 0x1d2a239cb510e95 0x26543a5447596c2) (w 0x11ee59c874a88ef 0x1d2a240cb490e95 0x2e5c3a544859702 0x123e60d874a890f)))) (q (q (q (w 0x1d2a248cc110e95 0x2f5c3a5449397de 0x126e1178a2a8933 0x1d2a253c8570e95) (w 0x34443a5435b86b6 0xa2e117828a8957 0x1d2a1c9c3930e95 0xe8c3a5435186a2)) (q (w 0x12ce4e5874a8747 0xdd21d2c3a50e95 0xe0c3a54375845e 0x1096212874a8707) (w 0x1d2a25ec7a70e95 0x24cc3a544c99426 0xf1611783c48997 0x1d2a266c9a10e95))) (q (q (w 0x68c3a544d39712 0x1356481874a8347 0x1d2a26bcc7d0e95 0x1343a544d99726) (w 0x1376630874a809b 0x1d2a275cb5f0e95 0x26343a5401b8036 0x53e0a7874a89db)) (q (w 0x1d2a277c22f0ba9 0x1f7c3a543f787ee 0xf6e1ed874a89e3 0x1d2a250c4a10e95) (w 0x18dc3a5405d80ba 0x8be117868889e7 0x1d2a27ac8310e95 0x25543a544fb994a))))) (q (q (q (q (w 0x3d607a874a8a07 0x1d2a070c0e10e95 0x3243a5438d871a 0x306060874a8193) (w 0x1d2a236c46d0e95 0x31bc3a5405380a6 0x7600e874a8a0b 0x1d2a0c0c1810e95)) (q (w 0x46c3a545118fc2 0xe001874a8237 0x1d52079c0f30e95 0x225c56e451981fe) (w 0x25c04a823c8a37 0x1d5422f851a812b 0x1b6400c874f0166 0x18e2021c0430a56))) (q (q (w 0x1cdc23384bf0de6 0x640b085db0366 0x50204bc0430e9e 0x1cdc37986a30c46) (w 0x784233849f09c6 0x10c3a78759012e 0x98c24a81228087 0x85c1b6839f00b6)) (q (w 0x1a643a780191086 0x1d3c2358017093e 0xb1402d80de802f 0x25e09d801702c2) (w 0x50404881cf0e6d 0x1bcc3ac875d00b6 0x188c24f86a308ce 0xb143a7809709c6)))) (q (q (q (w 0x25e09d801702c2 0x6d4387803f04c9 0x1d64618859b0e6e 0x1c0a01fc5db0eb6) (w 0xc9c3ad85971442 0xfc0c38bdf0e6e 0x1d3c3ac87530eb6 0xe7404b80170086)) (q (w 0x12fc3724017812e 0x6400b874c807f 0x1b8c33180ac802f 0x30cc23384e31132) (w 0x1d3c16081470eae 0xe641354043802e 0x10e021875c812f 0x179c2f289eb062d))) (q (q (w 0x2ce00b8750815b 0x17ec3ed803902c5 0x127405641238ef2 0xa5c07d860c8277) (w 0x7cc05c8b148283 0xb2c01c800b0422 0x17ec3ed8ad1058e 0x2e12d824d0352)) (q (w 0x226c0bf82db0245 0x1dcc3be844104b6 0x195c233866f002e 0x125405640b989c6) (w 0x154404680b2815b 0x17dc059408d8e9e 0x2342a880b90247 0x5860c281b48173)))))) (q (q (q (q (q (w 0x98c076c39f01d9 0x4020b1c4950792 0x73e0b8818599b2 0x1d3c00b83230456) (w 0x5c0c280c083c3 0x61604681710086 0x16c2de83a10bd1 0x2e3448d86b104c6)) (q (w 0x78c0f9c1b506da 0x61419187f70456 0x10c27e874f0532 0x23428c81710166) (w 0x20407c802e842f 0x78419183490ea6 0x1d6c3a7875104b6 0x1a642718623002e))) (q (q (w 0x3fc0218217093e 0x16b2040c0b90a32 0x161420683b50726 0x1b243328d9a8173) (w 0x2cc406a870e842f 0xc8c12982590456 0x2043a780b30fd2 0x74a0c2c1850086)) (q (w 0x2040c2817101fe 0x3dc40441858086 0x50416640f785c6 0x1b640564141835a) (w 0x8c40a040ad8a56 0x1fa43fb83f9004a 0x2cc05687550646 0x198c311874f0532)))) (q (q (q (w 0x119c271866f0cae 0x2360c28043011a 0xd7a056c1570e45 0x10c046817107fe) (w 0x1543a840438102 0x5c2a8875b0e9e 0x189c18f802480ab 0x16940d786430c22)) (q (w 0x3ec07c852f0b82 0x18b426f86670cc6 0x5c61984e309b6 0x116c45240258532) (w 0x30cc26d80251132 0x1d4416086d10a32 0x1d6c3a78299002e 0x15402185010eba))) (q (q (w 0x122c1e58216804b 0x4fc447866f088e 0x225c13483231036 0x16542a881570e46) (w 0x7c2040c2990eba 0x191432582c90326 0x19943f780110c2a 0x19bc09e81390cb6)) (q (w 0xc8433080a5015e 0x14042a880810e6e 0xdca040c2990eba 0x5c40bc8427084a) (w 0xa542a2408d81fe 0x2040b8808d02ae 0x1d74368874f0ea2 0x9400b80430582))))) (q (q (q (q (w 0x185401b865e804b 0xba40d08195046e 0x3e418f831d15a2 0x14641a4866301f6) (w 0x96c14c84e309b6 0x1d6c3a78751164a 0xb0400b875d0da2 0x188c573866c806f)) (q (w 0x20619186770cc6 0x1d7201bc0370049 0x1d3c233866f04d2 0x69c166408d8166) (w 0x20427140a581f6 0x6e40ab84648103 0x294040873505ca 0x9405984e30cc6))) (q (q (w 0xa640468519006e 0xd9c0e240258e9e 0x206091874e806f 0x236233866f0305) (w 0x10cc0fc81e50e6d 0x1d5405980f70e46 0xa64021802502ca 0x73c06040a58e9e)) (q (w 0x2940f080b2815f 0x7f41f740a5804a 0x45c01240f7847a 0x7ca02ac04300aa) (w 0xc8c0f1822b16de 0x5c429587f70db2 0x943a780b30532 0x45c05280550a32)))) (q (q (q (w 0x3062012c043004a 0xc8c05a40438652 0x19bc29d875c80ab 0x19d43c240a588ce) (w 0x2d63c187870f02 0x45e2bc832b0355 0xb6c19586cb0355 0x96c592889b08ce)) (q (w 0x15541f641239122 0x8ec22180750812 0x4f61bb83648273 0x28a09fc9c90a69) (w 0xfe2051c7890b7e 0x8920a0c4670cde 0x15120b2c42704a2 0x25c41d6418382ae))) (q (q (w 0x960128204830b 0x24445218a5d04dd 0x16419741938a6e 0x943a6405989fe) (w 0x129c10180f2832b 0x2a425181348343 0x32420a80e5014e 0x7dc1df86171a7a)) (q (w 0x2cdc25382151a12 0x6fc27f8ad30a22 0x60447f82b2814f 0xe9402a81fb0012) (w 0x19dc3ad8751003a 0x1d3c23386e309c6 0x152064c195002e 0x138c33b80c90496)))))))) (q (q (q (q (q (q (q (w 0x32600b87510e9e 0x125408881071431 0x236c1ad85e681cb 0x3941ae83b50ad6) (w 0x2241d2801d0012 0x1d42064c1950192 0x324125874f0042 0x120c1c84021802e)) (q (w 0x225c0fd87bb0976 0x14641d584330962 0x1b8c36587510eba 0x5c3ab84670de6) (w 0x5e2064c49f0d46 0x324242854503f2 0x5c05787510eb6 0x17b441d40218042))) (q (q (w 0xd641c440218042 0xad4352410787a2 0x25a09ac75b0a46 0x1b2c09a84190496) (w 0x2bc3ae875708ce 0x214079418182e2 0x65400e81a101e7 0x13fc04141a18042)) (q (w 0x69e0d08021032a 0x6840b380f3014d 0x8601081a7032a 0x223c15981571699) (w 0xc8c0a184b900b6 0x1d443a78417112e 0x84053c0170eba 0x65c4fb8baa81e7)))) (q (q (q (w 0x178c46985e68287 0x15ac2b0835b160e 0x133c264814306ba 0xd920a1c0890172) (w 0x280432e82f90c42 0x92c20b88db081e 0x3cc05c85110286 0x8140ca8021002e)) (q (w 0x13fc63486928173 0x11b42888af3033a 0x2e40df802101e6 0x105c04b40b9832a) (w 0x9ac055817881e7 0x1d4420b81650ffe 0x5c05c81710042 0x8a2040c0810043))) (q (q (w 0x3fc0b880c905da 0x1d5c12d80310806 0x5c3ad875d0ea2 0x29c055c0210102) (w 0xb9c21a848c8173 0x1d3c3a884170ffe 0x14640b880ab002e 0x87a064c0b901fe)) (q (w 0x1d6407982dd00da 0x195c0b880ab0e9e 0x2e401080c909c6 0x13140ab87368157) (w 0x1d54219806b0f62 0x21543ad84170096 0x2ac3ae874f0ea2 0x482025c0170042))))) (q (q (q (q (w 0x226c5928657063a 0x14043ad825b09c6 0x12c053875903d6 0x1d3c01280ab0042) (w 0x31da025c0170ea2 0x1114035c6f50976 0x225c191807d13ba 0x119c33786e30de6)) (q (w 0x14643a8874f0eba 0x3402053c0170096 0x11f425c83230522 0x1d6c20b87ff04d6) (w 0x1d443a7875d014e 0x12c28c8171002e 0x29e0e783028097 0xac408b40ab8166))) (q (q (w 0xe1c02f813c8173 0x29c3a8405f882a 0x12c00b8081014f 0x326521826e8103) (w 0x1c3c39b8b3101a9 0x2b3c34f859904a6 0x1bcc61986231416 0x1d4423384e90cde)) (q (w 0x251c51a805a81ab 0x3540104117892a 0x65404080170e9e 0x12c00b80ab0096) (w 0xcec14e85d28043 0x171c084801106d6 0x1a7c08d802f0eaa 0x1adc3458c331132)))) (q (q (q (w 0x65424f86990a9a 0x1d3c3ab87530eba 0x1cda008c0170042 0xbc62c8045005a) (w 0x32e4387801101de 0x148c33786cb0d32 0x1d4c3ad8467093e 0x1d5c3ae874f0ea2)) (q (w 0x460ca80170042 0xb60b085990e6d 0x119c37984e30c46 0x46008849f0d46) (w 0x1d3c00880550ea1 0x462718677002e 0xbe3ae82b301d5 0x1161e0805b06d1))) (q (q (w 0xeec159804b8e1e 0x1d4c3ad8523164a 0x5c3ae87570ea2 0xc3202ac0110042) (w 0x1c3c350822f0a0e 0xc8439b8161161a 0x1d4c3ad825b1136 0x1a2c059874f0eae)) (q (w 0x1542a68877102e 0x460088021002e 0x119c337832307c1 0x1d343ad87510e9e) (w 0x460088017004a 0x1d4428c8045005d 0x15600880170eae 0x119c02a86cb0501)))))) (q (q (q (q (q (w 0x1d5c29180210ea6 0x22202ac0170eba 0x6fc1298a2717ba 0x9f2040c0250e9a) (w 0x225c2da8323085e 0x146404184f70102 0x1d740be80250e9a 0x1b2c33787510ea6)) (q (w 0x1b643a784670de6 0x5c01080550a56 0x160443340818022 0xbd435c84c102f6) (w 0x230c4ee807d04fa 0x20412d821d0646 0x19bc36586e30de6 0x443ae846702fa))) (q (q (w 0x5c3a987510e9e 0x47a03ec0930042 0x204586854d1b42 0x1c3c20482b500aa) (w 0x8400b875300fa 0x114c1eb40558eb6 0x1acc2548caf06d2 0xa141b2407d836a)) (q (w 0xdb42548b8d073e 0x8400b854504ee 0x1f4008805502e2 0x4402a8171002e) (w 0x1d3a02ac1570023 0xacc00b87510282 0x15600b875100aa 0x1a0a03ec18b0529)))) (q (q (q (w 0x130c2608583024a 0x165444b8bf5088a 0x1adc61988270eae 0x186429587b30a9a) (w 0xacc03e870f04be 0xbcc17785ef0022 0x1d443a783210d52 0x17ba040c0170eba)) (q (w 0x1d3c3a88321040e 0x1d3402a87370102 0x1c3a040c025002e 0x442f7825900fa) (w 0x5c3a787510642 0xacc35440838e6e 0x1cdc19080810106 0x5c3a8874f00aa))) (q (q (w 0x55c03e817680ab 0x15400b87510022 0x9dc213848c8103 0x1d4402a85190102) (w 0x15600880170e9e 0x44040c1970555 0x20e02a8021092a 0x22055c7f51251)) (q (w 0x67c00e8641090e 0x1484284850d10c2 0x1d3c3f482530156 0x26c3ab80170ea2) (w 0x20c2a686b70eaa 0x44012874d0042 0xb4387401d80aa 0x19bc3a8874f159e))))) (q (q (q (q (w 0x138c31184670de6 0x15400b8c330d3e 0x234008401d803a 0x1d443a78055003a) (w 0x8040084017802e 0x4600b817100aa 0x2284370401785ee 0x1b8c3b687a50266)) (q (w 0xa84008401d88ce 0x9615280108043 0x42016c3310021 0x17ac0084055866e) (w 0x23617f80108107 0x42059c3090021 0xc3c00840d58296 0x3be19a801081d7))) (q (q (w 0x42084c1490021 0xc64008411b862a 0x4861888010823f 0x42092c017053d) (w 0x7d40084133860e 0x5060ff8010827b 0x420a1c3330021 0xa9c00841498616)) (q (w 0x59e18080108297 0x420bbc3050021 0x9c400841798672 0x65642480108317) (w 0x420d0c2fb0021 0x118c00841a795d2 0x6be00b8b16835b 0x420dac4710021)))) (q (q (q (w 0x11cc00841b9867a 0x73e5a08010838b 0x420e9cb1b0021 0x5c15741e188f6) (w 0x7ae599801083cb 0x420f8c4810021 0x303c00841f38922 0x7de606801083eb)) (q (w 0x283a0fdc92d0021 0x2acc00841fd802e 0x80600b8c9a83ff 0x42101cc570021) (w 0x5c000415382a6 0x81662280108003 0x42103cd050021 0x2eb4008421595ca))) (q (q (w 0x8762668010842f 0x420d1c1a30021 0x77c008421f847e 0x896275801083bf) (w 0x42115c9d10021 0x6c0084231886e 0x8de1ed80108037 0x4211dc4a10021)) (q (w 0x14cc008405d80ba 0x94654a8010847f 0x42069c01701a5 0x5c37b425f89ea) (w 0x3d607a801084cb 0x42070c0e10021 0x38c00842698ec6 0x6260c4801081c7))))))) (q (q (q (q (q (q (w 0x4211ac2350021 0x5c0214011871a 0x10e210819c802f 0x8e11f80870045) (w 0x1d6211fc09903bd 0x273c3d0426b95b6 0x9e01383d084e3 0xa063ac855f0ea5)) (q (w 0xa16273853b0edd 0x56e0ad87ef0ed5 0x222124c31b0491 0x13f411d429181d6) (w 0x20c45981e0852b 0x1d3436e8750852f 0xa76125807e8533 0x6b614b81ad03c1))) (q (q (w 0x18402e81310b5d 0x20c27e81ac80bb 0x3d4265888a8263 0x6b60ff848881eb) (w 0x46a0f0c061174e 0xd6c5f5429f851e 0x7d40a0804d0242 0x92c0a9819d020e)) (q (w 0x54a150c4cf047e 0x89c0ef41538496 0x3242ac8386854b 0x38c12f40c989f2) (w 0x1b4410d40e3827a 0xa1614281ee854f 0x11d4155c4cb19c5 0x23409882510476)))) (q (q (q (w 0x1d6211dc4fd0106 0xabe3ad87570dda 0xb7611d82c983c6 0xb9e3aa837f12c5) (w 0x16b457e80dd1059 0x21c1138243038a 0xb7420b816b072e 0x17320e2c13d0476)) (q (w 0xc6c01282bf01b6 0x17bc0ce89d901b2 0x4f412989e10c9e 0x366233866f0282) (w 0x36e2a686c50501 0x71611d81e3038a 0x153435b8791144d 0xba60f8800885bb))) (q (q (w 0xb7611b844f05ba 0x21c013c0270955 0x1d74015823705ba 0x2a9a16ec23b038a) (w 0x193c1a781f90f52 0x56c0cf8a2704a6 0x484147879f0146 0x1d7400e82850636)) (q (w 0x138c33184670cde 0x14ac36c854d0d6e 0xbde16e823b038a 0x94c36e86750ed5) (w 0x8240ad819f144e 0xc6c090828f0f3e 0xbdc05a801d050a 0x1adc36286d905ba))))) (q (q (q (q (w 0x1534295866f0cc6 0x1d7411d846709c6 0x18407a401d838a 0x125c23c87ac82b7) (w 0x290c32e847d05da 0x82620b810d1232 0x3d4142c2530531 0x7143ae801d02b6)) (q (w 0xa643ae401d8476 0x1d4c2ed869a838b 0xa4400e423b8eb2 0x1db4273876e8533) (w 0xa9c3ae42dd8ee2 0x9c227402b8056 0x12ec00a4027846e 0x26dc0b7807902b2))) (q (q (w 0x225c3ad88610a46 0x1bcc35b87570eb2 0xf8c233854d0dc6 0x278410440158eba) (w 0x68400a80f500c2 0xaa00ac2990eba 0x5409884670dc6 0x102c201859e8057)) (q (w 0x84c0698039013a 0xf2c21884390aee 0x218425b85570972 0x1d4c618828114ce) (w 0x1b1401587570eb2 0x4c424f854d0d46 0x5600e8137002a 0x760ed81d7144d)))) (q (q (q (w 0x1b443a8890b0e6d 0x10cc135402b8eba 0x14ac36c8757112e 0x5600a81a10a32) (w 0x12203cc4d30339 0x4041dc81f909ca 0x9da024c0ff02e2 0x34e0b881650306)) (q (w 0x1d5c3ae801b0269 0x68c279805c81eb 0x20c04682950aea 0x784157405d89fa) (w 0x4d600a81e30203 0x9c26a808705d1 0x2743a94087846e 0x134c043809d8eae))) (q (q (w 0x123a043c15b02c6 0x12fc26a86e50636 0x124c3ad873703e2 0x61c0ad80270eb2) (w 0x21843734087810e 0x21c0b1c7570ea6 0x4d40ad854d0d8a 0x40202ec01500ba)) (q (w 0x21e00a81e3011a 0xa5414b80610555 0x1cdc36387548203 0x53460280cd07aa) (w 0x1a8c09b82370366 0x58c00a805d093e 0x21c080854d0d8a 0x4040f0805d09fa)))))) (q (q (q (q (q (w 0x17400a84fd010e 0x1d4455e807e80bb 0x40614a82c8810f 0x5fc00b83b30d39) (w 0x1d443ad807f10c2 0x1d5c3a68759055e 0x1b0c08080270496 0xa5427186771866)) (q (w 0xf4c1f9401780ba 0xf542dc40278586 0x9c226894480bb 0xa22013c49507e6) (w 0x30541b085e70736 0x9e04e8495004e 0x5e14a8015002e 0x54080c417022d))) (q (q (w 0xfd41de4117802e 0x280432e8b830506 0x12a40964135882e 0x20ec09a812d88fa) (w 0x1d5400b8015046e 0x20208bc1a1022e 0x45c098809d092a 0x17a200bc015002e)) (q (w 0x104426984530a96 0x8a4057841702a2 0x5400b817104c6 0x98c07682288103) (w 0x78406940ed82e2 0x5c040813101da 0x146400a812d002a 0x1caa00ac01701fe)))) (q (q (q (w 0x1d1200bcd0b0dd6 0x20632889a9075e 0x5e24f86a3002e 0x1e143c086d50e79) (w 0x26413482d281db 0x17bc129819d0316 0xc6c02a817903de 0xb2204cc0230032)) (q (w 0x227c1a741178342 0x9a4051818b04a6 0x45c3ae8121051e 0x8c00c809903f2) (w 0x68400a84e30cee 0xbd460587228133 0x48418d81ef0d52 0xedc342412d8032))) (q (q (w 0x214167804300a6 0x52c13484ed0316 0x54011812d0042 0x3f415940538eba) (w 0x94c16a818b0012 0xc6c0f786a90bde 0x3f601180190242 0x15b417981fd0be5)) (q (w 0x8341d582b110b6 0x10c1ae85ef069e 0xd40c5808504a6 0xa3c01082690146) (w 0x45c3ae805301fa 0x6427186770132 0xd60d080150046 0x97c15280e5020d))))) (q (q (q (q (w 0x14e00a80230282 0x1254088854b0bcd 0xc6c03f4099847e 0x26415080530242) (w 0x5400c80350342 0x52c67384ec8147 0x68401a80530146 0x68400c8181002a)) (q (w 0x89c0b54035802a 0x8c0a08269097a 0x90c2d74053802a 0x504029810715fa) (w 0x105c1cb80150046 0x9142b882d880a7 0x7d448c816b0cba 0x12cc08685af18d2))) (q (q (w 0x105c00a839700a6 0x1f5c12281de80a7 0x8c0838135094a 0x9e2051c0150112) (w 0x404051808506a6 0x5401a841700a6 0x68406d80358342 0x4141d8405383c6)) (q (w 0x36e17a872309e2 0x289c0de82cf0761 0x52c06d865504a6 0x2d43ae80ff025a) (w 0x27400c854d0d8a 0x540d0803500a6 0x36e0d08035004e 0xc6c2f782530e59)))) (q (q (q (w 0xa8c25c860681cb 0x97420186f106c2 0xec42bb806d0e02 0xb3c24c804711ba) (w 0x52c1128475037a 0x394090828f0042 0x14c3ae84b30ea2 0x68401a852b0db2)) (q (w 0x5406d801901a6 0xafc2e58892808f 0xb5412080bf0b5a 0x3740a4813303be) (w 0x8fc09e80e3033a 0x642029c0150112 0x30542008427040e 0x12540cb8c0b0f6a))) (q (q (w 0x5411f80350032 0x36c02380530242 0xd60d08035013a 0x236c1b28b03049d) (w 0x24020858b0b42 0x6f459888dd0156 0x89423a81f502ee 0x14c01a80210296)) (q (w 0x36c023823f0112 0x3ac41d4035802a 0x15343628281006a 0x2372020c1a103c6) (w 0x7bc2f78253053a 0xb4461c81b8808f 0x32c42f856c80a7 0x9ec1d1840306ce))))))))) (q (q (q (q (q (q (q (q (w 0x94c004804f01aa 0x8c3ad801908ee 0x80c0cf875d002a 0x64023831b00a6) (w 0x1adc23386cb006a 0x10400a81a10a9a 0x119c365801901ea 0x7a023c1a1002a)) (q (w 0x11dc1d88253020a 0x7e0208035002a 0x7c06280cd0625 0x6f404e801f806a) (w 0x11c05a803500a6 0x640d0854d0d8a 0x1b2c00c80f5002a 0x11e0d0801508ce))) (q (q (w 0xa3c027c897171d 0x68400a8019008e 0x7c1a68066808f 0x5642d1875506ce) (w 0x1d443ae875910c2 0x14c0cf81bd0eae 0x6402380d3006a 0x11da00fc0150342)) (q (w 0x7c010814b08ea 0xd400a8041008e 0x1341018008803f 0x8c41d80990166) (w 0x5408b801f006a 0x684013801e802b 0x9ec0514015802a 0xd40d084170202)))) (q (q (q (w 0x572010c015003e 0x2740cb895f019a 0xd400f80150042 0x9041aa40158342) (w 0xd5200fc4ff09f6 0x35a00fc01f0486 0x5410e801f0636 0x2cac165401f8eb6)) (q (w 0x7e41bf847905ce 0x19dc331802b0e9a 0x348424f84e30d32 0x7c10e84ff002a) (w 0x46c0168078803f 0xd5a010c171027a 0x860b880210266 0x84011c0490181))) (q (q (w 0x8ea00fc21d003e 0x87400f802183c6 0x29410380e0803f 0x53c16e81ff03de) (w 0x47c09081890636 0x7e00a821d003e 0x97c121838100a1 0x123c0ce802506aa)) (q (w 0x5400f8167027a 0x9e0468021011a 0x1d340fc837f0361 0x19dc27f8d210056) (w 0xa3c013808d09c6 0x23411d8015003e 0x4ac13b403583c6 0x8e04680228083))))) (q (q (q (q (w 0x8c023c08d0041 0x672011c027006a 0x9e041819504a2 0x1414128821f0339) (w 0x7541634035802a 0xa3c1ab80290e9a 0x7c0bb84e30cc6 0x13fc01a854f033e)) (q (w 0x8c00a8505004e 0x225c25f8b8a804f 0xa639b8751028e 0xd600482850315) (w 0x940ce81530459 0x13643ae814f006a 0x9c011801f002a 0xb1a01ac1a109fe))) (q (q (w 0x153c0cf874d028e 0x9c00f828f002a 0x684271866309fe 0x22b4123808a8093) (w 0x6640db846f0552 0x7c00a80350092 0x31c02040358046 0x7415482470186)) (q (w 0x5c4024819908de 0x7c00a8027006a 0x36240d6401d8046 0x7e046801d002a) (w 0xdf4569822700a1 0x144c0284023811a 0x2f52013c08d1a12 0x222c2d68027044e)))) (q (q (q (w 0x12b201ac13d011a 0x173404b8325024e 0x9bc1de8363079e 0x90c12081eb0b4e) (w 0x4cc2ad8023006a 0x6740a0883b01ba 0x23427f813d07ee 0x97c0128015003a)) (q (w 0x541fb819d0a06 0x23427f813d003a 0x1064f086cc806b 0x12600f82490235) (w 0x119c06c86e30dbd 0x541c1825f027a 0xb942df808d09fe 0x1d7400f801d0ea2))) (q (q (w 0xcc370404d8e9a 0x39a019c75105ca 0x182420e889300d2 0x11e409785bf0ea2) (w 0x1d32028c157151e 0x254c290875d0066 0x12406e855b009a 0x23427f801d002a)) (q (w 0xdea019c035003e 0xf7c2c840358a72 0x504547805102da 0xd415b8167003e) (w 0x9412f875d0382 0x7427f8041033a 0x234019813d002a 0x34a00fc01f0052)))))) (q (q (q (q (q (w 0xd60b880338e42 0x1cda00fc01d003e 0x1d440a38897174a 0xc6c0ff82070083) (w 0x5400e84d70242 0x135c0d64049803e 0x7c00a801d009b 0x94c51482c680a3)) (q (w 0xb9427186dd0cc6 0xa3c3a8874d0eba 0xd400f804900a2 0x12fc328401d803a) (w 0x7201ac737003f 0x33411c40498522 0x13640044051818a 0x1d5401a810901aa))) (q (q (w 0x7409b80151a42 0xd60d084ff0092 0x1b541c182050e6d 0x1d643a98bcb0eaa) (w 0x13fc01a849f0d46 0x7409b80150342 0xc6c0ff8040806b 0x81401a84d7036a)) (q (w 0x7400a804909b2 0x2cc24480288083 0x5426c82050082 0xa600e8049006a) (w 0x81439b880b0ea1 0x1d74014825300c2 0x12401a801d09b2 0x2844e14029802a)))) (q (q (q (w 0xb943d640418e42 0x144c23e804101da 0x289c09b805104e6 0x33408480c511ba) (w 0x5a020c01508ee 0x1d5402680ed00fa 0x424045874d0082 0x5446e84770eba)) (q (w 0xd4024801d026e 0x71200bc0290342 0xd400b825300c2 0x7600d8544802f) (w 0x5c0b880330069 0x1d046cf82f0802f 0xce0c480888053 0xa600a80170052))) (q (q (w 0x13fc49281f509b9 0x5c014808d027a 0x89426e4035802a 0x5c01481bf006a) (w 0x11f41054017802a 0xd9c3aa85e70053 0x8c0a0802707a2 0x23427f8015002e)) (q (w 0x148415a84288047 0x8c113824b0a2e 0x13fc044813306aa 0x2340108015011a) (w 0x8e01487548043 0x100c1378afb049d 0x1b2c087845708fa 0x1d6c24f84670d32))))) (q (q (q (q (w 0x145c29082530282 0x13fc120851f06ce 0x5c0dd8755011a 0x11c00a80210486) (w 0x7e00f87548043 0x9e21683790215 0x6741f580850011 0x8ac0c4814f03a6)) (q (w 0xf72014c0150042 0x2b042f185e50a26 0x22b4107802d0242 0x1446d85e0806b) (w 0xa3402f83630b96 0x62c04288ad006a 0x53c014819b0012 0x5400b822b0312))) (q (q (w 0x33c48f40058042 0x6740bc8121039e 0x1b02014c37d04ea 0x5b41118a27033e) (w 0x7e43a68a8f06fe 0x81c090828f0186 0x13fc0a789f9033a 0x5400b80290342)) (q (w 0x1fa014c0050042 0x21a01ac31b03fe 0x6740a9804183e6 0xa40d084ff029e) (w 0x1fa014c021002a 0xe00a837d0006 0xd9c211824b0069 0x34404784a30046)))) (q (q (q (w 0xaf42f28003087a 0x48418d802d0576 0x66412880250106 0x8400b80050052) (w 0x8ac008819c8007 0x74a002c083046a 0xf5400b4011840e 0xf407d80008047)) (q (w 0x1d3411d8bcb059a 0x127c27186a30cc6 0x8c3aa8b27033e 0x4840e7828f019e) (w 0x4405b819d02f2 0x55400284ff029e 0x60018021002a 0xfac2f7807b04cd))) (q (q (w 0x7fc1a087510012 0x77417e40058636 0x1c0ce8221144e 0x5427f814f000a) (w 0xf52002c017092a 0x1409081cf019e 0x6840008021002e 0x1bac0228722800b)) (q (w 0xc6c0a187510082 0x40ce874d0242 0x540d084ff029e 0xf40d740018042) (w 0x2dc07d823b1796 0x414782a9059a 0x2c9c0cf819d041a 0x1435186630eaa))))))) (q (q (q (q (q (q (w 0x53c3a6849f09c6 0x8400a81a109fe 0xf40fe40018006 0x1d6c11d8bcb04c2) (w 0xd2c17084950eaa 0xaf43a885e50bde 0x1d34156831b005a 0x138c33b849f0d46)) (q (w 0x2c9c1bf8cba800b 0xae42f28495195e 0x198c0028121051e 0x20c0c4874d09c6) (w 0x5c001800104a2 0x814000c021002a 0x1652c80268007 0xc002801f0e6d))) (q (q (w 0x4dc00a81a109fe 0x12fc53340038002 0x127c35180058e6e 0xc09b81a1040a) (w 0xcc57640018002 0x10a001c1c1115a 0x29ca003c1530496 0x6cc0b9864d0952)) (q (w 0x5c400b8007015e 0xad416d81aa800f 0x1d6c00d85db0ea2 0x48414782c706a2) (w 0x67c3a68171040e 0x119c36584e30cc6 0x24f40b94009841a 0x740b8821903fe)))) (q (q (q (w 0x1c593819d0012 0x14040d084ff029e 0xc00080ff0ba2 0x2600a80170042) (w 0x1a8c10280810ea5 0x4dc0d08007093e 0xc00085190012 0x2ba003c0150042)) (q (w 0x2600b8171041e 0x5a41bf84c7074d 0x9415b82cd0226 0x5c402a8121051e) (w 0x24593819f0e9a 0x38400a84ff01fe 0x83c3a884e30cc6 0xc0008171000e))) (q (q (w 0x260d080150042 0x12a40448b75195d 0x83c00482050d66 0xc0008171000e) (w 0x600a80170042 0x7ac02c84170325 0x429b81a10112 0x77a000c015002e)) (q (w 0x5400b8001037e 0xe27e81a68003 0x2a643ae4007822e 0x2618d80ef0e6e) (w 0x11f435584970e45 0x1384138875504e6 0x33c44b85b70d62 0x2409081cf051e))))) (q (q (q (q (w 0x1c29586d9022e 0x1cdc01f8758800f 0x263ad80ef0636 0x33c29586d900b9) (w 0x2409081cf051e 0xe08b80070006 0x2dc56440078ea2 0x191c100400983a6)) (q (w 0x1f6c0bf80118422 0x15443ab874d0352 0xac42a688170cde 0x1c12d889b164a) (w 0x2200ac00108ce 0x17ec0bf81e3001a 0x1d343ac81a90fb6 0xc6c15880150eae))) (q (q (w 0x1c44d8b2504b6 0x119c2a6866f102e 0x191c13240078002 0x1c3ad40098426) (w 0x78c05b81d2800f 0x34ec3a940159592 0xa4c16d82c6802f 0x115404a804a8037)) (q (w 0xb8401c87230012 0x6c635823d05c6 0x1d440d4800b04b6 0x1d6c3a685510eae) (w 0x205c23386cb0cde 0x429588070a9a 0x26c2018a3e8013 0x96c34e823d06ce)))) (q (q (q (w 0x21840d485a31176 0x243ab87590ea2 0x153436186cb102e 0x14640008c3308ce) (w 0xc003875b0e9a 0x104c1ca81848007 0x19bc371853b0f5a 0xb7c163400785ca)) (q (w 0xec44a40098526 0x12d4340800d0afa 0x94c671400b8ad2 0x3c1b785fb0ea6) (w 0x148414d800b03da 0x69433585b70012 0x1d6443081a91a86 0x1adc3ab88970eba))) (q (q (w 0x14ac36c88070a9a 0x6843a680098002 0x338c3a9400b8006 0x15d420183ab07da) (w 0x15a412981e30b12 0x150c3ab80830bf6 0x338a007c231033a 0xc6c00a401d973e)) (q (w 0x6c12c83430bea 0x153440b84670cde 0x1d4200ac52b100e 0x346c3878015003a) (w 0x162200ac5430396 0x76586827f1742 0x346c00a80710e1d 0x127c346800f003a)))))) (q (q (q (q (q (w 0x8c43ab819d0352 0xc00584fd0002 0x7440f3813e801f 0x32200ac5fb0ad2) (w 0x42a686b71742 0x7603687570eb2 0x155c2bb8ba10b61 0x2c343a9827f07d2)) (q (w 0xe3c5198015003a 0x21846a1866b0a42 0x1b1436c87570eb2 0x3c2a6852b0d6e) (w 0x2c2e885950002 0x101a005c74d0006 0x11743d6400f973e 0x14ac40386d10596))) (q (q (w 0x3ca00fc1a90b46 0x7c00d801500da 0xe3c3a9800f0ea2 0x350c26885a30a42) (w 0x1adc40381a10eb2 0x1d5c0d4854d0a56 0x2c0b885190e9a 0xe00185950002)) (q (w 0x78c3ab89930fb5 0x205c001802d04a2 0x2e04180010a9a 0x942007c1e304a1) (w 0x44635401b8106 0x96c44d87e305c2 0x1d5c3ad87510352 0x19bc00182ad0016)))) (q (q (q (w 0x42a6881708ce 0xe1a008c74d0aa2 0x17ec2d1838506ce 0xb41aa82530352) (w 0xd54145809f0152 0x16ea010c02d041e 0x7b414d82cd0176 0x96c63585fb001a)) (q (w 0x350c29380210ea2 0x1d6c3ac88610352 0x1adc40b82ad0eae 0x14ac36c88070a9a) (w 0xc00080110e9a 0x86474854c8023 0x20c007c00f0ac5 0x159413740238002))) (q (q (w 0x1c8a012cd390836 0x3e407887550276 0x1d4c03b829b059a 0x78c2b4806d004a) (w 0x964546870f0036 0xc156802304a6 0x1b6440381a90022 0x1d4400087570a56)) (q (w 0x15414f401b8016 0x6c3ae802b0fde 0x2c04180030ea2 0x201c233866f0352) (w 0x2e00087570a56 0x1d3200dc02d06a9 0xa1c00d400b8016 0x195417180628047))))) (q (q (q (q (w 0x8c3aa8751004b 0x148400e8b0d0136 0x17ec3ac8d430b46 0x6a42a686b70006) (w 0x2c00480010eae 0x95467b401d8022 0x6c430875104ae 0x242e8801d04a6)) (q (w 0x442ca8003055a 0x6a4005854d0d6e 0x263a680010eae 0x1d34000800f0ead) (w 0x83a005c0030106 0x2fac090400f82e2 0xf1414785210eba 0x2742c98d43003e))) (q (q (w 0x1b6400787570eb2 0x2c2a6852b0d6e 0x3fc001819b0002 0x2e004874d0a32) (w 0x201c165807d06fd 0x9641a3852b0e1e 0x83c3ab87510352 0x3fc0b880030002)) (q (w 0x3e00580090e9a 0xc10788cb0015 0x4007800902e2 0x1e2df80068007) (w 0x2604989cd03d1 0x16dc005c29b03d9 0x15a400a85bf034a 0xe3c29586d91466)))) (q (q (q (w 0x1adc6a181a90b46 0x854445400f8a9a 0x350c29085fb04a6 0x2352008c54d0d6e) (w 0x1b400dc26d079a 0x1d642d183670022 0x2c16640118352 0x168c3aa837f06e2)) (q (w 0x94c6ad80090352 0x201c27185fb1a92 0x218451982af0352 0x1d6c293852b0db2) (w 0x153435b87591a86 0x2e00087570342 0x1b4119843b07f5 0xabc34e83ab0016))) (q (q (w 0x1b1400180110eb6 0x168c1b388610a9a 0x1d5c0d481a10eb2 0x2458540118002) (w 0x168c1b78595001e 0x2a004c0010352 0x1d54004875b00ca 0x1b1400887530136)) (q (w 0x1d642d188610a9a 0x43ab81a90342 0x1b4400982ca8013 0x28cc4038015001e) (w 0x168c1c7852b0db2 0x153435b8d430352 0x8cc01281c48017 0x26c1f487550aba)))))))) (q (q (q (q (q (q (w 0x2c036801b0ea6 0x148443086c50b2a 0xd9c2a686b71a86 0x1d5c0d487590b46) (w 0x100c00b400b8ea2 0x22ec2fd83ab07d2 0x2c3ad825b0d3a 0x168c1b380090ea2)) (q (w 0x1d5c3ac88610352 0x1b1423386cb0006 0x1d3400081a10a9a 0x260c782168007) (w 0x1d440e28257000d 0x16a003c75d08ce 0x2102005c0df07ca 0x3e3ad870f18ba))) (q (q (w 0x176c09187510012 0x400185010eb6 0x463a981a10eb2 0xfc43918103006d) (w 0xf0c61882eb08fa 0x4e21585210826 0x10cc2b381fb1881 0x4c3aa843f0e46)) (q (w 0x1c44b875d1b12 0x1404008859506ea 0x127c34684ff0006 0x68400084670dc6) (w 0x27344e340138ea6 0x442ca8375000e 0x1d4c0098b0d00ea 0x140400081a109fe)))) (q (q (q (w 0x76427740118006 0x70a009cad31446 0x560c6864d03f2 0x1a9200bc05b0c99) (w 0x16c2908cdf18ba 0x13fc63a8c1f0856 0x24425c864c8037 0x6c44b875d103a)) (q (w 0x1d6c2ed81230ea2 0x4427f80130a02 0x1d6423386cb0006 0x5a00dc0010342) (w 0x1c21f8723058a 0x6c2ca83750eba 0x68427f80130eaa 0xc28080010022))) (q (q (w 0x2c3411740038e9a 0x40ef8161033e 0x1b2c05c40078032 0x17442338b251136) (w 0x96c0d087590023 0x43ad80190ea2 0x12a009c0030a02 0x1a3436582b30272)) (q (w 0x127c2338b250cae 0x1d643a9801309c6 0xc00c87510342 0x11a2009c0010eb6) (w 0x5e000801902c2 0x1d541f381050d1d 0xacc1ec894d0062 0x4e438780170eba))))) (q (q (q (q (w 0x19dc32b86cb0d6a 0x119c2958b250d1a 0x1d5c24f84f909c6 0x1d6c3ac825b0026) (w 0x40d087530ea2 0x3a2009c0030032 0x5e31381df0d7a 0x19541958329039a)) (q (w 0x14ac35a85d10bde 0xcbc22583a88037 0x22429b818914da 0x145200ec0030026) (w 0x100c1b3824f02be 0x1c8a00fc59f0bb2 0x2e8403e824f0232 0x16c618801f161a))) (q (q (w 0x68416284ff0eb2 0x1d7444b84670dc6 0x643a88013003a 0x7600087530006) (w 0x1d643a984af0715 0x7c0b08004803f 0x1c3c24f86a30bae 0x1d5c430801b04b2)) (q (w 0x4c2ca81a1003a 0xc00c87510002 0x17442e28016800b 0x95c12a852b0d6a) (w 0x8cc14040178036 0x1b0c00d8017000a 0x16540d088610a8e 0xc00c87510026)))) (q (q (q (w 0x1600e87570002 0x109c3aa81c90e45 0x96438781f700fa 0xaca00dc0190ea2) (w 0x1ea432a873702ae 0x1d4400984670036 0x1d7400080030032 0x19640a24013800a)) (q (w 0x13c2eb80bd024a 0x218433b85bf1516 0x143ae801309c6 0x43a8801d0eae) (w 0x1600180190582 0xea2009cb6303bd 0x77c24d81c70332 0x1b8c2df83c28037))) (q (q (w 0x76037847d08ce 0x643a8825b0021 0x14b425d86828023 0x1a944db897102de) (w 0x443ae82f3112e 0x2c9444d86cb0de6 0x1d443ad825b08ce 0x140400087590032)) (q (w 0x72008c0030342 0x2914511875d0a42 0x440d084ff000a 0x43c23e865c803b) (w 0x27e453680b106ce 0x1a643aa801109fe 0x140d0801d093e 0x1cdc0e480ac803f)))))) (q (q (q (q (w 0x10cc2a984bf082e 0x151c00f875d112e 0x4400e875508ce 0xc00c8751000a) (w 0x472008c1a10eb2 0x8f429281e7001a 0x96c285850f18d6 0x77c02b82d6801b)) (q (w 0x1d4422c800d033e 0x225a006c1cd0032 0x10cc2da85bd0026 0x226c158800d0eaa) (w 0x1d441f1875b164a 0x138c32b88610032 0x1d5c29586d90d6a 0x40d087590022))) (q (q (w 0x6a006c003000a 0x4a43874013899e 0xa3c1a686490caa 0x643a88013009e) (w 0x1d42009c7590eae 0x16d444b8019002e 0x165400987550866 0x218429586d9001a)) (q (w 0x140d080110eae 0x1d6a001c0010006 0x1142a24005800e 0x100c07b40078d66) (w 0x5841b68b0d0d42 0x1d4412d8171000e 0x138c32b849f0d1a 0x43ad84670d96)))) (w 0x6c7530006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,32),(2,11142954948783005687965),(3,12886179873),(4,1581201),(5,16174817433),(6,1121528264114421952),(7,1080943082587414575),(10,13893116057),(12,1581239),(16,26391433527310),(23,9150269669832617812033),(45,1810632),(53,7626485627525553365355788662898728),(57,136349643104321),(65,2056427),(83,136903090765857),(119,12953559197),(123,6775072593222726550616138966229006),(171,16174522521),(176,16711393425),(185,85772108693537),(186,7708226809830834997905606394257465),(190,4464621016031213133857),(242,168229104672791),(269,1693489815441162296),(294,11806425149670160793647),(318,63145794518835847095676069033602940976),(345,136349642924089),(415,13490192540),(477,508963937799495697),(502,1504246261309063182),(510,1121517266447630481),(511,136905372205213),(514,1837530776011939919),(521,1693419988130267192),(527,1657386792527724592),(543,66526292402201),(548,8855364976075572961327),(552,208914994659388),(560,1540279456911474710),(563,413),(591,428),(625,432),(652,704545),(771,8121057372),(780,224853617901608),(781,7785300018),(794,3350817),(799,1693419986183716889),(811,3547439),(812,3186995),(827,3547457),(828,218258695880776),(833,224306009833544),(838,3514703),(844,3514711),(860,940945655496914586780666634288),(982,8120893496),(995,544999334170386520),(1057,136902150979737),(1099,2031733),(1348,4464621032526035189812),(1414,113259361722383),(1582,131951059410991),(1628,13577312602188029632529),(1691,111225640025564664534827056),(1737,1126029113016270957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xcb422884c104f9 0x1d4412d8737112e 0x1bcc36584e30cee 0x463ae800108ce) (w 0x1d7439182b30c7d 0x10142bf841e8027 0x5e31a86310cf2 0x1eb430d81e508c1)) (q (w 0x196400b847f085e 0x1b2c24f86990c5e 0x3dc65c401788ce 0x5c0bd80750812) (w 0x55444b8013022a 0x343ae817d0022 0x1a343a8825b0ea6 0x1b2c2718657093e))) (q (q (w 0x43ad84670dc6 0x181a006c0030a32 0x18643418d37078e 0x120c23f852f1512) (w 0x1eb420983290656 0x1ae2009c25b049a 0xbbc179834500d6 0x29c44b875d0026)) (q (w 0x19dc3a8825b001a 0x1bcc37186cb09c6 0x1464000875b08ce 0x11243a6400d8006) (w 0x40038161000a 0x225c00b817a800b 0x4541dd801102aa 0x1d74017852302fa)))) (q (q (q (w 0x1d4412d8753000a 0x43ad84e30cae 0x343ab80030a32 0x1d740ba87c6800b) (w 0x1405388970436 0x1b8c379800d0eae 0x14643ad84670d96 0x1ca002c7510006)) (q (w 0x1400383ff02ae 0xc28c81710ea2 0xcfc02d83fc800b 0x5c4002884302e6) (w 0x3bc1ab40078006 0x140018171000e 0xeac0418d92800f 0xfb43ac841f03c6))) (q (q (w 0x2c3400784090042 0x1b2c24f868d0ea6 0x3174387875b08ce 0x10fc3918009002a) (w 0xc00c874d0a32 0x1c3ae80050002 0x400580048003 0x421f87228003)) (w 0x643a680070eba 0x18519000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h97 h109 h112 h119 h123 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2501643 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1064,(R Z2010 u119 119),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z333,Z1225,Z2227,Z3639⟩,⟨Z546,Z1478,Z2594,Z3881⟩,⟨(R u112 Z816 112),Z1791,(R u62 Z2768 62),Z4067⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1113 82),(R u112 Z2054 112),Z3337⟩,⟨Z388,Z1262,(R u112 Z2262 112),Z3737⟩,⟨Z595,Z1503,Z2647,Z3918⟩,⟨Z922,(R u98 Z1837 98),Z2897,Z4156⟩⟩,⟨⟨(R u65 Z221 65),Z1156,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3498⟩,⟨(R u65 Z437 65),Z1341,(R u62 Z2348 62),Z3801⟩,⟨(R u45 Z628 45),(R Z1552 u126 126),Z2690,Z3950⟩,⟨Z962,Z1905,(R u57 Z2969 57),Z962⟩⟩,⟨⟨Z282,Z1197,(R Z2193 u59 59),Z3578⟩,⟨Z497,Z1399,(R u112 Z2468 112),Z3854⟩,⟨Z715,(R u98 Z1736 98),Z2734,Z4030⟩,⟨(R Z1021 u92 92),Z1955,(R (R Z3118 u123 123) u128 128),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1072 u81 81),Z2021,(R u63 Z3271 63)⟩,⟨(R Z347 u79 79),Z1229,Z2239,Z3682⟩,⟨Z558,Z1483,(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨Z820,(R Z1796 u97 97),Z2789,Z4077⟩⟩,⟨⟨Z146,(R u82 Z1120 82),Z2060,Z3392⟩,⟨Z399,(R (R Z1285 u81 81) u121 121),(R u112 Z2268 112),Z3763⟩,⟨Z606,(R u62 Z1513 62),Z2655,Z3925⟩,⟨Z935,(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),Z935⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),(R u98 Z2145 98),Z3521⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),(R (R Z2380 u109 109) u126 126),Z3816⟩,⟨Z650,(R Z1628 u31 31),(R Z2695 u114 114),Z3959⟩,⟨(R Z967 u81 81),(R u34 Z1917 34),(R u62 Z2978 62),(R Z967 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1210,Z2200,Z3595⟩,⟨(R Z507 u66 66),Z1403,(R u112 Z2476 112),Z3861⟩,⟨Z720,Z1751,Z2744,Z4038⟩,⟨Z1037,Z1971,(R (R Z3123 u92 92) u128 128),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R u112 Z2042 112),Z3319⟩,⟨(R Z352 u79 79),Z1236,Z2253,Z3716⟩,⟨(R Z563 u79 79),(R Z1494 u95 95),Z2624,Z3900⟩,⟨(R Z824 u79 79),(R u34 Z1810 34),(R (R Z2804 u114 114) u126 126),Z4110⟩⟩,⟨⟨(R Z190 u66 66),Z1130,(R u57 (R u45 Z2070 45) 57),Z3471⟩,⟨Z403,(R u18 Z1299 18),(R (R u45 Z2297 45) u61 61),Z3784⟩,⟨(R Z615 u92 92),Z1527,(R Z2670 u50 50),Z3935⟩,⟨(R Z941 u17 17),(R u45 Z1867 45),(R Z2911 u128 128),(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3539⟩,⟨Z455,(R (R Z1388 u92 92) u95 95),(R u63 Z2399 63),Z3829⟩,⟨(R (R Z668 u79 79) u109 109),Z1646,Z2700,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3071,(R u18 Z983 18)⟩⟩,⟨⟨Z306,Z1214,Z2214,Z3615⟩,⟨Z515,Z1410,(R (R u112 Z2485 112) u128 128),Z3868⟩,⟨Z777,Z1766,(R Z2749 u119 119),Z4048⟩,⟨(R Z1046 u17 17),(R Z1984 u55 55),(R u62 (R Z3198 u61 61) 62),(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1103 82),(R u112 Z2046 112),Z3328⟩,⟨Z374,(R u57 Z1248 57),Z2257,Z3722⟩,⟨Z572,(R Z1499 u95 95),(R Z2643 u119 119),Z3912⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R Z2880 u55 55),Z4120⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1151 u31 31) u55 55),(R u57 (R u45 Z2083 45) 57),Z3489⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2329,Z3792⟩,⟨Z624,Z1534,Z2679,Z3944⟩,⟨Z951,Z1894,(R (R (R u57 Z2935 57) u59 59) u61 61),Z951⟩⟩,⟨⟨Z262,Z1190,Z2170,Z3553⟩,⟨Z488,(R (R Z1393 u95 95) u123 123),(R u112 Z2462 112),Z3837⟩,⟨Z675,(R (R Z1656 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R Z3093 u59 59),(R u82 Z1000 82)⟩⟩,⟨⟨Z319,Z1218,(R Z2221 u123 123),Z3620⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),(R u57 Z2499 57),Z3876⟩,⟨Z794,Z1780,(R u62 Z2755 62),Z4059⟩,⟨Z1053,(R Z2005 u119 119),(R u63 Z3235 63),Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1065,Z2011,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z336,Z1226,Z2231,Z3641⟩,⟨Z547,Z1479,Z2597,Z3882⟩,⟨Z817,Z1792,(R Z2776 u50 50),Z4073⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R u112 Z2055 112),Z3339⟩,⟨Z389,Z1264,Z2265,Z3739⟩,⟨Z598,(R u62 Z1504 62),Z2652,(R (R Z3919 u15 15) u79 79)⟩,⟨Z924,(R u98 Z1838 98),Z2898,Z4158⟩⟩,⟨⟨(R u65 Z225 65),Z1158,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3500⟩,⟨(R u65 Z440 65),Z1343,(R u62 Z2349 62),Z3803⟩,⟨(R u45 Z637 45),Z1606,Z2691,Z3955⟩,⟨Z963,(R u34 Z1906 34),(R u62 (R u57 Z2971 57) 62),Z963⟩⟩,⟨⟨Z287,Z1200,(R Z2195 u59 59),Z3579⟩,⟨Z498,Z1400,(R u112 Z2470 112),Z3858⟩,⟨Z716,(R u98 Z1739 98),Z2735,Z4032⟩,⟨Z1023,Z1958,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1074 u81 81),(R u112 Z2039 112),(R u63 Z3273 63)⟩,⟨(R Z348 u79 79),Z1231,Z2243,Z3684⟩,⟨(R Z559 u79 79),Z1491,(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨(R u112 Z821 112),(R u34 Z1800 34),Z2795,Z4103⟩⟩,⟨⟨Z172,(R u82 Z1121 82),Z2064,Z3445⟩,⟨Z400,(R (R Z1286 u81 81) u121 121),Z2269,Z3765⟩,⟨(R Z612 u92 92),(R u62 Z1515 62),Z2656,Z3928⟩,⟨Z936,Z1852,(R (R Z2907 u119 119) u128 128),Z936⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3524⟩,⟨(R u65 Z449 65),(R (R Z1366 u31 31) u59 59),Z2382,Z3826⟩,⟨Z652,(R Z1629 u31 31),(R Z2696 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨Z970,(R u34 Z1922 34),Z3007,Z970⟩⟩,⟨⟨(R Z298 u66 66),Z1211,Z2203,Z3596⟩,⟨(R Z509 u66 66),Z1404,(R u112 Z2479 112),Z3862⟩,⟨Z721,Z1763,Z2746,Z4044⟩,⟨Z1038,(R Z1979 u55 55),(R u127 Z3165 127),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1083 18),Z2043,Z3321⟩,⟨Z353,(R u57 Z1239 57),(R u112 Z2254 112),Z3718⟩,⟨(R Z564 u79 79),(R Z1495 u95 95),Z2630,Z3902⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),(R (R Z2805 u114 114) u126 126),Z4112⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R u57 (R u45 Z2076 45) 57),Z3473⟩,⟨Z404,(R u18 Z1303 18),(R (R u45 Z2299 45) u61 61),Z3786⟩,⟨(R Z616 u92 92),Z1528,(R Z2671 u50 50),Z3936⟩,⟨Z948,(R u45 Z1872 45),(R u57 Z2922 57),Z948⟩⟩,⟨⟨Z244,Z1182,(R u98 Z2160 98),Z3540⟩,⟨Z460,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 (R u112 Z2414 112) 127),Z3830⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1653 u92 92) u95 95),Z2706,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3086,(R u18 Z985 18)⟩⟩,⟨⟨Z307,Z1215,(R Z2217 u123 123),Z3616⟩,⟨Z516,Z1412,(R (R u112 Z2486 112) u128 128),Z3873⟩,⟨Z788,(R Z1768 u33 33),(R Z2750 u119 119),Z4050⟩,⟨(R Z1048 u17 17),Z1985,(R u62 (R Z3199 u61 61) 62),(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1107 82),Z2047,Z3331⟩,⟨Z375,(R u57 Z1251 57),Z2258,Z3724⟩,⟨Z573,Z1500,(R Z2644 u123 123),Z3913⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R Z2881 u55 55),Z4122⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1153 u31 31) u55 55),Z2094,Z3491⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),(R u62 (R u45 Z2335 45) 62),Z3793⟩,⟨(R u45 Z625 45),Z1538,Z2680,Z3945⟩,⟨Z952,(R (R Z1900 u97 97) u109 109),(R (R (R u57 Z2938 57) u59 59) u61 61),Z952⟩⟩,⟨⟨Z275,Z1191,Z2174,Z3572⟩,⟨Z489,Z1395,(R u112 Z2463 112),Z3839⟩,⟨Z694,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R Z3094 u59 59),(R u82 Z1008 82)⟩⟩,⟨⟨Z329,Z1222,(R Z2222 u123 123),Z3632⟩,⟨Z532,(R (R Z1470 u31 31) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3877⟩,⟨(R (R Z799 u15 15) u48 48),Z1782,(R u62 Z2761 62),Z4060⟩,⟨Z1057,(R Z2007 u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1069,Z2014,(R u63 (R u62 Z3268 62) 63)⟩,⟨Z342,Z1227,Z2232,Z3642⟩,⟨Z548,Z1480,Z2598,Z3883⟩,⟨(R u112 Z818 112),(R Z1794 u97 97),Z2782,Z4074⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),Z2056,Z3341⟩,⟨Z392,Z1267,(R u112 Z2266 112),Z3741⟩,⟨Z600,(R u62 Z1509 62),Z2653,Z3923⟩,⟨Z926,(R u98 Z1839 98),Z2901,Z4160⟩⟩,⟨⟨(R u65 Z226 65),Z1161,Z2117,Z3505⟩,⟨(R u65 Z443 65),Z1344,(R u112 Z2368 112),Z3806⟩,⟨(R u45 Z638 45),Z1618,Z2692,Z3956⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R u62 (R u57 Z2972 57) 62),(R Z964 u81 81)⟩⟩,⟨⟨Z288,Z1201,(R Z2196 u59 59),Z3589⟩,⟨Z501,Z1401,(R u112 Z2472 112),Z3859⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,Z4034⟩,⟨Z1025,Z1959,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1076,Z2040,Z3317⟩,⟨(R Z350 u79 79),Z1234,(R u112 Z2250 112),Z3686⟩,⟨(R Z560 u79 79),Z1492,(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R u112 Z822 112),(R u34 Z1801 34),(R (R Z2800 u114 114) u126 126),Z4108⟩⟩,⟨⟨Z184,Z1126,(R u45 Z2065 45),Z3458⟩,⟨Z401,Z1288,Z2273,Z3773⟩,⟨Z613,(R u62 Z1516 62),Z2664,Z3929⟩,⟨Z937,(R u45 Z1854 45),(R (R Z2909 u119 119) u128 128),Z937⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3536⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R u63 (R u45 Z2394 45) 63),Z3827⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1630 u31 31),(R Z2697 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R (R Z3012 u114 114) u121 121) u126 126),(R u18 Z972 18)⟩⟩,⟨⟨Z300,Z1212,Z2205,Z3613⟩,⟨(R Z510 u66 66),Z1406,(R (R u112 Z2482 112) u128 128),Z3864⟩,⟨Z722,Z1764,(R Z2747 u119 119),Z4045⟩,⟨Z1039,(R Z1982 u55 55),(R (R (R Z3175 u109 109) u121 121) u126 126),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1087 18),Z2044,Z3325⟩,⟨Z362,(R u57 Z1242 57),(R u112 Z2255 112),Z3719⟩,⟨Z565,(R Z1496 u95 95),(R (R Z2641 u119 119) u123 123),Z3903⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z2859,Z4118⟩⟩,⟨⟨Z194,Z1135,(R u45 Z2077 45),Z3475⟩,⟨Z405,(R u82 Z1319 82),(R (R u45 Z2300 45) u61 61),Z3787⟩,⟨(R Z617 u92 92),Z1529,(R Z2673 u50 50),Z3938⟩,⟨Z949,Z1881,(R (R (R u57 Z2933 57) u59 59) u61 61),Z949⟩⟩,⟨⟨Z249,Z1184,(R u98 Z2161 98),Z3542⟩,⟨Z472,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 (R u112 Z2416 112) 127),Z3833⟩,⟨Z671,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2710,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z3091,(R u82 Z997 82)⟩⟩,⟨⟨Z310,Z1216,(R Z2219 u123 123),Z3617⟩,⟨Z521,Z1413,(R (R u112 Z2487 112) u128 128),Z3874⟩,⟨Z789,Z1777,(R Z2752 u119 119),Z4053⟩,⟨Z1051,Z1988,(R u62 (R Z3200 u61 61) 62),Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1108 82),(R u112 Z2051 112),Z3333⟩,⟨Z384,(R u57 Z1254 57),Z2259,Z3733⟩,⟨Z575,Z1501,(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R Z2883 u55 55),Z4153⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1154 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3495⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R u62 (R u45 Z2337 45) 62),Z3794⟩,⟨Z626,Z1540,Z2681,Z3946⟩,⟨Z960,(R (R Z1903 u97 97) u109 109),Z2965,Z960⟩⟩,⟨⟨Z276,Z1192,Z2179,Z3575⟩,⟨Z491,Z1397,(R u112 Z2465 112),Z3840⟩,⟨Z695,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2726 u55 55) u61 61),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z3096 u59 59),(R u82 Z1009 82)⟩⟩,⟨⟨Z330,Z1223,Z2223,Z3633⟩,⟨Z541,(R (R Z1471 u31 31) u61 61),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3879⟩,⟨Z814,Z1789,(R u62 Z2762 62),Z4061⟩,⟨Z1058,(R Z2008 u119 119),(R u127 Z3255 127),Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1070 u81 81),Z2017,(R u63 Z3269 63)⟩,⟨Z345,Z1228,Z2233,Z3644⟩,⟨Z554,Z1482,Z2604,Z3884⟩,⟨(R u112 Z819 112),(R Z1795 u97 97),Z2783,Z4075⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),(R u112 Z2057 112),Z3349⟩,⟨Z398,Z1273,(R u112 Z2267 112),Z3756⟩,⟨Z604,(R u62 Z1510 62),Z2654,Z3924⟩,⟨Z934,(R u98 Z1840 98),Z2904,Z4163⟩⟩,⟨⟨(R u65 Z231 65),Z1167,(R u34 Z2128 34),Z3517⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),(R u112 Z2370 112),Z3813⟩,⟨(R Z639 u15 15),Z1623,Z2693,Z3957⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),(R u62 Z2977 62),(R Z966 u81 81)⟩⟩,⟨⟨(R Z294 u66 66),Z1202,Z2198,Z3591⟩,⟨Z504,Z1402,(R u112 Z2474 112),Z3860⟩,⟨Z719,Z1746,Z2743,Z4035⟩,⟨Z1027,Z1965,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1077 18),Z2041,Z3318⟩,⟨(R Z351 u79 79),Z1235,Z2252,Z3688⟩,⟨(R Z561 u79 79),Z1493,(R (R Z2620 u55 55) u59 59),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u112 Z823 112),(R u34 Z1802 34),(R (R Z2801 u114 114) u126 126),Z4109⟩⟩,⟨⟨Z185,Z1129,(R u57 Z2067 57),Z3469⟩,⟨Z402,(R u18 Z1290 18),(R u45 Z2283 45),Z3774⟩,⟨(R Z614 u92 92),(R u62 Z1520 62),Z2665,Z3934⟩,⟨(R Z940 u17 17),(R u45 Z1866 45),(R (R Z2910 u119 119) u128 128),(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3538⟩,⟨(R u65 Z452 65),Z1381,(R u63 (R u45 Z2396 45) 63),Z3828⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1631 u31 31),(R Z2699 u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u18 Z981 18)⟩⟩,⟨⟨Z304,Z1213,Z2211,Z3614⟩,⟨Z512,Z1407,(R (R u112 Z2484 112) u128 128),Z3866⟩,⟨Z723,Z1765,(R Z2748 u119 119),Z4046⟩,⟨(R Z1044 u17 17),(R Z1983 u55 55),(R u62 Z3194 62),(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨Z113,(R u18 Z1089 18),(R u112 Z2045 112),Z3327⟩,⟨Z373,Z1247,(R u112 Z2256 112),Z3721⟩,⟨Z569,(R Z1497 u95 95),(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2872,Z4119⟩⟩,⟨⟨(R u1 Z205 1),Z1141,(R u57 Z2080 57),Z3488⟩,⟨Z406,(R u82 Z1322 82),(R (R u45 Z2302 45) u61 61),Z3789⟩,⟨Z618,Z1532,Z2678,(R (R Z3940 u15 15) u79 79)⟩,⟨Z950,Z1882,(R (R (R u57 Z2934 57) u59 59) u61 61),Z950⟩⟩,⟨⟨Z261,Z1187,(R u98 Z2163 98),Z3543⟩,⟨Z486,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u127 Z2425 127),Z3835⟩,⟨Z674,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2721 u55 55) u61 61),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R Z3092 u59 59),(R u82 Z999 82)⟩⟩,⟨⟨Z316,Z1217,(R Z2220 u123 123),Z3619⟩,⟨Z522,Z1447,Z2488,Z3875⟩,⟨Z791,Z1778,Z2753,Z4054⟩,⟨Z1052,Z1991,(R u62 (R Z3201 u61 61) 62),Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1109 82),(R u112 Z2052 112),Z3335⟩,⟨Z387,(R Z1256 u17 17),(R u112 Z2261 112),Z3735⟩,⟨Z584,Z1502,(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨Z917,(R u98 Z1836 98),(R Z2884 u55 55),Z4154⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1155 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3496⟩,⟨(R u65 Z434 65),(R Z1337 u92 92),(R u62 (R u45 Z2339 45) 62),Z3800⟩,⟨(R u45 Z627 45),(R Z1551 u126 126),Z2682,Z3949⟩,⟨Z961,(R (R Z1904 u97 97) u109 109),(R u62 (R u57 Z2966 57) 62),Z961⟩⟩,⟨⟨Z277,Z1196,(R Z2191 u59 59),Z3577⟩,⟨Z492,Z1398,(R u112 Z2466 112),Z3841⟩,⟨Z703,(R u98 Z1735 98),Z2733,Z4019⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z3111,(R u82 Z1012 82)⟩⟩,⟨⟨Z332,Z1224,Z2226,Z3635⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3880⟩,⟨Z815,Z1790,(R u62 Z2767 62),Z4063⟩,⟨Z1063,(R Z2009 u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
