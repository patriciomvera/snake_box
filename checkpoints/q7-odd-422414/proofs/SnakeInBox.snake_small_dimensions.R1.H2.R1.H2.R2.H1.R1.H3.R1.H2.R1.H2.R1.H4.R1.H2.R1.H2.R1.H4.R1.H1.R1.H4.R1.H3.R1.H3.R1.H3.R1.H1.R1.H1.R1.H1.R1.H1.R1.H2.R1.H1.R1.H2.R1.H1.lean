import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2499051 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351925076026) (lf 90119) (lf 90119)) (lf 15637749897) (lf 13758980237) (lf 13872528070710125068344)) (node (lf 1140973575) (lf 62126769446957) (lf 16443416787) (lf 3490079)) (node (lf 1677910035) (lf 100617260679318) (lf 1585337443753328720) (lf 3342673)) (node (lf 157232310435854) (lf 1630279) (lf 1126029114627145898) (lf 3408255))) (node (node (node (lf 13355786375) (lf 138552290541646) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 999913480378728646) (lf 16980599029)) (node (lf 783705509597364358) (lf 132504104607917) (lf 1540279456911376406) (lf 3440943)) (node (lf 118207768879239) (lf 66524816023593) (lf 128108608643271) (lf 3318163)) (node (lf 88521223381137) (lf 127008023044231) (lf 139104127639725) (lf 131951059927056))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417387) (lf 7583965201) (lf 8657969217)) (node (lf 114910844559497) (lf 32439284424723) (lf 5973401625) (lf 3277113)) (node (lf 972865490711134356) (lf 12953542829) (lf 13282196226605859799080) (lf 3342697)) (node (lf 56628540153895) (lf 14564335817) (lf 132506789224625) (lf 105563585773596))) (node (node (lf 11476885643) (lf 1360112928808026126) (lf 5704933395) (lf 3293449)) (node (lf 12013707411) (lf 1482931) (lf 1117012018828214424) (lf 3260741)) (node (lf 10478164982626875818004) (lf 1135009372759752860) (lf 58830516477995) (lf 3309941)) (node (lf 1035923583082487942) (lf 113263389532298) (lf 8121131061) (lf 105565330604086)))) (node (node (node (node (lf 1204363) (lf 1572928) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 15906480269) (lf 16712106200)) (node (lf 5301723147) (lf 91882494582086001678942224) (lf 14564368533) (lf 3227941)) (node (lf 47832447000599) (lf 12282282134) (lf 1859683) (lf 3342675)) (node (lf 4362346525) (lf 56630687948871) (lf 62129722712109) (lf 3539327))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 999913480378695822) (lf 1139548161054703836)) (node (lf 927837190347636870) (lf 132503030800529) (lf 119311441649815) (lf 3211569)) (node (lf 819738705199775878) (lf 1531963) (lf 127558852591782) (lf 3473761)) (node (lf 88521156264080) (lf 1646665) (lf 1135037413930401964) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 138554572243056) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 132505178595529) (lf 3195139)) (node (lf 7674638256168252850316) (lf 11289668611578937106450) (lf 5973286937) (lf 3506491)) (node (lf 1269787) (lf 16980074677) (lf 136904835915945) (lf 3244397)) (node (lf 56628540137479) (lf 14564270217) (lf 132506722107568) (lf 126454307012636))) (node (node (lf 9887797121270329483274) (lf 792729753094504590) (lf 14363033811) (lf 3490065)) (node (lf 12013756563) (lf 2007221) (lf 8389369933) (lf 3211591)) (node (lf 10537361557) (lf 1441222253865271344) (lf 1630361895557480490) (lf 3424633)) (node (lf 3288670247) (lf 5436448843) (lf 13724936103172250435636) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 1504246261309063238) (lf 16980598971)) (node (lf 81605370723237347941498886) (lf 132503030849709) (lf 9003002018649834406036) (lf 3162407)) (node (lf 3691175943) (lf 35737953558569) (lf 1917155) (lf 3490135)) (node (lf 270361) (lf 12027736550504451858438) (lf 68727060930605) (lf 100065222246416))) (node (node (node (lf 1122313) (lf 1917034) (lf 1122313) (lf 1122313)) (lf 1053937981860438154) (lf 5436465225) (lf 8658067577)) (node (lf 82209907429036952849072136) (lf 8855301943827497320592) (lf 999917878962176150) (lf 3309875)) (node (lf 48932092846103) (lf 172627285327898) (lf 62129454243913) (lf 3162467)) (node (lf 160532187676712) (lf 4899528713) (lf 62129722499121) (lf 1245208))) (node (node (lf 5033385995) (lf 1433647) (lf 132505178546321) (lf 3326211)) (node (lf 1543675923) (lf 837769598330101906) (lf 119311441764505) (lf 3440961)) (node (lf 3959644179) (lf 12953493661) (lf 132506789159081) (lf 3408241)) (node (lf 127005338443943) (lf 58829174317131) (lf 6644457523) (lf 138548935098396))) (node (node (lf 112710479093899) (lf 96218677297294) (lf 5973385299) (lf 3293467)) (node (lf 86321931657363) (lf 31339772796951) (lf 139103053717661) (lf 3293515)) (node (lf 14832345237) (lf 12953460897) (lf 130307900137643) (lf 3219847)) (node (lf 3825606697) (lf 7315529805) (lf 136355885252788) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 126457662455886) (lf 4764917767) (lf 4764917767)) (lf 10994736881380184383498) (lf 122609573945547) (lf 14020102025498824900700)) (node (lf 113809185431687) (lf 106114751783057) (lf 48934106488855) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 1612345848116297798) (lf 3195229)) (node (lf 2214830105) (lf 127008023060679) (lf 139104396091627) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 128658296356966) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 7583965261) (lf 8658034801)) (node (lf 114909770817679) (lf 32439284441139) (lf 1777753) (lf 3424567)) (node (lf 119307817394327) (lf 16845856939) (lf 66528037642313) (lf 3457383)) (node (lf 12081004712) (lf 14027399367) (lf 13577380161132188794928) (lf 136349643374616))) (node (node (lf 13624254603) (lf 25841409253391) (lf 1080978823360086160) (lf 3482023)) (node (lf 3422773267) (lf 3825639475) (lf 136903762026649) (lf 3547567)) (node (lf 102814874558603) (lf 16980123805) (lf 1117024664621220008) (lf 3391859)) (node (lf 127005875364007) (lf 129206509478091) (lf 203416228479026) (lf 1425454))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 7852499029) (lf 3359007)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 14967038159) (lf 3457359)) (node (lf 2214780943) (lf 1679561) (lf 1126029664987136202) (lf 3441021)) (node (lf 11342766217) (lf 7315496973) (lf 66528305946681) (lf 1523770))))) (node (node (node (node (node (lf 141838208024582) (lf 138550948364346) (lf 141838208024582) (lf 141838208024582)) (lf 1044931881915957384) (lf 14832771277) (lf 13872528070709319761976)) (node (lf 3154255887) (lf 35737416572945) (lf 14295916693) (lf 3522847)) (node (lf 1677910023) (lf 12282380454) (lf 1585337443753328672) (lf 3162451)) (node (lf 157231907782670) (lf 47834058006599) (lf 1941613) (lf 3441023))) (node (node (node (lf 10134610055) (lf 1753174) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 8191291231262545068174) (lf 16980599021)) (node (lf 927820697673220230) (lf 132503030833297) (lf 1540278906820018198) (lf 3457327)) (node (lf 118209782161559) (lf 66524816023577) (lf 128108608413863) (lf 3375457)) (node (lf 106113677893785) (lf 963883583378350214) (lf 139104396091597) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 101553901283135817486237712) (lf 1056833)) (node (lf 6493974569610265067656) (lf 3959873587) (lf 8120901717) (lf 3359035)) (node (lf 972861642219094152) (lf 12953542813) (lf 136905372803303) (lf 3391851)) (node (lf 30239724199943) (lf 15638077641) (lf 132506990739664) (lf 113260167282716))) (node (node (lf 13624369291) (lf 97318524510375) (lf 5839151123) (lf 3244301)) (node (lf 10403111059) (lf 12148170901) (lf 1810525) (lf 3293509)) (node (lf 10478164982626875817996) (lf 1135012671294636188) (lf 1630362445917470794) (lf 3342709)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 8389566549) (lf 113261912113206)))) (node (node (node (node (lf 9799024774) (lf 126456722931776) (lf 9799024774) (lf 9799024774)) (lf 58827831877675) (lf 8707854109071898132620) (lf 136905574121688)) (node (lf 3154239495) (lf 91882494649641645356941328) (lf 16443482325) (lf 3260709)) (node (lf 3691175955) (lf 100617260679318) (lf 7181492323) (lf 3359063)) (node (lf 270365) (lf 56630151012359) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 999912930287337614) (lf 3129472)) (node (lf 1187857) (lf 132504104607889) (lf 118211661586583) (lf 3244337)) (node (lf 963853893275631750) (lf 32439015923739) (lf 127008761233574) (lf 3490145)) (node (lf 105563922071704) (lf 5436416071) (lf 1135039063399170220) (lf 105563317338136))) (node (node (node (lf 2885804043) (lf 138555109113976) (lf 2885804043) (lf 2885804043)) (lf 1417357) (lf 114912858284177) (lf 3227907)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 8120901657) (lf 3522875)) (node (lf 1946378259) (lf 12550774941) (lf 128108608430249) (lf 3342701)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 1085497268139327664) (lf 128653330300956))) (node (node (lf 86321394720907) (lf 96768768688294) (lf 14228807826) (lf 3522833)) (node (lf 14161240211) (lf 16443154581) (lf 6241755165) (lf 3342663)) (node (lf 121506572230805) (lf 1441222253865271328) (lf 130307900334251) (lf 3449251)) (node (lf 3825541159) (lf 6241755211) (lf 139104933028053) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 1504246261309063182) (lf 16846250171)) (node (lf 96216999387275) (lf 106114751783081) (lf 1761367) (lf 3211559)) (node (lf 5838659591) (lf 35737953558553) (lf 1892455) (lf 3539287)) (node (lf 4362346513) (lf 118211393167559) (lf 68726792233005) (lf 102264245534736))) (node (node (node (lf 9740205152083657170950) (lf 1966192) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1053944578930204810) (lf 7583965263) (lf 8658067569)) (node (lf 88520417992841) (lf 8855301943827497287824) (lf 972895731106496662) (lf 3326259)) (node (lf 84122774184073) (lf 1414162721943142426) (lf 62129454243881) (lf 3309923)) (node (lf 1417385) (lf 5973352521) (lf 62129454063665) (lf 126454038577176))) (node (node (lf 5033517067) (lf 26941189349415) (lf 1080978823360118984) (lf 3350935)) (node (lf 1812127763) (lf 100067639189650) (lf 136903762043081) (lf 3473729)) (node (lf 3959644171) (lf 16980123829) (lf 136904835670185) (lf 3457393)) (node (lf 100616656707719) (lf 58829174300683) (lf 203417436569682) (lf 100067235512366))) (node (node (lf 95118293082253) (lf 1450033) (lf 6241820755) (lf 3326235)) (node (lf 99516071190675) (lf 31339772698647) (lf 139103053652125) (lf 3342667)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 138004481728715) (lf 3375485)) (node (lf 7046832169) (lf 5436448781) (lf 138554908508340) (lf 105565599039546)))) (node (node (node (node (lf 9597689991) (lf 128656685744206) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 114912858300559) (lf 1711438235534524524)) (node (lf 113811198713999) (lf 132504104607919) (lf 47834326425623) (lf 3309867)) (node (lf 100615582834835) (lf 35737953542169) (lf 1612345848116297766) (lf 3244381)) (node (lf 2214830097) (lf 127008023109831) (lf 132507057873101) (lf 1179664))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 5436448785) (lf 1056889)) (node (lf 114910844559501) (lf 3691421747) (lf 5973401685) (lf 3506487)) (node (lf 119307280507017) (lf 16845856923) (lf 66528037642281) (lf 3178857)) (node (lf 1368103) (lf 14564270279) (lf 13577380161131920359472) (lf 138548666662936))) (node (node (lf 10403045515) (lf 1360113478899417126) (lf 1080978823225868432) (lf 3514795)) (node (lf 5570256915) (lf 7852171315) (lf 136903761928345) (lf 3178821)) (node (lf 85772310036618) (lf 16980025501) (lf 1925227) (lf 3424627)) (node (lf 127005338427527) (lf 113813212455051) (lf 2007157) (lf 131953073193006))) (node (node (lf 918828892453707914) (lf 62126769446959) (lf 7852433429) (lf 3408159)) (node (lf 117110136316053) (lf 1396146674501730326) (lf 14967029966) (lf 3490127)) (node (lf 1812127759) (lf 1745097) (lf 1126029664987136170) (lf 3539325)) (node (lf 15637749927) (lf 14027432139) (lf 66527500640313) (lf 126456320278586))))) (node (node (node (node (node (lf 1138823) (lf 113262583201856) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 15906513101) (lf 136905574121688)) (node (lf 5301739535) (lf 62126769446953) (lf 14832836821) (lf 3178789)) (node (lf 3691192343) (lf 12282380438) (lf 1585337443753263136) (lf 3277139)) (node (lf 1318945) (lf 56630151028807) (lf 68727060930667) (lf 3473791))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 936862535504150670) (lf 16980549869)) (node (lf 927837190414786698) (lf 106114751733905) (lf 119311441748119) (lf 3506479)) (node (lf 118209782145171) (lf 94300641405253634983526424) (lf 127558852821190) (lf 3408225)) (node (lf 106113677893777) (lf 1035941177416278150) (lf 139104396091565) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 138554169589866) (lf 1006739467) (lf 1006739467)) (lf 1450157) (lf 132505178595533) (lf 3162371)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 5973385241) (lf 3391803)) (node (lf 972865490711134344) (lf 16980123835) (lf 132506789404841) (lf 3457387)) (node (lf 56628540203047) (lf 14027399305) (lf 132506990739632) (lf 117658213859356))) (node (node (lf 13624500363) (lf 97318524510351) (lf 1522263958689046546) (lf 3244303)) (node (lf 12013723795) (lf 16443154611) (lf 8389369941) (lf 3342661)) (node (lf 88521223397525) (lf 1581121) (lf 1630362445917470762) (lf 3252619)) (node (lf 1035927981531652230) (lf 128656686538890) (lf 8389566517) (lf 117659958689846)))) (node (node (node (node (lf 1105927) (lf 128655746220096) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 1695823) (lf 16712007896)) (node (lf 5301723143) (lf 106114751783085) (lf 14832803989) (lf 3309861)) (node (lf 5838659603) (lf 35737953558581) (lf 194620672491619) (lf 3408215)) (node (lf 2214797329) (lf 56630687883271) (lf 68726792478765) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 837765199746654346) (lf 1712209) (lf 2056415)) (node (lf 44533509398543) (lf 8855301943827497320616) (lf 122609976533143) (lf 3162419)) (node (lf 963870385950048390) (lf 172627285393450) (lf 1908841) (lf 3514795)) (node (lf 105563922071696) (lf 5973286983) (lf 1974385) (lf 113259898847256))) (node (node (lf 5033287691) (lf 1941677) (lf 132505178595473) (lf 3260675)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 1946378251) (lf 16980074669) (lf 136905372803273) (lf 3285391)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 7852548147) (lf 131951865233436))) (node (node (lf 95117487743115) (lf 96768768688270) (lf 14363025554) (lf 3211543)) (node (lf 14161436819) (lf 1499191) (lf 8389369885) (lf 3162443)) (node (lf 10805813397) (lf 1441222253865205792) (lf 138004616011979) (lf 3539321)) (node (lf 2751782921) (lf 7315497035) (lf 139104933028021) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 117661569302606) (lf 4764852231) (lf 4764852231)) (lf 10994520702001000833034) (lf 1504246261309030414) (lf 138555311341754)) (node (lf 113809185431691) (lf 97318524493969) (lf 48934106587207) (lf 3309863)) (node (lf 5838921751) (lf 66524816023607) (lf 57731273482279) (lf 3178841)) (node (lf 270353) (lf 127007486189767) (lf 13429734148749316948012) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 2031736) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 5436465169) (lf 1056893)) (node (lf 97316511015049) (lf 8855301943827363070096) (lf 999917878962077846) (lf 3424565)) (node (lf 119307280507029) (lf 12550824107) (lf 66527500755017) (lf 3342691)) (node (lf 1482921) (lf 7047094345) (lf 13577380161132188991568) (lf 128653061865496))) (node (node (lf 9597722763) (lf 26941189349391) (lf 941365585509941392) (lf 3416479)) (node (lf 3422740499) (lf 102266662445202) (lf 119311441666201) (lf 3506497)) (node (lf 10404224881745549475850) (lf 12953428125) (lf 1080992019110232232) (lf 3482023)) (node (lf 127005875314855) (lf 1486230763086635018) (lf 203417436569650) (lf 102266258800686))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 7852433491) (lf 3490077)) (node (lf 117108257235091) (lf 30239992635415) (lf 138553297895580) (lf 3359055)) (node (lf 2214813719) (lf 696397) (lf 138004481728683) (lf 3391869)) (node (lf 7046897705) (lf 7315628109) (lf 2039929) (lf 113262180548666)))) (node (node (node (node (lf 10134560903) (lf 131955220676686) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 122609573945487) (lf 1711438235534524508)) (node (lf 113811198697611) (lf 132503030849681) (lf 1540279456911474758) (lf 3359023)) (node (lf 118207768879251) (lf 66524816023605) (lf 1612345848116068390) (lf 3293533)) (node (lf 4362346525) (lf 118211393151111) (lf 132507057873069) (lf 126453501706256))) (node (node (node (lf 900803498022609030) (lf 136354877866086) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234829) (lf 7583965257) (lf 8658034753)) (node (lf 97317584773257) (lf 3959857203) (lf 5973401673) (lf 3522871)) (node (lf 119307280490633) (lf 1126002723126591642) (lf 13282160193960348811304) (lf 3211625)) (node (lf 30239724216359) (lf 15638012103) (lf 132507057856721) (lf 100066027552796))) (node (node (lf 11476787339) (lf 1360113478899417102) (lf 1728595) (lf 3547567)) (node (lf 5570453523) (lf 7852204085) (lf 1117012018962530504) (lf 3195205)) (node (lf 102264984453258) (lf 16979959965) (lf 59930565173291) (lf 3178869)) (node (lf 127005875298439) (lf 129206375243915) (lf 8389599349) (lf 136351119769646))) (node (node (lf 1171471) (lf 62125695688721) (lf 14564368595) (lf 3440927)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 6241853521) (lf 3539279)) (node (lf 157232310468630) (lf 1745101) (lf 1062978719843958954) (lf 3359103)) (node (lf 11879653513) (lf 14832738507) (lf 13872528070710125199448) (lf 128655343566906))))) (node (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 15906611405) (lf 16712106216)) (node (lf 3154239499) (lf 62126769446929) (lf 16443449557) (lf 3195173)) (node (lf 5838675991) (lf 100617260679318) (lf 1585337443484827680) (lf 3293523)) (node (lf 2214830105) (lf 56630687899719) (lf 62129722712141) (lf 3506559))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 999913480378728590) (lf 16980549853)) (node (lf 927837190414786694) (lf 132504104607913) (lf 122610110881943) (lf 3522863)) (node (lf 118209782145159) (lf 94300641436780481642561560) (lf 127558852821158) (lf 3440993)) (node (lf 106113677861009) (lf 1035945575462789254) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 2885787659) (lf 136355548954736) (lf 2885787659) (lf 2885787659)) (lf 11879686285) (lf 114912858316945) (lf 3187075)) (node (lf 7674638247921714299016) (lf 3959840787) (lf 8120901705) (lf 3440955)) (node (lf 972865490711117960) (lf 12550840477) (lf 136904835915977) (lf 3178861)) (node (lf 56628003266567) (lf 15638143177) (lf 132506990543024) (lf 1277980))) (node (node (lf 7453250302387237781643) (lf 97318524477583) (lf 118211795902611) (lf 3457297)) (node (lf 14161207443) (lf 1482901) (lf 6241820701) (lf 3162439)) (node (lf 86322065875085) (lf 35737953509409) (lf 1630362445917274154) (lf 3375481)) (node (lf 1384489) (lf 1679437) (lf 68727597867061) (lf 1490998)))) (node (node (node (node (lf 2617319431) (lf 131954281152576) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 43435743043599) (lf 16980599019)) (node (lf 5301985295) (lf 97318524526737) (lf 16443416725) (lf 3326245)) (node (lf 47832446984211) (lf 66524279136309) (lf 1884387) (lf 3424599)) (node (lf 4362346521) (lf 12027664488512367419398) (lf 68727060930637) (lf 95667175669776))) (node (node (node (lf 7305658333200028598407) (lf 1884262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430763) (lf 5436465229) (lf 2048222)) (node (lf 82209907429036952849072140) (lf 8855234388183685070992) (lf 999917878962176198) (lf 3277107)) (node (lf 1253401) (lf 172627285393434) (lf 66528037642343) (lf 3539297)) (node (lf 105563922038928) (lf 7047028807) (lf 62129722695729) (lf 117657945423896))) (node (node (lf 2885902347) (lf 15906218125) (lf 132505178579089) (lf 3293443)) (node (lf 1204243) (lf 102816619585683) (lf 136903762043093) (lf 3375425)) (node (lf 3959660571) (lf 16980074653) (lf 136905372803241) (lf 3375473)) (node (lf 100617059377319) (lf 1663051) (lf 7852417075) (lf 136349911810076))) (node (node (lf 112709673787531) (lf 96768768655502) (lf 1744981) (lf 3244315)) (node (lf 1220629) (lf 31339772796967) (lf 12839492372788570325020) (lf 3195211)) (node (lf 10537312397) (lf 11806492703664302850080) (lf 138004616011947) (lf 3187075)) (node (lf 7046766631) (lf 6241787981) (lf 136905641074869) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 1687630) (lf 2617434119) (lf 2617434119)) (lf 10994736874783114616842) (lf 1504245711217672206) (lf 2072701)) (node (lf 96216999387271) (lf 132503030849705) (lf 48934106587159) (lf 3162411)) (node (lf 47832446984199) (lf 66524279136297) (lf 57731273252903) (lf 3211609)) (node (lf 532513) (lf 113812943986823) (lf 13429788193594314162220) (lf 113259361976336))) (node (node (node (lf 92919001325703) (lf 2064508) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 62127843434513) (lf 8658067521)) (node (lf 114908697059465) (lf 1466419) (lf 999917328870719638) (lf 3359031)) (node (lf 88520954929289) (lf 16845856947) (lf 66527500754985) (lf 3424615)) (node (lf 1482925) (lf 7047159881) (lf 13577380161132188991536) (lf 131951596797976))) (node (node (lf 10403029131) (lf 26941189316623) (lf 1080978823360118928) (lf 3449251)) (node (lf 5570224147) (lf 1482805) (lf 136903762043033) (lf 3522881)) (node (lf 102814874558611) (lf 16980123821) (lf 1117020816129196200) (lf 3506545)) (node (lf 100617059360903) (lf 1486246156249423882) (lf 203417436438578) (lf 105564793733166))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 6241853525) (lf 3522845)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 138553297830044) (lf 3440975)) (node (lf 2214813711) (lf 178126521466952) (lf 138004481532075) (lf 3416479)) (node (lf 11879653543) (lf 6241755149) (lf 66528306077753) (lf 117660227125306)))) (node (node (node (node (lf 11208302727) (lf 136353267253326) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 122609439694991) (lf 1711438235534458972)) (node (lf 113811198697607) (lf 106114751766673) (lf 1540279456911474710) (lf 3408175)) (node (lf 100615582834823) (lf 35737953443865) (lf 1612345298024710182) (lf 3342685)) (node (lf 2214797329) (lf 127007486173319) (lf 139104127639757) (lf 128652524994576))) (node (node (node (lf 900812294115631238) (lf 138553901154406) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 5436416017) (lf 1056881)) (node (lf 114909770817673) (lf 3557187603) (lf 8120901719) (lf 3211577)) (node (lf 720660063086346376) (lf 12953542837) (lf 13282196222757367775272) (lf 3309929)) (node (lf 56628003282983) (lf 13490512009) (lf 132507057856689) (lf 102265050841116))) (node (node (lf 13624270987) (lf 1360113478899384334) (lf 5839167571) (lf 3383707)) (node (lf 10403094675) (lf 11363716797751741530132) (lf 977398781112287384) (lf 3227973)) (node (lf 1286173) (lf 1135012671697354924) (lf 59930564976683) (lf 3277173)) (node (lf 819750800968704134) (lf 129206509461643) (lf 8121131093) (lf 102266795671606))) (node (node (lf 1140973579) (lf 35737416605713) (lf 14832804051) (lf 3473695)) (node (lf 1237015) (lf 100617327796375) (lf 6241853473) (lf 3260753)) (node (lf 157232310468622) (lf 14228750536) (lf 1126029664986939562) (lf 3383707)) (node (lf 15637815465) (lf 15906480331) (lf 13872528070710125199416) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5e13e82870fad 0x1f5c3c7827b0f29 0x1f5e21984108f1f 0x109a426c3c106fd) (w 0x19e2427c42b0772 0x214636786798efe 0x1b3a429c4cb0f65 0x132c3db48558efe)) (q (w 0x197436b4857908e 0x214e429883c8daf 0x1b4442cc76b0ed1 0x21761e084e090b7) (w 0x1a7242fc4d506fd 0x1dac393469d8efe 0x65c28347278ed2 0x218629785fc8ed3))) (q (q (w 0x604431c6790e45 0x197c3be862a90cb 0x219e3bf87668cbf 0x1df2434c77f0e45) (w 0x18ac391886b8efe 0x1b0a437c50710db 0x11043ce46c38efe 0x196439c48719076)) (q (w 0x1d9a439c51f0e73 0x21d6315886b90d6 0x1562433c8670d6d 0x8c214487783f6) (w 0x21ee1fd884c90f3 0x1dfc3a7487d8852 0x112c1bf487f8efa 0x19743414881888e)))) (q (q (q (w 0x19a639686689107 0x96a442c22704e1 0x75c1844887838a 0x1d3a445c11f1113) (w 0x1e1c315488d8d3a 0x18ac32e8788911f 0x1d5433f46838d06 0xe0421448918d46)) (q (w 0x225608d83049127 0x10aa44bc0ff0609 0x7543f6487d90fa 0x83c12e48999076) (w 0x17ee2fd85ba9137 0x1c8c3a7836f0a0e 0xe6c417489d8d9e 0x1dbc356489f9046))) (q (q (w 0x228618a82f68d5b 0x228e1de85230aad 0x22961dc83c10969 0x229e016839903c1) (w 0x1b3a448c89102fd 0x16642e148a98d86 0x21ee23e887a9157 0x1832456c1d90a4d)) (q (w 0x21440c048af89ae 0x1ddc392485186da 0x1cb439548b18eea 0x1be245ac6d51167) (w 0x1cb437d46f98eaa 0x1ae245bc6a50df7 0x218c28246b98cae 0x22ee3bb86c49173))))) (q (q (q (q (w 0x190c40448bd8cf6 0x55c0ac800a917f 0x194c37248c18ff2 0x1082461c68f06ee) (w 0x1e0c31548c58736 0x217e268885e8f07 0x1a8a45ac8b506d9 0x1dfc35b48c78cb2)) (q (w 0x232642d86008d6f 0x1c2a387c76b0e1d 0x38c096470b8efe 0x1a8c3aa87849197) (w 0x233e12f88cd8c56 0x9b2353c65d0d4d 0xc5441548d1843a 0x1c8a469c8070fca))) (q (q (w 0x1ddc3ba48d58e16 0x196e32d868091af 0x1a1a46cc4d70c11 0x1afe0d886bf0ee2) (w 0xdda46dc28d0371 0x194c34748dd8db6 0x1d642eb46538362 0x1c36386868f8caa)) (q (w 0x236a46fc6110c5d 0x1a7439148db8526 0x89400548e184be 0x2396161832e91c7) (w 0x1c8c37ac77f0de9 0x239e39b851c8eff 0x23a620a86f90cfd 0x204232bc65711cd)))) (q (q (q (w 0x1fba473c6430c76 0x19fc0c048eb8c76 0x1a8e351865911db 0x10a4210805f0141) (w 0x23be17083028143 0x9c2478c1d911b6 0x21543be48f383b2 0x147242ac62b06da)) (q (w 0x1afc19248f58a5e 0x12340b580fc864b 0xb8c07e416b81be 0x23de112826c891b) (w 0x1a8c12f48f9813a 0x119e23384b08d47 0x155a47dc1fb0b91 0x23f62e385c50786))) (q (q (w 0x23fe0e7829304dd 0x1fec480c14f0f91 0x1e1e39687869207 0x1a0c0c046818d02) (w 0x18fc31d8846920b 0x46c1678304920f 0xf041e385c89213 0x196632c87529217)) (q (w 0x1d4e120824d0afd 0x116a486c4050b55 0xcc222dc37b06fa 0x9e41b7490f841e) (w 0x1d6e3b5875a9223 0x10a421583fb07c5 0x171420285a89227 0x177430e49158b92)))))) (q (q (q (q (q (w 0x195632a8775122f 0x1f9c48cc1c5105d 0x24763b386029237 0x191248fc6cf06d5) (w 0xc34289218ede 0x82410889238362 0x249e2ef8600924b 0x1d62494c4cb0c01)) (q (w 0x83c13047598eee 0x24b61e4803e9257 0x24be42183151019 0x191632386450005) (w 0x1d421dcc3b9074d 0x17742eb464791ae 0x10ac1dc84268ea3 0x24c611f82328773))) (q (q (w 0x1b1636287770d3d 0xd82499c2c305f1 0x1f7249ac1b3036a 0xdfa3eec801041e) (w 0x197436549378892 0x1b2e18c89288cbb 0x1dca494c1c50a3d 0x18c2c049398d86)) (q (w 0xc541b7406180c2 0x24f62cc857a9277 0x20cc29784410b75 0x1664314493f8f36) (w 0x250e24385f09283 0x9b23a2c7550e89 0x9b24a2c241048a 0xba42f8494783ee)))) (q (q (q (w 0x1ddc3a145f18c52 0x252622484288e87 0x9724a5c65d0659 0x1dbc381488d911a) (w 0x253629685188e07 0x2082376c76f0dd9 0xef4101494f8bba 0x9e43d04951877e)) (q (w 0x94413d87db8fb6 0x1f6e3c787da92a7 0xe924aac5850c3d 0x255e25b84b10776) (w 0x1cda4acc5850b71 0xe6c21547378ed6 0xa401684b692b7 0x257e242837e92bb))) (q (q (w 0x2586012802d0845 0x155a43dc87b0969 0x258e2e185c703fe 0xdfa4b2c48706fd) (w 0x12da4b3c4870792 0xadc1854969873a 0x25b610787f292d7 0xac615981b30561)) (q (w 0x2032159c52d0405 0x18324b7c80b0a16 0x231c12e49718a5a 0x25d6309857892e7) (w 0x187a4bbc27306e5 0x248436d49798ee6 0x248a36dc3770006 0x11aa15cc2b90582))))) (q (q (q (q (w 0x25ee25a892188fa 0x6c24bec027096e 0x121c31448c39186 0x25464a883a692ff) (w 0x260631a86431025 0x140a4c1c3bb0745 0xdf427b48b5916a 0x110428344f589ea)) (q (w 0x1d5e396875689ef 0x1f4c4c2c0830f21 0x261e083817c8fa7 0x5fa4c4c2cd0609) (w 0x21ac300498b917a 0x140a435c5dd0c56 0x18dc1b5498d90da 0x18f4464836a931f))) (q (q (w 0x14b42ed85fc9193 0x264e15385c49323 0x1024cac5850ac5 0x17224cbc021077e) (w 0x235428349998a86 0x14b42e448d58942 0x180c4cec2731337 0xdfa4cfc32306de)) (q (w 0x268648585c50b4e 0x5f24d1c8630a0d 0x6c02049a5829e 0x12da4d3c0cd0192) (w 0x9c24d4c4f90736 0x940504947928e 0x16c21340a18852 0x1a040bf49ab80c6)))) (q (q (q (w 0x15e2340c08f0c56 0x1caa4d6c3d90b3e 0x10f42da472b8eae 0x268c0be47578a62) (w 0x26c621985b4935f 0x26ce0ea85450a4d 0xdca4dac4310a0d 0x7dc0f049b7854a)) (q (w 0x18ac3c387109373 0x1e0431547878942 0x26f6276898c9377 0x1e024dfc1d30611) (w 0x18ac3bac7750eee 0x50a30cc6190eef 0x1b941bb40fb81f6 0x1df443485008dcb))) (q (q (w 0x1c4639687108efb 0x1dd631587750c3d 0x80a3c0c1150f0d 0x19743c44869807a) (w 0x270e31583331383 0x271639786d7131d 0x1e2435ec6d90d79 0x12c24e3c62b05f2)) (q (w 0x10824e4c4af0056 0xbf24e5c427004e 0xe9425749cd8d7a 0x272c1d349c99392) (w 0xe9c21249cb8842 0x21d443049cf89f2 0xc1401481e090eb 0x4540be49d18606))))))) (q (q (q (q (q (q (w 0x21fe43f862a93a7 0xc124eac52f0a31 0x152430649d781ce 0x1b7e36f837693b3) (w 0x1494293802d0745 0x149443b852a93b7 0x27762a1860490ef 0x15524efc3810965)) (q (w 0x176c30e49e183f6 0x1b8e371837693c7 0x1502393c7270bf9 0x7be28c851f03de) (w 0x18aa3bec77d0c55 0x45417c49c19382 0x27164e2850293cb 0x15ec2bc806507c1))) (q (q (w 0x27064e0832e93cf 0x17f23ebc3890fad 0xe6c25749e98a5a 0x27b62a185c293d7) (w 0x10524f7c08502fd 0xa418149f18702 0x23a40bf49f3860a 0x38424648e9810a)) (q (w 0x231627c88c4891b 0x21823edc3650fb5 0x190c3b448618c72 0x25a627c89688ed3) (w 0x26fa365c63b0d95 0x18fc27b49bf823e 0x22d632188b489ef 0x22724fac63710a9)))) (q (q (q (w 0x193c001489d8c7a 0x194632880028c9f 0xa324c6490005 0x1934001464b8c96) (w 0x193634281b08007 0x6c2342c6870361 0x1a2c0d846878d12 0x6c634681b08d13)) (q (w 0xdda16fc6b505bd 0x1b841bb468b8dba 0x1a363c4862a86ef 0xb7a315c7850c55) (w 0x1d5433342df8ed6 0x19d639686748ccf 0x19da335c6d90cd5 0x1dbc39846778db2))) (q (q (w 0x1b663b786e68d6b 0x1a5a348c76f0d21 0x1dc438c46978ede 0x1b863b886ee8dbb) (w 0x1a12324c7710c91 0x1dc434546858ee2 0x192e3b2864a8d17 0x1b7a343c7650d0d)) (q (w 0x1d3437f46df8eca 0xe3a680028dcf 0xdda344c74d0d11 0x1c8433043778e9a) (w 0x19c639086708cc3 0x1c1a377c7210de1 0x1c8438e46f18e42 0x193e390864e8dff))))) (q (q (q (q (w 0x19ca371c7210dc5 0x1b3435946738d9a 0x194636686508d67 0xda2366c1fb1145) (w 0x155c2e447078c6e 0x1c662d482490366 0x235c30d471d92c6 0x101c2e347219376)) (q (w 0x14d429b88c28e5b 0x1d3632f86ce8e63 0x258a3aac87f0b71 0x17c1f147658b46) (w 0x16a23b5c4290842 0x1dbe2e185c90492 0x604089810d0ca1 0x1e163a6836e8ee3))) (q (q (w 0xcc2323c6470c35 0x82c46147899316 0x1d562c287549147 0x27de09281270015) (w 0x27e6447865b02f9 0x18623a6c74d06d5 0xe9c21449fb8b0a 0x27e24fec05f000a)) (q (w 0x3fc25a49ff81fe 0x280e15b88969403 0x1d02502c5db0ba5 0x16644f34a078ca2) (w 0x128403e88929413 0x16442c788c29127 0xdcc12282ae8b1f 0x282e15b85d4855f)))) (q (q (q (w 0x241243fc87f0b69 0x5240be4a0d820e 0x28462ed8608941f 0x3b44eb4a138c3a) (w 0x285623584b693af 0x1df250bc3fd0af1 0x7d429e477d8866 0x286e32886ea9433)) (q (w 0x13c627884f306fd 0x25fa3a5c6530e95 0x28762f8897f890a 0x12d425780e708d5) (w 0x16563a48594943f 0x1492510c6130c5d 0xf0c2e24a238732 0x48c25a4a258b8e))) (q (q (w 0x28a60ea8308944f 0x28ae1f783eb0821 0x104402680110ca1 0x28643004a2d882a) (w 0xbc41644a198bfa 0x1b7c38d84ee945f 0x174c06e84648e37 0xd440dc4a318baa)) (q (w 0x28d615583729467 0x1341eb4a37834a 0x158a51cc4150822 0x1d022b1c3f507d6) (w 0x22c42814a3b8ca6 0x12340a14a3d8c3a 0x14ac1de8526947f 0xcf41a682309483)))))) (q (q (q (q (q (w 0xe861d084b48463 0x290e19e82e105a5 0x22aa522c8b902f9 0x2a523c3c1078e) (w 0x1872524c121023a 0xe6450f45f98bf2 0x8141964a4b86f6 0x1a1c34c8216949b)) (q (w 0x1a664368504842f 0x77a458c8b10c3d 0x293e2938525005a 0x29461cc84d30969) (w 0x2634529c4b90c11 0x118c08684a294ab 0x29662cd857894af 0xdfa52dc54d06fd))) (q (q (w 0x288a52ec4d3099e 0x49c1d04a238a8e 0x14941dd89da94bf 0x136c26c837e93b7) (w 0x298e2a1860c94c3 0x213624284031099 0x1822532c54d0c19 0x167c1bf4a678be6)) (q (w 0x29a62f686068b3f 0x7ba34ac64f0d29 0x1bca535c6e30e7e 0x28e4044808d0ca2) (w 0x29b61c48a57082a 0x29be3c1875b0ba5 0x1814538c52d0a39 0x120429184b294e7)))) (q (q (q (w 0x48c30686090612 0x29de22e84b294eb 0x18ba53cc2e90be5 0x153c3064a7b8c1e) (w 0x29fe01c814494fb 0xdfa540c10502f9 0xe6c2924a838b36 0x10841dd89ca950b)) (q (w 0x2a261ec837e950f 0x1aa2545c5ef0c11 0x12d2144c2890d0a 0x1822342c39d10f2) (w 0x25421546a98bd6 0x153c2a181e090f3 0x176416d85e8951b 0xa8c2e34a8f8ba6))) (q (q (w 0x13044c64a918b3a 0x2a562ed860a9527 0x2a5e0bf814d0ee1 0x287a54cc60f1281) (w 0x109a54dc37b0726 0xf6452c4a9d80ba 0x1ba634586e894b3 0xd5c54fc3530371)) (q (w 0xa0414286529543 0x14dc0e0851a9547 0x2a9608a81808383 0x1462553c3cf084d) (w 0x940ef4aa98702 0xff61fe895e9557 0x170a4afc52d0a51 0x150c4628aad87fe))))) (q (q (q (q (w 0xf642104aaf888a 0x24de22289369563 0x2ace1bc83d91395 0x1664523897f06fd) (w 0xde41be84dc92ff 0x2ad61c9876a89bb 0x171a38cc3ff0e31 0x2ab43b74ab7849a)) (q (w 0x1c6638c8962955b 0x15a255cc5451325 0x24844d44abb8426 0x3ac07189a8957b) (w 0x14941e38876957f 0x1c9e39385069583 0x2b0e1be85a30be1 0x77a562c42d10dd))) (q (q (w 0x16cc1b74ac783ee 0x216436785070c06 0x223c3c1865f1166 0x26be21689ae8b67) (w 0x2322395c72b0b75 0xadc18148c98bba 0xeec523876a9593 0x1acc3724acb86f2)) (q (w 0x17b43044acd8592 0x2b4653481b8959f 0x2b4e314884d0c09 0xbea56ac65d0661) (w 0x150c2924ad78d7a 0x2b6e327876095b3 0x1c92458c8b10a05 0x17ca32ac5030caa)))) (q (q (q (w 0x2b7e3038add890e 0x28f6276819b1479 0x2b861e381ff0ab1 0x2b8e01480e70015) (w 0x2712572c39d0969 0x1cbc28249c589da 0x2ba6113833c95cf 0x21f24f8c9f10969)) (q (w 0x25a41ce84b508fa 0x14e429d858e95d7 0x2bb62ee87ee8a77 0x2bbe0a881530ca1) (w 0x1872578c31d06d5 0x1932579c36b05ba 0xdaa57ac27504ee 0x9dc0d84af78636))) (q (q (w 0xb8419e4af984ea 0x941338ac695f7 0x27a62ee89e8958f 0x17f257ec29d04d9) (w 0xa441364aff8bba 0x251c0f182709603 0x2c1601682709607 0x24c6137893104e1)) (q (w 0x149a583c29d04dd 0xffc1f04b0983a2 0x223a1f0c5810af6 0xd545194b0b8c86) (w 0x2c3e0fd81e2961b 0x264588c0950015 0x2c560e8826a9627 0xd0458bc33f0371)))))))) (q (q (q (q (q (q (q (w 0x2c6e12285c69633 0x1e60b9824b00f1 0x255258ec5110a55 0x108a487c90f1272) (w 0x10a2211c39d0132 0x97a49cc39d0132 0x12d258fc6a70376 0x23f2571c4af15c6)) (q (w 0x2232590c1b30522 0x1152446c959041e 0xb841b14b2387f6 0x3940054b25848a) (w 0x21ee43d8428964f 0x290a594c58d0c35 0x7641844b2b844a 0x14ac0fd81de965b))) (q (q (w 0x11343cd45258a4a 0x9ec13c8833165f 0x2cce16182f69663 0xe744b4847d0969) (w 0x2cde15480ca966b 0x14aa362c6c50659 0xe6c2924b398736 0x2cee16a83048a4b)) (q (w 0x2cf618481e1036a 0x6fe0e381bf1245 0x16da59fc27d0f25 0x182429685db0c8e) (w 0x143c2be46478c1a 0x1ba6374838e9683 0x14425a1c6a704b5 0x21ec4d44b4587be)))) (q (q (q (w 0x12d243dc39b12b6 0xcb25a3c3c7077a 0x1a25a4c2f704a6 0x29e2034c64b0cc6) (w 0x9342d546278c4e 0x1b1636282608cc7 0x9e01280270a55 0x22961bc88a51569)) (q (w 0x2b2255ac27906d9 0x96c1968ac98376 0x25225a5c6a70cba 0xef42144949872e) (w 0x149a3b7c4490ede 0x10b44cd4b4d8a86 0x2d3e18689229337 0x2a0a5a8c39f1639))) (q (q (w 0x6ec4b54a839216 0x2d4e29181e092d7 0xe9a5aac50b1061 0xb8416a4b57877a) (w 0x2d6e1dd83a696b3 0x170a5aec50b0ba9 0xffc2c04b5f8a9a 0x20c3cb4b618af6)) (q (w 0xe2420a4b63811e 0x2d9e21b85ba96cb 0x127a5b4c08f1209 0x6543ca4b6b822a) (w 0x2dbe0c887b096db 0x2dc63fa814f0f85 0x2dce3ff814f0f99 0x15ea5bac4ed0a05))))) (q (q (q (q (w 0x65c5b64b778b3a 0x2de631985b496db 0x26c25bdc4330825 0x198c2bd49b18c7e) (w 0x195c37b466396c2 0x1bde4a5868c8caf 0x1a6a5bec08f1009 0xe7c0174b7f8c9e)) (q (w 0xe8e52083a2873f 0x2c825c0c3810a55 0x16842bd4b838b4a 0x11aa2d0c60f043e) (w 0x2e1625a83a506f6 0x2e1e21a84411039 0x2e125c4c59d11f9 0x132c3d34b859242))) (q (q (w 0x132c3d84b8b8f9e 0x3b416a4b8d906a 0x2e462888526971f 0x17125c9c6f50825) (w 0x75c1854b958b32 0xf8630983e0972f 0x2e663e384ed106d 0x1fa25cdc5dd0f49)) (q (w 0xa4c58b4b9d8a16 0x89c1f04b9f851a 0x2e86113858087c3 0x2e8e01381db04dd) (w 0x9ba5c8c6131721 0x2c9c5d2c0230052 0x2ea61848303174f 0x27825d5c21f16ed)))) (q (q (q (w 0x2eb63038609078e 0x121c1bd89e10c19 0x186a5d7cbad0be6 0x19840d84bb18c66) (w 0x115c1bc84588cc3 0x116623584b288af 0x9aa5d9c37d08a9 0x14125dac2430492)) (q (w 0x1741194bb78866 0x14bc2db4bb984de 0xb6406a8a2e9777 0x25061748940945f) (w 0x1a625dec5430b89 0x11441bf4bbf885a 0x287c00383a49783 0x161443f4bc388d6))) (q (q (w 0x83c2b2487f8c66 0x2f1e2a48526978b 0x57245bc8b704bd 0x18ec4254bc980c6) (w 0x21cc3154bcb8c6a 0x13043dc48738a16 0x132c3d74bcd897e 0x2f3e14983728f5f)) (q (w 0x9b25c7c2e5171d 0x2f461e185550b82 0x1ebe5e687af1055 0x27225e6c2e50605) (w 0x9aa5e9c4af077a 0x1204235405d80ba 0xc0c07282d497ab 0x1741374bd78612)))))) (q (q (q (q (q (w 0x181c2438a8280bb 0xc0a541c60d122a 0x9ba5eccbd7066e 0x10a25edc1ff03f6) (w 0x1dba5e8cb5717a2 0xf8c427476f86f2 0x153c48a484f86f2 0x2a060c38a8097bb)) (q (w 0x2f7e2508389105d 0x2f8625c860d0f5d 0x384246834305a1 0xa9c15081b885a3) (w 0x2f9602c807a97c7 0x6e25f3c5ef06fd 0x51a5f4c29f054a 0x23c3f14beb81ee))) (q (q (w 0x2fae5308bea97db 0x256a245c48b0c4d 0x69c4db462789f2 0x27ae27c89ea92b7) (w 0x25625f7c63706d9 0x13e449c49598c66 0x108e27c84229273 0x2cd25f8c44916bd)) (q (w 0x18c448b4b3589f2 0x2556319895497e7 0x25025fac21f1601 0x49c5cb49418c1e) (w 0xb4617182d0972f 0x2a6a342c4f90d09 0xf045654a9b89f2 0x2bc63188af09597)))) (q (q (q (w 0x25fa5dbc63f176d 0x18cc487497f8c1e 0x229627c88a4921f 0x2e2243dc4f910f5) (w 0x6cc5ee4b898366 0x21d631c887497bb 0x1df2435c63110d5 0x133c53a477d8c7e)) (q (w 0x2bce31b8af294eb 0x1c9a51ec6351479 0x18cc32347278c76 0x267e31e899e8c8f) (w 0x2960528005014d 0x2a6a053c63f0ead 0x18dc55a475789a6 0x2ad60048b2a9537))) (q (q (w 0x1bda575c4f915d5 0x18cc4464b2b8c6e 0x2f464a38bd0911b 0x1f525fbc18b0fa1) (w 0x2f6c0dc47d58d02 0x2fee285851a97f3 0x2ff60168523161d 0x1e925ffc24d0371)) (q (w 0x1f0a600c821086a 0x8ca601c78d086a 0x3016135805d0486 0x9ba2d4c3790b51) (w 0x9b2603c07d0376 0x14b448a4c098aee 0xb5400381e09817 0x303e1708bd9181b))))) (q (q (q (q (w 0x30464108389107d 0x23f2609c2e10609 0xc0260ac1d9039e 0x305e003802316b2) (w 0x2eb22abc5a90aad 0x3945ac45a983b2 0x306e18483031833 0x156260ec5a90611)) (q (w 0x212a2acc5271482 0x2f5a520c83f0a5e 0x6ec5fd4c1f83aa 0x15e4032822c9843) (w 0x28ec29f422d8af6 0x28ee0fb8bd68a7f 0x2a611c6150c5d 0xba43034c2583ae))) (q (q (w 0x30a65938302984f 0x30ae30382e50609 0x16ae2bd8b610b55 0xee21d1c3a30a55) (w 0x20b2616c00507be 0x11340d44c2f8bba 0x1026204807a9863 0x2fea619c09b018d)) (q (w 0x106c2bc4c358a5a 0x2b7c3064c378b8e 0x30e6091830495bf 0x17ca61dc2cb0371) (w 0x17744244c3d8902 0x310629785fe987f 0x310e0a6814b0ca1 0x1602622c1030ca1)))) (q (q (q (w 0xd2c61d4c4787be 0x30ea625c33d1893 0xc22626c29f054a 0x30ec1824c4f8056) (w 0x314e01481d318a3 0x182262acaa30dc9 0xc22242c5eb090a 0x183262bc0250046)) (q (w 0x17ca1e0c3c30782 0x75c13843c38596 0x316e122805c98b3 0x15ea071c0e30609) (w 0x30ea62ec5ab0492 0x75c62b830317b6 0x31862c1896298bf 0xc122abc5571229))) (q (q (w 0x7641814c63824a 0xc240ea8c3a98cb 0x1d3c4ac4c67860a 0x18c43bb8bf298d3) (w 0x31b62a78ade98d7 0x2b7a637c2931629 0x73c1844c718a92 0x31d627c881698e7)) (q (w 0x17142e485a308a9 0x31e6166830298ef 0x5fc63dc14f0f8d 0x24f6307893c98fb) (w 0xcbc107814f0f95 0x31f433d88bb065a 0x18944c94c7f8ff2 0x264e550854f0c0e))))))) (q (q (q (q (q (q (w 0x293a640c50b105d 0x18ec34c4c838a86 0x66c0cc878a990b 0x321e31d886e8337) (w 0x175459985f70a35 0x1a843ac86b90e6e 0x142c0e2825b0d3e 0x20d4417820f0586)) (q (w 0x17de41887f90fce 0x20f2350cb430d19 0x17225a1c7ef038a 0x23c4324c89889a) (w 0x18cc3154c8b976e 0x323e0478416991b 0x45417d4c918712 0x325613d836c9927))) (q (q (w 0x6c2160c2c105f9 0x2a64bc1eb05ba 0x23c3514c998242 0x2ef42a18a829937) (w 0x327e043864e993b 0x140c529c5db14a5 0x2dc01f4ca18c3a 0x1e3c40740b7878a)) (q (w 0x71441c43c592a6 0x1e3e12f889b0fd6 0x32406281fd0559 0x328e18a878492a7) (w 0x329612782490191 0x1b8a653c08302fd 0x177430d4ca989ca 0xa3c14a81b89957)))) (q (q (q (w 0x13a427286e4995b 0x26d626389b4995f 0xc22654c4e91951 0x32aa658c1dd023e) (w 0xc3c3294cb38b0a 0x73c0dc4cb5862e 0x32e61a481b8996f 0x1f45534cbb869a)) (q (w 0x32f6114826c954f 0x23da63ccc7917ad 0x1d142b248f78126 0x330604e826c997f) (w 0x330e26184c70b1d 0x2632662cc2f10e9 0x17e632f87730bf2 0xdac4da8653195e))) (q (q (w 0x331e32f872315e2 0x17e632f85f9123d 0x331e32f86cf198d 0x1912664c1a10195) (w 0x150c3034ccb82a6 0x2f1e0e88bc6999b 0x24122cac6870b29 0x2b543464ccf81fe)) (q (w 0x334614881b895ab 0x65c3a64cd3852e 0x270417889f899ab 0x336621a869899af) (w 0x6e266dc7c509da 0x1f41374cdd86aa 0x33860d1837299bf 0x236a671c2e906c1))))) (q (q (q (q (w 0x60a670cce106a2 0x1a6245ec331117a 0x18cc2208ce589da 0x33a6088864499cf) (w 0x34400883b30db5 0x18741f9804508f6 0x5fc0be85030a0a 0x22cc3b9816302c2)) (q (w 0x1b2436186750cb6 0x18d40a784ed065e 0x3462a28b94808b 0x31520b0cbbf0b91) (w 0x130c37243f38872 0x4fc00f892c88f7 0x2c3a33ac2e70282 0x11d42f4492d804a))) (q (q (w 0x2c3e530860c8bd3 0x31562d18bbf8a9e 0x2632675c2c31381 0x110434c4ced8f5e) (w 0x19ec45d88e499df 0x33ce088818099e3 0x5440a986450116 0x2c2c66b8af50cb6)) (q (w 0x335e0cb8cd510aa 0x335e66b830d19a9 0x150267ac27b13e9 0x33de28d851f075e) (w 0x60267cc2c30089 0xaac6444cfb85e6 0x33f60bd82fc8557 0x4444914cff84c2)))) (q (q (q (w 0x5446654d018216 0x33a2681c64d1997 0x231c1304ce98216 0x70c0de82b89a0b) (w 0x1bda683c207041a 0x17a42ec4d09841e 0x1d8c28685e98baa 0x1ad632686530d6a)) (q (w 0x6c428685e10ba9 0x22c64f4d0b8e66 0x3436103825a993f 0x3352687c5990b8d) (w 0x32a457c4d118c86 0x34562a781b89a27 0x345e34587170999 0x171c2e485a714b5))) (q (q (w 0x2f062278bc094b7 0x83c1964d1994b6 0xaa415181b89a37 0x278e4f18a549a3b) (w 0xf5c1c284310821 0x3221c2c6f30dca 0x1745d3441180e6 0x2e9e0ec8b2d0606)) (q (w 0x347e5d682e5175d 0x267a690ca03065d 0x1745d44d23958a 0x349665b8bd69753) (w 0x2152693c11b0015 0x138c34c4d298c86 0x15541e386089a57 0x50a696ca690bda)))))) (q (q (q (q (q (w 0x6ec28e4d2f81fe 0x1d2e3a585969a63 0x15a2699c27b10a9 0x142c69ac9bb0e86) (w 0x241400b8cca9a6f 0x196c047826102fe 0x34e631588c7111e 0x33da69dc1cf17ad)) (q (w 0x34fe3298d3d8e82 0x2be24b8c9710b75 0x2a9c2b34d41993e 0x2a9e07b835e8acf) (w 0xc026a1c24512a5 0x19d617081b50cea 0x1a2541ca830b89 0x40c1fc8047047a))) (q (q (w 0x58c198861f0202 0x19dc32e88d7134a 0x53c39787251106 0xdcc1528aa0808f) (w 0x58e2ee87d080d3 0xdba11ec8a10fcd 0x1b3c5528507015a 0x1aec35b865b1166)) (q (w 0x20243f383151926 0xfe613781bb106a 0xfe233bc01f0285 0xa1c42a43f9830a) (w 0x6e45ed8915108e 0x9b4113821b068e 0x6141fc84bf1022 0x247a1fcc1ad1302)))) (q (q (q (w 0x1f9c18a8aa50cf2 0x1aee03e89811012 0xd1c6a2c34b0371 0x1aee35d88349a8f) (w 0xfe26a4c4bf1069 0x2a921fcc1850d76 0x24ea35dc6cf0cf2 0x1f9c35d880904f2)) (q (w 0x1f6441a80831302 0x5521fcc18507f2 0x274c5b5867301b6 0x13a421f86e500fe) (w 0x1804281850708f2 0x19e438588591166 0x1b3c36886d50d76 0x1f9c404831506de))) (q (q (w 0x20dc139815f0652 0x6141fc8d49106a 0x30ea1fcc1ad1302 0xc146398c4b0436) (w 0x5fc0c0814901fe 0x2ed462f46738c5a 0x2c2e385c903ae 0x13dc2838833085a)) (q (w 0x23e433986790e46 0x1b5c1b646739212 0x10b44f485c88d77 0x1db427b85071066) (w 0x1f6413c86bb0e5e 0x309413746738ce6 0x1f404187d911f2 0x242424984fb0ce6))))) (q (q (q (q (w 0x2ea2339c8351012 0x73c625470b83ae 0x2c112815900ba 0x215249dc62d0e16) (w 0x24ec3ec89e984f2 0x260433988131277 0x9cc42a46739212 0x20244c0867316d7)) (q (w 0x30960ac8c4a8ce7 0x204449d8b6b1021 0xfe44848673097e 0xfe64c08185035a) (w 0x1e6a339c6b7123d 0x151464443f987f2 0x1ef42768654923f 0x232249dc4bf062a))) (q (q (w 0x24ee4c0893b097e 0x18b419e824106c5 0x24ee49d883698bf 0x20d26a5c07d1209) (w 0x6141fc81a11276 0x1f0425f89bc9277 0x5526a6c8131022 0x187a337c64b0cde)) (q (w 0xc3457c86e307e2 0x61449d8d4c87e3 0x24ee1fc81a11302 0xcf433c80ff141d) (w 0xdb461d86cf060a 0x9b40e78273051e 0x2c112809304e2 0x24244c0862d1116)))) (q (q (q (w 0x353e3278af8941f 0x12fc5cc89811319 0x9d457983249aa3 0x3354367877304ee) (w 0x2604097865f13ea 0x13b450787d905da 0x6846a8884b0f9e 0x61449d8d4d030a)) (q (w 0xc961fc81a11302 0xfe64368b990a05 0xa1c0dc854f0fd9 0x235c650493b8f22) (w 0x283e33c87230cf6 0x278a650cca90361 0x2b43cd49e38eee 0xdb428387e7154a))) (q (q (w 0x2b632f86cf0e46 0x24ec11d830d1941 0x1dcc1b6861b03e2 0x18342ed865f0d9e) (w 0x2b425c84bd0c12 0x196c58540ad93c6 0x2b666a80ad1277 0x95c650c26f0fb1)) (q (w 0x3536139807d0376 0x2b26a8c0830f35 0x1722056c3470696 0x6840564d538a9e) (w 0x2b60c28981064a 0x32ba6aac1151209 0x355e2818507087e 0x1f9a6acc28306dd))))))))) (q (q (q (q (q (q (q (q (w 0x2b441b4d5b822a 0x251e04e8946815b 0x4e418481fb1891 0x2142624c6090c0e) (w 0x9ac3ec87db1aa2 0x7fc2a7830901fe 0xd2c19a8c3b03f6 0xb2c6248add0c1a)) (q (w 0x6e23edc1a1030a 0xd2c09c860d03f6 0x1f6c1828303068e 0x2b605683251302) (w 0x2be23edc08310a1 0x153c5414add861a 0x357613d88489893 0x278a6afc30d0c99))) (q (q (w 0x1f626b0c9811732 0x2343374d63928a 0x6146b04d658112 0x28f2056c325015a) (w 0x181c30685db0972 0x28f627687c6864b 0x358612682451779 0x23526b3cb990d31)) (q (w 0xe0e1c184bd0862 0xd8a056c0ad106d 0x13c13048d58596 0x2b605688089ad3) (w 0x24126b5c09f04e1 0x9e43ed4d6d8106 0x35be31a88368fb7 0x35c641a84bf1319)))) (q (q (q (w 0x35ce5cc8bcb030a 0x1f6408a8d511209 0x2f6c1924d758fce 0x283c552807d1632) (w 0x68c0c287c70f36 0x2e643f38837034e 0x6140d181a71aea 0x31261538c48864b)) (q (w 0xfa192cd6f0649 0xc946b94d778796 0x10cc3d043258346 0x30ea5c3cb870f2e) (w 0x20cc30683410a9e 0x141428184410972 0x69c0c2879b10da 0xba40dc4d738c6a))) (q (q (w 0x183430481fb1af3 0xc1418183410272 0x35ec6b988369af7 0xc9619281a31732) (w 0x241437d84990829 0x2b224cc88f10de 0x2e646b84325864a 0x6141928d739796)) (q (w 0x2a92056c0ad0346 0xc5441a43259a9a 0x35f65b4881e9af7 0x35fe2838435102d) (w 0x11342a782a90b91 0x360e147826c9b03 0x121c1e14d858436 0x361e2a18ccd0c1a))))) (q (q (q (q (w 0x41c6c4c08f0301 0xa540e7826e9b17 0x363e69988329b1b 0xd340dc4d918fb2) (w 0x6e46c08d909b27 0x25d26cac34d0692 0x274c3f349759512 0x6146ca88089513)) (q (w 0x3656056834f035a 0x113415185a50b8d 0x365e3ec8d331066 0x365c61d8d811b1d) (w 0x25d26c7c7d91012 0x8ac623459f8b3e 0x311e45f8d9492eb 0x293a467c1c5119d))) (q (q (w 0x311c4114d9583ee 0x13e44114c4789f2 0x45433982f89b2f 0x20d43f38809062a) (w 0xadc62388e7030a 0x1f644f4879a9b33 0x6140d088091b37 0x154402c89ce9b3b)) (q (w 0x144464480c71366 0x364421685990552 0x26fc005809510de 0x6141a68c3b0072) (w 0x154641a84bf059e 0x364421682a90b8d 0x15441a68c3b10de 0x2b40c28835097e)))) (q (q (q (w 0x36646ce81ad1012 0x24122a8cc4711ce 0xdba6cccca31a9a 0xc9636b8883064a) (w 0x1284301838112bd 0x20bc19287130eda 0x19cc64981bb038a 0x202408a84bf062a)) (q (w 0x614192c8350fce 0x1c4e62388e70fb2 0x1db60c281a11b35 0x9cc64481fb0605) (w 0x36441a488550372 0x20243b681ad069a 0x2b462388e7030a 0x13e441187130aa2))) (q (q (w 0x153c15485c48aa3 0x1db6219886e8e27 0x124c4afc55109f5 0x1c4e62a8712988f) (w 0x31563d183150f21 0x10bc2738a970dc9 0x1a34437898d1106 0x367649d817e952f)) (q (w 0xfc0108c3d0965 0x6cc0db81430796 0x13ec26b8609115e 0x55c0b284fb1932) (w 0x191a0abc1ad02b2 0x2084402881d04f6 0x16ec13d8b7c82cb 0x1ca437a8659082a)))))) (q (q (q (q (q (w 0x20cc2198bb70e46 0x50c06f80fc8797 0x3f2323c37b0076 0x59206fc0df091e) (w 0x208440d881d0b0a 0xf2c1c08b1c81fb 0x77c2e3855501fa 0x191c0a18035017e)) (q (w 0x1f640c28245049a 0x37c457852d0366 0x6dc0d084d70c12 0x10cc3958bb681fb) (w 0x77e0db82d282cb 0x914063842d1489 0x4dc0ad806d00b6 0x61407e80ff023a))) (q (q (w 0x12ca036c1a10292 0x2f42e385550a42 0x6dc3238143017e 0x3ac08e81a10366) (w 0x934031857b02b6 0x37c31682230ea6 0x182403681b70342 0x13ec5cc84d7115e)) (q (w 0x15440ab81a11302 0x37e1a581ac80db 0x3ae419827b02c9 0x202207ec48f0919) (w 0x4740ef40eb81d6 0xa8c2e380bf0286 0x1f640c28c7501d6 0x182407e88af0a5a)))) (q (q (q (w 0x13ec5cc81a109ae 0x317c12681a11302 0x154403680df0342 0x220c0bf406d836e) (w 0x37e3228746817f 0x5b41008d2f0fb5 0x4de0c282e90372 0x1e6a0abc3470371)) (q (w 0x22bc26b8609026e 0x154427d88090fb2 0x97a09bc06d1302 0x1a9c441891119f6) (w 0x1a340adc2790dae 0x4de09b81ac82cb 0x14b4075854f1af1 0x31d426b88af0c12))) (q (q (w 0x6844c084fb1732 0x15440c2806d026e 0x328c3f3406d8fb2 0x20243cd8279106a) (w 0x1b6a075c981030a 0x52c0a68111085e 0x22cc0bf81810a0a 0x1b5426184c70cf2)) (q (w 0x13b44e281378d9e 0x234c3e2808f131e 0x20543f2882d1056 0x4dc4c7416d900e) (w 0x20d43e38315138a 0x17e43f74137811e 0x31d44048837026e 0x6844c0816d1732))))) (q (q (q (q (w 0x15440c2806d01d6 0x1e5a036c7d9188e 0x56c57340eb82ca 0xeb468b4137886a) (w 0x105428383eb08ee 0x56c37e872f0826 0xd3c0d6415b886a 0x25c20b6c06d02cb)) (q (w 0x9ec1b686d30cb2 0x153c41988090866 0x31d41a681b9115e 0x61427d84d7159e) (w 0x1c4c5678d9283bf 0x18fc403880f09ae 0x11ea0efc1df0c86 0x14142818c43085e))) (q (q (w 0x19e4459817f136a 0x1b921e5c6cf0daa 0x335223dc4eb09ce 0x20d43f384e7862a) (w 0x5b40ef88e71012 0x311c2a887d900da 0x3e433b81e080db 0xc240fd84d714ea)) (q (w 0x18241e188af0246 0x13ec61c84d7035a 0x5960b2806d0aa2 0x29d40b6c52308b1) (w 0x3f40a1803503c2 0x22bc304830903f6 0x257c61c84d70246 0x1b448481650342)))) (q (q (q (w 0x77e58f830882cb 0xf2c34e801704bd 0x23c1b688510d9e 0x5c328847a8797) (w 0x97c4da80d3029a 0x19e434e88b302fe 0xdb442886cf0daa 0x6146cd4459811e)) (q (w 0x1486404816511ce 0x191e41a85f9106d 0x58233bcb9911ce 0xc1461d830903f6) (w 0x9cc13d8833069a 0x12ca0b0c7c70796 0x50c1bf83a50906 0x7ec2e4885f08a2))) (q (q (w 0xe44df830918ce 0xd3456183051876 0x1164139827b1066 0x584271862d0f8e) (w 0x5863ec88350246 0x15440c2867718ea 0x1b44af816511ce 0x1b640485210342)) (q (w 0x6140b2cd751045 0x53c4fc43cb917e 0x1f9c3e3811508a3 0x116641186430ff2) (w 0x1b40c283cb0342 0x71445b8b648797 0x2da45b889f88a43 0xc9619287d88aa3))))))) (q (q (q (q (q (q (w 0x77a1e5c3cb1011 0x2414346867781fe 0x2a5c25d86e48da7 0x10c4217865b0ee2) (w 0x1f5424c888f029a 0x1fe237ac7d9011e 0x9e4369471380da 0x1f64395cd510f36)) (q (w 0x1f6e13c879a8fab 0x1f961e581850fa9 0x283c15b88971349 0x1b0c69089a4900f) (w 0x53c1b686cf0cf2 0x22de15b89c08d87 0x20cc4cc8d8113a2 0x1f64139827b1662))) (q (q (w 0x1b0e3e3814f0d86 0xf2c0c287e50342 0x1b4a3f2c4fb0e26 0x12fc6ab48d38106) (w 0x20d43cd883715de 0x1b5433c88b302fe 0x21441b681130d9e 0x239e3cd8d5104f2)) (q (w 0x239c0d08b990c8d 0x83c56a4911830a 0x171c2cc883112bf 0x1f1c5988833029e) (w 0x21544b8c27b04e6 0x1c4c488872b0342 0xf2c41187d9030a 0x332c57a43cb8fca)))) (q (q (q (w 0xf2e1e584fa8e27 0x27cc09c8a8d0c19 0xf2a3f2c3050606 0x2c8a1e5c809117e) (w 0x16642bf8d0f144a 0x3ac3f149118c5a 0x3ae32184f916c6 0x9e44c0c9f5106d)) (q (w 0x190c0ad8136938b 0x1e6c09787e70bea 0x13e45b1849301d6 0x12cc0168b5281d7) (w 0x18241848b8f03f6 0x3ac0918c39115e 0x1c6a075c7d909ae 0x6ec18441378986))) (q (q (w 0x1da41fb813682b7 0x22cc05789b50a0a 0x4de21a86430cd2 0x185c09b86d506d9) (w 0x9e43218835138a 0x6140758c750f36 0x1b43ec84f916c6 0x3ae1e581ad02be)) (q (w 0x31f209bc08f18e9 0x6143fc81371276 0x6841e5806d0fb2 0x208a036c80901d6) (w 0x24ec0c080eb9ab6 0x1f643cd81970106 0x65c32186d2826f 0x4dc3cd808304f2))))) (q (q (q (q (w 0x190c6aa41378fb2 0x65c69441ad832e 0x65c32189e28797 0x65c3218d9087ef) (w 0xfdc41b46698b5a 0x36412a8cfe87ef 0xf2c35386bd0cde 0x65c321868d13f2)) (q (w 0x57c043808b0652 0x190c48287e7038a 0xa8c0ab46d5832e 0x20cc2268d811332) (w 0x3ac36a882f0cd2 0xa8c20846d58fb2 0xf2c56e8c928823 0x1da6321868d0d7a))) (q (q (w 0x327c3b48d4d10a9 0x65c32189f90296 0x1f9c3ec87c7022a 0x1f9c09b86d5035a) (w 0x366456b41ad9046 0x1b560cb86430d1a 0x208c0cb86430649 0xf2a0d6c4fb035a)) (q (w 0x55a192c83304f6 0xc942268d810822 0x36720abc7d900fa 0xc923b4c1970292) (w 0x9841028c4b1b02 0x1a9c07f83090376 0x190c316868d120a 0x1f640ab8769032e)))) (q (q (q (w 0x55c5cc83f682af 0x55e0368137035a 0x2742192cd810371 0x11346c089991b1e) (w 0x190c1e5883304e6 0x4dc0ab8669032e 0x7741cf4157835a 0xe7e01a811f0132)) (q (w 0x3121fbcc3b13a1 0x12e40b3886f085a 0x230401a8145027e 0x220c07f817f00fa) (w 0x65c321868d13f2 0x314a334c3290292 0x1da608f83090696 0x6cc62582210015))) (q (q (w 0xcd4181493b8c5a 0x30c20c81f700ce 0x2c0358095018a 0x1da449d81b90072) (w 0x106633483471212 0x65c5cc86430c8d 0x4fc244848c8c8f 0xd408f89f3028a)) (q (w 0x55c20c86468cd3 0x191e0368137035a 0x21bc6c8842d166d 0x65c3218835097e) (w 0xd3465c80391046 0x2424334800b012a 0x1b40ab86470832 0x6e209bc1ad026e)))))) (q (q (q (q (q (w 0xd1c3168c4b0442 0x4de09b84fa82af 0x171a0d6c2e50371 0x13ea20cca251646) (w 0x1c0ae4647881a 0x11342084669800a 0x65c3218d748823 0x111c6a180c88ed3)) (q (w 0x102a49dc07314c2 0xdfc5e48447194a 0xec07c80f102d6 0x1cc49d81450282) (w 0x5ae20886691196 0x140c271824d0815 0x1c8c0a084b914c2 0x5fc0ae867901e2))) (q (q (w 0x1f404a841f083a 0x65c321807302d6 0x5ae33488cb0292 0x574223809512a5) (w 0x514078816714c2 0x6e46c08039027e 0x59e33488cb02d6 0x190c0a480eb13f1)) (q (w 0x2f9c304416b832e 0x2fac530803b0823 0x24ee12280c89197 0x35724e2cb1300e6) (w 0x5cc271885513c6 0x65c32189c501e2 0x34ac0b949c580e6 0x283c07c837e941f)))) (q (q (q (w 0x2714216844b088e 0x271603981970c86 0x271422682a3156d 0x283e5898952938b) (w 0x1b43b489c506bd 0x29d63ec81371046 0x138c0b980751195 0xba407b864314aa)) (q (w 0x65c036876914ea 0x5445a747699046 0x9d413b808b010e 0x27d448289f919aa) (w 0x1fd43f18821022a 0x190c3ec816b0ed2 0x5ae09b8823032e 0x190c0b2835b02cd))) (q (q (w 0x154c0dc4167832e 0x183430485eb06fe 0x283a53aca610ed3 0x5ca53aca7500ea) (w 0x136c53084f100ea 0x3c40dc8039028e 0x2984354403994ea 0x13c6225844706fe)) (q (w 0xd6c27883250071 0x65c0b2816706ba 0x1b40b584fb0c86 0x2a9c0b94039826e) (w 0xe6323803882cb 0x59e0cb86430fa9 0x5020b5c0e91129 0x112c1bf80f913fe))))) (q (q (q (q (w 0x13c649d832594c2 0x324323c2731301 0x65c32184f1088e 0x254c223832489e3) (w 0x3332192c1970c86 0x6e401d89cf05d2 0xc942268d81018a 0x15c02d816709e2)) (q (w 0x19a40b5815d1792 0xe409b806d0292 0xc964e287d880af 0xd7a278c8cb06bd) (w 0xd7e08d830505c2 0x27443eac2e10371 0xd7c5078d8113da 0x111c03a8165080e))) (q (q (w 0x15c0b3832509e2 0x13ec01c813700da 0x2984567876880af 0x5960fd8bd680eb) (w 0x3fc4d743258c1a 0xb540ea8305139e 0x6e419284b917ae 0x16c5e486690292)) (q (w 0x6e21afc16b02ba 0x4d459d4407864a 0x26fc005807102e6 0x101e27984070372) (w 0x6e418481f9027d 0xd7c20380f10236 0xd7403a837906b6 0x15c27d81970c86)))) (q (q (q (w 0xe601c813700da 0x4dc01c819708b1 0x59c36187f880af 0x15c27d81970c86) (w 0x33fa01cc1370072 0x21c12b82550572 0x27e435386bd0116 0x65c321868d120a)) (q (w 0x15e13b8275022a 0x200408a83150da9 0x328c41a40758fbe 0x1f9c02b81970c86) (w 0x15e41187d900ea 0x2bfa03ac1971301 0x322432f852d0ece 0x12fc32188371066))) (q (q (w 0x20d403a827304f6 0x65c32187f911ce 0xd7e3ee884280eb 0x11e457c86ff09dd) (w 0xfbc2fe860305ba 0x263432f886f0ece 0x20cc0af8c890a5a 0xf2c139827b12e2)) (q (w 0x1f64321872b0c2e 0x1fe441a84bf032e 0x15c41187d900ea 0xe627d81370072) (w 0x153c457405798ea 0x33fc027866e80eb 0x278c17882f309da 0x42c088817f19aa)))))))) (q (q (q (q (q (q (q (w 0x241432d86a70d7a 0x65c3218b0b0d1a 0x32ea09bc08f0652 0x20cc09b883700ea) (w 0x9ec3ec80390fce 0x15e3ec80570796 0x7c247816d03c1 0x18240a2814103f6)) (q (w 0x48c1848909115e 0xe403684d700ae 0x190c2734057906a 0x46209bc0570fce) (w 0x233413041198cda 0x20dc1a7816082db 0x9d413b879b198e 0x65c32183cb13d2))) (q (q (w 0x4dc3ec85f509f2 0x15e01c805718ea 0x1fe43218cd70fb1 0x2d4c25941378fce) (w 0x5145c781fb003e 0x22bc61c86090612 0x20d426b81370246 0x58607b8140826f)) (q (w 0x15c01c806d026d 0x10541f483d680db 0x54c1078019082e 0x5fc3768d391996) (w 0xc7432d86fb15ea 0x33545b48b0b10aa 0x31d404781970c86 0x15c03687d90ff2)))) (q (q (q (w 0x8fc0dc40398072 0x1b6154891e80af 0x34ca09bc27911a5 0x280c0c1423f8c82) (w 0xf2e447865b1382 0x83c6848ac904c1 0x2a32203c68d0d4e 0x276c5314447803e)) (q (w 0x123e290883e88b3 0x2072273c94d0c19 0x1822278c81b0b0a 0xc5440f44f385d2) (w 0x12fc3e245218fc6 0x3e40a046698f9e 0x67442a466d89b2 0x904116419d8c86))) (q (q (w 0x2d22361c62d0af6 0x143c36146d58586 0x11662a184588d87 0xc9a01cc0391011) (w 0x135c53146bf8d7e 0x281c2a046ff88b2 0x1cae22f86da8a83 0xf4c1e88431038e)) (q (w 0x2d9452b8873093a 0x1be41c484bf1922 0xf463c1870f0c56 0x29da3b4c18b0f81) (w 0x9342e248958972 0x15e0ff80569197 0x21bc466c18b0f7d 0x2d8c5c384b90f1e))))) (q (q (q (q (w 0x9cc0ff82a50c1a 0x1a9c4c9837306b2 0x2dc23c7c7d90d1a 0x2d8c5c3817f0932) (w 0x220c0c281a3034e 0x1e3c55044998d1a 0xe44c988230932 0x7145fd44998fb2)) (q (w 0x1f9c417852d0f1f 0xd1424c88af1062 0x1f6401c87830e6e 0xdcc13985f68933) (w 0x234e63e87f88bef 0x6140d181a716c6 0xd1434688830bee 0x12663ec80390932))) (q (q (w 0x264c2fbc63f1065 0x242631d883491cf 0x126401c891f91ce 0x24ee1618d088933) (w 0x25363fd87e91072 0xb0c1308cfd1385 0x1a9c3c186b9041e 0x71441887f90d1a)) (q (w 0x29e24a6c94d0fce 0x254e306860709b2 0x7144b8cbfb1061 0x20bc3f387830e6e) (w 0x254e3ec89530a5a 0x20d441b8b99122d 0x254c1a1865f0ee6 0x1f6401c8499129a)))) (q (q (q (w 0x25361a081b8922f 0x126624c8d6f122d 0x1f64418893b0ff1 0x2fa41b949178fce) (w 0x26060d1835112a7 0x245c4d7c3450071 0x31ac6388834937f 0xd0441b8b990372)) (q (w 0x271601c8343067e 0x273e3cc8cdb1059 0x27124edccd90f35 0x245e24c8917137e) (w 0x211442089931085 0xe448f8916937f 0x2f2c37f8848923f 0x144448f86350c7e))) (q (q (w 0x31f224cc9170932 0x205c3e3808f0316 0x245e44186ff8ff2 0xa9c550491f8d1a) (w 0x6543c649c586e6 0x53c3c449e38316 0x2d8c40087cf0fba 0x6543c947dd8fb2)) (q (w 0x18fc31a884893ff 0x1fd444d881a940f 0x1ffc1078840941f 0x145c294883894eb) (w 0x16e42dd855f0a5a 0x104c20a838114ea 0x97c507825d0376 0x18ac3a786a70df2)))))) (q (q (q (q (q (w 0x253228bc65f0d1a 0x273c40a455f97ba 0x3004630861e929b 0x197c34c8773085a) (w 0xd4c51d8aa0939f 0x1bd43fb4a0f86e6 0x101c3fa86f58f7e 0x28fc61c4a778fb2)) (q (w 0x18ec3ee4a3f8246 0xdec4858a3f14ee 0x2f5c0fd81f918ee 0x69c5b189931062) (w 0xd643ec8a0f030a 0xe41ab83530372 0x101c37a47dd8932 0x1b4c3ec44078fb2))) (q (q (w 0x226c0a788908da7 0x1b4c31d88010f9e 0x264c41887dd04e6 0x69c5b1818506b2) (w 0xe43ec8499141e 0x61453b88308da7 0x1f6450781a716c6 0x1bd624c803906b2)) (q (w 0x1fe4397820f1295 0x38416a47dd8a0e 0x7e43ee84b90286 0x30e418482b70372) (w 0x20c45c386f50246 0x283c0c281a70da6 0xd4c1ab87d90932 0x2dcc3c446f58072)))) (q (q (q (w 0x1bd431f87ff14ea 0x6140d386d316c6 0xe424c8359141e 0x69c51a46d38fb2) (w 0x342420387f48deb 0x111c0a144078fb2 0x101c09184d70612 0x289422a837d091a)) (q (w 0x6e412685c70b8a 0x1f945ee82b705c2 0x6140d1883116c6 0xe424c86f506e6) (w 0x29da203c6d30fb2 0x12e451f4447830a 0x115401f87dd06fa 0x171c5128cb1085a))) (q (q (w 0xd840d9824d11fa 0x111c61c82b705c2 0x6143698831080e 0x1bd41b98b630346) (w 0x101e3ec80390932 0x53c15b898b0659 0x200c3e887e5041e 0x18ec31a8bcb137e)) (q (w 0x6140d18b63080e 0x16b436987d906e6 0x101e01c84990dea 0xdc433a812309f5) (w 0xa9c15086f50372 0x101e01c8499080e 0x206c3e5818b1935 0x115604787f4888f))))) (q (q (q (q (w 0x1a7c45d81770661 0x19d622a820f04b6 0x2dc45b9843312b1 0x196c3a78bf70306) (w 0x19d412f86a50d3a 0x1a960478b708ceb 0x96c34f88bb0662 0x19d43518455041e)) (q (w 0x6ec60980ff088e 0x9cc4c0836111de 0x1f640d38373048a 0x101c36980390932) (w 0x9cc5b18516888f 0x281c3ec81a306e6 0x83c3624455970e 0x145c59f87fe8a2f))) (q (q (w 0xc1418482b70376 0x1ffa33acb63199e 0x145c34e880318d2 0xc2415b81bb04be) (w 0x281c33a8ccf060a 0x278c4188b63170e 0x111c01c849908aa 0x101e3ec86d3080e)) (q (w 0x7ec18481231299 0xcfc2af81b91796 0xdcc1a080ad122a 0x111e37a834313c6) (w 0x115615082a7162d 0xe424c8345088e 0x26bc2034447880e 0x145e4db8b188933)))) (q (q (q (w 0x281c6b3455f834e 0xd0c2af89e3170e 0xe420384470932 0x1fc4666848e880f) (w 0x2c32223c6351796 0x1f6448f848f854e 0x208a24cc03906e6 0x2f2c60088d9088e)) (q (w 0xba413984990c6a 0x1bd45b1848f06c2 0x27141b982450fb2 0x33e43e144478072) (w 0x111c3fa87e31042 0x1bd41b9848f13c6 0xe2223c039138a 0x1a0c63e449980d2))) (q (q (w 0xd645b189e30ceb 0x33c40bf469d8ff2 0x18fc3ff87ed16e6 0x278c5b1869d0d3f) (w 0xd643ec84470932 0xd4448f44998072 0x233c41d469d940e 0x15fc2c185b90fda)) (q (w 0xf3c1c082050a52 0x1964209841504ba 0x1a3431586fb0d4e 0x2e1c5b1862d111e) (w 0x6e44db81ff03ee 0x9cc12284070d3a 0x281c01c87d906e6 0x269234ec499088e))))))) (q (q (q (q (q (q (w 0x65455246a38316 0x6e44db8b630f2e 0x196c35187c306a2 0x208a362c115111e) (w 0x1fd43f186c518ea 0xdcc1228a070d3a 0x126401c87d9088e 0x19fc0e28d04888f)) (q (w 0x15143f386ff105e 0x24445ca82051542 0x12663ec837116c6 0x18b42ce84190ea5) (w 0x68c48f87d88833 0x208a34ec039088e 0x150c1748c1111b2 0x1b1620c8a8306c2))) (q (q (w 0xec401982d70cc1 0x6e411c800f03da 0x2bc058825d04be 0x1b1413982a70542) (w 0x23a433f8667118e 0x30043e8814f02fe 0x2f2c40188210f4a 0x4bc24c869d0c6a)) (q (w 0x2d8c0d18185080e 0xe43ec8447034e 0xce13e8b66801f 0x68c0c2869f0d39) (w 0x1f6422381a716c6 0x247a007c00f0072 0x2ae44e740af920e 0x25e460041ed944a)))) (q (q (q (w 0x7b42c186990cbe 0x6142af8bcb1732 0xd0c19f81b91892 0x11541a2834106e6) (w 0xe20f6c039001e 0xcf211cc00f1632 0x51410284d105a2 0x9cc0fe825d027e)) (q (w 0x1e5a168c62d06e6 0x6ec15943b193b6 0x2c412f85bb0062 0xb441b883b104fa) (w 0x6040a4883301fe 0x220c335865902fe 0x141439787290d4e 0xd0c5038b8713c6))) (q (q (w 0x2e641a2895b16c6 0x8e41a181ed09f6 0x3c01c83450fb2 0x20b46738798801f) (w 0x6e2018c8290f8a 0x9140dc40b18832 0x2c617080b103db 0x1bd40588c3909f5)) (q (w 0x2c601c8407001e 0x91427d87d51871 0xcbc3fa4239801e 0x19ec37e88bb0826) (w 0x2fe5b1817f017e 0x2fc3918b9316e1 0x6145c38a070a0a 0x2e640d38b630346))))) (q (q (q (q (w 0x6e43a98357079e 0x13ec61c82b705c2 0x2c411c83730346 0x101c00787d90c5a) (w 0x2c601c8b190072 0x68c1b08b95015d 0x7dc0fd8373115e 0x101c27d81230612)) (q (w 0x1f6405881b3036a 0xdca057c039001e 0xdec51f40bf9476 0x2d842e4885f1646) (w 0xd1419a85ab0b02 0x7dc0fd81f90a1e 0x48c61c83091452 0xd0c4ad81b30c5a))) (q (q (w 0x3c05880af09f6 0x22f2007c039080e 0x83c08a814f0106 0x2c6220879a815f) (w 0x24120fcc4450b8d 0x278c27c8d5101d6 0x1f645868d6f0473 0xe40078aa10dea)) (q (w 0xb4655080388567 0x1a8a1d8cb0d0071 0x196c3fc87c701d6 0x13e45038407911e) (w 0x3c16883b10566 0x2b605688228567 0xace01c8b190565 0xd641d8c4f9080d)))) (q (q (q (w 0x3c01c89930bee 0x166406886c2880f 0x210c05787a281a3 0x18ec47588010f9e) (w 0x1f6415380d10762 0xe4159835912b6 0x101c00784f91046 0x2bc48383b0815f)) (q (w 0x3c01c8359080e 0x278c058886e815f 0xd1405740d19066 0x2b41b040af8072) (w 0xa9c1b981a3015b 0x21ba1d8c1b3036a 0x1e6c203c1950882 0x7fc30684b91066))) (q (q (w 0x281c4ad81a306e6 0x106450382388833 0x8e64ad84f90762 0x20d43cd84bf080d) (w 0x8e450388231066 0x1f6400784f90762 0x2bc01c82b312b6 0x35440a783ca815f)) (q (w 0xd141ac87f90f8e 0x2bc4c987d91212 0x8e601c82d112b6 0xace27b886318f9) (w 0x1fe4419879b1aa2 0x278c0da83250972 0xec64ad8359068a 0x1e6c6a884bf0565)))))) (q (q (q (q (q (w 0x278c3fc8833106a 0xd644ad83b1068a 0x8e401c80af05a2 0x3c27c88230fb2) (w 0xace4f18d728473 0x2c34168c18b0f8d 0x1121e5c0390763 0x1fe43e38837100e)) (q (w 0x2c345cc83cb080f 0x2c6411c8039015e 0x35c441143cb8072 0x13e45868b9905a2) (w 0xf2c00782390072 0x68c1a180be8797 0x7fc56f4419836a 0x2b41b94447836a))) (q (q (w 0x2b60d981b5088e 0x13e4056895b0565 0x13e41e584191046 0x3c11c8039015e) (w 0x1eaa007c2391ade 0x1fe201cc1970322 0x1ec2056c7c708a2 0xd1441180ad020e)) (q (w 0xd6427c8251001e 0x6440c587a6815b 0x3c1ac80ad015f 0x1722056c80904a2) (w 0x132c40f416582ca 0x245c39742398f5a 0x20cc21985070567 0x106621988328797)))) (q (q (q (w 0x20cc0b2c2a702c9 0x1c8c283842d0866 0xd1463a86ff0cf2 0x2e3427d8aa106a6) (w 0x2702228c251001e 0xadc1e587f516e2 0xc9425c84a7060a 0x264c1a283531542)) (q (w 0x3c05784fb08a2 0x132c400432584a2 0x1e8c265878a8797 0x140c2828239086a) (w 0x20241ac832488a3 0x67c3c640ad815a 0x212a0cdc19b0f4e 0x1ea2192c7bb0996))) (q (q (w 0x362c3dd43cb8796 0x220c6cb86fe88ab 0x12665cc85030e5e 0x9440078a3d08a9) (w 0x198627687ce88ab 0x208222ac68308a9 0x115622a87c309da 0x199e42484ed0f99)) (q (w 0x20ca203cb99080d 0x212a335c79b09ee 0x21b433546618cc2 0x182425384fa8d3b) (w 0x1a7e17082e9060a 0x101e0dc8355080d 0x1154281469f8d3e 0x9440078b8d0932))))) (q (q (q (q (w 0x12661a8845590da 0x12640dc835508a9 0x2e6452a44558d3e 0xba45cc8ced0933) (w 0x13e4128800f06a2 0x30c42e3469f88aa 0x101e34f84068d87 0x1ebc0dc835507f1)) (q (w 0x115427c869f080e 0xfe658c8251001e 0x3c1fc8b0d015d 0xa9c6a943f984a2) (w 0x11560d28372880f 0x10b4203469f854a 0x2b7a203c5070cd6 0x3fc18486c583f6))) (q (q (w 0x1a7c5b181b50302 0x1a7c203872f1106 0xcc419440787f2 0x23b432c88170f36) (w 0x7ec2a7830901fe 0x101c25c860d0a5a 0xce1fc869f16c6 0xd0c1fc81b502c9)) (q (w 0xcc5c68507085a 0x1a7c3358251001e 0x3c0198b8d07f2 0x208a019c86d04a2) (w 0x3c6a887b1141a 0x1a7c01984f904a2 0x347c184403387f2 0x101e6338d1e82cb)))) (q (q (q (w 0x322c07f8309060a 0x205c5cc8c491066 0x6cc0da803306c2 0x2a4c411466b87f2) (w 0x2e64128800f0f62 0x19ae019866b09f2 0x20d4369cbf3106d 0x2e64281872511ae)) (q (w 0x3c5c6866b0066 0x215a019c66b04a2 0x140c28282390866 0x6540c8878a8cd7) (w 0xcc057869f0dfb 0xce128800f07f2 0x1e6c5b1827d04bd 0x13c441043f99066))) (q (q (w 0x1eb40cc87c289e3 0x1edc0cc87cc8e53 0x18720ccc7290efa 0x1ca6416882b185e) (w 0xce05680331011 0x1e0c482870f1125 0x644056c86f085a 0x41c5b48817020e)) (q (w 0xba456f477d8322 0x1df23c4cccd0a86 0x1df626083650066 0x2e62116c5990459) (w 0x1f2e4c687978686 0x1fdc02283550f89 0x255a3eec1b9105a 0x1f9618484b7005a)))))))))) (q (q (q (q (w 0x1a960c086a502f9 0x205441487af0ed9 0x110413e888c900f 0x92c06348638106) (w 0xacc335486d853e 0x2e346bf42b39732 0x2d8c432866b8f36 0xa8615088ca90cb)) (q (w 0x223615284551269 0x602448cac10969 0xd440d448939aa2 0x6442a8489b855e) (w 0x297430648bd961a 0x23a62a18aaf1197 0xabc44d8cdd0351 0x2c1ef8627012a))) (q (q (w 0x208c63188bd11d2 0x9444e8877d025e 0xd94019862e9137 0x23ae254860c917b) (w 0x243a476c54315b2 0x22f2487c4ed029e 0xa444d89118c2a 0x226e60c80ff0606)) (q (w 0x19e43918b8d0a05 0x28dc0478b990302 0x6440978865102e 0x6045c689a2922f) (w 0x189c462807d085a 0x11524a5c00b07be 0x245c64d82b304e6 0x6ec4a58865102e)))) (q (q (q (w 0x494128830313a2 0x3fc44d8823024e 0x115609781910efa 0xace0dc83550565) (w 0x2a22ac4551221 0x226e213886587be 0x39417f88ef05a9 0x150c56f445588aa)) (q (w 0x245e1708c0f1223 0x252e18282510c5e 0x148c41184cf1429 0xb941668c2b0c12) (w 0x1f124a6c3050612 0x12dc41687f7008a 0xb54291835501da 0x347c4a68adf0372))) (q (q (w 0xc1415b83091296 0x25366158ade9297 0x252a4bcc00716b1 0x1bfa4a5c3650066) (w 0x19ac3978883161a 0x12da335c191025e 0x1f7415080ed0d9a 0xcc17081b905aa)) (w 0x6443be894b06ca 0x115418282b70612 0xd9b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,14966702233),(19,127008760782983),(24,76171182036733110419898400),(25,1004403330808021039),(28,12886147105),(34,562982392370036765),(35,7160007540521423046600450294095888),(43,128105185681579),(46,96768768655499),(48,1126029114626760843),(52,139101174235281),(54,1085494517682217105),(58,1121528812796190873),(60,544755278406032920444406988938),(80,67103057766500568564818064),(82,113261375783055),(83,1657386792527913033),(86,67103020517167571604340758),(87,10470228001),(88,9664602193),(91,941344690694856838),(95,7121280982599972757664),(104,1080949682140610648),(111,200662080110598),(113,100617260589203),(117,14362787863),(125,7969952806079227412616),(126,134702188167317),(140,118477903405421912725274630),(155,6752084827467281596433),(171,67404514350050245185061003),(173,12282150951),(176,7969808679346547925142),(177,1134992876125462556),(178,76171514195260712051695766),(179,100616992063553),(181,100615717068947),(182,576486593645559822),(204,72543149938081229745881121),(205,85772108693537),(206,4362469405),(214,134702188298408),(216,222104838832168),(223,31131758528153741401669642),(224,13208413748962376736809),(239,15975704609030874193934),(246,12081045672),(247,891425031574052344718489616454),(252,1085497266461581488),(267,32038452888361113923944458),(278,626473226634517447120109551788),(280,626473226376046830916977508490),(284,1117005967486820430),(286,11437801047356919398438),(287,62126769430560),(324,33851841631294956146851856),(336,132506721984685),(341,1085495067438227601),(343,8855306445777454497936),(344,1080969475564880016),(345,2810231495003862614616161457539232017991196704),(348,17833685210871661313736710),(352,11437247068317056942099),(360,1277985),(367,15532680958410100195348),(402,1135043455740772441),(431,9150639005139001606187),(443,220457719136328),(449,4722758339472834953238),(450,1010260021273981786426608025610),(463,8523328107792261324935),(464,8523395679932774531207),(465,8523413693231168536710),(472,12953387041),(476,69521425946094037854437510),(480,16711819465),(481,9298262511619103187123),(482,8855301942176215605295),(485,1116994972370542650),(488,316949224011167843276231663630),(496,8670987641421523443850),(504,4237315833063735541206336191818176569027207215),(505,34155253821948813988233265),(507,8486344547653704319144),(508,11142914397690499817510),(510,121510599155912),(515,5111783786802234149630074586194070),(516,1067447680156934282),(520,1121515068162900149),(524,16106790991),(529,7933036814230610911367),(547,138555176657065),(552,871584748658467005222938705952),(554,5111645121197187980719811822215193),(555,131955422773392),(556,9187564043226314358990),(557,131955691233424),(563,8191327264458348347539),(573,224306613780509),(578,139104932831445),(581,2007261),(582,116560246309013),(583,132504104607901),(588,9298280543607717888032),(622,136354006221005),(627,13208990271837423026246),(632,9298240005716868702286),(633,16711876789),(634,16913244316),(635,1585329197147226129),(651,106115422748817),(656,9150512902143969075257),(658,69823804979453883109982342),(669,37783396483989687744757812),(671,36271648864101102147436584),(672,297139463225581012236298698758),(680,62266542601580736218923030),(683,5111781311226231937892171847663784),(684,9150666051479267508390),(687,106115422691473),(689,1630361895557636173),(691,896335691500381770113010188303),(711,37783101318056363772248104),(714,33853944816841031007174696),(719,76473229078270016700874939),(720,1139539913509036205),(724,9187577558970112794791),(725,76171551088751611135492266),(729,38690090848689112069111840),(756,112443752373287389384572978),(760,9335178537559157080276),(763,1966209),(764,4722929499349694554144),(765,911162559004888571988586995760),(780,576529479565672540),(787,1040449725315760270),(789,3473536),(802,213856219643910),(803,138550343901216),(804,216055242899462),(805,218254266155014),(806,213308745809960),(807,222652312666118),(808,224851335921670),(809,224853617901608),(810,4722929499349694742560),(811,1508763056686546982),(812,3481969),(813,3514655),(814,3547451),(815,3383424),(816,1135043456009175133),(817,9298285045013624406186),(819,1135039057962598493),(820,1117010365801766940),(821,5030547671339333583697365216649241),(822,9187437903399454187670),(823,2139948428184489377798),(824,3318043),(825,1400689857218936864),(826,702631914573660174),(827,15975704552955713871886),(828,3383583),(832,576504186167099418),(833,2351232),(834,972895730972352647),(835,218256548134952),(836,220455571390504),(837,216059672625224),(838,3539072),(839,229255959691314),(840,3186983),(842,162179173138438),(843,3186987),(844,70374918848544),(846,1080943083996774432),(847,106114214764689),(848,576487143736950822),(849,157234122432534),(850,86445796998759650079014934),(851,3547439),(852,139104932790485),(854,3186995),(857,3350835),(858,7504798598752546588746912274677800),(859,3383607),(860,3449143),(861,1950129011758071840),(862,3547447),(863,36270136028414079079350296),(865,72846488427326089379152024),(866,1135044007376003239),(869,1693419988129865753),(870,5111763965556690309579585710579737),(873,208924121702492),(874,94912114086817258168262703),(875,3547457),(876,3187015),(877,3099395317538511470598),(878,3219805),(879,218258695880776),(880,3219787),(881,222656742391880),(882,224306009833544),(883,3285329),(884,25995004526041467670028294),(886,3187019),(887,3318091),(888,3318099),(890,132504104411281),(891,70372704010282),(892,3481935),(893,3514703),(894,10201727009),(895,1288142755609149487),(897,3187027),(899,1441220604597829680),(901,100617126535303),(902,188574029463602),(903,3449175),(904,3514711),(905,19647221518752543628550150),(908,623996742093032377856596467912),(909,4575211411229903487004),(910,623996742093032377856596476104),(912,70377133736044),(915,4464634540574997348384),(916,114857251139413285133844566),(917,26297199078447575642226694),(918,1085489020191482032),(920,36573880323514957748928556),(923,3449191),(924,3481959),(929,3416427),(930,3481963),(933,37480832969660159670714408),(934,70373106712608),(936,1666400589724663858),(937,137454725709997),(938,4722929494952654798896),(939,136903627759817),(940,3416435),(941,3449203),(946,76473708761179823231574216),(948,105563585773601),(949,8634076139976448901318),(950,576522880616620064),(951,76171219020329538498928782),(952,15090724729618744590346),(954,70377133670492),(955,3121280),(958,7121267441558278758425),(959,2892111),(960,576509136654090295),(961,3440768),(962,576496490189815840),(963,576509136654090262),(964,138555177181415),(967,13208350699117684908079),(971,138551418642525),(983,136353804386393),(997,9298028310690624372768),(1001,819750799357165583),(1002,12013895848),(1003,12322934004626561294410),(1005,79169199677487),(1010,69521425950599287018021014),(1027,614090802930859782742848749600),(1062,14832836817),(1063,8634076139426289926282),(1064,4722659243235851026446),(1065,1117019161626460249),(1066,70373106647072),(1067,1117024659184681049),(1068,3449209),(1069,3088705),(1070,1117012018828288152),(1071,119311441690777),(1072,13872496542763753201752),(1073,4612194984013112664081),(1074,1058459725509836934),(1075,3088695),(1076,574464631013412292564383563910),(1077,68727597629496),(1078,7674714824508743729288),(1079,70374650413088),(1080,1080990364070625361),(1081,576519583088295974),(1082,544999334170386520),(1083,9150666051479267770566),(1084,8191286724913869758603),(1085,1040449725315334286),(1086,8191331766408306016398),(1087,563012083009781840),(1088,116562259992721),(1089,3547423),(1090,1058448728514674830),(1091,11142297321521979711530),(1092,100617059221639),(1093,100617059246215),(1094,1135013221453078673),(1095,3506304),(1096,614090803558139191730267275414),(1097,1288108661419540502),(1098,968382781602865235),(1099,12282380311),(1100,8855198355534348337206),(1101,71032583193590722800500870),(1102,124523824041323385426673696),(1103,113812808974422),(1104,11437526296992653131814),(1105,264944558653512676857186967592),(1106,1053960524197863574),(1107,7933005284633293947047),(1108,2629947),(1109,1139543212648366288),(1110,1044962122311065775),(1111,136904768675993),(1112,4722929492202869162016),(1113,3514721),(1114,414379548592177184),(1115,98414881103898),(1116,1292603467974180896),(1117,3416379),(1118,1126006021996675119),(1119,1572993),(1120,86322065752122),(1121,3099395317540793450536),(1122,1040449725382910154),(1123,3481903),(1124,4612231002365173891104),(1125,136904768676044),(1126,102265050841121),(1127,4722830383871055749134),(1128,792729753295634571),(1129,1288131758478589966),(1130,76169411027719690120429724),(1131,3416445),(1132,136905573982361),(1133,106114953126063),(1134,213310893555784),(1135,16980361403),(1136,1589797059895279630),(1137,842269349062525062),(1138,172627285434394),(1139,139104932601985),(1140,1121528813870309583),(1141,1121523864994111639),(1142,9187564043226314367127),(1143,12282405030),(1144,1040437629077037231),(1145,1040432130981970062),(1146,13208413754460270542886),(1147,842269899086766219),(1148,932347939015483531),(1149,1085481871218122919),(1150,9150670557827942449320),(1151,869295345141883022),(1152,1035913683047768091),(1153,1035930179346415643),(1154,70370891841550),(1155,16644964481),(1156,2031745),(1157,132505715417264),(1158,1135039063399211180),(1159,4612194984013112664093),(1160,1135044011470151860),(1161,8634076139426088599690),(1162,9298244509318241452204),(1163,5111788741284466647157048832540840),(1164,126447528566823),(1165,126456051392551),(1166,15200693644016407478328),(1167,927843788289736751),(1168,14564352146),(1169,1918659564040838266886),(1170,32340684347767820887670790),(1171,13872528070708245995576),(1172,13208332681418425950255),(1173,11142315338119445266446),(1174,1049465169229701263),(1175,9150639008432972570679),(1176,8633913992245169733770),(1177,1396148323836420118),(1178,138550948733084),(1179,132505379938511),(1180,968388282986668167),(1181,576519580135383087),(1182,1139543212648317098),(1183,111230030490289987864289328),(1184,1139543212648267957),(1185,136355885293748),(1186,11745468558),(1187,932341341543014539),(1188,8892330556458223648903),(1189,343046001992640399191567317558425328934944),(1190,1135044010865778838),(1191,1135020363916157006),(1192,69521130730617819446427782),(1193,106114952986769),(1194,1711436585461702748),(1195,69521425950599287017750662),(1196,13577366650333239574576),(1197,106114214731921),(1198,999917328870465671),(1199,576519580135317530),(1200,8191291231262544814215),(1201,9150670557827942711496),(1202,134704738697416),(1203,134704738697353),(1204,968389382498336903),(1205,100615380688935),(1206,7084387452663326171179),(1207,1053968769527603264),(1208,1612417316439253030),(1209,1914056233065988110),(1210,9224430507025914880139),(1211,12953321521),(1212,12483715207),(1213,8191322758658691088530),(1214,8191322725120096723079),(1215,1139543212648243404),(1217,977398780709625990),(1218,819734300642893839),(1219,1288077324331466777),(1220,100617461874835),(1222,70374918914080),(1223,1441220604597829664),(1224,13873055053439984148568),(1225,139104932995265),(1226,13356005721448725102666),(1227,109412682498185),(1228,1121528813870252208),(1229,132502963167313),(1230,132505110650929),(1231,7626978365443625745080110658355225),(1232,8892375597952793968813),(1233,1292603467705745440),(1234,1288061931168702486),(1235,515043509127709532471063355532),(1236,1040449725517127830),(1237,999913480378343563),(1238,9335178530411660304589),(1240,1657386792527921231),(1241,1085494518957400233),(1242,12987084355169583439904),(1243,106114214789265),(1244,1035925232752582790),(1245,3408000),(1246,576529477686001693),(1249,576493191252230170),(1251,576491542320398358),(1252,69521425955105635693084872),(1253,69521425946094587946287304),(1254,1950088878576943126),(1256,1035928531555958952),(1257,1288077325875019802),(1258,13208413754460270772294),(1259,14161469587),(1260,136904701575337),(1262,1121530463808970968),(1263,972895731106103367),(1264,1080992019110232231),(1265,10470162465),(1266,1396163716999209010),(1267,9224435015574619799756),(1268,576496489585704977),(1269,1040450275608510671),(1270,1121528814205984976),(1271,1288072926284955665),(1272,827011049595584431782963568654),(1273,12282380423),(1274,68723839205408),(1275,118209782145162),(1276,70370891874326),(1277,4722929496602325114972),(1278,569519521350406864456052703371),(1279,102264245534753),(1280,999917878962077719),(1281,12281339927),(1282,203426093613138),(1283,16913399937),(1284,76473782548158868056817868),(1285,203421664575586),(1288,16711876725),(1289,14020647011082321240156),(1291,9224435015574619922637),(1292,7627077366491404415415201427030088),(1293,179771359182854),(1294,9335178537559157080281),(1295,999917878962192582),(1296,15772401851),(1297,1121523315976626377),(1298,132506990485680),(1299,8191327264457341984921),(1301,1504253408134668358),(1302,123624987840968476690931730),(1303,1378133375638200343),(1304,13652112894997371207764),(1305,106114416181405),(1307,132504104444049),(1308,100957481266335730660638790),(1311,65289927314005407328051336),(1312,9298276032309361516649),(1313,9224214310052061986962),(1314,4722780858017976107030),(1315,1139543212648243401),(1316,118207768879242),(1317,1040453574210543817),(1318,172634801659954),(1319,8560329705972183711912),(1320,9187519002281500024982),(1321,16711065689),(1323,188022327394323),(1324,9224457533572756660429),(1325,9187564032779745624237),(1326,136903762043084),(1327,8523395679932774801543),(1328,136903761952921),(1329,136905372786904),(1330,136905372664009),(1331,1135044009792274612),(1332,139104932921525),(1333,7261399777570449922926840881152070),(1334,846851936088311591789258203212),(1335,70376529608786),(1336,1612416766616059942),(1337,108208048433055081739894822),(1338,8855491099955487432747),(1341,16980467934),(1342,136905372663977),(1343,7969754636150751019153),(1344,1288059731944095769),(1346,1044962122311327951),(1347,69521425959608685430431946),(1348,1288129554824822810),(1349,136903694917813),(1350,9187564044322335940742),(1351,112443752373287389384835154),(1352,1085496716772614289),(1354,136904768684149),(1356,1139544862318485724),(1357,11806479192864816627729),(1358,8191291231262544846987),(1359,139101174333608),(1360,16980123816),(1361,1842034374364004401),(1362,1288077325875019790),(1364,1612398074985767010),(1365,819750800968704143),(1366,9298244509318241714379),(1367,9187564043225576104141),(1368,8670969628123868012742),(1369,71032878404550149388493005),(1370,9224214310052397531275),(1373,13355924648406880313355),(1374,8523373161384344993938),(1375,1040449725315375251),(1376,9150666051479267909830),(1377,9335178537559492624589),(1378,114907555758112),(1379,100067437764751),(1381,9335137990867584409801),(1382,207996898847108949220239237138),(1383,139104932790453),(1384,1139547610493059240),(1385,76473782584192613549408465),(1388,1121528813870399686),(1389,205060126621702),(1391,138555177107636),(1392,1117024664621359281),(1393,8191327264457341853834),(1394,8191327264457945694343),(1396,9224430485583491883162),(1397,968387729405624455),(1398,1116992771535577142),(1399,224854087524358),(1400,11806479223652350337056),(1401,114859759342597481028821024),(1402,1747432393037717551),(1403,11806492703664101392409),(1404,1819489987075645487),(1405,1126002723327918234),(1406,1085463728873414798),(1408,1085463729074946190),(1409,8486322025257252274310),(1410,896312544523829383),(1411,1085463728604979342),(1412,1044962122311000233),(1414,12953387165),(1415,136904768585881),(1416,932325396946477190),(1418,1040428282691272873),(1419,106115422847144),(1420,12953542824),(1421,132506990543021),(1424,9150670557827942441133),(1425,941365585442832528),(1426,1135012671227568284),(1427,98416425255046),(1428,14020102025498824892461),(1429,562985691509047338),(1430,127005875363990),(1431,132505178595344),(1433,1396148323836420134),(1434,968391031765778567),(1436,1040455773166624934),(1438,69520097640890996886749318),(1440,1062978720112394410),(1441,9150620988537844391975),(1442,124808462950539),(1443,1049460773398061206),(1445,15975704559003095130154),(1446,1121528813870399654),(1448,1053969320290599047),(1450,15704318051),(1451,1049465171377447046),(1452,12483715218),(1453,1035947225669755014),(1454,1666395640982986802),(1455,1121528814205796553),(1456,1126029114627170474),(1457,113259361722383),(1458,12322888959833724805134),(1460,576504186167099414),(1461,97315369525280),(1462,12886081569),(1463,1245217),(1465,1080966175620202523),(1466,12987084357369210339357),(1467,9224457533572756381866),(1468,13577366650333306880080),(1469,1504264403250921486),(1470,927847080649941007),(1471,164378196393990),(1472,127008760971335),(1473,9335169526511208620205),(1474,569519521387313862849040892038),(1475,131955220938833),(1476,9150670557278186635437),(1477,1116978479696125980),(1478,16644243545),(1479,134704335896755),(1480,1130531065322496166),(1482,1139543212648366256),(1483,968374537145409671),(1484,16912711773),(1485,1134986279055695888),(1486,1035927977034801206),(1487,106115422888111),(1488,9224430507025579335855),(1489,1040455770549117063),(1490,96768768532615),(1491,127005875372207),(1492,100617126535334),(1493,9224457533572756398253),(1494,1121530463741853863),(1495,9298280541413661114535),(1496,1711436585663078508),(1497,959381633421082768),(1498,130303873360038),(1499,1585329197416046624),(1500,70729023428980979902275750),(1501,111225898316026438285582384),(1502,1121528814205984944),(1503,1121528812057993369),(1504,132505379938449),(1505,569519521424225368697598492872),(1506,13355929156955920621615),(1507,1121523315976298665),(1509,16913465473),(1510,134702456807590),(1511,106114617516192),(1512,4726370957172189611122971573862534),(1513,70428415494743934782554318),(1514,16443400338),(1515,102266863780006),(1516,138000991682726),(1517,128104850071694),(1518,9298280541963685331113),(1519,12618608822715979259926),(1520,127557711364185),(1521,132504104632497),(1522,918845935957803149),(1523,1121531011081502901),(1526,927841582420713487),(1527,1441220604597764128),(1528,1121528814205788361),(1529,208915598876764),(1530,1085496714558021774),(1531,138548935098401),(1532,1049437680969285774),(1533,1612347497450889254),(1534,128106460790951),(1535,15906275496),(1536,1135020365459718225),(1537,927827294809628700),(1538,8744810635517526139046),(1539,96768767614991),(1540,9261323982526869790862),(1541,9298244509314483322985),(1542,69520097627382948394500263),(1544,9298194954321929101383),(1545,12282405014),(1546,74962293209700666021634215),(1547,837770147146096775),(1549,12483748006),(1550,9187577558970112794774),(1551,1040433780786364585),(1552,1612380483001057383),(1553,138554170392762),(1554,75564763632450092364177547),(1555,16712007861),(1556,824250001408475270),(1557,1121523862846480534),(1558,71032878404550149320851595),(1560,8892272009660383592600),(1561,62871780364736984255660168),(1562,1612416766884765734),(1563,619042866131243591819385503887),(1564,118209782366361),(1565,842273747646120104),(1566,138554908500148),(1567,1135039055613829232),(1568,113643749955257346237980728),(1569,224852074258438),(1570,1841985993033531402),(1572,9298280541960933834921),(1574,7121285486199533084817),(1575,109413689245831),(1576,842273747176325270),(1577,842273747176317063),(1578,9150404794861318774800),(1579,12282093703),(1580,824254950485901447),(1581,96218878623883),(1582,76171551088751611135533226),(1585,118209782366355),(1586,127005875388591),(1587,1040434330542112918),(1589,8389599324),(1590,1135044011469734057),(1591,1040437628540108969),(1592,1135044010798645417),(1593,100617059377302),(1594,14967038030),(1596,102266863665299),(1597,10469466139),(1598,1288115259294613518),(1599,70729023338840259488382990),(1600,15435915363),(1601,75264524642109965081100456),(1602,66526628151328),(1603,66526359715872),(1604,1085495067438088337),(1606,28455182449),(1607,1504245711217672239),(1609,1396163716999208998),(1610,11806492730053185888288),(1611,1819518574713471015),(1612,968358042658816138),(1614,9298280541963484004524),(1615,222654258888719),(1616,96768164479022),(1617,4722911454162376327200),(1619,1288055334098911249),(1620,222659493994568),(1621,1711438235534565484),(1622,98967926202513),(1623,224308761436232),(1625,14020102025499160485995),(1626,1842038771873669164),(1627,824257699600760999),(1629,16980074664),(1630,1058442681200525451),(1631,1914089222441812010),(1632,932341891634380939),(1633,37783396483989686670753832),(1634,76170222387182869926314070),(1636,62870636581023926715531400),(1637,213858971246598),(1638,136905574195431),(1639,83021718093838),(1640,1085466478122492072),(1641,132503232192687),(1646,106114953052317),(1647,96768768655375),(1648,106114617417881),(1649,1135041808755425436),(1650,576529477149130781),(1652,213858702778378),(1653,70372704051226),(1655,576522880884670481),(1656,157783878459418),(1657,1288059732145324039),(1658,563012080190742560),(1659,891425031574052344718489354278),(1663,767614100285683728870908674075),(1664,2029376059480614297610),(1665,2176950012070290743302),(1667,2176963526717933445159),(1668,576519580135342127),(1669,1000367381845491118793814278184),(1670,11142099159290017587238),(1671,1139543212648169648),(1672,532536),(1673,37782363281649782474809391),(1674,1121528814004240556),(1675,36271058496239748084465688),(1676,9187564032777598115985),(1677,1414189110826254383),(1678,132503232192657),(1679,9298280541413661106343),(1681,7626978365440674266028317130096665),(1682,837770148085883052),(1683,824242854582894726),(1684,4362469408),(1686,9335174029561080225960),(1688,1612380482799722566),(1690,576519582752784426),(1691,576519583088328746),(1693,837770148085883049),(1694,1010267275345448851108805279782),(1695,7261399777570449922909246547361830),(1696,2398310943704054120463),(1698,102816418168989),(1699,12550733981),(1700,16643727447),(1701,78623671582742),(1702,3288653839),(1703,19646963250823611354791942),(1708,96718788228417968478093329),(1709,12214525975),(1711,14314966166514163875880),(1712,136905372786861),(1713,11610996782),(1714,2914846787819471519759),(1716,11142045110595588571147),(1717,932341341542989959),(1718,576486592974340113),(1719,2064513),(1723,1049431081818857606),(1724,16443080872),(1725,136343804387383),(1726,74961001451192103322517526),(1728,1121528812259319953),(1729,788225053955334286),(1730,842269349196734606),(1731,76171514199764861703348403),(1732,1288072927291637782),(1734,824254950418817166),(1737,139100771745960),(1738,70126220951324129169359015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499051,get4 s2499051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6443be894b0cd5 0x11f449b466b88aa 0x26a41cd80a1096a 0x25ee4bd895c8fbb) (w 0x21b24c0c4550611 0x13841be81b908a6 0x12dc2588997114e 0xb5400480ed0152)) (q (w 0x304c15940a9860a 0x1df422a894b0d9a 0x2312159c12f0322 0x2b0423e857310ba) (w 0xacc4d4839b096a 0xd94019862f1046 0x6443be84551296 0x2092159c6cd025e))) (q (q (w 0x20ac3d78829198a 0x1c016897b0ae7 0x9444c082b303c2 0x11544a583650066) (w 0x1b3409781910efa 0x77460980a88567 0x201c1b280330612 0x11544a586cd04a2)) (q (w 0x19ac09781910efa 0x2a41cd88908153 0x208c28883650066 0x11544a586cd0566) (w 0x211a054c1910efa 0x212c3d1884310c6 0x21843e442b39002 0x83c422466b82c6)))) (q (q (q (w 0x25e40f046cd9006 0x2a412883050612 0xf7c43c40a988aa 0x2b04525887688ab) (w 0x131437248078736 0x5fa412c439087a 0x196c3538261009e 0x20ae043888f0d1a)) (q (w 0x275c184802d1679 0x21b60da8c1e90bb 0x2f5c0fd8ac50b91 0x2a415381b50322) (w 0x644446869c90f3 0x12c234ec0a910f2 0x241407f8b3d13ae 0x2f8430687a30106))) (q (q (w 0x9445eb81d303f6 0x223425c886d036a 0xcc054869d0996 0x2a60c8812f06ca) (w 0x121c1dd88ed09bd 0x333456c83050c1a 0xfda34ecd870a86 0xd0461d43f78682)) (q (w 0x2246047881690f3 0x21e418248a78302 0x5960b289d091db 0x15541bd83c714cd) (w 0x27444a5c2cb15be 0x1e845cd886092f7 0x18ba3d0c7a310e2 0x6d40ea887197b2))))) (q (q (q (q (w 0x262e0da8c6c9303 0x1f2e0c887cb0151 0x144434e812f1719 0x1f2c054812f1442) (w 0x1b6a34ec3650066 0x10541f4899780a2 0x5fc25a8381082e 0x23c07f81010206)) (q (w 0x12e40c882391afa 0x4bc3d784c9098a 0x1a741fb49af8996 0x287a34ec0a904a2) (w 0x6e418185ef0a46 0xd04304860d1876 0x12e41b280331046 0x1f2c054812f171a))) (q (q (w 0xe6c25a49bf8efa 0x16e421c86e89383 0x159412c82550a3e 0x16aa374c50b0b0a) (w 0x210c30983410456 0x2414005808b0dd2 0x211c07f8127024a 0x26ec3a1865f0e9e)) (q (w 0x1ba620687830e6e 0x196c37d89af11da 0xc943d78853111e 0x1a744df850f12f6) (w 0x4bc1b2803304a2 0x132426280a90322 0x1a763be87cb0996 0x26bc30f85830d85)))) (q (q (q (w 0x196c37d87730cc2 0xdcc447865f0686 0xcc4c582a7064a 0x132c054812f06ca) (w 0x2e32361c69d0f96 0x2112476c4b913b2 0x1d6430e883f16ba 0x288432f89bb0ee6)) (q (w 0xc0c1a182b71732 0xcc3048baf0bb6 0x26fe0da84b906ca 0x21cc421861312e9) (w 0xe041ce81bb0016 0x12c425a830913ae 0x196c37d89af0dd2 0xc943d78853111e))) (q (q (w 0x1b0c476850f137e 0x131426484cb0d3a 0xcc05487cb0972 0x1df40c8812f06ca) (w 0xcc4c08aa08153 0x197c48e469d86ca 0x1ba61a982d48d87 0xd642a840e581ca)) (q (w 0x23b615388fa8f97 0x39412889d10606 0x23b40f040e5885a 0xc241a982d5000e) (w 0x21bc21680e5060a 0x64405482510d3a 0x2e32072c0a9068a 0x2a409780e51326)))))) (q (q (q (q (q (w 0x12dc1dd84e081cb 0x14bc36144b78962 0x1a7607f87ca89c3 0x2a823e5c39b10f9) (w 0x181a476c0a910da 0x1db440a48fb8c42 0x3b437448159052 0x1f944eb86e8923b)) (q (w 0xd94019869d060a 0x1c16a469d902a 0x2f5c0fd81e113a2 0x1ba630686090bda) (w 0x223c07f86fb13e1 0x8e40478b690866 0x1ba425c88570f5e 0xcc128869d0972))) (q (q (w 0x1df40c8812f06ca 0x1a7647680e50152 0x1f421283db14b9 0x21bc482842d0016) (w 0x3fc09381250952 0x22c48247e58dd2 0x11cc37286510206 0x1d64419843d0bae)) (q (w 0x26ec437898d1056 0x17b41f382d5019e 0x6ec5d68a5d0bb6 0x1f941828309056e) (w 0x9440c886e91046 0x2bbc62187be87cf 0x10f443a84790dca 0x22c41a8833105e)))) (q (q (q (w 0xfbc4fc890506b2 0x31fa3f2c86f131a 0xf8c213835900fa 0x12dc59e837d0012) (w 0xc1415b891d12d2 0x21bc21687e501fe 0xd940198a7b1046 0x64409783e704a2)) (q (w 0x24140458aee87cf 0x117425880ff13f2 0x1b8c3728761151e 0x1d645e2856907da) (w 0x210c4dd850b0e86 0x1ebc1e5885306be 0x132426586e914f6 0xcc1f384b9098a))) (q (q (w 0x185c0c8812f06ca 0x1df4476869d04a2 0x2a41a280e50152 0xa9c2a289148153) (w 0xffc3b540e58366 0x6461cd88c50b8e 0x260a1afc98b07ed 0x278a1e5c02b0952)) (q (w 0xd4405743e7961a 0x9143c5888d0372 0x278a25bc18506e6 0x9f447045459466) (w 0x1f3234ec08309ee 0x1ba642487ff008a 0x211c421890f0f9d 0x154605685508ec3))))) (q (q (q (q (w 0x1e323bec0a90f61 0x1a743d28793008a 0xc2415b81bb0dd2 0x220c44980ff060a) (w 0x68c5cc85030e5e 0x21f234ec251055e 0x148c0c086a500fa 0x181c44180ff09b2)) (q (w 0x23bc39783050c12 0xd8428182e105d2 0xdcc58682451732 0x1e243be869d034e) (w 0xec443683650066 0x20c46943b190da 0x140c39788830f36 0xf9c4368b0d1732))) (q (q (w 0x21b405487b10dea 0x3fc2a8872887cf 0x1c941828c3911ae 0x2e641b0850305c2) (w 0x69c1b982451466 0x1ec41b280330d3a 0x31ac3e745518152 0x2c345fb8b990d3b)) (q (w 0xec41f385510316 0x2c343d343b190da 0x1edc3da890f07cf 0x26222a8c7a90f76) (w 0x1f7418446a58236 0x208c32d81230dfe 0x2c341288d49111e 0xcc25c8a6310da)))) (q (q (q (w 0x2a43d886f506ca 0x21b458646e98762 0x116c050891e8dff 0xba45eb85f30a46) (w 0x12e4304860d04a2 0x1ba437f83650066 0x91467140a18762 0x182405081a706e6)) (q (w 0xec43be86ff0972 0xfc07d82d48143 0x12c452580ed08d6 0x3ee0918c3914be) (w 0xcc41a84bf1046 0x1c9643684b906ca 0x211c3308cef0f45 0xec4392877c8f1b))) (q (q (w 0x226c40f47258142 0x1f764118b69097e 0x2d43ee818b0cd1 0x7740a380ff0182) (w 0x23bc17383051872 0x9141b086a505c2 0x12e41b2803306e6 0x123205ac1a70dfe)) (q (w 0x30e425881410906 0x2d439240c18246 0x2d61d8877d0142 0x19a641688630fed) (w 0x1edc3da88630f15 0x20a2392c7a90f76 0x19a641387990cd2 0x20022a8c88d0aa1))))))) (q (q (q (q (q (q (w 0x1fda3b0c84b0ec2 0x20a43e2882d121e 0x3043b084bf104e 0x12fc07d86688183) (w 0x21b425c82b30e4a 0x69c37f80c081f7 0x2d405080fb0aa2 0xcc1d884b90dd2)) (q (w 0x2742050c0a906ca 0x2d6317898b122e 0x1822060cbaf17ad 0xba40b282af0272) (w 0x1df405a80c1036a 0x2841b2803304a2 0xadc02283e6816b 0x1eec25b888d13a2))) (q (q (w 0x274207dc0ab0f52 0xa7c586836105c2 0x5960d38373054a 0x2a412880b501f6) (w 0x123c1b940b58142 0x3b459e40fb8346 0x12d42588309005a 0x208c076c1231872)) (q (w 0x20d44c684b9097e 0x94407d89e31732 0x2d43be83650066 0xb40f0429f8142) (w 0xd4405f82ae8567 0x1df406880bf8346 0x1e32068c251053e 0x2fc4f18823097e)))) (q (q (q (w 0xa7c06884b901da 0x1df41b2803304a2 0x1a8a05ac0a1016a 0x2bc3d380451406) (w 0xd544468a32808b 0x1eec447865b008a 0x11605a80a90f52 0x2fe4e88c0d17ad)) (q (w 0x112068c9d105c2 0x2d4050825102ca 0x20fc6598838808b 0x11044ac40a19076) (w 0x3b61ac8044816b 0x20c20b2c9a50f8d 0xc1415b89c3041e 0x31f40b280ff02f6))) (q (q (w 0x29ec447865b01da 0x1fe41b28033008a 0x61403489e2853f 0x1160768045053e) (w 0x294c30c40698686 0x1a43d384ed131a 0x1ed43c487b70b0a 0x1141b280331442)) (q (w 0x1ed2034c0a90f76 0x1e9c2768a2112aa 0x1edc32f87730686 0x1eec3dc806906be) (w 0x2a41b2803304a2 0x3fc6b64069808a 0x1e2437a8c670f46 0x199c4c640a98682))))) (q (q (q (q (w 0x20cc4fd883681db 0x263425c86090bb6 0x28841a18b991062 0xa7e1b28033008a) (w 0x1dcc1a1866112a9 0x212c42388430cbe 0x1a451080a9053e 0x2a61b28033008a)) (q (w 0x11043b9861d0f49 0x2e6441986990cbe 0x69c09c86090bb6 0x111c5d783730612) (w 0x9441af897b036a 0x1a441a80450686 0x111c0dc40698152 0x2a61b9833f0682))) (q (q (w 0x62c05483430f9d 0x1a60228069030a 0x12fc41183371871 0xd0c5cc8069131a) (w 0x1a645e80450efa 0xa7e0ea81ff0a4d 0x21bc3d084410ccd 0xd7e32f8767131a)) (q (w 0x17d41af84bf0061 0x1a41a189e28063 0x1a40c28517008a 0xd140224069808a) (w 0x13b4601404580d2 0x1a64c6886f1802 0x114419284ed1715 0x197c391819b00d2)))) (q (q (q (w 0xd7e4aa88328337 0x26321d8c4c10f61 0x93c20441998332 0x6e00d80b6849f) (w 0x305a05bc2510789 0x6d463843c5804a 0x102631c8bba87cf 0x262a116c60f0459)) (q (w 0x13e43e544479326 0x8c6308823088a3 0x3122247c6130cc5 0x13e440344b79326) (w 0x154631d89b48a2f 0x1d52333c63d1945 0xa8c68c46698c66 0xfc631b83f08547))) (q (q (w 0x1e82351c37b1765 0x102441946e98882 0x1bfe12181b88813 0x31aa392c1071349) (w 0x61c4d247559732 0x10de21b8b64830f 0x6d43ec81cf10e1 0x333c1804761808a)) (q (w 0x23fc135807d066a 0x1ba4419477d839e 0x1e26167800a8dd3 0x1ba23c6c1d90ab1) (w 0x61432f886f0ece 0x177441b46e98f5e 0x1edc5b989868f43 0x2fcc3dd47a79052)))))) (q (q (q (q (q (w 0x1ee63c687d88f53 0x17743dd87251005 0x15cc076866b10ea 0x223c32d87670f5e) (w 0x28632f87730142 0x284076c1a70061 0x28658c8b0d030a 0x2c3442586610ee9)) (q (w 0x212c42388430b0a 0x89c2d540a18142 0x1eea2d5c6130682 0x196c33589bd0e4a) (w 0x19ae32f888f0ece 0x1f3427680470a05 0x1fe433588490f6e 0x1ebc2b986e90156))) (q (q (w 0x2c340c280ed030a 0x143c05085ab106a 0x18bc4778bd8808f 0x1f6402380a183b2) (w 0x1f62023c761008a 0x1df458c40ed974e 0xdc40c280450fb2 0x155e2ab88fc8ae7)) (q (w 0x16ae42586611161 0x26f43b981630c35 0x20dc0c285830cbe 0x61447e85830b56) (w 0x15cc49a87af06e2 0x11244344163808e 0x30dc2b884210b7a 0xf14051823312a2)))) (q (q (q (w 0x23fc5ec826b00ba 0xd441aa81b9039e 0x143c1b88163034a 0x1142b987d90142) (w 0xf146934163808e 0xf16137805d0602 0x112613685710771 0x112404e86a50015)) (q (w 0x155c1e281d700d2 0x28447e824d06c2 0xf163bb872880d3 0xf1425f87751095) (w 0xd8417080691732 0x24d447e8583049a 0x2840b181a70346 0x1141b885730fb2))) (q (q (w 0x32aa023c047030a 0xc2034c65f0ee6 0xa64478883513c6 0xa341498a3306e6) (w 0x11c02287d906e6 0x1f6414d83728063 0x11402380310143 0x11e25f882c8063)) (q (w 0x1f620b1cccf0609 0x352c13443c5808a 0xc2419a80ff0893 0x61419f8cb70606) (w 0xf141a08b9f06e6 0x15c61c08a008aaf 0x109a2b9c5571845 0x1ea2132cb4104ca))))) (q (q (q (q (w 0x140c05884cb034e 0x1c8c0c28b990a0a 0x66a058c65f0ee6 0x32ac2c1857d10ca) (w 0xa64131865f0ee6 0x30e463189d1172e 0x9140fb836105c2 0x15cc01883731836)) (q (w 0x20ca018c5570a1e 0xc641b80310162 0x2c34058c1b51a75 0x2ec20cdc0450fb2) (w 0x66c01842638b1e 0x18ba018c8350aae 0xa7c5d3419b866e 0x288428883c50f1a))) (q (q (w 0x333c59645578062 0x14442ba88f300fa 0x6141e2862f0f1a 0x155e018855710da) (w 0xdca2b9c14f065d 0xc42ab83c511e2 0xcdc0e783028063 0x155e1e2862f1632)) (q (w 0x9b4170807d02c5 0x308c5c4856f0372 0x18bc14d893511fa 0x6142ab8031078a) (w 0x308c2ce8a3282c7 0x155c05888fd02c6 0x28401883c50536 0x2e9c01883c504a2)))) (q (q (q (w 0xc601883c50536 0x58e41784091069 0x9aa204c3450061 0x2c454f45579772) (w 0x10241e2803106ae 0x102650d838e8063 0x15f642384bf1051 0xd4c2c7cbcf0371)) (q (w 0x25ac28f45ab86ae 0x12d422e83810bb2 0x48c5c646618962 0x236c46881b88cd7) (w 0x1c960dd89308dd3 0x32f2394c2cf18c5 0x92448647618126 0x2741368b41084e))) (q (q (w 0x21523bbc22907be 0x1df64c68ca915f2 0xf423d4c0951859 0xf7c21343d1811e) (w 0x65c40447cb812a 0x3c40d0813e8fbb 0x1b9455188548fcb 0x138443a831d08f2)) (q (w 0x263421c843d105e 0x56c47a4807990e 0x19ac25a8381105e 0x201c25c84bf1046) (w 0xc440487830e6e 0x201e394800a82b7 0x205611382cf0679 0x20123b4c1970ed1)))))))) (q (q (q (q (q (q (q (w 0x65c4054829832e 0x56c01887dc9057 0xc2403e8cce82b7 0x73c42a827304d2) (w 0x20ca429c2251976 0x23520adc83502b6 0x8ac49e833d16ee 0xea423d48578c26)) (q (w 0x44c08683a70ca2 0xf4440b80ad0ed6 0x18444298ac30fb2 0x321c41b84e3085a) (w 0x1f1c41889bd131a 0x143c021815b10ae 0x12fc0188809105e 0xea44fe447b9046))) (q (q (w 0x1f404184270886 0x1944337870102fe 0x205c0568113021a 0x196c02185ad07a2) (w 0x142c4c68563111e 0x26ec3a18831105e 0x208c25f8c87085a 0x14d406e8acc87a3)) (q (w 0x17742fe85d50ba6 0x214c41b8af109ca 0x1d0c2b183d10fb2 0x263436787670eb6) (w 0x197c28587831376 0x20bc19482ed1062 0x20da1e8c823097e 0x15ec49e858300d2)))) (q (q (q (w 0x57c1e886130456 0xc4287880908f6 0x19454e406982b6 0x109c1c9871887a3) (w 0x8e422683938852 0x24145b4878b00fa 0x142c33080ff0246 0x12e43c1875b0e6e)) (q (w 0xd3c2658831026e 0x198449089568473 0x20bc40b8b6901fe 0x113446f839288f7) (w 0x20c4285847b012a 0x143c004815b10ae 0x1e6c3c1875b0e6e 0xc4404882f026e))) (q (q (w 0x2541a783928e03 0x142c643847b085a 0x240ad88310472 0x1e6c3c1875b0e6e) (w 0x1c040188809026e 0x20da09bc069105e 0x15ec49e85831956 0x1dcc09b86130456)) (q (w 0x4de287815b0cbe 0x119211cc755106d 0x1ac463586f109ca 0x175453780dd0592) (w 0x17743c1875b0652 0x142c51088308727 0x20dc3678af10726 0x1f6417688530cbe))))) (q (q (q (q (w 0x20240348493026e 0x2a034c82f0062 0x203209bc613102a 0x1df21c9c80b10e6) (w 0x177457885fd0a6a 0x197c367878310b2 0x17c41bd896288f7 0x20dc30882310b32)) (q (w 0x321c271842d08f6 0x201c41184bf131a 0x20bc167815b0fb2 0xc440480690016) (w 0x175429a8acc8be3 0x177457884e50bfa 0x73c08d83008e03 0xd244cf81b90f62))) (q (q (w 0x10b438088371706 0xbb44c68c870ac6 0x142c16780cf0652 0x1b3c3c1875b10b2) (w 0x20bc4dd87430cbe 0x208c69386608e03 0x1c0425c84bf171a 0x142c3c187370eb6)) (q (w 0x56c2f881371062 0x2024034800b105e 0x2e144ab40698062 0x17c61908d58826f) (w 0x22aa380c76506fd 0x138c2168a991322 0x1e0c4c68c8710b2 0x1d9625c86608eab)))) (q (q (q (w 0x8b611682411279 0x10841bc83ff12c5 0x111438043798ed6 0xe2440b43ff86fa) (w 0x14b45ab85190842 0xf3c2c1882f0b86 0x83c2858d370aca 0x20c439b8743085a)) (q (w 0x1d543c189bb10de 0x1fe4417847b106e 0x8ec3984421897e 0x27d457885fd0c36) (w 0x1d9c36784e50bba 0x26341f7865f0ee6 0x2b440b470190de 0x223c38880ff17be))) (q (q (w 0xe241bc8816815b 0xc040dd88730702 0x1d544188b59015a 0x21bc2168701106e) (w 0x12fc41780311012 0x9aa056c15b1046 0x1cc614b8379839e 0x1df639889890371)) (q (w 0x267c11987b10236 0x10b441b8b830eaa 0x21bc38086cf0ece 0x12fc41788090cbe) (w 0x2b400480311046 0x56c41184210fb2 0x108603480311012 0x2bc463584c71a25)))))) (q (q (q (q (q (w 0x197c367847b13ea 0x48c4cf87b088f7 0x1b3c437842d167a 0xc4404865f0ece) (w 0x10341ea475582b6 0x19ac46e81370dda 0x10c3aa84c3098e 0x15a42b283ed0016)) (q (w 0x83c28589bb0e86 0x11ec41b822d1062 0x143c0188809105e 0x10e3fc87d902b6) (w 0x19844ab8acb12c5 0x21bc216812513ae 0x56c3c1875b0e6e 0x160c02181250eca))) (q (q (w 0x20c4107850b0aca 0x1d0c23d8837045a 0x1e0c4dd87370eb6 0xc4404815b0fb2) (w 0x10e28787f9105e 0x131c27483211185 0xdac30d823b0986 0x27d43808af118d6)) (q (w 0x197c3b986cf0bba 0x22941ff885e845b 0x29ec09181370cc2 0x1ec45c68d2288f7) (w 0x29ec418850b08f6 0x1cdc3ad822d106e 0x197c3c186cf0ece 0x20bc018880902b6)))) (q (q (q (w 0x29ec119877c88f7 0x202411688371706 0x494004882f0062 0x56c210804308f6) (w 0xefc0a1404380d2 0x230411c40698776 0x2b2116c0430652 0x2423d822d0012)) (q (w 0x38e07480e2845b 0x237c11680430016 0x10c071847b015a 0x2b603483a68087) (w 0x10e01887dd0085 0x1caa071c44d0f95 0x10c41a40e988c6 0x8ce0ee8b50845b))) (q (q (w 0x8e60eb809f1261 0x25a21ddc94f16b9 0x108659a800708d6 0x17223dc00712f9) (w 0x2d0430a46618376 0xef61de83a48cd7 0x24ca376c6090a2d 0x141f1470190ce)) (q (w 0x1d560e081b08e57 0x149c3b2c1f717b9 0x2c0a3becc830a86 0xd7c41847cb844a) (w 0x201e60285c686bf 0x205c48280850f35 0x214e0cb880c902b 0x5b20c4c1890f8d))))) (q (q (q (q (w 0x22e44f7416d838a 0x100c3964857886a 0x106620c88168807 0x1e421b4c27b06d1) (w 0xe82396c79d038a 0x11744ef43a18242 0x219631a882090c7 0x3142434c94f103d)) (q (w 0x8c62c486d98e6 0x226e13687d8911b 0x1e52452c02d189d 0xfdc06848b1831a) (w 0x9601281e281a3 0x22e6135892d04d9 0x2c6245ec413102d 0x6ec67b48d1888e))) (q (q (w 0x2386042818091ab 0x105223dc02308f5 0x1ac0b945718ae2 0x131426486e480d7) (w 0x2e42476caef098b 0x1d962a186130eca 0xdb464a827301d9 0x24365e6860891fb)) (q (w 0x119a166c2cd18c5 0x1cc0d54467824a 0xfd42dc490f818e 0x10e4391874f0a0a) (w 0x13e40938ae48873 0x245e5a38554922b 0x333248ec14f02fd 0x24095491f979a)))) (q (q (q (w 0x10cc4d1492d800a 0x36c36d49359b12 0x169458d495188e6 0x243e48780ca92af) (w 0x26624b5c5eb13b9 0x2ef2124c9ed0492 0x13e44e049758b3a 0x14fe0fa853e92f7)) (q (w 0x25f60b9884d028d 0x3324c0c6830305 0x10209ec173027a 0x83c4e149838792) (w 0x141c3bf8414930f 0xba45d7477f8866 0xc140eb87889313 0x184c574498b8612))) (q (q (w 0x268e0ec852a9323 0x1f624d2c50b1085 0x37c2cb49af852e 0x26d65fa81b881bf) (w 0x109c0638059049d 0x26fe02f800a849f 0xdfa4e0c2cd0371 0x27b455949c58d52)) (q (w 0x273e5f8893706fe 0x2a1a4edc2710fb1 0x1dac52e8b5b0e56 0x277e63d87f88e57) (w 0x18164ee8bd30c09 0x1832234cbc308d1 0x277656789571a2a 0x24da4f6c8bf1209))))))) (q (q (q (q (q (q (w 0x1fe24f8c9dd0d52 0xfec4f349fb82ca 0x1d6c3c145798af2 0x27c440b49e78baa) (w 0x28060e78ba893fb 0x20121c3c3870a31 0x19642fd45218a42 0x360a2fdc62b0f0a)) (q (w 0x1c442514a03843e 0x283645f888e8947 0x28a347c68f1375 0x283e47f81cf00ba) (w 0x18aa50ac50f07c1 0x11342e34a1b8df2 0x25c01a80ca9453 0xdc08f813e946b))) (q (q (w 0x28f600784de9477 0x18ce2c286330e41 0x96136802504d5 0x141a390c4410a09) (w 0x176c5ae4a4b8866 0x2d614380b494a7 0x10a252ac2ef19ed 0xdac4044a5f958e)) (q (w 0x12f43724a67917e 0x1d9c4cf4a778976 0x18d4672499f8d9e 0x2a0e1c4878694f3) (w 0x1e1230cc5dd0c31 0x12e42734a8784e6 0x2a3e45f89ba89cf 0x1a32549c0eb0941)))) (q (q (q (w 0x45417e49cd939a 0x2a7614887d8952f 0x96a553c2c31385 0xa5c58a4ab384f6) (w 0x27f64bf89fc956f 0x1552339c6731265 0x166c4e74ab9878e 0x2b060bd832e939f)) (q (w 0x271c561cccb1abd 0x197415c8ac113f2 0xae61b288bf0d1a 0x2b061ef82290b01) (w 0x2b16044808d0571 0x89c13681f71109 0xf362a583cc958f 0x26c0498b151429))) (q (q (w 0x152e5638227052a 0x28560a180b30281 0x2b265e089370149 0x332565c00f0969) (w 0x281c48240cd834e 0x3fc1a280a9030a 0x21e643c844700fa 0xb2c56f81ff1401)) (q (w 0x1cc4668826a959b 0x316c0dc47318596 0x2b3656682ff0596 0x28f24f3c50b13cd) (w 0x10cc3344ad5894e 0xfde22383f695af 0x2232386c70d093d 0x2d7a56ec789066a))))) (q (q (q (q (w 0x112572c2b10c4a 0x2b94473c7d911ce 0xcc01c836c95cb 0x22fc32f87d90d9e) (w 0x80c1398ae5054a 0x364c1e386070782 0x7417f83c715be 0xb2c3c4811f15ba)) (q (w 0xf0c2a98d92803b 0xdec00e86090c1a 0x22fc5b4401d8596 0x31341b94553902e) (w 0x2b960c286fd0072 0xf0c4ee8c951065 0xf8c1be84df0c12 0x21bc019842d084a))) (q (q (w 0x2b9400e802b18ae 0x1a3436b84fb023e 0x281a4eec789024e 0x234645f88d1068a) (w 0x23444ee83b11045 0x23463c4811f024e 0x1c3c33780db093d 0x1e0c48289f9010e)) (q (w 0x20224eec635137a 0x2a641a28833047e 0x20dc2cf84850bd6 0x143c08f8ae5003a) (w 0x1e2409384fb11a2 0x208c26089dc803b 0xca400e84858f62 0x47c572800d01fe)))) (q (q (q (w 0x2b743ec8789024e 0xca42428836803b 0x2b94093800d01fe 0x6e41a6811f0fb2) (w 0x2b7400e85290a92 0x1e2401582ff0596 0x121613d8958803b 0x167e46d833504d1)) (q (w 0x112468ca070089 0x2f924acc7d90bee 0xb2c43844018802 0x7600e887185fe) (w 0x2db24eec8551011 0x279c3ce4add9326 0x2b744f680830f3e 0xaa64c988bf0552))) (q (q (w 0xf42d1844f0b95 0x80c1e4813b12ce 0xa5c15487d8807b 0x29f430385db007a) (w 0xadc1a681b90a9e 0x1417f80ff0596 0x894398403d803a 0x14445a6803c8407)) (q (w 0x25fc531403d85fe 0x16642bf850f07ba 0x184401e822b127a 0x184c5bb403d803a) (w 0x2974530812a8457 0xdf456a862e8553 0xbfc101854d0552 0x2b7c167801d000a)))))) (q (q (q (q (q (w 0x18ba1e4c2cb007a 0x172e095857f801e 0x30c3cf8b5d0f39 0x1d6403e80830496) (w 0x6ac45f8a8f120a 0x1da42e581230082 0x1f642a7854d01fe 0x176c287822b07ee)) (q (w 0xf246128b250c12 0x88400282cf056e 0xfdc56f854f0372 0x80c165803d1222) (w 0x20c201ec2ff003a 0x80e417804196ba 0xf2654782218eb2 0xbfc1658bd90079))) (q (q (w 0xfde541882e807b 0x1db22e5c34511a1 0x21544024911917e 0x7fc30684b91222) (w 0xf441982450372 0x9cc165859f117e 0xbfc00e822504d2 0x21e42cf87d890ab)) (q (w 0x722cfc2ff0596 0x1542054879959a 0x122c312885500be 0x183430384570552) (w 0x1416781ff052a 0x1da400e8cbb007a 0x167c3ec8879069e 0x3fc1a787690892)))) (q (q (q (w 0x7411288bf05fe 0x17e2cf87d910f2 0x14aa154c63f0089 0x204a1a7c3a3095a) (w 0x18221d1c84904f6 0xf22224c92117aa 0x18944ec850f0af6 0xf262ed83451976)) (q (w 0x252c0d985cb06c5 0x1417f8511069e 0xb2c304819b0792 0x7402f8335066e) (w 0xca17fc03d056e 0x269c05b8b6310a2 0xd04122824b0356 0x123c28789d90372))) (q (q (w 0xdec1be845305fe 0x2b941e48a070786 0xadc304819b001e 0x94419b833501fe) (w 0xce165803d00be 0x20cc404827b1169 0x2e6401984b90ed2 0x17c2e5803d00be)) (q (w 0x22fc49a40b7807a 0xd143b48833102e 0x3fc01984b9016e 0x2b92019c03d00be) (w 0xcc1a185530afe 0x17c128833701fe 0xf61a280a88067 0x17e59c8b450c4d))))) (q (q (q (q (w 0x2a600784f90255 0x237a05bc4a9074d 0xcd465d89470152 0xb3c00e8033000a) (w 0x21e405488708257 0x7400280330256 0xce184801d859e 0xb2c0dc8c6d080e)) (q (w 0x1784492401d803a 0x6e414983788153 0xd0419a83c50596 0xd1400e83451796) (w 0xcfc65b401d8682 0x2c5c0da86c48257 0xd1400e83030682 0xd145e583c48337))) (q (q (w 0xc0c1a0819b0256 0xa4c500401d803a 0xd5c1a9812b8372 0xdcc14c89e28337) (w 0x223a0d5c355030a 0x2eba0cdc19b1796 0x9340db841d0b8e 0x9ac0ec8357128a)) (q (w 0x2112167c28d0482 0x104c3a983310ac2 0x2e4591814f0a36 0x1f4441f852d085a) (w 0x28942e285c71006 0x1a0c50388650c6a 0x1f40dd81d9059e 0x904126894504d6)))) (q (q (q (w 0x66c1ab835506e6 0x196c45d87370df2 0x18b433d867d0cfe 0x24720cdc28d003a) (w 0xb3e3fc894500fa 0x1f41678c7d0f7d 0x740d58355128a 0x41c0c0419b8336)) (q (w 0x30c427d41ab8f62 0xa6c2e384a70272 0x9445d686090142 0x18ac32c893e859f) (w 0x9cc41a8907105e 0x1f1a17fc2990536 0x59433c872316ea 0x1fe44118837097e))) (q (q (w 0x7441a8bcb030a 0x304c07f835306a2 0x13ec2de8c3282cb 0xdf403d8bad059e) (w 0x260c26f81a9125a 0x2eb4304854d0272 0x6d40cd8165184e 0x23bc1a8870b1826)) (q (w 0x195203dc37105d2 0x20d45e58837171a 0x129c0918b990c12 0xd4c1a882e900f6) (w 0x2e9a03dc1851826 0x1ee03d816591e2 0xba44788bad05fd 0x1ec050837311de))))))))) (q (q (q (q (q (q (q (q (w 0x66c095407b84a2 0x12dc468407b80f6 0x4ae03d81b90fb2 0x4ae095807b11cd) (w 0x1ec0d98d61017d 0xaa4419812b003a 0xc1205fc07b0fb2 0x112095c0ff116e)) (q (w 0x1f6405f819b9212 0x66c3ec40bf80f6 0x35bc022419b9326 0x1ec3ec819b008b) (w 0x2fc1a98a068553 0x161440642a98552 0x16ec2da83a304f6 0xed429f42cf917e))) (q (q (w 0x121c48584de85ff 0x18ba198cccd14c6 0x73c2ab434f80f6 0xba406043638372) (w 0x306c2d4862106e3 0xd3e1a78031174e 0xc40ec83710b51 0x17b446d43719836)) (q (w 0xc41b88c1b0b52 0xfec214434f869e 0x2e644aa43718856 0xdcc0fb82ae86f3) (w 0x26dc17081ec855f 0xd3c1e241ed86e6 0x6e40e78958869f 0xc0c503835306ae)))) (q (q (q (w 0x6e417083a3869e 0xf0e1a78a0706ae 0x21ec44c8a531759 0x61c03e80ff0612) (w 0x196c3ad87a702fe 0xcbc42086c90d8e 0x1edc3e68b7314f6 0xadc176881d0ffe)) (q (w 0x281c0d281a7030a 0x241c1e183a303da 0x61e1a7863f069e 0x7545d686210c5d) (w 0x4e40d441ed8612 0x7ec157860d06b2 0x2f5c0f68187039e 0x281c1a74187836a))) (q (q (w 0x2a841a78907030e 0x27420c3c34f140e 0x7b617082e9199a 0x7b40dc8d6101a1) (w 0x7b65e5803081a3 0x7b2068c18701a2 0x66c0c380d1088e 0x4ac4fc40d1830e)) (q (w 0x6a404d84288257 0x182409c80b71862 0xd440eb83050a9a 0x23bc1708c2705d2) (w 0x7b414d8ba706e6 0x171c20d866a816f 0x6e41208945049a 0x2e9c550862f016e))))) (q (q (q (q (w 0x166461b40b78536 0x143c5ec80311796 0x73c47f8363088e 0x2e9c05b81b50366) (w 0x61c06888170536 0x1ec15483c4816f 0xc0a05bc01d016e 0x279c40540338066)) (q (w 0x140a068c8bf101a 0x74c0194187897e 0x74e52e89f08337 0x2e820f6c27b14e9) (w 0x88c11542a98c26 0x8ae31a8b748447 0x1c821a7c6411929 0x18fc52543638c7e))) (q (q (w 0x10e31d80428747 0x1d921e1c63f0871 0x18f42f843c98c22 0xf601e8c1a87f7) (w 0x215a203c4d7147d 0x183c504441b832a 0x114e31b86728873 0x23f2243c6351379)) (q (w 0x124c549448b8c82 0x12de32185b2895b 0x64226fc6430bf1 0x22fc1b6419189f2) (w 0x19e4367853f86ca 0x75429345538302 0x17d402141d58a92 0x138631c84e08087)))) (q (q (q (w 0x1dfa1c9c8bf0725 0x18c430c457b8c7e 0x167e31b87748aff 0x283a2d4c63f0ed9) (w 0xe5c1bf45b38526 0x16d61398cde872f 0xe6c002845115c5 0x11462928b39004e)) (q (w 0x18ec018807b0789 0x1a1c355828a8063 0xc601888348517 0x1f622dec0ff0301) (w 0x73c3ec45cb9602 0x14ac2ba8930839f 0x2c44ac4575911a 0xd4c1a283570372))) (q (q (w 0x17e60da8bae8be3 0x2c9c62b802b0ae9 0x319459680330c5e 0x181a2bac03103b2) (w 0x2c4172890d1572 0x1ec2ba85f10182 0xc4019830312b2 0x2eb42f8898885cb)) (q (w 0xc403d85750c33 0x10da172c95905ca 0x245c61544379436 0x3040da890501fe) (w 0x15d62f885f70062 0x17c401883510181 0x2dc04285f70cea 0x15d43fb40c18f36)))))) (q (q (q (q (q (w 0x1fec3ff85f7086e 0x30405b8793010a 0x1824253892c8183 0x1ec00782e9167a) (w 0x1401880c1017e 0xca03dc2e50012 0xc403d80bf8c32 0x2fe05f803080f7)) (q (w 0xd82060c6190061 0x3044778269043a 0xa640498373034a 0x2fc03d82e50be2) (w 0x1ba203dc5f7078a 0x26e413381f705d2 0xdcc01e8005175a 0xb94018807b030a))) (q (q (w 0xf40b28958807b 0x1ee6b08c9c807b 0xf401889930089 0x2fe276841a808b) (w 0x1e643e28635029e 0x195c5b240c1905a 0x18d405f414f8712 0x20fc481879d0f92)) (q (w 0x53c06087f6817f 0x1a8c0d48407017e 0x6ec21680b90036 0x1f413585c70a5a) (w 0x2514120824d0542 0x2dc20681b306aa 0xa6c5d383731326 0xc400e80450fb2)))) (q (q (q (w 0x8ac3e2401b807a 0x1c8c0058c63105a 0x6144c981810cf2 0x1143ec829b06e6) (w 0x3fc62b807d007a 0xfda05cc031060a 0x24c05c88370c6a 0x3fc25c81390352)) (q (w 0xb8417483050c12 0x2e9c4c980b706c2 0x1143ec829b06e6 0x6c01e8031003a) (w 0xd442d981b8803b 0x103462b801d146e 0xf402287d9016e 0xba424c401d8036))) (q (q (w 0x20dc0dc863506a2 0x264c00d801d11fe 0x1f6414d8373030a 0x6e018803d008a) (w 0x170a00ec3b10a0d 0x166c2bc85c700ae 0x4143f3403196c2 0x69c01f403d8f62)) (q (w 0x2c52022c1430282 0x1f6202bcb0903fe 0x93431440b79b0a 0x2fe10f80248173) (w 0x28e00380090145 0x306007812318e5 0x1fb44078315108d 0xc601884388273))))) (q (q (q (q (w 0x12720a7c08f1039 0xd444f141658712 0x8ae36c873a8353 0x906352888b0015) (w 0x32ba134c52d1a61 0xa8628185070862 0x187c579823b0c99 0xb861b6836b03e2)) (q (w 0xcb40278237042d 0xa5c5004217865e 0xb962ee8632852f 0x226a1b0c58516f1) (w 0x20221b6c07d011e 0xc4c40443b186ae 0x39c23643c58f62 0x101e11f883287ef))) (q (q (w 0x31612380c50561 0xc4457a8d0d0c99 0x43c1604247861a 0x7d40f5851a8563) (w 0x2ef420289988583 0x106e1be89ce880b 0x10de3fe850b0ff5 0x21ba24ccb9d0fd5)) (q (w 0x83c4434575897e 0x16ce37d84168af3 0x10e22f8c69b0431 0x10e63078599142e) (w 0x2d345de81f71905 0x8061008d768c33 0x21ba310cc1504dd 0x20220cfc435033e)))) (q (q (q (w 0x6c01c46258036 0x18c62968aa88c53 0x321a31ac2790d75 0xc222bec8470afa) (w 0x1094015863792c2 0x258c68e824e8057 0x18f600d8b6c849f 0x18da110c2211375)) (q (w 0x21ba015c02b0046 0x20c0ef46378f5e 0x9e400d88bf0d1a 0xc240eb879b0fb2) (w 0xa4019463f8c4a 0x59c312463f8c7e 0x13dc669883282cf 0x22fc447879b1166))) (q (q (w 0x1ebc4f982cb0036 0x21b2320c1d704de 0x35ac10d8641023e 0x18fc0b3809f03ae) (w 0xc8c3a641678c7a 0x1ec4312801b117e 0x63c3d8463d906a 0x332231ec6250c7a)) (q (w 0xc04165824f1a3a 0xb44a48035023e 0x59c04c844d0852 0xe5a127c63d001e) (w 0x29fc01784dd0912 0x31415681f71476 0x26401a811f0196 0x2dac31240c58036))))))) (q (q (q (q (q (q (w 0x3140c2801b117e 0x32e31e8167049e 0x92c00784010055 0x3140d080cb018e) (w 0x59c04c8035049e 0x8fc2be402b8c7a 0x93c015842d032e 0x18da015c7d90c4a)) (q (w 0x6c45f842d0c52 0x3160b3802b073e 0x2a44063cc3b0605 0x18a411f883300da) (w 0x7741cf80c50466 0x59c31287d90056 0x36346c280c68057 0x59c04c802b03ae))) (q (q (w 0x68407e86088057 0x21f2036c1450286 0x1b426d84d9147a 0x262c0b380350132) (w 0x229408f8305000a 0xd3468f406d8056 0x17ac5d640c58546 0x347448740c79a3e)) (q (w 0x26406280c7089a 0x274462982cb003e 0x66c0b3801b0066 0xca00fc06d0056) (w 0x7e015801f03ba 0xac00f81d70065 0xae0ce871a803f 0x1b600289f70841)))) (q (q (q (w 0x3164f9801f12f1 0x2454093892112d1 0x2a6a063c007018a 0x13dc40740cb8dae) (w 0x1411c40fd8f2a 0x1404e87ca82cf 0x6761598aca8337 0x75c10d829104d5)) (q (w 0x1bc1e8806683bb 0x1be04a89ab07b6 0x27d434c85b10b3d 0x9ec2fd8c868467) (w 0xc7419082628473 0x14ec16c8d0a8497 0x32a430d85850b22 0x21d42fe81f50a72))) (q (q (w 0x1dcc3b384e50bba 0x18e43c1875b0cbe 0x6c65a87bc849f 0x92c30d87c10b22) (w 0x1dcc12784c7195e 0x13942ee86390cbe 0x98e43587ce849f 0x1d6c51886330a19)) (q (w 0x197c3b38c410f06 0x32a446e87330e06 0x93c13184bf098e 0x177431c84e509d2) (w 0x297a127c69d0f9e 0xe6c5428b390b82 0xa8e102833284c7 0x1494555802915d5))))) (q (q (q (q (w 0xdc41bf42ad9672 0x173459542b38736 0x32343a285850aca 0xed445143018c66) (w 0x16dc18883ef0602 0x323432c87070cd2 0x18cc23c868d0dae 0x332a180c5850b3e)) (q (w 0xcce0c0817d0102 0x16bc2d88cc30e4d 0xe5e57b8d0286e3 0xe7e30982270cc5) (w 0x18ac48287450acd 0x4f60d0813c8803 0x108601480231109 0x155a244c43314f1))) (q (q (w 0x160226dc1b303f6 0x1376316826d083e 0x14e621580651225 0x2a8c31982dd0e99) (w 0x1b8c261898c8a77 0x10fc21d81b11952 0x1b3c57883fb04fe 0x76402143fb8cbe)) (q (w 0x2ff4214443b83ae 0x1d3221fc5c904de 0x22e22b3c365117e 0x11842ec457d8b7e) (w 0x1d2432286df057e 0x16bc2cb874b0e8e 0x13400a823b03e6 0x2fec13086a1075e)))) (q (q (q (w 0x18ac39c868d0d4e 0x34d41f689bb0eb2 0x64c4fa42bf8a16 0x15c44704461850e) (w 0x6543d14571810a 0x164600d87e68b03 0x24922cbc63b0a0d 0x12c22cfc2c50576)) (q (w 0x309c0dc45b1971e 0x5f6678817c8b9b 0x149a2fdc35f106d 0x264c6b746299b2a) (w 0x17de48485f7117e 0x35e231bc4b51045 0x1a0a31cc60914fa 0x17dc6a5463b8bee))) (q (q (w 0x18fe4a281b88c7b 0x204c40682e5101d 0x190e6c28c508c83 0x1a0232acbdb0c19) (w 0x17bc0dc46578bee 0xda62fb83688cc7 0x223a334c5f716d1 0x17dc482466b8bee)) (q (w 0x19d611d85948ce7 0x63e0c9818f0f15 0x20dc3cd84611065 0xb0c18682168327) (w 0x9644e6421783e2 0x9662fb8aa70586 0x141a1b7c5f706dd 0x17dc28145078bee)))))) (q (q (q (q (q (w 0x18062fb86008a07 0x17f2301c5f70c05 0x17dc2ff45fd8bee 0x16e62fb85b88bff) (w 0x16da30fc5f70c3d 0x17dc30d45b78bee 0x14162fb85048c37 0x1872280c5f70a01)) (q (w 0x17dc1b5461d8bee 0x16ee2fb85ba86d7 0x263233dc5f7124d 0x17dc4e3467f8bee) (w 0x1a0e2fb87808d03 0x286232fc5f70cbd 0x17dc34646878bee 0x1a6e2fb87828d1b))) (q (q (w 0x18aa34ec5f71375 0x17dc4e1462b8bee 0x1b162fb89f88d57 0x21ba363c5f715ed) (w 0x17dc43946d98bee 0x1ba62fb8a6e8dbf 0x291234cc5f70d31 0x17dc684470b8bee)) (q (w 0x1bde2fb86f68e43 0x1a82393c5f71a6d 0x17dc46746a18bee 0xe0e2fb83828e8f) (w 0x1b0a3a4c5f719d5 0x17dc0cc46c38bee 0x56e2fb815a8333 0x5b2116c5f70459)))) (q (q (q (w 0x17dc40a416d8bee 0x1aee2fb86ba8e9b 0x2a9a3a9c5f70f09 0x17dc54147658bee) (w 0x1dd62fb8d348edb 0x26020c3c5f7030d 0x17dc3c3477f8bee 0x762fb801c8f03)) (q (w 0x1a3a095c5f70255 0x17dc594468f8bee 0x1e162fb89868f07 0xa823c3c5f713b9) (w 0x17dc17042a18bee 0x1e662fb8a8685c3 0x257a3d3c5f713d1 0x17dc11947af8bee))) (q (q (w 0xc062fb83008467 0x88211cc5f70471 0x17dc31a42218bee 0xe5e2fb83968c6b) (w 0x10020cfc5f7033d 0x17dc29d44018bee 0xfee2fb83fa8a77 0xafa2bac5f70ae9)) (q (w 0x17dc50942bf8bee 0x17de2fb893a8f7b 0x2aca3dfcc550f29 0x1fe44198831041e) (w 0x48c26b85b08f83 0x16c631688d91872 0x17fa3e2c6b90d35 0x1f1417e47cb9816))))) (q (q (q (q (w 0x18ac2858cbe8f8b 0x1d1464085648f9f 0x8142c187d18c56 0x18b423489c88fef) (w 0x1fde3fb883088d3 0x185240ac6a70d19 0x16fc293456f8ade 0xb0c54b45bf980a)) (q (w 0xce4311856e903b 0x1ff436f87fa8adf 0x183c30885568c47 0x197468d8830905b) (w 0x1f9c161860f0d1a 0x2a82428c6110ff2 0x1f641ab882d0526 0xc540dd880910a2))) (q (q (w 0x1f9c161868105fa 0x1fe441a868d0d7a 0x12bc41148518c22 0xc8430184b9092a) (w 0x17642ef845d1186 0xc0c16b82b70082 0x2024308862d17ae 0x183c418850b0036)) (q (w 0x16ec1d581bb0702 0x16242c389d517f6 0x20bc0b1850b0a5e 0x144413980b10f1a) (w 0x1ce432c88331062 0x216434e87590c56 0x183c30888350d36 0x6ec02e8c2882c7)))) (q (q (q (w 0x2e9c417852f17f6 0x20cc4188163174a 0x183c41a862b0e72 0x2d2a0b1c0ff10a2) (w 0x214400d880904f6 0x1f64107883301fe 0x1fe4346883102c6 0x2fea0b1c60f0c22)) (q (w 0x1f043ec43038a5e 0x6ec00d81d91012 0x83c67f87848b0f 0xd5c0e88a9e8f1b) (w 0x2284404878d0fb2 0x20bc2c387e70586 0x20cc41881bb0606 0x1ce434686bd0d4e))) (q (q (w 0x1fe430788350c56 0x20b43ec47c18c22 0x149c0d981ff0f1a 0x1444181882f0ab2) (w 0x1af435388331062 0x20d431587390d1a 0xc243f382c30c1e 0x18443fc81630f82)) (q (w 0x125c1c086368f1b 0x13844ea85d90972 0x1f6231bc62d0a16 0x149c0ff84db1a36) (w 0xbcc31b882f0ab2 0x1f9c42882c30f1a 0x1d640b187c10612 0x18ac34e865d0e72)))))))) (q (q (q (q (q (q (q (w 0x20c428888350d1a 0x18443fc860f1066 0x1d940a9864882c7 0x2c1028693019e) (w 0x1741358ba30396 0x183c288827303d2 0x1fe43ec81bb0a26 0x227c20c41e98c22)) (q (w 0x220c0bd8175154a 0x18ac32c85bb0d1a 0x1c840f487491066 0x5c293852b0a5a) (w 0x144459982f90376 0x1a3435e82c31062 0x144c30887f90c1e 0x17a406b8ada83d3))) (q (q (w 0xbfc2db46378bb2 0x1c0c23242ff8b72 0x11d43ae81170b73 0x17542ec85e90c6e) (w 0x6e217fc2ff0aba 0xec616b830d0762 0xb0c109820b05fd 0x1a743ac862b0cb2)) (q (w 0x185c196874901a6 0x197416185f51062 0x144c30887f90d1a 0x183c2888bc70762) (w 0xcb41098ce885ff 0x2a8440482810c9a 0x2f1c1d882ff03e2 0xb0c30788310a22)))) (q (q (q (w 0x18443fc868d0cba 0x24ac0bd878485ff 0x20c417982ff0fb2 0x1a3435382c30c1e) (w 0x9aa17fc6110ff2 0x1fe4139826b949a 0x157419646378c22 0x162432987630bd2)) (q (w 0x1f641d886370b6e 0x149c29685490e42 0xbfc17e81bb03d6 0x20c4288861703d2) (w 0xb0c0b185f51066 0x1964346865d0d7a 0x183c34e87590c56 0x136a0f4c6110ff2))) (q (q (w 0x1e3c2aa87d903fe 0x181c304852d078e 0x18ac39c81631062 0x7a441780410bb6) (w 0x183c34e87590586 0x23ea0f4c6110ff2 0x34b20ffc1630a5a 0x6ec5eb82ff836a)) (q (w 0x18ac39c81ff17f6 0x184430788310a26 0x7fe0f487e702c6 0x184430788150b0d) (w 0x7fc41781e90fce 0x12a43c088228763 0xe0407f890d0972 0xec4295830917ae))))) (q (q (q (q (w 0x7a43f381ff105e 0x183c288861102c6 0x7a6388866a82c7 0x1ff43fd878f0fbd) (w 0xec621e83f283ff 0x202c406878f0fc1 0xfce1618784878f 0x1da226dcbe306e5)) (q (w 0x2022293c35706ba 0xa446414549862a 0x19fa2c3c1b3177a 0x20c3a345898972) (w 0x19666bd85668c6f 0xd5c29387039012 0x87610e8cc08ec7 0x1bda3c2c60f1061))) (q (q (w 0x6cc01282050586 0x183c28887630b0e 0x1e3a37bc5a505da 0xfcc34d89010e6e) (w 0x171429686f70fb2 0x14443b1858706ba 0x1e1417685a50c1e 0x1e360e286a08def)) (q (w 0x1f641f9820f1202 0xd7437b82730522 0x183c28887630b0e 0x161e3c282ed0b4a) (w 0x1d7c3a08a550bd1 0xc3418886890ca6 0x18442c387f88def 0x6cc10d80248b0f)))) (q (q (q (w 0x1d8e1a687f8804b 0x1bda3c2c9010e91 0xc54102893d16aa 0x185c2d6836b065a) (w 0xb0c2878527046a 0x1cdc346865d0dae 0x1d8c3c2869b0eb6 0xd761ab880906ba)) (q (w 0x17fa3b1c4e30d31 0x1d8c05c85db0a92 0x1714216852d106a 0x16946b0824512ae) (w 0x21641ae85870a4e 0xdaa122c3570d36 0xd5e18a85ff10b6 0x7e21aec5930c3d))) (q (q (w 0x12fc27041f98b46 0x149e12c877e89c3 0x15262868c970ba9 0x1ccc1968721040e) (w 0x5440e281c30c9e 0x149c34082fd02a6 0x1a3432e86bd0586 0x1d22293c69b0eb6)) (q (w 0x1b620bac52702ea 0x11e43744527885a 0xed41c3447988be 0xde01b813e870f) (w 0xdaa1dac0350289 0x128c3354587862a 0x164e32088108947 0x12da2d2c5850f9d)))))) (q (q (q (q (q (w 0x22222e2c315097e 0x9f431b4641824e 0x254440842484fb 0x2c4427c842a8c6f) (w 0x1cce252891501ce 0x6c07f8b6d0ce5 0x19ca399c07d0e66 0x1e540c687638106)) (q (w 0x1ccc215418d8f56 0x6c0c6473389f2 0x63c3b1879a831b 0x22c43d8418d831a) (w 0x48c0c6418f831e 0x63c3c3418d81fe 0x19413682730036 0x39c25289150016))) (q (q (w 0x1ccc091818d0fb2 0x129448a80e7137e 0x14b4167418d8e66 0x56c354860b1066) (w 0x17c3ec865f0e9e 0x129427c801b04e2 0x8b202fc481085a 0x17c37689e10c16)) (q (w 0x1204252891509f2 0x2204226844b0a22 0x63404a84f90852 0x2c399806507be) (w 0xfdc07384a5122a 0x164031817280bf 0x17c25583f680b3 0x1ae0d0806a80bf)))) (q (q (q (w 0x1e443ce878f0f3d 0x11e023884a831b 0x63e0c2807913c5 0xb3e317829b1811) (w 0x1e45cc89df0e15 0x10840ae82cf035e 0x8c00286fd01fe 0x39c5ea8a990252)) (q (w 0x141c2248b8c80f3 0x3fc44986790e46 0x1bf42528685085a 0xfdc073805f0252) (w 0x10b422d80790fb2 0x4a401186850856 0x120c1be80e700be 0x12942558a1f08fe))) (q (q (w 0x5ca03cc3f709f2 0x18f421541af8346 0xb3e27c800b07be 0x10ac02d8055035d) (w 0x2db44f1800b07be 0x3fc03c8121059e 0x287c23f848301ce 0xfdc27c84a50956)) (q (w 0xfdc0738c9880f3 0x1ec447687f8859f 0x1a6436c883709d2 0x288400680ff0d8a) (w 0x4a403c8939085a 0x13e4073805f059e 0x2e3436c43df87ee 0x10b41ef86a90843))))) (q (q (q (q (w 0x17c16781291272 0x12942558a1f01ce 0xf7e03c83f709f2 0x11541ef82cf16dd) (w 0xfdc25584f900f2 0x1e740ca876280f3 0x27429c8cc0859f 0x144427c852504c6)) (q (w 0xf7e18a856684c7 0x2c0a225c7030fcd 0x98c0f2809d0a72 0x1b12131c4f915c6) (w 0x14940f2445593be 0x66c46c851683cb 0x3302240c02903ca 0x120422a87690532))) (q (q (w 0x194031806b03ca 0x98c22d80950856 0x2b8c01481290ed6 0x39c5ea805f01fe) (w 0x120c1be80790a22 0x12942558a1f08fe 0x9c2014c3f709f2 0x27ea031c09d0a72)) (q (w 0x10aa04ac89300d6 0x1560b9805900aa 0x16604a818505a2 0x60c3f382590ff1) (w 0x19ac32d80590292 0x1409480630fb2 0x11fc24180e701fe 0x13e425284ab143e)))) (q (q (q (w 0x17c03c83f70052 0x5cc05d837280b3 0x48421180af0072 0x120c0c2818f0016) (w 0x287c1be83e308fe 0xfdc27c84a50956 0x39c02c815d00f2 0x10b4304842080c7)) (q (w 0x2c0118121084a 0x2f5402c83e300c6 0x12ac50f837d01ce 0x1e41fb84f9094a) (w 0x2c011842a80b3 0x287c1be83e301ce 0xfdc27c84a50956 0x56402a402380f2))) (q (q (w 0x1daa031c18505a2 0xd145cc8699085a 0x263c1f889f4812b 0x1f9c40488370766) (w 0x1b3c5cc86990cfe 0x290a05dc65f0ee6 0x19404a80bb0c22 0x1f421586c50292)) (q (w 0x182c3df40958ce6 0x6340d182fb0a5a 0x1ac02a87d30e5a 0x19cc0a48083012a) (w 0x1af439b80630d8a 0x4a43ec868d0d36 0x16401180050336 0x120c23f80291672))))))) (q (q (q (w 0x2f54288837d08de 0x17c07380ff143e 0xfdc25584a509f2 0x134443e402380f2) (w 0x12ba014c4f90952 0x27fa02ac02309f2 0x1f9c0e282fd0586 0x19ac32d82cf1126)) (q (w 0x200202cc69b0d72 0xb0c30687ff11ea 0x71428e82fd0a5a 0x1cdc35c882f0fce) (w 0xa9c1a1801b0d36 0xd441aa81b906e6 0x68c07f80550702 0x27ac0948ce10fb2))) (w 0x6c002812d0046 0xab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,14966702233),(13,1581239),(14,1585350637557252128),(15,963884132261617799),(17,14161666199),(18,8486344547104082747565),(19,127008760782983),(20,8006855315719552426126),(21,37480131880795369365839920),(24,76473782548158868056817844),(25,136901748514982),(27,6235720156976914792583),(28,12886147105),(30,12215058455),(32,1666460512773005362),(33,1035949972367917177),(34,534850550383464911527149207686),(35,1135043459901522009),(42,65289632080517541068423307),(43,1040455770481967273),(44,8486340043502306844694),(46,96768768655499),(48,1126029114626760843),(52,905332936777318548),(54,118211393020039),(55,8191291231262745960587),(58,1121528812796190873),(61,1135044011470151856),(80,132504104468526),(81,113259563843727),(82,113261375783055),(83,1657386792527913033),(84,299616854535100679027463176198),(86,69521130730605173787492486),(87,10470228001),(88,102266863739049),(90,13577366650333239451665),(91,842268247806033966),(92,1139548161054572717),(95,71032878224385271357874344),(96,1004420926685913241),(98,117661637206151),(99,13893034119),(101,15975443353523175292945),(102,62871263855890825760309384),(104,8634112159971266789426),(111,307042983687456023622700843014),(113,8892389111500119351435),(114,9298244509318174482601),(116,3210107309380807507974),(117,14362787863),(118,127005875372078),(125,132504104444057),(126,106394327428013047157358624),(140,118477903405421912725274630),(149,100609273626650),(155,69521425950597084236365958),(156,9150666030035837517881),(158,4462667441651053929332178511077516),(167,1080977167783157775),(171,67404514350050245185061003),(173,1117024664420073655),(176,7969808679346547925142),(177,16980599024),(178,12618036865563303231567),(179,8634008573885799587975),(181,100615717068947),(182,463901001343385614),(186,32439284391969),(190,265742616732319766),(195,1585333595462623264),(196,10469515297),(200,72846414748457629229113520),(201,138554572406849),(204,8855364982675931365464),(205,8486434621845811880075),(206,569517707998417786829486104726),(207,48383813427217),(212,106115019964449),(213,1288113062150406158),(214,134702188298408),(215,66498041229166870657138828),(216,222104838832168),(223,31131758528153741401669642),(224,13208413748962376736809),(231,100616656707630),(233,9335174030109829619916),(234,1121523315976364201),(238,8892172917275381571719),(239,15975704609030874193934),(244,343),(246,72544183090809514660061227),(247,891425031574052344718489616454),(252,1139543210769096880),(255,886435798775119776134115835951),(256,128102769434758),(257,1666460520423522354),(267,777458383603781073609809076270),(270,932341891634405515),(272,128658296438834),(273,1085496717980688557),(277,2957639),(278,1117019166324744326),(280,76473192009122789901680778),(281,563012082002829344),(284,4464621016580431929376),(286,11437801047356919398438),(287,62126769430560),(288,824258249356419210),(290,139104395567159),(291,960732746783178471124440047654),(292,1121528813870252205),(293,7707625170971742303089255634182201),(295,1116978477884383260),(300,2176963524517500731407),(306,4787230567801684267853193982386351),(308,1612416770911297606),(309,11585348008042423607346),(318,508963386433069073),(324,33851841631294956146851856),(325,33852284366665173325643792),(331,132503433502889),(335,1040455771018895529),(336,15054128499941211496480),(337,1414224295198343194),(340,1058470170803527855),(341,1085495067438227601),(342,69823804979453883109982376),(343,8855306445777387389072),(344,11437373171306787553299),(345,69823657405504043890573454),(348,1318502717786347765770225310580742),(351,307042076919425948391274004518),(352,1612345298024603689),(358,118209782390931),(360,1277985),(367,15532680958410100195348),(368,117279825469335655615569952),(370,68727597834347),(383,1139547611030405301),(384,309519165923645180187874066480),(385,13208413754460539248678),(402,1135043455740772441),(408,9187564043225508741272),(409,14352854951277199802385),(423,1441214007527989280),(427,4464634540573453639712),(430,1711436584052170797),(431,1711499815500619868),(432,13577366650333239771216),(433,1585329197415661585),(436,1441214007528063023),(437,175926222979104),(438,96768432398351),(439,1441187618644951072),(440,2535600817008984088925786398326816),(443,220457719136328),(444,14020660488895653093483),(449,391856603189739542),(450,1010260021273981786426608025610),(451,13208332681419567013961),(457,8634112159968179781670),(459,6490532023206920968054703158140934),(463,9298240006267967332527),(464,8523395679932774555783),(465,1585329197147611168),(472,4169342507561641214001),(474,7969714099905612619911),(476,69521425946094037854437510),(477,916151798998420677817390448690),(478,1049465170840576134),(480,16711819465),(481,1855545174051389472),(482,105563317280823),(483,886435798775146797731880108079),(484,9261387053816064991401),(485,119310837670039),(486,69823436013043914066174088),(488,999913480378474635),(495,66524816007200),(496,8670987641421523443850),(499,138555177099433),(505,481917599413035034),(508,11142914397690499817510),(509,37783396339850306654568465),(510,121510599155912),(511,76473708761179823164465352),(512,549708249222767296874497179670),(513,132505983885488),(514,1121528813870227632),(515,131945757794336),(516,25994783138088232987738118),(520,1121515068162900149),(524,16107814993),(525,75264524660122166715080909),(539,1053968769124950074),(540,9335137998015014084814),(541,999899734335611001),(543,596754201993319784273983955086),(547,136905372475561),(548,16711835794),(549,136352328237088),(552,571996610649976672760817434798),(553,37781330205429911982964758),(555,131955422773392),(556,9187564043226314358990),(560,68727060570129),(563,8191327264458348617875),(564,75868581655987618347335880),(572,53882311598165),(573,122060220260487),(578,111225787599529898595065903),(579,68725382578205),(580,563012081130143773),(581,11806956639300933394464),(582,116560246309013),(583,9298240006267967332522),(588,1053968768856514614),(593,47834259308566),(598,1540331134025130054),(603,4464621020978478514208),(610,224306345377817),(621,132504104632480),(622,71032730835097308901007530),(623,563016480049340448),(624,544997684231725112),(627,13208990209714680438854),(632,9298240005716868702286),(633,16711876789),(634,16913244316),(635,1585329197147226129),(640,193520221225040),(641,193520221224992),(642,193520221159456),(643,193519952724000),(651,9150666051479267893455),(656,9150512907648506642489),(658,69823804979453883109982342),(659,14026473504),(669,123617277250579846629040160),(671,175926222913568),(672,297139463225581012236298698758),(674,869289297357963297),(676,8195009662498192237714924686901287),(677,1058448728514699409),(680,1585333594590093344),(681,292760366205812750),(683,8633913992795529773222),(684,9150666051479267508390),(687,106115422691473),(689,1630361895557636173),(691,4362534944),(695,16846266539),(696,6775032976425482109485291602706449),(697,172627285393437),(698,66526292607008),(700,91277847448039477437923375),(701,4169360520860974448654),(702,72846525437937515333279914),(703,68727597793372),(704,136349106503713),(707,1441218405574565920),(708,14563377184),(711,869293695874465952),(712,1581110),(713,9298276037814302277696),(714,33853944816841031007174696),(715,1585333595194130464),(719,32340795046248860879224838),(720,1139539913509036205),(722,563012083009773610),(724,62128313196576),(725,139101174358176),(728,9261387039519393898649),(729,1932087675817869326),(730,96218407903247),(731,1657386792527921200),(732,1751947539684941842),(733,1657386792259289136),(734,157240296472590),(735,596758736424482141547269578918),(738,4464621020428722692128),(741,1085462629361762350),(742,136904768323752),(756,112443752373287389384572978),(760,14905446625006609326090),(763,58827831959599),(764,9298280541413661024423),(765,1711506412973932636),(766,1693419988130267224),(767,1693419988130267192),(768,1693419988130136120),(769,1693419987324829752),(770,616567892931446430686386995406),(780,75264524664630714949877934),(781,208915598835820),(782,208915598835804),(783,208915598770268),(784,74962293209700666021634190),(785,8634112156669644849190),(786,1499200),(787,1040449725315760270),(788,8560329705972183736494),(789,424),(792,1612416773058781282),(793,68727262290027),(794,1950094375933706257),(795,7822351843439678726283),(796,136905372663980),(797,287),(799,98967791927438),(800,118209782341767),(801,56524034363537195447492750),(802,213856219643910),(803,138550343901216),(804,216055242899462),(805,218254266155014),(806,213308745809960),(807,222652312666118),(808,224851335921670),(809,224853617901608),(810,1121515066216489102),(811,43433863675930),(812,136343804370976),(813,3514655),(814,3547451),(815,413),(816,96768768434215),(817,1121531011685253288),(819,544971292731113504),(820,43433863675926),(821,428),(822,9187437903399454187670),(823,2139948428184489377798),(824,3318043),(825,2147663886),(826,33853944816841031007215656),(827,15975704552955713871886),(828,3383583),(829,1693419986251063352),(831,6174736416),(832,30790016974870),(833,48384350666807),(835,931039717331005828323848421448),(836,220455571390504),(837,216059672625224),(838,432),(839,7785300018),(840,3186983),(842,162179173138438),(843,3186987),(844,6174670880),(845,420),(846,416),(847,106114214764689),(848,26391433527334),(849,117112015798416),(850,100617461899411),(851,3547439),(852,139104932790485),(853,32438948806682),(854,3186995),(857,3350835),(858,7504798598752546588746912274677800),(859,3383607),(860,3449143),(861,238048629882912),(862,3547447),(863,36270136028414079079350296),(865,66527433523256),(866,2147696662),(867,1441187618443493401),(869,1693419988129865753),(870,9298212957725321977899),(873,208924121702492),(874,94912114086817258168262703),(875,3547457),(876,5906235424),(877,3099395317538511470598),(878,3219805),(879,58830784872486),(880,3219787),(881,222656742391880),(882,224306009833544),(883,3285329),(884,7785431122),(887,3318091),(888,3318099),(890,132504104411281),(891,503677388511116231227065908077701942927404),(892,3481935),(893,3514703),(894,10201727009),(895,130304208887976),(896,1697889498870243350),(897,136352327196704),(899,1441220604597829680),(902,4280040989702083723286),(903,3449175),(904,3514711),(905,19647221518752543628550150),(908,623996742093032377856596467912),(909,4575211411229903487004),(910,623996742093032377856596476104),(912,58827831918639),(914,8633913992243559088167),(915,58830784905258),(916,118210050842771),(917,616564870211069025041126121676),(920,72844680538322124993282214),(923,3449191),(924,3481959),(929,3416427),(930,3481963),(931,463901001410535438),(932,3959873562),(933,37480832969660159670714408),(934,113259361599510),(936,1666400589724663858),(937,35737886392352),(938,1000363755068018761908720402476),(939,136903627759817),(940,3416435),(941,3449203),(944,1058442681200550027),(946,32439284351002),(948,12886179873),(950,463919145969901590),(951,76171219020329538498928782),(952,15090724729618744590346),(954,58830449360938),(955,623994324020014200917109104779),(958,623997044324487282064853745838),(959,1745010702),(960,48384350666774),(961,1711436585663029293),(964,842273747645841542),(966,463901001410535466),(967,13208350699117684908079),(971,138551418642525),(972,97311141593120),(976,16912425077),(979,35737282281489),(980,71032878404550149320876171),(983,58827831894042),(988,74962256293718160435380270),(990,1711504762094985308),(991,9150449851753615007760),(994,30239925518358),(997,7626810005599242411798720026673208),(999,59380809392170),(1000,126451085828138),(1002,12013895848),(1003,12322934004626561294410),(1005,79169199677487),(1006,1572897),(1010,5792966772361025167496),(1019,130307833249963),(1027,72846414644858892733243558),(1038,1396163717200535590),(1042,1837530776347484185),(1044,113262583201825),(1045,126456722931745),(1062,14832836817),(1063,8634076139426289926282),(1065,128655746220065),(1068,3449209),(1069,3088705),(1070,69521020050158875686846614),(1071,119311441690777),(1072,13872496542763753201752),(1073,972895727079022663),(1075,3088695),(1076,1135043459364593742),(1077,68727597629496),(1078,842273747377684630),(1082,544999334170386520),(1083,9150666051479267770566),(1085,1040449725315334286),(1087,563012083009781840),(1088,116562259992721),(1089,3547423),(1091,11142297321521979711530),(1092,100617059221639),(1093,100617059246215),(1096,13824811023),(1098,968382781602865235),(1099,12282380311),(1101,96768432914478),(1102,124523824041323385426673696),(1103,113812808974422),(1104,11437526296992653131814),(1107,1288142746280001558),(1108,2629947),(1109,1139543212648366288),(1110,1044962122311065775),(1111,136904768675993),(1113,3514721),(1114,414379548592177184),(1117,3416379),(1118,1504315530608721934),(1120,86322065752122),(1121,3099395317540793450536),(1122,1040449725382910154),(1123,3481903),(1124,4612231002365173891104),(1125,136904768676044),(1126,102265050841121),(1129,1288131758478589966),(1130,891425033308082321392344514600),(1131,3416445),(1132,136905573982361),(1133,106114953126063),(1134,213310893555784),(1135,16980361403),(1136,1288072926284922897),(1137,842269349062525062),(1138,172627285434394),(1140,1121528813870309583),(1141,1121523864994111639),(1145,1040432130981970062),(1147,842269899086766219),(1148,932347939015483531),(1153,1035930179346415643),(1158,1121515066753458342),(1161,8634076139426088599690),(1164,126447528566823),(1165,126456051392551),(1167,9187564043223428407462),(1168,14564352146),(1169,1918659564040838266886),(1170,32340684347767820887670790),(1172,13208332681418425950255),(1173,11142315338119445266446),(1175,9150639008432972570679),(1176,8633913992245169733770),(1177,1396148323836420118),(1179,132505379938511),(1184,1139543212648267957),(1185,136355885293748),(1186,11745468558),(1188,8892330556458223648903),(1190,1135044010865778838),(1191,1135020363916157006),(1192,28110587807869520008265734),(1193,106114952986769),(1194,1711436585461702748),(1197,106114214731921),(1198,999917328870465671),(1202,134704738697416),(1205,9335174030110903435477),(1206,7084387452663326171179),(1207,1053968769527603264),(1208,1612417316439253030),(1209,1914056233065988110),(1210,9187564045425672847533),(1211,12953321521),(1213,1040450275608486038),(1214,517507299247044817684809220232),(1215,1139543212648243404),(1218,819734300642893839),(1223,1441220604597829664),(1224,1058448728716075162),(1226,13356005721448725102666),(1227,25390246454815972804149254),(1228,1121528813870252208),(1229,132502963167313),(1230,132505110650929),(1231,1020135437826175646525613670425),(1232,8892375597952793968813),(1233,1040455772025577647),(1234,1117021358502240355),(1236,1040449725517127830),(1238,9335178530411660304589),(1239,132503030800430),(1240,1657386792527921231),(1241,1085494518957400233),(1242,8892389088408227872910),(1243,106114214789265),(1244,1035925232752582790),(1248,968374536742699155),(1250,1139547609419579592),(1253,69521425946094587946287304),(1257,1288077325875019802),(1258,13208413754460270772294),(1259,14161469587),(1260,136904701575337),(1261,93469629595694),(1263,12483526683),(1265,10470162465),(1266,1396163716999209010),(1269,1040450275608510671),(1271,1288072926284955665),(1272,1139547611097399503),(1274,68723839205408),(1277,1288131758478589974),(1278,9335174030111171772494),(1281,1058442131310518414),(1282,203426093613138),(1285,203421664575586),(1286,3506368),(1288,16711876725),(1290,7969682573058819367055),(1294,9335178537559157080281),(1295,999917878962192582),(1296,15772401851),(1297,1121523315976626377),(1299,8191327264457341984921),(1300,1085497266461343889),(1301,1504253408134668358),(1302,123624987840968476690931730),(1303,1378133375638200343),(1305,106114416181405),(1306,62870636662092568835793031),(1308,100957481266335730660638790),(1312,9298276032309361516649),(1313,9224214310052061986962),(1315,1139543212648243401),(1316,118207768879242),(1319,8560329705972183711912),(1320,9187519002281500024982),(1323,188022327394323),(1324,9224457533572756660429),(1325,9187564032779745624237),(1326,136903762043084),(1328,136903761952921),(1329,136905372786904),(1330,136905372664009),(1331,175934745804832),(1332,139104932921525),(1333,7261399777570449922926840881152070),(1334,846851936088311591789258203212),(1336,1612416766616059942),(1337,108208048433055081739894822),(1339,224306345467980),(1340,68724845707293),(1341,16980467934),(1342,136905372663977),(1344,1288059731944095769),(1346,1044962122311327951),(1348,1288129554824822810),(1349,136903694917813),(1350,9187564044322335940742),(1351,3408064),(1354,136904768684149),(1357,11806479192864816627729),(1358,132503030833198),(1362,1288077325875019790),(1366,9298244509318241714379),(1367,9187564043225576104141),(1368,8670969628123868012742),(1369,11142342363015744405542),(1370,9224214310052397531275),(1371,1085494515534741673),(1373,13355924648406880313355),(1374,8523373161384344993938),(1375,1040449725315375251),(1376,9224430507025914781835),(1377,160950038866115298091547713542),(1378,195614173428622344027323498511),(1379,1058448728514699406),(1380,1085484072456011919),(1383,139104932790453),(1384,1139547610493059240),(1385,76473782584192613549408465),(1387,563012083009577008),(1388,1121528813870399686),(1391,138555177107636),(1392,1117024664621359281),(1393,8191327264457341853834),(1397,968387729405624455),(1398,1116992771535577142),(1399,224854087524358),(1400,11806479223652350337056),(1402,1747432393037717551),(1404,1819489987075645487),(1405,1126002723327918234),(1406,1085463728873414798),(1408,1085463729074946190),(1409,8486322025257252274310),(1410,896312544523829383),(1411,1085463728604979342),(1412,1044962122311000233),(1414,12953387165),(1415,136904768585881),(1418,1040428282691272873),(1420,12953542824),(1424,9150670557827942441133),(1430,127005875363990),(1431,132505178595344),(1433,1396148323836420134),(1436,1040455773166624934),(1441,9150620988537844391975),(1446,1121528813870399654),(1450,15704318051),(1457,113259361722383),(1458,12322888959833724805134),(1462,12886081569),(1463,1245217),(1469,1504264403250921486),(1470,927847080649941007),(1471,164378196393990),(1472,127008760971335),(1475,131955220938833),(1478,16644243545),(1482,1139543212648366256),(1483,968374537145409671),(1484,16912711773),(1491,127005875372207),(1493,9224457533572756398253),(1495,9298280541413661114535),(1498,130303873360038),(1499,1585329197416046624),(1503,1121528812057993369),(1504,132505379938449),(1506,13355929156955920621615),(1507,1121523315976298665),(1511,106114617516192),(1512,4726370957172189611122971573862534),(1514,16443400338),(1515,102266863780006),(1518,9298280541963685331113),(1523,1121531011081502901),(1526,927841582420713487),(1527,1441220604597764128),(1528,1121528814205788361),(1531,138548935098401),(1532,1049437680969285774),(1533,1612347497450889254),(1535,15906275496),(1539,96768767614991),(1544,9298194954321929101383),(1545,12282405014),(1549,12483748006),(1550,9187577558970112794774),(1552,1612380483001057383),(1553,138554170392762),(1555,16712007861),(1557,1121523862846480534),(1562,1612416766884765734),(1564,118209782366361),(1565,842273747646120104),(1566,138554908500148),(1567,1135039055613829232),(1569,224852074258438),(1570,1841985993033531402),(1577,842273747176317063),(1582,76171551088751611135533226),(1586,127005875388591),(1589,8389599324),(1591,1040437628540108969),(1594,14967038030),(1596,102266863665299),(1597,10469466139),(1601,75264524642109965081100456),(1602,66526628151328),(1603,66526359715872),(1604,1085495067438088337),(1607,1504245711217672239),(1609,1396163716999208998),(1611,1819518574713471015),(1615,222654258888719),(1616,96768164479022),(1619,1288055334098911249),(1620,222659493994568),(1622,98967926202513),(1623,224308761436232),(1632,932341891634380939),(1637,213858971246598),(1638,136905574195431),(1646,106114953052317),(1648,106114617417881),(1652,213858702778378),(1657,1288059732145324039),(1658,563012080190742560),(1659,891425031574052344718489354278),(1663,767614100285683728870908674075),(1664,2029376059480614297610),(1665,2176950012070290743302),(1667,2176963526717933445159),(1669,1000367381845491118793814278184),(1671,1139543212648169648),(1672,532536),(1674,1121528814004240556),(1675,36271058496239748084465688),(1677,1414189110826254383),(1678,132503232192657),(1682,837770148085883052),(1684,4362469408),(1694,1010267275345448851108805279782),(1695,7261399777570449922909246547361830),(1696,2398310943704054120463),(1698,102816418168989),(1699,12550733981),(1700,16643727447),(1702,3288653839),(1703,19646963250823611354791942),(1709,12214525975),(1712,136905372786861),(1713,11610996782),(1714,2914846787819471519759),(1716,11142045110595588571147),(1728,1121528812259319953),(1730,842269349196734606),(1734,824254950418817166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499051 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f41a188c500b1 0xf6c3ec81a30036 0x189c02c405f80e2 0x18dc02f805b02b2) (w 0x4ec42f84d107b6 0x1f6402a84a9026a 0x4a409680ff19c2 0x28ca02ac01b000a)) (q (w 0x1c41aa80c3054a 0x14a402c405b80b6 0x2b8446d87d9055e 0x56402d837306a2) (w 0x217c26b81a30036 0x19ac459850080b3 0x6bc27184b9170e 0x33202dc85f00e2))) (q (q (w 0xd540dc805b054a 0x1c402c897d06a2 0xf2c09a813b10be 0x4a40d1812d01fe) (w 0x16602a801b000a 0x19ac40b86fb0829 0x7f41b9405b96c6 0x17a031c14700bf)) (q (w 0x6c00281290346 0x4a40d18147161a 0x1ae02c801b000a 0x1f9c41781c507f1) (w 0x1f6400d868d0d4e 0x1c41cc83cc80e3 0x22f2038c457161a 0x19c1e7866b0df6)))) (q (q (q (w 0x1f645b180a5045e 0xe0402d4079970e 0x19c205856b10ee 0x1f644ec807907ba) (w 0x16e5c38457014a 0x71434686a707f1 0xdfc3f3805b105e 0xd5400d87d900e2)) (q (w 0x4b45e78343161a 0x4cc02c80550346 0x6c002812901f2 0x1ac0b78171161a) (w 0x140948b0d12b6 0x5a403140558036 0x16402a81a3161a 0x3ec00d80050252))) (q (q (w 0x15600d80050252 0x17fc30185dd008d 0x16e179875280b3 0x8e4f5802312f5) (w 0x18e4c7821717dd 0x16644bf8aaf1439 0x1ce431540678046 0x8c42688c480d7)) (q (w 0xdbc2da818080e3 0x311203cc6d71106 0x2bec65640958202 0x1442052c62d06da) (w 0x218c2ec40bb8c26 0x132c33f40c38a32 0x2fe0d980be819b 0x1d2a073c951093d))))) (q (q (q (q (w 0x3e611d827b04ee 0x1b3c1a781390acd 0x21ea07dc3650cbe 0x17f2096c82301fe) (w 0x4ce29a8519075a 0x165a09ac4391281 0x13042834139897e 0xf840308ab48277)) (q (w 0x7ec01940618c5a 0x36340dc41478c1a 0xc609a803082b3 0x145a09ac2050d55) (w 0x28a0aec02309ae 0x193a0b4cac70a96 0x279417e8c970392 0x3504350416f822a))) (q (q (w 0x5c631588c71256 0x203a0b9c50b1081 0x57c4ef4183832e 0x1560048054831b) (w 0x1142018c60f0061 0x2af4011418f89f2 0x6ce4758c2a835f 0x19ca0e4c2731a51)) (q (w 0xb1417e41e5822a 0x31e42968c2083fb 0x76448f422f8c1a 0x1ae0358bfa84c7) (w 0xc5430085cf05f1 0xa9e0dd86de854b 0xabe0ec829d100d 0x359204bc097160d)))) (q (q (q (w 0x2baa167c38914ae 0xf4c55d4127824e 0xcb4027832e85f3 0x9c603e8270865f) (w 0x1fca1b2c96d1019 0x65c4094399832e 0xece15f87ce832f 0xf2e1c485b30cd5)) (q (w 0x161a1e6ca491429 0x23921eec8e51152 0x1a7c58643e18d92 0xf141fbc79b07e3) (w 0x4bc01e87e711c2 0x2eba1fcc66b0cb6 0x9bc0da83e7088e 0x20d414c8b19068a))) (q (q (w 0xf143ec807d0f36 0x19cc47089fb0632 0x4bc01e87e70cd2 0xfe61fc866b0cb6) (w 0x9bc03c82991011 0x1f6403e879b0376 0x19a433988e105f6 0x4bc1fc803d0fce)) (q (w 0x1a3435e866b0cb6 0xfe600d8a6680f3 0xb8415084c9195d 0x1b3c3e3835b106e) (w 0x194432287730e46 0xb8663a808d0112 0xb840c682250149 0x8d40dc82cd0016)))))) (q (q (q (q (q (w 0x36340a4864f0362 0xc6c03e88e10f36 0x22404683f9063e 0x19ac32d86c50ce6) (w 0x6c404865f0d9e 0x1e433487d903ae 0x55c3fc40a598ea 0x52c0a8800b0f8e)) (q (w 0x5240eb80a5019e 0x23843cd8d8d0d8a 0x19cc03e866b0cb6 0x31d403c86690fb2) (w 0x2f5c253890c814b 0x294019830902af 0x1b3c1fc8323106a 0x1e400d88090cbe))) (q (q (w 0x10bc38d40a598ea 0x321c2a8886b0cf6 0x20d45c68323019a 0x197c3b38723025e) (w 0x12e41508836819b 0x2bbc066860906b6 0x6b43fc89df031a 0x6d40db83050596)) (q (w 0x6c404865f0e46 0x40c07f8c7500f2 0xfac34c40cd814a 0x19ac37d842f0826) (w 0x4c6098836a835b 0x2ffa0ebc01b1012 0x20d42e385c90a9e 0x10b43cd899f1a3a)))) (q (q (q (w 0xe8c283819f1066 0x1c8c36780cd03ae 0x1e400d88090cbe 0x20c2066c0a518ea) (w 0x7643fb419f8fa2 0xa7457e85c71a1e 0x20cc2168837160e 0x4c41d185070542)) (q (w 0x1f404487d9012a 0x27bc0bf86570f36 0x1b3c40480a5019a 0x19ac32d865f0e46) (w 0x1e663a80790036 0x55a04ac6c70591 0x3c0ec8b2d0066 0x1122052c0790f62))) (q (q (w 0x135c1de84b313ae 0x3c091888b115e 0x1e427c80a50f62 0x277c1518436814b) (w 0x684321826d0ec2 0x50c01f80b3017a 0x2c1bd84830282 0x11744eb85d908d6)) (q (w 0x351416a40b39116 0x1a4070848d05c6 0x2cc25983a506f6 0x13e461c888b056e) (w 0x1d6c0608123001e 0x1a6346869b0cba 0x3c059c1231659 0x5ac005406980d2))))) (q (q (q (q (w 0x32409e8a350126 0x1e6c0d08073051e 0x3c31680b91732 0x304c4a181b909c6) (w 0x1b6433f842d086a 0x48c06080690972 0x1e43d880a518ea 0x1ce367858680d3)) (q (w 0x20240dd831505f5 0xd6c656835904de 0x13a427588370f8e 0x11dc38a88dd099a) (w 0x68452483b48127 0x290c3e38ab511c6 0x332c067814b0ff2 0x5ec3cd80930c8a))) (q (q (w 0x1f40428089011a 0x1a43d8800f0c5a 0x1af42498c7500f2 0x2160a484b90d1a) (w 0x104c088810b132d 0x11dc0428673035a 0x1a6436c866b0df6 0xba45fc408598ea)) (q (w 0x1f44a288af11b2 0x15441d68835082a 0x1e43d8800f010a 0x197c39186d918ea) (w 0x2e62042c66b0df6 0xbac56781410342 0x3c45788d917f2 0x20d2049c00f1b0a)))) (q (q (q (w 0x1ec404980a58b0e 0x1a6432f86cf00f2 0x2022049c6d90972 0x1e43d880930abe) (w 0x24c47287f88127 0x27bc346865d0f36 0x1f436280ff18ea 0x214335865b02fe)) (q (w 0x24e3248118810b 0x21603480850fcd 0x67a05cc0690fcd 0x143c2be8061040a) (w 0x1bd440440618b06 0xa744cc883507be 0x1724030842d0f36 0x10d43cd829d0b8e))) (q (q (w 0xdb2030c419085a 0x196c0bf8765040a 0x3dc1e640bd8cd6 0x78c37f826f00ba) (w 0x135c53e89990afa 0x20242c38a35106a 0x2f463d8ce10342 0x171c2e480610ff2)) (q (w 0x1b3c20c879b053a 0x10b421a80b90cbe 0x1a43d8800f010a 0x17663a84f900f2) (w 0x2db2030c1050cd1 0xa642a2828f051a 0x1a40c2837280d3 0x3c03cc185179e))))))) (q (q (q (q (q (q (w 0x2e602e87dd010b 0x17605c8b6f00b9 0x1f9a05ccb990331 0x11ea05ec01b02ea) (w 0x327c0d840c180ba 0x15602a800a8193 0x33a43bf40cd8242 0x3860c289b6819f)) (q (w 0x3840dc40f7961a 0x23344ef874881c3 0x3dc1a0801b0fce 0x1bd45b740e181c2) (w 0x4c60c587cc8233 0xba45fb88d9049d 0x4c45b780e106a6 0x38607b818b0232))) (q (q (w 0x70c3268ccb019d 0x97c1068207037a 0x33e34686a704ba 0x8a07bc0e10351) (w 0x6e2014c87b0052 0x15201bc121006e 0x3844f18b6f023a 0x13541df84b480ab)) (q (w 0x17c01f411980ba 0x3845b781850232 0x61402a813f00aa 0xd5401b403f96de) (w 0x6144f180f7007e 0x1e9201bc0e116de 0x84100403f832a 0x33402e8145096a)))) (q (q (q (w 0x3c40c284d70c1a 0x3844f18b6f006e 0x1562f382de8043 0x3844f180f719b9) (w 0x5dc12c879280bf 0x152066c19502f2 0x1e4c0678d07061e 0x1a9c12e825f0d36)) (q (w 0x9cc06681950d1a 0x17742fe40558b02 0x1f6402a8372819b 0x1f9c0c28343179e) (w 0x278c01080ef0036 0x8602f803701c2 0x8401f835913c5 0x12e4011402181c2))) (q (q (w 0x8601087dc806f 0x1f6201fc05d144d 0xa743ec40558136 0x7e00f816680bf) (w 0xdda067c9770e8d 0xc9c35f86c106ba 0x38416e861c81c3 0x178c25d870c81c3)) (q (w 0xeac28340ef88be 0x13a46578a770942 0x4660468aee81ef 0x1af403e872505f9) (w 0x1b0a08ec68d0ce6 0x1b7a090c6d91336 0x1dd2098c013002a 0x1f6209ec04f00a2))))) (q (q (q (q (w 0x174411413f8436 0x5160ee87d88283 0x52e3d884c10281 0x127a0abc05d09f5) (w 0x216435c870f054a 0x5d609e817e82d7 0x5402483ef01cd 0x19cc33f87110756)) (q (w 0x1b6433587810d8a 0x52c0a08107002b 0xf14367836a81cf 0x52e40487e70cbe) (w 0xaa420f8ac70371 0x5e601c80e682ef 0x1bf205fc28d017d 0x39c0bc80af07e2))) (q (q (w 0x2fe00d80be815f 0xf2a057c0af0f61 0x3a4044817f00a2 0x1be4515843102ca) (w 0x1b6408988830e1e 0x1a3434d862b0cfe 0x502073c3890eda 0x2cb400740e99a92)) (q (w 0x5407f8d5b015e 0x306a0b2c0e90282 0x3c0ec81798066 0x72a0c5c165015e) (w 0x13cc31f41958d2a 0x3c0ccc67300fa 0x2bc0b284b913b2 0x59602e818b01d6)))) (q (q (q (w 0x5940cfc0eb0029 0x59602e818b1046 0x1dfa0c5c2171265 0x1a4c324808902a6) (w 0x24cc17e83170396 0x6a634686bd0586 0x20d20b2c7dd02c9 0x161a0b5c80902d6)) (q (w 0x5ac41a88090da2 0x208a0b5c823022a 0x317426e41cb9a92 0x62c5f741d78b42) (w 0x62e36b86bd0cba 0x14b430188671665 0x90414b81b883bb 0x28ac53641e3815e))) (q (q (w 0x8365db84330712 0x2c3c304854d17cd 0x2bc5df8a610372 0x55c56081e2849f) (w 0x3c0b2850f1756 0x1f9a0f1c62d015e 0x50402e8d4902d6 0x55c52c824f03c6)) (q (w 0x3c0b2850f1756 0x75a0f1c62d015e 0x34920ebc62d043e 0x2b04057824102ee) (w 0xc5425b421f8c5a 0x352441a88330fce 0x75c10f81411012 0x594287815703c6)))))) (q (q (q (q (q (w 0x2fe2120c0af001e 0x183430488370bda 0x5403e818b0972 0x1f9c07586730d1a) (w 0x94412088090ff2 0x87c0a0855b00ba 0x143c0ab81e303ae 0x62e057800f02ca)) (q (w 0x62c0bb8349073d 0x3c0ab81e303ae 0x5de0b2850f015e 0x62e30682691219) (w 0x12e424a8a050c11 0x3fc3ea830483af 0x2c40748823002a 0x3a602e80af001e))) (q (q (w 0x12e40c58b5503ad 0x1cdc34e87591046 0x25c20c5c05d0d36 0xc2461581bb0a5a) (w 0x3a40c5801501fe 0x208c34d87370372 0x3c058882f00ba 0x3a60b28177015e)) (q (w 0x20c20c5c165105d 0x172429681d780d6 0x90c0dd8b01083a 0x3c1488b21176a) (w 0x78e0bb8165015e 0x8bc29684d91341 0x6ec418800b17f6 0x1a6c39b81e317ae)))) (q (q (q (w 0x8740db888b02ee 0x3c0ab80e90522 0x171a0c5c18b015e 0x86c136824d083a) (w 0x18e441a41e38522 0x3fc00a84b9097e 0x2bc007814110da 0x2bc007815703c6)) (q (w 0xa4401241578316 0x29f40758198804b 0x174057800f0396 0x55c411819f0972) (w 0x6ec0eb415780ba 0x72c3068bd70a5a 0x1740bb882f0972 0x62e07481b702ca))) (q (q (w 0x138443a8c970605 0x11e41c386e31066 0x1a6c39b88310a16 0x75e33f86d907de) (w 0xc142ed82b70441 0x75e0eb8835183a 0x8d40c5801501fe 0x3c411882f01d2)) (q (w 0x5940bb8157015e 0x51c0cc40e980ba 0x5425c84bf106a 0x2bc007886d01fe) (w 0xcc1a68bae828f 0xce0db84bf106a 0x5407f81d7105d 0x5040a382350066))))) (q (q (q (q (w 0x55c057800f01d2 0x1b6a019c17702ca 0x295c1e98b65011a 0x1f5c219820d1456) (w 0x1952074cbb70712 0x454552819900fa 0x72c3f3866b0cb6 0x17441180af001e)) (q (w 0x67c01981418972 0x1f7402e80331046 0x20dc230879a8067 0xfa437983d6828f) (w 0x18a0abc0510ca2 0x1a7445d865f0d9e 0x5f20b2ccf500c7 0x1fe402e80eb13be))) (q (q (w 0x3384019801b0fce 0x5de07586c480bb 0x2bc007805d0065 0x17604280ae801f) (w 0x6c02e81410cfd 0x3c1a287970066 0x97a007c03300ba 0x20c2019c26103da)) (q (w 0xf7441a405d8bee 0x2cb43f387f91012 0x195c36287d901fe 0x1e6a042c9df0ed2) (w 0x29ec2168435055e 0x28ac38d40af801e 0x2bc6438c850986 0x29ec28889a30702)))) (q (q (q (w 0x22cc2a886fb0c2e 0x2e9a057c00f0cd6 0x2bc41b89f504e6 0x15c2057c625106a) (w 0x161c3f341418972 0x2bc404883502fb 0x1a3436b808502be 0xd5c0e640858fba)) (q (w 0x1b94349853d0bbe 0x5c32886490e82 0x6464740af84ee 0x342c377864f07ae) (w 0x2bc49582610656 0x54c0a8827704ea 0x6b432b88a70a7e 0x1fe440488350aa2))) (q (q (w 0x2143ec808f0fba 0x1bec45986d70d4e 0x19ac34687590cb6 0x10342d68513151e) (w 0x2e3419188c8810b 0x154a057c8350f62 0x9cc07f822904e2 0x2e9c5968c790016)) (q (w 0x20dc05781d91116 0x29ea0c5c00f14f6 0xff40384199801e 0x183c0118067148e) (w 0x1c601b882280cf 0x188449885c107a1 0x67e00781d911e6 0x96c22682730321)))))))) (q (q (q (q (q (q (q (w 0x1e9c10786a70f36 0x268c0dd87d90d1a 0x19c28888311672 0x31e400541918736) (w 0x16fc0cf809d03af 0x29ec00f8511115a 0x3c3fc819103b2 0x6ec03e892a803f)) (q (w 0x67e007852b0852 0xadc36e857309dd 0x6ec0e683070d26 0xbb418e832102e2) (w 0x1e6409041e3841e 0xe0424e845f03c6 0x3fc0868113033e 0x19fc2ba801507de))) (q (q (w 0x1e6c388844d0396 0x1e9c50686a70cba 0x66428888310d1a 0x644411801f0fb2) (w 0x20d440487f90a26 0x7e30b8085102e 0x486007818b1845 0x217c2688ac91561)) (q (w 0x8c1cd80af0052 0x216c2fe4029801e 0x170c139852d17de 0x17f2057c5dd0b8e) (w 0x1b5c42c8bef133a 0x160c30d877b0ef2 0x208c6a485dd015e 0x1cba057c8350052)))) (q (q (q (w 0x113409c879b0196 0x1f6441a80af085a 0x602014c0291046 0x5c464f8ccb002e) (w 0xaf44418af915ea 0x1a344fa87af058e 0xa4418820f0e42 0x1fe441b81210fb2)) (q (w 0x20240428817003e 0x19c0e5816a803f 0x7c3f38085102e 0x12e40dd81dc8053) (w 0x19e0118b39150a 0x208c4f286b700e5 0x205c014851100ce 0x202441a8315010a))) (q (q (w 0x1fe400f87e70586 0x232401b80ea8053 0x205c014883708a6 0x1f9c18a87f9010a) (w 0x1f744048835003e 0x1f640598822803f 0x16a411c8575171a 0x205c41a88330866)) (q (w 0xf7c3f34029803e 0x20ca014c029106a 0xde34686d70916 0x19e14384411139) (w 0xda042c00f0c5d 0x1c425b40af803e 0x20cc3f385c5062a 0x2bc014801f106a))))) (q (q (q (q (w 0x141200fc8090fba 0xa82014c42f09d2 0xa418d8653098a 0x220c37d814080e3) (w 0x3c346866b0db2 0x2ce2198238815f 0x2b12065c1cd1ad1 0x34a43398281050a)) (q (w 0x2be21a80ae8243 0x154437284c30541 0x82c19641398052 0x5ae0ec81d68283) (w 0x46633981190d89 0x464088810b0ca1 0x60611f87fe82e3 0x62e0bf87130a7d))) (q (q (w 0x1f6444489d7026d 0x277c25888310f5e 0x1fe432d89fb01fe 0x10a09bc00f0cd6) (w 0x20d43ec81918c82 0x8b20cfc00f114e 0x222442e41dd801e 0x3c25a84b103ba)) (q (w 0x24844ae830883c7 0x78c00781dd000e 0x19ac32d819f01fe 0x20bc0738816833f) (w 0x67c00f88230396 0x67e32c87e7003e 0x10b41ce85751045 0xffc1f184270856)))) (q (q (q (w 0x72e00780051292 0x72c04c87db1a51 0x20d402181670fb2 0x3c0cc819f003e) (w 0x20ca0cfc6590fce 0x15d2059c8170166 0x6420e5c8230832 0x1f640e587e7001e)) (q (w 0x7c0cf88350166 0x29632f86cf014a 0xc742ef83b10055 0x20bc25b8861087a) (w 0x12fc0c383ef1066 0x10c03688230aea 0x3c32f87670e46 0x197c367883502fa))) (q (q (w 0x67c30b80a5003e 0x29630789ac8057 0x5fa059c00f02b5 0x19d430d415b8112) (w 0xc84274867482fb 0x263c57884df0c36 0x1b3c41b85dd13ea 0x156c41a865f0ee6)) (q (w 0x17fa0c3c5ad0056 0x1dcc26184c70496 0x177432f88750ece 0x1ffc40187fb0a5e) (w 0x7c05941919002 0x20cc0b287e6833f 0x64441b819f02cb 0xac2ad8187003e)))))) (q (q (q (q (q (w 0x162c1fd8442830f 0x4e4694857f0d32 0x1ac435986e71952 0x161c164419f8d5e) (w 0x4cc2ea80dd033e 0x1d9c39b875b15e2 0x1a6c2d686d71166 0x177433586e90cbe)) (q (w 0x1fec21b81910d1a 0x64640087fd1006 0x15920cfc02b106d 0x3da0e5c20b0b1a) (w 0x78e3298823020e 0x13a418e832102f9 0x27d426f85670ee6 0x2c842ab417d8cbe))) (q (q (w 0x1eba0f6c00f0876 0x5f40f687d91a06 0xc8430d85830476 0x159c3b98273063a) (w 0x10c006865f13ea 0x230a0f6c00f0b5a 0x1e0c24c87e90266 0x139418a831d0642)) (q (w 0x1d9c3b9873709d2 0x1a6c26f856702fa 0x17740f685dd0cbe 0x6442d6819f106a) (w 0x5f600f802b030e 0x12e4023803f0649 0xd408f802e807f 0xc8c41087bb0132)))) (q (q (q (w 0x10c01f86030b52 0xbe0078a411096 0x12dc02c80ff1129 0xb0c18a86810bb2) (w 0x6ec1c0802f0fe2 0x19c18189d50f4a 0x2114424850b1482 0x197c3b3883f1096)) (q (w 0xbe34d875b0e6e 0x14ec2c280a7195d 0x20f4421884712aa 0xd632f87730e9e) (w 0x4ca01fc3711081 0xb9441d88c30a16 0x13a4272823b007e 0x177457884df0c36))) (q (q (w 0x27d44c781f1006a 0x1d9c3b98737005e 0x5f432f869b0d9e 0x61c015801f0322) (w 0x82c11d85648057 0x193c03f817e805f 0xccc0818101072e 0xc6c0d8864d0512)) (q (w 0xac404403583e2 0x3c49b84288057 0xa1414082b8807f 0x1f62023cd290112) (w 0x2be4694405982ce 0x197c3678af1193e 0x2d940ab841680cf 0xa7451440998226))))) (q (q (q (q (w 0x3de32980f68203 0x2e52015c7dd0055 0x191c20241038392 0x47e1e086a306fe) (w 0x40c08f81c91331 0x2f02081c02b0a86 0x183c4558ad30bd6 0x191c4cc411f8b32)) (q (w 0x1b6208fc543023e 0x47c2168a630972 0xdfa081c02b0206 0x6e208fca5d12d6) (w 0x7dc53481579ac2 0x150c511811f080a 0x1164611802b169a 0x3c01581030a22))) (q (q (w 0x1c7c0d684ee8207 0x4840b8847702f6 0x1f9c0a986d90d32 0x1d243f3411f831a) (w 0x5f6142836e82cf 0xa1414081111585 0x1d2469481210ace 0x20cc40b87f90fce)) (q (w 0x28e201bc103006e 0x1a2c1d683b706c2 0xc440be41038dc2 0x2360468cf282fb) (w 0x18bc01a85b10f61 0x3c3fc85ad04a2 0xaf40d6874a806b 0x19740478d1b178a)))) (q (q (q (w 0xe2427341878d1a 0x1f6401a882301ce 0xb04694802f030e 0xc4418850b0ace) (w 0x205c3fc85ad106e 0x196c32f86cf0a1e 0x20bc34d87370cd6 0x8d44e0800a830f)) (q (w 0x2c401a86410ec2 0xef425a403584e6 0x24c45784d7001a 0x54407f80710f62) (w 0x195c334827502a6 0x2bc3cd80350fb2 0x1c8c40b82ed0926 0x27d40f8866b0cb6))) (q (q (w 0x197c36787f9131e 0x13f43de400d801e 0x208c0738a6d0972 0x1bec3b9855b001a) (w 0x1c8c014866b0e22 0x308c40b882f0cbe 0x2a3c3a181870c2e 0x3600780370056)) (q (w 0xea41d286a9143d 0xeb45168118806b 0x54403884cd070a 0xa14140871702a6) (w 0x263c01481030256 0x17d40cc883713ea 0x1bec36c869908ee 0x156c106855b0cd6))))))) (q (q (q (q (q (q (w 0x197c3a787230d9e 0x40e33587110df6 0x3c41b80350e35 0x4662968a94806b) (w 0xd2095c87f0c66 0xac320813702be 0x208c25e80e8806b 0x142c2b1812b006a)) (q (w 0x8fc3ec81031062 0x11dc37d87110e86 0x19ac54787230972 0x20cc32f86d90d32) (w 0x1fe44178419102e 0x36006802b006e 0x62a01aca0302b1 0x2344c7808f061a))) (q (q (w 0x205c3f3883700c6 0x19ac32d865f0d9e 0x143c2ad80310ff2 0x11c08f817e81d3) (w 0x205c3f38833011a 0x19ac32d81650832 0xdc07487f9008f 0x52a074c55b001a)) (q (w 0x3c22e860509ae 0x208c231816e8207 0x1042ec85db0206 0xb0c28582f9005e) (w 0x205c3f388311a52 0x1d6c35c87f9105e 0xac54787430d36 0x345c29880c2805f)))) (q (q (q (w 0x158c07f80eb022a 0x41428584b908ee 0x1b6434c82c30242 0x205c3f38833008e) (w 0xbc3fc882f0832 0x2a3c39b875b0e86 0xdc01585f50d36 0x1ea006c0e9001a)) (q (w 0x1065f7802f84e6 0x39a023c4d314c9 0x2354184407b94ee 0x19cc3b880ff0e82) (w 0x1a6c39b866b0cb6 0x3a60f581948187 0x2ac081c3f713f5 0x47e335865b0e9a))) (q (q (w 0x56a090c4d70079 0x20dc09c817115de 0x196c32f8723106a 0x28442eb412b8cd6) (w 0x6c09084b108ba 0x3c07f869b0eb6 0x208a09cc2c3026f 0xb0c08f8115026e)) (q (w 0x4c0d4411f8ff2 0xbf441a881702a2 0x196c33986c5114e 0xb0c34d86b90cd6) (w 0x52e0d385aa826f 0x130c2ef857b0d0d 0x1bac3a086e50722 0x23c32b81ad15de))))) (q (q (q (q (w 0x2bc3cd814b0fb2 0x205c01e85510256 0x4540888823106a 0x1c8c289801b026e) (w 0x1fe408f865f0ece 0x3a417e411f8b22 0x3a6161893302a2 0x234c00d8ce10079)) (q (w 0x21ec03e866b0cb6 0x47c08a882301fe 0x174c1ac87a08257 0x20d4095818f0a12) (w 0x1a6c32d875b11a6 0x11f422e801b0cd6 0x21ec03e80231352 0x47c07f81151046))) (q (q (w 0x12e429384288257 0x4de00780230736 0x4dc41184bf0029 0x47c339807d106a) (w 0x484011412b8256 0x29da090c1151046 0x2bbc41982570786 0x20740098a6301d2)) (q (w 0x208c00a87f90972 0x1b1403e8049026e 0x144c00d81210ce6 0x1a6c35c865f023e) (w 0x133c15940498256 0x164208fc00f0046 0x1c0436540498092 0x1ec441b85dd0632)))) (q (q (q (w 0x277a090c03d106a 0xd644ef412b99c2 0x1fe405e8048826f 0xa4c034414b8fb2) (w 0x12603c804880d3 0x52a0acc3510b1d 0x1cd42a440498092 0x54457782070c9e)) (q (w 0x1d2468d832f065a 0x197434d875b0586 0x45434081c30d1a 0x1a6c35c881d0586) (w 0x6c3f380211046 0xbf40dd826a8297 0x1a3432e869b0d72 0x52c0e2881c82b7))) (q (q (w 0x6c01088230fce 0xfcc48d8cfe8297 0x1a9c2c8815f8586 0x6c34d868d0d72) (w 0x1f64418820f0092 0x10ac5828b0282cb 0x11d42324187801e 0xd7a0c5c5d90baa)) (q (w 0x63632f8773195e 0x44433980810205 0x1614053818d15de 0x20c44178833106e) (w 0x19ac32d865f0e9e 0x242040c0490b22 0x19946578bb706c6 0x1d22048c64b0ca2)))))) (q (q (q (q (q (w 0x62a040c5910102 0x142c10980030e0a 0x1a6c3ad82c30eca 0x42c335865b13a6) (w 0x4dc41786c50222 0x20c402485910102 0x20403c81648103 0x4de024882e8103)) (q (w 0x110404885310b75 0xbf408180131a9a 0x1c8c12881390ce6 0x19ac32d865f0e9e) (w 0x40e161869b0d72 0x40c09081a302b1 0x54c04080bf0036 0x20cc024813702a2))) (q (q (w 0x24205fc83713be 0x2a9440e84bd0026 0x2fc41180eb002a 0x54c1288833106e) (w 0x196c32f872302a2 0x6c34d86b90cd6 0x20453d801b0fce 0x6c0b34081801e)) (q (w 0x69c06740818102 0xbf43cd817b007a 0x20bc419891b04fa 0x1a6c35c87d90036) (w 0x2043a482c30092 0x2f43ec40818b22 0x1f64034815a8123 0x208c08a82c30296)))) (q (q (q (w 0x8434d86b90fce 0x1eca034c01b0102 0x62c285890319c2 0x4440828aef0e12) (w 0x5441618049022a 0x47433082fc8103 0x1a6c35c875b0102 0x1a441882c30536)) (q (w 0x1f409a826c8103 0x2041f0865b02fe 0x1644034829b0586 0xf6095803c8103) (w 0x3c226809b087d 0x83c00d815e8137 0x1a34353869b0d72 0x2042c887d90092))) (q (q (w 0x6c01e40819062 0x19cc60382fc807b 0xb0c01e869b0d72 0x16443a480690536) (w 0x11c4239867e807b 0x6c416e868f08ca 0x1d1c599820703e2 0x62c28681c502da)) (q (w 0x2bbc32787350e12 0x54c161811102f6 0x1a6c3ad86b902a2 0x1f6448d82fc817b) (w 0x2fc08a80bc817f 0x1f642ad869b0d72 0xf43a480bd8586 0x1f9c00d80490102))))) (q (q (q (q (w 0xa6c0ad403d8036 0x1f9c0108823022a 0x1f9c16180910036 0x1fe4034803d0036) (w 0x4440858408807b 0x16941d94049822a 0xbf4045859e80d3 0x20634d86b90ce6)) (q (w 0xaec034838d1249 0xbf43118533058a 0x1f7c3fd81c503fe 0x1a6c39b86b90ffa) (w 0x8dc32785f080d3 0x5ec0b68747009e 0x2dea048c10b0222 0x146044817f00a2))) (q (q (w 0xe82044c2bf1251 0xeec40f40bf801e 0x2245e240cf9032 0x40e3ab811e8113) (w 0x10a208ec00f0969 0x3c2154121801e 0x4d600784268257 0x257209bc00f0961)) (q (w 0x3c4e54139801e 0x54600788de8297 0x28820acc00f1561 0x3c571415b801e) (w 0x596007876e82bf 0x2f420b3c00f109d 0x3c1dc418d801e 0x6460078264831f)))) (q (q (q (w 0x1dda021c00f0085 0x3c3d44195801e 0x38e00780e2833f 0x244a0d1c00f0e55) (w 0x3c23341a9801e 0x70e007841a8363 0x1002037c00f00dd 0x3c21d41ed801e)) (q (w 0x3e0078a5083ef 0x1f62105c2290fb1 0x27c3ec420d844e 0x76e0ed87d8813f) (w 0x1f62109c29b0fb1 0x7643ec421b844a 0x87613387d883b3 0x1f6204ec09d0fb1))) (q (q (w 0xa543ec41d183a2 0x88647c87d8843f 0x293a0f0c25103c1 0x944118422584a2) (w 0x8a61288524844f 0x1f62116cb150fb1 0x944546422f972e 0x8d647987d88463)) (q (w 0x320a0c6c18d0fb1 0x6443ec423984a2 0x6560ca87d88323 0x1df2120c2511371) (w 0x2f1c3ec424384a2 0x9364da87d88497 0x1f62127c9910fb1 0x2c243ec4259956e))))))))) (q (q (q (q (q (q (q (q (w 0x97666087d884b7 0x1f62132cc650fb1 0x23dc3ec42678e62 0x15e02b87d884d3) (w 0xab2135c2510c31 0x9440ce426d84a2 0x66e0cd87d8833b 0x18a2137c39f0fb1)) (q (w 0x7dc3ec427184a2 0x9f647187d883ef 0x1f62012c0250fb1 0x98c3ec416982d2) (w 0xa0663787d884c7 0x2f204bc0970fb1 0x26c3ec40bd84a2 0xd601a87d88137))) (q (q (w 0x1f62058c0b10fb1 0x61c3ec416b82d6 0x1e603c87d8830f 0x208a080c1010fb1) (w 0x151c4e242518042 0xa1e30a8084850b 0x2022144c03d0055 0xf4006428d807a)) (q (w 0xf40c087f2851f 0xbf400886448303 0x19340e287470562 0xcbc19682070d6a) (w 0x9ec1b48311061a 0x1a3a008c2c304a2 0xe0422e851d0232 0xbf407f811d026e)))) (q (q (q (w 0x1a6c39b868d0d7a 0x81e10b8d288233 0x1a3432e828d1a22 0x20da10bc7f90ab6) (w 0x664146883319ea 0x201405e86568523 0x85a05ec2ed007a 0x135c08c42178522)) (q (w 0xa4e01e87dc8523 0x18c41b4217842e 0x191214ac55b00c7 0xa5e1588117065e) (w 0x27f214cc24705fa 0xa54052c40d014a 0xa5614482170a1e 0xc341978d0105f9))) (q (q (w 0x263c0e2827504ee 0xa5441b882f13ea 0x197c36787f90586 0xa34346865d0d7a) (w 0xa2410b850f014a 0xf640c885c6852b 0x34520c8c59b088a 0x2984304860d0bde)) (q (w 0x17c04d429b8f62 0xa5614982948137 0xa7601e800d0fe5 0x13fc25e81eb01c1) (w 0x1a0c40e89e501de 0xe40978251022a 0x1a3435e865f0ee6 0x18c14640e18586))))) (q (q (q (q (w 0x143c018855b053a 0xf43ee8295042e 0xc4c084845280c7 0xa7405e806281df) (w 0xa5401e800d052a 0xf400f80638526 0x7e01e801e817b 0x1af432e86d50e0d)) (q (w 0xa1430641098dae 0x2984545412f94c2 0x298a0f5c7b10372 0x3bc3d8428594c2) (w 0x208c14288371012 0xf447481c30ff2 0x18c05e82170332 0xf401b881281df))) (q (q (w 0xde077819900c6 0x10632f86cf0081 0x18c01e80371012 0xa4c10b8199017a) (w 0x18e01e8398806f 0x17a205ec1630109 0x1d7415c850b0396 0x332c0a980e9061a)) (q (w 0x45455289d313ca 0x1d0c34686bd1106 0x1a6c3ad82c30d3a 0x182426b83c481df) (w 0x142c2ea85db0ace 0x20bc34d875b0586 0xa3401b8831007a 0x4c077883082c7)))) (q (q (q (w 0x58c4118aa5103a 0x1b3c146883302fa 0x1a3435e88830cbe 0x1fe414485f5006e) (w 0x20ea077c03d0fba 0x604077416382e6 0x15e42d78bc482e7 0x203c406896f078e)) (q (w 0x21020bec2ed1016 0x3bc0b9817d047e 0x1a6c39b869d0e86 0xf401b868d0d4e) (w 0x3bc0b985f70303 0xf40be87f282e7 0x1a6c39b868d0d4e 0x3bc01b869d0e86))) (q (q (w 0x176416d86e882fb 0x43c559849b124a 0x7144948533022e 0x7fc3fe87ff00d2) (w 0x1a9c17687fb086e 0x1a6c3ad87370d1a 0x1a60be80ef006e 0x2104008831506d1)) (q (w 0x197435e865f0d9e 0xdc34d875b0d1a 0x1a430b817d01de 0x1a42fb817304a2) (w 0x46077817304a2 0x10b403e84250fe9 0xcc1c083cf081e 0x7144948995090a)))))) (q (q (q (q (q (w 0x10dc3fe87ff1006 0x1a9c32f874f0ff6 0x1d0c34d87370d1a 0x5f407780370d3a) (w 0xa6412840338022 0x20e40c08109038a 0xcc16185f7108a 0x1974077817d0022)) (q (w 0xdc34686a70d7a 0x12e402a80fc8023 0x3a2019c023023e 0x2a944e981530026) (w 0x208c009c81d022a 0x15427b878a80d3 0x57408f84b90f6e 0x32ba074ca230046))) (q (q (w 0x2edc0288171076e 0xcc40289b10746 0x220c32f874f0e46 0x203c33586fb0d1a) (w 0xac00988231446 0x204c407880d0b0a 0x442898511007a 0x1a3435e8883017a)) (q (w 0x1a2019c0370ff2 0x1c8c288828f01d2 0x1a3435e88830cbe 0x144c2b38313006e) (w 0x443fc8033003e 0x6ec5c080e0803f 0xf4015881d0bea 0x1a3435e82510a22)))) (q (q (q (w 0xd9c4f2402b806e 0x94431985e50602 0xb0c0cb868d0d7a 0x65c418802b0306) (w 0x2f40088037007a 0x172008c01f00c6 0x4600887f9006e 0x221a00fc39506fd)) (q (w 0xcc2015c20904ea 0x168c4ec812f14ba 0x150c135823904e2 0x81a02ec5110067) (w 0x1fe42b3868d0cba 0x142c0a086f680d3 0xb0c39b868d0cba 0x27c2070c69b0eb6))) (q (q (w 0x4c411800d09ae 0x1af4441803d0f66 0x1fe42b383130d1a 0x38414680110512) (w 0x185c2d6856700d2 0x1fe414480110bea 0x17b4666400d851a 0x144412580138372)) (q (w 0x4401b800d048a 0x714044400d8512 0x2034405896f041e 0x1a6c34e87430e6e) (w 0x1af448c8b3280d3 0x2263fc800d0d1a 0x91c14882971045 0x7142fb82fd0f6a))))) (q (q (q (q (w 0x1a3432e86bd0d4e 0x22441783130586 0x185c01b803d00d2 0x17400682890ff2) (w 0x4401b82ed001a 0x96c009400d8512 0xdc17685110066 0x441448543048a)) (q (w 0x1d7c0a086888027 0x25bc16e85e90582 0x197440680d11016 0x1a6c3ad87370d1a) (w 0x176031800c8067 0x94434686bd13c9 0x18e02e82c3001a 0x18c01980e11055))) (q (q (w 0x16b401e805d0586 0xa242fa86170022 0x4c00680371062 0x220c03f8174801b) (w 0x9fc4fa40118d1a 0x2364411846302de 0x1af42ea85d90bb6 0x4434d875b0d1a)) (q (w 0x4e1888d3e8023 0x2ab2019ca9d14b5 0xfc09a838114e2 0x34143403f926e) (w 0x2532006c7e7006e 0x31c00581250332 0x17602a8192806f 0x6543ab8555006d)))) (q (q (q (w 0xec400e40378332 0xd427282d70d4a 0x20dc0a389f50466 0x2c01b88231066) (w 0x197c391828d00ba 0x6640ca80b1018e 0xa1a01ac00d0512 0x1e6a01ac035017a)) (q (w 0x5aa01bc831016a 0x5aa02ec2350416 0x34063805d013a 0xa4c05e8287006a) (w 0x6a40b383a6806b 0x11c52e841080bb 0x29740d8837e80c7 0x25943064069808e))) (q (q (w 0x15b40c68bf10c0e 0x934031818f0aee 0x1fe0428191018e 0x27406380690015) (w 0x50a044c00d006a 0x2b7c2f9820101ea 0x298430486a50236 0xa0c13f80f6816b)) (q (w 0x1c8c2a986c70a06 0x41c260870f0d9e 0x6ac3d8867d0cf2 0x2c3cd8837016a) (w 0x22441180c71012 0x1f40c88199007a 0x2c403f809d00aa 0x1fe01a800d0512))))))) (q (q (q (q (q (q (w 0x1942e5818d15a1 0xd402c818f00ba 0xf6c166800a80cb 0x111401981350372) (w 0xd403281d3099e 0x18ec0d5406580b2 0x1f40e98a611046 0x2c401a89f100ca)) (q (w 0x226006807f0512 0x2240fc821d03ad 0x1fc02c8065013a 0xd44f8800d0162) (w 0x1fc04286150512 0x144454e897480b3 0x98c0588b4d0372 0x1640ec80350512))) (q (q (w 0xd9201ac293001a 0x101c01a4059807a 0x5641bf4065851a 0x19b401d80ad1102) (w 0x2c08d87e501e2 0x840c280c7033e 0xe601c8b6d0ed2 0x7a01dc29300c9)) (q (w 0x7e440812100de 0x143c01d80a5106d 0x17940f140658512 0x187c30d80690536) (w 0x160c2cd859d06fe 0x3224514800b0a9a 0x9d413b879b01c6 0x1c44459827304f2)))) (q (q (q (w 0x2a3c33589f511ae 0xd400680c7007a 0xa34037c2890076 0x90460d406580ca) (w 0x1b6421681a303f2 0x12e401a800d018e 0x194144803b13e2 0x1e6c2c18a2880ff)) (q (w 0x27d454d87cf04e6 0x20c41078837105e 0xec32f86cf0ff2 0x1fc01a8065051a) (w 0x10340e189fc80cb 0x14440ea815680ff 0x23a42a18a6900fe 0x322413986ba80ff))) (q (q (w 0x1fcc34687a70f26 0x1e52044c035007a 0x1a8404182731912 0xf440680591256) (w 0x16634686a7006a 0x1a843d282731911 0x16402086cd0f4e 0x14445a681bb006a)) (q (w 0x10614485430112 0x1fc404806f106d 0xec032803d001a 0x19403f80410512) (w 0x10601d800d0512 0x52a02ccaad0269 0x1c9c2c183cf17e2 0xe4429820f0f9e))))) (q (q (q (q (w 0x2db422680211056 0x150c12485cc8073 0xe642268d810072 0xd4006803d16da) (w 0x3602082890076 0x48201ac3db0269 0x3414740398702 0x25a006c293051a)) (q (w 0xc2201dc04303ee 0xf626b8075033a 0x3e2020c4350ae9 0x1b8c57c4065863a) (w 0x1f0c243882080df 0x211460886de80ff 0xca40064089907e 0x2b61a2800c812f))) (q (q (w 0x32058c2cb0019 0xd2400640bd867e 0x38e1a3800c81c3 0x32074c6130019) (w 0xcec00640ef841a 0x3d61a1800c81e3 0x3207bc6110019 0x25c10c40f9867a)) (q (w 0x41e04b82c881fb 0x552084c0970429 0xce4006410f812e 0x46e09f800c822f) (w 0x3208fc21b0019 0xcd400641258682 0x4fe19b800c825f 0x320a0c34d0019)))) (q (q (q (w 0x25c46041438696 0x52e110800c828f 0x320a8c1510019 0x123c006415382b6) (w 0x566113800c82ab 0x320adc097145d 0x314c00641679876 0x5be58c800c82d7)) (q (w 0x320b8c0970cdd 0x1ca400640b7816e 0x5d6127800c82e7 0x320bec3c90019) (w 0x99c00641819a8e 0x63e521800c8307 0x320c8c2230019 0x66c006419384d2))) (q (q (w 0x65e137800c832b 0x320a2c1450019 0x9f4006419b95f6 0x96012800c833b) (w 0x320cfc7890019 0x5a400640bb8176 0x25604b8094801b 0x2420b4c097059d)) (q (w 0x12642ec4091812e 0x25e08580d501ae 0x27e062809f024d 0x174a093c1cf02f1) (w 0x68e24c87f115da 0x4e20d5c9a51079 0x3284016815f1242 0x1b4a003c0070182)))))) (q (q (q (q (q (w 0x45c042402d9732 0x110453c81708183 0x19cc3cd80d30222 0x61c03e805502fe) (w 0x26541028053079e 0x20c441b850b0b4a 0x220c3f38833105e 0x65c31587450d1a)) (q (w 0x1cec0f740538a1e 0x14a08bcce90092 0x1a5c084405382a2 0x1394053823711ba) (w 0x1442d2858515ae 0x20bc4188029176e 0x1a3444188171066 0x1bec32f874f0e46))) (q (q (w 0x65c053c8370cd6 0x14e0a880530a1e 0x14e02980790fb9 0x1dcc07a802d1069) (w 0x1f9c0a887030cbe 0x84c5ee816e805b 0xe0403e81a880f3 0xbbc17886df0ce6)) (q (w 0x142c2b383c50022 0x20bc41888370f36 0x65404d80791012 0x14c0a98151005a) (w 0x2845b640118fce 0x14c04d8011030a 0x7bc62187408023 0xe24285838302d2)))) (q (q (q (w 0x20c40758aa5011a 0x1c443f38817105e 0x208c544862b0e72 0x236335868d1106) (w 0x1d446c866308d1 0xf14042804709ae 0x1f9c404808d0ace 0x9403c85f50b5a)) (q (w 0x44029802d02a2 0x2843ee401182a6 0x14c0088025830a 0xb604f81dc8023) (w 0x42023c381054d 0x104411402d805a 0x59a020c8170f36 0x141178007135e))) (q (q (w 0xec0208007828a 0x20d401d8b6d0086 0xb4008801b0166 0x4ac02389da805b) (w 0x169402a83cf040a 0x20242858037132a 0xde4178831106e 0x17408f818d184d)) (q (w 0x49c02a80b70372 0x1d1401b403b818e 0x6c32f862b0e9e 0xde0a9883302a2) (w 0x6c010803b16d9 0x4042b7889a8043 0xca01dc05f00aa 0xd2019c37d088a))))) (q (q (q (q (w 0x172c0dc8063088a 0xd60ce809d024e 0x482020c1531061 0x2a023c0590c62) (w 0x6e201ac0c7006a 0xd416680690066 0x142c0234033824e 0xce0198036806b)) (q (w 0x46c54e825d0015 0x4ec00e81eb016a 0x49c2168445126e 0x21401d8151018e) (w 0x19cc0cf8896803b 0x7401a807d013a 0x1c8c0a880c71046 0x54c31587390cbe))) (q (q (w 0x1044178033006e 0x4401681530042 0xbfc0a081b8803b 0x54c00e80a7024e) (w 0x102a010c011005a 0x113c2d380770806 0x2c16680690372 0x1e6c02f819307ca)) (q (w 0x1c0938817015e 0x12f4535400782a6 0xa41c480e70976 0x20c441b88230a16) (w 0x197c3918817105e 0x17d4003862b0e72 0x840a885ad02a6 0x1f7400e8011005a)))) (q (q (q (w 0x20c2003c0110036 0x20cc41788370b4a 0x3ac3394011840a 0x1fc417287ec803b) (w 0x72010c7ef0fd6 0x4940dc401d80fa 0x19640c081888053 0x15c010816f0b26)) (q (w 0x30407c80bb01ee 0x4bc010c00702ea 0xa040cd8028805b 0xb4010813f000e) (w 0x208c08a87c48053 0x6ec3f385110a2e 0xadc00380570ab2 0x54c288802d0042))) (q (q (w 0x202411e88348067 0x15640dd868d0d7a 0x8415b8511000e 0x28a014c1530052) (w 0x8b416989db043e 0xcc01481b503a2 0x860168021000e 0x1c0a880e502dd)) (q (w 0x1f2a014c0ef0042 0x46c32f81c90ece 0x20dc0a885dd01de 0x840a88809062a) (w 0x943f388350052 0x5bc22540298042 0xa4010800704b2 0x212010c021004a)))))))) (q (q (q (q (q (q (w 0x3b2010c02101e2 0x212012c7b9053e 0x8401280298176 0x59c1324025800e) (w 0x3bc08d85111366 0xb60038021004a 0x764016818304c9 0x860038021004a)) (q (w 0x183425c81e90959 0x6bc0ae8128804b 0x358c04e800a805b 0x63c05d80570372) (w 0x602019c0070182 0x63c05d803780ae 0x124425c88b48077 0x13d45cc880905ce))) (q (q (w 0x2f415a801f0bde 0x52c04e82730076 0x11b401981b70016 0x63c05d8057005a) (w 0x304003802102a2 0x7e28880368017 0xce060800702a6 0x5440118b990b11)) (q (w 0x148c0124037800e 0x744ed81a90702 0xcc0a980371046 0x2406080070042) (w 0x340dc40098016 0x7c0748143031e 0x2e00480c1000e 0x2e6432f87730bf5)))) (q (q (q (w 0x2e0a9800b02a2 0x236405c400d81c6 0x2a94411401d8972 0x9cc44d807d003a) (w 0xba440486091a52 0x19ac32d87e7017a 0x24005800d02a2 0xb2004c0c10042)) (q (w 0x54c2888177157e 0x2e0048149000e 0x51c5cc84190d31 0x260a880090016) (w 0x76c4ed8029004d 0x6040b787688017 0x240a9851100ae 0x2600380c10016))) (q (q (w 0x1c042817d02ad 0x840048543184e 0x7640bc4009800e 0x1e00380210012) (w 0x260a980ad0021 0x552005c3791061 0x20da006c0ad0a1e 0x2b441980f50016)) (q (w 0x24006865f0ee6 0x3607d880e8013 0x46339809102fd 0x20ba00ec0091011) (w 0x7200fc27b110e 0x764198007047e 0x7e31588c7003d 0x194415d87090315))))) (q (q (q (q (w 0x25c0888115124a 0x169429982110102 0x20341e3896f038a 0x18ac39c880b1026) (w 0xaec18682f68043 0xac0098566804b 0x72009c1631082 0x342004c0090fba)) (q (w 0x44449282bb0bc2 0x1b7c1d98081012e 0x20341e381c50a6e 0x1ce440588110fc2) (w 0x7634d875b0c56 0x197c36785871685 0xb1464f4029800e 0xb64218af91142))) (q (q (w 0xb4019c3b30dbd 0x18ac463816d110e 0xb634d86b9004a 0x25c08882771249) (w 0x196c33987470022 0x1ae4012875b0cd6 0x95469440378d36 0x982016c02d006e)) (q (w 0x2be40888925193e 0x199c0f382fb058a 0x20e40dc83151142 0xa4012802d107a) (w 0x18ac4638617048a 0xa6003869b0d72 0xfb4694806506d5 0x1b3c30b87cf0eea)))) (q (q (q (w 0x94c35d403b8cbe 0x1abc04a85d48083 0x249400180930bc2 0x25c00c8389008f) (w 0x95464486730fc6 0x1d6c32f86cf04e6 0x84431a87910d36 0x14dc296851f0fd6)) (q (w 0x126434680410a36 0x14e3f4862b0e72 0x1aea02ac44d0241 0x1fbc3f5803b00a6) (w 0x1a3401487e90932 0x185c0cc801d000e 0x760038009015a 0x1cea014c0a50061))) (q (q (w 0x2041088cf719d2 0x24a40dc83b303ce 0x20344b781c5048a 0x185c2d6880b0fc2) (w 0x206a01dc62b0e72 0x14e3cf81b91b02 0x5b404780830066 0xac37b4057838a)) (q (w 0x95402987530a16 0x15c01b808f0106 0x231c2fa85ad038a 0x1a6c3ad862b0e72) (w 0x1ecc03a88228057 0x20643348061022a 0x6e431a879d1b02 0x1a3430b82450056)))))) (q (q (q (q (w 0x71c1f680de8057 0x231c13087cf0eea 0xac3f340378c56 0x17d4014803b0057) (w 0x143c00380ad003a 0x196c008401d8012 0x33a417d40118cd6 0x1484012866715ea)) (q (w 0x23c34d86b916fa 0xc3c17b4025810e 0x340404040298576 0x7041d982110412) (w 0x1ce4422850b0dbe 0x1ae40e280290c56 0x193c3aa403b8d36 0x44410882090a16))) (q (q (w 0x19cc0b68011012e 0xa43ad862b0e72 0x14e34d86b9038a 0x5941be8b2f0e39) (w 0x15e3158739007e 0x1f3c350823b0191 0x142c16281c1124a 0x20c02b881b019e)) (q (w 0x14c03e808b011e 0x1ae431587390052 0x1c0e2869b0eb6 0x8443288d3c80af) (w 0x5b404b811103e6 0x1a6c3ad86730e8e 0x18ac39c81c50a36 0x207c15587a280bb)))) (q (w 0x14b402e808f0106 0x15c0d588430a36 0x18ac39c85ad038a 0x16e439d4057800e) (w 0x1a3c23883b70a7a 0xbcc17a886b0bfe 0x177432f8767037a 0xbf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(3,46),(4,1966310),(5,14020660531778687049841),(6,74962256118053580946399264),(7,1121523315238314134),(8,3911173644627768246286),(9,267914992636017768424495530333339828103250416958226464),(10,48384350355478),(13,1581239),(14,1139537161777217568),(15,8486011216402105884714),(16,503659778471509508483507508338502800891936),(17,127008090284239),(18,41210246521134729978863632849458954255),(19,127008760782983),(20,1396182408629755942),(21,42041886283447103328841237454018437152),(22,337598992569852521039634852953662429642784),(23,1135044011470151729),(24,1139543212648317134),(25,4575274472068100735014),(26,7261726632733512488302100442079335),(27,168798665355199339559292754966804099612682),(28,114363101986887),(29,623992506535616636819299754016),(30,616566985831221806749401137199),(31,7261726632733512506316498951528486),(32,15975173127649660035104),(33,126456119214201),(34,534850550383464911527149207686),(35,18582182821589607719669966042003783903257334919416812102828038),(36,2878016373708214689802),(40,12323713132859117273099),(41,4746653354683151522562576901996558),(42,1085481322938507406),(43,41875712501564385193107378322195013664),(44,76171219020335036124225678),(45,2398324453952643661847),(46,2609500278248021241536251017621714909687709710),(47,20771641883030751947656342054333767698),(49,1121528812796477621),(51,37783396267782815871025167),(53,58830852251686),(54,118211393020039),(55,25390246441301327309316143),(56,7139717689373892605146036376436761),(57,1855549571292651552),(61,15053007082742671310880),(63,9298086840440665522208),(68,76170960747889306391732262),(75,13651644583313924087827),(76,55497419014480169915064668454085869582),(84,299616854535100679027463176198),(86,2072769),(88,12282405043),(94,1581237),(95,1040450275608043655),(97,30408524570062091048859392059753218058),(98,117661637206151),(99,13893034119),(101,50184320121860138040179832348880232454),(102,1693422187489067096),(112,2072757),(114,9298244509318174482601),(116,2056427),(122,1581213),(123,2072827),(124,137450900242586),(126,1342130966025822218),(129,1121523315238363278),(131,1378131176279400466),(135,1270030489893355530),(139,59485386977857125768589656700469043210),(140,75263602232781057076641830),(142,118761685827734),(144,114363102445710),(150,1040445322906222615),(152,58830784421895),(153,113652235457531251960594505),(154,114363102478478),(155,118761685926038),(158,58830448975883),(167,1080977167783157775),(168,253),(169,235),(172,9335106441476708581423),(173,168229104672791),(176,7969808679346547925142),(177,1080992568865325155),(178,9298244509316563935374),(181,100616858034311),(182,463901001343385614),(184,126115634181390342),(185,14429905043),(188,16711606438),(197,13652112885100960956434),(200,132506923581613),(204,2072811),(205,137451101569178),(209,916151800548456154392152391734),(213,1117021365884354659),(214,43435876941838),(215,1040449725315334290),(217,9187523502031762809013),(223,31131758528153741401669642),(238,136354878382214),(239,15975704609030874193934),(240,1035920284480225327),(242,47832447057934),(246,62871780058454819286024214),(254,1396146123604934675),(257,1666460520423522354),(274,8560329705972183662639),(276,69823804979453883109654575),(277,2957639),(280,9187564044321865908271),(287,62126769430560),(289,623997044324487282064853745711),(290,139104395567159),(296,704545),(310,69823804979453883109933103),(325,33852284366665173325643792),(352,1612345298024603689),(360,1277985),(423,1441214007527989280),(457,8634112159968179781670),(473,37480648475195075696345126),(499,138555177099433),(515,131945757794336),(556,9187564043226314358990),(580,563012081130143773),(588,1053968768856514614),(593,47834259308566),(621,132504104632480),(632,9298240005716868702286),(651,9150666051479267893455),(656,9150512907648506642489),(671,175926222913568),(672,297139463225581012236298698758),(680,1585333594590093344),(691,4362534944),(703,68727597793372),(714,33853944816841031007174696),(731,1657386792527921200),(734,157240296472590),(764,9298280541413661024423),(766,1693419988130267224),(767,1693419988130267192),(781,208915598835820),(786,1499200),(789,424),(807,222652312666118),(808,224851335921670),(811,43433863675930),(812,136343804370976),(813,3514655),(815,413),(820,43433863675926),(821,428),(824,3318043),(825,2147663886),(827,15975704552955713871886),(838,432),(839,7785300018),(840,3186983),(843,3186987),(845,420),(851,3547439),(854,3186995),(860,3449143),(861,238048629882912),(862,3547447),(865,66527433523256),(866,2147696662),(875,3547457),(879,58830784872486),(880,3219787),(884,7785431122),(888,3318099),(893,3514703),(908,623996742093032377856596467912),(910,623996742093032377856596476104),(923,3449191),(924,3481959),(930,3481963),(931,463901001410535438),(936,1666400589724663858),(941,3449203),(954,58830449360938),(966,463901001410535466),(967,13208350699117684908079),(979,35737282281489),(991,9150449851753615007760),(999,59380809392170),(1006,1572897),(1042,1837530776347484185),(1044,113262583201825),(1045,126456722931745),(1076,1135043459364593742),(1087,563012083009781840),(1089,3547423),(1096,13824811023),(1103,113812808974422),(1113,3514721),(1123,3481903),(1125,136904768676044),(1169,1918659564040838266886),(1170,32340684347767820887670790),(1172,13208332681418425950255),(1175,9150639008432972570679),(1191,1135020363916157006),(1192,28110587807869520008265734),(1193,106114952986769),(1207,1053968769527603264),(1209,1914056233065988110),(1218,819734300642893839),(1223,1441220604597829664),(1236,1040449725517127830),(1257,1288077325875019802),(1260,136904701575337),(1285,203421664575586),(1326,136903762043084),(1337,108208048433055081739894822),(1340,68724845707293),(1344,1288059731944095769),(1346,1044962122311327951),(1362,1288077325875019790),(1388,1121528813870399686),(1391,138555177107636),(1398,1116992771535577142),(1400,11806479223652350337056),(1402,1747432393037717551),(1404,1819489987075645487),(1431,132505178595344),(1436,1040455773166624934),(1457,113259361722383),(1462,12886081569),(1470,927847080649941007),(1471,164378196393990),(1514,16443400338),(1518,9298280541963685331113),(1526,927841582420713487),(1533,1612347497450889254),(1562,1612416766884765734),(1566,138554908500148),(1567,1135039055613829232),(1569,224852074258438),(1589,8389599324),(1607,1504245711217672239),(1609,1396163716999208998),(1615,222654258888719),(1619,1288055334098911249),(1623,224308761436232),(1652,213858702778378),(1659,891425031574052344718489354278),(1672,532536),(1684,4362469408),(1700,16643727447),(1703,19646963250823611354791942),(1728,1121528812259319953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499051 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x249418b81f30bfd 0x17c014825f04c2 0x2a9404b811100c3 0x1d9c335865b0ce6) (w 0x1ae431588c70cbe 0x177441c869b0eb6 0x113438c813480cb 0x20c40c879d02ca)) (q (w 0x20fc032807d011e 0x16b40038057107a 0xe4c099804880af 0x1d9c04b806712de) (w 0x1d6c31587390cbe 0x23c2ee81c50d36 0xe2032c053010e 0x1efc1c98039889a))) (q (q (w 0x19417d4069862a 0x1f4041802500d2 0x1a6c35c803b00a6 0x15440f4025838a) (w 0x1e8c1c0807d011e 0x210c3d3892900ba 0x16b401288110356 0x202a012c62b0e72)) (q (w 0x15c012883d00e6 0x248a012c0070cbe 0x1dd4098858d009a 0x254201dc16d0f9e) (w 0x136635861b07ea 0x1340e380190dbd 0x196c339817f027a 0x1ce409987730cd6)))) (q (q (q (w 0x13632f87670c56 0x21c3288caf18d5 0x4cc06e804d0116 0x1fbc57687eb0baa) (w 0x1fa40d187f10932 0x1d9c39c875b004a 0x54c32f862b0d36 0x14e00e8009000e)) (q (w 0x4544118a5d0231 0x1a6c35c81c505fa 0x7d46494055800e 0x146c67b83af071e) (w 0x29ca02bc1c51252 0x4dc08e8c3d0702 0x3fc08a882314ba 0x208a032c007038a))) (q (q (w 0x1474251852d1196 0x172039c62b0e72 0x1ca008c0110a16 0x142c2e8879f0072) (w 0x194439f86eb00ae 0x19402a82c5193e 0x17d42d6803f06fa 0x1a6c35c862b0e72)) (q (w 0x23c045807d038a 0xe60038083010e 0xb6416089250075 0x1b1417d82fd01b2) (w 0x1e3c36f83af022e 0xe440d88210a16 0x44045808f010e 0x1ce42fa85ad038a))))) (q (q (q (q (w 0x1c34d86b90c56 0x740a9882f0077 0x150200ec00900a6 0x97c00c83af03e6) (w 0xd2029c6df00d6 0x2fb44c28035889a 0x743f3405580fa 0x7c411b828a803b)) (q (w 0x2ac3a3816d06ce 0x1d1c139837316da 0x33da02ec1850b5a 0x148428580690582) (w 0x6e2032c5ad125e 0x19401c8d81048a 0x1cfc26d8b6d1052 0x1f40478083193e))) (q (q (w 0xbf416282bb00ba 0x4540c281c505f6 0x18ac39c82510fce 0xe6003869b0d72) (w 0x54c01c84db1055 0x2600e81850012 0x3a40cd401d817a 0x20cc00f88088073)) (q (w 0x1c0048039040a 0x12200ec7e7003a 0x8fc010401f875e 0x34010c69b0eb6) (w 0x84009880e801b 0x714070800d0bea 0x18ac39c88c705ae 0x20ec11f880a801b)))) (q (q (q (w 0x743f380bd001a 0x18aa006c009000e 0x2dfc07e401392e6 0x42c0fe401d809e) (w 0x2f4694880a8043 0x1f240d081608073 0x208c3d9814d09ae 0x5fc07f810519d2)) (q (w 0x19ac32d8673154a 0x95c0108c9e80bb 0x2be457a879d00ba 0xe405e880b0f4e) (w 0x3400482d7004a 0x54c003869b0d72 0x203201cc00901c2 0x15c28580bd0a7e))) (q (q (w 0x23c32886eb0e82 0x7142d680210116 0x1e343a3804b0bea 0x1ce432f86cf0012) (w 0xe434d86b90c56 0x340a98025000e 0x203401a87948097 0x20c6a7807d16fa)) (q (w 0x84008808b010e 0x18ac39c85ad05ae 0x2f40e2869b0d72 0x2401285f50096) (w 0x1c01c8153001a 0x6fa008c00901c2 0x19cc1088209012e 0x18ac463801304be)))))) (q (q (q (q (q (w 0x152009c69b0eb6 0x863f5862b0e72 0x14c3f08275037d 0x16b416b85f5017a) (w 0x68c576804c804b 0x25c09e80250fde 0x84339817f0026 0x19ac32d82d70fe2)) (q (w 0x1a6c3ad862b118e 0x863f584990fd2 0xe042b480410dbd 0x113409a8121079e) (w 0x1f45f689850fc2 0x1a3416b8013017a 0x12643f4862b0e8a 0x6428f40138fd6))) (q (q (w 0x25c09e864f037e 0x19ac32d867302fe 0x1a6c3ad862b0e72 0x9541d9851e804b) (w 0x9d457c802504ae 0x185c00980bd0fc2 0x1fa424c87eb0042 0x54c31587390022)) (q (w 0x2416b8007001a 0x3405e87dc801b 0xd3c40540098012 0x14d4024400d9076) (w 0x11343c786df0f46 0x5940e2871d1062 0x44031803a8023 0x18ac39c803f06fa)))) (q (q (q (w 0x122008c007038a 0x4e3c786df0a62 0x58c494801f0a35 0x860e2862b0e72) (w 0x840e280131061 0x195c31587390022 0x21c03e86c5194e 0x196c4e9882302fe)) (q (w 0x54c41781490cd6 0x1b7a008c0070012 0x206c00fc78f003e 0x1ce441781c50022) (w 0x21c36286570c56 0x54c335865b02fe 0x4600380090292 0x34226889f0241))) (q (q (w 0x1c40c879d015a 0xb4070802a801b 0x7c0e28617101a 0x7e0e2862b0e72) (w 0x2032009c1c50025 0x7c0108013047e 0x1f4043800d015a 0x1b14653865702fe)) (q (w 0x197c367814913a6 0x1a6c39b868d1106 0x54c0048011000e 0x40c28b40098fce) (w 0x1b144e9812c801b 0x8a2008c68d1106 0x36003800d004e 0x208a009c05b04bd))))) (q (q (q (q (w 0x8dc00e401f83ca 0x2f5200ec25f04c2 0x18240228c3d01e6 0x204c4ec80bf026e) (w 0x21243dd823f09ae 0xc344c7400f801e 0x323c1e98ce915ea 0x1edc26b811d0702)) (q (w 0x3fc009827b1082 0x3d40054013820a 0x2024419865f0ee6 0x3c36b86fb0026) (w 0x19ac32d8aa51046 0x1a9c33980ff020a 0x240a881530d1a 0x254a005c817000e))) (q (q (w 0x209453c400f817a 0x1f0c03f8a811886 0x3c0d381a50f5a 0x53c410823f16fa) (w 0x2c5b1808b011e 0x1c335865b02a2 0x122402881708017 0x42c33586fb0cb6)) (q (w 0x196c0bf86730222 0x30fc030400f8cd6 0x20dc0078841108e 0x144c32f87670d7a) (w 0x444085868d0d4e 0x19ac32d8aa50ce6 0x21a430d400f800e 0x1dcc007882109e2)))) (q (q (q (w 0x2400588910cbe 0x2e003815302a2 0x204440685dd00c1 0x1a9c32f87670d7a) (w 0x3e088810b0d1a 0x2492009c92504c1 0x17fc1308029062e 0x20c441a85dd00be)) (q (w 0x3c07282250a5a 0x1af428988370cb2 0x90c2d6865f0ece 0x42c34686a7000e) (w 0x196c55286730222 0x2c44885110cd6 0x54c00381510012 0x176417a801c8017))) (q (q (w 0x344d4850908ba 0x454088817f1046 0x1a9c3ad80ff0216 0x1a3434d86730cb6) (w 0x3e2ad80070cd6 0x3c288800d003d 0x208c6a48014801f 0x10b412a81ec802b)) (q (w 0x1d3c2c2887f0b6e 0x89429688330cbe 0x5ec418801507ce 0x1444006807d0022) (w 0x2c41b800f02a6 0x36003800902a2 0x2ce454281fb04d9 0x208c08a8014801f))))))) (q (q (q (q (q (q (w 0x3c0a8800d0486 0x2400581530a22 0x19a2004c7e7000e 0x2e047868d0cee) (w 0x22006c0711a21 0x1c203800f8c4a 0x560b583088023 0x7644185bd03bd)) (q (w 0x2b7a00fc04d0dd1 0x150c56c84590366 0x240a9851102a2 0x1ec0c540218022) (w 0xc32882b70e0a 0x14c0dd81c70616 0x1d6c07f80d3027a 0x19a432b81ad0d4e))) (q (q (w 0x202c4b7868d0d36 0x6c4028b7d101a 0x94c02940038bea 0x34c285813d006e) (w 0x262012c68d0d4e 0x209c41c80278712 0xa6069866b0df6 0x4f402981bb02f1)) (q (w 0x19ac459800c8057 0xaa006c8450f6a 0x34c2fa800d0a16 0x9dc13a86570cd2) (w 0x23c34686a70016 0x2b7c61a8028801b 0xc140bc80b10376 0x3fc417800d007a)))) (q (q (q (w 0x1a6c33486570e6e 0x3604781530b5a 0x2bd434881cd0025 0x8ac1c7401384ee) (w 0x1b7c5fd8cf7075e 0xa6285808b04ae 0x6fc18585e51415 0x34c09e80530376)) (q (w 0xa4339817f01fe 0x196c285827504ee 0x1cdc34686a70cd6 0x30a014c69b0eb6) (w 0x196c2fa817f027a 0x1b8439e402b8cd6 0x1dd467b858b07aa 0x21c12a82570f9e))) (q (q (w 0x34a413b80290056 0x208434d850b0e6e 0xc00688191036 0x5440a985f50b5a) (w 0x4400480070042 0x193c34880ca8007 0x3613b8af915ea 0x1752010c151106d)) (q (w 0x41c64782610ac2 0x4c3568019002e 0x3f4130402995ea 0x1a5c00080170057) (w 0x9d40698af5001a 0xd6276810e805b 0xa201cc0031069 0x1a6c3ad866b0df6))))) (q (q (q (q (w 0xa6047868d0d4e 0x8457885dd005a 0x1b5c35380d30072 0x1a3433486570016) (w 0x1c047851305da 0x1d42005c00f0012 0x19cc03380db01b2 0x8634d875b0d8a)) (q (w 0xd4130855d0afd 0x41c00080170baa 0x1d6c0bd80d30026 0x1ab457c86710d36) (w 0x35c347400195ea 0x327c0bf401381aa 0x840098af90002 0x220c57880019a52))) (q (q (w 0x206c34686d70d4e 0x144c176800702a6 0x207c4a7801b100a 0x54400588210006) (w 0x664425400b8012 0x17842ef806e802f 0x19a407f8014806b 0x1c00b81910086)) (q (w 0xc441040158a1e 0xc0088009002a 0x9200ac00b0a1e 0x210c41e86bb04ea) (w 0x1a3404786570cd2 0x1aec01a8202802f 0x15440028159056e 0x19ac4598043035a)))) (q (q (q (w 0x1a34047869b0eb6 0x16b400b86570292 0xe2c0234005800e 0xdc12986df0112) (w 0x142c13a8277027a 0x1441f88450d76 0x19a432b80d3002e 0x1b5c2d682ed011e)) (q (w 0x1c34d875b0d1a 0x6405485d4800b 0x94c07c86df056e 0x9d413b8037040a) (w 0x1aec0a480d3027a 0x196c346867302fe 0x142c34d875b0cd6 0x95412b8032802f))) (q (q (w 0x206c07b80171a52 0x1440c881f1042 0x442d68009002a 0x3c001800b000e) (w 0x1aec578802c800b 0x5635386d7107a 0x15fa00bc0d3004d 0x11941ba84730b2a)) (q (w 0x1bc435681070ea2 0x9d413b8af915ea 0x6636b8af10d76 0x19ac37d82ed002e) (w 0x1a34047869b0eb6 0x5e334865701a6 0x2bd40df86970055 0x9635386bb04ea)))))) (q (q (q (q (q (w 0x195c00a80171069 0x16b4176808f0cd2 0x562ad80070d1a 0x175424b85150bf9) (w 0x6413081070ea2 0x9457a804f0d5a 0x19ac32d817f0d76 0x1d6c32f87670d4e)) (q (w 0x1a3436b8af10d36 0x19c00bc0210026 0x207c43480210026 0xbb42ad80151032) (w 0x5630b80070b5a 0x1ac42ea815b0acd 0x71c0df864f0bca 0x1aec09e827500a6))) (q (q (w 0x1d6c421883d0356 0x1a34353808f0d36 0x66334865701a6 0x1a3441c80290d75) (w 0x96334865701a6 0x177400b850b003d 0x17745788025002f 0x1a3436b808f0032)) (q (w 0x8400980668033 0x206440f8869002e 0x1430b80150032 0x1c001800b001e) (w 0x442d6800905da 0x1620380068007 0x162005c02f0039 0x2c03e8083165e)))) (q (q (q (w 0x54c00380050a86 0x54400480030d1a 0x17e40f04005801e 0x2e063800702f2) (w 0x9cc5ee81e102f1 0x3e3468007003a 0x2cbc02c823102f1 0x2c007807d0106)) (q (w 0x31c0038151000a 0x160a980090006 0x19c0bf800d1a51 0x196c010810d0226) (w 0x1b5c57886a70cd6 0x334409400b8d1a 0x48c0d7400d9022 0x177419181730f76))) (q (q (w 0x197c3b385fd0d86 0x3441a80230972 0x8c54284b90a5a 0x54c28881510036) (w 0x209a006c65f0ece 0x19ac32d800b0002 0x1a3436b8af10d4e 0x189441a88370bba)) (q (w 0x144c1768007001a 0x14004815302a2 0x1b40ee40018006 0x2400180050002) (w 0x1c06281dc800f 0x1400180090002 0xb42001c7dd0003 0x1800101ea))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h94 h95 h97 h109 h112 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2499051 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4063,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R Z3094 u59 59)⟩,⟨(R u15 Z305 15),Z1197,(R u98 Z2151 98),Z3465⟩,⟨(R u15 Z513 15),(R (R Z1388 u92 92) u95 95),(R u48 (R Z2456 u47 47) 48),Z3696⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1746,(R Z2752 u119 119),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4113,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,(R Z2005 u119 119),(R u94 Z3210 94)⟩,⟨(R Z347 u79 79),Z1223,(R (R Z2195 u47 47) u59 59),Z3539⟩,⟨Z547,Z1412,Z2623,Z3756⟩,⟨Z814,Z1792,Z2788,Z3914⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u94 (R u82 Z1107 82) 94),(R u48 Z2031 48),(R u63 Z3273 63)⟩,⟨Z398,Z1247,(R u48 Z2230 48),Z3585⟩,⟨(R Z614 u92 92),(R u94 Z1528 94),(R Z2673 u50 50),Z3800⟩,⟨Z926,(R u98 Z1836 98),Z2904,Z3946⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1155 u31 31) u55 55),(R u57 Z2074 57),Z3357⟩,⟨(R u65 Z440 65),(R u94 (R u82 Z1319 82) 94),(R Z2275 u112 112),Z3637⟩,⟨(R Z694 u30 30),(R u94 Z1551 94),Z2719,Z3848⟩,⟨(R Z966 u81 81),(R (R Z1900 u97 97) u109 109),(R u57 Z2969 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4069 u45 45) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,(R u98 Z1950 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z315 15),Z1205,(R u98 Z2158 98),Z3491⟩,⟨Z522,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2488,Z3706⟩,⟨(R u15 Z780 15),Z1763,Z2757,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,(R Z2009 u119 119),(R Z3224 u128 128)⟩,⟨(R Z352 u79 79),Z1227,Z2205,Z3546⟩,⟨(R Z559 u79 79),Z1447,(R (R Z2645 u119 119) u123 123),Z3761⟩,⟨(R (R Z825 u79 79) u112 112),Z1799,(R Z2804 u114 114),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4164,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2043,Z3319⟩,⟨Z403,(R Z1256 u17 17),(R u48 Z2241 48),Z3595⟩,⟨Z618,(R u94 Z1533 94),Z2682,Z3813⟩,⟨Z937,(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z3955⟩⟩,⟨⟨(R Z270 u2 2),(R Z1176 u95 95),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3397⟩,⟨(R u65 Z449 65),(R u94 (R u82 Z1332 82) 94),(R u48 Z2343 48),Z3644⟩,⟨(R u94 Z703 94),(R (R Z1628 u30 30) u31 31),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),(R Z2991 u50 50),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R (R Z1979 u47 47) u55 55),(R u127 Z3154 127)⟩,⟨Z323,Z1212,Z2166,Z3498⟩,⟨(R u15 Z529 15),Z1399,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3722⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z1770 u33 33),Z2768,Z3901⟩⟩,⟨⟨⟨Z141,(R (R Z4128 u45 45) u109 109),Z141,Z141⟩,(R Z1072 u81 81),(R u48 Z2016 48),(R u63 Z3265 63)⟩,⟨Z378,Z1232,(R Z2219 u123 123),Z3560⟩,⟨Z575,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2653,Z3765⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1803 34),Z2875,(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1129,Z2056,Z3327⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),Z2253,Z3616⟩,⟨(R u15 Z630 15),(R u94 Z1538 94),Z2692,Z3827⟩,⟨Z950,Z1855,(R u57 Z2932 57),Z3960⟩⟩,⟨⟨Z282,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),Z3447⟩,⟨Z486,Z1344,Z2374,Z3668⟩,⟨(R u94 Z716 94),(R u94 Z1646 94),Z2736,Z3868⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),(R (R Z3015 u114 114) u121 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1048 u17 17),Z1986,(R Z3198 u61 61)⟩,⟨Z333,Z1216,Z2179,Z3521⟩,⟨Z536,Z1404,(R (R Z2615 u55 55) u59 59),Z3743⟩,⟨(R u48 Z790 48),Z1780,Z2781,Z3907⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,(R u18 Z1082 18),(R u48 Z2025 48),(R u63 Z3269 63)⟩,⟨Z388,Z1236,Z2223,Z3575⟩,⟨Z598,(R u94 Z1482 94),Z2664,Z3789⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R Z2883 u55 55),Z3938⟩⟩,⟨⟨(R u65 Z227 65),Z1141,(R Z2062 u112 112),Z3335⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),Z2265,Z3620⟩,⟨Z652,(R u94 Z1542 94),(R Z2699 u114 114),Z3835⟩,⟨Z961,Z1881,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R u34 Z2134 34),Z3460⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),(R u127 Z2425 127),Z3684⟩,⟨(R u15 Z729 15),(R u98 Z1735 98),(R Z2747 u119 119),Z3876⟩,⟨(R u82 Z999 82),(R u34 Z1924 34),Z3087,(R (R Z4055 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1021 u92 92),(R u98 Z1942 98),(R Z3096 u59 59)⟩,⟨(R u15 Z308 15),Z1199,(R u98 Z2152 98),Z3467⟩,⟨(R u15 Z517 15),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 (R Z2458 u47 47) 48),Z3697⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1751,Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4114 u45 45) u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,Z2006,(R u94 Z3212 94)⟩,⟨(R Z348 u79 79),Z1224,(R (R Z2196 u47 47) u59 59),Z3540⟩,⟨Z548,Z1413,Z2630,Z3758⟩,⟨Z815,(R Z1794 u97 97),Z2793,Z3916⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,(R u82 Z1109 82),Z2034,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z400,(R u57 Z1248 57),(R u48 Z2235 48),Z3589⟩,⟨(R Z615 u92 92),(R u94 Z1529 94),Z2678,Z3803⟩,⟨Z934,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3949⟩⟩,⟨⟨(R u65 Z238 65),Z1156,(R u57 Z2080 57),Z3375⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),Z2329,Z3639⟩,⟨(R Z695 u30 30),(R u94 Z1552 94),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R Z967 u81 81),(R (R Z1903 u97 97) u109 109),(R u57 Z2971 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4073,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1032,Z1955,(R (R Z3121 u92 92) u123 123)⟩,⟨(R u15 Z317 15),Z1208,(R u98 Z2160 98),Z3493⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),(R u57 Z2499 57),Z3716⟩,⟨(R u48 (R u15 Z781 15) 48),Z1765,Z2761,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,(R Z2010 u119 119),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z353,Z1228,Z2211,Z3547⟩,⟨(R Z560 u79 79),Z1464,(R (R Z2646 u119 119) u123 123),Z3762⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1800 34),(R Z2805 u114 114),Z3925⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4167,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2044,Z3321⟩,⟨Z404,Z1262,(R u48 Z2242 48),Z3596⟩,⟨(R u15 Z619 15),(R u94 Z1534 94),Z2683,Z3817⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),(R Z2911 u128 128),Z3956⟩⟩,⟨⟨Z275,(R (R Z1177 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3399⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),(R u48 Z2344 48),Z3651⟩,⟨Z704,(R (R Z1629 u30 30) u31 31),Z2733,Z3861⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z3003,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R (R Z1982 u47 47) u55 55),(R u127 Z3165 127)⟩,⟨Z329,Z1213,Z2170,Z3500⟩,⟨(R u15 Z530 15),Z1400,Z2594,Z3724⟩,⟨(R u15 Z785 15),Z1777,Z2773,Z3902⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4129 u45 45) u109 109),(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1074 u81 81),(R u48 Z2019 48),(R u63 Z3266 63)⟩,⟨Z384,Z1233,(R Z2220 u123 123),Z3561⟩,⟨Z593,(R (R Z1473 u31 31) u61 61),Z2654,Z3773⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2878,Z3934⟩⟩,⟨⟨(R u1 Z213 1),Z1130,(R Z2058 u112 112),Z3328⟩,⟨(R u1 Z417 1),(R (R Z1285 u81 81) u121 121),Z2257,Z3617⟩,⟨(R u15 Z632 15),(R u94 Z1539 94),Z2693,Z3829⟩,⟨Z951,Z1868,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4017⟩⟩,⟨⟨Z287,Z1182,(R u34 Z2122 34),Z3449⟩,⟨Z488,Z1349,Z2375,Z3670⟩,⟨Z719,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2743,Z3873⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),(R (R Z3016 u114 114) u121 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4109,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,Z1988,(R (R Z3199 u30 30) u61 61)⟩,⟨Z336,Z1217,Z2185,Z3524⟩,⟨Z541,Z1406,(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨(R u48 Z792 48),Z1789,Z2782,(R (R Z3908 u45 45) u109 109)⟩⟩,⟨⟨⟨Z185,Z4154,Z185,Z185⟩,(R u18 Z1089 18),(R u48 Z2026 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z395,(R u57 Z1239 57),(R u48 Z2224 48),Z3578⟩,⟨Z600,(R u94 Z1483 94),Z2665,Z3793⟩,⟨Z917,(R u98 Z1827 98),(R Z2884 u55 55),Z3939⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1151 u31 31) u55 55),(R Z2063 u112 112),Z3337⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),Z2269,Z3632⟩,⟨(R (R Z666 u79 79) u109 109),(R u94 Z1545 94),Z2700,Z3837⟩,⟨Z962,Z1882,Z2965,Z4030⟩⟩,⟨⟨(R Z298 u66 66),Z1191,(R u34 Z2137 34),Z3462⟩,⟨Z501,(R (R Z1366 u31 31) u59 59),(R (R (R Z2430 u79 79) u109 109) u112 112),Z3686⟩,⟨(R u15 Z735 15),(R u98 Z1736 98),(R Z2748 u119 119),Z3879⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z3091,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4067,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z309 15),Z1200,(R u98 Z2154 98),Z3488⟩,⟨(R u15 Z518 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 (R Z2459 u47 47) 48),Z3703⟩,⟨Z777,Z1752,Z2755,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,(R Z2007 u119 119),(R u94 Z3221 94)⟩,⟨(R Z350 u79 79),Z1225,Z2200,Z3542⟩,⟨Z554,Z1418,(R (R Z2641 u119 119) u123 123),Z3759⟩,⟨Z817,(R Z1795 u97 97),Z2794,Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4161,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2040,Z3317⟩,⟨Z401,(R u57 Z1251 57),(R u48 Z2236 48),Z3591⟩,⟨(R Z616 u92 92),(R u94 Z1530 94),Z2680,Z3806⟩,⟨Z935,(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z3950⟩⟩,⟨⟨(R u65 Z239 65),Z1158,(R (R Z2086 u33 33) u45 45),Z3385⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u48 Z2341 48),Z3641⟩,⟨Z698,Z1606,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R Z969 u81 81),(R (R Z1904 u97 97) u109 109),(R u57 Z2972 57),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,Z4074,Z88,Z88⟩,Z1037,Z1958,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z318 15),Z1210,(R u98 Z2161 98),Z3495⟩,⟨(R u15 Z525 15),Z1395,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3718⟩,⟨(R u15 Z782 15),Z1766,Z2762,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u81 81),Z2011,(R u127 Z3255 127)⟩,⟨Z363,Z1230,Z2214,Z3553⟩,⟨(R Z564 u79 79),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2647,Z3763⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1801 34),Z2859,Z3928⟩⟩,⟨⟨(R u1 Z207 1),(R u94 (R u82 Z1120 82) 94),Z2047,Z3323⟩,⟨Z405,Z1264,Z2247,Z3613⟩,⟨(R u15 Z620 15),(R u94 Z1535 94),Z2690,Z3823⟩,⟨(R Z941 u17 17),Z1850,(R u57 Z2921 57),Z3957⟩⟩,⟨⟨Z276,(R (R Z1179 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3424⟩,⟨(R u65 Z452 65),Z1341,(R u48 Z2345 48),Z3661⟩,⟨(R u94 Z709 94),(R (R Z1630 u30 30) u31 31),Z2734,Z3864⟩,⟨(R u18 Z973 18),(R u34 Z1911 34),Z3004,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4103,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1044 u17 17),(R (R Z1983 u47 47) u55 55),(R (R Z3175 u109 109) u121 121)⟩,⟨Z330,Z1214,Z2172,Z3505⟩,⟨(R u15 Z531 15),Z1401,Z2598,Z3725⟩,⟨(R u48 (R u15 Z786 15) 48),Z1778,(R Z2776 u50 50),Z3903⟩⟩,⟨⟨⟨Z172,(R (R Z4131 u45 45) u109 109),Z172,Z172⟩,Z1076,(R u48 Z2020 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z385,Z1234,(R Z2221 u123 123),Z3566⟩,⟨Z595,(R u94 Z1478 94),Z2655,Z3774⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2880 u55 55),Z3935⟩⟩,⟨⟨(R u65 Z221 65),Z1132,(R Z2059 u112 112),Z3331⟩,⟨(R u1 Z420 1),(R (R Z1286 u81 81) u121 121),Z2258,Z3618⟩,⟨(R Z643 u45 45),(R u94 Z1540 94),(R Z2696 u114 114),Z3830⟩,⟨Z952,(R (R Z1874 u33 33) u45 45),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4018⟩⟩,⟨⟨Z288,Z1184,(R u34 Z2125 34),Z3456⟩,⟨Z489,Z1355,(R (R Z2378 u109 109) u112 112),Z3680⟩,⟨(R u15 Z725 15),(R u34 Z1723 34),Z2744,Z3874⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z3071,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4110,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,Z1993,(R (R Z3200 u30 30) u61 61)⟩,⟨Z342,Z1218,(R (R Z2191 u47 47) u59 59),Z3536⟩,⟨Z542,Z1407,(R (R Z2619 u55 55) u59 59),Z3747⟩,⟨(R u48 Z793 48),Z1790,Z2783,Z3912⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4156,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1095 18),(R u48 Z2028 48),(R u63 Z3271 63)⟩,⟨Z396,(R u57 Z1242 57),(R u48 Z2228 48),Z3579⟩,⟨Z606,(R Z1499 u95 95),(R Z2670 u50 50),Z3794⟩,⟨Z922,(R u98 Z1828 98),Z2897,Z3944⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1153 u31 31) u55 55),Z2064,Z3339⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),(R Z2270 u112 112),Z3633⟩,⟨(R (R Z670 u79 79) u109 109),(R u94 Z1546 94),Z2707,Z3842⟩,⟨Z963,Z1888,(R u57 Z2966 57),Z4032⟩⟩,⟨⟨Z300,Z1192,(R u98 Z2145 98),Z3463⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),(R u48 Z2446 48),Z3688⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1739 98),(R Z2749 u119 119),Z3880⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R Z3092 u59 59),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u98 Z1948 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z314 15),Z1202,(R u98 Z2157 98),Z3489⟩,⟨(R u15 Z519 15),(R (R Z1391 u92 92) u123 123),(R u48 (R Z2460 u47 47) 48),Z3704⟩,⟨(R u15 Z778 15),Z1754,Z2756,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,(R Z2008 u119 119),(R u94 Z3222 94)⟩,⟨(R Z351 u79 79),Z1226,Z2203,Z3543⟩,⟨Z558,Z1420,(R (R Z2642 u119 119) u123 123),Z3760⟩,⟨Z820,(R Z1796 u97 97),Z2795,Z3918⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4163,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1114 82),Z2041,Z3318⟩,⟨Z402,(R u57 Z1254 57),(R u48 Z2240 48),Z3593⟩,⟨(R Z617 u92 92),(R u94 Z1532 94),Z2681,Z3810⟩,⟨Z936,(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨Z244,Z1161,Z2094,Z3395⟩,⟨(R u65 Z447 65),(R u94 (R u82 Z1331 82) 94),(R u48 Z2342 48),Z3642⟩,⟨Z702,Z1623,(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z970,Z1905,Z2978,(R (R Z4040 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4075,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,Z1971,(R u127 Z3152 127)⟩,⟨(R u15 Z320 15),Z1211,(R u98 Z2163 98),Z3496⟩,⟨Z528,Z1398,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3719⟩,⟨(R u15 Z783 15),(R Z1768 u33 33),Z2767,Z3900⟩⟩,⟨⟨⟨Z139,(R (R Z4127 u45 45) u109 109),Z139,Z139⟩,(R Z1071 u81 81),(R u48 Z2013 48),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z377,Z1231,(R Z2217 u123 123),Z3559⟩,⟨Z565,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2652,Z3764⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1802 34),Z2872,Z3929⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1121 82),Z2053,Z3325⟩,⟨Z406,Z1273,Z2252,Z3614⟩,⟨(R u15 Z621 15),(R u94 Z1536 94),Z2691,Z3826⟩,⟨Z948,Z1852,(R u57 Z2922 57),Z3959⟩⟩,⟨⟨Z277,(R (R Z1180 u95 95) u119 119),Z2117,Z3445⟩,⟨Z459,Z1343,(R Z2354 u45 45),Z3663⟩,⟨(R u94 Z714 94),(R Z1631 u31 31),Z2735,Z3866⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),Z3007,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4104 u45 45) u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1046 u17 17),(R (R Z1984 u47 47) u55 55),Z3177⟩,⟨Z332,Z1215,Z2174,Z3517⟩,⟨Z532,Z1403,Z2604,Z3726⟩,⟨(R u48 (R u15 Z787 15) 48),Z1779,(R Z2779 u50 50),Z3906⟩⟩,⟨⟨⟨Z175,(R (R Z4132 u45 45) u109 109),Z175,Z175⟩,(R u18 Z1077 18),Z2021,(R u63 Z3268 63)⟩,⟨Z386,Z1235,(R Z2222 u123 123),Z3572⟩,⟨Z596,(R u94 Z1480 94),Z2656,Z3787⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2881 u55 55),Z3936⟩⟩,⟨⟨(R u65 Z225 65),Z1135,(R Z2061 u112 112),Z3333⟩,⟨(R u1 Z421 1),Z1288,Z2259,Z3619⟩,⟨Z650,(R u94 Z1541 94),(R Z2697 u114 114),Z3831⟩,⟨Z960,(R (R Z1877 u33 33) u45 45),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4019⟩⟩,⟨⟨Z289,Z1187,(R u34 Z2128 34),Z3458⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),(R (R Z2379 u109 109) u112 112),Z3683⟩,⟨(R u15 Z726 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2746,Z3875⟩,⟨(R u82 Z997 82),(R u34 Z1923 34),Z3086,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z1999,(R (R Z3201 u30 30) u61 61)⟩,⟨Z345,Z1222,(R (R Z2193 u47 47) u59 59),Z3538⟩,⟨Z546,Z1411,(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨(R u48 Z795 48),Z1791,Z2787,Z3913⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4157,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u48 Z2029 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z397,(R u57 Z1245 57),(R u48 Z2229 48),Z3582⟩,⟨(R Z612 u92 92),(R u94 Z1527 94),(R Z2671 u50 50),Z3799⟩,⟨Z924,(R u98 Z1829 98),Z2898,Z3945⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1154 u31 31) u55 55),(R u57 Z2067 57),Z3341⟩,⟨(R u65 Z437 65),(R Z1311 u30 30),(R Z2271 u112 112),Z3635⟩,⟨Z671,(R u94 Z1548 94),Z2710,Z3847⟩,⟨(R Z964 u81 81),Z1894,(R u57 Z2968 57),Z4034⟩⟩,⟨⟨(R u15 Z302 15),Z1196,(R u98 Z2148 98),Z3464⟩,⟨Z512,Z1381,(R u48 Z2448 48),Z3692⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2750 u119 119),Z3881⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R Z3093 u59 59),Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
