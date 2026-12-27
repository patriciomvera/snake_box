import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 126456320278586) (lf 548871) (lf 548871)) (lf 3288702989) (lf 123709085524113) (lf 7852630109)) (node (lf 113811198697607) (lf 133602945179827) (lf 123709890977997) (lf 3440961)) (node (lf 14698373275) (lf 138001394393259) (lf 66527500754985) (lf 3252619)) (node (lf 56628003282983) (lf 129207314800843) (lf 62129722695729) (lf 10469810204))) (node (node (node (lf 1122439) (lf 123159127523406) (lf 1122439) (lf 1122439)) (lf 1360113478899417102) (lf 16309248147) (lf 3482023)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 53332555800609) (lf 3457359)) (node (lf 1310874) (lf 3825606689) (lf 9150666052578913616040) (lf 3408255)) (node (lf 127005875298439) (lf 14027432139) (lf 1990771) (lf 14630469667))) (node (node (node (lf 10403029131) (lf 15033213024) (lf 10403029131) (lf 10403029131)) (lf 3288719405) (lf 66526963769417) (lf 3309861)) (node (lf 954862087250813074) (lf 12349530290) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 10805780625) (lf 1876181) (lf 9224444023324234498218) (lf 15369109520)) (node (lf 15637749927) (lf 14027448463) (lf 7852679253) (lf 16644333688))) (node (node (node (lf 43433863536651) (lf 128658296356966) (lf 43433863536651) (lf 43433863536651)) (lf 132503030800529) (lf 14698504347) (lf 3277107)) (node (lf 50031738707987) (lf 136901614297269) (lf 57731273482279) (lf 3244397)) (node (lf 1859747) (lf 1712329) (lf 1080994218402152620) (lf 10201374744)) (node (lf 96218878664843) (lf 53331750363153) (lf 1693419988130136120) (lf 113261912113206)))) (node (node (node (node (lf 9518817198302440800262) (lf 136351925076026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 8855378520966094717072) (lf 25502253148)) (node (lf 44532435656719) (lf 133602945163411) (lf 123709890928797) (lf 3547567)) (node (lf 10478164982626875818004) (lf 138001260044443) (lf 108807751456828358694338600) (lf 3449251)) (node (lf 56628540203047) (lf 1053962173398221003) (lf 1657386792527921200) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 128656685744206) (lf 22541666230281) (lf 22541666230281)) (lf 97318524510351) (lf 7852466261) (lf 3293449)) (node (lf 3422740499) (lf 12416622741) (lf 12986944728738600517664) (lf 3359067)) (node (lf 1318945) (lf 21475229728) (lf 59930564976683) (lf 3539327)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 203417436708914) (lf 1876003))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 12691900403601361141784) (lf 3424553)) (node (lf 1253401) (lf 1515577) (lf 1089997568963535010) (lf 3408231)) (node (lf 123705863938201) (lf 1892553) (lf 9224444022773874507946) (lf 133050571571216)) (node (lf 12416524425) (lf 1712209) (lf 112434528969722038816768052) (lf 113261375242286))) (node (node (node (lf 113809185431691) (lf 131957099724906) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026295952) (lf 53332555817045) (lf 3408183)) (node (lf 10537361547) (lf 833265998702641304) (lf 196819494387750) (lf 3408241)) (node (lf 1384611) (lf 14027399305) (lf 16175194343) (lf 131951596797976)) (node (lf 129204227498123) (lf 132505178595533) (lf 136905574121656) (lf 15369420854)))) (node (node (node (node (lf 1204363) (lf 827459) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 1990869) (lf 3162371)) (node (lf 82209907429036952849055752) (lf 8929061900174174208146) (lf 1008927827197264028) (lf 3293509)) (node (lf 121508719730843) (lf 1126003273486385306) (lf 132506789404841) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 132507057856689) (lf 11678277678))) (node (node (node (lf 900803498022609030) (lf 123159932829786) (lf 900803498022609030) (lf 900803498022609030)) (lf 131403384971431) (lf 2007253) (lf 3293467)) (node (lf 1466515) (lf 1499191) (lf 15101296848) (lf 3539291)) (node (lf 6509830173) (lf 811075) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 16443662563) (lf 15436374118))) (node (node (node (lf 7453250302387237781643) (lf 15704342629) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703081) (lf 1558297154291458122) (lf 3309867)) (node (lf 101165808427156) (lf 8120639543) (lf 860261) (lf 3211625)) (node (lf 1335331) (lf 15503843463) (lf 7315742797) (lf 10939990040)) (node (lf 1400875) (lf 62127843434569) (lf 1103514964915290292) (lf 15369355310))) (node (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 63225610018867) (lf 6241869901) (lf 3391803)) (node (lf 120407060603027) (lf 1116994424494424216) (lf 15504007335) (lf 3539313)) (node (lf 1482921) (lf 58829979639883) (lf 16040943823) (lf 10940022812)) (node (lf 129205167022219) (lf 114912858284177) (lf 136905574121656) (lf 133053121708086)))) (node (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 16309198995) (lf 3326211)) (node (lf 114910844559503) (lf 3825639445) (lf 6510338127) (lf 3293515)) (node (lf 8117414155484147122316) (lf 103916332548268) (lf 136905372803241) (lf 3506557)) (node (lf 127005875314855) (lf 7315529805) (lf 1085498367919587504) (lf 12483584058))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 1071953480082866318) (lf 16443416725) (lf 3178789)) (node (lf 99516339626131) (lf 1396146674501730326) (lf 123709823778976) (lf 3440993)) (node (lf 6509830161) (lf 1745097) (lf 130307900137643) (lf 113259361976336)) (node (lf 89464347826477860678582280) (lf 1504253957957607438) (lf 1126034063570518194) (lf 16107462768))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 1558297154224209946) (lf 3457327)) (node (lf 1269787) (lf 3825541145) (lf 1908965) (lf 3391851)) (node (lf 811043) (lf 5973352521) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 58827831894059) (lf 62128917192781) (lf 66528305946681) (lf 133052584837166))) (node (node (lf 13892706443) (lf 92484965266054652776169490) (lf 6510321693) (lf 3522875)) (node (lf 12550627475) (lf 172627285393434) (lf 66528037642343) (lf 3539315)) (node (lf 1876149) (lf 129206509478091) (lf 16040714415) (lf 10469531676)) (node (lf 8633913990596238000266) (lf 132506252353741) (lf 16846250203) (lf 119859250413626))))) (node (node (node (node (node (lf 155659) (lf 128655343566906) (lf 155659) (lf 155659)) (lf 7315267629) (lf 132505178546321) (lf 208914994790492)) (node (lf 13892968591) (lf 133603213615283) (lf 123709890977949) (lf 3473729)) (node (lf 120409073868939) (lf 102816351084699) (lf 66528037642313) (lf 3375481)) (node (lf 30239321546759) (lf 120410416439435) (lf 62129722499121) (lf 15369207836))) (node (node (node (lf 11208351879) (lf 13825253454) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 133055538430098) (lf 3514795)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 53332555735073) (lf 3490127)) (node (lf 10738679950) (lf 175925618933792) (lf 1925227) (lf 3441023)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 64329148555315) (lf 14631067738))) (node (node (node (lf 11476770955) (lf 15369764960) (lf 11476770955) (lf 11476770955)) (lf 3288719401) (lf 53332287234073) (lf 3326245)) (node (lf 954862087519248530) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 15100813465) (lf 125358554317000) (lf 8781713157805590528170) (lf 126453501706256)) (node (lf 12416589993) (lf 13893197967) (lf 7852679221) (lf 100067235512366))) (node (node (node (lf 43433863536647) (lf 131956831289446) (lf 43433863536647) (lf 43433863536647)) (lf 797232803100295312) (lf 16846119067) (lf 3326259)) (node (lf 50031738707979) (lf 101717107875993) (lf 196819561537634) (lf 3309933)) (node (lf 368681) (lf 1908937) (lf 1067481769849749676) (lf 15369175064)) (node (lf 129204361732267) (lf 62127843385361) (lf 1693419987324829752) (lf 119858981978166)))) (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 8855446076609906966672) (lf 3129438)) (node (lf 44533509398541) (lf 133603213598867) (lf 123709890863261) (lf 3178821)) (node (lf 10478164982626875817996) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 56628003266567) (lf 981897982156300426) (lf 1657386792527724592) (lf 133051376877596))) (node (node (node (lf 9740205152083657170950) (lf 131955220676686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 131403519221931) (lf 5973385237) (lf 3457297)) (node (lf 3422773267) (lf 16443187381) (lf 12986944728738600452128) (lf 3391835)) (node (lf 2214830105) (lf 175925618933792) (lf 58830516477995) (lf 83572547584016)) (node (lf 1384489) (lf 15906611405) (lf 203417369460786) (lf 1335397))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 3288702993) (lf 1794139) (lf 3457321)) (node (lf 48929945346057) (lf 3825655861) (lf 1089999767986790562) (lf 3424615)) (node (lf 123705863938193) (lf 1646727) (lf 1941613) (lf 136349106503696)) (node (lf 15637881001) (lf 53331750412365) (lf 136905641320661) (lf 119858445107246))) (node (node (node (lf 9731956871) (lf 133056611369066) (lf 9731956871) (lf 9731956871)) (lf 1080961228892078224) (lf 53332555817037) (lf 3424567)) (node (lf 12550643867) (lf 1116994424628740264) (lf 15638257891) (lf 3457393)) (node (lf 1417379) (lf 15638012041) (lf 16175194319) (lf 133051108442136)) (node (lf 102816082649227) (lf 114912858316945) (lf 16712106168) (lf 126456051843126)))) (node (node (node (node (lf 1335435) (lf 1876035) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 1745043) (lf 3187075)) (node (lf 79724190736521) (lf 1482805) (lf 995415378645057692) (lf 3342661)) (node (lf 121508719763613) (lf 1126002723126591642) (lf 136904835915977) (lf 3416479)) (node (lf 100617059377319) (lf 6241755211) (lf 132507057660081) (lf 12214255651))) (node (node (node (lf 900812294115631238) (lf 14630559834) (lf 900812294115631238) (lf 900812294115631238)) (lf 131403384971407) (lf 1745045) (lf 3391773)) (node (lf 1220629) (lf 31339772796967) (lf 15101296800) (lf 3318163)) (node (lf 2214797329) (lf 630857) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 7046832169) (lf 1695823) (lf 16443662515) (lf 15704342563))) (node (node (node (lf 1155085) (lf 15705350250) (lf 1155085) (lf 1155085)) (lf 7583703057) (lf 1558297154291458074) (lf 3359023)) (node (lf 101165338624136) (lf 66524279136281) (lf 893029) (lf 3309929)) (node (lf 319523) (lf 1892487) (lf 7315742765) (lf 95667712540696)) (node (lf 32438747504683) (lf 62128917192783) (lf 1117027413064843444) (lf 126455514972206))) (node (node (node (lf 13892722831) (lf 136355683172466) (lf 13892722831) (lf 13892722831)) (lf 63225878454323) (lf 6241869853) (lf 3440955)) (node (lf 102814874558603) (lf 1531963) (lf 16040911015) (lf 3359091)) (node (lf 1876137) (lf 99739700883462732043010058) (lf 16040943791) (lf 95667980976156)) (node (lf 6862972516324592599178) (lf 132506252353743) (lf 16846315755) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 26941189349415) (lf 1990875) (lf 3350935)) (node (lf 114910844559501) (lf 7852204085) (lf 6376087631) (lf 3342667)) (node (lf 10805797007) (lf 103916332548252) (lf 132506789159081) (lf 3539325)) (node (lf 100617059360903) (lf 5436448781) (lf 1085498367919390896) (lf 1335363))) (node (node (node (lf 5033385995) (lf 131956025983066) (lf 5033385995) (lf 5033385995)) (lf 1071953480082833550) (lf 66526963769429) (lf 3195173)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 1859683) (lf 3490145)) (node (lf 10805813401) (lf 1876169) (lf 131407411962027) (lf 119856431841296)) (node (lf 11879653543) (lf 1504253957890457614) (lf 2007157) (lf 16241279011))) (node (node (node (lf 43431850270731) (lf 16242221170) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849705) (lf 16846135515) (lf 3506479)) (node (lf 32437539397651) (lf 8120639529) (lf 1941733) (lf 3457387)) (node (lf 1368227) (lf 7047094345) (lf 132507057873101) (lf 113259898847256)) (node (lf 90067113590792198824411146) (lf 53331750395921) (lf 66527500640313) (lf 136351119769646))) (node (node (lf 113811198697611) (lf 92487031301390908245950482) (lf 6241820701) (lf 3350935)) (node (lf 14698111123) (lf 172627285327898) (lf 62129454243913) (lf 3277173)) (node (lf 1026919682631073954) (lf 113813212455051) (lf 8855513644349823500462) (lf 113260167282716)) (node (lf 3288703019) (lf 123709085556881) (lf 16846250171) (lf 123157785346106))))) (node (node (node (node (node (lf 548875) (lf 131953878499386) (lf 548875) (lf 548875)) (lf 7315234829) (lf 132506252353681) (lf 25502318700)) (node (lf 7600842263877932630150) (lf 102816619585683) (lf 121510733455517) (lf 3506497)) (node (lf 8043618171440365453450) (lf 138001260109995) (lf 66528037642281) (lf 3408249)) (node (lf 56628540153895) (lf 129206509461643) (lf 62129454063665) (lf 126454307012636))) (node (node (node (lf 1171591) (lf 15369617486) (lf 1171591) (lf 1171591)) (lf 1360112928808026126) (lf 1744981) (lf 3547567)) (node (lf 1204243) (lf 16443154611) (lf 53332287299617) (lf 3539279)) (node (lf 1310862) (lf 21475295280) (lf 59930565173323) (lf 3473791)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 203417436708962) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 126458870415456) (lf 10403045515) (lf 10403045515)) (lf 3288719377) (lf 66526963769369) (lf 3260711)) (node (lf 30238247673875) (lf 12349530278) (lf 133606435250403) (lf 3342691)) (node (lf 15100813457) (lf 1695945) (lf 9224444023324234301610) (lf 128652524994576)) (node (lf 11879653513) (lf 16040714383) (lf 8121131093) (lf 102266258800686))) (node (node (node (lf 9731956875) (lf 133056342933606) (lf 9731956875) (lf 9731956875)) (lf 1080961229026328744) (lf 1126020867820175514) (lf 3391797)) (node (lf 10404368996933625331722) (lf 136901614297257) (lf 1612345848116297766) (lf 3285391)) (node (lf 434221) (lf 1646729) (lf 1080994217999302828) (lf 126454038577176)) (node (lf 102815948431499) (lf 62128917192721) (lf 136905641238713) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 14630469699) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 8855446076609906933904) (lf 2056431)) (node (lf 82209907429036952849072140) (lf 6863008549520194945170) (lf 1008927827197329612) (lf 3195205)) (node (lf 121506840682651) (lf 1126003273486450858) (lf 136905372803303) (lf 3219847)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 1657386792259289136) (lf 136349911810076))) (node (node (node (lf 84122371432583) (lf 133054732320846) (lf 84122371432583) (lf 84122371432583)) (lf 97318524477583) (lf 7852499029) (lf 3490065)) (node (lf 12013756563) (lf 16443220149) (lf 12986944728738332016672) (lf 3473755)) (node (lf 2214830097) (lf 175925618933792) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 3288670247) (lf 14832738445) (lf 16846332147) (lf 1876131))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 7583703085) (lf 52233044189259) (lf 3162411)) (node (lf 48932092846089) (lf 3825655849) (lf 1876069) (lf 3457383)) (node (lf 123705863905425) (lf 1892559) (lf 7584194667) (lf 85772107743256)) (node (lf 15637749897) (lf 62127843434573) (lf 136905641320629) (lf 123156980039726))) (node (node (node (lf 96216999387271) (lf 136355146301546) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 6510321755) (lf 3522871)) (node (lf 14698127515) (lf 1116994424628740248) (lf 16040927463) (lf 3482023)) (node (lf 1482915) (lf 1663051) (lf 16175194287) (lf 136349643374616)) (node (lf 129205167055019) (lf 123709085573321) (lf 136905574121656) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 16309248213) (lf 3219847)) (node (lf 97317584773263) (lf 3825639475) (lf 1008927826794610844) (lf 3162443)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 136904835915945) (lf 3441021)) (node (lf 96218610196615) (lf 7315497035) (lf 132506789224625) (lf 12215148598))) (node (node (node (lf 900812294652502150) (lf 15369715802) (lf 900812294652502150) (lf 900812294652502150)) (lf 792729753094504590) (lf 16443482325) (lf 3490077)) (node (lf 29139004497941) (lf 1396146674501828646) (lf 123709823778976) (lf 3375457)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 131407546245347) (lf 102264245534736)) (node (lf 7046897705) (lf 1504253957957607498) (lf 16846315699) (lf 15704809578))) (node (node (node (lf 86321394720907) (lf 16107044965) (lf 86321394720907) (lf 86321394720907)) (lf 97318524526737) (lf 12765570287955624935450) (lf 3408175)) (node (lf 101165808427144) (lf 3825639449) (lf 958565) (lf 3342697)) (node (lf 352291) (lf 126457663258758) (lf 7584194637) (lf 100065759117336)) (node (lf 58827831877675) (lf 53331750412305) (lf 2039929) (lf 128654538260526))) (node (node (lf 113811198713999) (lf 32439284424723) (lf 6510321749) (lf 3473723)) (node (lf 120407060603019) (lf 32439015923739) (lf 1071984270166999206) (lf 3391859)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 16040911055) (lf 100066027552796)) (node (lf 8633913991695816810658) (lf 123709085573265) (lf 16846315739) (lf 12482797626)))) (node (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 1794195) (lf 3416479)) (node (lf 114910844690577) (lf 11363716797751741530132) (lf 1843297) (lf 3359055)) (node (lf 10738679950) (lf 103916332482716) (lf 8855486620552901755048) (lf 3359103)) (node (lf 127005875364007) (lf 7315628109) (lf 1085498367650955440) (lf 13825064995))) (node (node (node (lf 5033517067) (lf 133055537627226) (lf 5033517067) (lf 5033517067)) (lf 1071952929991475342) (lf 53332287332377) (lf 3227941)) (node (lf 117108525703317) (lf 101717107957927) (lf 63229100089443) (lf 3514795)) (node (lf 10805813393) (lf 1745101) (lf 138004481532075) (lf 123154966773776)) (node (lf 12416524455) (lf 14027448523) (lf 8121131123) (lf 16241680498))) (node (node (node (lf 43431850270727) (lf 16643981413) (lf 43431850270727) (lf 43431850270727)) (lf 132503030849681) (lf 14832853147) (lf 3522863)) (node (lf 32437539397643) (lf 8120639513) (lf 2007269) (lf 3506539)) (node (lf 1400995) (lf 7047159881) (lf 132507057873069) (lf 119856968712216)) (node (lf 90068884478223274941366282) (lf 62127843418129) (lf 1693419988130267224) (lf 102266795671606))) (node (node (lf 11745222791) (lf 102816619602099) (lf 6241755165) (lf 3375425)) (node (lf 12550627467) (lf 1414162721943142426) (lf 62129454243881) (lf 3309941)) (node (lf 1368103) (lf 129207314784459) (lf 1974385) (lf 119857237147676)) (node (lf 3020251149) (lf 132505178579089) (lf 16846119099) (lf 12483076154))))) (node (node (node (node (node (lf 548883) (lf 133053390143546) (lf 548883) (lf 548883)) (lf 11879686315) (lf 8265082710607389065360) (lf 25502318684)) (node (lf 1187857) (lf 133603213631667) (lf 121510733389981) (lf 3522881)) (node (lf 1286173) (lf 138001260109979) (lf 108807456308923179341512744) (lf 3424633)) (node (lf 30239724199943) (lf 129207314768011) (lf 1657386792527921232) (lf 128653330300956))) (node (node (node (lf 1368199) (lf 126457662455886) (lf 1368199) (lf 1368199)) (lf 97318524510375) (lf 6241853525) (lf 3383707)) (node (lf 1812127763) (lf 12685090997) (lf 12986944728738600517712) (lf 3211609)) (node (lf 1261710) (lf 21475295264) (lf 59930565173291) (lf 3506559)) (node (lf 8486322021408760414342) (lf 14832771277) (lf 1666395641519816754) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 7583703087) (lf 66526426767385) (lf 3309863)) (node (lf 30238247673863) (lf 12282380454) (lf 1053968771944571042) (lf 3359079)) (node (lf 88521223381137) (lf 15503843529) (lf 9224435015574619766954) (lf 131951059927056)) (node (lf 15637815465) (lf 1071971074416656526) (lf 8121131061) (lf 11677491246))) (node (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 1080961229026328720) (lf 1810525) (lf 3359031)) (node (lf 10537361555) (lf 136901614297241) (lf 196819561537574) (lf 3375473)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 16175194347) (lf 128653061865496)) (node (lf 129205167038635) (lf 123709085573325) (lf 16712106216) (lf 12214640694)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 1794261) (lf 2048238)) (node (lf 82209907429036952849072136) (lf 8929043885775664726162) (lf 1008927827197329564) (lf 3227973)) (node (lf 121506572230805) (lf 1126003273486450842) (lf 132506789404873) (lf 3375485)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 132507192074449) (lf 11677319203))) (node (node (node (lf 92919001391241) (lf 136353267253326) (lf 92919001391241) (lf 92919001391241)) (lf 96218744414351) (lf 1810645) (lf 3162395)) (node (lf 1269907) (lf 9002857885867424759956) (lf 123709890896033) (lf 3490139)) (node (lf 53328528777233) (lf 614467) (lf 1630362445917470762) (lf 10939924496)) (node (lf 7046766631) (lf 15906480269) (lf 138005152948403) (lf 15435874339))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 3288670225) (lf 52233044189211) (lf 3244331)) (node (lf 87971199090824) (lf 3825655833) (lf 827491) (lf 3539303)) (node (lf 1008894837687255184) (lf 1695879) (lf 62129722712109) (lf 10200834072)) (node (lf 8560118009301034123400) (lf 53331750412361) (lf 136905641074869) (lf 11677769774))) (node (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 32439284441139) (lf 53332555816989) (lf 3359035)) (node (lf 102814874558611) (lf 1116994424628641944) (lf 15638257831) (lf 3506545)) (node (lf 1417385) (lf 58829979623499) (lf 16040943847) (lf 10469269532)) (node (lf 129204361715851) (lf 132505178595529) (lf 16712007864) (lf 131953610063926)))) (node (node (node (node (lf 89070240874630) (lf 15704342595) (lf 89070240874630) (lf 89070240874630)) (lf 15906218125) (lf 14698586259) (lf 3293443)) (node (lf 114909770817679) (lf 7852171315) (lf 6510338139) (lf 3244363)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 136905372803273) (lf 3473789)) (node (lf 127005338443943) (lf 6241787981) (lf 1085498367919587536) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 1071953480082866342) (lf 14832803989) (lf 3522845)) (node (lf 86321931657363) (lf 1396146674501828630) (lf 15101198496) (lf 3408225)) (node (lf 6509830169) (lf 1679561) (lf 138004616011947) (lf 9664225296)) (node (lf 7046766601) (lf 12322848423588720623630) (lf 16309313715) (lf 16107044899))) (node (node (node (lf 112710479126669) (lf 16108003440) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 1558296054712582170) (lf 3440943)) (node (lf 828750302635262088) (lf 8120639541) (lf 1876195) (lf 3359083)) (node (lf 417827) (lf 1646665) (lf 7584194605) (lf 102264782405656)) (node (lf 32438747488267) (lf 62127843434513) (lf 66528306077785) (lf 131953073193006))) (node (node (lf 11745222795) (lf 63225878470707) (lf 6510321741) (lf 3506491)) (node (lf 120409073885339) (lf 172627285393450) (lf 1908841) (lf 3424627)) (node (lf 1876141) (lf 120410416455883) (lf 16040911023) (lf 102265050841116)) (node (lf 8633859947400709554314) (lf 132505178595473) (lf 16846315707) (lf 113262180548666)))) (node (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417126) (lf 1990803) (lf 3449251)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 53332555800657) (lf 3408207)) (node (lf 10738679950) (lf 103915929829532) (lf 9150634525732254580904) (lf 3383707)) (node (lf 127005338427527) (lf 6241755149) (lf 1085497268139327664) (lf 13825761358))) (node (node (node (lf 9597722763) (lf 136354072559706) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 66526426865689) (lf 3260709)) (node (lf 117110136316053) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 15100813469) (lf 1876173) (lf 9224444023324234498250) (lf 9664503824)) (node (lf 11342766217) (lf 16040730831) (lf 66528306159669) (lf 16643981347))) (node (node (node (lf 43433863553039) (lf 16644874360) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 121510733373595) (lf 3162419)) (node (lf 50031738724379) (lf 101717107974297) (lf 1892455) (lf 3539307)) (node (lf 1466531) (lf 5973286921) (lf 132507057627309) (lf 123155503644696)) (node (lf 102816082665643) (lf 62128917192777) (lf 1693419988130267192) (lf 12214362166))) (node (node (lf 13892706439) (lf 100617462112403) (lf 123709890978005) (lf 3408193)) (node (lf 14698111115) (lf 103916399648939) (lf 66527500755017) (lf 3342709)) (node (lf 30239724216359) (lf 120410282221707) (lf 62129722695761) (lf 123155772080156)) (node (lf 7315234859) (lf 132506252353737) (lf 1130536563082215610) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d612982470e61 0x21de1e984990769 0x139243cc33109c5 0xf1a43dc15302b2) (w 0x21d42c6487d86c2 0x220638f86c690ff 0x220e42284f91099 0x13e4442c4450ec9)) (q (w 0x222638f867c910f 0x21c442484450ed1 0x1a1e31286869117 0x221643388851089) (w 0x1a04446c7090e0d 0x2246129832a911f 0x1ae2449c71f0ca5 0x12b435cc7070e12))) (q (q (w 0x13e42ee47078bc2 0x189c38e860a912b 0x226638f871c912f 0x12b444dc60b0d6a) (w 0x227e38f866e913b 0x228643183e50e85 0x59c34886b30c81 0x1b32452c3351147)) (q (w 0x22a627488a78c42 0x1c0a455c1bd0581 0x22b630588999132 0xb02329c8890ca5) (w 0x1c7c37348af8592 0xfac1f883429163 0xfc635e862c87d7 0x1b9a316c1ed0479)))) (q (q (q (w 0x91c19548b39126 0x20ec2378788916b 0x1c9e393860a916f 0x5f416348b98c46) (w 0x21fe27c887e9177 0x163245ec1d90441 0xcac25688bf8bb6 0x230633e86b50dce)) (q (w 0xa2e0af828b002d 0x492461c34d106d 0x1c2c32f48c5828a 0x197e0b3827b0c72) (w 0x147a463c2d10569 0x174a464c36309de 0x7c01a48cb8556 0x1b1e45886c6919b))) (q (q (w 0xd841aa83e90685 0x15b412b8598919f 0x23462a5854d1076 0xa32279c4f30c1d) (w 0x227c33e428d853e 0x23560ce84f491a7 0x183a46bc50d0bdd 0x1c4c35b48d98bf2)) (q (w 0xfcc25b48db8e22 0x1854353844891bb 0x18562bc860e8893 0x1f82353c1430241) (w 0x5a46fc7c30106 0x23863e1879500ee 0x1a14471c6bd0d75 0x1a82473c4ab11cb))))) (q (q (q (q (w 0x23a639286a18dda 0x1a8a475c3ff096d 0x196e32d86a38d7a 0x19fa335c61f0cd5) (w 0xca4476c7110e26 0x23c638f86a891df 0x188c33b48f38d6a 0x23d638986708c47)) (q (w 0x5a311c6230d5d 0x23c438747a38f46 0x23e6473832891ef 0x5a3d3c7a7002d) (w 0x39c07487998f32 0x1c8e391860a91f7 0x23f63d18079103d 0x88c47fc6210cb1))) (q (q (w 0x1e441049018d06 0xf9c1a149038f4e 0x1eb63d68016920b 0x125c41a49078686) (w 0x1c7c33349099086 0x242e44785e08ccf 0xae4486c6670cf9 0x1e563ca8016921f)) (q (w 0x1964488c6ed0e49 0x244e11186598c16 0xb1a32ec6250cb9 0x15dc3074915833a) (w 0x24663898710922f 0x213248dc1c102f5 0x48a48ec7e505a2 0x248607e891f80f2)))) (q (q (q (w 0xcd2491c0830471 0x186c32149258d16 0xa64451461b82ce 0x17f43074299866a) (w 0x228e1c184648c87 0x482493c0770245 0x173448d492981f2 0x56c2f585ef09ba)) (q (w 0x24ae26e85b89237 0x11c189492d89ae 0x1e9c24b87a2925f 0x24ce47283289263) (w 0x24d60ad815f058d 0x40407e80f90f45 0x24e603b8126926f 0x3e400b493b81fa))) (q (q (w 0x7b42a2493d81fa 0x20c093493f8bf6 0x250e26285409283 0x4824a2c9010651) (w 0x3ec00b494781f6 0x252e38f869c9293 0x1c4c355494d8d6a 0xcd4224868c929f)) (q (w 0x25460ce823c8893 0x182c19488890e39 0x255627c84e692a7 0x5a4abc6c70b19) (w 0x24d400b49598f22 0x1e7e3cf8016926b 0x8e24adc4bd108d 0x257e03d895d83d6)))))) (q (q (q (q (q (w 0x6924b0c8cf0b39 0xd9c28f496382b6 0xa424b2c59b0b32 0x17a22d7c2a50b5e) (w 0xb024b3c4d909ba 0x18843754969850a 0x1dfc239883092d7 0x82410a854492db)) (q (w 0x136c1d4856492df 0x1b5e38f86d692e3 0xbb24b9c1d905f5 0xcaa176c2ef02e2) (w 0x240419542ef848a 0x1bda4bac2451203 0x25de33986f78e12 0x19f4379c71f0de5))) (q (q (w 0x25ee09d812092f3 0xc9a4bec1c304c5 0x2606303897f91da 0x181a4c1c18912e9) (w 0x1c4c334498591da 0x136c2b146698dea 0xa7c153830e930f 0x1c1648c87049313)) (q (w 0xc9c4c5c8d305f1 0x208424d8830931b 0x18e43858610931f 0x1cd24c8c1670012) (w 0x1cea4c9c7f700e6 0x2656080893700d6 0x166a37ac7130de9 0x7641124997847e)))) (q (q (q (w 0x88432983289333 0x224cec2451337 0x1b22308c6130c22 0x2464374461391ea) (w 0x267e2de85a88d93 0x7e24d0c0fb0f4d 0x1c4c32a49a3840e 0x10bc24a49a58ce2)) (q (w 0xb3c168876c934f 0x26ae46982fa9353 0x7643ed49ad864e 0xb443e149af9012) (w 0x212c24c882c9363 0x1f9424c87e09367 0x213424c882e936b 0x125c24c881e936f))) (q (q (w 0xfbc1a1498f931e 0x26ee13b82fc9373 0x19e24dec1890449 0x152c30446258c4a) (w 0x26fe0c484e88cf3 0x13260b084d70991 0x4924e0c89f0e1d 0x1342a449c380fe)) (q (w 0x19a42d449c58096 0x1242a44669856a 0xb4419549c7808e 0x272e27c85e29393) (w 0x1a0a34ec8b10d39 0xcac458c6eb0c42 0x273e13b898c939b 0xada4e8c2770b55))))) (q (q (q (q (w 0x1b6a486c327121a 0x83c11c49d38dda 0x6ec11c49d58412 0x13a430989ba93af) (w 0x276613b82f88c27 0x1e7a36cc7130db1 0xbda4edc7a70932 0x22cc11049dd8c4a)) (q (w 0x1fdc24c87fa9167 0x240c24b88fc93bf 0x23f64c783b300fe 0x27863fc84970ff5) (w 0x165a4f1c0fb01f2 0x125c41b49e58a96 0x125c41c49e7908a 0x126441349e9908e))) (q (q (w 0xb444db49eb908a 0x1a2c385869493db 0x20fa1b9c33506e6 0xfcc258468b9292) (w 0x1fc04189588d2b 0x1f5c12287469293 0x27c610c824713df 0x18224f7c87513dd)) (q (w 0xc7c18749f38a9a 0x10bc1de84b093eb 0x13a21dec3450686 0x89432b861f0d96) (w 0x162a30fc4bd03b2 0x1c2436546578a9a 0x22ae45589628d97 0xf1a4fbc4810685)))) (q (q (q (w 0x49a4fcc0830af2 0x5d413549fb81f6 0x166c0e3851e93fb 0x2bc08249ff8b2e) (w 0x280e1b083429403 0x265a502c4b10742 0x1b242c449978a96 0x9b41634a078c12)) (q (w 0x282e0b782f09413 0x1742506c42f0685 0x283e2f385ef0556 0x162410f84e10a5d) (w 0x188437386550db6 0x19c433a86270c3a 0x7642a682fb0cde 0x188623f89f68c3b))) (q (q (w 0x99e134816f04cd 0x9a627b85bb0bcd 0x1b9c38785890c06 0x19c627b85ee8cdf) (w 0xa7c17446db8592 0x17ac0e5851c93ef 0x1b1c2734a118bce 0x71c2f746c78b1a)) (q (w 0x8f40f0826b0386 0x7bc11e4a138476 0x285e4e98530942b 0x14fa482c3ed1209) (w 0x6f44b14a198bf6 0x287645582c69437 0x20d23a8c751002d 0x182250fc8250936))))))) (q (q (q (q (q (q (w 0x131a313c6270e1e 0x2642510c5770ae6 0x1392511c26f04ea 0x255e27c818912ae) (w 0x20fa512c2ad0ba5 0x12ca513c82f0936 0x5a400b4a29885e 0x1e8c24d879e82d3)) (q (w 0x28b61ff83429457 0x28be2f384dd141d 0x1f82518c0650245 0x1d72519c7e30936) (w 0xb1a51ac75b0936 0xe9c2594a37850e 0xa1c1894a39896e 0x1f2251ec60d1477))) (q (q (w 0x27bc2b58739048a 0x1f0c1678752947f 0x290e23986089483 0x5140914a458a9a) (w 0x131a524c065148f 0x126442344c789ae 0x12643e64a4b9052 0x24cc2544a4d8f92)) (q (w 0x123c19e84909267 0x124603c8124891f 0xca2377c6bd0ddd 0x24f43e2898b9316) (w 0x24a249ec0d90f22 0x72c2f54a4f8286 0x15bc4a14a518bce 0x13c627884c89287)))) (q (q (q (w 0x226630588990bc1 0x226c2544a538b7a 0x295e4a7872094ab 0x11b452cc60b08a2) (w 0x242c1934a5b892e 0x12cc0a584089217 0x297619e83390962 0xc3a2b1c3ab0ac5)) (q (w 0x189c3544a5f8202 0x1534296462788a2 0x841b2803494c3 0x1672532c1c914c7) (w 0x13dc2ce4a678a1a 0xcac2f1823f14d3 0xfe45164a6b85ba 0x165c1098562945b))) (q (q (w 0x17cc2114a6d8b3a 0xab41864a6f8bf2 0x17dc3074a71854a 0xd0c207838a94e7) (w 0x29de236845494eb 0x15e44ebc9d70479 0x13402283c694f3 0x7260e4803294f7)) (q (w 0x1aea53ec1410249 0xa1c2dc46bb8dde 0x13ec1ef85868ddf 0x2a06076812294ff) (w 0x472541c41b0f95 0x2a16032811d8282 0x28ee2f981f11475 0x2a1e0cc851109e9))))) (q (q (q (q (w 0x12a2544c3cf0959 0x1c843054a8b888a 0x2a3e23c8a54951b 0x1c82548c46d14a9) (w 0x182c388c7110e26 0xcd254ac6031527 0x1c3c30246938d26 0x2a662f9860e952f)) (q (w 0x24443664a9b8ae2 0x1e409346cd8c16 0x2a7647686089223 0x182254fc1290241) (w 0xa2a388c60b0e22 0x11cc3b94aa183e2 0x2a9631287289547 0x1822553c60b05fa))) (q (q (w 0x2aa617c89c19382 0x48a555c687064d 0x1a243364aad8252 0x2abe09b8a548cdb) (w 0x1cc2558c025078d 0xfcc5584ab380d6 0x2ade2b7860e956b 0xb1255cc5bb1529)) (q (w 0xb942f74abb804e 0x2afe1e9858a957b 0x2842560c89b094d 0x22b444a4ac38fa2) (w 0x16e42d98ac2958b 0x17cc55c860f0a6a 0x14d624b846d0a96 0x182a55cc4110685)))) (q (q (q (w 0x1bac37687258e4a 0xf4c561c5870dd7 0x183c24b85710f92 0x1f6c27c854b0be6) (w 0x1f4c3eb87cd0a6a 0x14d42ad8ab88a6b 0x12c229aca830fa2 0xd0c563c3ab0752)) (q (w 0x14d63e885350822 0x1d4a456c8ad0bc5 0x13e42714ac9829a 0x2b360e182c49597) (w 0x145427a81bd0bdd 0x2b462b78a98959f 0x66427a45358a6a 0x1a3e347833495a7))) (q (q (w 0x1b262c386c90c05 0x12aa56ac50d0bcd 0xb404f4ad78d6a 0x2b6e0e0851c95b3) (w 0xcd256ec5bb0c0d 0x4ac19346918d22 0x2a62570c2dd15bf 0x1ac00b4ae38ace)) (q (w 0x1cc4074812501ce 0x4c409c81210ee6 0x183a572c7910252 0x1af43574ae78ace) (w 0x2a96552860a95d3 0x27fa354c8890d51 0x13c1c548898ace 0xbe2575c5410a7e)))))) (q (q (q (q (q (w 0x226c2554aa5954a 0x2bbe06c845295db 0x295e3058a5708a5 0x14342cb4af181be) (w 0x1abe45c86ae95e7 0x126c45cc0d914ad 0x1f1257ac7c90f96 0x2bd41898af795e2)) (q (w 0x1f243e5849b0ee6 0x15c424584670be6 0x1f4420883430902 0x49257ac5b70a76) (w 0x2bee0908af9808a 0x1c7438f86e710fd 0x12c41e483fb0c16 0x1f243e58afd8936))) (q (q (w 0x1f4c2b387d70ae2 0x2bd43e884110686 0x28443ed4af58836 0x159c3e885b115ea) (w 0x23a6474860a95eb 0xb0416381bd0349 0xe8c1d084b0834b 0xa1c4d8832695ff)) (q (w 0x1aac22980df0f8a 0x1c8438f87130cfa 0x12dc094860b0e3a 0x122c3b983a708ce) (w 0x16cc50887db0d57 0x1f2c3e884110686 0x1c7c38786068e43 0x9c0d249b18e3a)))) (q (q (q (w 0x26c430541a5858e 0x16ec580c4671363 0x1f2c24d87210b72 0x17cc2b385710f92) (w 0x2bf43ed472195ea 0x1f5c3e985b31422 0x1f4420883430f96 0x2bf6167832a95eb)) (q (w 0x1f0c0a188750ea6 0x19f40948791034a 0xfec305871d0e3e 0x159c3eb84b10966) (w 0x15c43e487cb0936 0x10441a1872115ea 0x15c43e485670fa2 0xfd443f41a58836))) (q (q (w 0x6fc466471d8792 0x131e0b084c68e3f 0x68a148c15f0521 0x56c0d441a382b6) (w 0x174626e85d08353 0xa3a265c1610995 0x5740f9428f82be 0x7d60ae81f483e7)) (q (w 0x7da0fcc15d03f1 0x56c0d341f782ba 0x1c8626c88c8834f 0x174a3c8c4dd1195) (w 0x136428e45d389ba 0x148626c85208a3b 0x15822b2c4db0ac9 0x136428f456189b6))))) (q (q (q (q (w 0xa360af828c8a3f 0x25222d7c15f0b5d 0x5744d1487f80f2 0x232e0b08a209193) (w 0x2892466c5f31285 0x5540ee4943886a 0x141e268850683bb 0x14221bac32f06e9)) (q (w 0x1344285450989a2 0x172626a85c88a17 0x9e213dc15704f5 0x54c0c7427982ae) (w 0x15662698558831f 0x6420edc15503b5 0x564260419182a6 0x12fe0ac84be8983))) (q (q (w 0x257a261c1590985 0x1dc50a49498af2 0x268e24b8a7692bf 0x197a345c7c10d15) (w 0x122452e465f82ae 0x288624b8a90942b 0x22509c0771425 0x186400446178c2e)) (q (w 0x186631c81668013 0x59a31cc63b02cd 0x18fc0b3463b8c7a 0x59e32081668c7b) (w 0x6e231fc64b0371 0x199414e41b98c92 0xcd63468334853b 0x18ca305c7290c15)))) (q (q (q (w 0x1c4c14e46338e26 0x6e638481b8853b 0x18fa315c6ed0c55 0x1af431a463f8dda) (w 0x18de34486368c6b 0x18ba320c70b0d81 0x1c2c326462f8e16 0x18e638686388c93)) (q (w 0x18ea19ac70d0669 0x1c04347463b8e02 0x191637286448c97 0x18a231ec6e50c79) (w 0x1acc31846298d66 0x193635986988c63 0x1a4230bc6b30c2d 0x19ec33146658d66))) (q (q (w 0x2633d80088cc7 0x5a0adc15b002d 0x58400b416d82da 0x5460a8801682c3) (w 0x5a0aec15d002d 0x5ac00b415f82be 0x19ee3cd801682d7 0x5a344c7ab002d)) (q (w 0x1ef400b468d8f62 0x1a463dc80168d1f 0x5a34cc771002d 0x1ed400b46b38f82) (w 0x5e39780168d7b 0x5ea007c00f02f5 0x540bd40138026 0x5ee19884c0802b)))))))) (q (q (q (q (q (q (q (w 0x130a25fc331097d 0x133c0bd44c18662 0x12fe26784be82f7 0x132a260c4cf0981) (w 0x70439044c389ae 0x1b0626b88ca8997 0x257a372c4dd1285 0x15ac55a46ed8ae6)) (q (w 0x6960d28a988e03 0x1c261e3804712b1 0x161a0d2cad10349 0x1f5427c870b8a9a) (w 0x163c2f3470d834a 0x5bc28f859c8b1f 0x27fc389c9870426 0x1ca606f82f88e43))) (q (q (w 0x1cbe54689190c09 0x258a3b8c7d11571 0x941aa401f803e 0x1eae01182c68f37) (w 0x1ec6009800f02bd 0xf241fc870d0fad 0x1ed64f783288e1b 0x12c23dcc0df1319)) (q (w 0x1c944b5870d0d56 0x28fc49e81268d57 0xd3c3e4887f0c1e 0x1aac24d87c9028a) (w 0x28e409480b104da 0x1dc40d284c70b72 0x1dca355c7d30f96 0x119c245845301be)))) (q (q (q (w 0x1f0616e83268f7b 0x2ba438687bd0961 0x1f6c392872712d6 0xf1c1d18a048e1b) (w 0x1f2420f83e710fe 0x17dc3e2870d0936 0x1f443ed86ab0c1a 0x1f2c3b8833d0fa6)) (q (w 0x1c361b88a588d57 0x119c307856b0f92 0xf1a3dec3f90962 0x126c3e4887f0ad6) (w 0xe8c2dc80b10f7a 0x18223dec3f90962 0x232e17d84570a52 0x19fc44f88f11232))) (q (q (w 0x8fc06f83290cfa 0x18342fb859b0f8a 0xeac24587730f7a 0x4a41fc84b108ce) (w 0x131c3e88a391422 0x1aac0d287d50ee2 0xeac2cd46ab8f96 0xfe41f3857a8f7b)) (q (w 0x250e16e832a927b 0x22924afc23f0651 0x7da502c4ff0a02 0x3450e4a258096) (w 0x2976104831e94b3 0xc3c53bc20903ed 0x440578a918626 0x2bd644b867c956b))))) (q (q (q (q (w 0x24f6258893d0c1d 0x28fc581c6870651 0x514303860f0e36 0x4a43e58b010936) (w 0xca2582c4671472 0x1bac2c54b07947e 0x1dc4582893c9613 0x1aac2d685bb034a)) (q (w 0x10c42dc46ab8836 0x2c162b4860e927b 0x165c2ce8213130d 0x29844e987249617) (w 0x162a586c7d50fae 0x21d41944b0f84a6 0x182447b84549623 0xed2589c47301be))) (q (q (w 0x2b5258ac7270d46 0x25ac2c54b178b96 0x21d438b83d71633 0x28e40a286090e62) (w 0x28e409f8aa31637 0x119c2a68b1a9547 0x2c6c58287d69637 0x1f5c2a68aa2963b)) (q (w 0x1aac58e84b107f2 0x2a8e0d287d50ee2 0x1f2258eca9d0651 0x1aac5518b1f869a) (w 0x23a647483b69547 0x122c1fd814b0969 0x2c8e02381f69643 0x2c7a592caf50655)))) (q (q (q (w 0x36408b4b2786e2 0xcac44785e29653 0x166c2cb823f09ee 0x540078958911f) (w 0x340824b2b8026 0x2cbe0ea88a4965b 0x1aac0d28b270fa9 0x1c462a68710964f)) (q (w 0x1152598c7d50fae 0x37c2338b270d5e 0x17dc3e2848b0ee6 0x2c52551caa30ee2) (w 0xf241f387c906e2 0x12c40d287d50ee2 0xa2416041a59546 0x2a8e2868a6c8ee3))) (q (q (w 0x2c7258ac26d115d 0x165c2ce854b047e 0x15343eb4b278a1a 0x2c262a68b089667) (w 0x2c7a0d2c1a51505 0x69420d87cb0936 0x1741dc41a58d56 0x1aae2b5860e80bb)) (q (w 0x2cd62a683710c4d 0x166a59bcaf5064d 0x8fc3048b398a96 0x2a344a989191677) (w 0x2cfe4788452967b 0xcb25a0c6a10775 0x114a196c71b0d0e 0x1a741da4b43929e)))))) (q (q (q (q (q (w 0x1f44506469d8b0e 0x2d1e4778606968b 0x4b45a4c5bd08e6 0x2d3610685649697) (w 0x12ca5a7c53f0a92 0x8c0ad4b51968a 0x2d562dd85a496a7 0x1b8a5abc6650da5)) (q (w 0x2cda371c5590cca 0x50c3a982dd0252 0x4925a8c7db16a2 0x103c1a14b5980d6) (w 0x27325aec7d116b7 0x1d4c38e887505ba 0x12c40948143028a 0x1f2434a87d70966))) (q (q (w 0x50c092471d8936 0x155c2aa88a4939b 0x3fc07d895896bf 0x2d8e16e890a96c3) (w 0x1f2438e834d0fa5 0x1f6c5a287cb0936 0x1f441a1840f16a2 0x2d3e1c08b4e8e3b)) (q (w 0xc9c16484310bd5 0x12cc09488970cfa 0x1c745a287d10686 0x2d962dd85ea96a3) (w 0x2d9e19386070592 0x11cc5b4c0df08a5 0x2db6458858c96d7 0x103c3e54b6f8656)))) (q (q (q (w 0x1f441a187c90936 0x23be4778a4496e3 0x25ac30382690b19 0xca433f86831232) (w 0xca2134c77308e6 0x21d41344a4596da 0x12cc09487cb027e 0x1f5c25883f50792)) (q (w 0x2d445b88b5d0d2a 0x2962134cb450e3a 0x2966211871d8162 0x1d4a5a2c5bd1361) (w 0x4a40a488751286 0x8fc5a449438296 0x2cae3e88b2a96a3 0x141a560c3d31581))) (q (q (w 0x2d7644c85dd036a 0x12aa5b6c70d0fa9 0x2dce1e98b7195ca 0x2dd629f836d08a1) (w 0x4925bbc4c50ade 0x127c1da4b798f36 0x2df609b832696f7 0x14142c681b10bbd)) (q (w 0x2e062a6860296ff 0x2e0e3ed846d1689 0x15625c2c5bd0c0d 0x13dc4f245598dc2) (w 0x27962fd860e8dc3 0x1f5c39388e316e5 0x1c3457187d496e7 0x2dce5c18b730fb2))))) (q (q (q (q (w 0x14fa5bbc5f316ed 0x11b45b94b83898a 0x1c8c4468b5c96e7 0x181219ac3350da2) (w 0x169c14a81670aae 0x140c33286c3097e 0x16f45298b7f0bba 0x2464391888d0dee)) (q (w 0x2d76392896b151a 0x14fa5bfc32114a5 0x25625c3c55b06fa 0x2e26232841d01ea) (w 0xcd41e78ae50959 0x238c3e387cf0b7a 0x2e2e26f857d0e4e 0x1f6c5c5841b0fb1))) (q (q (w 0x11d423b8b730f96 0x181410183289717 0x1f3c25182d702ce 0xdc1ba44a38f1e) (w 0x12f401bc3b9076a 0x1a5c25185a506eb 0x140427f864b0cca 0x1f3c52985bd0bba)) (q (w 0x1bdc30586870f8e 0x2a3448c8723111a 0x11d423b87270d46 0xf3c1e983350947) (w 0x11d423b87c70f9e 0x128c3e943358b7a 0x106c3ec87db1716 0x162a251cb730f96)))) (q (q (q (w 0x22545ae854d16fe 0xcd425684a30fae 0x11d420d87d90b7a 0x1e3c3e387cf08ee) (w 0x22345b987cb0fb6 0x25ac39388e30e46 0xd4c5c443358e4a 0x119c3e98b7b06da)) (q (w 0x192c34b849f06ea 0x110421d87c70f9e 0x149430243758f96 0xdd42fc87d516f6) (w 0x11e43b985bd08ee 0x246435185a50f96 0x1c8c54687270dee 0xe4c29643758b7a))) (q (q (w 0x2dcc1ba4393873a 0x106c3ec87db066a 0x2219acb730f96 0x186c36a437580b6) (w 0xc9c47284a8893f 0x13fe5a287d88947 0x192e53a834b12b1 0x1f2c19a841b09fd)) (q (w 0x2e0219ac7db16e6 0xe1c23246978b7a 0xd8c27a46d58206 0x28f651e8a7294eb) (w 0x2baa5aec7910581 0x2dce2628b830746 0x2dee18882a1051d 0x3cc1884b7f8626))))))) (q (q (q (q (q (q (w 0x2e0e33e832a9703 0xc925c4c0ad0581 0x181a5c5c25105b6 0x2c455a4b8d8bb2) (w 0x2e3e5708772956b 0x1cc43b9812d1621 0x2c445c78ac89623 0x2c461b081a49593)) (q (w 0x171c2e28b8b16bd 0x2b225c7c6090c0e 0x15542c349439286 0xffc1fc82689593) (w 0x250c2594b918962 0x182c3438b910fae 0x250e3ed83350f9a 0x1f6c3ec85bd1602))) (q (q (w 0x2e4e1b084b69603 0x1f345808b11096d 0x106c5804b11866a 0x15a42878b0a972b) (w 0x4fc249450f866e 0xce419b8b95172f 0x250c5888b01034a 0x16a219ac3350f9a)) (q (w 0x94c2c6494384da 0xa1c15f4b0187ae 0x2e5630d86fe9623 0xd0a5ccc2c9064d) (w 0x2ada242c487090a 0xeac5a644878bf2 0x17a25a6c53f0a92 0x2e761648b9b8b76)))) (q (q (q (w 0x1a1c48c83270c0e 0xf2425586bf0d6e 0x193c0ee4b27964e 0x17e45734b9f8c76) (w 0xdf41c3864a9743 0x1dcc0768465083a 0x1c9c47184ab08f2 0x1f445d087d707a6)) (q (w 0x283a325c5f90766 0x4bc5594ba386c6 0x2d840768773024a 0x192c097c129153e) (w 0x2ace2868b268c97 0x2b9c3eb83d315d9 0x1f3432584670bf2 0x2e9622e8a9e964f))) (q (q (w 0x1f2c3e6864b164e 0x11dc5ab85088c97 0x12b40d9835d08ea 0x238c2c3858b0956) (w 0x1534392872712d6 0x137c58287d707a6 0xcd42ea87c70f9e 0x180429641b38faa)) (q (w 0x3b423285a506da 0x12f43e584790ee6 0x2a3436c87230dee 0x2e9e09e8120964f) (w 0x1a1c546891916cd 0xcd45938ba98c16 0x6ce3ea81b30fa6 0x11e425588db0c11))))) (q (q (q (q (w 0x11e45d38772964f 0xcd45d483d50e62 0x1dcc23c8b3c9753 0xf4c3eb8ba901da) (w 0x3b40904b3d8792 0x92c16a861a9757 0xca419386930362 0x4ec39887530886)) (q (w 0x11dc3b98bab027a 0x12ac256847908ea 0x182c4718687167a 0x1f3c0d9860d0e4e) (w 0x1f2c3ec878f0f8e 0x48a0d9c64b0f9a 0x4bc0d9464b80b2 0x68a0d9c7cd0f96))) (q (q (w 0xa423c7c4f5004e 0x2cf616382c5053e 0x9c1634bab8342 0x2eb613682770f86) (w 0xbe2551c5691545 0x4045b087c5175a 0x23d42558ba901b2 0x4bc39388e3151a)) (q (w 0xb24195412f88ce 0x1f6409781b29753 0xee2097c7cb0f9a 0x17a20d9c12700b2) (w 0x17e45c34bad8592 0x2ebe28b8342970f 0x2b545d8c435141d 0x8fc5d44bb38a1a)))) (q (q (q (w 0xce428b8a0e976b 0x2ee62898a0e976f 0xb12595c1c31655 0x2eee17385ef09de) (w 0x254a5dec56f0991 0x2efe094814510ea 0x2f0619c8367141d 0x2e443eb8bbf0965)) (q (w 0x2efc3eb4bc3825e 0x1f445e08bb7096e 0x1f2c5e1848104d2 0x1822097c335025e) (w 0x1c3c4a98bbf8b06 0x76a5e1c129112e 0x16920edc6190c92 0x12f4324c7230dee))) (q (q (w 0x2bbe5778a9e978b 0x1f5c1e98bc78956 0x1ad45748ae71793 0x4bc23688970e4e) (w 0xa141634bcb8f9a 0x2f3e27b84e6979b 0x17425e8c2e10bd5 0x2ba45e34bd3855a)) (q (w 0x11b444b87270d6a 0x2f5606c8120978f 0xf54398813d08a6 0x1dcc3938ae9178e) (w 0x1f14097846d15e2 0x2f2e3e68bcb0bf6 0x2dc25ebc5151579 0x81c1314bd98d6a)))))) (q (q (q (q (q (w 0xce419e826897b7 0x161c5e184b897bb 0x1b9c2a583ab0752 0x3453744b9912e) (w 0xe8c26483550a7e 0x159c5c8850d0ab6 0x29be1b1826917ba 0x28e4239813f0ee5)) (q (w 0x1dcc59087b49723 0x19f450c87c515e2 0x4a427b88970972 0xecc53787d71472) (w 0x15bc2758b9115fe 0x1f44507836304d2 0x4bc5e5833517ba 0x14740b885d08973))) (q (q (w 0x29bc25c84eb9422 0xecc3e88a0f06c6 0x12e65e58bdd066a 0x1f34097846d16d9) (w 0xf2434e4a6f8972 0x1f5c2a68b1b0962 0x283c13484f70a1a 0x1f541b887d11772)) (q (w 0x2f7419a812f0972 0x13dc517412f94de 0x12f439186cb09c6 0x1f543ec812f0fa6) (w 0x29bc5ee83350972 0x12e609b8a20825f 0x167a34ec5cd17a1 0x183a537c55f04be)))) (q (q (q (w 0x252c43b4b1b8af6 0x2e461d383429643 0x1c2a5dcc287061d 0x152c5bb470b87a6) (w 0xf4c38585870faa 0x1c9c3eb86e715d2 0xcd427b850d112e 0x2f0e3e6846d025e)) (q (w 0x180c2a58b7716d9 0x1c3c57485e70b76 0xcd409788970e4e 0x2dde5e187cd08da) (w 0x2f225e1c0d9153d 0x225c35a87cd08da 0x138a5e4c72715d2 0x11441b6853f0976))) (q (q (w 0x2db42f985670a6a 0xcd40978bc90a2e 0x1c9c57487cd08da 0x2ddc3e987230d96) (w 0x16c45ba4b7789ee 0x2bba5bac5f30ace 0xf4c255872715d2 0x1f3423688970d6a)) (q (w 0x4bc2368b7495df 0x152c57787d716da 0x2ddc2f385bb0c06 0x225c393870f15d2) (w 0x2a0c3e6846d066a 0x15745954335825e 0x2a0e2b385970b3a 0xb02375c6eb0b19))))) (q (q (q (q (w 0x2e5c25b4aef850e 0xcdc5ee83610962 0x106c19a812f034a 0x1cc092412f825e) (w 0x2cae0398122866b 0x14bc2e0803d06e5 0x2b9451043738c06 0x2dd610681f296db)) (q (w 0x1f4c5bbc4bd09c5 0xdb452d4b97869a 0xb1c52083269793 0x39c09080b10276) (w 0x1f4c273817d10fe 0x4bc3e483c7069a 0x2f2c2528bc69797 0x1f1457887731792))) (q (q (w 0x1b2c44b867d0bf6 0x2e5c3ea860f0e46 0x2db427b812f0f92 0x2db63ec87230d96) (w 0x2db42b8856b1661 0x283a5b6c12f0f92 0x2db42f387d10862 0x2f1e2c2832a96db)) (q (w 0x2f625e4c4310685 0x1f345b683c9112e 0x1bc034895896db 0x1be0978b1e80d3) (w 0x236258fc3670bcd 0x2c2c5994bcb8ae2 0x283c2dd833d0c06 0x13dc3ea87d10bce)))) (q (q (q (w 0x2cce3ec87d5172e 0x1f3c586854d06e5 0x225c387812f0f8e 0x1f5c3ea8a8d0db2) (w 0x15ac3eb83d907be 0x1b2c5b883c91666 0x225c39186b50e1e 0x1f245e587d5097a)) (q (w 0x1f4c3ec87cb025e 0x1be3e68b6d00de 0x1f6a1b9c48508c9 0xf1a037c06f09fe) (w 0xe142a48485808e 0xd3c4ac44ff8ae2 0x1ae635c84a88f9f 0x1f4e12682510c35))) (q (q (w 0x616280818509c9 0xb12280c2950cbd 0x1bf42e44b0d92c6 0x1641e346fd8cca) (w 0x2db62f98b309667 0x1f525b8cb950b91 0x1adc48c857113e6 0x1f5c09787c90c1e)) (q (w 0xf1a5b6c06f16da 0x1a44ac8b95870a 0xf941a787310ae2 0x22ac51b40698792) (w 0x2a7c2554731850e 0x107c22980d900d2 0x106c3e5872715d2 0x1bc3e6812f0f92))))))))) (q (q (q (q (q (q (q (q (w 0x1a65988b6d0fae 0x180c37385d70b0d 0x22ae2a68a93112e 0xf1a5b6c3a50b2d) (w 0x26e21bdc37b00f2 0xdec3e749b987d2 0x2c2a1bdc56b07d2 0x15ac1a183ef0a2e)) (q (w 0xfa41a787088f9f 0x1f4429a83430a8a 0x107c20885f30ad6 0x17bc2e68a828a6b) (w 0xe1429a47098bce 0xd3c38489590a2e 0x1f4420889b9083e 0x1f2420f837a8a6b))) (q (q (w 0x10443e7437b825e 0x1f6c29a87d106f6 0x1a4037812f0f92 0xdee0e1859c80df) (w 0x12ac1e4867913fd 0x4bc3e4856b0fa2 0x1c3c57283450baa 0x1f241a688970d6a)) (q (w 0xe943894535825e 0x1c4e5b68b0a8e13 0x1f32384c70913fd 0x1a603780690a6a) (w 0x21fa037c3a31419 0x9dc4864535883a 0x3b429a8126921b 0x11b43e5812f0f92)))) (q (q (q (w 0x1f3403484790ee6 0x14d61a2834280d3 0xd0a4acc1bb0345 0x2f1c2f14a838752) (w 0x238c446867d095a 0x2b963938723112e 0x12da5b6c0e7023d 0x4bc3e48bdd120a)) (q (w 0x16f44854bc78fa2 0x2f66145830e97a3 0x1a409f8bc700d1 0x1f6c27b8a0e978f) (w 0x28643ea8697172e 0x2a343e286cb1232 0x11cc3eb8af10e46 0x132456387730f96))) (q (q (w 0x124c1d1834d0b42 0x2f7448284b1178e 0x4bc3e480690fa2 0x11cc50c8af695e3) (w 0x1f241a685a10992 0x1b345cb4af7825e 0x165c27b8af70faa 0x2b1c3e5877315e2)) (q (w 0x12c45e384930746 0x1f243e88bdd120a 0xbea366c069025e 0xd143e447738c46) (w 0x1a42408269025e 0x2f7448284b115e3 0x1b3409787c90fa2 0x124c25846cd80d2))))) (q (q (q (q (w 0x4bc3e48bdd120a 0x69419b8bc70fa2 0x2bc403486cd0fb2 0x1f445ee89050962) (w 0x1b36034812f0f92 0x2cc2578c4f709c5 0x2f7448284b108ce 0x15c42b587d100d2)) (q (w 0x1a609787c90d9a 0xbea097c4350685 0x17d450746cd8c4a 0xab615685e895ef) (w 0x2d7a598c1d10a5d 0x24ca5cbc5c70b8a 0x10ac14c4bc788da 0x4240d882010736))) (q (q (w 0x39c3ca42018216 0xe6e16e87f28533 0x23e2215c1ed0625 0x14145af4bdd88da) (w 0x3a414c4bdf8a06 0x2f862aa858a8533 0x195a5f1c1f10625 0x1ec1e348b19162)) (q (w 0x111416e84a297cb 0x2f9e16b83268947 0x2fa6193829b0c0d 0x2fae12082430c31) (w 0xd0a4d5c9ab0651 0x12c45f6c48b0912 0x2fc62fb8b0497df 0x59a5f9c2d5064d)))) (q (q (q (w 0xc4a5fac2410486 0x1e525fbc3110542 0x2fe63f480150026 0x8b6011822d12b1) (w 0x8ea4acc00f17f1 0x97411c4bf980da 0x17ec0f6831097f7 0x4e41228bdc97fb)) (q (w 0x30062c9823897ff 0x8e2601c5950475 0x69c11e4c0584ae 0x232411e4c0794f2) (w 0x2bc23248c98476 0x302e0cb84f49813 0x30362cd85370c1d 0x3ac607c13f0245))) (q (q (w 0x12a447984509823 0x3f407c87949827 0x15041d2838a982b 0x1fa44ac4c178a92) (w 0x30660e081a692b3 0xa0e14185cd0b71 0x8da60dc0250249 0x2b41864c1d832e)) (q (w 0x37c4b94c1f8622 0xd1e1a383429843 0x283a5d8cbb10bcd 0x1c3c4f944eb89d6) (w 0x3096231860e9847 0x22ce32b81d91165 0x195a613c2cf1305 0x27cc38b896b04a6)))))) (q (q (q (q (q (w 0x276c20e898e8e2f 0x30a603b807d0106 0x263a615c8d91191 0xa8418f4c2d984a) (w 0x49a618c20f185f 0xcaa616cc29185a 0xd3c3d34c33921e 0x30a409389e301fa)) (q (w 0x2e424f1c7fb185a 0x30aa5c8c465085e 0x3ec3d3802705e6 0x278c614812701fe) (w 0x30d617382c09857 0x30b41a780af02b5 0x53a61bcc29024e 0x16bc2f44c3985ce))) (q (q (w 0x1b1c4418c390582 0x16be11f88490a3a 0x4c05f82df01a5 0x16bc4678257029e) (w 0x2740d389e70066 0xd8411c8a79069a 0x3a453d804b0792 0x183c61b800b0022)) (q (w 0xbcc616884302fa 0x4940938c2b13c6 0x12c46440bf9852 0x7444d545af847a) (w 0x2fc11d823d047e 0x49c09280d90252 0x181205fc9e31852 0x243c19349e38aa6)))) (q (q (q (w 0x1f44a389da921f 0x30a64c7812500ee 0x1f4615c41d13b5 0x30b62bc898f00ee) (w 0x276c61bc0ff024d 0x15e4616898f13f6 0x106c4254c3b817e 0x189417c4c3d84ee)) (q (w 0x12f461fc5ab0df2 0x27ac61e841b1366 0x3642b98a4b0aee 0x30b409381010ff6) (w 0x30f605f8579131e 0xb1413682c91319 0x26d40cd8c41858e 0x3646148129187a))) (q (q (w 0x30ec09381010ff6 0x2fc2bc898f185a 0xb1c20d8290817f 0x1f461281269877) (w 0x9dc61f4c3d931e 0x27ac52589b3097a 0x30f42bb85730836 0x49c06c81010fee)) (q (w 0x263c05f849900fa 0x27ec61b879e987b 0x12644c78c3d185a 0x12c0934c37817e) (w 0x12644fd823d0f3e 0x30fe61e898f017e 0x263c61f80771855 0x276a61bcc37187a))))) (q (q (q (q (w 0x30fe4c780ff01f6 0x94c621c8b10651 0x263c20e815a988b 0x8e261bcc3d186e) (w 0x24e461b4c478ada 0x30ea61bcc3d187e 0x66c16382c5053e 0x27ec0938101187e)) (q (w 0x30dc4da898f185a 0x24d2616c60f13f7 0x1dc03e8c3b883a 0x263c61b89b5024e) (w 0x30fc0cd88c8987b 0x26d461480ff0236 0x17e42fe89fb186e 0xb124fdc98f185a))) (q (q (w 0x27ec61e4c29833a 0x243e4d4890e93f7 0x30b60ae815b0479 0x30b261bc94113f5) (w 0x30dc07f80fb069e 0x30de4fd85790106 0x13461ec0af0f45 0x30dc1a78083024e)) (q (w 0x31264fd80bf092e 0x20c093834f1879 0x2fc24b8c3713f6 0xa8c069814e987b) (w 0xaf430785b50522 0x8f40748011126e 0x274019834d180e 0x4944fc85790472)))) (q (q (q (w 0x29e41a78c49068a 0x20c0938c3d0096 0xa8e05f849713f6 0x95c27384f91075) (w 0xb7c33e80131102 0x30e40a7883f0656 0x27415182c10592 0x301c11c817d047e)) (q (w 0x3a4025823d14f2 0x27e4461834d187a 0x49409381291892 0x20d41a785790106) (w 0x27ec05f8497186e 0xd340278c06817f 0x1cea151c579078e 0x91c122883b07ee))) (q (q (w 0x49405788fc93f7 0x4dc3ae4c378242 0x30f60568a1c9873 0x211a624c9a505f5) (w 0x2a6c4234c4b83b2 0xbec13b81d91096 0x313605f87cd05f2 0x2242627c12d0651)) (q (w 0x3fc4d04c518266 0x268661b81211386 0x17f42fc8c4b0ff5 0x9dc16389b49897) (w 0x9461f4c5384da 0x26840928c558242 0x315e1d585649343 0x14fa4d2c9a505ed))))))) (q (q (q (q (q (q (w 0x266a5bac54916ea 0x484080879903b2 0x21fc00b86bd0272 0x1e402c89a1186e) (w 0x28fc4a3807f00e6 0x30dc05f80730ae2 0x183c62a89a10932 0x315620d89b29343)) (q (w 0x49262cc9b5139e 0xd845c849a19342 0x3fc0914b91878e 0x26842318c3698b7) (w 0xe042a449a18242 0x13a425e86bd0bf2 0x58417c8675114e 0x76425e8612986f))) (q (q (w 0x30dc2b886bd0c27 0xd34346818904ee 0x24d43ca841b0d1e 0x3ec5b0879902ba) (w 0x2d8606c810101fe 0x2aa2309c1890c25 0x20e42a1854b08f2 0x125c3e582770c26)) (q (w 0xa441604aa9817e 0x2cf44b18171037a 0x132455487e3186f 0x12c06c88c3069a) (w 0x1fe4074877d009a 0x2d8449880fd092e 0x1f8a554c5a1017e 0x20e44f38c370c26)))) (q (q (q (w 0x168455485710aea 0x125c3fc87cb01b2 0x2fc5b0893101fa 0x125c4b987ca9553) (w 0x91c10f4c5d817e 0x317433a88ff18bf 0x20ec4f381d90312 0x15c42b585751072)) (q (w 0x2fc24b87cb01b2 0x23fc4fd821e98bb 0x125c05f87cb0cea 0x36441c81d912e6) (w 0x25ce05f84970f96 0x29ec46181891536 0x125c3fc87cb18ba 0x27ee07e80bf16c2))) (q (q (w 0x2a6c4b9817d1881 0x1fe406c812914f6 0x2d844fd87e301fa 0x25ce24b80bf1342) (w 0x18724fdc1291881 0x20e441d89e7048e 0x25cc2b8856b0aea 0x1f2c3fc8aa9107a)) (q (w 0x24c407e80d9092e 0x1f324b9c0bf16c2 0x1872554c0bf048e 0x3f43fd87cd01b2) (w 0x2aa405f8b611262 0x19ba30ec9731092 0x150c394854b113e 0x2a6c42584c904ee))))) (q (q (q (q (w 0x1f340c486c71106 0x15c426f8aa9017e 0x2c6433a466f8792 0x9b42a287290a96) (w 0x1f9461b8a1d0be6 0x12c05f896d0cde 0x3a43bf8831009a 0x137c55480fd0ff6)) (q (w 0x24c42b88a7b0792 0x2fc5b0861d108e 0x313230ec9731092 0x150c3f2854b1382) (w 0x183c2f984c9186e 0x12c06c80bf12da 0x3f43fd80e9009a 0x1f92337c9310ad6))) (q (q (w 0x3644258c370c26 0x10443fd80bf0f9a 0x29ec467866f108e 0xd344f3861d0ad6) (w 0x242449880fd12e6 0x184e05780bf16c2 0x184a30ec9770b51 0x152c2a24613869e)) (q (w 0x15c44f2466f86da 0x24264b3885e8d8f 0x255a498c6f50b51 0x197410f49578492) (w 0x1cf424b873a92e7 0x1f3424b87ca92ef 0x270613b82b48f9b 0x213a31fc0290c7d)))) (q (q (q (w 0x91c57e4b61869a 0x1f9424b87e295fb 0x1f3605f87cc9883 0x20f2329c653043d) (w 0x2642626c84b092e 0x20024c8c331099e 0x184c0934c5d8312 0x209424c88428c27)) (q (w 0xbe413b8c5498c3 0x4a4194867d113e 0x4043fd80d91342 0x184c0938aa9131e) (w 0x62430f8c549553 0x159c2b48a4b13d6 0x1fec05f8a4d131e 0x2fc526805f184a))) (q (q (w 0x187e410898f0202 0x5043af82cf1359 0x2684094861f0e7a 0x263c08087fb01b2) (w 0x31565738a4a8c3f 0x212430f8c4b03b2 0x1fec05f8a4d1552 0x184c4c781270202)) (q (w 0x9c4fd89a08c3f 0x187c4da87fb13f7 0x49c0808c3f01b2 0x27ea30fc613131e) (w 0x4043fb8c3f01b2 0x263c093861f0932 0x2c144f549fb8c26 0x19cc37b85ab097a)))))) (q (q (q (q (q (w 0x2fc52681d91376 0x106c4d98c5504ee 0x26d424c87f7131e 0x2aa6231898e9377) (w 0x103c630834b09d5 0x36461f89bb0836 0x40430f89fb1552 0x26ee309898f024e)) (q (w 0x137c4dd89ed18b1 0x1fdc06c89a10252 0x49c080861f0932 0x184c4fd89b5131e) (w 0x187c1a989ea8c3f 0x184e3098127187e 0x20aa30fc3490685 0x16aa4ddc8490932))) (q (q (w 0xbdc33989fb8dee 0x19ce05f8a4d03b2 0x9b462980231439 0x12f430980bf0ce6) (w 0x9dc4d2467393d6 0x76433989b5137a 0x2fc526861300b2 0x1bd42d5467393d6)) (q (w 0x195625e89bd0caa 0xc44150841d051d 0x26d432a81d10626 0x2684309811b00b2) (w 0x17f44d980bf149a 0xcdc1aa4655931e 0x1242328113092a 0x2684207811b13b6)))) (q (q (q (w 0x19cc4ef85fd0c26 0x2e6416249bd931e 0xc4414289bd0046 0x17f408d81290626) (w 0x19cc4ef8655131e 0x26842d586f90d0e 0x26cc4f584bd0c26 0x1be601289da8cab)) (q (w 0x107432a89bd808e 0x29da32ac98f0c26 0x9b4189830f008e 0x19cc4ef85fd0caa) (w 0x184c08d80bf1366 0x1956291898f1342 0x46c13689bd0625 0x195452585f9083a))) (q (q (w 0x263c30989a10836 0x184c20e89bc8ce7 0x1b5437c49bd931e 0x1bcc3878b8508ce) (w 0x26cc20e85bd0b52 0x195452585f90ce6 0x19ce309898f0836 0xdf423283ab0a8d)) (q (w 0xd8c51746f98bf2 0x26dc37cc6f90686 0x318408d89bd0ce6 0x195452584c9081e) (w 0x263c30989a10836 0x195437c8a4a8ce7 0x318408d841b0992 0x2684309898f081e))))) (q (q (q (q (w 0x9dc4f686688cab 0x19a605f8a4d0312 0x1be661b80231679 0x19a64db85bd0cd1) (w 0x19540e889a50449 0x26d40c482770cd2 0x16433989df0df2 0x10744f580bf149a)) (q (w 0x263c309841b1366 0x19a62de85de8cab 0x19ce39e84990e71 0xca24d2c5fd0621) (w 0x19cc12289a10252 0x26d605f8a4d00ca 0x26dc4dec26d133d 0x277c28685fd0626))) (q (q (w 0x8840be81d909ea 0x19f444986f30446 0x130c3398245136a 0x194023841b1366) (w 0x2fc526811b00b2 0x184c4c786550ad2 0x30aa4d9ca4b1342 0x184c4c789b3004a)) (q (w 0x240a4d9c98f1742 0x27ca481c3e507ae 0x1ba632b86e91232 0x119c307856f1496) (w 0x263c4d0811b08ca 0x293412480490caa 0x1943398903017e 0x26cc4dd800b0022)))) (q (q (q (w 0x22cc52549b58c26 0x26d42fe85f913be 0x19433982491206 0x184c02c800b0022) (w 0x26ec05f8a4d131e 0xd4c4ed46739366 0x19cc4c78655083a 0x19ce30983c50cab)) (q (w 0x183a459c1d91339 0x22cc3cc46738ce6 0x21fc5e585fd0d7a 0x16409488fd002e) (w 0x1fc03980791342 0x107443fc6130caa 0xa2450e48fd8ce6 0x16409488b29207))) (q (q (w 0x1cc4bb87cd1342 0x23f44f486130caa 0x19741228222931f 0x25dc02c84e90d9e) (w 0x624309865500e6 0x2c450e8c410f9a 0x27842fb8c4d097a 0x23f44f389e9131e)) (q (w 0x184c32a807f017e 0xca2367c67310fe 0x91419448fd8cfa 0x4a4449867d131f) (w 0x1cc4bb87cd1342 0x184c33986cf0bf2 0x203430b49b38caa 0x170c17c8167089e)))))))) (q (q (q (q (q (q (q (w 0x1814304826d09aa 0x2464620854b143a 0x62c0c08543113e 0x74c33e867f0312) (w 0x88c0aa81d103ae 0x26cc122899d131e 0x132462689e10786 0x17ec3e6897713ce)) (q (w 0x29436785f90be6 0x16409480bf10fe 0x195403f80731342 0xd34339860d0c26) (w 0x22cc43440bf8caa 0x62e40287470fae 0x2c2a1e1c7050c09 0xfbe2b583ef06c6))) (q (q (w 0x29a2227c50d09e9 0x9bc17b46138792 0x12dc24489048cab 0x1b3e2de883c8ce7) (w 0x169a382c4b3017d 0xe942a447cd897a 0xf5c2c6487f8a82 0x62432c822492ef)) (q (w 0x244e0c489128cb3 0x26761be848108c9 0x12a24d0c0eb0241 0x5d40f949b388f2) (w 0x159c2ae8540936b 0x15bc1b18a10936f 0x1ec414681e7136e 0x2c452885eb053e)))) (q (q (q (w 0x183c2f384d90b72 0x26ee1238588851b 0x1a3a4edc9dd0c15 0x277642d8013001e) (w 0x1ffc009800f0f31 0x4042fe831293bf 0x279e03e812493c3 0x8e411a8577034d)) (q (w 0x5740ad823693d3 0x2d4a4f5c013001e 0x27b611c8237008a 0x27b24efc01513bd) (w 0x544f54a4b983e 0x292e525831093d7 0x293622e842f0845 0x4b4239832d13e5))) (q (q (w 0xf0e1e185de865b 0x1e462dc893d0f21 0x261a534c56d046d 0x29de2cc859d0752) (w 0x5b2554c0f9024d 0x5725a9c07700fa 0x15b411d81e100fa 0x178260fc25714d2)) (q (w 0x2b409045e18d72 0x131427a46b9858e 0x30fe153830c9857 0x31060e181bd046d) (w 0x2322625c14116b1 0x1df2626c23d03c6 0xc42629c47908da 0x119262ac1df13aa))))) (q (q (q (q (w 0x15cc4f24c598bfa 0x30fe14f8c3e98c3 0x318e0e181bd0469 0x31961ea83e51055) (w 0x1fec07e80f90f4d 0x31a60ce808498cf 0x31ae30686c10b71 0x31b63c684450e99)) (q (w 0x31be41f84450eb9 0x1672638c3630a3d 0x11b42554c73945a 0x1fec237877698eb) (w 0x31e64a583b698ef 0x48263dc3710769 0x1dc00b4c7d81ce 0x49a63fc07d00e2))) (q (q (w 0x10740ae4c8180fa 0x320e0f581011902 0x321609382330c1d 0x1ab62288b410d59) (w 0x305a5a0c19b058d 0xd0a60bc5730bf6 0x1ac49a4c878826 0xc1c3074c8980ca)) (q (w 0x269608089a49917 0x49a646c025024d 0x16f44164c8f810a 0x324e2de886a9923) (w 0x131a64ac5bd0e91 0x124a64bc5670ad2 0x1faa64cc4b31472 0xc2411e4c9b897a)))) (q (q (q (w 0x8ac61f4c9d8c1e 0x24a43a8422b8c1a 0x305e0f68c16987f 0x1522316c5730c59) (w 0xce42494c9f83da 0x314c4b64ca1866e 0x328e65084b292db 0x8ea652c3c9096d)) (q (w 0x12ca653c025033e 0x1b411a4ca988ce 0x13d2036c259032a 0x6562fd85f70986) (w 0xfee1fd84010685 0x1322655c5731809 0x32b62a285430be6 0x174419c8adb0bdd))) (q (q (w 0x4a46524caf8bd6 0xd7c00c802a994b 0x6431481668033 0x66046808f03fa) (w 0xae20583370819 0xafa046c33d080d 0xf4c25541fd844e 0x8ec02381f886bf)) (q (w 0x6f40b78c410817 0x13e42c4440d8386 0xce4516850e8c53 0x14342b485989883) (w 0x126c1b888e89963 0x167c2b4851e91d3 0x2fc5574cb38b36 0x28b42584cb5893a)))))) (q (q (q (q (q (w 0x32e62b6860e996f 0xd0a65dc37108a9 0x16ec4d844038806 0x108c0068354997b) (w 0x2b0e2a68ac2997f 0x2f1e24e80bf178d 0xd0a660c51509e9 0x1d41e345138a26)) (q (w 0x5d418e4cc387ea 0xb3c592431b8636 0x22a4392431d826e 0xd9c09748a9897a) (w 0x4be25b8a390966 0xa942d980b10521 0x14742ca8c46998b 0xcf42044c4786ce))) (q (q (w 0x33262588cc78672 0x56a665cbb1141e 0xafa666c0fb01fe 0x15dc4a84ccf854a) (w 0x3346373858692a3 0xca669c047046d 0x1ec1514cd586d2 0x334e669823a8547)) (q (w 0x8ea146c5f30519 0x49a0e0c1c70382 0x3e449a4c9d993a 0x33660938cd781fa) (w 0x49a1f7c33707dd 0x17fc66c8c070612 0x336e2bc80830c1e 0x29da66ec13117b9)))) (q (q (q (w 0x1dc4ae4cdf8a32 0x1fbc1e987e099c3 0x339624184b299c7 0x2cc13685bb055d) (w 0x246408482f90c0e 0x2932059c63311ea 0x136c2b14109815e 0x158e26c8ada855f)) (q (w 0x24fa526c567170d 0x15a4579493f8ae6 0x26762fc899c95b7 0x1b52579c5791985) (w 0xff453746d58bf6 0x1ec600a87b094df 0x3072141c5f70505 0x78c6554b878aee))) (q (q (w 0x6563068194983b 0x26425dbc33b176d 0x17e45a7499182b2 0x2eae0068baa969f) (w 0x301a37ec4d50df9 0x2c1514c078af2 0x4be26c812e8547 0x337a5ffc49717fd)) (q (w 0x17cc5b94cab82de 0x2d7e2698b5e96e7 0x30325eec49717b9 0x13445ef4c0d8ace) (w 0x2e5e2698b9697bf 0x3372502c4d11409 0x15a45594cc3892e 0xd7e24c835e9567))))) (q (q (q (q (w 0x2b025a7c571169d 0x126c3864ac18932 0x2dce2b78b728e1b 0xcb2251c1370945) (w 0x117c1c6432d84a6 0x1ffc4ef4cdd809a 0x24f42e985b893bf 0x337e0cd8b3c8ba7)) (q (w 0x2cb2673c4bd09c9 0xe045c84b2d8016 0x9c2778c1899d3 0x1cb41ea877a99d7) (w 0x334c10681f899db 0xcdc4c34cef846e 0x33ce1d0838a99e3 0x2baa150c2a10581))) (q (q (w 0x33d626b833f09b6 0xa46148800d12c5 0x33de26c84db0b31 0x15b40ce819312c9) (w 0x147e678851e99f3 0x1482678c04b13d9 0x48253ac4f514ea 0x3a40914cfb9712)) (q (w 0x17d43074cfd80ee 0x10bc20484b099ff 0x7ca680c339067a 0x340e2a0853f009e) (w 0x17a224fc49f0a11 0x1be409345098a1a 0xb140cd815a9a0b 0x1cf41eb88209a0f)))) (q (q (q (w 0x342e03888c49a13 0x34362f482a50581 0x15962a0887f0ac9 0x21fe43284f910e5) (w 0x1aca687c0151859 0x217c0078013002a 0x341c5c489409a23 0x344e1b885329713)) (q (w 0x29a268ac56d13c9 0xdac01a4d1783c6 0x27962b389e486d7 0x1e4268cc5f70619) (w 0x16f442d4d1b850e 0x16f44ee4d1d90be 0x3c00980150d66 0x540b04d1f9a3a))) (q (q (w 0x348626b800f0026 0x1742691c01502b5 0xf5c4164d258862 0x16f44374d278e92) (w 0x1e34239883e9a53 0x1e2c239883c9a57 0x34be2b9860e9a5b 0x1fc4698c5bd0fe5)) (q (w 0x34d657f838c9a67 0x177a69bc43509d5 0x15cc5254d3989f2 0x2fea525c5fb03da) (w 0x2ef42a34d3b8ada 0xa1c68c4bbd8a8a 0x34f63e986929a33 0x25da69fc5fb156d))))))) (q (q (q (q (q (q (w 0x8c1624d4189ee 0x35161b385ee9a87 0x351e2b282130a81 0xafa28fc51f14ed) (w 0x9dc15b4d49833a 0xb841728d209a97 0x1c9c35183ba9a9b 0x312662482209a9f)) (q (w 0x13e42a68247140d 0x15ac2bc87690ea6 0x11fc2408534940f 0x354605f87630a6b) (w 0x138a6a9c25311dd 0xca46aac67d1102 0x13dc66d8753048a 0x1d8c2d084bd1762))) (q (q (w 0xd3c291834d0eca 0x12dc09481450e56 0x17aa66dc0bf1aa2 0xa0c2fb86ef05d2) (w 0x308430387570b76 0x19f433f889f1232 0x49a6abc2450652 0x20c4fc83a319ba)) (q (w 0x14643b58d570ea6 0x1da42b58cdb14da 0x1d8c29184c71aa6 0x1d34094834d08ce) (w 0x12dc0a2872b027e 0x336e6a8875d017e 0x150a66ec76300dd 0x19fc0e889190cf2)))) (q (q (q (w 0x164122898f1336 0x33744fc83c70ea6 0x1d9c2b88a9b0992 0x514650872b19b6) (w 0x119c25b8129027e 0x19e66a8834d017e 0x122c3a682451695 0x104c20f83430ed6)) (q (w 0x1cc03c872b0ea2 0x27e41e38753068a 0x1db41a7875d0ec6 0x336e05f8d510cf2) (w 0x15c466d834519b9 0x1da46a9872a99bb 0x12dc3848129028a 0x1d346508a0719b6))) (q (q (w 0x1d9c1a687650ec6 0x19e405f876d19ba 0x19e62338d510eba 0x19e4503c13f096d) (w 0x94c5224679817e 0x1db427c8cdb825a 0x12243958a110e9a 0x24141fa8769086a)) (q (w 0x19e41e483ed07e6 0x2fc3b1834d0eca 0x120423f8a028cf3 0xca44768b8499bb) (w 0x1d4c5d882450eda 0x19403b81290e56 0xd8c3a881270242 0x11fc1a184670696))))) (q (q (q (q (w 0x117405f87630902 0x28d420d876b083a 0x543a846798cf2 0x1d8c00787630026) (w 0x36430e82fc9aa3 0x3c35e42fd88ca 0x187642980150026 0x355e00a800f02b9)) (q (w 0x54009800f0f3d 0x6243f04d59904a 0x2d5c2854d5b904e 0x20841b8883096af) (w 0x1e3e2b4878e9abb 0x7643f64d5f8a1a 0x3c3d34d618fba 0x5a6b1c013002a))) (q (q (w 0x210c6b14d658026 0x54007868c9ac7 0x27726b3c84f0026 0x196c1db49dd802a) (w 0x25cc305465b8442 0x1fcc0c4886692e7 0x35ae2b484f49ad3 0x7726b6c2470651)) (q (w 0x35be17b82f90072 0x1bfa6b8c29b02cd 0xa5c13d85c90cc6 0x17ac09785ee84f7) (w 0x13642f3412f8286 0x624430466389ba 0x35ce11188bd0fda 0x1fc254eca9d0649)))) (q (q (q (w 0x2c926bac7ed1536 0x25a46834d7785a2 0x2fea670cce11af3 0x50c25b4bfb80e2) (w 0x282e0ba8a0a9af7 0x11526bec3d71611 0x11d433247738ee6 0x360616e8b7c9aff)) (q (w 0x2b226c1c4a10c0d 0x1f4c37f4ac987b2 0x2efe5df8aec9b0b 0x361e23b84750d25) (w 0x361614d8d850b91 0x2a226c4c3870a91 0x11dc6bf4a898882 0x362e0bf85069aff))) (q (q (w 0x4820c8c01b0321 0x363e0758d8d827e 0x25726c8c0710245 0x274c297495d80ce) (w 0x365603d82389b27 0x365e040819b0475 0x225c3878b8d14a9 0xc9c544861b1b0e)) (q (w 0x2e3644b86b517ce 0x2e326ccc0e91461 0x2ac25c6c8970cfa 0x1bcc2d24ab18702) (w 0x367611f89529b37 0x1562660c1971981 0x265c19445598c76 0x83453b49978c12)))))) (q (q (q (q (q (w 0x364c3924d9f9962 0x1b343054da18a9a 0x368e11f83248d9b 0x36962ad83790a89) (w 0xdf62ad837d0a89 0xfea6d3c3f5096d 0x36a625b84b30912 0x28b26d5c3f31af5)) (q (w 0xf9463a4dad962e 0x36be1fd84b698eb 0x2da26d8c0231831 0x16ec2d44db388de) (w 0x31ce28b8c729b6b 0x142a6dbc46f15d9 0x1304272450b879e 0x129e22084a69b73))) (q (q (w 0x276a6ddc46d0c0d 0x101425b4dbd83b2 0x12fc2df85a69b7f 0x15222dfc6c302ce) (w 0x74c10f446188c2 0x370e2b3859a9b83 0x12d60a284050969 0x15244e3804b1721)) (q (w 0x371612e859a9723 0x371e10382130a89 0x166c2ce855f175d 0xff61fe84028abf) (w 0x76417b44038abe 0x59414b86e3175f 0x181c1cc84290dfa 0xd6444f89190c12)))) (q (q (q (w 0x2f745e3867d0cfe 0x14026e4c46d0652 0x140617d82f70156 0xb0a0e5c1cb15a5) (w 0x91c4a942c382fa 0x372e0c982c495a7 0x31226e6c14d0965 0x16f43c54c4983b2)) (q (w 0x3746236883e9b9f 0x2e024e4c2451391 0x29741894b8183d6 0x2ce44384a5d861e) (w 0x19941cc86089673 0xcaa6e9c2cb17ea 0x375e1668dd5849e 0xa326ecc0430231))) (q (q (w 0x32c2146c5b30b6e 0x8f26edc215041e 0xf4c3a34ddd8102 0x207a632cc650e72) (w 0x12b42368ddf87aa 0xb3c3954de18952 0x11b44d84de38e66 0x379612a82389363)) (q (w 0xe6e4d4839b0ea9 0x96612c81930475 0x1ec26abc0131aad 0x27726f3c25f04c2) (w 0x17c4cd49dd90b6 0xb443994de9848a 0xc9c1228deb8e96 0x91c55f4ded8652))))) (q (q (q (q (w 0x37be0ad82be957f 0x1aee55f86bb06bd 0x101a55fc46d0e75 0x2bd41774407874e) (w 0xd7c47288b49be3 0x37d63328bf49be7 0x37de406870d102d 0x1ccc5ffc3d517fd)) (q (w 0x207c06f877a9bf3 0x37f60cc82c49bf7 0x37fe26a84d10bb9 0xcac0be82c90589) (w 0x30c0684e018446 0x3c00a8d649c07 0xa9615287b09acb 0x1cca6f7c15f1bdd))) (q (q (w 0x26bc4364e05848a 0x381e28c85ee935f 0x382616f82810581 0x1bf2705c0bb01a1) (w 0x91c6bb4e0d86b6 0x384613b8aa49c1f 0x384e09881390e59 0x33a253c3cf094d)) (q (w 0x15344154e15886e 0xb444174e179052 0xb446884e198fc2 0x5434c495992b2) (w 0x2a1270dc013001e 0x4c44a94e1d81d2 0x1e8440688a49c3f 0x20644524e219066)))) (q (q (q (w 0x7a452c7b710aa 0x85453b401f837e 0x11b441c41bf8b32 0x38962e685089c47) (w 0x389e07080e30c2d 0x355a364c54d0d91 0x34e44364e29840e 0x21b2715c86110d2)) (q (w 0x20fa716c80903b2 0x2024436878d1842 0x20140ec88689c5f 0x73e0be81ce9c63) (w 0x1e8a719c1370ed1 0x38d600a8013001e 0x38de3ad8445105d 0x38d271cc3d31139))) (q (q (w 0x11144044e35906a 0x38f6222872a9c77 0x12ac71b83d50e96 0x1d046b24e3f8952) (w 0x38ee71d87569acb 0x1e22720c4790ef5 0x11b471f4e4388f2 0x38dc1e9888a9c8b)) (q (w 0x226c24e84a90956 0x207c02f873a9137 0x391c12482229c8f 0x1822124c83b0e76) (w 0x31bc6f04e499c2e 0x378671f8e45157e 0x1d2271fc3a70919 0x21ba722c82d07aa)))))))))) (q (q (q (q (q (q (w 0x22543c24e4b94a6 0x68449a4e4d9b9e 0x9c61b4e4f967a 0x21c2728c71d167a) (w 0x325444a4e4b9c96 0x22863a588a10e8e 0x31e635a83d518f1 0x348e009800f1a45)) (q (w 0x1fe2729c4f91159 0x18046684c7798ee 0x13e45628ac1112e 0x144453b4cd187a6) (w 0x395e0ec89729cab 0x32be4b38caf0589 0xb12375c4f90dd5 0x1f32148c2c10522))) (q (q (w 0x1f3643788691a52 0x195a649c54d1925 0x5742a44e5987ca 0x386e3c18e1a9cb7) (w 0x37ba72ec00b0209 0x11e46764e5f8706 0x1cb41f287889cc3 0x39964f9883a9cc7)) (q (w 0x37ba48fc0e9123d 0x4940748d439a86 0x316a733c7710242 0x6841624c5b80ca) (w 0x16f45624e699bde 0x39b664481249cd7 0x212737c0af1269 0x2bc6474e718092)))) (q (q (q (w 0x393e5d58e4f069a 0x20ba739cc7d1cd9 0xdaa73ac74b00be 0x15a454341cd839a) (w 0x2a1e3318af686d7 0x1bba57bc33b1881 0x15dc46a46ef8bee 0x2fee2b68bfa91ab)) (q (w 0x3692620c49b18f5 0x125c6d94c7b8ae2 0x36ce2bc8ddc9b4b 0x34326ccc13d1b31) (w 0x12645444d0d85c2 0x31d624b8c749513 0x2f024b2ccf712c9 0x17dc68d4bc18676))) (q (q (w 0xa8615382a09a37 0x76a24fc4d1093d 0x134c37141db82aa 0x156626985588dc7) (w 0x36a2639c33918e5 0x33dc4b04ddd828e 0x288e0ab8a2292c3 0x100a2afc1770abd)) (q (w 0x126c6a7440382ee 0x660aa80189a9f 0x32ea24cc499094d 0x97c20144a78936) (w 0x125e24b89b08807 0xeda4d8c49b08a5 0xce40464cbb87aa 0x209c6488894811b))))) (q (q (q (q (w 0x1f3443148959056 0xf9445047cd90e2 0x39de03c815e9143 0x39e608d802719b1) (w 0x7da73dc20d1aad 0x33ec6a14e7d840e 0x350e0908125008a 0x39a273fc54d108d)) (q (w 0x36459f4e8199f6 0x3a0e6cc87a6967f 0x2ef42a085710715 0x1fe423987769d0b) (w 0x212c4b68b449d0f 0x8542b24e89909a 0x3a36142815e9d17 0x3a3e0ce857714e9))) (q (q (w 0x3a464568a5310fd 0x373a28fc51f12c9 0x1b3c304860508e6 0x335406b4e938c0a) (w 0x3a4472540d7896e 0x392e2b98a9899ab 0x108a1f1c3e30cc9 0xf741f14e919a02)) (q (w 0xf8e636877e87bb 0x31b611c81d105f5 0x15cc6568229078d 0x3a5e5af86049d2b) (w 0x23624b1c02712c5 0x2bec08248d98ae6 0x28a41fd4e998242 0x3a7620f89349d37)))) (q (q (q (w 0x24d274fc65d1179 0x207a750c0e906a6 0x11cc5c24ea388e6 0xefe1df84b09d4b) (w 0xa72205c40b046d 0x77c6ab4ea7816a 0x2234450889c9d53 0x39ac40348a18e46)) (q (w 0x334a755c8051002 0x13e43344ead8326 0x221444587030ed6 0x221666a8897088a) (w 0x1da2757c15d0ac9 0x39ac3b54eb195a6 0x3ace16e87690eca 0x4e463f4eb599aa))) (q (q (w 0x3ae609b87569d6f 0x174c588823114e1 0xa1c3608c6b1a36 0x33fc3fc42318bee) (w 0xe0c2bd46c18af2 0x171c5024b11870e 0x90444e839708ea 0x254c5578899115a)) (q (w 0x2064431876905ba 0x1d6a44cc0690f6e 0x1da2635c5791b02 0x286c35c4d819b02) (w 0x3acc44246b999f6 0xa1450e4a1b893a 0x1d9c2a686049d67 0x1c3c2ec84451116)))))) (q (w 0x127444b88851436 0x2bee57d89349d77 0x29cc14382311439 0x17646c18eb09d7b) (w 0x225c44284450e1e 0x221624e8eb500d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725388294),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,24846642993039092099235815724867576661325478240270),(15,126455515504777),(21,1080987069898670224),(27,827043686533885362014318616652),(46,12322848423588720156679),(52,11677712430),(54,788223404620783751),(55,125359158288584),(70,1008923428546789520),(89,8458230325794783707760594209972250),(95,1835103),(107,557128634464950065476003823750),(132,16242155675),(142,84672664182926),(151,136904298659993),(168,80273610948643),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(189,194621209362531),(194,13208413748962376736809),(197,594281947880402488685769261070),(199,10846928735012546469894),(200,10847144907794660253719),(202,1130531065322496166),(209,819750800968704134),(210,1094498417932353582),(211,1035927981128999046),(212,1035927981531652230),(217,1504286944245973071),(220,127243279689435022388150280),(223,8892402628897749311664),(224,1071984816164249742),(228,900821639964467334),(229,8781690634856899731625),(230,128103306305670),(231,8560118009301033877543),(237,247605539200129040543652315146),(238,10994736874783114616842),(249,837765199746654346),(250,1053944579064430763),(251,1053937981860438154),(252,1053944578930204810),(254,6789226075725338370219),(256,25942769225122153660684405521057138665577108447258),(277,8818385942080457679023),(278,100067437764751),(280,9150679566673579008175),(292,747788327321254800621033611302),(300,8781474434036165386382),(307,131953275027600),(308,1013422079767593006),(316,11289668611578937106450),(317,36272091640008663909163026),(321,1121529913046163637),(325,1094477525801844870),(326,1121529913650102451),(327,1089971177462849682),(328,599232499111769452597506064552),(332,819741454247182390),(334,15385107005820423782420),(336,12685074613),(337,936862534161784971),(338,1103507265045233832),(342,1121523863249158325),(343,130307833176236),(353,101167352135719),(374,136351858475160),(375,1441182670238515217),(382,5071147160726344804295277063585834),(397,12685099164),(398,436900844592824345),(406,4169446095850024706065),(410,13892845713),(419,1040456872476926156),(431,12987016787981905813536),(437,1085494518957400233),(441,75566276427611317466275994),(442,1012658830855501803807421095942),(445,8892402627796627038377),(446,75566756128543770051977386),(457,1630361895557636173),(461,136351656902713),(478,1026944423991804107),(479,131406740816079),(481,544999333834850360),(494,122407908650548009959440401),(497,9150593952648576835612),(501,1026937277300465809),(503,132506856317129),(504,3514641),(509,1026944424327389329),(510,1085492868750647441),(513,9187564047073665196177),(515,8265136755452319170704),(517,71939720181063231424790694),(518,8781704123665549222057),(533,9224430485583491883162),(548,297135835857880420980431011864),(551,9187564047074940698790),(560,75566645434563581109944475),(578,8781587041621250498699),(579,15772475611),(583,123160135155868),(584,13892845707),(587,7785422939),(588,12987052816778924777545),(591,297137347494716228791800496162),(593,544988887534764057),(595,12765628834750780792858),(602,132506252443793),(604,53332421574681),(607,194620672491619),(608,194621209395299),(609,16242262243),(611,15705358563),(612,16242229475),(613,16644907175),(629,75264561576132711257112776),(632,16242204839),(633,16779108519),(639,9224430507025982152843),(640,6368958896100904042723409526079528),(643,13282160193960348811304),(644,1121530463808970936),(645,891353100192605840606174502952),(647,1085496168560591049),(649,9187528014429429596364),(654,1080992019110232232),(655,614091106047884545611942690984),(656,1117024664621220008),(666,1026944424931451087),(684,277331515939561726010775109666),(687,75264524673627467636146349),(688,131957302050988),(689,1080992019110232231),(690,75566719235055623102365866),(711,1121530463809036497),(727,71939720181062681064857742),(735,549957784193497929607120731413282958934050),(740,13724918087124272185396),(744,134706416484532),(745,9224489063168194543794),(752,299616551934922590019721297952),(773,3539038),(776,14351864145614343323654),(777,1085498363892015185),(778,16778911919),(779,14942159955973048975366),(780,14315123789751604543522),(781,15089887040847405711394),(782,1053941280395296874),(783,127008895566028),(784,1026944424931451080),(785,2842939),(786,3547451),(787,486440442977280074),(788,13577348635934797389872),(789,3481873),(790,1058448728514674830),(791,3186971),(792,3318043),(793,3416349),(794,3514653),(795,3547421),(796,14499591230488700059682),(797,14647165183078376472610),(798,14794739135668052885538),(799,1052280467530134745602920226833),(800,3187043),(801,15973703867),(802,3285287),(804,63779392733278),(805,10738679823),(806,3318091),(809,1445681871819456550),(810,1414162722278776874),(811,1657386792460615728),(812,3800452647788864684046),(813,232756908816962640674497576974),(814,3547439),(815,282280554095039643588122443794),(817,2040037),(818,14942313105852063088706),(819,3383607),(820,1693419988063158328),(821,3449143),(822,3547447),(823,9224444022770115649611),(824,16711614569),(825,8412728729037641613469),(828,121506236194840),(829,80273610948675),(835,3547457),(836,80273610948709),(837,9150283194377475915866),(838,1035908187906162790),(839,1089951383434608754),(840,1080944184179867760),(841,15052993570294320398402),(842,132506252443855),(843,14020070494803673833564),(844,702641815480746012),(846,136905506611381),(848,3481935),(849,3514703),(851,15100756121),(852,2842945),(853,16779190479),(854,3468402267056195059726),(855,2842718),(857,1116972981198831736),(860,8486326528306452783238),(861,34156139337732942140399648),(862,1053922586415644778),(864,8966049967212033949754),(867,15772278971),(868,4280153590689361002576),(869,3449191),(870,51681006272538),(871,1089990964712218714),(874,1058466873409495179),(875,3383659),(876,3416427),(877,16710967353),(880,1085498366039531625),(881,277331515939597768003812868140),(882,136355885326525),(884,508965587939622960),(885,4464621029226762076208),(886,129204361674891),(887,1099011914909311159),(889,3383667),(890,3416435),(891,3449203),(892,73148498426729119146459279),(894,297140974714950986839901093940),(896,1085491219147604103),(898,14765260895),(899,299616551934922587820161171488),(900,5030634340744270197681624243069128),(901,13577312603838975057999),(902,58830046847055),(904,62129588387932),(905,8892402628897749467339),(907,508965587939622929),(910,126456119541907),(911,109962371203209),(912,5030634340744270197681624243077320),(913,3440734),(914,3473502),(915,3506270),(916,1414180314733232157),(919,7785513054),(920,8966153550553756844166),(936,684627416971264024),(952,133603012305043),(953,28413151371721600143802394),(967,72846340961487379959759016),(968,9224489063168194584754),(970,819735405792378934),(972,837749804301860922),(973,126457663258767),(975,927821796849270862),(977,981864992377716826),(979,1008886590141939808),(981,100617260490887),(982,125903880405126),(984,1026919683100868776),(986,1441283833832013856),(988,3357573164582834536477),(990,8892402621749313249456),(992,175929980878873),(998,916150591401302634678472015922),(999,75264524655621865488376012),(1001,15089945614031377539106),(1082,95667176218673),(1083,1504264404458922058),(1084,196819561537603),(1085,196819561537571),(1086,1071970524325290126),(1087,9150675058121249792105),(1088,3383655),(1089,9150621011627119288416),(1090,5030636817228663852053532538314846),(1091,69518842983037269615321177),(1092,614091105974102072920221810888),(1093,9150666047626010296409),(1094,3449209),(1095,596759038729620380977033838624),(1096,1441214006923886609),(1097,3383599),(1098,931004058410165748341909684302),(1099,3383390),(1100,39881505258605393388385933578340073504),(1101,614090802635468652944766500896),(1102,436900846807679008),(1103,3383611),(1104,41210976806737213169042240551493763104),(1105,9224362949183213355147),(1106,594245071879327059109264850984),(1107,3481959),(1108,517972787932676134),(1109,36574175489440034243420240),(1110,544992735825428536),(1111,12282380345),(1112,1445717609974202416),(1113,3947868969992529780750),(1114,1441214006924009504),(1115,8855419025868775497821),(1116,85218460139611),(1117,12282380327),(1118,11142315338119512449038),(1119,111225640025567413313937456),(1120,1020099166546597750554042433568),(1121,119860659798106),(1122,15100682382),(1123,1396182408629731366),(1124,71939720181062681064751242),(1125,940939013525322888380315820058),(1126,1094504467595583658),(1127,8892366596800853450886),(1128,70125741106289679358845018),(1129,2629947),(1130,1044962122311065775),(1131,136905372786872),(1132,15772377263),(1133,3121505),(1134,132506252337312),(1135,819733752497750062),(1136,6715272446999947296814),(1137,3514721),(1138,2892097),(1139,11843246596168608251936),(1140,481935193277063182),(1141,132506252288160),(1142,3121473),(1143,4169446095849487859741),(1144,3383643),(1145,2892123),(1146,3416379),(1147,3121499),(1148,3579091739247529820192),(1149,837755852756664378),(1150,27649245216),(1151,3481903),(1152,2066251534878657216526),(1153,8966153548354129387654),(1154,1026944424327389391),(1155,7822338331537795268742),(1156,15369437304),(1157,544999332492279840),(1158,4243016880121228558358),(1159,9150269637942418079766),(1160,13892796555),(1161,3800452647788931833870),(1162,127005875388591),(1163,16779108527),(1164,3416445),(1165,1121529910227468455),(1166,1117015865104793657),(1167,113810192179339),(1168,113812004143243),(1169,1071970522580246698),(1170,14315123807345938333762),(1171,96218006110347),(1172,12550668435),(1173,1126033512875180210),(1174,137455262802098),(1175,9224214307851964899467),(1176,229255959961650),(1177,3579091739248066691104),(1178,100615112966278),(1179,102814740168794),(1180,11745312907),(1181,12550791307),(1182,1126033512673747122),(1183,1062978718233223343),(1184,13892968602),(1185,203421664575603),(1186,216198623187435534),(1187,14698152083),(1188,932347939015483531),(1189,3383631),(1190,2892111),(1191,3416411),(1192,1040432130981970062),(1193,6308626464),(1194,1612355194636263462),(1195,299615645461936815731579936785),(1196,9150404814659709632569),(1197,8634085096041432768608),(1198,8781492448984833335435),(1199,21476286496),(1200,72846562326922065138286726),(1201,126455515512999),(1202,74962293218737005958398120),(1203,16711983288),(1204,102816686727315),(1205,3481969),(1206,123159933321309),(1207,9224444022772263788717),(1208,131957301846188),(1209,423364756406353958),(1210,2066247026330824744974),(1211,13577312602188029493265),(1212,3039553),(1213,10537353369),(1214,833263249520951440),(1215,25568935968),(1216,63777848885280),(1217,31131906138136776894717966),(1218,21542895708),(1219,130307833036972),(1220,1126002723596443802),(1221,265739869027041306),(1222,265743167696142362),(1223,175925014822929),(1224,29922832695026112912244742),(1225,837748151007264784),(1226,842258352066740240),(1227,114859759865095311749513248),(1228,11142315338119445266446),(1229,216198623455870990),(1230,1058469622188712090),(1231,203417772253234),(1232,12550668445),(1233,1558298803491651610),(1234,120409141239978),(1235,123160135041180),(1236,136349642858551),(1237,265738769112760346),(1238,265743167159271450),(1239,9150639005139001606187),(1240,1558296054712623130),(1241,12986944728738331623453),(1242,837769048171569290),(1243,9224457533572756381866),(1244,1085492868750647503),(1245,1657386792527921199),(1246,203421664616563),(1247,1612345298024587311),(1248,11437499272096421175334),(1249,13892845703),(1250,9224444022773874122891),(1251,9224444022773874024587),(1252,11806461172968749006865),(1253,13872496541113814548536),(1254,15100747918),(1255,4243016880121228558362),(1256,1666395090622832695),(1257,3481963),(1258,1071960626908471438),(1259,1071952929991499918),(1260,1414193508872806426),(1261,51681006338090),(1262,1089970077414260850),(1263,837768498281513018),(1264,120409074057386),(1265,208914994782253),(1266,16175161531),(1267,11745362055),(1268,55012618834602977764950150),(1269,71939498793112749145948328),(1270,8781442908838840983698),(1271,131953073455153),(1272,131951059410991),(1273,208914793455708),(1274,75564763618943691797004442),(1275,833265998635532440),(1276,114363102478511),(1277,231454915969074),(1278,1080963428250878096),(1279,614091106047893552814687387848),(1280,981886983818403978),(1281,125358554357964),(1282,2454431560583041301546289728946210),(1283,15101198493),(1284,12282282035),(1285,136351858401432),(1286,125359158296776),(1287,1121529363693338836),(1288,9187577558973267345608),(1289,75264487780118976433094795),(1290,1080987619922919581),(1291,1914089222441615402),(1292,8781713157805590528187),(1293,5030636817228663752957296695296088),(1294,1035928531555958918),(1295,125908712800351),(1296,53332421574688),(1297,2028404386284037923462673126735878),(1298,1053937981860438171),(1299,1117012568180719711),(1300,15101239456),(1301,8043708237934213775455),(1302,1085492869623087313),(1303,136905439903956),(1304,87971266175115),(1305,981897980679020598),(1306,981897978665754648),(1307,133603213631654),(1308,15101173920),(1309,8966176068551893532811),(1310,1094477526070542490),(1311,1076455978117480497),(1312,819750799894061102),(1313,208914457780253),(1314,508963937866612768),(1315,123705394077838),(1316,123705394077835),(1317,1058449279075877039),(1318,1085496717980950733),(1319,123707608735891),(1320,16712106153),(1321,544998783139381304),(1322,436900847076180000),(1323,51683221266458),(1324,8929260079450714202286),(1325,6510305354),(1326,9224214308953087246490),(1327,1126020315983863986),(1328,1630365194696540234),(1329,11275534473),(1330,12416385161),(1331,9187564047074940551344),(1332,1085464278964977830),(1333,7626978365444732941555844298047513),(1334,72846562335930364978766032),(1335,1085495067303846033),(1336,1126034609567867050),(1337,16309403835),(1338,74962256325246109491724454),(1339,8892402628897749205164),(1340,932341341543014542),(1341,1071971074416271499),(1342,10268844174),(1343,13577312604388663763017),(1344,120407261945998),(1345,1067478470241165512),(1346,84672664182923),(1347,1130540411238703316),(1348,12987052816778052313120),(1349,106389936675054052161355801),(1350,3407966),(1351,436900846807285789),(1352,75566497644411818020651146),(1353,3121246),(1354,63778922938460),(1355,27649802348),(1356,16309403883),(1357,16309379279),(1358,59379802374192),(1359,1261601),(1360,8966176068551625236614),(1361,75264524655623515829674192),(1362,51681006338074),(1363,423370803921633306),(1364,12550561934),(1365,29058596896),(1366,10335928353),(1367,436900847076179993),(1368,8781708645408662216839),(1369,75264524642039040674856992),(1370,1126028562253856915),(1371,16779141351),(1372,133605965267144),(1373,12349530247),(1374,136904768413865),(1375,981863890114289680),(1376,508960090381549647),(1377,508965588745044048),(1378,4464634545523806421080),(1379,15906644173),(1380,1657386792259428429),(1381,1612355194636263522),(1382,100617193595046),(1383,1121527164602957993),(1384,16309379303),(1385,62128715587616),(1386,136905574195431),(1387,15200554017583746646048),(1388,62870046267194771252543623),(1389,1121528814205984976),(1390,25503375452),(1391,175925618778137),(1392,175929980854297),(1393,16309428459),(1394,36574175444404037701009440),(1395,16779190507),(1396,3514715),(1397,619041959436878880848242917580),(1398,436900847076114464),(1399,133603213639863),(1400,196828218581090),(1401,1013423729169260689),(1402,2629726),(1403,1085496168560730313),(1404,10738688139),(1405,100616052555910),(1406,11806425144171730042905),(1407,15101173963),(1408,1657386792259280913),(1409,29058531360),(1410,16779190503),(1411,11806992663152230514720),(1412,508965588073840688),(1413,8892402628897749467340),(1414,8486331036854822174854),(1415,1657386792527724561),(1416,72544367756493308091023499),(1417,3984920108318981578781),(1418,12281389107),(1419,1121529914053157077),(1420,1914091971287842864),(1421,9224453029423641903278),(1422,59379802308640),(1423,136905573933257),(1424,1860048775021191242),(1425,1053937981860438159),(1426,51680804995104),(1427,3984933620767533563933),(1428,8117414157133615824923),(1429,113810192154769),(1430,981886983818403975),(1431,145657470096019569166547312004427082432546),(1432,1630397080600928354),(1433,1071971074416656399),(1434,4169446097501708574799),(1435,6308692000),(1436,74962182403131582148640877),(1437,14020610994385298620465),(1438,1089973376687325330),(1439,1860071864564154459),(1440,100617260753031),(1441,1878052727834763290),(1442,66528171769948),(1443,63777848819744),(1444,4464630029825859649565),(1445,4464630029825859624977),(1446,75566719235055623102767306),(1447,8855495625552529318092),(1448,6530692400876118867997),(1449,99517547561103),(1450,203426093752418),(1451,2434166482744992868098160277864488),(1452,10738606215),(1453,125359024079048),(1454,1117027411990864050),(1455,279807395206457740615961870370),(1456,15369625702),(1457,544999332492083225),(1458,16711614581),(1459,1711543796972093472),(1460,12765570287955624812573),(1461,1558297154224087069),(1462,87971467518094),(1463,4169432579003828797472),(1464,2434178864865468816020628893401122),(1465,73450951463264434129682638),(1466,619041959399944847107890200714),(1467,1612351895698735207),(1468,126457663258784),(1469,619043166554678859631886024850),(1470,175928370462745),(1471,75566792792319196128297106),(1472,9224218816400803995787),(1473,226503153811488),(1474,208915330392156),(1475,1040428282691272873),(1476,932346290217803914),(1477,175929981542441),(1478,20106601917395998037720019041360560160),(1479,7708107967586952862389626926022690),(1480,5071191731404422082588666576322699),(1481,15101141152),(1482,8781708639361280622731),(1483,299616854756740847033538379810),(1484,21476352032),(1485,136904768422005),(1486,136904767873081),(1487,2150183021712667094620374800023562),(1488,16175161563),(1489,1121529363424772297),(1490,14832853025),(1491,10537353361),(1492,175934275977248),(1493,1089998115900416135),(1494,136905574121529),(1495,1414189110826254383),(1496,1121529363693338845),(1497,9187568552323835527389),(1498,175934277034016),(1499,136905439977673),(1500,9224466514930870706330),(1501,136904701304985),(1502,9224462037722743783594),(1503,114852122264451277031612448),(1504,136905439715529),(1505,270363),(1506,522480785875066974),(1507,436899197539975200),(1508,134705476894920),(1509,15772377295),(1510,102816619479187),(1511,196828218581030),(1512,544998782736465952),(1513,134706416484541),(1514,1310747),(1515,136904701305001),(1516,75566829690313690879967366),(1517,797232803033186448),(1518,436899197003104288),(1519,299615645683329272013247643682),(1520,1657386790648651824),(1521,9224430485583491711115),(1522,8781587041621250531467),(1523,175929981050912),(1524,1711543786435682336),(1525,14315123789751940145186),(1526,1026944424931295389),(1527,1026944424058880157),(1528,133606837903547),(1529,175925417476121),(1530,14905419600110645796898),(1531,1126002723327918234),(1532,8781442908838572466311),(1533,132502896590993),(1534,1058449279075868826),(1535,436899196935987217),(1536,72846562349428515919970446),(1537,72846562331414117410455694),(1538,8892402596458196713614),(1539,69520872399639044158505094),(1540,1126020867820175507),(1541,8781695141208057569449),(1542,1085496716772638891),(1543,123705595478158),(1544,123707608768654),(1545,29319919527921814285664288),(1546,842273196279382070),(1547,71032730812578761746538634),(1548,1049465169229701254),(1549,1310855),(1550,1085496714558021774),(1551,1085463729074913426),(1552,11585037213481465929757),(1553,226506979500124),(1554,15973703835),(1555,31131869208611585649680398),(1556,127005942538415),(1557,8966189605742343676070),(1558,8781438389294415822982),(1559,103915862720668),(1560,103915862761628),(1561,2066283060625804623894),(1562,136901480038553),(1563,73148498426729119146459270),(1564,981868288160776225),(1565,120408805294214),(1566,8486326528306117238918),(1567,6899802943079897415704),(1568,1504261105521393743),(1569,508965587134054432),(1570,508965587133923345),(1571,70428415436174596618125454),(1572,3947868970543292301326),(1573,10268844167),(1574,71937949244090909535092874),(1575,175925081907217),(1576,1441214006923829265),(1577,119857237205085),(1578,75566645218362758362513550),(1579,131957301944492),(1580,990912328102273178),(1581,120407261847691),(1582,8486339975326613233703),(1583,1360149213027319846),(1584,15772115119),(1585,833262149740863630),(1586,1080977169931051089),(1587,1008891537675518010),(1588,571990564581816351695794421894),(1589,96722883901051072936681550),(1590,94909458282657227175583770),(1591,9150566928848098377817),(1592,136355080093864),(1593,75264524673636264870224048),(1594,12987016787981838319633),(1595,8265123232005697019962),(1596,106691282672723124969152526),(1597,9224457533571481575594),(1598,10738704531),(1599,96217066496016),(1600,11745312903),(1601,120409074032811),(1602,137450698924186),(1603,125358017413267),(1604,100615113023631),(1605,130854434529435),(1606,1261703),(1607,7600842269375557877894),(1608,1089984367642452046),(1609,8929278040516533821549),(1610,1089950282781990928),(1611,16175194339),(1612,1013429777154179228),(1613,8486321992267675230262),(1614,1071959527396786318),(1615,75566645434563579969233071),(1616,121510666248348),(1617,1013429776415981724),(1618,15100157985),(1619,1071983716719779975),(1620,15100805213),(1621,9187564047075141615785),(1622,8781713157805858963626),(1623,75264561576132708304085172),(1624,1121528814205984944),(1625,74962293209714411527602344),(1626,53332488683545),(1627,1085492869623152852),(1628,16779190447),(1629,100948885029553636389298190),(1630,16442441820),(1631,8929260079450714390728),(1632,9187550532427431927977),(1633,436899197003104285),(1634,16443195571),(1635,1080981022584717456),(1636,8855450586257318068368),(1637,616567288431688177818395066512),(1638,120407731691654),(1639,1103483076057931942),(1640,36574175471427285135589455),(1641,1071953480082833547),(1642,614091408353108351236677763128),(1643,102816619389062),(1644,102816619282566),(1645,508963937866457105),(1646,1026944424931451089),(1647,8929061901823173083271),(1648,8781492453383416971439),(1649,8855364996965891448886),(1650,123709756276893),(1651,13208386729564038815782),(1652,619041959399953863654402900110),(1653,15637856423),(1654,7600761199081552486428),(1655,71939831077705953421156518),(1656,8781442908837834277003),(1657,981899631557959818),(1658,9224444022774075965646),(1659,132507124932784),(1660,614091105974070521880817033383),(1661,101167351988371),(1662,96218006134923),(1663,16309403867),(1664,1080987619922919568),(1665,619041959436878880846095171756),(1666,73148498426729119146524818),(1667,828762948495360138),(1668,8265069165717538734161),(1669,15100928145),(1670,136904768413877),(1671,4827778040735130712100415426609286),(1672,1116991675178483832),(1673,13355924648408021327914),(1674,132506923262127),(1675,8892389086209204658342),(1676,1094478076094898346),(1677,9150679559526753444023),(1678,136355684065397),(1679,9150675030637351862389),(1680,124806650757288),(1681,1026919682631073959),(1682,16443654324),(1683,8929151952371149840465),(1684,1090003059340124272),(1685,1117012564825276509),(1686,1089990967061004381),(1687,16779141295),(1688,1116992770998689846),(1689,1117025760709615670),(1690,1053966022494216330),(1691,616568195199875894981846343880),(1692,13872496542763753201720),(1693,1085463728873414798),(1694,2292159898610742275262896285294626),(1695,15772475579),(1696,13577853039091116277777),(1697,12349530272),(1698,136903225057464),(1699,75566719235055623102406826),(1700,1040432681274720431),(1701,11437499272096421175318),(1702,1121521114201645228),(1703,50033081270286),(1704,810742502202212376),(1705,4169446095848414093329),(1706,176478596423778),(1707,1026919682631098536),(1708,927840490828922958),(1709,8486430115490425069607),(1710,8265123242997524987979),(1711,75264524642109965081100456),(1712,8633913996085943459883),(1713,1008905284121591904),(1714,810742502202146832),(1715,1035926881885814886),(1716,9150620988537844391975),(1717,1085495069049110694),(1718,175929444130848),(1719,94911671576630320557309996),(1720,122105824769582096451960866),(1721,747786514375139103323181146126),(1722,932345186075099190),(1723,544987235649716256),(1724,842274297670393994),(1725,15101198489),(1726,4169446097500835807249),(1727,14942313113000029519938),(1728,11806997154655686754401),(1729,1711431636585488417),(1730,2434178864865948503441732438204450),(1731,15052993577442286829634),(1732,75566645434563581109944459),(1733,891350682082698669771368816679),(1734,15100780698),(1735,15101026461),(1736,96218006110353),(1737,1914089222441812010),(1738,8781582520977380950155),(1739,8781582524825738797191),(1740,10537279627),(1741,227056936706146),(1742,11879039008),(1743,616566986126455307264943587499),(1744,508965588342390826),(1745,21476286520),(1746,1558298803491528733),(1747,123708950970513),(1748,1026944420837302417),(1749,132506252337305),(1750,75264598474125008059506897),(1751,1026944424326987921),(1752,1049465169229701263),(1753,932341341542989959),(1754,203426093752370),(1755,3579091738697773875229),(1756,108211921663782136115421222),(1757,208914994700379),(1758,481936841134981167),(1759,132506251952273),(1760,11142099159290017587238),(1761,1085497268340654256),(1762,8892402629995650211985),(1763,9224444022772263690413),(1764,163354479892867890450261584701116551389216),(1765,101167352111273),(1766,123709823328401),(1767,1089956879851757596),(1768,1117012562409168989),(1769,4237277715955412646778460564567175162835099682),(1770,1441182669835862033),(1771,1441182120080048145),(1772,66497856824778177679360139),(1773,1121528813870096557),(1774,1026944420635943057),(1775,8043708210992957235217),(1776,7140022264638931450027755482890272),(1777,819738704729284624),(1778,8781438404139701903502),(1779,8892357563211104788625),(1780,355810211904356369),(1781,1116992772810154000),(1782,11807033199946923106336),(1783,828762946549137542),(1784,423369154452783121),(1785,34155733486838174024327200),(1786,2028448957264014187371642673815586),(1787,1053962165746786371),(1788,55011437891658052736041007),(1789,8043708243427744768027),(1790,127005942538409),(1791,206716307021912),(1792,96725208226775977787916302),(1793,64079857652130375701569682),(1794,819734300642910255),(1795,136905372401833),(1796,133602945179801),(1797,828761847977189529),(1798,2434178864865653283477311055216692),(1799,4464621024276342235168),(1800,517965638153986074),(1801,85771571437601),(1802,995412626375909512),(1803,1080992567254687822),(1804,1117005969499996217),(1805,810742502202245148),(1806,86321931624587),(1807,53332622573597),(1808,539769061058762446553242501160),(1809,1053962166686457949),(1810,9187573055923462537397),(1811,122407096840672632358789126),(1812,1026919682966642856),(1813,931005871798913197877985361976),(1814,9150639005135377129515),(1815,777501306706093033125370069039),(1816,8855491099955487432747),(1817,1080947480969617441),(1818,981883686357368922),(1819,9150512885652569923662),(1820,4169401061505166336032),(1821,9150422813660022513722),(1822,5608458783281008812048),(1823,1008927827197329617),(1824,927827291655610446),(1825,1080949679992873053),(1826,8929151952371149709393),(1827,8043708236831480209423),(1828,14020606488586513776718),(1829,16309379247),(1830,931004058040897553765512183836),(1831,73148535320217266565546122),(1832,1089997566144602286),(1833,4464621029226762141752),(1834,72846562335929811732889769),(1835,3948026602577631502374),(1836,13577312603838504894481),(1837,619041959399944847105205551238),(1838,8043618171440365453447),(1839,66196326490279354777616518),(1840,7600761199081552584785),(1841,8855139796093801996316),(1842,14020606479783776976986),(1843,1094475876803018909),(1844,1040432681274458250),(1845,4464630041924179050584),(1846,100616052555921),(1847,100615716946054),(1848,7600972884759867940998),(1849,100616052646033),(1850,9150512881256066572303),(1851,932343538955444358),(1852,842273746840723611),(1853,1067478468093370536),(1854,1053939631262097546),(1855,1053965465691201632),(1856,1040432681274572938),(1857,8264848490437457002592),(1858,5071201635227226074951005039313034),(1859,981886983817895994),(1860,74962330049164858022953054),(1861,619042563973584676605262274730),(1862,842273747645841542),(1863,74962256293718160435437736),(1864,73148867537270222405910672),(1865,14020615486986320289900),(1866,584378731421040985658298343599),(1867,7707602885632002750736850020007970),(1868,981886984086847634),(1869,1026944424125661329),(1870,133602944827526),(1871,15975362285431414972430),(1872,1040432129773887634),(1873,981897974706192413),(1874,1711434386572533789),(1875,126034796591680911625658393),(1876,8412557569709665771688),(1877,599235523049640940765505585210),(1878,8781474434586324050059),(1879,5071196684071531843211927370154118),(1881,8486344547653704114310),(1883,788210208736026657),(1884,837753100084658209),(1885,5030636817228811678207701347475550),(1886,9150679561725776683142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32b41e3821312e1 0x7bc1c2807b0472 0x16f424b4eb18ae6 0x1114637876b1d6b) (w 0x15cc30785f91436 0x2262442cebb110a 0x2bea44cc06915a6 0x226644c81290d72)) (q (w 0x20dc3ae82dd1ca5 0x38e46358cff08da 0x225c52a867d1b02 0x4840578eb69437) (w 0x226450d8129024a 0x2f9c3e94885910a 0x2e3c34984a112a6 0x25ac33e870f1592))) (q (q (w 0x1d3c3ac8725112e 0x110444588870ec2 0x127444284450876 0x4a475b8124910b) (w 0x1a3c735868c910f 0x3f454288a09133 0x3acc44c80fd153e 0x2c4430748a1910a)) (q (w 0x119c07985fd08ca 0x288452a87891076 0x36643a34a1b951e 0x286c09881390f12) (w 0x228675988a10d22 0x254a50dc1411251 0x29546bf8a8597ea 0x22546ce894895f7)))) (q (q (q (w 0x225644b8e390e06 0x22644b482c919a9 0x221a44ac8a1112a 0x228444a81291252) (w 0x218c5e28868912b 0x2266694886f18c2 0x287244ac8a1112a 0x2b4c03448a19286)) (q (w 0x16345a2887e9287 0x250c25084a5048e 0x21fe44b86e700d2 0x21fc69488a110dd) (w 0x21fe44a8a8d0dea 0x206c4328d3d0c51 0x16f46498ac90f76 0x110421d84d50bae))) (q (q (w 0x21ac2a6872e9143 0x1f4c6c386968e5f 0xb04164832b1c56 0x56419884cf04da) (w 0x228439785a50b52 0x1b9c33e844117ce 0x1bd444b870f0e06 0x250e630872f951a)) (q (w 0x1b9c30385c71141 0x318425088970e1e 0x225443f88991286 0x58468d8dee8943) (w 0x128675e84a090ff 0x1c453e48959ca2 0x16f42c186049133 0x254a450c86512a6))))) (q (q (q (q (w 0x2b1421686930fa6 0x228427c887910f6 0xb5c1ec83df1bfe 0x2954381870f0d96) (w 0x225c3918cd5113a 0xe042fc8c0887b3 0x393463e88869143 0xf6438181290262)) (q (w 0xbea1ecc895112e 0x80c0ff89531786 0x11d42ee8605140a 0x1c3c31282d708ee) (w 0x182c66a8b450e06 0x218c40c87b7112e 0x3aac1ec886f1a52 0x176419341ff8942))) (q (q (w 0x181c23b8e2087b3 0x254c5c5824d092e 0x15cc30785f907b2 0x110421d872f17ce) (w 0xf6644b870f0cfa 0x1cbe16380b11679 0x21941ec85bd1b05 0x1c8c38786cb12aa)) (q (w 0x7fc397817d112e 0x20ea0ffc8950942 0x15cc30785f9092e 0x34a443788a910d2) (w 0x1cbc0be81ff10c6 0x2e5a0ffc4a1112a 0x2b14314858d07be 0x1b9c27c887910f6)))) (q (q (q (w 0xf6639186cb112e 0x1d0c35c8d990d19 0xb6c1ec48958f0a 0x4e444a83d99ca6) (w 0x91c56981290262 0x1b043fb494380d2 0x1b064008cd11442 0x15e430d880b1b0d)) (q (w 0x38842808cff02aa 0x9345f383271bfe 0x11dc23a83df04a2 0x254c33e87030c4a) (w 0x38e452a889d1442 0x168415888970c16 0xc841ec43df8d82 0x22643a143219ca6))) (q (q (w 0x250c1ef81390642 0xc8644284a103fe 0x38c41c380f506e5 0x2bec280869106ae) (w 0x90c12084210bea 0x2f9c19387891076 0x16845478a2112a6 0x215c42a88190f6e)) (q (w 0x182c31288970cfa 0x36643484373900a 0x4e43c487470d72 0x1a41b981290262) (w 0x15405143738562 0x15e4632814700ce 0x8fc2108cff0d22 0x254c1e487891076)))))) (q (q (q (q (q (w 0x15644e8a8f1442 0x15409c88990e8d 0x1284442832106e6 0x1bac44a405583fe) (w 0x4a425281310272 0x1540348ad3048e 0xb143e98ba88643 0x2b24267817d0d26)) (q (w 0x21e443d84e312aa 0x27ca1b9cbe709f2 0xf6641b886108da 0x1b2c1ec888706e5) (w 0x1c8c33e86e70e1e 0x392c220843b112e 0x15420d841f0642 0x604452432183fe))) (q (q (w 0x139c1928203072a 0x175c2ec85c70c12 0x125c33e870f0d96 0x1a452d88970e46) (w 0x11b443184410876 0x182429284e28303 0x125c38786cb0bae 0x21a452d88970e46)) (q (w 0x20ec23681811c96 0x15420d832110c6 0x1c40a7405583fe 0x7fe03281268303) (w 0x1a62190c1d11335 0xca21b9c0f901d6 0x168461b43d98ca6 0xe042b88b7487bf)))) (q (q (q (w 0x128607d89348843 0xc4a252c1ef1b11 0x1894636465382ba 0x1f6c56988708d83) (w 0x2ba46d246eb80aa 0x11b45df48858e4e 0x225644b870f12a6 0x250441783d30365)) (q (w 0x21c437587270d46 0x20fc45c86eb80aa 0x15441f846d00aa 0x252637580ff1287) (w 0x252435980fb1285 0x1aca375c6eb00aa 0x1aca4a1c0f901fa 0x1e343a58c7d1b32))) (q (q (w 0x1bac09481310272 0x95c71a405580aa 0x108c19c83548dd7 0x24e403c87311293) (w 0x16aa564c011024e 0x1212588c15702b2 0x19c69d4485809e 0x2dd6759893480cf)) (q (w 0x8fc4b04b979592 0x104c4b0caf50656 0x64c63889690592 0x2e5c2b68935179a) (w 0x1d6a57acac900aa 0x30da5cbc77b12f6 0x2efe57a8ba98022 0x37525e2c97b0ecd))))) (q (q (q (q (w 0x24e45df4c6b85b6 0xf1c6008542977f 0x7bc2b6838500f6 0x31b612288bc9803) (w 0x296c1b786651509 0x200c44b867d17ce 0x10ec3fe87f50f2e 0x2f143c3436f8882)) (q (w 0x2ba46d28dbd150b 0x1c345424bc58e4e 0x1c9c5748da5172e 0x9b45e2836e950b) (w 0x2bd40348445143a 0x2f943fb436f9442 0xf2452d870d06da 0x15b4401846d15da))) (q (q (w 0x2a141b68be4972f 0x111457683c914b6 0x15b45cb8a2108da 0x2a1657a805506de) (w 0x19942ec8bf50655 0x296c57683910c0e 0x1c3c33e846d17ce 0x2884220843b112e)) (q (w 0x1a43fe87f50f2e 0x15240e889da972f 0x17cc50e826d0b6e 0x1542b38a5b06da) (w 0x2bd45df8a85172e 0x2f1612d8eac972f 0x2efc5428e4b172d 0x1d9c636872a950b)))) (q (q (q (w 0x2efe57a8e50972f 0x5840b6815f0ba5 0x2efc4818be58be6 0x25821b7ca8506de) (w 0x1cbc16084cb0592 0x2bd449a84130162 0x1541b7856d150a 0x28121b7ca851d3a)) (q (w 0x2f9c2ee86050406 0x19f423a85bd12a6 0xe5c44b870f0e06 0x8da481c89d14aa) (w 0x25862b6825b0326 0x110423b82db1c41 0xc9c30282030876 0x254c4818be7168a))) (q (q (w 0x19f43d0880d0b7a 0x20f441b88970e1e 0x2814273490386de 0x140410d87a1101a) (w 0x11d419382410486 0x19f4419895317ce 0x189439186cb112e 0x295444e83970c16)) (q (w 0x281641b85a10562 0x2fd42ec8d7f0c0d 0x19f44a98be7064e 0x281422088970e1e) (w 0x1e84419880d00d2 0x24e474e4a058ff2 0x2bd41b78903140a 0x206c3dd8b8c86df))))))) (q (q (q (q (q (q (w 0x2bea481c5bd1922 0x16a41ad881b0f76 0x1bdc44e89030bba 0x9043818dff0e46) (w 0xc9c16b89530486 0xc4c13688970cfa 0x119c2328383009e 0x17f45ba806914aa)) (q (w 0x367411c438386de 0x24d40f580491207 0x29542338465083a 0x17f402a83830ada) (w 0x11c093438386de 0x2bd62fe8311150b 0x206c3dd8b8d1059 0x13c189826d0b52))) (q (q (w 0x119c26984651cbe 0x1c3c2fe86070c0a 0xc9c16487230dee 0x90c2ec88970cfa) (w 0x2dd44a983270482 0x1a444b867d1d66 0x39121c1c38306de 0x11942338aed168a)) (q (w 0x19c481807b0092 0x24d42b685fd03d6 0xdbc02a8383083a 0xe0e1b2835480cf) (w 0x19c2d4c71d186d 0x2bee05882c080cf 0x19c20e89391269 0x17e4252406786de)))) (q (q (q (w 0xdbc20d8066894b 0x5dc1318cf680cf 0x19c07e8b7486df 0x335c0334b8d8b52) (w 0x2efc2ff8cb8977f 0x12825c6c055171a 0x19c5c684a181fe 0x27146308b74971b)) (q (w 0x2e3402a85670bf6 0x2dd65d480670992 0x445ba8c011291 0x39bc2648b8d00aa) (w 0x5742304b7580ce 0x2dd42fc89c5083a 0x19c02a8b8d0ace 0x3a449a44618992))) (q (q (w 0x2e366ef873a96eb 0x24d40258a710ba5 0xa1c2fb86ef015e 0x29c6263846100ce) (w 0x19c06c846d14ad 0x28165388461140a 0x24d4022804b1205 0x154502856d00ce)) (q (w 0x19c2508461083e 0x19c571805480cf 0x4dc395406788c2 0x2a7c03344618272) (w 0x3f409883729207 0x29c60948af8940b 0x19c5388c3d1269 0x10bc2464a719206))))) (q (q (q (q (w 0x4940388e129753 0x240c094888701ce 0x3412033ca7100ce 0x221e03386b31592) (w 0x16845648dc91011 0x15f43a58245110e 0x2a7c42e881d00aa 0x19c3ed86b3107e)) (q (w 0x24e403386b303fe 0xb0a443c0670d66 0x263c3ed42c38592 0x4f4442878c9207) (w 0x3acc40489030e96 0x20fc54f88970cfa 0x221e03388870242 0xf5439386a30771))) (q (q (w 0x2504038882f0e96 0x19c0938059110e 0x7fc481874a910f 0x1acc54f88970cfa) (w 0x19c359893900ce 0x240c20e88869207 0x240e1228dc8910f 0x19dc1938b1505f1)) (q (w 0x5145ac46778d0a 0x32dc2754a71817e 0xd2c3318ac9817e 0xd4c20d845d081e) (w 0x300609f8124977f 0x2c05f8c3d820a 0x163c5084c6d801a 0xc1c25884310c1e)))) (q (q (q (w 0x28dc16381090846 0x9c012834b18da 0x341a98bbf0cc6 0x9b45d7458f817e) (w 0x5f433e82c7113e 0x2efe0ec83d90652 0x2bba2c7c58f1919 0x15e44644c719a36)) (q (w 0x3aa2668c19b0102 0x335611d823d0386 0x106c00680271679 0x335c0808c8c99af) (w 0x13e46aa889099af 0x31c4636489185ba 0x31b40934c71824e 0x126c4134c6d99ae))) (q (q (w 0x946384d05906e 0x31c666b858f098e 0x346e00686f918d9 0x49473c8c8b058d) (w 0x346c1a7857b024e 0xc0c631800e9917 0x341c5a08a0b04fa 0x49c4e68c6d1916)) (q (w 0x2c05f8c71004a 0x287a645c58f001a 0x322e66b8c8b069e 0x346e41d849b1055) (w 0x31b469dc027146d 0xcf42114d3d804a 0x18a42a58e851aab 0xc0c195868312d6)))))) (q (q (q (q (q (w 0xb1416389ef0592 0x39e409485fb182e 0x49c0928a7118da 0x945138d051a36) (w 0x322c69e84c9069e 0x335c2c7800d0016 0x322e24d873a8c53 0xcfc50f838d0e01)) (q (w 0x1b3a1c6c00b017e 0x267a367cc910936 0x20f4177870192f2 0x28fc5a449798e76) (w 0x25e424d882d0ef6 0x9b451380bf04d2 0x183c4b0834b1aaa 0x9f418383030f62))) (q (q (w 0xb141638a0b0592 0x3ac73c81290286 0x49c0928c6d14e2 0xe34638834f004a) (w 0x18a466b858f001a 0x94636427d817e 0xd4c314827d13ca 0xc1e096869884fb)) (q (w 0x30b21c6c0ff1221 0x11922c7c5790106 0xefc307437f86fe 0xb745b743bf817e) (w 0x172c508462989f2 0x25e6060811892c3 0x200a538c4111209 0x20143fc877711de)))) (q (q (q (w 0x28744f7826d1316 0x36466c89f909fe 0x4a409380e9009a 0x24d403c8125028a) (w 0x2fc13e841b083e 0x2fc25783be89ff 0x20245df886c877f 0x4941df84fe9317)) (q (w 0x9f420f893500f2 0xefc54d84c6877f 0x344416e832c877f 0x1e0c3a0866310a6) (w 0x5dc41a88570ec6 0x514538817902e6 0x4944e680e914f6 0x107c49a8079024e))) (q (q (w 0x2fc1df860d0be6 0xbc21dfc41b04fa 0x4fc65044ff98c6 0x2fc5a4c4b1096e) (w 0x9f41df8bbf86aa 0xd841aa4c6d8836 0xefc13e8c6d18e3 0x298436b8a96877f)) (q (w 0x321a636c4bd0a9a 0x22045654c87868a 0x12c266bc4bd0e1e 0x335c34b4c7198e2) (w 0x335e16e89808d2f 0x18a42ef81331929 0x33a69ec4f905ba 0x94c64a4d558866))))) (q (q (q (q (w 0x13e416e8d3d0bbe 0x8fc11c89ee9a7b 0x228e07f88a29b03 0x30ee13e838d1875) (w 0x30bc0b78a0b1619 0x24e461b8a1d15ea 0x10740a1813f126a 0x9f405f84a10242)) (q (w 0x2f042044d83877e 0x103c5d183549b13 0x9f46c18c3b0cc6 0x262c3ed4ba3877e) (w 0x2bc4a0871c9317 0x13aa61dc27d126a 0x32b42ff4d838862 0x183c4f6826b0426))) (q (q (w 0x30dc0a28a790af2 0x3364092804d0096 0x30ec0088079024e 0x2e8c1df827d017e) (w 0x19f44408954986f 0x332c1b184ea9877 0x30ec1934ccb817e 0x5f40948ccb144e)) (q (w 0xb1c68582c90242 0x2c438e8afb015e 0x341468d89490826 0xefc5d18c37143e) (w 0x1c4a1dfc27d017e 0x1c82384c70909b2 0x27fc1d58b0b09b2 0x335a389c56b068a)))) (q (q (q (w 0x136c2cb47218b7a 0x1c7473b4ba389b2 0x1bc4fc83c7143a 0x15ac1a28ba30d2a) (w 0x2fc1df827d07e6 0xdfe07f837e986f 0xd5261dc4b1017d 0x8542cf8ccb86c6)) (q (w 0x269450e8c2f1862 0x11c03b86f9027e 0x106c0938121126a 0x2fc1df84a1083a) (w 0x1fe24d2cc3704fa 0x1dea618c7f70936 0x1fda521c81f1486 0x1ee640f877b0f72))) (q (q (w 0x30dc13e89a5177d 0x37262078a2c934b 0x30dc4d283ff06a9 0xefe13e80bf077e) (w 0x2e524d2c2dd12e9 0xd341df4b9580f2 0x15dc7388464986f 0x5cc1784dd58c1a)) (q (w 0x13cc1a182c502f2 0x120423f845b0692 0x128409081431876 0x377e1df827d017e) (w 0x12c4240847f0c3d 0xefc05f8ddf0cc6 0x126c1eb873a9bbf 0x1f2424d87ca9c57)))))))) (q (q (q (q (q (q (q (w 0x322e64587389c9b 0x20e2521ce171485 0x290c24d83d7188a 0x4455a8e4e9487) (w 0x31a663482c69c9f 0x3f44974e5f824e 0x346a497ccd9050e 0x39ae4768a439486)) (q (w 0x49c00880b118d1 0x514084842f0846 0x377c1df827d017e 0x2fc25b8c3b186e) (w 0x290c164897e98d3 0x2b4427982c51487 0x514645813f0252 0x377c05f83bf18d2))) (q (q (w 0x290c1604e71986e 0x5146458e710b6a 0x2b4405f8129027e 0xefc61b8ddf18d2) (w 0x28aa61bc0bf096e 0x494515c0af008a 0x126c3be4ddf8242 0x13bc1634e718ef6)) (q (w 0x2b445368e778b6a 0x2e8c5828c3b18d2 0x30de61b83bf0ad2 0x32da634cb6114e1) (w 0x1f521b7c0bf06de 0x195c3b38745134a 0x27bc4c58b030de2 0x13bc543836f0316)))) (q (q (q (w 0x17e459e817d0332 0x1246ea84650bfa 0x24d41a6840f1272 0x4a42578143083a) (w 0x49c0908059012e 0xf2413e80bf0942 0x25f20c5c3bf186e 0xb042cc88d51416)) (q (w 0x9b425d854b09ee 0x267c2d286050bbe 0x20f43798919111a 0x11cc33e867f0d02) (w 0x1b3c16e8981064e 0x28d42188ad5144e 0x4a409f81431ce2 0x2fc2028a2d0966))) (q (q (w 0x62c50f83bf186e 0x2c472f436f8c1a 0x331c2118011015e 0x2fc1b784b3028a) (w 0xefc0c58c3704fa 0x1bc658283be86df 0x15bc7278cc70845 0x12cc3078917028a)) (q (w 0xefc0c58c37017e 0x9f46ef47d58de2 0x12bc1b787d484fb 0x62c61b80bf04fa) (w 0x37f20c5c3bf069a 0x106c0c541cb8396 0xb045168a4286df 0x5142da84111916))))) (q (q (q (q (w 0x287c2598129027e 0x17cc1b78c37017e 0x137c05f8c690316 0x1f561df818b186e) (w 0xb141648e6b0655 0x322c56884f304a6 0x9f41fd8129027e 0x2fc50f8d1b0822)) (q (w 0x1bc41b7818b186e 0x137c05f8c69077e 0x13ce1df818b186e 0x1f54257836f04f9) (w 0x31a461b80bf09e6 0xefc26f8c370316 0x25fc302418b817e 0xbf40e88bbc84fb))) (q (q (w 0x280c05f83a1158e 0xc9217ec5bd04ee 0xdbe16882770e02 0x62c3ed8d691289) (w 0x214c27c86c88743 0x215c42f8d1d109e 0x13ce1a68712877f 0x1b261d5834d13fd)) (q (w 0x7ca378cd371421 0xeac50c8543090a 0x17441a181750746 0x1f722e8c571086a) (w 0x1fb439987139166 0x514094818b11c2 0x1f0a3eac059017e 0x62c3f687330e26)))) (q (q (q (w 0x1c4e05f81450252 0x1ccc459c3d71889 0x23863f787e10fda 0x25fe0948d291215) (w 0x1f0c3ee805f1891 0x1f0e3f087ed0e66 0x1d5412983d70c51 0x1f843f987eb0e66)) (q (w 0x514094818b0fde 0x273c402498b817e 0x242a4cfc12910de 0x62446349a58d9e) (w 0x38ac7514a0384da 0x482521c58b0c12 0x94c58c4a878202 0x324464a868307ae))) (q (q (w 0x1caa581c90b064e 0x126c41c4b19825a 0x346c70b854d186f 0x31a66fb880a9893) (w 0xe6a61bcc371051 0x331e0c580bf1af6 0x4a44858c931605 0x25fc485c0bf028a)) (q (w 0x34de641831292ff 0x153425f85a510d5 0x13e4492827d0c82 0x161a6eac4d10bae) (w 0x177c64985bd1a4e 0x324e40b8dd48b0f 0x94c62883d71161 0x1dec396874d0f0e)))))) (q (q (q (q (q (w 0x11740904d278f12 0x34745d2898088bb 0x120423f83430836 0x331c05f8c3b08ce) (w 0x32445808c948903 0x4a4581827d0bae 0x1eb2581c0bf028a 0x4a425b4ba5928e)) (q (w 0x2d7c1388ea6998f 0x141440687a1107a 0x177c21f844708e6 0x246436789a50c0e) (w 0xc9c340888d0cfe 0x14160c58a3305a2 0x6140be8c2b1a09 0xa426085210372))) (q (q (w 0xf745af86c30356 0x2f7c2f18cdb088e 0x28cc168880b0f3a 0x134c44682530316) (w 0x16846248d1b0a9a 0x61651385c70b8a 0x2c0440687a117bd 0x17142e381850936)) (q (w 0x115a0c2cd1b144e 0x1fdc6fd89ad0a52 0x19f4478881f1052 0xc9c33f89190c12) (w 0x36c06e861087bb 0x69412b8e350166 0xa40dc817f0306 0x20e43fc855302ce)))) (q (q (q (w 0x19941ee849b0f42 0x62c51980bf124a 0x260426a868118d2 0x19fc48c86091892) (w 0x111c11f8e71064e 0x166c18d84f70a22 0x17dc2cb888f13fe 0x50c33c82ed0c1a)) (q (w 0x171436781451916 0x31242a589810b8e 0x24643048c370aa2 0x12dc09483270cfe) (w 0x289c0c58a3305a2 0x2fc5f78c3b08ce 0x183c014c481143e 0x341450185b88167))) (q (q (w 0x15b42b48c971c9a 0xa4059818b1466 0x199c48c86091892 0x19f433f85bb0d9e) (w 0x12dc09483271302 0x62c51982d1017e 0x30ec2338481144e 0x356c31f8b5e8053)) (q (w 0x38ac43d88791c9a 0x18a427c8573088e 0x346c0c282531396 0x152c5b98d051112) (w 0x2464446896b0c12 0x1a0c2e285c71102 0x322c33e867f0d02 0x51419389810cf2))))) (q (q (q (q (w 0xb4425b81290286 0x119c513818b1466 0x2fc61d8bed1ce2 0xa60148481143e) (w 0x260409481090241 0x30ec23380290d9e 0x12045198a2705a2 0x317411140298316)) (q (w 0xf1c02c87131ae6 0x27e40c5860d0bee 0x218419687428167 0x62443188c30f0a) (w 0xcb43f740db918e 0x1f8c3f687750e66 0x16ec2dc826d01b6 0x199c48c80b30c0e))) (q (q (w 0xcac33e867f1126 0x27e426381a513de 0xcfc1d184f3069a 0x4fc09484670052) (w 0x2fc0a1839b028a 0x10bc24940b38316 0x2fc09f80b301b7 0x4ac099872c8167)) (q (w 0x2fc05984b68213 0x50c1cd83268167 0x62c05f81290307 0x1c6c34384b7030b) (w 0x21b4279887113e6 0xa405f80b310be 0x15ac5d140b388ce 0x1e0c3a0832d10ae)))) (q (q (q (w 0x12c20dcc83510a6 0x20f2059c0bf0166 0x3254694886b065a 0xc6e4c08dcf0b7a) (w 0x4fc094846709e6 0x2fc0a1839b028a 0xa405f84b10316 0x2ce05f84b70166)) (q (w 0xcb443884f30961 0x5143c6874b1352 0xa405f813f0286 0x21b40c587f3107e) (w 0x2ce05f84b70166 0x50c0a289a90371 0x62c3f480bf027e 0xa405f80b3096e))) (q (q (w 0x1d8c44887408167 0x2fc0948143028a 0x20ec239831a8373 0x1e243a3812d0f12) (w 0x115e58c874c87bb 0x301a279ca9b0051 0x20c4fc834f0a72 0x246474945218316)) (q (w 0x260229cc9c90cfe 0x34cc30145e3992a 0xbbc33f89190a72 0x22242a5852104d2) (w 0x178c1a685710d92 0x62c0a1839b0052 0x12dc094813f028a 0x13cc05f84b108ce))))))) (q (q (q (q (q (q (w 0x14f460342698166 0x62c04189f90c2a 0x1f641b787c48a43 0x150c02c81d10442) (w 0x12c41d18ac7078e 0xd3c29084c9017e 0x1dd21b7c34d0ae2 0xdbc3f18d751d4a)) (q (w 0x10bc5a684930bf6 0x19fc449891900de 0x14844f7832b0cfa 0x15c4291818b069e) (w 0x51409f81290962 0xd3426480bf096e 0x50c0c5839b04d2 0x2cc27980bf096e))) (q (q (w 0x2ccc1d042698052 0x15c41a7852100de 0x222443882530252 0x19fc48c86090a96) (w 0xd342588467030a 0x12dc0a2874b0052 0xa60598269017e 0xa419f83410925)) (q (w 0x2fc25884b7027e 0x2ce0b58eae8053 0x29d2014c4810051 0x20f2134c15b02d2) (w 0xa21b7c82d0936 0x181a1d0c0bf1692 0x178c3a544819a52 0x2fc22d84b08937)))) (q (q (q (w 0x16f44c0445b8742 0x14e62de87d889e7 0x260a22dc45b0c1d 0x94c314463f80be) (w 0x2ce0b080b28c53 0x1b260948c911301 0x16f429c863f10c9 0x51409485e31302)) (q (w 0x34cc4c04539817e 0x14e231fc1290316 0x2c02389c56d0ad2 0x1a0c2eb8d2912d6) (w 0x1c4c0c2897f1302 0xe6c2f186c90c7e 0x2fc0a281290316 0x35ec258841b08ce))) (q (q (w 0x175e1d0845b017e 0x15cc4c585390d91 0xe6c2eb856f0ace 0x12c420d84670316) (w 0xe8422d80bf1af6 0x219c73a89828a73 0x4a42b685690fb6 0x5143a5818b0fe6)) (q (w 0x15bc43345d7817e 0x2c045af886d09fa 0x18242eb887113e6 0x17042e1891912d6) (w 0x6144c0867f0d06 0x1efc40e88730e96 0x119c20d8539105e 0xe6c1d083570962))))) (q (q (q (q (w 0x62c22d80291af6 0x12dc05f81450252 0xa60148345017e 0x152c56a8b731891) (w 0x2c01388c88743 0x17cc2fb8b53177e 0x5142cd860f12fa 0xba40ba854b083e)) (q (w 0x287c50885eb14a2 0x246430483a11942 0x26042dd83270cfe 0x28d4167812908ce) (w 0x4fc0c58a330286 0x116e01480bf0962 0x116c64b860d0b71 0xba414f83a11422))) (q (q (w 0x16ec30485eb14a2 0x328433f89811232 0xb3c258832708ce 0x62c50f8a351466) (w 0x2fc0a1813f0252 0x16ec4c043a18052 0x116e2f785e70592 0x106c1d045398252)) (q (w 0x5c613868c8743 0x69402c80790faa 0x124c57f89f9078e 0x32840a281290822) (w 0x107c0a18679027e 0x2fc1d0834f069a 0x17061d08a731536 0x1fba2ebc1291301)))) (q (q (q (w 0x1f8c3f6877511de 0x4a40c585d7059e 0x50c33c8467027e 0x28fc50885bb017e) (w 0x15ac2ba85710af2 0xe841d981450b82 0x2fc331813f1942 0xe8605f84b10052)) (q (w 0x17ac52889f70b71 0xe8620d83a08b83 0x5e40b982e912cd 0x2ecc5bb8d048baf) (w 0x13dc1b78c371892 0x32b22f1ca1f1762 0x2c0468d806f1766 0x9dc17b87b903a2))) (q (q (w 0xdbc30685fb1862 0x227c50f8bb109ee 0x178c2a5868312d6 0x119c33f89190c12) (w 0xb3c193867d1102 0x18fe650818b1466 0x183c2b785671421 0x246430485e30c7e)) (q (w 0x19f433f85bb1102 0x4a465083271302 0x322c09f8a1f08ce 0x62c51982cf028a) (w 0x178e05f81430cf2 0x175c5d883630c41 0x62c05f81430bc6 0x1ccc58087ee8bc7)))))) (q (q (q (q (q (w 0x178c014463f8fc2 0x178e05f84b10742 0x2fc4fc82a31a69 0x25f42cd42a38316) (w 0x1824174854b02ea 0x19fc2dd89190bd6 0xa40c583271302 0x119c0a281430252)) (q (w 0x14642f1856b017e 0x62c0a185d71762 0x1b2605f83a10052 0x1ccc2dd8245168d) (w 0xb2452082cf0bd6 0x51409482a30d92 0x50c2f1867908ce 0xa8e05f818b0052))) (q (q (w 0xba436389b50a85 0x174424985eb158e 0x2e54290806f085e 0x2ecc28c84c90546) (w 0x2ec41a7813f0ad6 0x50c2eb85e3068a 0x2fc1d080290316 0xa8c1a686f08547)) (q (w 0x175c2f183a1068a 0x62c01480bf0286 0xa8c29a85e28547 0xa405f81430bae) (w 0x27cc40240298316 0x6ec65542a39006 0xe866af850d1ad6 0x12dc05f80290961)))) (q (q (q (w 0x287c5064029817e 0xa41b08029074e 0x14d64588c508a43 0x174601483c90c51) (w 0x287c2f1c4111459 0x1842314c0bf0052 0x23c05480c700b6 0x6bc0db88c71866)) (q (w 0x96c71a829302ce 0x16644928665047e 0x20343d0881f11a2 0x154c223847309ee) (w 0x177c2a584d30aa2 0x1b3c74989a5170a 0xf242b6862906de 0x1014645818b1466))) (q (q (w 0xa450f8a2d084a 0x39c40a18a350252 0x362a02dc0bf027e 0x19944ba89830da6) (w 0x1544223880d1c8e 0x26945a585df09a6 0x10441b786cf1d26 0x18ac02d8e4d048a)) (q (w 0x1a0c3338919111a 0x61433e867f0d02 0x1014645857d144e 0xa450f8a2d084a) (w 0x28d409f8e710252 0x28cc05f81431352 0x16e05f84b30316 0x26a4054c2530a69))))) (q (q (q (q (w 0x50c0a28a351916 0x28cc01483c9017e 0xf2405445358316 0x14d438240a98052) (w 0x30dc290805b1a36 0x14d6095827c80b7 0x273409080251455 0x18a60a184b28aa3)) (q (w 0xba42f746c9817e 0x2b54567850d0b9e 0x2bc42f345cf8ad2 0x173c68284bd0862) (w 0x28b420884c306de 0x2a433e8d1b1102 0x287c61b8029064e 0xb3c0a28c8b0252))) (q (q (w 0x16c3648a350966 0x62c5198521017e 0xa453880be80b7 0x2d842e888568b9f) (w 0xfcc09985cf10be 0x29c2389c029017e 0xa405f83f50e82 0x1f162e888608f73)) (q (w 0x1c4e02d87130f71 0xfd41f983dd10e1 0xf7601480bf00b6 0x126c054831b10d9) (w 0x62c1cd810907ba 0x2fc02d83f507e6 0x2fb418dc0c90052 0xf24389834d077e)))) (q (q (q (w 0x2fc23383ed07e6 0x35a1dfc05b0052 0x5e40b9810f05d6 0xf044828493023e) (w 0x62c1df8679085e 0xd3c25783f507ce 0xefe02d8029017e 0xe6c05487c510d9)) (q (w 0x2dba054c18b0192 0xcc06a449b8252 0x1d8c1758143069e 0x62c2e7817902e6) (w 0xa405f83ed07ea 0x1cb22e7c05b0e26 0xc6c054873b08e6 0xfd4094813f07ba))) (q (q (w 0xe6c01480bf00b6 0xf7218dc18b0192 0x16c1f98691123e 0x2a21eec029017e) (w 0x113463640a98266 0x1d2464a87430d2e 0x2a43a587450e76 0x16c2e7834d07ea)) (q (w 0xf72054c029017e 0x2a442b8c87069e 0xf9c0c5839b0636 0x16c1f985cf069a) (w 0x2a60648029017e 0x1cac3b489a90659 0x1d343ae87670eaa 0xfcc0c5813f0286))))))))) (q (q (q (q (q (q (q (q (w 0xa405f805b07ea 0xefc05f80a90966 0x3e407e86908153 0xefe5f684b28637) (w 0xf7601483c912ad 0x310a226c34d00b5 0x173e12980290792 0x284234bc1eb180d)) (q (w 0xfb422687138862 0x2fc331890507e6 0x16e014805b0152 0x2fc02d8dc90051) (w 0x113620d805a8153 0x23c06280c706e9 0x6bc12781b7121e 0x199434986d30a0e))) (q (q (w 0x111c21f85df08fa 0x18ac4bf8d290902 0x1a043418919111a 0x1e243b481850cfe) (w 0x21c43db881910aa 0xf24054882b0fde 0x50c1cd813f0252 0xa422684df0316)) (q (w 0x37243a3408f817e 0x16c0148145011e 0x372405f408f817e 0x366c33e40a98052) (w 0x218c6948185097a 0x23c054887110de 0x21a2047c44d00b6 0x16c014808f1b92)))) (q (q (q (w 0x8b4093408f817e 0x15a46b58599199a 0x169425e884f06a6 0x34740c2867d0de6) (w 0x136c429885710b6 0x1134261808f09b2 0x12ca047c05b0316 0x2fc1ff80a98c42)) (q (w 0x4b44c041b78052 0xfec3c48747045b 0x2fc233847f0906 0xb4469487050052) (w 0x62c0db87ef10e2 0x6de047805b089a 0x119c241822d0f05 0x34743a084b3017e))) (q (q (w 0x215c4ac841b080a 0x6dc0bc817302ee 0xa40c580bf011e 0x3114435408f80b6) (w 0x11ec64941b78e92 0x2e1428185550a9a 0x4a42c3890b1606 0x5140a1813f1a4e)) (q (w 0x1d2a116c57d017e 0x6dc116886d0b9e 0x1bcc09480290792 0x223433f89190cfa) (w 0x614341896b0d02 0x5140a1818b0736 0x2fa0c2c08f017e 0x16c0dbc02919ba))))) (q (q (q (q (w 0x61622681850e0a 0x51462d8b591749 0xcec19f8409017e 0xa4047857d030a) (w 0xf9c5ad408f80b6 0x16c01480bf07da 0x20c0924185811e 0x6e41ee87d1045b)) (q (w 0x27741a6884f097a 0x214c42b87410836 0x5cc0bb885f0fd2 0xfcc1fa818502f2) (w 0xa40c580bf011e 0x3374014408f80b6 0x1f5a0c2c0bf0cc6 0x201413b8baf1272))) (q (q (w 0xdfc33e85fd113e 0xb3c348832701fe 0x1fbc434886f0ed2 0x12cc09486c90316) (w 0x13ac1a98343083a 0x2f042078663145a 0x16c0c2841b0052 0x29120dcc0bf011e)) (q (w 0xa41e48c7f10ea 0x336c2e7878686eb 0x13b4612812706ea 0x51409f81290792) (w 0x283c27b841d0966 0x103c3318a2d09d6 0x61420d80291782 0x6e405f808f00b6)))) (q (q (q (w 0xa41d380da80b7 0x6e61b08bec811f 0x34743c1812b19ad 0x119c20d81b710be) (w 0x2fc33c85210906 0x6dc0c28520836f 0x174455b8d04830b 0x287c0148a2d1a36)) (q (w 0x4ac513805b0be6 0x2fc0a28c8b1ce2 0x6de05f84b30822 0x6dc1bac13f0965) (w 0x1c0419341b7817e 0xb4c738812b06ff 0x62c519836f04ee 0x289c05f83751862))) (q (q (w 0x6de0c28a35036e 0x2d605a826f0539 0x34142b784c5159d 0x6ac05a8e2109f6) (w 0x180423d85cd05d2 0x14e42f785e708e6 0x290c27b8be10aae 0xa41e48cdb04a6)) (q (w 0x322c09f8e7100b6 0x19fc48c80bf028a 0x4a4193868312d6 0x62c5198a35059e) (w 0x2d42f18d1a816b 0x2d650f8029017e 0x137c0d5cc8d06a9 0x2436285ab097e)))))) (q (q (q (q (q (w 0x36406e8153101a 0x270439480c5018e 0xd8413b890d139e 0x227c37980b506de) (w 0xc9c738867d0cce 0x12cc094813f059e 0x28d45198c31036e 0x148c014818b017e)) (q (w 0x106c05ac18500b6 0x1fbc17e886e836f 0x17e405f8a2d0316 0x16a14ec02900b6) (w 0xbf44324375890e 0x5141e4829d1a7a 0x4a41938681111a 0x2fc0148375081e))) (q (q (w 0x16aa14ec05b0bf2 0x336c13b89c109c2 0x1d2c439878d10e2 0xdd44c5829d10ce) (w 0x2d41e4840f145a 0x51409f81b7030a 0x1bcc33380bf0052 0xe6c09483270cfa)) (q (w 0x32c048429d8316 0x1b8c15c824b040a 0x169425f8d3d09c2 0xe7449285df0c82) (w 0x199c379888d0c56 0x260413e843f088e 0x2f4433e86810d06 0x1cd440383270b7a)))) (q (q (q (w 0x20243ee87fd0fea 0x148c01483c9053a 0x62c1cd81b700b6 0x12cc05f81450252) (w 0x22065c185017e 0x31c4c6869301ba 0x10fc223839d018a 0x260413e890d0f06)) (q (w 0x2fc094813f16c6 0x9dc40987a9099a 0x12cc004c18b0fd2 0x217c68e87ff10b6) (w 0x62c05f839b0196 0xdfa062c185036e 0x2fc1cd84b30252 0x62c3aa82770eda))) (q (q (w 0x6dc06287570ed6 0x103c56440c5830a 0x198c0148bc106ea 0x61405a80c5036e) (w 0x91c24d84b2816b 0x15cc68d8e4d09f2 0x2b445398d050ace 0x16c01483c9017e)) (q (w 0x3160c58a3305a6 0x312063c0fd1491 0x2d451a8a270a42 0x12ec2d240c58836) (w 0x1bcc1fc856715d6 0x152c282867d1a36 0x4fc7388535064e 0xa405f84b30252))))) (q (q (q (q (w 0x28cc169836f00b6 0x289c29086cf0316 0x16c05a85fb146a 0x12bc54340cb818a) (w 0xa206ec029017e 0x27d20c2c34306c2 0x6140bc8177051e 0x26742fd818b027e)) (q (w 0x103c02d80bf0202 0x37405f84b3083a 0x31605a80c50196 0x2fc25789a1011d) (w 0x11cc723408f8052 0x322c27b89750a72 0x4fc0a28b6f1ce2 0x62404784b30252))) (q (q (w 0x346c72682cf048e 0x62c51a8a331a0a 0x2b9c55b80290792 0x2d453985730bf6) (w 0x106c02d80bf018a 0x2b9c6c18a10811f 0x2adc33180291782 0x17ec062808f00b6)) (q (w 0x16a047c05b016a 0x49205ac08f1536 0xa405f84af0782 0x267c3f740c5811e) (w 0xcac341896b0b16 0x301c65689ef0a96 0x46c0258385069a 0x15c41e480d9020a)))) (q (q (q (w 0xa41fa83f300b6 0x2fc09f81290316 0x1a6423987208197 0x3763d1868f0d66) (w 0x1d420c2c911011d 0x23c065818501ba 0xe6c09f8129016a 0x216a065c18b017e)) (q (w 0x34743ff87630012 0xe6c0658c8710be 0xa404783e7069e 0x12cc0c580b5017e) (w 0x49a004c0bf018a 0xd3438940c580fe 0xfcc0048663120a 0xa405f808f07da))) (q (q (w 0x30241a880b28013 0x135c26486211146 0x242fc8381169e 0xf9c02d8571016a) (w 0x2fc04783ed07e6 0x1b1c04740098052 0x1542004c00900b6 0x16e00480bf0286)) (q (w 0x1172047c6c90011 0x2404780bf0286 0x35415480c2811f 0x23c02d40b5819e) (w 0xa41e089cc80b7 0x2602d80bf0012 0xc4a014c3a90a7d 0x26bc4d5405b8162))))))) (q (q (q (q (q (q (w 0x8fc11e8d771012 0xac4536859b19d6 0x18346c0408f8012 0x26a40478b25017f) (w 0x1f0a047c0090c1a 0x39dc675823f047a 0x17cc3068a6d0b36 0x114c12440cb8bee)) (q (w 0xcac33e889311e2 0xb1c03482c902fa 0x238405f89510582 0x17cc233808f0196) (w 0x124c19f85b50bee 0x22f2047c009085e 0x114c15188391c8e 0x19fc44988f11232))) (q (q (w 0x2fe19180090cfa 0x33ac509806913e2 0x17ac2f382c91cee 0x2b1c1aa808f15aa) (w 0x414249800b0096 0x328420f842f0b5a 0x4fc0a181450236 0x183423384b70252)) (q (w 0x2406c85f70be6 0x32642098104811f 0x49401289068197 0x32c24480e706c2) (w 0x115a065c3a7095e 0x35dc3f640dd8212 0x17dc57c80ca8237 0x225a047c08f095e)))) (q (q (q (w 0x1c3435e40cb8012 0x943cf81858f46 0x119c2f98127083e 0x1abc253418b811e) (w 0x8161d18388836f 0x2012124c009166d 0x200c39a8777065a 0x46c717429d8ff2)) (q (w 0x19f4449889f117a 0x202208dc0090646 0x2408d87dd1aee 0x8fc2cd89f08237) (w 0x46e1cd811b0547 0xb240be89f11201 0x39dc16082c714da 0x124c19f8ac70236))) (q (q (w 0x16d41aa8059034a 0x18340938939085e 0x292400585f70be6 0x50c25781291942) (w 0xae600489528237 0x2b1c17ecd9d0b35 0x4a430684110926 0x9aa191c009095e)) (q (w 0x14411c89d70422 0xdbe732883886a3 0x69c2e684ef0bcd 0x78448d81bd05d2) (w 0xba60058a1306a2 0x1443c380530215 0x14e4d681d103b2 0x37c3c389f30f11))))) (q (q (q (q (w 0x18cc48c805306de 0x6944f783250cfe 0x292414e8a4905d2 0x1da4459872a80a7) (w 0x14c16787670eb6 0x1834233832311c2 0x29242f982050bee 0x46c0a181291942)) (q (w 0x1d12029c08f0316 0x25ac0ec8e3112ee 0x37ec19286831336 0x13dc4f880bf053a) (w 0x17ac2f38ad50592 0x1dc0d285ad06aa 0x17cc233805300b2 0x3284524800b0bee))) (q (q (w 0x23c0c5811b0252 0xd5473b85e680a7 0x23c08d80530b5a 0x484650818b0016) (w 0x14e0478d8d011e 0x23e2da84cb058d 0x211c3a283d517b9 0xbf208dc70d017f)) (q (w 0x1834217848d0756 0x62e004812900a6 0x4f40c5808d1c7d 0x4820c5c053091e) (w 0x3864193867d167e 0x208440f87390272 0x24029818b08ce 0x940748184853b)))) (q (q (q (w 0x17cc0928121083e 0x1a1c6d1859a830b 0x114431386b10a96 0xc92174c0090c1a) (w 0x183433e870f1676 0x61414e42fd912e 0x62c2478467011e 0x17cc3068ba314da)) (q (w 0x145c5bc429d80a6 0x29b40c5829d1546 0xa762f9860d1746 0x6140048e1905f9) (w 0x356c72b408f811e 0xba20c2c0091052 0x61435e87a306e2 0x166c5fd823f00d2))) (q (q (w 0x17ac1d581f90592 0x16b4736848d0806 0x23c551841f085e 0x2e8c536829d1b32) (w 0x17dc2f9860d08ce 0x62c60d8053091e 0xe9c5d4408f8012 0x3102047c053011e)) (q (w 0x4a4255418b9296 0x225440f429d8012 0xba600488211056 0x212439e8d091889) (w 0xc8e0c58ad685fb 0xbf600482fd18ca 0x21a43a28253017d 0x319462240bf85fa)))))) (q (q (q (q (q (w 0x20c441c873b1076 0x62c35a40bf817e 0x1e9c35e83d306be 0x366460d87a30d22) (w 0x2fe17480bf027a 0xba641081390e71 0x211c39e8d090e2d 0x27cc3a342fd9092)) (q (w 0xdd638783518272 0xdd21bfc1390e75 0x4e43a243758316 0x31941bf83750713) (w 0x308a1bac2e905fa 0x1e9c35e83d30316 0x36643cf87a30d22 0x2fc0948c1b06ea))) (q (q (w 0x123c2f98467083e 0xc8a047c053011e 0x2ba433b40bf8012 0x366460d87988317) (w 0x4e405f4323827a 0x107c19140bf87aa 0x119c05f87350bee 0x200c3fb87f9091e)) (q (w 0x23c02987fb0be6 0x2435740538bee 0x37c3b9408f894e 0xc8e1b880bf8012) (w 0x1d9a1bac0090e21 0x2452a439d826e 0xfd602f865a87bb 0x15b403481d90d99)))) (q (q (q (w 0x246fd88290c1e 0x4fc475443f80a6 0x2452b444797da 0x2dcc1d580da889b) (w 0x111c573843e81b7 0x1cb221fc053104a 0xdc40ec80bf1bd2 0x2da4354898e88af)) (q (w 0x2422b87870e8a 0xc8e0ec832288af 0x1cec22ec1d91bd1 0x51422b847f9072) (w 0x119c2088c990252 0x14c65c8069087e 0x1c3442944578012 0x115c22388350903))) (q (q (w 0x14c573843f08ce 0x1ce42518902887f 0x208c09d813d0eb6 0x183a22bc0091016) (w 0x943cf448380a6 0xeb451f8d990146 0x123c217848d074e 0x123224dc23f083e)) (q (w 0x120a251c3370672 0x119c22b82b90936 0x2084247857d0b42 0x32e4034881f087e) (w 0x61222bc00900a6 0x39b430785690936 0x1a422b812905d2 0x10fc20f80531972))))) (q (q (q (q (w 0x1c343a241858012 0x11fc08dc11b048a 0x10fc2478467027a 0x14c65c8069030a) (w 0x9404242e98012 0x2408d806888af 0x46c3cd80a28237 0x15a465c82b9047e)) (q (w 0x366460d87a28237 0x20e40ec8de90e76 0x12341d383ad0236 0x119c1748483085e) (w 0x10fc20f84a3091e 0x14c65c8069030a 0xe24423411b8012 0xe6c705895885d3))) (q (q (w 0x181c16485bb0bd6 0xe2633e870f064a 0x36643b38c4b0d79 0x1c3442382e9026e) (w 0x10fc20f848f08ce 0xe220c2c11b030a 0x8fc130825f112e 0x15a43cd43898012)) (q (w 0xeb41c4860f0146 0x39b4217848d074e 0x4a40c2883106fe 0x128c24784670236) (w 0x46e029843f083e 0xf5402f8c790955 0x173456a41858012 0x1d7c099873c8713)))) (q (q (q (w 0x3a422b443f88c2 0x115e0948121024a 0x46e08d85670905 0x2ea2230c0090cb1) (w 0x1ef223fcb730756 0x6dc4234483874e 0x22220dbc0091042 0x2af224dc3a70756)) (q (w 0xdd43c344cb8a32 0x94c3a245058f12 0x14860048b348a0f 0x2e3a29ac91700d1) (w 0x21b429ccbed06ae 0x214c3d9885110d2 0x3924282832f06e2 0x253c48c80df08a2))) (q (q (w 0x182c546844d0d0e 0xd522a8c00908ce 0x155665081ab1cba 0x494090802516e9) (w 0x15422c3c555027e 0x2a4c1b745518236 0x46c23385510b5b 0xd4417445518012)) (q (w 0x246417e8c6515da 0x2e3a174c009151a 0x1ecc434886d0932 0x1c3430484d3108e) (w 0x24644718e491bee 0x182c54687270d0e 0x43460d42fd8012 0x119c17e435186aa)))))))) (q (q (q (q (q (w 0x46c23385510b5a 0x37c22642fd8012 0xf4c4558ac08933 0x14e43bd45518012) (w 0x2a3424c86871232 0x202c41184670c16 0x20bc00488250f3a 0xe641da45399056)) (q (w 0xc9410186e3072a 0x107c2c387ef05a2 0xd5c2a585c516e6 0x1e245f686090c0e) (w 0x14e429188571032 0x1a1c233849905fa 0x1a8c54689190c16 0x24179811b0e4e))) (q (q (w 0x1dd40c689908b6b 0x171c2c384e309ce 0x13e407180e10aae 0x11343048607083e) (w 0xbf406d8b8b0f0a 0x182c34384670932 0x1c8c3658a8d1232 0x38600485b505e6)) (q (w 0x1ebc5f6835716bd 0x2b2a071c84f102a 0x21ec30d86c50982 0x134c5c580e309f2) (w 0x171c2e28b730aae 0x119c30486070a96 0x182c34385230b42 0x1c8c3658a8d1232)))) (q (q (q (w 0x3842da82fd0012 0x38e20084b681c3 0x389c6b84587827e 0x2c0402e8325036a) (w 0x161c3a5825307ae 0x113430486070aae 0x2174438878d17da 0x38442f87bf103a)) (q (w 0x1a1c48c86a30dce 0x2a3439388970932 0x46c29c84670c16 0x3640d5405d8012) (w 0x174251847f089a 0xda02ec2fd08ce 0x155c2e381670c9a 0x1824303833307a2))) (q (q (w 0x24643518b8b171e 0x182c54687270d0e 0x20cc406852308ce 0x20ec004881f0f42) (w 0x17408d82fd107e 0x198c28985e680bb 0x21a2070c4890916 0x19435e42fd8e1a)) (q (w 0xbf42a68353023e 0x2464304841f027a 0x3841748009151a 0x392428286070b76) (w 0x2a3424c80d91232 0x17408d8467089a 0x136c5f640e18012 0x2dcc1a480db08fe))))) (q (q (w 0x2b7450840e181c2 0x198c2338ca105d3 0xd9c663832685fb 0x16ec2f585e70592) (w 0x246430586870c0e 0xbf45f68009151a 0x2a3448c84670cc6 0x246417442fd8012)) (w 0x123419f8009151a 0xbf42518467085e 0x38608d805d01c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,95),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,24846642993039092099235815724867576661325478240270),(15,126455515504777),(20,75566645434563580439142602),(21,1080987069898670224),(27,827043686533885362014318616652),(41,1130537111965614286),(42,74962256289190918019096670),(45,1126002722589589651),(46,9150679556780054921275),(51,74961887142613322434355294),(52,11677712430),(54,788223404620783751),(55,125359158288584),(70,1008923428546789520),(71,481935743771074586),(84,1026944424797077664),(89,75566719235055617733378182),(90,7822140148965404983432),(95,3394610777814538207261),(98,13892796551),(99,123707608670347),(101,413),(107,557128634464950065476003823750),(109,73450914551756390441533596),(110,85772108693537),(112,8966113035201083564091),(113,123708548317329),(132,85771570913305),(141,8966203108843704664123),(142,84672664182926),(151,136904298659993),(168,80273610948643),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(189,194621209362531),(192,8264929563477825224847),(193,11807033223588974174240),(194,29319845682389375690997777),(197,1562849679971188762),(199,10846928735012546469894),(200,10847144907794660253719),(202,1130531065322496166),(209,819750800968704134),(210,1094498417932353582),(211,1035927981128999046),(212,1035927981531652230),(213,126457663258778),(217,1504286944245973071),(219,70730425516595134570651674),(220,1026944424931369117),(223,8892402628897749311664),(224,1071984816164249742),(228,900821639964467334),(229,1071983720075288745),(230,128103306305670),(231,8560118009301033877543),(237,247605539200129040543652315146),(238,10994736874783114616842),(249,837765199746654346),(250,1053944579064430763),(251,1053937981860438154),(252,1053944578930204810),(254,6789226075725338370219),(255,10335953035),(256,25942769225122153660684405521057138665577108447258),(258,1053963823470985419),(277,8818385942080457679023),(278,13892968608),(280,9150679566673579008175),(292,458784),(300,8781474434036165386382),(307,131953275027600),(308,614090803816416128954730102918),(316,11289668611578937106450),(317,36272091640008663909163026),(318,63778922627104),(321,1121529913046163637),(325,1094477525801844870),(326,1121529913650102451),(327,1089971177462849682),(328,599232499111769452597506064552),(332,819741454247182390),(334,1585355586030764112),(336,12685074613),(337,8781713142956679372847),(338,1103507265045233832),(342,1121523863249158325),(343,130307833176236),(348,393248),(353,100617259786279),(374,136351858475160),(375,1441182670238515217),(387,5756041752418271371281),(397,1080966725309087856),(398,436900844592824345),(400,770141927713800206),(401,32342160285471893740707869),(406,4169446095850024706065),(410,13892845713),(419,1040456872476926156),(424,8486497682687163343003),(431,12987016787981905813536),(437,1085494518957400233),(439,14020606488587319083098),(441,842258351731556380),(442,7584178268),(445,8892402627796627038377),(446,75566756128543770051977386),(447,981863890114265121),(449,126457662742662),(452,1121529914053157045),(454,14698537099),(457,1630361895557636173),(461,136351656902713),(462,1053925882802741281),(464,616566986126455306714852278446),(478,1026944423991804107),(479,1026944423521681565),(481,544999333834850360),(492,216198623455920160),(494,53332488683552),(495,69520097640890996618215539),(497,9150593952648576835612),(501,1026937277300465809),(503,132506856317129),(504,3514641),(506,232756908816962640674497576977),(509,1026944424327389329),(510,1085492868750647441),(513,9187564047073665196177),(515,8265136755452319170704),(517,71939720181063231424790694),(518,8781704123665549222057),(528,619041052373507220360624717962),(533,9224430485583491883162),(543,123155504037921),(547,1085492869623160989),(548,297135835857880420980431011864),(550,6174760986),(551,9187564047074940698790),(555,927837191287210017),(557,136904767668256),(558,3947959048583153713169),(560,463901001343385614),(575,73450914551758039910400206),(576,1053968213060837455),(577,1085498366912733360),(578,1071971074416402571),(579,15772475611),(583,123160135155868),(584,13892845707),(587,7785422939),(588,50583642267677),(589,614091105937186065674684440776),(591,297137347494716228791800496162),(592,120408805433478),(593,123160135155913),(594,8781708649257690849419),(595,12765628834750780792858),(602,132506252443793),(604,53332421574681),(607,194620672491619),(608,194621209395299),(609,16242262243),(611,15705358563),(612,16242229475),(613,136905372393641),(629,75264561576132711257112776),(632,16242204839),(633,544998783004901408),(639,74960226922158432969752718),(640,6368958896100904042723409526079528),(643,1053921485226065969),(644,1121530463808970936),(645,891353100192605840606174502952),(647,1085496168560591049),(654,1080992019110232232),(655,614091106047884545611942690984),(656,508965587939713103),(666,137454456389678),(680,4464621031425986756687),(682,69521389070619738115375250),(684,277331515939561726010775109666),(687,75264524673627467636146349),(688,131957302050988),(689,1080992019110232231),(690,75566719235055623102365866),(711,932341339932147846),(724,8929260061856581927046),(726,8855491117546465886298),(727,71939720181062681064857742),(735,549957784193497929607120731413282958934050),(736,75567051303474945685110936),(740,13724918087124272185396),(745,9224489063168194543794),(747,136904567079064),(752,299616551934922590019721297952),(753,1094507215904841937),(773,3539038),(776,14351864145614343323654),(777,1085498363892015185),(778,16778911919),(779,14942159955973048975366),(780,14315123789751604543522),(781,15089887040847405711394),(782,1053941280395296874),(783,127008895566028),(784,1026944424931451080),(785,2842939),(786,3547451),(787,486440442977280074),(788,15101296793),(790,1058448728514674830),(791,3186971),(792,3318043),(794,3514653),(795,3547421),(796,14499591230488700059682),(797,14647165183078376472610),(798,14794739135668052885538),(799,111230030769542853118722102),(800,3187043),(801,15973703867),(802,3285287),(804,63779392733278),(805,10738679823),(809,75564763609923296657752198),(810,1414162722278776874),(811,1657386792460615728),(814,3547439),(815,282280554095039643588122443794),(817,2040037),(818,14942313105852063088706),(819,3383607),(820,1693419988063158328),(821,3449143),(822,3547447),(823,9224444022770115649611),(824,16711614569),(825,8412728729037641613469),(827,1927641249788198938),(829,80273610948675),(835,3547457),(836,80273610948709),(837,9150283194377475915866),(838,1035908187906162790),(839,1089951383434608754),(840,1080944184179867760),(841,15052993570294320398402),(842,132506252443855),(843,569514986882342018429739950214),(844,702641815480746012),(846,136905506611381),(848,3481935),(849,3514703),(851,15100756121),(853,16779190479),(854,3468402267056195059726),(857,1116972981198831736),(860,8486326528306452783238),(861,34156139337732942140399648),(862,1053922586415644778),(864,130875001416192445123092506),(867,15772278971),(869,3449191),(870,51681006272538),(874,1058466873409495179),(875,3383659),(876,3416427),(877,16710967353),(880,1085498366039531625),(881,277331515939597768003812868140),(882,136355885326525),(884,508965587939622960),(885,72845824222942796591726682),(886,129204361674891),(887,1099011914909311159),(888,75264561576132711257186504),(890,3416435),(891,3449203),(892,73148498426729119146459279),(894,297140974714950986839901093940),(899,299616551934922587820161171488),(900,614091106047884545614090428616),(901,13577312603838975057999),(902,58830046847055),(907,508965587939622929),(910,126456119541907),(911,109962371203209),(913,3440734),(914,3473502),(915,3506270),(916,1414180314733232157),(919,133053390708902),(920,8966153550553756844166),(936,684627416971264024),(952,133603012305043),(953,28413151371721600143802394),(967,72846340961487379959759016),(968,9224489063168194584754),(970,819735405792378934),(972,837749804301860922),(975,927821796849270862),(977,981864992377716826),(979,1008886590141939808),(981,100617260490887),(982,125903880405126),(984,1026919683100868776),(986,1441283833832013856),(992,175929980878873),(998,916150591401302634678472015922),(999,75264524655621865488376012),(1001,15089945614031377539106),(1083,1504264404458922058),(1084,196819561537603),(1086,1071970524325290126),(1087,74962366776000577105117318),(1089,9150621011627119288416),(1090,436900847008833565),(1091,74961887142624318423048286),(1093,9150666047626010296409),(1094,3449209),(1097,3383599),(1099,3383390),(1100,11745304721),(1101,614090802635468652944766500896),(1102,436900846807679008),(1103,3383611),(1104,1058466873409659027),(1106,594245071879327059109264850984),(1107,3481959),(1108,517972787932676134),(1110,544992735825428536),(1111,12282380345),(1114,1441214006924009504),(1115,8855419025868775497821),(1116,85218460139611),(1117,12282380327),(1118,11142315338119512449038),(1119,111225640025567413313937456),(1120,1020099166546597750554042433568),(1122,15100682382),(1123,1396182408629731366),(1124,71939720181062681064751242),(1125,940939013525322888380315820058),(1126,1094504467595583658),(1127,8892366596800853450886),(1129,2629947),(1130,1044962122311065775),(1131,136905372786872),(1132,15772377263),(1133,3121505),(1134,132506252337312),(1135,819733752497750062),(1137,3514721),(1138,2892097),(1139,11843246596168608251936),(1140,481935193277063182),(1141,132506252288160),(1142,3121473),(1144,3383643),(1145,2892123),(1146,3416379),(1147,3121499),(1148,3579091739247529820192),(1149,837755852756664378),(1150,27649245216),(1151,3481903),(1156,15369437304),(1160,13892796555),(1161,3800452647788931833870),(1162,127005875388591),(1163,16779108527),(1164,3416445),(1166,1117015865104793657),(1168,113812004143243),(1169,1071970522580246698),(1171,96218006110347),(1172,12550668435),(1173,1126033512875180210),(1174,137455262802098),(1175,9224466514380846096518),(1176,229255959961650),(1177,3579091739248066691104),(1178,100615112966278),(1179,102814740168794),(1180,11745312907),(1181,12550791307),(1182,1126033512673747122),(1183,1062978718233223343),(1184,13892968602),(1185,1116995522328051832),(1186,216198623187435534),(1187,14698152083),(1188,8929260079450311245958),(1189,3383631),(1190,2892111),(1191,3416411),(1193,6308626464),(1194,1612355194636263462),(1196,9150404814659709632569),(1197,8634085096041432768608),(1198,8781492448984833335435),(1199,21476286496),(1200,75264598469620858676224200),(1201,126455515512999),(1202,74962293218737005958398120),(1203,16711983288),(1204,102816686727315),(1205,3481969),(1206,123159933321309),(1207,9224444022772263788717),(1208,131957301846188),(1209,423364756406353958),(1212,4462655056206179551408873255616652),(1213,10537353369),(1216,63777848885280),(1218,21542895708),(1219,130307833036972),(1220,1126002723596443802),(1223,175925014822929),(1225,837748151007264784),(1226,842258352066740240),(1227,114859759865095311749513248),(1228,11142315338119445266446),(1233,1558298803491651610),(1235,123160135041180),(1236,136349642858551),(1239,9150639005139001606187),(1240,1558296054712623130),(1241,12986944728738331623453),(1243,9224457533572756381866),(1244,1085492868750647503),(1245,1657386792527921199),(1246,203421664616563),(1247,1612345298024587311),(1248,11437499272096421175334),(1249,13892845703),(1250,9224444022773874122891),(1251,9224444022773874024587),(1252,11806461172968749006865),(1254,15100747918),(1256,1666395090622832695),(1257,3481963),(1258,1071960626908471438),(1259,1071952929991499918),(1260,1414193508872806426),(1261,51681006338090),(1262,1089970077414260850),(1263,837768498281513018),(1264,120409074057386),(1265,208914994782253),(1266,16175161531),(1267,11745362055),(1268,55012618834602977764950150),(1269,71939498793112749145948328),(1270,8781442908838840983698),(1271,131953073455153),(1272,131951059410991),(1273,208914793455708),(1276,114363102478511),(1277,231454915969074),(1278,1080963428250878096),(1279,614091106047893552814687387848),(1280,981886983818403978),(1282,842258351462817825),(1283,15101198493),(1284,12282282035),(1285,136351858401432),(1286,125359158296776),(1288,9187577558973267345608),(1290,1080987619922919581),(1291,1914089222441615402),(1292,8781713157805590528187),(1293,102814606057617),(1294,1035928531555958918),(1296,53332421574688),(1297,2028404386284037923462673126735878),(1298,1053937981860438171),(1300,15101239456),(1302,1085492869623087313),(1303,136905439903956),(1304,87971266175115),(1307,133603213631654),(1308,15101173920),(1309,8966176068551893532811),(1310,1094477526070542490),(1315,123705394077838),(1316,123705394077835),(1317,1058449279075877039),(1318,1085496717980950733),(1319,123707608735891),(1321,544998783139381304),(1324,8929260079450714202286),(1325,6510305354),(1326,9224214308953087246490),(1327,1126020315983863986),(1328,1630365194696540234),(1329,11275534473),(1330,12416385161),(1331,9187564047074940551344),(1332,1085464278964977830),(1333,7626978365444732941555844298047513),(1335,1085495067303846033),(1336,1094500068877803727),(1339,8892402628897749205164),(1340,932341341543014542),(1341,1071971074416271499),(1342,10268844174),(1343,13577312604388663763017),(1344,120407261945998),(1345,1067478470241165512),(1346,11476877451),(1348,12987052816778052313120),(1349,106389936675054052161355801),(1350,3407966),(1351,436900846807285789),(1352,75566497644411818020651146),(1353,3121246),(1354,63778922938460),(1355,27649802348),(1356,16309403883),(1357,16309379279),(1358,59379802374192),(1359,1261601),(1360,8966176068551625236614),(1361,75264524655623515829674192),(1362,51681006338074),(1363,423370803921633306),(1364,12550561934),(1365,29058596896),(1366,10335928353),(1367,436900847076179993),(1368,8781708645408662216839),(1369,75264524642039040674856992),(1370,1126028562253856915),(1371,16779141351),(1372,133605965267144),(1373,12349530247),(1375,981863890114289680),(1377,508965588745044048),(1378,4464634545523806421080),(1379,15906644173),(1381,1612355194636263522),(1382,100617193595046),(1384,16309379303),(1385,62128715587616),(1386,136905574195431),(1388,62870046267194771252543623),(1389,1121528814205984976),(1390,25503375452),(1391,175925618778137),(1392,175929980854297),(1393,16309428459),(1394,36574175444404037701009440),(1395,16779190507),(1396,3514715),(1398,436900847076114464),(1399,133603213639863),(1401,1013423729169260689),(1402,986391685037768843),(1403,1085496168560730313),(1405,12349530259),(1406,11806425144171730042905),(1407,15101173963),(1408,1657386792259280913),(1410,16779190503),(1411,11806992663152230514720),(1412,508965588073840688),(1413,8892402628897749467340),(1414,8486331036854822174854),(1415,1657386792527724561),(1416,24831221795),(1417,3984920108318981578781),(1418,12281389107),(1419,1121529914053157077),(1421,9224453029423641903278),(1422,59379802308640),(1423,136905573933257),(1424,1860048775021191242),(1425,1053937981860438159),(1427,3984933620767533563933),(1428,8117414157133615824923),(1429,113810192154769),(1430,981886983818403975),(1431,145657470096019569166547312004427082432546),(1432,1630397080600928354),(1435,6308692000),(1436,74962182403131582148640877),(1438,1089973376687325330),(1440,100617260753031),(1441,1878052727834763290),(1442,66528171769948),(1446,75566719235055623102767306),(1447,8855495625552529318092),(1448,6530692400876118867997),(1450,203426093752418),(1451,2434166482744992868098160277864488),(1452,10738606215),(1454,1117027411990864050),(1458,16711614581),(1459,1711543796972093472),(1460,12765570287955624812573),(1461,1558297154224087069),(1462,87971467518094),(1463,4169432579003828797472),(1464,2434178864865468816020628893401122),(1469,619043166554678859631886024850),(1470,175928370462745),(1471,75566792792319196128297106),(1472,9224218816400803995787),(1473,226503153811488),(1474,208915330392156),(1475,1040428282691272873),(1476,932346290217803914),(1478,8043708236831950323793),(1479,7708107967586952862389626926022690),(1480,5071191731404422082588666576322699),(1481,15101141152),(1482,1071985917890781323),(1483,747786511497275891038583717902),(1484,21476352032),(1485,136904768422005),(1486,136904767873081),(1487,2150183021712667094620374800023562),(1488,16175161563),(1489,132507124932816),(1491,10537353361),(1493,1089998115900416135),(1494,136905574121529),(1495,1414189110826254383),(1496,1121529363693338845),(1497,9187568552323835527389),(1498,175934277034016),(1499,136905439977673),(1500,9224466514930870706330),(1501,136904701304985),(1502,9224462037722743783594),(1504,136905439715529),(1505,270363),(1506,8892402600856377434251),(1507,436899197539975200),(1508,134705476894920),(1509,15772377295),(1510,102816619479187),(1511,196828218581030),(1513,134706416484541),(1514,1310747),(1515,136904701305001),(1516,75566829690313690879967366),(1517,797232803033186448),(1518,436899197003104288),(1519,299615645683329272013247643682),(1521,9224430485583491711115),(1522,9150679564471803920518),(1523,175929981050912),(1524,1711543786435682336),(1525,14315123789751940145186),(1526,1026944424931295389),(1527,1026944424058880157),(1528,133606837903547),(1529,175925417476121),(1530,14905419600110645796898),(1531,1126002723327918234),(1532,8781442908838572466311),(1533,132502896590993),(1534,1058449279075868826),(1535,436899196935987217),(1536,15100780686),(1537,72846562331414117410455694),(1538,8892402596458196713614),(1539,69520872399639044158505094),(1540,1126020867820175507),(1541,8781695141208057569449),(1542,1085496716772638891),(1543,123705595478158),(1544,123707608768654),(1545,29319919527921814285664288),(1546,842273196279382070),(1547,71032730812578761746538634),(1548,1049465169229701254),(1549,1310855),(1550,1085496714558021774),(1551,1085463729074913426),(1552,11585037213481465929757),(1556,127005942538415),(1558,8781438389294415822982),(1559,103915862720668),(1562,136901480038553),(1564,981868288160776225),(1566,68010120971493781082849418),(1567,6899802943079897415704),(1568,1504261105521393743),(1570,508965587133923345),(1571,70428415436174596618125454),(1573,10268844167),(1574,71937949244090909535092874),(1575,175925081907217),(1577,119857237205085),(1578,75566645218362758362513550),(1579,131957301944492),(1580,990912328102273178),(1581,120407261847691),(1583,1360149213027319846),(1584,15772115119),(1585,833262149740863630),(1586,1080977169931051089),(1587,1008891537675518010),(1589,1441218403963764753),(1591,9150566928848098377817),(1592,1035951624118976646),(1593,75264524673636264870224048),(1594,12987016787981838319633),(1595,8265123232005697019962),(1597,9224457533571481575594),(1598,10738704531),(1599,96217066496016),(1600,11745312903),(1601,120409074032811),(1602,137450698924186),(1603,125358218772627),(1604,100615113023631),(1606,1261703),(1607,7600842269375557877894),(1612,1013429777154179228),(1613,8486321992267675230262),(1614,1071959527396786318),(1615,75566645434563579969233071),(1616,121510666248348),(1617,1013429776415981724),(1618,15100157985),(1619,1071983716719779975),(1620,15100805213),(1621,9187564047075141615785),(1622,8781713157805858963626),(1623,75264561576132708304085172),(1624,1121528814205984944),(1625,74962293209714411527602344),(1626,53332488683545),(1627,1085492869623152852),(1628,16779190447),(1629,100948885029553636389298190),(1630,16442441820),(1631,8929260079450714390728),(1632,9187550532427431927977),(1633,436899197003104285),(1634,16443195571),(1635,15101198369),(1636,8855450586257318068368),(1637,128108541362310),(1638,120407731691654),(1639,1103483076057931942),(1640,70729798237272470224715911),(1641,1071953480082833547),(1642,589328374371474593181169139854),(1644,102816619282566),(1646,1026944424931451089),(1647,8929061901823173083271),(1648,8781492453383416971439),(1649,8855364996965891448886),(1650,123709756276893),(1651,13208386729564038815782),(1652,619041959399953863654402900110),(1653,15637856423),(1654,7600761199081552486428),(1655,71939831077705953421156518),(1656,8781442908837834277003),(1657,981899631557959818),(1658,9224444022774075965646),(1659,132507124932784),(1660,614091105974070521880817033383),(1661,101167351988371),(1662,96218006134923),(1663,16309403867),(1664,1080987619922919568),(1665,619041959436878880846095171756),(1667,828762948495360138),(1668,8265069165717538734161),(1669,15100928145),(1670,136904768413877),(1671,4827778040735130712100415426609286),(1672,1116991675178483832),(1673,13355924648408021327914),(1674,132506923262127),(1675,8892389086209204658342),(1676,1094478076094898346),(1678,136355684065397),(1679,9150675030637351862389),(1680,124806650757288),(1681,1026919682631073959),(1682,16443654324),(1685,1117012564825276509),(1686,1089990967061004381),(1687,16779141295),(1688,1116992770998689846),(1691,9224358427989453955226),(1692,13872496542763753201720),(1693,133603213631623),(1695,15772475579),(1696,13577853039091116277777),(1697,12349530272),(1698,136903225057464),(1699,75566719235055623102406826),(1700,1040432681274720431),(1701,11437499272096421175318),(1702,1121521114201645228),(1703,50033081270286),(1704,810742502202212376),(1705,4169446095848414093329),(1706,117108727029896),(1707,1026919682631098536),(1708,927840490828922958),(1709,8486430115490425069607),(1710,8265123242997524987979),(1711,75264524642109965081100456),(1712,8633913996085943459883),(1713,1008905284121591904),(1714,810742502202146832),(1715,1035926881885814886),(1716,9150620988537844391975),(1718,175929444130848),(1719,94911671576630320557309996),(1722,932345186075099190),(1723,544987235649716256),(1724,842274297670393994),(1725,15101198489),(1726,4169446097500835807249),(1727,14942313113000029519938),(1730,2434178864865948503441732438204450),(1731,15052993577442286829634),(1732,75264561576121164908560528),(1734,15100780698),(1735,15101026461),(1736,96218006110353),(1737,1914089222441812010),(1738,8781582520977380950155),(1739,8781582524825738797191),(1740,10537279627),(1743,616566986126455307264943587499),(1744,508965588342390826),(1745,21476286520),(1746,1558298803491528733),(1747,123708950970513),(1748,1026944420837302417),(1749,132506252337305),(1750,75264598474125008059506897),(1751,1026944424326987921),(1752,1049465169229701263),(1753,932341341542989959),(1754,203426093752370),(1755,3579091738697773875229),(1756,108211921663782136115421222),(1757,208914994700379),(1758,481936841134981167),(1759,132506251952273),(1760,11142099159290017587238),(1761,1085497268340654256),(1762,8892402629995650211985),(1763,9224444022772263690413),(1765,101167352111273),(1766,123709823328401),(1768,1117012562409168989),(1769,4237277715955412646778460564567175162835099682),(1771,1441182120080048145),(1772,66497856824778177679360139),(1773,1121528813870096557),(1774,1026944420635943057),(1776,7140022264638931450027755482890272),(1777,819738704729284624),(1778,8781438404139701903502),(1779,8892357563211104788625),(1780,355810211904356369),(1781,1116992772810154000),(1782,11807033199946923106336),(1783,828762946549137542),(1784,423369154452783121),(1785,34155733486838174024327200),(1786,2028448957264014187371642673815586),(1788,55011437891658052736041007),(1789,8043708243427744768027),(1791,206716307021912),(1792,96725208226775977787916302),(1793,64079857652130375701569682),(1794,819734300642910255),(1795,136905372401833),(1796,133602945179801),(1798,2434178864865653283477311055216692),(1799,4464621024276342235168),(1800,517965638153986074),(1801,85771571437601),(1802,995412626375909512),(1803,1080992567254687822),(1804,1117005969499996217),(1805,810742502202245148),(1806,86321931624587),(1807,53332622573597),(1809,1053962166686457949),(1810,9187573055923462537397),(1812,1026919682966642856),(1814,9150639005135377129515),(1815,777501306706093033125370069039),(1816,8855491099955487432747),(1817,1080947480969617441),(1818,981883686357368922),(1819,9150512885652569923662),(1820,4169401061505166336032),(1821,9150422813660022513722),(1822,5608458783281008812048),(1824,927827291655610446),(1825,1080949679992873053),(1826,8929151952371149709393),(1828,14020606488586513776718),(1829,16309379247),(1832,1089997566144602286),(1833,4464621029226762141752),(1834,72846562335929811732889769),(1836,13577312603838504894481),(1837,619041959399944847105205551238),(1840,7600761199081552584785),(1841,8855139796093801996316),(1843,1094475876803018909),(1844,1040432681274458250),(1846,100616052555921),(1847,100615716946054),(1849,100616052646033),(1850,9150512881256066572303),(1852,842273746840723611),(1853,1067478468093370536),(1854,1053939631262097546),(1855,1053965465691201632),(1856,1040432681274572938),(1857,8264848490437457002592),(1859,981886983817895994),(1860,74962330049164858022953054),(1861,619042563973584676605262274730),(1862,842273747645841542),(1863,74962256293718160435437736),(1864,73148867537270222405910672),(1866,584378731421040985658298343599),(1867,7707602885632002750736850020007970),(1868,981886984086847634),(1869,1026944424125661329),(1871,15975362285431414972430),(1872,1040432129773887634),(1874,1711434386572533789),(1880,8855495627750747005067),(1881,8486344547653704114310),(1882,66528171794523),(1883,788210208736026657),(1884,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4a174c34917d9 0xbf62aa8bed027e 0x28421a8c3510355 0x23dc25345058cc6) (w 0x91c29a451393e6 0x1a1c00481290652 0x36c64c836f0e36 0x10bc174883b08ce)) (q (w 0x38441a811b00a6 0xd4c70e87a28a6b 0x1cec1af8c39083e 0x1ba438c825311c6) (w 0x11fc1e9836f1072 0x119c29a848f1062 0x38408d883b103e 0x328465e85048a6b))) (q (q (w 0x17429a811b08ce 0x94c4a945398012 0x24094814b0e76 0x16ec4c283248b0f) (w 0x1cec2f382c904a6 0x12dc1fd83671a8a 0x14e42448bed0b0e 0x20ec41a805d08ce)) (q (w 0x2bb202ec0e10236 0x9456c43678012 0x4a41bf8c3906aa 0x12341d383ad06ce) (w 0x128c29a8467085e 0x207c02e883107a6 0x17608d80e11076 0x2122070c0531609)))) (q (q (q (w 0xf4c41d411b9cfe 0x13e4580437f903e 0x13e60a684b68913 0x2a2c3b345358802) (w 0x1c34471884710da 0x119c29cc0090e4e 0x1d746378aae8b0f 0x211a2dac0091062)) (q (w 0x16d42c3870d073a 0x36943bd439d88ce 0x97411d4587903e 0x171605b80ce8b6b) (w 0x1d6a2e3c2470649 0x120441245cf996a 0x17461cd832a8903 0x21b43a289c90fd9))) (q (q (w 0x240348b070e1a 0x4a43058687028a 0x1c34401462b8012 0x2d72319c4670fee) (w 0x18ac326c6ef050e 0x2c1426389ff0ada 0xeac1d3833f08ce 0x123c2498c990c66)) (q (w 0x10bc029805d1942 0x200c29088048c57 0xe6c59b46598fee 0x19e6094865b8012) (w 0x107c1a9892f10fd 0x17432c8c990cf2 0x19e6247805308ce 0x4b43a880c70e55))))) (q (q (q (q (w 0x292408440c78256 0x31c3a6869901fa 0x49403580dc818f 0x19e2063c929018e) (w 0x8c432d41098c56 0x3264094860f0af6 0x18ac32c848f0212 0x426233805300ba)) (q (w 0xc6c35e85130f3d 0x48401280d901fa 0x8c60a18a4f139a 0x144e0048a931c91) (w 0x119c32c82310211 0x10bc315848f00ba 0x33d424d8a0c8213 0xbf2118c0530ace))) (q (q (w 0x123c20f805d0ffe 0xb44555449b81b6 0x42233cc60b0c57 0x1a1c2e8449b8936) (w 0x1cc22e8c0090c16 0x1744340ca37004e 0x4a40a1814513e2 0xeac1d1893f034a)) (q (w 0x8c42478ca10926 0x42406d842f0936 0x123c2178c991942 0x193433c87e28213) (w 0x14c58284c7085e 0x42441f805d0ff2 0x10bc64c449b8012 0x123c24d81290cf3)))) (q (q (q (w 0x1aa60048a8c8937 0x1d744e689950241 0x16b2357c12b025a 0x2408484670936) (w 0x240948ad28937 0x1b243578ad28d93 0xeac1d1893f034a 0x8c4217883b0926)) (q (w 0x1fe43be849b01b6 0x123c650805d0212 0x2e642f541098012 0x126e3878b668463) (w 0x1ac447886af8d0e 0x1fdc401837108a2 0x2972364c0090ff2 0x17042d986cf9172))) (q (q (w 0x2426382830286 0x1d722e0c4111932 0x1cec193814d059e 0x254c44b82450cfa) (w 0x326409485c10fc6 0x2465c81a50822 0x2a8c3648cb90d02 0x32640948663145a)) (q (w 0x424233805d0822 0x1706650848f00a6 0x1cd4364c3d70e2d 0x1b4e3fb8803100a) (w 0x1f8439c82cf0659 0x1dec414882b0eb6 0x21a46a085e6865b 0x181c1b885bb0e8a)))))) (q (q (q (q (q (w 0x23c448c896b08a2 0xca433e867f0d06 0x4a419689f10012 0x1bce4978934865b) (w 0x107c1a986d3065a 0x245c0d28143028a 0x1704650805d08ce 0xcb6029848f0212)) (q (w 0x694380c8ed1ad9 0x20e441d891713e6 0x32840298467065a 0xcb609485c1091e) (w 0x240a286cf0da5 0x1b3e28285b30b9a 0x20ec36481450e75 0xcb4367881f1072))) (q (q (w 0x328402e805308ce 0x32642e0848f0212 0x2b9c196c48f085e 0x2b4c41545c180a6) (w 0x62439946cf8012 0x37a41ec86d38e86 0x15521ecc9f10d9e 0x4a40a283d90d02)) (q (w 0x744650848f034a 0x16c429f85470ae6 0x32641d585c10a0a 0x10bc20f806f0926) (w 0x424331832d01b6 0x36e0298ca1091e 0x3952028c07700a1 0x2f62084c56902de)))) (q (q (q (w 0x38dc2e741a59702 0x67c5fc432d9042 0x97c13089de87b3 0x9861458a9084bf) (w 0x28da29fc0090d59 0x3bc0ae41a18342 0x155668c8bb90096 0x111a2e0c70d108d)) (q (w 0x120623380db0902 0x119c4bd839d0659 0x2a344a7845301b2 0x2406d84670902) (w 0x12061b88a5a873b 0xd42223c663088d 0x3841ce84470946 0x2b742dc439d81b6))) (q (q (w 0x246433588c704da 0x1f8c54687230312 0x20fc65c87cb0c9a 0x20dc3fc842f08ce) (w 0x146437545b98012 0xe9c2b685970906 0x2fa46fa45cf8756 0xc745578443087a)) (q (w 0x20cc406875d1872 0x25ea326c0090f42 0x19f4326868181d6 0x1fe454688971232) (w 0x81c2cf464d8012 0x2bbc18b85e5061a 0xa1c37784cb1c6a 0x173c3e5864d0fc6))))) (q (q (q (q (w 0x20c41c783a70756 0x16e41418447091a 0x131c217839d0ff2 0x174029846701c2) (w 0x119c32c40e181b6 0x246433e8b8e840f 0x21a41ceca8d112e 0x205c3d9885110da)) (q (w 0x2fb41ab85130e1a 0x111e004846709ae 0x144e429852110ad 0x91c7078ca51611) (w 0x20bc414882b0fc2 0x144c17445218012 0x245c23380690a42 0x1b942aa45138012))) (q (q (w 0x111c28981a10dde 0x144e0778160888f 0x10fc09b8d990ea1 0xd4c19685c10a72) (w 0x81c223841f0d02 0x36c02e805308ce 0x198c174420781c2 0x1460758050865b)) (q (w 0xa2c077815d0619 0x3302077cb81034a 0x14c48b41a58aee 0x91c1e986e8888f) (w 0x200c40287fb00d2 0x144a290c0090fee 0x16dc1a9830f01e6 0x81c19684470a42)))) (q (q (q (w 0x174070805301b6 0x44409040f388ce 0x36c07985138226 0x195c59086e681e7) (w 0x1a41b8824707a6 0x1fdc40188050ff6 0x239c57e45218012 0x4f43ad812918ca)) (q (w 0x20ac07586810242 0x1c044f945398012 0x208429c87e08b73 0x6842aa45398f92) (w 0xcb423385130a72 0xdc468483f48343 0x2442388490e7a 0x87c16481ce87eb))) (q (q (w 0x1afc343865d0656 0x14541fa8c65053a 0xa2c0e881e51aae 0x4a413389f10062) (w 0x48409e830f0622 0x2403480eb0d02 0xcb429081a10506 0xc61a9833f08ce)) (q (w 0x211c42484570b71 0x10fc00488f88343 0x36644f881a118ca 0x48c59183130516) (w 0xc5c00480690d02 0xc4088811306a6 0x1234233832d0a42 0x128c22380f3085e))))))) (q (q (q (q (q (q (w 0x1740298207065a 0xba2018c0e101b6 0x154441f40f3906a 0x20e423380f31062) (w 0xd4c07740f39076 0x8dc25d8b308343 0x8fc0cb81a50dae 0xdbc3748e350e1e)) (q (w 0x15dc0d08315062e 0x20ec1e988390a9a 0x1aec3408c388343 0xcb441881a10f96) (w 0x20e441d854d01e6 0x119c018881f0ff2 0x38406d805d00a6 0x1746c786328063))) (q (q (w 0x3ac09340f381b6 0x6960758c808343 0x194a028c1eb00a1 0x144089828b1252) (w 0x81407581a501de 0x3cc217848d075a 0x36c029805d0c66 0x38402980311636)) (q (w 0x38423385ac8063 0xe72018c0090062 0x20243fa87fd0f2e 0x119c5738009100a) (w 0x14c3ff8bed06ae 0x14602e803101b6 0x11fc251835101b5 0x14602880e18062)))) (q (q (q (w 0x174a077c0db1b1e 0xc3c18983150a76 0x2a8401281a081e7 0x183c07985b70a8e) (w 0x12341d583a301d6 0xc402880db085e 0x1232028c0ef00a6 0x2ed2077c33f0682)) (q (w 0x23ac63985ef0252 0x3ce2b386630a2e 0x17c09f80e30e69 0x3cc40282471226) (w 0x182c3438d2f00d2 0x200400487dd0fee 0x14c196803100ba 0x363c06d866317da))) (q (q (w 0xbf202ec0db00a2 0x107c06d832d0cc6 0x28ec0ae40e380a2 0x38c2aa8111147a) (w 0x2fb402e841f0696 0xc406d80530cc6 0x6243f7403180a2 0xc4070405190c6)) (q (w 0x14e00487228063 0x1762008145096d 0x212206dc0091aed 0x226a070c7890262) (w 0x60409340e38012 0x14642cb40f38242 0x10bc65f41118ace 0x242f041818062))))) (q (q (q (q (w 0x73e00484ac8343 0x1152102c0090951 0x2422942078012 0x99e0048450843f) (w 0x116214ec0090955 0x2446042fd8012 0xd2e00483b6865b 0xed21a8c0090771)) (q (w 0x241dd436f8012 0xeb60048626873b 0x294a1dac0091265 0x2430543b78012) (w 0xeee00487268773 0xda1fac0090e49 0x2455340378012 0x111e0048b6a8803))) (q (q (w 0x6ca228c0091625 0x2459341b38012 0x11560048ab288a7 0x2272034c00900d1) (w 0x244ed44578012 0x11fe0048b6888b3 0x22a2251c0091585 0x2432444a98012)) (q (w 0x12b600487068957 0x2b1218ec0090639 0x2454a45138012 0x14e60048b448a43) (w 0x1dca29dc0091549 0x246be45518012 0x16b60048da08aab 0x2c222dbc0091b79)))) (q (q (q (w 0x2456945c18012 0x17860048b428b9f 0x25ca2f2c0091b6d 0x24489460b8012) (w 0x18ce00486cc8c4f 0x383a324c0091c3d 0x24708464d8012 0x1ab60048e528cb3)) (q (w 0x32ea366c0091d11 0x244d946d78012 0x1ba60048de08dcb 0x2a3a375c0091159) (w 0x2403347018012 0x1c160048df080cf 0x38e202ac00900a9 0x2457247078012))) (q (q (w 0x1c4e00488848e23 0x221a38cc0091825 0x18840c040098012 0x1c8e11c80688e43) (w 0x166a392c05900be 0x69a2aec55d1b8e 0x188425840238046 0x1cc62ff860e8e4f)) (q (w 0x8e223fc62308fd 0x1dce53486239b62 0x124c0c0856b0905 0xaac6924181996e) (w 0x1a4a3c2cad511ae 0x2a023cbc43d0886 0x27e452c479b827a 0x1a2037c06f085e)))))) (q (q (q (q (q (w 0xc9c164879d9852 0x333c2f547a19ada 0x245c03447af85c2 0x9fe13f82c08f73) (w 0x17bc2f585171791 0xf2c235829c8f7b 0x14761b1851c88d7 0x4623e1c2530e91)) (q (w 0x15b46024217842e 0x1f262b48a668f8b 0x2e9a3e5cadb0426 0x6d424f47d181d6) (w 0x1a1c32e8e008fab 0x484073868e8faf 0x204e70e8c4b0fb7 0x185c0b382cb0649))) (q (q (w 0x5fc0c381d303ae 0x1a1c32e82230442 0x1ac032868e82ff 0x4e44098748830f) (w 0x4dc3b581310f16 0x1dc3e241d38252 0x3f42fd8be28f8b 0x1a1c3878b8e9027)) (q (w 0x206c42c83b90196 0x21bc1ab84670f76 0x4b43c58bed11d6 0x74c425812910b6) (w 0xd5c6c4887286af 0x23ac2458d7b07da 0x216c096878b17da 0x1d240e9884b0252)))) (q (q (q (w 0x212c03289cc86af 0x1fc21f6c35703a6 0x5fc19282230586 0x91c1dc86870cba) (w 0x2b402c87d9100e 0x48444c80a501f2 0x21641f6868f024a 0xd5c62587bb1036)) (q (w 0x32c33e42c38252 0x21ba411c32507db 0x4a41ab82c31b7e 0x1aa2161c1d31096) (w 0x4467843579232 0x74c259884a9067 0x18ca161c1290586 0x36a43c5483783a2))) (q (q (w 0x1dac099812b0e92 0x4a40e9884b0586 0x7b44eb41d390b6 0x76420042c38ae6) (w 0x21ee0808c5890eb 0x287243fc46d04cd 0x17ec21547ab8f56 0x220617282c08857)) (q (w 0xf5414e894d0dad 0x221e73c82c4910b 0xe2a444c5fd1a6d 0x3c68743a38746) (w 0x224660e888f8026 0x250244ac0d9043d 0x9143a5489781b2 0x2276125861a9137))))) (q (q (q (q (w 0x4a4451c0cb1705 0x22ae09987049153 0x1d6a456c6f700a5 0x25ac1fa48b185ba) (w 0x228c4b588be9167 0x11cc24c48b987ea 0x178623985e08933 0x1aa245fc1e31bc9)) (q (w 0x17dc5dc48c19262 0x234650b83f49187 0x4521dfc8eb077d 0xa9c1564115816e) (w 0x23864e983f4855b 0x1534473c0cb152d 0x8e4011823691df 0x23de236835e8047))) (q (q (w 0xfac1e38377068d 0xa3e058828e868f 0x39621bbc46f040d 0x5241df43eb84a6) (w 0x23e635183ba877f 0xc32468c37111a1 0x1822187c30f144a 0x4a415c435786ae)) (q (w 0x19f43818a6a9203 0xf441e686929207 0xf4623c8366879b 0x69a1bbc0df06ed) (w 0xae2482c23d13ae 0x94c15c4907825a 0x24362de85209217 0x12c2487c3ff0c41)))) (q (q (q (w 0x15dc02a49138e42 0x247e16482489237 0x8fc45149258582 0x24ce23987869263) (w 0x202249fc8e10a65 0x7c45bd494d85a2 0x85415749519026 0x100613b840092a7)) (q (w 0x20c53d804b188d 0x20c1708b89024e 0x3064601495782e2 0x25ce041800b090a) (w 0x14f46758c9d03f1 0x25d63078083078e 0x16544bbcceb0475 0x1656041897312ea))) (q (q (w 0x255c2ca8ceb0479 0x16560ba80830a1a 0xcbc198852d102d 0x25ce0398a7c92af) (w 0xd5c302842d0b91 0x2e424bac0cb0e1e 0xb7c71a497d8702 0x269c23242df85c6)) (q (w 0x25fe12b87b085c7 0x21124c1c573193d 0x23b46dd495b92b6 0x15a422748ed8652) (w 0x26162fd89b6889f 0x262e424811b1375 0x1f622a7c54f03b5 0x10c4211498d8b9e)))))))) (q (q (q (q (q (q (q (w 0x342442449918bd6 0x27c415c499598ca 0x267612388a29337 0x211c41083230efd) (w 0xc8e4b687fb1062 0x39b24cfc6631b5d 0x36b43e549a1828a 0xf5c1a849a582ee)) (q (w 0x6f44c48d56934f 0x26ae1708e249313 0x29ea4d6c2e70bdd 0x20ce2bc8833013a) (w 0x26ce4f581930815 0x24aa277c4ef0ac5 0x28f410489891a42 0xa9c0de82870bee))) (q (q (w 0xa1c16082c71186 0x34ec07e815a837b 0xa1c16381bd083e 0xb1e0808888837b) (w 0x222628c856d0b39 0x39ea461c1011901 0x15b45e2492b89b6 0x12962b984a49313)) (q (w 0x248a1b9c0fd06e5 0x17ec4c149238af2 0x79e0f389849307 0x3aca4c2c5fd14bd) (w 0x15c45ca49b5801a 0x273e0738ba69397 0x1f121ecc57707b1 0x159c1be47c583c2)))) (q (q (q (w 0x275e2bb8c0a86fb 0x1572497c00b125d 0x5346d3455d8ace 0x246e2b6891a829b) (w 0x2ec24edcba313fd 0xce44b049df8cc6 0x1ae600686b892c3 0x1bca063c129018d)) (q (w 0x15b43b946f38bee 0x27ae0aa8b9e8ee7 0x25f24fac5fd1569 0x15b42ca497d8ae2) (w 0x27de07e8af48b2b 0x2242130c5f704c1 0x4f46d448918ace 0x2546008895093ff))) (q (q (w 0x1bc2275c66309d5 0x5146d346f18cc6 0xdf62fc837c9407 0x24ba033c5d500cd) (w 0xd044b0492f8bee 0x10862fc842092c3 0xe82443c8871a85 0x17ec4a843a18ad2)) (q (w 0x1be1a2806e92a3 0xf1a0d0c2d30341 0xbea169c87d1506 0x37c3bf487d81b2) (w 0x25961068964941f 0x1d1a277c36309dd 0x17d448b4a1180be 0xf4c2a684529427))))) (q (q (q (q (w 0x285e122873c88a7 0x287e22b8e6107b9 0x3652512ceb90ff5 0xb3c1244a278af2) (w 0x305c4e382c29457 0x1d5c16e88088587 0x68c0dd81089467 0x275c0e38b868213)) (q (w 0x71e5ee873a8347 0x2b320f1c1e30045 0x46c46841bb8376 0x275e4188821108e) (w 0x22e251ac3d506cd 0x25343ee4a3b84a6 0x1fbc1688870929b 0x28fe1688326947b))) (q (q (w 0x71e39e8c65038d 0x25fa520c46d103d 0x17dc30a497f84b6 0x291609e8b589487) (w 0x1182524c2d90655 0xb4c03481d100b2 0x17ec50c89830a92 0xb4e1bc833d0ae2)) (q (w 0x28c050814714c5 0x1dfc096873c828f 0xf4c40245499c26 0x222612d88889433) (w 0x2a02088c55b0221 0xf3c6c34a518276 0x27aa0e7c205039e 0xbe417b803903f6)))) (q (q (q (w 0x8061ac820083f7 0x1c82529c2af0961 0x1a1c1184a5591ba 0xdc41a542318772) (w 0x29660ec882894af 0x2c3a52ec1d90c65 0x37c3194a5f87ae 0x33b42378b8c94c7)) (q (w 0x1d32533c3dd08ae 0x16845db4a6b85ba 0x11cc06f808e94db 0x2fac6e0861894e7) (w 0x118253ac2cb059a 0x33a2541c1d700c2 0x1f22543c5710bf2 0x2df2545ccb10752))) (q (q (w 0xc92546c76d1352 0x16dc305867d0566 0x1d7a547c1d90196 0x1dfa549c74d0262) (w 0x2a5654981370256 0x2a5e40184bd1001 0x301a550cc9b0fd9 0x20c551c23d004e)) (q (w 0x29ee53d8910954b 0x1882553c28b0855 0x3a44bd4aab8a6a 0x15b467c823a955f) (w 0x1636459858c9567 0x182a459c9ef1145 0x212255ec1d1047e 0x3466f4ac18b9e)))))) (q (q (q (q (q (w 0x2b1612989069587 0x3342564c5791b2d 0x15c45584acd8016 0xe1424285449563) (w 0x1ec34b43858ae2 0x3a6c25b45458016 0x14d405446978cc6 0xd9c2c183568153)) (q (w 0x30bc5fe4acf8572 0x2ba41034ad38856 0x5c60b889fc95af 0x22e612388b908ad) (w 0x9241ee85d9092d 0xb5c16d8e9693fb 0x2b663eb83b885b7 0x155c5ef82950b7d))) (q (q (w 0x140c6bf86050a9a 0x1e0428985dd036a 0x11d42de87790ede 0x1bdc065870f0e06) (w 0x110416d429580a6 0x1dbc065870f052a 0xa5623a85bd0ef2 0x12fa16dc3b70f19)) (q (w 0x14c37b85a511de 0x1b0c06587031a72 0xa5416d84411afe 0x1e342de87790f02) (w 0x14e43c642958efe 0x32a214ac29505b7 0x110614a82db0286 0x12cc25fc1290491)))) (q (q (q (w 0xa543c6844114d6 0x150214ac2db08ce 0x39c35942db9d16 0x12c44ca444181d2) (w 0x2c5c30f45038792 0x144e2b48cf71516 0x155e6918d21089d 0x31ea2dfc34d0061)) (q (w 0x3a540f945dd8be6 0xde42ad855d0b36 0xfa42b585f30bba 0x14641bd85ee83e7) (w 0x14662e7869086f7 0x15764ca8c450e79 0x177639d8a730e59 0x364230fc13f18f9))) (q (q (w 0x9c64e46c3828a 0x1b861e486e08edf 0x17cc20f89c50209 0x11b41b34781898a) (w 0x15b44b28772938b 0x25d637f897492cb 0x14bc22c87d30b46 0xfd44e9854d0caa)) (q (w 0x29ae47783b90c4a 0x16224bac7d312e9 0x116453585a31c1a 0x274c4b586550a5e) (w 0x10b41dc862507ea 0x15341ab839711de 0x168c1ad8b2e8b47 0x17042c482cd072e))))) (q (q (q (q (w 0x1a1c1fa896b064a 0xd5c477842d0772 0xd34417435b8a9a 0x16ac351852b06de) (w 0x207434984fb10ce 0x1aa437a83bb10ba 0x15341ab88ef085a 0xe4c25e849e872f)) (q (w 0x274c2c283970666 0x25d43e9835707ea 0x9443df824d0a9a 0x248c417433390ba) (w 0x9dc19984a3079a 0x1f4c4ba806903a2 0xd6c11f824714d6 0x10b442e881d0f7e))) (q (q (w 0x21b42a6835711de 0x2f0c29d43339012 0xccc165826f064e 0xcce40483b90d0e) (w 0x8d4426819b1235 0x364403881450472 0x92405888ae86b7 0x8e40cd80770d66)) (q (w 0x94c438856d14d2 0x8fc06c835b0e96 0x21321c9c9af03a2 0xe6c1a883d50d4e) (w 0x8dc392817d056a 0x8fc491882f01b2 0x1a841dc866d0fe6 0x192c1a5439787ea)))) (q (q (q (w 0x297c15c85290252 0x1a844b583d704a6 0x26a412443cd87ea 0x1d2c6c881290282) (w 0x744491882f079a 0x8e43f9856d10e2 0xd6e0e8807106b6 0xd6c11f89011b21)) (q (w 0x26bc06c886d0e96 0xf3654f82b886b7 0x15b41cb8a9f0725 0xd6c1e6825310e2) (w 0xbd406c89af03a2 0x94c45142f59012 0x12cc48784b686b7 0xe5e07e868e8727))) (q (q (w 0x9220a5c14b0f85 0x21643dd861b05aa 0x140429384e8893f 0x201c432860502fa) (w 0x338461485c9058a 0x186c3ec86ff0ada 0x12d43a4824b048a 0xb7416a82cf0fe2)) (q (w 0x11ec19382c905b2 0x1eec233813f0f16 0x8fc094886f10b2 0x229c1dc86250d0e) (w 0x1dac354891907ea 0x16ec2f5887288f7 0x246430382c905ba 0x4a4354847b0492))))))) (q (q (q (q (q (q (w 0x5143a482530ed6 0x193c00181dc88f7 0x7ec31d85010cbe 0xae431282d5059e) (w 0x1eec40383b90492 0x1dac0e9821910b2 0xb6c6a38a4a8007 0x7762fd81ed0ae6)) (q (w 0x61c62583970245 0x251c34741239252 0x17e44be8420830f 0xe5e09b898c85b7) (w 0x17f435544218ed6 0x2fd4524861a8a57 0x1eec3048be90aa6 0x21ac2c4c7d910b2))) (q (q (w 0xf2c57387970cca 0x10f422189190cfa 0xf7435480cb06ce 0x216440d852b105a) (w 0x1084437876b026e 0x19942c445a38bfa 0x4dc42c881b0f2e 0x14c22c4c443087a)) (q (w 0x7642c483910732 0x246433e8ba110d6 0x1aa4065836713a6 0x168c40383dd07ea) (w 0x4dc3ec842110de 0x2fd419443918ed6 0x110c23b866517e6 0x216440d87bb087a)))) (q (q (q (w 0x1a1c1c8876b026e 0xc9a1c8c7d90772 0x14021ccc8590a02 0x9041218327059e) (w 0xee4312868710b2 0xca43ec886b03b2 0x108609b83b90d0e 0x216440d849f039d)) (q (w 0x14ac416449f826e 0x9041dd88e3093e 0x108440387d90486 0x1dac09b83910652) (w 0xe465d083b90d0e 0x1f641c885cf10dd 0x28aa1c8c76b026e 0x20f2210c76b026e))) (q (q (w 0x235c586449f8972 0xfdc1bd891f0973 0xd3c1cb886f0ad6 0x4dc24f844510e6) (w 0x10843f883910ed6 0x11a41e78692872f 0x11ac3cb83dd08ae 0xae2210c3bb11c6)) (q (w 0x2df2234c7d90482 0x19f43dd861b05aa 0x206c42c84210196 0xe5c416883d08d2) (w 0xe463b581370722 0xe4412182d91145 0xe463b581370fb2 0x3343cb839f0121))))) (q (q (q (q (w 0xeec1f8836708ae 0x199423a83dc8123 0x2441ed83e10f2e 0xb54234861b02ce) (w 0x216440d87bb0e0a 0x1f643a48245026e 0x1d22048c3910ed6 0x24416c81370e0a)) (q (w 0x2463ec876b0722 0x1f64066c2450571 0xb663b587490266 0x2441c8c4b71095) (w 0x5142e7886f080a 0x212c0e987d905b2 0x3343a440918122 0x1d2420284f885b3))) (q (q (w 0x1f64123824510de 0xe5e0e982b90122 0x312c0a08d990fb5 0x316c0c3439f8122) (w 0x61e04881411896 0xb62234c245120d 0xe7e0e987d9073e 0xb62235c1d30571)) (q (w 0x61e0e987d9030e 0xf4412486350401 0xb6623c83bb0e02 0x504091880701be) (w 0x20f423582450e92 0x1eec1cf878b030e 0x212c3ec88591036 0x246048839703a6)))) (q (q (q (w 0x6d41ae85db16ad 0x61e69780908247 0x4ec4f38cfd0fb5 0x15b42da41b58122) (w 0xb4461487f0872f 0xe7e04882490592 0x8e40e888970c65 0x2442bc8083100e)) (q (w 0x4a41dc868712be 0x51452f874888eb 0x15344f984791096 0x50c23d8328893f) (w 0x152c6e244f98252 0xf4430483c91c8a 0x15b427c884b08f2 0x1b9c387849f10de))) (q (q (w 0x21ac1dc80cb0d0e 0x127e41681290122 0x111437181650df9 0x18241e783cb0852) (w 0x1c3c14e86e50c0e 0x206c06584790d6a 0x1e2c425882d0252 0xf4c1e841658ed6)) (q (w 0x50472283d089f3 0x4a442584f902ca 0xa0b2c82d0f16 0xae4048824b049e) (w 0x4a40a181450e92 0x1e2c23a849f0a46 0x11d424f852302ca 0x3d434740038f16)))))) (q (q (q (q (q (w 0xa7c48a40f181e2 0x59609885e481eb 0x92223ac1d31389 0xa6e3e988ef0536) (w 0xd9c22b835d1b0e 0x1b9c32b84a31036 0x21640e9886b0196 0x17e40c3449f8f76)) (q (w 0x61e23a883d093e 0xb4423ac1d3064d 0x11b45d0883c893f 0x61c43781d306ce) (w 0x16262868d9e8a57 0x5f41068bcf0b31 0x15b402c82390476 0x2f3c53b45a38122))) (q (q (w 0x5f42c488650b46 0x1b2c02c82390476 0x2442b680530a56 0x14022d1c18710de) (w 0x16ec30281b10406 0xb842f583270572 0x2c66981a70562 0x24442c89dd03f2)) (q (w 0x32c387867d03a6 0x74440386a911ea 0x20b421989b88407 0x82c2cd811906a2) (w 0x364101820d0412 0x1a8442d81d10c66 0x17f4403846707ea 0x1e2c2958cab0c1e)))) (q (q (q (w 0x21bc048856d07a2 0xd9c236883d030e 0xe62101c5a303a6 0x16ec4f186050a4e) (w 0x48c0d885eb09ca 0xac419382b90592 0x80c11b802302fa 0x1b2c42c881b10ca)) (q (w 0x23d4065870f0cfa 0x17f4403886b0d52 0x11dc2958cab0c1e 0x15b40298457084e) (w 0x20f40c3886f0122 0x48e0e9836708da 0x6fc53b8439042d 0x32c456a834301e2))) (q (q (w 0x48c5458ca70a1a 0x15b4233885b176e 0x14ac048818710de 0x11b441e83d10f16) (w 0x1daa078c1d306ce 0x3c44398445036a 0x74c22b83d10f16 0x3c411f82b881e3)) (q (w 0x35fc30440f183a6 0x1d2412583e102ce 0x8ec49580750526 0x1eec0be81ad14d2) (w 0x32c38788591036 0x15b42cd854b1112 0xf24235823f0122 0x14c36584e701e2))))) (q (q (q (q (w 0x167427b87c910ca 0x3c41e480910ada 0x242091c46b047e 0x1c411d418780e2) (w 0x48c72284e702fa 0x1f242ce886509ee 0x3c41e480530d96 0x2442b6846b047e)) (q (w 0x199421d83dc8247 0xf841ed81671afe 0x19f45f38c6b0496 0x67403341ad8196) (w 0x28fc3f841b58336 0x8fc0c3823b036a 0x32c33e80910ada 0x48c43981ad0e92))) (q (q (w 0x21640e980f108d6 0x25d2091c7bb1036 0x11d43f882cb073e 0x5f42738865033a) (w 0x1d242bc80750476 0xf942c18585105a 0x8fc091886f07a6 0x24442c87bb08d6)) (q (w 0x19f402986cb03a6 0x25c2078c0f10196 0x13c42a182130b26 0x25dc2ce412393f2) (w 0x6b61e087c8830f 0xa0dac5fb122d 0x8fc23541bf827e 0x82647c8c408407)))) (q (q (q (w 0x1a84105c72506a1 0x15dc4c383f5041a 0x84e41682030122 0x24448b85fb037d) (w 0x85e078884b0966 0x32dc19e86950425 0x12c420287490792 0x85c078884b10b6)) (q (w 0x32c41cf88728427 0x84e10181d30426 0x84c24183491419 0x80c048857710b6) (w 0xd2474d84088407 0x216c1d384af069a 0x84e10180f11096 0x84c10bc0f10721))) (q (q (w 0xc1a48bee8527 0x212c42d85fb0526 0x24448b821301e2 0x84c1ba886a8427) (w 0x84e101886f08ce 0xd34435870d1059 0x212c25980030bf6 0x34b441e821301e2)) (q (w 0xa4c2fe80028527 0x3c4425860f0966 0xa4e10980910aee 0x74c15c814b0965) (w 0x80c43780f11096 0xae2101c2930426 0x2fb20a5c0030296 0xb345b8421391d6))))))))) (q (q (q (q (q (q (q (q (w 0x924212855305a2 0xd0c5f486070c12 0x1eec2598a3908ce 0x212c0e9885b10b2) (w 0x1c3c33e886b01e2 0x11ec45142938196 0x212c0e9876b059e 0xa4c0a1886b01e2)) (q (w 0x265a149c0f11096 0x2442b681d308ce 0x61e2b681868723 0x14d43b582cf064d) (w 0xa4c078884b03a6 0x1d221ccc0cb0cfa 0xe660e983991216 0x36c11f89650a3d))) (q (q (w 0x2c2c28b851b10e6 0xe64437856d145a 0x212c0e9809110b6 0xcdc158820301e2) (w 0x52a149c2930672 0x212c0e9809103ba 0x21bc10184c901e2 0x6fc425414b8526)) (q (w 0x117c56941bf81e2 0xe6619c83370926 0xe64089810d17f9 0x6fc4c181e70962) (w 0x1324078884b0296 0xd8404882930406 0x4341b08216821b 0x32c33e849e821b)))) (q (q (q (w 0x24463082928297 0x7443118236837f 0x10d4531823f0be2 0xd0c41e878b0572) (w 0x12cc51c862117da 0x80c0e9809110b6 0xa0f3c0f11096 0x6fc40381e70292)) (q (w 0x212c16482cf0ed6 0xa4c2b982b101e2 0x52c439810d0122 0xe065867d08ea) (w 0x25a43218abb1291 0x80c0e983270592 0x32c33e80910ada 0x212c1f980030fe2))) (q (q (w 0x744105410d81e2 0x257c0d8824b0a02 0x43440382b9064e 0xfcc202882d0e92) (w 0x212c0e988590792 0x19f4048856d01e2 0x1a8c1dc86250196 0xe42086c0030776)) (q (w 0x12c4065870f0cfa 0x436078884b021a 0x74c0488b991af1 0xc3f880cb0cfa) (w 0x12c423389f28293 0x2444ae81488297 0x11ac1298749047e 0x8e20a4c10d10de))))) (q (q (q (q (w 0xc9c28081d100e2 0x9443a48149100e 0x11ac11f8253049a 0x19f40e9809110b2) (w 0x21bc1dc86250196 0x212a001c003021a 0x32c38780f10296 0x15cc435810d10de)) (q (w 0x27ca0a4c0910006 0x13ec3c5869308fa 0xfec2518425142a 0x21ac14d81490792) (w 0x94c2b985790e92 0x32c387846b0006 0x80c432810d10de 0x2440e980f11096))) (q (q (w 0x1eec40d885910b6 0x2466ed83188007 0x257a078c9f11179 0x152c358859b0d0e) (w 0x11cc22880df040e 0x5262de88ee821b 0x189a0a5c56d00d1 0x91439541bf80be)) (q (w 0x79e54c800283a7 0x124a101c411196d 0x2fb43108ac70822 0xfcc3b1834513b6) (w 0x14e4001420b8ad6 0x82e233876d0416 0xae411f83630b3d 0xffc1ab81290a96)))) (q (q (q (w 0x119c105872111d6 0x1564302420b8ec6 0x11c438782d7097a 0x924125824f0956) (w 0x16f406585390572 0x103c001872b0eba 0x32dc1018129080a 0x1db410584b30962)) (q (w 0x1d942be87630e9e 0x85e09f874c8417 0xfe4094891f0f79 0x82c3b184b10966) (w 0x2edc20d8030849f 0x82c3b1824f0e42 0x1e420f8750849f 0xd141a18aff078e))) (q (q (w 0x93c1f9856b069e 0x93c34a842f0ec6 0x1a5421a82308527 0x1d52118c8dd0252) (w 0x27e43a9862700de 0x2bfc11f83c700b2 0xa4c11883430302 0x15ac1a2872717da)) (q (w 0x82c127869507e6 0x2432037c7630eca 0x82e2cb81818a96 0x32ca118c12916a1) (w 0x82c28882310302 0x16fc0018bb30eda 0x2fb4310874d0eba 0x12c425b84670692)))))) (q (q (q (q (q (w 0x60603785690ec6 0xc3b684730a71 0x1d8c5168a29042e 0x1be03787850302) (w 0x28b4037840f0eb9 0x28b420887630302 0x3a42037c7630302 0x1d441a788c31a76)) (q (w 0x1d54685893b00de 0x60445489288303 0x1cac1298d790592 0x24ec03787691a16) (w 0x1a8c0d941818eaa 0x25043ad83d70776 0x1bc3b48d0b0e56 0xb244c8839a8417))) (q (q (w 0xf5c10442179146 0x17dc697875b0ece 0x31c3ae82171486 0x82c075810101f2) (w 0xac4685872b04a6 0x60603787690302 0x91c1a781bf0eb5 0x1d9403787690eaa)) (q (w 0xb244ce41bf86a6 0x1bc3b481bf110e 0x3ac06381810ea6 0x26d20dfc0f90ea2) (w 0x9449a8085069a 0xd3431387648413 0x1d4c123800d010a 0x1d5402c806f0ed2)))) (q (q (q (w 0x21c0df81270412 0x943a8420b8302 0x6fc093820b042f 0x5145ac8c3e837f) (w 0x4820dfc1bf0e56 0x6fe0df820b81fa 0x8c603785cf0ed1 0x6043a981bf0252)) (q (w 0x1cac562874c8303 0x8c403486c3181e 0x6fe556806f0ed2 0x3a43ae84990e99) (w 0x6043ab81bf01fe 0x4a43eb86a4837f 0x269a118c1210366 0x1cac3ad83f50d42))) (q (q (w 0x6fc02c806500f2 0x1d420dfc06f0ed2 0xee41a9817f014a 0x1d643a786270eca) (w 0x51404240a58ec2 0x947288121069a 0x6043ab80a50eaa 0x29610c8059037e)) (q (w 0x6ca0bfc41f042d 0x1d34627867d1296 0x1cac3ad813f07ae 0x1a436189410242) (w 0x1bc3b4817f014a 0x94c09380a5837e 0x2920bfc06f0ed2 0x5143a9811f048e))))) (q (q (q (q (w 0x1da40bf872b1a16 0x2bc3a840a580de 0x514092806b02ff 0x1d320c0c0a5037e) (w 0x94c092813f120e 0x1bc3b481810e56 0x604012817e8303 0x2d9a052c1bf014a)) (q (w 0x3374018417f88ce 0x3a4073815c8303 0x85e2368550837f 0x39b2127cc7d0ea1) (w 0x2d6412742938d72 0x90c2ac424f9b32 0x93c549429b8482 0xbda127c129087e))) (q (q (w 0xe4613b89c10436 0xa1ccc27708b1 0x2b8c001439f8836 0xffe35283508783) (w 0xa204c5f70005 0x84019441b97e2 0xa9626e82a48067 0xf1a213c5a10e61)) (q (w 0x38d221ac56b07e6 0xbda21ccd591a26 0x2b44001443b9446 0x11ae2e9800288bf) (w 0x21b2238c0ff124d 0xc26484a91306 0x151411e81bd02fa 0x219c2bc807b009a)))) (q (q (q (w 0x11d41a786b288eb 0x9c6d94475869a 0x11f60418a7888f7 0x5aa241c0f91281) (w 0x83c4ea8a270102 0x15e45fb83111a22 0x11d2040c48308fa 0x1aca040c0810906)) (q (w 0x12a4433447588f6 0x1ec11e817d069a 0x17ec001886d08ea 0x15e424180810bee) (w 0x21b4474883e8103 0x24ec640828a88eb 0x14a23dc5f70626 0x120e25e847d93f6))) (q (q (w 0x2c4359449f90da 0x180438644af9902 0x9b402986f70b4e 0x274c25e83710a5a) (w 0x12f42d544e587ea 0x13ee2fd849e89e3 0x271c161889103b9 0x217c272886d0ae6)) (q (w 0x9b427d8081105e 0x13ec5fb84c9107e 0x11ec433800304da 0x129424f42c3895e) (w 0x219c13684af0586 0xb0e23d84c90006 0x14b438686010955 0x20fc1b883f513a6))))))) (q (q (q (q (q (q (w 0xc4c43685fd097a 0x11ec00182c30856 0xb0e040882f10ce 0x15dc4b7836d0739) (w 0x21b41b8839c8857 0x20bc1dd86a30856 0x315402c883f0102 0x1d2a215c5770622)) (q (w 0x25fc12a88710aaa 0xe7223dc85f047e 0x11ec11cc23900b2 0x1a8c69583170616) (w 0x21b41b883bb0e1a 0x204417842b0bf6 0xb0c41f8d110aee 0x23340ce828e8103))) (q (q (w 0x34441078215046e 0x2fdc18882c30ae6 0x10ae2fd81ed0626 0xb0c5c3823f0799) (w 0x250a1e6c1ed0856 0xf361e6842b80fa 0x23441e483d71671 0x261423dc83f08ea)) (q (w 0x11ec436449f90da 0x20bc058849e88f7 0xb1c23d449f83a2 0x8cc114849f05fe) (w 0x20c417805903a2 0x1dc03e86b3079a 0x2782163c0710e96 0x2fbc69542ff8162)))) (q (q (q (w 0xf54438884d0a1e 0x11d438683c907ae 0xb1c16182ff107e 0x10ac436885f00b2) (w 0x1acc1e68083105e 0x1c43a5807700fa 0xb1e20f80028587 0xbfe3e583890aad)) (q (w 0x6c413b82cb03f5 0xe2612b8d1683f7 0xf36369805f1ab5 0xa20fca111055) (w 0xa04001442b8bea 0x11d62e680028503 0xa23dc5f30005 0xa2c001449f898a))) (q (q (w 0x12962d084c28517 0x108a257c5b10005 0x104400144238b42 0x105620a80028823) (w 0xa20cc4190005 0x16842ff44c38b66 0xa1e1438002898b 0xa272c5cb0005)) (q (w 0x168426442898512 0x13ee2d08a2e8993 0xa287ca370005 0x1dc4001451b962e) (w 0x14ae49e80028a4f 0x2f0229ac5a11755 0x1a7400145558b42 0x164e54d80028b0b))))) (q (q (q (q (w 0x13aa2d1c5a11679 0xa0c00144eb8b42 0x16c62d08bd28507 0x277a2d9c5a10df1) (w 0x1e4400145b58b42 0x170667f80028b7f 0x347a2e5c5a11a39 0x1bbc00145cd8b42)) (q (w 0x176e2d08d248ba7 0xa2f8c5a11779 0x168465745f39c12 0xa462d082908beb) (w 0xa2fbc5a10d99 0x168472845ff9c96 0x18ee73380028c47 0xa325c5a10f99))) (q (q (w 0x16842d4464f92c2 0x197e2d0872e8b53 0xa347cbe50005 0x16844a4469394e2) (w 0x1a7649780028d2b 0xa018c0310005 0x168437846a58de6 0xa3614680028d9b)) (q (w 0x1e12130c2610005 0x168465f46e38b42 0x1bbe2d089508dcb 0xa0dec1bd0005) (w 0x284c00146f19356 0x1bd62d089908de7 0x2dfa37cc9a50005 0x24b400146fd8b42)))) (q (q (q (w 0x1c8669d80028dff 0xa392c7810005 0x168456145e38bc6 0x1cc655380028e5f) (w 0xa147c5a1051d 0x7cc00145138a26 0x48e2d0812283e7 0xa101c2030005)) (q (w 0x2ae400141818302 0xe17f80028b43 0x30d217fcaab1b99 0x1d2617385eb198a) (w 0x1f403b8afb0f4d 0xb2425f81248ea7 0x10fc48f475995f6 0x1d64038875305ce))) (q (q (w 0x10060e884008ea7 0x318c28e85e705e1 0x2d0414f83030bb6 0x15b464082c50a1e) (w 0x1f44e680270aee 0x176e680842285e3 0x17bc16784f70c7d 0x32c12486e70592)) (q (w 0x51405282f10cb6 0x1f40928129139a 0x20c2178c5790ada 0x25b41b381b7836e) (w 0x15b44ca857301b2 0x49409481a50af2 0xbc4640810100fa 0xa7c18184fe8c7f)))))) (q (q (q (q (q (w 0x8d214fc2c51682 0x38c4eb44ff9262 0xe6c27f81d112da 0x15b409481a5053e) (w 0x320408085730af2 0x18fc44c82f1004e 0xdfa071c07d024a 0x25b44eb8367089a)) (q (w 0x7442bc85730ada 0xab4007429f81b2 0xc3403682550a3a 0x4040d2829f046a) (w 0x15b430681291902 0x175c17880270aee 0x2264071807d024a 0x8ac2f441a58c7e))) (q (q (w 0x95428e82a5001e 0x694181823500da 0x15dc2b68c810bae 0x1f431f8899004e) (w 0xc0c27f400f81c6 0x3c1628b410592 0x4940948c81004e 0x1f43b7400f80fa)) (q (w 0x11cc047400f801e 0x24dc1b980d900db 0x163c60b86bd0f3e 0x3f400781610202) (w 0x281c3d3408f81f2 0x31fc1a586d70792 0x3c2c7879f00b2 0x38e007860d185a)))) (q (q (q (w 0x38c34c84730e19 0x1e7c1b883bb0d46 0x1bf2071c00f0b1e 0xac404780e302ba) (w 0x17f437e40e3801e 0x3c07187a31906 0x194a071c2b1011e 0x23c071840902be)) (q (w 0x1bf439840e3801e 0x38c35e85fb03da 0x38e158808f001e 0xac45fb828f0625) (w 0x23c64241a5811e 0x69607182c7034a 0x33ac22d85390101 0xac430e820f046e))) (q (q (w 0x183404789290252 0x20e449983010812 0x13ca040c5fb0bfa 0x17ac43641ed85a2) (w 0x24cc04082a703da 0x16c42fe88390252 0x12940d189290826 0x20618084090bf6)) (q (w 0x20418a83170c39 0x10242fd84a50346 0x32ac43440818602 0x8fc283886d0046) (w 0x20412482b905a2 0x24a409482b10602 0x23c071812700e2 0x2060d285fb0c1a))))) (q (q (q (q (w 0x29da0d1c9a70e89 0x20a40d188691996 0x77c11483bb0d46 0x16400780b10616) (w 0x23c4a0812700e2 0xb0c16886688347 0x13dc5808869089e 0x12940388745032a)) (q (w 0x1c0c37385fb0812 0x8bc058830a832b 0x20a409380cb032a 0x17ec0d1808f1282) (w 0x38c0d280810c1a 0x20ac52b883a8103 0x2920cac9950946 0x6540d1c1431456))) (q (q (w 0x17f409380590252 0x332a0cac3bb0d46 0x13dc49481950a1a 0x32c3818668832b) (w 0x13dc0ca82c305a2 0x49c0388941001e 0x24a20cac08f0812 0x104c27d41a5897e)) (q (w 0x6540d282d10586 0x65604781270812 0x16e307823300b5 0x38c0938081032a) (w 0x24d43ca4081811e 0x4fc239877481c7 0x11b43f241958fc6 0xdc402c853f032a)))) (q (q (q (w 0x23c093821911be 0x16c09341958fc6 0x17f40ca405b811e 0x24a402d85fb0fda) (w 0x23e48f896880b7 0x38c494812900b6 0x3e49d800f0102 0x16e06f84731195)) (q (w 0x2412040c47f0e51 0x15cc005807703de 0x6961e4829c832b 0x1d420efc0e91271) (w 0x4cc3d3826b077e 0x1eb40b5816913da 0x31f40df8c7f1d6e 0x1f403b80710252))) (q (q (w 0x2bc1838c7e8453 0x49403b807d0452 0x8a62bb81290242 0x81411f86c10d7d) (w 0x24e40ad422b876a 0x12c6ec422f9902 0x8d646887e08467 0x8de1fa84bd1b25)) (q (w 0x211a12ac5fd0dc9 0x20e4486846d0962 0xcdc12a426b8bfa 0x14dc1068987067a) (w 0x12c49c81f484ab 0x14dc12a820d03f2 0x16443d78e8e84ab 0x23540e5823b1256)))))))) (q (q (q (q (q (q (q (w 0x11c252860d033a 0x72e29b820d03ea 0x12941d0826b10d9 0x15840f583a919b2) (w 0x11c26282af130e 0x954106854b0016 0x2e408c426b8a6e 0x16f416883c28173)) (q (w 0x13d422784f710da 0x1584252854b0c1a 0x7e418289150fda 0x954135820d03ee) (w 0xb442ef428f8a6e 0x24cc3018715111a 0x21b427b85bd0172 0x56c2c48a771256))) (q (q (w 0xa3c1138197033e 0x15841d789150fda 0xc0418282af130e 0x9ac0fc81f70612) (w 0x8342a5860d1072 0x1fb205cc53704aa 0x7e440181cb0732 0x14dc0e880b90bfa)) (q (w 0x162205cc255041a 0x65e306844f044e 0x67e40483990fe5 0x65c0cf85bd11cd) (w 0x7442a585610396 0x8340fa8255094a 0x30446ae41978a6e 0x72e4b68356833f)))) (q (q (q (w 0x12c46ae42278962 0x2ec0a381290dd2 0x17f411381170232 0x274c29883bb11c6) (w 0x14442c8892b07ea 0x18341d0810909ea 0x95425281d10a96 0x10c025800b0172)) (q (w 0xabc0f58301008e 0x65c2b089870752 0x294a0a3c20d0a6e 0x83429b89870752) (w 0x17f42a581ca844f 0xdac17084b88397 0x65c11381ca84d7 0x14c4374819e8397))) (q (q (w 0xfd411f89d30142 0x5f41dd88e30c16 0xd415f85fd00d2 0x46405d81290552) (w 0x24ac13581cb022e 0xcdc1d4814706d6 0x7ac15789870ac2 0x11c0cb8301060a)) (q (w 0x152c005804b0086 0x14dc252820d03a2 0x7da05cc0b904aa 0x14dc05c81f9001e) (w 0x234441f40b9841a 0x2a74258896c8177 0x18340ce8cef047e 0x23443bd41178a96))))) (q (q (q (q (w 0xc9a0a3c4731266 0x182438d8687155a 0xabc1548233028e 0x1834206892b054e) (w 0x7e4025804703ea 0x14dc05c8409041a 0x24c20a3c54b03a2 0x45c3ae851f0256)) (q (w 0x261c1d4856105be 0xaa411981470efa 0x24ac15381f9055e 0x14dc10681f5081a) (w 0x2e4215860d0812 0x25b40a182ec822f 0x32c3878609124e 0xa9c1548233022e))) (q (q (w 0x152c306840d1256 0x7e402582af03ea 0x1024215820d0a6e 0xa040fe404b8172) (w 0x2624614892b0a3e 0x10240fa81f90c1a 0x45e10685370ac2 0x334a0a3c2350fd9)) (q (w 0x7d4306859119d6 0x83420481f90ac2 0x2e402581170a6e 0x12c6d18a768097) (w 0x14dc2b0860d0cfa 0x51a025c0cb041a 0x14dc0e8854b05a2 0x2e402582c9022e)))) (q (q (q (w 0x51c16887e2828f 0x10ac02582c9022e 0x2ec436404b8172 0x7442a5804b105e) (w 0x12e05c842b0a6e 0x8fc05dc2c91045 0x11d430685890a12 0xea40fa88891256)) (q (w 0x8342b0804b130e 0x45e29b80b90812 0x8fc2c88bad0649 0x69c1dc8cef0d0e) (w 0x7e4005860d022e 0x2224495858508ea 0x261c1d4840903ea 0x2e410685610096))) (q (q (w 0x20c1e3404b8a6e 0xfa424281f7074a 0x183429b804b130e 0x14dc1068561041a) (w 0x21346d2878c8097 0x45e09b824e8173 0x2d6474141479ac6 0x31f421f8117032f)) (q (w 0x1fec63b83dc833f 0x1fec38387f68397 0x9dc43a41eb900a 0x36645ac879483eb) (w 0x4d609a873318fa 0xeec0fecae91361 0x89e38387ee841b 0xe6a119c4790a71)))))) (q (q (q (q (q (w 0x35b43f742358286 0x9ae31487e484ab 0x1d5417f86791b99 0x4b439981290256) (w 0x1fa43ba81310fca 0x1940358794851f 0x4a43f48da8853f 0x4a409242a5851e)) (q (w 0x33c05b829f054f 0x48205bc28f0252 0xb414781290532 0x4e4135402d816e) (w 0x9ae0168733016f 0x2fb46bd8369019d 0x4a43f481390fca 0x9ac0168733051e))) (q (q (w 0xa7e074812084d7 0x4a4090810f016d 0xa3c135802d0e66 0xa940998732805b) (w 0x1f9205bc02d0eaa 0xa3c09480b7026a 0x924016c02d0eaa 0x43e1cd8704816f)) (q (w 0x12dc3f481b90965 0x4fc6724135827e 0x9ae33984b28373 0xbda0eec49f03b9) (w 0x4b400b428f85ea 0xaa61b086e4854b 0x289a05cc0b9107d 0x247419341e183c2)))) (q (q (q (w 0xabe5078830855b 0xafe3c680df107d 0xb0e34288e30539 0x10dc06881c91c29) (w 0xadc0c882b48393 0x1d8c09587828323 0x35940968e1a8257 0x1d2c096878c856f)) (q (w 0x7060e0888e85bf 0x1dc03e8eb70f4d 0x1f8411387e485db 0x4e43d34227805a) (w 0x23cc14e42f1802e 0xbfe02f87d685eb 0x155a180c2cf0e09 0x95c46b8ad50556))) (q (q (w 0x3744426425b84b6 0x3ec07f87988557 0xc1600780688607 0x350a11bc54d046d) (w 0x171c183c1290592 0xc261f682470572 0x4a463e81df1a0d 0x208c15c87830592)) (q (w 0x342c3a08253120e 0x3592184c30900d2 0x8fc122859f080a 0x13640bb817302f2) (w 0xc1c15c433789b6 0xda619b83079046 0x15b467b823f060d 0xc2442b836900d2))))) (q (q (q (q (w 0x91c19b8856860f 0xc240a58cf68613 0x259c4ac4337847e 0x5dc0b981790592) (w 0x19645e1824886d3 0x1ffc18387e906d2 0x4a4494842286ff 0x3c034830901b6)) (q (w 0x217c3f4834106fe 0x27a21bfc3070cc6 0x1c43618b59037e 0x208c11f830900d2) (w 0x4fc183817306d2 0xcec01980d48733 0x94c42b403382e6 0x1d8c09988a3066e))) (q (q (w 0x4fc1cc87410066 0x5e40b982eb06d2 0xc9a019c3070cc6 0x5dc0bc8173056e) (w 0x1a1c1b48326856f 0x380a19dc3070772 0x51419d812b058e 0x1a1c1bf8033056e)) (q (w 0xbac1b483410772 0xc1c331817902e6 0x4ae16882488067 0x8a619d8229109d) (w 0x34e442b83370649 0x14c44683690452 0xe7c2e680cb0cfa 0x5cc019817702f2)))) (q (q (q (w 0xce183866310be 0x1a418483691045 0x2d6449a40338066 0xce18380328453) (w 0x12a215bc39f1069 0xc1e42980690312 0xc4c0948b231501 0xc7c16480f70492)) (q (w 0x5dc0bc830f0582 0x13ec2e540f78bfa 0x1fa407b826d0b4e 0x12f402986f7060e) (w 0x15b42b488531ace 0xe7c26c83410ace 0x190c0bc817702e6 0x271409c874081ef))) (q (q (w 0x165c67b83c904ba 0x210c26d84d90ada 0xc1e07b88350066 0x108a184c0d9024d) (w 0xc1c07b8341136a 0x2af467b40f789be 0x135c2fd85670a82 0x12a4429430f89b6)) (q (w 0x3dc3f48189061e 0x49207bc30700d2 0x33dc131809d0132 0x3dc42785690b2e) (w 0x5dc0b984db09b2 0xb2448440f7860e 0x19ac15a88c7060f 0x1e3c6b3818900a6))))))) (q (q (q (w 0x136426b8cb900d2 0x1fa40bb817902e6 0x102437f85d304da 0x3de26e84d701ee) (w 0x9743a081390571 0x210c2b68cf7047e 0x2a0441a430f8066 0x173411984970f06)) (q (w 0x5cc019884310be 0x259a19bc17902ee 0x1e0a19bc3370176 0xdc40ec85511652) (w 0x3bc429846d1986 0xcdc215847b106a 0x1e0a077c0331086 0xca416481310c76))) (q (q (w 0x2ebc44f867d064a 0xcc42186ff04da 0x2a3c3f4833700d2 0x20940778d0310a6) (w 0xfdc04e809b0132 0x33dc1e4823f04c6 0x136c26c84d70b2e 0x5cc07b87ff0632)) (q (w 0xc3c034817902ee 0x5cc05d82908133 0x9b422c409b82f2 0x1fa404d809d8dfe) (w 0x1a43ff81d9151e 0x1ffc0ec809c8137 0x13b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,75264524642111066337509490),(4,9150620989089882620001),(7,1532079),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,24846642993039092099235815724867576661325478240270),(15,126455515504777),(17,71939572589096243238879400),(20,75566645434563580439142602),(21,1080987069898670224),(22,12214255649),(24,121510666289266),(25,1876193),(27,100957481266341228285911116),(37,16846266539),(40,8855473083357954695207),(41,420),(42,9150666050926625734753),(45,114860719424477891580616733),(46,15101141137),(51,1035928528602734689),(52,1425454),(54,481935193209544730),(55,132506251886616),(64,414381197456982045),(70,1008923428546789520),(71,102816619323424),(72,9187564043223831101620),(76,16175186149),(77,75566350259614810739925040),(78,9224403463431676321839),(82,15100739608),(84,8412728727934975811729),(89,75566719235055617733378182),(90,7822140148965404983432),(91,12214272054),(92,104581233990652157318070331),(95,3394610777814538207261),(98,13892796551),(99,1013412730965786657),(101,413),(102,3154378769),(107,557128634464950065476003823750),(109,66524144861216),(110,85772108693537),(112,1080987066341130273),(113,80273610948662),(120,91282754466637057448337422),(121,1008902534268666008),(122,1040433231030558895),(123,16175112379),(132,72846414748439485005226118),(134,596759037696075765852426993693),(135,9150404799258157121553),(136,9187564045424129581225),(138,66496823744058005826723980),(139,123155503652897),(141,1080992568462647392),(142,84672664182926),(145,4827795380056926136524839566237811),(149,8120623136),(151,136904298659993),(154,123707273224246),(163,8264952087524081336353),(164,66528171925611),(165,16175194158),(166,123708950913169),(168,80273610948643),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(178,53332421509149),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(184,131953543487632),(189,194621209362531),(191,1711543796973150240),(192,8412728729037776207986),(193,11807033223588974174240),(194,29319845682389375690997777),(195,8892267492317867663502),(197,1562849679971188762),(199,10846928735012546469894),(200,767611684168065468537604784168),(202,1058472368484507787),(203,8264862007283720265824),(207,1008894287998550049),(208,299616551934913580619228512281),(209,123705863102496),(210,1585381974309830688),(211,1035927981128999046),(212,1035927981531652230),(213,126457663258778),(214,9187564043225038979215),(217,183628777259087),(218,129208119943343),(219,70730425570698803507068954),(220,15101288605),(221,12282372265),(222,12550856818),(223,94018781536390),(224,71939683476728467378503822),(227,594278926746589188014024687632),(228,66801010747491558844661894),(229,67707889516590669651984416),(230,128103306305670),(231,1010265461218782103974638534688),(233,684626311486234648),(237,247605539200129040543652315146),(238,8855495628299160641650),(239,11745337483),(240,932341891634405515),(241,589330491578065396123341004968),(243,15973834866),(245,72543814246066556087255072),(246,544998783004893216),(249,596758131813890283707076526194),(250,4243233054552609906714),(251,1053937981860438154),(252,1053944578930204810),(253,6368961373795883984928796530057262),(254,1932094823784374298),(255,10335953035),(256,3166841946426044148030950625025317933238427674),(257,1085492869623152754),(258,1585320401323098144),(259,1558296054712582170),(260,6899906537966357569674),(261,12550668427),(262,50583642431514),(265,8892357587952934846621),(267,3579078218551633723418),(271,190221686366234),(275,8855446074959027961910),(276,824246702538104970),(277,4827646807603293123044844044025882),(278,13892968608),(279,96218475872402),(280,55314038204875391405252622),(281,66528171794461),(282,1117016414861140025),(283,517976086736068650),(284,100954087380730374928326730),(292,458784),(295,123155503128600),(298,11806997171143864344608),(300,8781474434036165386382),(301,9187564043226448273583),(303,8892168412026620747834),(304,70729060313450380912541810),(307,190221686366282),(308,614090803816416128954730102918),(309,1026944423991443613),(316,11289668611578937106450),(317,36272091640008663909163026),(318,63778922627104),(319,101167352160403),(320,100617462112370),(321,1121520564580032626),(323,102816619585650),(324,100617327632498),(325,842271545871089778),(326,1121525512046796914),(327,777501306705948881646900363291),(329,1035928531287408785),(330,1116978477213294620),(332,819741454247182390),(333,277331515939561726011110711330),(334,1585320401323032608),(335,10738704523),(336,12685074613),(337,8781713142956679372847),(338,5387097863744825597981),(339,1163297),(340,8486484175187420495987),(341,1117015867520909405),(342,11807033223039217827872),(343,8265123215508995792923),(347,15368863834),(348,393248),(351,9150566931048664883227),(353,1445708812874547232),(355,1204338),(361,581900735574707442217621708855),(364,247617326743392622542558830618),(365,71032804635591001771557038),(367,1116978479159509025),(369,75566128853659827435700378),(372,1040456873349456029),(374,1008902533597487137),(375,1441182670238515217),(376,8264798949741574537249),(378,1562802403186180128),(382,190221619118106),(383,130872971837425347853549585),(384,247723820176318481),(385,986390583378493498),(386,1531950),(387,15368912953),(388,1163291),(391,16175112367),(397,1080966725309087856),(398,53330005327897),(400,770141927713800206),(401,579423646275164647812227661871),(406,124523824041332732282142752),(409,9150639005135377670199),(410,13892845713),(419,589329282578625458178897354894),(421,1504246261309063182),(424,183623811194894),(427,884828),(429,62126165327889),(431,12987016787981905813536),(435,53332488618016),(437,1085494518957400233),(439,183623811194954),(441,102814740168732),(442,7584178268),(443,12765583798203610259485),(445,1121528814340014249),(446,1085496717511073962),(449,126457662742662),(450,9224435015573411848331),(452,1085496714558021798),(454,14698537099),(456,777520040665255826518918438959),(457,1085492869623144608),(459,1085463728604979342),(461,136351656902713),(462,183623744045070),(463,1794162),(464,75264524655623515695136942),(465,995415378242396298),(470,59379802660938),(475,66528171720760),(476,432),(477,428),(478,1026944423991804107),(479,1085492869622636697),(480,16175161458),(486,69520835506133846053937167),(488,53331682918429),(492,1040428282691068039),(494,53332488683552),(495,69520097640890996618215539),(497,9150593952648576835612),(501,1657386792460754961),(502,321),(503,132506856317129),(504,3514641),(506,424),(509,1026944424327389329),(510,1085492868750647441),(511,237499880955918),(512,770178762158825498),(513,9187564047073665196177),(515,8265136755452319170704),(516,16845856882),(517,71939720181063231424790694),(520,1745010),(522,14698586226),(524,14295392370),(525,132506654826610),(527,8855364976076176875535),(528,1010189298781438891347935494169),(529,119860995702899),(531,1071985368805884019),(533,16846119026),(538,1085491219147604110),(540,7342772080645354432000200985559082),(541,52174227238944232049366363492227039238),(543,123155504037921),(544,1116979029653635192),(547,190221618995229),(548,297135835857880420980431011864),(550,6174760986),(551,1121528813870399654),(552,486438792501616669),(553,4169446099150103117853),(554,9187564043217656315936),(555,53332220182560),(556,3959832618),(557,136904767668256),(558,3947959048583153713169),(559,15772475506),(560,463901001343385614),(564,3154354193),(565,9224489053819258683506),(568,120408268603531),(573,16846250098),(574,7718322226),(576,58830382391375),(577,63229100089394),(578,1071971074416402571),(579,15772475611),(580,13577348635934461648913),(583,123160135155868),(584,13892845707),(587,7785422939),(588,6107389981),(589,1855658985047949344),(591,129208120270962),(592,120408805433478),(593,62129588469840),(594,15705333875),(595,12765628834750780792858),(596,63229100089382),(597,7785570402),(598,36574286124865180886564896),(599,16443531378),(602,132506252443793),(608,194621209395299),(609,16443138162),(610,1130532163961700467),(611,15705358563),(612,15436898419),(613,136905372393641),(626,136905641074802),(629,9187559539075991535731),(631,16108036263),(632,1666395091227172914),(636,508960089508675613),(637,136904768651379),(640,6368958896100904042723409526079528),(641,1080984870673580113),(642,1121530463741853896),(645,891353100192605840606174502952),(647,102816619479154),(649,1121528813869990002),(652,8855094756801476157472),(653,1121528813870293106),(654,131957033582760),(655,614091106047884545611942690984),(656,7785513052),(659,101167351881842),(661,1126024165952209010),(666,1040433780785995891),(668,8121114716),(669,3959832602),(671,414381198799355918),(674,8486434621845811880075),(676,123155772473377),(679,18777556488058128429460754557214982154),(682,136903225057395),(683,75264524642111064458494120),(684,277331515939561726010775109666),(686,594278926303588090029628194848),(687,75264524673627467636146349),(688,131957302050988),(689,1080992019110232231),(690,75566719235055623102365866),(706,136901480063090),(707,104580127104908852632076347),(710,62129386946608),(711,932341339932147846),(713,15772278898),(714,9187564044324550647983),(720,125358017413234),(721,837770147146121331),(724,8486340044054076637299),(726,62129588420650),(727,71939720181062681064857742),(729,69520097640890996618289267),(730,136904768725107),(731,58827831918639),(732,508965587939352608),(735,9224489053819594227826),(736,15973703794),(738,720662262310920328),(739,175929444204591),(740,13724918087124272185396),(743,7583686688),(744,1116992773346951200),(749,72543851193608898044100723),(750,65892213201725462917111824),(752,229254281535514),(753,1085492869623062642),(754,436899197002973213),(760,9224435015573008892019),(761,100617461899378),(762,75264487744095128357601395),(763,9150593986733705945184),(767,15772016754),(776,14351864145614343323654),(777,1085498363892015185),(778,16778911919),(779,14942159955973048975366),(780,14315123789751604543522),(781,15089887040847405711394),(783,15100780691),(784,1026944424931451080),(785,1035930181158944883),(786,3547451),(787,463901001410535438),(788,15101296793),(789,238052388036640),(790,1058448728514674830),(791,3186971),(792,3318043),(793,3959767066),(794,3514653),(795,3547421),(796,14499591230488700059682),(797,828762947488817266),(798,14794739135668052885538),(800,3187043),(801,15973703867),(802,3285287),(804,6509953053),(805,916150591327488634579128811570),(806,544997681010171936),(807,1121528264047370354),(810,1414162722278776874),(811,1657386792460615728),(812,63225878470682),(813,136351656902688),(814,3547439),(815,102266863665267),(818,14942313105852063088706),(819,3383607),(822,3547447),(823,9224444022770115649611),(824,16711614569),(827,1927641249788198938),(829,80273610948675),(832,12550643865),(835,3547457),(836,80273610948709),(837,9150283194377475915866),(838,1035908187906162790),(839,9150643486745980616818),(840,1080944184179867760),(841,1026944424126046322),(842,8486484171884657164403),(843,136904298463377),(844,702641815480746012),(846,102816619257970),(848,3481935),(849,3514703),(850,842273745431216242),(851,15100756121),(852,416),(853,16779190479),(854,544997684231733304),(855,1950285154757607456),(857,1116972981198831736),(860,1035928531287408787),(861,34156139337732942140399648),(862,1053922586415644778),(867,15772278971),(868,508965587939614737),(869,3449191),(870,9187559539076595515507),(871,1080977165501456416),(873,8486322008206566809616),(874,1058466873409495179),(876,3416427),(877,16710967353),(880,1085498359395721297),(881,136905372786803),(882,8486484175187219120243),(884,871584749101432061770966245408),(885,66527433523256),(886,129204361674891),(887,8670811987839701573747),(888,9187564043223428407410),(889,127008291283058),(890,1121516166331908211),(891,3449203),(892,9187564043226246914162),(894,75564763627946491797192819),(895,137454322860146),(896,53332219789341),(898,30789479956497),(899,508960090113040416),(900,614091106047884545614090428616),(901,13577312603838975057999),(902,58830046847055),(904,4464621025927824343072),(905,53332421337117),(907,508965587939622929),(908,3579082731499056349216),(910,126456119541907),(911,109962371203209),(912,102816619225202),(913,1071953479747092526),(914,589330491615121019353628369010),(915,1026944424797143240),(916,1414180314733232157),(919,837770147750010995),(932,136901681406105),(936,684627416971264024),(937,9187487455640946892896),(953,72846377850447738093035690),(970,819735405792378934),(971,123314123386405014953541657),(972,837749804301860922),(973,120407060521102),(974,127005942538286),(975,927821796849270862),(976,1441278886633414688),(977,981864992377716826),(979,1008886590141939808),(981,1035928531555958927),(984,1026919683100868776),(986,1441283833832013856),(988,16779108398),(990,1121528813668892856),(992,175929980878873),(994,132502896615563),(996,1121528813870252208),(997,1121528813870252205),(999,75264524655621865488376012),(1000,12550643857),(1001,15089945614031377539106),(1002,297137347494716231541116469282),(1003,15975704552955713945614),(1033,129205167079563),(1049,7637740264971633303691),(1051,11476099098),(1082,481917599077490714),(1083,1504264404458922058),(1084,196819561537603),(1085,120960977551547),(1086,172633727918122),(1087,190222021910602),(1088,136901480038569),(1089,9150621011627119288416),(1090,29319845682389374684241934),(1091,102816686727323),(1092,1121528812326477993),(1093,9150666047626010296409),(1095,71939498793112199188775054),(1097,3383599),(1098,190225914232923),(1099,13892968475),(1100,11745304721),(1101,1116971880478548015),(1102,123616354638624696366809105),(1103,3383611),(1104,1058466873409659027),(1105,3758489632),(1106,594245071879327059109264850984),(1107,3481959),(1109,30789479899153),(1110,371),(1111,12282380345),(1112,927825094242844729),(1113,1080959577744670752),(1114,1441214006924009504),(1115,8855419025868775497821),(1116,4464621025927287398432),(1117,12282380327),(1118,11142315338119512449038),(1119,8781708621217057087630),(1120,7785570354),(1122,15100682382),(1124,71939720181062681064751242),(1127,8892366596800853450886),(1129,2629947),(1130,1044962122311065775),(1131,136905372786872),(1132,15772377263),(1133,3121505),(1134,132506252337312),(1136,363),(1137,3514721),(1138,2892097),(1141,132506252288160),(1142,522470889196224544),(1143,7785554027),(1144,3383643),(1146,3416379),(1147,12987016787981838704672),(1148,335),(1149,837755852756664378),(1150,27649245216),(1151,3481903),(1153,1020135438933372122259253362713),(1155,3221463057),(1157,7583563793),(1160,13892796555),(1161,8486529218330452672712),(1164,3416445),(1166,1117015865104793657),(1167,1515552),(1168,113812004143243),(1170,12282380320),(1172,12550668435),(1177,1053928081825964123),(1178,100615112966278),(1179,102814740168794),(1180,11745312907),(1183,58830449360938),(1184,13892968602),(1186,216198623187435534),(1187,14698152083),(1189,3383631),(1190,1116994974383554617),(1191,3416411),(1193,130307833176253),(1194,1612355194636263462),(1195,199027308986435),(1196,9150404814659709632569),(1197,8634112177563386011744),(1201,126455515512999),(1205,3481969),(1206,123159933321309),(1209,13892788369),(1210,297140067983800887304455069730),(1212,4462655056206179551408873255616652),(1213,10537353369),(1216,63777848885280),(1220,1085468127255666827),(1221,111230030895666729744859183),(1223,175925014822929),(1225,837748151007264784),(1226,1080987069696835665),(1228,11142315338119445266446),(1229,131951059394592),(1230,62126165450784),(1231,1121520016501768337),(1232,123707340243089),(1233,1558298803491651610),(1236,136349642858551),(1238,136904768413849),(1241,4827792910523117849955081175556268),(1243,9224457533572756381866),(1244,1085492868750647503),(1245,1657386792527921199),(1246,203421664616563),(1247,1612345298024587311),(1248,11437499272096421175334),(1249,13892845703),(1250,53332421509152),(1251,9224444022773874024587),(1252,11806461172968749006865),(1253,129206576603275),(1254,15100747918),(1255,10537296017),(1256,1666395090622832695),(1257,3481963),(1259,72544183262030423676157994),(1260,1414193508872806426),(1261,74962293218737005958660296),(1264,120409074057386),(1266,16175161531),(1267,11745362055),(1269,262473513392659557448776220682),(1271,131953073455153),(1272,131951059410991),(1274,1053962721878720659),(1275,120409141239947),(1276,114363102478511),(1278,544988887400538144),(1279,125359426347153),(1280,981886983818403978),(1281,15101190289),(1282,842258351462817825),(1284,12282282035),(1285,136351858401432),(1291,1008885487811043375),(1292,8855274878243026100282),(1293,102814606057617),(1294,1035928531555958918),(1295,7600761199081552543776),(1296,53332421574688),(1298,1008908581313396769),(1299,932341891634380939),(1300,15101239456),(1301,3691249689),(1302,1085492869623087313),(1304,87971266175115),(1305,1116994972370288697),(1306,436899746691678225),(1308,15101173920),(1309,4464621021529240764433),(1310,1117024661197946937),(1311,175929981067296),(1312,981897974974750798),(1314,10537279623),(1315,123705394077838),(1318,1085496717980950733),(1319,123707608735891),(1320,120407060586638),(1322,72846267160999739101085856),(1324,8634004010904221769771),(1325,6510305354),(1326,58827831894042),(1327,1657386792527716369),(1328,1630365194696540234),(1329,50031738830877),(1330,12416385161),(1331,65894057930196371574030368),(1334,136905372541043),(1335,1085495067303846033),(1338,7870322672225898957079418149060642),(1341,130855844044939),(1342,10268844174),(1343,13577312604388663763017),(1345,3800385095994014294027),(1346,11476877451),(1347,8670996655768945770638),(1348,12987052816778052313120),(1350,11807033183452638486583),(1351,481917599413043247),(1352,75566497644411818020651146),(1354,123155772538913),(1355,8634112156672665083962),(1359,1261601),(1360,8634112154473641828406),(1361,71939572701689532458025102),(1362,8781686120811710505130),(1364,12550561934),(1367,10537345163),(1368,1058466322915647623),(1369,614091105974070521880817033358),(1370,1126028562253856915),(1371,16779141351),(1375,981863890114289680),(1376,1080987062314065952),(1379,15906644173),(1380,932345739992227975),(1381,1612355194636263522),(1382,8634008573885799587975),(1383,62128917282848),(1386,136905574195431),(1387,1932094823784333338),(1388,824185123242246158),(1389,1121528814205984976),(1391,175925618778137),(1392,175929980854297),(1395,16779190507),(1396,3514715),(1401,1013423729169260689),(1403,1085496168560730313),(1405,12349530259),(1406,11806425144171730042905),(1416,24831221795),(1418,12281389107),(1422,59379802308640),(1423,136905573933257),(1429,113810192154769),(1430,981886983818403975),(1446,75566719235055623102767306),(1447,8855495625552529318092),(1450,203426093752418),(1452,10738606215),(1458,16711614581),(1459,1711543796972093472),(1462,87971467518094),(1463,4169432579003828797472),(1474,208915330392156),(1476,932346290217803914),(1483,747786511497275891038583717902),(1484,21476352032),(1485,136904768422005),(1486,136904767873081),(1488,16175161563),(1494,136905574121529),(1495,1414189110826254383),(1501,136904701304985),(1507,436899197539975200),(1509,15772377295),(1510,102816619479187),(1514,1310747),(1515,136904701305001),(1517,797232803033186448),(1518,436899197003104288),(1523,175929981050912),(1525,14315123789751940145186),(1526,1026944424931295389),(1529,175925417476121),(1530,14905419600110645796898),(1533,132502896590993),(1535,436899196935987217),(1536,15100780686),(1539,69520872399639044158505094),(1540,1126020867820175507),(1542,1085496716772638891),(1543,123705595478158),(1546,842273196279382070),(1549,1310855),(1551,1085463729074913426),(1552,11585037213481465929757),(1556,127005942538415),(1558,8781438389294415822982),(1562,136901480038553),(1566,68010120971493781082849418),(1570,508965587133923345),(1573,10268844167),(1574,71937949244090909535092874),(1575,175925081907217),(1577,119857237205085),(1579,131957301944492),(1581,120407261847691),(1583,1360149213027319846),(1584,15772115119),(1586,1080977169931051089),(1587,1008891537675518010),(1589,1441218403963764753),(1591,9150566928848098377817),(1592,1035951624118976646),(1594,12987016787981838319633),(1598,10738704531),(1600,11745312903),(1603,125358218772627),(1604,100615113023631),(1606,1261703),(1607,7600842269375557877894),(1612,1013429777154179228),(1617,1013429776415981724),(1619,1071983716719779975),(1621,9187564047075141615785),(1622,8781713157805858963626),(1624,1121528814205984944),(1627,1085492869623152852),(1628,16779190447),(1634,16443195571),(1635,15101198369),(1636,8855450586257318068368),(1637,128108541362310),(1638,120407731691654),(1642,589328374371474593181169139854),(1649,8855364996965891448886),(1651,13208386729564038815782),(1657,981899631557959818),(1661,101167351988371),(1662,96218006134923),(1665,619041959436878880846095171756),(1667,828762948495360138),(1669,15100928145),(1670,136904768413877),(1674,132506923262127),(1681,1026919682631073959),(1685,1117012564825276509),(1687,16779141295),(1688,1116992770998689846),(1695,15772475579),(1697,12349530272),(1700,1040432681274720431),(1701,11437499272096421175318),(1702,1121521114201645228),(1703,50033081270286),(1704,810742502202212376),(1705,4169446095848414093329),(1706,117108727029896),(1710,8265123242997524987979),(1711,75264524642109965081100456),(1712,8633913996085943459883),(1714,810742502202146832),(1715,1035926881885814886),(1716,9150620988537844391975),(1718,175929444130848),(1719,94911671576630320557309996),(1722,932345186075099190),(1727,14942313113000029519938),(1730,2434178864865948503441732438204450),(1734,15100780698),(1736,96218006110353),(1740,10537279627),(1748,1026944420837302417),(1749,132506252337305),(1754,203426093752370),(1756,108211921663782136115421222),(1757,208914994700379),(1759,132506251952273),(1761,1085497268340654256),(1765,101167352111273),(1766,123709823328401),(1769,4237277715955412646778460564567175162835099682),(1771,1441182120080048145),(1773,1121528813870096557),(1774,1026944420635943057),(1777,819738704729284624),(1779,8892357563211104788625),(1780,355810211904356369),(1781,1116992772810154000),(1782,11807033199946923106336),(1783,828762946549137542),(1785,34155733486838174024327200),(1788,55011437891658052736041007),(1789,8043708243427744768027),(1791,206716307021912),(1794,819734300642910255),(1795,136905372401833),(1801,85771571437601),(1802,995412626375909512),(1803,1080992567254687822),(1804,1117005969499996217),(1809,1053962166686457949),(1812,1026919682966642856),(1814,9150639005135377129515),(1815,777501306706093033125370069039),(1816,8855491099955487432747),(1817,1080947480969617441),(1821,9150422813660022513722),(1822,5608458783281008812048),(1824,927827291655610446),(1825,1080949679992873053),(1828,14020606488586513776718),(1837,619041959399944847105205551238),(1841,8855139796093801996316),(1844,1040432681274458250),(1846,100616052555921),(1847,100615716946054),(1849,100616052646033),(1850,9150512881256066572303),(1854,1053939631262097546),(1856,1040432681274572938),(1859,981886983817895994),(1862,842273747645841542),(1866,584378731421040985658298343599),(1868,981886984086847634),(1871,15975362285431414972430),(1872,1040432129773887634),(1874,1711434386572533789),(1880,8855495627750747005067),(1882,66528171794523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8c318810701c9 0xec1b8843917ea 0x2ac13980d906da 0x16dc52e893f0db2) (w 0x26c04e84bd0d52 0x214c6b3882503b2 0x18342b385690ad6 0x1ffc18780690132)) (q (w 0x1ea4266833f01ee 0xcc0bb817902e6 0x4dc4bd87628077 0x297415c878301b2) (w 0x1a401988430c92 0x35940768d908133 0x4a409881390f06 0x210c0bb817902e6))) (q (q (w 0x1cbc02a409b8066 0x136426b88d5013b 0x2ee01d80331086 0x51a077c34f00a9) (w 0x2b3c06c878312f6 0x210c236844d0e26 0x5cc0bb87ff0066 0x3de01d885702f2)) (q (w 0x1a416485f50175 0x32c33e85cf064e 0x2ee0bc803b10ae 0x4e404d82931ac9) (w 0x5e40b980bb0252 0x20d4019884302ee 0x91c31340bb81ee 0x26c08f806900b2)))) (q (q (q (w 0x26e01d88570252 0x26c1938a3f060d 0x2ec3f4865901b2 0x32c33e80f7106a) (w 0x5cc0bb8d670ffe 0x11b4226409b82f2 0x4a4090883501b2 0x1a468185cf0bf2)) (q (w 0x215c019884309b6 0x135c2b781770076 0x17a44ac40bb8136 0xee433682b50592) (w 0x5e40bb817309ba 0x13642b784f502fa 0x1fa413b87e909ae 0x136426b80bb11aa))) (q (q (w 0xad205dc09b0ffe 0x1fa40be8277175a 0x135c2bb88d509ea 0x217c04d84d909ba) (w 0x214c1dc866d0292 0xec42b87ff0176 0x1a412380988137 0x215c05d88530136)) (q (w 0xada04cc7ff0076 0xcc421837508da 0x26e04c803b10ae 0x15cc0348a9f0b9d) (w 0x14ec0e880d90aca 0x11ec37f826d08b2 0x135c04c809b10a6 0x1ffc0bb803b10ae))))) (q (q (q (q (w 0x1d8c34087828133 0xcc42181370262 0x153435d40338132 0x3c04c409b88da) (w 0x1a401985ce8133 0xce01d88570132 0xa7201dc67d0935 0x1a204cc73d157e)) (q (w 0x2e440440bb980e 0x3de01989fe8173 0x233a0a3c0330685 0xcc1de41498066) (w 0x5de0198a2c82e7 0x4a00ac0330029 0xcc3e740138066 0x9ce01987b082f3))) (q (q (w 0x32da148c03307f5 0xcc4dc42938066 0xc1e0198ddc856f 0x321a187c0330d25) (w 0xcc66a43198066 0xcee0198de6866f 0x2fb219fc0330c41 0xcc1fe43418066)) (q (w 0xda6019888e8687 0xefa1bfc0330f79 0xcc71443998066 0xea601989b2874b) (w 0x244a1d7c0331a45 0xcc39343b58066 0xefe0198a54877b 0xd1a1e1c0331b51)))) (q (q (q (w 0xcc54343478066 0xb4e01982d287f7 0x2aca1fec0330aad 0xcc2f144058066) (w 0xe4e0198392881b 0x80a16dc03305b5 0xcc2d042038066 0xba601982e88873)) (q (w 0x2a2109c0330425 0xcc0c040a98066 0xe01980028303 0x702135c03304d5) (w 0xcc12d41c18066 0x96e1b689f88067 0x92415c842d1b09 0x29821bac8ef06ea))) (q (q (w 0xcc4197842d91c2 0xcc42de84aa88eb 0x1a40ec893e88ff 0x126e3fa8331065e) (w 0x24fc35181d10471 0x15a4198832f0776 0x36c56d881c8473 0x255c1e480890a96)) (q (w 0x1a8c36c839d06de 0x148c19783bb0d52 0x8e411f825d0e6e 0x207415380da8113) (w 0x8741e4854b15b6 0xe741b7895700b2 0x1aa449f86a30db2 0x148c198832f0776)))))) (q (q (q (q (q (w 0xd34405808900d2 0xc9c0fd83288113 0x8e619889d083f7 0x12e6044845f102d) (w 0x12e411cc8ad0471 0x12e469f87f48973 0x21fa044c089102e 0x225c17e44b9865e)) (q (w 0x133611c87f4897f 0x133225fc32f097d 0xfd226bc3c11a2a 0x62427484d9914e) (w 0x135c26ec7c709b7 0x135e04488150662 0x136e40a833109b5 0x14c365867109c5))) (q (q (w 0x205419882d1103a 0x14b2279c2c90112 0x274c271836f0dc2 0x14c1fa86cb0d42) (w 0x22440a8331065e 0x13d62b684d7102e 0x1a1c27981390655 0x1cdc2cc823f0772)) (q (w 0x165c1f9880f07ee 0x14c36584e309ee 0xfd44e9852d0a96 0x205426b88170662) (w 0x202c2b6832f0112 0x22440a84dd09ea 0xcc44df40898662 0x22423a881889af)))) (q (q (q (w 0x135c55b881488eb 0x205c2fd80530d96 0x1cda23ac7c708ea 0x17c40780d9148e) (w 0xe7443b82fd00b2 0xfd41dd86a115d2 0x1f1c1cf832f101a 0x1fd411c80891032)) (q (w 0xd3426d447588ea 0x11d623a880b0f8e 0x20341dd8ae9097d 0x24fa26bc475073e) (w 0x1b1c40b89570a9e 0x138c2d584fd04e2 0xfd436586f713a6 0xcc419782f300a6))) (q (q (w 0x11d410c80051022 0x135c26680891032 0x17fc4ab4005902a 0x274c271836f0afe) (w 0x14c1fa86cb0d42 0x202c23a8331065e 0x206440a8239000a 0x255a138c7f50112)) (q (w 0x5f402c857f0c5a 0x138c274839d06de 0xfd436586a113a6 0x11d4198832f00a6) (w 0x202c0448819102a 0x2032002c271000a 0x10b440b4271873e 0x10b61a6800486df))))) (q (q (q (q (w 0x274c1988a61102d 0xcbc044881907ea 0x1411c87f5036a 0x303c3bc41b588ea) (w 0xcbc17e80d901be 0xeec57482710473 0x140da81dd0fea 0x164407808908ea)) (q (w 0x10b4405839d10ee 0x1a8c0448819065e 0xcc4197836f0776 0xbd2002c0891032) (w 0x10fc044c4b908da 0x1be420183c9101e 0x132c17383fd0006 0x1f7c378851b11ae))) (q (q (w 0x15a41cf880d000a 0x1cdc09c80888007 0x20340bb8343101e 0x22620883c9073e) (w 0x26dc0f483530cf5 0x11ec140828904e6 0x143ef849f06d6 0x11b4149880e8273)) (q (w 0x340c2a583ad08ce 0x16fc2358c2902ea 0x1f7c19781390a56 0x15a41cf880d000a) (w 0x127c23d80030836 0x20341978a5a8007 0x4343bc4139873e 0x12dc57b83410252)))) (q (q (q (w 0xc09c880f0962 0x2034197841b0fea 0xe0448569073e 0x205a044c139101d) (w 0x1aba086c5670936 0x237435888f10252 0x80c233803104ce 0x2241cf880d065e)) (q (w 0x152c1a289da8273 0x119c01883ad07e6 0xe7c406832f0406 0xe09c80890006) (w 0x6f4001856d0219 0x1f7a001c0050fbe 0x202a044c005037a 0x164c405410d80f2))) (q (q (w 0x5d618482fc8273 0x14cc08686dd15d2 0x205c16381d90cf6 0x1fd4198832f0272) (w 0xd3c1cf880d0112 0x4a40c5410d9016 0x24e409284bf01b2 0xe7c40680890fea)) (q (w 0x1f1c00287df1016 0xb1c33d807b021a 0x202c1a7810d0f8e 0x4e601884b0821b) (w 0x1ac41298687189d 0x51417e87790e6e 0x49c09280d9027e 0x20340018819065e))))))) (q (q (q (q (q (q (w 0x253c0ba41b5873e 0x6d440788770d3e 0x4341cf880d065e 0x3632001c0031032) (w 0xbf406f877901b2 0x1641ce869f129e 0x2034197810d0006 0x22604487f5073e)) (q (w 0x253c04484b9101d 0xc02c839d0d3e 0xcbc1cf880d021a 0x1f1c12282308007) (w 0x203420e867b1272 0xf54442802508da 0x164094813d0e6e 0x1f7c19781270242))) (q (q (w 0x9c33d4089800a 0x3ac07480e70b46 0x43600287df0006 0x91456c40898112) (w 0x22440580830f8e 0x1cdc094812700b2 0x1f7c0868121027a 0x11f2044c80f000a)) (q (w 0x9b4086c0030662 0x2243bc8131124a 0x22640780050fbe 0xe72098c34d1015) (w 0x1cda0bac32f11f2 0x5d402c805f118a 0x1cda098c1310112 0xba43bc812d0d2e)))) (q (q (q (w 0x4b604481290966 0x13a2098c1310f8d 0x14c13686cb1176 0x4c440a8331021a) (w 0xa098c0050fbe 0x1e820bac81d08fe 0x298436f8687025a 0x205c252844f1032)) (q (w 0x6740018331065e 0x6d600287df0262 0x23c41ce80590471 0x202c3d0867d1296) (w 0x224197834d025a 0x17ba044c0050fbe 0x113c1c4850d1a9a 0x121c40680891032))) (q (q (w 0x6743fa8175036a 0x22609880050fbe 0x1b2c43c84f70bcd 0x205425580530b76) (w 0x5d400183310112 0x21e40d7818e8113 0x14000833109d2 0xcda000c1310432)) (q (w 0x6742bb8d4905c2 0x19843228001102a 0x1b2c1ce827900b2 0x14c351826d052e) (w 0xcbc1dd810d0956 0x143ef80070662 0xbcc0ba81310006 0x255a000c80b0112))))) (q (q (q (q (w 0x253c36c82670c02 0xcc419786a90956 0x1b1c2bc8643101a 0x400180890262) (w 0xe1a481468003 0x12c2002c13d0249 0xa455840078522 0xa62b88b4f0702)) (q (w 0x39ca035c06b024d 0x5bc0f14089827a 0x344e78c8e821b 0x922096c0e70022) (w 0x19f46b68131947a 0x18430841758196 0x2db2030c00100c6 0x86450e4063827a))) (q (q (w 0xc9c0d88500831f 0x6be34386250652 0x6ca0dac8d900d1 0x2caa0eec13f132a) (w 0x5043da41e38282 0x26542f241e98252 0x4a40a187891092 0x250444c812112f6)) (q (w 0x482101c41d1076 0x80c065867d03d2 0x4f46c841e9815e 0x11b416183268407) (w 0x14416789c08463 0x7a43b48069069a 0x8e63f783b90cda 0xd3406c8401180d)))) (q (q (q (w 0x1fbc11c89410106 0x4a448f4239801a 0x8e4008822d1712 0x1cc4f787d684e3) (w 0xee4094812700b2 0x3450e86b9015a 0x8e4138834d00d2 0x9c60948c7c8473)) (q (w 0x14ea11cc239058d 0x37c56f8273962a 0x9e6065867d0f12 0x1082140c2cf15bd) (w 0xc746eb8bf3113a 0x4f409f87471092 0x32c33e8c7d0252 0x7a43b488550f6e))) (q (q (w 0x8e4415841d1076 0x2240ee42938002 0x1fbc1dd86a318fa 0x8e441580e70526) (w 0x7a413c876883bb 0x8e620e883b03ba 0x1da4065867d0501 0x1fbc0ee878903d2)) (q (w 0x28ac3b441dd8472 0x2014494812903d2 0x23c3f741e983ba 0x2014494812903d2) (w 0x430b408f83ba 0x7a6000866483bb 0x374a11cc0011afd 0x43cb42798002)))))) (q (q (q (q (q (w 0xa4e00084488503 0x73a100c0010401 0x416c41cf8002 0x6000843a852f) (w 0x1d1c3e88adf0f11 0xb3c00780691156 0xb0e065867d0fde 0x1a9416142d98e42)) (q (w 0xb0e3b4808f05b2 0xb0c1cf80310c51 0xbd60a18a3885d3 0x10441748345028e) (w 0x1a0471942c38586 0x1822070c84901c2 0x21a42368a5b0a4a 0x14427484bb05a6))) (q (q (w 0x14c03489190d96 0x51c3f785450d52 0xd140de88630d22 0xe7c41d834d069e) (w 0x120443442d39092 0xe7c41d835508be 0x1044169882b1092 0x1fba174c2c70586)) (q (w 0x21c402a83b90c56 0x151c25785e68613 0x21a430481f10a96 0x296c386891906da) (w 0xc2423684090d52 0x1a44174834906c6 0x20ac07088491076 0xb0c163841105a6)))) (q (q (q (w 0x29f428142e9873e 0x384424883b138a 0xb643b4839f0062 0x104416982e9004a) (w 0x45a012c2c3058e 0x15cc45f40e1893a 0xb0e2b78724822f 0x12ca169c577194d)) (q (w 0x15cc08642138426 0x42608481a8821b 0x6a640285b91005 0x37aa0b7c16f034d) (w 0xb6615c832704a6 0x1cca174c3b90d0e 0xc263f787ed188a 0x21b218ec4791301))) (q (q (w 0x1822197c7ed147e 0x12a43a143318236 0x396a19bc7450da6 0x5841c685f91142) (w 0xd062fc8c09071a 0xdbe2a1860d0a8d 0xe26122805f0441 0xb021cec4d919cd)) (q (w 0x7ca1d6c5eb198a 0x7ce1f4855b070a 0x1a21c2c1430725 0x17fc03444019972) (w 0x79c630872e8807 0x70c1b444218ae6 0xbe2216c23b058a 0xd0201cc2f70072))))) (q (q (q (q (w 0x1a217bcab10702 0x5bc464443b9132 0xa5c15c416f83f2 0xa5e16488a283f3) (w 0x169a1aec35d0fa9 0x236c14e444989c2 0x11d61ac829288d7 0x28fa07ac0f51851)) (q (w 0x1d5a23ec9d911a6 0x6864048e3b0342 0x36645ac846d0f45 0x65a23fcc7d157e) (w 0x28c43d3419798fa 0x2d64179892918ce 0xa5614a87888937 0xee20b3c23902cd))) (q (q (w 0x127642387fb1d3e 0x306a211cd550845 0xc425944a98252 0x12ee46480688973) (w 0x8ec11e81c30749 0xc0c32c802c8387 0xe7c25480d90942 0x484500823d953e)) (q (w 0x19409243a58252 0x4a42a483a5097f 0xe940948196874b 0x1a40fa84108997) (w 0x36447d82ed0d7a 0x4a4090812518fa 0xe94044802d0952 0x1a4437389ba83eb)))) (q (q (q (w 0x179c6af80cb09ee 0xdbc175854b0d2a 0x10c40b0815d02da 0x344034802f0826) (w 0x226420880bd019e 0xe2c04484a90252 0x8f40fa80e1067a 0xe946cc84cb074a)) (q (w 0xa9a05ec129066a 0x71401a40cf80e6 0x45201ac09f0146 0x11fc226409f81ce) (w 0x15c04f87a3010e 0x8f42548d990252 0x1af202bc12917aa 0x1e641b782770b6e))) (q (q (w 0xeac63e816102ba 0x1a402b83a30062 0x12a409480e11132 0x33c6cc8089005a) (w 0x289202bc3a5047a 0x21e0948799013e 0x1c342e383950535 0x11b41ab8a5b064a)) (q (w 0x19f433682b504de 0xb240c480cb0772 0xd241b280d50d1a 0x38444c8069028e) (w 0x9c43d181510f3e 0xb411e84a90252 0x27e6cc80cf0112 0x21c03180930b89)))))))) (q (q (q (q (q (q (q (w 0x4a404f8799144a 0xe9405e8d990952 0x8f402b848d00ae 0xe940948197017a) (w 0x12a413882f080af 0xe9402b8129053e 0xd84217814680af 0x2802031c1290966)) (q (w 0x3744e68121008a 0x12cc2458062810f 0x21c031ccc70252 0x21e02b823d0252) (w 0xbc736816d05d5 0x10cc6aa841301a2 0x4a434b84a90522 0x1a2017c129096e))) (q (q (w 0x28a4148409397f6 0x331c04380570252 0x23c348405780ae 0x27e12e8068810f) (w 0x3542051c2150ac1 0x5a40b58133139a 0x3c00b808502da 0x12a409480571252)) (q (w 0xbc07b80c6801f 0x15c105800f00ae 0xbc152400f8252 0x248403180c70d32) (w 0x15c49484a9001e 0x2814090400f8252 0x12a409485490936 0x67a017c00f00ae)))) (q (q (q (w 0x15c007802f0d02 0x1a5423d400f8252 0x1a4435e8ba115ce 0x189c230824703b2) (w 0x164092402f8d1a 0xbe63e8799005e 0xeec35183d306a1 0xff451f86b280af)) (q (w 0x1a440b6816902d6 0x164065867d00ae 0x3c034802f000a 0x366419a879f0f2a) (w 0x22409e8b5918fa 0x140388124800b 0x163e8813d032e 0xbe22b86130dd5))) (q (q (w 0x1a202bc25700d1 0x1c1c43140639112 0x19f40fd40bd904e 0x31e35488f50196) (w 0x54c11240cf8b9e 0x25b419840d182aa 0x3860e18c2881ab 0x1dd43f684530fdd)) (q (w 0x3d407040f78fc2 0x247c61440e1833a 0x4564ec87f281eb 0x4ce39a814d0ead) (w 0x5364178a3f0fc1 0x5a6404894d076d 0x65e034819d0cbd 0x20ec41883d31172))))) (q (q (q (q (w 0xcb20cfc81f107e 0x1fea0e1c25307ca 0x716404894d0e22 0xa72070c57701c1) (w 0x73a0fac3cb08ee 0x7d416a861b0502 0x7ee1198776839f 0x21c2105c94d0491)) (q (w 0x8f642e87f3019e 0xba41248dcd0735 0x15dc03442578fde 0x9c6379806884bb) (w 0xa060a98c5f0f6d 0xd1a14dc40500d1 0xcca03ac57500ea 0x1a5214fca3d05a2))) (q (q (w 0x2fa152c009015e 0xd3c03340bf88de 0x197c0be8954854f 0x27604e8068856b) (w 0x32c33e8a3f0fd5 0x7542a9852e85d7 0x5ce1bc817283ab 0x1a213ec54b04f9)) (q (w 0x5cc1e342f1959a 0xcb6564806882e7 0xfbc2b587090869 0x134c302433587e6) (w 0x1854034434789aa 0x15c4187817286cb 0x81c337860882e7 0x25b422a8322840f)))) (q (q (q (w 0x946128832a86df 0x1fda195c9c50ff1 0xfb43d0438b9432 0x9461668250872b) (w 0x9fa1d1c375108d 0x145c21c427f85c2 0x159c6e1859d0ab6 0xc9c27b8b9c874b)) (q (w 0xda21d5c4a311de 0xcaa08bc11704b2 0xb2446b42598716 0x13dc1ce4369864e) (w 0xb961728dca873b 0x32c208bc573022d 0xcc16485bb04fa 0xda2019c8d715aa))) (q (q (w 0x31a13ec0cb0cfa 0x2d54282436990a2 0x5642d687b2876f 0x16c3bd415982aa) (w 0x103c00143cb9052 0xfb627285ea8007 0x24644a788f50795 0x20623980808797)) (q (w 0x1fb43f78d610b59 0x15e455143ef9542 0x10be6978068880b 0x4e2219c345028d) (w 0xf2c40f4139881a 0xf2412d89a28797 0x201212dc7f90656 0x10363fc873518ea)))))) (q (q (q (q (q (w 0x1aca0f5ce3b03d5 0x13dc251443993ce 0x16ec25544538bce 0x201454b838b08a6) (w 0x10e60ca843888a7 0x1fda0e5ce3b0395 0x27143f143cb8796 0x11fe394873a88ab)) (q (w 0x11fc1f287291075 0x1894731840d04ee 0xeec1dc836711c6 0x11e4304440d98a6) (w 0x1ddc1f283d088ff 0x13ea245c8050e6a 0x2d9430343398672 0x11e6065870f08f2))) (q (q (w 0x12363a684470eb9 0x126e396805b0e75 0x1ddc3fb83d507a1 0x11242ef44a38e6a) (w 0x112613b85bd1382 0x17e44a389e70165 0x20fa238c4710ae6 0x9a2254c809088e)) (q (w 0x64c034426982c2 0x12ae2b980688327 0x1a20f7c1ef00d1 0x1f4034419b8336) (w 0x21610c808480fb 0x7da11dc23b00d1 0x86413141f78432 0x6760ce806884c7)))) (q (q (q (w 0x1a203bc07700d1 0x1ec034407180e2 0x20e041806880f7 0x1a2265c2190af5) (w 0x86413244cd8af2 0x135e376806884cb 0xf7a26cc2191569 0x30b403443df8432)) (q (w 0x137610c85b289b7 0x1a2270c9e700d1 0x307c03444f3989a 0x13f6579806889eb) (w 0x1a227fc94100d1 0x2e2403445079a0e 0x144668580688a13 0x188a28dce9500d1))) (q (q (w 0x8642d445258432 0x14be10c86b88a57 0x1a216dc21905b5 0x24e403445319d62) (w 0x14de4c480688a67 0xe8200fc219003d 0x3cc03443a18432 0x150610c8a9081e7)) (q (w 0x1a2130c21904c1 0x8645ed43d987b2 0x15163b980688a87 0x1eaa2a7cd9100d1) (w 0x86438e45518432 0x155e3e280688aa7 0x27d2011c02300d1 0x86473e45618432))))) (q (q (q (q (w 0x15b62ca80688acb 0x1a22b8c83300d1 0xea40344573944e 0x15d664080688753) (w 0x22ca084c2190211 0xb4c03445778432 0x15e6552806885a7 0x258a1cbc39700d1)) (q (w 0x33f4034457b8432 0x48e09180688aff 0x8220c3c18700d1 0x8bc03442098432) (w 0x7060e08068845f 0x1a2115c22b00d1 0x65403441e183c2 0x16263a98068832b))) (q (q (w 0x1a22c7c58f00d1 0xbb403441df83be 0x16462d7806885db 0x1a2205c40b00d1) (w 0x864096410d821a 0x80e1018068825b 0x1a210cc42d00d1 0x1084034416f82de)) (q (w 0x8b611680688843 0x1a207ac0f500d1 0xb940344117822e 0x10b621c806885cb) (w 0x1a2070c0e100d1 0x1cbc0344405880a 0xce01980688873 0x1a212dc25b00d1)))) (q (q (q (w 0x11c4034407580ea 0x11c628b814680d3 0x251c62d8c4b0165 0x5f411f823a8167) (w 0xee433689c11146 0x165609d822c8a2f 0x145c12980710e95 0x10ec39a45979146)) (q (w 0x70c71d864d0b33 0x1fec06586ad001e 0x253440488051002 0xbb426d459d8562) (w 0x10ec2708e1318fa 0xbb60948137049e 0x2ca2cfc00f0255 0x12ac155847b0282))) (q (q (w 0x173c56780cf05d2 0x217442685230562 0x19f4546800f10e2 0x167c404884d0196) (w 0xaae00287348167 0x21f2174c47b0801 0x16861fd840503a2 0xbb62b3819505d9)) (q (w 0x1a3c09d8b2d0ae9 0x6541cf82c7085a 0x16b6100829c8b53 0x217429180c70b51) (w 0x2cc17682491352 0x167c1588809109a 0x92c1f0816685db 0xf8615c845707ba))))))) (q (q (q (q (q (q (w 0x20fc3a5807114a1 0x1c0451083e10f1a 0xd421f0c85d0f7e 0x78c41784e70a16) (w 0x196422c80d9043a 0x1b4427484c104ee 0x29d412086410c72 0xae46f682cd0596)) (q (w 0x21743df82b10492 0xee432e80cb0cfa 0x14c36583bb0d46 0x32c33e8a8d001e) (w 0x213443382ed1ad2 0x2cc2be859f1012 0x84a059c5230562 0x20dc1034213827e))) (q (q (w 0x8762888734840f 0x21c4158851105b1 0xb7a16cc0cb0cfa 0x10b4288812101ce) (w 0xb6615882d90252 0x2cc16c800f0b9d 0x20fa16cc59f10e2 0x11ec15f8d2b040e)) (q (w 0x1c3c5748399070a 0x32c1dd865b018e 0x159c42e85230562 0x167c40480b3001e) (w 0x8d46df420785b2 0x3c16fc3271bda 0xac410380cb0cfa 0x17aa059c0b305b2)))) (q (q (q (w 0x133c2d342079b6a 0x173c40242d989aa 0x81e164820685db 0x139c46084f71735) (w 0xa4a216c0530d96 0x5041164293884a 0x1dda212c5950916 0x96427c80690276)) (q (w 0xb3c3ab84250fee 0x1a63fd88050492 0x14c37b82d9018d 0x109613b8523018f) (w 0x2d341a0406980d2 0xa62fc83810052 0x1da40f1c0d903c5 0x173c515899b0cb2))) (q (q (w 0x11b4072434185da 0x1564053835708fe 0x90412182cb0c5e 0xaec0fa8a830cb2) (w 0x20ac15c832714ea 0x173c3db886300a2 0x19b437b82d90682 0x19f435a870f0cba)) (q (w 0x32c1dc805304ee 0xac40348ac105da 0x1b32028c00f0a46 0xd0625b84b30aaa) (w 0xc62063c277018d 0xd142c784eb067a 0x68c1a0433d869e 0x9ae09f826a8347))))) (q (q (q (q (w 0x3c05981a300a1 0x8ea1a0c40300a3 0x16843cc823f004e 0x20c1fd80fb0572) (w 0xee431281950956 0x8ee028839e832b 0x11b4214835904f1 0x20ec24b89c51442)) (q (w 0xae419387b710aa 0x32c387867d0b9e 0x9e61a08ac10476 0x1264183c3070f11) (w 0x28ac41d87470ed2 0x19f411d85cf131e 0x9e421782ed0196 0x146007805108f6))) (q (q (w 0x65412d80d909fd 0x13ea0cac3bb15d2 0x1e6420984e709ee 0x272c02986cb069e) (w 0xb6c0c4832b0792 0xac43fd8801032a 0x3920cac0b30992 0x2d9a072c83108f2)) (q (w 0x32c387867d08da 0x8ec21688448477 0xaec31780a701ca 0xe40aa821b0c32) (w 0x90c16482cb0cb2 0xae419384590482 0x9dc16c80c705b6 0x19f429184c9032a)))) (q (q (q (w 0xee4312866d0196 0x65605980530dee 0x7cc13cc4110865 0x1440ca81f388f6) (w 0x1ec0f78404832b 0xde428d859a80f7 0xd062b3855b07d2 0xea086c0570219)) (q (w 0x104c0a3403b913e 0xd3c536858f06af 0xfb423885ee8703 0x65600781948867) (w 0xe02238cb2d0189 0x2cc1a082b100f6 0x1441a0827900a2 0x28ac122813280f7))) (q (q (w 0x28ac24641338572 0x4cc6d583bb15d2 0x1ec26482db04d6 0x7cc0288195001e) (w 0x103c0a3407b80a2 0x2e84028413394da 0x27c6068092832b 0xcac1e483d50e6a)) (q (w 0x1440ca87fb0fee 0x3c29180c700f6 0x4ca0cac05105d2 0x14426480b3149a) (w 0x1b9451582928267 0x7d451083cf14da 0x1ff43fb87f90656 0x7ce06586b50baa)))))) (q (q (q (q (q (w 0x29c318823b01c9 0x86c32c8bf50576 0xb24165815503ae 0xb6419384590572) (w 0x32c33e81f304ee 0x14c37b83b90cda 0x9dc103832681cb 0x19f409980e50ff6)) (q (w 0x1ec02986f70196 0x3c0ca80510166 0xdfa072c0510782 0x29b41da83f91732) (w 0x19f4072807b00a2 0x159c0f380b30196 0xfea028c00f00a2 0xd34028407b81f6))) (q (q (w 0x7ac51d85988167 0xe2c4028809038a 0x31f413440e58ff6 0x38f207dc13b155e) (w 0x1744445859704a6 0x115c1a980fb0736 0x1cf207dc0050562 0x2474424813386b6)) (q (w 0xac4002899501f6 0x10ec1cd851681f7 0x3ec156840d00e2 0x6d42b780cb0cfa) (w 0x14405982b101ca 0x396129821c8167 0x36e404880501b6 0xac412482d10479)))) (q (q (q (w 0x2ce059852301b6 0x7bc26b81230ae5 0x3c059404d809a 0x6440b18d6e8167) (w 0x3ee0ee86470ca2 0x4ec4bd84e111f5 0x1fe417b87f68247 0x119c23683c907aa)) (q (w 0x48c71d81a1095a 0x1442b780050e6a 0xac44a688090ff6 0x58c18e877682c7) (w 0x1fec404894d0b7a 0x29c07d41638562 0x352c01c81530036 0x19f4333889f1382))) (q (q (w 0x58a00dca3f08fa 0x29e0078523018e 0x31e05382130165 0x7b474385f90f71) (w 0x31e0288809018e 0x137c29182d10035 0x6e063827700a2 0x23c425485f90801)) (q (w 0x84c3c683270cfa 0x3ee05980a70036 0x26a41c28081107d 0x84c00d878d01f6) (w 0x29c05980c704ee 0x173c438401b801e 0xac432681308103 0x20600d80810036))))) (q (q (q (q (w 0x19b431283910649 0x3c04040a78d0e 0x2ce158820a8103 0x1415f837d0005) (w 0x263c22c874b03a2 0x19f4312812b022a 0x2cc13b80cb0772 0x20400d80510562)) (q (w 0x32c33e82de8007 0x20400d82b10006 0x117c0284003801e 0x121c02840038006) (w 0x20612c87fa8037 0x20ea034c00f00d1 0x14c37b82d9019e 0x148c11d80c784ee))) (q (q (w 0x3c0018ac105da 0x14200dc01b00d2 0x3c00d800304fa 0xde34d80368037) (w 0xb24167812f0ead 0x514054876880d3 0x6d42e7899b1456 0x39445140a98036)) (q (w 0xc00d806980d2 0x39640285cf100a 0x1ca44cd83070ed1 0x31c31285cf1456) (w 0x39413b84250772 0x9f400d85230152 0x117c007800300a2 0x29fc0b3400380a2)))) (q (q (q (w 0xc22988028037 0x74403884050ff6 0x1fec1f582370e6a 0x2004401859d100a) (w 0xc06586e70562 0x2a6175886680a3 0xcca063c0d90cb1 0x192c14f80a90892)) (q (w 0x19b406587030562 0xc02986f70772 0x170c00d40e584ee 0x169c0ea854d159e) (w 0x1aa436c86e7097a 0x14c37b827705b2 0x6e065867d04a2 0xb2c385824d06b9))) (q (q (w 0x92405e882711fa 0x32c37381590036 0x218a00dc5d506d2 0x1bdc072801b09e2) (w 0x31c27f836900a6 0x6e028800304ee 0x1bdc00d895b0b55 0x14413b800300a6)) (q (w 0x9340ed401b801e 0xf412482b90596 0x2014128823714c2 0x1ff44008a971006) (w 0x1aa436c80cb0cfa 0x9dc241403d8006 0x50c0bf84b280a3 0x196205ec70f0cfa))))))))) (q (q (q (q (q (q (q (q (w 0x32c33e8a3f051e 0x9dc00183b90c4a 0xac402880a8818f 0xc1b4801b0346) (w 0x26fa00dc00f007a 0x14c3658801152e 0x14600d803d8006 0xc054c5cf10d1)) (q (w 0x9dc2db40e58036 0x3ec00780e481f7 0x29200dc01b00a2 0x96c0404051825e) (w 0x312c2a780d90606 0xb3c39a87570282 0x1b9c3fd824907d6 0x200c1dd8ae90196))) (q (q (w 0x36c040c8050006 0x1a6402808100d2 0x21a040cb6511dd 0xb4c391808100ee) (w 0xae422c823f03a2 0x9241b480c70592 0x974001806904ee 0xa0200dc00f0036)) (q (w 0xbb400d408182aa 0xb640678868810f 0x2ebc02986f704ee 0xee4312808704ee) (w 0x6e00780030036 0x1a2043c4290b91 0x14a41a5406985da 0xe2452f805f07ae)))) (q (q (q (w 0x1a60078068819f 0x32c33e829f064d 0x3c06dc0030562 0x1d620a807481cb) (w 0x1604430818d09cd 0x25d41ba89eb0002 0xee43128159049a 0xd1c15c80530d96)) (q (w 0xc9c16682cb0e1e 0x36e2000c0cb0cfa 0x160436288610566 0x25d43e983750072) (w 0xee431281590002 0xd1c15c80530d96 0x19f419382cb0e1e 0x10a445240018196))) (q (q (w 0x181c125835907b6 0x390c3a3870107a2 0x8b42ca81410f12 0xb3416582b90e1e) (w 0x1da4065867d064e 0x3942ea80011456 0xe6001801b00d2 0x10ec41d89951389)) (q (w 0x1da401c8115873e 0x1a400d8a2b0002 0x607285d50006 0x1d1403a80371c2d) (w 0x11b423b85831c46 0x242c4ba87d306ea 0xae42ea8159159e 0x1c3c1a383bb0d46))))) (q (q (q (q (w 0xd3400040378196 0xb2c01b8769022a 0xc00d8a2b0492 0x2122000c00101ca) (w 0x43d288410746 0x3942ea80030036 0x16406c811c8003 0x1184319899b0ed2)) (q (w 0x173c4318e311456 0xde001800100d2 0x20aa01cc5cf0001 0x8945f58061069a) (w 0x197413782750566 0x1edc1dc84590492 0x21a47188a8f10aa 0x403480370072))) (q (q (w 0x3a62000c00f0006 0xde0a1839f058e 0x1d9c3b4874f06e9 0x2f201cca2b068e) (w 0x1c3c01c40698196 0xc00080690196 0x600d80db0baa 0x200dc3ed133d)) (q (w 0x12c2004001801e 0xacc03089988073 0xae42db8beb04ea 0x18616583b90cba) (w 0xb2413b81890859 0xf2411f818680d3 0x38ec09181fa80eb 0xac440481690ff6)))) (q (q (q (w 0xaac0fd40bd818e 0x3ec40487fb1392 0x19f4158832f017a 0xf4205ec0030196) (w 0x1ddc15c808300ea 0x1d5c21d81230946 0xac43fd8249059e 0x32ac01140758002)) (q (w 0xae422c823f03a2 0x52c03a827701b7 0x2f400180010562 0x218403480a680eb) (w 0x1d401e80fb00d3 0x1d600183b9017a 0x1d2053cb650c09 0x28fc4044075801e))) (q (q (w 0x124c21b80d681cb 0xe1421d84e11472 0x1d5c65581430c52 0xae451582c9047e) (w 0x1d407282130492 0x52c00180cb0cfa 0x36c06340758002 0xc158807504ee)) (q (w 0x1d600780010296 0x1a4197403d807a 0x19f4158803d01f6 0x1d400183b90196) (w 0x15c2af403d801e 0x125c3fc40698296 0xb242f585bb073e 0x1fec072803d0492)))))) (q (q (q (q (q (w 0x10ca03ac0cb0cfa 0x1d5c03a894d05ea 0xac412482c9059e 0x29a03ac03d0002) (w 0x10cc1f4859b0a96 0x35e01e839e814f 0x21c24b839f107d 0x1d2c125863d0df6)) (q (w 0xb2c166843b07c2 0xc9c3df884d151a 0xf41a38a3f0572 0x36e065870f0cfa) (w 0x69c20582c709e9 0x18cc06c803d0aea 0x36c655802303a2 0xae411f80010296))) (q (q (w 0x8e03a80030562 0xe143c6805b107d 0xac4197876d0732 0x14402dc0010006) (w 0x28fc51583270592 0x32c387867d0046 0xeec57483b90c4a 0x15ac053402380ea)) (q (w 0x37b40028e2e80a3 0x19f415880d7147e 0xc1dc86250196 0x1c3c02840a78046) (w 0xc9c16482b9047e 0x20e2028c0cb0cfa 0x207a06dc8470476 0x55c03088210476)))) (q (q (q (w 0x35c02880db0b6e 0x40538347064e 0x32c387867d007a 0x14601180750006) (w 0x19f451f8a2b00b5 0xee431280cb0e1e 0x1d402dc3bb15d2 0x51439540a780a2)) (q (w 0x35e00083850726 0x6e3a281450035 0x84c24d8a031bf5 0x29742db815700c2) (w 0x263c16480d70036 0x29c1a38a2b064e 0x403a802300a2 0x32c387867d007a))) (q (q (w 0xeec57483b90c4a 0x20fa00dc00f0006 0x18f2011c49704e2 0x21c3a586fb0496) (w 0xb341f080230876 0x21343df8a8d0596 0xd1c51f82b9064e 0x31c065870f0cfa)) (q (w 0x2ca011c01b0166 0x24fa011c02300b6 0x1cc0bd83c706da 0x2fac0a6864107ee) (w 0xc9c32a8ded00c2 0x4ac42e87bf0572 0x137c05981d9017a 0xee4312801b0ad2))))) (q (q (q (q (w 0x4065867d065e 0xb7c01182b10006 0x32c33e82b10046 0x2001c00f0002) (w 0x3c001801b04fa 0xe20b82b68003 0x6e0b0815b089d 0x1f943f1846d159d)) (q (w 0x862011c0010fde 0x66c19684f302e2 0x133409e80e70b1e 0xf627f8083024a) (w 0xf459680550bed 0xa4298802309fe 0x2b2a028c4c9099a 0x1fbc3f987eb1542))) (q (q (w 0x14402986cb0002 0x256c44184e280b7 0xbc402a8849108a 0x14402986cb00b6) (w 0xf60ef803c80a3 0x8a02dc0510805 0x170406a40618b82 0x154065870f007a)) (q (w 0x14402d806105e2 0xa2028c34d099a 0xa62648023099a 0xb9c1708117029d) (w 0x49401e85310a12 0xa602880830052 0x16e266816f0175 0x1861c6841d09b5)))) (q (q (q (w 0x109c03ac083099a 0x13340148087869e 0x29e0e885008053 0x2ce26681e10751) (w 0xb142b18cc50bd9 0x1c6a05ecc3505ce 0x2c74304824d035e 0x35d40e8854d08da)) (q (w 0x1f942e087e30af2 0x43ee87e70fde 0x53a063c029099a 0xf41a28571017a) (w 0xb1c093858f024a 0xa4063834f0106 0xc22014c34d00a2 0x43f7873307ca))) (q (q (w 0xa60078028807b 0x1dd40da84990fc5 0xa400087dd026a 0xd1420984ea80a3) (w 0xa5457084a8817b 0xeec3438ae9014a 0x300421080750772 0x1440418029139a)) (q (w 0x144298833c80a3 0x146014808302e6 0xdb4296858109c5 0x1b64129873309fa) (w 0x14c35482b90d96 0x1cca03ac7eb097a 0x17040a287e31aa6 0x1fb43ba8075045a))))))) (q (q (q (q (q (q (w 0x133400087ef026a 0x131203ac0510052 0x14417884cd00c2 0x18603a808306ca) (w 0xb1c2c7830f14f5 0x1d41788061099a 0xd3400780510052 0x23c444a84fe8053)) (q (w 0x43f98b850e1e 0x15b40e0405188da 0x1334236805108b6 0x2ea028c0830052) (w 0x4d421a84710a7a 0x1f8c08680510fca 0x20c2178bcb0b26 0x1461a680290002))) (q (q (w 0x8cc1cd85950ee9 0x18600087f3016e 0x8b403081830fc9 0x18600080cb0cfa) (w 0x12ec2f7817d0739 0x131405b838d0592 0x1443f587ed00c2 0x4266860f0106)) (q (w 0x121420882b680c3 0x15e4041834f00b6 0x1334014805100c2 0x29b41ab4051869a) (w 0x136266804c80b7 0x41a780af01c5 0x133404384ff009a 0x4c02b80b2809b)))) (q (q (q (w 0x136a02bc0290a6e 0x52030c4cd058e 0x106415b806900c6 0x15c40a740638b0a) (w 0x49c2f9812503be 0xcd403080570106 0x20c014859305e2 0x163c2c2805680c3)) (q (w 0x1841a780630806 0xd340288029009a 0x173c3f74029801e 0x4028c02d009b) (w 0x291459640578052 0xa9c560406180d6 0x2132031c0570052 0x18e02b806301de))) (q (q (w 0x49c0c780ad07bd 0x15a041c02900eb 0x312043c02900ea 0x21c005800d187a) (w 0x18c01484c905b6 0x21e4f887d680c7 0x18c056c05900e6 0x18e01480570772)) (q (w 0xb6c1c6807b02c1 0xa240c7407b8052 0x2b0205dc9350167 0x15c014805502e6) (w 0x2ea063c34f00c6 0x18c063807f00f2 0x18e00780570052 0x1fe09281451335))))) (q (q (q (q (w 0x63c06c826d10e9 0x1cc07840bb824e 0x1fc3fd40c780b2 0x18c05480550176) (w 0xee405680570052 0x3c1a7802900ae 0x1e9c6cc877e80af 0x43c3994063887e)) (q (w 0xa6408f813d0276 0x804102407f8002 0xc9c23780df02ca 0xeec47186350c92) (w 0x1dd2056c0cb0cfa 0x1e4c3ee80ad00fe 0x1ec3f180290fce 0xb7c3f2407b8002))) (q (q (w 0x32c33e805700f6 0x1d5203dc0290002 0x2b8452e8ded03c6 0x1fcc3ee807f0eea) (w 0xa4065867d0002 0x1ee000807b0fda 0x19f403d80731bd9 0x1ee1a780290196)) (q (w 0x20c03fc0cd1325 0x15ac01483b303ce 0x1e32041c07b00ae 0x20fc22080d5815a) (w 0x19c004885d0f7e 0xa403a81e68013 0x35e03d80570ad6 0x1d2c06dc2450fad)))) (q (q (q (w 0x1ec1dc802900ce 0x39606b807300b2 0x1232073c0db0e79 0x2374124814305ba) (w 0xb6c1dd8ae90426 0x39407381e70992 0x20c06b805900e6 0x1ec02b856b0772)) (q (w 0x263c3a540838052 0x19f406b80730106 0x15a041c0290196 0x19c3fd807f066a) (w 0xa404183b31012 0x226c45e407f80f6 0x1a2c093805900e6 0x24436844b071a))) (q (q (w 0x261dc865d00ce 0x15c19a80bb108d 0x1ec041807f0012 0x285c24e40d78052) (w 0x2b84382872c81cb 0x39e065867d05ba 0x38b43a582450441 0x39c6d58b9681df)) (q (w 0x1cc07280ef0426 0x1fc00480d700b2 0x1ec02b83b90cba 0x3c1a780290106) (w 0x10440bc4009869a 0xfcc53683bc80af 0x1fe176802880f7 0x132401482db0045)))))) (q (q (q (q (q (w 0x27c403980748047 0x8c1a780290572 0xa400083ee8047 0x2a406380ba8107) (w 0xd3c01483b90cba 0x8e03f80230106 0x164a026c0010099 0x134014407f8046)) (q (w 0x1fe423681a88107 0xa43fd8799071a 0x812054c07f069e 0xcc442a87890b5a) (w 0x2041938d6d0652 0x227c47f867d0e1e 0xbe431a88e30cea 0x3a4136867712da))) (q (q (w 0x1e4093818f01b2 0x1fc0548519071a 0x2cc0148083069e 0xa40118083069e) (w 0x8ec3f14023869a 0x1e203fc38d00f3 0xd3c03f8795083a 0x1e600480010fca)) (q (w 0x4442cd85431959 0x16c1bc855b07d2 0xd3403a83df00e6 0x15ac0f3834f0052) (w 0x1e401180758012 0xd3c295802880ff 0x1f2c13140a980f2 0x49c0018073035a)))) (q (q (q (w 0x113c5eb8ccd02b6 0x1294262838d0152 0x1e4307834f0052 0x1fc00480230ad6) (w 0x15c1f48a7a8007 0xd3c2b582c701c6 0x8c03f800300af 0xf7a001c0010012)) (q (w 0x2f4014804d069e 0x130c28240238012 0x20c1a78345031e 0x8e00480290046) (w 0x237415c81451c09 0x8c00180290002 0x1ec262802300ea 0x8c004856b0c1e))) (q (q (w 0x164c02b40038006 0x2400080230006 0x1d52001c00f069a 0x70c22287330876) (w 0x1fbc3f980cb044e 0x272004c0030002 0x1152004c009032e 0xeaa011c001036a)) (q (w 0x1fb400480cb0cfa 0x1fbc0018ce30046 0x1407b40238002 0xa60018001007a) (w 0x1474001833906a9 0x8c21c800905ca 0x3902004c023032e 0x2b3c0388a410f36))))) (q (q (q (q (w 0x8e00183d3132a 0x1a5420e84a1045d 0xc21c85a3033a 0x211202bc08f007b) (w 0x1d600087e5056a 0x38416480710265 0x14c36580750f3a 0x1f9401e8589109a)) (q (w 0x2600488490002 0x91c4ce86db0b19 0x2467188b90fe6 0x1d600087ef0006) (w 0x2203cc57b0589 0x29643fb407b8b9e 0x1f5c1ff407f8006 0xd7c2c387f68107))) (q (q (w 0x19f434288f111c6 0x276001896d1ada 0x23c2d1802700a9 0x21a02ac07500f6) (w 0x1e22043c0591912 0x1284074819f015a 0x14d43488087024e 0x21543db807500aa)) (q (w 0x1ec1dc808f100a 0xf7a02ac0030012 0x23c2d18009004e 0x2512054c07500f6) (w 0x49c02c8c8913e2 0x692059c08f0942 0x10433b80a111c6 0x22409388b701b2)))) (q (q (q (w 0x23c11f89f11912 0x265420f80828177 0x7f433b40bd9056 0x22409388b701b2) (w 0x1c7c05d80bd1912 0x2cc41d84ef135a 0x2a429a83490d22 0x201400485a302fa)) (q (w 0x1ec001882b011e 0x24560807500aa 0x2420180288013 0x156004839e8053) (w 0x25b4044890b157d 0xa402a802306ce 0x24d444a85328047 0x1f403b89348053))) (q (q (w 0x2f743f1405581c2 0x4671839f048e 0xbfc36740758006 0x27404481c70772) (w 0x2403a839f0006 0x100a011c023048e 0x2c01440758012 0xb2435a850711e2)) (q (w 0xa62368231053a 0x1e2406c818b06ed 0x26540388089024e 0xe7c41d83710052) (w 0x1fbc402882b011e 0x21a400180090002 0x2f72014c02300ea 0xa4001899513e2)))))))) (q (q (q (q (q (q (w 0x19dc574821e8053 0xa4044878901be 0x43f7883b08da 0x241cf8023100a) (w 0xa607f81fe8047 0x11443bf80890ab9 0x100c423811b1aba 0x1fec1cf88491062)) (q (w 0x401187e50006 0x8c42485cf0012 0x1c3c2338b848013 0x43f980cb04ae) (w 0x107401e40238012 0x1cb203bc02300eb 0x2944518adf04a6 0x2bc30f82c90d4e))) (q (q (w 0x10e4288869515f6 0xee434380230012 0x1cd203bc00300ee 0x20243fb88010912) (w 0x1dc02b407b8006 0x155425840238046 0x15e02986f7076e 0x15c33e870f02fd)) (q (w 0x1d40da8aa10196 0x15e00480230002 0x4d43f184470ee9 0xeec57480010fba) (w 0x226288800880ef 0xf4209851d09f5 0x9cc193409d85ca 0x2a639d872d01be)))) (q (q (q (w 0x24011809d00ed 0xc4003402380ae 0x8c1cf40078c9e 0x37c2338ad680af) (w 0x1dd412b83bb06e2 0x1f8420187e30fda 0x2400087dd026a 0x1de02b80230006)) (q (w 0x187c2bf84e11269 0x144403d409d827e 0x241c16e878c80f7 0x2a405282531146) (w 0x1ec1dc8687006e 0x15c00483f512d6 0x27404480770046 0xbf201bc00900ee))) (q (q (w 0x20ec434837101be 0xdc3c488051056 0x100c1dd8ae9013a 0x8c02b80770006) (w 0x140c18440378012 0x42018031000e 0x15c01180030012 0x15d449a4037806e)) (q (w 0x15c04e810500ef 0x31c201bc009006e 0x15c001800b0062 0xda02bc0090046) (w 0x8e0118057058e 0x316c1144037809a 0x39b2026c145128e 0x8c01b81450a5e))))) (q (q (q (q (w 0x9c2d140378012 0x9e00185530d2a 0x8e01180371335 0x1cca01bc08f00a9) (w 0x1fbc15c82530a22 0xe5402ac0090002 0x8c02a80370046 0x4940228e808047)) (q (w 0x8a01bc1430d4e 0x51425f40558b9e 0x266c0a28b590d22 0x8c02a808f0012) (w 0x8e16389a08013 0x227c0be8a0905f1 0x37c02f867d128a 0x1e1c3a28839189e))) (q (q (w 0x17419f84b280ab 0x366449a4057828a 0x1146f7405d939e 0xb9c090812519f6) (w 0x273c09b8062808b 0x1141278a95020e 0x1372031c12916b2 0x494283863b1d02)) (q (w 0x31f44bd80e905ce 0x4a40318549087e 0xd2031c001005a 0x17ac27282911946) (w 0x37bc0328a310082 0x1141e1805719f6 0x3c004403596b2 0x15e11c8bf48013)))) (q (q (q (w 0x2a2415c8be7170a 0x32c471867d0e1e 0x381c03c407b8776 0x10f413d407985ce) (w 0xce01980088113 0xe6c3aa8445005d 0x2400087e50fe6 0x2401c829a805f)) (q (w 0x2760df82028073 0x10ec04f8039005d 0x240a5809300e2 0x118c75a87e2805f) (w 0xf5430786a10366 0x1f843f9873307ea 0x52c00180010fca 0x2ce03a80398012))) (q (q (w 0x31f422080670f4d 0x77c09d897b09c2 0x17dc21c82a48177 0x1d7a05dc0bb0006) (w 0x1ad4374884d0f82 0x2ec05ec0030cfa 0xbc01c80cb0166 0x1f8403d87f2805f)) (q (w 0x43c987e70fca 0xbc29280398006 0x1e1c5708766805f 0x115c16b801880f7) (w 0x1c1463583890446 0x1cd402f824507aa 0xfc400187fd0fee 0x1974065867d0776)))))) (q (q (q (q (q (w 0x11a43c340198772 0x11a43bd40bb8e8a 0x39d407740c78e72 0x67432d40d78006) (w 0x24038843b072e 0x8aa059c02f0166 0x1dd4222846f01be 0x1f943f987e30eaa)) (q (w 0x2741cb819d0fba 0x1c421d809f07b2 0x242b480010126 0x11b42358dba80e3) (w 0x1ccc3f183d51a62 0xc00087e50fc2 0xbc0598071032e 0x2760f48bf480e3))) (q (q (w 0x24d201cc03900e1 0xbc29a841d0052 0x334399409f8072 0x26f445740b38002) (w 0x38602986f70492 0x2ca072c2450e89 0x10742d140e181c2 0x39d4122894502fa)) (q (w 0x2cc00180e10e96 0x1cf204fc071013e 0x2bc73640b3819a 0x3860e581410242) (w 0xc03f8dfb0c65 0x4840328a0081df 0x2b2078c141024a 0x31bc1f1874f0ec2)))) (q (q (q (w 0x2b43a640f7888a 0xf24481874f0eba 0x3c407b84571bfe 0x32c38180090ad2) (w 0xbc29a805d01c2 0x20fa078c09f0072 0x3c442e87bf01aa 0xe429a805d01c2)) (q (w 0x1742fb802f013e 0xbc01c8535013e 0x3a44bd80bc80bb 0x1c4001812d126a) (w 0x17401780390a6a 0x62017c09f0196 0x20a00cc809088a 0x2a402f824507aa))) (q (q (w 0x6406380cb0cfa 0xbc00cc00314ce 0x17401c809f00e2 0xbe038805d0166) (w 0xbc0a28dbf0011 0xe1403a865a8073 0x74a02ec02f0012 0xe412482b905ba)) (q (w 0xbc004838500ba 0x1d6483878c80e3 0x1d2c02e81b9048a 0x176017803900e2) (w 0x32c3ba870f1d49 0x409a87f30fc6 0xbc109800880e3 0x5dc0e486288107))))) (q (q (q (w 0x27e0a188eb096e 0xb7404f848d1465 0x20c01c84210492 0x17403883bb15d2) (w 0x92204fc009005e 0x1002054c0031162 0x174004809f098a 0x1e3457484a8813f)) (q (w 0x27c02e80830776 0x1cd451982ee813f 0x31e1c4872a8167 0xbc0388027013d) (w 0x17c06d40d580ba 0x36e00187f70e6a 0xe2439d8a630e59 0x1ba078c3b90cba))) (q (q (w 0x92416482dd006e 0x174038800901aa 0x20c03a402f805e 0x27c017874b048a) (w 0x6ca017c00f0072 0xa64101873307aa 0x1a8400080030fc2 0xb2405b403787ea)) (q (w 0x342ba80ed0dea 0x3600087e5006e 0x1a201bc13b0089 0x9fc20980150292) (w 0x10e41728033007a 0x241098063001a 0xd805e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1695930),(2,15033671825),(3,616566683599811958333391380594),(4,1966266),(6,102265118416942),(7,33),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(12,5030577379784545513990721873764384),(13,9187564043220945027206),(15,126455045496879),(17,123707340234866),(18,131953945624688),(19,8486484160892023758895),(20,14698029195),(21,1080987069898670224),(22,12214255649),(23,16644522099),(24,121510666289266),(25,1121523313290887200),(26,75263934134606782912405618),(27,1121496923066540166),(29,173189792235552),(30,837770145803690030),(37,16846266539),(38,123709756465297),(40,131953609588783),(41,420),(42,318540520612950779045008559213729288675360),(43,247617327739620395211049787426),(45,1121528812057813107),(48,119859250864263),(49,136904231567393),(51,1035928528602734689),(52,9187564032779745599534),(53,10335953031),(54,481935193209544730),(55,132506251886616),(59,824243404003164206),(60,9187564042673672364079),(61,11806970135259026235498),(62,9597673518),(63,1053944572620955691),(64,166042362306595),(66,7600707155339020124207),(67,130875075234677994501300256),(68,2434178864865358158075284754210834),(70,1008923428546789520),(71,16107331696),(72,9187564043223831101620),(73,132502560841774),(76,106393737249296278226206736),(77,34156102444244244965482528),(78,247613398103517349160107237410),(81,131957302051005),(82,15100739608),(83,6369100025498135586748843514232872),(84,837753101695434784),(86,30226724568576032986365981),(89,792356585406332904676314701856),(90,7822140148965404983432),(92,104581233990652159331631224),(93,1053928084376207407),(94,1020137554037092685531139145760),(95,3579078218551633723421),(98,13892796551),(99,91279507839664690599116824),(101,413),(102,3154378769),(103,911224825362320089969479507985),(104,166029410197518),(107,91283050019909639678656559),(109,130873082986316928653844512),(110,85772108693537),(112,41210611668881688965441835406289485856),(113,80273610948662),(114,1053921484755836975),(115,5756032735867329314841),(119,70730204065627241917669423),(120,65892213201710068412047402),(121,1008892088773967918),(122,127005874307104),(123,41210611668872620877938940741713092640),(132,8892384585907574980655),(150,113260234956847),(154,123707273224246),(156,1085491219885834354),(163,14228750536),(165,16175194158),(168,80273610948643),(173,91819019944070),(174,94018043199622),(175,98416089710726),(181,95117554827398),(182,99515601338502),(186,1117024661197414432),(187,132506252378321),(192,1013431426220671090),(194,29319845682389375690997777),(199,1035928531555631151),(201,100616656707630),(205,100616522227758),(213,126457663258778),(218,15772377134),(219,70730425570698803507068954),(220,15101288605),(221,12282372265),(222,12550856818),(230,128103306305670),(231,58488060295680909584238072413102014489),(239,10537230382),(243,15973834866),(251,1053936882281431087),(252,3689785682599610654746),(255,10335953035),(260,6899906521473616003119),(262,50583642431514),(265,16175079581),(267,3579078218551633723418),(276,824246702538104970),(280,436899197003169824),(282,1117016414861140025),(292,458784),(298,11806997171143864344608),(303,8892168412026620747834),(304,70729060223369592003510319),(305,797231703320035375),(306,1080961228892078127),(307,190221686366282),(313,100609273831450),(319,136901480063123),(321,1121520564580032626),(323,102816619585650),(325,842271545871089778),(326,1121525512046796914),(331,12415533088),(334,1585320401323032608),(336,12685074613),(337,8781713142956679372847),(340,8486484175187420495987),(343,8265123215508995792923),(348,393248),(353,71032915280008501645238386),(355,1204338),(369,75566128853659827435700378),(370,136901479964718),(384,247723820176318481),(386,1531950),(396,13893206163),(397,1080966725309087856),(400,770141927713800206),(401,579423646275164647812227661871),(411,70730646769464017850589200),(413,1085466478256726161),(417,132505379938449),(419,3113061),(424,183623811194894),(435,53332488618016),(437,1085494518957400233),(439,338961285193283573460722667759551717433376),(441,102814740168732),(442,36271980955053269495070752),(445,1121528814340014249),(447,136905372565688),(449,126457662742662),(450,132506252435609),(461,136351656902713),(463,1794162),(464,75264524655623515695136815),(466,9187564045424129343602),(470,136901681414327),(471,98967590600871),(474,1035951623313670344),(476,432),(477,428),(479,8892366595152189915296),(480,16175161458),(485,126039150752949568481230926),(486,69520835506133846053937167),(494,53332488683552),(495,69520097640875602649964591),(506,424),(510,9187564043223227007144),(512,16779190318),(513,15771516974),(515,8265136755452319170704),(516,16845856882),(520,1745010),(525,132506654826610),(529,8043501076200182317171),(533,16846119026),(550,6174760986),(551,1121528813870399654),(554,8043600124601229033504),(558,3947959048583153713169),(570,36271464338120168912289816),(572,136901546483741),(573,16846250098),(576,58830382391375),(583,123160135155868),(584,13892845707),(588,6107389981),(591,129208120270962),(594,15705333875),(595,12765628834750780792858),(599,16443531378),(602,132506252443793),(604,1013429776751526002),(611,15705358563),(613,8855513644349823500335),(620,1126028562253635631),(622,69520097640875603253944367),(629,9187559539075991535731),(637,136904768651379),(640,6368958896100904042723409526079528),(641,1080984870673580113),(642,1121530463741853896),(643,828762946549137454),(647,102816619479154),(649,1121528813869990002),(655,614091106047884545611942690984),(656,7785513052),(659,101167351881842),(666,1040433780785995891),(667,1085468126852767790),(668,8121114716),(669,3959832602),(671,414381198799355918),(672,75566497644411816678342703),(674,72846377850447738092994606),(680,1035928531555704879),(681,126456119320623),(683,132502762119214),(688,1053962721878499375),(690,1053939631060500527),(699,1080943079164600352),(706,136901480063090),(712,71939720181057732524228654),(713,15772278898),(721,837770147146121331),(730,136904768725107),(732,508965587939352608),(736,15973703794),(743,7583686688),(749,72543851193608898044100723),(750,65892213201725462917111824),(752,229254281535514),(760,9224435015573008892019),(786,3547451),(788,15101296793),(795,3547421),(801,15973703867),(811,1657386792460615728),(813,136351656902688),(814,3547439),(832,12550643865),(835,3547457),(836,80273610948709),(840,1080944184179867760),(842,8486484171884657164403),(846,102816619257970),(848,3481935),(851,15100756121),(853,16779190479),(862,1053922586415644778),(867,15772278971),(868,508965587939614737),(874,1058466873409495179),(881,136905372786803),(882,8486484175187219120243),(887,8670811987839701573747),(890,1121516166331908211),(891,3449203),(894,75564763627946491797192819),(907,508965587939622929),(908,3579082731499056349216),(912,102816619225202),(913,1071953479747092526),(932,136901681406105),(936,684627416971264024),(970,819735405792378934),(975,927821796849270862),(977,981864992377716826),(979,1008886590141939808),(996,1121528813870252208),(997,1121528813870252205),(1003,15975704552955713945614),(1033,129205167079563),(1085,120960977551547),(1088,136901480038569),(1090,29319845682389374684241934),(1091,102816686727323),(1097,3383599),(1101,1116971880478548015),(1105,3758489632),(1114,1441214006924009504),(1115,8855419025868775497821),(1120,7785570354),(1137,3514721),(1138,2892097),(1142,522470889196224544),(1144,3383643),(1147,12987016787981838704672),(1160,13892796555),(1164,3416445),(1166,1117015865104793657),(1167,1515552),(1170,12282380320),(1172,12550668435),(1177,1053928081825964123),(1178,100615112966278),(1179,102814740168794),(1189,3383631),(1193,130307833176253),(1205,3481969),(1206,123159933321309),(1209,13892788369),(1212,4462655056206179551408873255616652),(1213,10537353369),(1216,63777848885280),(1221,111230030895666729744859183),(1229,131951059394592),(1245,1657386792527921199),(1249,13892845703),(1251,9224444022773874024587),(1252,11806461172968749006865),(1254,15100747918),(1259,72544183262030423676157994),(1264,120409074057386),(1266,16175161531),(1272,131951059410991),(1275,120409141239947),(1278,544988887400538144),(1281,15101190289),(1285,136351858401432),(1293,102814606057617),(1295,7600761199081552543776),(1301,3691249689),(1306,436899746691678225),(1312,981897974974750798),(1319,123707608735891),(1329,50031738830877),(1330,12416385161),(1334,136905372541043),(1335,1085495067303846033),(1342,10268844174),(1346,11476877451),(1348,12987052816778052313120),(1355,8634112156672665083962),(1360,8634112154473641828406),(1364,12550561934),(1371,16779141351),(1375,981863890114289680),(1379,15906644173),(1389,1121528814205984976),(1392,175929980854297),(1395,16779190507),(1396,3514715),(1405,12349530259),(1406,11806425144171730042905),(1416,24831221795),(1423,136905573933257),(1429,113810192154769),(1430,981886983818403975),(1452,10738606215),(1463,4169432579003828797472),(1488,16175161563),(1495,1414189110826254383),(1501,136904701304985),(1507,436899197539975200),(1510,102816619479187),(1515,136904701305001),(1518,436899197003104288),(1523,175929981050912),(1535,436899196935987217),(1546,842273196279382070),(1552,11585037213481465929757),(1573,10268844167),(1577,119857237205085),(1579,131957301944492),(1583,1360149213027319846),(1586,1080977169931051089),(1587,1008891537675518010),(1604,100615113023631),(1606,1261703),(1612,1013429777154179228),(1617,1013429776415981724),(1636,8855450586257318068368),(1637,128108541362310),(1649,8855364996965891448886),(1657,981899631557959818),(1670,136904768413877),(1695,15772475579),(1697,12349530272),(1703,50033081270286),(1710,8265123242997524987979),(1712,8633913996085943459883),(1718,175929444130848),(1740,10537279627),(1749,132506252337305),(1759,132506251952273),(1773,1121528813870096557),(1777,819738704729284624),(1780,355810211904356369),(1781,1116992772810154000),(1782,11807033199946923106336),(1785,34155733486838174024327200),(1788,55011437891658052736041007),(1802,995412626375909512),(1804,1117005969499996217),(1809,1053962166686457949),(1815,777501306706093033125370069039),(1824,927827291655610446),(1828,14020606488586513776718),(1844,1040432681274458250),(1847,100615716946054),(1859,981886983817895994),(1862,842273747645841542),(1872,1040432129773887634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ccc02f83d506a1 0xc3f087e5000a 0x1a8400482130002 0x2201cc00d07ea) (w 0x101c4bc40458dc6 0xff43e58ddb011a 0x6640938d0d007e 0x168c074850d0692)) (q (w 0x24002893507be 0x84c01b8003025a 0x3401c802f0012 0x49c0768026806f) (w 0x4b401b853509ba 0x36001800d0072 0x1f8c0da8aa10b49 0x16ec2a281d114c6))) (q (q (w 0xb2437b85eb0bde 0xae41248053047e 0x1f7401687750066 0x1d24019c0090002) (w 0x3ca01bc02f001a 0x34019803d015e 0x1a201bc037005e 0x9fc209801502ee)) (q (w 0xcc1728009007a 0x5601b802f001a 0x1dd412482c908f1 0x4016802f001a) (w 0x1f940a28dbe801b 0xae41228733001a 0x540048001005a 0x245d08026801b)))) (q (q (q (w 0x14ec54b85aa804f 0x92416482c104da 0x154c26e812701b2 0x5402986f7001a) (w 0x3600a800d004e 0x5600180ef0fed 0xbc022800f0019 0x1f8c23689fc801b)) (q (w 0x34004814b0b82 0x19f46f640278002 0x1f9401380050196 0x1f8a013c0010fe6) (w 0x1f9c3c987dd015a 0x9c3ba839f0002 0x9e000800d0fca 0x9c00483850cb5))) (q (q (w 0x92411a84b8805f 0x340018027005e 0xce006839e805f 0x2f409d891f1a85) (w 0xbc01980050196 0x19c5968c8c806f 0xe61dd8ae90172 0x1fec19382af04e5)) (q (w 0x19f401980370072 0x31a01cc02f0196 0x2a403d80e703b2 0x19f432e80d70166) (w 0x1340dc80cb0772 0x159c2158401070a 0xe4006802f0b82 0x4fc25c403d8012))))) (q (q (q (q (w 0xf40018039008b 0x155c28f404d801a 0xb1429385070326 0xae4124823f0592) (w 0xbc00483c10296 0x764078405d801a 0x541dc80db0176 0x5401884b4802b)) (q (w 0xc01e804d00ba 0x3401780390782 0xe607a80158012 0x271c093403d804e) (w 0x15a424f847b0586 0x342938e690012 0x19453e80f6809b 0x6471783dd01c2))) (q (q (w 0x149c734804d0646 0xee412486250592 0x3401b896d0006 0xf40198027002a) (w 0xdc423681848033 0x9e3fc88030e6a 0xde711845d157d 0x208439e845d108d)) (q (w 0xe601c802e807b 0x15a42e080030089 0x5400c8009001a 0xdc402f853e808b) (w 0x1fe44018e870e6a 0xe402281e70fee 0xbc2e080030046 0x2400a8569001a)))) (q (q (q (w 0x19fc570404d8032 0xc417877b0796 0x156072805480bb 0x1540ec8de90bb9) (w 0x50c037804d00ba 0x79c00180230972 0x3402280190b82 0xbc00480150ad2)) (q (w 0x1c8a00ac00f0072 0x8fc0d8824b014e 0x22141188bdd00b2 0xec002873307aa) (w 0x100c3f6837108da 0x3400a80090296 0x1f8401687e70fba 0xcc3f187e50006))) (q (q (w 0x146fc40198002 0x1f8c3f280030fc2 0x6600c80010066 0xa7411f83c90749) (w 0x178433f86b70652 0xb400680150012 0x1f8c06f87e508de 0x643ba87dd0066)) (q (w 0x22c39940238002 0x24c194810b053a 0x358434386370d6a 0x2fc35888f103a2) (w 0x8c3f68371094e 0xcc3f1846f01be 0x243f280190eea 0xc3f0802d0fba)))))) (q (q (q (q (q (w 0x12643ee40198002 0x2400c82130eea 0x6600080330fc6 0x1dc03e819b0b21) (w 0x641e0800101c6 0xb1c004814b001a 0xbe00681df0047 0x18c1e08005004d)) (q (w 0x3400480150066 0xe600187f70ff6 0x240308d990035 0xe40174045802a) (w 0x23b405580888073 0x9145d782fb178e 0x290439c875b0076 0x440f882900fe))) (q (q (w 0xcc01780630baa 0x2400680150782 0x49a026c0390006 0x2ebc06c826d0aa2) (w 0x1cec1b8803b042e 0x1d1202acde90e8a 0x1540ec883917fe 0xf04026803700ab)) (q (w 0xcc01c8063001a 0xbc00c8079000a 0x1401e8009002a 0x18c004800d0782) (w 0xc0178039002a 0x3047508118806f 0x98c10887cb011a 0xc428987490376)))) (q (q (q (w 0x5400685850122 0x4b401b80450012 0xcc00c8003005e 0x155c29b8012805f) (w 0x4c00680228027 0x6400a800d0b0a 0x29941d640138012 0x24d409380410142)) (q (w 0x184644825f0686 0x161403187f7004e 0xf0401780330646 0x3416380030822) (w 0x54009801900f2 0xec61040238012 0x9e3bd881f1052 0x284532801f0589))) (q (q (w 0x63c09380410676 0x1846448343126a 0x1e4011802700aa 0x16140318411058e) (w 0xc009832312da 0x541e0802f0066 0xdbc004800d0032 0x18c019802f0026)) (q (w 0x3400a83c10006 0x1cfc28040038012 0x904122862503b2 0xae41dc80bb0362) (w 0x51401a401f8492 0xb2412287350047 0x6400782490572 0x54001800d0026))))) (q (q (q (q (w 0x7c1648022804f 0x4013800f0492 0x3400980190782 0x2400a80030426) (w 0x2001c2f30003 0xc540004009804a 0x4e2fd8000801b 0x200ac1f10001)) (q (w 0x40c00040198516 0x8e0808000803f 0x2012c0fd0001 0x3e4000402781d6) (w 0xce1868000805f 0x201ac3110001 0xc2c00040378626 0xee2fe80008073))) (q (q (w 0x201ec4090001 0xa140004041850e 0x1360f28000808b 0x202ac3170001) (w 0x24dc000405d9252 0x186527800080bf 0x2031c50f0001 0x136400040678daa)) (q (w 0x1be60a800080d3 0x2038c41b0001 0xa0c00040758d8e 0xe0018c6680ef) (w 0x203dcaa90001 0x34fc000407d93ca 0x20e50d800080ff 0x2044c3730001)))) (q (q (q (w 0x1a04000408b8636 0x2462a08000811b 0x2049c2610001 0x204c000409f979a) (w 0x2a63218000814f 0x2055c87b0001 0x158400040ad910e 0x2ce3778000815f)) (q (w 0x205bc1bd0001 0x1c8400040b98dfa 0x2f634e80008177 0x205fc9e10001) (w 0x82400040c193ee 0x3561828000818f 0x1e22000ce8d0001 0x1edc42a884903f2))) (q (q (w 0x36e671845481af 0x37e26a84d30a41 0x22402f806d0f3d 0x1b6017802501b2) (w 0xd8415484310a09 0x12c41b185b481c3 0x1412070c0e1076a 0x28ac3ad40e5963e)) (q (w 0x15400683ae81cf 0xe1c00a85f0801b 0xd410a8c5680ab 0x19c00f801500aa) (w 0x73c19340158026 0x15a00fc2410486 0x238c5448539068e 0x2f9c065870f0776))))))) (q (q (q (q (q (q (w 0x15615c83b90d0e 0x134426989bb10a9 0x19e15e803880af 0x23a074c15d0171) (w 0x1ac07440eb8b9e 0x1d42076c0b301d6 0x94037808b15fa 0x214093406f805e)) (q (w 0x1a42078c0d501df 0x35b404740f39ada 0xee434380d501e6 0x73413280a081eb) (w 0x103c1d384fb0a2a 0x1da2050c46505c6 0xd9c07382cf07a6 0x275c19380e781b6))) (q (q (w 0x13402180a112da 0x1a1c05c81d1009e 0x262a021c0110772 0xb242f784f701ce) (w 0x10c01d896d064e 0x1b9c07a806514fa 0x3541dc80cb0d0e 0x10e03f806b000a)) (q (w 0x2e2026c0b301e1 0x1bd2027c011150a 0xec4f888a30592 0x3540788011009e) (w 0x3b2021c3530086 0x183a027c0d50026 0x10c02780d50996 0xb2407586f48087)))) (q (q (q (w 0x13e1dc8687064e 0x1e7c34888f70f4d 0xec02740a18f46 0x3544cd80d50086) (w 0x9c2e780d68087 0x354021804f81b2 0x21c123808e8087 0xee409380590fae)) (q (w 0x13c06a8043010f 0x35b43b4404381aa 0x954047c327059e 0xee4343899b12e6) (w 0x154a06bc04301aa 0x3544888935069a 0x35c02180e7869e 0x3ac0128e6e81d7))) (q (q (w 0x3c02180d7069e 0x1ea021c0d502ea 0x1ee0088083010a 0x83206bc17501a9) (w 0x3ae424883b116e 0x21e021808701a9 0x91c076c2970159 0x3c6043804301aa)) (q (w 0x36407880eb1055 0xd3c04380270046 0x21c012802f126a 0x3a2021c00f0086) (w 0xee01d80b9150a 0x35200dc01b0d29 0x2cc25286950742 0x6e01d80430036))))) (q (q (q (q (w 0xae4304854b0545 0x1c3c4b683670792 0x29b437240878196 0x25c3e4841d0826) (w 0x1740938085012a 0x10c06a801b0022 0x4c05980e88037 0x4840a08086812b)) (q (w 0xec06a865b12f6 0x21e02185690036 0x1e9c4e481ff0e79 0x354043884d0fca) (w 0x21e00d83b90d0e 0xee043803b0d29 0x6c01d807b0cb5 0x2b9c021401b81aa))) (q (q (w 0x323400d403b8026 0x1e656d80788037 0x135421485d908e9 0x23041248a1f06ce) (w 0x21c29c884c810f 0xe3c1d380c900f2 0x44c1368495029e 0x2fc207846712a6)) (q (w 0x12402380c10156 0x49c07181210052 0x49a014c0af0562 0xa4005806b018e) (w 0xec00d804301aa 0x3403385ee8017 0x113c2868047029e 0x38c6448bd71776)))) (q (q (q (w 0x48409382b10d2a 0x143453783fc801b 0x9fc02d80851102 0x3400880450aa6) (w 0x36093804301aa 0x9143a580550e71 0xee432e87d701a2 0x20c46ae8d4e8053)) (q (w 0x32240148821108e 0xa8401c402980b2 0x282c1b581f7075e 0x1ec2a9809f15f6) (w 0x340148011008a 0x2c25280d5024e 0x3234021801b0076 0x3603981268017))) (q (q (w 0xd3415c8245066d 0xec00580d5001a 0x98c1078038801b 0x35406680168037) (w 0x12c2b2859a8053 0x244400089248073 0x2c062800b001a 0x1a240a881f88003)) (q (w 0x9406c80890006 0x7e43be4003805e 0x14c37b8b11089a 0x9c4b681b701be) (w 0x401d80d90046 0xd3c00180008017 0x172000c00f0016 0x404a804d028a)))))) (q (q (q (q (q (w 0x1f400a89348007 0x1a52001c003083a 0x5140428011156e 0x406a81270242) (w 0x2caa001c0030026 0x1d4001400b828a 0x40a281208007 0x16d466484fa801b)) (q (w 0xee23985b8802b 0xdfa021c99b01a9 0x29b41da83f9123e 0x40218109089e) (w 0x3406a8003094a 0x514077400d8cb6 0x2a2021c01100ba 0x542ed8ccb09da))) (q (q (w 0x1b8c53681aa802b 0x560938c89002a 0x9243eb82dd1135 0x16464480150772) (w 0x3405281270086 0xa2006c0d50002 0x4006800b1222 0xe400d859a802b)) (q (w 0x2b1c1e284eb06f6 0x104c058806907ce 0x196c00883450632 0xc06a834d024e) (w 0x54000800d0016 0x1a9c646800d01ce 0xca001c00f0002 0x5ac0ae816d063e)))) (q (q (q (w 0xbc013802502be 0x4c5ac800b8006 0x382006c001028a 0x40098ab700fa) (w 0x15da008c0030046 0x561cd802701ba 0x5200dc9f101d9 0x6a00ac01315ce)) (q (w 0x5403e802701ba 0xc06a800d0022 0x1a1c5ac806e801b 0xe841df40118772) (w 0x12940078011096a 0x9c01181451946 0x406a81450452 0x34001802f004a))) (q (q (w 0x9240668de2801b 0x9c00680dd01aa 0x11cc36440118006 0x1af43cf80170116) (w 0xbc012805f0112 0x9403686bc802b 0xb24056401b805e 0x37400880298492)) (q (w 0x360018027001a 0x8a41cd800f0491 0xbc0128001028a 0x196a008c00d0006) (w 0x374014403981ba 0x3400880270072 0x7470a400d8006 0x742114011939a))))) (q (q (q (q (w 0xbc009800b139a 0x340a180030046 0x4400d400b8002 0x8c01386291932) (w 0x400681430006 0xc0400b400b8016 0xbc01287510f2a 0x280c06e80d5069e)) (q (w 0x2c0008003004e 0x341a78934801b 0xc005802f004a 0xf2438b86bc801b) (w 0x12dc0458075002e 0xbc2398dab1406 0x270c02f8089004a 0x2c000800d0286))) (q (q (w 0x7c3aa40018006 0xc82001c7e70fca 0x354093803700b2 0x3c1468001007a) (w 0x406a8009048e 0x2e00780d5009e 0x2c06a800f02e9 0x36000839e8017)) (q (w 0x238c00280cf0131 0x314c449894b12d6 0x19f434186851c46 0xf4c00788b51be6) (w 0x3c16780da8023 0x1d9c04d875c8027 0x35400680110026 0x460008009001e)))) (q (q (q (w 0x142dc839f12d9 0x252c4b580cf0e7a 0x2bf433e86831126 0x443af87e5108e) (w 0x4004800f01aa 0x390472440118016 0x25ac32b8c65000a 0x2bf433f86831232)) (q (w 0x20843ad87e11052 0x91c007800b0022 0x1606a80010012 0x1d72005c00f1455) (w 0x4600587670902 0xc9c33e88f104cd 0x23b2009c46d001e 0xdfc2dd838f013a))) (q (q (w 0x3c21e84430bd6 0x4c16482d50e32 0x1d543f1837108da 0x443c987e70fda) (w 0xf041cf800f01aa 0x28ac3f240138002 0x2c3f040178ebe 0x3c00b80130eb6)) (q (w 0x2c3ad4013800a 0x2e000839f0022 0x2c3c980030fc1 0x32c35a867d1146) (w 0x5c03e80d5001e 0x4c1cd8005001e 0x317c1e682208007 0x152c679854703a2)))))))) (q (q (q (q (q (w 0xa34257858b014e 0x1a0c072889312d6 0x91c25885030cfa 0x24003803115fa) (w 0xf0403f803d014a 0x3400080d50006 0x3541e08051001e 0x2b9c06b40058002)) (q (w 0x3c0028001007a 0x20e44998980800b 0x13dc2f386570b76 0x4fc3418b6f12d6) (w 0x12cc1238afd0792 0xc400482cf0962 0xc00080d5014a 0x1e007800d000a))) (q (q (w 0x1dd43f7803b0fc5 0x1c01687ed026a 0xc00680d5000a 0x140008138800b) (w 0x3c32d800d0006 0xbc05d815a8007 0x35405e809100c6 0x160008041007a)) (q (w 0x3542a980bb1269 0x104053807f0002 0xe00180050002 0x1aaa002c0010b26) (w 0x1aac0474007807a 0x32c33e8001007a 0x1fba004c0d50006 0x20400487ed06ea)))) (q (q (q (w 0xee4373865d00ae 0x3542ea80b70196 0xc000803d0d56 0x1c0ba4005800a) (w 0x35400080b7000a 0x3ca001c00f0006 0x5403280a111ca 0x3541a981250242)) (q (w 0xd3403f800d00ba 0xec40518034800b 0x49c024803f008e 0x104400a81470126) (w 0xf406a83530692 0x123c0a0802b0002 0x1fc00180050276 0x4038834d001a))) (q (q (w 0xe0c05a4005801e 0x504000808d0822 0x25cc00180831896 0x266c004c0050006) (w 0x922005c00f01aa 0x1f4005400d9bd6 0x34c0108cca8023 0xb1c061891f0bde)) (q (w 0x1dc001808d0822 0x4400284c70002 0x247451a8e18800b 0xe7c124896d001a) (w 0x240028003011a 0x400580070002 0x60425b4005801e 0xc0a180010c52))))) (q (w 0x9c18f4007800a 0x5ac0b680370066 0x270c248801902ba 0x184000803d000e) (w 0x2dc00180050286 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h30 h31 h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h108 h111 h123 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u35 := (R u99 Z1746 99)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4059,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1088 18),Z2055,(R u62 Z3194 62)⟩,⟨Z345,Z1265,Z2357,Z3616⟩,⟨(R u79 Z660 79),Z1482,Z2656,Z3854⟩,⟨Z924,Z1892,Z2872,Z3953⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4105,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R (R Z1153 u31 31) u55 55),(R u105 Z2109 105),Z3335⟩,⟨Z402,(R u82 Z1319 82),Z2448,Z3684⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u32 Z1623 32),Z2699,Z3882⟩,⟨Z963,(R u98 Z1932 98),Z2912,Z3997⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4133,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1184 32),Z2240,Z3495⟩,⟨(R Z509 u66 66),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2512,Z3765⟩,⟨(R u79 Z808 79),(R u98 Z1742 98),Z2748,Z3911⟩,⟨(R u82 Z1000 82),(R u99 Z1991 99),(R u62 Z2971 62),Z4014⟩⟩,⟨⟨⟨Z316,Z4153,Z316,Z316⟩,Z1227,(R u105 Z2320 105),Z3559⟩,⟨Z637,Z1424,Z2598,Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),(R u99 (R u98 Z1826 98) 99),(R Z2801 u126 126),Z3932⟩,⟨Z1052,Z2029,(R (R Z3094 u59 59) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4063,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),Z2060,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨Z362,Z1277,Z2368,Z3620⟩,⟨(R Z694 u30 30),Z1493,Z2671,Z3861⟩,⟨Z935,(R Z1899 u97 97),(R (R Z2881 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,Z1158,(R u34 Z2131 34),Z3357⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),(R Z2458 u64 64),Z3733⟩,⟨Z777,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2710,Z3886⟩,⟨Z969,(R u98 Z1943 98),(R (R (R Z2935 u41 41) u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,(R Z2247 u43 43),Z3510⟩,⟨Z565,Z1394,(R Z2538 u97 97),Z3786⟩,⟨Z816,(R u107 (R u99 Z1780 99) 107),Z2752,Z3915⟩,⟨(R u82 Z1010 82),Z2011,Z2989,Z4022⟩⟩,⟨⟨⟨Z330,Z4158,Z330,Z330⟩,(R Z1233 u96 96),Z2330,Z3574⟩,⟨(R u79 Z646 79),(R Z1441 u96 96),(R (R (R Z2620 u35 35) u55 55) u59 59),Z3827⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),(R u127 Z2837 127),Z3936⟩,⟨Z1059,Z2040,(R (R Z3119 u123 123) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4087,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R u107 (R u105 Z2093 105) 107),Z3317⟩,⟨Z379,Z1286,(R Z2379 u126 126),Z3639⟩,⟨Z707,(R Z1497 u95 95),Z2680,Z3874⟩,⟨Z940,(R u34 Z1906 34),Z2898,Z3982⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4124,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1168,(R u105 (R u98 Z2151 98) 105),Z3447⟩,⟨(R u105 (R u65 Z452 65) 105),Z1341,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3741⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨(R u18 Z981 18),Z1955,(R u105 Z2946 105),Z4006⟩⟩,⟨⟨⟨Z244,Z4143,Z244,Z244⟩,(R u32 Z1200 32),(R (R Z2297 u41 41) u61 61),Z3524⟩,⟨(R (R Z614 u75 75) u108 108),(R u32 Z1401 32),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z830,(R u99 Z1791 99),(R u62 Z2761 62),Z3921⟩,⟨Z1023,Z2017,(R Z3016 u126 126),Z4027⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4163,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1239,(R u62 Z2337 62),Z3591⟩,⟨Z651,(R Z1446 u96 96),(R u99 Z2636 99),Z3832⟩,⟨(R u82 Z907 82),Z1866,(R u127 Z2846 127),Z3942⟩,⟨Z1069,Z2044,(R (R Z3123 u108 108) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R u105 Z2100 105),Z3327⟩,⟨Z389,(R u18 Z1302 18),(R u63 Z2390 63),Z3668⟩,⟨Z722,(R (R Z1548 u96 96) u126 126),Z2691,Z3878⟩,⟨Z952,(R u34 Z1917 34),(R Z2907 u128 128),Z3986⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1179 u95 95),(R u98 Z2163 98),Z3488⟩,⟨Z491,(R (R Z1366 u31 31) u59 59),(R (R Z2487 u108 108) u128 128),Z3760⟩,⟨(R u32 Z797 32),(R u98 Z1736 98),Z2736,Z3906⟩,⟨Z995,(R (R Z1983 u35 35) u55 55),(R Z2960 u123 123),Z4010⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,Z1214,(R (R Z2302 u41 41) u61 61),Z3540⟩,⟨Z618,(R u32 Z1411 32),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2776,Z3926⟩,⟨Z1038,Z2025,Z3087,Z4031⟩⟩,⟨⟨(R u79 Z341 79),Z1256,(R u62 Z2345 62),Z3596⟩,⟨(R u79 Z656 79),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2652,Z3841⟩,⟨(R u82 Z914 82),Z1881,(R u127 Z2852 127),Z3947⟩,⟨Z1074,Z2051,(R u127 Z3164 127),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4060,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1089 18),Z2056,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u79 Z346 79),Z1268,Z2359,Z3617⟩,⟨Z664,Z1490,Z2664,Z3858⟩,⟨Z925,Z1893,Z2875,Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),(R u105 (R Z2115 u97 97) 105),Z3337⟩,⟨Z403,(R u82 Z1322 82),Z2450,Z3686⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u32 (R (R Z1627 u30 30) u31 31) 32),Z2700,Z3883⟩,⟨Z964,(R u98 Z1936 98),Z2921,Z3998⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4134,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1187 32),Z2241,Z3496⟩,⟨(R Z510 u66 66),(R (R Z1391 u75 75) u123 123),Z2513,Z3773⟩,⟨(R u79 Z810 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2749,Z3912⟩,⟨(R u82 Z1007 82),(R u99 Z1997 99),(R u62 Z2972 62),Z4017⟩⟩,⟨⟨⟨Z319,Z4154,Z319,Z319⟩,(R Z1229 u96 96),(R u105 Z2321 105),Z3561⟩,⟨Z638,Z1428,(R (R (R Z2615 u35 35) u55 55) u59 59),Z3816⟩,⟨(R u18 Z890 18),(R u99 (R u98 Z1828 98) 99),(R Z2804 u126 126),Z3933⟩,⟨Z1053,Z2030,(R (R Z3096 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2061,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z369,Z1280,Z2370,Z3632⟩,⟨(R Z695 u30 30),(R Z1494 u95 95),Z2673,Z3866⟩,⟨Z936,(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4110,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1159,(R u34 Z2132 34),Z3395⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R Z2459 u64 64),Z3735⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2719,Z3895⟩,⟨Z970,(R u98 Z1948 98),(R (R (R Z2938 u41 41) u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1196 32),Z2276,Z3512⟩,⟨Z574,(R u32 Z1395 32),(R Z2539 u97 97),Z3787⟩,⟨Z818,(R u107 (R u99 Z1781 99) 107),Z2753,Z3916⟩,⟨(R u82 Z1011 82),Z2013,Z2994,Z4024⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4159,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1234 u96 96),Z2331,Z3575⟩,⟨(R u79 Z647 79),(R Z1442 u96 96),(R u99 Z2623 99),Z3829⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R u127 Z2840 127),Z3937⟩,⟨Z1063,Z2041,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R u107 (R u105 Z2094 105) 107),Z3318⟩,⟨Z380,Z1288,(R Z2380 u126 126),Z3641⟩,⟨Z713,(R Z1499 u95 95),Z2681,Z3875⟩,⟨Z948,(R u34 Z1910 34),Z2901,Z3983⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4125,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1171,(R u105 (R u98 Z2152 98) 105),Z3452⟩,⟨Z459,Z1343,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3756⟩,⟨(R u32 Z794 32),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u18 Z983 18),Z1958,(R u105 Z2948 105),Z4007⟩⟩,⟨⟨⟨Z247,Z4144,Z247,Z247⟩,(R u32 Z1202 32),(R (R Z2299 u41 41) u61 61),Z3536⟩,⟨(R (R Z615 u75 75) u108 108),Z1404,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 (R u99 Z1792 99) 107),(R u62 Z2762 62),Z3922⟩,⟨Z1025,Z2019,(R Z3017 u126 126),Z4028⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4165,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1242,(R u62 Z2339 62),Z3593⟩,⟨Z652,Z1447,(R u99 Z2639 99),Z3833⟩,⟨(R u82 Z909 82),Z1874,(R u127 Z2847 127),Z3943⟩,⟨Z1070,Z2045,(R u127 Z3161 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1130,(R u107 (R u105 Z2102 105) 107),Z3328⟩,⟨Z395,(R u18 Z1303 18),(R u63 Z2396 63),Z3670⟩,⟨(R u79 Z752 79),(R (R Z1549 u96 96) u126 126),Z2692,Z3879⟩,⟨Z960,(R u34 Z1918 34),(R Z2909 u128 128),Z3991⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4129,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1180 u95 95),Z2235,Z3489⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),Z2488,Z3762⟩,⟨(R u79 Z804 79),(R u98 Z1737 98),Z2739,Z3908⟩,⟨(R u82 Z997 82),(R (R Z1984 u35 35) u55 55),Z2965,Z4011⟩⟩,⟨⟨⟨Z304,Z4148,Z304,Z304⟩,Z1215,(R u105 Z2308 105),Z3542⟩,⟨Z624,(R u32 Z1412 32),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2782,Z3928⟩,⟨Z1044,Z2026,Z3091,Z4032⟩⟩,⟨⟨Z342,Z1259,(R u62 Z2348 62),Z3613⟩,⟨(R u79 Z657 79),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2653,Z3847⟩,⟨(R u82 (R Z916 u66 66) 82),Z1882,Z2855,Z3949⟩,⟨(R u18 Z1077 18),Z2052,(R u127 Z3165 127),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4061,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1095 18),Z2057,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨Z349,Z1273,Z2362,Z3618⟩,⟨Z669,Z1491,Z2665,Z3859⟩,⟨Z926,Z1894,Z2878,Z3955⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4107,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R (R Z1155 u31 31) u55 55),Z2117,Z3339⟩,⟨Z406,(R u82 Z1323 82),Z2453,Z3688⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2706,Z3884⟩,⟨Z966,(R u98 Z1937 98),(R (R (R Z2933 u41 41) u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4135,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1190 32),Z2242,Z3503⟩,⟨Z515,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2525,Z3774⟩,⟨(R u79 Z812 79),(R u107 (R u99 Z1777 99) 107),Z2750,Z3913⟩,⟨(R u82 Z1008 82),(R u99 Z2003 99),(R u62 Z2977 62),Z4018⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4155,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1230 u96 96),(R Z2326 u111 111),Z3564⟩,⟨(R Z640 u15 15),Z1429,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u18 Z894 18),(R u99 (R u98 Z1829 98) 99),(R Z2805 u126 126),Z3934⟩,⟨Z1057,Z2031,Z3112,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2062,(R u127 Z3254 127)⟩,⟨Z377,Z1282,(R Z2376 u126 126),Z3633⟩,⟨Z701,(R Z1495 u95 95),Z2678,Z3868⟩,⟨Z937,(R Z1903 u97 97),(R (R Z2884 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨Z172,Z4111,Z172,Z172⟩,Z1161,(R u34 Z2134 34),Z3397⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),(R Z2460 u64 64),Z3738⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),(R u105 Z2944 105),Z4004⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1197 32),Z2278,Z3517⟩,⟨Z585,(R u32 Z1399 32),Z2541,Z3789⟩,⟨Z821,(R u107 (R u99 Z1789 99) 107),(R u62 Z2755 62),Z3918⟩,⟨(R u82 Z1012 82),Z2014,Z2995,Z4025⟩⟩,⟨⟨⟨Z332,Z4160,Z332,Z332⟩,Z1235,(R u62 Z2332 62),Z3579⟩,⟨(R u79 Z648 79),(R Z1443 u96 96),(R u99 Z2626 99),Z3830⟩,⟨(R u82 Z903 82),Z1852,(R u127 Z2841 127),Z3938⟩,⟨Z1064,Z2042,(R (R Z3121 u108 108) u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R u105 Z2096 105),Z3320⟩,⟨Z387,(R u18 Z1290 18),(R Z2381 u126 126),Z3661⟩,⟨Z719,Z1532,Z2682,Z3876⟩,⟨Z949,(R u34 Z1911 34),Z2904,Z3984⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4126,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3456⟩,⟨Z471,(R (R Z1363 u31 31) u59 59),(R (R Z2485 u111 111) u128 128),Z3758⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),Z2727,Z3902⟩,⟨(R u18 Z985 18),(R (R Z1979 u35 35) u55 55),(R u105 Z2957 105),Z4008⟩⟩,⟨⟨⟨Z275,Z4145,Z275,Z275⟩,Z1211,(R Z2300 u61 61),Z3538⟩,⟨(R (R Z616 u75 75) u108 108),(R u32 Z1406 32),(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R u99 (R Z1795 u97 97) 99),(R u62 Z2767 62),Z3923⟩,⟨Z1032,Z2020,Z3071,Z4029⟩⟩,⟨⟨Z336,Z1247,(R u62 Z2341 62),Z3594⟩,⟨Z653,Z1464,(R Z2642 u123 123),Z3835⟩,⟨(R u82 Z910 82),Z1877,(R u127 Z2849 127),Z3944⟩,⟨Z1071,Z2046,(R u127 Z3162 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,(R u107 (R u105 Z2103 105) 107),Z3331⟩,⟨Z399,(R Z1311 u30 30),Z2435,Z3680⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R Z1550 u96 96) u126 126),Z2696,Z3880⟩,⟨Z961,(R u34 Z1922 34),(R Z2910 u128 128),Z3993⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4130,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1181 u95 95),Z2236,Z3491⟩,⟨Z498,Z1369,Z2499,Z3763⟩,⟨(R u79 Z805 79),(R u98 Z1739 98),Z2746,Z3909⟩,⟨(R u82 Z998 82),(R u99 Z1985 99),(R u62 Z2966 62),Z4012⟩⟩,⟨⟨⟨Z307,Z4149,Z307,Z307⟩,Z1218,(R u105 Z2309 105),Z3543⟩,⟨Z626,(R u32 Z1413 32),(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2783,Z3930⟩,⟨Z1046,Z2027,(R (R Z3092 u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u79 Z343 79),Z1262,(R u62 Z2349 62),Z3614⟩,⟨(R u79 Z658 79),(R (R Z1473 u31 31) u61 61),Z2654,Z3848⟩,⟨Z917,Z1886,Z2859,Z3951⟩,⟨(R u18 Z1082 18),Z2053,(R u127 Z3166 127),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1103 82),Z2059,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨Z353,Z1274,Z2364,Z3619⟩,⟨Z671,Z1492,Z2670,Z3860⟩,⟨Z934,Z1898,(R (R Z2880 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4108,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1156,(R u34 Z2128 34),Z3341⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R Z2456 u64 64),Z3726⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2707,Z3885⟩,⟨Z967,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1191 32),Z2243,Z3505⟩,⟨Z520,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2537 u97 97),Z3784⟩,⟨Z814,(R u99 Z1778 99),Z2751,Z3914⟩,⟨(R u82 Z1009 82),(R Z2008 u111 111),(R u62 Z2978 62),Z4020⟩⟩,⟨⟨⟨Z329,Z4156,Z329,Z329⟩,(R Z1232 u96 96),Z2329,Z3572⟩,⟨(R u79 Z645 79),Z1430,(R (R (R Z2619 u35 35) u55 55) u59 59),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R u127 Z2834 127),Z3935⟩,⟨Z1058,Z2039,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),(R u107 (R u105 Z2091 105) 107),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z378,Z1285,(R Z2378 u126 126),Z3635⟩,⟨Z704,(R Z1496 u95 95),Z2679,Z3873⟩,⟨Z938,Z1905,Z2891,Z3981⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,Z1167,(R u105 (R u98 Z2148 98) 105),Z3441⟩,⟨(R u105 (R u65 Z450 65) 105),Z1337,Z2476,Z3739⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z2945,Z4005⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1199 32),Z2280,Z3521⟩,⟨(R (R Z613 u75 75) u108 108),(R u32 Z1400 32),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R Z829 u96 96),(R u107 (R u99 Z1790 99) 107),Z2757,Z3920⟩,⟨Z1021,Z2016,Z3007,Z4026⟩⟩,⟨⟨⟨Z333,Z4162,Z333,Z333⟩,Z1236,Z2333,Z3589⟩,⟨Z650,(R Z1445 u96 96),(R u99 Z2630 99),Z3831⟩,⟨(R u82 Z906 82),Z1860,(R u127 Z2843 127),Z3941⟩,⟨Z1065,Z2043,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4093,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1121 82),(R u105 Z2097 105),Z3325⟩,⟨Z388,(R u18 Z1297 18),(R u63 Z2385 63),Z3665⟩,⟨Z721,Z1534,Z2690,Z3877⟩,⟨Z950,(R u34 Z1916 34),(R Z2906 u128 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1177 u95 95),(R u98 Z2161 98),Z3458⟩,⟨Z486,(R (R Z1364 u31 31) u59 59),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3759⟩,⟨(R u32 Z796 32),(R u98 Z1735 98),Z2735,Z3904⟩,⟨(R u18 Z986 18),(R Z1982 u55 55),(R u105 Z2958 105),Z4009⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,Z1212,(R (R Z2301 u41 41) u61 61),Z3539⟩,⟨(R Z617 u108 108),(R u32 Z1407 32),(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,(R u62 Z2768 62),Z3924⟩,⟨Z1037,Z2021,Z3085,Z4030⟩⟩,⟨⟨(R u79 Z340 79),Z1248,(R u62 Z2343 62),Z3595⟩,⟨Z654,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2647,Z3837⟩,⟨(R u82 Z912 82),Z1880,(R u127 Z2850 127),Z3945⟩,⟨Z1072,Z2047,(R u127 Z3163 127),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1151 u31 31) u55 55),(R u107 (R u105 Z2106 105) 107),Z3333⟩,⟨Z401,(R u82 Z1316 82),Z2446,Z3682⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R Z1552 u96 96) u126 126),Z2697,Z3881⟩,⟨Z962,(R u34 Z1923 34),(R Z2911 u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4131,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2239,Z3493⟩,⟨Z501,(R (R Z1389 u95 95) u123 123),Z2511,Z3764⟩,⟨(R u79 Z807 79),(R u98 Z1740 98),Z2747,Z3910⟩,⟨(R u82 Z999 82),(R u99 Z1990 99),Z2969,Z4013⟩⟩,⟨⟨⟨Z310,Z4150,Z310,Z310⟩,Z1224,Z2311,Z3553⟩,⟨Z628,Z1423,Z2594,Z3809⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1814 34),Z2795,Z3931⟩,⟨Z1051,Z2028,(R (R Z3093 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u79 Z344 79),Z1264,Z2356,Z3615⟩,⟨(R u79 Z659 79),Z1478,Z2655,Z3849⟩,⟨Z922,Z1887,Z2871,Z3952⟩,⟨(R u18 Z1083 18),Z2054,(R Z3175 u126 126),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
