import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 3825639445) (lf 1810525) (lf 3252619)) (node (lf 86321931657363) (lf 12953452704) (lf 128108608643239) (lf 113262180548666)) (node (lf 30239724216359) (lf 14832738445) (lf 132506789224625) (lf 30239724216359)) (node (lf 1071953480082866342) (lf 133605092925651) (lf 16980541676) (lf 1071953480082866342))) (node (node (lf 110512261177481) (lf 12282380454) (lf 139103053766869) (lf 133050571571216)) (node (lf 10738671764) (lf 127008023060679) (lf 66528037642281) (lf 136352327729216)) (node (lf 1035923583082487942) (lf 1712209) (lf 134156727894226) (lf 1035923583082487942)) (node (lf 106114751783085) (lf 7852466261) (lf 3244301) (lf 106114751783085))) (node (node (lf 112711552835723) (lf 33539064487979) (lf 9298167940976408625308) (lf 138548666662936)) (node (lf 50581561647124) (lf 15638012103) (lf 1941613) (lf 133055269191766)) (node (lf 1342097980676988938) (lf 132505178595533) (lf 139104933028053) (lf 1342097980676988938)) (node (lf 8855301943827497320616) (lf 14899929298) (lf 3277107) (lf 8855301943827497320616))) (node (node (lf 792721505079361672) (lf 35738221977629) (lf 123710025113761) (lf 113261375242286)) (node (lf 106113677893777) (lf 119860593516682) (lf 16040714415) (lf 131956831289446)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 66527433523256) (lf 7315267629)) (node (lf 133602945179827) (lf 103972048106303450790821912) (lf 3162451) (lf 133602945179827)))) (node (node (node (lf 9799024774) (lf 16443154611) (lf 53332555816989) (lf 85771570872336)) (node (lf 954862087519248530) (lf 1745097) (lf 127008828350631) (lf 126456320278586)) (node (lf 1324114369164148775) (lf 5436465227) (lf 1085498367650955440) (lf 1324114369164148775)) (node (lf 1450033) (lf 120410953375891) (lf 1958111) (lf 1450033))) (node (node (lf 352267) (lf 35737953558553) (lf 139103053766813) (lf 100065759117336)) (node (lf 102814874558611) (lf 127007486173319) (lf 132506789404841) (lf 123159127523406)) (node (lf 3825541159) (lf 62127843434569) (lf 2007157) (lf 3825541159)) (node (lf 97318524493969) (lf 16443416787) (lf 3178789) (lf 97318524493969))) (node (node (lf 918828892453707914) (lf 3959832618) (lf 14967070935) (lf 113260167282716)) (node (lf 121506840682651) (lf 15638012041) (lf 1639378441399271468) (lf 126458467762266)) (node (lf 102815948431499) (lf 114912858284177) (lf 1135043461982863540) (lf 102815948431499)) (node (lf 8855301943827363070096) (lf 53332287348821) (lf 3178821) (lf 8855301943827363070096))) (node (node (lf 936845490254913672) (lf 68723839311901) (lf 1013431976714698912) (lf 102266795671606)) (node (lf 123708011454617) (lf 6241787981) (lf 62129722499121) (lf 1966192)) (node (lf 15906218155) (lf 1728595) (lf 16712106216) (lf 15906218155)) (node (lf 102816619585683) (lf 6174761034) (lf 3244381) (lf 102816619585683)))) (node (node (node (lf 108862792335495) (lf 3825655859) (lf 68725987057741) (lf 105562780467216)) (node (lf 450579) (lf 56630151028807) (lf 1071984270166769830) (lf 138550948364346)) (node (lf 100616656707719) (lf 122609573945543) (lf 64329148424243) (lf 100616656707719)) (node (lf 62126769446959) (lf 981902380739747986) (lf 3195139) (lf 62126769446959))) (node (node (lf 13624254603) (lf 66524816023605) (lf 123709890863261) (lf 117657945423896)) (node (lf 120409073868947) (lf 1035945575462789254) (lf 136905372803241) (lf 133054732320846)) (node (lf 11879653543) (lf 62128917192781) (lf 13724918087124272185396) (lf 11879653543)) (node (lf 132503030849681) (lf 16443416725) (lf 3309861) (lf 132503030849681))) (node (node (lf 5301985297) (lf 12550750362) (lf 1843297) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 139104127393965) (lf 138553095848026)) (node (lf 102266125508746) (lf 132506252353741) (lf 2039929) (lf 102266125508746)) (node (lf 63225878454323) (lf 53332287348761) (lf 3342661) (lf 63225878454323))) (node (node (lf 679955) (lf 35738222010417) (lf 23757471843) (lf 119858981978166)) (node (lf 1008911880453062800) (lf 14027432139) (lf 62129655382064) (lf 133057014022256)) (node (lf 1062946280693907596) (lf 63228026216531) (lf 68727329366109) (lf 1062946280693907596)) (node (lf 837769598330101906) (lf 121510733439179) (lf 3342691) (lf 837769598330101906)))) (node (node (node (lf 92919001325703) (lf 12282380454) (lf 123709890978005) (lf 123154966773776)) (node (lf 1252047979033067538) (lf 1468229558850879559) (lf 62129454243881) (lf 126456722931776)) (node (lf 127005338427527) (lf 1071971074416656582) (lf 63228495937586) (lf 127005338427527)) (node (lf 35737416572945) (lf 5973385299) (lf 3285391) (lf 35737416572945))) (node (node (lf 909820593553113227) (lf 66524816023577) (lf 9298167940976811344076) (lf 1245208)) (node (lf 981886983818403986) (lf 5973352521) (lf 1117024664621465768) (lf 123159664394326)) (node (lf 15637815465) (lf 62128917192721) (lf 136905641320661) (lf 15637815465)) (node (lf 106114751733905) (lf 5973401671) (lf 3162411) (lf 106114751733905))) (node (node (lf 1216014783430656010) (lf 68723839311931) (lf 6510313552) (lf 136349911810076)) (node (lf 990879889489035404) (lf 113813212455051) (lf 16175194319) (lf 133055940280416)) (node (lf 4094009387) (lf 123709085524113) (lf 66527500640313) (lf 4094009387)) (node (lf 63225878437907) (lf 53332287332377) (lf 3342667) (lf 63225878437907))) (node (node (lf 12013756563) (lf 4362534960) (lf 57731273482279) (lf 131953610063926)) (node (lf 1482921) (lf 14832771277) (lf 132507192074417) (lf 138554706460786)) (node (lf 26391433527334) (lf 12470404365078758055954) (lf 68727262117948) (lf 26391433527334)) (node (lf 3825639475) (lf 8191345281055680184474) (lf 3285391) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 7852204085) (lf 53332555817045) (lf 3187075)) (node (lf 99516339658901) (lf 696393) (lf 131407277777063) (lf 117660227125306)) (node (lf 56628003282983) (lf 15906480269) (lf 1085498367919587536) (lf 56628003282983)) (node (lf 130853696299178) (lf 118211795902611) (lf 16980541660) (lf 130853696299178))) (node (node (lf 900812294115631238) (lf 35737953558581) (lf 121510733455517) (lf 136349106503696)) (node (lf 10268868744) (lf 118210990497927) (lf 13282196222757367775272) (lf 138551351017536)) (node (lf 1035927981128999046) (lf 53331750412365) (lf 134156727894194) (lf 1035927981128999046)) (node (lf 97318524526737) (lf 5973385237) (lf 3244303) (lf 97318524526737))) (node (node (lf 95118293082253) (lf 32989308665898) (lf 15101321435) (lf 100066027552796)) (node (lf 50581561647116) (lf 13490512009) (lf 68727060930637) (lf 136353804124246)) (node (lf 1342104577746755594) (lf 114912858316945) (lf 139104933028021) (lf 1342104577746755594)) (node (lf 8855234388183685070992) (lf 14430126278) (lf 3211577) (lf 8855234388183685070992))) (node (node (lf 936836693155217544) (lf 68723839311925) (lf 123709958095056) (lf 117659421818926)) (node (lf 123705863938193) (lf 1679437) (lf 1080995317645164718) (lf 133056342933606)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 16712106216) (lf 7315365933)) (node (lf 102816485367955) (lf 1794139) (lf 3277139) (lf 102816485367955)))) (node (node (node (lf 11208302727) (lf 16443154581) (lf 68725718605853) (lf 95667175669776)) (node (lf 204819) (lf 1745101) (lf 131407143297191) (lf 1523770)) (node (lf 100617059377319) (lf 43985767317574) (lf 1085497268139327664) (lf 100617059377319)) (node (lf 35737416622125) (lf 133605092909203) (lf 1949918) (lf 35737416622125))) (node (node (lf 614411) (lf 66524816023607) (lf 139103322218709) (lf 102264782405656)) (node (lf 102814874558603) (lf 127008023044231) (lf 136904835915977) (lf 126457662455886)) (node (lf 3825606697) (lf 62128917192783) (lf 68727597867123) (lf 3825606697)) (node (lf 132503030849705) (lf 14295916693) (lf 3195173) (lf 132503030849705))) (node (node (lf 139275) (lf 102816351084699) (lf 14967070927) (lf 117658213859356)) (node (lf 86322065875085) (lf 1044949476249747592) (lf 139104396091597) (lf 1785946)) (node (lf 102816082649227) (lf 132506252353743) (lf 1117027414004367540) (lf 102816082649227)) (node (lf 1466419) (lf 66526426882133) (lf 3195205) (lf 1466419))) (node (node (lf 1204243) (lf 68723570810909) (lf 123709957996704) (lf 105565330604086)) (node (lf 123708011454609) (lf 7315529805) (lf 62129454063665) (lf 1982578)) (node (lf 11879686285) (lf 50033618231379) (lf 2040040) (lf 11879686285)) (node (lf 133603213631667) (lf 6107578442) (lf 3342685) (lf 133603213631667)))) (node (node (node (lf 84122371432583) (lf 3825655847) (lf 53332555702301) (lf 113259361976336)) (node (lf 712723) (lf 56630687899719) (lf 1071983720075411622) (lf 113262583201856)) (node (lf 127005875314855) (lf 131405532717255) (lf 63779392733266) (lf 127005875314855)) (node (lf 62125695688721) (lf 1089988771796639890) (lf 3219847) (lf 62125695688721))) (node (node (lf 11476885643) (lf 66524279119897) (lf 139103322218653) (lf 119856968712216)) (node (lf 120409073868939) (lf 1646665) (lf 132506789159081) (lf 136353267253326)) (node (lf 11342766217) (lf 53331750395921) (lf 13724936101522781667380) (lf 11342766217)) (node (lf 106114751766673) (lf 1098999269653364884) (lf 3326245) (lf 106114751766673))) (node (node (lf 385035) (lf 35738222026805) (lf 53332555800657) (lf 1277980)) (node (lf 990879889489084564) (lf 1486230763086635018) (lf 131957301805228) (lf 126458870415456)) (node (lf 102266259726474) (lf 123709085556881) (lf 66528306077785) (lf 102266259726474)) (node (lf 32439284424723) (lf 66526426882121) (lf 3162439) (lf 32439284424723))) (node (node (lf 5570453523) (lf 35738154893360) (lf 1884387) (lf 123157516910646)) (node (lf 1008911880453030032) (lf 14832738507) (lf 62129386946608) (lf 136355548954736)) (node (lf 1433647) (lf 50033618214931) (lf 68727329235005) (lf 1433647)) (node (lf 1089971177462849682) (lf 121510733439131) (lf 3342697) (lf 1089971177462849682)))) (node (node (node (lf 110511187370119) (lf 12282380454) (lf 123709890977997) (lf 126453501706256)) (node (lf 1253401) (lf 118211393167559) (lf 66527500755017) (lf 1572928)) (node (lf 127005875298439) (lf 1071978771065200842) (lf 134706483716307) (lf 127005875298439)) (node (lf 62126769446953) (lf 6241820755) (lf 3293443) (lf 62126769446953))) (node (node (lf 9887797121270329483274) (lf 66524279021593) (lf 8265136760400524181660) (lf 131951596797976)) (node (lf 981886983818403978) (lf 7047094345) (lf 1080992019110232232) (lf 126458199326806)) (node (lf 15637749897) (lf 101553310987325458780586000) (lf 136905641320629) (lf 15637749897)) (node (lf 132504104607913) (lf 48384350765126) (lf 3244331) (lf 132504104607913))) (node (node (lf 1187857) (lf 33539064504349) (lf 6510280784) (lf 138548935098396)) (node (lf 88521223381137) (lf 120410416439435) (lf 16175194287) (lf 136354475212896)) (node (lf 7315234859) (lf 132505178546321) (lf 66528238960728) (lf 7315234859)) (node (lf 11289920815357093109778) (lf 66526963769417) (lf 3211601) (lf 11289920815357093109778))) (node (node (lf 14161240211) (lf 1581232) (lf 57181517660230) (lf 136351656640566)) (node (lf 1482925) (lf 15906513101) (lf 132507057856721) (lf 138555109113976)) (node (lf 97318524510375) (lf 12470512451469814947858) (lf 68726725247036) (lf 97318524510375)) (node (lf 4094074931) (lf 999920078253867162) (lf 3277173) (lf 4094074931))))) (node (node (node (node (lf 1204359) (lf 7852236853) (lf 53332555817037) (lf 3219847)) (node (lf 117108525703317) (lf 178126521466952) (lf 128108608413863) (lf 119859250413626)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 1085498367919587504) (lf 56628540203047)) (node (lf 130853696299174) (lf 133605361361107) (lf 16980476124) (lf 130853696299174))) (node (node (lf 900812294652502150) (lf 66524279136309) (lf 139103053766861) (lf 138548129792016)) (node (lf 10738671752) (lf 127008023109831) (lf 136905372803303) (lf 117661569302606)) (node (lf 1384489) (lf 62127843434573) (lf 134156727763122) (lf 1384489)) (node (lf 132503030849709) (lf 7852499029) (lf 3227925) (lf 132503030849709))) (node (node (lf 112710479126669) (lf 4027015218) (lf 15101321431) (lf 102265050841116)) (node (lf 88521223397525) (lf 15638077641) (lf 68727060930605) (lf 138552827412566)) (node (lf 102816082665643) (lf 123709085573321) (lf 136905641074869) (lf 102816082665643)) (node (lf 8855301943827497320592) (lf 14899929286) (lf 3277117) (lf 8855301943827497320592))) (node (node (lf 936845489248239752) (lf 35738221912093) (lf 1013431976714698912) (lf 1425454)) (node (lf 106113677861009) (lf 5436448843) (lf 1974385) (lf 136354877866086)) (node (lf 11879686315) (lf 8855446076609906966672) (lf 16712106216) (lf 11879686315)) (node (lf 133603213615283) (lf 51133398278219) (lf 3293523) (lf 133603213615283)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 68725987057749) (lf 100065222246416)) (node (lf 450585) (lf 14228750536) (lf 1071984270166999238) (lf 131953878499386)) (node (lf 96218610196615) (lf 114912858300615) (lf 1990771) (lf 96218610196615)) (node (lf 35737416622121) (lf 133605361344659) (lf 3162371) (lf 35737416622121))) (node (node (lf 10403029131) (lf 66524279136297) (lf 123709890928797) (lf 105563317338136)) (node (lf 120407060603019) (lf 963883583378350214) (lf 136904835915945) (lf 1687630)) (node (lf 7046832169) (lf 53331750412305) (lf 66528306159701) (lf 7046832169)) (node (lf 106114751783057) (lf 16443482325) (lf 3227941) (lf 106114751783057))) (node (node (lf 385041) (lf 12550815914) (lf 14967038159) (lf 119857237147676)) (node (lf 121506840682645) (lf 1663051) (lf 139104396091565) (lf 131956025983066)) (node (lf 102266259734699) (lf 123709085573265) (lf 1135041812513849524) (lf 102266259734699)) (node (lf 32439284441139) (lf 53332287348809) (lf 3227973) (lf 32439284441139))) (node (node (lf 172051) (lf 95509714816837451367415836) (lf 123709823778976) (lf 113261912113206)) (node (lf 1008894837687255184) (lf 5436448781) (lf 62129655578704) (lf 2031736)) (node (lf 15906250925) (lf 63227757764691) (lf 16712106216) (lf 15906250925)) (node (lf 133602945163411) (lf 122610379350227) (lf 3318163) (lf 133602945163411)))) (node (node (node (lf 92918464454791) (lf 3691405351) (lf 68725987057693) (lf 117657408552976)) (node (lf 5838921747) (lf 56630687948871) (lf 1908841) (lf 119859653066816)) (node (lf 100617059360903) (lf 8781650092566125297862) (lf 63779392733234) (lf 100617059360903)) (node (lf 35737416605713) (lf 1089990970819895442) (lf 3227907) (lf 35737416605713))) (node (node (lf 13624369291) (lf 35737953443865) (lf 139103053717661) (lf 123155503644696)) (node (lf 837755303000948874) (lf 5436416071) (lf 136904835670185) (lf 138552290541646)) (node (lf 15637749927) (lf 62128917192777) (lf 13724936103172250435636) (lf 15637749927)) (node (lf 132504104607917) (lf 1761367) (lf 3162407) (lf 132504104607917))) (node (node (lf 647179) (lf 35738222026797) (lf 53332488683600) (lf 131951865233436)) (node (lf 990879889489084556) (lf 1486237360156401674) (lf 138554371571884) (lf 1835104)) (node (lf 1417261) (lf 132505178579089) (lf 66528306077753) (lf 1417261)) (node (lf 63225878470707) (lf 66526426882073) (lf 3211591) (lf 63225878470707))) (node (node (lf 10403094675) (lf 4362567736) (lf 1982691) (lf 126456051843126)) (node (lf 160532187676712) (lf 15906480331) (lf 132507192107241) (lf 138554572243056)) (node (lf 3288719403) (lf 63227757748243) (lf 68727262249052) (lf 3288719403)) (node (lf 1089973376486105234) (lf 121510733373595) (lf 3244397) (lf 1089973376486105234)))) (node (node (node (lf 92919001391241) (lf 1499314) (lf 139103322218715) (lf 1179664)) (node (lf 87971199090824) (lf 127007486189767) (lf 66527500754985) (lf 131954281152576)) (node (lf 819750800968704134) (lf 1071978771065200838) (lf 134706483716275) (lf 819750800968704134)) (node (lf 62126769446929) (lf 7852433491) (lf 3326211) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 94300641405253634983526424) (lf 9298167940976811344028) (lf 133051108442136)) (node (lf 981886983751221386) (lf 7047159881) (lf 1117020816129196200) (lf 1753174)) (node (lf 1044931881915957384) (lf 101553901283135817486237712) (lf 139104664576213) (lf 1044931881915957384)) (node (lf 132503030800529) (lf 122609976631495) (lf 3309867) (lf 132503030800529))) (node (node (lf 3288473613) (lf 33539064438813) (lf 123710025212113) (lf 100067235512366)) (node (lf 106113677893785) (lf 113263389532298) (lf 16040911055) (lf 138553498501216)) (node (lf 4094042157) (lf 132506252353681) (lf 66528238960696) (lf 4094042157)) (node (lf 102816619602099) (lf 53332287234073) (lf 3244369) (lf 102816619602099))) (node (node (lf 14161436819) (lf 1581216) (lf 57181517660198) (lf 138550679928886)) (node (lf 12081004712) (lf 14027432077) (lf 132507057856689) (lf 12081004712)) (node (lf 131403519221931) (lf 12470512453668838203410) (lf 139104664527069) (lf 131403519221931)) (node (lf 7852171315) (lf 999920078253801626) (lf 3309941) (lf 7852171315))))) (node (node (node (node (lf 1204363) (lf 12148170901) (lf 68725987057755) (lf 83572547584016)) (node (lf 954862087250813074) (lf 1679561) (lf 131407143526567) (lf 123157785346106)) (node (lf 1324087980348211239) (lf 1695823) (lf 1085498367919390896) (lf 1324087980348211239)) (node (lf 130853629149350) (lf 133605361377491) (lf 139104597410012) (lf 130853629149350))) (node (node (lf 106507) (lf 35737953558569) (lf 121510733389981) (lf 85772107743256)) (node (lf 87971199090824) (lf 118211393151111) (lf 132506789404873) (lf 119860592590926)) (node (lf 3288670247) (lf 53331750412361) (lf 133605831098546) (lf 3288670247)) (node (lf 106114751783081) (lf 14832804051) (lf 3211543) (lf 106114751783081))) (node (node (lf 918828891648401546) (lf 4027015210) (lf 15101321423) (lf 105563585773596)) (node (lf 88521223397517) (lf 14027399305) (lf 1639371844329504812) (lf 123159932829786)) (node (lf 96218878664843) (lf 132505178595529) (lf 139104664330421) (lf 96218878664843)) (node (lf 8855301943827497287824) (lf 122060220809414) (lf 3350935) (lf 8855301943827497287824))) (node (node (lf 936845490254913676) (lf 68723839311917) (lf 123709958095008) (lf 131953073193006)) (node (lf 123705863905425) (lf 6241755211) (lf 62129722695729) (lf 138553901154406)) (node (lf 11611234445) (lf 8855446076609906933904) (lf 2040052) (lf 11611234445)) (node (lf 133602810945683) (lf 6174761042) (lf 3211609) (lf 133602810945683)))) (node (node (node (lf 13356032135) (lf 31339772796967) (lf 53332555767837) (lf 102264245534736)) (node (lf 712729) (lf 1630279) (lf 1071984270166999206) (lf 136351925076026)) (node (lf 127005338443943) (lf 131405666967755) (lf 64329148555315) (lf 127005338443943)) (node (lf 35737416622097) (lf 1089990970954121427) (lf 3187075) (lf 35737416622097))) (node (node (lf 11476770955) (lf 66524279136281) (lf 139103322218701) (lf 113259898847256)) (node (lf 120409073885339) (lf 1035941177416278150) (lf 136905372803273) (lf 131955220676686)) (node (lf 7046897705) (lf 62127843434513) (lf 66528306159669) (lf 7046897705)) (node (lf 132504104607919) (lf 14832803989) (lf 3260709) (lf 132504104607919))) (node (node (lf 647185) (lf 12550815898) (lf 1008928926708973774) (lf 123155772080156)) (node (lf 720662262378037388) (lf 50033081294923) (lf 132507057627309) (lf 136354072559706)) (node (lf 95669055742090) (lf 132505178595473) (lf 1135043461982617780) (lf 95669055742090)) (node (lf 63225610018867) (lf 66526963769431) (lf 3293509) (lf 63225610018867))) (node (node (lf 417811) (lf 1581121) (lf 23757373539) (lf 117659958689846)) (node (lf 1008911880453062808) (lf 7315628109) (lf 62129655578672) (lf 2064508)) (node (lf 15906218125) (lf 63228026200147) (lf 2072701) (lf 15906218125)) (node (lf 133603213598867) (lf 122610379350171) (lf 3162467) (lf 133603213598867)))) (node (node (node (lf 110510650499207) (lf 30790016974886) (lf 105181121517887267174711324) (lf 119856431841296)) (node (lf 712759) (lf 1468220762757857351) (lf 66528037642343) (lf 123158187999296)) (node (lf 127005875364007) (lf 999913480378728646) (lf 63779392602162) (lf 127005875364007)) (node (lf 62126769446957) (lf 1744981) (lf 3260675) (lf 62126769446957))) (node (node (lf 13624500363) (lf 66524816023593) (lf 139103053652125) (lf 126454038577176)) (node (lf 981870491076804746) (lf 5973286983) (lf 1117024664621465800) (lf 119861129461846)) (node (lf 11879653513) (lf 53331750363153) (lf 139104933028083) (lf 11879653513)) (node (lf 132503030833297) (lf 5973401683) (lf 3211559) (lf 132503030833297))) (node (node (lf 647215) (lf 35738222026781) (lf 6510313560) (lf 133051376877596)) (node (lf 990878240020267148) (lf 120410416455883) (lf 16175194343) (lf 131956428636256)) (node (lf 3288703019) (lf 132506252353737) (lf 66528305946681) (lf 3288703019)) (node (lf 63225610002451) (lf 66526963769429) (lf 3293515) (lf 63225610002451))) (node (node (lf 12013707411) (lf 4362567728) (lf 1892455) (lf 1490998)) (node (lf 1417385) (lf 13758980237) (lf 132507192107185) (lf 136355683172466)) (node (lf 3288719399) (lf 63228026183699) (lf 68727262249020) (lf 3288719399)) (node (lf 1482805) (lf 999920078253867210) (lf 3309933) (lf 1482805)))) (node (node (node (lf 110511187435657) (lf 1499302) (lf 123709890977949) (lf 131951059927056)) (node (lf 87971199090824) (lf 113812943986823) (lf 66528037642313) (lf 133053792796736)) (node (lf 1035927981531660455) (lf 1071978770998051014) (lf 134706483585203) (lf 1035927981531660455)) (node (lf 91882494582086001678942224) (lf 6241853525) (lf 3350935) (lf 91882494582086001678942224))) (node (node (lf 95118293049483) (lf 1531963) (lf 9298167940976811278492) (lf 136349643374616)) (node (lf 1286173) (lf 14027399367) (lf 1117024664621220008) (lf 131955757547606)) (node (lf 1400875) (lf 123709085573325) (lf 139104664576181) (lf 1400875)) (node (lf 132504104607889) (lf 122060220809414) (lf 3211569) (lf 132504104607889))) (node (node (lf 97317584773257) (lf 68723570860061) (lf 123710025212065) (lf 105564793733166)) (node (lf 123705863938201) (lf 119860459298954) (lf 16040911023) (lf 1884262)) (node (lf 3288702989) (lf 8855446076609906966728) (lf 66528238829624) (lf 3288702989)) (node (lf 100617462112403) (lf 66526963769369) (lf 3342673) (lf 100617462112403))) (node (node (lf 10182981059645284720658) (lf 12953452704) (lf 57181517430822) (lf 105565599039546)) (node (lf 1368103) (lf 15906611405) (lf 132507057660081) (lf 1368103)) (node (lf 131403519221927) (lf 120410953392339) (lf 139104597410012) (lf 131403519221927)) (node (lf 4094107701) (lf 999919527894007962) (lf 3342709) (lf 4094107701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x64e0c9819d0cbd 0x64c30581910c21 0x182e195830a8327 0x197e18f82bf0635) (w 0x1bf636984970db5 0x125c37fc3df0c6d 0x1b5c1ef863a8e03 0xd0c18d47038de6)) (q (w 0x1b9437f86d28e0b 0x1c1e24b855a8dff 0x1c2637083390c35 0x12fa385c2c5097d) (w 0xd24146470d826a 0x18042fa470f8686 0x132614284c90b9a 0x87a388c10502f1))) (q (q (w 0x7ac1264713822a 0x1c5e0c882788e2b 0x1c6636684090ca9 0x116a38dc2570ca9) (w 0x1564279471d8672 0x9e4390c45b0e3f 0x1c960f780088e47 0x1c9e35b82a50d91)) (q (w 0x92394c22b042d 0xafc1e2472b8016 0x1cbe0b485808e5b 0x1cc62cc85af01e9) (w 0x1a5434b841d0d45 0x168430085a48e67 0x169630085cc8b43 0x1cd62c785b90281)))) (q (q (q (w 0x11aa39bc14b0011 0x2ac004473986ae 0x16a239ec0a90e77 0x174239ac0f50e6a) (w 0x1cfe2d982850b3e 0x10bc21583450519 0x1d06223846708d6 0x1d0e217842b0519)) (q (w 0x1d1621282d707f9 0x2e23a3c387077d 0xa3205cc0bb000e 0x137415840bb867e) (w 0x1d2e0e582448e93 0x8823a6c1a104fd 0x1094146474f822e 0x19bc1e7867a884b))) (q (q (w 0x8ac36d47518ce6 0x16aa3a9c6730d2e 0x170e07a85c30c0a 0x1d5633687410cf9) (w 0x17023abc1a101f9 0x76e2d781db0b32 0x16ca2ccc5c90509 0x17442cfc0f50b3e)) (q (w 0x159a100c2850402 0x69c3ab45af8a6e 0x9322e0c27b0b67 0x3d23abc27b02ca) (w 0x9322c9c5930b56 0x8f22d5c24f0066 0x524004423d8b86 0x1d66270858a8b87))))) (q (q (q (q (w 0x148a3adc1af04f5 0x7a4004475d8a6e 0x1d86223858a8ebf 0x118a3b1c1170309) (w 0x12bc3a1828d06a2 0x1d962b3856b0a82 0x3f23b3c5370ac5 0x3a413e47698216)) (q (w 0x45c26f84908ed7 0x1dbe08b81868edb 0x1dc612c82570cb5 0x1dce32982690ddd) (w 0x61a3bac49708fd 0x2223bbc5890296 0xe0c1e04779840e 0x1dee09a85088707))) (q (q (w 0x141c28282c50979 0x1dfe0ee824c8efb 0x1b1a3c0c1e90439 0x1e0e32786dd0816) (w 0x9e23c2c2a90639 0x1e40f94787831e 0x1823c4c24d04a2 0xbec26a478b805e)) (q (w 0x14223c6c5090a0a 0xa1c17d878f897a 0x16323c8c77d09aa 0x42d487938c06) (w 0xf7c2af479581ea 0x1e66115869a8f2f 0x72c10c479b8dda 0x1634000479d81fe)))) (q (q (q (w 0xafc158458d8b1e 0x1e7e29585168b1f 0x163e18f858f0635 0x6143d0c16502a1) (w 0xe9c22047a3830e 0x8a4115863e8f4b 0x1ea60dd827a8f4f 0x1e5a3d5c3470519)) (q (w 0x10542ba47ad845e 0x1ec611582788f5f 0x13ca3d9c5290b05 0x108421247b58672) (w 0x160a3dbc3f7084b 0x2c41fd47b98412 0x1ef609881828f77 0x9123dfc2f50b09))) (q (q (w 0x60c33247c183aa 0x1f161d483928f87 0x7ca3e3c3470639 0x13fc26947c98412) (w 0x1f2e0d4818489ff 0x140a3e6c4c10b09 0xeb42c247cf894e 0x178630185e08fa3)) (q (w 0xd2c23147d38b92 0x1f5e0c484f08fab 0x1f66333818f0c3d 0x1f623edc1730322) (w 0x72c10e47d98326 0x1f7e11786a08fbb 0xffa3f0c29b0789 0x7d410e47e3870e)))))) (q (q (q (q (q (w 0x1374152831e8fcb 0x1fa620d828c8fcf 0xa323f5c00f062d 0x3ec0e447ed85ae) (w 0x141c09c84bc8fdf 0xa9c1e347f18a06 0x1fd61d3828c8fe7 0x157a3f4c4190fd1)) (q (w 0x3dc0e247f787aa 0x12542b541c5838e 0x1fe609c856a838f 0x172205dc3450175) (w 0x1e4e14280010f26 0x7360e681d30f29 0x8820e9c3570519 0x1cfc07a435783d6))) (q (q (w 0x1fee26b84728e7f 0x1364309818f0cc1 0x8414646618fb2 0x10f4145843e8043) (w 0x10fe1c383c0887b 0x115a3fec3ad0a41 0x10742c147ff87a2 0x200e25a85629003)) (q (w 0x197632e804d0c19 0x1920edc1db01e9 0x149a402c2f90602 0x77c10e480783d6) (w 0x2026295855e83bf 0x202e16782d10f25 0xfec1fb803505b9 0x203e1348274901b)))) (q (q (q (w 0x2046104851f0a95 0x1422409c2ff09a9 0x37413e4815894a 0xa142d285dc902f) (w 0x1e4a19dc33b0b4b 0x14221b9c37306d6 0x9e42b08189092a 0xd440e948198472)) (q (w 0x140c0b6881283a7 0x51c07e48138a12 0x43c40ec0091037 0x824126481f8232) (w 0x208e20383e89043 0x13843dec7bd030d 0x209e01a831a904b 0xb4c2ce85c70bb1))) (q (q (w 0xcac27648298002 0x20b620484569057 0xa02417c32708b5 0x105422b48318372) (w 0x20d6088821e9067 0xa1241bc40708ad 0xd2c18d45d18ba2 0x113415883189073)) (q (w 0x180c2e4483b8b12 0x11ea2e4c2850bde 0x6fc140483d892e 0x12b6256856a907f) (w 0x210629d81e10a45 0xab22e6c5cd0509 0x210e246848f001e 0x124a154c2a90925))))) (q (q (q (q (w 0x158a386c48d0e1a 0x14dc2bf4845894a 0x211e09a84ba8aff 0xa12424c5290af1) (w 0x8242a745cf8b9e 0x1322425c5210a4e 0x1f4c142484d82c2 0x213e05983fe8fa7)) (q (w 0x11621d9c0850765 0xa543054851880e 0x1f5622387d48c17 0x1caa429c4a50a05) (w 0x1dc3bc472b8266 0x1d1622587448ef3 0x1f623f1c4490fc5 0x111423147d984de))) (q (q (w 0x1fce22687f290ab 0x1c1242bc4450fc1 0x9bc330470589c2 0x216622388388cc3) (w 0x22cdc59b0001 0x1644000459d8b3a 0x16562ca80008b23 0x3d2000c5970001)) (q (w 0x16b407a45978b52 0x3d62d880f48b53 0x17ba142c5cb0509 0x180c2e945ad8c06) (w 0x16d630185b48b63 0x16422dcc6030b71 0x181414245918c0a 0x16563008594850b)))) (q (q (q (w 0x17322d4c6010b51 0x17e400045cb8c02 0x17362f685d68003 0x166a2e9c5ed0bc9) (w 0x17b42e7459b8bda 0x16762e3859c8b9f 0x13fa2e3c3a91021 0x136442c44ff85f6)) (q (w 0xf4c1e585ce8baf 0x5b407b878e8bcb 0x17be3f885ed89aa 0x15dc2fcc2710ab9) (w 0x2c090460189de 0x181612b82748c07 0x127624d849d0e7d 0x93a3c7c033029d))) (q (q (w 0xb5c18d481180f6 0x216e26587f090b3 0x149a3fec3a70ff9 0x162a42ec5230752) (w 0x5b426a485f89ae 0x167226ac5030a12 0x99c2cf48618126 0x219603e839090c7)) (q (w 0xd4c433c0e308d1 0x62413c48698862 0x21b61b4852490d7 0x93a409c4a51025) (w 0xddc405486f83d6 0xc158831c90e3 0x1446288857890e7 0x160a3ebc4c10fad))))))) (q (q (q (q (q (q (w 0x173c2fb48758752 0x20322fbc163098e 0x130c39f48778886 0x15042c14879898a) (w 0x21f61b483c090f7 0x87243fc40b07cd 0x1f4c1bd488180fa 0x221619584549107)) (q (w 0x221e21a84370519 0x6dc07e48898b0a 0x17d4263488b837a 0x135c253848c898f) (w 0x82412745f58542 0x141c1628504911b 0x15841018532911f 0x14f41c085209123))) (q (q (w 0x2246448855a9127 0x87a44ac53f0a45 0xb9c18548978226 0xac2ce489985d2) (w 0x8dc07a489b8616 0xeec038837c913b 0x172c2f4841686fb 0x144c03983788bd3)) (q (w 0xac16a40738a2a 0xbdc03142d58616 0x13cc177884c86f3 0x227e24b84ed109b) (w 0x123a2f9c59f0be5 0x93a450c4930582 0x2ac12848a3815e 0xff403d8392914b)))) (q (q (q (w 0x22a612c8276914f 0x13b2455c5570af1 0xa841e248ad8986 0x1ec16e83fc915f) (w 0xb764068393000e 0xa32406c7b30abd 0x502213c4270846 0x6fc28348b18b76)) (q (w 0x1234007811c9167 0x135c40948b5891e 0x22de257828c9027 0x15aa45cc4ab0919) (w 0x15342b348bb895e 0x229e45383f6917b 0x87a45fc25904e9 0x160a460c3c5090a))) (q (q (w 0x16742ec48c38a86 0xa5404982d500aa 0x158c24a847e918b 0x23260ee824e918f) (w 0x3f2465c01d0149 0x3e42a648cd8a86 0x11141e248cf8976 0xdbe1b7887091a3)) (q (w 0x141a438c3210a11 0x14ec2b348d38642 0x235e0db850a91ab 0x11c246cc2f90519) (w 0x13342c045c98b92 0xa34265857e91b7 0x1484432852291bb 0x237e0f5821c90cb))))) (q (q (q (q (w 0x16fa470c2d7114d 0xf120cfc19f0b26 0x15042b34593854e 0x238e1d4828c8b7f) (w 0x144c28c81fd0a69 0x144e2a0828c83fb 0x15b243dc87b0519 0x109c1fe456d8a52)) (q (w 0xa6614c83ba91cb 0x1752473c52b0af1 0xa2421d48e9850a 0x23b6072827c91d7) (w 0x23be0cb819b0b3d 0xe842e785fd0a61 0xf02479c20511e3 0x14e429048f58716))) (q (q (w 0x23cc2ba48f78702 0xd043d548f38af6 0xd1c25784d48f57 0xc7247cc4d9051a) (w 0xbd42f648fb8536 0x79c29245ed8fe2 0x22c62ca88b083cf 0x116a2fec5cf0bf9)) (q (w 0x46c15448fd879e 0xa9422683c48553 0x2406265858491ff 0x22e2481c4cd01f9) (w 0x134a45cc4dd053a 0x13ac13c49058516 0xeea483c45b0ac2 0x125c279490986e2)))) (q (q (q (w 0x2436392824e9217 0x160a487c5430acd 0x1f41c949118a7e 0x245620e87d49227) (w 0x157248bc165029d 0x16e40a149198ea6 0xe8c100491b8b2e 0x304095815f05da)) (q (w 0x8e433d415f8186 0x24761ef88368403 0x21e248fc13f0305 0x9d224fc49f0942) (w 0x15e2250c23104c6 0x248613182750406 0x10c6218842d0519 0x248e0c5818d01e9))) (q (q (w 0x60a492c0af04a1 0xac4144927834a 0x234e26088d29053 0x93a2fec5fd1121) (w 0x1d406c492983de 0x5b42c2492b81aa 0x79429d8522925b 0x24c60878180925f)) (q (w 0x24ce12880790499 0xc7249ac29d0519 0x10941fd42a7854e 0x15ac4678566926f) (w 0x3dc0d2877c919f 0xff41d388d89273 0x8240f848d987fe 0x3f249dc5270a42)))))) (q (q (q (q (q (w 0xe1c293493d82d2 0x25060ac8794927f 0x87a4a1c1150f45 0x1dc43454945822e) (w 0x25260b48504928f 0x123424981350239 0x1e1626e87849297 0xc7c18d82bf11b1)) (q (w 0x253e152894a929b 0x87c09080f90fc9 0x254638386da8fcb 0x165a081c1030f29) (w 0x23a414b49538b72 0x25560ea821691d3 0x9ea152c2a50789 0x1f841464957836a))) (q (q (w 0x25660b2814c8fc3 0xe24adc2c10789 0xa324aec16902de 0x1cb447d47458e8a) (w 0xe4c1d383fc91f7 0xe9c1c9495f909e 0x258e26c858a92c3 0x1f1e26c829f0f8d)) (q (w 0xd1c26a82c10639 0x21d449b44d589b2 0x2ea210c2890842 0x2596233846b085a) (w 0xb7a4b3c4d10b09 0x143423a496985e6 0x25b616082b092d7 0x140e26c84af0a05)))) (q (q (q (w 0x25be02b804d0c25 0x1a4a4b8c32f09e5 0x15c34949738322 0x25de1b883e692eb) (w 0x9424bcc14501f9 0x5140c1497b8e6e 0x16041d6854a92fb 0x454110497f8b0a)) (q (w 0x1f463e8854a8443 0x53c17f84db09a5 0x1cbe39785830b02 0x24e626684db1271) (w 0x15224c0c5890f45 0xce435745498fa2 0x102432d47d1865a 0x5143324983880e))) (q (q (w 0x19641ef8626930b 0x1b3c1ef8632930f 0x1a1c20486449313 0x18740d180fc9317) (w 0x193420a86d0931b 0x14ac375498f9306 0x189429586209323 0x13de27b85809327)) (q (w 0x16024cac16501f9 0xbf402449978a6e 0x9424ccc06100d2 0xbfc269499b82ca) (w 0x6124cec5830b02 0x14a4436499f8b66 0x1e0e4c7878290db 0x268622184450721))))) (q (q (q (q (w 0x2407e810d0309 0x268e0c181450296 0xd4e1a983590519 0xbec16284fb06bd) (w 0x13ee0d280fc86bf 0x109421d49a58356 0xeb444382f90e86 0xa24423856a934f)) (q (w 0xd9a4d4c5670a9a 0x6021b2c365050e 0x6062c4816902da 0x13ba1b3c32b08b1) (w 0x26b60c889ab892e 0x142a3e7c4d70f9d 0x269c2c249af895e 0x135c28249a78b02))) (q (q (w 0xd405a49b1894a 0x142c26b84bc816b 0x74c23144bd8a0e 0x26d61ad828c9367) (w 0xaba4dbc0af07f5 0x26e61ca83c5000a 0x2f2299c5ff0a65 0x13742c549bb806a)) (q (w 0xc5c2c48318937b 0xc6641d831a862f 0x12ea4dfc4d90a11 0x18d24e0c4d909ba) (w 0x1b6a4e1c3cf07aa 0x270e4e1863f07a2 0x1ae635c83df0c61 0x82428f807d03e9)))) (q (q (q (w 0xa241458362938b 0x270c35c86c2938f 0x1dbe26f876e8d73 0x1af436a83d10c71) (w 0x272e0d0827a9393 0xc0c02349cd81fa 0x34c06c8585005a 0xd2c1ae896e939f)) (q (w 0x274e09a818493a3 0xa1c26a49d58272 0x275e258878c89ab 0xefe1df82c10ad5) (w 0x1ae24ecc32d0c39 0x43c07e49db8ad6 0x137c2c549dd88e6 0x10043e684f093bf))) (q (q (w 0x19b2442c32b110a 0x1224f0c6790656 0x151414649e38062 0x279e04180a693cb) (w 0x27a62e880530b39 0x13fa4f5c5470519 0x11243a344ff82da 0x214e26b88528e8f)) (q (w 0x20c23f3c44d0fcd 0x1134153483181ca 0xd1e1a38502854f 0x24c2281c44d0b25) (w 0x113447d493189be 0x253e26e894e91f7 0x25324ebc0f713ad 0x112c42c494d8896)))))))) (q (q (q (q (q (q (q (w 0x27b612b827690b3 0x1624f7c16909a5 0xb7a02cc5950b46 0x148a2d1c03507ea) (w 0x1cfa4f8c85d0a9e 0xcb431249f382c6 0xcb432449f58d6a 0xa5423f49f78c12)) (q (w 0x7d4002812093f3 0x27f626d866493f7 0x224ffc2af0789 0x7b440e4a01828e) (w 0xcc0c1481d83c2 0x123c45084be9407 0x281e14a86ac940b 0x1aa2251c5f30945))) (q (q (w 0x8722f9c619065e 0x282e2b28a098412 0x1b8e37184970ded 0x1b7c506c4970dd9) (w 0x284610480fc941f 0x17ba509c52b0d89 0x101c35145ef8642 0x285e1d483c0942b)) (q (w 0x12250cc2c90049 0x2a40044a1b8606 0x1e3e3c7824e943b 0x16123bfc0fb0efe) (w 0x152446d4a1f899a 0x5a41264549899a 0x288e27087609443 0x1532512c1dd01f9)))) (q (q (q (w 0x14ac3784a278752 0x1cc42e24a298dea 0x1cc60d3827a8b8b 0x24cc1288035016d) (w 0x28b61d688ce9457 0xffa517c4970ab9 0x2bc1fe4a318896 0x3f4512877e9467)) (q (w 0x28de3898008946b 0x21242b34a398f02 0x136c0d881829093 0x268e0d489a29477) (w 0x28f60d981b91449 0x44451fca250439 0x290e47785d09483 0x152a522c0e10385))) (q (q (w 0x24164ce897f120a 0x15aa1fac3f51455 0x7742a64a47858a 0x5b44bf4a4983d6) (w 0x44c5124a4b920a 0x87a526c21d043e 0x21b42bc4a4f8262 0x12c42b5486d87ce)) (q (w 0x294e224858a94a3 0xa0252ac44d0b15 0x13743b04a5781d2 0x2966085821e8ec3) (w 0x1a9a52dc1451265 0x141a52ec449089a 0x159252fc4cb134e 0x13f613d858109fa))))) (q (q (q (q (w 0x13f2530c4a51169 0x9ec0da87a9119a 0x23361aa828c89fb 0x298e04b808d0c61) (w 0x11a532c4090ca5 0x299e06c80d3005a 0x1a0a534c3df0dd9 0x19ba535c62b011e)) (q (w 0x19be5318629011e 0x26fa531c04d0c39 0x112421f4a6d869e 0x29be15f8746887f) (w 0x25060bc80291281 0x87a538c19104ed 0x15c3544a739482 0x29de294856694eb))) (q (q (w 0x64e3ed81930d39 0x70253cc1050dbd 0x29ee0338063026e 0x19a13fc1ad04fd) (w 0x35253ec16f02da 0x10342e74a7f8802 0x2a0e11c82749503 0x22b2131c26310c5)) (q (w 0x6a407e48638662 0x104420685d0915b 0x20be1ed882e950b 0x87a540c4111501) (w 0x4bc2514a878236 0x42608481789513 0x89611682250b3d 0x155627785550aed)))) (q (q (q (w 0x4262cb85b50211 0x13222daca250435 0x8942e844c985de 0x2a3608a81849517) (w 0x22ae13a88ab08ad 0xc6a547c0db00d1 0x16a42634a9185b6 0x16a61a6846a898f)) (q (w 0x10b41a94a93888e 0x2a56235842d88ce 0x162a47cc41911f1 0x8441224a978896) (w 0x25c60ce89709533 0xe46293885d0721 0x48a54dc32d08b1 0x136c2c54a9d8262))) (q (q (w 0x216619f8858953f 0x110c145841b11c1 0x2a8619c885091c3 0x11aa551c41508b1) (w 0xae43c94aa586a6 0x2aa612f8244954f 0x1e82521c3311485 0x2ec23147a18006)) (q (w 0x2ab62de81409557 0xfea1cec39d0a69 0x14dc2c145358886 0x2ac607f8184955f) (w 0x4061168101042d 0x11f2559c0910b19 0x101c2bc4ab588e2 0x14541ce8518956f)))))) (q (q (q (q (q (w 0x167c2d685ff08de 0x14c2cd439d8b2e 0x146603e81f08a2b 0x219a55cc53d0b05) (w 0xe84299486786ba 0x145407a43a18b3e 0x1d2c203886c8a67 0xa142f383e09577)) (q (w 0x142426788b687c3 0xd544da45e78a0e 0x60a4dac5e7116f 0x10c033481b9036) (w 0x159c10489a8957b 0x2b060f0821c957f 0x2b0e283888f134d 0x11fa44ac1e11129))) (q (q (w 0x6444544ac581fe 0x125c2fc89aa958f 0x2b2607f821e8bf3 0x9d2565c0e708cd) (w 0xf3c3764acd8456 0x2b4604b866a959f 0x19f2569c0970ce1 0x101c3674ad5812e)) (q (w 0x27c43754ad78df6 0x2b6e04b867695b3 0x229256ec3710a2d 0x1c4c00488a58296) (w 0x2b86026866495bf 0x2b6c56fc78115be 0x25c3064ae381e2 0x2b9e512824e95cb)))) (q (q (q (w 0x35a571cae30c39 0x1aca574c25102ce 0x115c22c83cf065a 0x874125818295d7) (w 0x2bb60f586ea8497 0x166c4914aef843a 0xf3c419865295e3 0x2bd60b4825095e7)) (q (w 0x2bce3768af30ddd 0x3f2571cae301b6 0x2b8c36a4ae995d2 0x2be60c2866495ef) (w 0x2bee0c480ff02ee 0x1344b7844b0c2d 0x2bfe0cc827895fb 0x17141364b01844e))) (q (q (w 0x2afc0d28a2484db 0x87c12589450216 0x18740f5804d0cca 0x2ba2125c0db043a) (w 0xbc06b45c5906a 0x2142e2800904a2 0x1e040ee85671492 0x2b6c57b824b049e)) (q (w 0x171613486488497 0x194a574c2691091 0x740514b03882a 0x2c1e39b8664960b) (w 0x1ab2574cae90ca5 0x2c2e3328b0980ae 0x195a586c78308b1 0x9a438a864d12ee))))) (q (q (q (q (w 0x1e0c05b80331092 0x15c3324b0f8896 0x24589c7131623 0x212258ac7810c92) (w 0x2cc58a8269082a 0x1e041da8b0f089e 0x1e043898736961f 0x2c5613486528e6f)) (q (w 0x2ba258bc0130145 0x2c4258cc44b0f06 0x9a412886490e6e 0x1cdc58188488e6f) (w 0x26d239bcb0f1632 0x1cdc37749b5836e 0x1a6c57b824b15b6 0xf3c311424b8daa))) (q (q (w 0x23f2575caeb08ae 0x23f257bc65913ee 0x2bdc20a86fb13ea 0x1f4430e4aeb95d6) (w 0x255c2588a248fa3 0x25dc3784af78ad6 0x2c664bb8620961f 0x7ac5508af7161d)) (q (w 0x2c764cd827a9637 0x7ac3658b1b1631 0x25dc3684b1981ca 0x8740f58b190df2) (w 0x1be656d80dd0f06 0x2bde22c8af70fa1 0x2bda58cc135043d 0x374581844b01ca)))) (q (q (q (w 0x2b6c37c821d0dde 0xdc443f46f98496 0xf3c32c86f70d9e 0x1bde3c181eb08ae) (w 0x1bbc37b844b15d5 0x37437c821d0def 0x1b541258adb01ca 0x1be61d68a488497)) (q (w 0x36c56d8adf0c39 0x2b6c39b869a9493 0x1cde5718a490dde 0x39437c85670ded) (w 0x1cdc56d824b01ba 0x37421e83ef049e 0x92e36a824b0e6e 0x116c203832d0d4d))) (q (q (w 0x6f4284443d88ae 0x60a37bc34f0962 0x18a237cc1450346 0x18b2100c7a70402) (w 0x1baa39bc7a70fbe 0x112c36547a78a6e 0x29261b985168fbf 0x19ca56fc53710c9)) (q (w 0xedc1f34ae3812e 0x5c426084ee95d7 0x9b2063c251018e 0x1c5c0bc81ff0252) (w 0x8fc063813f04ee 0x31e0aa80bf0ade 0x31c57bc04d0c3d 0x125433281c50326))))))) (q (q (q (q (q (q (w 0xd1c44440c78ad6 0x1ed434e4347899a 0xd1c0c980c70c22 0x31e2b584950cca) (w 0x36c0638b191449 0x13430c40c78ad6 0x16241258665018e 0x2b6c10e8adb01b6)) (q (w 0x6dc2668506818f 0x114c5754347869e 0x25da3dac19109e6 0x1a7e323869f0812) (w 0x1ed432a8409161d 0x7ac2b584950cca 0x7ac2c4869f068e 0xd1c5828a24868f))) (q (q (w 0x159c2a087790fbe 0x1b1c56e86d8868f 0x112c2b38529068e 0x195a34fc1eb0396) (w 0x72c22b840915ba 0x1b542b3852903d6 0x1624125869f0fbe 0x87456d80c701e2)) (q (w 0x113435e40c795b6 0x1a7e55985988caf 0xddc1cc82e513d1 0x115c15c83e707d2) (w 0x169a1bbc40908b2 0x195a04cc0990b22 0x99407a40c7818e 0x1c5c13b82370462)))) (q (q (q (w 0x292431045a78322 0x156c15d804d00a6 0x100420285830a52 0x1bb41e7845708b6) (w 0x195e06d86650d96 0xa142d385db0679 0x14a42ad82bb0b9e 0x100420784130b06)) (q (w 0x194a2d3c45708b6 0x1f7c36cc6eb06ee 0x7ac32b81eb0cca 0x162412581cb15b6) (w 0x1992063c44b018e 0x2bac22b45a78b4e 0x31c10e8ada8caf 0x31e22686bd0daa))) (q (q (w 0x9323dac32b0d59 0x8ac306478f8f1e 0x12cc28448898c46 0x21c624a887093d3) (w 0x3f2524c88b0a11 0x71c2794aeb94a2 0x31e0638b0a9607 0x2c3e35188510d29)) (q (w 0x22258dc3670dd1 0x1b3203ac0750762 0x185a58fc6f5080e 0x1992590c625080e) (w 0xec43bc4b2392de 0x195413486f4964b 0x2ca615b83e0964f 0x22aa595c2af0785))))) (q (q (q (q (w 0xd5421d4b2d84d2 0x6dc2a083558a0e 0x162450f88db099a 0x104c20785d0965f) (w 0x287c1d68354881f 0x6dc2c488db099a 0x986130859e86ab 0x1ad246dc3d70b31)) (q (w 0x1b42598c649165a 0x87a596c64d165a 0x1dee2c481bd0ef6 0x195a599cadb0d79) (w 0x243c07e4b358812 0x2ce6063868a966f 0x13457e8b210cad 0x2cf622586651677))) (q (q (w 0x3fc0bc82410a2d 0x18842948371043e 0x188613b8aaf0b06 0x2cfe10e81cb0491) (w 0x195c200862102ea 0x1886332804d15fa 0x2cf25a0c5af0dd5 0x2ce459986bd0c42)) (q (w 0x1f763ee8aa88c43 0x8725a1c64d0da2 0x2d1e12b8b458e96 0x195a5a4c44b0c9a) (w 0x2d265a48a6594ca 0x2ccc35e862101b6 0x1b543328b091672 0x2d2e4c586568c43)))) (q (q (q (w 0x195c596cb2d0d9d 0x2d3659d80db131e 0x2d3e10f80ff1281 0xf3c2af82370126) (w 0x94c2c185290dda 0x2bf432b840104ee 0x91c129892296a3 0x2d4404981750a2a)) (q (w 0x2d4e15a837c96a3 0x9e444ec5151139 0x9dc049825304aa 0x2d5e138824696ab) (w 0x2d4406d8a650fbd 0x1af43328b39169a 0x188622586211666 0x22a4532c175048d))) (q (q (w 0x188436a4b3984b2 0x2d3602b86808c43 0x188634d86211615 0x19945acc44d12dd) (w 0xbb45534b5b8c42 0x116422b83a300da 0x95c20480c10186 0x15c0298a5d0c92)) (q (w 0x31c3458665089a 0x1b545ad80db0c42 0x25c35e406d8d36 0xbb656986b6818f) (w 0x19921d1c11306ad 0xbac2fb462194c6 0x2c0a2fbc5750af2 0x6dc55e4aa788a6)))))) (q (q (q (q (q (w 0x3f425a8512957b 0x223644685668a27 0x101422c82e507d1 0x2b4e37b80fc85cb) (w 0x7744d4811b0011 0x1e0410e821f11be 0x2b240bc4b038156 0x2b260c88251027e)) (q (w 0x1bd45adc4070cad 0x28fa564cac90d9a 0x2c0c1a786f7157a 0x2af45734b038b12) (w 0x2c0c564834f0dee 0x292564c44b0b12 0x266c53d4b038026 0x266e428832100ce))) (q (q (w 0x2ac07e814904a1 0x2d7437b899a96bb 0x24055803d111a 0x2b2435b86c51606) (w 0x1e0422586650b12 0x2ac5818008911b 0x1cee3c0873a9337 0x2b2653d8349110d)) (q (w 0xd3c37b8abd01f9 0x52406a8ac90b12 0x9440ee8009007a 0x2234581873b049e) (w 0x2ba4377473b8f02 0x1884599873b131e 0x872446c44b00da 0x29ea55ec457068e)))) (q (q (q (w 0x161422d832114fa 0x19940c884e5154e 0xb455e8aa78802 0x2b263c0844b016e) (w 0x230c38c8b2f15a5 0x2af456487198802 0x2af6225806d0b12 0xd1e22b8347049d)) (q (w 0x2a9c57a802f1435 0xd1c20082510b0a 0xbc38c8346805f 0x2af4225806d0b12) (w 0x1b439d888d0d7a 0x266a017cb330c42 0x170c12843478152 0x1c661e788368b87))) (q (q (w 0x18c1908a7f08b1 0x3f400e8009007a 0x23243c08b030b86 0x1405b4347868e) (w 0x2bcc35e45c38006 0x1884599802f068e 0x28942d5473b80da 0x192c1bb86c0911b)) (q (w 0x2cb2464c6b70d83 0x195c360499b931e 0x199446f898f1336 0x48410f46c18896) (w 0x29f418883490e1a 0x3ec23a835512fe 0x112c2e18589111a 0x1841a78a4a8623))))) (q (q (q (q (w 0xc4407c801d00c6 0x1e0405b802d11be 0xbc1a3844b0d82 0xc4603686211666) (w 0x193436783cf0b4d 0x232433286d900b6 0x112c1a3866510de 0x1b401783110e76)) (q (w 0xbe3568b330c42 0xba131c2631509 0x1405e402f9622 0x169419e43118006) (w 0xd562008458868f 0x279c00f89e50acd 0xbcc01c80088b4b 0x33c06a80850872))) (q (q (w 0x18c033801302ca 0x20406745a78086 0x169e021844b0b4e 0xa32360c35501a1) (w 0xd0c36086d9810a 0x10c2d383210692 0x33c02285a48b4f 0x10dc2c146c18106)) (q (w 0x3f2386c5430b4a 0x144c2b3473b896a 0x11406845138ad6 0x263e45d828c911b) (w 0x266e07e801d014d 0x24ac4dd49e58102 0x1e410e49e7860a 0xb0436c80d89497)))) (q (q (q (w 0x21405046d9862e 0x10e253fc349051a 0x159c53f86d9075a 0x1b2a36cc44b0ad6) (w 0xc14553c4010cae 0x112c36c834314fa 0x29ec1a18a7e8db3 0x20ec40980d894ff)) (q (w 0x18c07e801f0106 0x1b6453f834f0dee 0x2f44dd802d167a 0x1b42c483111496) (w 0x112c599802f0d7a 0x2141d680d28db3 0x15ac2b3873b051a 0x1b0407e45a58b4a))) (q (q (w 0xd0c0228a7b0dee 0x1b6459e85a70b4a 0x11635e806d0b12 0x1696211808501a1) (w 0x292022c0450d59 0x159c2a0828d0592 0x10dc4b345a78ad6 0x144a2d3c5a70d83)) (q (w 0x20c4e74513921e 0x7d409a87668db3 0x1bde07e821d043e 0x3f410f81330139) (w 0x10dc36c86f70102 0x1bda04ec5a70a26 0x2742d3870d13ca 0x2ccc017806d008a))))))))) (q (q (q (q (q (q (q (q (w 0x276099821e808b 0x159a022cb110089 0x3f410e84378412 0x2d245a586848a27) (w 0x1145998b090896 0x11601786bd0cca 0x1a4434287190d1d 0x1b3c5ad86fa8b4f)) (q (w 0x17845a98a808db3 0x156c2cb80f50a56 0x116c24a840d0462 0x96453688ab04ea) (w 0x17861e786d10d9a 0x12542b0817516ad 0x178441b86f514da 0x6240c8818b031a))) (q (q (w 0x2cec36c83cf16aa 0x2d3a2d3c44b0b4e 0x9dc13c8231046e 0x248a2f0c0930cca) (w 0x3f40fb86d98a2a 0xd3c3bd8507099a 0x6440c7868d0c1e 0x1a3c04985e10312)) (q (w 0x178633285a70b12 0x3f400e813100d1 0x87410f8a7d0412 0x100419085830b0a) (w 0xf3c3ef865708b6 0x169c2f08b510dda 0x2ccc35e866500da 0x76585802f008a)))) (q (q (q (w 0x74017c44d0d59 0x1124365401d9622 0x199402b802e808b 0x169e04180a080db) (w 0x1ec200ec01d0da9 0xf403145e18322 0x1c364f380d48def 0xdbe1f4836f07cd)) (q (w 0x1b9a39dc10513f1 0x794127477b880e 0x204e014859a8fbf 0x1ab441dc32b0dd1) (w 0x19b411586b29377 0x180e099860293cb 0x279e37784070d95 0x27e629085190a45))) (q (q (w 0x1a6a04ec09d0149 0xdb43c9401d803a 0x292e09c899486db 0x1bb2536c0570d4d) (w 0x29ee36f86e9145e 0x1a243468a2f0d1d 0x29fe07d899c94fb 0x70a55ecacf0d79)) (q (w 0x20fa564c0f901f6 0x2aa4324483f81ca 0x3941404acf8d6a 0x2c2c2268b3295a7) (w 0x3ec29f899c95d3 0x2c0e026861495e7 0x92e2c480e50496 0x2bf40268b350c11))))) (q (q (q (q (w 0x7440b883f0cca 0x3f456086651192 0x112c40b827b036a 0x2c2c2268ae9003a) (w 0x93c2d580b69193 0x5b4553858495fb 0x394464827b0386 0x74585844b04fa)) (q (w 0x232458186629193 0x74226827d01ca 0x293c13d46639616 0x7457486631193) (w 0x255c51f46638daa 0x2cb65a18684954f 0x192c36287dd0d05 0x205c3c18b2d0cae))) (q (q (w 0x198c00e844d15d2 0x9f23eecb0b0896 0x113433187dd0496 0x199436a801d1616) (w 0x92e02b862e803b 0x198e226808f1605 0x384331804d0c0d 0x11440b9801d04fa)) (q (w 0x6e40d98b368cc7 0x1f7613d827d01da 0x23c3138b350c65 0x192c41686b695d3) (w 0x20b622886b915d2 0x3b4574ca3d0439 0x20b2581c27b04fa 0x11340b9801d0fba)))) (q (q (q (w 0x198e228844b0cc6 0x9f413d81bf01d9 0x198e331869a905b 0x9ea125c08f0495) (w 0x221435f4ae995d2 0x9ec0c4824b0d4a 0x5cc00e86b9105a 0x5cc00e87dd08a2)) (q (w 0xf7c35947dd88a2 0x221602b882d8c5e 0x29741bb8ac10d61 0x6e407e80570c92) (w 0x9f413d80ed0366 0x11443ee8173003a 0x1f761ef868e86ef 0xcb431183df0c0d))) (q (q (w 0x2cb622b8459105a 0x9f4597c0e112dd 0x198c34d8377166b 0x198e4f3845686ef) (w 0x2cde32083df0df5 0x2cee4c3825f0af5 0x1c0a3eec7dd0c55 0xd9c26083211166)) (q (w 0x162459d8b2d08b2 0x1f7435c844d105a 0x2cdc2288173003a 0x11443c18173003a) (w 0x297435247dd87c6 0x1ae422489889167 0x15c4594a5d88a2 0x112c22686b69167)))))) (q (q (q (q (q (w 0x11344fa48b39166 0x116c22b84070d8a 0x2cf604786069677 0x5cc00e8b3b009a) (w 0x101c5964b3b88a2 0x2cec35c8b37089a 0x2cee2288173003a 0x116c22b840713e9)) (q (w 0x6d4508821c93eb 0x2a8435f8a118ace 0x198a5a1c6c50c2a 0x2a84303466387c6) (w 0xf44508863b0c82 0x25bc2268b430cc6 0x11440b9801d1676 0x18cc04786b68cc7))) (q (q (w 0x198c59a844b089a 0x11440b9801d01c2 0x92a331c27b04fa 0x22cc2288173003a) (w 0x1e0c3ff86b68497 0x92c225844d0c66 0x92e2288173003a 0x260c22b85130fb9)) (q (w 0x198c07681b30496 0x5cc00e827d04f6 0x2cec52e424b88a2 0x11440b9801d0ad6) (w 0x2c8438e8b1e8a27 0x116c22b87d10896 0x6ec09c85130cc7 0x92e125827b0372)))) (q (q (q (w 0x25bc289c0e11605 0x92c2288173003a 0x101c59b47dd84fa 0xf4436247ff965a) (w 0x2a1c00448b38c82 0x159c2a682890976 0x1ae40f481eb0156 0x198c3ab8b1d13b6)) (q (w 0x3b45538ac90386 0x1f74226827b04fa 0x11440b9801d0496 0x5cc00e827d0a26) (w 0x27d2125c24b08a2 0x23c31c45138ffe 0x113435c86628eaf 0x6ec09c856b12de))) (q (q (w 0x74125827b0372 0xa02125c45102e6 0xcac381466381c2 0x114422b8459105a) (w 0xddc125869a8e07 0x3541d780868497 0x210407e40cf819e 0x255c07e40d58ff6)) (q (w 0xba41d285fc86ef 0x115c24b8707066a 0x3ec2a443af88b6 0x17f627e8a350a93) (w 0x26dc12784211225 0xdda210c0af0852 0xf1a3eec21d03c2 0xe1c1e3c21f0916))))) (q (q (q (q (w 0x5cc2c584e30d7a 0x23c3ee826f0496 0x2106195845a8fff 0x138a489c08f0d79) (w 0x5cc2c583c7878e 0x244c137824b070e 0x15aa3ffc7ff0f52 0xe1c1df89839382)) (q (w 0xc4c1fb49b78b16 0xc4e1c387fd0e8e 0x11cc18989b71095 0x26de1c3858b137a) (w 0x9f413d81b901d9 0xfdc064827c81db 0x3b43f683870fc6 0x11cc189884b077e))) (q (q (w 0x26dc1c3858b137a 0x92c22887ff0d7a 0xc4e047809b04de 0xf120d9c1b304f5) (w 0x1fb610f83bf801e 0x3523ffcb2f01b1 0x87a06ac58b12ae 0x8744e285650906)) (q (w 0x120e2c580d509c6 0x162c24180d5078d 0x1b444c4843c81ab 0xf1e59685131642) (w 0x11443c183e714d9 0x9ec522827c887b 0x86c24389f101f6 0xbcc01c448389ae)))) (q (q (q (w 0x1ffc0b284390192 0x3f413e803f04f6 0x78404387ed0012 0xe2c04d84510906) (w 0x3541b4843d0702 0xc4c0b9808f0d7a 0x326137824b0b16 0x162c06487dd09c5)) (q (w 0xf040b9826f0496 0x9bc125808f0d7a 0x6e433180ec8193 0x3b6098827a81ab) (w 0x482064c8c90191 0x1af410f89bd0fda 0x23c137824b02e6 0x92c4b140c98192))) (q (q (w 0x232406441b984de 0x70c13d40c991be 0x92c42f41c381f6 0x2b41fc431384de) (w 0x6fe0df827a87f3 0x19620dcc1b912de 0x10e634786fb1552 0x1bc20d9c1b301f9)) (q (w 0x2d3221ec6f51012 0x9f40708057159e 0x5cc0e1821d0396 0xa944b781b90366) (w 0x23c35e826f0496 0x87c1df812081c3 0x3840b9826f0496 0x1ea4070c08f0d7a))))))) (q (q (q (q (q (q (w 0x187438e86e88367 0x6cc04d845101aa 0x15ac37640d581c2 0xf7c10f81350367) (w 0x2a9c06ac0e101aa 0x6e60ee877e81c3 0x8744b78a3d04f5 0xa9435e41c381aa)) (q (w 0x23c137824b0386 0x12ec14488bc8387 0xa9610e81dd0ad6 0x1c2430f89930e0d) (w 0x8ec07a43bf8c46 0x10f454081550466 0x6e437a86f301fa 0x2ba41df871d066e))) (q (q (w 0x5cc152845b08ae 0x35406480e10386 0x8ce0b984e28373 0x6e211dc7f904f5) (w 0xa9437641b99192 0x35406480e10386 0x1bb2064c1b907be 0x6e41ef80c90476)) (q (w 0x1fec44a83768193 0x1ea4137824b0b16 0x143d4812081ab 0x87410f87b903ea) (w 0x5cc18984570802 0x17f2070c0c901aa 0x5cc06a80e10f52 0x32427e8a690192)))) (q (q (q (w 0x122c1e286bc8193 0x9bc125858b043e 0x32411940d5811e 0x354137824b0b16) (w 0x164c07681208193 0x5cc10f80c90d7a 0x354137824b011e 0x35624b85608193)) (q (w 0x152a070c98b0d09 0x12a43c640ed942e 0x6ee07b81bb0373 0x298a064c0c90c71) (w 0x3240e1c27d01ca 0x8ce02686248193 0x48211dc9a9043d 0x27ec10f42a5801e))) (q (q (w 0x27142b34313843a 0xefe460856a86ef 0xf4631383d10c95 0x10f6052809d0045) (w 0x18403382c70049 0x121e17985a28907 0x286a245c13b1431 0x82c03a456582de)) (q (w 0x64e0b9819280eb 0x15222c9c4e1030d 0x10ac2c144fd89fa 0x17f606d8a948b47) (w 0x168a1fac3f504a1 0x135c53045a38a7a 0x13cc19c861c8c97 0x1afc51487f68cc7))))) (q (q (q (q (w 0x1b32384c63b0de6 0x24044f5477f9356 0x32436a47a98b06 0x1fb624a850a8fbb) (w 0x19923fdc7570d79 0x19923ffc27b034e 0x18ea404c58b09be 0x230635f88bd811e)) (q (w 0x1a0e34183cf0d0d 0x2326361808f0c7d 0x1992480c9450cc9 0x42c0c249b7953e) (w 0x5fc2c549db81fa 0x1b741e786c482ff 0x198e24b866293d7 0x32436a80eb14c5))) (q (q (w 0x1da2064c27d0cca 0x27d610e821f03ba 0x9ec064817f043d 0x27ee19c8b2082ff) (w 0x1b3a3eec7dd0cc9 0xc123bfc6c90efe 0x2cf430a40418082 0x1afc1e786d68c2b)) (q (w 0x1da410f4a118de6 0x1a0c34747699396 0x285e297849c8d07 0x87c14780ff0ee9) (w 0x16cc40d4a19878a 0x286e027861c9037 0x198c36f4a298d5a 0x28d611c87168cc7)))) (q (q (q (w 0x239251ec4730721 0x52457348e5815a 0xa6c3a24a4584a2 0x8dc11889f28e8b) (w 0x26360d4898c93e7 0x167c13b81631355 0x8c41d285d111de 0x26ae06a8707046e)) (q (w 0x28661e78a190d79 0x115c19883351355 0x1a6c36f8a1908b6 0x18a198c6e902fe) (w 0x204c07a49ab803e 0xcc619886ec9027 0x220a11ec4990479 0x149a50cc39900e2))) (q (q (w 0xf9a1c6c1ed071a 0xa244ff4a6190fa 0xdc18d49ff872a 0x27fe4ff83c0806f) (w 0x2c22534c23715fd 0x1994198858b09b2 0x2a8642d828c94db 0x29b61988a9f14d9)) (q (w 0x28a3fbc2390fed 0x841654aa78586 0x2c5434d40218966 0x10543234aa98dde) (w 0x3cc5334acf8d46 0x163e01a858e95cf 0x1b22574c0330e29 0x1ec293477b8ef6)))))) (q (q (q (q (q (w 0x7c4664aff80f2 0xf43c585a500ce 0xdb22d2c1b11476 0xd3c548436d86ea) (w 0x96455d437589b2 0x2336007821e8f17 0x1e8a1d4c3a90acd 0x191251dc11509c2)) (q (w 0x136418e4a9184d2 0x2c0e175833a9577 0x149a58ac5390acd 0x2c7e0f68b1d8716) (w 0x257e00380b312bd 0x106c20c88570519 0x106e16082ae8833 0x18e21c4c3890f75))) (q (q (w 0x2cb633b87bb811a 0x2cbe33d808d0c7d 0x159a4afc2db12bd 0xb7c18b4a2d945a) (w 0x2cee0828728966b 0x1b8259ec1cf0e51 0x12259dc6791676 0x126031806902d6)) (q (w 0x19e2333cb3b0ccd 0x25c6336860d12e2 0x72259dc7370cd5 0x1d2c4364b4382d6) (w 0x21b618483e88e97 0x1d2a595c0051655 0x12ac2b5425f84be 0x1d2e04686768957)))) (q (q (q (w 0x2d26353832b0d99 0x2d2e1ac80e708d5 0x115a151c2a30789 0x29824c4c6c71312) (w 0x28625a7c6cb0802 0x116422b82e50572 0x247a5a8c6d507ce 0x2d4248fc2470312)) (q (w 0x11141da850d0802 0x23aa5a7c6cb169e 0x8c42cb48eb850e 0x1c6e38d869c96a3) (w 0xf022e2c5c50d69 0x21fc32443a7874e 0x19c4046863296a7 0x18bc046866c96ab))) (q (q (w 0x25e60f2897896af 0x6e626b80f70371 0xf9a452c8a51219 0x25e4127490d86d2) (w 0x4640c2497984a2 0x229639e88a496bf 0x53a441c3d71105 0x28725b0c03d0086)) (q (w 0x287638a886f0066 0x18d24ecc9d908b1 0x2d963398b63811a 0x2c6e3568b1b0da9) (w 0x124a5b3c2ab0785 0xaae26f82ab0232 0x18ea5b4c51f0acd 0x2d925b5c679011a))))) (q (q (q (q (w 0xcac4284b6d88ae 0x67413c4b6f8dd2 0x2dce190845896e3 0x1b525bac7b10dd9) (w 0x19da5bbc32108b2 0x2de637686390f5a 0x2bce3ad8af30b81 0x21ba5bccb790da9)) (q (w 0xe9c4dc486f95d2 0xe9e3f48b4f0782 0x19d2574c1af0cc9 0xdc45a94b7b812e) (w 0x2d4e35286b50d4e 0x128a5bec08f0c65 0x128e27984f102c6 0x3425bfc14502e1))) (q (q (w 0xf742e840d1807a 0x100c26443d987b2 0x1326538890087bb 0x2e06032804301dd) (w 0x15ac2b384af11c5 0x106267804091c7 0x2e0e191840508b1 0xf025bfc04316fd)) (q (w 0x12ea595cb2b089a 0x136c4934b8592b6 0x4a60948178924f 0x1a240ac4d71029) (w 0x15044224b819702 0x214c0b68814970f 0x4260948108902b 0x15ac1608847043d)))) (q (q (q (w 0x1152094c01d078a 0x59c0a74455879e 0x2e26073846c90a7 0x124a5c5c26914e1) (w 0x92c34b4b8d822e 0x2e3e24383168497 0x1af25c8c37107d5 0x25244934b93888a)) (q (w 0xc42b24949834a 0xe2018c31b00ca 0xde16d8827006e 0x2cea2b2c7b10c45) (w 0x38c23342018402 0x26964d286649677 0x15041c7c9b9071d 0x1eac40a80fc9373))) (q (q (w 0x2e1c25685430d5a 0x12c44814815908a 0xbcc18c48458ad6 0x16042c28541051a) (w 0x1364422856b095e 0xc6c00e866e8633 0x15043a1828d05e6 0x136428185810b0a)) (q (w 0x141c0d2856b095e 0x211426c8aeb0632 0xfbc44385c29207 0x7d412885850b16) (w 0xc640028903043a 0x141c5758165132e 0x15ac25784d9108a 0x1eaa18cc815121e)))))))) (q (q (q (q (q (q (q (w 0x25f218cc3190b7e 0x1ab21f7c4db034a 0x111c35648158632 0x210c15f848c908b) (w 0x12e609c84b89087 0x13c2481c9e50d25 0x1c7c13c49e5833a 0x2e1e1f386a68e3f)) (q (w 0x123a12fc40b04bd 0x162450289d593aa 0x61c3d08184972b 0x267e2c4899e8f43) (w 0x2e5e35e89770dd5 0x2e661a784d90a0d 0x1ce639c843108cd 0x70235fc7170d7d))) (q (q (w 0x60a5cdc0f901f6 0x2a5a0d0c1450342 0x14a44ce4b9d89ba 0xc7416b8934973f) (w 0x7ca49ac70f0636 0x2d2c3a14ba180fa 0x7ec0ed4ba39596 0x3ec2a1899c83b7)) (q (w 0x14a426085f88a87 0x1ce606f87388bf3 0x19aa5d2c8b70a15 0xac3c9497192e2) (w 0xf9c1f480710732 0x116422b82b905ca 0xf241e685d08f27 0xca419285d0974f)))) (q (q (q (w 0xca612c857a864b 0x9d40ca819916a1 0xdcc1dd4b5184ee 0xfdc05a83fa86e7) (w 0x11141d38854816b 0x1bbc2058652874f 0x1a3c115867e9753 0x2eb60ea82489757)) (q (w 0x23ba5d7c19102f1 0xe942984bb184a6 0x14c612c83290aee 0x165a5d9c25301e9) (w 0x734559824504a6 0x9541138055039b 0xde25dac27704f2 0x6c051437985e2))) (q (q (w 0x10cc06f8468976f 0xff43d283fe9773 0x2cee2188b3a8f4b 0x1924f1c2f713c5) (w 0x16fc05d485390a6 0x107421782de9777 0x10be2178966977b 0x9da5dfc14902e1)) (q (w 0x1a8a593c69d164e 0x1aba5e0c6f50322 0x17cc36b497392e6 0x2e3c52245f38fa2) (w 0x291652384b50582 0x294410f8a4d157d 0x29360ee81eb01fa 0x2d3a5e1ca4f01f9))))) (q (q (q (q (w 0x21925e2c58914a6 0xfb63fe852107da 0x3f43ad8a0914fd 0x2322398c9cb0e62) (w 0x6b456986cf0892 0x112c359804f0c46 0x23c36147fd8d9e 0x1bec20387929397)) (q (w 0x1bd2398c7310ffa 0x11643fec6b50656 0x198c3744a098af2 0x9ec3988189035a) (w 0x25143ad82090ace 0x198e3b486d5043a 0xaec54447318fba 0x38c42285a88577))) (q (q (w 0x1dbc2c745a9860e 0x162a2c7c4e10066 0x198e2708a230cc6 0x197c18d84ff134d) (w 0x161417a89ee89ff 0x82412784ff090e 0x6844ce81850b66 0x1d4438e448789c2)) (q (w 0x267c0d685430c1a 0x1ab227fc673030a 0xbc418e46638cc6 0x198c06442f1863e) (w 0x13742d783128193 0xa96152831c8cc7 0xd5a38ec485108d 0x3ec3c44769801e)))) (q (q (q (w 0x1f761e787068edf 0x269e4f7876f09a5 0x115a4f7c4db0a11 0x2e9430e4a7f879e) (w 0x2a260c8818f0dd2 0x24de144837f126d 0xd9a4f7c4b113dd 0x1af2569c32b113e)) (q (w 0xdd239dc4950e76 0x14dc29043758896 0xe262248388974b 0x6ea1f6cbc507d9) (w 0x138418f41bb89ae 0x2d7e26f8b5e978f 0xda4afc44b12bd 0x39c549403789c2))) (q (q (w 0x2cae03e8b2a9793 0x825e5c44508d5 0x36c2d240218512 0x2a260c48a888b4b) (w 0x29b227fc4ff0cf1 0x112c01b4bcd8aa2 0x24de2248936806f 0x822c7c0030b1d)) (q (w 0x2b42d2402186b6 0x26e629b89b88b4b 0x2a5a5e0cbc10cc9 0xf3c2af4a9789c2) (w 0x3160628088979f 0x6125e8c4431365 0x138452a4bd38312 0x6a4041899494ab)))))) (q (q (q (q (q (w 0x2f5606d806101b2 0x93c5ea80cb013d 0x199406d8013049a 0x32e02780570c2e) (w 0x2f5635688410dd1 0x160a398c73102fd 0x13c30a4bd78a96 0x111407580e90192)) (q (w 0xf02064c73102fe 0x32413e40eb8702 0x5fe08586648193 0x186a30ac2c10e39) (w 0x2a8c1e8471d809e 0x60a1e8c45b1166 0x1ee407e473189c2 0x19043d6867c9167))) (q (q (w 0x19c25ecc6dd0df6 0x101c31986cf0f5a 0x2f642ba8bdb96ca 0x2f7e00680a297bb) (w 0x2a740c14be18786 0x240a585890eee 0x1114595801d17c2 0x2f665ed8bd8953b)) (q (w 0x17be22c85ef0e05 0x24ec54e8bd916ca 0x23dc145844d0b12 0x14841d88529088a) (w 0x2cac44984490702 0x91254ec28910ba 0x1a1c595c69704b2 0x8e42af4bdb8dba)))) (q (q (q (w 0x18cc52e869517c3 0x2cdc5f086a297c7 0x2b5c5f184070c82 0x1e822f7c5890bde) (w 0x741e182af001e 0x3240f58bdb0bde 0x11142268589153a 0x72c47b828b0512)) (q (w 0xe04290852910ba 0x28122f7c8930892 0x45c44b818509f6 0x111400e88f70b12) (w 0x1e4c36844fb8bde 0x22ac3b88a908f43 0x10e434d8a918f42 0x8c06d8783153b))) (q (q (w 0x1e8c08780a30142 0xaac27d893b000e 0x72c1448589003a 0xec422288f710ba) (w 0x224c22483810a42 0x234c22c44fb8bde 0x2f642c4888b17ba 0x2f644c487030a26)) (q (w 0x14a422288f7089a 0x224c22483810a42 0xb406c451389f6 0x1a3a05cc0bd0172) (w 0x115a469c62b0472 0x11344a28665110a 0x144c27d85ef11ee 0x13ee449844913ce))))) (q (q (q (q (w 0x28120ddc1bb0e05 0x6ec07e811d12ae 0x11342c48bd90b82 0x1484294844511ee) (w 0x1444985ef0892 0xe0427d80c91276 0x9fe072827e8a27 0x1414442c7d108b1)) (q (w 0x267c0c18485127a 0x162400e85b304fe 0x3743a6498981ee 0x1d343c189888e9b) (w 0x544498474d803a 0x742d9874d01fa 0x24ec00383c30a26 0x112422684fb0192))) (q (q (w 0x17bc1c08893088a 0x193c06e80d289f7 0x19cc57f8b6304be 0x2cac34380c91276) (w 0x13ec36e86c70d0e 0x111442e81cb178a 0x11241c085210762 0x111436a40dd9126)) (q (w 0x249c3e8885084bf 0x1ddc08780fd0df2 0x1bbc392814b0b12 0x112415586cb089a) (w 0x224c42e80dd0bde 0x22ac31644fb84be 0x1bea289c6410c7e 0x80428987970af2)))) (q (q (q (w 0x22d44ab84be8a27 0x742c481bb01fa 0x16ce5ae8aa88377 0x47608e81310371) (w 0x7ac5ec85b30a25 0x1c0c08e848f0952 0x2f640dd8b670e4a 0x7ac12f84fb003a)) (q (w 0x148429485ef01ba 0xe04449885d11ee 0x112422685890512 0xfbc38140dd888a) (w 0x43c07e8b5d0f06 0x1c941de84931296 0x112422685891096 0x4760f580dd088a))) (q (q (w 0x20320dcc10f13a9 0x1bb433b822f07be 0xa841e141bb8c72 0x2f142c1828d0a3e) (w 0x8be117855e8543 0x4740f58bc50375 0x6ee5b483c2823b 0x15ac25287831635)) (q (w 0x2d740dd83bd174a 0x113408e84ad0e4a 0x28208ec4450892 0x1be40d0877901e2) (w 0x7406e858916ba 0x47439280fd088a 0x162408e801d0372 0x47622286d5088a))))))) (q (q (q (q (q (q (w 0x68631c81eb0e95 0x111408e82ab003a 0x6e637c8664823b 0xe0636589e707cd) (w 0x112429383690eba 0x13ee51085848953 0x13ec2a784a90da9 0x1234249813501fa)) (q (w 0x4742938523077a 0x3745e284450b12 0x18444548624823b 0x13c35644a98c1e) (w 0x12a60c481a30952 0xc4a5881b0306 0x124c246813501fa 0x1d74155881f0012))) (q (q (w 0xe2c1de8493043a 0x1624226811d0a4e 0x20aa155c44d1616 0x1b2c37483e707ba) (w 0x10142018a8a87bb 0x19b43598b870aba 0xacc25383dd0d4e 0x259c14643dd892a)) (q (w 0x1b542b7815507ba 0x124c246813501fa 0x11141b483bd0b12 0x27c410e844d0892) (w 0x149c29185290556 0x3ca155c0dd178a 0x22aa1eec0d900ca 0x2c4421c85c50f06)))) (q (q (q (w 0xd7c37783dd0daa 0x2f14226816d02de 0x1114332824b003a 0x10e21afc4490192) (w 0x1e0c36a8b111662 0x1114332824b089a 0x1a021eec4490192 0x62402b84399152)) (q (w 0x35c01981710dde 0x92c5e2844d06be 0xfc06484450cca 0x21c245856707ba) (w 0x3f408d800901ba 0x45c00e89c50226 0x12341c581f10926 0x47415581cb077a))) (q (q (w 0x27142c18589088a 0x44e155811d178a 0x7c62c284d10541 0x12142b5424b978a) (w 0xd7e10f83c30543 0x153c125889701f9 0x148415580dd06be 0x28c5bc424b8226)) (q (w 0x14dc29480fd0276 0x22841468967091e 0x3745e284450b12 0x474125893b00ee) (w 0xd7e08985210556 0xf76087801d16f1 0xd7c1ee81f101f9 0x3745e284450a6e))))) (q (q (q (q (w 0x44c12585210a52 0x1dc434d41f18556 0x260403642ab8d16 0x7c442583c30542) (w 0x44c125893b000e 0x222089c0dd023a 0x186208ecb25163a 0x7c606d86a9009e)) (q (w 0x7be1c581ef0a4d 0x1b610f810b00d9 0x11340d281b71645 0x3cc05e80d28217) (w 0x61a01fc043007e 0x9da125c7a3028e 0x1a2c0c4869b0ee2 0x32408a8a010306))) (q (q (w 0x11342c480fd1616 0xa8610f806d163e 0x2f6c07e81a31109 0x3f449389e70396) (w 0x72c5ed85890306 0x11242268523103a 0x7408a806d0192 0xf0a1afc21f088a)) (q (w 0x8742b5851f0836 0x7408a835f0a9e 0x44c06e8445089a 0x51c05e435f843e) (w 0x68c05ec18301ae 0xfc06c80f3007e 0xc4406b40f38192 0x3f401f80f30242)))) (q (q (q (w 0x44c5e284490b12 0x87c03680c9088a 0x3741af80870542 0xb2a01fc8df163e) (w 0xc1414681bb0972 0x5ac0b6824d06ca 0x25f40a286f907de 0x16245e28445089a)) (q (w 0x3ce2c4894880db 0x2f40ddc7d11619 0x11145e2808716ca 0x16240c1816700ca) (w 0x142b58847058a 0xb8403689f90a9e 0x3c224844d0006 0x48c00580dd023e))) (q (q (w 0xa8607b8113007e 0x1f44165c9e708b1 0x2edc052811d03e2 0x59c03282a1023b) (w 0xb1422285890306 0x27e42a7856b108e 0x113400182e100da 0x48c005800f0892)) (q (w 0x44c01f80f7023e 0x113408e41f181ba 0x37401f89f90892 0x35c0dd411d888a) (w 0x68c08e808716ca 0x111442381f102d6 0x142b58311178a 0xb8403689f90a9e)))))) (q (q (q (q (q (w 0x2c007844d0006 0x47c09180dd0892 0x47607b8113007e 0x21c5b280bd1619) (w 0x59c0028445178a 0x6942f38321124e 0x1b44fc854f023a 0x3c226800305c2)) (q (w 0x3dc08f81230016 0x37401f81130892 0x2ca423f40bd8b12 0x116c1cf877b03e3) (w 0x26c36a849508b2 0x179c1718321017a 0x15ac08e81a511c6 0x27e449d854f0aa2))) (q (q (w 0x2c00782e100da 0x47c0918003000a 0x11342c483b501fe 0x112408980dd088a) (w 0x92a036c0f7007e 0x2c2433280bd8b12 0x2d5a08ec06d089a 0x2c7208fc66500ae)) (q (w 0x61a043c08700ee 0x25bc3328123828a 0x92c02b81b88497 0x11345ab844d0b12) (w 0x6e608e806d007e 0x4740dc81230039 0x1b6222858900da 0x1b5435689e713b1)))) (q (q (q (w 0x4762228449089a 0x111400e85891345 0x7bc036811d01fa 0x48e0468640823b) (w 0x47601f811d1659 0x6e64f383670d59 0x112422682a18dd2 0x2c8a170c4450daa)) (q (w 0x16244eb81ab037a 0x27e42a782e101fa 0x113401f806d023a 0x6ac0c1403f81ba) (w 0xb44417869e80db 0xf9c1f58403080a 0x1c0a8806c823b 0x7408e83691276))) (q (q (w 0x19dc37687ad0c72 0x111436585890d5a 0x3f436a8449089a 0xfc4fc8537088a) (w 0x1b601f8bc5143e 0x1334085857f0ef9 0x44c5e2858901ee 0x2c643be410b807e)) (q (w 0x27a208ec5890a0a 0x2d642c4828d116e 0x199408e84cb01fa 0x44c06e858913b6) (w 0x2f0c036810b007e 0x3f2036c06d0216 0x1b429b88dd1006 0xfc06e8bc50216))))) (q (q (q (q (w 0x1b601f8bc50f66 0xfc085cbc50b05 0x111452c801c823b 0x87c099806482a3) (w 0x1aba099ca4f12de 0x4cc33241bd80ae 0x3dc2c48a4f13b6 0x161426982fb0606)) (q (w 0x1b4226803f178a 0x1844b7413381ee 0x21c18880d701de 0x7433281210c06) (w 0x37422285890306 0x5bc49e80c90226 0x2f1407e858502da 0x1134224803f0266))) (q (q (w 0x80453d4061843e 0x27e429b81130a52 0x4ce036803f00c2 0xb462af87010ab9) (w 0x1b5c36d86fd1231 0xcac426882a85c3 0x2bec0f8430386ce 0xbbc181882f0dca)) (q (w 0xe7c195882b09e6 0xf820f8c3671082 0x156415e86cf1706 0xc165d586688607) (w 0x21040f8839f0605 0x8ac379430386ce 0xc0c188c6790d3a 0x26c1708a7b1206)))) (q (q (q (w 0x11342c483b50266 0x14dc08985290ade 0x111401f806113f2 0x9ea099c44900da) (w 0x116a170c5850fae 0xc0e195882b0ab2 0x139c2ad83df03e1 0x15bc19583030e42)) (q (w 0x29ec37485890daa 0x11142948537076a 0x1b6c19582e083e3 0x4cc3748bc503e2) (w 0x1844fc85370226 0x1b6222803f00da 0x19240f8c4090f25 0x1acc3d6862f102e))) (q (q (w 0x1b435386a90cda 0x27e429485370266 0x1114224844d00c2 0x16bc01f4061807e) (w 0x43400c801080db 0x16243de814b0012 0x741de806103de 0x112457e4133888a)) (q (w 0x1bb2170c06103de 0x8045b28b6b05a2 0xa340108ae685a3 0x161416880f70996) (w 0x4c409b80108043 0x16ac004802104f6 0x1114099808705c2 0xfc08980dd178a)))))))))) (q (q (q (q (q (w 0xef4036806103de 0x87408e851f0a52 0xd82010c11d0a3e 0x142426588b7057e) (w 0xa1c26940878a0a 0x21a08ec003055e 0x132c0d5828d0966 0x1844038b2c8263)) (q (w 0x1ec433b41338042 0x62415fc69b0dda 0x1c94007818505a3 0x2f142c28131023a) (w 0x1624089880701ee 0x1114099801d0b82 0x1b401085270786 0x374226803f00c2))) (q (q (w 0x1b642086f28043 0x740d084fb01f9 0x16140b6818281bb 0x8406e80fd028a) (w 0x11142c4803f00c2 0xfe2398021978a 0x1e0c45281190495 0x68c36a87d108b2)) (q (w 0xfc585897d07de 0x1114224844d0b12 0x8428e858301fa 0x214452e403f978a) (w 0x514126406188b6 0x37400e811e81bb 0x3f401f8445089a 0x3743a78b0a81bb)))) (q (q (q (w 0x84239803f089a 0x11344e68b0a807f 0x146c24483c281bb 0x742c285830302) (w 0x8407e8473088a 0x10e43494113978a 0x2b34367411d8d6a 0x1a043c58692823f)) (q (w 0x1ff4099c83b0263 0xb2c19085071692 0x22fa0c0c4a90daa 0x24f40c141a18456) (w 0x44c25485890302 0x3f401f80dd003a 0x2cb42268449088a 0x160c28e821c8227))) (q (q (w 0x1d8c3324181978a 0x162445481891612 0x1bbc345844d0d36 0x720c0c18108e6) (w 0xb2e222824b928a 0xfc06e81810225 0x13c308403f8042 0x1a5a089c69301bb)) (q (w 0x67413b4181961e 0x116c0308b3685c3 0x1ad4416883680c3 0x225c23943038d4e) (w 0x2cb41afc03f0042 0x240c5e9827886c3 0x159430643658d26 0x13c0c281890352))))) (q (q (q (q (w 0x1f2c089436586ca 0x7408784ad06ca 0x1114226858906c2 0xd7c0108473007e) (w 0xd7e20386b4821f 0x3dc2c489dd0309 0x842268b0b034e 0x27a010c10f007e)) (q (w 0x111400e88a50026 0xfe06d80210106 0x27e29d853f0df5 0x1e0c54d827f0c49) (w 0x234320801d102e 0x11342c1867d0d6a 0x97c5e284450892 0x1e0c54d8624821f))) (q (q (w 0x8ba13fc81701ca 0x9f413f8641166e 0x14fc04f867d0d6a 0x113408785290a76) (w 0x97c01084450892 0x8be2b783c6821f 0x8bc13d81ad1621 0x14ec2b783030a76)) (q (w 0x3943ad81ba845f 0x1134117801d102e 0x15bc12f84450892 0x6ee010827d021e) (w 0x18cc20381bf0e05 0x2474314422f811a 0xf1c597822f0ce2 0x43c0dd85670ade)))) (q (q (w 0x6ee226844904be 0x13c5a4883f0c2d 0x97c22686a708b2 0x15bc22488170f06) (w 0x28641f3422f888a 0x20dc22c82b905ca 0x14341da822f04ff 0x205c2b7878304be)) (w 0x6ec0878449088a 0x113412f8133021f 0x377 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801930),(14,123160269013145),(16,133605629812916),(23,14967038030),(24,4827800336350776597638220719726728),(27,8080610766818475344011),(31,73450471757822331582619793),(32,72845898136035275971076235),(34,14967038042),(36,62871669612204502599942280),(44,351306060910428170),(48,9298276028462949736528),(54,9150665990447714467919),(57,102158511920029105136517204),(58,134700644655253),(67,5132046388762454735794671669797040),(76,387339256378572810),(78,100616656650393),(79,1103515511516266616),(90,67103500542408130997485714),(92,66498963696978243997565074),(93,123709286916303),(94,1004404983230472358),(98,7822230223706865705106),(99,1753143),(100,1581239),(101,4462669911184345734091669016100943),(103,54407565547911714012545164),(104,66496823744058005491163275),(106,544997684231733304),(110,105562780590144),(112,8265123232005697019962),(117,133605562704085),(118,9150688575524450263220),(121,1085495068511821997),(122,222104838832168),(128,544965794837422121),(129,31131758528153741401669642),(132,252556997199629658077849288746),(133,1139544862452605143),(135,1094497319427514550),(137,113262583742528),(142,9298086860238451490864),(143,9150566894761090187319),(145,138548666662967),(148,616566683599807453082953302169),(152,601701125856792429564617515086),(153,4929219807172976993167097285271633),(168,1004420926685913241),(175,227807868816693228183868547101),(191,100616656707630),(192,9298167939325797990464),(201,1080969473349263407),(207,33851841631294956146851856),(208,563016478237351991),(217,1900664),(220,1135026966690144353),(221,4929219812311760276787999877587025),(222,131955220676655),(223,16174817425),(225,12953264175),(226,1080969475564880016),(227,2039913),(230,2398342472199779450890),(233,132506252378321),(237,34456636623030742931537938),(239,12282405011),(243,1099011913835520147),(247,1094498968694907027),(248,6510305309),(254,112434676557185976996888658),(256,1116998272919207993),(272,100617260753031),(274,1842038771873669164),(281,138548129792047),(285,76171514204273412018725044),(286,2434168958625181997713866424156184),(293,1040454674191671449),(303,14967038048),(304,15089729419808250069021),(305,37782510950181813489213480),(310,37478951172067865624117276),(319,4612199482117396848726),(322,216059672625224),(332,98531217830747915955060808),(336,1135039062124118113),(337,122060220735623),(338,589328980125760083290194509991),(339,1071974922774503559),(340,8781690634858376126599),(341,1135012671697158205),(349,36271648864106050285371436),(351,136352328237104),(357,1040454123898986649),(360,136352328237233),(362,12175256456600534745158),(366,599230082514666463382942105804),(368,62126769537041),(370,6510305357),(374,119861130215514),(376,1071978770998075590),(386,9150449853955188408377),(392,9150666030035837517881),(393,73148498426729119549341864),(395,114363102478534),(396,1139547611097325646),(402,1837530776011939919),(404,563009333223759931),(408,9150666050929243381857),(413,29017319088589939268976656),(419,33853022367048455967801360),(425,123709286916241),(426,14831853648),(427,133603213631654),(431,9298086808005408153678),(435,62128917282895),(438,4243142995755611521034),(439,517964540790038600),(441,27506309415044740461150218),(442,1085487920612253835),(443,136903359152307),(444,923349534779777160),(446,102158438020457321854566470),(448,138553095626834),(449,122060220833939),(452,990912328974688403),(454,1094498968963309715),(455,599232500440088164236923617480),(456,8966135553199758000274),(462,307045401760573279756070780968),(464,37481017459626041728663592),(465,1094501715594895529),(467,8486515702034012422344),(468,16711852243),(471,37481165033591828967596120),(473,9003002017000365203609),(479,1121523315708190903),(488,9298122869241979609168),(492,1837521980254421017),(496,36271058496239748084465688),(502,1099011914909606109),(503,132503701938349),(506,995407130629849244),(508,67103500542408132071235723),(519,1837521980522823709),(524,1013431426891833551),(528,76473487314676498885468317),(530,139103053766856),(531,121510733349021),(534,8302034747196278284433),(535,139103322087597),(536,123709890822301),(539,16711590067),(542,7379521876186828505222),(543,16309248215),(554,544988887400505424),(577,53198934889711963091337350),(579,5132043908045750409746585270706342),(590,36573880323514957748928556),(591,37783396483989687744757812),(592,68727597441077),(593,2434168957717639150333346605039656),(597,16711999689),(598,16711999657),(606,74962293209714411527602344),(611,4132561606655254822952),(612,1040432126820360252),(618,1135039612148375753),(635,1139544862318518449),(638,1139543762806513837),(639,344405636991631422713330147469278018060342),(641,14430101639),(648,4612203982967640916019),(650,27179474962),(652,950361788171845811),(664,921065172587917929112461074484),(665,234213022099636242),(666,1013430877135978650),(673,139104932987061),(676,1139547061408899245),(682,37783396483989134968823856),(694,16712007797),(710,26105495562),(711,67103279127421206809239691),(712,26373931018),(713,113811198918822),(714,26642366474),(715,213308745809960),(716,213310893555784),(717,27179237386),(718,27447672842),(719,224853617901608),(720,2269453),(721,139104530211029),(722,72845861093901949281116299),(723,99516541018265),(724,123708950945937),(725,12550815883),(726,3187043),(728,3187015),(730,842273747176325286),(732,3186987),(735,16980582613),(737,119857237680263),(738,9298086840439994327101),(739,136355885244595),(740,513464788983578696),(741,218258695880776),(742,3318091),(743,222656742391880),(744,224306009833544),(745,3318099),(747,132506252337354),(752,544997681681326127),(754,1824024375511933004),(755,75264524673627467636146349),(756,37480131907821365445066780),(758,623996742093050392255105949896),(761,1080987069696835665),(762,1085494518957662409),(763,37783212012036003763724360),(764,74055450753084659509764157),(766,1013431972486389905),(768,37783396497502685851615297),(770,35738087784477),(773,4169428084752130891850),(778,131957033328807),(784,1425552),(805,75264524642109965081100456),(811,53332488708183),(814,100067236249654),(815,1071978770998051017),(816,8818327372738400362545),(817,5132066196104392248426311368163496),(819,594280738807008908822534692914),(823,14362787992),(833,9150593984536695742522),(860,1117015867252736089),(863,8855400972984204591151),(864,139101979648157),(876,292762566370123794),(881,9150675058121249792105),(891,7674566196924947456136),(892,1071959527396843665),(894,9150621011627119288416),(895,9150621011629736509529),(898,8191286726563405881489),(899,544999334170386520),(900,623996742129952878801927929912),(901,1117024664621293736),(902,4787193425973211725244649044156556),(903,116562259992721),(904,463901001410535466),(905,12282355847),(906,133603213631658),(907,62126769504303),(908,563016480385097815),(909,8855301932278463569979),(910,126453501706319),(911,4464621021529241034800),(913,4464621025927287545904),(915,8043712770668483002454),(916,544971292731129894),(917,109962371203209),(918,122060220801225),(919,1139544862183743626),(920,113811266068650),(921,8154325639884241059904),(922,1918668573440794230794),(923,1116998270905163831),(924,1085491220153868441),(925,8597146565299059220527),(926,102814874558598),(927,3099395317540793450536),(928,139103322103968),(929,139103322218696),(930,76472638732920062094139546),(931,133605361377478),(932,8818507551366299836550),(935,127005875388591),(936,9150593984536427307062),(937,9150593972441799458873),(938,8301854576270732017718),(939,1245271),(940,14899863727),(942,1139547611231699122),(943,842273747645841542),(944,15503990991),(946,1139547611097473246),(947,139104933011688),(948,1094484123408851079),(949,15101075609),(950,1044962120432017583),(951,1089973926376087722),(953,138548934615101),(954,544997684231585830),(956,116560246309013),(959,74962256289210157727694896),(960,12550856851),(961,1135030266030686301),(962,1040453573673607303),(963,35737886384145),(964,1089973926376145066),(965,8965680623108684783675),(966,9298244511517264707756),(967,102816284000428),(968,623996742093050392252958212264),(970,234211372563578890),(972,105561236906039),(973,136352327213111),(974,12281339943),(975,563016481592983602),(976,1135026961187086428),(977,1071958977640972426),(978,623989487837070846992120512666),(979,139104933027954),(980,1139543211641471157),(981,132505379938511),(983,563013732344274973),(984,66524816007216),(986,113257281757265),(987,9335052420824927125704),(988,139102986346675),(989,1245239),(991,139102986543307),(992,63225945612343),(993,130853696258094),(994,1103514963975757970),(995,1085489569880154247),(996,1103514961828012178),(998,16980344941),(999,1085497268072218825),(1001,186372858675272),(1002,132506252443855),(1004,1080959577744744497),(1005,1080943079768596527),(1006,4464634545523806445655),(1007,133603213615258),(1008,999917329005011148),(1009,1094495120404332698),(1010,73148498426729119146459270),(1011,127008023109834),(1012,123709890977992),(1013,8191291231262544814215),(1014,1085497266528452713),(1015,8855301946026721869968),(1016,74962293218737005958660296),(1017,118211594543239),(1018,121510196510920),(1019,544999332425244697),(1020,16711557289),(1021,1753240),(1023,12953395246),(1024,139104597319899),(1026,995408229403074696),(1028,15503966254),(1029,3357685767219580567570),(1030,1139531660124684344),(1031,68723839270941),(1032,116011027546259),(1033,234211372765085714),(1034,139104932995150),(1035,12953297049),(1036,72846562218775742375272473),(1040,134702725243050),(1041,68725987041354),(1042,113811198918825),(1043,8781650092566124912779),(1044,42886054371346),(1045,508966138500882511),(1047,66526963687497),(1048,106114214731921),(1049,68725987016733),(1050,12282306695),(1051,68725987041368),(1052,8892402623949276045514),(1054,544997684231815238),(1056,62128917250127),(1057,71939646596776410226499790),(1058,15101321294),(1059,1080992019110232231),(1060,136897587019836),(1063,8191340772507713495179),(1064,68725987041360),(1065,62870636657595015985447048),(1066,123709823836368),(1067,123709488226505),(1068,1071980421070840013),(1069,626472622171621152804904214728),(1071,16175128798),(1072,27448238090),(1073,563012082808397901),(1074,9003105606939157643476),(1075,8892344075504718160017),(1076,1013431975707648145),(1077,11878801464),(1078,50583642447951),(1079,133603213631627),(1080,1085498363892015185),(1081,589328980125787105439929401483),(1082,139102986608851),(1083,8302025745497937526988),(1084,37783101318056363772248104),(1085,1139547609688015048),(1086,14899929171),(1087,68725584314397),(1088,14161469587),(1089,2454453841690544221455374980022290),(1091,139103053611165),(1092,9150404794861318774800),(1093,132503232192657),(1094,66498483964537087903039633),(1095,1085498367919333552),(1096,112434676561689027271131220),(1097,1139544311555875029),(1098,1139544311555612853),(1099,15503646889),(1100,51132592922694),(1101,1842016233361817618),(1102,36572404376805883993489426),(1103,307045703918245733260423987272),(1105,120409074057373),(1106,1094477525533565062),(1107,73148203431966121018425546),(1108,68723839295536),(1110,810745251451207825),(1111,127008492937417),(1112,207189775000682506),(1113,1139531664017686696),(1116,1121523315976560841),(1117,16712081609),(1118,131951596798039),(1119,68723839295544),(1120,131955757875312),(1121,139104932823221),(1122,3800434650984756142156),(1123,1121530454546628646),(1124,136353804386424),(1125,92919471218833),(1126,13356163207),(1127,76171514204273412018962632),(1128,15101255878),(1129,9150422813657874776121),(1130,16712097973),(1131,8892393620597372199057),(1132,8191340771957957787802),(1133,14315218390085811142728),(1135,16308986039),(1136,8929237562002467578061),(1138,8191340768109532520587),(1139,563016481593065532),(1140,3173218325932796346439),(1141,1008927827197239452),(1142,12953264273),(1143,1842034374364004401),(1144,36272091640011414164799540),(1145,309521281802277595749064212552),(1146,133605562704019),(1147,1121529913046393045),(1148,623997044324446744170179715276),(1149,130856313807049),(1150,66526963753040),(1151,15503909071),(1152,15503646766),(1153,9150512907648506642489),(1154,9335169527061635563692),(1155,4464621025927824416824),(1156,517963990832963654),(1157,544997684231667760),(1158,14160724059),(1159,16980582581),(1160,139104530170037),(1161,1753113),(1162,1139543211977171151),(1163,97318457401482),(1165,2140056523923073073162),(1167,1071952922608623665),(1168,68725651284021),(1169,1819489987075645487),(1170,120409073991837),(1171,132502896615594),(1172,133603213394067),(1173,990879889489027212),(1174,139102986313901),(1175,1121529913046163637),(1177,12550750355),(1178,71939609662752017736130705),(1179,1139531116678127770),(1180,9335169526511208620205),(1181,8966135548799832473746),(1182,130304208887976),(1183,1094498968963571890),(1184,18438037426705384029339666),(1185,8781487949233496604807),(1186,15503646895),(1187,1135009371148263485),(1190,1071977121730609306),(1191,69823804979453883109982342),(1192,74961665479931716805853272),(1193,164380478373928),(1194,517946396499173414),(1195,16174817453),(1196,102266461077675),(1197,128108004565193),(1198,1067464173972308107),(1199,8929210537655454359691),(1200,1089992620221554834),(1201,16175055055),(1202,1013431975841890461),(1204,121510666264714),(1205,1859699),(1206,1049465171377447046),(1207,13825605679),(1208,72543150100227312495427638),(1209,8855365002462174257199),(1210,113262583087151),(1211,63228093358167),(1212,1094477525533655194),(1213,842269347921674374),(1214,1071959527463968941),(1215,1139547061408858292),(1217,1121527712747946152),(1218,102815948431406),(1219,9150287705671201398812),(1221,8264979100320718872634),(1222,810745251450986512),(1223,136905372631244),(1224,133049296560245),(1225,9298248963432396005392),(1226,98967926169768),(1227,139104933011692),(1228,53199082463666751790989448),(1229,6641602573642545397905),(1230,139104597442732),(1232,1013432525933666450),(1234,132503232192558),(1235,8929305125891811532982),(1236,76171514204273412018700455),(1237,7674750846159474008204),(1238,4464621031976145002543),(1239,9187564045973885362352),(1240,1121528814205984944),(1241,1085491220154384596),(1242,9187564047073665196177),(1243,16175054894),(1244,5132066197918629690224475889057992),(1245,131955220553809),(1246,15503966415),(1247,1085495067505451184),(1248,1076488417939357864),(1249,1117015863091470423),(1250,134704335896755),(1251,1080981022584717456),(1252,123159664853081),(1253,136353804124185),(1255,76472675432724834878128272),(1256,132506252353583),(1257,1071984816231407785),(1261,8781474436785414463660),(1263,15503966383),(1264,8855364996965891448886),(1265,111611974221965),(1266,508966136890007569),(1267,138553095626845),(1269,9298167937122211668057),(1270,35738087718941),(1271,9187564030578574876841),(1273,299614435835041842712264810553),(1274,102816619552940),(1275,7600761199081552486428),(1277,76170370064718250629636177),(1278,16175194158),(1279,599232500440088165885855023238),(1281,1071953480082743435),(1283,113256610586695),(1284,76171182000682320014311484),(1285,136904768413877),(1286,136347026006119),(1287,136354877808745),(1288,9150666047630171045977),(1289,9298122849998177460310),(1290,9298023757610624966720),(1291,299616854830509825973505589292),(1293,1179727),(1294,1094477526070435974),(1295,139104395952301),(1297,15101190319),(1298,842273747646120104),(1299,1135041812513841332),(1300,1687696),(1301,981896331747737756),(1302,76171514204273412019036360),(1303,544999334170386488),(1304,986403781008244890),(1305,8191345281055143190685),(1306,544997681681260569),(1307,100617059188874),(1308,102816619552906),(1309,7637789816663504404615),(1310,8966153567598267482258),(1311,102816619528360),(1312,842273747176317063),(1313,279803768429039432424491483185),(1314,616564567647505165265147453579),(1315,16711819465),(1316,8892402627796626997393),(1317,128105185681579),(1318,9298280512273448853676),(1319,12282372265),(1320,16712081577),(1321,15973703895),(1322,14430101679),(1323,123708011577497),(1324,12282355881),(1325,102816082665619),(1327,9335137999662872068272),(1328,122060219842651),(1329,1179695),(1330,32989308657711),(1331,66498447125093785481150608),(1332,66524815892497),(1333,117660227665978),(1334,1117019166324744289),(1335,1094495120404390089),(1336,62126769537071),(1337,102816619528327),(1338,123159127523375),(1339,2039925),(1340,126447528566823),(1342,74962256289192566078259256),(1343,66526963794007),(1344,1824026575072108616),(1345,66524816048153),(1346,1837537373954220104),(1347,15503646855),(1348,8707908154457053339695),(1350,1071957328440713351),(1351,7674638254519522304136),(1352,623987673119892079327966888001),(1353,123708950970513),(1354,1013431972687749265),(1355,14698537135),(1356,32989308723255),(1358,5111781304273248051927950887190578),(1359,16175055023),(1360,626472622171621152805172674760),(1361,68725986951197),(1362,1013431976177434769),(1363,110514274508948),(1365,1013431976714731727),(1366,1819479541178261514),(1367,139104933011676),(1368,130853696299047),(1369,26105798666),(1370,1594336947232104486),(1371,563013731606028348),(1372,139104530170069),(1373,1085489569947312326),(1374,136353803935833),(1375,76171514204273412018692263),(1376,16308953269),(1377,1139543212849725616),(1378,91816201084998),(1379,563012080190840879),(1380,1080963428250927248),(1381,1013431976714248337),(1382,66524816048183),(1383,9298023790046486437952),(1384,105565330792512),(1385,307045703918245735459447234632),(1386,138550679928919),(1387,9298276025712023183453),(1388,9298276030114096889970),(1389,1491031),(1390,522480784801194034),(1391,76473745663672971553325268),(1392,1425425),(1393,123157516910679),(1394,100065222516752),(1396,132504104607790),(1397,136905372369068),(1398,102816619585650),(1399,12550856818),(1400,2398310943704054120458),(1401,139104529948847),(1402,130304678666394),(1403,131951059927087),(1404,130853696225326),(1405,15972311079),(1406,981887535050621074),(1408,35737819226129),(1409,32946770737707701399781392),(1410,92919001415825),(1411,842267148361449518),(1412,1687599),(1413,1687726),(1416,1425487),(1417,12282028111),(1418,16712098005),(1419,84122572824711),(1424,9298140877039728304144),(1425,13825851536),(1426,134702188167317),(1427,9298239982623769100336),(1430,1491096),(1431,136351656902776),(1433,1753270),(1434,8043717278673002872970),(1435,9298275989428407902297),(1436,68723839295535),(1437,1013431975372103825),(1438,4464630015532678422566),(1439,12281405482),(1440,16980582514),(1441,8855301943827094438029),(1442,12281413691),(1443,100609676501021),(1444,8855419053355559501905),(1445,1013431975439179921),(1446,113262180384815),(1447,133605495619799),(1448,1747463180235800593),(1449,76170370380021355795865678),(1450,119858982486106),(1451,113261912719438),(1453,68725987041367),(1454,842272097640358027),(1455,127005405601927),(1456,783720353943920781),(1458,123157517369440),(1462,1008906382290419800),(1463,1080932636555960399),(1464,62126769504273),(1465,14026547292),(1466,136343804370992),(1467,15034097756),(1469,126456051843159),(1470,119856968712279),(1471,71333523232276441975726225),(1472,554660008826812776828734939272),(1473,53332421501005),(1474,8855486620552499224744),(1476,1013430876397314193),(1477,563012080190742557),(1478,8781690634857772146863),(1479,995409880751325339),(1480,63228026216522),(1481,15101321302),(1482,74962256293718163119792294),(1483,133055269011547),(1484,1085497266461343889),(1485,1080969475833340078),(1486,15503941839),(1487,139104328450165),(1488,1089987120515678387),(1489,1139534415682281617),(1490,1139547611231699154),(1491,1837521980254511180),(1492,138548934844507),(1494,63225878470698),(1495,508942495175229478),(1496,15089945594790528114737),(1497,14905261979072161218600),(1498,355820108650045488),(1499,110511187460231),(1500,9335065933272942092441),(1501,1139547610023600335),(1502,1139534415615582346),(1503,8707705472689860870283),(1504,9298239982624977158193),(1506,133605629862103),(1507,999912930287337647),(1508,123708950913169),(1509,123709488234656),(1510,1035949972367810657),(1511,544999333096513592),(1512,1085491220020158676),(1514,131955220553816),(1515,9335169527060293648564),(1519,109411675832455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x794292838b15f9 0xc0e0108449045f 0x11643d081bb1691 0x112422685830f06) (w 0xc0c222825f178a 0xcac2e286928377 0x1e0c22c8b271412 0x6c40dd85290a7e)) (q (w 0x97c0108449089a 0x624222801d021e 0x18444f6860e8377 0x47422c832d13ee) (w 0x1e0c087825f089a 0x42c11784450892 0x6ec0c480210892 0x47410580a0823b))) (q (q (w 0x11140dd80f10042 0x4cc5a440f1821e 0x1e340a584590f42 0x240c284810306) (w 0x1e0c07d847316be 0x841c581e6823b 0x11342c4811c8267 0x43c12f80210892)) (q (w 0x42c0788445003a 0x79454e411d8266 0x8408e85230396 0x42c3c1810f04be) (w 0x42e2b384450892 0x1e84548827f0d9d 0x12240c2411d8d36 0xe2c0f784730786)))) (q (q (q (w 0x14341da811d15fa 0x1e0c10480f10b12 0x14fc224801d0a76 0x43c22280210216) (w 0xf7c31640f184be 0x2cdc4c3880f165e 0x11243c1820108ae 0x3c4087844504be)) (q (w 0x3c60108bc51222 0x3c607888d50041 0x42e34d88a90d15 0x1a8c3d885670df5) (w 0x280c0c4810b0cfa 0x162450d803d01ae 0x7945e280f11222 0x19940108209040e))) (q (q (w 0x47a06bc10f00ae 0x1b4434282590ace 0x42e22486710d2a 0x1ca433e878b0cd1) (w 0x604203886c823b 0x1e2c34741818d46 0x159c0c0811d0df6 0x97c22284490216)) (q (w 0x72c5e28911021e 0x42e01081e50412 0x7942c480d70f45 0x15c332810b01fe) (w 0x47c33840d78042 0x1a9c09886b48217 0x43c12f8449089a 0x840f28bc51222))))) (q (q (q (q (w 0x2e605c80d2823b 0x2d52069c0d70239 0x32e18488230196 0xb941f380911105) (w 0xae4353866d0d66 0x1b4206bc45708b2 0x35c18480cb07d2 0x1bd2065c3b508b2)) (q (w 0x114c19586411032 0x2d5403084070642 0x16240278b21007e 0x16ac00480cb15ae) (w 0x1134069824f0152 0x8407889110a1a 0xfe224825f178a 0x1a52030c35f0d4d))) (q (q (w 0x32c030803f142a 0x112412f810f0a1a 0x2f144888009089a 0x8412780a90b56) (w 0x8446a80f101a6 0x27c09980b8807f 0x20c06d8599105e 0x1543208b211566)) (q (w 0x101433e808d009e 0x18401f84070806 0x2f1401080f11222 0x186226844904be) (w 0x1a1412c88d50215 0x2f1448886950da2 0xfc2248021021e 0x27e4868524807f)))) (q (q (q (w 0x14ec1f4830901ad 0x18404f84590a1a 0x97c06983b5007e 0xfe22684490042) (w 0x8601f8ac10041 0x199201fc2950775 0x1ed4279406189c2 0xff44b083fe813f)) (q (w 0x34e16d88e48197 0x13ac18b828f08fd 0x35e1908711020a 0x1a4a078c1df146d) (w 0x1a32085c69d0656 0x6ac4f7410f8656 0x6c06280a4823b 0x1254562401b976e))) (q (q (w 0x47e3ec8276818b 0x1af2098c2b902bd 0x2cea099c3cf087e 0x1a820afcbcb06b2) (w 0x60634e86991216 0x25da0d5ca0d09e5 0x1b2c49681bb8802 0x265c375892d083a)) (q (w 0x234435e41e582da 0x24b43a182c103ca 0x79e4cb86ea83cb 0x194a0f2c1e50ad5) (w 0x117c05241ef8866 0x8bc00f8a1a845f 0x2e4a00fc743108a 0x7e00f822f8eae)))))) (q (q (q (q (q (w 0x97e32482570d25 0x2c4412b891f04ed 0x211434d868b0ca6 0x15c3e1427f8b12) (w 0xd4c5c443038b12 0x19b4027860c8613 0x19ba1b0c09706bf 0x324222827d01d2)) (q (w 0x324337427f84fe 0x5bc4cd804686cb 0x21405c80d9000e 0x273a023c54b0516) (w 0x8bc06f801f0612 0xb1c052416f84fe 0x37c360828d08da 0x160c29e827f045e))) (q (q (w 0xbec236428b803e 0x11b2163c0df09a6 0x14f42c282c703a6 0x7c11780df0b06) (w 0x160c023828b04fe 0x9fc11780df0b0a 0x5ba023c443003e 0x3ec04185830a8e)) (q (w 0x20e13f822f003e 0x161417d81d309a5 0x9fc11780df08da 0x11c00f85830a82) (w 0xc0c422416f8106 0x16140b781e502d2 0x11e00f8083008e 0x2cca041c28917ad)))) (q (q (q (w 0x1baa0b7c445043a 0x1b2c117c6bd15ba 0x1a9c56e86b08517 0x72c14542c78d4a) (w 0x7c2c1852902de 0x18ca00fc4450886 0x1adc34a86cf0fee 0xa2e047862c82df)) (q (w 0xc42181c7690559 0x31a184c27514e2 0x2792188c677088a 0x237c188432f865e) (w 0x118a00fc047003e 0x10bc00f887b148e 0x1f642788af6808f 0xd340c1869b0cca))) (q (q (w 0x3241fb8877061e 0x13340b684c1085e 0x16140b4824d0b8e 0x160c02384630642) (w 0x644278430f803e 0x199434d86e90717 0x1ba21dec0c912fa 0xc1c1a6866109e2)) (q (w 0xf1e190869b09c6 0xf1c3b08057058d 0x8bc0b742c78cca 0xb1c51189c71746) (w 0x130429480c9077a 0x5a412681cb02da 0xc842a58585099a 0x3ec2c1804708c6))))) (q (q (q (q (w 0x11c076830f003e 0x11e2c180fb003e 0x1b8c35e89770efd 0x64427784950ac6) (w 0x1004064869b0dd2 0x130451186650afa 0x7c023841d137a 0x24cc21583950782)) (q (w 0x7c023841d02d2 0xb045228b3481db 0x162c20e856b1382 0x10ac05d80f7003e) (w 0x3ec076897f008e 0x7945df40ed885e 0x51412880b7005a 0x25fc2c584e314b6))) (q (q (w 0x107421980fb003e 0x1b2a016c0ed008e 0xe5420083c1172e 0xb40b4842b1266) (w 0xb600f8047083a 0x1d0c45789770d49 0x100400f86a70d62 0x6ec02340b7883a)) (q (w 0x25dc35e41698d7a 0x5a60b486ea82df 0xb407d84ab12fd 0x2df20ddc0470e86) (w 0x130419786171746 0x1ccc36686b70376 0x1074228856f02d2 0x3b401680b7003e)))) (q (q (q (w 0x1d0a05bc0c9008e 0x7c01680b7115e 0x74c4d7402d808e 0x13340f2842b0e86) (w 0x237c023802d0a92 0x5ac03181c4805b 0x2de474847a808f 0x1b6359806d0db5)) (q (w 0x116422d83cd081d 0x5ae01088f482d3 0x2ae20ddc02101d5 0x21845d341e5886a) (w 0xb1e5a587e8845f 0x1a6a187c7390c0d 0x1374154432f8192 0xef638986208553))) (q (q (w 0xf1e36b8a1108b5 0xf7622d89510da5 0xf1c1ee8b170d71 0xc842c185290762) (w 0x237c23a82a9069a 0xd0c212887b0e1e 0xf421a1c349069e 0xfdc51983ab162e)) (q (w 0x28c1d8856887a3 0x20d425d89c90026 0x19940c881aa87bb 0x1ae40098011022a) (w 0x1b7c22d83dd078e 0x1c3c1a483d1061a 0xaa4190834f069a 0x1b5422588df08ea))))))) (q (q (q (q (q (q (w 0xd0c36a8355069a 0x11920d5c321069a 0x1cac10f430d883e 0xd0e0098017802e) (w 0x87a1a4c91710a5 0x39c3fd43558fd6 0x16d21e8c3430092 0x4540c286f90352)) (q (w 0x38c18641a989c2 0x112c46f88e107a2 0xc3619783bd0356 0x9440ee88ad122d) (w 0x1a403180430432 0x19a1e8c00f001a 0x1384128891716c2 0xd221e8c3d1063a))) (q (q (w 0x5e2708251002e 0x6121eec34904a1 0x16c0ee83dd131a 0xc74007800d0432) (w 0x2bc1e880db002e 0xcbc1de81ab0896 0x5e2258962801b 0x2be37382690ca1)) (q (w 0x1bb437789910fb9 0x29c405786d50d7a 0x222c01843d18dd2 0x3b445940318fe2) (w 0x28a1efc8df177a 0x20c2c1828d0762 0x7741ef80ef07ea 0x2c10e83490092)))) (q (q (q (w 0xc064821f0222 0x13841aa82d711be 0x20e225831d09b2 0x12459280a301dd) (w 0x874005856707be 0x10840418835043e 0x136416b88df0192 0x112c1aa88cd063a)) (q (w 0xc1de832f0356 0x87455f83d08107 0xc3400683430022 0x138426c86650106) (w 0x1e1446f88cd063a 0xc1de832f0356 0x1384546400d8896 0x141c26782de8023))) (q (q (w 0x20e26c80030636 0x1aec37288fd0da5 0xaa446f84748357 0xb5e38b86d68553) (w 0x3400281eb1479 0x18d411c82d683d7 0xe9450b42d78db6 0x9e42af86f102ba)) (q (w 0x8e42b08a351506 0x272c22d845705d2 0xcd44f9430d865e 0x100c53889ad120e) (w 0xc34319863f0c76 0xb5c22d845705d2 0xb5e35c800d065e 0x1b4c31b8239120d))))) (q (q (q (q (w 0x1ae416b86e50dc2 0x28d431b42d7865e 0x2e7a186c6e50dc2 0x28d4384855f01da) (w 0x3b619782d70472 0xa4c175852d0675 0x64448589ad0e0e 0x18c431e863b1212)) (q (w 0x16c46480ed0c66 0xc341de82d708a2 0x3b61978307001a 0x6444858b031359) (w 0x18c431d83d30796 0xf5411c86be8677 0xc3407688c90676 0x1144183805b065e))) (q (q (w 0x7ac33283bd05ae 0x175c1668b9081db 0xb5e318800d0c66 0xa4c1748403068d) (w 0x18d4484845b08ae 0x18dc31e82d70d72 0x16c18386330c62 0x244c272800d077a)) (q (w 0x2a3a02dc1eb01da 0x8640ee80311116 0xc7400787c70026 0x741de84d9069e) (w 0xde4024403180b6 0x111c07385d70e72 0x4c001834f0062 0x702018c3bd00b6)))) (q (q (q (w 0x4c03480471196 0x293c0e040478192 0x28aa024c0c90062 0x341aa804902ca) (w 0x11c06d8bc9003a 0x12602d83bd0062 0x2f2400e89e306a9 0x1a40b3825080d3)) (q (w 0x36c2e1804900ca 0x4c018800d008e 0x8f2023c05b077a 0x1c5c48584f303fe) (w 0x6ac1e3819114e2 0x58c1c54049841a 0xc841e3804914e2 0x26c0188bc9008e))) (q (q (w 0x19941de832f00b6 0xc61de81a90552 0x28c06d8b250acd 0x8741de8013014a) (w 0x2e3c3df40138062 0x1c3c18b83dd05be 0x136455f85670a82 0x3446683bd0006)) (q (w 0x87410f800b11be 0x1b0451540478062 0xc5c55f834905be 0x2c001870f136a) (w 0x16e2df8abe8093 0x222c04184471701 0x2c024805b069e 0x233452081dd008e)))))) (q (q (q (q (q (w 0x32446f821f043a 0x4c01883bd001a 0x1e8c006c713150e 0x4e001811509c2) (w 0x292018c8a90ddd 0x11041648bb7019a 0xec41464047851a 0x28c024ca470ace)) (q (w 0x4c00e82a505e2 0x2c00781110236 0xbec0b8400b843e 0x1c3c14681c505fa) (w 0x54c26c80c9148e 0xa1c4c1400f8006 0x16e10f81110016 0x15ac00d804707f5))) (q (q (w 0xd5402d828d05be 0x3f44d48539001e 0x159c4e282090cc6 0x44400584d9043a) (w 0x1400e821f0236 0x2e009800d0006 0x1a1c36b8ac70db9 0x4e0c88030801f)) (q (w 0x2c3fd401b8dd2 0xc4b484628017 0x111c1aa80bb088e 0xc62b385390176) (w 0xc4a023c0031475 0x87c088821d086e 0xc60188047150e 0x460c480110fb1)))) (q (q (q (w 0x8ea02dc44708c5 0x2eec2b385390a8a 0x1a619f8345051a 0x107420f894704ed) (w 0xc4197806900b6 0x16e281800d150e 0x14a451185791781 0x100402d80c90ace)) (q (w 0x107c197841d128e 0x118c281800d0062 0xd340084069888e 0x46197805b00d2) (w 0x1f5418c885911f1 0x34018801109b2 0x872008c3070a06 0x32018c7f306ee))) (q (q (w 0xc4005405b8a06 0x2aea005c01100b6 0x7c5d140118f56 0x116427483288063) (w 0x3e43f7405b9152 0x20e0c8872280d3 0x2ada052c86f128d 0x2ee13a84570aae)) (q (w 0x336164813b097d 0x1a6a076c81115f9 0x922088c61d033a 0x140c4a74115827e) (w 0x54e26f8b8c8277 0x14c20b1c1e10721 0x57a0b8c8ef0bfe 0x10b4234415f81c6))))) (q (q (q (q (w 0x17420d4c433003e 0x115c22d8403064e 0x9e20e0cb8307b2 0xfaa0f5c18d046a) (w 0x584263420980e2 0x8d644c8ba68433 0x1cfa11ec8b30439 0x57415c83d7040a)) (q (w 0xa9613a85610aba 0x2a042e783d708ad 0x65419b833301ea 0x2f320cac4a114d2) (w 0xa1c42d42a9822e 0x111407589b28593 0xb5e53787e881d7 0x2122178c19d1151))) (q (q (w 0xb5c5a742fb84b2 0x100c202859885af 0xca649f86ea861b 0xcde311804f0d65) (w 0x1af219dc1af1339 0xcfe0d680c906c2 0x121c00f809709fd 0x20840be817b067e)) (q (w 0x6bc0d380fd0676 0x5ee13d80c90d7a 0x2bcc0bd81450edd 0x324596417b8192) (w 0x32404b865c834f 0x2b920d7c27d01ca 0x6bc1b2433b809a 0x162a0bdc6bd02f6)))) (q (q (q (w 0x1dac3dd41af89ee 0xd0e1438a5e867f 0x20e21a2c41d0a69 0x149c375434789b2) (w 0x5ec07683c08693 0x74412240ed8b12 0x288c332417b84b6 0x5ae0b586ea84b7)) (q (w 0x1a3434e871b04ed 0x91428883e686ab 0x29e06680a686cb 0x8c411b88790aa9) (w 0x1be451f40cd84e6 0x168401d42738b12 0x584013805d00fe 0x3042bd892106d6))) (q (q (w 0x102c43f82770186 0x9e049808f04d2 0x102c01382cf07d1 0x194c35e86cb0dde) (w 0x7c22180210d36 0x1a02013c4470d5a 0xee02b86b51672 0x2d4a02ec5450acd)) (q (w 0x111c22184451436 0x59c06c407f803e 0x30607e85890306 0x1bac03f80851646) (w 0x271c528805d08ba 0x17658a8461088e 0x271c02e85010ad5 0x120405e405d888e)))))))) (q (q (q (q (q (q (q (w 0x4640c340c39276 0x24ac4d080c3114a 0x7244ca854d004e 0x7c2c481c500d2) (w 0x4e425d846108ba 0x111c162836305fa 0x1740e985670ed6 0x14740a940c38ad6)) (q (w 0x1a4156874f0a9a 0x3242b38a87038a 0x4e416284bb0186 0x7c22381d30ad6) (w 0x10f2034c05d088a 0x30e1628461150e 0x1184061809d0975 0x1740e9856b058a))) (q (q (w 0xa0404b8970813b 0x74c24a846100d2 0x111404e86bd0ad6 0x28202ec44700ba) (w 0x118400f854d0762 0x15141a940698ace 0x1a602e856700d2 0x1742b3853906a5)) (q (w 0x304332405d80d2 0x124230845d13a2 0x15ac258850106a2 0x3ec1058a668093) (w 0x159c230845d0092 0x1baa024c35106ba 0xd74024802700fe 0x11842b585010502)))) (q (q (q (w 0x199402b88448093 0x291c10f8847022e 0x19ba024c0490ad6 0x126024805d088a) (w 0x17630e804f1089 0x210c034ca0f0dd1 0x11142238589092a 0x1fe02e835d0092)) (q (w 0x13cc14a8afb08fd 0xc842c486e90dbe 0x1fc02e835d108a 0x4d45ca8b1080ff) (w 0x162403f8843097e 0xd640248445088e 0x1af402e835d108a 0x46c50e407f888a))) (q (q (w 0x9c1d1870b0922 0x111c2c480c90606 0xd641ae8049088a 0x1fc239847500ba) (w 0x1db411082ac813b 0x21402b80a70cca 0x96412281cb0ff6 0x9c064869b0d16)) (q (w 0x118418880c9013a 0xd74422835306b2 0x111c222804900ba 0x1bbc03f847308ea) (w 0x109c1fc4049803e 0x1baa02ec2db0896 0x14340fa407f870e 0x2760f086ea810b))))) (q (q (q (q (w 0x1baa053c5210dd5 0x14342a640c18a4a 0x36628681f28187 0x1baa08cc50d0729) (w 0xe14375411b8a7a 0x586286839282a7 0x1baa0b3c51f0dd5 0x7b437541878a72)) (q (w 0x7263f186ea838b 0x1baa0f0c50d0f89 0x168c37541ed86ae 0x7d644986ea83e7) (w 0x1baa105c8f70dd5 0x143416e42218e8e 0xab628688a68503 0x1baa162c8650dd5))) (q (q (w 0x14343f242cf91aa 0xbf628688ce85bb 0x1baa181c92f0dd5 0x1d7437543519252) (w 0xd66286899286af 0x15221aec43f0dd5 0x1c5437543638a1a 0xdde286890486d7)) (q (w 0x1baa1bcc7670dd5 0x22543754385955e 0xe2e2868abe870f 0xc4a11dc50d0475) (w 0x143427e43138a1a 0xe4e58a86ea8723 0x27fa1c6c38d0dd5 0x14344af43958a1a)))) (q (q (q (w 0xec65a786ea8747 0x28b21dec9790dd5 0x14343c443c78a1a 0xe3e286838e87a3) (w 0x1baa1e9cadf0dd5 0x14343e443d5974a 0xf762868a2687b3 0x1baa1efc50d134d)) (q (w 0x2b0437543ed87da 0xfe6286876e87eb 0x1baa065c50d0195 0x4cc37540218042) (w 0x29605286ea8267 0x1baa0f2c1e50dd5 0x58c375440b8fbe 0x6ee0dd86ea82c7))) (q (q (w 0x1baa20dc50d1741 0xb5c37540eb81d6 0x9e01386ea85af 0x2b2a210c8890c21) (w 0xc4423342c7858e 0x90c0ab82768623 0x88c108859704aa 0x1c6c3464211844e)) (q (w 0x3e00786968487 0x15721a8c35112f5 0x8a413a442b8a56 0x10b613b869a8453) (w 0x10be36383cf0d9d 0xaee27882bb09dd 0x2e4221ac3351485 0xc342c684378056)))))) (q (q (q (q (q (w 0x24c22d8457056a 0x10f61b480a68873 0x2a520afc44502bd 0x15c422c443f81c6) (w 0x9dc580826088bb 0x19643508623174e 0x2f3a130c457079e 0x14a437686d50f32)) (q (w 0x107426681b50b02 0xc843f6847e836b 0x414200829508aa 0x133444784db0cca) (w 0x1b5435686df084a 0x223c26c84d70dda 0x107426686bd036a 0x13342c2835d084a))) (q (q (w 0x19920dac4cd03ce 0x1092028c1a500a2 0xd6c46b44559176 0x133422a858486b7) (w 0x192a0dac1b506c6 0x115607b89b1034a 0x117e50f88bb110d 0xd8a22ac96b08a9)) (q (w 0xec435e446188be 0x1004219869714fe 0x6d426684610b0a 0x12545bb850a88c3) (w 0x1184115855d10d6 0x14a42c284330802 0x1cea230c4cd0b02 0x2e641ad86b30762)))) (q (q (q (w 0x1184376435b836e 0x1a5a22fc95708be 0x1cc2130c27904c2 0x14430e4147828e) (w 0x1462668ac3136a 0x2a2425789b90781 0x25dc09f86bd02f2 0xc1c028858907f2)) (q (w 0x15043328105102a 0x16142c083ef0802 0x1334106868b0d96 0x1464ab869b036a) (w 0x1b7a1fcc2750cfd 0x1f02028c36300a2 0x255c34d805104ae 0x1152028c45f0ca6))) (q (q (w 0x8340288363099a 0xd6c3c3862280a3 0x1a6a1adc6a10dca 0x157424a850b10d6) (w 0x199429481b506b6 0x74c3a187cf1272 0x79c2c28581075a 0xd6e4ab8051099a)) (q (w 0x1cdc018804d0841 0x1f3c49c866506b6 0x255c106874303a6 0x16041d6805103ce) (w 0x1e6a0e9c4cd0b0a 0x14426681e712ae 0xec413086bc86b7 0x12f40c481b706b6))))) (q (q (q (q (w 0x23ac21d82e305f2 0x79c20083ad03a6 0x255c02885850b02 0x55426681b508be) (w 0xdc414c405181ee 0xe720aac30d0b62 0xb3418541b584aa 0x74e0ad8142836f)) (q (w 0x241a130c32109d9 0x116214cc22b079e 0x1c3c18b435b886a 0x108619886d486c7) (w 0x3420b1c47302c5 0x27ac37d40d181b6 0x115626a811e8877 0xca222fc1a316fd))) (q (q (w 0x84c13c432988e6 0x11960ac891a88c3 0x22234c2570489 0x22c2ce4475838a) (w 0x12061a9885488f7 0x1a92243c021089d 0x1aaa244c62f011e 0x1ee406c448b8e3a)) (q (w 0x13641a782a6891f 0x11b425a8430854f 0x1bd2218c0270ad6 0x116c41b845713f6) (w 0x16244e9856a88db 0x1a1a248c01d0ff2 0x186436e86d705e2 0x129e23684938d2e)))) (q (q (q (w 0x295c01380df0861 0x1244024856b0272 0x9c01087fa804f 0x1abc48187168043) (w 0x1b62013c26f00ae 0x1ec4333806f03f6 0x1bcc33c81730612 0x2d0437a404984de)) (q (w 0xe1423983ec8273 0x2d044f341fb8f4e 0xfb60d285e684df 0xc9c02a8ab30619) (w 0x1a72218c45b08ae 0x90c13a41ad835a 0x29941aa44918d3a 0x204a254c2430d1a))) (q (q (w 0xd540e881570256 0x1a3412282470922 0x1e419441d18486 0xb1e22182c680f3) (w 0x4e2194c3f11299 0x37c4b2413984b2 0x10c38789aa86ab 0x12c19e404381b6)) (q (w 0x2acc2ee83f180aa 0x1246201830d0b96 0x2ee2255c1bd0cc9 0x7c23544af803e) (w 0x111e2238aaa8963 0x12a2259c01f0ec9 0x12d62c786650192 0x12e634d82ab14e1))))))) (q (q (q (q (q (q (w 0x12d410e89c50b06 0x32405683f315de 0x112c03f858f0cca 0x13643d5831a87e7) (w 0x54c16d844b07e6 0xb6c26c894c87e7 0xdc4ac8064896b 0xd8c01e82c30072)) (q (w 0xcc201bc2db0e1e 0x8744e284930ace 0x32425a894d09ba 0x54c01b83fd0852) (w 0x112c57782db07fe 0x26744ae8580806f 0xffc577821d138a 0x110425a82db0896))) (q (q (w 0xffc0a98287006e 0xde22582db07fa 0x23644a68749062d 0xb6c0e48003006e) (w 0x29c446040378896 0x138422a86651792 0x1fa425a81c9129a 0x1074197841f014a)) (q (w 0x112c16d83fd006e 0x196122868a806f 0x32420e80a58556 0x2bbc00380ad016a) (w 0x137423983490396 0xfcc22582db0cbe 0xf542104317806e 0x137423983170882)))) (q (q (q (w 0xa1c144865f09b2 0x1c05680b505b6 0x112c577803707e6 0xd240e58064862f) (w 0xc5c3db82ab08e6 0x2bbc06483f305b6 0x19601b80ad0896 0x72c06487b70149)) (q (w 0xbe414683ad0182 0xb6c03284dd0636 0x1c05680b5062e 0xdc1f9844b15de) (w 0x1961ba8a62806f 0x138450181890859 0x29c425440a58192 0xaac0528665002e))) (q (q (w 0x12e2052c32f0192 0x91c34540b58192 0x2d0c39840c1827e 0xb6c0608039104a) (w 0x2d437440c18192 0xaac00b80c10cca 0x116205ac0a50192 0xd340078a71159e)) (q (w 0x137418d86e90642 0x32415582db0896 0x3e00b8665016a 0xb6c003844b0195) (w 0x1c00182dc8183 0x3e00782f9806e 0x112c060837f0781 0x1c1432f828d006e))))) (q (q (q (q (w 0x29405a800f09c2 0x124a007c2db0896 0x111c38782fd0662 0x87c08b80c106fe) (w 0x197c18d805d084e 0x32416d844b09c2 0x3c0568017006e 0xc54385848c814b)) (q (w 0x2d626e829d1172 0x64c34d871f0dd9 0x270a060c3210cca 0x158c060843f01a2) (w 0xc6c14784850776 0x78410f83ab063e 0x174213836902c2 0x25ac44b86e9016a))) (q (q (w 0xb6c003844b0d7a 0x137405680370192 0x5c00780a505f2 0x3e05282f911fe) (w 0x29341988ae10c31 0x108202ec2510292 0x1741b1829b078e 0xdfc00b88ff043a)) (q (w 0xb6c1fe884f0832 0x3c1d1844b0166 0x13844a64017806e 0xb6c00780b3002e) (w 0x24dc3a283c4801f 0xdc22583a30166 0x23fc17c4017801e 0x21d4156405d802e)))) (q (q (q (w 0xdc02e800f07ee 0xb7202ec2db0896 0x174212865f09ba 0xb6c00380030896) (w 0x1d6400b800f006e 0x674444400f8896 0x188200bc27704ea 0x6843764037952e)) (q (w 0x1bbc33b869b0d16 0x29616d8a3080bb 0x2d616d844b07f9 0x39415583090d35) (w 0x5940338805004a 0xc0401c814d01ee 0x137446c87a5078e 0x2d41948427084a))) (q (q (w 0x3c16d80030896 0x2a5c01b83750cca 0x1fa41fe4039814a 0x29c2052c2db0896) (w 0x1bfa024c0490ee6 0x2db433b845901ae 0x1a6c4768b650dd2 0x1004128813f0092)) (q (w 0x34c3f38425078e 0x29401c83a307fa 0x199400782db0896 0xe654b803706ea) (w 0xa241b1829b0195 0xb6c003844b0072 0x1bdc3d24039806e 0xb0c143870f1526)))))) (q (q (q (q (q (w 0x13740e480030562 0xffc0a98363129a 0xb6c01b80390896 0x29606d866e8093) (w 0x2942208b4b0cdd 0xa1c1fe800f0092 0x13740e480030562 0xffc0a98363129a)) (q (w 0xb6c01b80390896 0x25c3a883ba8093 0xffc14786bd06d2 0xde41fe841d0392) (w 0x54c1b1896d0092 0x7244a683ff09ba 0xc22580370072 0x199201cc00f05b6))) (q (q (w 0x2cca024ca9700ca 0x296007806586ba 0x6ca05ac00f0ced 0x25044188101170a) (w 0x95c0bd81750d36 0x4145d681d50f82 0x1b7c34586530c72 0x1af405a8091011a)) (q (w 0x112c01b80a515b6 0x12454b8665015a 0xde00780390166 0xb6c01b87e71665) (w 0xf242f4400f801e 0x116422d8899079a 0xe603f83fa806f 0x128a024c9b50c49)))) (q (q (q (w 0x9e413b812f04a6 0x2c4c42240a589e6 0x2d612c8b44815b 0x9e413382370b2d) (w 0x250a060c4a104ee 0x10f2065c5890006 0x346383803f0a52 0xfc2069c0290e69)) (q (w 0xc34142858d0bb6 0x6b206bc403080a 0x4c413b40f78362 0x4be22b845904ea) (w 0x702098c4011019 0x11ec0e041498b3a 0x536017804500aa 0x9cc0c181150d15))) (q (q (w 0x284051802300be 0x220408c82890756 0x212011c7130b12 0x1de4103800916ba) (w 0xabc1448aa700ee 0x1c4c0e580230786 0x11242268487043a 0xb2c0a88445003a)) (q (w 0x8c0a686388047 0x17e248836e8047 0x13cc23080f70c39 0x11fc07f8afb030a) (w 0xc2c1f281fd08de 0xc3441782b7057a 0x17c42ff804510a2 0x24402a859d0b1a))))) (q (q (q (q (w 0x18e400e8589009e 0x1124243802f029a 0x11641cf8445089a 0x116011867708b6) (w 0x19da03bc0550131 0x236c21840238046 0x17a042c0551566 0x17e19183270656)) (q (w 0x121c011802f008a 0x1b2c2228449089a 0x8e22286d50892 0x8c23582d708cd) (w 0x11613588e6805f 0x9204cc70f0635 0x960318067026e 0x462031c0230781))) (q (q (w 0x8c1e2406780f6 0xa3403d888c8143 0x8c04083830782 0x15ac30a821e80f7) (w 0x8c1df40818142 0x248419388f08147 0x20dc55b83650176 0xb9412c840710a2)) (q (w 0x3e45cd84828177 0x456007800881ef 0x2a1426282250ab9 0xf6c44f84ed08ba) (w 0x1ba436f86ed00d2 0x205c3294137873e 0xf841cc887f029b 0x21442ba82b905d6)))) (q (q (q (w 0x1b2c137809b106e 0xed45a086ef06ba 0x5462b385290aa2 0x27a0b0c02314c1) (w 0x39456486e909c2 0x9f4061818909f2 0xbac1f0839704f6 0x20cc55187af0572)) (q (w 0x1254294809b0dde 0x9ec52583d08137 0x194c2c5809b121e 0x8c1da80c9102e) (w 0x5442b585670aa2 0x27e43e85168137 0x54404d868b03aa 0x32433b85670a52))) (q (q (w 0x4040a0409b8046 0x2acc2cd85970b7a 0x1f040bd802904ba 0x5340ea8091175a) (w 0x1bb406486770d16 0x8b42ae40c38136 0xf5c2fb8879093e 0x2a8c3d7841507b6)) (q (w 0xf12072c52b1066 0x1cbc004807517be 0x93c07680330162 0x394377858b049a) (w 0x32433b81cb039e 0x30c04d86ed0046 0x27a03ac8170ca6 0x93c019872f0a52))))))))) (q (q (q (q (q (q (q (q (w 0xce011858b049a 0x3b601185c70781 0xbfc1ef81af04f5 0xcc07685810b06) (w 0x392019c0230192 0xcc3778415008a 0x30c40b865300ea 0x26c37680c90cee)) (q (w 0x115c1ae89e68067 0x2a7c4b18b0a808b 0x4dc1b340758046 0x16b423880b70656) (w 0x218c1ed83d70b32 0xed433b86ef008a 0x1b7c03486e90dda 0xf5c56986ac808b))) (q (q (w 0x15bc1d78a5507b6 0x1ba437680c9008a 0xcc0e186650dbe 0x212022c09b00ea) (w 0xcc1ae40759706 0x116420280848067 0x1ab4420832b07b6 0x1b2c4de80b78dd2)) (q (w 0x1bb4022885f0066 0x32433b80230136 0xce0648677018e 0x21c42b04045834e) (w 0x160c377409b88b6 0x30e20085290a56 0x1cc4aa847908dd 0x17c4207840504da)))) (q (q (q (w 0x3d42cf85d30b9e 0x1cc0e7809e80e7 0x30c2ae812d04c6 0x11434d83d707b6) (w 0x5741e786bd0046 0x41459e849c80e7 0x135c19186650dbe 0x26fc28486ad09b6)) (q (w 0x157424a84eb0dd2 0xc840c480450d36 0x17d43fa83c0813f 0x160436f85830996) (w 0x25ac394850f08fa 0x1af401180450d36 0x1bbc2a98529079e 0x23fc36f40c38a56))) (q (q (w 0xc8c0cf86ad020a 0x30c09382a50666 0x154c297835b0dd2 0x5740398459013e) (w 0x1a6c15f86bd04ea 0x83402283cf07ae 0x8c35e40738aa2 0x24c1dc889a813f)) (q (w 0x396047809e8187 0x8a2076c9770d29 0x4c422b410184b2 0x42612a8108824f) (w 0x18e2096c4391211 0x68c25340e581ca 0x98c1144131834a 0x242415a8154826f))))) (q (q (q (q (w 0x282a0a0c45708b6 0x1f4c1be414d818a 0x116c44c840d064e 0x11436a415188ae) (w 0xfc02a836c808b 0x115c22d8899064e 0x92c0724155852a 0xb944148b9082cb)) (q (w 0x8c0b28b3282f7 0x61613887c082cb 0x2af20c9caf508bd 0xb9c46241a78046) (w 0x6b630583670656 0x186a0d7c023089d 0xcb407886510b4a 0x1a240d580fd168e))) (q (q (w 0x7401186990d56 0xf3c0aa40f181ca 0x1ab401186bd0dda 0x39400e8a5901e2) (w 0x87a078c165035e 0x1b7c503814d829a 0x296435e80f101fa 0x59401180e5003a)) (q (w 0x6ae0b286de81e3 0xa5423f849501e5 0x3fc0d586ad01e7 0x39400e80f1043e) (w 0x3c636a80230d7a 0x6be0a082e5045d 0xf9c37784010479 0xe020d9c3710e32)))) (q (q (q (w 0xdc40d986ed0632 0x296401186bd0d96 0x112c18380e5003a 0xc6449c41b381e2) (w 0x6cc36583710702 0x1af40b280e5003a 0x3c422583070046 0x27d400e40f18daa)) (q (w 0x741f781b381ca 0x2cca078c0f101ca 0x3c607881c18046 0x243c4778a850ddd) (w 0xd9c19580a503ee 0x1b8434480fd0dca 0x3f2052c6990d56 0x2941dc86ed029a))) (q (q (w 0x3c404f83cf079a 0x39400e8a5902ca 0x1aac42086e0814b 0x5340aa86ac829b) (w 0x3c404f80a50387 0x1f3441540a582ca 0x15ac200823b092a 0x1aac37086e506ce)) (q (w 0x8d41b340fb81f6 0xcac1dc81c98186 0x7861e78a110d66 0x125407f8a0708fd) (w 0x7860f0856b043e 0x59407883cf01f6 0x3c404f8bd50046 0x30c0b440a5814a)))))) (q (q (q (q (q (w 0x1aac0a686510656 0x15ac1dc80c481f7 0x8c0f040c5843e 0x51449280fb0386) (w 0x27c05286e90366 0x8c072801d089e 0x2af204fc16501e2 0x8c35e86df018a)) (q (w 0x4b436540a582ca 0x27c35e80a50896 0x8c59986d50046 0x29605a868a813f) (w 0x31600f86ef0d36 0x1cf40c940f1813e 0xdc443f861d0ca6 0x8c35e80ad0d96))) (q (q (w 0x1bbc02789f50886 0x3c404f801f108a 0x7e04f88451622 0x27e4548185117d) (w 0x7e011801f1665 0x25c3398437035d 0x205c07240ad8d7a 0x39401986d481e3)) (q (w 0x7a096c01f01f7 0x7e09680e50ed6 0x7c08b809d0435 0x19cc0f88642813b) (w 0x4b635e809705da 0x7c01181df02c5 0x51c23a8ad8828b 0x24e40d28473008e)))) (q (q (q (w 0x58e00f8a5901fa 0x6161e78b5b075d 0x194432686550cb2 0x8c35e801f168e) (w 0x6be5a3864e8327 0x7434581630326 0x11d410e419381ca 0x4ba0d2c1a5028e)) (q (w 0x38432281fb0556 0x196a070c01f0d0e 0x7c3268b5b03f6 0x64c07081af168e) (w 0x4b401186bd028a 0x1a6c243802302ca 0x2f407e40e1803e 0x39400e8117013a))) (q (q (w 0x20dc1d7409d912e 0x1a2434786830dd2 0x8c00f86870d0a 0x161421d846c817b) (w 0x7401181a302da 0x161456c411781ca 0x2449e81c508e6 0x100408b81470306)) (q (w 0x296407e85890cae 0x45e00f80e5003a 0x18640258a690f29 0x1b040f2828d0086) (w 0x3f408b86db0dba 0x94c12a80cb14b2 0x7c5a2809304b2 0x740b180bd0d7a))))) (q (q (q (q (w 0x332021c02301ca 0xe942b98335086a 0x29fc1d780d50406 0x10bc36687dd11fa) (w 0x10c36386c90d9e 0x5140b180230d7a 0x7c24380e1013a 0xeba021c0e5003a)) (q (w 0x61434e40bd879e 0x1a5c34a86990d42 0x740a281630086 0x27401186bd01ca) (w 0x72021c01f090e 0x3f400580e5034a 0x32e00f82cf0042 0x51c2ce8ba70261))) (q (q (w 0x71412480090052 0xe14049821d0396 0x7432b8401080a 0x3f400586bd01ca) (w 0x1a2c16780230042 0x8600f84870086 0x840fd80b50db9 0x7c04e80430d16)) (q (w 0x1b444f3805a819b 0x33436386cd03f6 0x274021868b0196 0x1a52021c01f090e) (w 0x8602186970042 0x10e33a83af0cf5 0x392010c0210381 0x3ec01040338066)))) (q (q (q (w 0x2ccc00f8aee8043 0x86010809d8046 0x1bba065c8fd066d 0xa541e7893902a2) (w 0xcb430d862301fa 0xf8c072801d003e 0x8422580cb0be6 0x1bbc0ca88a8819b)) (q (w 0x1acc30980fd1272 0x17cc06686930d02 0x1af4072801d0196 0x59401180210896) (w 0x7400f8a5907ea 0x2ac407940cb81ca 0x1af42c481b113b6 0x2d1c2f440cd8046))) (q (q (w 0x42c346839b02a2 0x210401f882f0646 0x69c036845b08ae 0x1af41f18295019a) (w 0x6ac01180210896 0x39400e801f07ea 0x8422586ad0196 0x11fa00ec1c10daa)) (q (w 0xa5410f80ff038e 0x7401186bd0356 0x704010844b0d5a 0x30c5d3401d813a) (w 0x1b54019801c803f 0x860e080c5003b 0x84078827f0039 0x8642f801d813a))))))) (q (q (q (q (q (q (w 0x1a3c334882f0109 0x2a7a011c6871706 0xc43dd4033803a 0x1b6018860e807f) (w 0x1acc33681a10d69 0x2eca042c6930d02 0x166c5a88a6904aa 0x2ce4480409d8b1a)) (q (w 0x31600e831c8187 0x2402065c2d30411 0x20c48040cd80ae 0x1d41ed84308107) (w 0x4641d580b880eb 0x36c1e088af00f6 0x84374407b803a 0x3860cd81cc8173))) (q (q (w 0x382072c0e30351 0x5c3d880e184aa 0xce4391401786be 0x2ec42e840f1833a) (w 0x3ee06686b281e7 0x3d42e680cb0a29 0x14c118823704aa 0xb94332871714e2)) (q (w 0x33434086a9128a 0x20c36740cb81f6 0x20e06586c71692 0x32e37680b70ced) (w 0x19cc13a80e104f1 0x8c02a80cb0ea6 0x1ab401080b90106 0x17a414788988047)))) (q (q (q (w 0x1af412c8257078a 0x116413a83db07ae 0x8ac34288410532 0x1b1c3388b49003a) (w 0x20c01186a70d9e 0x25ba011c0b90042 0x97c35a866501ca 0x1a0426480c3128a)) (q (w 0x20e01180b9019a 0x5c33b803f00b9 0x5e02a868b0dda 0x2dc4061c0310c25) (w 0x5c4818b57010a 0x5e05c80230106 0x5c011c01d1379 0x104422c40178d36))) (q (q (w 0x15c12f40838646 0x2e6154821e810b 0x32e13b82650a65 0x38612b8a990c09) (w 0x162a07dc35d0d79 0x744ef410b803a 0x5a08ccb0b022f 0x1ad200bc119173a)) (q (w 0x4b60de8057158e 0x3ea097c3530c39 0x137449a40fb812e 0x1c4c3324131803a) (w 0x7453686d4828b 0x54612b8246828f 0x58e00e8b09136d 0x59600e801714d9))))) (q (q (q (q (w 0x26a0b6c6d50cee 0x8ac3d8818900e6 0x5b40b184d90dda 0x745e6409b8daa) (w 0x60e00e833082db 0xd9c41783d7113d 0xcc20c2c32b1082 0x19dc00e80170136)) (q (w 0x8ac03989068327 0x26c37686e90326 0x12c2cd40738daa 0x26e07a819f0116) (w 0x314326829b02dd 0x1f5448a84010e86 0x182402786490696 0x18e40b7c7390062))) (q (q (w 0x1d020c9c01d09b6 0x189c317860701c6 0x67e0188608832b 0x27440268195095e) (w 0x8e40c9866500ae 0x1ea20cac25700e6 0x7421989b30512 0x1eec329867713b6)) (q (w 0x24e426d82790312 0x5be00e84db02de 0x18740d0c01d10cd 0x19940c786530866) (w 0x95c0ca827902de 0x1a2c00b86ed00e6 0xa40ec879482df 0x194c0a8846902ae)))) (q (q (q (w 0x9d411b823104ee 0x2fc11c8192832b 0x63c187419380e6 0x10cc0d081930cca) (w 0x9d413b8239032a 0x1bb4039868b02de 0x1b20b7c6ef003a 0x9d413b88d3033a)) (q (w 0x90c5b8819e80db 0x34e0698150831f 0x67a0c9c4c104c1 0x22c20cac655033a) (w 0x5d40ab802903b2 0x119a0cec15108d2 0x194c0cfc43301be 0x7412b82390c72))) (q (q (w 0x187c0cc809a8343 0x26e31d80e50fb6 0x161a072c0e50c35 0x28bc29484630326) (w 0x26c5b880e5092e 0x94c12b86530866 0x740d0827904aa 0x26c0cf818e8137)) (q (w 0x26e00e82570342 0x67c13b819d0329 0x26c13a82390c72 0x5bc37680730d16) (w 0x1ce377801d002e 0x86204dc01d0e71 0x4ac118857705de 0x1394454827511ce)))))) (q (q (q (q (q (w 0x1bb434582590a56 0x1e743cf40e580e6 0xf0414783690eea 0x3d42f286bd0142) (w 0xc1411b84c3098a 0x125c2ae86010942 0x14ac344868d0e0e 0x2d1433b412b803a)) (q (w 0x1bb412c82750456 0x5c07286ed0256 0x160a039c69b00e6 0x1a0a072c5850bf2) (w 0x5b4182812706ba 0x5c347807308a2 0x10740a98bd08257 0x1cc0958687068a))) (q (q (w 0x1d141b386808257 0xe411089370802 0x1a3c22883af0d06 0x200201cc01d0d22) (w 0x107403685850bf2 0x1a3401c816f8d0e 0x1a3c34886890256 0x199201cc073002e)) (q (w 0x7405c412b8066 0x126c18686868173 0xedc53588911792 0x178c2fd837b076a) (w 0xfac000858d0736 0xc6c166820907d2 0x14c30784d9069e 0x26dc00e804d169a)))) (q (q (q (w 0x1a3a000c01d0d12 0x1b20c7c689030a 0xec40c7868701ca 0x1a3434886890d02) (w 0x64e34786850002 0x1b442b874301c9 0x1a240c9816d0d0e 0x1a14000868d0d22)) (q (w 0xc4343406d8d1e 0x13c307818f02db 0x63e34686910d02 0x288c0188ae10c1d) (w 0x29ac0c780bd0d0e 0x1a44344806d0d7a 0x1a3c34280010d1a 0x65c10283a080db))) (q (q (w 0xfe406a8a7d0336 0x1b433483050f62 0x1a3c03980010d1a 0x634280170d12) (w 0x1eac008829b1541 0x7426c847303ea 0x66c0cb81cc8023 0x842036cbb500aa)) (q (w 0x3565b8804b1566 0x1b4c31b80310c35 0xc4b68a48831f 0x2aec164831b05be) (w 0x11cc1c3861d069e 0x58c26c8011009a 0xe00e8a9f0cca 0x26cc146895b010d))))) (q (q (q (q (w 0x1ec40c48343078a 0x6340e64087803a 0x57426d866500a6 0x19dc3d88acd010e) (w 0x21e1d8847303ea 0x1d44172882f06e5 0xc414a80550ce6 0x25c1b08b7b0cda)) (q (w 0x21c35e82ed0cde 0x21e00b80730006 0x35a025c04b0139 0x29fc47e88730566) (w 0xc6c33982c905be 0x12c306834f1792 0xbb433780970126 0x21c26c80110d7a))) (q (q (w 0x1cc00b84e50006 0x3945a24003803a 0xd4c23140878916 0xec437480870daa) (w 0xc05c847303ea 0x5c0398b090cca 0x21e00086ed003a 0xa5411b81070ee9)) (q (w 0x16dc374818f145e 0x5c02780550b22 0x276049808f041a 0x30e244804b0185) (w 0x7cc1628529013a 0x2c2433280b90daa 0x21c35e809308e6 0x1bb40018073002e)))) (q (q (q (w 0x1d433c40878002 0x1d4364409d8d9a 0x1d604e81850cea 0x9e41eb83db01e5) (w 0x240c1d782e504ea 0x1d435786ab0d4e 0x1b5c01f861e80eb 0xfe027806d0cf2)) (q (w 0xfc35780e50d55 0x2ccc1d88677159a 0x1cc00b808700ea 0xfe00086ed0006) (w 0xa34254886915ed 0x1b5c51188570cca 0x39436f4075803a 0x215c3a1866514e2))) (q (q (w 0x7d403a86d51446 0xc430f407588e6 0x21e36b88bd0096 0x1c5c12982551139) (w 0x288c332809d94e2 0x1af404980870daa 0x1cc00b816500ea 0xfc00086ed0006)) (q (w 0xbcc06d870c80eb 0x194431b82f505ee 0x384046870f0132 0x21e00e86750c36) (w 0xebc1eb83db0b91 0xa3c1718087107a 0x138447d80a1051a 0x178433b408781e2)))))))) (q (q (q (q (q (q (w 0x7d437480870cca 0x1bb4001807308e6 0x5c03a803f0002 0xf3c0218678810f) (w 0x1cc04386bd012e 0x1d400086ed0006 0x3540c74043802e 0x922043c675011a)) (q (w 0x35410a80590052 0xa3c3ba86770122 0x1ba418381730142 0x19cc018820080b3) (w 0x19942f087170cba 0x166374808700b2 0x1d5402580e70c19 0x19bc04b809315c6))) (q (q (w 0x1d402180590d7a 0x5c001803f060e 0x637786ed0002 0x2a7c33289631699) (w 0x2e40b64003803a 0x1994307835d14d6 0x1a3c3408b4d009e 0x1e43f98008807f)) (q (w 0x5ba021c00f00fe 0xfc02186bd017a 0x1a2401c80030d1a 0x400b868f0d22) (w 0xa0c20b400380e6 0x8dc19e89230196 0x29fc09382e90462 0x177c2f5813311fa)))) (q (q (q (w 0xc428a859d0d52 0xd7435e84890126 0x1acc026805312de 0x199427283e300ae) (w 0x2a8201cc01d153e 0x29c004811b0f8e 0x2201fc01d09b2 0xfc0a98aa1053e)) (q (w 0x13430e834f063a 0x3c26c8473071a 0x7454f86650072 0x13c09784628073) (w 0xebc255403f803a 0x10e09980b9029a 0x41c192819b09e5 0x16443ba83cb0b6e))) (q (q (w 0x15414a80d10b3a 0x1b5c53a86d30dfa 0xfa025c20d0d52 0x12c06181f3083a) (w 0x24c23986ed0086 0xfe01c835d0d7a 0x11c332809d0dd1 0x11cc1c686ed022a)) (q (w 0xd7435e8093007e 0x5c00186ef0072 0x4032800100e6 0x17b41a3400180e6) (w 0x2001c01d09b2 0x13540014017814a 0x582001c01d0696 0x5c02e4039880e))))) (q (q (q (q (w 0x302000c0010ade 0x14c28a858d1246 0x434d40178942 0x125408884f28003) (w 0x842f9856b0dd2 0x17c357403f8002 0x100403d40439692 0x26ea023c6490c5e)) (q (w 0x1b4339404b8042 0x1aa436b80a300b3 0x84000804b0d0e 0x15c22981408097) (w 0xcac021405f8cae 0x19944a280ad13c2 0x1af423b8b4900be 0x1aa40668ae28087))) (q (q (w 0x8402586bd0086 0x1aa402c86d68087 0x5ec353404b8d0e 0x29d435e809300ae) (w 0x17e00e80a31012 0x262c046807b0c55 0x1a1433484590802 0x1cc036867680e7)) (q (w 0xfc02186e900be 0x1162039c0210002 0x19b4070808d008e 0x10c02f80730d02) (w 0x1aa201fc001007e 0x1ba401f868700b2 0xfe000802100be 0x19c4049880b1721)))) (q (q (q (w 0x116c1e683c9012e 0x16605686a6808f 0x1af402c80470095 0x4021805f007e) (w 0x9e201fc02108ee 0x43c34040438336 0x12e15b82d4808f 0x1ab419580bb0de9)) (q (w 0x10a02ccb49008e 0x21443774043844e 0xfc3658b4100b2 0xfe36a80010042) (w 0x3f4493813f167d 0x15c332890f14a2 0x166000868b0d5a 0x101c428832706dd))) (q (q (w 0x26da02fc6910d02 0x7435a807380ae 0x964203836480eb 0x16602c805f00ea) (w 0x3f202fcb410ddd 0xfd408e84db07da 0x6ec5b986ad1622 0x17c5ad84070d7a)) (q (w 0x166365800100b2 0xe54035814900ed 0x83400e83b500aa 0xfc58587130d5a) (w 0x534149890880bf 0x24c2ce85d1174e 0x2e4417284030056 0xfc02f86bd0cae)))))) (q (q (q (q (q (w 0x2102015c6cb00b2 0x2d6c37a832b003e 0x1bba00fc657080a 0x1ab41d8838516de) (w 0x2d0400f86b4807f 0x401f86bd16b6 0x1b54365802b00b2 0x166c12a8aac803f)) (q (w 0x1545d687c10122 0x1a2c356867700ae 0xe4377402b803e 0x2b5201fc3b1070a) (w 0xfc35e8b5b1682 0x96454c88be807f 0x19c45a086d100b3 0xac01fc03f0d0a))) (q (q (w 0x1b72015c01f0002 0x169c45f80fd00a2 0x1b5c06d821114a2 0x193c03686191566) (w 0x2d94070804f00aa 0xac34386a90ce6 0x1ca00fc001003e 0x2d4373402b803a)) (q (w 0x1ce5d3815480bf 0x1d6000802b0101 0x15ac14082870975 0xd9c200805f0b7e) (w 0xda03bc01d0dc2 0x74403980bf0646 0xda03cc2950126 0xa5403c832b02d2)))) (q (q (q (w 0xdc0418072806f 0xde04980550b3a 0x15c3328a5900ed 0x1a2c03a86bd006e) (w 0x7c1f180010056 0xd74015c6ad0232 0x226c5d34037803e 0x210203ac8990126)) (q (w 0x1a3402382950392 0x4e45a240478d12 0xa5403a40778002 0x21041b38b4100be) (w 0x1af402380770656 0xac0198119006e 0x1b543568b110002 0xce04f86ee8057))) (q (q (w 0x1a2c356806d0dd1 0xde01581630cee 0xf82023c02b0ced 0xd5202fc39f026e) (w 0xe4373406d803a 0x743f040758d92 0x1ee19f804480f3 0xf5203fc0c90cee)) (q (w 0x119a040c3570a32 0x743964087803a 0x27600e831a8133 0x2b2a04fc01d104d) (w 0x7423540a3803a 0x29e00e85fc814b 0xe52056c01d178d 0x745a540b5803a))))) (w 0x2ee00e82a28173 0x2e1205ec01d1465 0x741c740bf803a 0x183)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644571322),(1,9298276038363789926607),(5,136903090692231),(6,963884132261617799),(7,14698537099),(8,76473708761179823701352562),(9,1134969232866893871),(11,563016478237253650),(13,1135039051855257647),(14,223),(15,8265123243003229978689),(16,1974503),(17,1892559),(18,62871522038249713900290182),(19,9150666037732418527279),(21,8265069192110717460545),(22,1139534413333717165),(23,123709487841394),(24,139103321661585),(25,1134970332378521655),(27,1008919579115077697),(28,118205889388635),(29,1135020368277807151),(31,75263675889196397390209089),(32,72845898136035275971076235),(33,62126769496105),(34,1835201),(35,8265069192110716493878),(36,623997044324505286014445518864),(37,99739700933004527235858505),(40,139104395567159),(44,68723839295543),(45,4612194978517769265211),(46,1135043458425634998),(47,170161123848030020773072641395138564120616),(48,16040714286),(49,1761490),(50,14698332274),(51,981901281160552563),(52,136355549855849),(54,123708950945945),(57,123314676815753222789128268),(58,9298194960925105897569),(59,594269254159337050983407034427),(60,118211728761036),(61,1581111),(63,193),(64,76473745587089785239273586),(65,68725986943053),(66,7600923335262791491631),(67,15101296800),(76,14430118089),(77,132506251927705),(78,130855844045002),(79,1071971074416271499),(80,1761478),(81,123709823328401),(82,15101198496),(83,123705595469969),(86,113813011087535),(87,9298194926832661831741),(90,69521278376644494291419251),(91,8855364963430786883639),(92,123708548259985),(93,14430052487),(94,990912328102273181),(95,1080992019110355112),(96,69521278363136448215449715),(98,130855844044998),(99,1753143),(100,1581239),(103,54407565547911714012545164),(105,19647221518750894159888413),(108,819754100241612915),(110,105562780590144),(112,35738087776285),(117,1085491220020125810),(118,8043645170493912965184),(122,222104838832168),(123,4868253728561800012932035646685318),(125,14697775159),(128,562985691509088281),(129,31131758528153741401669642),(132,16948975453928433289928853281218879530),(133,238),(136,105562780868657),(137,113262583742528),(139,1892527),(143,1080959577744744508),(145,138548666662967),(148,616566683599807453082953302169),(149,1974318),(150,9298239990314243153967),(152,1040451924674601105),(157,8523413693780991590574),(162,12282028078),(163,136354878718135),(168,35738087669789),(169,120410819158130),(175,123709487816849),(179,134704335839346),(181,14429610098),(184,2535598340524442603861469882122289),(189,4243188036150669983762),(191,100616656707630),(192,74962256289195862197272624),(193,1117024664419754081),(194,4575337527964200607823),(195,136905641074802),(199,9335088385292863995920),(214,4169428084752332283983),(218,20605468108575673272849000973847642152),(219,111605799575622),(220,1135026966690144353),(223,16174817425),(233,1342132616232787978),(237,34456636623030742931537938),(243,139104932954226),(245,35737282355225),(246,102816619479154),(247,139103322218524),(249,139103322153074),(261,1121520566459342962),(281,138548129792047),(301,15101190190),(325,105563317526592),(336,1135039062124118113),(339,1085485721588998279),(341,1135012671697158205),(349,297139765567851497672801648684),(351,136352328237104),(355,123709756219537),(360,136352328237233),(363,1013431426623348850),(368,62126769537041),(376,563012080190840849),(381,1121465032866537531),(385,1121520564580032626),(392,123709823565984),(393,69520097640894297032425587),(407,1499200),(413,100065222516783),(424,842269347921576050),(425,123709286916241),(428,9297807598024261525520),(430,14698602610),(431,113261912653878),(435,62128917282895),(437,102816619511922),(443,9335169525958097338483),(444,139104932921458),(450,139104932823154),(451,1139534962821079154),(452,990912328974688403),(453,76171514195260711783161971),(456,1139543209829310579),(457,16711852146),(462,307045401760573279756070780968),(467,8486515702034012422344),(468,16711852243),(472,121510666362994),(473,9003002017000365203609),(478,842269348861263986),(488,842273197957398643),(489,76473745587107379573063794),(492,1103481976277581939),(494,1135041810433212531),(517,102816485163122),(525,950359589014364275),(533,563016481593163832),(534,12885393456),(547,123709823811791),(560,35737819283495),(562,2250764014361141116938),(576,1013430876867559569),(583,9335043393282626437235),(596,8855301948774091194415),(598,16711999657),(600,139103322112160),(601,139104932995297),(641,14430101639),(650,27179474962),(673,139104932987061),(694,16712007797),(712,26373931018),(713,113811198918822),(714,26642366474),(715,213308745809960),(718,27447672842),(724,123708950945937),(732,3186987),(735,16980582613),(737,119857237680263),(744,224306009833544),(752,544997681681326127),(805,75264524642109965081100456),(904,463901001410535466),(907,62126769504303),(915,8043712770668483002454),(916,544971292731129894),(936,9150593984536427307062),(940,14899863727),(943,842273747645841542),(949,15101075609),(954,544997684231585830),(960,12550856851),(966,9298244511517264707756),(967,102816284000428),(968,623996742093050392252958212264),(970,234211372563578890),(973,136352327213111),(981,132505379938511),(984,66524816007216),(989,1245239),(993,130853696258094),(1023,12953395246),(1034,139104932995150),(1051,68725987041368),(1056,62128917250127),(1064,68725987041360),(1066,123709823836368),(1067,123709488226505),(1087,68725584314397),(1101,1842016233361817618),(1105,120409074057373),(1108,68723839295536),(1119,68723839295544),(1121,139104932823221),(1123,1121530454546628646),(1128,15101255878),(1142,12953264273),(1143,1842034374364004401),(1145,309521281802277595749064212552),(1151,15503909071),(1159,16980582581),(1163,97318457401482),(1168,68725651284021),(1169,1819489987075645487),(1170,120409073991837),(1184,18438037426705384029339666),(1193,164380478373928),(1194,517946396499173414),(1205,1859699),(1207,13825605679),(1209,8855365002462174257199),(1210,113262583087151),(1211,63228093358167),(1218,102815948431406),(1223,136905372631244),(1228,53199082463666751790989448),(1230,139104597442732),(1234,132503232192558),(1264,8855364996965891448886),(1267,138553095626845),(1278,16175194158),(1289,9298122849998177460310),(1298,842273747646120104),(1300,1687696),(1308,102816619552906),(1320,16712081577),(1321,15973703895),(1324,12282355881),(1329,1179695),(1333,117660227665978),(1336,62126769537071),(1337,102816619528327),(1339,2039925),(1340,126447528566823),(1354,1013431972687749265),(1361,68725986951197),(1362,1013431976177434769),(1370,1594336947232104486),(1379,563012080190840879),(1382,66524816048183),(1384,105565330792512),(1386,138550679928919),(1389,1491031),(1396,132504104607790),(1397,136905372369068),(1398,102816619585650),(1399,12550856818),(1400,2398310943704054120458),(1404,130853696225326),(1410,92919001415825),(1411,842267148361449518),(1412,1687599),(1430,1491096),(1433,1753270),(1436,68723839295535),(1440,16980582514),(1442,12281413691),(1446,113262180384815),(1466,136343804370992),(1473,53332421501005),(1477,563012080190742557),(1492,138548934844507),(1495,508942495175229478),(1498,355820108650045488),(1508,123708950913169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2a92061c01d0eb1 0x7454a40cb803a 0x3360868664803b 0x1992068c173029d) (w 0x5f433240d58296 0x36e0b9812081af 0x192a072c1170cc9 0x5cc18940f182e6)) (q (w 0x2b6056866481e7 0x4a2083c3bd0cc9 0x28e4332410d82e6 0x4560b9878e821f) (w 0x245a061c0c30cc9 0x164c332411782e6 0x46e0b9813a8233 0x199208ec173023d))) (q (q (w 0x5cc07b411f86a2 0x48652c866481ef 0x25608280951281 0x1a24388802908c9) (w 0x95404a839c824f 0x1c5c0ff812703aa 0x49e0c88a710086 0x11fc28b84950ad9)) (q (w 0x284031828f06d2 0x49c08286bd0253 0x154456386e7024f 0x38c00e412f83aa) (w 0x1af41d88086803b 0xaac08e4133812e 0x4cc07380df0226 0x44e03f80fb0f76)))) (q (q (q (w 0x25208ec0390d29 0x9dc13c81ff044e 0x4ce1c9898e812b 0x29c402182230369) (w 0x12c2e841378e2e 0x1fc34d404b8bb2 0x4ee03f80008273 0x30c03f80370271)) (q (w 0xce0198138806f 0x1bb435681850dbd 0x111a0a0c6d50dd2 0xdc03f80010b7e) (w 0x44405387ba8003 0x1ab40708bb50ca6 0x407081ee814f 0xcc01b868b0272))) (q (q (w 0x29c37440018d16 0xdc34580010d36 0x49c36f400180fe 0x1a2c34d81d50dd2) (w 0x1bb42a8807f0002 0x434d86e90bc2 0x17201bc56f00fe 0x83403f86e9025e)) (q (w 0x1a2c01b81390002 0x1ba40c882be806f 0x1ba2053c20d00bb 0x29c2a881d5026e) (w 0x1fc09c856f08ee 0xcc3458001006e 0x150c04040018d16 0x2502019c001041a))))) (q (q (q (q (w 0x39423940378122 0x4ea019c13b0066 0x29e00080819682 0x47603f835d0239) (w 0x61c21181530765 0x29c37741278262 0x1b7c1078ab4825f 0x23bc12284e70be2)) (q (w 0x88c12c88a902e2 0x409786e9117e 0x4e409d85510d16 0x49c02586ac8263) (w 0x194c31c861d08b6 0x101c20884e913ce 0x5c44778415081a 0x22a42a8805b05c2))) (q (q (w 0x9d411186e904b2 0x4ec05380010202 0x1a2c09782590262 0x1a2a02dc6d50272) (w 0x2b5435e40138026 0xc4420082d705f6 0x38432980df014a 0x16c3458001041a)) (q (w 0x296019813b0272 0x40609181010c71 0x1a2c09c8033014a 0x194c03681008067) (w 0x29c34d811301c2 0xcc345800100fe 0xe4c065400180b6 0x16e25680f08067)))) (q (q (q (w 0x9e2052c12b0001 0x29434d895502ee 0x912053c07f0d16 0x4a435e809504e2) (w 0x29c36f81d5020a 0x4ec345807f0d36 0x13d41bc4095814a 0x404a810b03ce)) (q (w 0x25ac1bc40a78276 0x29405384a500b6 0x16e09d8001041a 0x1a5c351811d018d) (w 0x29602d809500fe 0x83436e80fb007d 0x29409d809500b6 0x130453b8576807f))) (q (q (w 0x27f409983410a0e 0x29c07d801e814f 0x62404a800100fe 0xfc34582591152) (w 0x196a00fc0a50276 0x38402c81230136 0x1a2c09c805b0002 0x16c377401f803e)) (q (w 0xfc59c801e807f 0x200fc1390d16 0x19dc000c01f0042 0x1bbc08888a8803f) (w 0x66c0fc80d2807f 0x9dc122827502ae 0x42202cc25702a2 0x644538871704a6)))))) (q (q (q (q (q (w 0x1ac092879480b7 0x954029800901e6 0x2c3748a7104a6 0x7c48780c3001e) (w 0x3e09c868b0276 0x4e400780130185 0xad414b400f8dd2 0x11fc27986cb02f6)) (q (w 0x40c07a84990daa 0x14c28a85910baa 0x1af408686388027 0x30c09d80930116) (w 0x95400986de80d7 0x644538871703fe 0x1ac37480c3060e 0x3c09c868b003e))) (q (q (w 0x1a2c040801a801f 0x8c00780c30272 0x298c2d48652801f 0x29c412b800f0186) (w 0x1ba406181390d16 0x4e26c810a801f 0xac34d400f801e 0x6e00f800f00fe)) (q (w 0x194a015c0bf0ad5 0x484015405980b2 0xa2a015c13b003e 0x1fc34980dd058e) (w 0xb1c535406b801e 0x3c340804f0c1e 0x28a400e80588103 0xac35e806b0102)))) (q (q (q (w 0x87a02cc01b001e 0xc410e806b8716 0x1a040278a6b0c1e 0x28c3164081801e) (w 0x1fc076808f0802 0x95c01886268117 0x740478b450556 0x22c047c01b00fe)) (q (w 0xac35e801b003e 0x3c514408b80b2 0x6c00f80810116 0xae374813b0056) (w 0x19e434e80770d19 0xac000807f00b2 0xe4c1d8848080b3 0x1a2c178861c80ef))) (q (q (w 0x1dc1c286ef0272 0x164015801b0762 0x7e047801e8103 0x1a2a045c1f307a5) (w 0x20435e8139003e 0xfc345401f8276 0x20409c808b003e 0x4ec239805900fe)) (q (w 0x7e374802b0036 0x2d32015c00f12de 0x74015403f801e 0x1fc4ba402b8036) (w 0x2145384059801e 0xac2548059007e 0x7e00f800f00fe 0xaac25885bf06a5))))) (q (q (q (q (w 0xae00e807f14e2 0x189a040c0e5003d 0x25bc00e802b01ce 0x4b200ec00f03d6) (w 0x130400e839d03ce 0x95c12a82410576 0x1c5c454805b04a6 0x4e40c8803f14e2)) (q (w 0x7c23b801b0002 0x3c040813b0aa2 0x76095801b8dd2 0x3c000807f008d) (w 0x6007807f12ea 0x164259800f0075 0x6c09d801d0002 0x2672007c23f0003))) (q (q (w 0x30c0a0401b87b2 0x1e6c215401d8ade 0x19dc37686ef00d2 0xae00e8045003f) (w 0x201dc7ff01f9 0x774000403f84a2 0x1660f18000808f 0x202dc0b30001)) (q (w 0x2ac00040698162 0x206054800080ff 0x2042c24d0001 0x3c0a1408b849e) (w 0x2565768000811f 0x2051c9850001 0x7a400040a581aa 0x2a60f68000814f)))) (q (q (q (w 0x2055c3030001 0x289400040b1924a 0x2fe1b580008167 0x2065c7810001) (w 0x41c00040d395de 0x2f605e800081ab 0x206ec10f0001 0x45400040e187a2)) (q (w 0x3c61c4800081db 0x2079c8a30001 0x102c000402d805a 0x36006800081eb) (w 0x74a07dcb070001 0x47c0004101801e 0x41e3af80008207 0x76a000ca730001))) (q (q (w 0x2c14077400f801e 0x35c00a80891332 0x123c08580fd01e6 0x18c1bf80a31186) (w 0x5605280f10012 0x17c05e8291036d 0x1bbc55180830ca6 0x1004027861d002a)) (q (w 0x21041b3832b0d7a 0x1ab436f8043035a 0x1a6c33b86d50dd2 0x114015855107c6) (w 0x294c06340158186 0x12a015c67700c2 0xe7c20980910b3a 0x21041b3832b00aa))))))) (q (q (q (q (q (q (w 0x1ba4329802b0d5a 0x2c41f186770daa 0x12e04886768057 0x5603280150055) (w 0x22a006c5030019 0x407d810700d2 0x600a80a3014a 0x401f805b01b9)) (q (w 0xdda000c12b002a 0x214433e401580b2 0x1b2a015c9e10ce2 0x7401586ed016e) (w 0x7636a80c30002 0x243c031841b0115 0xae00e8b411666 0x15603185bf00cd))) (q (q (w 0xac5a08adb0d7a 0xa8200ec01d0002 0x1b54000801d0186 0xae0a3801d8256) (w 0x3f40518055007d 0x226a02ac90f0242 0x2e0c14a80730126 0x1b2c35686bd0656)) (q (w 0x6e402a86e90dbe 0xac06180010dd2 0x34c36a812b003a 0x7612d8001803a) (w 0x3ec09580150115 0x6c04540158146 0x28c00a80050256 0x22c03e8062802b)))) (q (q (q (w 0x2be200dcb3301f6 0x27f43c68791026a 0x7c3b58b2c8057 0xae574802a803f) (w 0x1e4407c80d90115 0x27f401582bf0312 0x5400d8005003e 0x1601f80010146)) (q (w 0x28c00280f50075 0x6425b813c802b 0x19dc06687bb0176 0x2ccc002810301aa) (w 0xfc095801505a2 0x1eec163861c800b 0x433b86ad009e 0xabc05040158186))) (q (q (w 0x18740af80b90b86 0x2b6c35e86ad009e 0x30c00a86770f76 0xd7a002c0050002) (w 0x6659980770f76 0xea404c80c100c5 0xb04050401b80c6 0x2ccc00d83a70ad6)) (q (w 0x540008005003a 0x159c0b3808a8037 0x1400d8b3300c6 0x37c2e182ae803b) (w 0x21c42a80a10132 0x7459980190762 0x1400d825b002a 0x2ea44bb40058002))))) (q (q (q (q (w 0x29406e8004802b 0xdda00dc03f0033 0x64042801d808e 0x7e0008005005a) (w 0xe1c054817f01f9 0x11cc000802d003e 0x6243e1401f800a 0xae030869b04ee)) (q (w 0xa3c0c08775015d 0x1fc04f80ad0642 0x1f0c0c48009006a 0x3403086e90192) (w 0xd607f86ed000a 0xaa01dc21d0009 0x6c0648119006a 0xec053801f0032))) (q (q (w 0x5435e402b800a 0x16c03f80b50d96 0x6c0538145020e 0x1400f803b0056) (w 0x5600c8005017e 0xec02389a50f85 0x1400c801513fa 0x1a402d8008802b)) (q (w 0x2cc016806a8033 0x484000803b012a 0x3940958005002a 0x1c08b827a8003) (w 0x384000808b01b2 0x1c4436f40058d36 0xfc0008191027e 0x402002c677000a)))) (q (q (q (w 0x1ba200ac15b12a6 0x16e40474005800a 0x73c11182168037 0x36400380d0803f) (w 0xae01f808b0722 0x145201aca790001 0x1bb4491872903ae 0x2dd201dc01f0e22)) (q (w 0x1b7c01dc03b02ea 0x1a6c33b8001006a 0xae00080050056 0xac33b805115d5) (w 0xc022402b800a 0xe00080570d5a 0x1bbc02580170d35 0x400180358dda))) (q (q (w 0x231a001c02b000a 0x18c05083dd051e 0x408280970d7a 0x18c1ee8566800b) (w 0xc01580970d7a 0x6c2cb40038cee 0x89c5d7815900a6 0x1a6c00dca710e2e)) (q (w 0x7dc374802b820a 0x433b807b0dbe 0x564216403f8006 0x16ec30e808f037e) (w 0xa4048804d0b2a 0x436f80298e22 0x2bc434d403f807e 0x11e0fb809100a6)))))) (q (q (q (q (q (w 0xc01f818904f6 0x188a001c6770002 0x250201fc04d002e 0x10e02182230426) (w 0x1a6438b8a710322 0x1d4369404f8dc2 0xa9c5e4801900ab 0x1aac027861b0c6e)) (q (w 0x234000804d00ae 0x14023802880b3 0x1af403d8059006a 0xc000804b012e) (w 0x1a6c00f802a800b 0x16408280050dd2 0x25c02586bd00f6 0x1942002c0010006))) (q (q (w 0x241f484090102 0x27c00c82cd0e4e 0xd3c153809d018a 0x63c476804f09b2) (w 0x4355861b0c6e 0x187447686388033 0x205401d4029811a 0x6a015c1050d36)) (q (w 0xac374869b003e 0x23400c81050052 0x13402b86bd0096 0xc0028001012e) (w 0x10c53840038cee 0x1a4c35789730e2e 0x25c04886bd11fe 0x2c24000400580ae)))) (q (q (q (w 0x25ac08d80c68033 0x19dc00080030032 0x145a00dc32f0007 0x5c00fc06f00e2) (w 0x49400f8940802f 0x3fc2b380db0a52 0x29c40c881ff043e 0x137400d86e90e2e)) (q (w 0x2c000810b09b2 0x62005c0030032 0x284c00b40238046 0x3b200bc6c30d8a) (w 0x9200ec02d003a 0xd34071803d1792 0x188c1ac801e804b 0x2e2c3298025007e))) (q (q (w 0x32c004801d0dde 0xcbc36a8857009a 0x7e37480010306 0x33a012c1070439) (w 0x38c01e8bc901ee 0x1e03f80070002 0x92014c093007d 0x2e2c3298029000e)) (q (w 0x1b5400e80170dde 0x400f80c90306 0x2c011801b0dd2 0x6400680030032) (w 0xe00c80130006 0x2e596800781a6 0x160c076816700c5 0x36001800100a2))))) (q (q (q (q (w 0x1a8c56880390d79 0x1ca2009c6970d2a 0x25ba007c105001e 0x5e000800300ee) (w 0x41d880eb004d 0xc0b5401b8006 0x7e001835c803b 0x2c22011c677018e)) (q (w 0x96063800111fe 0xda014c0031681 0x89c11186df020a 0x40c8871714e2) (w 0xae012869b0dd2 0x407e804d0091 0x2416c8040805b 0x52004c40101fa))) (q (q (w 0x11840bc822700a6 0x1304283818904f2 0x115c49082b911e6 0xb8c016800908b2) (w 0x136403c87ab0a06 0xa405585510032 0xc1058a51003a 0x4c36a800108e6)) (q (w 0x8c012802b0052 0x2004c677018e 0x160108677000a 0x9c00183b10019) (w 0x4402e400d8002 0x31c0008003001a 0x8c00480050d36 0x3c000400d8cee)))) (q (q (q (w 0x63404880550006 0x1bb43d88acd0316 0x3434d80970d7a 0x2400280010046) (w 0x20dc01c8750801f 0x3c339867d0ce2 0x1c0048023001a 0x3619d86bc8013)) (q (w 0xc4007ca630001 0xca008c0090016 0x24005800301ce 0x400f800c8027) (w 0x134304400d8026 0x159c294857904d2 0x1b422382330802 0x2400b800b0002))) (q (q (w 0x3434d80130022 0x1423980030416 0x26c323400d9666 0xda43ba887f0d3a) (w 0x1af44688063051e 0x1a845688695020a 0x433586990d46 0x2f2400740018016)) (q (w 0x8c000800b0036 0x240088005001a 0x114000c0071666 0x3a40178b32800b) (w 0x4002800b0192 0x6 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h11 h16 h31 h53 h55 h59 h61 h64 h79 h92 h94 h95 h108 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u71 := (R u7 Z300 7)
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u13 := (R u15 (R u11 (R u7 Z735 7) 11) 15)
  have u47 := (R u15 (R u11 (R u7 Z742 7) 11) 15)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u18 Z1302 18),Z2329,Z3854⟩,⟨Z486,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2624,Z4053⟩,⟨Z922,(R u98 Z1949 98),Z2904,Z922⟩,⟨(R Z1177 u95 95),Z2093,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z1177 u95 95)⟩⟩,⟨⟨Z186,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2361,Z3915⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z1780,Z2665,Z4077⟩,⟨(R Z966 u81 81),Z2011,(R (R Z2959 u123 123) u125 125),(R Z966 u81 81)⟩,⟨Z1210,(R u34 Z2131 34),Z3375,Z1210⟩⟩,⟨⟨Z283,Z1452,Z2381,Z3939⟩,⟨(R (R (R Z694 u13 13) u16 16) u142 142),(R u98 Z1828 98),Z2753,Z4121⟩,⟨(R (R Z1046 u17 17) u53 53),Z2040,Z3003,(R (R Z1046 u17 17) u53 53)⟩,⟨Z1230,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3559,Z1230⟩⟩,⟨⟨(R Z400 u71 71),Z1512,Z2470,Z4022⟩,⟨Z817,(R (R Z1904 u97 97) u117 117),(R u127 Z2852 127),Z4154⟩,⟨(R u18 Z1089 18),Z2059,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 Z1089 18)⟩,⟨Z1265,Z2247,Z3697,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1323 82),Z2333,Z3896⟩,⟨(R Z510 u66 66),(R u98 Z1736 98),Z2636,Z4059⟩,⟨(R (R Z941 u3 3) u17 17),(R u7 Z1962 7),(R Z2910 u128 128),(R (R Z941 u3 3) u17 17)⟩,⟨Z1182,Z2103,(R u127 Z3260 127),Z1182⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1400,Z2365,Z3923⟩,⟨Z650,Z1791,Z2680,Z4105⟩,⟨(R u18 Z972 18),Z2017,Z2965,(R u18 Z972 18)⟩,⟨Z1214,(R u98 Z2151 98),Z3488,Z1214⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R (R Z1473 u13 13) u31 31) u61 61) u157 157),(R u127 Z2420 127),Z3949⟩,⟨Z701,(R u98 Z1841 98),(R (R Z2778 u50 50) u53 53),Z4127⟩,⟨Z1057,Z2044,(R Z3013 u114 114),Z1057⟩,⟨Z1234,Z2224,Z3632,Z1234⟩⟩,⟨⟨(R Z404 u71 71),Z1516,(R Z2485 u128 128),Z4034⟩,⟨Z822,(R u34 Z1916 34),Z2875,(R (R Z4158 u53 53) u117 117)⟩,⟨(R u82 Z1109 82),Z2064,(R (R (R Z3121 u92 92) u108 108) u123 123),(R u82 Z1109 82)⟩,⟨Z1273,(R (R (R (R Z2300 u13 13) u47 47) u61 61) u173 173),Z3745,Z1273⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R u11 Z1344 11),Z2343,Z3903⟩,⟨(R u15 (R u11 Z524 11) 15),Z1752,(R Z2645 u123 123),Z4064⟩,⟨Z951,Z1989,Z2922,Z951⟩,⟨Z1191,(R Z2112 u97 97),Z3319,Z1191⟩⟩,⟨⟨(R u65 Z227 65),Z1407,Z2370,Z3929⟩,⟨Z663,(R Z1796 u97 97),Z2691,Z4111⟩,⟨(R u82 Z997 82),Z2025,(R Z2989 u50 50),(R u82 Z997 82)⟩,⟨Z1218,(R u98 Z2163 98),Z3495,Z1218⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2435,Z3955⟩,⟨Z719,Z1867,Z2799,Z4132⟩,⟨(R (R Z1074 u81 81) u117 117),Z2051,Z3071,(R (R Z1074 u81 81) u117 117)⟩,⟨Z1242,Z2230,Z3641,Z1242⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z1617,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4040⟩,⟨(R Z827 u79 79),(R u98 Z1932 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4162⟩,⟨(R Z1126 u94 94),Z2076,Z3194,(R Z1126 u94 94)⟩,⟨(R Z1282 u81 81),Z2307,Z3774,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z1388 u75 75) u92 92) u95 95),Z2356,Z3909⟩,⟨(R u11 (R Z536 u3 3) 11),(R (R Z1769 u3 3) u33 33),Z2654,Z4073⟩,⟨Z962,(R Z2007 u71 71),(R (R (R Z2938 u59 59) u61 61) u185 185),Z962⟩,⟨Z1199,(R u34 Z2119 34),Z3324,Z1199⟩⟩,⟨⟨(R Z244 u71 71),Z1413,Z2376,(R (R Z3935 u53 53) u117 117)⟩,⟨(R Z667 u79 79),(R u34 Z1810 34),(R Z2695 u114 114),Z4115⟩,⟨(R u82 Z1009 82),Z2031,Z2994,(R u82 Z1009 82)⟩,⟨Z1225,(R u11 Z2179 11),Z3517,Z1225⟩⟩,⟨⟨(R u7 (R Z323 u3 3) 7),Z1504,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3959⟩,⟨(R Z723 u94 94),Z1882,(R u127 Z2840 127),Z4138⟩,⟨(R u18 Z1081 18),Z2055,Z3091,(R u18 Z1081 18)⟩,⟨Z1254,Z2236,Z3670,Z1254⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2598,Z4046⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2892,Z4166⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2086 u33 33),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u18 Z1290 18),Z2324,Z3823,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1303 18),Z2330,Z3866⟩,⟨Z497,(R u34 Z1720 34),Z2627,Z4054⟩,⟨Z924,(R u98 Z1950 98),(R Z2906 u128 128),Z924⟩,⟨(R (R Z1179 u71 71) u95 95),Z2094,(R (R (R Z3226 u94 94) u125 125) u128 128),(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R Z190 u66 66),Z1395,Z2362,Z3916⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z1781,(R Z2671 u50 50),Z4078⟩,⟨(R Z967 u81 81),Z2013,(R (R Z2960 u123 123) u125 125),(R Z967 u81 81)⟩,⟨Z1211,(R u34 Z2132 34),Z3385,Z1211⟩⟩,⟨⟨Z287,(R (R (R Z1468 u13 13) u31 31) u157 157),(R u127 Z2411 127),Z3944⟩,⟨(R (R (R Z695 u13 13) u16 16) u142 142),(R u98 Z1829 98),Z2767,Z4122⟩,⟨(R (R Z1048 u17 17) u53 53),Z2041,Z3004,(R (R Z1048 u17 17) u53 53)⟩,⟨Z1231,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3582,Z1231⟩⟩,⟨⟨(R Z401 u71 71),Z1513,(R (R Z2482 u108 108) u128 128),Z4023⟩,⟨Z818,Z1905,(R Z2855 u117 117),Z4155⟩,⟨(R u18 Z1094 18),Z2060,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u18 Z1094 18)⟩,⟨Z1267,Z2276,Z3703,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1334 82),Z2339,Z3900⟩,⟨(R u15 (R u11 Z513 11) 15),(R u98 Z1739 98),Z2639,(R (R Z4060 u53 53) u117 117)⟩,⟨Z948,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z2911 u128 128),Z948⟩,⟨Z1184,Z2106,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1184⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1401,Z2367,Z3924⟩,⟨Z652,Z1792,Z2681,Z4108⟩,⟨(R u18 Z981 18),Z2019,Z2966,(R u18 Z981 18)⟩,⟨Z1215,(R u98 Z2152 98),Z3489,Z1215⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1490,(R u127 Z2422 127),Z3950⟩,⟨Z702,(R Z1850 u108 108),Z2793,(R (R Z4128 u53 53) u117 117)⟩,⟨Z1063,Z2045,(R Z3015 u114 114),Z1063⟩,⟨Z1235,Z2226,Z3633,Z1235⟩⟩,⟨⟨Z406,Z1519,(R (R Z2486 u108 108) u128 128),Z4035⟩,⟨Z823,(R u34 Z1917 34),Z2878,(R (R Z4159 u53 53) u117 117)⟩,⟨(R u82 Z1114 82),Z2065,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),(R u82 Z1114 82)⟩,⟨Z1274,(R (R (R (R Z2302 u13 13) u47 47) u61 61) u173 173),Z3749,Z1274⟩⟩⟩,⟨⟨⟨Z172,(R u11 Z1349 11),Z2344,Z3906⟩,⟨(R u15 (R u11 Z525 11) 15),Z1754,(R Z2646 u123 123),Z4067⟩,⟨Z952,Z1996,(R (R (R Z2933 u59 59) u61 61) u185 185),Z952⟩,⟨Z1192,(R Z2114 u97 97),Z3320,Z1192⟩⟩,⟨⟨(R u65 Z237 65),Z1410,Z2371,Z3930⟩,⟨Z664,Z1799,Z2692,Z4112⟩,⟨(R u82 Z999 82),Z2026,(R Z2990 u50 50),(R u82 Z999 82)⟩,⟨Z1222,(R Z2166 u108 108),Z3496,Z1222⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1501,Z2446,(R (R Z3956 u53 53) u117 117)⟩,⟨(R Z720 u94 94),(R (R Z1875 u33 33) u53 53),(R (R Z2802 u114 114) u117 117),Z4135⟩,⟨(R (R Z1075 u81 81) u117 117),Z2052,Z3085,(R (R Z1075 u81 81) u117 117)⟩,⟨Z1247,Z2231,Z3642,Z1247⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4041⟩,⟨(R Z828 u79 79),(R u98 Z1936 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4163⟩,⟨Z1129,Z2077,Z3196,Z1129⟩,⟨(R Z1285 u81 81),Z2309,Z3800,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨Z176,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2357,Z3912⟩,⟨Z565,Z1777,Z2655,(R (R Z4074 u53 53) u117 117)⟩,⟨Z963,(R Z2008 u71 71),Z2946,Z963⟩,⟨Z1200,(R u34 Z2122 34),Z3325,Z1200⟩⟩,⟨⟨(R Z270 u2 2),Z1414,Z2377,Z3936⟩,⟨(R Z668 u79 79),(R u34 Z1811 34),(R Z2696 u114 114),Z4118⟩,⟨(R u82 Z1012 82),Z2033,Z2995,(R u82 Z1012 82)⟩,⟨Z1226,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3521,Z1226⟩⟩,⟨⟨Z353,Z1506,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3960⟩,⟨Z814,Z1893,(R u127 Z2841 127),Z4139⟩,⟨(R u18 Z1083 18),Z2056,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z1083 18)⟩,⟨(R Z1260 u17 17),Z2240,Z3690,(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4048⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z2897,Z4167⟩,⟨Z1156,(R Z2088 u33 33),(R (R (R Z3201 u61 61) u64 64) u190 190),Z1156⟩,⟨(R u18 Z1293 18),(R Z2325 u125 125),Z3847,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1306 18),Z2331,Z3868⟩,⟨Z498,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2630,Z4055⟩,⟨Z935,Z1955,(R Z2907 u128 128),Z935⟩,⟨(R (R Z1180 u71 71) u95 95),Z2096,(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R Z191 u66 66),Z1398,Z2363,Z3917⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z1789,Z2678,Z4103⟩,⟨Z970,Z2014,(R (R Z2961 u123 123) u125 125),Z970⟩,⟨Z1212,(R u34 Z2134 34),Z3415,Z1212⟩⟩,⟨⟨Z288,(R (R (R (R Z1470 u13 13) u31 31) u61 61) u157 157),(R u127 Z2414 127),Z3945⟩,⟨Z698,(R u98 Z1837 98),Z2768,Z4123⟩,⟨Z1051,Z2042,Z3007,Z1051⟩,⟨Z1232,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3602,Z1232⟩⟩,⟨⟨(R Z402 u71 71),Z1514,(R Z2483 u108 108),(R (R Z4029 u53 53) u117 117)⟩,⟨Z820,(R u34 Z1906 34),Z2859,Z4156⟩,⟨(R u82 Z1103 82),Z2061,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z1103 82)⟩,⟨Z1268,Z2281,Z3704,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,Z2341,Z3901⟩,⟨(R u15 (R u11 Z518 11) 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2641 u123 123),Z4061⟩,⟨Z949,Z1985,Z2912,Z949⟩,⟨Z1187,Z2109,Z3317,Z1187⟩⟩,⟨⟨(R u65 Z225 65),Z1403,Z2368,Z3925⟩,⟨Z653,(R Z1794 u97 97),Z2682,(R (R Z4109 u53 53) u117 117)⟩,⟨(R u18 Z983 18),Z2020,Z2968,(R u18 Z983 18)⟩,⟨Z1216,(R u98 Z2160 98),Z3491,Z1216⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u127 Z2425 127),Z3951⟩,⟨Z710,Z1852,Z2794,Z4129⟩,⟨(R (R Z1071 u81 81) u117 117),Z2046,(R Z3016 u114 114),(R (R Z1071 u81 81) u117 117)⟩,⟨Z1236,Z2228,Z3635,Z1236⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z1525,(R (R Z2487 u108 108) u128 128),Z4038⟩,⟨(R Z825 u79 79),(R u34 Z1918 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z4160 u53 53) u117 117)⟩,⟨(R u82 Z1115 82),Z2067,(R (R (R Z3123 u92 92) u108 108) u128 128),(R u82 Z1115 82)⟩,⟨Z1277,Z2303,Z3756,Z1277⟩⟩⟩,⟨⟨⟨Z173,(R u11 Z1355 11),Z2345,Z3907⟩,⟨(R u11 Z528 11),Z1763,Z2647,Z4069⟩,⟨Z960,Z2005,(R (R (R Z2934 u59 59) u61 61) u185 185),Z960⟩,⟨Z1196,(R Z2115 u97 97),Z3321,Z1196⟩⟩,⟨⟨(R u65 Z238 65),Z1411,Z2374,Z3931⟩,⟨(R Z665 u79 79),(R u34 Z1800 34),Z2693,Z4113⟩,⟨(R u82 Z1000 82),Z2028,(R Z2991 u50 50),(R u82 Z1000 82)⟩,⟨Z1223,Z2170,Z3498,Z1223⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1502,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3957⟩,⟨(R Z721 u94 94),(R (R Z1877 u33 33) u53 53),(R (R Z2804 u114 114) u117 117),(R (R Z4136 u53 53) u117 117)⟩,⟨Z1076,Z2053,Z3086,Z1076⟩,⟨Z1248,Z2233,Z3644,Z1248⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4044⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),Z2886,Z4164⟩,⟨(R u7 Z1132 7),Z2080,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u7 Z1132 7)⟩,⟨(R Z1286 u81 81),Z2311,Z3813,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),Z2358,(R (R Z3913 u53 53) u117 117)⟩,⟨(R (R Z612 u75 75) u92 92),Z1778,Z2656,Z4075⟩,⟨(R Z964 u81 81),(R Z2009 u71 71),Z2947,(R Z964 u81 81)⟩,⟨Z1202,(R u34 Z2125 34),Z3327,Z1202⟩⟩,⟨⟨Z275,Z1418,Z2378,Z3937⟩,⟨(R Z670 u79 79),(R u34 Z1813 34),(R Z2697 u114 114),(R (R Z4119 u53 53) u117 117)⟩,⟨(R Z1021 u92 92),Z2034,Z2997,(R Z1021 u92 92)⟩,⟨Z1227,Z2207,Z3524,Z1227⟩⟩,⟨⟨(R u7 Z356 7),Z1508,Z2463,Z4017⟩,⟨Z815,(R (R Z1901 u97 97) u117 117),(R u127 Z2849 127),Z4140⟩,⟨(R u18 Z1087 18),Z2057,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z1087 18)⟩,⟨Z1262,Z2241,Z3691,Z1262⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4049⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1944 98),Z2898,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1159,(R Z2089 u33 33),Z3220,Z1159⟩,⟨(R u18 Z1297 18),(R Z2326 u125 125),Z3848,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1322 82),Z2332,Z3895⟩,⟨(R Z509 u66 66),(R u98 Z1735 98),Z2633,Z4056⟩,⟨(R (R Z938 u3 3) u17 17),Z1958,(R Z2909 u128 128),(R (R Z938 u3 3) u17 17)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2102,(R (R Z3229 u94 94) u128 128),(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1399,Z2364,Z3918⟩,⟨(R (R Z617 u92 92) u108 108),Z1790,Z2679,Z4104⟩,⟨(R u18 Z971 18),Z2016,(R (R Z2964 u123 123) u125 125),(R u18 Z971 18)⟩,⟨Z1213,(R u98 Z2148 98),Z3424,Z1213⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R (R Z1471 u13 13) u31 31) u61 61) u157 157),(R u127 Z2416 127),Z3946⟩,⟨Z699,(R u98 Z1838 98),(R (R Z2776 u50 50) u53 53),Z4124⟩,⟨Z1052,Z2043,Z3010,Z1052⟩,⟨Z1233,(R (R Z2222 u75 75) u123 123),Z3613,Z1233⟩⟩,⟨⟨(R Z403 u71 71),Z1515,(R (R Z2484 u108 108) u128 128),Z4030⟩,⟨Z821,(R u34 Z1910 34),Z2872,Z4157⟩,⟨(R u82 Z1108 82),Z2062,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),(R u82 Z1108 82)⟩,⟨Z1271,(R (R (R (R Z2299 u13 13) u47 47) u61 61) u173 173),Z3726,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1343,Z2342,Z3902⟩,⟨(R u15 (R u11 Z519 11) 15),Z1746,(R Z2642 u123 123),Z4063⟩,⟨Z950,Z1987,Z2921,Z950⟩,⟨Z1190,(R Z2111 u97 97),Z3318,Z1190⟩⟩,⟨⟨(R u65 Z226 65),Z1404,Z2369,Z3928⟩,⟨Z654,(R Z1795 u97 97),Z2690,Z4110⟩,⟨(R u18 Z985 18),Z2021,Z2969,(R u18 Z985 18)⟩,⟨Z1217,(R u98 Z2161 98),Z3493,Z1217⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2430 u79 79),Z3952⟩,⟨(R Z718 u94 94),Z1854,Z2795,Z4131⟩,⟨(R (R Z1072 u81 81) u117 117),Z2047,(R Z3017 u114 114),(R (R Z1072 u81 81) u117 117)⟩,⟨Z1239,Z2229,Z3639,Z1239⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z1606,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4039⟩,⟨(R Z826 u79 79),(R u34 Z1922 34),(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R Z4161 u53 53) u117 117)⟩,⟨(R u82 Z1121 82),Z2070,Z3177,(R u82 Z1121 82)⟩,⟨Z1280,Z2306,Z3765,Z1280⟩⟩⟩,⟨⟨⟨Z174,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2354,Z3908⟩,⟨(R u15 (R u11 Z531 11) 15),(R (R Z1768 u3 3) u33 33),Z2652,Z4070⟩,⟨Z961,(R Z2006 u71 71),(R (R (R Z2935 u59 59) u61 61) u185 185),Z961⟩,⟨Z1197,Z2117,Z3323,Z1197⟩⟩,⟨⟨(R u65 Z239 65),Z1412,Z2375,Z3934⟩,⟨(R Z666 u79 79),(R u34 Z1801 34),(R Z2694 u114 114),Z4114⟩,⟨(R u82 Z1008 82),Z2029,Z2992,(R u82 Z1008 82)⟩,⟨Z1224,(R u11 Z2174 11),Z3500,Z1224⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z1503,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3958⟩,⟨(R Z722 u94 94),Z1880,(R u127 Z2837 127),Z4137⟩,⟨(R u18 Z1077 18),Z2054,Z3087,(R u18 Z1077 18)⟩,⟨Z1251,Z2235,Z3668,Z1251⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2594,(R (R Z4045 u53 53) u117 117)⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z2889,Z4165⟩,⟨(R u7 Z1135 7),Z2083,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u7 Z1135 7)⟩,⟨Z1288,(R Z2323 u125 125),Z3816,Z1288⟩⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),Z2359,Z3914⟩,⟨(R (R Z613 u75 75) u108 108),Z1779,Z2664,Z4076⟩,⟨(R Z965 u81 81),(R Z2010 u71 71),Z2948,(R Z965 u81 81)⟩,⟨Z1205,(R u34 Z2128 34),Z3328,Z1205⟩⟩,⟨⟨Z281,Z1447,Z2379,Z3938⟩,⟨Z671,(R u98 Z1826 98),(R Z2699 u114 114),Z4120⟩,⟨Z1023,Z2039,Z2998,Z1023⟩,⟨Z1228,(R (R Z2217 u108 108) u123 123),Z3546,Z1228⟩⟩,⟨⟨Z396,Z1510,Z2465,Z4019⟩,⟨Z816,(R (R Z1903 u97 97) u117 117),(R u127 Z2850 127),(R (R Z4153 u53 53) u117 117)⟩,⟨(R u18 Z1088 18),Z2058,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 Z1088 18)⟩,⟨Z1264,Z2242,Z3696,Z1264⟩⟩,⟨⟨(R Z483 u2 2),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4050⟩,⟨Z917,(R u98 Z1948 98),Z2901,Z917⟩,⟨Z1162,Z2091,(R (R Z3224 u125 125) u128 128),Z1162⟩,⟨(R u18 Z1299 18),(R Z2328 u125 125),Z3849,(R u18 Z1299 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
