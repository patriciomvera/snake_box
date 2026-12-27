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
private def s2573743 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695688721) (lf 7852499029) (lf 3482023)) (node (lf 96216999387271) (lf 3691405351) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 120407060603027) (lf 14228750536) (lf 131407143526567) (lf 100065222246416)) (node (lf 819750800968704134) (lf 8781650092566125297862) (lf 1085498367650955440) (lf 136351925076026))) (node (node (lf 891803995215036551) (lf 106114751766673) (lf 15101255893) (lf 3195173)) (node (lf 7674638256168252850316) (lf 66524279119897) (lf 139103053652125) (lf 3318163)) (node (lf 121506840682651) (lf 963883583378350214) (lf 132506789404873) (lf 105563317338136)) (node (lf 1400875) (lf 53331750363153) (lf 13724918087124272185396) (lf 131955220676686))) (node (node (lf 10403029131) (lf 63225878454323) (lf 1117015867253227720) (lf 3244337)) (node (lf 954862087250813074) (lf 102816283967642) (lf 778319) (lf 3244397)) (node (lf 106113677861009) (lf 50033081294923) (lf 1639378441399271468) (lf 119857237147676)) (node (lf 7315234859) (lf 132506252353737) (lf 66528306077753) (lf 126458870415456))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 8191345281055680184474) (lf 3408193)) (node (lf 10805780629) (lf 95509714816837451367415836) (lf 15101321377) (lf 3506553)) (node (lf 56628003282983) (lf 15906480331) (lf 62129722695729) (lf 117659958689846)) (node (lf 1360113478899417102) (lf 12470512451469814947858) (lf 16980476124) (lf 138554572243056)))) (node (node (node (lf 9799024774) (lf 62126769446953) (lf 1810645) (lf 3244303)) (node (lf 113811198697607) (lf 1499314) (lf 123709890977949) (lf 3211601)) (node (lf 120409073868947) (lf 56630687899719) (lf 1071984270166999206) (lf 117657408552976)) (node (lf 1384489) (lf 8781650092566125265038) (lf 1666395641519685682) (lf 119859653066816))) (node (node (lf 92919001391241) (lf 132504104607913) (lf 16711950551) (lf 3326245)) (node (lf 221203) (lf 66524279021593) (lf 9298167940976811278492) (lf 3490145)) (node (lf 990879889489084564) (lf 5436416071) (lf 136905372803273) (lf 123155503644696)) (node (lf 1342104577746755594) (lf 123709085573325) (lf 136905641320661) (lf 119861129461846))) (node (node (lf 11476787339) (lf 63225878437907) (lf 1794139) (lf 3424567)) (node (lf 450585) (lf 35738222026805) (lf 14967070935) (lf 3457393)) (node (lf 864779649611399312) (lf 120410416455883) (lf 139104127393965) (lf 131951865233436)) (node (lf 11879686315) (lf 8855446076609906966728) (lf 206716307046456) (lf 136354475212896))) (node (node (lf 3154255887) (lf 1482805) (lf 999919527894007962) (lf 3522881)) (node (lf 1946378259) (lf 175926223011896) (lf 1013431976714698912) (lf 3391869)) (node (lf 10846928735012546469894) (lf 14027432077) (lf 1657386792527724592) (lf 1490998)) (node (lf 131403519221931) (lf 118211795902611) (lf 1949918) (lf 131403519221931)))) (node (node (node (lf 319495) (lf 97318524526737) (lf 14832803989) (lf 3391773)) (node (lf 927837190414786694) (lf 35737953558581) (lf 121510733389981) (lf 3277139)) (node (lf 981886983818403986) (lf 118211393167559) (lf 66528037642343) (lf 1179664)) (node (lf 7046832169) (lf 62127843434573) (lf 134156727894226) (lf 131954281152576))) (node (node (lf 900812294652502150) (lf 8855301943827497320616) (lf 16711868569) (lf 3162411)) (node (lf 12013707411) (lf 33539064422427) (lf 6510338135) (lf 3309923)) (node (lf 221199) (lf 1646791) (lf 1117024664621465800) (lf 133051108442136)) (node (lf 102816082649227) (lf 132505178595529) (lf 139104933028053) (lf 136353804124246))) (node (node (lf 13624500363) (lf 102816619602099) (lf 12765570287955624935450) (lf 3359035)) (node (lf 712723) (lf 33539064504349) (lf 1843297) (lf 3424627)) (node (lf 1008911880453030032) (lf 119860593516682) (lf 16175194343) (lf 100067235512366)) (node (lf 15906250925) (lf 8855446076609906933904) (lf 68727329235005) (lf 136354877866086))) (node (node (lf 43433863536651) (lf 7852204085) (lf 68725987057755) (lf 3227973)) (node (lf 50031738724379) (lf 1581216) (lf 1982691) (lf 3408255)) (node (lf 96218610196615) (lf 8707854109071898132620) (lf 132507192107185) (lf 105565599039546)) (node (lf 1071953480082866318) (lf 133605092909203) (lf 3219847) (lf 1071953480082866318)))) (node (node (node (lf 13355786375) (lf 132503030849705) (lf 14967038163) (lf 3473695)) (node (lf 114910844690577) (lf 66524279136297) (lf 139103322218701) (lf 3391835)) (node (lf 33537051025421) (lf 127008023109831) (lf 66528037642281) (lf 138548129792016)) (node (lf 15637749927) (lf 62127843434513) (lf 2007157) (lf 119860592590926))) (node (node (lf 5033287691) (lf 8855301943827363070096) (lf 16711950537) (lf 3457327)) (node (lf 1220629) (lf 1414163272303001626) (lf 6376087631) (lf 3211625)) (node (lf 123705863938201) (lf 15638077641) (lf 1941613) (lf 102265050841116)) (node (lf 102266259726474) (lf 132505178595473) (lf 1117027414004367540) (lf 1785946))) (node (node (lf 112710479093899) (lf 133602810945683) (lf 121510733439179) (lf 3244349)) (node (lf 712759) (lf 35738221912093) (lf 193520556818512) (lf 3252619)) (node (lf 1482925) (lf 7315529805) (lf 16040911023) (lf 131953073193006)) (node (lf 26941189349391) (lf 63227757764691) (lf 1711436585126035516) (lf 2031736))) (node (node (lf 5301985295) (lf 134152566751380) (lf 53332555767837) (lf 3342663)) (node (lf 6107127819) (lf 178126521466952) (lf 1612345848116068390) (lf 3539327)) (node (lf 100617059360903) (lf 12322848423588720623630) (lf 132506789224625) (lf 123157785346106)) (node (lf 35737416622125) (lf 1089990970819895442) (lf 3293443) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 35737416605713) (lf 1745107) (lf 3514795)) (node (lf 113809185431687) (lf 1396146674501828646) (lf 123709890978005) (lf 3490127)) (node (lf 102814874558603) (lf 1630279) (lf 127008828350631) (lf 102264245534736)) (node (lf 1035927981531660455) (lf 8191291231262545068174) (lf 1085497268139327664) (lf 138550948364346))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 16711868629) (lf 3227941)) (node (lf 7674638256168252850312) (lf 35737953443865) (lf 9298167940976811344076) (lf 3375457)) (node (lf 86322065875085) (lf 1035941177416278150) (lf 132506789404841) (lf 113259898847256)) (node (lf 32438747504683) (lf 62128917192721) (lf 13724936101522781667380) (lf 133054732320846))) (node (node (lf 11476770955) (lf 32439284424723) (lf 1008923978503880856) (lf 3162419)) (node (lf 954862087519248530) (lf 12550815914) (lf 15101321435) (lf 3309933)) (node (lf 123705863905425) (lf 50033081278475) (lf 139104396091597) (lf 123155772080156)) (node (lf 4094042157) (lf 123709085524113) (lf 206716307144808) (lf 1835104))) (node (node (lf 918828892453707914) (lf 837769598330101906) (lf 999920078253867162) (lf 3440961)) (node (lf 10268876937) (lf 1581121) (lf 15101305041) (lf 3187075)) (node (lf 30239724199943) (lf 13758980237) (lf 62129722499121) (lf 119858981978166)) (node (lf 1360113478899384334) (lf 12470512453668838203410) (lf 139104597410012) (lf 138555109113976)))) (node (node (node (lf 1105927) (lf 62126769446929) (lf 2007253) (lf 3457297)) (node (lf 783705509597364358) (lf 12282380454) (lf 139103053766869) (lf 3244369)) (node (lf 120409073868939) (lf 56630687948871) (lf 1071984270166769830) (lf 119856431841296)) (node (lf 3288670247) (lf 8781650092016033906830) (lf 1666395090623021106) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 15101255833) (lf 3162407)) (node (lf 417811) (lf 94300641405253634983526424) (lf 9298167940976408625308) (lf 3514795)) (node (lf 990879889489084556) (lf 7047028807) (lf 136905372803241) (lf 126454038577176)) (node (lf 102816082665643) (lf 132505178595533) (lf 136905641320629) (lf 126458199326806))) (node (node (lf 13624270987) (lf 11289668611578937106450) (lf 51133398278219) (lf 3522871)) (node (lf 712729) (lf 35738222026797) (lf 14967070927) (lf 3482023)) (node (lf 1008894837687255184) (lf 120410416439435) (lf 138554573168812) (lf 133051376877596)) (node (lf 11611234445) (lf 8265082710607389065360) (lf 16712114409) (lf 138553498501216))) (node (node (lf 5301739535) (lf 3825639475) (lf 1810525) (lf 3547567)) (node (lf 1946378251) (lf 175926223011888) (lf 1859683) (lf 3416479)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 1657386792259289136) (lf 131953610063926)) (node (lf 131403519221927) (lf 133605361361107) (lf 3162371) (lf 131403519221927)))) (node (node (node (lf 581639) (lf 132503030849709) (lf 16443416725) (lf 3359007)) (node (lf 1187857) (lf 35737953558569) (lf 139103053766813) (lf 3424599)) (node (lf 981886983818403978) (lf 127007486189767) (lf 62129454243881) (lf 131951059927056)) (node (lf 7046897705) (lf 53331750412361) (lf 134156727894194) (lf 136352327729216))) (node (node (lf 1138699) (lf 8855234388183685070992) (lf 16711950549) (lf 3244331)) (node (lf 12013756563) (lf 32439015923739) (lf 6510338127) (lf 3424615)) (node (lf 157236471218190) (lf 15638012103) (lf 1080992019110232232) (lf 136349643374616)) (node (lf 102266259734699) (lf 114912858284177) (lf 139104933028021) (lf 138552827412566))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 12765570287405265141786) (lf 3391803)) (node (lf 5838921747) (lf 68723570860061) (lf 1585320401457348688) (lf 3277173)) (node (lf 160532187676712) (lf 5436448843) (lf 16175194319) (lf 105564793733166)) (node (lf 15906218125) (lf 8855446076609772716176) (lf 1711436585663037532) (lf 138553901154406))) (node (node (lf 3154239495) (lf 7852236853) (lf 53332555816989) (lf 3293509)) (node (lf 3959644179) (lf 12953452704) (lf 1892455) (lf 3441023)) (node (lf 127005338443943) (lf 1695823) (lf 132507192074417) (lf 113262180548666)) (node (lf 1071953480082833550) (lf 133605361344659) (lf 3227907) (lf 1071953480082833550)))) (node (node (node (lf 11208351879) (lf 106114751783057) (lf 14430134471) (lf 3490079)) (node (lf 6493974569610265067656) (lf 66524279136281) (lf 123709890863261) (lf 3490139)) (node (lf 51131384569883) (lf 118211393151111) (lf 13282160193960348811304) (lf 85772107743256)) (node (lf 11879653513) (lf 62128917192781) (lf 68727597867123) (lf 123159127523406))) (node (node (lf 2885902347) (lf 1466419) (lf 15101141145) (lf 3506479)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 778331) (lf 3309929)) (node (lf 106113677893777) (lf 14027399305) (lf 68727060930637) (lf 105563585773596)) (node (lf 1417261) (lf 132506252353741) (lf 1135041812513849524) (lf 131956025983066))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 121510733439131) (lf 3277117)) (node (lf 5838921735) (lf 68723839311917) (lf 193520556802128) (lf 3375481)) (node (lf 12081004712) (lf 7315628109) (lf 16040714415) (lf 102266795671606)) (node (lf 26941189316623) (lf 63228026216531) (lf 139104597410012) (lf 2064508))) (node (node (lf 81605370723237347941498886) (lf 1499191) (lf 68725987057741) (lf 3293515)) (node (lf 6107389979) (lf 1679561) (lf 131407277777063) (lf 83572547584016)) (node (lf 127005875364007) (lf 12322848423588720590862) (lf 1085498367919587536) (lf 126456320278586)) (node (lf 35737416622121) (lf 1744981) (lf 3326211) (lf 35737416622121))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 14832804051) (lf 3547567)) (node (lf 113811198713999) (lf 12282380454) (lf 123709890977997) (lf 3539279)) (node (lf 120407060603019) (lf 47834058006599) (lf 131407143297191) (lf 105562780467216)) (node (lf 1035923583082487942) (lf 8781587041621250719886) (lf 1990771) (lf 113262583201856))) (node (node (lf 110510650499207) (lf 132503030833297) (lf 14430150809) (lf 3260709)) (node (lf 7674638256168252833928) (lf 66524816023593) (lf 8265136760400524181660) (lf 3408225)) (node (lf 720662262378037388) (lf 1035945575462789254) (lf 136904835915977) (lf 117657945423896)) (node (lf 32438747488267) (lf 101553310987325458780586000) (lf 13724936103172250435636) (lf 136353267253326))) (node (node (lf 13624254603) (lf 63225878470707) (lf 1117010369560772760) (lf 3277107)) (node (lf 204819) (lf 12550815898) (lf 15101321431) (lf 3285391)) (node (lf 123708011454617) (lf 1486230763086635018) (lf 139104396091565) (lf 126454307012636)) (node (lf 7315267629) (lf 132505178546321) (lf 1693419988130267192) (lf 131956428636256))) (node (node (lf 1171471) (lf 1089971177462849682) (lf 999920078253801626) (lf 3473729)) (node (lf 87971199090824) (lf 35738222010417) (lf 15101304993) (lf 3219847)) (node (lf 56628540203047) (lf 14832771277) (lf 62129454063665) (lf 123157516910646)) (node (lf 1360112928808026126) (lf 120410953392339) (lf 3129438) (lf 1360112928808026126)))) (node (node (node (lf 122887) (lf 91882494582086001678942224) (lf 1745045) (lf 3211543)) (node (lf 927820697673220230) (lf 1499302) (lf 121510733455517) (lf 3342673)) (node (lf 837755303000948874) (lf 12027664488512367419398) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 3825541159) (lf 1712209) (lf 134706483716275) (lf 126456722931776))) (node (node (lf 110512261243017) (lf 132504104607889) (lf 16711868617) (lf 3211559)) (node (lf 679955) (lf 1531963) (lf 1826911) (lf 3539297)) (node (lf 990878240020267148) (lf 7047094345) (lf 132506789159081) (lf 1245208)) (node (lf 96218878664843) (lf 114912858316945) (lf 139104664576213) (lf 1753174))) (node (node (lf 11476885643) (lf 11289920813158069854226) (lf 51133398212635) (lf 3178809)) (node (lf 5838921753) (lf 35738222026781) (lf 14967038159) (lf 3506545)) (node (lf 1008911880453062808) (lf 113263389532298) (lf 131957301805228) (lf 136349911810076)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 16712106216) (lf 1884262))) (node (node (lf 3154239499) (lf 4094074931) (lf 53332555817045) (lf 3178821)) (node (lf 3959660571) (lf 175926222979120) (lf 23757373539) (lf 3359103)) (node (lf 10847144912192706764806) (lf 14832738445) (lf 132507192107241) (lf 136351656640566)) (node (lf 131403384971431) (lf 133605361377491) (lf 3187075) (lf 131403384971431)))) (node (node (node (lf 4765048839) (lf 106114751783081) (lf 1761367) (lf 3408159)) (node (lf 10035389090457605750796) (lf 35737953558553) (lf 139103322218709) (lf 3490135)) (node (lf 981886983751221386) (lf 113812943986823) (lf 66527500755017) (lf 133050571571216)) (node (lf 11879653543) (lf 62128917192783) (lf 134156727763122) (lf 138551351017536))) (node (node (lf 1812045835) (lf 8855301943827497320592) (lf 15101239449) (lf 3309867)) (node (lf 14161240211) (lf 11584825526706189451290) (lf 794719) (lf 3457383)) (node (lf 88521223381137) (lf 13490512009) (lf 1117020816129196200) (lf 138548666662936)) (node (lf 95669055742090) (lf 132506252353743) (lf 139104664330421) (lf 123159932829786))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 122610379350227) (lf 3506491)) (node (lf 450567) (lf 35738221977629) (lf 193520556818524) (lf 3309941)) (node (lf 1417385) (lf 6241755211) (lf 16175194287) (lf 119858445107246)) (node (lf 1062946280693907596) (lf 1728595) (lf 1711436585663037500) (lf 1966192))) (node (node (lf 5301723143) (lf 12148170901) (lf 68725718605853) (lf 3342661)) (node (lf 6107127827) (lf 12953452704) (lf 57731273482279) (lf 3473791)) (node (lf 100616656707719) (lf 44535523139599) (lf 132507057856721) (lf 117660227125306)) (node (lf 1071952929991475342) (lf 981902380739747986) (lf 3260675) (lf 1071952929991475342)))) (node (node (node (lf 13355835527) (lf 132504104607919) (lf 14967038151) (lf 3522847)) (node (lf 7674566190327676371080) (lf 35737953542169) (lf 139103322218653) (lf 3244381)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 13282196222757367775272) (lf 100065759117336)) (node (lf 15637815465) (lf 53331750395921) (lf 66528306159701) (lf 126457662455886))) (node (node (lf 5033385995) (lf 32439284441139) (lf 16711950489) (lf 3522863)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 6376054863) (lf 3342697)) (node (lf 123705863938193) (lf 1908937) (lf 68727060930605) (lf 113260167282716)) (node (lf 3288703019) (lf 123709085556881) (lf 1135043461982617780) (lf 136354072559706))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 121510733373595) (lf 3350935)) (node (lf 10256777044238889271302) (lf 68723839311901) (lf 15101321437) (lf 3424633)) (node (lf 1368103) (lf 14027432139) (lf 1080995317645164718) (lf 105565330604086)) (node (lf 11142049619144025096206) (lf 50033618214931) (lf 16980541676) (lf 133057014022256))) (node (node (lf 96216999387275) (lf 3825655859) (lf 53332555702301) (lf 3342667)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 128108608413863) (lf 85771570872336)) (node (lf 127005338427527) (lf 12322848423038629232654) (lf 1085498367919587504) (lf 1523770)) (node (lf 35737416622097) (lf 6241820755) (lf 3350935) (lf 35737416622097))))) (node (node (node (node (lf 1204363) (lf 35737416572945) (lf 16443416787) (lf 3383707)) (node (lf 113811198697611) (lf 12282380454) (lf 139103322218715) (lf 3178833)) (node (lf 120409073885339) (lf 56630151028807) (lf 1071984270166999238) (lf 113259361976336)) (node (lf 1035927981128999046) (lf 8781650092566125297806) (lf 1666395641519816754) (lf 117660629778496))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 15101255881) (lf 3309861)) (node (lf 1204243) (lf 66524816023577) (lf 9298167940976811344028) (lf 3440993)) (node (lf 8117288054694580748428) (lf 1646665) (lf 136904835915945) (lf 119856968712216)) (node (lf 1342097980676988938) (lf 101553901283135817486237712) (lf 139104933028083) (lf 138552290541646))) (node (node (lf 10403045515) (lf 63225610002451) (lf 1117015867118911640) (lf 3359031)) (node (lf 204807) (lf 12550750362) (lf 15101321423) (lf 3375473)) (node (lf 123708011454609) (lf 1486237360156401674) (lf 132507057627309) (lf 1277980)) (node (lf 7315365933) (lf 132506252353681) (lf 206716307144760) (lf 133055940280416))) (node (node (lf 1140973579) (lf 1089973376486105234) (lf 990912328639266970) (lf 3506497)) (node (lf 1269787) (lf 1441187618913452080) (lf 15101206689) (lf 3375485)) (node (lf 56628003266567) (lf 15906513101) (lf 1657386792527921200) (lf 126456051843126)) (node (lf 97318524510375) (lf 133605092925651) (lf 1958111) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 106114751783085) (lf 16443482325) (lf 3244315)) (node (lf 927837190414786698) (lf 12282380454) (lf 139103053766861) (lf 3162451)) (node (lf 981870491076804746) (lf 12027736550504451858438) (lf 1908841) (lf 126453501706256)) (node (lf 3825606697) (lf 53331750412365) (lf 134706483585203) (lf 1572928))) (node (node (lf 900812294115631238) (lf 7084346957107568115856) (lf 14430052505) (lf 3309863)) (node (lf 10403094675) (lf 33539064487979) (lf 6510338139) (lf 3162467)) (node (lf 990879889489035404) (lf 14027399367) (lf 136904835670185) (lf 131951596797976)) (node (lf 102815948431499) (lf 123709085573321) (lf 139104664576181) (lf 131955757547606))) (node (node (lf 13624369291) (lf 11289920815357093109778) (lf 12765570287955625000986) (lf 3211577)) (node (lf 450579) (lf 68723839311931) (lf 1008928926708973774) (lf 3391859)) (node (lf 1008911880453062800) (lf 119860459298954) (lf 138554371571884) (lf 138548935098396)) (node (lf 11879686285) (lf 8855446076609906966672) (lf 2072701) (lf 131956831289446))) (node (node (lf 5301723147) (lf 4094107701) (lf 53332555817037) (lf 3195205)) (node (lf 6107144219) (lf 1581232) (lf 1884387) (lf 3383707)) (node (lf 100617059377319) (lf 15906480269) (lf 132507192107217) (lf 138550679928886)) (node (lf 1071953480082866342) (lf 120410953375891) (lf 3195139) (lf 1071953480082866342)))) (node (node (node (lf 11208302727) (lf 97318524493969) (lf 1540282755446358086) (lf 3440927)) (node (lf 97317584773263) (lf 66524816023607) (lf 123709890928797) (lf 3359067)) (node (lf 1286173) (lf 127008023060679) (lf 66527500754985) (lf 136349106503696)) (node (lf 11342766217) (lf 53331750412305) (lf 133605831098546) (lf 117661569302606))) (node (node (lf 2885804043) (lf 8855301943827497287824) (lf 16711852185) (lf 3359023)) (node (lf 14161436819) (lf 1414163272303001642) (lf 6376087639) (lf 3178857)) (node (lf 106113677893785) (lf 1712329) (lf 1117024664621220008) (lf 100066027552796)) (node (lf 102266125508746) (lf 123709085573265) (lf 1135043461982863540) (lf 126458467762266))) (node (node (lf 95118293049483) (lf 133603213615283) (lf 122610379350171) (lf 3522875)) (node (lf 712711) (lf 68723839311925) (lf 1585320401457348688) (lf 3342709)) (node (lf 1482921) (lf 6241787981) (lf 16040911055) (lf 1425454)) (node (lf 1433647) (lf 50033618231379) (lf 1711436585662906428) (lf 1982578))) (node (node (lf 43433863536647) (lf 16443154611) (lf 68725987057749) (lf 3211591)) (node (lf 3959644171) (lf 696393) (lf 1612345848116297766) (lf 3506559)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 132507057856689) (lf 119859250413626)) (node (lf 1450033) (lf 1089988771796639890) (lf 3285391) (lf 1450033)))) (node (node (node (lf 13356032135) (lf 132503030849681) (lf 122060220809414) (lf 3178789)) (node (lf 7674638247921714299016) (lf 66524816023605) (lf 139103053717661) (lf 3342685)) (node (lf 88521223397517) (lf 127008023044231) (lf 136905372803303) (lf 102264782405656)) (node (lf 1044931881915957384) (lf 62128917192777) (lf 66528306159669) (lf 1687630))) (node (node (lf 9597722763) (lf 63225610018867) (lf 16711753881) (lf 3211569)) (node (lf 117108525703317) (lf 102816351084699) (lf 778327) (lf 3178861)) (node (lf 123708011454621) (lf 1663051) (lf 1639371844329504812) (lf 117658213859356)) (node (lf 4094009387) (lf 132505178579089) (lf 2039929) (lf 138553095848026))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 999920078253867210) (lf 3375425)) (node (lf 1253401) (lf 95509714830349899919687724) (lf 15101321425) (lf 3449251)) (node (lf 30239724216359) (lf 14832738507) (lf 1974385) (lf 113261912113206)) (node (lf 1360113478899417126) (lf 63227757748243) (lf 16980541660) (lf 136355548954736))) (node (node (lf 113809185431691) (lf 3825655847) (lf 68725987057693) (lf 3359055)) (node (lf 102814874558611) (lf 1745101) (lf 131407143526599) (lf 95667175669776)) (node (lf 127005875298439) (lf 122609439662223) (lf 1085498367919390896) (lf 131953878499386)) (node (lf 62126769446959) (lf 7852433491) (lf 3449251) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4e100820b0ea5 0x1d4c37f81ff0e09 0x1d4e19b83008dff 0x1f961c5832f070d) (w 0x184a3f3c06903c1 0x1fae32f87e98dde 0x1fb63e085110f91 0xbaa3f7c6ef0cbd)) (q (w 0xeb41c347f18fd6 0x181433447f3810a 0x1fd607382c48cd3 0x198c3fbc6df0db9) (w 0x1fee07d87788ff3 0xc023fec337088d 0x1bbc31b47ff885e 0x1b7436f86a69003))) (q (q (w 0x200e2e384d90dbb 0x170a402c4b509b1 0x3ec3bd48078a22 0x1fa435148098f6e) (w 0x181c37685e49017 0x203e37786da901b 0x1bb2408c6ef0d45 0x179435188138dde)) (q (w 0x194240bc4d9102b 0xe8c38746518dde 0x180435a48198f9e 0x204e40986da8d6b) (w 0x1fbc31b481b8bca 0x191e4078646903b 0x14da407c3390a6d 0xd743a9481f8332)))) (q (q (q (w 0x1b1a411c3891043 0xc02412c6ed0dde 0x22413c3ad0766 0x181430e4829809e) (w 0x20b60b281de9057 0x78407381a1058d 0x181c30986370266 0x20be0bc828c8c6f)) (q (w 0xbb2418c25d0585 0x11cc3a4483383fe 0x1bdc2f248358f76 0x179430286f8906f) (w 0x1b2c30c461d8c3a 0xb343a448398c72 0xba416687409077 0x20fe1d184d8907b))) (q (q (w 0xe2a420c0fb0265 0x98400448239046 0x1ea418c87b69087 0x190e3718642908b) (w 0x211e0a9824d0c3e 0xc2424c2970505 0x20e4099484b802e 0x18643fa8132909b)) (q (w 0x17723fac6390c02 0x194432f484f839a 0x17dc312815290a3 0x1e2c243879490a7) (w 0x100c41048558f12 0x119423184e910af 0x1b6433848598986 0x21760bd850890b7))))) (q (q (q (q (w 0x217e2f68631034d 0x22430c5a70b29 0x181c37348638362 0x219635586a88c0f) (w 0x21a626b88678cce 0x1bd4340c6cb0d01 0x1a0e355868290d7 0x184a2ffc5ff0c91)) (q (w 0x202c26b46078c0e 0x40408280088c27 0x21b608180088c93 0x1bbc34b486f81fe) (w 0x1bac32946978d46 0x187a438c6150ca7 0x19d242fc15310be 0x21ce31482f90bfa))) (q (q (w 0x179243ac3190701 0xea427446f38de6 0x10ec21a83010932 0x12541804877898e) (w 0xd2423248798932 0x10943ff487b891e 0x1ffe3008638884b 0x1c088487d83c6)) (q (w 0xea418041118226 0x21fe2ab83248227 0x13a421d84350225 0x220e11d82b89103) (w 0x1bd2349c6df0d25 0x18e62f286390d96 0x181431e488583c6 0x1d8414b87b08c7b)))) (q (q (q (w 0x5ec14748878f0e 0x222e24783009113 0x186a446c6eb0dd1 0xa5c3e446038c06) (w 0x188230dc7650f16 0x193e0a9864f0dca 0x223e3af88770edd 0x1912448c20f02b5)) (q (w 0x17de312824f0bee 0x18a2312c66d05f1 0x7d22fec1530bfa 0x8544484629808e) (w 0xb0a449c2ef1123 0x54a44ac2ef0392 0xb0a2f8c5f10c42 0xbaa310c2c5009a))) (q (q (w 0xd7c1a6489790ce 0x193e32782aa9133 0x17a244dc1af0011 0x874177489d8ab6) (w 0x22862d38592913f 0x22451c04d0011 0x131c2f448a584b6 0x22a60bd81f2914f)) (q (w 0x19fa258c4b109ad 0x1bbe351867f8dde 0x1bac34c48ab86f6 0x22be3408618915b) (w 0x5bc0ad48b186f6 0x5cc291850a9167 0x22de0a282f0916b 0xe241c0804b0115)))))) (q (q (q (q (q (w 0x22e60bd81f48117 0xe241c3832500a2 0x1d3a45dc0870ab6 0x1bb245ec2cf059a) (w 0x1fbe2f282eb0fde 0x22fe3a382dd0fb5 0xb1a460c51109f1 0x18a62f381b10c52)) (q (w 0x30a461c4b50f85 0x6c40f848c584ea 0x6642c048c7810e 0x15f419c85349193) (w 0x3b43a248cb8afe 0x1aac37b48cd8ef6 0x233e12882c28def 0x1602468c25b0511))) (q (q (w 0x1b22469c337067a 0x11d43da46018c02 0xe22364c7430f96 0x7f417648d5863a) (w 0xb1c059826491af 0x1b7c36848d98586 0x10c024809a8da3 0x15f41b3854e91b7)) (q (w 0x14d42c048dd8b02 0x118c44c846891bf 0x23861f283009133 0x172226dc6dd09b5) (w 0x214415c48e38db6 0x239e37185ea91cb 0x23a60a980010c3e 0x1e3a367c6eb0d9d)))) (q (q (q (w 0x23b63ec88eb852e 0x20760f0881d05d5 0x17ae2f685eb0001 0xe2c1c3832f0649) (w 0x7cc0e481b68bdb 0xa5c39948ef83ea 0x214415d48f1852a 0x23d611482ee91e7)) (q (w 0x195a47bc3b10601 0xa6c2e346058c0a 0xbb226dc4db0caf 0x16642ef48f9852e) (w 0x222e245888a91f7 0x102c2dc48fd88be 0x240613b85de91ff 0x7c2481c46b11f5))) (q (q (w 0xd842f04905832a 0x242612282b8920f 0xfda485c1f10ead 0xec41c4490d880e) (w 0x244610b81f2921f 0xada489c5390bc1 0x14842bd49158c0a 0x246620785e0922f)) (q (w 0x19b4347c6e30d1d 0x24762cd87a69237 0x1d663ac81fd0e25 0x1d6248fc1d703fe) (w 0x8ec14447598dfe 0x248e14d87929243 0x107c18884210601 0x107c1988322924b))))) (q (q (q (q (w 0x249e1f684688647 0xa22359c6df0d65 0xc641c546df84ce 0x155c43a49298aae) (w 0x24ae242830090eb 0xe0a496c4090601 0xe02497c01b003e 0xd2418049318622)) (q (w 0x15fc0ce85349267 0x102c18049358af6 0x10842138300926f 0x24ee18d841e9273) (w 0xc0249ec4390601 0x120c495493f880a 0x8dc0aa82349257 0x44e1d78112846b))) (q (q (w 0xbe400088e70cd9 0xebe2ac84ee846f 0x8f611e824311d1 0x164a121c3c10601) (w 0x97414744eb89d6 0xbec17f84448cdb 0x25062a685da91cf 0x54a4a1c3010816)) (q (w 0x1544277487390e6 0x251e19b84e8928b 0x15bc180840b0bb5 0x225c26a456f8776) (w 0x129c17f84a8912f 0x12a635586cc894f 0x118c4a4c40f0b21 0x2394175494b87d6)))) (q (q (q (w 0x253624385de91cb 0x1c024a7c331083d 0x54a3a8c75100d2 0x202c26a45f78bee) (w 0x11a41af846292a3 0x255612e859692a7 0x1852129c2530511 0x204c2e349578dd6)) (q (w 0x25662cd88138bca 0x1bc24adc81509a9 0x13c1a6495d915a 0xba24afc46308be) (w 0x163c2dc496185ba 0xdac2a7496384ee 0x259e28f858092cb 0x4dc17849698bce))) (q (q (w 0x1a664ab869892d7 0x1a2e17c885b0d15 0xf5c11b43a5874a 0x10d418043d787ba) (w 0x143c2c043dd8876 0xa9c17685c903ee 0x24f6219893c90b7 0x2592121c3bb0485)) (q (w 0x255e2c0857b03a2 0x244b2c1ad02b5 0x25be13b82c292db 0x4cc4b8c80b09b1) (w 0x25d6035839712e7 0x25de2668319083d 0x24162ad890503e9 0x22e1c4801b0115))))))) (q (q (q (q (q (q (w 0x25e60278047070d 0x1a5e227869709a9 0xd142fd865d0cf9 0x12a4354497b8002) (w 0x1aa6239895a8953 0x25f60bb85230a11 0xbd24bfc39309b1 0x6540c24981844e)) (q (w 0x179437b86949307 0x261637885e48def 0xa324c3c47f12b5 0x11c44ad498982ea) (w 0x1ba437586f09317 0x19d417c46e98bca 0x1bb440884d28ceb 0x1a5635586948ddb))) (q (q (w 0xaf4378c6050df1 0x19a44b042bd8bca 0x19ac32548118d5a 0xe1c00e83808c97) (w 0x19ae16982b8803b 0xc924b0c3b50039 0x4ca4c6c381003a 0xe542b4480b9016)) (q (w 0x13341928384931f 0x20942f249918bce 0x264e11682f4904b 0x26562d582550b25) (w 0xc82338c67105f1 0x265e2838509003e 0x14324ccc31d0a19 0xe2240fc507103e)))) (q (q (q (w 0x169c2ed499b8036 0x267e0cc8532933b 0x26862d582550b29 0xbe24d1c0fb08a1) (w 0x12ec2f246738ce6 0x165c13b85bc934b 0x1b742e149a78b22 0x26ae37685e49353)) (q (w 0x1a6a48dc91b05f1 0x42c234469b8d56 0x1bc637885e48d57 0xae2408c81109a9) (w 0x1bb44d246f18de2 0x257422746ed88e2 0x143c2e1495d8bca 0x26b628f857a934b))) (q (q (w 0x4ca435c86b0bc9 0xa5417649af80d6 0x1ac45881329363 0x212e0cb884a9163) (w 0x21ea462c0b11189 0x1324493487b8996 0x21d62668874924f 0x231a3acc2e30eb1)) (q (w 0x133449d48c78ab6 0x1fce2ad87f29277 0x21024b0c4c712c1 0x138c2b749b3896a) (w 0x15be260897489c7 0x1a5a4bac4af1315 0x13044584697895e 0x1bb625a86ec9163))))) (q (q (q (q (w 0x22fcc5f90001 0x17bc00045fb8bf6 0x17ce2f980008bdf 0x54a000c5f50001) (w 0x188c0a945f58c3e 0x54e31381528c3f 0x179217cc66f05f1 0x1bd42f246238df2)) (q (w 0x184637586108bcb 0x1aba305c6cb0c15 0x1b8c31546278dc6 0x18c637186308c57) (w 0xbe22f7c6e50bdd 0x1b642f942f98dca 0x187e36c861e8be7 0x2337c6d90ce1))) (q (q (w 0x1a8433d40018d8a 0x17e635085f88ce3 0x17ea339c6a10ce5 0x101c4b145fb8cba) (w 0x19ee2a989608cbb 0x2492350c0031175 0xf0427146af898a 0x7440aa88de8783)) (q (w 0x3c433544e38a9e 0x1b1617285c48cd7 0xba2365c0170309 0xdac2bf46d9859a) (w 0x145428b88728dc7 0x1b9602681b48a2f 0x197a375c0b50589 0xd244c646f5901a)))) (q (q (q (w 0x22ee2a189348df3 0x165a46fc4051291 0x4ca492c593080e 0x15442f448af915e) (w 0xe04025834e9293 0x7442a749618712 0x17ea2a7c57b0b02 0x26d606b896381a2)) (q (w 0x17624dbc2db0bf9 0x18042b446078c0e 0x26ee05b83f49373 0xef44dec13d09d1) (w 0x1bd417649bf8936 0xbb43fc85c89383 0x15ec0fb850f1387 0xf542ca49c58afe))) (q (q (w 0x25be0d0896e938f 0x1ac1cc88af06f1 0x13ae11d84ea915f 0x255a017c197005d) (w 0x97416249c98a3e 0x27361f8841e9397 0xba24e7c31f083d 0x1bd417449d18cd2)) (q (w 0xc192838893a7 0x275e1a789d58096 0x22203c4070bbd 0x8a40ad49d98036) (w 0x14fc33986c293b7 0x17c435c851a8d87 0x277e261895e93bb 0x14ee29e853b10e5)))))) (q (q (q (q (q (w 0x119229ec5b10bbd 0x11d422749e181ce 0x2dc14449e381de 0x39c11d82c493cb) (w 0x27a61b385e093cf 0x146a4f5c3951355 0x128418049ed8326 0x27c62f089ef893e)) (q (w 0x27ce115822502b5 0x141a29fc6c10a7d 0x27d618b85510a42 0xce62bf83390af9) (w 0x168e2e482710b45 0x27de2d683e70b21 0x164a2d1c5a30b85 0x5dc14649f98b5e))) (q (q (w 0xd5c1aa837693f7 0x27fe152815293fb 0x154417d85210a9d 0x105c05683e29403) (w 0x280e1b0834c87c7 0x27b62e189ed0b8d 0x1202502c22702b5 0x272337c66f0d3a)) (q (w 0x27d4180469d86c6 0x28262fe86bc940f 0x1422505c0330bd5 0x6d2506c50d0666) (w 0x1bc11b4a0f80a2 0x284e32f82ec9423 0xfda50ac103058d 0x13a250bc465016a)))) (q (q (q (w 0xb3c3f74a198486 0x287618584169437 0x2862375c0b70dd5 0x162250fc4c50842) (w 0x1192510c23b07aa 0xd342324a23867e 0x257c1fb8007016a 0x289e47d8812944b)) (q (w 0x28a6248848d0601 0x69a515c5990b99 0x9242c44a2d8c66 0x28c600f8180945f) (w 0x141a2edc5430bb5 0x2722518c5091462 0x14a418049c98aa2 0x28461c78a109467))) (q (q (w 0x28d621684230601 0x265a51bc5250a0d 0xc0251cc5070662 0x1d4a51dc43f086e) (w 0x117a3a9c40906ca 0xb3c1744a17942e 0x28fe0808462947b 0x1732520c2cf05d5)) (q (w 0x16cc2ef4a438b66 0x291e2fd867c948b 0xb12524c50f09f1 0x16cc0ad4a4b84a2) (w 0x293e1c68580949b 0x1bde37b83db1439 0x117a50ec2250b05 0x2672528c36b06c2))))) (q (q (q (q (w 0x294451a4a53891e 0x136252ac3ed0992 0xd941804a5790ca 0x278623589e094b3) (w 0x296e2d582570b29 0x294e51a8a5514a5 0x1772523ca47068d 0x150c4ce4a558a8a)) (q (w 0x26ec2c94a5d8602 0x97414449bb8b22 0x29860ce853294bf 0x298e2ab83190a0d) (w 0x18fe10685f10c7d 0x2996041807f0011 0x299e295851f0309 0x29a609980eb1369))) (q (q (w 0xe1a535ca2908c9 0x166c2eb4a6d8092 0x1b7636e84d494df 0xbc2538c2fd0949) (w 0x8242fe4a738282 0x6c0c04a75840a 0x29e609d82f094ef 0x142a53dc35f1259)) (q (w 0x2cc2314a7d8a1e 0xf9c2d4859094ff 0x2a0e1b0857a9503 0x153a47bc3ab11ed) (w 0x154c18083b10a52 0x24c61d88930950b 0x110617d82ff0881 0x138a543c31112c1)))) (q (q (q (w 0x2a0c2a744e386c2 0x138e27189349507 0x28b249fc35f127d 0x19cc36a4a2d8be6) (w 0x26660bf89988dab 0xfe251fc3f3147d 0xcf440f4a898806 0x26a426c4a8b8a0e)) (q (w 0x2a362a185e09353 0x28de2ab8313146d 0x1532547c2ff069d 0x15941764a9185fe) (w 0x1fdc32f84d90b92 0x20dc379880d10ca 0x2a4e1ed84168acb 0x258254ac5110ad5))) (q (q (w 0xb1254bc2fb0662 0x154c54b4a999086 0x2a6e21c8878952f 0x16bc2ef4a9d89d2) (w 0x2a8611189da953f 0xfda551c6050575 0xea449e4aa5816e 0x2aa60e885dc954f)) (q (w 0x16ea555c1f705dd 0x2abe2e68aad8816 0x1712558c1c90369 0x18c40d44ab38c36) (w 0x11fc4084ab58bea 0xb7423f88969023 0x2ade153876c912f 0x290255cc6ad09ad)))))))) (q (q (q (q (q (q (q (w 0x7c2434c47110d2 0x100c4114abb8342 0x2afe49d831b157b 0x2b0607980f70bf5) (w 0x2b0e14f82d705d1 0xb5c17482710bad 0x7e40fd85f4958b 0xb3c4798a40958f)) (q (w 0x3d407c85f891e7 0x126c24b83009593 0xb2414e82e89597 0x7e40fd8152959b) (w 0x2b4608382c6959f 0x2b4e20584030b21 0x39256ac08103e5 0x84c0f84ad7829e))) (q (q (w 0x2b6e043838a95b3 0x25ea56ec40307e9 0x2d422f497b8072 0x1b542d14adf88ca) (w 0x2b861db84e88dab 0xf72571c2610589 0x14444e14ae5937e 0x2bc09749c383fe)) (q (w 0x6640c340af8256 0x2ba60b981ee95cf 0x2bae16380b30585 0x2bb607784bb0265) (w 0xe22577c3130601 0x2bce18d8af18106 0x78a57ac88b08c5 0x2be631e8af782ba)))) (q (q (q (w 0x232a57dc4ef0b2d 0x78257ec1550426 0x101452c4aff8c7a 0x98a52cc46908ca) (w 0x2c062cb859104ee 0xe22581c1cd02b5 0xfbc191485790ae 0x2c1e1f68596960b)) (q (w 0xfb42c882770b2d 0x2c2e0df88e89613 0xfb458482630b2d 0x2c3e0bc88ee961b) (w 0x1df2588c17b0519 0x7342be4b13917a 0x14340cc8180962b 0x2af420f41818a0e))) (q (q (w 0x2c5e16682ea957b 0x1c3258cc4031275 0x7fc0fe87c50772 0x23562ab88d49637) (w 0x296258ec3190a19 0xcbe1c58387065e 0x1b7a0c0c3190301 0x2c7e146818502ae)) (q (w 0x5860b3816111d1 0x177c2ee836b0949 0x99c13b85cc82cf 0x2c8e31885f49643) (w 0x77a592c6cf0b11 0x9141414b278c7a 0x2cae13b85dc9653 0x25da4d8c1ff1361))))) (q (q (q (q (w 0x215e18c892910ae 0x6ca596c22305dd 0x74c02941b38392 0x21ec1804b2f839a) (w 0xbec19b8a869663 0xfdc2028464950f 0x7442a64b338d56 0xfda59ac2ef0bba)) (q (w 0x154c2f44b37880a 0x2cee0b287c09673 0x243e2a98315121d 0xec42a783330711) (w 0x101c57a454f8aa6 0x142259ec2fd0916 0x29ec2744b3f8a3e 0x2d0e2a485e09683))) (q (q (w 0x13c25a2c361069d 0xccc1924b478b0a 0xc9619883248667 0x154c5a4c5290af5) (w 0x1e403487069697 0x2d3e1cc856a969b 0x1d2259dcb3b0ec9 0xdf25a8c77f01da)) (q (w 0x2d4e3d087cf0616 0x188a5aac1ff0f09 0x1e1248ac2cf122a 0x11ac2f04b5780f2) (w 0x11c4ec4b598a72 0x56a4ecc1f103de 0x2bac4ec4b5b8356 0x2d7e0d58b5d858e)))) (q (q (q (w 0x2d8622d840507f1 0x17842ee840f0b71 0x2d962aa81ee96c7 0x8236ec6dd0b8d) (w 0x2834190431d863a 0x1e34185878696cf 0x246648c85b896d3 0x6d41b585550a99)) (q (w 0x2dae42785df0bba 0x7342a685550369 0x2dac17f840f0bc2 0x15142aa8afc96d7) (w 0x2db62f388ee95fb 0x1e822dbc9190b6d 0x1d3a48cc3970746 0x16025b7c47108e6))) (q (q (w 0x11cc39c4b718486 0xfc41914b738ef2 0x1c44108815a96eb 0xfa61f4830096ef) (w 0x2de617d82ff088d 0x2dbc3a0847f0f7d 0x247648e87a296f7 0x1f6c5bec59b0fad)) (q (w 0x1c642cd871496ff 0x2e0e0e4815a9703 0xb1a5c2c5a70bb9 0xdac2a64b878392) (w 0x7ca5c4c5df0bba 0x16644e34b8b9122 0x1b265bd86c8938f 0x2e3626184c507e9)))))) (q (q (q (q (q (w 0x56c5c7c17115a9 0x2e460d581b10012 0x2045c9c07d0011 0xc025c8cb9103e2) (w 0x56a1dec3bd0786 0x2e5610c83c38426 0x17344cfc33d133d 0xf42556caad172f)) (q (w 0x7ba1e7c3cf05f6 0xf462f381cd03a2 0x6da5ccc39509ad 0x159a5cdc1f30092) (w 0x2e7e0ff8b9d8a22 0x280617e82431401 0x15f248bc551122d 0x4325d0c51f0aa2))) (q (q (w 0x154429a4ba3809e 0xc0229ac57f0b06 0x41c2314ba5878a 0x2ea60278114974f) (w 0x17a25d5c8250acd 0x179c1c24bad8aae 0x154c2c043838706 0x154c2ab8532870b)) (q (w 0x2ec605b8266975f 0x22e25d9c2770b1e 0x83c17748b98ab2 0x7ba5dac15b041f) (w 0x12544a04bb78092 0x2edc0f94bb985fe 0x1041b78060976f 0x2eee094812f0bc2)))) (q (q (q (w 0x2d325dec2fb07b9 0x7ca5dfc3b5078e 0x153a5e0c19d0332 0x14ac46e454f85f6) (w 0x13bc0b9815a9787 0x2f1e2ac85e8978b 0x15a240dc81b100d 0x1b1c23589139226)) (q (w 0x27ae1ca880d13d6 0x28125e4c04500c5 0x122442c4a058442 0x8ec2cc82789797) (w 0x47415c85d70172 0xb4c3088653111a 0x4762da83008173 0x2d8213cc4271255))) (q (q (w 0x15444d645b5816a 0x24a626689288c23 0x268a4c0c1411301 0x154445a49a38976) (w 0x24c62668930916b 0x2d2a4d6c4cd15e5 0x15645744af38762 0x2c762ab8b1c95d3)) (q (w 0x26ba4f1c4bb13c5 0x12ec42049af8982 0x2a5e19b8a969083 0x1bda5a5c4b5106d) (w 0x133454344b98972 0x215e26688568def 0x2f0a0c0c5570301 0xbec37c4a8782aa))))) (q (q (q (q (w 0x22be26088ae8df3 0xcba434c4af10d1 0x12cc4f5432f8996 0x23c001809093d7) (w 0x2462a98930811f 0x2e62498c4b71525 0x155c42b4a938966 0x1be626586f890af)) (q (w 0x1fba55fc4cd157d 0x182403d4b61859a 0x11741a7407b8be6 0x16f42c94609809e) (w 0x140864b99924a 0x71c4394bc38006 0x7c27e8ae6979b 0x1e9c1cb871889fb))) (q (q (w 0x1bf41cb873c979f 0x2edc0e681b697a3 0xc2c27c4bd383de 0x2f5e1ea832297ab) (w 0x2f6613380050309 0x232a5edc5550ead 0x2f762aa817b02de 0x2e5a5efcb9b03dd)) (q (w 0x6b40044be182f6 0x95412f896c97c7 0x2f865f0828c92db 0x2762451c8a313b1) (w 0x283429b4be5809a 0x24b427445378a12 0xc2c3cf48e791ce 0x1476504851c941b)))) (q (q (q (w 0x1e6a504c1790011 0x225f3c70d0732 0x9dc1444be9810e 0x14325f6c5cd17d7) (w 0x166c3d94b6796ce 0x2fc6238879497df 0x11925f9c5991005 0xdbc0314bf58986)) (q (w 0x2fe6042809e97ef 0x233c372c6e50589 0x15142f04bfb82b2 0x15142db8a5497fb) (w 0x2ffe0e682c28b6f 0xbc2600c49b1271 0x156c4534c03828e 0x301e0bd8536980b))) (q (q (w 0x1f72604c25102b5 0xbba605c7e10b36 0x196a0f3c8cf03ce 0x854177465b90a6) (w 0xb1c027810e981b 0x14442e24c0f95d6 0x304e26584689823 0x17ea60ac3ed0b21)) (q (w 0x17ea074c0eb01d2 0x41c2324c17818e 0x56c6048bfa9833 0x307641780089837) (w 0x87c0f84c1f91a2 0x9441604c218aaa 0x2e4610b8b908583 0x308e11082271811))))))) (q (q (q (q (q (q (w 0x5d4612cc090511 0x30a653a8674984f 0x8ca44ac89502b5 0x16d42ef4c2b8276) (w 0xcc449645b58cba 0x2a442dc492d883e 0x303a548cb8916c6 0x6c146445d88ba)) (q (w 0x97412885ba985b 0xb0608182c08b77 0x30be54881d116c5 0x30b41438bc11811) (w 0x5dc6044bc182f2 0xa32618c289051a 0x30d66048c33832a 0x175a374c6e914dd))) (q (q (w 0x1b9c4e3c44f138e 0x30de41b880d0d36 0x2aba61cc38d06f5 0x13242f44c3b8a56) (w 0x30fe26685e8987b 0x6d2453c557114d 0xdf2620c1cd0ab2 0x2012621c8370d06)) (q (w 0x311e3f48c458d46 0x1e62624c16f0519 0xf2a625c4c9099a 0xf2e2be85810a86) (w 0x2104626c0ed0e81 0x15dc2e64c4f8266 0x28c22bbc2ef0bba 0x29342bb4c518a3e)))) (q (q (q (w 0x15de177822311ea 0x1d1a515c50f1455 0x169c2e64a4d81da 0x31561df830098a7) (w 0x1c92626c0fb1899 0x18262bc0d90192 0x18609781290082 0x316638f80cb0ee9)) (q (w 0x315c38e80cb0ec1 0x78441c884098af 0x3176301884098b7 0x316a62fc0690e21) (w 0x2c9c3114c5b80d2 0x1db40b287d0964f 0x318e1dc838498c3 0xfb44a9892d08c5))) (q (q (w 0x1e41be4c658992 0xdc5854c678616 0x13aa634c1e303be 0x171442484f70b32) (w 0x13ae3fb85ff0d66 0xbaa27bc25713f1 0xa541744c6b83fe 0x31be613828c98db)) (q (w 0x278a638c0790f35 0x17425146998d32 0x1f32639c129024a 0x1e4263ac37b0616) (w 0x1f3237fc91f0dfe 0x78c3b48c7782ca 0x31ee24d83dc98f3 0x28404e819b0461))))) (q (q (q (q (w 0x270614b89c098fb 0x56c60481e7050d 0x79e177820f042a 0x20c263fc21b05e5) (w 0xc2c1bd4c81835e 0x74c0e880a09907 0x321e235812a990b 0x322607d80690265)) (q (w 0xba2645c4770ce5 0xb5c4db4c8d854e 0x7cc040884285af 0xdc0d449b7976e) (w 0x324610b815a991f 0x11dc33a4c938422 0x323c0f14c9588f6 0x11ec6454c8f83be))) (q (q (w 0x325e0bf828c9917 0x2264cc1930a39 0x3c0b64c9b8216 0x5aa007c1df03c2) (w 0x17042ea416b8022 0x18ac00745c18ace 0x3024143400f8bea 0x327e12f8288993b)) (q (w 0x1cfa650c08703e1 0x1e40994ca388fe 0x329e04488ee994b 0x224654c17903e5) (w 0x32b609a80a29957 0x32be03f834b070d 0x17aa361c1c50d85 0x147c2e64cb181ee)))) (q (q (q (w 0x14fe30f853e9967 0x188a65ac0ed0e7d 0x12d44e94aa39546 0x32de2638ae493a7) (w 0x2d3a65cc4cb0bd1 0x24941fa4cbb8416 0xe5c4d549258b2e 0x32fe0ca8186997b)) (q (w 0x271a660c4330485 0x2aea4e3c88d115a 0x1940f94abb80ca 0x33162aa85e89987) (w 0x7ba574cb9b15d1 0x2b0433a4b9b82ba 0x332606a85ea998f 0x1954665c86509a9))) (q (q (w 0xb4c076847f0572 0xce44f744b5896a 0x135a666c5450bc2 0x1804432856916b2) (w 0x30a2332c6650cce 0x6c5734b598736 0x30a629384ee95cf 0x16920d3c635034d)) (q (w 0x18ac2fa43ff87fe 0x333e2a18a3a8b4b 0x2dc2668c4c308c5 0x6f442f4cd38a52) (w 0x335e206812e99ab 0x336627484350779 0x26ba66dc5a70bbd 0x5745e94cdd8c3a)))))) (q (q (q (q (q (w 0x234c1b5830099bf 0x57c1414ce18afe 0x3cc658415f8532 0x3322671c5f51963) (w 0x126c49e4cc9819e 0x16c447b449b89d2 0x161c1ff858a99cb 0x17f431386d709da)) (q (w 0x167c2c343ff8bea 0x13b6358815309da 0x162e039806d0bf1 0x98a313c1a303bd) (w 0x16b42ef4263816e 0xf1e1e389bc8d63 0x33824dec14715c1 0x162c0a94ae18812))) (q (q (w 0x11c407d89c699c3 0x28ca441c0fb1106 0x271e2bf85810a8e 0x271c519c3bf1749) (w 0x2bde57b828c974b 0x339e175865f1002 0xdda4b2c96503e1 0x19d41a383070726)) (q (w 0x16c05043078cfa 0x2e5c13b8aac8cfb 0x33ae49082b899d3 0x3ec175865f0ca2) (w 0x33be1c6881699db 0xbb2678c2550511 0x11ac4ad4cf393fe 0x314c19e8a6099eb)))) (q (q (q (w 0x336c19e89ee94c3 0xcf42994cf798a6 0x27e2521ca4319f3 0xf142c049f984aa) (w 0x7fc50d45218a42 0x33f603c884099f7 0x1b1628886c51739 0x336267fc15d0519)) (q (w 0x166c3a74cd98286 0xa5c1744d018e96 0x341614b87369a07 0x1dba683c0d90ec5) (w 0x11c43de4d0981b2 0x2e643eb4d0b8fc6 0x343e06c87689a1b 0x1622688c1fd11f1))) (q (q (w 0x6ac6044d1387b6 0x34561448c49058e 0x2f0268bc13301ce 0x15fc2c0817907a2) (w 0x11c43dd838d0012 0x1a8c26a883f09b2 0x23444638d170fd2 0x6840ae81dc9783)) (q (w 0x4cc07382c7051a 0x188c0eec63d1056 0x1d5c68cc1fd1a2f 0x7ca5e0cbc11a37) (w 0x1a43ab88c71412 0x10542678bc100ca 0x41c68a4a0991a2 0x5e44314bc19a36))))) (q (q (q (q (w 0x2d343ab81f303e2 0x28242658bc100ca 0x772504c78f11a2 0x6c450a4bc183fa) (w 0x34564178009142b 0x1d5c68dc0691a31 0x234450487951a2a 0x345650a8c1e9413)) (q (w 0x1a43ab81f71a2d 0x28265048d150eae 0x2268acc090589 0xa5c3b44d1d8212) (w 0x34407585f89a3f 0x3f2690c13301ae 0x1f5a07ec5f30c1e 0x348e144860f84ba))) (q (q (w 0x348a692c5f9159d 0x1354352888d14de 0x29be3a3847f05ba 0x22aa693c1cd058d) (w 0xc16182897f0726 0x22ae3ec8a6f0fb5 0x1d5a537c6031695 0x1940ae81db03e6)) (q (w 0x132c3854d2983ee 0x188a695c069169a 0x27643ab4aff95fe 0x13641d08c949a5b) (w 0x81c1764d2f89aa 0xb8632d82e09a63 0x1d1a32dc0871209 0x1e43cf4d3388fe)))) (q (q (q (w 0x256a69bc7571a6b 0x20bc4314d398d92 0x34cc4ad486391a2 0x2e961128ba49a67) (w 0x7d2699cd330fb5 0x18d40d44d3b8112 0x2f4426c46358bf2 0x11fc5e784d897a3)) (q (w 0x2bb25e8c4d517a2 0x24643884d3d8c3a 0x34fe23f87da9233 0xa325c3cb8705dd) (w 0x22443ab4d418332 0x132c40a8bd09123 0x2f460a081371a72 0x1f62293c5270a15))) (q (q (w 0x4841624d43852e 0x343c50487109a8b 0x1f0c5e88d33026a 0x14ac11585809413) (w 0x8440f84bd18772 0x2adc38e4d338356 0x248c390471d91e2 0x5bc0f948f191e2)) (q (w 0x7fc3f74923842e 0x1b3c6898714956f 0x35262d387d69a8f 0x16226a5c4cb0f71) (w 0x169c4dd4d4d87ae 0x314c61489ba9a9f 0x10dc26584cd0b4e 0x354606c87649853))))))))) (q (q (q (q (q (q (q (q (w 0x47c0ea85391755 0x634170411f858e 0x20cc0ef826f1757 0x188c3f786690c7a) (w 0x173c156811f0342 0x27c208fc1bb022e 0x15aa579c54515e6 0x346c3864825904a)) (q (w 0x6541c24d1b8f16 0x177c2a285cb1812 0x11ac1c687bb0bc2 0x1ab426a84d9107e) (w 0x1c2c69581fd03ba 0x351a1c2c4cb0f12 0x351e40b89850746 0x1c4a08fc11f1456))) (q (q (w 0x47c0ee8a2b80d2 0x354e03481e2823f 0x188c31e811f0e0a 0x2bcc3ab82350dfe) (w 0x18f46a98712823f 0x1d5c37f86231a8e 0x2bcc677858095e7 0x6640ca85cd0b32)) (q (w 0x5741c2811f1812 0x4d43ab85e7051a 0x1d5c68d825d0476 0x343c2f38a09026a) (w 0x1d2a08fcd0f0512 0x261423986cf1a26 0x2bce2cc838592b6 0x17742ef85490949)))) (q (q (q (w 0xe1626583850b32 0x30c45e88af3172d 0x97411d85e71812 0x282421b8385051a) (w 0x1f0c12e823b0bce 0x343c08f814f1a96 0xc0208fcd0f0512 0xe8c3764385951a)) (q (w 0x33be0b2888495e7 0x1eb2518c1951461 0x33243124d13899a 0x3742f7860c9a37) (w 0x47e08f8d1281bb 0x21942e3890309a9 0x183633186670fee 0xa9414f82d902a5))) (q (q (w 0x198e0ff883305d6 0x1cc0368d4d0e29 0x2b24567490380d2 0x240c0ee813301ae) (w 0x204c2e1829f065a 0x11ac23785df0b32 0x205c41587f70da2 0x77631186f312b6)) (q (w 0x1f62481c98902b5 0x1e3c3ab87b903ba 0x1a241d341dd826a 0xcb433982f90cc6) (w 0x11f42ef85990b86 0x19a43fb846b08f2 0x188c379895b102e 0x344e35487468cc7))))) (q (q (q (q (w 0x9740ee8d479a96 0x179c504823b1a1e 0x1d5a08fc4cb023e 0xa2468741dd8cc6) (w 0x199a08fc7c3023e 0x353668886639996 0x47e266811f0f59 0x15f2372c6e50585)) (q (w 0x354e2f3852b0456 0x355620a811f099d 0x1c026a9cccf1aa5 0x119a6abc717052e) (w 0x178432e8d27141e 0x124c08385df058a 0x26e430c4a0f95a2 0xe5433288329373))) (q (q (w 0x14b42c04d5983fe 0x177c32e84669ab7 0x293e2878a4e8cbb 0x280a6aec9f30b01) (w 0x24342338a0380a2 0x41c2ef8cdb0bc2 0x28ea6afcad10926 0x7fc4c74d618a92)) (q (w 0x29144818008931f 0x240e46884570216 0x2e24247890d08cd 0x262400480510a9a) (w 0xb1412e825102b6 0x35844688903058e 0x354c0ad4467882a 0x1514372890384a2)))) (q (q (q (w 0x123c51d490d88ce 0x24346b0c5e11aa7 0x343c4688d5f029e 0x179c5048415099e) (w 0x333c2be490d823e 0x9746938b62999f 0x27a6afc2c502b6 0xf240048023185a)) (q (w 0x74441885b905fa 0x7345fe81d30a92 0x17842ef88d102b2 0xa3461380088793) (w 0x234422b810b0792 0x222c1e2809e8793 0x197411580430092 0xa454881b500a2))) (q (q (w 0x9445b18d5f1a4e 0xf2416382c504ba 0x53c08f85e71412 0x179c504890d141e) (w 0x357a024cd0f1aaa 0x1bb43c443c982aa 0x12a454944578f2a 0x1aa439e44a9931e)) (q (w 0x10c4267490d9896 0x1f8423887ba931f 0x1c64238870a9413 0x263c26487ac9aab) (w 0x23124c7c049023e 0x20ac0994d638826 0x359e37a88d69acb 0x1eea6b4c047021d)))))) (q (q (q (q (q (w 0x20ca6b5c74901de 0x174a433ca9310ce 0x135c1c6857f0a72 0x174e2f386a30dce) (w 0x18f446b827f03c5 0x35326b6c1fd0cd2 0x1e143d2870708e2 0x35be62587a70ebe)) (q (w 0x1c2a6b8c673159d 0x1c2a6b9c39712ea 0x135c3568d6d0dda 0x1c626b9c7691ae6) (w 0x35cc3f1876f1a9a 0xe5c3764d4d969a 0x35ce3ca87890e0a 0x11c43de89c10ec5))) (q (q (w 0x27043b74d7583fa 0x35540fe8d750fc6 0x35366b78d731a9a 0x1c346b7cd6d0c45) (w 0x2d346a6878b0eca 0x2d346b74d4d899e 0x13243c387610e12 0x204439f47619a9a)) (q (w 0x1e1e3c387b3110e 0x1f0c3c384c91a71 0x47c4c78761026a 0x1eb23b0c7570092) (w 0x35b455c47878092 0x2eaa443c711072e 0x7840f1826f037e 0x19a431e88d705d6)))) (q (q (q (w 0xe5c0fe84d70d5a 0x6fc1704bab8e02 0x1c1c37a8d109a9b 0x1bd63af87850f4a) (w 0x173c15688871755 0x32f43824887822e 0x1bd45a68757110e 0x27043ec48878eae)) (q (w 0x35325d5c71103fa 0xbac0f082a5053e 0x32f6334863d11ae 0xde25d5cbab0ed1) (w 0x20ac099844d10d6 0x1e2438283970c46 0x283c37a88871756 0x263c3ab814f169a))) (q (q (w 0x1bd63e18761023e 0x31a231bc6370cbd 0x33c06a827f0c7a 0x21ae1ca84d70d5a) (w 0x178409985391371 0xbac435846b0236 0x356433282910526 0x21ae0ff839500f2)) (q (w 0xefe2bf83bf0949 0x29542a282250b62 0x1eb2443c5e717fa 0x18dc17649b98862) (w 0x11f423c86748c6f 0xa5c435874c941f 0x25c4576486b9ab2 0x21ac3b1873712e3))))) (q (q (q (q (w 0x2542435c079072a 0x35ac3dd813308e6 0xefa5d5c0790e92 0x29542a28bfd081e) (w 0x43a1dfc2250bce 0x35360da82c715d6 0x198c2fa82d505d1 0xe4c5f94d598bd6)) (q (w 0x17ec2358a0f0bbe 0x3546a680331ab2 0x18dc0fc81fb019e 0x1e43a387d9052e) (w 0x1da426483bf0eae 0x1d5c264886b1756 0xa5c4e9486b8f1e 0x1e7c43587c29757))) (q (q (w 0x1bd409a89b90f5a 0x126024811f0ec2 0x283a37acaf90519 0x1fa42fe86a312fe) (w 0x46c31b8133054a 0x1d8603c82d505b2 0x3ac00885fb141d 0x4cc0f1897f0152)) (q (w 0x199c3f4880110ca 0x1e43b082eb0cbe 0x1fa4351897e8ec3 0x46c56781330ce6) (w 0x11e423e807905aa 0x2d3468c87068237 0x2f042388ab888fb 0x1f8c38b87bd072e)))) (q (q (q (w 0x2be65a68d169573 0x2f060d0815d03c9 0x974418866d0fea 0x2e0440685d28feb) (w 0x1d640fe87190fea 0x1d5c5a68af903ee 0x174c68c8d548ba7 0x2ae43ab8b4d0992)) (q (w 0x1d5c5a684c908fa 0x11f468c870c88fb 0x23fa23ec757169a 0x11ac2ef828904a2) (w 0x32f22e9ca5f12b6 0x174c3e147f583fa 0x1e1c4c7804908fa 0xe5c40b447d823e))) (q (q (w 0x11f43c587850e0a 0x256c3cd447d823e 0x1d322e9c4c90d92 0x1ba255cc7bd1a7a) (w 0x1f1c3e5874305ba 0x1e455c8a5f12b6 0x174e2e984c90d92 0x1f1e09a890d0f35)) (q (w 0x7fc3dd8a8d0849 0x256c23587410ec2 0x4c62147618992 0x3e422686750bf6) (w 0x2194099897f0152 0x11b431188371056 0x1e44ad876108de 0x1d0c69e87b48ec3))))))) (q (q (q (q (q (q (w 0x132403c87d90ec2 0x232414647618eae 0x1f1a464c5e70456 0x1d5c08f85d30ec2) (w 0x4d40248787131e 0x1f6a024c78f08fa 0x11c43ed411f859e 0x174e166874688fb)) (q (w 0x1d863d389870e79 0x188a3c3cd0f0f59 0x1243be47c78dea 0x13541c98a0e931f) (w 0x180c4328a69100a 0xb640c6864e94d3 0xbac17681e305aa 0x256a55cc63b0cce))) (q (q (w 0x2fce0348af99aaa 0x2be40fe811f19cd 0x310e265875717e6 0x1b4459382af0b11) (w 0xf6c14686f302ba 0x336c2ef87150b32 0x8ec15e471599da 0x11ac38a81d90512)) (q (w 0x1a469580fb12b6 0x33dc3eb47158eae 0x33b60fe8710997b 0x310c38a8d178f8e) (w 0x263c3c387ad0eae 0x346611d86f08e2b 0x1d0416680ed0512 0x4d469ecd130996)))) (q (q (q (w 0x1c564c787870e2a 0x339c1678bcf102d 0x331c0994ce7969a 0x11dc23d80d70726) (w 0x20dc4ad88170c06 0x7f43838719198f 0x1d3a673cb4d19ce 0x180c09980ed198e)) (q (w 0x1d863b08079106e 0x339e3ab8ce7026a 0x177a6a6cb4d0f8d 0x1d6421f83cb0b96) (w 0x53c2498d4d03ee 0x339c3ab84cf0bce 0x1eb43c3898f0e2a 0x339e52681328797))) (q (q (w 0x34d46acc8370c06 0x1c541e581351ae7 0x1cf21e5c98f0eae 0x1f0a38ac79901e2) (w 0x67411743cb8796 0x35de5b9895a9aeb 0x1354152846d10e5 0x1a8c1d0839d11ae)) (q (w 0x21043f48c470cbe 0xb2c3f187bf0e32 0x34ba1cec2cf0592 0x4cc38587bf1582) (w 0x199c3f488651366 0xe7417580d70cbe 0xe7657c8bf303fa 0x4d4439cb7b12b5))))) (q (q (q (q (w 0x322438848d7873a 0xa340ae8c6895f3 0xa9406b80d10c7a 0x16643ec88130c46) (w 0x11ac3f782c90bbe 0xb245674b7b92b6 0x26cc0ec858b1546 0x3ec41b80d10c06)) (q (w 0x2dee5bd81fd0e16 0x27fa5f9c32907c5 0x26cc17689ff8b16 0x180c33482c90596) (w 0x20dc31187ef01a2 0x35e61728aa29a5f 0x235c5bd81351a8d 0x1e1c3d68757131e))) (q (q (w 0x210246bc4cb0796 0x286c551860303b2 0x263e07d82cf106e 0x1ab246bc8d70f85) (w 0x1c0c1cb88050dea 0x1e444b8739026a 0x34864158d20912f 0x135414f86ad159e)) (q (w 0x4d439c847f1022 0x1e444b81fd0e06 0x20143fa86ac9023 0x1c0c0a78397022e) (w 0x19fc61c414f80f2 0x146c35185810616 0x172426a86b90a1e 0xb54172811b0be2)))) (q (q (q (w 0x29a437083050bce 0x7e40ff81f700f2 0x3484356411b83f6 0x2b3c2fe8a0f09aa) (w 0x1dfc08d82e9053e 0x2bdc0ff81f903f6 0x1ce453486670c76 0xc14408814f026a)) (q (w 0x1eb43c0877300f2 0x53e6588ac68237 0x20ac14f85f18266 0x19fe31189d301ae) (w 0x1e1c46b8ced1a99 0xac457f46b98eae 0x1e4370ca6f0266 0x1fd63f782cd0e7a))) (q (q (w 0xc143a384791ae1 0x201414f83570f3e 0x197c35182e909aa 0x34d43ec8ce70fd2) (w 0x1ae409a87f50ba6 0x1243d687570236 0x1f0c46b83cb0f0e 0x29bc67e411b8f1e)) (q (w 0x34443f589b28797 0x1d7c3d28c4b0e0e 0x20122e9c4cd169a 0xe5c3b18d6d0d5a) (w 0x1ae407d856e8d73 0x15bc1e5870a8adf 0x13345a684c90ba6 0x18643ff8af68797)))))) (q (q (q (q (q (w 0x1c1c4d981fd0adf 0x174e2668b4d1896 0x201235cc397188d 0x7823fac39710ca) (w 0x18ec408c2eb0562 0x1ae409987f50cce 0xf2c2e9871103fa 0x13345a6877d0862)) (q (w 0x1f0c08d80490eae 0xbac0ec82ba8797 0x11cc66586670caa 0x312c38a873d059a) (w 0x174e26484cd00f2 0x13242e98a6f189d 0x11b433945d38eae 0x19ce4bf84d508de))) (q (q (w 0x46c02485d30ef9 0x1e3c3e183cb026a 0x46e06c87ac8093 0xb1a1e5cd070f51) (w 0x39c2e9c28d1782 0x1da40348d6e8d73 0x7f43e347158e22 0x1d5c38a87f580d2)) (q (w 0x180c57647158e22 0x19f6112867c912f 0x170c19689630ce9 0x11bc23685df0b32) (w 0x256c40b87f708d6 0x35c09980f90de6 0x114246bc6231056 0x26144d588ad06a6)))) (q (q (q (w 0x2b24099496388de 0x29be5e8815a941f 0x944556817f0011 0x2344144828d14be) (w 0x33fc5934ac98206 0x2bde0ff82c70342 0x1eec57fc9750fc1 0x19f46124af795ee)) (q (w 0x179c56483b917a2 0x2f4433e8d149593 0x179c5648af70772 0x272564c4cb00ca) (w 0x31bc02d8a3b075a 0x6bc1634af78046 0x2b2656487569783 0x2457bc08315ed))) (q (q (w 0x174a61cc8d10206 0x2b2461c86230c7a 0x234443645d38eae 0x31f41d989ee90db) (w 0x2f4433e815a9593 0x4ac56485e70772 0x2402a807f035e 0x21b416282c704a2)) (q (w 0x174e46885d315ee 0x12438a878710e6 0x321463e467d8996 0x1a8c2f08805071a) (w 0x21b6235855f101a 0x43c020807f12b6 0x29ba564c8d10996 0x11ac5228835110e))))) (q (q (q (q (w 0x179c4ad8ac9110f 0x2fda537c4cb0092 0x17844368d270086 0x7fc3e38065058e) (w 0x21b64ad846b0eae 0x179c436888712b5 0x19f453784cb0092 0x1e1c38a80490ba6)) (q (w 0x20c0bf831c8ba7 0xe3404e431d8046 0x8c0728123102e 0x20ac09980650012) (w 0x272091c0e70c46 0x40c091467d80b6 0x16c095412381fe 0x110405f8c270946))) (q (q (w 0x21b601180e5051a 0x12c2443c89b058d 0x1fc04e838d190e 0x56c014800900aa) (w 0x292c468886d110e 0x12c6265880d0d46 0x1eca436cacf19e5 0x132c25887a91316)) (q (w 0xee404e44b18246 0x2402a807f1522 0xa44c4825d04b6 0x12c46af83c9058a) (w 0x43a091c1231496 0x22aa258c003000a 0x1c543c385d30246 0x1aa439f489b8092)))) (q (q (q (w 0x10344624a6f8f52 0x7743de4ac981ca 0x48c68980930e82 0x1242e9889b0996) (w 0x26a091c7870e2a 0x56c163805b0392 0x292c0118989185a 0x174e0858d1c83bb)) (q (w 0x492091c1230f3d 0x2238ac2c70396 0x282c004489b8176 0x180c09980a901ae) (w 0x9bc155863b0c9a 0x1e431b881d03c2 0x2a1c3ac42ab84f6 0x345a326c2ab03ee))) (q (q (w 0x48c3c3875700f2 0x7dc46d82c6903b 0x2f040ad80290f8e 0x1e446881dd0012) (w 0x41c3c3881d1496 0xdcc26787570092 0x2f3c62341dd8246 0x5c564481d86e6)) (q (w 0x1932505c289051a 0x179c0d7815b0312 0xb1c0d0828904a2 0xdcc26785bf1936) (w 0x333a326c0090eae 0xaac0fb87590a56 0x1d5c06f85e70312 0x221a155c8d10b7e)))))))) (q (q (q (q (q (q (q (w 0x684155488791a2 0xa244438c09058e 0x133c06f8c9b0c9a 0x282c468812306e6) (w 0xaae02481dd0f0e 0x2aba326c8d11935 0xa446d8887833a 0x2416381af02b6)) (q (w 0xa24128825d11a2 0xdcc2678a0b0c9a 0x119c69389029497 0x193452582891ac2) (w 0x133c0248a0b0556 0x1e1c0ee812306e6 0x124505864c8557 0x1e1c15588aa88cf))) (q (q (w 0xb4072464d83ba 0x1974245888b118a 0xb1c6af81b500a2 0x193414482510792) (w 0x133c02482ab08ce 0x1e1c0ee812306e6 0x1408a402d8f5a 0x1a2c1d341238006)) (q (w 0xaae23589aa83bb 0x128c1af80530011 0x724092812b017e 0x16c04e80a10046) (w 0x2ec09243c994ca 0xf2602d84cb0792 0xc02155c2ab024d 0xecc1d682ab017e)))) (q (q (q (w 0xaae02d83c9071a 0x28ea1d9ca6518f9 0x2f409283c980ba 0x28ec25085de88cf) (w 0xf24093464d8b66 0x2bcc3bb43c98176 0x310c3c1877f0e06 0x2bc5d4465d8996)) (q (w 0x299c146468b86e2 0x28ec1d585470af6 0x22ae26581230bce 0x23164b48c33045d) (w 0x2642481c0b30511 0x28ec17d83ab118a 0x2ea4091865d1156 0x132c4818115008e))) (q (q (w 0x321467a83709157 0x28ea462ca3b075a 0x282e63e8969875a 0x2f44c889c9025d) (w 0x2f4404e815b0056 0x22ac4628a0b0772 0x4545d48041008e 0x1242f381231206)) (q (w 0x22ae2658787005a 0x1c0c462c0690f8d 0xeac4e381f71886 0x1d5c2f38a3b05fe) (w 0x35d42bd49c78cba 0x4aa2bdc5e70afe 0xeac2bd836b06de 0x15ee32e89c71476))))) (q (q (q (q (w 0x56a32ec0bb18e5 0x19741d98bd108ce 0x28ec17f83ad00ba 0x132c455857b0556) (w 0x1e1c01680490bce 0x123405f81268557 0xece05e80e4875b 0x2d0a155c2ab0f3d)) (q (w 0x15ee51d84678942 0x240c0ad8c290dbd 0x1b7e05e8bba8cbb 0xa34133819918a5) (w 0x392455c15b0512 0x2ec0ad828d032e 0x128436f89c79156 0x22aa36fc57b1476))) (q (q (w 0x128432e83c98792 0x1b7c2bd864d1476 0x1c1c0fe8d4c8cbb 0x262432483c88dbf) (w 0x15ec36f864d02b6 0xaac32e84cf0926 0x1e1c01687570092 0x39c2b781328557)) (q (w 0x207466387028793 0x39c1e4813303fa 0x17c095465d80f2 0x1d5c51d865d0922) (w 0x8c616809a80bf 0x4041e4800903ee 0x4aa080c05b020a 0x1e40808a3b0922)))) (q (q (q (w 0x17e02f805b0eae 0xa340ad80170765 0x226c09441019312 0x28ec248812b00b2) (w 0x16602f81010c92 0x1642bd864d138d 0x1e1c1558373099e 0x16601687ad0092)) (q (w 0x1d843c189870e71 0x17e3ab88730996 0x132c69e8d770eed 0xaae2478a8c8203) (w 0x2ae40ff877f1476 0x1dcc39c807914d2 0x1d5c13d85bf01be 0x17c08084cf1ae6))) (q (q (w 0x1eb43ab80590f0e 0x18341764059805a 0x1e0c4ba877680bf 0x1ef44c587e28203) (w 0x286c69787be8767 0x1a3c5f98c8a8793 0x170c2fa81530b36 0x11dc14f86950db6)) (q (w 0x2d2c40688170a1e 0xb3c631895b13a6 0x35e2248c7bf0f76 0x143c4d985c903b2) (w 0x203463186030db6 0x25d407d87e11696 0x7fc0fc81fb0922 0xe741d983c903ee)))))) (q (q (q (q (q (w 0x31a21cec4cb0202 0xa94146815d0c72 0x1d5c3f7805f053e 0x235a02fc0d101ae) (w 0x56c1348acf0b16 0xee4464857f0a8a 0x7fc0fe877f0e06 0x1e04068805f03ee)) (q (w 0xe7426585e70eee 0x654051405f8eae 0x321413b815b0052 0x177c2f08289051a) (w 0x180c1c689b300ca 0x256c5a5881708d6 0xe7402f8b7b1a96 0x1eb43ab80490996))) (q (q (w 0x12601680590f0e 0x1e7c03c86e10fdd 0x1004337405f8eae 0x205c4ad8813071e) (w 0xb3416782e5060a 0x19fa182c0790892 0x17c3cf830500f2 0x124267877d0fb2)) (q (w 0x1d5c01687ad00b2 0x126266879e805b 0xde40b28329061d 0x68401e81e506fa) (w 0xb5c16380fd0cf2 0x39c156841505ba 0x26ac226837880b3 0xc1626487b880bf)))) (q (q (q (w 0x283a187c4310059 0xe765a580d50c06 0xefa187c30f0fb1 0x18da1d9c5e7199a) (w 0x6d21dfc29700f2 0x21ac08b80fd0066 0x16416387bf0766 0x1a0c31e813301ce)) (q (w 0x188c06780d50c06 0x1e415689d31696 0x1c2c26487630eae 0x7ec0ff87bb03fa) (w 0x1d8c14b83bf03ee 0x16fc3ab80490992 0x18da02cc02d061e 0xece3ab80791a3e))) (q (q (w 0x1714139898b05c1 0x146c66486b685c3 0x6840f2816505c2 0x25fc07380f9058e) (w 0x18f436d8aed0266 0x188c406860310ca 0xb8603c82ad1696 0xb821dfca4f0b89)) (q (w 0x7fc0fc81fb05ca 0xb402480590766 0x17a02cc30f0eae 0x1a0c36d8133077e) (w 0x179c5a5880d0c3a 0x16602c876880bf 0xc3c02c8bab0ed1 0x18f435c813280b3))))) (q (q (q (q (w 0x1e45a586230c06 0xb402480590eae 0x180c06a85f080b3 0xb2403c8b4b0dc2) (w 0x17d414982ec85c3 0x188c3348cc9158e 0xa446648ac68767 0x33f4099875b01f2)) (q (w 0x2d2c3f789d30c06 0xb844e943bf80f2 0x1ddc6258763052e 0x1b41ce42e18992) (w 0xb244e083b3159e 0x13343b9875f0596 0x9cc02f43b385c2 0x7dc0ff8acf0efe))) (q (q (w 0x1d6c14b89c1073a 0x19cc436405f80f2 0xb243f4865f0d46 0xecc02f8cfd0596) (w 0x2eac3af405f85c2 0x1334170805f077e 0x19cc567405f8eae 0x15bc67e87e90d46)) (q (w 0xb24024807919fa 0xc3c02f83050efa 0xb863ab802d00b2 0x33f430a865319d5) (w 0xb843be80fb0092 0xc3c02f8757060a 0xb63e1802d00b2 0x318a02cc1ff1381)))) (q (q (q (w 0x4aa02fc22b0a5a 0x91437842e18d16 0xe761c984d2861f 0x2f521d9c1ff0fa9) (w 0xe543ea43bf82ca 0x1d32226c79f0793 0xa5c3d244919a0a 0x65c36544d38ebe)) (q (w 0x1f6c23887b88a5b 0x164413185928adf 0x17c62d58cb28af7 0x1732016c02d0f1d) (w 0xf6411b460d8b56 0x19265a68c788c6f 0x344c3dc84c90235 0x1f0c016896b0ed2))) (q (q (w 0x197607681328c9b 0x1df2339ccfd0f3d 0x1e432e467995f2 0x19763be879f0e8e) (w 0x1ddc3cc8079189d 0x1f5460887d88cff 0x30443c0468b8f9a 0x197235bc77b0efe)) (q (w 0x197609b86231056 0xbc235ccb4d1109 0x197601687570cba 0x1c42365c1591711) (w 0x19fa36fc7d50402 0x21043c146e195da 0x207655082ee8ec3 0x21ae0ab81590465))))))) (q (q (q (q (q (q (w 0x1dca436c1411325 0x944372487380f2 0x193417782231542 0x18ea32ec65d005a) (w 0xa340ae81e314ae 0x2d3448c82ef03ee 0x19343ab82f10282 0x19763e1865d005a)) (q (w 0x313c370c6e10e71 0x11ac48988349137 0x1fa430086a309ae 0x12d439e48ab8c32) (w 0x32d43ba48c98f4e 0x244e0a082f491af 0x15fa4c3c6790f71 0x180c4c3498b8756))) (q (q (w 0x16bc5c449c7906e 0x1aa437e49c982b2 0x7dc3e38d2b00d2 0x25ac177886d0eae) (w 0x43a505c02d0c9a 0x1782310c2c50c42 0x283e11981d119ea 0xbc40a08a0b05de)) (q (w 0x30cc1774a0b805a 0xb43268a0b1497 0x2cb4612464d8f86 0xb44b58d389417) (w 0x1f0c32e84cb0c9a 0x32c4628708805b 0x1bea326c1f7099a 0x7dc09d864d118a)))) (q (q (q (w 0x75c01682ef05e2 0x1aa4393464d89a2 0x197653780cb0e36 0x52c354cc230511) (w 0x197252bc2ef05e2 0x193426681d7005a 0x52a326c4d10996 0x197617882ef045a)) (q (w 0x25ca326c64d0f1d 0x1c7c03c839501da 0x32c38d872f0e46 0x235e46b8ca494d3) (w 0x1eba354c6a905dd 0x1aa4534879713d6 0xbc4177814b03ee 0x13440eb802d0cba))) (q (q (w 0x29be18587ce93d7 0x1a8c1ca883509a9 0x1e444d87e91156 0x295c0fb84c9121a) (w 0x75c016865d05de 0x1eea41ac4d113d6 0x7dc6a6489b99fa 0x22ae17882ef0276)) (q (w 0x1936326878f106a 0x1e5a370c8730dc1 0x132446b48359896 0x1eca46bc8350cfe) (w 0x134436484c91946 0x132c26687a8921b 0x11fc3d348d791ae 0x20ac33c49eb8e7a))))) (q (q (q (q (w 0x13345e746798d5a 0x136426a84710f66 0x32c37d46798cf2 0x105462c8c891543) (w 0x75c01686790c3a 0x11c45e7461d89a2 0x1ea233cc4d909aa 0x133455cc7270196)) (q (w 0x4ec30e88ab0996 0xbc426881d7005a 0x1f8423f87488c3b 0x75c0168a689157) (w 0x2e43a44a6989a2 0x1f845a8877f02b6 0x235c41a8a930c2a 0x135205cca69121a))) (q (q (w 0x134405c84cb0d92 0x2dbc4ad40b9902a 0x19740a582210172 0xb417882ef0c3a) (w 0x282205cc4d103ae 0x24642658d55107e 0x205430ec4d909aa 0x20d617782270452)) (q (w 0x4ec52b40b98172 0x2e4505861c91af 0x75c01682f111ae 0x2e640a80b909a2) (w 0x2e230ec0cb0e59 0x4ec17a40b9906a 0x6743368aae906b 0x1e3a46bc157032a)))) (q (q (q (w 0x1cea05cc64d0172 0x1044060464d95da 0x56a092c1250256 0x2eba208c945132a) (w 0x110a486cc53067a 0x14be6298ad30a5e 0x1b52504cb2d02b5 0xe7c1ab87f70802)) (q (w 0x256c37985111036 0x5642db46d5902e 0x15dc52bcc1b0b6f 0xb1459e8aa494d3) (w 0x2a960838493174e 0x2b2614482551411 0xa3420f801f0645 0xa34282841e95e7))) (q (q (w 0x15743d683ed0a0b 0xb8c05c81d70bd2 0x205a57bc0cb1592 0x32c3d64af9872a) (w 0x2dbe282855c967b 0x2e41f681d70bd2 0x2bdc47a8b3d05c6 0xc4110809e95ef)) (q (w 0x52c3a98041008e 0x117c090810d1786 0x2a0449983ed124e 0x56c178825f085a) (w 0x2b4c4d38b09160e 0x13441f68bad09de 0xbbc113814a9503 0x4841784b0985e2)))))) (q (q (q (q (q (w 0x24cc1f6892708be 0x2b4c4d3842d1612 0x2a041f68bad09de 0x2e42688af70f5a) (w 0x24ce06580df05c6 0x14ce2e6842d0a65 0x2a0617781cf0259 0x52a57bc22105dd)) (q (w 0x2bdc2518a819502 0x111c17d815b05e2 0x24644b94b7b8246 0x4bc073813b169a) (w 0x2cb42084973825a 0x13ec14644118bd2 0xa245d985cd174f 0x2ebe2f484110aba))) (q (q (w 0x17a45d7841116dd 0x134436489508823 0x19fc07d869692a3 0x134436489510dc2) (w 0xbbc61582f08cff 0xa1c2808b9902b2 0xd7c02946e18aa2 0x23c0e484a30242)) (q (w 0x15c09d82ef12e6 0x2dec004815b05e2 0x134437082550182 0x19fc1f383f101be) (w 0x32c3d6841107aa 0x17a42a8893303ae 0x1efa047c2e30172 0x2b242ae44a38ec2)))) (q (q (q (w 0xb8c05c85e9011e 0x14143d6408f83ae 0x2e42f4808f0196 0x2b4c4d3467f85c6) (w 0x23c33f84ef0dc3 0x32c3d681d70822 0x107a047c2e30172 0x2ecc2e644118a06)) (q (w 0x89c41a8b088a07 0x1d860ca82ee8cff 0x1efa047ca4b011d 0x2dea41ac78301f6) (w 0x2ecc0608b390a66 0x2eb40c2893b1632 0xa2412f8255051a 0x2e426881d70f5a))) (q (q (w 0x24cc06580df05c6 0x317c099408f811e 0xb8c05c8b388a67 0x23e525808e9267) (w 0x23a4a8c50109dd 0x8cc177408f94be 0x2e44a4497382b2 0xe544554ac985c6)) (q (w 0x1182584c9eb09b2 0x2fb45574b6f820a 0x15cc04586b896f7 0xbbc0fb822d0af2) (w 0x2e40eb8a67003e 0x17a22b9c15d05c6 0x2dec2b98ce909f6 0xb8c05c8289051a))))) (q (q (q (q (w 0x18f455581e28ae7 0x7dc44245798d5a 0x2d34146815d05de 0x8b611682ee8d73) (w 0x1d32442c9330d72 0x24ce3c087e3096a 0x1f72533caf702b5 0x21ca4acc7e112b2)) (q (w 0x23260f180791192 0x219457bcb0909a9 0x4ec0fb88c90c76 0xa2411d82f105de) (w 0x57453381d712e6 0x1ae635c8885051a 0x155c464c3191515 0x1eb427886b91613))) (q (q (w 0x32c0478573110a 0xa344b98bd88d73 0x75c442808f0512 0x201c3a249738d72) (w 0x1fdc3ea8d3f1a02 0x205449984d50de6 0xa2411d82f10276 0x15cc44286b912e6)) (q (w 0x1ae647a8573811e 0x2194388883f0fa9 0x37c268867f106e 0x282c2b9c5730d72) (w 0x1ae61288bfa8cff 0x2aba40acc2305dd 0xa342f486b909f6 0xb8c05c893383ae)))) (q (q (q (w 0x24642bc84d892e7 0xa340ae8815169a 0x136633f85730512 0x155c3d684f11191) (w 0x23c065897309b2 0x2aba26cc67f0ae6 0xa24128857999f2 0x1c4c5c088069193)) (q (w 0x54a40cc7171032 0x322c0dd82a10552 0x1f843ef815b12b2 0x206441f83a10d72) (w 0x203443286db0d52 0x232440b895b106e 0x23c33f84d903ae 0x55c61d408f8ae6))) (q (q (w 0xaa60eb855c8543 0x23a26cc8d705dd 0x27e4504408f9496 0x2e42b9c5e9128a) (w 0x12c233fc8f505c6 0x238a354c12108b6 0x240413348d7901a 0x1447a818491c7)) (q (w 0xa24146890104ce 0x75c564895b08d6 0x29a24a2c08f0cfe 0x75c33f894511ea) (w 0x2e9c629467f811e 0x111c17d8b34928b 0x1eb428289f71766 0x2514144828d0a02)))))))))) (q (q (q (q (q (w 0xb8c05c85e909a2 0x13fc4fb84468a03 0x14024a2c41f0662 0x23c33f80cb01be) (w 0x25665548b888a03 0x2e42f4867f0551 0x25ce28082a985c6 0x282620f8331088d)) (q (w 0x30541f689f70b4e 0x2e5a525c4ef0f5a 0xd3c4974a698b4e 0xc22387fd05f6) (w 0x1d863b081848ffb 0x1eb44fb8a690ffa 0xa344b984ef1496 0x32c06f84d103ae))) (q (q (w 0x23c17180b90cfe 0x144446b45018a02 0x141427d85028ffb 0xb8c05c87ad0bd2) (w 0x140e14682890196 0x5642a684050bc5 0x2ecc1338b7907f2 0x5644a04505816e)) (q (w 0x2cc54082f09283 0x2504133815b14ce 0xbfc205840d0812 0x250614489fb1412) (w 0x2dc5d986cb04cd 0x134414485031282 0x23c3d6850101be 0x32c33f82e30172)))) (q (q (q (w 0x140e13b8266816f 0x1d82154c0b70551 0xa345cb8bb31276 0x25060eb87ad0512) (w 0xa2447189e514fd 0x25ce5b9877691c7 0xc4417f81551285 0x24ec20f8a09030a)) (q (w 0x238c144828d0a0a 0x13443d6895b08d6 0x25040eb82e30172 0x140405b82a901be) (w 0x2de33f808f0196 0x5fc00486eb1411 0x4cc03c866d0f2e 0x11ac26a86ad1056))) (q (q (w 0x31045b585e1170a 0xb8c05c85e909a2 0x974162804d01ce 0x37c0eb855d1062) (w 0xaa617180b90bd2 0x178417986a90011 0x7340e489e505e7 0x155c27781b512aa)) (q (w 0x20c4162804d0552 0x2e40eb85e904ba 0x2dc33f80cb05c6 0x30bc17742a9811e) (w 0xbbc61a82888a03 0x52c21689f08a0b 0xa242828c2303a2 0x134417782f10f5a))))) (q (q (q (q (w 0xaa40eb86b90a02 0x2dc06580df0cfe 0x148c46e408f811e 0x14d41b08960816f) (w 0x52e18c855310ea 0xbca150c2a11415 0xb140e481cd016a 0x974640883112aa)) (q (w 0x23e047872c8553 0x3b4034880b107d 0xbce3be87470e22 0x8ca33fc86d0e21) (w 0x3bc3bb423383a2 0xbba405c7390d53 0x2ab4146483f90d6 0xe8c100856a91c7))) (q (q (w 0x7c0c249418a22 0x209628888249287 0x27c61448bd90519 0x250638889410fa9) (w 0x1f32504c96b011d 0x35643be49419282 0x28244368553169a 0xb8c05c85e9011e)) (q (w 0x1f5453982f29417 0xbce505808f1412 0x2bda504cd130f71 0xbca505c80d0d46) (w 0x1f6417180b91266 0xbca499c2f314be 0x13644644a4b94be 0x292c3ec82f30542)))) (q (q (w 0x2eb450542a19266 0x2e4047896b1292 0x39c29944d985c6 0xbbc40a81c9058e) (w 0x94441b860302b6 0x2502299c2f30512 0x136440686c7110a 0x23c29989810542)) (q (w 0xa8642681e0811f 0x22aa26ccb2d1835 0x256c40b88190746 0x14ce2df880d0db6) (w 0xbbc0eb84d9141d 0x1412047c2f3011e 0x23e179808f02aa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,6125540256393235927987932551790632),(14,8781650092566125297799),(22,1008928923755683934),(23,900811744359817350),(36,14967038030),(44,4464621024277013389359),(47,1085481323140030609),(48,66498447125093785481150608),(61,23575750664013640577925126),(69,589326561757607511420547948688),(71,7121267450355043254319),(72,1085485721589465289),(87,990879889489027212),(91,76171219038348882730123433),(92,8228072068938891526191),(110,3173083188253268459526),(116,224852074258438),(126,27202970889757340920266758),(128,1135026965347835962),(136,119859250954395),(137,123709286916303),(141,1753143),(142,1139545409590984885),(143,138542827675707),(145,119859250946183),(146,54407565547911714012545164),(165,337600155664730306061707620345395767804072),(167,19647221518752543628550150),(169,222104838832168),(175,11437526291494759424041),(176,31131758528153741401669642),(179,9335151502766045298844),(181,1324114368627277863),(192,69823804979453883109982342),(211,1819479541178261514),(217,102266461077675),(238,33853022367048455967801360),(243,106115422937263),(263,12953444525),(278,16174817425),(281,8855504605810728960144),(282,1080969475564880016),(283,3099395317538511470598),(286,17833685210871661313736710),(289,132506252378321),(297,12282405011),(305,950361788171845811),(316,123709890978007),(336,3468204084480851525646),(340,76473524226164749350920365),(341,139104395944141),(350,423370803921633306),(352,6899906541816393212043),(363,1842040971433844776),(368,4787193425973211725244649044156556),(377,7121280982594402107439),(380,216059672625224),(386,14967038042),(387,67797402364883297188323005851582955530),(391,4243174508307478405146),(398,8523328107792261324935),(401,8486502191235264528518),(402,126458200121478),(407,8781636581217151434894),(409,1049465171377447046),(412,1085498367919333552),(449,936862535504150670),(450,1139543211641569480),(462,12986944728738600443977),(466,29017319088589939268976656),(470,66196547657538609962229900),(471,16040878255),(473,131945757810735),(478,123709286916241),(479,108202698242195238399959087),(480,1139543212916744401),(481,1085466478122492072),(483,8892344075504718160017),(484,131947905556559),(485,119861130215514),(487,1080987069898670224),(488,1067475718978773158),(491,27506272503542194532073478),(494,15101165721),(497,846853145309238580850876645446),(500,968389932053233811),(511,7504798598752878630140239046606888),(515,139102986608851),(520,8523418201229446758567),(530,14430077081),(544,136354475983053),(550,131955220553809),(555,9298140903428007264320),(558,8154375214119725007003),(563,139101979648157),(574,138544975421531),(584,9150404801458388541468),(589,9187491980683265704093),(593,10552672637127211581454),(595,1135030266232520860),(596,34156139337732942140547119),(600,119857237680263),(602,563003283695091741),(604,517970588104056911),(617,9150512902143969075257),(621,36574286124867379909812249),(625,623996742093050392255105949896),(629,8539496118570289373311757392994342),(630,1000367381845531651190460612648),(635,1139544311555645621),(638,128106460790951),(640,9335169527061635670196),(641,1103514962096447634),(642,106115422937260),(651,36573880323514957748928556),(654,36271648864101102147436584),(656,8892402627246401388689),(659,9187550532425552830630),(662,126455515504777),(663,626472924476808986263375126680),(665,5111766455643270452680130204278878),(666,74962293209714411527602344),(667,74962256325246109491724454),(669,37783101318056363772248104),(670,139104932823253),(671,4132561606655254822952),(679,9298244502719494168718),(690,4464621025928227070008),(695,138553095626845),(697,76473524293734687082733736),(699,139104932995265),(700,76171514204273412018700456),(701,9003105606937009897652),(709,222654258888719),(721,113652751979878864227467348),(722,162181455118376),(730,9335169527059689398427),(731,1139547061408899245),(733,9298262511619103187123),(736,7708226811039945284971416212938800),(745,120409073868934),(749,1139544862318362829),(754,3473502),(757,213856219643910),(758,589328980125787104889837568134),(759,216055242899462),(760,1121529914053157045),(761,218254266155014),(762,213308745809960),(763,34456525915544702910005266),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(768,3481969),(769,3514655),(770,3547451),(771,1292601819780579388),(772,121509726740635),(773,3481873),(774,136905507012789),(775,102816619585650),(776,1121528814205984976),(777,1292586425678266448),(781,9150593972441799458873),(782,1245271),(783,218256548134952),(784,981887535050621074),(785,3539038),(786,213310893555784),(787,11142099159290017587238),(788,1004405532986228875),(789,3186983),(792,3186987),(794,2140020494574620327942),(795,284752506234715910802440798214),(796,2482270),(798,3547439),(799,33851841631294956146851856),(801,3186995),(803,3088695),(804,91282385811019997544579119),(805,3547447),(806,10552402387058333057038),(807,36269877760486248263516184),(808,3383611),(809,3416379),(811,1693419988129865753),(813,932341341543014539),(814,1085490668451889304),(817,176478126587996),(818,97025631585535378818990128),(820,3547457),(821,11585118278274758623261),(822,133603213631654),(823,37480131907821365445066780),(824,3318091),(825,1288142749233012783),(826,224306009833544),(828,106394770212921211574009947),(829,1085491219147604103),(830,62870525914072482363588744),(831,132504104411152),(832,3481935),(833,3514703),(837,13873068568094002020408),(839,3187027),(841,3449175),(842,3514711),(843,436899747497394202),(844,1292601818639646749),(845,3514715),(846,62871706699349633019265160),(848,549710062648836114465542234251),(852,981886977240703003),(853,8191340772507713495179),(855,1013428127752904908),(856,139104530170069),(857,3449191),(858,3481959),(859,931005871798895159290219675704),(860,102816619602094),(865,4132561611054912176177),(866,7627097171416228316220263823319101),(868,1135030266030686301),(869,139104597442741),(871,3416435),(872,3449203),(874,37481165033591828967596126),(876,1441187618846343197),(878,4464634536727109402680),(879,131951059410991),(880,1135043461848514770),(881,8892402621749313249456),(882,102816284000428),(884,4612231017210527318076),(885,14161502355),(886,68725987041360),(887,2892111),(888,423371354281492506),(889,3440734),(890,1950159247186976782),(891,1071976572511707337),(892,71939572755750322387411149),(895,8855301942176215605295),(906,6899861494274374975636),(910,1116992773347090489),(936,819750799357165583),(937,1810641),(940,1080959577744744497),(944,1035934028845604998),(963,1753270),(995,824210412076916750),(1010,8781650092016033931406),(1011,1360113478899417105),(1012,3383583),(1013,2629919),(1014,9150621011627119288416),(1015,51681409073200),(1016,157784281153584),(1017,8191286726563405881489),(1018,824210413217767441),(1019,3449209),(1020,3088705),(1021,1008908577555570715),(1022,544997684231782456),(1023,3481903),(1024,3383599),(1025,4464634536727109304376),(1026,23623114832),(1027,1693419988130340967),(1028,1035947773545725979),(1029,981886983817609243),(1030,3383390),(1031,1117024664621293736),(1032,792372901440366748789819793422),(1033,66528238878776),(1035,6510329936),(1036,62478827583202574600534130421763022864),(1037,544999334170386526),(1038,16174817460),(1039,74962256325246109491986630),(1040,14228791499),(1041,8781650094765148520590),(1042,4464621029226762076208),(1043,116562259992721),(1044,111610833289350),(1045,3547423),(1046,11142297321521979711530),(1047,12282355847),(1048,133603213631658),(1049,1441214007528063023),(1050,1135026965348057115),(1051,3506270),(1052,2482463),(1053,8855139778499468304443),(1054,96722109052197495596605496),(1055,1080970025589129360),(1056,157236270161934),(1057,1094477525801844870),(1058,8043712770668483002454),(1059,34456378341592113233592338),(1060,11437526296992653131814),(1061,109962371203209),(1063,139104596893867),(1064,2629947),(1065,220455571390504),(1066,8154325639884241059904),(1067,127008023109774),(1068,1013430877135569050),(1069,931027632500577751654765961241),(1070,8781695141208057634991),(1071,1918668573440794230794),(1072,1139547611231568050),(1073,102816619552939),(1074,3514721),(1075,34155733486838174628380719),(1076,37782510941179012280967216),(1077,1080963428250927248),(1078,132504104411281),(1079,102814874558598),(1080,2580767),(1081,927843781712404495),(1082,1040449725382910154),(1083,1139534414675706009),(1084,139103322218696),(1085,1139531116141191322),(1086,1914056233065955342),(1087,8818507551366299836550),(1088,8302034753246746378393),(1089,8458542304514273450106637196427323),(1091,9298280542509817274537),(1092,127005875388591),(1093,139103053766856),(1094,3416445),(1095,68008792688825782694953014),(1096,106114953125934),(1097,12953485487),(1098,869297544500756648),(1099,235851351302158),(1100,8191340772507981660298),(1101,86447051521447663296274479),(1102,14899863727),(1103,16174817455),(1104,1139547611231699122),(1105,8781442908837834276998),(1106,842273747645841542),(1107,15503990991),(1108,8781690611216795689102),(1110,3416411),(1111,508950193568432145),(1112,360331405596770321),(1113,824257699600760999),(1114,1085494517078286505),(1115,15101075609),(1116,1040432130981970062),(1117,626472622171621152804904214728),(1118,1134992872366907451),(1119,138548934615101),(1120,13208413754460270542886),(1121,1835103),(1122,824210412076916753),(1123,932347939015483531),(1125,74962293218737005958398120),(1126,1035930179346415643),(1127,102816619602090),(1128,12550856851),(1129,132507124703408),(1130,8523395675534191083655),(1131,66527433572408),(1132,1089973926376145066),(1133,6494024117452704669832),(1134,9298244511517264707756),(1135,133605831188693),(1136,986406530055766216),(1137,76171514204273412018725044),(1138,2398346977998832795674),(1139,614086269754220192650973413528),(1140,1918659564040838266886),(1141,105561236906039),(1142,136352327213111),(1143,8781487944834846146698),(1144,1116998270905163831),(1145,4611978784841981575194),(1146,16174817449),(1147,132505379938511),(1148,1441218405574565936),(1149,16980344949),(1150,9335052420824927125704),(1151,136355885498548),(1152,139102986346675),(1153,12282192019),(1154,932341341543014542),(1155,139102986543307),(1156,11585073225236054728730),(1157,1071953479747092526),(1158,9335174031210951860392),(1159,8892330556458223648903),(1160,8781438401940410212494),(1161,106114684493969),(1162,4612109392530448465962),(1163,1085497268072218825),(1164,1080977169931051089),(1165,186372858675272),(1166,9298248997517256466510),(1167,1080943079768596527),(1168,1499187),(1169,8781474434036165386382),(1170,8966135553199758000274),(1171,1094495120404332698),(1172,1040449725315760270),(1173,123709890977992),(1174,999920627741245644),(1175,8191291231262544814215),(1176,1540294300586926150),(1178,74962293218737005958660296),(1179,16443343048),(1180,15101255884),(1181,118211594543239),(1182,16711950540),(1183,121510196502728),(1185,1035937327380496551),(1186,42041866005990771028669515324412543128),(1187,1013431976714641568),(1188,16175128798),(1189,8966135555399117086874),(1190,139104597319899),(1191,122060220809417),(1192,16040878247),(1193,999919527894032538),(1194,1094498968359362743),(1195,9298244511517265076432),(1196,139104597442737),(1197,6510329948),(1198,423388948615282714),(1199,8191345281055680217292),(1200,71939277603338244805198022),(1201,436900847008981018),(1202,71937727887666724293689483),(1203,9187564047074940551344),(1204,1121511220073144465),(1205,12953297049),(1206,73448995856160252103032966),(1207,134702725242923),(1208,3579091738697773850638),(1209,8265123232005697019962),(1210,8389402715),(1211,127008023134415),(1212,8781650092566124912779),(1213,2878034390303264333830),(1214,8892402627248079167657),(1215,1585320401457242185),(1217,1035925232752582790),(1218,3407966),(1219,10552519497144876122159),(1220,12282306695),(1221,8892402629995583348912),(1222,589328980125787105439929417928),(1223,4612109406824502353967),(1224,569519823360496332880223518854),(1225,132504104468625),(1226,1121529913046130869),(1227,71939646596776410226475208),(1228,8781690634858376126599),(1229,71939277558301698171396231),(1230,1139547611231781084),(1231,131957033582759),(1232,1121529911972389045),(1233,1558296054712582203),(1234,206723823378548),(1235,9298276039463033012434),(1236,4464634540575601442896),(1237,53332622934096),(1238,8781618567368733237383),(1239,157235464585233),(1240,11806425149669825175577),(1241,1288082825849298958),(1242,27448238090),(1243,601710797078850408706309669009),(1244,16711360598),(1245,9003105606939157643476),(1246,8302034753246746648721),(1247,1013431975707648145),(1248,544987236320862256),(1249,4464621029224815722543),(1250,72846562344924362912047160),(1251,981886983012597807),(1252,139104530333877),(1253,133603213631642),(1254,1094496769671741587),(1255,1040453574143393927),(1256,238048629981240),(1257,53330676514872),(1258,4827783005190447967763901858775179),(1259,39549198378521358899106933339695177928),(1260,8781442908838840983698),(1261,1085473625149415596),(1262,33853797224871843798024232),(1263,8302025745497937526988),(1264,999919527356243995),(1265,1558314196654506013),(1266,14161469587),(1267,12549775387),(1268,139102986576077),(1269,9298086840441269624910),(1270,113652309244507547402813512),(1271,139103053611165),(1272,73148498426729119549341864),(1273,132503232192657),(1274,1085494518957662409),(1275,1139544311555875029),(1276,1139544311555612853),(1277,15503646889),(1278,12322848430735546228806),(1279,299601136654793801674665377807),(1280,1135039612752502985),(1281,130305953980587),(1282,106114953126033),(1283,8892371099301170544844),(1284,119857237205086),(1286,113256610586695),(1288,240185758052304044438235242502),(1289,226503757856816),(1290,102816082534539),(1291,73148203431966121018425546),(1292,8892344075504718610592),(1293,563001634830377008),(1294,8892393620597372199057),(1295,1085491220020125856),(1296,1666447872617250931),(1297,999920078253408331),(1298,599230082514666463382942105804),(1299,1139531660124733496),(1300,121510733349021),(1301,1080943082922696719),(1302,1697298636805591089158),(1303,13651113095329265180691),(1304,589329584920792334981152489639),(1305,132505379938449),(1306,16711868620),(1307,1121523315976560841),(1308,8781695141208057888974),(1309,16711778457),(1310,1441220604597854264),(1311,8966117539901095518355),(1312,1441220604597854256),(1313,9335174029561080225960),(1314,139104932823221),(1315,3320756248072293531654),(1316,1612416766616059942),(1318,10469466139),(1319,1085498363892015185),(1320,1067475172176052429),(1321,1139547611231641815),(1322,139104597450925),(1323,626472622208528128110027456680),(1324,8191340771957957787802),(1325,1121529911972421813),(1326,76473745663681218024734920),(1327,16308986039),(1328,9335174031211019157681),(1329,1044962122311327951),(1330,113809252556943),(1332,9335174031211019157671),(1333,8191340768109532520602),(1334,71939277558301698439864459),(1335,8855473044873370263623),(1336,8265136760399987286172),(1337,12953264273),(1338,1842034374364004401),(1339,819750800968704143),(1340,12953297041),(1341,14832722120),(1342,1071983718196101225),(1345,9298244511517264969931),(1346,9298280541962209190092),(1347,9298280541963953766569),(1348,133055538421906),(1349,9150666055327894225094),(1350,139104395952333),(1351,119861063278730),(1352,9335169527061635563692),(1353,1585329197751697487),(1354,13577348635934461657136),(1355,1085489570618400969),(1356,1094477524124123270),(1357,139104932864221),(1358,9335174021314206367904),(1359,139104530170037),(1360,83572548100112),(1361,423371354281426970),(1362,76473487314676498885468317),(1363,136904298864847),(1365,1581105),(1366,76171514204273412018700455),(1368,97318457401482),(1369,7626800096939443895885715120914528),(1370,2140056523923073073162),(1371,508958439301939247),(1372,119861129969754),(1373,1071953480081825807),(1374,8781650096414415962254),(1375,1071974922706862215),(1376,224854087524358),(1377,1441220608355999797),(1378,14020966716625669070901),(1379,1747432393037717551),(1381,123709890822301),(1382,1441187618846318617),(1383,1819489987075645487),(1384,120409073991837),(1385,16309305557),(1386,8781442908838572466311),(1387,67706930150789202693980296),(1388,8892402596458196713614),(1389,71939277553795349765021835),(1390,119861130453138),(1391,999920078253801619),(1392,1085498366912757936),(1393,133603213394067),(1394,1013431972486389905),(1395,1049465169229701263),(1396,589329281028905280860004360358),(1397,12550750355),(1398,157236269916174),(1399,1040448076048335047),(1400,71939277558301698171216007),(1401,8486502191235264528567),(1402,9335052420824927109274),(1404,62128917299279),(1405,133606099534002),(1406,9335169526511208620205),(1407,1135039055009685595),(1408,8966135548799832473746),(1409,130304208887976),(1410,69521425968616434306277510),(1411,1094498968963571890),(1412,9150666051479267893455),(1413,18438037404183536125165574),(1414,73450582456316567458594962),(1415,71937949280120804455039111),(1416,15503646895),(1417,1135009371148263485),(1418,8892402627794479456427),(1419,1441187618846277661),(1420,118211795869831),(1421,67707557569739948162424879),(1422,1040455773166624934),(1423,73148498426729119146459270),(1424,9187568547373012902034),(1425,164380478373928),(1426,1878064824006098994),(1427,423364756406353958),(1428,11437499272096421175334),(1429,139104060088499),(1430,16174817453),(1431,8744666513181148037259),(1432,9335038906177552973978),(1433,4908892835657731691631724427624587),(1435,1089992620221554834),(1436,16175055055),(1437,8486511180284925698087),(1438,1753113),(1439,9187564047074940698790),(1440,8302034746649408503968),(1441,139102986543277),(1442,130306759286922),(1443,1859699),(1444,9187564047075276095689),(1445,3506273),(1446,113259361722383),(1447,13577312602188029493265),(1448,1080966175620202523),(1449,6774919088359350094984720541106190),(1450,7600923311624432263215),(1451,927847080649941007),(1452,279803768429039432424491483185),(1453,842272098110234792),(1454,1071959527463968938),(1455,1071959527463968941),(1456,423374103060545565),(1457,1139547061408858292),(1458,1085464278964977830),(1459,71939609680763667063554182),(1460,8486466149785069477952),(1462,8228085622623559598218),(1463,67103500542408132071235723),(1464,8892402627797768110256),(1466,73450730043779957359009926),(1467,810745251451174928),(1469,1135044011537268919),(1470,133049296560245),(1471,138554706436213),(1472,9298248963432396005392),(1473,98967926169768),(1474,139104933011692),(1475,106115422855322),(1476,139104597442732),(1477,8781519472781620985998),(1478,1013432525933666450),(1479,8781442908838773792903),(1480,71937986160098154804035729),(1481,788210208870621318),(1482,132503232192687),(1483,1121530463741853863),(1485,1071953480082866215),(1486,13577348635934797389872),(1487,111225640025577860217970735),(1488,1121528814205984944),(1489,914332989407846546),(1490,9187564047073665196177),(1492,981896331680506002),(1493,544988885588344887),(1494,15503966415),(1496,1089987120784113843),(1497,134704335896755),(1498,106114953109672),(1499,1071953480082833547),(1500,9335151511562608091308),(1501,76472675432724834878128272),(1502,15101141145),(1503,1085491219280551951),(1505,102265051635847),(1506,1022416083205062823),(1507,15503966383),(1508,918845935957803149),(1509,1013430323420307610),(1510,32946327979816186408239144),(1511,9298086833846011830353),(1512,9187564047073329619089),(1513,8781717634463827353766),(1515,8486502191234995503187),(1517,16175194158),(1518,74962293209700666021634215),(1519,8781487945385206186150),(1520,1121530463741468847),(1521,788225054022451334),(1522,8781442908837834277003),(1523,8265069165717538734161),(1524,932341339932188806),(1525,16443170997),(1526,136904768413877),(1527,9298122849998177460310),(1528,9298023757610624966720),(1530,1013430877135913114),(1531,1067447680156934282),(1532,62871780364736984255660168),(1534,139104395952301),(1535,130304678707373),(1536,123709890945181),(1537,15101075601),(1538,15101190319),(1539,614090803816416128957213434024),(1540,842273747646120104),(1541,9298249016208954138736),(1542,12953444521),(1543,981896331747737756),(1544,13872496542763753201720),(1545,986403781008244890),(1547,224851805749258),(1548,8191345281055143190685),(1549,842273747310575784),(1550,100617059188874),(1551,102816619552906),(1552,1085463728873414798),(1555,842273747176317063),(1558,12282093703),(1559,9335169527061635563697),(1560,127006143865004),(1561,12282372265),(1563,601692660903777071975251804186),(1565,9298280542513910939817),(1566,15973703895),(1567,15973671119),(1570,27649646672),(1572,12282355881),(1574,119857236893723),(1575,10552519480648845975566),(1576,616566986126441793164238241960),(1577,139104933011688),(1578,1085484072456224913),(1579,14362787992),(1580,117660227665978),(1581,3357573160184586780689),(1582,235851351547918),(1583,9664061455),(1584,9150620988537844391975),(1586,133605361377434),(1587,100949106390486919286439983),(1588,6125438744705404038538038238920710),(1589,1441214007528095791),(1590,1441187618913443865),(1591,102816619528327),(1592,1008919572671488015),(1594,100953791863481641579700238),(1595,126447528566823),(1596,11142869348493644128270),(1597,123709890470041),(1599,106114617442449),(1601,100949106390486919353589774),(1604,10551960998558575222801),(1605,1824026575072108616),(1606,1441218405574606873),(1607,91284893901607603404111910),(1608,810745251451207825),(1609,98967926202513),(1610,1837537373954220104),(1611,15503646855),(1612,36271648864101102483046444),(1614,842273747176325286),(1615,16308953235),(1616,8781582520977380950155),(1619,71938724056882700748931207),(1620,8781474434586323828871),(1621,8781582524825738797191),(1622,62870636581023926715531400),(1623,71939277607841844432085131),(1624,213858971246598),(1625,136905574195431),(1627,1013423726149181585),(1628,15973703887),(1629,13577312602188029632529),(1630,139104932307058),(1631,1035927981732978822),(1632,136905372737745),(1633,1071953480082833423),(1634,16175055023),(1636,26105798666),(1640,1013430877135978650),(1641,75264524673634614730367152),(1642,1918682085339187970058),(1643,990909026748571788),(1644,1013431976714248337),(1645,139104933011676),(1646,51682348318737),(1647,8781717634463827353639),(1648,1918673077040220094479),(1649,2176950012070290743302),(1650,9335174032310597722319),(1652,76171514204273412018692263),(1653,1414230892335292442),(1654,79169199677487),(1655,3800452647788931833870),(1656,16308953269),(1658,14831853662),(1659,139104933011613),(1660,131957033582760),(1661,4612194976866689835055),(1662,1288079526509109295),(1663,1499175),(1665,1441218405574606903),(1668,138550679928919),(1669,9298276025712023183453),(1670,9298276030114096889970),(1671,1491031),(1673,85768417296475),(1674,842273747176325274),(1676,806196014372839450),(1677,378344154973265930),(1681,12550856818),(1682,19646963250823611354791942),(1683,130304678666394),(1684,130845172359183),(1686,8781442906089055207470),(1688,1441187618644893713),(1689,8781492448434943303822),(1690,13824811023),(1691,13825851407),(1693,8781582520427289559175),(1696,15637864617),(1697,136343804387383),(1698,995398333932773533),(1700,139104933027954),(1703,76473745663672971553325268),(1704,123157516910679),(1705,1139547609755246745),(1706,9298140877039728304144),(1707,9150404794861318774800),(1709,8892402614602017669289),(1710,8892402627796626997393),(1713,134702188167317),(1714,238050575859726),(1715,423374102859210769),(1716,981870491076804751),(1717,1080983767806246939),(1720,25390246441301327309316143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573743,get4 s2573743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c11082271835 0x23e17981d705de 0x88637e83a30e91 0x26c050833b0061) (w 0xbce1af8608844f 0xb219dc1d317ed 0x75c37f402d895a 0x18262a8897c89b3)) (q (w 0x320a37fc55910b9 0x15442904815897a 0x213626389bc8a43 0x2f4242ec55b1a75) (w 0x15dc2db48858aa6 0x12f625e8c668aef 0x177a455c4b312fd 0xbf466948c9892a))) (q (q (w 0x12de25b8c749267 0xb1a4a0c4af12e1 0x130466e445d88ba 0x12be257888292e3) (w 0x23221cec4b30739 0x154462848838b5a 0x25f625d8c889193 0xde2183c4b3060d)) (q (w 0x276c17744b3872e 0x20661d1881892ff 0x26062b583a30e21 0x26f63ef8c0b0b8d) (w 0x4762ef8a8d0239 0x14140aa85730b6d 0xa245d88af28ae7 0xa242b88b2a93b7)))) (q (q (q (w 0x17a459c89db05de 0x23c3e145718ae6 0x276e28785828ae7 0x514505c61d0f59) (w 0x25441474a0f8ae6 0xb1402681b50552 0x2e8a4a8c25d1062 0x165c231845f04be)) (q (w 0x125e24b8cd69497 0x2bb2507ca0f05e1 0x32c39a4a6780d2 0x13a44108a1694ff) (w 0x10d621a8a189043 0x313a443c157110d 0x2052540c8370c06 0x121c2744aa98732))) (q (q (w 0xbbc10a8756955f 0x15643ab4ac9941e 0x14cc3e14af78bd2 0x2cae065872e8a67) (w 0x1b6c40c87af8f5e 0x86c3e1880d102e 0x20644b585329033 0x283c3ab82ef0436)) (q (w 0x156429b45338fb2 0x13c4299853782f6 0x14ce50787571592 0x1ebc3e68b7f1035) (w 0x2cd606587329033 0x51440c8b6b8f62 0x14dc3ab45338a66 0x2b24507853309e2))))) (q (q (q (q (w 0x14de58887568a67 0x283c40cccc50ead 0x181c3ed45338a66 0x56c0b78bde8c0f) (w 0x14ce29982f09593 0xa1c0f5c1eb0bd1 0x14cc3ab889104aa 0x32c3954533941e)) (q (w 0x14cc17748918f56 0x260628889808a67 0x1c5a3e3cc5f0f8d 0x23143894b73918a) (w 0x2316462870e96f3 0x23c3e181470f8d 0x2dfe0fb87570f8f 0x28160fb8a0516f1))) (q (q (w 0x1b7a5bccb7f05e1 0x1f1c04787c3028e 0x1d5c5bc82f50f8f 0xa3412888b296f3) (w 0x1f1c3ab4b7f8512 0x6544f842f585ea 0x7ac14647c7851a 0x35520f5c2ef16f2)) (q (w 0x21ac3e34b798746 0x2d444d787128f8f 0x3b44b8486b828e 0x2e9e07682b89733) (w 0x2bca2b9c5730ead 0x261436782891442 0x2ebe59c81ea9443 0x2ebc3eb859b1441)))) (q (q (q (w 0x25243ec87db0a66 0xed40454a2183d6 0x1c0a5d7c319163a 0x299e3bb873914ce) (w 0x269a4e3c147138d 0x2ec61f68a4b11be 0x14cc2778573138e 0x2f065108a5f0eae)) (q (w 0x25f40738c650f69 0x1a441b86030266 0x4fc09d87790e1a 0x297c3ab808f1782) (w 0x252417885331442 0x7ae0f58cc503d6 0x7ac280c6b90a01 0x13bc15481b48a67))) (q (q (w 0x97441882c5009a 0x14ce0f585330553 0x14cc15488f514ad 0x7a446742a983d6) (w 0xaa42f482ef185e 0x7b4143453383d6 0x14cc2f4825d1062 0x1f0a0f6c2a9113e)) (q (w 0x1d5c04787c7028e 0xaa617a81ed05e2 0x28145b9881b1189 0x25642cc84ef13f2) (w 0x7ac17781f70552 0x121c52542f58eae 0x1f0c0a382f48a67 0x14ca17ac757011e)))))) (q (q (q (q (q (w 0x21e4274453387da 0x1f0c4fb8113084e 0x283c04784ef0aba 0xbd415485e90eae) (w 0x2a8438442a983d6 0x1ae610d82ee85eb 0x1f1e10788b30519 0x2e2228bc59f0a2d)) (q (w 0x1f6440d8599041e 0xaa60f582a90f9a 0x21aa459ccff1181 0xaa43ea486b827e) (w 0x1d5c2b88a0e8553 0x15c429989c68ae3 0x7ac50784ef027e 0x15cc0f687570552))) (q (q (w 0x7b61548cc505e2 0x7ac2f489510a01 0x1d1c5cc87108553 0x13c4584877d0f3e) (w 0x15cc0a3813f03da 0x14061548757141e 0x14cc27fc4ff083d 0x18ac35f457187da)) (q (w 0x542a0851902da 0xd045a7856903c6 0x18043ff88b10346 0x8041cc8c5b115e) (w 0x1e7c38880fb0c32 0x1ee44c387d50fb2 0x229c5a6877d0ae2 0x1d5c50785010bd2)))) (q (q (q (w 0x9ec09f81470552 0x7ac0f684f30b9e 0x7b45e382f10ae6 0x7ae2a88bae802b) (w 0x560f689490029 0x270a0f6c9810f99 0x65c0c242a9854e 0x1406153872c8683)) (q (w 0x1466231882908bd 0x29aa2b8c4ef1249 0x96c1624573820a 0xb1c0d78d148d7f) (w 0x22be1888b309053 0x2f32458c8a50589 0x27a462c2a5053e 0x2dda1a0c9830682))) (q (q (w 0x71c5ce48cf842e 0x19d453a85fd0fde 0x206c152829f0802 0xe7c40686c70ffa) (w 0x1f3440b895b0736 0x165247ac0150f1e 0x124c23143e787ce 0x23d647a87d492a3)) (q (w 0x1f624bec02b0139 0x144c32748f591ea 0x97c1f985968c9f 0x104e209812c9303) (w 0xb1413b85b90086 0x19e423585df058e 0x10e40686a312b6 0x8da209c4130b71))))) (q (q (q (q (w 0x24c406b80d10612 0x16e60288a6c846f 0x1540ab84130bbd 0x11ac2b787111052) (w 0x1d5c4ad878f0fea 0x3082209cd13002a 0x196c1e1467980fa 0x19e41608043118e)) (q (w 0x344c20988f50362 0x10e45887b91396 0x34c2160ca890645 0x154c33943c3854a) (w 0x180c47a877d0bd2 0x10e0218757106e 0x1f6a209c8bb0601 0x3314021465b92ea))) (q (q (w 0x327c004404391ea 0xbec1b089348ce7 0x104a3fac9610702 0x178a458c2ff0756) (w 0x1ee2133c26704ee 0x14416340438086 0x118c23286eb0012 0x146021895b08d6)) (q (w 0x11ac23189e5163d 0x3314028804312b6 0x2da43c2405191ea 0x2d3467681e28dd7) (w 0x1d5c146815d0682 0xd2c37586230c7a 0x105c232804b008a 0xfb441b86950f5a)))) (q (q (q (w 0x2423183d5002a 0x118c1f98817071a 0x331467a804300a2 0x23dc1c0404391ea) (w 0x1e5423f873a80a3 0x211e0de88468dd7 0x1d2c39f82370e89 0x1a543dc846d08e6)) (q (w 0x256c40b8357106e 0x17a42a982c0846f 0x240198103046e 0x2822019c04311ea) (w 0x174c021803301fe 0x54403040338086 0x13c02385ec80c3 0x240c6628b1e846f))) (q (q (w 0xce47a80330086 0x242e9c04d1061 0xcc0218955016a 0xd044c345ed89de) (w 0x1040238757051a 0xe34311882b0012 0x23d46628903102e 0x165a1a0c5ed0086)) (q (w 0x117a05ac0b3016a 0x105c26a83d508d6 0x185c3f486930d46 0x39c02780790266) (w 0x1e7c18580090bdb 0x10c47a85530f9a 0xc2c2f6474b8682 0x243e682370f3e))))))) (q (q (q (q (q (q (w 0x10c3ab87ad0e96 0x123c49645ed8682 0x13c082845f1762 0x17b41f689550012) (w 0xcc2778341016a 0xce47a8cc50086 0xeb4050802b18a9 0x19e402a807d11b6)) (q (w 0xf7c31b402b843e 0x154c1dc8cae8087 0x194c16784ae8683 0xf7e32a8cea875b) (w 0xa3225fc4bf0f59 0xd2449e45ed803e 0x2242ad88ee8c6f 0x24e4461467982f2))) (q (q (w 0x1306260879e8e97 0xea41a48c2d0705 0x12fc18d88c30e96 0x12ec3dc431b8982) (w 0x24ea18dc31b0977 0x236e0028b1907f2 0x223fac5530fe9 0x10b418049618636)) (q (w 0x14cc24284831762 0x3194027810508be 0x12b44c089550012 0x13bc1f6831b1186) (w 0xf9a241c4bb097e 0x12c1c443e78b5a 0x271e1f885968a67 0x42c5994a0584be)))) (q (q (q (w 0x301458f4a09800e 0x109c1f486ae941f 0x12143a543e98692 0xfbc19183e915be) (w 0xc6c46184ad12c2 0x283a1f4c4bb097e 0x1782242cbf50216 0x121446146af94a2)) (q (w 0xd2c00384830636 0x12fc461827907d2 0x221f4c4bb0982 0x7aa241c4f1139a) (w 0x18240bd814b012e 0x120c40f8a1f163a 0x109c49c8a7b0692 0xc641c4804b0852))) (q (q (w 0x230c256855710ea 0x130425f83e90636 0x25e15388328097 0x24e20a5c9e91271) (w 0x230c02584c10752 0x324396404b897e 0x12c18cc76903d7 0xc6e100887c8097)) (q (w 0x12fc461842b0095 0xea61a58a088097 0xfa617f83eb12bd 0x27405181cf00c5) (w 0x120e28f8a3880c7 0x1d72242c92b07d1 0x73c11c44ad91e2 0x12ee5a687568473))))) (q (q (q (q (w 0x113e02580fb089d 0xb4c0258d19186d 0x286a25fc0fb0e8e 0x12c4ad44c18096) (w 0x59431c81e48e97 0x184c4d7475d8096 0x268a309c04b072e 0xd94371481f86ea)) (q (w 0x2036025880c8dc7 0x1854257c653095d 0x230e03c875690fb 0x11ac60084bf0f71) (w 0x12fc67a87c2897f 0x3243b444bf8096 0x1e641ca87ba92b7 0x273667e87b492c3))) (q (q (w 0x1f0a25fc4bf0fb5 0x12c41b886509aa 0xaec0fb8aba9413 0x286e10f81f2941f) (w 0x17d2510c2fb14e1 0x88c2c14a4b853e 0x135602584d494af 0x1f0c535c42710f1)) (q (w 0x20ec3c844bf897e 0x295e2a28a569077 0x12fe0258cf5097d 0x1df23f7c04b0fdd) (w 0x278c3a34a6d897e 0x29c60258985115a 0x10844d383d50fb6 0xf5427f89a69543)))) (q (q (q (w 0x17a421087db14e2 0x2a82210c4a7098a 0x1ee4253842109de 0x1ce434c8a668843) (w 0x1c9a27fc7770f06 0x1d7a34cc7630192 0x2612533c7230192 0x10a421049858096)) (q (w 0x95c5ad4421894e 0x15440aa80b6894f 0x29c650a8a98816f 0xb1231cc04b0c71) (w 0x2b52253c2c7094e 0x21bc5384a9982fa 0x15402d81b494e3 0x2aee0bf866c9543))) (q (q (w 0x11ac5048c010841 0x28262358a088843 0x1ca256ac13f05e1 0x149a598c7650192) (w 0x1cba293c55902e6 0x1c7a599c76b0192 0xa5c2754b5b8192 0x2dce5a681e089d7)) (q (w 0x2dde3e781650ed5 0x10824d5c04b1355 0xdac4e24a6b94d6 0x2e6614b89c586ca) (w 0x135c06a80cf1421 0x1fa44328aed073a 0xe76025865f0cce 0xe3410680791281)))))) (q (q (q (q (q (w 0x148c30f85810c82 0xb5452a815b0312 0xe7417682e905b2 0x3bc309871113e6) (w 0x103c1f382570f86 0x157c5cc84a507f6 0x1d1c14b846b0aa2 0x29b4210878f0fb2)) (q (w 0x1292106c79f14d6 0x1e2414b89c50812 0x29ac2a8820d0f7a 0x82416a85f4841b) (w 0x332417682e9040a 0x2504356806f0cd2 0x1d1c3ea83951526 0x1e3c3ec82970f86))) (q (q (w 0x21246948132873b 0x29c571824f01ce 0x2a640d886430012 0xb543858b5d0bea) (w 0x7dc10582050412 0x20ac32582ed05d2 0x1d5435685590cd2 0x1ed414b88671526)) (q (w 0x1d043de87890f76 0x1e7c1ce804b0b0a 0x29b425f846b041a 0x13aa106c76914d6) (w 0x198c176424f93b6 0x185a16ac04b052e 0xb5457681f7049e 0x1d1c3e6807902ca)))) (q (q (q (w 0x1e3c3dc87d90f86 0x15543ab879f0ed2 0xd942358a210826 0x13bc4fb84a506d6) (w 0x93e5358421041a 0x2a4c35387f70b91 0x1eec3da8511052e 0xe743de87890f6e)) (q (w 0x29ac106824f0f3e 0x1cb2106c76908d6 0x108425080c9084a 0xc62106c769041a) (w 0x13dc449424f805a 0x29b410685e9075e 0x256417742d58842 0x1cb426d8768873b))) (q (q (w 0x13dc40e43af8fb2 0x10842f484ef0aba 0x1e41ca8940897f 0x1e7c3dc87470faa) (w 0x1d5c25f89490f86 0x29b4106887905aa 0x24e451042d58842 0x257216ac2d505f6)) (q (w 0x163c4a244bf8096 0xe741788121058a 0x25ac4a4849d0bd2 0xcf452b897e89b7) (w 0x13bc27b89ef0ea6 0x83453682d509b6 0x7a417744eb8842 0x48416384eb0aba))))) (q (q (q (q (w 0xb5426d85e905e2 0x4865368421041a 0xeba0f4c4c50cb9 0x1f0c2cc8b33072a) (w 0x11ac0f4839d0f3e 0x4842628421041a 0x227c4e4889283d3 0x108410681e9005a)) (q (w 0x20720f4c121098a 0x7a41788d4504ae 0xeba16aca6d041a 0x166409d87c31232) (w 0x11ac16a839d05e2 0x8340f48121098a 0x8340f4896b0842 0x169c20481668243))) (q (q (w 0x33dc21081210852 0x272a090c4210242 0x297c53641e98ba6 0x24743d241218242) (w 0xb5602586dc841b 0x4ca1cec04b082d 0x12c22841338096 0x102602584d6875f)) (q (w 0xde220bc04b08a5 0x12c1bd43798096 0xdde025837686f7 0x204a1bec04b06f9) (w 0x12c31144218096 0x114e02586f288a3 0x179226bc04b106d 0x12c15e44db8096)))) (q (q (q (w 0xf8e02583e2857b 0x2d4a275c04b13f9 0x12c40b44f78096 0x157602589148a23) (w 0x200a2e9c04b1351 0x12c40d45e58096 0x188e0258c4e8c2f 0x1bc2320c04b0dd1)) (q (w 0x12c4e0465d8096 0x199e0258cfa8cc7 0x2c9a332c04b0cc9 0x12c67746a78096) (w 0x1ba602589628dbb 0x2d82378c04b1545 0x12c4c746f38096 0x200e0258d648eab))) (q (q (w 0x2e202cc04b00b1 0x12c55b40b98096 0xc3e025830e9027 0x261a36ac04b0da9) (w 0x12c15048178096 0x23e025808e8543 0x2a023fec04b0ff9 0x12c259481b8096)) (q (w 0x207602588d68967 0xca00ac04b0029 0x12c6b340338096 0x219e02588f4906f) (w 0x159246bc04b15f1 0x12c41245658096 0x12e0258a26904b 0x275a44bc89709ad)))))))) (q (q (q (q (q (q (q (w 0xed42bf898d06c2 0x245606c876691eb 0x6c0c347ab8f56 0x2d9457381f0923b) (w 0x12de25b87ac9283 0x12dc3db88150f51 0x19ac4388aec896f 0x1ecc3d4873f0eea)) (q (w 0x1dd606587268cd7 0x15ac2b481c70a39 0x21c60d581d48a3b 0x4ca4a2cc6b0a6d) (w 0x25660768b170fd6 0x257604f805b0299 0x1b1c204835b0ad1 0x10224b1c39b0d46))) (q (q (w 0x21c24bfc38f08de 0x1994176487180b6 0x261e07681328ccb 0x2b624c7c4c91609) (w 0x6340ef49a98aaa 0x440c68b0a9383 0x78c0f080a90076 0x9bc415863d0266)) (q (w 0xfbe1f78976938b 0x28a4b3c55112cd 0x1bbc204495d92ba 0x18440e889668ddf) (w 0x150652085408c23 0xbaa007c9c1001d 0x25de33482ed138a 0x26124e0c82b08a1)))) (q (q (q (w 0x1c5f249c5911a 0x49c07180a49393 0x6d24e5c05d01c7 0xb7463549d78396) (w 0xdfe1bf81f293fb 0x2fa2100c2010fcd 0x2e43c547e790ba 0xbce17983828173)) (q (w 0x24c225fc3db097d 0xf6c20b4a118d2a 0x295626287ac944f 0x26a2342c8030d09) (w 0xcea401c213162a 0x1161c3809f008a 0x14a19dc2450efd 0xd2c4bc85b9010e))) (q (q (w 0x295e33187168b73 0x2892256c71d0959 0x12645464a6b890e 0x2a065ca875694db) (w 0x1602342c68506f1 0x39c0994a8d8a52 0x284e4068a129533 0x23ba551c0690265)) (q (w 0x84c5af4ab780ca 0x11ac2044ad98aaa 0x2b9e263879e95c7 0x1e1257cc60109b5) (w 0x82c2b444d389a6 0x2c2e2f38b8a960b 0x2c562f081d105dd 0x4ca052c0250149))))) (q (q (q (q (w 0x1e458bc4d70c06 0x2c965928984964f 0x32c38d4b5387b6 0x154c2bf4b61828a) (w 0x27442284b658772 0x20401180a293a3 0x2ef456584349717 0x2b2e01380e4886b)) (q (w 0x2e560ab81590461 0x110a5ccc5571971 0x16645c44b9d805a 0x7c448e81ee975f) (w 0xe241a48aee83df 0x14f248ec827070e 0xe8c204448b8916 0x336421d88788a7b))) (q (q (w 0x17de13685f695df 0x2ec60ac85b31711 0x1b162cc85390d89 0x10d20c8c19113b9) (w 0x1a0c26b44358272 0xd601a80fc93bb 0x160a5deca330b01 0x27142ec4bc19466)) (q (w 0x2f3620189de938b 0x1e2236fc6df03c5 0x1b6c42d483d907a 0x70c0c84bd18cbe) (w 0x271616789c497ab 0xba410182071495 0xf5c1ce4bd985d6 0xe241988a7a87af)))) (q (q (q (w 0x2e8c2314331870e 0x2141984ba388be 0x13a4263855b076e 0x1d1a5f2c4c7076e) (w 0x1dc223ac7db08ea 0x2d025f4c781052e 0x2d061db84c70876 0x268e3a089a30e71)) (q (w 0x78a41ec83d0eed 0xd241ee4bf38c72 0x336421d892a97eb 0x2fca5fdc4c717ef) (w 0x25dc2284bf382ba 0x3004415864c9803 0x1d5c600878908a2 0x19465b8bfb03ee))) (q (q (w 0x8c192464d97ca 0xe1c04e83830aae 0xf741b6864d17f7 0xedc2638cd90856) (w 0x18f463c464d9682 0x131c00a875708a2 0x2fec03288a7087a 0x213421583dd06da)) (q (w 0x7dc5f28b410c9a 0x1dfa1b6c3b7098e 0x14fa326c7bb01f6 0x91415e484d86b6) (w 0x2d060ff81de914f 0x16821e9c33707a5 0xb3c4e285d50802 0x54a5f2c80d0dce)))))) (q (q (q (q (q (w 0x338c0994bfb8592 0x35414882930596 0x114450987ef1056 0xae416485f49817) (w 0x181411e81311992 0x1bc03a823d88a2 0xbb460582cb0526 0x302e406865f05d6)) (q (w 0xb1a34ec35d0d39 0x4e42744c15821e 0x2cc6b44c1b893a 0x308e03c837c9843) (w 0x2b824f0c33f13c1 0x9742bc4ae18ea6 0x2d2411a457984a2 0x13645b94b4983a2))) (q (q (w 0x30964df893c96e7 0x2f22614c1ff0f1d 0x275c04f4bc986c6 0x121c24c834e93af) (w 0x126624c8b429857 0x1f0a59fc551167d 0x2d543d04c2f811e 0x24645f387c496ab)) (q (w 0x30d6617875697cf 0x33a261bc1f71425 0x56c61d828d1862 0x30d261cc25104ba) (w 0x56a282c505041e 0x30fc0904c3b9866 0x26ea61ec5e7187a 0x115646f859108aa)))) (q (q (q (w 0x56c44f8beb0d95 0x2daa365c20f181a 0x86c48987bd0992 0x11fc07686130e2e) (w 0x244e3de84cb0f4a 0x1d3417881371669 0x1ef426487b11226 0x244e06587b0826f)) (q (w 0x1f8c09b89750fc5 0x4de36585050f02 0x1f82365cc5d09ad 0x102459ac7a7072a) (w 0x261c3a74beb8bae 0x7b43ea4c3f8f06 0x7dc10d84db0c02 0x9dc5f082ef026e))) (q (q (w 0x1f0c1448b11113e 0x7b661a81378f8e 0x18423e3cc290ad5 0xe641bd46119982) (w 0x227e1968c9886f7 0x126a620c13d0145 0xdcc09e8ae7076e 0x234c12184428937)) (q (w 0x154465989670816 0x13445c823692cf 0x4dc2f442378ab6 0x4de3cf855b180a) (w 0xd761c5835d0711 0x1b7a2b5caf90ad5 0x10a400a4af998be 0x1d5c31c8af89887))))) (q (q (q (q (w 0x300c31cc28d02ba 0x2be63ab808f0f86 0x24344f84137826e 0x267c143490d8aae) (w 0x4da306c2550c1a 0x250c4cd41379672 0xb4c3df4943830a 0x22b415c83af1346)) (q (w 0x313431186150ca6 0x13a454b887885a7 0x1e7a4cdc3b5155e 0x248432e4137826e) (w 0x4dc57381ec933f 0x297c4438578826f 0x2dea2bcc2ef0512 0x236227dcce909f6))) (q (q (w 0x234c180488782b2 0x35c08c80349347 0x26bc03580950152 0x1f545e08710806b) (w 0x2bd204ac1ff03fa 0x208208cc2fd07ca 0x52e557840b0296 0x28404f80230299)) (q (w 0x2a5e041890e9043 0xefe28783bf0f59 0x13ba028c55300a1 0x104658383ed0822) (w 0x16421a0c4cb0681 0x30f422a4af58b4e 0x2b6e2ad8ada88ab 0x2aba4c7c005131d)))) (q (q (q (w 0x132c1d44aaf8986 0x16e62ad85b88753 0x266a1b6c14306d9 0x27544c6499b898e) (w 0x25062aa894093ab 0x22c211bc047046d 0x4d44e548b18aa6 0xae09a802a9397)) (q (w 0x15025bdc3971355 0x7dc04a41c18382 0x15062a988f4812b 0x16e247ac5bf0065) (w 0x132408c45b98996 0x8de00182368233 0x29aa015c1050055 0x131c2a04a6b8986))) (q (q (w 0x7f43f881328a83 0xc5418047f180d2 0x300e2ad8cb89783 0x2442623c4870961) (w 0xdac5c2491180ca 0x169c29283010bbe 0x14960fb8cc286d7 0x1092625c75310e9)) (q (w 0x7b400a4c4f80ba 0x3144261801498a3 0x28641dd8bcc98ab 0x1cfa1ddcaaf0986) (w 0x2bb4262813f16c2 0x2ae417a806b1382 0x51c0a28c55026e 0xbc46288015098a))))))) (q (q (q (q (q (q (w 0x1aa662686a8802b 0x1cfe38c883512e1 0x17a250cc16f0ead 0xa2452f84c309f6) (w 0x21ac099828d1ad6 0x51c389806b002a 0x1ac33544fb826e 0x25c437d466b8e12)) (q (w 0x2e8c3358c4d0196 0x33a45cb825f0b1e 0x1384144828d0476 0x5445b842909ca) (w 0x4dc178813f028e 0x31642628c4289c3 0x1d5a270c8b709c2 0x5740bd86190636))) (q (q (w 0x4dc035828d130e 0x1384178813f0e8e 0x1b7a18dc77d0faa 0x2d344c386190ffe) (w 0xa340ae817b0eae 0x138418d86fd0e06 0x4fc0a3813706e6 0x51c388431b85e2)) (q (w 0x16ec44a44e185e2 0x5dc2e6840b107e 0x5de00a828d02f6 0x180c3638b4f09f5) (w 0x4fc0f1863b1002 0x5dc28784e102ba 0xa340bd8757169a 0xdcc17881470636)))) (q (q (q (w 0x4fe17781f7026e 0x4fc18d85790029 0x56c10789f0827f 0x545308c331486) (w 0x260c62385e082ef 0x2e0c10781d1058e 0x2e5c0ca85b302b6 0x2b541778177051a)) (q (w 0x178218dc015027e 0x5ec0a3823309ca 0x4fc14682f1032a 0x5da09fc2ef0636) (w 0x4fc61a82ef1622 0x5dc09f850482ef 0x9dc67c85cc82ef 0x2c440bb88e31892))) (q (q (w 0x8ce00a828715f2 0x2c44119860d1125 0x19ca119c01515f2 0xc6e57c823302f2) (w 0x5dc18d8ce90511 0x2be411980151622 0xc6e5d98b968467 0x2fb2205c9dd1551)) (q (w 0x54471815719f2 0x4fc3e144e182ee 0xdcc1f6832289cb 0x13841198003026e) (w 0x1ac3e6840b0f5a 0x277425b440b826e 0xc8c5d98be0896f 0x5409b83730512))))) (q (q (q (q (w 0x102c25b82330006 0x23c3ab83731232 0x1f5409b806b09ca 0x23e09f81ed0e22) (w 0x5dc41f8a5f1559 0x79c00a808f051a 0xa3200ac6b9011e 0x8cc00180150ec2)) (q (w 0xa340bd8c34802b 0x331200ac13f002a 0x54617875703da 0x4fe0a38992811f) (w 0x2d340a3cbf30519 0xdcc0fb821d0eae 0x54047813f026e 0x156c650401585de))) (q (q (w 0x4de40d877c811f 0x1a8c26a413f8992 0x188c3f487c302ef 0x7b63be81e78d92) (w 0xc0210ec90102b5 0x2edc2a1884307ce 0x2dc18b831f17a6 0x86445a81730afa)) (q (w 0x1982119c5e70a46 0xc8e1678a41095e 0xf9e167887d1365 0x179c3148cbf16b9) (w 0x3ec32e440b8362 0x1ed43bc878b059e 0x10409744af8f96 0x1e02088c1150222)))) (q (q (q (w 0x7b225bc71f054e 0x31fa270c4c9098a 0x24644d544e58282 0x141626287c289f7) (w 0x179c18083171515 0x1da414d8420862f 0x16422bcc72d0fb2 0x16c09645b38b96)) (q (w 0x1cb412e895a8b77 0x198669987568c1b 0x1c2a335cbff0bc1 0x1c0c382871910d2) (w 0x1e6407d87728ce7 0x1c2607d877c8d73 0xc8c3b947618f72 0xc5a400c7990f36))) (q (q (w 0x169c2f085450a92 0x16cc283483f987a 0x56a2d9c5e7083a 0x16cc2de883f13f6) (w 0x20fe20c859115a6 0x21a62f3841d0a19 0x15e21c2c9f50709 0xc5a2bcc173005a)) (q (w 0xe142bc815b1686 0x30f426285a710d2 0x20fc2c8859915a6 0x22f43c743178832) (w 0x16cc4d343858efa 0xc5e5698419062e 0x1f043b280790eb9 0x133453345798f36)))))) (q (q (q (q (q (w 0x358c4e380c28b67 0x1dfc1f387908187 0x2cca41fc7e10f76 0x202c0994869872a) (w 0x9842cb46238c46 0x350446e486b87e2 0x21f60aa85e71866 0x542449c1ff1425)) (q (w 0x4a4096800900aa 0x18ec301813301ce 0x20fc3e2489583c6 0x20fc0ff8894907f) (w 0x13242668d35027e 0x1d5c05c802d187a 0x30452f8015098a 0x5740ba816f005a))) (q (q (w 0x2b4c43e8a05098a 0x4bc09f416f851a 0x8943ab8151169a 0x13142668213039e) (w 0xb40608015187a 0x45241fc4c50426 0x454094487d808e 0x15e02d805702a2)) (q (w 0x225647781ad03e9 0x1e3c62688bd11c9 0x2f8c0f8877d03ee 0x56c69b801502f2) (w 0x4fc03282890476 0x5bc50284cd0bce 0x13ea45ac4c9051a 0x8ec257815b0422)))) (q (q (q (w 0x7c40ad89a90ade 0x13ee11d84af0bce 0x1ee43be83e70f1d 0x194471c7db11bb) (w 0x8ec257896d09f6 0x5426484cd0b26 0x1314016817902de 0x10c42de44af851a)) (q (w 0x12be56984af09f7 0x7c409681ad0229 0x5445c980570422 0x5402b8179025e) (w 0x614091812c822b 0x179c0ad8057022a 0x131418b8c3d0992 0x22d4146816f002a))) (q (q (w 0x281456984af0182 0x10644d3405794be 0x7441e78371146a 0x2d7c6998ad9039e) (w 0x179c61e84c5099a 0x5be2f38802822b 0x454257c4191601 0xc002801b06a2)) (q (w 0x2b4c2668183030e 0x55402b84c9062e 0x60e2f38894822b 0x1945a681878eae) (w 0x200e05a887c8b27 0x22343518beb0f85 0x61a44ac6150fd2 0x225431180651a6a))))) (q (q (q (q (w 0x1b243be878f117a 0x2e942c981ec830f 0x132426685e7030e 0x16f42cc8115098a) (w 0x61e56980570af6 0x299a0f6c20f0059 0x2c2c3ab820f80f2 0x61c0f684e100ca)) (q (w 0x15c08a84c5099a 0x2cc443489aa830f 0x7b459684c50b66 0x1a62270c4c500ae) (w 0x138459887db08e2 0x131402b81ed0992 0x14003808c83db 0x54409480c1011b))) (q (q (w 0x4b4058859689c3 0x16c0408b9307e2 0x164e2648803187a 0x138402b84fb0af5) (w 0x60c26488030b26 0x2b4c0c381ed022a 0x138626684c5187a 0x2c606080b1138d)) (q (w 0x54409480b50221 0x7b40c38c3d0992 0x1314270802d0162 0x2d425741ed95a6) (w 0x7b402d812d00ae 0x61c270802d0162 0x61e5698c3d098a 0x2e1c0a885bb0299)))) (q (q (q (w 0x2c40c38c3d098a 0x29418041ed95a6 0xe342bf83711232 0x242bc83511356) (w 0x6840e481cb035e 0x55425382c70eae 0x349c0f687150d92 0x30f426284cd0bce)) (q (w 0x21ac02b84c9062e 0x29656980b1030e 0x2d343ab81ab03e9 0x1e433041ed80ca) (w 0x179c58b806503da 0x39c2668a67099a 0x61c08a8057014a 0xf3c1b88424814b))) (q (q (w 0x7bc0e782110426 0xf4431481ab06a2 0x4540c380a5005a 0x131426685e702aa) (w 0x15c2648317187a 0x15bc5bd8710814b 0x13343e181158f3e 0x2e420c3c4c50992)) (q (w 0x56c262802d0bce 0x61e43580a5030e 0xc621a8c0c90e69 0x1e7a0c3c057030e) (w 0x135c432856f1526 0x1f0c26484cd0faa 0x19243ab43cf898a 0x7dc10c822b0c7a))))))))) (q (q (q (q (q (q (q (q (w 0x56c2f38a8708a2 0x61c2bd85bd079e 0x2b4c2668057014a 0x2ef40464057862e) (w 0x29610c81f11282 0xd0c0c3c8ab1a35 0x113c20b846d08de 0x6dc052422b81f6)) (q (w 0x8ac1ea8b01000e 0x1fdc32b872d005a 0x135c22988ad10ca 0x1da43be87d9130a) (w 0x13143dc85e70f3e 0x56c3e184c9099a 0x15ec2d38ad3098a 0x30f45fe831700ae))) (q (q (w 0x267446540a580ae 0x179c0aa8545107e 0x15c18b8ad3187a 0x350446541b7940a) (w 0x356a115c5e70afa 0xd0e2f383011466 0x13345a68061027d 0x13140168015187a)) (q (w 0x8ac2a1815b0686 0x2b2401687570162 0x15c18b8ad30bce 0x30ec05281b7098a) (w 0x2972030c0a5036e 0x2b4c61e8061085a 0x15c61e88fb00ae 0x15c61e85de80c3)))) (q (q (q (w 0x1f7c646872e814b 0x2e422886691026 0x30cc56441b7802a 0x5542f381b70eae) (w 0x1314624802c836f 0xa340cb809e8457 0x30cc37a8065169a 0x226c3d0419788a2)) (q (w 0x65c17281ff0d6e 0x135c22986030fee 0x30cc56487570172 0xdbc0aa80150bce) (w 0x6dc2f0854d06ce 0xc5c61e80a50b32 0x18426484cd00ae 0x2961158155098a))) (q (q (w 0x29405cc41915e9 0x26c5a640a580ae 0x48c096813f029a 0x1d5c0c2852d0162) (w 0x13142f381f1005a 0x2c0c00a831715a6 0x56c2f081d103a6 0x132402b80a5187a)) (q (w 0x4b409f409b899a 0x17840e98ad30162 0x15c0528c3d02b6 0x2c6264880300ca) (w 0x38609680e10255 0x200c0588137187a 0x56c2f081d300ca 0x132461e8057014a))))) (q (q (q (q (w 0x29404d828c814b 0x1f243f68ab28137 0x2fa43ad40a58f8a 0x1e4414b87de8163) (w 0x134c46b813f8ed6 0x166426680a50d16 0x169c18b84530fee 0x131402b809b0af6)) (q (w 0x235c3e140a580c2 0x18603084c50faa 0x1cf40cbc4730e95 0x1e9432b872312d6) (w 0x1843cc879b0ebe 0x169c22987f7014a 0x133404d857b0b32 0x18602b84c50992))) (q (q (w 0x4ca04dc0b900ad 0x179c4db40a580ca 0x165c42180608173 0xa5c48c8664836f) (w 0x1f0c3ec87690faa 0x12c420543438f1e 0x10640db43cf821e 0x840408ad6836f)) (q (w 0x13140db802702e2 0x2b4c2c880c3083a 0x25541e782c70362 0x132418b886b0832) (w 0x7dc1a140c380c2 0x2042a18531033e 0x9c0b88021084a 0x30340618a15036e)))) (q (q (q (w 0x26c18b84c5085e 0x178420c8955083a 0x13340308c3d00ae 0x153410c88d2804f) (w 0x179c013844705f6 0x55404d8ad3098a 0x93c61e80570bc2 0x184262841912aa)) (q (w 0x1834335815a804f 0x7440f74081805a 0x19ac0d5825d0bc2 0x184013808102b6) (w 0x13142f3831700ae 0x15e2778027987a 0x135c3018d350265 0x39c040c75700c3))) (q (q (w 0x5f40f6409b858e 0x180c364813314e2 0x1f0c48c84d71356 0x26c5af8ad90422) (w 0x132426685e700ae 0x16342ef815b098a 0xb1c0738c3d004e 0x26e1a8876e80af)) (q (w 0x2cc4061c38d0a21 0x2a4a0b8c5e70afe 0x2194599869908fa 0xe545c387c6833f) (w 0x57428587d50a1e 0x67c31d86cd03ca 0x1e7c26485e700f2 0xc7c0b887c3099a)))))) (q (q (q (q (q (w 0x24277802d0eae 0x73415f8b83035e 0x131402b81a10356 0x177c12e826102b6) (w 0x15e61e80270b1a 0x4ca0b8c1ab0585 0x1d5c26b8603041e 0x13142668171005a)) (q (w 0x56c02b82c501ce 0x4cc3f4817682e3 0x1b243e1807902ef 0x21bc44487570f3e) (w 0x131426681711576 0x19ac26482c501ce 0x13bc61e815b00ae 0x1c243094057804e))) (q (q (w 0x67e2b781718e22 0x1e40b88a7903cd 0x1f0c3be879f0ade 0x2d6c3ad41718f72) (w 0x5c43ab41b78d96 0x131426484cd176a 0x56c61e8b1500ae 0x17842a4842482e3)) (q (w 0x1e120f3cc3d02b6 0x23720f6c7a71002 0x7b448c867300d6 0x84c10887c30fb6) (w 0x2eac3de41ed83ee 0x1dcc1d6878483df 0x1e3c1d6877c841f 0x1ee423884090d4a)))) (q (q (q (w 0x228c09542618fb6 0xafe09a805b015e 0xf24107c20f1309 0xe342bf8961166a) (w 0x9860f687c304c2 0xf440be82bf026d 0x132461e81ed04c2 0xb427785e7099a)) (q (w 0x181a09bc065098a 0x1e3c311877d117a 0xa5c51e417d8d92 0x2764070817c857f) (w 0x7c40328137011a 0x98429c8b0303a6 0x79c0f68c3d0bce 0x56c02b8171005a))) (q (q (w 0x133426484c5004e 0x6dc393408d8632 0x1da43ab80790192 0x177c2c6828881c3) (w 0x22a43ab4137987a 0xf9c0fb80651a6a 0x1e3c2f387b90646 0x1f6c3be84c9099a)) (q (w 0x131409b84ef0f86 0x5f6588802c826f 0x15c0b881370119 0x179c5c74057804e) (w 0x1ac365408d842e 0x1e243c287050ee2 0x5c622b878a826f 0x6de3cc89750f4d))))) (q (q (q (q (w 0x15c01389fb09dd 0x79e20e852683a7 0x1b2a0f6c1d30631 0x134c3b98a130a4a) (w 0x1c02130c7990f0a 0x7cc0fb821714ae 0x1ee218bc06500d6 0x98418b877d0d96)) (q (w 0x1b2c488813684c3 0x79c13087890ee2 0x179c0f6802d02e6 0x15c26284c9099a) (w 0x79e0e9802709de 0x1e2c3e28cbb0e19 0x1e7c40685110d8e 0x2a6416241ed97ce))) (q (q (w 0x194130c4d70c06 0x179c10b80b903e6 0x15c277817303ce 0x29f40f640b9804e) (w 0x13342f380b9083a 0x13bc02b8173098a 0x13140e9824f004e 0x79e23887a68173)) (q (w 0x230a0f6c0790f41 0x9c27780b90466 0x1634372424f80ae 0x107428543178bbe) (w 0x148c2f380b7032a 0x9842c685de863f 0x13bc05c8c3d063e 0x3841278057004e)))) (q (q (q (w 0x2e411984c5005a 0x9c27781d300ae 0x2e6266879f0992 0x54070c0e10f3d) (w 0x2dc119802d062e 0x131426484cd09de 0x15c1148155187a 0xb205bc0b9004e)) (q (w 0x15c05c84c5181a 0x13bc5e28ae883a7 0xc5a114c1550bce 0x15c0aa8c3d181a) (w 0x8a2119c0270172 0x133411980e1042a 0x5402b80270992 0x1d2a013c1d30172))) (q (q (w 0x2f9c28840578d92 0x1f0c02b82f10276 0x131405c80b7099a 0x4ba013c0270992) (w 0x9c05e8c3d189e 0x16bc3f140b7826a 0x139438c40b98b56 0xb44b586c916f6)) (q (w 0x1dbc3d380c90e6a 0x131426484cd0bbe 0x1c62070c505187a 0x25ac0a086c916f6) (w 0x2f3c09d86c88283 0x1cd414d85e505aa 0x1dbc3d382f10282 0x3842cc85af0172))))))) (q (q (q (q (q (q (w 0x9c26284c9099a 0x173c08a40b98a0a 0x7844b7862281c3 0x1354356863d1056) (w 0x4ec3ab86c900f2 0xbbc0fb82f10436 0x173c0db85cf01c2 0x141426284c9099a)) (q (w 0x1c9a070c0270172 0x1d8a08ac0c912ea 0x2e408a813b92ea 0x1dda08ac4c90a0a) (w 0x50611d8257096a 0x184c4b0886d0e15 0x1d043cc86a91356 0x5042ca83f10c42))) (q (q (w 0x1b2428284cd0e82 0x173c264802712d6 0x2e42828975098a 0x15a05cc0e1022a) (w 0x141461e84c90bbe 0x132402b40e1898a 0x131401380e10b5e 0x1e447140578a0a)) (q (w 0x2a7c12b85050172 0x3862648c3d004e 0x4563c783230ef9 0x1e543318a350fc5) (w 0x152c1b881150ede 0x2ea40fb821f0132 0x154097812d1392 0x56426485e7033e)))) (q (q (q (w 0x30f402b8a9f0a0a 0x9c12c827504ae 0x26605c80e10eae 0x1a64167843103dd) (w 0x1d8c3c487bf0eee 0x1d6a0a0c4c9022b 0x67e424876f075a 0x5c4238881f0d95)) (q (w 0x1e020b8c7950ee2 0x5c40cf87e3075a 0x261422988ad0bfe 0x10c44ba809a82e3) (w 0x1314264814102e2 0x30f454f80b90a0a 0x26e01382570476 0x179c4718099156d))) (q (q (w 0x30f454f85050992 0x1d5c04d815d04ae 0x26601380b901c2 0x45204dc1ef0ec5) (w 0x2e428284c90132 0x9c12b8c3d153e 0x1e6410787a68133 0x2e428284c9099a)) (q (w 0x9c12b8c3d153e 0x446088812881c3 0x1f8204cc09901c1 0xe341ca873517a2) (w 0x2dc34c851108e2 0x20342f389af1aaa 0x1d2c68584d70c06 0x2a7c04c82c501ce))))) (q (q (q (q (w 0x141461e802700ae 0x79c3cc40578992 0x15c5f887888133 0x141405c874b0132) (w 0x30f454f84cd0992 0x106452d4057804e 0x61a02bc02700ae 0x11bc3b784a300de)) (q (w 0x1a8c02b847108da 0x26426b8603101a 0x141461e8027153e 0x1c9a04cc4cd0992) (w 0x26c63680b78862 0x1e243df8777059e 0x2e461e8a9f0ec6 0x15c26480270a0a))) (q (q (w 0x15c04c874a80af 0x15e282880d0cbe 0x9e02b8cf1004d 0x7d202bc30b0739) (w 0x7f438540998fce 0x2e62ad87568137 0x3862328b3708d1 0x307208ac34b0ae5)) (q (w 0x29bc3d0412984a6 0x1e441ca87848283 0x61e3ac87ee82e3 0x135440283931929) (w 0x2b140e285f4833f 0xbac174818f0bb2 0xadc01d8cd4836f 0x14cc04841d38572)))) (q (q (q (w 0x2462a9831111ee 0x79e24e8947126d 0x1f620f7c9bf1271 0x83e3c7876911f2) (w 0x1e443c68a950f25 0x86e5c287d6842b 0x1fbc30586030069 0x202a01ac4db09ae)) (q (w 0x187452a4229989a 0x1cf416687848467 0x206c50782ea849f 0x11443028669059a) (w 0x1d5c03c881a84af 0x1e3c3be874704ae 0x130c11485e715ce 0x96661487d484af))) (q (q (w 0x180c3af89af0e01 0x315a130c4d701b2 0x5426282f1028a 0xa543c4414584ae) (w 0x25ac11942578e4e 0x1741ee429b828a 0x13740978bbb00bb 0x4be0a282330272)) (q (w 0x514119846707b9 0x1f644d2850a85e3 0x18f43fb81e302ba 0x48c190845108a6) (w 0x136417d836f0256 0x130c26285e70a9a 0x131c5a685990272 0xc5c2a183dc862f)))))) (q (q (q (q (q (w 0x8cc2ef85e10536 0x4aa14dc14509ba 0x10ec190836f0246 0x67410c850b0a9a) (w 0xa6c3ab817317a6 0x130c26284c70bce 0x17840a282330272 0x57436f419d89ba)) (q (w 0x8cc1ee8543051a 0x31243ab84c7169a 0x2ec5c684ef1602 0x114431e85ad1776) (w 0x23fc178815b033a 0x8cc09c85e10bbe 0x21f20cec4dd028a 0xdbc04e812b015e))) (q (q (w 0x67401483dd06ce 0x130c2f082f102b6 0x514119813909ba 0x56405e812e815f) (w 0x2ba05ec1450466 0x2be11980bd087a 0x2f63c884d912ed 0x4be26282890f0d)) (q (w 0x1ee43d68b530fad 0x1e645a987a2833b 0x8ec0ce42338f2e 0x13742ef8599025e) (w 0x1c82097c4c50986 0x31ac09f419d8196 0x131408d429b85d2 0xe6458242f18ed2)))) (q (q (q (w 0x4bc52f82f0862f 0x126449e40af815e 0x5642ef88ff025f 0xc7e0ff856885e3) (w 0x12c4610832505e5 0x2eb40e682c70586 0x2bc178849d090e 0x12541fc8499125a)) (q (w 0xbc424381cd15d6 0xbc424a8113015e 0xc8449e8b628643 0x2d8a190c49902b2) (w 0x8ca097c159025e 0xb14427823b0b32 0x1e5c25f80e7058e 0x12643cc87a31272))) (q (q (w 0x2c920acc48708d6 0x11ac1ed84bf13ce 0x8ce3d682f10b32 0xb1c07384bf0f59) (w 0xbc42358233109e 0x2bbc3ba42338fae 0x4bc29c83170e16 0x1eec3d484db0c02)) (q (w 0x13442e7823310aa 0xc840ac80af090e 0x126449c801505e2 0x4bc49e85b6825f) (w 0x8d2097ca5f0932 0x2dd20acc1cf013a 0x17d2119c005004e 0xa441498ac70c4e))))) (q (q (q (q (w 0xc0447b8a8c85e3 0x24c11085108647 0xd0e4e089868443 0x886110836f80d2) (w 0x886110836f0e85 0xdf21b7c49f0d61 0x65446443718d06 0x1bea1d6cb3f1742)) (q (w 0x543c743cf886a 0xf6c07d841687a3 0xfc62ab899887cf 0xfe60fe806912ed) (w 0x20bc3ab84510e22 0x14443e2440b87a2 0xedc06187c28833 0x94425828c883b))) (q (q (w 0x275a217c023004b 0x24bc14644479562 0x34cc10b8c9c88af 0x11f62ad817903e6) (w 0xb1c1288c911561 0x28c04e805b050a 0x28224ac01f0032 0x156c1638ab11542)) (q (w 0x125604184950712 0x156c1638025088d 0x111c16340258106 0x126446781f28933) (w 0xa14041809304a2 0x941c4801f0032 0x41c0418495026a 0x66205841d0996)))) (q (q (q (w 0x1d12012c4cb1671 0x201a083c7d305ba 0x1b6c3ec87db16fa 0x1f544098107101a) (w 0x24d44f98044892b 0x30ac190821c808b 0x23fc2ef449f94be 0xa24223825108ba)) (q (w 0x297c001828d002e 0x132c1c4855b08ae 0x10fc0a6445d8106 0x122c24f80630602) (w 0x26241468289002e 0x297c00a8aa508ba 0x132c22b85ed0692 0xc2058083083a))) (q (q (w 0xa246748494829b 0x53400c842f0042 0xe242ad85530eae 0x107446a8a5f0bda) (w 0xc205808307a2 0x151c1a740198996 0x154c001801d0afe 0x102e4178638829b)) (q (w 0x102a20ec8050f81 0x1a437a440b9672 0xbd43ab81fd08a2 0x297c27842f5805a) (w 0xbd41e8442f87e2 0x217217ac40b098e 0xbd617a817910c6 0x102e3e489c30f89)))))))) (q (q (q (q (q (q (q (w 0x64002825d0ae1 0x1f24154872884bb 0xedc28884190f82 0xbd41e8838d0772) (w 0xa9c205445d8eae 0x145a205c7c90e52 0x171c3ee81c30802 0x17241548c8d1426)) (q (w 0x1b6c2288669054e 0x14443a58357101a 0x231224ac3d11226 0x204c5cf8565073e) (w 0x1c9c399872f08da 0x14443a58357092a 0x203436383d10816 0xa9c2b2440b8032))) (q (q (w 0x1f443e787c10e56 0x1caa205c3d10816 0x25e3e887cf012e 0x26f42e38321175d) (w 0x203436d82a70552 0x114433480970816 0x16741d242a987a2 0x2e7c403830906b2)) (q (w 0x1cbc49881ff104a 0xaa439387250e62 0x135c34a809316d6 0x134440686db0d8e) (w 0x19a404b82f50816 0xf441b9801908a2 0x1c6a04bc25d0eae 0x239c513813d01de)))) (q (q (q (w 0x131c33d890f067e 0x6439382f50106 0x11b40ee42a98e4a 0x14443a5830906ae) (w 0x1a6c15487291262 0x1cac39884d70d2a 0x24c1b987270e4a 0x2cf42af801905ea)) (q (w 0x24e12e845d012e 0x94402289f31959 0x7c4878023050a 0x154c04183b90712) (w 0x116049802d05ea 0x19ec21a869d00c5 0xee402284c70286 0x24c01180830006))) (q (q (w 0xdb4051404585ea 0x2f02031c3b70286 0x2b2c0108441081a 0x28c0ac8231032a) (w 0x54041802300c6 0x11461982308043 0x7246074097802a 0xb400c8457012e)) (q (w 0x4d4041802300c6 0x24c17a80450042 0xb45e48456812f 0x566041802300c6) (w 0x27c0ac81cb058d 0x8409a84b1012e 0x20c01180450032 0x193a010c09305ea))))) (q (q (q (q (w 0x20cc412856b04de 0x107420c81ff1026 0x19a426b886504f6 0x71c18f409788a2) (w 0xe3420c80971026 0x203436380630042 0x24c06f8023008a 0x1d5c17a808307a2)) (q (w 0xbd4041847d085e 0x20c4b484468043 0x1160018c1f0046 0x10fc21b8b9d1045) (w 0x307c17a8083087a 0x24e01085ed0006 0x209c08781350cf9 0x33a45cb85b1058e))) (q (q (w 0x1140ad80930aa6 0x297c146828904a2 0xc002831d0046 0x262417a80830032) (w 0xbcc48340238042 0x209c1c18499069e 0x154c6748b970b62 0x17b417a80830006)) (q (w 0xa3400b8a5f0032 0x303a022c0210512 0x33a4223834f08ce 0xc4138ba50706) (w 0x2e5a049c0170106 0x257204bcce90b62 0xee44f9814d098e 0x5c0418093012e)))) (q (q (q (w 0x17b46138251008a 0x5452f828d0512 0x8c01082f50032 0x329c00cc82f192e) (w 0x8600181790ab6 0x8e3bc84c10f95 0x404022c4c10fb5 0x272c41040238046)) (q (w 0x24e0fb891f0106 0x1c0c04bc3f908a1 0x15fc0fb89f3008a 0xb41ae8a3a81bf) (w 0xa3400f801b0042 0xda41b381d4803f 0xcdc4138301046a 0xc0dc8553002a))) (q (q (w 0xf443ac80228203 0x24c011414d8032 0x53434e81351786 0x1d5c00c83d1002a) (w 0x6c1b1834906be 0x16a40808457002e 0x9dc486815b155a 0xa240bf8553172e)) (q (w 0x641468175003e 0x5e51d8021005a 0x1de43e286670f95 0x8e0ff8044803f) (w 0x5c50540458faa 0x4064098b2a8127 0x2c4c114865d18b1 0x24f453d8363025a)))))) (q (q (q (q (q (w 0xf44091823b0872 0x115c002843d0182 0x2bea096c113098e 0x16ac2d3812d192e) (w 0x4b600285a907ea 0x4b464b84ef0b21 0x4b6219800507ea 0x15020a6c0030cf1)) (q (w 0x290408081f71266 0x4062288669059e 0x29ec1b082670511 0x740028439127a) (w 0x131c0808a7f154e 0x10f41e887ad192e 0x406096814d0eae 0xa244f88277172d))) (q (q (w 0x4042a9828d02ea 0x3164096814d192e 0x115a080c429087a 0x6408084c70c6e) (w 0x2c82080caa70852 0x22c117828b0a5e 0xc542948a971692 0x1454283010646)) (q (w 0x5c0108019002a 0x132c27786f90202 0x22e2458c970aa6 0x2a0c29589430519) (w 0x154c64b801d0116 0x37a045c0210996 0xc1e88553168a 0x6404580210eae)))) (q (q (q (w 0x2e1206fc28904aa 0x9540ad80df0a8a 0x2a3c22140df8512 0x37c28185cd067a) (w 0x64001800502ea 0xa240458101002e 0xa342f68c2d0706 0x1b2416984fe802f)) (q (w 0x30414581270476 0x267452f8cf10246 0xd841b187571512 0x6c0a8833f0692) (w 0xf5449f80650112 0x7451a8431085a 0x24ec58c8abf135a 0x540028017099a))) (q (q (w 0x28d200bc5530202 0x173200ec0170756 0x27bc67285e30aea 0x1bcc26087430f96) (w 0x14441d887791636 0x641e880210eae 0x40400b838d003a 0xa3418d8288802f)) (q (w 0x7600b8c971276 0x28d42a4848f0bc1 0xa2446d8c2719d2 0x325c00c8a5f051a) (w 0x740494017802e 0x1fd200bc101002e 0x156c655401d91ee 0x22e0578aee8043))))) (q (q (q (q (w 0x13044d585631389 0xd610580348127 0x1e3a060c1e91625 0x2afa06fc7110416) (w 0x40658e818114ee 0x2f92091c2551249 0x174a093ca750dae 0x2ee2096c5610ac6)) (q (w 0xef40f3849700b6 0x127405784e9137e 0x5d65668ce282b3 0x19d20c0c4931831) (w 0x1d2c288846d0726 0x6e626b886512fe 0x71e0fd82a31425 0x131c66c836d15c1))) (q (q (w 0x3d405684168393 0x38a07ac4d70d36 0xfec33a40e3826a 0x11ac37783788397) (w 0x7562348463067e 0xcfc3518ae308bd 0x39c09986850fd2 0x280c2f041d583aa)) (q (w 0x79e2aa8a1a83bb 0xa220f4c1c50a7d 0xcb40c8421d843a 0x54c645874a8323) (w 0x2b0c1e182030742 0x23d2117c80d0cbe 0xe22118c17902f6 0x15542c081f309fa)))) (q (q (q (w 0x976153804a846b 0x1bea133c2fb1175 0x82c260427783fa 0x11b42378624850b) (w 0xb4e58387d68553 0xbce380806b0ebd 0x1da217ac0150631 0x334394431b802a)) (q (w 0x121c4cd83ba819b 0xc7e45b81ea863b 0xe1a190c48719a1 0x1f5a191c553076a) (w 0x12143eb43378b2e 0x1f541008710867b 0xd6651885088403 0xae21aec8391545))) (q (q (w 0xb7a120c2d10482 0x1f5a168c61f0cb2 0x1ac55442df90c2 0x8ce11987d686cf) (w 0x1dfc3c8883b0fdd 0xa9429d85c086d3 0x1dca173c2e7053e 0x2c9c3d387990eaa)) (q (w 0xe9614287768743 0xae21d8c73f0f4d 0x74a1ddc0fb059e 0xfd60c782450522) (w 0xd2c2658a2916dd 0xfb61f687d68817 0x1f5a12ac2550fad 0x16543eb440d8b22))))))) (q (q (q (q (q (w 0x10be2c687d68833 0x1f5a132c58504c9 0xfac3eb44418b5a 0xfde2c283f687d7) (w 0x1f5a1f9c3f30fad 0x97c3eb44438b1e 0x115e49387d684bf 0x1f5a22ec58511fd)) (q (w 0x269c3eb447d9296 0x122e33687d6890b 0x1f5a24ac9a10fad 0x27dc3eb44979106) (w 0x127e46f87d68933 0x1f5a251c5851449 0x161450b44a794a6 0x12c64dd87d6895f))) (q (q (w 0x1f5a25acad30fad 0x2c343eb44d1947e 0x13862c28b1e89bb 0x2e02272c8a10fad) (w 0x16142db44f18b0a 0x13f641887d689f7 0x16d227fc5851521 0x314c3eb45038b0a)) (q (w 0x142663287d68a0b 0x1f5a285ccdb0fad 0x26543eb451793f2 0x14962c28ce88a47) (w 0x15da297c58513e1 0x29a43eb45318b0a 0x14ee4c087d68a67 0xb022a0c58511b5)))) (q (q (q (w 0x16141d442c18b0a 0x2d605a87d68753 0x1f5a090c1210fad 0x161410643e987d2) (w 0x151e2c28a6a841b 0x1f5a2a4c58511b1 0x2bd43eb454b9a9e 0x158652e87d68a9b)) (q (w 0x1f5a2b8c5f10fad 0xdac3eb445588aa 0x52e2c2814a86d7 0x1f5a208c4110fad) (w 0x1614443457399e2 0x3862c280e08aeb 0x1f5a2bbca9f0fad 0x3043eb4027804e))) (q (q (w 0xdbe1b787d68183 0x1f5a091c1230fad 0x355c38245798dc2 0xad40de82ea8af7) (w 0xa4413e85f50596 0xad630286690526 0x1e2a2bec83b0efd 0x26ac3e1401f803e)) (q (w 0x163633187d88b0b 0x1e3a2c7c29513a1 0x10c43ec45918fde 0x15a444f85668b27) (w 0x15a60ab8a428acf 0x1dca2cac39f16b1 0x165e3bf877911ae 0x3e40998039144d))))) (q (q (q (q (w 0x1d2c19482a90bd6 0x180c06880d70a22 0x10322d3c4d70d36 0x13140f745a987aa) (w 0x2bc4f48c1a83df 0xedc02e80a08b57 0x23ac16a405d86da 0x17742cc87d90f86)) (q (w 0x121c23585450446 0xe344ed84f88447 0xc2c22989ab0d66 0x15543ab816508d6) (w 0x1f3444585450672 0x154c2a887c30f3e 0x15143d682230672 0x24b2111c88b090e))) (q (q (w 0x123c111802707da 0x1e3c6a182e88447 0x178216ac4510cd2 0x151410d85450446) (w 0x1e2c14a8c368447 0x28ec26a85830e52 0x222c294848f0ea6 0x1a8c2a2846b090e)) (q (w 0xce61118531101a 0x17821b6c3c51439 0x88c27d85450672 0x151424e85e08447) (w 0x2e8410988c88673 0x3321e2cb4702aa 0x28d451d87ad0e96 0xce45fe846b0942)))) (w 0x19b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,6125540257300004097690147737665578),(10,1581239),(11,136903090692231),(12,963884132261617799),(14,614091105752682590642407858374),(15,76171182081788900721557551),(16,932345739992227975),(17,1134969232866893871),(18,16175030479),(19,14967038066),(21,72845861093901949281116299),(22,123160269013145),(23,900811744359817350),(25,9150621010532305518689),(26,279801652919531071514356432913),(33,34759827421229969580310534),(34,1135039051855257647),(36,14967038030),(37,139102985855032),(40,8892330559207405863110),(43,1540287703248683087),(44,544997681681326127),(46,68009715026031669142495374),(47,1085481323140030609),(48,13824811034),(49,8301967162414535393416),(61,23575750664013640577925126),(64,13825851418),(69,139103321661585),(70,1004398935513636999),(71,932341891634380939),(72,72845971954540616827347083),(73,4612194978517769265211),(74,8707908154457053339695),(75,4362461201),(76,8781582520427289559186),(77,8043428983966091583535),(82,19194306586),(87,16980386015),(88,9150449853955188408377),(90,124255217016946),(91,1121516168411824152),(92,16040714286),(94,130875075275209289555632142),(96,76169078846690581281251389),(97,1712225),(102,9335174030107010637879),(110,3173083188253268459526),(111,105562780868657),(112,67103463626397585247453299),(113,544756487922148345432622899340),(116,224852074258438),(122,6107512851),(126,27202970889757340920266758),(128,589329282504820464735093113000),(131,9298194926832661831741),(136,66498963696978244131782802),(137,123709286916303),(138,8191340770858311590027),(140,1139531116678127770),(141,1753143),(142,1139543211641471157),(143,138542827675707),(144,995415378846400626),(145,68312352552513623454531698),(146,54407565547911714012545164),(147,2535598340524442603861469882122289),(148,100617462079626),(150,4464634545524209098801),(151,1139534413333717165),(153,19193348110),(155,8043708263226202521664),(157,981884782714298422),(159,9150666030035837517881),(160,8855473096552094556231),(162,123710024925340),(163,100608535552014),(165,626471714886888568383459295347),(166,932347389729431687),(167,19647221518752543628550150),(169,222104838832168),(172,9335133488913398866065),(175,11437526291494759424041),(176,31131758528153741401669642),(179,9335151502766045298844),(181,1324114368627277863),(183,8892375601248845799566),(184,8855365002463449587776),(186,792301272364126094732904570886),(187,53332488175630),(190,1040454674191671449),(192,9335052420824390131869),(193,8228085622624029556878),(195,1080959577744744508),(200,33853797224876791600390188),(203,6510305309),(206,105563317526592),(207,1837662170403053647),(211,1819479541178261514),(217,102266461077675),(219,117279825469335655615569980),(220,224306882371663),(224,901317066687058527838989058091),(227,35737282355225),(228,8892402623948268970129),(229,224314666877000),(233,777444480735463047443700367400),(234,67103463608325457410908174),(238,1139531665829879979),(243,1085463728604979342),(244,4132561606655254863912),(245,1245239),(246,1080977167783157775),(247,123709487816849),(256,1360219038525284394),(262,9298276019114752237646),(263,1441288233086795824),(266,911198831170329078187952701488),(269,139104932954226),(270,1139531664286122152),(272,8855446047462982541329),(273,1139543211574140983),(275,435805674616520401644369838214),(276,119859250954267),(277,1004420926685913241),(278,16174817425),(279,37783396411916697859399697),(280,8191178623677325320289),(281,1035946125620830322),(282,596754201993319784273983955086),(283,67103279127421206809239691),(284,8855301943827094438029),(286,160950038792278780000107315206),(288,11585073224685896048666),(289,132506252378321),(295,7600923335263932358715),(297,12282405011),(298,100617462112370),(299,8043645190834743615543),(300,131954280636463),(302,1139531660124495897),(303,100617327632498),(304,927841588460838938),(305,950361788171845811),(306,819754100241612915),(307,76473708761184222754504909),(315,5608458752491461664792),(316,123709890978007),(322,563012080190840849),(333,792356587398761429513231892527),(336,216198623455821838),(340,1747449987975569480),(341,139104395944141),(346,130880534939451221971755034),(350,32438948806682),(351,11806479223652350386231),(352,569519521498012341689539149939),(360,37479061866046405835325480),(361,1017933926738837618),(362,136352327237687),(363,1842040971433844776),(367,1139547609016713330),(368,4787193425973211725244649044156556),(371,517290348698313165347014244998052143661104),(376,960732746783178471124440047654),(377,927841588460568591),(378,1581208),(380,216059672625224),(386,14967038042),(387,8276050093369543095791263295307786),(391,517946946456313882),(395,13577312604387052888081),(396,1491096),(397,1581110),(398,1139543211977171104),(399,15101075511),(400,1139534415481421978),(401,8892344075503846113422),(402,126458200121478),(407,8781636581217151434894),(408,8781650099713018028174),(409,1049465171377447046),(411,124258908258418),(413,8855274888140710928435),(414,68010268694097048326701170),(416,1085487920612253835),(417,3959660558),(424,138548666662967),(428,71939646596776408078753966),(430,166579165937681),(435,12322934004626561294353),(436,8855301948774091194416),(437,9335174025712856891506),(438,8892393620596902437009),(439,139102516387954),(440,1932087675817869326),(443,1504246261309063238),(444,1504246261309063182),(445,12322933991431280402446),(446,1504245711217672206),(447,71939314447281846440288422),(449,936862535504150670),(450,1135012671697158205),(462,188022327492678),(464,76170370343981557553160218),(466,65893319920804791843299345),(468,8080637788417044865139),(470,75264524664630714949877934),(471,1558296054712582170),(472,9298140911130561871996),(473,131945757810735),(477,11585118278275161350194),(478,123709286916241),(479,108207458002074610195423279),(480,1139543212916744401),(481,1441218405574451217),(482,75264524664630711997014131),(483,8892344075504718160017),(484,131947905556559),(485,119861130215514),(487,72846082666500015677177872),(488,1499200),(489,1080987069898653840),(491,846778493143672122828983975942),(494,15101165721),(495,1927641249855528986),(497,103375628089504463476916294),(499,12765664862997775466555),(500,8191345281055881543794),(501,120410819158130),(502,120410953375858),(503,1040451924875927699),(504,1040455772629557383),(505,120410684416114),(506,6368961361402918594352950725189678),(507,963886882650996851),(508,238048629874705),(511,7504798598752878630140239046606888),(515,139102986608851),(516,193520556802128),(517,8080619774019407945867),(518,134155586912370),(520,8191340775254881788018),(521,626472622171621152805172674760),(523,1558295504352788506),(524,134154512908402),(526,1585393527704830032),(528,8121122872),(530,14430077081),(535,134705409581170),(538,1085491220153868441),(544,139104664330354),(545,134704335839346),(547,62870562857093628412641416),(550,131955220553809),(551,1558296054712647739),(552,432),(553,420),(554,1099002568859426930),(555,986406529451376754),(558,136355884990579),(563,139101979648157),(570,138548934844507),(574,8338928240844812271730),(577,75264524673637914204881102),(578,9298276030116244635762),(581,102816619479154),(584,9150404801458388541468),(586,1121511768218574962),(587,139103322153074),(588,1139534964968824946),(589,1121520016166199441),(591,124259646742642),(593,549711876443425437826919530611),(595,1139547609620996210),(596,34156139337732942140547119),(598,1116998272919207993),(599,67103500542410331765948531),(600,9003029041347177382002),(601,12322861933837510909966),(602,15168348274),(603,9150422813657874776121),(604,517970588104056911),(605,113261375782927),(606,12322888959833657655343),(607,517964540790104090),(608,68723839295536),(616,8191345281052122964082),(617,9150512907648506642489),(618,23623114844),(619,428),(620,1080969473349263407),(621,424),(622,68312389450507019835555954),(624,69520097640890996618215539),(625,623996742093050392255105949896),(626,1139547610090455154),(629,1504253408134668358),(630,1000367381845531651190460612648),(632,9297807598024261525520),(635,827016490278240978391219650574),(637,1139547061341233267),(638,102816619511922),(639,9335169525958097338483),(640,83571004416057),(641,9335169510015111487603),(642,139104932921458),(644,120410952908914),(645,139104932823154),(648,794704),(651,1139534962821079154),(652,8191345281055679725702),(654,61146921975063847792725458119500890152),(656,1085494517279621265),(657,1121520564311597170),(658,76171514195260711783161971),(659,1121523314097250473),(662,126455515504777),(663,69520097640894297032425587),(664,1139543209829310579),(665,9335174029561080111218),(666,74962293209714411527602344),(667,15503646766),(669,1017933924591100018),(670,1585329197751697425),(671,4132561606655254822952),(672,981902930159394931),(675,626465670036393533157133615219),(676,842273197957398643),(677,76473745587107379573063794),(678,1139547610090717298),(679,9298244502719494168718),(686,562985691509047338),(688,76473745654662473360932978),(690,544997683828891704),(691,7464223873909382567510261274902572),(692,1139547611030405301),(693,62129386946608),(695,138553095626845),(696,1121528813870030962),(697,12282404978),(698,842273197487636595),(699,139102986346610),(700,1135043460707532914),(701,9150449851753615007760),(702,8855301948774091194429),(706,15033139280),(709,222654258888719),(710,136343804370992),(711,35738154885145),(712,12885393456),(713,14429659256),(714,34155733450810477121011761),(715,1080987069697179706),(721,113652751979878864227467348),(722,162181455118376),(723,517967289569173575),(724,134155586125907),(725,9335065932173229138073),(732,8080610766818475344011),(749,1139544862318362829),(757,213856219643910),(758,13356163207),(759,216055242899462),(761,218254266155014),(762,213308745809960),(763,34456636623030742931537938),(764,222652312666118),(765,224851335921670),(766,224853617901608),(767,3449143),(768,3481969),(769,3514655),(770,3547451),(772,1085494518957400233),(775,102816619585650),(776,1121528813870391469),(779,66528239034471),(781,9150593972441799458873),(783,218256548134952),(785,1288149352678916110),(789,3186983),(792,3186987),(794,2140020494574620327942),(798,3547439),(799,33851841631294956146851856),(800,563016481593065532),(801,3186995),(803,3088695),(805,3547447),(806,1080983769819512859),(808,3383611),(809,3416379),(813,16912228443),(814,32989308665882),(817,66524816007216),(819,563012080190840879),(820,3547457),(823,37480131907821365445066780),(824,3318091),(826,224306009833544),(831,132504104411152),(832,3481935),(833,3514703),(839,3187027),(841,3449175),(842,3514711),(843,436899747497394202),(845,3514715),(848,549710062648836114465542234251),(851,26391433527334),(853,8191340772507713495179),(855,9335052421375286984909),(857,3449191),(858,3481959),(860,981897980947316763),(863,102816619380883),(865,4132561611054912176177),(866,7627097208897392872371151748735037),(868,1135030266030686301),(869,6107389966),(871,3416435),(872,3449203),(874,4575337528514627559521),(876,1441187618846343197),(878,463901001410535438),(879,11142914363599129722894),(881,1085498366912733360),(882,102816284000428),(884,53332421484570),(885,9298023790046486437952),(886,68725987041360),(888,32989308600346),(889,35738087718941),(890,1950159247186976782),(891,1071976572511707337),(895,1044962122311065775),(900,12482994203),(910,1116992773347090489),(933,794716),(936,819750799357165583),(938,562999985562935343),(940,1080959577744744497),(942,463901001343385614),(944,14631256091),(963,1753270),(981,126458199982182),(983,131955757875312),(1010,8781650092016033931406),(1012,3383583),(1013,2629919),(1015,4362567728),(1016,292766964282245137),(1017,8191286726563405881489),(1018,614091105752682590642139422918),(1019,3449209),(1020,3088705),(1021,1008908577555570715),(1022,66528037625912),(1023,3481903),(1026,23623114832),(1027,1693419988130340967),(1028,1035947773545725979),(1030,413),(1031,1117024664621293736),(1032,792372901440366748789819793422),(1033,62126769537071),(1034,12322888959833724805134),(1035,1288149352678817839),(1036,16175054894),(1038,8121024568),(1043,116562259992721),(1044,842273746907775115),(1045,3547423),(1046,11142297321521979711530),(1047,12282355847),(1049,1441214007528063023),(1050,1135026965348057115),(1051,35737886384145),(1054,96722109214379864847237176),(1056,157236270161934),(1058,8043712770668483002454),(1059,282266651374322594358569009170),(1060,11437526296992653131814),(1062,4132561616001103659048),(1064,2629947),(1065,220455571390504),(1067,127008023109774),(1068,1013430877135569050),(1069,931027632500577751654765961241),(1071,1918668573440794230794),(1074,3514721),(1075,9150666050929243381857),(1079,102814874558598),(1080,71333523232276441975726225),(1081,927843781712404495),(1082,1040449725382910154),(1083,1139534414675706009),(1084,139103322218696),(1085,1139531116141191322),(1087,8818507551366299836550),(1088,8302034753246746378393),(1090,1121528812259319953),(1093,139103053766856),(1094,3416445),(1095,68008792688825782694953014),(1096,126458199736422),(1097,62126769504303),(1099,6107144206),(1100,8191340772507981660298),(1102,14899863727),(1106,842273747645841542),(1107,517946396431958042),(1109,193520556695625),(1111,76472638732920062094139546),(1112,76473708761179823164465352),(1113,13208692982035885383750),(1115,15101075609),(1116,1040432130981970062),(1119,138548934615101),(1120,13208413754460270542886),(1123,932347939015483531),(1125,74962293218737005958398120),(1126,1035930179346415643),(1128,12550856851),(1131,7584096335),(1136,986406530055766216),(1139,614086269754220192650973413528),(1140,1918659564040838266886),(1142,136352327213111),(1144,1116998270905163831),(1145,4611978784841981575194),(1146,8486502173637977514081),(1147,132505379938511),(1149,16980344949),(1150,9335052420824927125704),(1152,139102986346675),(1153,12282192019),(1154,932341341543014542),(1155,139102986543307),(1156,11585073225236054728730),(1157,1071953479747092526),(1159,8892330556458223648903),(1162,126456051843159),(1163,1085497268072218825),(1165,186372858675272),(1166,589329282357264529294382735502),(1167,1080943079768596527),(1168,1499187),(1169,8781474434036165386382),(1172,1040449725315760270),(1173,123709890977992),(1174,999920627741245644),(1176,1540294300586926150),(1178,74962293218737005958660296),(1180,15101255884),(1181,118211594543239),(1182,16711950540),(1186,11806956639300933394492),(1187,1013431976714641568),(1188,16175128798),(1190,139104597319899),(1191,122060220809417),(1192,9335052420824926757018),(1193,999919527894032538),(1195,9298244511517265076432),(1196,292766414593564686),(1199,8191345281055680217292),(1200,8855419053355559501905),(1201,1855545175393804336),(1202,71937727887666724293689483),(1203,9187564043225508741272),(1205,12953297049),(1209,8265123232005697019962),(1210,8389402715),(1211,1950094376000937998),(1212,8781650092566124912779),(1213,2878034390303264333830),(1214,62871558931738411075223692),(1218,416),(1219,157234122432526),(1221,8892402629995583348912),(1222,589328980125787105439929417928),(1223,1035948325248549011),(1224,569519823360496332880223518854),(1227,71939646596776410226475208),(1229,1139543211977072800),(1231,100609340956698),(1233,1085498366308745392),(1237,6510313552),(1238,8781618567368733237383),(1239,157235464585233),(1240,11806425149669825175577),(1242,27448238090),(1244,16711360598),(1247,1013431975707648145),(1252,1071953480082743435),(1254,86446461225628508497600559),(1255,1040453574143393927),(1256,4362567736),(1257,53330676514872),(1258,589328980125787105439929401483),(1263,8302025745497937526988),(1264,999919520041230363),(1265,1558314196654506013),(1266,14161469587),(1269,9298086840441269624910),(1270,113652309244507547402813512),(1271,139103053611165),(1274,1085494518957662409),(1277,15503646889),(1278,11806479219254303776797),(1279,299601136654793801674665377807),(1280,1135039612752502985),(1283,8892371099301170544844),(1284,1835229),(1285,1753240),(1286,113256610586695),(1288,1932107468168159302),(1289,4362534960),(1292,100616656707630),(1295,1085491220020125856),(1296,1008927827197239452),(1297,999920078253408331),(1299,12765664862997775466522),(1300,121510733349021),(1301,1080943082922696719),(1302,1697298636805591089158),(1303,13651113095329265180691),(1306,16711868620),(1307,1121523315976560841),(1308,8781695141208057888974),(1309,16711778457),(1310,1441220604597854264),(1312,1441220604597854256),(1314,139104932823221),(1315,3320756248072293531654),(1316,1612416766616059942),(1317,14315218372491477352488),(1318,10469466139),(1319,1085498363892015185),(1320,1067475172176052429),(1324,8191340771957957787802),(1329,1044962122311327951),(1330,113809252556943),(1331,113261912719438),(1334,139104395993293),(1337,12953264273),(1343,138548666662999),(1344,132503232192558),(1345,9298244511517264969931),(1347,9298280541963953766569),(1353,1585329197751697487),(1354,13577348635934461657136),(1355,8892330556458223673479),(1357,139104932864221),(1358,9335174021314206367904),(1361,157233317101585),(1365,1581105),(1368,97318457401482),(1370,2140056523923073073162),(1374,8781650096414415962254),(1375,1071974922706862215),(1376,224854087524358),(1377,1441220608355999797),(1379,1747432393037717551),(1380,71937949280123555516113068),(1381,761196308224704647),(1382,1441187618846318617),(1383,1819489987075645487),(1384,120409073991837),(1388,132503701938349),(1389,8191286724913870004363),(1390,119861130453138),(1391,999920078253801619),(1394,1013431972486389905),(1395,15101321294),(1400,71939277558301698171216007),(1401,8486502191235264528567),(1403,15503966254),(1406,9335169526511208620205),(1407,1135039055009685595),(1409,130304208887976),(1412,9150666051479267893455),(1415,71937949280120804455039111),(1416,15503646895),(1422,1040455773166624934),(1425,164380478373928),(1426,63779392602162),(1427,5301985306),(1428,11437499272096421175334),(1429,131951596798039),(1430,16174817453),(1431,8744666513181148037259),(1432,123157517369440),(1436,16175055055),(1437,8486511180284925698087),(1438,1753113),(1440,11142342363015744405542),(1443,1859699),(1445,3506273),(1446,113259361722383),(1448,1080966175620202523),(1450,8855365002462174257199),(1451,927847080649941007),(1458,1085497266461343889),(1459,71939609680763667063554182),(1460,8486466149785069477952),(1462,8228085622623559598218),(1464,8892402627797768110256),(1465,91282754745906969293742122),(1467,8855473083357954695207),(1468,76170370064718250629636177),(1469,53332488609809),(1471,102816619552940),(1476,139104597442732),(1477,62870636662092568835793031),(1482,1080969475833340078),(1483,1121530463741853863),(1484,15503941839),(1485,1071953480082866215),(1489,67103500542408130997485714),(1491,1414163272303001629),(1494,15503966415),(1496,139104932987061),(1497,134704335896755),(1503,1085491219280551951),(1507,15503966383),(1509,1013430323420307610),(1512,124528251822921401642786841),(1514,33853797224871844402069553),(1515,8486502191234995503187),(1516,14316114619604186660881),(1517,16175194158),(1518,74962293209700666021634215),(1519,8781487945385206186150),(1523,1080987069696835665),(1527,9298122849998177460310),(1530,1013430326574801049),(1531,1013431976647139473),(1532,62871780364736984255660168),(1533,14905261979072161218600),(1534,139104395952301),(1536,35737349513230),(1537,14698537135),(1538,15101190319),(1539,614090803816416128957213434024),(1540,842273747646120104),(1541,355820108650045488),(1544,13872496542763753201720),(1545,986403781008244890),(1546,8043622682736641327242),(1547,224851805749258),(1549,9335065933272942092441),(1551,102816619552906),(1553,1504245711217672239),(1554,1121520017172832401),(1558,12282093703),(1560,127006143865004),(1561,12282372265),(1563,11878801464),(1564,9298280512273448853676),(1567,10552672619533012271118),(1568,68009751991577410062631048),(1570,27649646672),(1572,12282355881),(1573,1040453024387555530),(1574,119857236893723),(1579,14362787992),(1580,117660227665978),(1584,9150620988537844391975),(1588,6125438744705404038538038238920710),(1589,1441214007528095791),(1591,102816619528327),(1592,1008919572671488015),(1595,126447528566823),(1596,11142869348493644128270),(1597,123709890470041),(1605,1824026575072108616),(1607,91284893901607603404111910),(1609,98967926202513),(1620,8781474434586323828871),(1624,213858971246598),(1625,136905574195431),(1629,13577312602188029632529),(1630,139104932307058),(1634,16175055023),(1636,26105798666),(1640,1013430877135978650),(1644,1013431976714248337),(1647,8781717634463827353639),(1648,1918673077040220094479),(1649,2176950012070290743302),(1662,1288079526509109295),(1663,1499175),(1665,1441218405574606903),(1668,138550679928919),(1670,9298276030114096889970),(1671,1491031),(1681,12550856818),(1682,19646963250823611354791942),(1683,130304678666394),(1686,8781442906089055207470),(1690,13824811023),(1700,139104933027954),(1704,123157516910679),(1705,1139547609755246745),(1706,9298140877039728304144),(1707,9150404794861318774800),(1710,8892402627796626997393),(1720,25390246441301327309316143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573743 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127419cc74b0f15 0x123e2a285e108d6 0x160c1c684090f85 0xa5c2e28c370a1e) (w 0x20343fb86a3091e 0x178424e846b08a6 0x123e2a285dd0b32 0xdb43d28121077d)) (q (w 0x1f62112c22516ca 0x33659680cd091e 0x23a19cca130671 0x172c04a41ad835a) (w 0x5942ba81a10d4e 0x177456c85b10eae 0x1e3c2a2827b0efa 0x25627d87cd165a))) (q (q (w 0xb3448480f10f71 0x88c04a84510c0a 0x3343a38b2d0f1e 0x3c62a283c4812b) (w 0xdb62e287f905d1 0x9ec04a80f109f5 0x3c614b836c812b 0x142a16acb2d05a9)) (q (w 0x25416a836d9412 0xb5454d850a877f 0x1c5a16ac095077e 0x1e4c3e88225106e) (w 0x1e3a112c4530d66 0x17142878583186e 0x88c22987f7044a 0x245c57e87570b32)))) (q (q (q (w 0x1774207824310f2 0x2542a2821b0bc2 0x3bc1ae4225965a 0x12443de8c6103c6) (w 0x1a413d829705ca 0x1b2c14c82d086bb 0x1a41ae87890f26 0x9bc478808b0af6)) (q (w 0x245c57e8757044a 0x9ec2e788790486 0x2cb406682230376 0x177420780950436) (w 0x6ee2a282d50bc2 0x151410d8b2d11d9 0x14d40fb8339012a 0x6ec51084a506ca))) (q (q (w 0x177410d846b081e 0x33459680950bc2 0x2560aa85450446 0xa0a066c0ef164d) (w 0x150c4c540ef82d6 0x137405a850882ab 0x5ae16583fe816b 0xe0a0ddc14d11e9)) (q (w 0x1f0a111c07f104e 0x13bc091422590ce 0x90e4fd8c068247 0x21c20c3c54f030d) (w 0xdac27742998422 0xb4e27782d285a3 0x1e3a16ac41b0649 0x1ab41fc80d90636))))) (q (q (q (q (w 0x11943d6846b0a7a 0x284a18dc46907da 0x6fc55a432584fe 0x13bc25a84b08673) (w 0x176c51a435d9a92 0xb345d3436b9a92 0x13a421a83cc877f 0x251c04588770b56)) (q (w 0xf3612f8008878b 0x106e03780f90265 0xdaa247c0c5182d 0x9c267436b8242) (w 0x1c8c06587968943 0x1e744d7870e894b 0x13a61058a1289bb 0x13ee09987eb05d9))) (q (q (w 0x4362328adf0219 0x14d62a983b91359 0x141421b82d10961 0x1f82168c0271a92) (w 0x20144ba874b16f2 0x1f0c2bac80d0d46 0x86410b857b8f72 0x5cc1bf8526842f)) (q (w 0x2a1c2bd41738bce 0x2fe210cc2170bce 0x209c4c88a3b06c6 0x23421f8437010a) (w 0x86401681730052 0x128401682d1042e 0x1f1414287788053 0x2363c5870d0f96)))) (q (q (q (w 0x10f401441738aea 0xa40138a0a8053 0xa625a854a804f 0x85e406865f0535) (w 0x8663d084d31125 0x1144142c07912ed 0x864168c1ff0537 0x1c42f5437f85c6)) (q (w 0xec664407180ee 0x2b1c03881e5164e 0xa0c33180ab04da 0x1dac5bb87df027e) (w 0x114c2ff821906fe 0xb8c10b84db0ffe 0x1de65e87e080e3 0x352428584ef08a9))) (q (q (w 0xb34076899e842f 0x106c66482a884db 0x14443a586030726 0x14ec00442e389ae) (w 0x1fc49c83d286ff 0x2c221c5c38b0702 0x7644c343d38862 0x135c1b486f10c06)) (q (w 0xda62be87490efe 0x2fda059c0b305a5 0x116419742d38986 0x10fe43283de886f) (w 0x1a541bb844b00ad 0x1f3c0a084d70d06 0x31ec44041418f42 0x2b9421d802e86ef)))))) (q (q (q (q (q (w 0x97c00280e50516 0xb3c03b402f8176 0x2ee09c837680ef 0x25f2072c0970ead) (w 0x21409a805b104e 0x112e0f6875686ef 0x251a22ac0af1835 0x2bc54e4459815e)) (q (w 0x7262a981c88a4f 0x1042048c4cd0121 0x156c04c44118992 0xcf6261833c8133) (w 0x1d5c073801506d1 0xe14409457b846e 0x2ecc2ef85ab8f1e 0x116c691857b0512))) (q (q (w 0x8dc3ab8015020a 0xe1a11bc4cb07da 0x11c11b855311ee 0x8de1f5834b0996) (w 0x1d1c38881fd12b1 0x116e3c787570efa 0x348c00a8313022a 0x11a41f580510682)) (q (w 0xcbc04380650996 0x1cea2bdc34b0aa6 0x1bf21a1c7710686 0x204409945ad812e) (w 0x114430186690c7a 0x124c4ab45af89ae 0x21c2bd833308b6 0x23dc028832f00ca)))) (q (q (q (w 0x5400183410aa6 0x11a41f584571a46 0x146265834b08ca 0x14c2dc81b3013d) (w 0x209c1118055066a 0xa3204fc34b00fe 0x2ecc0468867172e 0x14419785570512)) (q (w 0x27c2328493002a 0x348c1a5846907d6 0xe8c381408d8996 0x11444d580bd0b5e) (w 0x1d5c3e18d23002a 0x23403280870eb2 0x1442358d23013e 0x119423483eb07a2))) (q (q (w 0x116a046c4cb0696 0x54032809f810e 0x2cbc2ee40bd9a46 0x348c1448bb31712) (w 0x1441a584cb08d2 0x6cc03f80bc8367 0xfac17d808d0956 0x132c1a5846508d2)) (q (w 0x1c4418d87c2811b 0x132c1a5807f0faa 0x21fc1c140bd8eae 0x296435080bd065e) (w 0x14422b8003011a 0x1eba046c4cb0696 0x61c3ab80631026 0xcbc1c1855b066a))))) (q (q (q (q (w 0xfac089805108ae 0x1224060892b08d2 0x1194046848707a2 0x27a028c4cb0696) (w 0x1224028806500fe 0x541a58465011a 0x1df2028c4cb1a46 0x5424383850cba)) (q (w 0x1c0828ba301ce 0x13bc19b823b1a46 0x132c1a587e50aae 0x18e0288237008e) (w 0x18c255854d0449 0x1f942a9855709de 0x11c1a582fb05fa 0x8dc00381051746))) (q (q (w 0x18e2658d2300a2 0x175c3ca8c6b0fc1 0xae4328865f0dce 0xcdc2cc823b0efa) (w 0x13bc2a98757081a 0x39c1b289790b72 0x1c5d1846b0082 0xd2c03188fd070a)) (q (w 0x132c6918015046e 0x127a020c051020a 0x18c020830109de 0x8dc00381051746) (w 0x1062658d2300a2 0x197c20489450f15 0xae432a865110ca 0x11ac07387d50efa)))) (q (q (q (w 0x5447e83851256 0x103c20c823b071a 0x155c1c383650602 0x18c1a580470082) (w 0x348c00381051746 0x23602882370996 0xd0438887f10f1d 0x10445c8757011a)) (q (w 0x8dc03188fd070a 0x39c0268105008e 0xd2c2658d2300a2 0x7dc2c84041802a) (w 0x13600a855b1392 0x39c012881306d1 0x541c2804d0eae 0x204c1a1404d87a2))) (q (q (w 0x25643a44051802a 0x136402887910efe 0x19403f80870eae 0x14600a8385004a) (w 0x1bc2031c0150b55 0x1d1c3be808d81da 0x8e4047409f8342 0xd2c04f8053120a)) (q (w 0x18c3ea4053802a 0xe1401280530eae 0x14e0268051002a 0x7c40986eb1355) (w 0xe1c3ea838d076e 0xe141a584cb0aae 0x943ab8053002a 0x132c070401f80a2))))))) (q (q (q (q (q (q (w 0x1382031c34b000e 0x23e02080070006 0x24b4230401f803e 0xd2c265806307ca) (w 0x1fcc3f283010082 0x144029801f0ab6 0x7e1a584cb009a 0x102c146817b05a9)) (q (w 0x21c2ad8adb0fca 0x7c1a580030996 0xbec188838a809b 0x1461a584cb0816) (w 0x28dc1c0880f0a0d 0x1b7a029c5570626 0xfda031c06500fe 0x27ec029840b0806))) (q (q (w 0xd2c00384cb168e 0x7c026808f0082 0x5440954053804a 0x100c0898b4707a6) (w 0x21d4028807f007e 0x155c02989291896 0x7c082804d011e 0x9402080150696)) (q (w 0x1e2c072870c803f 0x6bc61c803f90ce 0x88a026c015058e 0xa24026805185aa) (w 0xf940128c4b0006 0xd2c23286ab04f2 0x7c1d484cb0216 0x156c19740258082)))) (q (q (q (w 0x7c0858025010e 0x28d401f401f8696 0x121c46380910446 0x30cc18088af1896) (w 0x20a443d811908ca 0xd2c26583a90216 0x9600f8041002a 0x3842328c4b011d)) (q (w 0x1041a580070996 0x24a4270403f804a 0x1041a580070006 0x13601f8047004a) (w 0x7c22f8407095d 0xd2c2658041009a 0x1f942ab84e0809b 0xfc023804d1116))) (q (q (w 0xd2c00380030996 0x2274012801f0082 0x13bc05a401f8996 0xba41058d56804b) (w 0xfe22886690fde 0x1194020c2790f0d 0x13600f834b0996 0x1dac3b2853d0e01)) (q (w 0x1df415f87d880a7 0x1fe3ed87690f1e 0x8843be408f8cd2 0xe0c18881150e22) (w 0x300c3ab8585071a 0x1194235800701c2 0xd2c19785530996 0x68410087568123))))) (q (q (q (q (w 0x114431e8091058e 0xd2c19785531806 0x219406c80528123 0x2441f687ad09ae) (w 0xcbc232846b0aa6 0xd2c2658469003e 0xd2c26584650082 0xd2c6094041803e)) (q (w 0xd2c265846480a7 0x10142ab80508123 0xd2c0018091086e 0x2cea020c0530082) (w 0x154c028c0630e96 0x1612029c4510c7a 0x312c0298381071a 0x1341a5846508d6))) (q (q (w 0x7c60187570082 0x14402040638996 0x1d5c228863d009a 0x1b8a028c01f1806) (w 0x114431e8c7903ee 0x18c188830100a2 0x11942358c4b00a6 0x300c3ab801f0996)) (q (w 0xd2c026804100ca 0xd2c265846907ca 0x1e1a020c01f0f0e 0x42c026c4ef016a) (w 0x1da2028c01f0082 0x57c2c94053803e 0xc3c12081d918d2 0x1cb40b288a7048a)))) (q (q (q (w 0x3243e6877d0e8e 0x343c3d68053019e 0x192c3028133001a 0x135c22886030c7a) (w 0x1d5c08280e700a2 0x7c020810b1806 0x144494878680a3 0x7c02080470696)) (q (w 0xe4c1398bd4803f 0x108440e89d31426 0xfb423140418a22 0x12544f28adc808f) (w 0x64c164851c80a3 0x15ac50987ef0d8e 0x7dc6544053901a 0x224c50980638eae))) (q (q (w 0x2463d685e71656 0x1e343c883670e09 0x1d640a180a2813f 0x14b403c81e303ee) (w 0x20bc3ab828d02ba 0x1c9a051cae709be 0x12dc06587350776 0x13143d680a30122)) (q (w 0x194c26d87ff185a 0x8ec05784c3130a 0x22cc3c940918512 0x2445b4878d0f22) (w 0x131400a84db0d6a 0xeec3ed409195ce 0x194c0bf828f0476 0xf4404880af130a)))))) (q (q (q (q (q (w 0x1d5c0ff82848147 0x28c3bf845116da 0x5fc5738c2d0006 0x2512051c3d10122) (w 0x1eec167880d0cbe 0x130c05187bf0eee 0x2461e88091015e 0x28e16780fb133d)) (q (w 0x131c3dc80fb0741 0x543c780af0986 0x4dc47983b0817b 0x7cc0f381a103ee) (w 0x2f43ab817903ea 0x179c00a87b901f6 0x30b405784c3098e 0xa942fa40918122))) (q (q (w 0x2b0c3f78a1305b6 0x18a05ec80d0cbe 0x106c2f580bd158e 0x197c2f3800b1586) (w 0x34426b8603101a 0x1ddc3b887730f02 0x131c00a80910f06 0x13143d680af0986)) (q (w 0x1ee2031c43d185a 0x1c7a048ca7f0eaa 0x130c04880c18196 0x13143d68063015e) (w 0xc58740638eae 0x30b403180918bce 0x2d1c286406387a2 0x122c2f3817f0bda)))) (q (q (q (w 0x272070c06302fe 0xb1c5a6810f027a 0x7dc55881cf03c6 0x18c26f80050006) (w 0x130c228863d03ae 0x310460a4105898e 0x78c0d08b4d021f 0x137c002800303be)) (q (w 0x130c228863d00c6 0xc0874115898e 0x18c26f84c3000a 0x14b400d8446821f) (w 0x15fc5b9828d0006 0x540d08ab1039a 0x18f40eb84df0bce 0x18c0708c6f08a2))) (q (q (w 0x1eb208cc003098e 0x160428784f9141a 0x41408a810f09b2 0xa340ae852d0036) (w 0x1ad463787cd0232 0x179c00a81d709b6 0x18c26284c709be 0xc60f401b81c2)) (q (w 0x6e031801b0eae 0x16a2031cb5106d1 0x38640380570b32 0x41615b803b0571) (w 0x217a087c27d0cb9 0x1bc1d34115806e 0xbe42f5868900ce 0x466236846f0552))))) (q (q (q (q (w 0x4ae185837109ad 0x340a09bc33b0ed5 0x4720a8c90910a2 0x11ac025415f93de) (w 0x5fe2fd81b882f3 0x180c20d848f0371 0xd544d5418789ae 0x135c341838f06f2)) (q (w 0x1240c383048327 0x6be5678536830f 0x61c0d9c4310e59 0x1e2407d87708373) (w 0x1f44818008839b 0x84405080e31716 0x1b246aa813500b6 0x56c235802d0bbe))) (q (q (w 0x4d4088405b88ba 0x9d448086c91aaa 0x16c129828904a2 0x1d2c1c6839708d6) (w 0x1334250822b0a22 0x6e402484c50992 0x16c0c3872c80b7 0x38e2f582a880b7)) (q (w 0x144202dc05b0ed1 0xb8c02441118792 0x62c31f404980b6 0x198c42482c90596) (w 0x1243dc405b9a06 0x12626287c30992 0x1241f68a510849 0x6e62778484830f)))) (q (q (q (w 0xc20e7c827070d 0xc604e80a10336 0x276024894f0601 0x1d5a050c2090be9) (w 0x2e54113419b843e 0x3dc15d415782ae 0x7fc60041a5834a 0x7ce0248abc83cf)) (q (w 0x1e7a0fac01f0011 0xe5c33f420191ae 0x12459c879f0a22 0xe8c53987108443) (w 0x88611087d50a22 0x46a100c2010fa9 0x88600a87690442 0x293c40e422385ea))) (q (q (w 0x1243d642258a22 0xb3c34d83de844f 0x267a115c0fb089e 0x32c1134237859e) (w 0x73425f87888473 0x9ce167858e8483 0x3a0bcc1790e95 0x124c3a1400f8596)) (q (w 0x2d2c2d38a1084eb 0x8e611c872c84fb 0x5ca028c04900a1 0xf8a0b9c2130422) (w 0x13ac23b83931236 0x1d2c28886930d02 0x1f0a142c45309b6 0xf409542238446)))))))) (q (q (q (q (q (q (q (w 0x15c021806f0266 0x1a4c34084eb0726 0x1d2c28880d71056 0xc2c228845309b6) (w 0x5f60be82388087 0x4ca147c7fb0f69 0x180c3748a2712f6 0x1e1a15bc4d70d36)) (q (w 0xfd20bec04902fa 0x349c14c42bb85ca 0x17243238b288533 0x12426742d58a1e) (w 0x1d14015870e85b7 0x56c13683970252 0x1e343ce877b083a 0x1eb2015c239005a))) (q (q (w 0x1e7c02481298086 0x8e40168c490056 0x5f416d880d0d46 0xb6e0be87cc8057) (w 0xc2c40a8a4f09f1 0x143c0b742e98bce 0xc2c17484f900ca 0xb6c3cf816f8426)) (q (w 0xb4015828d02ba 0x135c34187ad0472 0x1f0c02484530d66 0x1f6c235821c8057) (w 0x3ec1ed89750d2e 0x1f6c2b7822a843b 0x8743dc422b8f72 0x312402487ad0efa)))) (q (q (q (w 0xac2658239005a 0x2bf40aa8a3a843b 0x1ee43c783db0456 0x179c10e82130efa) (w 0x1eb40be8239005a 0x1f0c01584cb0092 0x8e45bf802c8057 0xac11c802d15b2)) (q (w 0x55602487868057 0x235c3e7402b8056 0x10c3cf421d8f3a 0x5f40158227043a) (w 0x132c13e87b88057 0x1f0c024802b0f5a 0x1efc1d2870a8057 0xd61cc80348457))) (q (q (w 0x1d5c26c89770f1d 0x349c618427d88a2 0x35c5618d2485eb 0x1eb43ec8835039a) (w 0x7dc01d857f05ea 0x39c05481e303ca 0x1242f38b2700f2 0x18f4406865f0eae)) (q (w 0x170c3d241cd88a2 0x73426380af041a 0x265c287880d0db6 0x2804241815d02f6) (w 0x137c02485e716ce 0x6c26184c7015e 0x1df20e6cb470056 0x1f6c3c787b90146))))) (q (q (q (q (w 0xac051c4c3015e 0x84c5cd816e85eb 0x89c17a8b7f0356 0x135c34187cd0bce) (w 0x6ae0e684530d66 0x7dc1138cff05d1 0x6ac3ab80790dea 0x114c34186b315ce)) (q (w 0x7343e684d708a2 0x9640f141ab8056 0x1d5c228863d00f2 0x179c5b3815d02f6) (w 0x2d1c00d84c70092 0x73601581ab15ce 0x1c443a3886f0531 0x6c3dc83db13c6))) (q (q (w 0x2dfc26180490f5a 0x1a0c3ea83670d36 0x1f343d687db09ae 0x1240e681ab15ce) (w 0x6e17a802b015e 0x1d5c03c81e70f1d 0x6ac57387d50036 0xaec51e401b8056)) (q (w 0x194c406865f0982 0x6c3c3402b930a 0x199c015401b8092 0x2be4b582388057) (w 0x6ae11c82210f85 0x22dc00d41cd8036 0xa1a00dc1cd0472 0x73600d817b04aa)))) (q (q (q (w 0xf2c3b281970e6d 0x48a0cbc7ad01b2 0x48e00d804904a6 0x5340d683cd1a19) (w 0x56c57e821309de 0x1b52113c01b1892 0x1d243a6825392ea 0x267a12ac7450e82)) (q (w 0x6c12a8259859a 0x9643a142558452 0x1df41138255050f 0x9561148239005a) (w 0x6b414cc3cd0511 0x25cc3a542138426 0x85c3a742bb8ef2 0x96400d874112ea))) (q (q (w 0x48c12a82bb050e 0x1240be81970452 0x65e00d878f0942 0x5340c180870531) (w 0x5ec0e6801b02b6 0x21e4fd8239005a 0x1dec3c082530fa9 0x5ee00d87790eee)) (q (w 0x8440e885e10ae9 0x34320c1c239005a 0x2c0c12f84ef0bc2 0x60c0d681f10012) (w 0x1942f3874b08d6 0xb4624815b0d96 0x23a20c1c01b0472 0xddc38680670786)))))) (q (q (q (q (q (w 0x1f2c233836f0602 0x31240ad81830f92 0xb3c16482cb0122 0x267c032800d01a2) (w 0x1eb400d80fb0d96 0x8e4016822702f6 0x246024880d0cbe 0x17441cf859505cd)) (q (w 0x1b543fe82710802 0x1eec403851109aa 0x2443da87b70f7a 0x197c35186c70db6) (w 0x89c4c2880d111a 0x12840cb80870246 0x24611c802d0036 0x1e343c982530f21))) (q (q (w 0x89c048878b0f12 0x21c11c802d0246 0xb2048c01b0942 0x56c00b82390426) (w 0x48e00d8051004e 0x97c00481730359 0x1d2c235850b0512 0x56c00b8239005a)) (q (w 0x12840488051004e 0x8dc3e540278036 0x1df407d8027042e 0x6c25080870122) (w 0x1efc2b7809280a3 0x1443da87bb042e 0x21c048877d0246 0x1e22028c01b0942)))) (q (q (q (w 0x9e028878b004e 0x1463b386d50ed9 0x8e2013c02702a9 0x6ac01340878442) (w 0x1e1c00d8d22804f 0x9e01380918092 0x1f6a047c08f08a1 0xc2c57e8093850a)) (q (w 0x6c1cb870f02b6 0x2f9c2248239005a 0x48e01384cb0a22 0x2bf43ed822f0981) (w 0x1dcc3d2870702b6 0x14445f381230f0a 0x132c3d68239005a 0x15cc0be8049004e))) (q (q (w 0x8e4016801b1892 0x232c66f816e8247 0x1eb42f3821f1592 0x9b433741738092) (w 0x5c43bf83fd050a 0x235c02b88ab071e 0xc2c0b985110e96 0x1a5434187ad0892)) (q (w 0x114c35984d710ca 0xb6c02480270996 0x5f4624801b0ae6 0x1e7c0918239005a) (w 0x5543e180270996 0x324c49189648247 0x24a03ec5e700fa 0x56c0ae816f0a66))))) (q (q (q (q (w 0xb6c1858c49051a 0x1243d68449005a 0x6c27785230472 0x114c35984d70d06) (w 0x1e7c091817d004e 0x1f12049c0270996 0xd9c0ad815d02de 0x1a0c3598c49051a)) (q (w 0x1f426b84530e1a 0x24c3e0879b0012 0x6c291853b105e 0x1243d68239005a) (w 0x5f401384cb09de 0x6e04881550246 0x6a013c5a501dd 0x2b1a00dc7c3010e))) (q (q (w 0x28c00d402d9586 0x51400d404982aa 0x6e0488049015e 0xb8c3ad40499292) (w 0xb24078816c80fb 0x2b1c316851b0b3a 0x17ac2f786bd0cea 0x460fd80110bf6)) (q (w 0x17e41a380131845 0x79415984ed0ce2 0x1f43bc40118022 0x21e171876880fb) (w 0x56a048c01b1989 0x22c0f5409382be 0x2be04587028147 0x1e943af82bf0f4d)))) (q (q (q (w 0x2fea078c7850ee6 0x17e45ec83c30596 0x1d5429b41238bd6 0x298c0ae82d4828b) (w 0xd1407a4155963a 0x1e7c07d8b2682df 0x2c9c29b41718eae 0x5ee02487d482e7)) (q (w 0x5620bec2090479 0x3ec0b94159827a 0x198c165817c8307 0x31120bec2f3007e) (w 0x15943bc41978746 0x1e020d5c7810162 0x1de20d6c7a50306 0x162a0c1c18311ae))) (q (q (w 0xb2c0a9867102de 0x204c036829f054a 0x2c4437487571126 0x1dcc35c879b0d96) (w 0x14420b7c1ad0306 0x5be0b787b512c2 0x332416582c90141 0x186c3b289d11426)) (q (w 0x1f4365806f0402 0x1e7c024817b02de 0x1e6446b87b480fb 0x5ca03ec17b00fa) (w 0x5645a640a18e12 0x2c4412787a70eae 0x1dcc4a286cb028a 0x5ec22886690142))))))) (q (q (q (q (q (q (w 0x1c2a050c07d0092 0x2843dc414582b2 0x1da4051807e8143 0x1b2c03a87d902fa) (w 0x20ac334841b0efa 0x5143df407588a2 0xa5c15f84e9107a 0x19a43bb87bd0ec6)) (q (w 0x1f40bd80a108a2 0x22c38341458092 0x299c07884e902df 0x19a40a2807509a6) (w 0x5ec03e80a108a2 0x1f600d8bac80eb 0x15943b2407580ea 0x1d603a878e8143))) (q (q (w 0x1ac5bd89e10965 0x1dcc3bc870302e6 0x3c600d84d70d06 0x20ac4c38b110975) (w 0x3cc008414588a2 0x18f426b868301ee 0x2c9c0fc81fb08a2 0x67a008c8ab0326)) (q (w 0x19020bdc29d0bfa 0x1e0c39c838508fe 0x1a8c00887a682fb 0x11ec29f4011901a) (w 0x166c56186410baa 0x7ec0fc8011059e 0x114431e86691022 0x1302008c80d0dce)))) (q (q (q (w 0x1cc3d38cb1005a 0x21342ea402d80f2 0xb3c2cd8ac30c82 0x440fd81f90f96) (w 0x18f4334802d1022 0x1b3c40686e708a2 0x28ba008cb27130a 0x17ac33a80ad0b3a)) (q (w 0xb2c36785f50bfa 0xe6c1cf807300da 0x204c4c2829f054a 0xb6449851103ce) (w 0xb2c1648209004d 0x1046588a4a804f 0x16bc06b81fb03f2 0x10646b8079164e))) (q (q (w 0x1a3c645832907c5 0x1a5423b8ac7159e 0x2d2c260874b053e 0x60e167851113a6) (w 0x3164381814310b1 0x6b6593809701ce 0xfc4e88cd90e39 0x6c39b876b059a)) (q (w 0x1e9c03c8c3e807f 0x2c443ab87d90c82 0xe140e6c4d70c06 0x3a40e5830083a3) (w 0x308c0fb80130a42 0x1e419f819312ee 0x3c43ab88ab08ca 0x3314341886501ce))))) (q (q (q (q (w 0x5f45a581730556 0x1e043bc873908a2 0x6c50480750ee6 0x101c50384a281e3) (w 0x2d1c03a82ab12be 0x444f5417d8036 0x1d5c3ec87c309e6 0x5f41c281cd1622)) (q (w 0x282403a844901e2 0x27d425140f18abe 0xaac5fe809305fa 0x1de2049c01b168e) (w 0x1aec4f641cb8e96 0x1de427981cb1916 0x1e0440686db0b36 0x1e0c5a588651156))) (q (q (w 0x24c2af87730ef2 0xa320e5cb470c12 0x13cc00841cd8462 0x11243ec85370f3e) (w 0x182407880930abe 0x4603a8a09168e 0x7c607b89b5033d 0x282407880110395)) (q (w 0x9141df401180ea 0x3c63c0876d0e9a 0x6c15588e112bd 0x1d403f8b4713ea) (w 0x44406865f1412 0x257c20384a28397 0x72c03f801b0556 0x1d4008880d0cbe)))) (q (q (q (w 0x156412140119412 0x84646b877e8397 0x1e4109c3b30b5d 0x85c01687a0842f) (w 0x1f1463881e6805b 0x1f642cb802d042f 0x445a381cb0eae 0x32c459380ee805b)) (q (w 0x3540c585f50c56 0x340c59482cb0592 0x1dac09f81370cc6 0x17fc406865f0f42) (w 0x13cc46b80ef88a6 0xbb41228026826f 0x134c3af821913a6 0x17fc406865f026e))) (q (q (w 0x4de27980ef08a6 0x198c12280271a05 0x4dc3b2861b00b2 0x17fc3ec859701de) (w 0xb440684530cbe 0x463c784f30022 0x1fbc4bb82d919c1 0x31a4317816c804f)) (q (w 0x22016c0730b16 0x3be1f8801f07de 0xb62d7802d0fdd 0x2b1c0d280d70bd5) (w 0x24053802d05ca 0x1144302863d09e6 0xa945a383f104f6 0x33143ab804b053e)))))) (q (q (q (q (q (w 0x4de00d846b003e 0x170c2ea832d0d85 0xb3c2cd84c108ee 0x203437386db0fb6) (w 0x144426a813706ae 0x1df440686a30abe 0x4407787ad0fb2 0x3be3e18075168e)) (q (w 0x20740e1859f0321 0x14443318d030842 0x13cc3bc875b0162 0x1da414b8154826f) (w 0x19a407781370f0e 0x2d1c2af87d908a2 0xf641ce40ef8022 0xe7c1c4866f0606))) (q (q (w 0x144426a8963071a 0x135c34a880d0d46 0x1943e181378036 0x1df433385af059a) (w 0x1f543ab81ff1026 0x1d42ab84490396 0x440778b090f5a 0x6ac3bf4155968e)) (q (w 0x2904379813682db 0x112448e83fb0b2a 0x155c288880d0cbe 0x79c3ab41378036) (w 0x1c0409b8065010a 0x1dac0508197053e 0x1f646a8880d01b2 0x2c243d6815502da)))) (q (q (q (w 0x445a3807501de 0x43c36c40118f1e 0x203432f80ed059a 0x3be00d85e88143) (w 0x4de00d84d10a31 0x7520aac01b178d 0x1e7c00d80790792 0x1043cf416d87da)) (q (w 0x5543ab816d0f5a 0x1f64008807509e6 0x463e180490efa 0x1d2020c5090f59) (w 0xb2008c0111732 0x15940ff82a5053e 0xb6228863d0faa 0x17e2008c0110f1d))) (q (q (w 0x2b3426081af018e 0x10d404987330fc6 0x3dc079874d0912 0x1e043d2817301da) (w 0x2d1c304880d0cbe 0x121c0be40938036 0x7420b6c01100ea 0x1d4008846b0912)) (q (w 0x287c273885a82fb 0x197c215872d0aa2 0x1d3a0c5c80d0db6 0x1cd40b9843501da) (w 0xa9c2cd820d0f06 0x203436d881d0b86 0x62c4cb801b0a1e 0x24c0b68a0102fa))))) (q (q (q (q (w 0x1d40088b470aa2 0x1e9416887de8127 0x1dfc43981e682e7 0x62e280804a82fb) (w 0x20420c8c4870856 0x12920a7c133029e 0x53c5a6807919b2 0x1eb4025829f01ae)) (q (w 0x203432f84870322 0x114431e84d70c06 0x72c3ab817d02e6 0x1d40088093168e) (w 0x199c3d341918036 0x20420d2c1ed00f2 0x6440d281330766 0x24c0e5875702fa))) (q (q (w 0x114432f86030c7a 0x1e3c5a3880d09ae 0x646208828a8127 0x121c1f686af13bd) (w 0x97c0c841ab8036 0x273c13c81371746 0x1dca09bc01b07da 0x22c3974191835a)) (q (w 0x6b63ab81ff0eb2 0x2d3403c808b0949 0x5f412e81ad0b5e 0x4403a848702e6) (w 0x6ac0aa80490eae 0x5ce03a80930022 0x10d416981450e8d 0xcf44958191088a)))) (q (q (q (w 0x4dc6628a010eae 0x69410941378036 0x4dc0aa875702fa 0x1d4049801102e6) (w 0x52c2ef40938f1e 0x56a09bc01b090e 0x2eb404941459596 0x28417940938036)) (q (w 0x1c74248898705a6 0x135c4e886030162 0x52e049801100ea 0x1df43b48a4d02a1) (w 0x24c0b683850fb2 0x1da421a81ea82a3 0x6c049801102a2 0x3c4058804a82a3))) (q (q (w 0x121c04984510c0a 0x1bf2078c0750022 0xb3401f83170146 0x178429c80f1049e) (w 0x2034363814b0afa 0x1d4243809302a2 0x4e40f5403f8022 0x1d409b803f0ed2)) (q (w 0x197c03f80930022 0x1eb201fc093101a 0x3640f585e1030e 0x24c00884870ed2) (w 0x24c0478075007e 0x2fd40a440118f1e 0xfe00d801f021a 0x4600d8bad0021))))))))) (q (q (q (q (q (q (q (q (w 0x33f403ac82f0ead 0x1f0c3cf87d911ea 0x6c26b86030f72 0x1b419480e28127) (w 0x135c34a86cb1262 0x24a071c5110e96 0x21c3af40938022 0x1df404987630eca)) (q (w 0x236166808c8127 0x20643cf8a4d164d 0xca078c01b0efa 0x39c232834d0006) (w 0x1f0c3cf801b164e 0x3c424980910eae 0x1da400880930556 0x9ec04387b88067))) (q (q (w 0x27344d7805a810f 0x1e7c043828f0f92 0x203432f877d048a 0x114c2ff84d70c06) (w 0x21e050874680b7 0x257c1ea88fb0b11 0x24e00d84530da2 0x9140498493010d)) (q (w 0xcc02d82ab0efa 0x30c1c340338abe 0x154c48788b1069e 0x16ba02dc01b0006) (w 0x19404188410136 0x1d5c26b860300b6 0x443ec88f5029a 0x1da400d877d0066)))) (q (q (q (w 0x7dc112405b8f86 0x154c3ec82970cc6 0x16e3e1805b0066 0x57c09a80bf0289) (w 0xe7439683d51746 0x24d41818bd10a8a 0xe2420987ad1116 0xee429a8083152e)) (q (w 0x5343ab80970e22 0x154c3b488f5000a 0x6c26b8695101a 0x1414b8178800b) (w 0x6ea002c7d90022 0x1402d40838036 0x219a002c7c30066 0x1443340338036))) (q (q (w 0x16e3b4801b0022 0x1f5402d82970ac9 0x163e180050fb2 0x1f6a02dc1e90ba9) (w 0xa9402d4087800a 0x2744373847b053e 0xb3c40684c10e96 0x21c3ec859b0abe)) (q (w 0x4b43ea405b8efa 0x13043ec859b0baa 0x203437387db059e 0x1f0c002877d00b6) (w 0x1d1421a872a800b 0x19c099405b8036 0x31c06281750bf2 0xf72043c1530c7e))))) (q (q (q (q (w 0x10d403586230556 0x99c1ee40938036 0x1bf4049873d076a 0x1cb4049c4350116) (w 0x4426b86030aaa 0x4f44cd409b8036 0x2fe38d87230df6 0x1154061c08b0df9)) (q (w 0x1e45df8069017e 0xb9404d87570b5e 0x2fe1668005054e 0x15544d182fd0239) (w 0x2f7c5ee8543093a 0x7ac3a387691592 0x2bf42aa8a1303ee 0x135c30185550126))) (q (q (w 0x6c1e340938036 0x1d1c24e871101e3 0x284c049875703fa 0x1f6400282cd017e) (w 0x23a2049c77d0022 0x6f401b800d0492 0x1d1c0468987077e 0x114430284d70c06)) (q (w 0x2744152829f0fde 0x45c153809a817f 0x7f41e7409b800a 0x1274078809b0eae) (w 0x27443f782a7017e 0x1f64002877d0126 0x2ba049c7db0036 0x27443f784b70416)))) (q (q (q (w 0x15f427480c28137 0x23408a8986815f 0x30a05fc4d70c06 0x28b2061c7490416) (w 0x6f401b800d0492 0x2344c383bf03b2 0x114430284d70c06 0x2ec07d84dc821b)) (q (w 0x45600d87b70116 0x1eec05d8141097d 0x2a5405dc01b0c9a 0xe3421587ad022a) (w 0x1d1c09c8455026e 0x1b1c15382e50e5a 0xb3426b8603101a 0x1c4c1038086822f))) (q (q (w 0x21e3978159123e 0x13a43fe81590e1d 0x203432f8747010e 0xb2416684d70c06) (w 0x21e08b8a130596 0x10ac3fe80bb0f59 0x115409b838d022a 0x45c04380af0272)) (q (w 0x21e26b8603059a 0x2be3f7810d0185 0x2bc24e81390789 0x21c4e882a70e5a) (w 0x24c3ec80050efa 0x163ed801b0022 0x1eb2043c01b0869 0xd6c0f440938856)))))) (q (q (q (q (q (w 0x1b9c0c7829f0baa 0x203426089d10c82 0x1df4167859b0abe 0x1dfa057c0050fb2) (w 0x2ee2cd877b0c2e 0x14fc333892103a5 0x63c22886050ed2 0xd6c4e8829f052e)) (q (w 0x1b9c2ea81c50c82 0x1f642cd82cf101a 0x2bc3ec80bb0982 0x163c780050022) (w 0x1e0421a84b70095 0x177a057c01b093a 0x239a05dc5e10d8a 0x7bc09e83bd08b2))) (q (q (w 0x30e00d849d0116 0x1dcc181855315e1 0xcfc3d684bd073a 0x118c232804707aa) (w 0x25c235838d0e06 0x33143ab84d50a22 0x2034351877b11ea 0x6c26b86950d06)) (q (w 0x4340588178821b 0x2c60088781000a 0x15c045803f0ee5 0xfb43d6825d0e3e) (w 0xc84243831d07aa 0x140588779015e 0x135c34a877b0f02 0x1b543c0403f8022)))) (q (q (q (w 0x1784362894c815f 0x2bc3bc84870136 0x1b6c01f80af8efe 0x1e0c3bd880d0d8e) (w 0xfe00280110f02 0xe2202fc05f0825 0x53a058c01b11ee 0x2c0bc829f0262)) (q (w 0x197c04888f50eae 0x18f426b8603101a 0x1eaa086c01b08a2 0x39c4668493008e) (w 0x2f641d341158036 0x15c1ce82cb0612 0x32c41ea86870bea 0x35c14f82a508c6))) (q (q (w 0x13540bc846b06ae 0x45401287ad0a22 0x1a8c32f80e7021a 0x157c26b8695101a) (w 0x25443a1410d8036 0x1f0208ac01b0642 0x121c13a405b80b6 0x1c6c04585ac822f)) (q (w 0x17c386411d8e86 0x56c04b855311ee 0x25c37d405f8f36 0x2ff402f80f1086a) (w 0x1a0c25e811d0aee 0x16e00d805b09ae 0x16c02fc0910ead 0x32c08b8465067e))))) (q (q (q (q (w 0x4541f683eb0f5a 0x39c0028011021a 0x6e202dc01b01da 0x6c1f68047091a) (w 0x20c07283a6821b 0x15c1ce87a70612 0x26d43b783d50d1a 0x11ac1ab80d908c6)) (q (w 0x4343d6851109aa 0x1a5440686a301ce 0x6c3e9855f09ae 0x1cd40238b3c821b) (w 0x4343e584350912 0x3dc076805b0e9e 0x1d84073803f0fb2 0x16e00d8011000a))) (q (q (w 0x11c086c46b0e95 0x6c0e641178036 0x474028813e823b 0x108414f814f0eae) (w 0xe74194866f0802 0x36406b846307aa 0x135423583570262 0x112408b87ad0a22)) (q (w 0x2034351865f01da 0x18f426b86950c06 0x39c01f87d908a2 0x16c00880050ec2) (w 0x301439141178036 0x1cbc39580e506ce 0x2f2c06181390df6 0x1a0c0088a4d0f86)))) (q (q (q (w 0xfb43d680cb07d6 0x39c0768115000a 0x39c01f811709ae 0x1f4a061c05b0ec2) (w 0x4aa08ac7e10daa 0x10ec18041178262 0x1cd408b87a70692 0xfac19f87ad0196)) (q (w 0x12246688465008e 0x1f4c3a781150f96 0x3b43ec805b0186 0x140088761007e) (w 0x10201fc01b01ce 0xaa43bc404181b2 0x31642d181c90a2a 0x1a4436983e1082a))) (q (q (w 0x105c00085eb07fa 0xe1c19f80f5075e 0x1b438185530772 0x203436d8aa310e6) (w 0x4cc00680650d36 0x206400d84d70c06 0x2ea023c01b0ef6 0x1de404d842710f2)) (q (w 0x1b1c3c1877b0daa 0x11c3bf880d0db6 0x1de202dc7810eee 0x26bc38188d70116) (w 0x26e3bf87830ee6 0x301404580e50e05 0x316404d86d50ef2 0x180c3c1877b00b6))))))) (q (q (q (q (q (q (w 0x1ddc023877f09ae 0x4401f80050f02 0x741888412808f 0x154c277849911ee) (w 0x81411e401d8036 0x16e605806f0412 0x13a40338cc90569 0x3314040409b88a2)) (q (w 0x22c38740818036 0x3572061c7c10e56 0xe1c1a780030666 0x1c441dc87f504ce) (w 0x2a8c03284ef0a2e 0x7426b86030266 0x33143ab80810aa6 0xa5c02540818036))) (q (q (w 0xf5a025c1210ed2 0x1bc3b286e91156 0x24543af808b0616 0xf2c62b80d904c2) (w 0x2034351804b0f5a 0x180c099800d0d2a 0x44002808109ae 0x19e03381228097)) (q (w 0x20144ea83270231 0x1d94133834f09aa 0x1c041dc81c9070e 0x315c06c80d100ce) (w 0x154c00e87ad0796 0x4cc032800d0096 0x135c32f86a30c06 0x442af8081101a)))) (q (q (q (w 0x267a025c01b000a 0x1b6c36384dd0176 0x20626b8603101a 0x2043e1808b0315) (w 0x12c08e81210faa 0x4400280610eae 0x20601f80470fb2 0xc2c15281691181)) (q (w 0x18b43ea80c31822 0x444d7806f0bde 0x1acc40686db04f6 0x34406b80cb08a6) (w 0x39626b86030266 0x3d6252806702dd 0x125c258859901ca 0x1843ab811d0f86))) (q (q (w 0x35c068813309de 0x203426b865f0c06 0x1400880810f5a 0xfc02387d90096) (w 0x1eec171876a80c3 0x1b543ce408191ae 0x1c4a040c0810f42 0x16c3b587c50146)) (q (w 0x180c099800d135e 0x2ec3ce40a389ae 0x1da468180a30f42 0x1b6c363865f0242) (w 0x1840408787101a 0x1f6402580050022 0x177a030c03f008e 0x1d2c23582890886))))) (q (q (q (q (w 0x20600d88f51276 0x34401686d50fa9 0x20c3ab80810f5a 0x1f64025806104f6) (w 0xfc0088005008e 0x18c4df8a2a805b 0x301421387570602 0x1f32040c01b0f8a)) (q (w 0x21e43ab88130176 0x2043e18c05084e 0x1b6c36384ef0932 0x22c3894081901a) (w 0x20e3e28b2b00ce 0x224c16482cb13fd 0x30143ab80a39026 0x1eb406880830f86))) (q (q (w 0x4cc006802d0102 0x203426b865f0c06 0x1f6402580050022 0xb6030803f008e) (w 0xd8c1af813505c1 0x73c3a2872b06c2 0x1c3c05080c9104e 0xc0436a801b0ece)) (q (w 0x65c032855b0dee 0x1643b44081901a 0x12643ea80810eae 0x1f64025800509de) (w 0x180c0998061008e 0xfc008802d09ae 0x364028876a8103 0x12c00280810f5a)))) (q (q (q (w 0xb401f80470fb2 0x26c06140518022 0x180c09987670192 0xdc15e408189ae) (w 0x33c04d828100f6 0x7cc18188c10ed2 0x1941b981d70ab6 0x180c09987d5001a)) (q (w 0x1ee22986b309ae 0x1d443b2808b0959 0x1ec3ab80591126 0x180c09987d50102) (w 0x50c380407b89ae 0x3446a8888f00ce 0x1ec3d68c5701b2 0x180c099800d00a2))) (q (q (w 0xb440684d70cbe 0x44025806106e6 0x1f6c3ec8047007e 0x1d5c59c8872805b) (w 0x11e00d8133198a 0x12e00d83ed15e5 0x2ba028c93b0011 0x1b1c36d8603008e)) (q (w 0x1e0c3bd880d09ae 0xb401f80110f02 0x17b420f4047800a 0x9c17b848080c3) (w 0xa7c15283a7159e 0x144426a817906ae 0x17ec3cd868d0d3e 0x1294068808b0b16)))))) (q (q (q (q (q (w 0x1b45a6804b0f5a 0x1e940998aa3001a 0x114459386a30c06 0x157c224880d09ae) (w 0x9e00d8cc50eae 0x24220890f0825 0x19e00d8553081a 0xfac20983150011)) (q (w 0x1c441dc838900ce 0x180c0998aa300ca 0x154c277853b09ae 0x33143ab8027003e) (w 0x14402540278036 0x253c05988fd009e 0x12e00d83ed0a12 0x30a028c01b0a31))) (q (q (w 0x112a033c9af00ae 0x1ee08e821d0daa 0x1e6c3e280e10f81 0x3844df87128103) (w 0x30c1ea89df1746 0x13bc06589af00ce 0x20407a801b090e 0x13bc29d87d900f6)) (q (w 0x1a5440686db0cbe 0x135c3018133001a 0x9c02587ad01a2 0x1d5c05187d480cf) (w 0x14ec3ec81f5029a 0x1eb4068806709de 0x135c30181330096 0x4402387db004e)))) (q (q (q (w 0x134016803f000a 0x9e0088005005a 0x23d40cf800b0bf5 0x843ab402d8036) (w 0x13040fb88f50306 0x299402e40218036 0x4e4326802f0456 0x86010828f086a)) (q (w 0x6c2a984e30645 0x2c6928756805f 0x10ac14788f5023a 0x274414f82a70e4e) (w 0x3dc07987bd0982 0x267c00d82cf01f6 0x9c008877d059e 0xed42a7802e807f))) (q (q (w 0x814326402f8036 0x35c1478ce3086a 0x13040c786a3005a 0x2b0c07980f70452) (w 0x197c51e82a70e4e 0xb600d80fb101a 0x1c9c01680210d71 0x8a407d87bd054e)) (q (w 0x173c406865f147a 0x1df4167899f0036 0x14008803f0f5a 0x9c2e7808f004e) (w 0x11ac16e81b68043 0x35c23285eb01fa 0x45c19f803d0152 0x2034373865f0892))))) (q (q (q (q (w 0x15e2016c01b01ce 0x2b3c05e403f89de 0x2b0c036858b0bd6 0x291a023c80d0cbe) (w 0x20541be8353007a 0x12e0738508807b 0x9342ae81bd02a5 0x35c00085f90c8a)) (q (w 0x274414f84c1031e 0x3cc07b827b059e 0x1402587d90f5a 0x6013877d0042) (w 0xfe1f685cf007d 0x63c068826b108d 0x13044e8865d0de2 0xb3c000803f0f5a))) (q (q (w 0x14008827b0efa 0x92000c021004e 0x400280210022 0x16000875b0236) (w 0x197c3ec82bf0ed1 0x9c0008005101a 0x2d1c37f40018f1e 0x187c36081c0800b)) (q (w 0x68c151829d0ace 0xa8427d86010cbe 0xe440ff86190fd2 0xa3c3e2872d1082) (w 0x31c43bc879b0f6a 0x16fc0aa8757089a 0x4218804909e6 0x85c07189608023)))) (q (q (q (w 0x1da4588875702fa 0x1eb406c80d701a2 0x85a008c0490022 0x8600d8af70a22) (w 0x960ff829b0f3d 0x4602480110041 0x2bfa010c20905d9 0x9e4b0879f072a)) (q (w 0x1f6a010c2930041 0x1ee41b680270dda 0x1f0c00080490022 0x20bc5eb87ac8023) (w 0xdd43ab83e7082e 0x135c3658b270d36 0x1e7c288801b01f6 0xdac1ae40278efa))) (q (q (w 0x4401389750fb6 0x2a4a013c7b90002 0x29c0bf403f887e 0x1b2c006806f0582) (w 0x20bc3cf877d0036 0x12e008877d02e2 0x19d410e83091261 0xe400680d10bf6)) (q (w 0xf9c36586e908da 0x1a6c3be80fb0e96 0x12c3d684d70d2a 0xe63dc80270022) (w 0x12e4ba88d70fc1 0xb3c238803f0fa9 0x1df407d850b0fb6 0x1e9a01fc79f0242)))))))) (q (q (q (q (q (w 0xfc4ba80290096 0x9c000801109de 0x9e3e187b90072 0x69a01cc2110ee5) (w 0x242406785f90596 0x1da467e841b114e 0x3ec365800d0f3e 0x114430284d70c06)) (q (w 0xfe01387b90efa 0x12e090850b0cb5 0x1eb44ba80291a11 0x12e277804b0053) (w 0xdac3df8273016d 0x12c3bb87630796 0x1dbc02d87a68097 0x1b2c4ba800d0fc2))) (q (q (w 0x12c01c81210a16 0xfc3dc84ef0052 0x4601380110002 0x2cc4014c0d91371) (w 0x401380110eca 0x124c5a881768023 0x7c43f0402788d6 0x1e40f387d48073)) (q (w 0x1e7c02481550eae 0x12e216888a807f 0x2026c8cd02ed 0x5d406e404b8096) (w 0xcfc611801300b7 0x3cc0fd81f908ca 0x197c34180e701ee 0x203426b8b270b5e)))) (q (q (q (w 0x1df413d84150096 0x6c662875700f2 0xcfc09587cc8027 0x2c9c073810d08ca) (w 0x1d5c03c80130f5a 0x16a009c01b198a 0x7ec0fc84e10016 0x16bc32f80f701e6)) (q (w 0x1d5c03c880d164e 0x9ec20a898f0122 0x12e008803f0efa 0xf202dc19f0fa5) (w 0x35c560805b0616 0x1a8c224813301a2 0x135c3418603101a 0xb3c098899e80cf))) (q (q (w 0x10e03380430fa6 0x11ac033ca230255 0x1eb202dc74b00b6 0x1df4009804b0086) (w 0x132009c03f0022 0x442021c46b0926 0x1532009c79f0026 0x10b4514404b89de)) (q (w 0x108c23189530956 0x13600d83ed0096 0xb3c02680e7133d 0x12c46b877f0fc2) (w 0x4c048803f07da 0x1192025c0010022 0x39c01c833f004e 0x1a8c46b813309ee))))) (q (q (q (w 0x135c3418603101a 0x1dc2be40278036 0x235c0008131133e 0x12c3d68211004e) (w 0x440098091007e 0x11ac03080508073 0x4cc3f486a309aa 0xfb4119850901ce)) (q (w 0x354c3c1404b8036 0x3164073802d08ca 0x1eb40958b27067e 0x6c03c877b0096) (w 0x8ec08f82b8805b 0xfb425384ef066e 0x39c09986150ca6 0x12e01680790a12))) (q (w 0xfa42b085290a09 0x19a021c01b0086 0x6c0138043021a 0x39c06b8ac100b6) (w 0x1eb44068b270d46 0x6c03c802d0096 0xfc00080390eae 0x4e3cf80110026))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644571322),(2,1044962119425319027),(7,411078048215947592297046454630857218318378),(8,8265123243003229978689),(9,67707446821770997437046849),(10,1581239),(11,136903090692231),(12,963884132261617799),(13,223),(14,626472622171585117411285262450),(15,14698537099),(16,1441214007528054825),(17,1134969232866893871),(18,113257281495087),(20,16711360567),(21,4612203994511305039927),(23,76171477306276167078764686),(24,515043508537341656271311437958),(25,1117024664419754081),(26,34155475209903144557821969),(30,55497358135064917938633509464619204614),(32,120406858940471),(34,1135039051855257647),(35,37783396267782814931476486),(36,1974503),(41,297139765346391497843694592048),(43,1540287703248683087),(44,544997681681326127),(46,68009715026031669142495374),(47,1974318),(49,8855301948774091194415),(56,74962256289203565623779375),(58,12282028078),(62,1892559),(63,11807051250632538669238),(67,132506251927705),(69,139103321661585),(70,35738087669789),(73,15100747862),(74,139104395567159),(75,4362461201),(76,932341341542989970),(78,118211728785612),(79,827016490278177945588622549056),(82,19194306586),(88,8892402616801443758222),(90,8338914727845095194738),(92,16040714286),(95,19647221518750894159888413),(96,102264782643258),(97,9335088385292863995920),(102,50033081049117),(111,105562780868657),(116,224852074258438),(119,238),(120,1085491220019650705),(128,589329282504820464735093113000),(130,1414163272303001611),(131,9298194926832661831741),(135,270248417060904986),(137,123709286916303),(141,1753143),(144,995415378846400626),(146,54407565547911714012545164),(147,2535598340524442603861469882122289),(148,963833549088890959),(151,1139534413333717165),(153,19193348110),(157,981884782714298422),(163,100608535552014),(167,6491118875392857350265696187170822),(169,222104838832168),(170,1892527),(171,39880734544378265705939236017780392070),(176,31131758528153741401669642),(179,9335151502766045298844),(181,503638508511097501599067267999990800597032),(189,7139717694814575338281875643105305),(190,8855364999162767032367),(191,3579078221297661067270),(192,9335052420824390131869),(201,53331616178190),(205,132503030603822),(206,105563317526592),(207,1837662170403053647),(210,76171182000654279917297679),(217,16711868440),(227,35737282355225),(228,1085491219147202705),(238,1139531665829879979),(243,62126769430542),(245,1245239),(256,16107815009),(262,9298276019114752237646),(263,1441288233086795824),(266,911198831170329078187952701488),(269,139104932954226),(273,1835201),(278,16174817425),(282,596754201993319784273983955086),(288,65893541556454353273544768),(295,7600923335263932358715),(299,8043645190834743615543),(303,100617327632498),(305,950361788171845811),(306,819754100241612915),(313,562985691509088281),(315,5608458752491461664792),(318,1080969475363307534),(341,139104395944141),(347,284755528844462395449703284742),(352,569519521498012341689539149939),(360,62127709102127),(361,123709756219537),(363,1842040971433844776),(367,1139547609016713330),(376,960732746783178471124440047654),(387,8276050093369543095791263295307786),(396,1491096),(399,15101075511),(400,1139534415481421978),(402,35737819283495),(408,8781650099713018028174),(412,2250764014361141116938),(424,138548666662967),(428,71939646596776408078753966),(435,12322934004626561294353),(445,12322933991431280402446),(447,8338914710249687531634),(450,1135012671697158205),(470,75264524664630714949877934),(471,1558296054712582170),(473,131945757810735),(478,123709286916241),(480,1139543212916744401),(488,1499200),(502,120410953375858),(505,120410684416114),(508,238048629874705),(511,7504798598752878630140239046606888),(535,134705409581170),(545,134704335839346),(552,432),(553,420),(570,138548934844507),(574,8338928240844812271730),(581,102816619479154),(587,139103322153074),(588,1139534964968824946),(589,1121520016166199441),(596,34156139337732942140547119),(600,9003029041347177382002),(602,15168348274),(604,517970588104056911),(607,517964540790104090),(608,68723839295536),(619,428),(621,424),(622,10552573551335520911386),(626,1139547610090455154),(632,9297807598024261525520),(638,102816619511922),(639,9335169525958097338483),(641,9335169510015111487603),(642,139104932921458),(645,139104932823154),(648,794704),(651,1139534962821079154),(658,76171514195260711783161971),(659,1139547610023592096),(663,69520097640894297032425587),(664,1139543209829310579),(666,1085485721588998279),(672,981902930159394931),(675,626465670036393533157133615219),(676,842273197957398643),(677,76473745587107379573063794),(678,1139547610090717298),(691,7464223873909382567510261274902572),(692,1139547611030405301),(693,62129386946608),(696,1121528813870030962),(700,1135043460707532914),(709,222654258888719),(710,136343804370992),(727,292766414593712142),(757,213856219643910),(759,216055242899462),(761,218254266155014),(762,213308745809960),(763,34456636623030742931537938),(767,3449143),(768,3481969),(769,3514655),(770,3547451),(775,102816619585650),(776,1121528813870391469),(792,3186987),(794,2140020494574620327942),(798,3547439),(801,3186995),(805,3547447),(814,32989308665882),(817,66524816007216),(819,563012080190840879),(820,3547457),(826,224306009833544),(832,3481935),(833,3514703),(842,3514711),(845,3514715),(851,26391433527334),(857,3449191),(858,3481959),(863,102816619380883),(872,3449203),(878,463901001410535438),(882,102816284000428),(890,1950159247186976782),(933,794716),(938,562999985562935343),(942,463901001343385614),(963,1753270),(1015,4362567728),(1023,3481903),(1028,1035947773545725979),(1030,413),(1033,62126769537071),(1034,12322888959833724805134),(1035,1288149352678817839),(1045,3547423),(1046,11142297321521979711530),(1049,1441214007528063023),(1058,8043712770668483002454),(1060,11437526296992653131814),(1065,220455571390504),(1067,127008023109774),(1074,3514721),(1084,139103322218696),(1090,1121528812259319953),(1093,139103053766856),(1096,126458199736422),(1097,62126769504303),(1099,6107144206),(1100,8191340772507981660298),(1102,14899863727),(1106,842273747645841542),(1109,193520556695625),(1119,138548934615101),(1120,13208413754460270542886),(1128,12550856851),(1131,7584096335),(1140,1918659564040838266886),(1146,8486502173637977514081),(1147,132505379938511),(1150,9335052420824927125704),(1155,139102986543307),(1157,1071953479747092526),(1180,15101255884),(1181,118211594543239),(1182,16711950540),(1191,122060220809417),(1203,9187564043225508741272),(1210,8389402715),(1211,1950094376000937998),(1212,8781650092566124912779),(1219,157234122432526),(1222,589328980125787105439929417928),(1231,100609340956698),(1240,11806425149669825175577),(1242,27448238090),(1244,16711360598),(1256,4362567736),(1278,11806479219254303776797),(1289,4362534960),(1292,100616656707630),(1306,16711868620),(1308,8781695141208057888974),(1309,16711778457),(1310,1441220604597854264),(1314,139104932823221),(1316,1612416766616059942),(1329,1044962122311327951),(1334,139104395993293),(1337,12953264273),(1344,132503232192558),(1345,9298244511517264969931),(1361,157233317101585),(1365,1581105),(1368,97318457401482),(1375,1071974922706862215),(1377,1441220608355999797),(1379,1747432393037717551),(1383,1819489987075645487),(1384,120409073991837),(1389,8191286724913870004363),(1422,1040455773166624934),(1425,164380478373928),(1426,63779392602162),(1427,5301985306),(1428,11437499272096421175334),(1440,11142342363015744405542),(1443,1859699),(1446,113259361722383),(1450,8855365002462174257199),(1451,927847080649941007),(1464,8892402627797768110256),(1483,1121530463741853863),(1496,139104932987061),(1517,16175194158),(1527,9298122849998177460310),(1540,842273747646120104),(1551,102816619552906),(1554,1121520017172832401),(1572,12282355881),(1574,119857236893723),(1580,117660227665978),(1588,6125438744705404038538038238920710),(1589,1441214007528095791),(1591,102816619528327),(1595,126447528566823),(1607,91284893901607603404111910),(1625,136905574195431),(1629,13577312602188029632529),(1630,139104932307058),(1644,1013431976714248337),(1665,1441218405574606903),(1681,12550856818),(1682,19646963250823611354791942),(1686,8781442906089055207470),(1690,13824811023),(1700,139104933027954),(1720,25390246441301327309316143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573743 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9e4098cbd049d 0x7aa009c0130f85 0xb63c387690862 0x1da201cc0010026) (w 0x10ac0f5403f8026 0x1edc4ba87d28087 0xee404282348097 0xff43a5404d8036)) (q (w 0xec0de863480a3 0x354098875d0dba 0x364049405b819e 0xc7c111406183d6) (w 0x1be00a876900cf 0x1de27282630a99 0xe1a03dc01b0711 0x6c23e40818036))) (q (q (w 0x21600d89788107 0x23f2047c01b1319 0x6c44c40918036 0x26e00d8cd88127) (w 0x2b6a050c01b11e9 0x6c16040a38036 0x2ce00d8330815f 0x309205bc01b1139)) (q (w 0x6c0c040bb8036 0x6e00d894e817b 0x6d2044c0890ead 0x6c43ab40d583ae) (w 0x3860eb818481bb 0x14ba071c1550ead 0x28c3ab40e583ae 0x3ce60f87568147)))) (q (q (q (w 0x1d5a07ac1d70dc9 0x75c55840b7816e 0x26604c875681fb 0x402086c1d70759) (w 0x75c1ac410183ae 0x4560eb827c8223 0x1d5a08bc1d702ad 0x1343ab4005800a)) (q (w 0x4666248756809b 0x59406980db18d1 0x20b401b8338823b 0xffa08fc77b0dba) (w 0x47c12282cb023a 0x204c010889304de 0x18f4406865f03fe 0x47e22986d108a2))) (q (q (w 0x48e6a48cbd02cd 0x26c408f89b90e69 0x203432f85bf0cce 0x4b64ba87888257) (w 0x284c13782930239 0x476228863d0fde 0x5aa026c19b0099 0x224c40980210522)) (q (w 0x4d63aa87b48263 0x209bc06f0f1d 0xe409b413980de 0x1f0a01cc0b700de) (w 0x10a43d6413f8402 0xe4037800101b2 0x1cb408f89b88073 0x1bc01c878f0faa))))) (q (q (q (q (w 0x1644d887d90b7e 0x1e3c406865f0faa 0x1662e7806f0072 0x1bc3ea812b00fd) (w 0xe4406865f04f6 0x1663be8059026e 0x1fe3ea81ff041d 0x47e406865f04f6)) (q (w 0x203432f81310fa9 0x16fc22986d1048a 0x4dc2e784f3023e 0x1df401c805900de) (w 0x1f5401587da80b3 0xae3be8059026e 0xac13d8bb100ed 0x11ac29c84a880b3))) (q (q (w 0x1e1203bc50b0436 0x38c277411f91ae 0x13ba095c13900b2 0x16609c805900fa) (w 0x1643c8811f0f15 0x32f43a1411f80de 0x204c01382cd00ee 0x1bc02c811f0faa)) (q (w 0x4ac09c802b0efa 0x1bc05a812c804f 0x9e01387da80b3 0x144203bc0b50235) (w 0x13042df81270ac6 0xac4e882910faa 0x1df401382cf0272 0x1df2013c7c3026e)))) (q (q (q (w 0x18401340238046 0xae0228136804f 0x3c205ac2ab1271 0x28d44b340f1893a) (w 0x43408885431476 0x53a086c51f0aa2 0x284c0b182c903b6 0x203432f8b2913a2)) (q (w 0x1144325882b0c7a 0x1bc3be80390f1e 0x17ac17281048223 0x1eb406d80d3023a) (w 0x59439682f10862 0x91422886050c7a 0x1e3c08887cd052a 0xe409c877d00de))) (q (q (w 0x86c2b6850481a7 0x4e401380d301de 0x4345a3850481b7 0x9ec01c80db0a3e) (w 0x168201cc139004e 0x1b4c2ec85d508ee 0x80c2bf88530a72 0x203437387ef03ee)) (q (w 0x292454140db8b7e 0x23dc05880810606 0x16408d40b18aa6 0x9ec037878b0f2a) (w 0x16601c80d309de 0x4e401c802906a1 0xd84218808e8053 0x28ec17d83ab0afe)))))) (q (q (q (q (q (w 0x23dc06d87288073 0xe437d82570106 0xa445ed827b009a 0x10400840398526) (w 0x9c277806f0072 0x13040fb827301a6 0xb3c08780fb01ce 0x1df4406865f147a)) (q (w 0x18402c81390052 0x9ec27780768023 0x25d43dc403981a6 0xa40088039026a) (w 0x95a020c1370efa 0x1d540878c4d010e 0x28f4167802700de 0x10401c880d0cbe))) (q (q (w 0x443be81370052 0x4402480268023 0x1302013c7690023 0xdfa014c7db01be) (w 0x9ac05f4039803e 0x19744e881bd0412 0x3b4166808d0fde 0x1364c3871a8083)) (q (w 0x224c31e82c9001d 0x3e0ff84511026 0x1fbc381849b0709 0x1660ff845107f2) (w 0x4e403787710efe 0x1bc02c4061816e 0x1663bf8139016e 0x394053818911d1)))) (q (q (q (w 0xb2c039806d0012 0x7fc40985af0592 0x2dc00f80170faa 0x1df409c80270ad2) (w 0x8c05b4077826e 0x8e3ea813700ee 0x1ee415b83290619 0xac43e184f90ad6)) (q (w 0x5840a986a70a26 0x17bc33b84530d66 0x20e03680730b16 0x34406281b30f59) (w 0x20c3e640878272 0x224c2d7826f0596 0x2dc1b981ff1026 0x4dc3be80870faa))) (q (q (w 0x5c01c40238046 0x48a01cc4ef0272 0x4e401c84ef096a 0x2dc09b877d008a) (w 0x8e03e80270046 0x2412f83f305bd 0x1d1a00fc017003e 0x4e405b88170936)) (q (w 0x204c30182cd0046 0x4dc03b877d09ae 0x241c0404039816e 0x19408988790602) (w 0x155c21c843303ce 0x2dc09c81370072 0xac05b40398046 0x8c3ea803900c2))))) (q (q (q (q (w 0x13bc21484b08057 0x7c03e8d49092e 0x2dc0228058803f 0x9c011802b003e) (w 0x3ba00fc1370272 0x7e00f80238aa6 0x7c03780130f1d 0x7c3cf4013804e)) (q (w 0xe602087468057 0x4e4020c4290025 0x27c169819c808b 0x16600f806f0f0a) (w 0xd438182d318b1 0x11243d6801f0ee6 0xe605d8038806b 0x1863cf83670e21))) (q (q (w 0x1eb402c80350072 0x7c02284db0d02 0x224201ac0130272 0xcac029403985a6) (w 0x1ac1cc8cbb06f6 0x1e7401c870f0416 0x1bc01a878d0ef6 0x1a0430085bf0026)) (q (w 0x7c09c804509b6 0xe6292828c806b 0x3164381808b0512 0x1a043d6877306ce) (w 0x1c82029c01f09b6 0x904065846b0136 0x22c38d405980de 0x32c4cf8385059a)))) (q (q (q (w 0x4c03780bb189a 0x4c013805900d7 0xd409c80450f5a 0x1a0400f806080b3) (w 0x9c029805909b6 0x4e402287ad0026 0x202403584dc80a7 0xd4029878d0ef6)) (q (w 0x1143d684511056 0x4e400f806f004e 0x10f439740538faa 0x421487ad0196) (w 0x6009806f006a 0x152a01ac02700d6 0xd43be4059892e 0x4e402087ad026e))) (q (q (w 0xd4014877c806b 0x1bc020813700b2 0x4c09c84ef0002 0x452000c7d500a6) (w 0x7c0378001169a 0xd600f817c8053 0x4e400980bb0051 0x2d5c4c3873a8053)) (q (w 0x10600f806f0ee2 0xd440982d1049d 0x180c01480630082 0x400f806f09ae) (w 0x149c21983bc8003 0x2ec0378813070a 0x10607180008053 0x2ec01481430e35))))))) (q (q (q (q (q (q (w 0x71c0c681e3169a 0x7fc26d87ff003e 0x6940f340299126 0x14e401483ff0436) (w 0xb3416582af0ace 0x224c260800f0592 0x4dc0ff80351026 0x427980130022)) (q (w 0x1b4426d86010b7e 0x7c020813908a6 0x1e402640018faa 0x17c000400f8196) (w 0x44037803e8053 0x14402b4035803e 0x20544da83930cea 0x1a5407b84310f5a))) (q (q (w 0x135c59381930d02 0x1e2c5ab878d09b6 0x1bc01a87710f0a 0x4e4014843d003e) (w 0xfe037819c806b 0x32c2d780bb04ed 0x135c3018079001e 0x4e401f80c10056)) (q (w 0x1eb40148013001f 0x1da2014c035008a 0x428f8011000a 0x11400787ac800b) (w 0xa4009843d000a 0x10bc14540058272 0x15c40ad8cb3032a 0x2dc42148a39004e)))) (q (q (q (w 0x4c00284330c22 0x154409c851f003e 0xab4000c0010052 0x3e05b813e800b) (w 0x2008c2c70001 0x42c000401384a2 0x9e0848000803f 0x2014c1030001)) (q (w 0xb0c000402b81fe 0xfe1628000806b 0x92a020c0050351 0x183c0004045800a) (w 0x14606e8000809b 0x2029c25b0001 0x2b4400040578916 0x186604800080b3))) (q (q (w 0x323a031c4fd0001 0x2344000406b800a 0x20e691800080ef 0x2043c0f30001) (w 0x1afc000408b8a92 0x23e07a8000811b 0x204dc12f0001 0x229400040198032)) (q (w 0x29e6378000813f 0x16a000c0bd0001 0x142fb405b800a 0x424981dc800b) (w 0x2de06787688003 0x24205ec3ed0af1 0x6c04e888b120e 0x246175878e8037))))) (q (q (q (q (w 0x2e400c8089157d 0x3e02f800e8113 0x16205fc1290f99 0x10c3b440018002) (w 0x12fa021c787001e 0x21c02140c188ea 0x21e008805180a2 0x3163dc84b90f59)) (q (w 0x135c301800d0265 0x32e00984fe801b 0x10c04d8051006a 0x28640ad4035801e) (w 0x26c01a851700ae 0xd602184ef001e 0x1fbc0fb80a51215 0x2e426b86030f1e))) (q (q (w 0x854460810680af 0x214051838d0606 0x7dc004804f0052 0x2e43ea80151a5a) (w 0x5743ec80430112 0x2261448042809f 0x5404c804f00ad 0xd4028808701ce)) (q (w 0x136c35a880d0d8e 0x13e021808900a6 0x2bc3dc80c10f59 0x1d404f801f0052) (w 0x13c043805301ce 0x18c02180350112 0x34b201ac0510086 0x22400980531502)))) (q (q (q (w 0x10c028803517b6 0x7c0044035810e 0x26c01c401f804e 0x3c044804d00c2) (w 0x17c02180350232 0x3f4177400f81c6 0x3c01f8265000e 0x16c09940278116)) (q (w 0x9e013878e806b 0xe60df8b2300d5 0x1ffc0d0882d0f99 0x4400781ff09b6) (w 0x9e3ea8769004e 0xa0a021c6310081 0x352026c23f0522 0xfc2988265000e))) (q (q (w 0x31dc007404f8022 0x2124123858a80a3 0x1d7441687d9159e 0x17fc02684db0ffe) (w 0x180c01a405388a6 0x7642c6403589ae 0x1f34029c053006a 0x1e3c3b4800f00a2)) (q (w 0x13e0078027009e 0x1c440ad88850f3d 0x14601a807900d2 0x32406c89b90e55) (w 0x1da404a805100af 0x9c007804f00a3 0xa5c36d85c6809f 0x1e7c017822280b7)))))) (q (q (q (q (q (w 0x3c01a806500f2 0x11c3c7402f8f9a 0x1f6c01a8073016e 0x166c02d405f8fb2) (w 0x17c3e887d30f1a 0x1da4007880d005e 0x1eb2017c04f004e 0x2c417f80d9146a)) (q (w 0x1940b284db0d6a 0xd403c879f001e 0x13c02b805b801e 0x9e3b48027005e) (w 0x6fc03680430be9 0x20cc1498b41006a 0x203432f878f1026 0xbe0b284db0ffe))) (q (q (w 0x19c3e682690faa 0x10e013800f0ed2 0x782027c1650d4d 0x291202bc4db0ffe) (w 0x242030c5530166 0x1c44020822d037e 0x1cc03485f30c66 0x13c36e8037019e)) (q (w 0x3c3e6880d0cbe 0x34943c740378086 0x33c01a807300da 0xdc0fb82ef04d2) (w 0x1da400787cd004e 0x1a40238716804f 0xa4413f8c68806b 0x31ac0ff80378042)))) (q (q (q (w 0x10e3e7878d1066 0x845a0803918d5 0x12c3e0402183fe 0x14d40e4801f0073) (w 0x1e74021870f0e56 0x136c3ff880d0cbe 0x3c551800d164e 0x39c06484d70c06)) (q (w 0x12c02d805e8097 0x2dc06c87ad00ce 0xba027c027001e 0x13c3ea878f009a) (w 0x1eb4033804b02ca 0x17fc01380d9016e 0x1d12017c00f08a6 0x241d784730056))) (q (q (w 0x21400f833f108a 0xee429a808100f6 0x30c53980430aa6 0x3c3ce870f0e56) (w 0x29cc396401f81ce 0x142015c0c90e22 0x1e3c1dc805300c2 0x82021c1650e22)) (q (w 0x10c3ea878f009a 0x7c0b2802b0f3e 0x1eb405b80c900ca 0x2a8c593800d0266) (w 0x203432f80e701b2 0x1144325882b0c7a 0xbc00784d70d36 0x204a006c769004e))))) (q (q (q (q (w 0x1e845aa8833006e 0x33c3d688570f0a 0x1e4039806501b2 0x114431e880d0cbe) (w 0xecc19281e2803f 0x68455580568043 0x39c010878f0022 0x18f426b86030266)) (q (w 0x3c69a800f08a2 0x402010c00d0092 0x155c58e8a630332 0x340108b470236) (w 0x51a006c769001e 0xb5c0cf402180f2 0x2a407c817e804f 0xbe1e8800c8057))) (q (q (w 0x3c006802507a1 0xde02480258faa 0x3a418384790e95 0x1ee4000874701d6) (w 0x1f340c980c70056 0x135c34187c30e5a 0x603c8b270862 0x4021c0bf0f85)) (q (w 0x63cf800f006e 0x24f41e085430b05 0xa24009815b0a56 0x3bc007802103ee) (w 0x34000879f0136 0x9c4e84001804a 0x1cb426b886502f6 0x7ec0fc87db0f86)))) (q (q (q (w 0x10c402140138042 0x4e1e8879f0026 0x2ec01e88970e8d 0x1eb4388830b01ae) (w 0x2c9c05484d70d06 0x1f34214800f00f2 0x3c1e8802103fa 0xdc00080130f3e)) (q (w 0x792000c00d001e 0x2b459240138082 0x1cc02340278156 0x167c2ce8d70807b) (w 0x8ec1ea8b250042 0x22ac001803f0126 0x135c43280a10326 0x1f0c59380e700f2))) (q (q (w 0xac3dc40038fb2 0x1f0c59380a10016 0x151a001c7d90006 0x29b405a83210806) (w 0x1c3c07887448017 0x863db8097019a 0x31404d80a7015d 0x234001800b0042)) (q (w 0x1f6c0078b2701ce 0xdc012800d0f3e 0x4a001c02f0002 0x7e456381610c62) (w 0x170a005c63d12ee 0x794022858709ea 0x2c563803b0c86 0x135c301813312ee)))))))) (q (q (q (q (q (w 0x1b4440686db0c7a 0x11443348ac308a6 0x1f34005c59b004e 0xf2009c0790fb2) (w 0x1e94106800b004e 0xc2e780130f3a 0x3c0008037005e 0x1bd2000c00d04f6)) (q (w 0x31a2001c4510766 0x3842cc8189004e 0x9bc146815d172e 0x18f4449881303fe) (w 0xc03987d508a2 0x3bc2a98557005e 0x340008017001e 0x2e03e80008007))) (q (q (w 0x1ecc5f78027008d 0x23a009c0730f62 0xc200bc09b0196 0xedc09e805500ba) (w 0x1c5c27880268043 0x27f43a38021006a 0x1cc00480170fb6 0x1dc33481e700ca)) (q (w 0xf443e18427012e 0x1f54228800f0066 0x8604f82888013 0x15402e81170249) (w 0xa4003800f027a 0x1cc0688034800f 0x940038020804b 0x4c3ed89fd0e8e)))) (q (q (q (w 0x5c33481e700ca 0x2400a80330f86 0xbc3ea800f08a2 0x3400080030016) (w 0x16428188be800f 0x5740ef81a10022 0x204c0ff828d0512 0x24ec2a084510c7a)) (q (w 0x1c1e887d50032 0xc0068001001e 0x20c000c0010046 0x272003c3190007) (w 0x177c04785430886 0x3c04a84990bc2 0x1442440098002 0x10ac003400582ca))) (q (q (w 0x1f5400f81e6800f 0x1243b4878f001e 0x12641f6801a8017 0x46c00584ef0002) (w 0x2f43c3400d8ed2 0x2c2778001001a 0x484004400d805a 0x13bc00780710002)) (q (w 0x2400e807e8013 0x3c406865f0002 0xb4005878f0236 0x3a004c769001a) (w 0xe42ff8001000a 0x340c0fc81fb019e 0x197c3c787d90cc6 0x340048453101a))))) (q (w 0x6016800b001e 0x43b2813b0edd 0x1c001800d0012 0x3780030f0e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h16 h31 h53 h55 h59 h61 h64 h79 h92 h94 h95 h108 h117 h123 h125 h128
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2573743 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1192,(R u34 Z2134 34),Z3335⟩,⟨Z332,(R u11 Z1355 11),Z2354,Z3684⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2633,Z3901⟩,⟨(R Z964 u81 81),Z2005,(R Z2910 u128 128),Z4063⟩⟩,⟨⟨(R Z139 u75 75),Z1222,(R u108 Z2250 108),Z3489⟩,⟨Z403,Z1410,Z2375,Z3756⟩,⟨Z701,(R Z1794 u97 97),Z2679,Z3925⟩,⟨Z1023,Z2029,(R Z2989 u50 50),Z4110⟩⟩,⟨⟨(R u65 Z225 65),Z1242,(R u108 Z2270 108),Z3547⟩,⟨(R Z509 u66 66),(R (R Z1494 u94 94) u95 95),(R u63 (R u15 Z2402 15) 63),Z3813⟩,⟨Z820,Z1854,(R (R Z2778 u50 50) u53 53),Z3951⟩,⟨(R u18 Z1083 18),Z2054,Z3086,Z4135⟩⟩,⟨⟨(R Z296 u66 66),Z1280,Z2324,Z3615⟩,⟨(R u108 Z604 108),Z1525,(R u108 Z2468 108),Z3863⟩,⟨Z924,(R u98 Z1937 98),Z2872,Z4039⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2088 u33 33),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1200,(R u108 (R u98 Z2154 98) 108),Z3385⟩,⟨Z345,(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),Z2359,Z3690⟩,⟨Z663,Z1754,(R Z2642 u123 123),Z3907⟩,⟨Z970,Z2009,(R (R Z2935 u59 59) u61 61),Z4069⟩⟩,⟨⟨Z184,Z1226,(R u108 Z2255 108),Z3496⟩,⟨(R u11 (R u1 Z417 1) 11),Z1414,Z2379,Z3762⟩,⟨(R Z720 u94 94),(R u34 Z1800 34),Z2690,Z3931⟩,⟨(R (R Z1048 u17 17) u53 53),Z2039,Z2994,Z4114⟩⟩,⟨⟨(R u65 Z232 65),Z1254,Z2276,Z3575⟩,⟨(R u15 (R u11 Z518 11) 15),Z1501,(R u127 Z2420 127),Z3829⟩,⟨(R Z824 u79 79),Z1880,Z2799,Z3957⟩,⟨(R u82 Z1103 82),Z2058,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4139⟩⟩,⟨⟨(R u15 Z308 15),Z1288,(R Z2328 u125 125),Z3619⟩,⟨(R u15 Z619 15),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2485 u128 128),Z3874⟩,⟨(R Z938 u17 17),(R u98 Z1944 98),(R (R Z2883 u55 55) u64 64),(R (R Z4045 u53 53) u117 117)⟩,⟨Z1159,Z2094,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1159⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z1211,(R u98 Z2161 98),Z3452⟩,⟨(R Z351 u79 79),Z1395,Z2364,Z3703⟩,⟨(R Z667 u79 79),Z1777,Z2652,(R (R Z3913 u53 53) u117 117)⟩,⟨(R u18 Z983 18),Z2014,(R (R Z2959 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R Z191 u66 66),Z1230,(R u108 Z2259 108),Z3517⟩,⟨(R u65 Z440 65),Z1455,(R u63 Z2388 63),Z3773⟩,⟨(R u15 (R u11 Z735 11) 15),(R u108 (R u98 Z1827 98) 108),(R Z2694 u114 114),Z3937⟩,⟨Z1063,Z2043,Z3003,Z4122⟩⟩,⟨⟨(R u65 Z239 65),Z1262,(R Z2300 u61 61),Z3589⟩,⟨(R u15 (R u11 Z525 11) 15),Z1506,Z2435,Z3837⟩,⟨(R Z828 u79 79),(R (R Z1904 u97 97) u117 117),(R u127 Z2837 127),Z4017⟩,⟨(R u82 Z1115 82),Z2062,Z3196,Z4156⟩⟩,⟨⟨Z316,(R u18 Z1303 18),Z2332,Z3635⟩,⟨Z628,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3882⟩,⟨Z949,Z1955,Z2889,Z4050⟩,⟨(R Z1179 u95 95),Z2106,Z3320,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1215,(R u108 Z2197 108),Z3464⟩,⟨Z399,Z1403,Z2369,Z3735⟩,⟨Z679,Z1789,Z2665,Z3917⟩,⟨(R u82 Z1000 82),Z2021,Z2965,Z4104⟩⟩,⟨⟨(R u1 Z207 1),Z1234,(R u108 Z2266 108),Z3540⟩,⟨Z459,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3794⟩,⟨Z816,(R u98 Z1837 98),Z2753,Z3945⟩,⟨(R (R Z1075 u81 81) u117 117),Z2047,(R Z3015 u114 114),(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨Z282,Z1271,Z2307,Z3601⟩,⟨(R u15 (R u11 Z531 11) 15),Z1514,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3854⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R u127 Z2850 127),Z4030⟩,⟨Z1132,Z2067,(R (R Z3201 u61 61) u64 64),(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1337 u92 92) u94 94),Z2342,Z3651⟩,⟨(R u15 Z633 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨Z960,(R Z1982 u55 55),Z2904,Z4056⟩,⟨Z1184,(R Z2115 u97 97),Z3325,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1196,(R u108 (R u98 Z2145 98) 108),Z3337⟩,⟨Z333,(R (R Z1363 u31 31) u59 59),Z2356,Z3686⟩,⟨Z652,Z1746,Z2636,Z3902⟩,⟨(R Z965 u81 81),Z2006,(R Z2911 u128 128),Z4064⟩⟩,⟨⟨Z172,Z1223,(R u108 Z2252 108),Z3491⟩,⟨Z404,Z1411,Z2376,Z3758⟩,⟨Z702,(R Z1795 u97 97),Z2680,Z3928⟩,⟨Z1025,Z2031,(R Z2990 u50 50),Z4111⟩⟩,⟨⟨(R u65 Z226 65),Z1247,(R u108 Z2271 108),Z3553⟩,⟨(R Z510 u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u127 Z2411 127),Z3816⟩,⟨Z821,Z1867,Z2793,Z3952⟩,⟨(R u18 Z1087 18),Z2055,(R (R (R Z3092 u44 44) u59 59) u64 64),(R (R Z4136 u53 53) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1282 u81 81),(R Z2325 u125 125),Z3616⟩,⟨(R u108 Z606 108),Z1606,(R u108 Z2472 108),Z3866⟩,⟨Z934,(R u98 Z1938 98),Z2875,Z4040⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2089 u33 33),(R (R Z3229 u94 94) u128 128),Z4167⟩⟩⟩,⟨⟨⟨Z88,Z1202,(R u108 (R u98 Z2157 98) 108),Z3395⟩,⟨(R Z347 u79 79),(R (R (R Z1391 u75 75) u92 92) u123 123),Z2361,Z3691⟩,⟨Z664,Z1763,(R Z2645 u123 123),Z3908⟩,⟨(R u18 Z971 18),Z2010,(R (R Z2938 u59 59) u61 61),Z4070⟩⟩,⟨⟨Z185,Z1227,(R u108 Z2256 108),Z3498⟩,⟨(R u11 (R u1 Z420 1) 11),Z1418,Z2381,Z3763⟩,⟨(R Z721 u94 94),(R u34 Z1802 34),Z2691,Z3934⟩,⟨Z1051,Z2040,Z2995,Z4118⟩⟩,⟨⟨(R u65 Z233 65),(R Z1256 u17 17),Z2281,Z3579⟩,⟨(R u15 (R u11 Z519 11) 15),Z1502,(R u127 Z2422 127),Z3830⟩,⟨(R Z825 u79 79),Z1893,(R (R Z2801 u114 114) u117 117),Z3958⟩,⟨(R u82 Z1108 82),Z2059,(R u108 Z3111 108),Z4140⟩⟩,⟨⟨(R u15 Z309 15),(R u18 Z1290 18),Z2329,Z3620⟩,⟨(R u15 Z620 15),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2488,Z3875⟩,⟨(R Z940 u17 17),(R u98 Z1948 98),(R (R Z2884 u55 55) u64 64),Z4046⟩,⟨Z1162,Z2096,Z3317,Z1162⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z1212,(R u98 Z2163 98),Z3460⟩,⟨Z353,Z1399,Z2365,Z3719⟩,⟨(R Z668 u79 79),Z1778,Z2654,Z3914⟩,⟨(R u18 Z985 18),Z2016,(R (R Z2960 u123 123) u125 125),Z4077⟩⟩,⟨⟨Z194,Z1231,(R u108 Z2261 108),Z3521⟩,⟨(R u65 Z449 65),Z1464,(R u63 Z2390 63),Z3787⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1828 98),(R Z2696 u114 114),Z3938⟩,⟨(R (R Z1071 u81 81) u117 117),Z2044,Z3004,Z4123⟩⟩,⟨⟨Z244,Z1264,(R Z2302 u61 61),Z3591⟩,⟨(R u11 Z528 11),Z1510,(R (R Z2456 u44 44) u64 64),Z3847⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1906 34),(R u127 Z2840 127),Z4019⟩,⟨(R u82 Z1121 82),Z2063,(R (R Z3198 u61 61) u64 64),Z4157⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1306 18),Z2333,Z3639⟩,⟨(R u15 Z630 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2594,Z3883⟩,⟨Z950,Z1958,Z2892,Z4053⟩,⟨(R Z1180 u95 95),Z2109,Z3321,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1216,(R u108 Z2198 108),Z3465⟩,⟨Z400,Z1404,Z2370,Z3739⟩,⟨Z681,Z1790,(R Z2670 u50 50),Z3918⟩,⟨(R u82 Z1008 82),Z2025,Z2966,Z4105⟩⟩,⟨⟨(R u1 Z211 1),Z1235,(R u108 Z2267 108),Z3542⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R u63 (R u15 Z2398 15) 63),Z3799⟩,⟨Z817,(R u98 Z1838 98),Z2767,Z3946⟩,⟨Z1076,Z2051,(R Z3016 u114 114),Z4129⟩⟩,⟨⟨Z287,Z1273,Z2309,Z3602⟩,⟨(R u11 Z532 11),Z1515,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3858⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),(R u127 Z2852 127),Z4034⟩,⟨Z1135,Z2076,(R (R Z3224 u125 125) u128 128),(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨Z323,Z1341,Z2343,Z3668⟩,⟨(R u15 Z634 15),(R u98 Z1735 98),Z2627,Z3895⟩,⟨Z961,(R Z1983 u55 55),(R Z2906 u128 128),Z4059⟩,⟨Z1187,Z2117,Z3327,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,(R u98 Z2148 98),Z3339⟩,⟨Z336,(R (R (R Z1388 u75 75) u92 92) u95 95),Z2357,Z3688⟩,⟨Z653,Z1751,Z2639,Z3903⟩,⟨(R Z966 u81 81),Z2007,Z2912,Z4067⟩⟩,⟨⟨Z174,Z1224,(R u108 Z2253 108),Z3493⟩,⟨Z405,Z1412,Z2377,Z3759⟩,⟨(R Z718 u94 94),(R Z1796 u97 97),Z2681,Z3929⟩,⟨Z1037,Z2033,(R Z2991 u50 50),Z4112⟩⟩,⟨⟨(R u65 Z227 65),Z1248,(R u108 Z2273 108),Z3559⟩,⟨(R u15 (R u11 Z513 11) 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u127 Z2414 127),Z3823⟩,⟨Z822,(R (R Z1875 u33 33) u53 53),Z2794,Z3955⟩,⟨(R u18 Z1089 18),Z2056,(R (R Z3093 u59 59) u64 64),Z4137⟩⟩,⟨⟨Z300,(R Z1285 u81 81),(R Z2326 u125 125),Z3617⟩,⟨(R (R Z612 u75 75) u92 92),Z1617,(R u108 Z2474 108),Z3868⟩,⟨Z935,(R u98 Z1942 98),Z2878,Z4041⟩,⟨(R (R Z1155 u31 31) u55 55),Z2091,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z1205,(R u108 (R u98 Z2158 98) 108),Z3424⟩,⟨(R Z348 u79 79),(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),Z2362,Z3696⟩,⟨(R Z665 u79 79),(R Z1768 u33 33),(R Z2646 u123 123),Z3909⟩,⟨(R u18 Z972 18),Z2011,Z2947,Z4073⟩⟩,⟨⟨Z187,Z1228,(R u108 Z2257 108),Z3500⟩,⟨(R u11 (R u1 Z421 1) 11),Z1447,Z2382,Z3764⟩,⟨(R Z722 u94 94),(R u34 Z1811 34),Z2692,(R (R Z3935 u53 53) u117 117)⟩,⟨Z1052,Z2041,Z2997,(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1259 u17 17),Z2285,Z3581⟩,⟨(R u11 Z522 11),Z1503,(R u127 Z2425 127),Z3831⟩,⟨(R Z826 u79 79),(R (R Z1901 u97 97) u117 117),(R (R Z2802 u114 114) u117 117),Z3959⟩,⟨(R u82 Z1109 82),Z2060,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1293 18),Z2330,Z3632⟩,⟨(R u15 Z621 15),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3880⟩,⟨(R Z941 u17 17),(R u98 Z1949 98),Z2886,Z4048⟩,⟨Z1168,Z2102,Z3318,Z1168⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1213,Z2170,Z3462⟩,⟨(R Z377 u16 16),Z1400,Z2367,Z3722⟩,⟨(R Z670 u79 79),Z1779,Z2655,Z3915⟩,⟨(R u82 Z997 82),Z2019,(R (R Z2961 u123 123) u125 125),Z4078⟩⟩,⟨⟨(R u1 Z199 1),Z1232,(R u108 Z2262 108),Z3524⟩,⟨(R u65 Z450 65),(R Z1468 u31 31),(R u63 (R u15 Z2392 15) 63),Z3789⟩,⟨Z814,(R u98 Z1829 98),(R Z2697 u114 114),Z3939⟩,⟨(R (R Z1072 u81 81) u117 117),Z2045,Z3010,Z4124⟩⟩,⟨⟨Z275,Z1265,Z2303,Z3595⟩,⟨(R u15 (R u11 Z529 11) 15),Z1512,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3848⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R u127 Z2841 127),Z4024⟩,⟨(R Z1126 u94 94),Z2064,(R (R Z3199 u61 61) u64 64),(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1322 82),Z2339,Z3641⟩,⟨(R u15 Z631 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2598,Z3884⟩,⟨Z951,Z1962,Z2897,Z4054⟩,⟨(R Z1181 u95 95),(R Z2112 u97 97),Z3323,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1217,(R u108 Z2201 108),Z3467⟩,⟨Z401,Z1406,Z2371,Z3745⟩,⟨(R Z694 u16 16),Z1791,(R Z2671 u50 50),Z3923⟩,⟨(R u82 Z1009 82),Z2026,Z2968,Z4108⟩⟩,⟨⟨(R u1 Z212 1),Z1236,(R u108 Z2268 108),Z3543⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3800⟩,⟨Z818,(R u108 (R u98 Z1839 98) 108),Z2768,Z3949⟩,⟨(R u18 Z1077 18),Z2052,(R Z3017 u114 114),Z4131⟩⟩,⟨⟨Z288,Z1274,Z2311,Z3613⟩,⟨(R u11 Z536 11),Z1516,(R u108 Z2462 108),Z3860⟩,⟨Z917,(R u98 Z1932 98),(R Z2855 u117 117),Z4035⟩,⟨(R Z1150 u31 31),Z2077,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4162⟩⟩,⟨⟨Z329,(R u11 Z1344 11),Z2344,Z3670⟩,⟨Z643,(R u98 Z1736 98),Z2630,Z3896⟩,⟨Z962,(R Z1984 u55 55),(R Z2907 u128 128),(R (R Z4060 u53 53) u117 117)⟩,⟨Z1190,(R u34 Z2122 34),Z3328,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1199,(R u98 Z2151 98),Z3341⟩,⟨Z342,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2358,Z3689⟩,⟨Z654,Z1752,(R Z2641 u123 123),Z3906⟩,⟨(R Z967 u81 81),Z2008,(R (R Z2934 u59 59) u61 61),Z4068⟩⟩,⟨⟨Z175,Z1225,(R u108 Z2254 108),Z3495⟩,⟨Z406,Z1413,Z2378,Z3760⟩,⟨Z719,Z1799,Z2682,Z3930⟩,⟨(R (R Z1046 u17 17) u53 53),Z2034,Z2992,Z4113⟩⟩,⟨⟨(R u65 Z231 65),Z1251,(R u108 Z2275 108),Z3572⟩,⟨(R u15 (R u11 Z517 11) 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u127 Z2416 127),Z3826⟩,⟨Z823,(R (R Z1877 u33 33) u53 53),Z2795,(R (R Z3956 u53 53) u117 117)⟩,⟨(R u18 Z1094 18),Z2057,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4138⟩⟩,⟨⟨(R u15 Z302 15),(R Z1286 u81 81),(R Z2327 u125 125),Z3618⟩,⟨Z618,(R (R Z1628 u31 31) u64 64),(R u108 Z2479 108),Z3873⟩,⟨Z936,(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64),Z4044⟩,⟨Z1156,Z2093,(R u127 Z3260 127),Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1210,(R u98 Z2160 98),Z3445⟩,⟨(R Z350 u79 79),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2363,Z3697⟩,⟨(R Z666 u79 79),(R Z1770 u33 33),Z2647,Z3912⟩,⟨(R u18 Z981 18),Z2013,Z2948,(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1229,(R u108 Z2258 108),Z3505⟩,⟨(R u65 Z437 65),Z1452,(R u63 Z2385 63),Z3765⟩,⟨(R Z723 u94 94),(R u98 Z1826 98),Z2693,Z3936⟩,⟨Z1057,Z2042,Z2998,Z4120⟩⟩,⟨⟨(R u65 Z238 65),(R Z1260 u17 17),(R Z2299 u61 61),Z3582⟩,⟨(R u15 (R u11 Z524 11) 15),Z1504,(R Z2430 u79 79),Z3835⟩,⟨(R Z827 u79 79),(R (R Z1903 u97 97) u117 117),(R (R Z2804 u114 114) u117 117),Z3960⟩,⟨(R u82 Z1114 82),Z2061,Z3177,Z4154⟩⟩,⟨⟨(R u15 Z315 15),(R u18 Z1299 18),Z2331,Z3633⟩,⟨(R u15 Z622 15),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3881⟩,⟨Z948,(R u98 Z1950 98),Z2888,Z4049⟩,⟨(R Z1177 u95 95),Z2103,Z3319,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1214,(R (R Z2191 u44 44) u59 59),Z3463⟩,⟨Z387,Z1401,Z2368,Z3733⟩,⟨Z671,Z1780,Z2656,Z3916⟩,⟨(R u82 Z999 82),Z2020,(R (R Z2964 u123 123) u125 125),Z4103⟩⟩,⟨⟨(R u1 Z206 1),Z1233,(R u108 Z2265 108),Z3536⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3793⟩,⟨Z815,(R u108 (R u98 Z1836 98) 108),(R Z2699 u114 114),Z3944⟩,⟨(R (R Z1074 u81 81) u117 117),Z2046,(R Z3013 u114 114),Z4127⟩⟩,⟨⟨Z281,Z1268,Z2306,Z3596⟩,⟨(R u15 (R u11 Z530 11) 15),Z1513,(R (R Z2459 u16 16) u64 64),Z3849⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u127 Z2849 127),(R (R Z4029 u53 53) u117 117)⟩,⟨Z1129,Z2065,(R (R Z3200 u61 61) u64 64),(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨Z319,(R u82 Z1323 82),Z2341,Z3644⟩,⟨(R u15 Z632 15),(R u34 Z1720 34),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨Z952,(R Z1979 u55 55),Z2898,Z4055⟩,⟨Z1182,(R Z2114 u97 97),Z3324,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1218,(R (R Z2222 u75 75) u123 123),Z3488⟩,⟨Z402,Z1407,Z2374,Z3749⟩,⟨Z699,Z1792,Z2678,Z3924⟩,⟨(R Z1021 u92 92),Z2028,Z2969,(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1239,(R u108 Z2269 108),Z3546⟩,⟨Z498,Z1490,(R u63 (R u15 Z2401 15) 63),Z3810⟩,⟨Z819,Z1852,(R (R Z2776 u50 50) u53 53),Z3950⟩,⟨(R u18 Z1081 18),Z2053,Z3071,Z4132⟩⟩,⟨⟨Z293,Z1277,(R Z2323 u125 125),Z3614⟩,⟨Z565,Z1522,(R u108 Z2466 108),Z3861⟩,⟨Z922,(R u98 Z1936 98),Z2859,Z4038⟩,⟨(R (R Z1151 u31 31) u55 55),Z2080,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4163⟩⟩,⟨⟨Z330,(R u11 Z1349 11),Z2345,Z3680⟩,⟨Z650,(R u98 Z1739 98),Z2632,Z3900⟩,⟨Z963,Z2002,(R Z2909 u128 128),Z4061⟩,⟨Z1191,(R u34 Z2125 34),Z3333,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
