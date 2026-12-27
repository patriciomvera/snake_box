import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 155655) (lf 133603213631667) (lf 70375992786992) (lf 155655)) (node (lf 88520417992841) (lf 12685107373) (lf 3162371) (lf 88520417992841)) (node (lf 1318945) (lf 8707854109071898132620) (lf 1687630) (lf 1318945)) (node (lf 1053944579064430763) (lf 14832738461) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 13356032135) (lf 65424767508531) (lf 1675405039931916340) (lf 13356032135)) (node (lf 86321931657363) (lf 12953551008) (lf 83572547584016) (lf 86321931657363)) (node (lf 160532187676712) (lf 114912858284177) (lf 160532187676712) (lf 160532187676712)) (node (lf 15906218125) (lf 531481387455791142) (lf 15906218125) (lf 15906218125))) (node (node (lf 13624369291) (lf 66524279136281) (lf 66528440295481) (lf 13624369291)) (node (lf 84122774184073) (lf 1646665) (lf 1245208) (lf 84122774184073)) (node (lf 100617059360903) (lf 14564368533) (lf 100617059360903) (lf 100617059360903)) (node (lf 1450033) (lf 128108608430249) (lf 1450033) (lf 1450033))) (node (node (lf 5301739535) (lf 103366643826858) (lf 16443613405) (lf 5301739535)) (node (lf 102814874558603) (lf 129206509461643) (lf 1490998) (lf 102814874558603)) (node (lf 15637815465) (lf 118761350283414) (lf 15637815465) (lf 15637815465)) (node (lf 797232803100295312) (lf 1071985919098699946) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 1204363) (lf 1089973376620331187) (lf 1990771) (lf 1204363)) (node (lf 7674638256168252850316) (lf 12953559213) (lf 3227941) (lf 7674638256168252850316)) (node (lf 2214797329) (lf 43985767284750) (lf 136353267253326) (lf 2214797329)) (node (lf 3288703019) (lf 63229100089443) (lf 3288703019) (lf 3288703019))) (node (node (lf 92919001391241) (lf 531455546046693414) (lf 16443662549) (lf 92919001391241)) (node (lf 954848893111279762) (lf 1745097) (lf 102264245534736) (lf 954848893111279762)) (node (lf 12081004712) (lf 114912656949392) (lf 12081004712) (lf 12081004712)) (node (lf 26391433527310) (lf 131407143526567) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 15944059559947) (lf 66524816023593) (lf 136905641238745) (lf 15944059559947)) (node (lf 720660063086346376) (lf 15638012103) (lf 105563585773596) (lf 720660063086346376)) (node (lf 819750800968704134) (lf 14967054547) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35737416622097) (lf 136355079848104) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 113809185431691) (lf 1548349) (lf 16376496348) (lf 113809185431691)) (node (lf 102264984453258) (lf 128656686538890) (lf 105565599039546) (lf 102264984453258)) (node (lf 32438747504683) (lf 16711885013) (lf 32438747504683) (lf 32438747504683)) (node (lf 1466419) (lf 15906726061) (lf 1466419) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 4094107701) (lf 134706483716275) (lf 10134560903)) (node (lf 12013707411) (lf 7084401006900703232156) (lf 3162419) (lf 12013707411)) (node (lf 88521223381137) (lf 8781587041621250719886) (lf 2031736) (lf 88521223381137)) (node (lf 7315365933) (lf 16242229475) (lf 7315365933) (lf 7315365933))) (node (node (lf 2730307288387953983499) (lf 100617327796375) (lf 1117027414004367540) (lf 2730307288387953983499)) (node (lf 3691192343) (lf 56630151012359) (lf 126453501706256) (lf 3691192343)) (node (lf 56628540203047) (lf 16309182611) (lf 56628540203047) (lf 56628540203047)) (node (lf 131403519221931) (lf 1044962122311188646) (lf 131403519221931) (lf 131403519221931))) (node (node (lf 112710479093899) (lf 549472143847866410) (lf 136905574121688) (lf 112710479093899)) (node (lf 972865490711134344) (lf 15638143177) (lf 128653330300956) (lf 972865490711134344)) (node (lf 1384489) (lf 14967054487) (lf 1384489) (lf 1384489)) (node (lf 106114751783085) (lf 131407546245347) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113811198697607) (lf 33539064504349) (lf 1056891) (lf 113811198697607)) (node (lf 121506840682637) (lf 15906480331) (lf 128655343566906) (lf 121506840682637)) (node (lf 129204361732267) (lf 16711884953) (lf 129204361732267) (lf 129204361732267)) (node (lf 63225878470707) (lf 16040943823) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208351879) (lf 12685058197) (lf 134156727894194) (lf 11208351879)) (node (lf 12013756563) (lf 576496490458316832) (lf 3342709) (lf 12013756563)) (node (lf 88521156264080) (lf 1712209) (lf 133056611369066) (lf 88521156264080)) (node (lf 15906218155) (lf 65427989127207) (lf 15906218155) (lf 15906218155))) (node (node (lf 10403045515) (lf 12282282134) (lf 7986896999) (lf 10403045515)) (node (lf 12282175639) (lf 15503843527) (lf 85772107743256) (lf 12282175639)) (node (lf 127005338443943) (lf 14832804051) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071953480082866342) (lf 8121032807) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 918820095555379338) (lf 103916399648939) (lf 8255332411) (lf 918820095555379338)) (node (lf 237595) (lf 1663051) (lf 136351119769646) (lf 237595)) (node (lf 11879653543) (lf 14161600663) (lf 11879653543) (lf 11879653543)) (node (lf 106114751783057) (lf 1071986469458690250) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 927837190414786694) (lf 12953559227) (lf 1949918) (lf 927837190414786694)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 1572928) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 67076383916058) (lf 129205167055019) (lf 129205167055019)) (node (lf 133602945179827) (lf 16040714415) (lf 133602945179827) (lf 133602945179827))))) (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 59380607877168) (lf 141838208024582)) (node (lf 97317584773257) (lf 12685107357) (lf 3350935) (lf 97317584773257)) (node (lf 2214830105) (lf 1695823) (lf 126457662455886) (lf 2214830105)) (node (lf 1053937981860438154) (lf 121510263619740) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 7305658333200028598407) (lf 65424767508519) (lf 16712114419) (lf 7305658333200028598407)) (node (lf 117108257235091) (lf 106115489988768) (lf 85771570872336) (lf 117108257235091)) (node (lf 1417385) (lf 114912791199944) (lf 1417385) (lf 1417385)) (node (lf 8707709976289488486540) (lf 131407277777123) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 35737953542169) (lf 4722911483303528562776) (lf 13624500363)) (node (lf 119307817394327) (lf 7047094345) (lf 128653061865496) (lf 119307817394327)) (node (lf 127005875364007) (lf 16443482325) (lf 127005875364007) (lf 127005875364007)) (node (lf 3288719405) (lf 136904835670185) (lf 3288719405) (lf 3288719405))) (node (node (lf 43433863553039) (lf 103366643826842) (lf 16443613373) (lf 43433863553039)) (node (lf 85772310036618) (lf 128656686547147) (lf 126456051843126) (lf 85772310036618)) (node (lf 15637749897) (lf 122060287819926) (lf 15637749897) (lf 15637749897)) (node (lf 864788446912544912) (lf 1941613) (lf 864788446912544912) (lf 864788446912544912)))) (node (node (node (lf 9799024774) (lf 1089971177462849682) (lf 4501537042520553046066) (lf 9799024774)) (node (lf 7674638256168252833928) (lf 12953559197) (lf 3326245) (lf 7674638256168252833928)) (node (lf 4362346521) (lf 43435675926542) (lf 1884262) (lf 4362346521)) (node (lf 7315234859) (lf 194620672491619) (lf 7315234859) (lf 7315234859))) (node (node (lf 110511187435657) (lf 531455546046693398) (lf 16443662517) (lf 110511187435657)) (node (lf 954862087250813074) (lf 1745101) (lf 105562780467216) (lf 954862087250813074)) (node (lf 1368103) (lf 1728595) (lf 1368103) (lf 1368103)) (node (lf 26391433494542) (lf 131407143297191) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 24740957921293) (lf 66524816023577) (lf 136905574121688) (lf 24740957921293)) (node (lf 7969714099905612644488) (lf 13490512009) (lf 113260167282716) (lf 7969714099905612644488)) (node (lf 1035923583082487942) (lf 14564352199) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362477615) (lf 1925227) (lf 4362477615) (lf 4362477615))) (node (node (lf 96216999387271) (lf 35738222026805) (lf 16376496316) (lf 96216999387271)) (node (lf 1286173) (lf 7315529805) (lf 113262180548666) (lf 1286173)) (node (lf 32438747488267) (lf 14564368537) (lf 32438747488267) (lf 32438747488267)) (node (lf 32439284441139) (lf 15906480301) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 11208302727) (lf 12685058227) (lf 134706483585203) (lf 11208302727)) (node (lf 10403111059) (lf 1581121) (lf 3342691) (lf 10403111059)) (node (lf 106113677893785) (lf 8781650092566125297806) (lf 128658296356966) (lf 106113677893785)) (node (lf 11879686315) (lf 16242262243) (lf 11879686315) (lf 11879686315))) (node (node (lf 10403029131) (lf 12282380454) (lf 8121147507) (lf 10403029131)) (node (lf 100615582834835) (lf 13893181639) (lf 128652524994576) (lf 100615582834835)) (node (lf 10847144912192706764806) (lf 133055135768722) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131403519221927) (lf 1071984270166769830) (lf 131403519221927) (lf 131403519221927))) (node (node (lf 95118293082253) (lf 549472143847866394) (lf 16712007896) (lf 95118293082253)) (node (lf 972865490711117960) (lf 14564270217) (lf 136349911810076) (lf 972865490711117960)) (node (lf 3288670247) (lf 14564253847) (lf 3288670247) (lf 3288670247)) (node (lf 97318524526737) (lf 131407546245291) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 783705509597364358) (lf 106115557187765) (lf 1056887) (lf 783705509597364358)) (node (lf 121508719763613) (lf 13758980237) (lf 133053390143546) (lf 121508719763613)) (node (lf 102815948431499) (lf 1117012018828214424) (lf 102815948431499) (lf 102815948431499)) (node (lf 63225878437907) (lf 16040943791) (lf 63225878437907) (lf 63225878437907)))) (node (node (node (lf 13355835527) (lf 16443220149) (lf 134156727763122) (lf 13355835527)) (node (lf 14161240211) (lf 576496490458251296) (lf 3252619) (lf 14161240211)) (node (lf 105563922071704) (lf 5436465229) (lf 136355146301546) (lf 105563922071704)) (node (lf 12685025453) (lf 531481937547378758) (lf 12685025453) (lf 12685025453))) (node (node (lf 11476787339) (lf 100617260679318) (lf 7986896951) (lf 11476787339)) (node (lf 12282159251) (lf 13893165191) (lf 100065759117336) (lf 12282159251)) (node (lf 100616656707719) (lf 16443416787) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071953480082866318) (lf 13282196222757367775272) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 918828891648401546) (lf 103916399583387) (lf 1007723) (lf 918828891648401546)) (node (lf 3959660571) (lf 7181295691) (lf 102266795671606) (lf 3959660571)) (node (lf 11342766217) (lf 14966907031) (lf 11342766217) (lf 11342766217)) (node (lf 106114751766673) (lf 1071986469458690218) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1187857) (lf 103916399665309) (lf 1056889) (lf 1187857)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 126456722931776) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 67075712827418) (lf 129204361715851) (lf 129204361715851)) (node (lf 102816485367955) (lf 1076488969238724782) (lf 102816485367955) (lf 102816485367955))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 70375992590384) (lf 1138823)) (node (lf 7674566190327676371080) (lf 106115557138589) (lf 3178789) (lf 7674566190327676371080)) (node (lf 2214830097) (lf 43985767317574) (lf 128656685744206) (lf 2214830097)) (node (lf 1053944578930204810) (lf 1827023) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 84122371432583) (lf 65424633258023) (lf 136905641320661) (lf 84122371432583)) (node (lf 99516339658901) (lf 12953452704) (lf 95667175669776) (lf 99516339658901)) (node (lf 1482921) (lf 114912791199888) (lf 1482921) (lf 1482921)) (node (lf 1433647) (lf 128108608413863) (lf 1433647) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 66524816023605) (lf 4722911483303528562744) (lf 7453250302387237781643)) (node (lf 119307817394325) (lf 14027399367) (lf 136349643374616) (lf 119307817394325)) (node (lf 127005338427527) (lf 16443416725) (lf 127005338427527) (lf 127005338427527)) (node (lf 26941189333009) (lf 136355080093896) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 5301985295) (lf 103366643761306) (lf 16443482301) (lf 5301985295)) (node (lf 102265051635858) (lf 113263389532298) (lf 128655075131446) (lf 102265051635858)) (node (lf 1044931881915957384) (lf 122059885166742) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 864788446912512144) (lf 1639370194860736556) (lf 864788446912512144) (lf 864788446912512144)))) (node (node (node (lf 2617368583) (lf 1089973376486105234) (lf 4501537041969656250418) (lf 2617368583)) (node (lf 10134659219) (lf 12685058205) (lf 3162407) (lf 10134659219)) (node (lf 4362346513) (lf 8781650092566125297862) (lf 1917034) (lf 4362346513)) (node (lf 4094042157) (lf 133606435250403) (lf 4094042157) (lf 4094042157))) (node (node (lf 900812294652502150) (lf 531455546046595094) (lf 16712114389) (lf 900812294652502150)) (node (lf 954862087519248530) (lf 14228750536) (lf 113259361976336) (lf 954862087519248530)) (node (lf 30239724216359) (lf 16309199059) (lf 30239724216359) (lf 30239724216359)) (node (lf 25841342136334) (lf 1071984270166999238) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 86321394720907) (lf 1531963) (lf 16712106216) (lf 86321394720907)) (node (lf 972865490711134356) (lf 14564335817) (lf 1277980) (lf 972865490711134356)) (node (lf 1035927981128999046) (lf 14564352151) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 3288719377) (lf 549498535348355114) (lf 3288719377) (lf 3288719377))) (node (node (lf 113809185431687) (lf 35738222026797) (lf 16376365244) (lf 113809185431687)) (node (lf 103914654638235) (lf 14027432139) (lf 1523770) (lf 103914654638235)) (node (lf 58827831894059) (lf 16711885001) (lf 58827831894059) (lf 58827831894059)) (node (lf 63225878454323) (lf 130307833036972) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 13355786375) (lf 12148170901) (lf 133605898215603) (lf 13355786375)) (node (lf 12013723795) (lf 35738222010417) (lf 3342697) (lf 12013723795)) (node (lf 106113677893777) (lf 8781650092566125265038) (lf 133056342933606) (lf 106113677893777)) (node (lf 12684992683) (lf 1892455) (lf 12684992683) (lf 12684992683))) (node (node (lf 11476770955) (lf 12282380438) (lf 8121147495) (lf 11476770955)) (node (lf 10268893331) (lf 15503794375) (lf 133050571571216) (lf 10268893331)) (node (lf 100617059377319) (lf 7852433491) (lf 100617059377319) (lf 100617059377319)) (node (lf 131403384971431) (lf 1071983720075411622) (lf 131403384971431) (lf 131403384971431))) (node (node (lf 112710479126669) (lf 549472143847800858) (lf 8255332459) (lf 112710479126669)) (node (lf 1269787) (lf 15638012041) (lf 105564793733166) (lf 1269787)) (node (lf 3825541159) (lf 14967005383) (lf 3825541159) (lf 3825541159)) (node (lf 106114751783081) (lf 130307900334251) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 927820697673220230) (lf 106115557187757) (lf 8590934134) (lf 927820697673220230)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 136351925076026) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 67076383981642) (lf 129205167038635) (lf 129205167038635)) (node (lf 11289920813158069854226) (lf 16040911055) (lf 11289920813158069854226) (lf 11289920813158069854226)))) (node (node (node (lf 11208417415) (lf 1098981675319574676) (lf 133605831098546) (lf 11208417415)) (node (lf 14161436819) (lf 576496490189815840) (lf 3187075) (lf 14161436819)) (node (lf 105563922071696) (lf 5436465169) (lf 136355683172466) (lf 105563922071696)) (node (lf 15906250925) (lf 531481937547378726) (lf 15906250925) (lf 15906250925))) (node (node (lf 13624270987) (lf 35737953558553) (lf 7986798647) (lf 13624270987)) (node (lf 12282159239) (lf 15503777927) (lf 102264782405656) (lf 12282159239)) (node (lf 127005875314855) (lf 14832836821) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071953480082833550) (lf 136904835915977) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 1171471) (lf 102816351084699) (lf 8255266875) (lf 1171471)) (node (lf 483355) (lf 58829174300683) (lf 105565330604086) (lf 483355)) (node (lf 15637749927) (lf 122060287918278) (lf 15637749927) (lf 15637749927)) (node (lf 106114751733905) (lf 1071986469458493610) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 2951695242168969052172) (lf 12685107381) (lf 8658034753) (lf 2951695242168969052172)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 128655746220096) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 1810525) (lf 129205167022219) (lf 129205167022219)) (node (lf 133603213615283) (lf 8657903665) (lf 133603213615283) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 837769598330101906) (lf 70375724154928) (lf 1204359)) (node (lf 7674638247921714299016) (lf 12953559221) (lf 3195173) (lf 7674638247921714299016)) (node (lf 4362346525) (lf 43985767317518) (lf 133054732320846) (lf 4362346525)) (node (lf 1417261) (lf 1859683) (lf 1417261) (lf 1417261))) (node (node (lf 110512261111943) (lf 252231819058266134) (lf 136905641320629) (lf 110512261111943)) (node (lf 117108525703317) (lf 1679561) (lf 100065222246416) (lf 117108525703317)) (node (lf 1482925) (lf 114912791167120) (lf 1482925) (lf 1482925)) (node (lf 26391433527334) (lf 131407143526599) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 1155085) (lf 35737953443865) (lf 4722911483302723125304) (lf 1155085)) (node (lf 119307280490633) (lf 14564270279) (lf 102265050841116) (lf 119307280490633)) (node (lf 127005875298439) (lf 9003002018649834406036) (lf 127005875298439) (lf 127005875298439)) (node (lf 3288719401) (lf 128108541313192) (lf 3288719401) (lf 3288719401))) (node (node (lf 96216999387275) (lf 102816283967642) (lf 15906611389) (lf 96216999387275)) (node (lf 102265051635850) (lf 128656552321162) (lf 136351656640566) (lf 102265051635850)) (node (lf 1400875) (lf 1777753) (lf 1400875) (lf 1400875)) (node (lf 864788446778294416) (lf 15906726093) (lf 864788446778294416) (lf 864788446778294416)))) (node (node (node (lf 9597689991) (lf 4094074931) (lf 134706483716307) (lf 9597689991)) (node (lf 10403094675) (lf 12684992669) (lf 3211559) (lf 10403094675)) (node (lf 35736342700049) (lf 8191291231262545068174) (lf 1982578) (lf 35736342700049)) (node (lf 4094009357) (lf 15705358563) (lf 4094009357) (lf 4094009357))) (node (node (lf 1138699) (lf 531454995955236886) (lf 16712114357) (lf 1138699)) (node (lf 1237015) (lf 1630279) (lf 1179664) (lf 1237015)) (node (lf 30239724199943) (lf 14295916691) (lf 30239724199943) (lf 30239724199943)) (node (lf 97318524510375) (lf 1071984270166999206) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 112709673787531) (lf 270248416591036442) (lf 16712106200) (lf 112709673787531)) (node (lf 972861642219094152) (lf 15638077641) (lf 126454307012636) (lf 972861642219094152)) (node (lf 1035927981531652230) (lf 14967054535) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362477585) (lf 549497984988561450) (lf 4362477585) (lf 4362477585))) (node (node (lf 113811198697611) (lf 35738222026781) (lf 15839494332) (lf 113811198697611)) (node (lf 121506840682651) (lf 14832738507) (lf 126456320278586) (lf 121506840682651)) (node (lf 102816082665643) (lf 14564270233) (lf 102816082665643) (lf 102816082665643)) (node (lf 32439284424723) (lf 16040943847) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 10134610055) (lf 16443154611) (lf 134156727894226) (lf 10134610055)) (node (lf 14161207443) (lf 35737953509409) (lf 3244397) (lf 14161207443)) (node (lf 106113677861009) (lf 8781650092016033906830) (lf 136354877866086) (lf 106113677861009)) (node (lf 11611234445) (lf 65427989127239) (lf 11611234445) (lf 11611234445))) (node (node (lf 13624254603) (lf 100617260679318) (lf 8121147447) (lf 13624254603)) (node (lf 10268893319) (lf 13490512007) (lf 136349106503696) (lf 10268893319)) (node (lf 96218610196615) (lf 14564368595) (lf 96218610196615) (lf 96218610196615)) (node (lf 792729753094504590) (lf 1908841) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 112711552966797) (lf 549471593488007194) (lf 1007731) (lf 112711552966797)) (node (lf 3959660571) (lf 8560262142083443769480) (lf 1425454) (lf 3959660571)) (node (lf 7046897705) (lf 14967005335) (lf 7046897705) (lf 7046897705)) (node (lf 97318524493969) (lf 131407411962027) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 927837190414786698) (lf 106115557187741) (lf 1958111) (lf 927837190414786698)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 113262583201856) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 67076383981594) (lf 102816082649227) (lf 102816082649227)) (node (lf 102816619602099) (lf 16040911023) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 13355901063) (lf 1499191) (lf 2007157) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 12953551024) (lf 3219847) (lf 7748434236364146507923)) (node (lf 105563922038928) (lf 114912858316945) (lf 105563922038928) (lf 105563922038928)) (node (lf 15906349229) (lf 531481937547149350) (lf 15906349229) (lf 15906349229))) (node (node (lf 11476885643) (lf 66524816023607) (lf 2039929) (lf 11476885643)) (node (lf 819738705199775878) (lf 1035941177416278150) (lf 105563317338136) (lf 819738705199775878)) (node (lf 127004935774343) (lf 16443449557) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071952929991475342) (lf 136904835915945) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 3154255887) (lf 846779546229620890) (lf 1007675) (lf 3154255887)) (node (lf 102814874558611) (lf 113813212455051) (lf 113261912113206) (lf 102814874558611)) (node (lf 11879653513) (lf 122060287918230) (lf 11879653513) (lf 11879653513)) (node (lf 864788446912544936) (lf 1062978719843958954) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 88520417992845) (lf 103916399599773) (lf 1056833) (lf 88520417992845)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 136352327729216) (lf 8117414157133615890572)) (node (lf 837765199746654346) (lf 14832803997) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102816619585683) (lf 70375992787024) (lf 102816619585683) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147e25781cd09ad 0x13560e681cf09a9 0x135425281cb0955 0x135616682ac894b) (w 0xa72290c05f0351 0xee428845238392 0xec03945258a16 0x14a61c683ac8a4f)) (q (w 0x11d2295c36f0559 0x10d423a452d88be 0x8a611f82288a5f 0xc52298c15d0791) (w 0xbb426a4533802e 0xab229bc3150a6b 0x125a29cc31f0642 0x14ee1f284890936))) (q (q (w 0x98229ec179037d 0x72c14e453f8402 0x14de29b83168a83 0x150e21a843709c5) (w 0x150c273843d0a2d 0x15160b681a88a87 0x2a2a3c10d095d 0x12742484549840a)) (q (w 0x7d609081f5090a 0x124601082b50295 0x152e0dd803d07b9 0x153623c83ab06c5) (w 0x106a2a7c37108a5 0xa0c27645518846 0x155615c830c8aa7 0x6e2295c36b0a55)))) (q (q (q (w 0xfe423c45578286 0x39c00480e48ab3 0x142421b84de81cb 0xa240e882a281cf) (w 0x156e0a1823a89bf 0x14422aec371089d 0x157e27084f9047e 0x122a2b0c1d10251)) (q (w 0x6fa241c1210906 0x108c227448b8072 0x15860ea85608ac7 0x9d414f819304c1) (w 0x98c01f82608acb 0x15a60bc81b88acf 0x13fa2b5c17907b9 0x14422b6c4dd086e))) (q (q (w 0x4822b7c4e1086e 0x108c20c453b8a76 0x15ce1c683da8ae3 0x14422bac4230895) (w 0x11f4288457788f6 0x84c119457989f2 0x116c22f84f08af7 0x50c1fb83b28afb)) (q (w 0x16060a181be8aff 0x133e277826f099d 0x11dc0bb848b04c9 0x160e1c4850c8917) (w 0x13322c2c2150159 0xa3c07e458781b2 0xcbc1af45898702 0x7dc130458b86d6))))) (q (q (q (q (w 0x7fc11a458d84e6 0xaac194458f8166 0x7c412943298552 0x99c0ca81828b23) (w 0x1274240459384c6 0xe0908003090a 0xc52117c1e9045d 0x8f41164481803e)) (q (w 0x8f411f84c4845b 0x13d40b684d8898b 0xfc02083e089b3 0xec01e83e08b2b) (w 0x166611f829c8b2f 0x6a22cdc05d0351 0x4c40d5459d839a 0x1686058822a8b3f))) (q (q (w 0x168e0ca819b0375 0x11b22d2c1590375 0xd0c23745a7850e 0x16ae13c846c8b53) (w 0x13fa2d6c16d034d 0xfd40a745af8482 0xae418b45b187f2 0xfd42aa45b387ea)) (q (w 0x7401083648aab 0x16d619e82ac8043 0xd922dbc2c706bd 0x48c0f145b98576) (w 0xedc22941e383ca 0x16ee1dc840083cb 0x16f61fb83f3071d 0x7ae0f581ef0005)))) (q (q (q (w 0x8ea2dfc3870831 0x80413345c18402 0x171613a82648b87 0x171e152819b0541) (w 0xc5a2e4c42308d1 0x80411a45cb8082 0xf0c1b6844a8b9b 0x16de2db83648b9f)) (q (w 0x174617a82fd010d 0x10722b9c3ef0ae5 0x10cc23a45d38402 0xb3c16283b28bab) (w 0x17661c684168baf 0x176e10b84130861 0xb22eec47f08e9 0xa8200ac0150596))) (q (q (w 0x3741bc42cb8226 0xb6c06c83788bbf 0xb6c1e745e188b6 0x85c10d82608bc7) (w 0x224007802c8bcb 0xae41b2400f8116 0x16940df45e7870a 0x80420c45a587f2)) (q (w 0x10941b4844e8bd3 0x17b60be85c28bd7 0xe6a2f7c1dd0549 0x9dc165439b876e) (w 0xb2e1f8847884ef 0x8aa2f8c17d0a91 0x7c1af422b8482 0x1094227401f86ba)))))) (q (q (q (q (q (w 0x7c15f835c8483 0x8d400e814a884b 0xf9c15645f38466 0x17de06e83768beb) (w 0x11e22fcc0970469 0xefc22945fb87de 0x109c0fc84188bfb 0xeb429883b48bff)) (q (w 0x180606e82568a63 0xf1a301c1e90469 0x11ec221460582ba 0x18261dc84350c0f) (w 0x804305c0b90469 0x183e03083068c1b 0x112a308c0610611 0x117c2ef439b8736))) (q (q (w 0x184e19e844e8bbf 0xb921a3c0a7068d 0x18561ed83d90086 0xa7230bc2b906b9) (w 0x741194619847a 0x2442c2461b846a 0x15561c285548b0b 0x16222c5c0b50b15)) (q (w 0xe142dc405780ae 0x121624281208b13 0x482243c4870241 0x127424641218912) (w 0x121e24f84868913 0x176a090c49b0241 0xbdc1f6448d8676 0x8a621b82288937)))) (q (q (q (w 0x60a24ec45b08e9 0xfc071449f807e 0x94a2edc2630b73 0xcec20e461d81ba) (w 0xf4173461f8832 0x11e2310c315061a 0x67c1f6462387ea 0xc74307462588da)) (q (w 0x189e21b84748c1f 0x18a60f4832b0835 0x11ba2dfc1e90b7d 0x564119462b84f2) (w 0x18be19883648c5b 0x184a318c2bd06c9 0x10ec23a46338686 0x18de22b84748c6b))) (q (q (w 0x2a31cc4570ba9 0xb6c182463b8032 0xa840cd81e0860b 0x10b4227463d854a) (w 0x189631284688c7f 0xd922fcc09d0bf1 0xe0415646418036 0x66c237464386fe)) (q (w 0x10a419683468c8b 0x191e09e8238868f 0xd8c1ae80970665 0x14a61f785288c93) (w 0x105a325c38d07b1 0xd8a326c429065a 0xbcc042464f8172 0x18c605e863085e7))))) (q (q (q (q (w 0xeba24ac4830929 0x992328c3b50592 0xbbc30a465384f2 0x11aa325c38d0c96) (w 0xadc15646558822 0x10ac0fe84188caf 0x196e07082648cb3 0xad4324465d82fa)) (q (w 0x804119465f8552 0x198e13c82a08cc3 0x344069808d0159 0x199e16d83068ccb) (w 0x14d2334c1c1053d 0xda41564535866e 0xbd426a466b86da 0xe9411c44d5867a))) (q (q (w 0x2e4229866d86c6 0x19c6217844c8cdf 0x19ce1f4828108dd 0x19d6217827d08d9) (w 0x19de13280990415 0xfbc1c8467984c2 0xcec1d283608cf7 0x2e4229844f0472)) (q (w 0x19fe01480d08cfb 0xeb2340c3eb08dd 0xfec23c4683869e 0x1a1e0cf846c8d0b) (w 0x98a344c3e308d5 0x9d414f468b8402 0x1a3e10085f28d1b 0xeb2348c161078d)))) (q (q (q (w 0xd8a349c3f50572 0x11aa299c2bb0a66 0xacc324469587d2 0x28c04f46978552) (w 0x1a6615483828147 0x100234dc27904c1 0x113414f83b70382 0x1a7e08a82a08d3b)) (q (w 0xd7a2dac2ef0b69 0x81a350c3310176 0x40415046a38426 0x1a9e19b83328d4b) (w 0xe141b180970c2d 0xe1431146a98572 0x26c04985e68d57 0xeb416885308d5b))) (q (q (w 0x1ac61df844c8d5f 0xfb2359c38508f1 0x152413146b58556 0x1ae60f482328d6f) (w 0x11aa35dc42f089d 0xe3429846bd833a 0x1b062af84448d7f 0x1b0e00e80970015)) (q (w 0x992362c2bb06c5 0x92c27346c782ee 0x1b2e1c683e08d93 0xa6a366c1cf0535) (w 0xcdc20b46cf8396 0x1ac0de46d1867e 0x1b5608e80c88da7 0x6fa36bc06f062d))))))) (q (q (q (q (q (q (w 0x11b236cc5a5029a 0xa3423646db8426 0x1b7e09c83ae8dbb 0xb92370c2ed05cd) (w 0x1b8e1f083db05e2 0x98a372c2850541 0x57c00a46e7840a 0x3fa00ac0850112)) (q (w 0x3a374c0fb011e 0x3e045816305aa 0x1bae0cd819d08dd 0x982376c1390371) (w 0xde2377c2650132 0xdc4260437985b6 0xc3a378c23d0abe 0x6aa036c2bb00da))) (q (q (w 0x85c10546f38256 0x1bde12585408deb 0xd8a37cc1cf080d 0xd8a37dc35d0d86) (w 0x25400546fd8d4e 0x105c10b82068dff 0x1b8418a4701883a 0xc5429a83628dc3)) (q (w 0xd7c16382be8a6b 0x50c11c470386ca 0xed40ae81488e0b 0x16b42864707875a) (w 0x1c260b6850c8b5b 0xd8a378c6f109c1 0xaee15d8589066e 0xed2384c70909d9)))) (q (q (q (w 0xae41da470b857a 0xe8615783a08e1b 0xe0a387c2b90e0d 0x1c46236846b05f6) (w 0x11aa389c1cd0951 0x14d42f34715842e 0xeca29ac2b90b66 0xb241b147178572)) (q (w 0x1234235471985a2 0x1236132826307a6 0xe3a38dc1cb0351 0x4ac35c471d8c46) (w 0x1c7e098850a8d73 0x52a390c1c90535 0x12c0014723874a 0x96410340498092))) (q (q (w 0x11ac177821307be 0x27433583e708d2 0x113c2118419082e 0xbc41f0404b8846) (w 0xc7437c42f187b6 0x19402f84ac8df3 0x1c9e18e84068e4b 0x132a38fc71f09c1)) (q (w 0x18ea394c4eb01ae 0x1bbc0dd81b90072 0xce4199463b84ca 0x11ac1a184308e57) (w 0xe341da472d88de 0x1cc61c683ae8e5f 0xfb22d4c5a90861 0x1cce236846b05f6))))) (q (q (q (q (w 0x11a239ac19907d9 0xfa41ed46878d0e 0x1ce61f981710e6f 0x11e239dc5bd0831) (w 0xcc4381473d87ee 0x1d062f185008e7f 0x1b8a0a0c1410475 0xfbc1d9474387e6)) (q (w 0x1d1e0b982648e8b 0xa823a4c42308d5 0x5e43a1474b84e6 0x14f61f9853c8e87) (w 0x7e1af801f017d 0xc8a369c1370da5 0x6f2191c2f7059e 0x11dc3a6c017003a))) (q (q (w 0x1d3e11c82330dfe 0x113422782d10c09 0xc9415383268ea3 0x179401f8262864b) (w 0x6e2193c2170436 0x179623b8199033a 0x1d4e0de803b0309 0xa7a3aac02b0195)) (q (w 0x1c940d4475784f2 0x192400382be8eb3 0xb1c294475b8666 0xefc1d7475d85a2) (w 0x1d861be846e8ebf 0x3a23b1c3310839 0x11dc18847658082 0xfd41e3430f861e)))) (q (q (q (w 0x104c04e820c8623 0xfcc23c4767842e 0x1dae10b82328ed3 0xa7a2c0c3f70b01) (w 0x1dbe0e8876d8512 0x8323b8c03b0371 0x1dce11c8233012a 0x6f22a5c17b0a95)) (q (w 0xbfc02d47718ee2 0x3e407f846f0066 0xd74164845280b7 0xe3c09c81288eeb) (w 0x1de606b82528eef 0x1caa24dc19d0935 0xfcc2b5472b8136 0x16ce1c285b28ad7))) (q (q (w 0x17ba2a3c54709f1 0xe1430b477b822e 0x1b61c2806c8c2f 0x1bb215dc3850575) (w 0xfd438646ed87ee 0x50605e81408e1b 0x14ca1a3c36b068d 0xe1434b4533870a)) (q (w 0x1bc614986f08d2f 0x1dd22a5c3f30a95 0xfe436c477586da 0x14d61c285348db3) (w 0x19f2387c3f50e1d 0x1403c436986d2 0xdfc1a3407780ee 0xd1e1b6869680f3)))))) (q (q (q (q (q (w 0x192a1bfc3f50a69 0xfbc35f453587de 0x19f623f85408c97 0xa7a320c0170c81) (w 0x6640c24697850e 0x52a0c2c1b90ee2 0xd8a106c20d000e 0x5c11c46bf857e)) (q (w 0x1dfe21187508efb 0x10723c0c1430ea1 0x1e0411c47838136 0xebc32883c88f0b) (w 0xf64021817e875f 0x12541dd43c987b6 0xea61d484188777 0xf66257831d0a01))) (q (q (w 0x1c61fc80710901 0x120628a83b90a39 0x2fa24ac1d50251 0xe413247878126) (w 0x1e2e04982628f13 0x163424fc49f04c5 0x982139c273024e 0x564330478d8332)) (q (w 0x1c071468f8d1e 0x1e460fb81288f1f 0xa7a3c9c1d10d19 0x104071479583aa) (w 0xe423cbc6ef04ca 0x9fc1324799827a 0xf7a3cdc2670f22 0x1e4233dc3dd0cf6)))) (q (q (q (w 0x8d23cec1db03ba 0x1e7e1008661003a 0x7409d87910469 0xf1c168844e8277) (w 0x1cb435a84308f43 0xaf41d946b58e66 0x1df23d1c38f0b7a 0xb34229477d8032)) (q (w 0x24c13347a5859e 0x14f41f985968f4f 0x1ad40ce872c8f53 0x1eae05d82348e5b) (w 0xa7a3d6c1430465 0x5643ab47af84b2 0x1ece13e82628f63 0x1c9a3dac1350471))) (q (q (w 0x117c3088475072e 0x17c0d5431d863a 0x1ee6211844c8f6f 0xf3622e816d0799) (w 0x9523ddc2db0a01 0x11642c847bd88ba 0x1efe13c846a8b23 0x116622c845509e1)) (q (w 0xa82084c109095d 0x17c25944f1850e 0x4c428b47c182da 0x5b429047c389ce) (w 0xe7420f85be8f8b 0x1cda114c4450452 0x59c0d3444582ea 0x8f408582988b7f))))) (q (q (q (q (w 0x1f1e215850e8e6f 0x86c193878b0015 0x85c1198235003a 0x1940e581aa864f) (w 0x135c27c83850a02 0x1f2610b82330256 0xe143e5c0650a01 0x704119812b0356)) (q (w 0x1f3610b821b053e 0x15da3e7c0650355 0x1f343e447d1885e 0x109c28847c989ae) (w 0x109e21d84370a1e 0x11d23e3c4570f8d 0x1f443e484e1084e 0x57c0ef44278f8e))) (q (q (w 0x14fa0efc089010a 0x106a3e3c27502e6 0x2541af47c98402 0x16f41eb81828f9b) (w 0x1f4e0ed82a28fa3 0x3ea3eac1430bc9 0x4dc0de47d786fa 0x1f6e20487728fb3)) (q (w 0x69c0d4800d0265 0x1f7632882ac801b 0x3624284890019 0x1d7a242c17b0375) (w 0x5640a644898272 0x1f7e3a986ec8ebf 0xa723f0c3390705 0xcd421047e388fe)))) (q (q (q (w 0x108622f861c866b 0x1ee230ec42308d9 0xb6c1e647e5877e 0x1fa60f882508fcf) (w 0x5ac097812d03d5 0xcd4206416b82d2 0xcd624c838b0816 0x81a1c5c38d0095)) (q (w 0x124c19a440d813a 0xe3421487dc866b 0xe4c1d8449387de 0x9a42c844998e8a) (w 0x167602f859c8fbb 0x1fae0c9819d07b9 0x8cc3b8874d0dfd 0x1d3a3a6c1430e0a))) (q (q (w 0xb44348474f8ee2 0x190a348c5630f72 0x158c3dc861d05a2 0x19c421787a08fdb) (w 0x10bc10987328f43 0xf9c24947ef824e 0x1fc621787328927 0x1faa3f9c1350ee5)) (q (w 0x4c06747f5807a 0x1fe60e485988fef 0x1e6a32dc1770cb5 0x7243db479b81c2) (w 0x1ff60e485208ff7 0x33a2d2c06f0b49 0x1f62047c08f0052 0x49c0f047d983ae)))))))) (q (q (q (q (q (q (q (w 0x200614f87ff824a 0x171634681930b89 0x98a401c3bf0765 0x6ea079c0f301de) (w 0x12ea402c16f03a6 0x12fa25dc4c50d92 0x6f2262c4c50b5e 0x33a2d7c1d7026a)) (q (w 0x10b41058585012a 0x1aec014844f0ac6 0x1462364c6bb0252 0x1b3a403c45708b6) (w 0xa04094480984d2 0x11fc27c480b8ace 0xa0413e8128901b 0x204611181aa901f))) (q (q (w 0x1e32409c23f0a81 0xc9c235478d8502 0x116c286432784fa 0x205e2af8540902b) (w 0x19da40cc6390a1d 0x98233bc1270332 0x1274286449f893e 0x12dc11f84a69037)) (q (w 0x207e16d830a903b 0x1e5c105841107c1 0x82e23b82610dde 0xd821a2c3450b09) (w 0x79437c43e1857e 0xdc423f84af0a02 0x14420f2c4f9070a 0x12bc0f285790ff2)))) (q (q (q (w 0x135c08084f909c2 0x5d4105846a83cb 0x2d4047420b87d2 0x159c13180e30252) (w 0x23e1b886bb0d92 0x72c2a0881108e9 0x23c105850d08b6 0x20241b886bb09c2)) (q (w 0x13e4280806508fe 0x13e2047c1110202 0x7940478579102e 0x23e1c2810109ae) (w 0xda405387f70295 0x2e411c815d06e2 0xe941e341e58a9e 0x79419983610922))) (q (q (w 0x474100823902ba 0x182c1b880b90a9e 0xd820f2c08f0b1e 0x52c1b483a50666) (w 0x5741a280cf004a 0x153c100844f0472 0x44430583710172 0x796047858f03ca)) (q (w 0x15e4288860d1031 0x11d2047c08f03ca 0x1e643b941e58afa 0xda637982388417) (w 0x10ec19a43a58172 0xe2c135850f0906 0x4b40b5850b04a6 0x5a428684e10262))))) (q (q (q (q (w 0x2e411c412d887e 0x4b6095845f025a 0x14442cc83a509c1 0x6a40d5812d0af2) (w 0x12bc06e81c90f8a 0x135c080872509da 0x1382096c385011e 0x11d414c82210c16)) (q (w 0x9bc129847f03d2 0x13b4266858708be 0x23c080812d0222 0x4f4330408f89f2) (w 0x5ae3c68128825b 0x18740b586770251 0x1e3a0b5c67508de 0x1e443d94221800a))) (q (q (w 0x9fc3a343358252 0x98c32e85488907 0x1400380e88923 0x161602a80f68a83) (w 0x161e18086e90ec9 0x163e14783810d01 0x114c2b1815d0ee5 0x136626c851a8b33)) (q (w 0xa7433ac2230f9d 0xda603283688cef 0xd82340c3b70e61 0x1d9c0ae80130e46) (w 0x182c227823901a2 0xdc42b140138a9e 0x2e41b880128d93 0x1ba60fc860a8027)))) (q (q (q (w 0x2a23ec47d1025 0x1be607086ef81be 0x6b2391c04d0109 0x11d235cc2510d72) (w 0xef432146778cee 0x1334407816b0896 0x41c1b885fd0846 0x19dc288850b0a1e)) (q (w 0x11cc21b843d0876 0x13b41c285010bba 0x5ae26b81cb09c2 0x135c1c283690a01) (w 0x135c0e5816b0172 0x1b242af829c82d7 0xfa417283dc86d3 0xe1423b858f02ea))) (q (q (w 0x163e1ea82608abf 0x109c32c81fd08d6 0x11dc1a786ae8cef 0x124637c84908d93) (w 0x11dc1c6813f0e15 0x1c2e2cf850a8df3 0x19dc09484910df2 0x13342a9865d0abe)) (q (w 0x14040328369020e 0x11c427684d7070a 0x116c28684570a1e 0x72c30684e102d6) (w 0x13b40b584570a1e 0x161c07d416b89ae 0x12462a2850c86d3 0x189c28845538716)))))) (q (q (q (q (q (w 0x18d4287458789c2 0x167c28585870aa6 0x117c1c2850100ca 0x142a2a9c47f09c2) (w 0x1836288852f8a5e 0x140433bc0650a89 0xab409e86508df3 0x11dc1f483e70252)) (q (w 0x1cc429a846e8e63 0x1ba4306838d0c9a 0x1be42868819070a 0x1ba6288845f070a) (w 0x4f437cc4350a15 0xa34094823908ea 0xa6c08384cd051e 0x11fc28886e904d2))) (q (q (w 0x23c2a980b90026 0x5ac22f824d09ae 0x1b8a009c4d70396 0x6541e4408f88ee) (w 0x10620b5c47707b6 0x9821edc417081a 0x11dc222440d8caa 0x154e1e182ac888b)) (q (w 0x11d2009c01309f1 0x8bc13046558ada 0x1b8e2f882f0845f 0x4a2300c16d0c01) (w 0x10e427146e98326 0x117428c47318876 0x183a28cc45909e6 0x115431a476585b6)))) (q (q (q (w 0x1e3e28684e10a1e 0x143c0f884710c01 0x135c28684e109da 0x1d94280478f8f1e) (w 0x198c08b84af0f33 0x1e3e009878f0a1a 0xa243d9c2870251 0xa1c39947f7877e)) (q (w 0x116c28d47f9824e 0xd5c1a480cc9023 0xc2409c2190836 0x4bc02481eb05ba) (w 0x63413881ef038a 0x1ef412b81a9035a 0x1334257872501ae 0x11742808113022e))) (q (q (w 0x15dc313403182da 0x5843dc80498a22 0x13b401882a508ba 0x1d2402441138a1a) (w 0x44c0948289033a 0xc422e82a509e2 0x135c009850d09da 0x4a018c4e10f1e)) (q (w 0x1432018c0310cc6 0x45c024c4af0f32 0x4a2018c0130062 0x44e150828909e2) (w 0x1ae2097c7250749 0x10e428941c582da 0x7be0e684ac83d7 0x71413486690a89))))) (q (q (q (q (w 0x716257806308ba 0x45c089c5ef0225 0x4c27681c505bb 0x135c01885010a1a) (w 0x7163ab80128063 0x17bc0ed874b0251 0x1d9425743a5822e 0xc40e283a5095b)) (q (w 0xc600985010a1a 0x184415787450e15 0x5641ec84af00c6 0x138409485ef02c2) (w 0x66c01882870a02 0x135c15281c10542 0xedc20140638026 0xf7428583e30e8a))) (q (q (w 0x59c0958131055e 0x6a40d5861105b2 0x12bc28f83d90c1e 0x45c392850109c2) (w 0x135c018847700c6 0x10dc27a40318026 0x414266406389b6 0x12a406b84a2820b)) (q (w 0xa2409441c5839a 0xc43058213074b 0x4bc26b44038026 0xa7c0e082a1022e) (w 0x4be00980310806 0x12bc285851f0639 0x153c2bb850109da 0x2e411c864702ba)))) (q (q (q (w 0x4c018812f0ef6 0x2e43d882388807 0x4c018812f0806 0x10ac3994013870a) (w 0x159c0714031824e 0x117c279412f84c6 0x117c25e440388ae 0x12f622f84da8947)) (q (w 0x13ce23b86830bf9 0x1dca307c28b0d3d 0x184609e83bf0f72 0x19a6275872904a5) (w 0x11ba1bcc45b06f1 0x15ec3b9468381de 0x158c16883108d3f 0x1e742f946b98f72))) (q (q (w 0x82e092820a8e17 0xa7a1d5c3ab06c9 0xbbc0224729833a 0x1d963b3844c8e97) (w 0x1e3e277843509e9 0x1e6605d80bd0015 0x145621984350a29 0x12da28ec4390a39)) (q (w 0x197c29847b18866 0x145a32fc2b90d5e 0x9ca28ac5150a3a 0x10e4283427383ee) (w 0xae41b145178a06 0x205e07782208a3b 0xdca40cc34d082d 0xd9416383a70c9a))))))) (q (q (q (q (q (q (w 0x1af4399482186be 0x108c40c85628d7b 0x1a5614486949033 0xd7c1b282c706e5) (w 0xae41fa8536858f 0xfa42d486949047 0x1e7c00545a98512 0xfec1eb85d30bf2)) (q (w 0x14fc1008263007e 0x205c00545f984f2 0x1d5a40bc62b0546 0x77438548258e5a) (w 0x8e40ac87908e17 0x2062413c757046a 0x20ae1658829871e 0x64c0cc809b102d))) (q (q (w 0x1f1c29f85d304c6 0x7823e3c2790402 0x8343b941e1833a 0xdc4337420d8be6) (w 0x114c0618826902f 0x132a416c2790542 0x146a265c4d10fce 0x69425244d1886a)) (q (w 0x1b2e1f786ca894b 0x13ca241c0e10905 0x49c2d444f3877e 0x178e22d85e28b53) (w 0x1d323c5c0950f15 0x11ec2dd474d87ee 0x1d3e23b874e8b77 0x208a2afc4830abd)))) (q (q (q (w 0x4343904823870a 0x43608685228e43 0x111a291c45b0c01 0xe1432f4447886a) (w 0x166609285988c03 0x4a2308c1250c21 0x6c37e465f8b1a 0x66409446418c82)) (q (w 0x1bf614388008333 0x60a400c1930305 0x14fc131803f0aca 0x17ec28545658402) (w 0x734259482f8a1a 0x1c9c28344b382da 0x4d41f985688a0f 0x197e0bc865e8ad3))) (q (q (w 0x141a082c105095d 0x1332240c4b50902 0x7042dd44b58206 0x1fce09287f28a0f) (w 0x143a300c3f50c01 0x409945d58baa 0x624381f5091e 0x6b40c6820f02a6)) (q (w 0x5b42a285230f7a 0x9cc412413381ba 0x115c240415384f2 0x704385851508ea) (w 0x1d5c23c815307e2 0xe3c3e38182831b 0x17e4131803f0596 0x63423c82010a7e))))) (q (q (q (q (w 0x6c42c6418d84f2 0x15a20fac2790e5a 0x83e2d4865f03aa 0x83c23c81f50ead) (w 0x6d411941f5831a 0x7d423c82010a7e 0x17ca0c6c279031a 0x10d429641b58c5a)) (q (w 0x7d6276850b0a22 0x7d2107c45f09dd 0x1d4c0dc418d831a 0x121e3b781288903) (w 0x15940c685fb02a5 0x54e0c685fb04f2 0x13b422e85d50a21 0x4ce0328132891f))) (q (q (w 0x1ef412b82710001 0x70c08a84cd01ae 0x6b40d481c70a3e 0x11e41fa850100ca) (w 0x5b422e848f0812 0x54c26b882f09da 0x60c68395043e 0x147c15185ef0749)) (q (w 0x1942a284f10382 0x13b423c83f50a02 0x433184d7105e 0x1f4a000c18d072a) (w 0x1cf400041538512 0x7fc3d54001831a 0x8cc0d78260831b 0x70e0338484835f)))) (q (q (q (w 0xb1a0e3c3b9088d 0x80c05d841b067e 0x19f2138c3310d42 0xa0419a42c78496) (w 0x4d4330433f84ca 0x12161408129088f 0x123e0bb853f04fa 0xcd619f81730669)) (q (w 0x98c19fc1ff0015 0xb841f883128acb 0x444064431380d2 0xfe418b40c98142) (w 0xa7422084068ad3 0x1636196841a8883 0x2122d4c45f09d1 0xfcc0e145d58056))) (q (q (w 0xaa419b86be8387 0x1592154c7030666 0x85c36d43378d8e 0x26604c87828acb) (w 0x16222f7c60304a5 0xaee00382bb0666 0x8da2fcc0070c81 0x1632301c70d082a)) (q (w 0x80c3b1458d8852 0x1906354800a8c5b 0xe4c00587990c5d 0x197e25d829c8c5f) (w 0x1372350c1770db1 0x5c1b144c5898a 0x12ec14c401b8036 0x142421a850289bb)))))) (q (q (q (q (q (w 0x1aa619585f68a07 0x130235fc43d0939 0x42c26041098212 0x12fa36cc4f90d8f) (w 0x12e2081c4c90206 0x43c25744b98216 0x80c005410f8982 0x1b9409444bf80d6)) (q (w 0x13fc21a84fa8993 0x12e608384b889ff 0x177a36dc0010add 0x140428682db06fa) (w 0x9bc21a84d28dcb 0x134428944cf899e 0x14342f084cc89a3 0x13e408384cc89a7))) (q (q (w 0x28405a80ca820f 0x93612684ce8197 0xe3417d864d0705 0x1aa42ec44cf8a6a) (w 0x117c1be853508c2 0x1a62289c5110a5e 0x117c2fb452f854e 0x17663f184f88a6b)) (q (w 0x178a2f0c43d09c1 0x11ec28445e382da 0xd8c00e87068a13 0xfbc1c682b50ca2) (w 0xa7c30787fe8bef 0x18362bb860c8d33 0x15dc22f85130dc9 0x14d2354c5630a27)))) (q (q (q (w 0x9a421184210c52 0x108c19e837d0e22 0xdb432186a90a26 0x40a289c6a90a26) (w 0xd3411a41038972 0x7e3e6801e8973 0x164a29ac65b0d6d 0x2f42e045938a92)) (q (w 0xfc3774629828e 0x11d2354c53f0d16 0x1afc27046b78a86 0x142a35fc50d0a16) (w 0x7432845e18bc2 0xd5c2e046e58e0e 0x1762385c7c9027a 0x200a2ecc4f90de2))) (q (q (w 0xed2378c3f70272 0x1cb61fb82bd028a 0x14d632d86ef0a69 0x4a2244c3f70911) (w 0x9a431d44838906 0x15aa32dc2990382 0x8a22b5c2fb05de 0xcf42124229847e)) (q (w 0x1e642e6433d8672 0x1f22377c3dd02fa 0xf7a1a1c3390686 0xee411445bf8b7e) (w 0x144c27642298262 0x17de3ae85f68a27 0x206a3a9c66b0ac5 0x1ef62b787838af2))))) (q (q (q (q (w 0x144224ec49d09c9 0x135c27084e588fa 0x1f363de87690f8f 0x8fc32dc65b0539) (w 0x8fe23b851102f2 0x15e411f84e509ad 0x1ef428987cd09c2 0x1e0a11fc4f9020e)) (q (w 0x8a428547838a86 0x135c2fb8229886e 0x144427087bd0ed2 0x13e411f85790c86) (w 0x5bc2f2840c8bef 0x1e8c1e080310252 0xa0c29a81450e5a 0x190c3c187c70063))) (q (q (w 0x516289823f0bee 0x201432c87d90251 0x14d4018806b071e 0x1b1a206c28308ee) (w 0x5142a3840d0026 0x8fc28985f70c86 0xb5c1b7865e828b 0x5840af83250a8e)) (q (w 0x7040fe812903ae 0x14d431d8261056e 0x10362bc828302f2 0x14a432c83c10251) (w 0x14421e0c2b5071a 0x135c1e084e10452 0x15e40a2855f081a 0x144c2fb864308ee)))) (q (q (q (w 0x1a320a2c4f9047e 0x8a613c87330d7a 0x140211fc45b0985 0x1a6a1e0c37d09a6) (w 0x1efa206c2790bb6 0xf5c1e8869b0822 0x7040ee875887af 0x59c0ba81290eae)) (q (w 0xe0c17d82ef07be 0x135c1eb86590c9a 0x144c23c83c10ed2 0x841d844d3828a) (w 0x208400f80bf05a2 0x1b9c13184110826 0x9e411482a101de 0x190c13b82b508f2))) (q (q (w 0xfec0d887568043 0x9e415080ef0ca6 0x514269802108f2 0x149422140218a26) (w 0xd9c20f81ad0f86 0x1c940b3801f082e 0x4543298263091a 0x135c2bb82a101de)) (q (w 0xfbc3b483d70a86 0x11e426982770042 0x7e289814504f2 0x15dc01885431035) (w 0x1b2437283608043 0x8435f8477056a 0xa8407984130822 0x190c00f85770452))))))))) (q (q (q (q (q (q (q (q (w 0x144c0a282790782 0x18ec0fe85608043 0x11dc13c81790d36 0xcc43c583e08063) (w 0x98c20683730442 0x4a20d8c2790b1a 0xf060ee822983b6 0xf5e20883d50f7d)) (q (w 0xa8408c83c10ead 0x14bc13c81b103fa 0x51426780310026 0xc6010801f0a26) (w 0x1a6c31d81fd0929 0xa820d8c27902f2 0x8a079c27901e6 0xd241ab82d702ba))) (q (q (w 0xf5c30a8461082e 0x454329832500ee 0xa8415b802701de 0x3cc0fe85490252) (w 0x9e432e86430702 0x84018855f0362 0x144c0a2801f08ee 0x86256850c803f)) (q (w 0x1a44024800f0f71 0xbd417e83710236 0xe3c3268383089e 0x9e00f84230e7a) (w 0x1c4440787e50d09 0x7c21185130c66 0x1f941c74027804e 0x4a42278349082e)))) (q (q (q (w 0x18cc388827d0502 0x7c28980270846 0x13e408785d8804f 0x1a443dc800f094a) (w 0xbf422783710236 0x14bc19e838305ea 0x133c211876909ae 0x1542007c01f004e)) (q (w 0x96422780318692 0xe0c23382ef07ba 0x184c23b84230e22 0x108c2898027001e) (w 0xbec3a9400f803e 0x108c289800f0f7e 0xa0c3f6400f803e 0x3e289801f001e))) (q (q (w 0x119434585b90a7d 0x14fa00fc62d0bd2 0x1982013c68b007e 0x2c01384650752) (w 0x144c23c82010c52 0x9c005403f801e 0xfec2f4814108ca 0x11e4100803f071e)) (q (w 0x1c0a01fc00f0a26 0x2cc316862f074e 0x1c00482710662 0xfe0078479007e) (w 0x50c24787990b81 0x202c232870a8167 0x38a0a2c2010ace 0x5142c985cd0176))))) (q (q (q (q (w 0xbec31480b3064e 0x7a059c3430706 0x144c01f80b3071e 0x1e7c354401f801e) (w 0x144c00f803f8506 0x1b3c27b401f801e 0x13e440480268167 0x9c42e680bd0016)) (q (w 0x41c30584d70af2 0xd0c10083830ad6 0xfc0078513003e 0x1bba071c00f0a26) (w 0xd0c1c182fb05de 0x38c01f8477001e 0x7e007801f0a26 0x3cc100818d0819))) (q (q (w 0x3c2898201003e 0x1f2425c8562803f 0x7c28984230402 0xcf43ad400f801e) (w 0x2a00fc00f084a 0xfe11d81410176 0x135a071c0d506f5 0x640a640f38376)) (q (w 0x51639e83c68033 0x19020a6c0170bf1 0x19f200dc3850036 0x135a0d8c1cb0cea) (w 0xa6c36781c10e9a 0x9c63b5844e83fb 0x11ba15bc33b0665 0xe4c1da42fd85ee)))) (q (q (q (w 0xe1405e86c4864b 0xcf638c83c6864f 0xf920aac155034d 0xe1428e434382da) (w 0x55e0ab83ba874f 0x8e2006c1550019 0xd8c22982c90c0a 0x34a0aac01306e2)) (q (w 0x1c8a069c0f709aa 0x31405542c980d2 0x3f407d8341042a 0x241328263006a) (w 0x194185421581c2 0xeee3cb867a84c7 0x1e9a1ebc0671009 0x1b842b443e183fe))) (q (q (w 0x6e43fa81be87cb 0xfcc0bb82310f22 0xb9617782e4884b 0x1432221c1ab09ad) (w 0x11b2232c4af0f8a 0x7c43bc44678672 0x12b625d84c4891b 0xdea25cc3a3071d)) (q (w 0x203423a44bb81ba 0x138439b84c0898b 0x1862267c80d09f2 0x4d43a7410b8216) (w 0x11dc2b081bc89a7 0x144e394846e89ef 0x147610d82130835 0x5bc13a81d10c75)))))) (q (q (q (q (q (w 0x14d63bf81b88a53 0x660dd80190371 0x1c4a2a8c1270fe1 0x157e0d581ad0966) (w 0x23a2b5c5c71019 0x158414f4579871a 0x1b0c1c785d28b27 0x5dc0bc86610286)) (q (w 0x170606181188b73 0x143a2cfc05d0b3d 0x2c411645c78872 0xbce17682f2845b) (w 0x14f2088c1110ea9 0x5e41f981bb02b2 0x17661f886b28a7b 0x3322edc1d90231))) (q (q (w 0x3d2040c0cf0102 0x115c28745e581be 0x13ec36684b088af 0x142a2fbc4750b8e) (w 0x184e23a85f98b8e 0x64c3ce878900e5 0x4a4346879304ea 0x194a13ac01703ee)) (q (w 0x1e7429380730072 0x1d5a039c0170eae 0x1ce13a807303aa 0x46213ac2690bed) (w 0x1d5c31e81e10d06 0xa922e2c2810b8a 0x40408486d90f3a 0x160e2c1850a8bef)))) (q (q (q (w 0x17163ab879d0b89 0x6da30ac4570989 0x60a30cc5610f5e 0xcfa0c1c087032e) (w 0x145c2624197817a 0x75c19fc02108ae 0x4a40e9833e8a2f 0x18642c081b70a2e)) (q (w 0x65c0bb823103ee 0x122413a41b78402 0x19c4068335066e 0xe4c0db803900e6) (w 0x80422b8197000a 0xd6c3788390836f 0x8043b484250f52 0x6da13ac1970462))) (q (q (w 0x2e426b82750bee 0x3f400980aa836f 0xf0c1fd864308f2 0x85213ac4530bfa) (w 0x9d433582158702 0x48c01a8733085a 0x1974070833504ca 0xfec0be867a806b)) (q (w 0xbec38884490932 0xfea13ac2ab05de 0x11bc22483e70932 0xd4423c827508da) (w 0xcfa13ac66b06a6 0x11e4009811b0116 0x5840b183fb0eae 0xfac17f81290bfa))))) (q (q (q (q (w 0x6dc0d281f70402 0xcfa19bc4530646 0xb5401c868d010e 0x9940ce81a1077a) (w 0xcdc39a83ed055a 0x114c191844f085a 0x6940fb803504ea 0x7fc1188197036e)) (q (w 0x154c09440878402 0x11bc043867307ce 0x9d4227842d08a6 0x6dc0d281f7006a) (w 0x8040ff8231032e 0xb560be83ba810f 0x35428083790a19 0x118416a837d04ca))) (q (q (w 0x21c1188275089e 0x7dc0db81a5006a 0xc8e100819703fe 0x1d5c15685d1067d) (w 0x17f40b083c302c6 0xc8c01d825d066a 0x10b4043846105aa 0xd413a844f08a6)) (q (w 0x8c40fb81ff0402 0xd60db81a5032e 0x21e35382b7089d 0x13e20b1c5f90c29) (w 0x9e4083880d0d9e 0x6de0db803504d2 0x11d42e386cf09f5 0xa0c0db41ff901a)))) (q (q (q (w 0xb841c94035806a 0x11e20dbc70d0b66 0x4c29784530622 0x78408c846f0186) (w 0xa843ab86e90f36 0x85408c40c384f2 0x584229882d0cd6 0xa843ab80c30246)) (q (w 0x18643ab879d04f2 0x65c11881f700e6 0x188c0b14073806a 0xd41008073070a) (w 0x11417c830e806b 0x30e33582df06a6 0x17120b1c0350471 0x65e3c980130246))) (q (q (w 0x1ad432e80bd0dfd 0x209c3ce80730232 0x1e5400982a1053e 0x7dc10082790252) (w 0x1e2c0054073832e 0x186c13c8567032f 0x3a039c073046a 0x134a10ac4770d66)) (q (w 0x199c286427583aa 0xc4622f84ec85f3 0x9d43d9432380e6 0xe1428043358ede) (w 0x10bc2bb831d066f 0xcfe0e0850b08d6 0x12bc19f87150f59 0x4a419a829f03b2))))))) (q (q (q (q (q (q (w 0x1cc276876f04ea 0xe5c2bf850a866b 0x11d418483ff076e 0x12bc280806107b2) (w 0x166435d81288613 0xd6c1a883090aee 0xcd41f183230ede 0x1a5a184c38500e6)) (q (w 0x9d4094830903b2 0x141c28843098ede 0x84c2858785053e 0xc2411a8705042e) (w 0xcd41f182750252 0x1a443b942758ede 0xc8e308830982b2 0x4a42cc83510471))) (q (q (w 0x160c205433580e6 0x1cc28c850f067f 0x8d40f4850b0b8e 0x118c105816b06a2) (w 0xcd43a8877f083e 0x16643088323053e 0x82e03982750252 0xc8e039842109d9)) (q (w 0x1fac16c87610bbd 0x6740e0847708ca 0x1cc13a84d709da 0x82c134829f03b6) (w 0x12bc28f87b6866b 0xe060ed876c86f3 0x4ac13a84d706f2 0xcd419181e90466)))) (q (q (q (w 0xfa4237420b8416 0x854099850d0512 0x18e423a850f086a 0x140428884ed08be) (w 0x13b2191c38509ae 0xe5e2bb83358a5a 0x10821ddc0730416 0x142c09e823303d2)) (q (w 0xa7c13483bb086a 0x4a428884ed03ba 0x82c2bb821f0646 0x11921ddc27500e6) (w 0x140409e87270d02 0x10cc1c2850b0a1e 0x12bc2888477086a 0x4a41dd851f0a5a))) (q (q (w 0x87c2bb84ed0646 0x1cc13a84d70416 0xf9c31983828647 0x1bf4235846d0c1e) (w 0x15dc143842f0aa2 0x55a1c1c32304ea 0x9d423c42c38586 0x85c24343bb87f2)) (q (w 0x8e411a8785026a 0x10bc09443ff8002 0x1dbc00081350f02 0x113416881448817) (w 0x7542b08271042e 0x20a20a2c0010466 0x1d3414f869f0ed2 0xffc000840b028a))))) (q (q (q (q (w 0x4a409a8480828b 0xc5c176831487ff 0x1dfc22e86128817 0xfc41fa84ed0a1a) (w 0x1bfa210c4790002 0x2062212c01700d2 0x1dcc16584498e3a 0xaac41183c688bb)) (q (w 0x85c335844d054e 0x109422e812504e2 0x100c30944258466 0x109621280008807) (w 0xb2c22ec4230d79 0x414f87ff0ee6 0x2212c421084a 0x109434f82cb0892))) (q (q (w 0x1f042af44218842 0x1edc25441a7834e 0x12cc0e2824e884b 0x56431e41a7834e) (w 0x1c4c21241c5854a 0x10962fd85ac849f 0x792114c1590451 0x142c3dc82cb0b8e)) (q (w 0xa7c1d2813d02ba 0x421082390452 0x1d440e0842483cb 0x7941098217053e) (w 0x108411a82390256 0xde426b84ed0002 0x135c21082390256 0x2a20a2c1450a02)))) (q (q (q (w 0x1aec10e8341011a 0x30a046c42f050e 0x2ec072800b00d2 0x4d40ae818108a6) (w 0xf0414f82890252 0x183c0898117011a 0x8d400e85010596 0x17ec2a8408d8466)) (q (w 0x19c435d82d1078e 0x5142bb808d0426 0x1332054c3810252 0x9a427680c38ef2) (w 0x45405481dd053e 0x15dc04681e90226 0x93a046c14508e2 0x7a409584d7034e))) (q (q (w 0x1402054c239046a 0xa2c23c80a907e2 0x4d40ac829f04d2 0x1702054c08d0472) (w 0x71414f84530516 0x23409a815902ba 0xefc41541138152 0x9a414586690f72)) (q (w 0x7a43dc8161053e 0x2a408982330ee6 0x2a6092814508e2 0x44e26b84d90b39) (w 0x2a60a280a90aed 0xb2c23d8113096d 0x2340a285090776 0xfd435c820c8227)))))) (q (q (q (q (q (w 0x83208bc6fd08f2 0x5b43a485050bf6 0x1c9414f81a903c2 0x13ac09481ef0512) (w 0x23426b86fd022e 0x1fe2046c1130152 0x1da43b78129085e 0x23608980a9011a)) (q (w 0x232054c2850d31 0x17ec0da408d866e 0x1a5c0fb807304e6 0x45e1dd85008227) (w 0x7a420f8455067d 0x143435e85c70a1e 0xfc434781b50a16 0x9e414f85010c46))) (q (q (w 0x45c046807308f2 0x45e0b18232811b 0x5161f081950f15 0x25c0a287d10ba5) (w 0x5162e6800907c2 0x15ec39d83a90295 0x2ca0b1c1250436 0x16f41c784d70596)) (q (w 0xa6c27c40b3901a 0xfec1878539094a 0x118c24783df09ae 0x2cc2e9841906b2) (w 0x10401c81030b1a 0x9a4046880d01c2 0x2e412d820108f2 0x11e40a2800b0b9a)))) (q (q (q (w 0xa6c29084aa8167 0xc3c29c84a50212 0x187c05c880d06b2 0xe3c26b83fb0ba6) (w 0xec02185ed02ee 0x2cc2e181670016 0x17341348145011a 0x4a2059c20108f2)) (q (w 0x8040b180b3025a 0x2ce3cf84790502 0x2cc013879f032d 0xf0c2f940b38b9a) (w 0x127c2dc8234825b 0x9f409388070a7e 0x72c3e780b2828b 0x4f41c785d306ae))) (q (q (w 0x4a433082350256 0x135c13c828109fa 0x201a0b1c145100e 0x5160b18145090a) (w 0x9c3cf81970469 0x15f422d8807028a 0x5161c1880c804f 0x1b5a0b1c423082d)) (q (w 0x11cc36d418187f2 0x69e1fb86de832f 0xf920dac45f0975 0xef409641c587f2) (w 0x79623f81fc825b 0x19520f7c6030bcd 0x62c1a141f7901a 0x7f632e82d48317))))) (q (q (q (q (w 0x85e149880d0535 0x5520e3c47b038d 0x19426b41558172 0x8a615383c4843b) (w 0xe3a127c45b09f9 0x1dc011425b877e 0x9ce407846c80ef 0xecc142c35b0471)) (q (w 0x6ac1db85250256 0x7041f180650802 0x11dc143869708d6 0x135c1918427011a) (w 0x62bb800104ea 0x9e01382010af9 0xdec1ba80d50fad 0xb5623d84f485a3))) (q (q (w 0x6ac106812b022d 0xa7c26b81c10d22 0x49c00082890ede 0xc2400043238246) (w 0x1e840944309824a 0xd0637984d6867f 0x4a40d5813509ad 0x184400043438256)) (q (w 0x4a41c1c30906eb 0x1bcc08b43a589e2 0x1ee03d81188753 0x7740ec81130251) (w 0x1ec25787570702 0x5642a6833c80f7 0x1d5c05c854f06e2 0x1ec0008117028a)))) (q (q (q (w 0xe7c158800280f7 0x6240f681f3005e 0xd0c287800b07fa 0x142c3bf801d0256) (w 0xdd43d582350466 0x95409481e902a2 0x1a5c134828904a6 0x11c4000808d053e)) (q (w 0xcfa001c4ed08e6 0x135a017c0010612 0x10bc2a2855d0bb6 0xdd42fd81290a1a) (w 0x7042768001005e 0x135c2fd8490805f 0x704017876f0646 0x51427680d70006))) (q (q (w 0xe92001c0eb00f6 0xc33182a50ad6 0x2343b7821c8007 0x1ee40c8238805f) (w 0x16bc3f981350b7a 0x19403084d7095e 0x35e02e8001011a 0x17ec01081d90439)) (q (w 0x1e8434b808d028a 0x401780d70252 0x4a40d7811281af 0x9e401781590f22) (w 0xc06b81170eae 0x4d403d40038002 0x4a41ba838f0fe6 0x1ee000876f0ed2)))))))) (q (q (q (q (q (q (q (w 0xf4406bc00f0b91 0x1dcc23c83fb1032 0x404683030472 0x74422140eb86ea) (w 0x1e0437e41198382 0x4a20a8c001085e 0xa7c03081590232 0x183c0a8828b095e)) (q (w 0x4ac001808d099a 0xa7c0f0874880c3 0xa243b783810ee6 0x408b81270246) (w 0x46407581288233 0x1332075c001022e 0x51400180eb0152 0xfdc192400380c2))) (q (q (w 0x1aec3d081f906a6 0x411c8233024a 0xc3b4807b0153 0x40308117028a) (w 0x4a43b7820c8007 0x434883830f42 0x3ac3bf840280c3 0x4a41ba820b0006)) (q (w 0x1d5c34b829f0512 0x1d5c105807b0002 0x4a203dc0010d2e 0x50c13a87690152) (w 0x1ec03083830ede 0xa1c344869c80c3 0xe0018001085e 0x3ac095802f0355)))) (q (q (q (w 0x135c001820b0252 0x704000838300c2 0x1cac1d5400380f6 0x194c094819d0c56) (w 0x1a6c01a82790a7e 0x11e40d981130dd2 0x1ec08b815900e6 0xb92017c0030002)) (q (w 0xbc1fd867b03fa 0x4a429f819d0c56 0x11e40d981130dd2 0x45c13c807302b2) (w 0x234181807b0006 0x160c1ce40018002 0xb8a001c50f0b8e 0xc285402f85da))) (q (q (w 0x146c12584c28007 0xa641a8816d0ac6 0x9c0a285ef04aa 0x132a030c00109f2) (w 0x9a4137846f07c6 0x13e427680dd00c2 0x41c10a838509ae 0x9bc26640618002)) (q (w 0x10743a6838e80e7 0xa6c0f483570382 0x51403982530bde 0x13e40138001020e) (w 0x18400084ed01ba 0x1ee25a84c080e7 0x2363a185970a79 0x2a61c687390251))))) (q (q (q (q (w 0x3ae08080f90205 0x11dc047859504c9 0x122c3af863a811f 0x3fa081c17708ee) (w 0xce07480e50066 0xd82089c4770dc5 0xab420982b50d5e 0x46610a84770c4a)) (q (w 0x4960d381610dd9 0x4a422283d70041 0x11dc0098177024a 0x81400583850a02) (w 0x13e411e865a8043 0x1432092c529101a 0xc2c15687bb0226 0x1c1c03282af056a))) (q (q (w 0x5cc03d812509ae 0x193423b81290906 0x81400583850a02 0x80427080210982) (w 0x14442b7822a8227 0x1304058811309e6 0x8040f484e10042 0x70434684f88043)) (q (w 0x2c411381ab047a 0x140427084c100ca 0xed4095813f0252 0x4c26b8477057a) (w 0x7a410080210e5a 0x1e342374021870a 0x44e09480b18502 0xd541d683b502ba)))) (q (q (q (w 0x85423b8021083a 0x3743dd837a8043 0xe1440a84ed0a1a 0x5ac23741258656) (w 0x4a409280a907d2 0xd541d683b502ba 0x8410a8477083a 0x4f434381288153)) (q (w 0xd543b38207076a 0x8410a84770662 0x8c408c41258152 0x11dc1f583e9075e) (w 0x4c03041278246 0x66c2b9855702a3 0x49c237828f032a 0x49e10a84770846))) (q (q (w 0x4a409e82850769 0x843268477024e 0x49e09284170152 0x5ae2bb857d0b0d) (w 0x59c276845f04a1 0x124c23782690ae6 0x85421181e902d6 0x105c0548021024e)) (q (w 0x15e40b54189824a 0x4e6091813902fe 0x1d427c808109b9 0x9a414485a3020e) (w 0xfac298846f069e 0x1ce408c82a700ae 0x15dc09c81290292 0xe1423b84230312)))))) (q (q (q (q (q (w 0x1c20b864d042a 0x25404880990012 0x8409281270e02 0x1d8c05640218152) (w 0x73c18e4057868a 0xcc4102841c80eb 0x2a601c80e8812b 0x3a611883570839)) (q (w 0x1d8a08cc0990151 0x19da048c0ab0122 0x1e3c28184d10396 0x5142be84f908ea) (w 0xa6c27f41258002 0x75c0e0810908ea 0x11dc09284d707fe 0x48c00081450afa))) (q (q (w 0x4c05c87b4824f 0x13fc126878e8273 0x75c08f805b08ea 0x9a409284d707fe) (w 0x8410a8477024e 0x40a2857d070a 0x193409c80910246 0x49e1a4859880b7)) (q (w 0x4a202dc05b02c6 0x4e630e85c9033e 0x52627680dd0bdd 0x6540a881b901d2) (w 0x11dc134828f0336 0x3ec08341518afa 0x15f40a4416b8202 0x49609284d68293)))) (q (q (q (w 0x2442a080fd00c1 0x11dc0dd80130296 0x6840cc80210c9a 0x4a40a8846f033a) (w 0x1ca030c05b042a 0x684326809101fa 0x854094815108de 0x1342039c11900b6)) (q (w 0xabc23a8503103e 0x314305841306c2 0xe140a280fd01f6 0x93423a40c5842a) (w 0x13b403980c509f2 0x5142be805d0232 0x6840a4846d0002 0x4e4094815108de))) (q (q (w 0x1ce10a802100b6 0x18603980610471 0x18407481850249 0x4a40a8846f033a) (w 0x85423b805b0272 0x1ada02dc3850042 0x8435b40618aee 0xf6c21185770afa)) (q (w 0x1494360405b80b6 0x1ce2a185770a22 0xe5a062c5a908e9 0x15dc0fa40e98a86) (w 0x49c09c41198042 0x16c08c81630096 0xd24227405b842a 0x47208cc42302c6))))) (q (q (q (q (w 0x133c06780cd0052 0x16ac1348283015a 0x193410a85e908da 0x2b61ab805b012a) (w 0x4c04688150989 0x49623b838500b6 0x25409282770819 0x496056841300b6)) (q (w 0x4bc093c269099d 0x4be02d8095081a 0x12b40a2c67d09f1 0x135c046881a8293) (w 0x1b6440685430292 0x5640af80768297 0xbe4280407783aa 0x45403b829e82a3))) (q (q (w 0x159c005814b0542 0x150c092812f0506 0x2541c2802108ee 0xd541ab811900b6) (w 0x104c11a80ad0826 0x199203bc357015a 0x9e40eb815f023a 0x11dc24587710506)) (q (w 0x25400540ad8026 0x19c08e412580b6 0xa0c13c81bb0cca 0x2b4081815902b6) (w 0x4c05b812502ee 0x174c010864d08ee 0xfb2056c05b00ee 0x512081c1230452)))) (q (q (q (w 0x4be047825d01d6 0x135c093846f0206 0x1d5c0de8165095a 0x10741c2821508ee) (w 0x193404880210232 0x2fc0088017003a 0x25403b85d3015a 0xe14097410380b6)) (q (w 0x135c326809100b6 0x4be08c84ad042a 0x4040a2c29d09f1 0xab417f81e303be) (w 0x12b4097849b05ae 0x70408c864d101a 0x6aa097c21508de 0x4bc0ee87250e3e))) (q (q (w 0xd6c0108123070a 0x2b405f8011002e 0x70402d80950ba6 0x107426b810302c2) (w 0x9e4093412f80ee 0x1dc2e9812f024f 0x512097c0ad00b6 0x75c40684ad0212)) (q (w 0x40c0e0812f09ee 0x2b405f801d002e 0x16c03b85d3012a 0x8fc23a40ad8232) (w 0x40c2d0849c8207 0x40e2a1880d095a 0x23c1f386570be1 0x11bc02d83850c9a))))))) (q (q (q (q (q (q (w 0x15dc40d412f842a 0x150c20e8127025e 0x8408c805b0ba6 0x2b603b80ad06c2) (w 0x1ca093c2790b25 0x842e98073883e 0x105c0568013024e 0x1de02d811900ee)) (q (w 0x6ec0ad80670da9 0x75c36a40ad8372 0x4dc092412782be 0xd4409381b9015a) (w 0x1934141805704f2 0x107420b847704b2 0x4c02d80770692 0x174c1348279099e))) (q (q (w 0x15e03b834900b6 0x46401087950f05 0x15c03b83490ba6 0x11dc1c2805b011a) (w 0x4c0758148811b 0x23c12e829f09ae 0x174c091838507da 0x85402b846f00b6)) (q (w 0xa9c0488349083a 0x1934046801306e6 0x8a048c0770232 0x23c0b385f10b36) (w 0x70426b812307da 0xa9c169809102b2 0x11bc046801306e6 0xd441a7841d00ae)))) (q (q (q (w 0x193410a80770692 0x8e08c805b070a 0x40a02bc6eb0251 0x80409486730d1a) (w 0x4c02b811303d2 0x11bc0ce801880af 0x2c4140816f0402 0x46401180570252)) (q (w 0x85423b802100b6 0x85420882728033 0x4a410a80b10032 0x13b42f1850c8043) (w 0xa2428940238a02 0x172202bc129042a 0x130202dc61d033e 0x15bc29640778216))) (q (q (w 0x4a410a805b09da 0x23602b880d0042 0x135c3a687d50c89 0x10d4285838d0046) (w 0xe1c27685110a5a 0xe1410a805b101a 0x4a40108057011a 0x12fc11d40218032)) (q (w 0x11dc09a85af0f32 0x11dc36940578042 0x203419a405b83ae 0x1cdc251408d8a86) (w 0x232047c4bd0b52 0x6e40bc83d50b92 0x15c1c6821508ee 0x840eb81c30032))))) (q (q (q (q (w 0x150c11684a28123 0x322056c5a9097a 0x2b403040b1816a 0x83c1d08360815b) (w 0x11bc1f384750a56 0x203405a80b10522 0x8542a18387015a 0x16c00583310246)) (q (w 0x5743dc815b0256 0x15c00c838d0122 0x2b601081d70386 0x2b42a480730835) (w 0xe34048815d0f72 0x16c005833100ae 0x840eb81c30032 0x16e29580ca80af))) (q (q (w 0x17242f585cf0be9 0x1ce01082150846 0xa6c0e7881d0531 0x24613484f9101a) (w 0x203406240ad88da 0x118c130808c818b 0x236208838d07aa 0x2b4046809108dd)) (q (w 0x151c00c821500e6 0x1d4276408d80ae 0x140427c850b095e 0x13fc0624075901a) (w 0x23422380748123 0x641c68021070a 0x1dc270405780ae 0x130203ac4f90396)))) (q (q (q (w 0x1b6440685110dee 0x15c26b84f90026 0x191c1c7405780e6 0x1de010801900ae) (w 0x1984011c02309ad 0x1e641d981610ee2 0x11dc09e807706b6 0xe3c0108387070a)) (q (w 0x12203bc01900ae 0x1432024c38500ae 0x1bb440a81670e82 0xe3c1c3838503ae) (w 0x12400c802100ae 0x135c40680748093 0x12603b80490026 0x16ac13c8411093d))) (q (q (w 0xe3c3bb87de80af 0x3a203ac12308ee 0xe3403980490002 0x10442c740738032) (w 0x1cc2d5862b04f2 0x1ce0248019042a 0x85413c879500ad 0x1cc02480210246)) (q (w 0x75403a40578032 0xe1403980570046 0x1240108019070e 0x861ab82348033) (w 0x8542b280310d75 0x8542d340238032 0xc600c842b0032 0x8542b2881308d9)))))) (q (q (q (q (q (w 0x15e21580498032 0xd5c06740738032 0x147423640758692 0x11b203bc019042a) (w 0x85403b80750432 0x1cc041842b0032 0x47402440738032 0x64215803100e6)) (q (w 0x1ce05a809e8093 0xc400c811d00ad 0x5ec40a858680af 0x20401281bb0016) (w 0xd241ab833100ea 0x11b4011841b0432 0x6410a84770aca 0x1240098031101a))) (q (q (w 0x4e00c842b00ae 0x11d440682990ad9 0x23c13484ad101a 0x11b413e8269101a) (w 0x41c00c82150856 0x4e01180130062 0x64009842b0db9 0xcc07c4013842a)) (q (w 0x640fc80208047 0x10ac20d40218026 0x6400981f90042 0x6623e88108027) (w 0x1792010c01308ad 0x2e433640318142 0x36406e84c68067 0x15e12781f68093)))) (q (q (q (w 0x11dc02e806501e5 0x1de00084c480eb 0x1902040c13d022d 0x14cc2aa8315007a) (w 0x1c009873e8107 0x2361cc8156800f 0x23e10180930ab5 0xd7a049c38d0131)) (q (w 0x266009832d06d6 0xad43ae86fb0ca1 0x27e1f7838d0026 0x2b623687e1082d) (w 0x11e2062c3ef0e5d 0x20040c140c98026 0x1dc01384568197 0x1e640f782ba804f))) (q (q (w 0x2ca03bc147000a 0x1d92067c303070a 0xdb411c82350c0a 0x36619380bd0b12) (w 0x36205ec0bd0575 0x1e7c05e407780ee 0x33c22b407780ee 0x1bc35040bd8622)) (q (w 0x1fdc22640cf800a 0x3a620582ac81b3 0x58c20c83310d45 0x10f428540eb8846) (w 0x3ae075861c81e7 0xcb4074c2b901d1 0x14ea07cc0130c2e 0x5643a2410385d6))))) (q (q (q (w 0x203439b411382c2 0xfd438b41198526 0xfd415c8082823b 0x316062850e8247) (w 0x49633582410559 0x1d5a025c04b0a1d 0x9e400086790ffe 0x6b40b3822e824f)) (q (w 0x1c7c1bc412f8262 0x4f629084ae826f 0x1544151845d0cf1 0x4384857704f2) (w 0x15d20a2c167101a 0x3bc33580ad0972 0x108c3a4861d05f6 0x194c2a886790192))) (q (w 0x2034000857704f2 0x2b6384814502ce 0x19e437a80091001 0x203400086bd0aa2) (w 0x154410440ef88ba 0x42bb845d01de 0x77c1a5101a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,1089999768120000550),(3,1094501167113879699),(6,252556997199629658077849288746),(7,16309264590),(9,1990879),(10,62871485144761566481203340),(12,74962034446311996887785504),(13,1040450275071090826),(15,8486502194534202065096),(16,1826939),(17,66497856892333821558685842),(19,15704973430),(23,128656887890123),(24,56826413324833400894414988),(25,8597223191922861334681),(26,1121499123834839191),(31,824256600089084042),(36,12483526683),(37,1121525514999611506),(43,1117021363334725696),(45,7526992244335807979656),(48,136354878374010),(49,1116994974384054330),(54,936862535503716487),(56,8191291231260732743815),(57,7748434236364347834515),(58,1004399485336018959),(59,136903090692231),(60,133604958249113),(61,10470228001),(64,1121523313359118505),(65,71939609662750368200253638),(67,136905439731858),(70,297141578845765347185485250599),(71,8966158051953823932563),(72,1117019164311502912),(73,1094503917570711699),(74,133605830910099),(76,133604958216342),(79,1094503917571088522),(81,64383048328715367900954771),(84,102264984453263),(86,128651517878315),(88,707149264002883720),(89,1094496767792570446),(94,13893034107),(97,702628616106106930),(98,1058472919313989746),(100,1990894),(101,579418808948415062281202778248),(103,8486434621845811880075),(105,517507299247044817684809220232),(107,136905507045582),(108,1121530463137571005),(113,85220339105866),(114,12483526811),(115,1117005969500332110),(116,71939609662748169109831822),(117,9187573047676387147958),(119,8633923001644185821231),(121,15436013623),(124,73451025232218083181527182),(129,4021867634162894471208),(130,10470162465),(131,12886179873),(132,10201727009),(133,576496490122706969),(134,576496490189807633),(135,83572547919905),(136,65289410557456870878118033),(137,1058472919314079913),(139,136901748514982),(140,35738154885145),(142,127558852665510),(144,218256548134952),(145,1040453574210486479),(146,136905506783432),(147,8929093429219521020048),(150,9187527997933735002286),(151,465521976407265469672785625102),(153,34458333921659301984124975),(155,1035927981531463727),(156,1121529912643453096),(157,842273747176317063),(158,79168058810410),(160,100617260753031),(166,133055806300295),(168,128656685531150),(169,106114483224721),(170,1121522763334795417),(177,136905506963666),(181,8117432186925086769185),(192,8191286724913870004363),(197,13429720619805338624043),(198,12550856851),(203,136354341593207),(216,4390680909651254829088),(218,5503533115),(219,8929264576999940276363),(226,70730351734178520023285898),(227,66527366414392),(242,1040432123599093792),(245,1053968764628787306),(255,73148498453717174154813472),(267,35738154827808),(272,10470252679),(301,1121524965713928361),(305,43435675926575),(312,1121515066753458342),(340,73148498588871348504903814),(347,134706416476306),(353,36271648864106050285371436),(355,544971292194111513),(356,62871780292669494613074056),(357,15772401871),(360,56825417187133273766772810),(362,136351925149754),(366,12953264273),(370,121509860958346),(376,1071985919098724522),(377,7564079388915934544008),(382,120960306487484),(386,58829241442374),(391,936862535504150670),(392,1523835),(393,8670969628123867521163),(403,118761148833927),(404,14295900304),(411,1826894),(416,95668719190030),(419,136905439699145),(436,4787193422950786419182440184782988),(447,127007485771918),(453,1121529913650503862),(461,75264635254961033997729862),(467,127008090218646),(468,9187320822446210539534),(480,106114953126033),(484,71939794188743396533059756),(486,486447588594638895),(492,13825605713),(517,8781650092016235233422),(544,38690090875706311786758176),(555,1982587),(556,128655343706227),(562,1053921481601712175),(563,134154714505404),(582,4501523500931586908189),(583,1094477526070583435),(584,1053874751619325966),(586,869293696008708268),(594,105562780344367),(601,8633724777281293246507),(605,67075712827451),(610,12885901430),(612,869289297358094493),(616,1117021365884346474),(618,14832836817),(623,106114617548960),(626,1116928445407158304),(632,12953493664),(650,136355684073591),(657,58827831918639),(658,16644882537),(659,783720353071489158),(661,14564294809),(666,75264598460613655931510954),(667,71939277598836844201033870),(668,116562259992721),(673,136354878374007),(674,481917598943272974),(675,12886081569),(676,1094477525801844870),(677,1062978716488294539),(680,136904902672565),(682,127007553347786),(683,8781690611216795689130),(684,14899863727),(686,16712106137),(687,8633913975194752696334),(689,16712098008),(692,8191286724913870004366),(695,16644489335),(696,136905506963634),(697,1094504467595583658),(699,2031745),(702,15704998011),(704,1040432130981970062),(705,128658296430691),(706,66498483964537087903039633),(709,122060086124691),(712,517946946456313882),(718,3154460689),(719,644071375254192175),(721,1071960626908471438),(722,932341341543014539),(725,134155184119995),(728,1076474122610204806),(729,127007486197902),(730,121510599155912),(731,122059885191318),(733,66527702081584),(735,71335294344902334478671910),(740,136905507045596),(741,71939277553793147855814795),(746,62871558931738411075223692),(747,1071983718934585510),(748,1925327),(750,8188248129),(751,6174621755),(752,15436529783),(765,15772475614),(766,136904701575337),(767,1121529913046130869),(768,1117025763998843087),(770,128108541313191),(771,545000433883349080),(772,66528238952536),(773,12282380441),(774,16644882554),(776,1121523313292009641),(779,127008090243279),(782,136905506914492),(784,71939720343210412343918790),(785,15503966415),(786,134156123865292),(787,70376932450359),(789,129757137608891),(792,1040453573807628423),(794,70376932401207),(795,8590901363),(796,8590925939),(799,16711876821),(800,1040450275071049862),(801,14832697501),(803,127005875314838),(804,1089993170111594694),(805,9150679564477508681926),(806,16309305557),(807,999917877821104281),(809,106115422830746),(816,133603213631654),(821,16711885004),(823,9187519002281566986393),(825,129207381745837),(829,1090000867967975594),(830,35737886384160),(831,7969754636150751019153),(841,127558852821199),(842,134156190752941),(845,106115422896298),(849,851282596369686674),(850,12953550881),(851,133055471313042),(853,1892559),(854,127007485812883),(856,136905574113449),(861,16711876789),(862,134156123603121),(865,116009685147786),(869,1094503917571096746),(872,133605831155925),(876,12886147105),(889,91812442529806),(892,15436030071),(893,999917877820973194),(897,8486502188486216564870),(898,127005875363990),(899,71939609680754869359984774),(902,127008761307302),(903,8523413689381267292294),(909,35737282363406),(912,576496490458243089),(914,113259361722383),(920,126456051982451),(926,15503966383),(931,846779545893945483),(932,136905507045564),(933,66800715464475091397607563),(934,127005875372207),(939,12953542832),(941,599232500440079157037668876488),(947,134704335896755),(948,15772401839),(954,136904097546441),(957,106114214731921),(958,12282093703),(963,819740354534367366),(967,1117019163908300858),(968,842273747646120104),(970,106115489980585),(972,12282159242),(978,16711819465),(984,1116971880411979792),(987,26391433494545),(988,16712098024),(989,13825302603),(994,481917598943272977),(997,13824811023),(1005,837770148085809267),(1006,851243555451494426),(1009,35737886392352),(1011,486447588930183215),(1012,4501523500931586908202),(1015,136904902615219),(1021,35737282330641),(1022,35737282363409),(1027,16242262139),(1030,1572993),(1031,12685107368),(1034,1917051),(1035,1121523315707928729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3be077829f1019 0x5163dc825b02c5 0x11c40a2825105a9 0x82413481e9015a) (w 0x9e4351809d0426 0x4a4406800101de 0x3bc109880d0512 0xe3c358812881df)) (q (w 0x2742118163028b 0x9e414486a30412 0x84c40680010aee 0x5263f4850e813b) (w 0x4f40a5c3c11019 0x1af40e080ad085e 0x138209ec80d053e 0x5120abc80d0002))) (q (q (w 0x5240a2c5710846 0x3bc056847109da 0x9e4143828904d2 0x15dc0ab880d027a) (w 0xa2c0f880c2815b 0x1d5c14f84ed04d2 0x30e00084e108e2 0xb2c06b850f101a)) (q (w 0x118c22740ef815a 0x3bc1f3866b053e 0x4a2077c0ad101a 0x4f635d845302c2) (w 0x2b41f483e70cd6 0x133424684ec8293 0x11c4134828b04f2 0x566406800109c2)))) (q (q (q (w 0x56423785b50b7d 0x4c4056813d06da 0x704406800109c2 0xadc3ba41318292) (w 0xb941778009055a 0x64c237842d0cf6 0xe4409882890d2a 0x3bc0a480d70a1e)) (q (w 0x203416585fb0a16 0x177c27640d7815a 0x59c33d812705b2 0xdf40a587250352) (w 0x694235846f085e 0x3be0e0880d015a 0x4a41c8834f0225 0xa1c13c83c9027a))) (q (q (w 0x20340a480ef0512 0x4c0d28477015a 0x143c06180d7070a 0x15dc40680d70026) (w 0x1e542a88128815b 0x15dc05684d703a2 0x30e406829f101a 0x2b426b87950251)) (q (w 0x19ac35d40d7901a 0x35c217846b07ce 0x16206bc0c30aee 0x11bc078807f05de) (w 0x6ec0d1854b07ba 0x137c0e8817107d2 0x135c06183f301ae 0x14d202cc80d015a))))) (q (q (q (q (w 0x95428781670716 0x13b426680db0b22 0x4238857709c2 0x16413c828b04d2) (w 0x2b426b83f3101a 0xa2405684d7092a 0x1fe4068059050e 0xa240a287dd0a1d)) (q (w 0x1641438577013a 0x133406d880d00fe 0x55c40680590516 0x203402c827909da) (w 0x11d203fc47500b3 0x143a04ec059017a 0x11dc2ab4007800e 0x30e02c8406815b))) (q (q (w 0x143a06bc0590c69 0x16431340db8ae6 0x3c61c6850e81df 0x143a089c4090861) (w 0x10241c941278a92 0x4f620a850e8263 0xcca0a2c40f0a1d 0x108c28741498812)) (q (w 0x55e214850e8297 0x143a0acc32d0a1d 0x104c287415b8662 0x58602c840482bb) (w 0x143a0b2c0590801 0x80c28741718402 0x5fe2e4850e82f7 0x143a0c1c4090c91)))) (q (q (q (w 0x1e428741858c9a 0x62602c863880f3 0x143a0c9c64b0a1d 0x10241a341958da2) (w 0x66e2b8850e8333 0x143a0cfc6610a1d 0x1ee428741a18e92 0x69e204867a8347)) (q (w 0x143a0d6c61d0a1d 0x17fc28741af8ac6 0x6e6365850e8367 0x4320e1c0590e41) (w 0x102428a410d80b2 0x7462048600839f 0x5320eac0590881 0x1024154414d8812))) (q (q (w 0x77e247850e83b3 0x42a007c00f0a1d 0x10243ad410b80b2 0x58e0b1850e83c3) (w 0x115a059c0b30a1d 0x102404341e38812 0x7b620486a6810f 0x201a001c4090005)) (q (w 0x10240ff41ef8812 0x6de20481b683e3 0x143a0f9c409056d 0x4c28741398272) (w 0x25604a850e8027 0x143a064c0c90a1d 0x27c28740eb81d6 0x24e049850e813f)))))) (q (q (q (q (q (w 0x143a07cc0f90a1d 0x23c28740998132 0x16602c8636811f 0x13f2092c1250a1d) (w 0x5520fac4e90a46 0x1cc403f4155902e 0x75c0e9812883ef 0x584161816483a7)) (q (w 0x7e621c807e83af 0x69a0fec167034d 0x2120ffc16705b2 0x40415240c7818e) (w 0x80e09185428403 0x3a102c28b0d49 0x162104c0130596 0x836270820b8876))) (q (q (w 0x21400a82d306b9 0x83e034800a802b 0x14e418742138a8e 0xce4312421580d2) (w 0xc7c1f8833b0433 0xe1418783170a72 0xd341938097041e 0xf8c18c8160841f)) (q (w 0x13441f883dd061a 0x1fc0d7878f0a8a 0x1740d281cb0a4e 0x89e0378798843b) (w 0x2f4000821d09f1 0xe1418180b3064e 0x12ac3e284fc843b 0x87426b422989d2)))) (q (q (q (w 0x4741db80c2843b 0x48c18c81ab0256 0x12941a6805d043a 0x83c000822709ae) (w 0xd341c28183070a 0x89e1078329043b 0x89c091844f039d 0x5641a680bd00fe)) (q (w 0x48e1c2821d0676 0xca40a480b301c9 0x3843b3846c81cb 0x3961c2830301ca) (w 0x354072837d06ed 0x8cc03e8047008a 0x1edc13481670256 0xcac02f81c30ffa))) (q (q (w 0x42528319017a 0x11e08783270016 0x181411981170ecd 0x12dc22787a508a6) (w 0x16cc02384a10496 0xd3404b810f0fc6 0x11e00084a50172 0x35627484390165)) (q (w 0x13f42ce816d00fe 0x135c02384ab09f6 0x16cc18b856907e2 0xc0c1078123061e) (w 0x11e1c280bd0002 0x8a4072c1f90165 0x1342087c00109f6 0x1d9c227878f02da))))) (q (q (q (q (w 0x9a4095823304ca 0x70c3fe87b700fe 0x83e25d84a88247 0x48c072c4b101ca) (w 0x2c0218041021e 0xfd41f884d7094a 0x4195830307f2 0x392087c2d9017a)) (q (w 0x39616c80bd0606 0x48e0598117039d 0x7ac21c854509dd 0x30c0ea808c843b) (w 0x8740ac82ad0582 0xb84005408d8632 0x1fc0958123011a 0xe1405e83030f6e))) (q (q (w 0x1f40c7810d0422 0x70c0e4831900be 0x1f61c2832b01ca 0x13ec03f81b501a9) (w 0x4195830300fa 0x1f616c8385017a 0x13a405983290305 0xb641958303036a)) (q (w 0xe1408783150002 0x11c1a68327012e 0x6dc2eb80f8811b 0x21c3d8807e81ab) (w 0x4ac3fd820f0166 0x1f4320808d01aa 0xb6405e832b0606 0x102c18a80010a8e)))) (q (q (q (w 0xd341938047021e 0xb4203ec385012e 0xcac1bd8049023e 0x4a2024c001017a) (w 0x10e43c785a30366 0x12ec262804909de 0x12619580bd0002 0x12412f85a303cd)) (q (w 0x8c41c785a5006e 0x1042c081bb037e 0x43c00582e10086 0x135c04b834d064e) (w 0xb6400080b900fa 0x2a020c385008e 0xc9c04b8041007a 0x13ba020c047069a))) (q (q (w 0x1fc21c81230976 0x2f4195830301aa 0x1260ac834d070a 0x144428583b90005) (w 0xe095860508a2 0x124001844f03a1 0x564098833b069a 0xe1418a85390642)) (q (w 0xb84020806905b2 0x7cc10c4003808e 0x1302020c3850306 0x428884f9058e) (w 0x114c0ae812c8093 0x5641568049089e 0xfe436c84d70082 0x25c16f82e10006))))))) (q (q (q (q (q (q (w 0x11c05c834d0002 0x25c1a683270016 0x175c074400386b2 0xd3404186c30036) (w 0x6e1c283f506b2 0x35c020c4bb09b5 0x126387814e808f 0x124067855d03a1)) (q (w 0xc5c16c8047003a 0x16c4310832900d2 0xcac37d801d017e 0x25c0f988150006) (w 0x60c15585d90262 0x761c2834d06b2 0x1cc4023c81500fd 0x1764098801d0e1a))) (q (q (w 0x6bc2a1401d8006 0x99a03ec07f0093 0xb3c3498087827a 0x20c18b80f90086) (w 0x1c3a021c38507ea 0x14037803b010e 0xe42e540438086 0xe1403e83f50086)) (q (w 0x742ec8815069a 0x129a01cc00306b2 0x12cc0e68257044a 0x4ac08e83b70186) (w 0x3742d9805d0abe 0xb640c084d70092 0x18a021c3850976 0xb6410a4049835e)))) (q (q (q (w 0xcac02484bb0086 0x7401c8159102a 0xc1a683590bb2 0xc640d782028073) (w 0xd3400e83850072 0x176440a807f0006 0xdc2ea82ac8073 0x14e4034821505be)) (q (w 0x71409b84d6806f 0xc04b800b002e 0x6c2ec8359070a 0x10e00e81590072) (w 0x99c13080ed0441 0x10f4227804102ba 0x10603f832b0a86 0x99c0ae844f00c1))) (q (q (w 0x10425d84ef01c6 0x32c16c82e705e6 0x4400b806d00e2 0xd341c280030656) (w 0xe400d85d9102a 0x740ac80430a72 0xe01c80970016 0x14da008c5e100fd)) (q (w 0x5e1c2835306d6 0x6e028874b01f5 0xbec0a5866b0895 0x49200ec1ad0342) (w 0x68417d801d077a 0x4ec08b401d835a 0x10616f866a8073 0xe30b8003074d))))) (q (q (q (q (w 0x10e00184d50aa9 0x64a024c32f0145 0x27c06281470096 0x12e0788005057a) (w 0x1fa028c0130bf5 0x14e418940638622 0x1b60ad807280d3 0x1f6a037c0d709c1)) (q (w 0x1e4401f40718286 0x2b40a1816f02ee 0x1ce1a88270807f 0x204308407d8fb6) (w 0x1c1408b807c8103 0x8e203ec0130286 0x1f4288407380e6 0x1f621c84330a16))) (q (q (w 0x4c01080d709c2 0x1f6a041c02100fe 0x13840d5812b00e6 0x10cc28887cb01ae) (w 0x8404184d700fe 0x135c0e583850026 0x138400084f90106 0x1ce010801301ae)) (q (w 0x20401f81cb09ad 0x144400084f900e6 0x1fc21c850b0312 0xd0201fc0130042) (w 0x144428581170e9a 0xfc03f81890872 0xfe03980210026 0x50c16d8583079d)))) (q (q (q (w 0x59c0bc81bd0a1a 0x174032807509ae 0x840098477007e 0x4c0378073066e) (w 0xea4288403f8042 0x1f2c06b84e10312 0x841c2801309ae 0xfe01f81c100e6)) (q (w 0x84009807d00fd 0x84009806f007e 0x8601280d08027 0x132201fc02b0c85) (w 0x40410081db03ba 0x54a039c10900f6 0x1dec09440758202 0x13c2039c07300ea))) (q (q (w 0xa039c0730202 0x138200bc37f002e 0x4c2fd407581de 0x1cc102810480f7) (w 0x1f63c7807e80e7 0x2052041c0f300fd 0x1cc36c408780a2 0x2dc0108546811b)) (q (w 0x860398101011a 0x154080877d0109 0x1fa046c547020e 0x10dc2cf850b010e) (w 0x4c0a6808d09c2 0x22c0e083710a22 0x94042806b09ae 0x41c29580550202)))))) (q (q (q (q (q (w 0x1b6401080730a8e 0xbdc234402580e6 0x84295802509aa 0x181a035c0730db2) (w 0x8dc1db84e1086e 0xd9c05b813f0762 0x1b6401083710a22 0xd940ae814500e6)) (q (w 0x4a4304850b057a 0x107c10d8113051e 0xd9c05b810700d6 0x841b583710a22) (w 0xbf400980730db2 0x84012852b09aa 0xb2010c0730db2 0x96042808902be))) (q (q (w 0xb600985b70559 0x1ae147828d0251 0x1444043c371035d 0x1cc36c84370876) (w 0xc1403d850c811b 0xafc2808319055e 0xd9204bc2c50042 0xa5c061409f8026)) (q (w 0xd9c28581c70a4a 0x1cc36c83710a22 0x11bc323806a8147 0xc6407784e10146) (w 0x13541b88511020e 0x1cc36c852b05ee 0x28c05c80748147 0x1cc36c83710a22)))) (q (q (q (w 0x2b6009864e8147 0x2b4270808d00fd 0x25c03980a30db2 0x262046c07309f2) (w 0x10f421c84e10172 0x14ac001850b00fe 0x1b642a3831f0a72 0xd7a046c08d00e6)) (q (w 0xfc164409782b6 0x151c08386d90202 0x2c05a8096807f 0x84009800f007e) (w 0xfe03986d906e2 0x1cc08381990c85 0x2e41064097807e 0xac02d809983b2))) (q (q (w 0xfc04b801f054e 0x151c08380210026 0x1cc08086d906e2 0x840098098803f) (w 0x1c0c08881e0807f 0xfc05a80a10b16 0x151c08380210026 0xfe03986d906e2)) (q (w 0xd7c156809b0b09 0x4c05a80a10b16 0x7cc157839a812f 0x10e4009835f06c6) (w 0x30403580228133 0x143401483890132 0x25c00583130592 0x84009803f0332))))) (q (q (q (q (w 0xdc42858547020e 0x1cc080801f0db2 0xdc40d7808d0c1a 0x7e30680730db2) (w 0x28405a81010199 0x1444219807e807f 0x3c01f83710133 0x162c15682ef0086)) (q (w 0x44201fc013003e 0x23c03a409b86de 0xc041f183cd09ae 0x24c28682e905b6) (w 0x14440c485010012 0x3dc1b886ad09da 0xab401f8055012e 0x2d404681010136))) (q (q (w 0x284009801f0b16 0x1cc08380730a8e 0x1d60c48510807f 0x1d4229803300dd) (w 0x7c0018013001e 0xce009866e8007 0x23e03a801f00de 0x24e042802900d5)) (q (w 0x40407b80230152 0xfc005804d011a 0x1cc2a381070042 0x6e424840238006) (w 0x17401e803b09ae 0x22c04281c103a6 0x13b404681010182 0xfc005804d003e)))) (q (q (q (w 0x29404785470042 0x22e03981070046 0x404045867f00d5 0x1ae03981070a8e) (w 0x4a4156819d06d1 0x21404480290056 0x29c035816b0152 0x1340018023014a)) (q (w 0x40408385470016 0xfc046802100e6 0x3fc05480c68007 0x151c083810102d6) (w 0x10c0c4800e8047 0x7c04680230b6a 0x1341b8851106de 0x41c010803f0016))) (q (q (w 0x7e03980030a8e 0x1432011c643020d 0xc041f183e70fce 0x41c02684ed0046) (w 0x19c28084d70a8e 0xab40468213007a 0xfc005836b06de 0x1cc00185470042)) (q (w 0x2c026801f0126 0x40401f81070a8e 0x1b64046802100e6 0x3ea001c31100e6) (w 0x384034804d001e 0x7e00181010026 0x49c06f80a100d9 0x1b6400180210016)))))))) (q (q (q (q (q (q (q (w 0x7a011c073020e 0x41c01185470506 0x1b6403c800300e6 0x5aa00fc073020e) (w 0xfe007802b8506 0x2401080450426 0x151c011804d01c2 0x2603981070006)) (q (w 0x10e052827b01e9 0x34c0538539007d 0xec0948029010a 0x151c026804302e6) (w 0x1b64083802301c2 0xfe080800300e6 0xbc29c80a701a5 0xab2017c029010a))) (q (q (w 0x3c05380370566 0x9fc07d80f50036 0x2401e802f0252 0x13400f8043007e) (w 0xc080802301c2 0x1cc2a381070db2 0x2c07087468013 0x404029827f0062)) (q (w 0x41c36c80030042 0xa00dc0730a8e 0x2e433f401f84ca 0x384141801e8047) (w 0x7e0018073020e 0x404166802300dd 0x2403985470db2 0xab417a802a8047)))) (q (q (q (w 0x21406980a70046 0x7c0be803b03de 0x38402181290052 0x41c36c80030202) (w 0x6c00480730a8e 0x4a401480b08013 0x2400580df0086 0x1b6400180210202)) (q (w 0x6c0398547020e 0x4a40fd80488013 0x2840888029055a 0x14ac02d80df016a) (w 0x2402680550016 0x1b6408385470036 0xc01080730202 0x261f3817e8007))) (q (q (w 0x5600980150049 0x7e200dc7cb02a1 0x4c3b4401f83de 0x8e21985108043) (w 0x1cf200bc05d002d 0xa626b80258026 0x135c09980510a19 0x13b410f8395004a)) (q (w 0x15f2015c56f0a02 0x1d4015807f00f6 0x59c1f180da8057 0x9b4135800d03ae) (w 0x87c1ca81e50cfa 0x3433e402f8396 0xae355802a801b 0x11e2010c02109ad))))) (q (q (q (q (w 0x5b438d40318026 0x64408140378f96 0x92414a85bb0186 0x1f201dc3b9048a) (w 0xec10b403d8056 0x135c01dc1cb0fc6 0x15f427784f50ed2 0xac01e801308b6)) (q (w 0xac37c807e807b 0x24401e845f0a22 0xab2015c0030056 0x10ec2ee403d885a) (w 0x48424b818a807f 0x91c12181650087 0x1f2c0e581a90fc6 0x13040c3807109ae))) (q (q (w 0xedc35d80330252 0x1382019c4ed077e 0xc6c019803f807e 0xce01583110a02) (w 0x91c121804303ad 0x72c0d487e302d2 0x13b428084c10636 0x10fc01284d70f96)) (q (w 0xac021c371072a 0x10c01584530066 0x7f40d440338056 0xc1c0e583e905b2) (w 0x1f2c28081290036 0x17f435d807109ae 0x6a41f381fe8087 0x19ac00d83070396)))) (q (q (q (w 0x9426b85010f96 0xc4401f401b8086 0x6e01580330036 0x1404099802f0a19) (w 0x135c10f839509da 0x1302012c43f004a 0x741348119010e 0xac00d802509c2)) (q (w 0x1e05d80068037 0x2400ec66b035d 0x4d41a682388013 0x3c0d7813902c6) (w 0x260078008804b 0xac188807f0872 0x142a017c01b0a16 0x6cc012401f803e))) (q (q (w 0x143400f803709ae 0xac276802f071e 0xc440fb40258036 0x3aa019c0250036) (w 0xbc019838f001e 0x6e012801b0056 0x3c0a580d90359 0xbe0098196804b)) (q (w 0x17ec40a4025804a 0x82c009802500fe 0x188c012c00109c2 0x56c10340338026) (w 0x20a01bc1630336 0x117c00084e10066 0x156426b403389da 0x4c1ae403f8026)))))) (q (q (q (q (q (w 0x11600981828087 0x762024c0130c61 0x4c059404d8026 0x4e009815480a3) (w 0x1c1a029c1a507f5 0x50426b4055834a 0x19e0ef84d680b7 0x113a009c1a50025)) (q (w 0xcc015403d807a 0x1a607980628057 0xf60cc866b0079 0x35a034c07b00d1) (w 0xda035c06908b2 0x87c01bc19b0fde 0x68a036c06b00d2 0xe3c03580310746))) (q (q (w 0x1a6034802b00da 0xc441c781f7006d 0xde2ec86ab0056 0xc4401981f909f5) (w 0x13bc21c85dc80d7 0x9b4006406d8622 0x72c0b6821704d6 0x1a403181eb0872)) (q (w 0x1ac036803f0bb2 0x18e0ca863e801b 0xfc0cd81e903e9 0xac2ec800d071e) (w 0x85423240698066 0x2c0d7834b0082 0x58c0cd806302f6 0x13b41c7802b00ee)))) (q (q (q (w 0x72c01b85d9001a 0xc355803f00d2 0x6c01984f8801b 0x162006c00d0066) (w 0xc006401b839e 0xae0e08160801b 0x32019c27d0019 0x5f4006403782ea)) (q (w 0x106070800c807f 0x3202cc2610019 0x5c400640638506 0x1ae13c800c80d3) (w 0x32036c1730019 0x18ac006406f8ce6 0x1ce329800c80e3 0x3203ac7570019))) (q (q (w 0x1a6c0064079833e 0x20e407800c80fb 0x32042c18d0019 0x14400640878b56) (w 0x22608b800c80a3 0x3201ac0350019 0x19c006408b812a 0x236097800c80cf)) (q (w 0x9a006c0390019 0x8402340278042 0x190c07e40398bc2 0x73c0138038811f) (w 0x1c033800a804f 0x144034830300b6 0x7a003c039004e 0xe3c0cd401f8042))))) (q (q (q (q (w 0x1c00f80690042 0x222003c0290072 0xb940d3401f8de6 0x3401b806f07d2) (w 0x7c2006c0850016 0x13401a805904d2 0x40068005007e 0x1ec0f18007010a)) (q (w 0x1603d801b041a 0x119a006c00109f1 0x6e021804503e6 0x2c01a806d00b1) (w 0x6c0f68049013e 0x4a43dd8263055e 0x20428680830aa2 0x1c042803100a6))) (q (q (w 0x6e002820d0a02 0x1400d81ef0131 0x6e0198550800b 0x23a010c5d90009) (w 0x5408d80630082 0x83404e8004802b 0xa63558004804f 0x5200fc1cb003d)) (q (w 0x13c18f80ab0292 0xf400d80130556 0x83404280770002 0x12c40028199000e) (w 0x3400f805d00be 0x1c042800b0042 0x1410680770872 0x9a002c0270052)))) (q (q (q (w 0x1600180050046 0xfbc07882b500a9 0x1382006c005000e 0x1c0e584c10216) (w 0x4ac03c401389f2 0x1400381cb0356 0x1c03284f9002b 0x4e002801300a2)) (q (w 0x14400380650029 0x2342854015800a 0x1e1c11081150e4a 0x1f40ae802d015e) (w 0xf4c0ab82a100e6 0x3c038808707ce 0x242a1806b000e 0x400280c907de))) (q (q (w 0x4c00084e10026 0x1400781ac8013 0x2054017807e801f 0x24009806b001e) (w 0x72007c6ab0013 0x1ac0d681a105f6 0x205200dc0050026 0x2400280c907e2)) (q (w 0x2400080608013 0x2600780130036 0x241b88005035d 0x6ac11187e2801f) (w 0xab401f82f08027 0x22c0c2800d0016 0xfbc00280f10096 0x13e400784e48017))))))) (q (q (q (w 0xf2c01d400d800e 0x3427184e7000e 0x2e007800b09f2 0x14034860b0011) (w 0x15a005c0030016 0x5a006c00b001e 0x72c073801307ea 0x3400c85dd0362)) (q (w 0x2c003800f0012 0x2c023400d89c2 0x2e007800d0a86 0xc005801509f1) (w 0x1d2005c0250007 0x82403883e30056 0xc16e800507b2 0x1c00580530012))) (q (w 0x42002c0050192 0x176435588150002 0x3000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h79 h92 h95 h107 h109 h112 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1274,(R (R u56 (R Z2881 u55 55) 56) u184 184),(R u1 Z9 1)⟩,⟨Z384,(R u126 Z1535 126),Z3317,Z384⟩,⟨Z777,Z1955,(R (R Z4105 u48 48) u112 112),Z777⟩,⟨(R Z1071 u81 81),(R u126 Z2375 126),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1345,(R (R Z2991 u50 50) u62 62),(R u65 Z130 65)⟩,⟨Z486,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3895,Z486⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2044,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R (R Z2620 u55 55) u179 179),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z3080,(R u65 Z238 65)⟩,⟨Z593,Z1799,(R (R Z3931 u48 48) u112 112),Z593⟩,⟨Z960,(R u98 Z2158 98),Z960,Z960⟩,⟨Z1182,Z2683,Z1182,Z1182⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1495 u95 95) u125 125),(R u126 Z3220 126),(R u15 Z309 15)⟩,⟨Z652,Z1894,(R (R Z4041 u48 48) u112 112),Z652⟩,⟨(R u82 Z1009 82),(R (R u107 Z2220 107) u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1231 u120 120),(R Z2752 u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1283 u81 81),Z2912,(R u65 Z28 65)⟩,⟨Z403,(R u126 Z1541 126),Z3491,Z403⟩,⟨(R u15 Z782 15),(R (R (R Z1983 u47 47) u55 55) u167 167),Z4112,(R u15 Z782 15)⟩,⟨(R u18 Z1077 18),Z2499,(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z184,(R (R Z1363 u31 31) u155 155),(R u126 Z2997 126),Z184⟩,⟨(R Z507 u66 66),(R u98 Z1736 98),Z3902,(R Z507 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2063 u112 112) u120 120),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2633,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z249,Z1412,Z3111,Z249⟩,⟨(R Z612 u92 92),(R u98 Z1828 98),Z3946,(R Z612 u92 92)⟩,⟨(R Z964 u81 81),(R u107 Z2197 107),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1190,(R (R Z2699 u114 114) u120 120),Z1190,Z1190⟩⟩,⟨⟨Z330,Z1500,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z330⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1904 u97 97) u109 109),Z4050,(R (R Z670 u79 79) u109 109)⟩,⟨Z1025,(R u107 Z2252 107),Z1025,Z1025⟩,⟨Z1235,(R u126 Z2788 126),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1299 18),Z2947,(R u65 Z116 65)⟩,⟨(R u65 Z440 65),Z1547,Z3553,(R u65 Z440 65)⟩,⟨Z814,Z2007,(R (R Z4139 u48 48) u112 112),Z814⟩,⟨(R u18 Z1094 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z218 u133 133),Z1381,(R Z3015 u114 114),(R Z218 u133 133)⟩,⟨(R u15 Z518 15),Z1765,Z3912,(R u15 Z518 15)⟩,⟨Z935,(R u107 Z2106 107),Z935,Z935⟩,⟨Z1159,(R Z2644 u123 123),Z1159,Z1159⟩⟩,⟨⟨Z282,(R (R Z1469 u31 31) u157 157),(R (R Z3121 u92 92) u123 123),Z282⟩,⟨(R Z616 u92 92),(R u98 Z1839 98),Z3956,(R Z616 u92 92)⟩,⟨Z970,(R u107 Z2203 107),Z970,Z970⟩,⟨Z1210,Z2727,Z1210,Z1210⟩⟩,⟨⟨Z345,Z1506,(R u63 Z3232 63),Z345⟩,⟨Z712,(R u98 Z1937 98),Z4060,Z712⟩,⟨Z1053,(R u107 Z2259 107),Z1053,Z1053⟩,⟨Z1248,(R u127 Z2846 127),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1331 82),(R (R Z2960 u123 123) u125 125),(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R (R Z1629 u31 31) u160 160),Z3849,(R u65 Z449 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2011,Z4159,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),Z2603,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z3029 63),(R u65 Z231 65)⟩,⟨(R u107 Z548 107),(R u107 Z1789 107),Z3918,(R u107 Z548 107)⟩,⟨Z950,(R u98 Z2148 98),Z950,Z950⟩,⟨(R Z1177 u95 95),(R u56 Z2652 56),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨(R Z295 u66 66),Z1478,(R u63 Z3137 63),(R Z295 u66 66)⟩,⟨(R u45 (R u15 Z622 15) 45),Z1852,Z4032,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u82 Z997 82),(R u107 Z2211 107),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1216,(R Z2747 u125 125),Z1216,Z1216⟩⟩,⟨⟨(R Z351 u79 79),(R u126 Z1530 126),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z351 u79 79)⟩,⟨Z720,(R u98 Z1944 98),(R (R Z4070 u48 48) u112 112),Z720⟩,⟨Z1064,(R (R (R u45 Z2300 45) u47 47) u173 173),Z1064,Z1064⟩,⟨Z1265,(R u127 Z2852 127),Z1265,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,(R (R u56 (R Z2882 u55 55) 56) u184 184),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z396,(R u126 Z1536 126),Z3328,Z396⟩,⟨(R u15 Z778 15),Z1958,Z4108,(R u15 Z778 15)⟩,⟨(R Z1072 u81 81),(R (R Z2377 u109 109) u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z139,Z1350,(R u126 Z2992 126),Z139⟩,⟨Z489,(R (R Z1656 u95 95) u128 128),Z3896,Z489⟩,⟨(R u82 Z906 82),(R (R Z2058 u112 112) u120 120),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1126,Z2621,Z1126,Z1126⟩⟩,⟨⟨(R u65 Z239 65),Z1406,(R Z3092 u188 188),(R u65 Z239 65)⟩,⟨Z598,(R u34 Z1811 34),Z3935,Z598⟩,⟨Z961,(R u98 Z2160 98),Z961,Z961⟩,⟨(R u56 Z1186 56),Z2693,(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z310,(R (R Z1496 u95 95) u125 125),(R u126 Z3221 126),Z310⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1899 u97 97) u109 109),Z4044,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),(R (R u107 Z2221 107) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1232 u120 120),Z2753,(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1285 u81 81),(R Z2934 u185 185),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z405,(R u126 Z1542 126),Z3496,Z405⟩,⟨(R u15 Z783 15),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z4135 u48 48) u112 112),(R u15 Z783 15)⟩,⟨(R u18 Z1083 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨Z185,(R (R Z1364 u31 31) u155 155),(R u126 Z2998 126),Z185⟩,⟨(R Z509 u66 66),(R u98 Z1739 98),Z3903,(R Z509 u66 66)⟩,⟨Z917,Z2064,Z917,Z917⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2639,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z261,Z1413,(R (R Z3118 u123 123) u128 128),Z261⟩,⟨Z613,(R u98 Z1829 98),Z3949,Z613⟩,⟨(R Z966 u81 81),(R u107 Z2198 107),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u56 Z1191 56),Z2700,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z332,Z1501,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z332⟩,⟨Z671,(R u34 Z1917 34),Z4053,Z671⟩,⟨Z1037,(R u107 Z2253 107),Z1037,Z1037⟩,⟨Z1236,(R u126 Z2799 126),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1319 82),Z2948,(R u65 Z117 65)⟩,⟨(R u65 Z443 65),Z1606,Z3774,(R u65 Z443 65)⟩,⟨Z815,Z2008,Z4153,Z815⟩,⟨(R u82 Z1103 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z3019 63),(R u65 Z225 65)⟩,⟨Z541,(R u107 Z1777 107),Z3913,Z541⟩,⟨(R Z941 u17 17),(R (R Z2115 u97 97) u109 109),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1162,(R Z2645 u123 123),Z1162,Z1162⟩⟩,⟨⟨Z287,(R (R Z1470 u31 31) u157 157),(R (R (R Z3122 u92 92) u123 123) u128 128),Z287⟩,⟨(R Z617 u92 92),(R u98 Z1840 98),Z3959,(R Z617 u92 92)⟩,⟨(R u18 Z971 18),(R u107 Z2205 107),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1211,Z2730,Z1211,Z1211⟩⟩,⟨⟨(R Z347 u79 79),Z1527,(R u63 Z3233 63),(R Z347 u79 79)⟩,⟨Z713,(R u98 Z1938 98),Z4062,Z713⟩,⟨Z1057,(R Z2275 u112 112),Z1057,Z1057⟩,⟨Z1254,(R u127 Z2847 127),Z1254,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1332 82),(R (R Z2961 u123 123) u125 125),(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R (R Z1630 u31 31) u160 160),Z3854,(R u65 Z450 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R u56 Z2014 56),Z4160,(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1113 82),(R (R Z2615 u55 55) u179 179),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R u63 Z3031 63),(R u65 Z232 65)⟩,⟨(R u107 Z554 107),(R u107 Z1790 107),Z3923,(R u107 Z554 107)⟩,⟨Z951,(R u98 Z2151 98),Z951,Z951⟩,⟨(R Z1179 u95 95),(R Z2671 u50 50),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨(R Z296 u66 66),Z1481,(R u63 (R u45 Z3138 45) 63),(R Z296 u66 66)⟩,⟨(R u45 Z628 45),(R u45 Z1866 45),Z4034,(R u45 Z628 45)⟩,⟨(R u82 Z999 82),(R u107 Z2214 107),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1222,(R Z2748 u125 125),Z1222,Z1222⟩⟩,⟨⟨Z353,Z1532,(R u63 (R u56 Z3269 56) 63),Z353⟩,⟨Z721,(R u98 Z1948 98),Z4073,Z721⟩,⟨Z1065,(R (R (R u45 Z2302 45) u47 47) u173 173),Z1065,Z1065⟩,⟨Z1267,(R Z2855 u120 120),Z1267,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R (R u56 (R Z2883 u55 55) 56) u184 184),(R u65 Z24 65)⟩,⟨Z401,Z1538,Z3488,Z401⟩,⟨(R u15 Z779 15),(R (R (R Z1979 u47 47) u55 55) u167 167),Z4109,(R u15 Z779 15)⟩,⟨(R Z1074 u81 81),(R u127 (R u107 Z2425 107) 127),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z172,Z1356,Z2994,Z172⟩,⟨Z497,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3900,Z497⟩,⟨(R u82 Z907 82),(R (R Z2061 u112 112) u120 120),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1129,Z2630,Z1129,Z1129⟩⟩,⟨⟨Z244,Z1407,(R Z3093 u188 188),Z244⟩,⟨Z604,(R u98 Z1826 98),Z3938,Z604⟩,⟨Z962,(R u98 Z2163 98),Z962,Z962⟩,⟨Z1188,(R (R Z2694 u114 114) u120 120),Z1188,Z1188⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1497 u95 95) u125 125),(R u126 Z3222 126),(R u15 Z320 15)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1900 u97 97) u109 109),Z4045,(R (R Z667 u79 79) u109 109)⟩,⟨(R Z1021 u92 92),(R (R u107 Z2222 107) u123 123),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1233 u120 120),(R (R Z2778 u50 50) u62 62),(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1286 u81 81),(R Z2938 u185 185),(R u1 Z100 1)⟩,⟨(R u65 Z434 65),(R u126 Z1545 126),Z3498,(R u65 Z434 65)⟩,⟨(R u15 Z785 15),Z2005,(R (R Z4136 u48 48) u112 112),(R u15 Z785 15)⟩,⟨(R u18 Z1087 18),Z2525,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1366 u31 31) u155 155),(R u126 Z3003 126),(R Z191 u66 66)⟩,⟨(R Z510 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3906,(R Z510 u66 66)⟩,⟨Z922,(R u107 Z2093 107),Z922,Z922⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2641 u123 123),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z275,Z1447,(R (R (R Z3119 u92 92) u123 123) u128 128),Z275⟩,⟨(R Z614 u92 92),(R u98 Z1836 98),(R (R Z3952 u48 48) u112 112),(R Z614 u92 92)⟩,⟨(R Z967 u81 81),(R u107 Z2200 107),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u56 Z1192 56),(R (R Z2724 u55 55) u181 181),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z333,Z1502,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z333⟩,⟨Z700,(R u98 Z1932 98),(R (R Z4056 u48 48) u112 112),Z700⟩,⟨Z1038,(R u107 Z2257 107),Z1038,Z1038⟩,⟨Z1242,(R (R Z2802 u114 114) u120 120),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1322 82),Z2958,(R u65 Z118 65)⟩,⟨(R u65 Z446 65),Z1617,Z3800,(R u65 Z446 65)⟩,⟨Z817,Z2009,Z4155,Z817⟩,⟨(R u82 Z1107 82),Z2594,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z3023 63),(R u65 Z226 65)⟩,⟨(R u107 Z542 107),(R u107 Z1780 107),Z3915,(R u107 Z542 107)⟩,⟨Z948,(R u34 Z2125 34),Z948,Z948⟩,⟨Z1168,(R Z2646 u123 123),Z1168,Z1168⟩⟩,⟨⟨Z288,(R (R Z1471 u31 31) u157 157),(R u63 Z3135 63),Z288⟩,⟨Z618,(R u98 Z1841 98),Z4019,Z618⟩,⟨(R u18 Z972 18),(R u107 Z2207 107),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1213,Z2733,Z1213,Z1213⟩⟩,⟨⟨(R Z348 u79 79),Z1528,(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u191 191),(R Z348 u79 79)⟩,⟨Z718,(R u98 Z1942 98),Z4063,Z718⟩,⟨Z1058,(R (R (R u45 Z2297 45) u47 47) u173 173),Z1058,Z1058⟩,⟨(R Z1259 u17 17),(R u127 Z2849 127),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1337 u92 92),(R (R Z2964 u123 123) u125 125),(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R (R Z1631 u31 31) u160 160),Z3866,(R u65 Z452 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R u56 Z2021 56),Z4165,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),(R (R Z2616 u55 55) u179 179),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1400,(R u63 Z3036 63),(R u65 Z233 65)⟩,⟨(R u107 Z558 107),(R u107 Z1792 107),Z3924,(R u107 Z558 107)⟩,⟨Z952,(R u98 Z2154 98),Z952,Z952⟩,⟨(R Z1180 u95 95),Z2681,(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨Z300,Z1490,(R u63 Z3139 63),Z300⟩,⟨(R u45 (R u15 Z634 15) 45),Z1868,Z4035,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u82 Z1000 82),(R (R u107 Z2217 107) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1225,(R Z2750 u125 125),Z1225,Z1225⟩⟩,⟨⟨(R Z377 u136 136),(R u126 Z1533 126),(R u63 Z3271 63),(R Z377 u136 136)⟩,⟨Z722,(R u98 Z1949 98),Z4074,Z722⟩,⟨Z1069,Z2329,Z1069,Z1069⟩,⟨Z1268,(R u56 Z2877 56),Z1268,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),(R (R u56 (R Z2884 u55 55) 56) u184 184),(R u65 Z25 65)⟩,⟨Z402,(R u126 Z1539 126),Z3489,Z402⟩,⟨(R u15 Z780 15),(R (R (R Z1982 u47 47) u55 55) u167 167),Z4111,(R u15 Z780 15)⟩,⟨Z1076,Z2488,Z1076,Z1076⟩⟩,⟨⟨Z177,(R (R Z1362 u31 31) u155 155),Z2995,Z177⟩,⟨Z498,(R u98 Z1735 98),Z3901,Z498⟩,⟨(R u82 Z910 82),(R (R Z2062 u112 112) u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2632,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z247,Z1411,(R Z3096 u188 188),Z247⟩,⟨Z606,(R u98 Z1827 98),Z3945,Z606⟩,⟨Z963,Z2166,Z963,Z963⟩,⟨(R u56 Z1189 56),(R (R Z2696 u114 114) u120 120),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z329,(R (R Z1499 u95 95) u125 125),(R u126 Z3223 126),Z329⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1903 u97 97) u109 109),Z4048,(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,Z2223,Z1023,Z1023⟩,⟨(R Z1234 u120 120),(R u126 Z2787 126),(R Z1234 u120 120),(R Z1234 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1293 18),Z2946,(R u65 Z115 65)⟩,⟨(R u65 Z437 65),(R u126 Z1546 126),Z3500,(R u65 Z437 65)⟩,⟨Z794,Z2006,(R (R Z4138 u48 48) u112 112),Z794⟩,⟨(R u18 Z1093 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z1093 18),(R u18 Z1093 18)⟩⟩,⟨⟨Z194,(R (R Z1367 u31 31) u155 155),(R u126 Z3004 126),Z194⟩,⟨Z512,Z1746,(R (R Z3909 u48 48) u112 112),Z512⟩,⟨Z934,(R u107 Z2094 107),Z934,Z934⟩,⟨Z1156,(R Z2642 u123 123),Z1156,Z1156⟩⟩,⟨⟨Z277,(R (R Z1468 u31 31) u157 157),(R (R (R Z3120 u92 92) u123 123) u128 128),Z277⟩,⟨(R Z615 u92 92),(R u98 Z1837 98),Z3955,(R Z615 u92 92)⟩,⟨(R Z969 u81 81),(R u107 Z2201 107),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u56 Z1202 56),(R (R Z2726 u55 55) u181 181),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z342,Z1503,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z342⟩,⟨Z701,(R u98 Z1936 98),Z4059,Z701⟩,⟨Z1051,(R u107 Z2258 107),Z1051,Z1051⟩,⟨Z1247,(R u127 Z2843 127),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R u65 Z125 65)⟩,⟨(R u65 Z447 65),Z1623,Z3813,(R u65 Z447 65)⟩,⟨Z820,Z2010,Z4156,Z820⟩,⟨(R u82 Z1108 82),Z2602,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1391 u92 92) u123 123),(R u63 Z3025 63),(R u65 Z227 65)⟩,⟨(R u107 Z547 107),(R u107 Z1781 107),Z3916,(R u107 Z547 107)⟩,⟨Z949,(R u98 Z2145 98),Z949,Z949⟩,⟨(R Z1176 u95 95),Z2647,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z293,(R (R Z1473 u31 31) u157 157),(R u63 (R u45 Z3136 45) 63),Z293⟩,⟨(R u15 Z621 15),Z1850,(R (R Z4025 u48 48) u112 112),(R u15 Z621 15)⟩,⟨(R u18 Z985 18),(R u107 Z2209 107),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1214,Z2739,Z1214,Z1214⟩⟩,⟨⟨(R Z350 u79 79),Z1529,(R u127 Z3260 127),(R Z350 u79 79)⟩,⟨Z719,(R u98 Z1943 98),Z4067,Z719⟩,⟨Z1063,(R (R (R u45 Z2299 45) u47 47) u173 173),Z1063,Z1063⟩,⟨Z1262,(R u127 Z2850 127),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1341,Z2965,(R u65 Z129 65)⟩,⟨Z455,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3868,Z455⟩,⟨(R (R Z828 u79 79) u112 112),Z2041,(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1120 82),(R (R Z2619 u55 55) u179 179),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1401,Z3071,(R u65 Z237 65)⟩,⟨(R Z559 u79 79),(R Z1795 u97 97),Z3925,(R Z559 u79 79)⟩,⟨Z953,(R u98 Z2157 98),Z953,Z953⟩,⟨(R Z1181 u95 95),Z2682,(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1494 u95 95),(R u63 (R u45 Z3140 45) 63),(R u15 Z308 15)⟩,⟨Z650,Z1882,Z4038,Z650⟩,⟨(R u82 Z1008 82),(R (R u107 Z2219 107) u123 123),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1230 u120 120),(R Z2751 u125 125),(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩,⟨⟨Z381,Z1534,(R u63 (R u56 Z3273 56) 63),Z381⟩,⟨Z723,(R u98 Z1950 98),Z4077,Z723⟩,⟨(R Z1070 u81 81),(R u126 Z2374 126),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1273,(R (R u56 (R Z2880 u55 55) 56) u184 184),Z1273,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
